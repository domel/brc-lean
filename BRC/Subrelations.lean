import BRC.Evaluation
namespace BRC
open Property

def Downward (p : Property) : Prop :=
  ∀ {α : Type} (R S : Rel α), (∀ x y, S x y → R x y) → Holds R p → Holds S p

theorem Walk.mono (h : Walk S x y) (sub : ∀ a b, S a b → R a b) : Walk R x y := by
  induction h with
  | edge e => exact .edge (sub _ _ e)
  | tail _ e ih => exact .tail ih (sub _ _ e)

private theorem fails (p : Property) (r s : Edges (Fin 2))
    (sub : (List.finRange 2).all (fun x => (List.finRange 2).all
      (fun y => !s x y || r x y)) = true)
    (yes : finEvaluate r p = true) (no : finEvaluate s p = false) : ¬ Downward p := by
  intro h
  have inc : ∀ x y, asRel s x y → asRel r x y := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true_iff, Bool.not_eq_true'] at sub
    intro x y e
    have := sub x y
    unfold asRel at *
    grind
  have := (finEvaluate_correct s p).mpr (h _ _ inc ((finEvaluate_correct r p).mp yes))
  simp [no] at this

theorem downward_iff (p : Property) :
    Downward p ↔ p ∈ [IRF, ANS, ASM, ACC, ANT] := by
  constructor
  · intro h
    cases p <;> try decide
    case REF => exact (fails REF (fun _ _ => true) (fun x y => x != y)
      (by decide) (by decide) (by decide) h).elim
    case TRA => exact (fails TRA (fun _ _ => true) (fun x y => x != y)
      (by decide) (by decide) (by decide) h).elim
    case SYM => exact (fails SYM (fun _ _ => true) (fun x y => decide (x < y))
      (by decide) (by decide) (by decide) h).elim
    case NTR => exact (fails NTR (fun x y => x != y) (fun x y => decide (x < y))
      (by decide) (by decide) (by decide) h).elim
  · intro hp α R S sub h
    simp at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact fun x e => h x (sub _ _ e)
    · exact fun x y e f => h x y (sub _ _ e) (sub _ _ f)
    · exact fun x y e f => h x y (sub _ _ e) (sub _ _ f)
    · exact fun x w => h x (w.mono sub)
    · exact fun x y z e f g => h x y z (sub _ _ e) (sub _ _ f) (sub _ _ g)
end BRC
