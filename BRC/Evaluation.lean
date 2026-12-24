import BRC.Semantics

namespace BRC
open Property

abbrev Edges (α : Type u) := α → α → Bool

def asRel (e : Edges α) : Rel α := fun x y => e x y = true

/-- Add one allowed intermediate vertex to the reachability matrix. -/
def pivot (e : Edges α) (v : α) : Edges α :=
  fun x y => e x y || (e x v && e v y)

/-- Positive reachability with intermediate vertices drawn from the supplied list. -/
def close (e : Edges α) (vs : List α) : Edges α :=
  vs.foldl pivot e

theorem pivot_edge (h : asRel e x y) : asRel (pivot e v) x y := by
  simp [asRel, pivot, show e x y = true from h]

theorem close_edge (vs : List α) (h : asRel e x y) : asRel (close e vs) x y := by
  induction vs generalizing e with
  | nil => exact h
  | cons v vs ih => exact ih (pivot_edge (v := v) h)

private theorem close_sound_aux (vs : List α)
    (h : ∀ x y, asRel e x y → Walk R x y) :
    ∀ x y, asRel (close e vs) x y → Walk R x y := by
  induction vs generalizing e with
  | nil => exact h
  | cons v vs ih =>
    apply ih
    intro x y he
    change (e x y || (e x v && e v y)) = true at he
    rcases Bool.or_eq_true_iff.mp he with edge | detour
    · exact h x y edge
    · obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp detour
      exact (h x v left).trans (h v y right)

def ClosedAt (e : Edges α) (v : α) :=
  ∀ x y, asRel e x v → asRel e v y → asRel e x y

private theorem closed_pivot : ClosedAt (pivot e v) v := by
  intro x y h k
  change (e x v || (e x v && e v v)) = true at h
  change (e v y || (e v v && e v y)) = true at k
  change (e x y || (e x v && e v y)) = true
  simp only [Bool.or_eq_true_iff, Bool.and_eq_true_iff] at *
  grind

private theorem preserve_closed (h : ClosedAt e w) : ClosedAt (pivot e v) w := by
  intro x y h₁ h₂
  change (e x w || (e x v && e v w)) = true at h₁
  change (e w y || (e w v && e v y)) = true at h₂
  change (e x y || (e x v && e v y)) = true
  simp only [Bool.or_eq_true_iff, Bool.and_eq_true_iff] at *
  simp only [ClosedAt, asRel] at h
  grind

private theorem close_preserves (vs : List α) (h : ClosedAt e w) :
    ClosedAt (close e vs) w := by
  induction vs generalizing e with
  | nil => exact h
  | cons _ _ ih => exact ih (preserve_closed h)

private theorem close_at (vs : List α) (h : w ∈ vs) : ClosedAt (close e vs) w := by
  induction vs generalizing e with
  | nil => cases h
  | cons v vs ih =>
    rcases List.mem_cons.mp h with rfl | later
    · exact close_preserves vs closed_pivot
    · exact ih later

theorem close_correct (vs : List α) (complete : ∀ v, v ∈ vs) :
    asRel (close e vs) x y ↔ Walk (asRel e) x y := by
  constructor
  · exact close_sound_aux vs (fun _ _ => Walk.edge) x y
  · intro w
    induction w with
    | edge h => exact close_edge vs h
    | tail _ h ih => exact close_at vs (complete _) _ _ ih (close_edge vs h)

def evaluate [DecidableEq α] (vs : List α) (e : Edges α) : Property → Bool
  | REF => vs.all fun x => !(vs.any fun y => e x y || e y x) || e x x
  | SYM => vs.all fun x => vs.all fun y => !e x y || e y x
  | TRA => vs.all fun x => vs.all fun y => vs.all fun z => !(e x y && e y z) || e x z
  | IRF => vs.all fun x => !e x x
  | ANS => vs.all fun x => vs.all fun y => !(e x y && e y x) || decide (x = y)
  | ASM => vs.all fun x => vs.all fun y => !(e x y && e y x)
  | ACC =>
    let reach := close e vs
    vs.all fun x => !reach x x
  | NTR => vs.any fun x => vs.any fun y => vs.any fun z => e x y && e y z && !e x z
  | ANT => vs.all fun x => vs.all fun y => vs.all fun z => !(e x y && e y z && e x z)

theorem evaluate_correct [DecidableEq α] (vs : List α) (complete : ∀ v, v ∈ vs)
    (e : Edges α) (p : Property) :
    evaluate vs e p = true ↔ Holds (asRel e) p := by
  cases p
  case ACC =>
    simpa [evaluate, Holds, List.all_eq_true, complete, Bool.not_eq_true',
      ← Bool.not_eq_true, asRel] using
      (forall_congr' fun x => not_congr (close_correct (e := e) (x := x) (y := x) vs complete))
  all_goals
    simp only [evaluate, Holds, Active, asRel, List.all_eq_true, List.any_eq_true,
      complete, true_implies, true_and, Bool.or_eq_true_iff, Bool.and_eq_true_iff,
      Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq]
    constructor <;> intro h <;> grind

def finEvaluate (e : Edges (Fin n)) : Property → Bool := evaluate (List.finRange n) e

theorem finEvaluate_correct (e : Edges (Fin n)) (p : Property) :
    finEvaluate e p = true ↔ Holds (asRel e) p :=
  evaluate_correct _ List.mem_finRange e p

end BRC
