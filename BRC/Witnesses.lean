import BRC.Profiles
import BRC.Evaluation

namespace BRC

abbrev Pairs := List (Fin 4 × Fin 4)
def pairEdges (es : Pairs) : Edges (Fin 4) := fun x y => es.contains (x,y)

set_option maxRecDepth 8192 in
theorem witnesses_checked :
    witnesses.all (fun (p,es) =>
      properties.all fun a => finEvaluate (pairEdges es) a == p.has a) = true := by decide

theorem witness_profile (h : (p,es) ∈ witnesses) :
    profile (asRel (pairEdges es)) = p := by
  apply Flags.ext_has
  intro a
  have row := List.all_eq_true.mp witnesses_checked (p,es) h
  have bit := beq_iff_eq.mp (List.all_eq_true.mp row a (property_mem a))
  have same := (profile_has (asRel (pairEdges es)) a).trans
    (finEvaluate_correct (pairEdges es) a).symm
  cases h₁ : (profile (asRel (pairEdges es))).has a <;>
    cases h₂ : p.has a <;> simp_all

theorem profile_realized_fin4 : p ∈ profiles ↔ ∃ R : Rel (Fin 4), profile R = p := by
  constructor
  · intro h
    obtain ⟨⟨q,es⟩, hw, rfl⟩ := List.mem_map.mp h
    exact ⟨_, witness_profile hw⟩
  · rintro ⟨R,rfl⟩
    exact profile_mem R

theorem profile_realized_finite : p ∈ profiles ↔
    ∃ (α : Type u) (_ : FiniteCarrier α) (R : Rel α), profile R = p := by
  constructor
  · intro h
    obtain ⟨R, hp⟩ := profile_realized_fin4.mp h
    refine ⟨ULift (Fin 4), ⟨(List.finRange 4).map ULift.up, ?_⟩, pad ULift.up R, ?_⟩
    · rintro ⟨x⟩
      exact List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩
    · rw [← hp]
      apply Flags.ext_has
      intro a
      have eqTrue := (profile_has _ a).trans ((holds_pad ULift.up.inj a).trans
        (profile_has R a).symm)
      exact Bool.eq_iff_iff.mpr eqTrue
  · rintro ⟨α, _, R, rfl⟩
    exact profile_mem R

end BRC
