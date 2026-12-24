import BRC.Classification

namespace BRC
universe u

/-- Select the first declaration in the fixed enumeration with the same model key. -/
def normalize (C : Declaration) : Declaration :=
  (declarations.find? fun D => models D == models C).getD C

theorem normalize_key (C : Declaration) : models (normalize C) = models C := by
  unfold normalize
  cases h : declarations.find? (fun D => models D == models C) with
  | none => rfl
  | some D =>
    have selected : (models D == models C) = true := List.find?_some (p := fun E => models E == models C) h
    exact beq_iff_eq.mp selected

theorem normalize_selects_first (C : Declaration) :
    ∃ earlier suffix,
      declarations = earlier ++ normalize C :: suffix ∧
      ∀ D ∈ earlier, models D ≠ models C := by
  let sameKey := fun D => models D == models C
  have found : (declarations.find? sameKey).isSome := by
    exact List.find?_isSome.mpr ⟨C, declaration_mem C, beq_self_eq_true _⟩
  cases h : declarations.find? sameKey with
  | none => simp [h] at found
  | some D =>
    obtain ⟨_, before, after, eq, no⟩ := List.find?_eq_some_iff_append.mp h
    have result : normalize C = D := by
      unfold normalize
      change (declarations.find? sameKey).getD C = D
      simp [h]
    exact ⟨before, after, result.symm ▸ eq, fun E mem same => by
      have excluded := no E mem
      change (!(models E == models C)) = true at excluded
      simp [same] at excluded⟩

theorem normalize_eq_iff_key : normalize C = normalize D ↔ models C = models D := by
  constructor
  · intro h
    rw [← normalize_key C, ← normalize_key D, h]
  · intro h
    obtain ⟨before,after,eq,no⟩ := normalize_selects_first C
    have found : declarations.find? (fun E => models E == models C) = some (normalize C) :=
      List.find?_eq_some_iff_append.mpr
        ⟨beq_iff_eq.mpr (normalize_key C), before, after, eq, fun E mem =>
          (Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr (fun yes => no E mem (beq_iff_eq.mp yes)))⟩
    unfold normalize
    rw [← h, found]
    rfl

theorem normalize_eq_iff_equivalent : normalize C = normalize D ↔ Equivalent.{u} C D :=
  normalize_eq_iff_key.trans models_eq_iff_equivalent

theorem normalize_sat (R : Rel α) (C : Declaration) : Sat R (normalize C) ↔ Sat R C := by
  have member (D : Declaration) : profile R ∈ models D ↔ Sat R D := by
    simp [mem_models, profile_mem, accepts_correct]
  rw [← member, ← member, normalize_key]

theorem normalize_idempotent (C : Declaration) : normalize (normalize C) = normalize C :=
  normalize_eq_iff_key.mpr (normalize_key C)

end BRC
