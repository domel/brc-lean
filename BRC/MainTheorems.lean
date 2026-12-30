import BRC.Certificates
import BRC.Normalization
import BRC.Subrelations

namespace BRC
universe u

/-- An executable verdict carrying a proof in either branch. -/
inductive Verdict (C D : Declaration) : Type where
  | valid (proof : Implies.{u} C D)
  | invalid (edges : Pairs)
      (proof : Sat (asRel (pairEdges edges)) C ∧ ¬ Sat (asRel (pairEdges edges)) D)

def certify (C D : Declaration) : Verdict.{u} C D :=
  match h : counterexample C D with
  | none => .valid ((implication_correct (C := C) (D := D)).mp (by simp [check, h]))
  | some es => .invalid es (counterexample_sound h)

def weight (C : Declaration) : Nat := (properties.filter C.has).length

/-- Keep the incumbent on ties. The initial candidate is canonical. -/
def improve (best : Declaration) (xs : List Declaration) : Declaration :=
  xs.foldl (fun b d => if weight d < weight b then d else b) best

theorem improve_spec (b : Declaration) (xs : List Declaration) :
    (improve b xs = b ∨ improve b xs ∈ xs) ∧ weight (improve b xs) ≤ weight b ∧
    ∀ d ∈ xs, weight (improve b xs) ≤ weight d := by
  induction xs generalizing b with
  | nil => simp [improve]
  | cons a xs ih =>
    simp only [improve, List.foldl_cons, List.mem_cons] at *
    split <;> grind

def minimum (C : Declaration) : Declaration :=
  improve (normalize C) (declarations.filter fun d => models d == models C)

theorem minimum_key (C : Declaration) : models (minimum C) = models C := by
  unfold minimum
  rcases (improve_spec (normalize C) (declarations.filter fun d => models d == models C)).1 with h|h
  · rw [h, normalize_key]
  · exact beq_iff_eq.mp (List.mem_filter.mp h).2

theorem minimum_weight (h : Equivalent.{u} C D) : weight (minimum C) ≤ weight D :=
  (improve_spec (normalize C) (declarations.filter fun d => models d == models C)).2.2 D
    (List.mem_filter.mpr ⟨declaration_mem D, beq_iff_eq.mpr (models_eq_iff_equivalent.mpr h).symm⟩)

theorem minimum_eq_iff : minimum C = minimum D ↔ Equivalent.{u} C D := by
  rw [← models_eq_iff_equivalent]
  constructor
  · intro h
    rw [← minimum_key C, ← minimum_key D, h]
  · intro h
    unfold minimum
    rw [normalize_eq_iff_key.mpr h, h]

theorem minimum_idempotent (C : Declaration) : minimum (minimum C) = minimum C :=
  minimum_eq_iff.{0}.mpr (models_eq_iff_equivalent.mp (minimum_key C))

theorem minimum_sat (R : Rel α) (C : Declaration) : Sat R (minimum C) ↔ Sat R C := by
  rw [← normalize_sat R (minimum C), normalize_eq_iff_key.mpr (minimum_key C), normalize_sat]

theorem profile_characterization (p : Flags) :
    (∃ (α : Type u) (_ : FiniteCarrier α) (R : Rel α), profile R = p) ↔
    ∃ R : Rel (Fin 4), profile R = p :=
  profile_realized_finite.symm.trans profile_realized_fin4

theorem census : declarations.length = 512 ∧ profiles.length = 23 ∧
    classKeys.length = 38 ∧ inconsistentDeclarations.length = 217 ∧
    emptyOnlyDeclarations.length = 177 ∧ nonemptyDeclarations.length = 118 :=
  ⟨declarations_length, profiles_length, class_count, inconsistent_count, emptyOnly_count, nonempty_count⟩

end BRC
