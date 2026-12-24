import BRC.Declarations
namespace BRC
open Property
def declarations : List Flags :=
  [false, true].flatMap fun ref =>
  [false, true].flatMap fun sym =>
  [false, true].flatMap fun tra =>
  [false, true].flatMap fun irf =>
  [false, true].flatMap fun ans =>
  [false, true].flatMap fun asm =>
  [false, true].flatMap fun acc =>
  [false, true].flatMap fun ntr =>
  [false, true].map fun ant => ⟨ref, sym, tra, irf, ans, asm, acc, ntr, ant⟩

theorem declaration_mem (p : Flags) : p ∈ declarations := by
  rcases p with ⟨ref, sym, tra, irf, ans, asm, acc, ntr, ant⟩
  simp only [declarations, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map, Flags.mk.injEq]
  exact ⟨ref, (Bool.eq_false_or_eq_true _).symm, sym, (Bool.eq_false_or_eq_true _).symm, tra, (Bool.eq_false_or_eq_true _).symm, irf, (Bool.eq_false_or_eq_true _).symm, ans, (Bool.eq_false_or_eq_true _).symm, asm, (Bool.eq_false_or_eq_true _).symm, acc, (Bool.eq_false_or_eq_true _).symm, ntr, (Bool.eq_false_or_eq_true _).symm, ant, (Bool.eq_false_or_eq_true _).symm, by simp⟩

set_option maxRecDepth 8192 in
theorem declarations_length : declarations.length = 512 := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem declarations_nodup : declarations.Nodup := by decide +kernel

noncomputable def profile (R : Rel α) : Flags :=
  letI := Classical.propDecidable
  Flags.ofMembership fun p => decide (Holds R p)

theorem profile_has (R : Rel α) (p : Property) :
    (profile R).has p = true ↔ Holds R p := by
  cases p <;> simp [Flags.has_ofMembership, profile]

theorem Flags.ext_has {p q : Flags} (h : ∀ a, p.has a = q.has a) : p = q := by
  have := h REF
  have := h SYM
  have := h TRA
  have := h IRF
  have := h ANS
  have := h ASM
  have := h ACC
  have := h NTR
  have := h ANT
  cases p
  cases q
  simp_all [Flags.has]

theorem declaration_represents (has : Property → Bool) :
    ∃ C ∈ declarations, (∀ a, C.has a = has a) ∧
      ∀ D, (∀ a, D.has a = has a) → D = C :=
  ⟨Flags.ofMembership has, declaration_mem _, Flags.has_ofMembership has,
    fun D h => Flags.ext_has (p := D) (fun a => (h a).trans (Flags.has_ofMembership has a).symm)⟩

def emptyProfile : Flags := ⟨true, true, true, true, true, true, true, false, true⟩

theorem profile_empty (h : Empty R) : profile R = emptyProfile := by
  simp [profile, Flags.ofMembership, emptyProfile, empty_holds h]

theorem empty_of_profile (h : profile R = emptyProfile) : Empty R :=
  ref_irf_empty.mp ⟨(profile_has R REF).mp (by rw [h]; rfl),
    (profile_has R IRF).mp (by rw [h]; rfl)⟩

/-- Appendix B, Table 13 in manuscript order, with zero-based vertex indices. -/
def witnesses : List (Flags × List (Fin 4 × Fin 4)) := [
  (⟨false, false, true, false, false, false, false, false, false⟩, [(1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]),
  (⟨false, false, false, false, false, false, false, true, false⟩, [(1, 2), (2, 0), (2, 1), (2, 2)]),
  (⟨true, false, true, false, false, false, false, false, false⟩, [(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]),
  (⟨true, false, false, false, false, false, false, true, false⟩, [(0, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]),
  (⟨false, true, false, false, false, false, false, true, false⟩, [(0, 1), (1, 0), (1, 1)]),
  (⟨false, false, true, false, true, false, false, false, false⟩, [(1, 0), (1, 1)]),
  (⟨false, false, false, true, false, false, false, true, false⟩, [(1, 0), (1, 2), (2, 0), (2, 1)]),
  (⟨false, false, false, false, true, false, false, true, false⟩, [(1, 2), (2, 0), (2, 2)]),
  (⟨true, true, true, false, false, false, false, false, false⟩, [(0, 0), (0, 1), (1, 0), (1, 1)]),
  (⟨true, true, false, false, false, false, false, true, false⟩, [(0, 0), (0, 2), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]),
  (⟨true, false, true, false, true, false, false, false, false⟩, [(0, 0), (1, 0), (1, 1)]),
  (⟨true, false, false, false, true, false, false, true, false⟩, [(0, 0), (1, 1), (1, 2), (2, 0), (2, 2)]),
  (⟨false, true, false, true, false, false, false, true, false⟩, [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]),
  (⟨false, false, false, true, false, false, false, true, true⟩, [(1, 2), (2, 0), (2, 1)]),
  (⟨true, true, true, false, true, false, false, false, false⟩, [(0, 0)]),
  (⟨false, true, false, true, false, false, false, true, true⟩, [(0, 1), (1, 0)]),
  (⟨false, false, false, true, true, true, false, true, false⟩, [(1, 3), (2, 0), (2, 1), (3, 0), (3, 2)]),
  (⟨false, false, true, true, true, true, true, false, false⟩, [(1, 0), (2, 0), (2, 1)]),
  (⟨false, false, false, true, true, true, true, true, false⟩, [(2, 1), (2, 3), (3, 0), (3, 1)]),
  (⟨false, false, false, true, true, true, false, true, true⟩, [(0, 2), (1, 0), (2, 1)]),
  (⟨false, false, true, true, true, true, true, false, true⟩, [(1, 0)]),
  (⟨false, false, false, true, true, true, true, true, true⟩, [(1, 2), (2, 0)]),
  (⟨true, true, true, true, true, true, true, false, true⟩, [])
]

def profiles : List Flags := witnesses.map Prod.fst

theorem profiles_length : profiles.length = 23 := by decide
theorem profiles_nodup : profiles.Nodup := by decide

def Admissible (p : Flags) : Prop :=
  (p.has NTR = true ↔ ¬ p.has TRA = true) ∧
  (p.has ASM = true ↔ p.has IRF = true ∧ p.has ANS = true) ∧
  (p.has ACC = true → p.has ASM = true) ∧
  (p.has TRA = true → p.has IRF = true → p.has ACC = true) ∧
  (p.has ANT = true → p.has IRF = true) ∧
  (p.has SYM = true → p.has ANS = true → p.has TRA = true) ∧
  (p.has SYM = true → p.has TRA = true → p.has REF = true) ∧
  ¬ (p.has REF = true ∧ p.has IRF = true) ∧
  ¬ (p.has SYM = true ∧ p.has ASM = true)

instance (p : Flags) : Decidable (Admissible p) := by
  unfold Admissible
  infer_instance

theorem nonempty_admissible (h : ¬ Empty R) : Admissible (profile R) := by
  simp only [Admissible, profile_has]
  exact ⟨ntr_iff R, asm_iff R, acc_asm, tra_irf_acc, ant_irf, sym_ans_tra, sym_tra_ref,
    fun r => h (ref_irf_empty.mp r), fun s => h (sym_asm_empty.mp s)⟩

set_option maxRecDepth 8192 in
theorem admissible_checked :
    declarations.all (fun p => !decide (Admissible p) || profiles.contains p) = true := by decide

set_option maxRecDepth 8192 in
theorem nonempty_profile_split :
    ((declarations.filter fun p => decide (Admissible p) && p.ref).length = 7) ∧
    ((declarations.filter fun p => decide (Admissible p) && !p.ref && !p.irf).length = 5) ∧
    ((declarations.filter fun p => decide (Admissible p) && p.irf).length = 10) := by
  decide +kernel

theorem emptyProfile_mem : emptyProfile ∈ profiles := by decide

theorem profile_mem (R : Rel α) : profile R ∈ profiles := by
  classical
  by_cases h : Empty R
  · rw [profile_empty h]
    exact emptyProfile_mem
  · have checked := List.all_eq_true.mp admissible_checked _ (declaration_mem (profile R))
    simpa [nonempty_admissible h] using checked

end BRC
