import BRC

namespace BRC.Regression
open Property

private def noEdges : Edges (Fin 0) := fun _ _ => false
private def loop := pairEdges [(0,0)]
private def pair := pairEdges [(0,1)]
private def partialRef := pairEdges [(0,0),(0,1)]
private def cycle := pairEdges [(0,1),(1,2),(2,0)]

example : Holds (asRel noEdges) REF ∧ Holds (asRel noEdges) ACC ∧
    ¬ Holds (asRel noEdges) NTR := by
  rw [← finEvaluate_correct, ← finEvaluate_correct, ← finEvaluate_correct]
  decide

example : ¬ Holds (asRel loop) IRF ∧ ¬ Holds (asRel loop) ACC ∧
    ¬ Holds (asRel loop) ANT := by
  rw [← finEvaluate_correct, ← finEvaluate_correct, ← finEvaluate_correct]
  decide

example : Holds (asRel pair) TRA ∧ Holds (asRel pair) ANT ∧ ¬ Holds (asRel pair) NTR := by
  rw [← finEvaluate_correct, ← finEvaluate_correct, ← finEvaluate_correct]
  decide

example (f : Fin 4 → α) (inj : ∀ {a b}, f a = f b → a = b) :
    ¬ Holds (pad f (asRel partialRef)) REF := by
  rw [holds_pad inj, ← finEvaluate_correct]
  decide

example : Holds (asRel cycle) ASM ∧ ¬ Holds (asRel cycle) ACC := by
  rw [← finEvaluate_correct, ← finEvaluate_correct]
  decide

private def symTra : Declaration := ⟨false,true,true,false,false,false,false,false,false⟩
private def refOnly : Declaration := ⟨true,false,false,false,false,false,false,false,false⟩
private def relFree : Declaration := ⟨false,false,false,false,false,false,false,false,false⟩
private def traNtr : Declaration := ⟨false,false,true,false,false,false,false,true,false⟩
private def refTraNtr : Declaration := ⟨true,false,true,false,false,false,false,true,false⟩
private def symAsm : Declaration := ⟨false,true,false,false,false,true,false,false,false⟩
private def refIrf : Declaration := ⟨true,false,false,true,false,false,false,false,false⟩

example : check symTra refOnly = true := by decide
example : check relFree refOnly = false := by decide

example (D : Declaration) : Implies traNtr D := by
  intro α _ R h
  exact ((ntr_iff R).mp (h NTR rfl) (h TRA rfl)).elim

example : EmptyOnly symAsm := emptyOnly_iff.mpr (by decide)
example : normalize traNtr = normalize refTraNtr := by decide
example : normalize symAsm = normalize refIrf := by decide
example : normalize traNtr ≠ normalize symAsm := by decide

example : ∃ es, counterexample accNtr antOnly = some es ∧
    Sat (asRel (pairEdges es)) accNtr ∧ ¬ Sat (asRel (pairEdges es)) antOnly := by
  have found : (counterexample accNtr antOnly).isSome = true := by decide
  obtain ⟨es,h⟩ := Option.isSome_iff_exists.mp found
  exact ⟨es,h,counterexample_sound h⟩

example : profile (asRel (fun _ _ : Fin 1 => false)) = emptyProfile :=
  profile_empty (by intro x y; simp [asRel])

example : finEvaluate loop REF = true ∧ finEvaluate loop ANS = true ∧
    finEvaluate loop ASM = false := by decide

example : minimum { symTra with ref := true } = symTra := by decide +kernel
example : weight (minimum traNtr) = 2 := by decide +kernel
example : minimum (minimum symAsm) = minimum refIrf := by
  rw [minimum_idempotent]
  exact minimum_eq_iff.{0}.mpr (normalize_eq_iff_equivalent.mp (by decide))

private def vacuous : Declaration := ⟨false,false,false,false,false,false,false,false,false⟩
private def acyclic : Declaration := { vacuous with acc := true }
private def five : Edges (Fin 5) := fun x y => x + 1 == y

set_option maxRecDepth 8192 in
example : typedCheck five vacuous acyclic = false := by decide +kernel
example : typedCheck noEdges vacuous acyclic = true := by decide +kernel
example : typedCheck pair vacuous antOnly = true := by decide +kernel
example : typedCheck loop accNtr antOnly = false := by decide +kernel

-- A reciprocal label pair also admits an asymmetric four-cycle.
example : typedCheck (fun x y : Fin 2 => x != y) { vacuous with asm := true }
    acyclic = false := by decide +kernel

end BRC.Regression
