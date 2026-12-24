import BRC.Implication

namespace BRC
universe u
open Property

/-- Any four active vertices contain a repeated vertex. -/
def AtMostThreeActive (R : Rel α) : Prop :=
  ∀ a b c d, Active R a → Active R b → Active R c → Active R d →
    a = b ∨ a = c ∨ b = c ∨ d = a ∨ d = b ∨ d = c

theorem acyclic_no_reverse (acc : Holds R ACC) (h : Walk R x y) :
    ¬ Walk R y x :=
  fun k => acc x (h.trans k)

theorem atMostThree_ant (small : AtMostThreeActive R) (acc : Holds R ACC)
    (ntr : Holds R NTR) : Holds R ANT := by
  obtain ⟨a,b,c,ab,bc,noac⟩ := ntr
  have wab : Walk R a b := .edge ab
  have wbc : Walk R b c := .edge bc
  have wac : Walk R a c := wab.trans wbc
  have nab : a ≠ b := fun eq => acc a (eq ▸ wab)
  have nbc : b ≠ c := fun eq => acc b (eq ▸ wbc)
  have nac : a ≠ c := fun eq => acc a (eq ▸ wac)
  have covers (d) (hd : Active R d) : d = a ∨ d = b ∨ d = c := by
    have := small a b c d ⟨b,Or.inl ab⟩ ⟨c,Or.inl bc⟩ ⟨b,Or.inr bc⟩ hd
    grind
  intro x y z xy yz xz
  have wx : x = a ∨ x = b ∨ x = c := covers x ⟨y,Or.inl xy⟩
  have wy : y = a ∨ y = b ∨ y = c := covers y ⟨z,Or.inl yz⟩
  have wz : z = a ∨ z = b ∨ z = c := covers z ⟨y,Or.inr yz⟩
  have irr : Holds R IRF := ((asm_iff _).mp (acc_asm acc)).1
  have nba : ¬ R b a := fun e => acyclic_no_reverse acc wab (.edge e)
  have ncb : ¬ R c b := fun e => acyclic_no_reverse acc wbc (.edge e)
  have nca : ¬ R c a := fun e => acyclic_no_reverse acc wac (.edge e)
  simp only [Holds] at irr
  grind

/-- The declarations in the lower-bound example. -/
def accNtr : Declaration := ⟨false,false,false,false,false,false,true,true,false⟩
def antOnly : Declaration := ⟨false,false,false,false,false,false,false,false,true⟩

theorem sat_accNtr : Sat R accNtr ↔ Holds R ACC ∧ Holds R NTR := by
  constructor
  · intro h
    exact ⟨h ACC rfl, h NTR rfl⟩
  · rintro ⟨acc,ntr⟩ a h
    cases a <;> first | exact acc | exact ntr | contradiction

theorem sat_antOnly : Sat R antOnly ↔ Holds R ANT := by
  constructor
  · exact fun h => h ANT rfl
  · intro ant a h
    cases a <;> first | exact ant | contradiction

def tightEdges : Pairs := [(0,1),(1,2),(0,2),(2,3)]

theorem tight_example :
    Holds (asRel (pairEdges tightEdges)) ACC ∧
    Holds (asRel (pairEdges tightEdges)) NTR ∧
    ¬ Holds (asRel (pairEdges tightEdges)) ANT := by
  rw [← finEvaluate_correct, ← finEvaluate_correct, ← finEvaluate_correct]
  decide

theorem tight_four_vertices :
    (∃ R : Rel (Fin 4), Holds R ACC ∧ Holds R NTR ∧ ¬ Holds R ANT) ∧
    (∀ (R : Rel α), AtMostThreeActive R → Holds R ACC → Holds R NTR → Holds R ANT) :=
  ⟨⟨_, tight_example⟩, fun _ => atMostThree_ant⟩

theorem tight_implication_failure : ¬ Implies.{u} accNtr antOnly := by
  have failed : check accNtr antOnly = false := by decide
  intro valid
  have success := implication_correct.mpr valid
  simp [failed] at success

theorem returned_vertex_bound (h : counterexample C D = some es) :
    ∃ vs : List (Fin 4), vs.length = 4 ∧
      (∀ x, Active (asRel (pairEdges es)) x → x ∈ vs) ∧
      Sat (asRel (pairEdges es)) C ∧ ¬ Sat (asRel (pairEdges es)) D :=
  ⟨List.finRange 4, by decide, fun x _ => List.mem_finRange x, counterexample_sound h⟩

end BRC
