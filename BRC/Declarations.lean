import BRC.Semantics

namespace BRC
open Property
universe u

/-- Boolean membership in the nine-property vocabulary, in specification order. -/
structure Flags where
  ref : Bool
  sym : Bool
  tra : Bool
  irf : Bool
  ans : Bool
  asm : Bool
  acc : Bool
  ntr : Bool
  ant : Bool
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def Flags.has (p : Flags) : Property → Bool
  | REF => p.ref
  | SYM => p.sym
  | TRA => p.tra
  | IRF => p.irf
  | ANS => p.ans
  | ASM => p.asm
  | ACC => p.acc
  | NTR => p.ntr
  | ANT => p.ant

def properties : List Property := [REF, SYM, TRA, IRF, ANS, ASM, ACC, NTR, ANT]
theorem property_mem (p : Property) : p ∈ properties := by cases p <;> decide

def Flags.ofMembership (has : Property → Bool) : Flags :=
  ⟨has REF, has SYM, has TRA, has IRF, has ANS, has ASM, has ACC, has NTR, has ANT⟩

theorem Flags.has_ofMembership (has : Property → Bool) (p : Property) :
    (ofMembership has).has p = has p := by cases p <;> rfl

def FiniteCarrier (α : Type u) : Prop := ∃ xs : List α, ∀ x, x ∈ xs

theorem finite_fin (n : Nat) : FiniteCarrier (Fin n) := ⟨_, List.mem_finRange⟩

abbrev Declaration := Flags

def Sat (R : Rel α) (C : Declaration) : Prop :=
  ∀ a, C.has a = true → Holds R a

def Implies (C D : Declaration) : Prop :=
  ∀ (α : Type u), FiniteCarrier α → ∀ R : Rel α, Sat R C → Sat R D

def Equivalent (C D : Declaration) : Prop := Implies.{u} C D ∧ Implies.{u} D C

end BRC
