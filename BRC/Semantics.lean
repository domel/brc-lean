import Std

namespace BRC

inductive Property where
  | REF | SYM | TRA | IRF | ANS | ASM | ACC | NTR | ANT
  deriving DecidableEq, Repr

open Property

abbrev Rel (α : Type u) := α → α → Prop
def Active (R : Rel α) (x : α) := ∃ y, R x y ∨ R y x
def Empty (R : Rel α) := ∀ x y, ¬ R x y

inductive Walk (R : Rel α) : α → α → Prop where
  | edge : R x y → Walk R x y
  | tail : Walk R x y → R y z → Walk R x z

theorem Walk.trans (h : Walk R x y) (k : Walk R y z) : Walk R x z := by
  induction k with
  | edge e => exact .tail h e
  | tail _ e ih => exact .tail ih e

def Holds (R : Rel α) : Property → Prop
  | REF => ∀ x, Active R x → R x x
  | SYM => ∀ x y, R x y → R y x
  | TRA => ∀ x y z, R x y → R y z → R x z
  | IRF => ∀ x, ¬ R x x
  | ANS => ∀ x y, R x y → R y x → x = y
  | ASM => ∀ x y, R x y → ¬ R y x
  | ACC => ∀ x, ¬ Walk R x x
  | NTR => ∃ x y z, R x y ∧ R y z ∧ ¬ R x z
  | ANT => ∀ x y z, R x y → R y z → ¬ R x z

theorem ntr_iff (R : Rel α) : Holds R NTR ↔ ¬ Holds R TRA := by
  classical
  simp [Holds, Classical.not_forall]

theorem asm_iff (R : Rel α) : Holds R ASM ↔ Holds R IRF ∧ Holds R ANS := by
  constructor
  · intro h
    exact ⟨fun x e => h x x e e, fun x y e f => False.elim (h x y e f)⟩
  · rintro ⟨i, a⟩ x y e f
    cases a x y e f
    exact i x e

theorem acc_asm (h : Holds R ACC) : Holds R ASM :=
  fun x _ e f => h x (.tail (.edge e) f)

theorem tra_irf_acc (t : Holds R TRA) (i : Holds R IRF) : Holds R ACC := by
  have reduce {x y} (w : Walk R x y) : R x y := by
    induction w with
    | edge e => exact e
    | tail _ e ih => exact t _ _ _ ih e
  exact fun x w => i x (reduce w)

theorem ant_irf (h : Holds R ANT) : Holds R IRF :=
  fun x e => h x x x e e e

theorem sym_ans_tra (s : Holds R SYM) (a : Holds R ANS) : Holds R TRA := by
  intro x y z e f
  cases a x y e (s x y e)
  exact f

theorem sym_tra_ref (s : Holds R SYM) (t : Holds R TRA) : Holds R REF := by
  rintro x ⟨y, e | e⟩
  · exact t x y x e (s x y e)
  · exact t x y x (s y x e) e

theorem empty_holds (h : Empty R) (p : Property) : Holds R p ↔ p ≠ NTR := by
  cases p <;> simp [Holds, Active, show ∀ x y, ¬ R x y from h]
  exact tra_irf_acc (fun x y _ e _ => (h x y e).elim) (fun x => h x x)

theorem ref_irf_empty : Holds R REF ∧ Holds R IRF ↔ Empty R := by
  constructor
  · rintro ⟨r, i⟩ x y e
    exact i x (r x ⟨y, Or.inl e⟩)
  · intro h
    exact ⟨(empty_holds h REF).2 (by decide), (empty_holds h IRF).2 (by decide)⟩

theorem ref_asm_empty : Holds R REF ∧ Holds R ASM ↔ Empty R :=
  ⟨fun ⟨r,a⟩ => ref_irf_empty.mp ⟨r, ((asm_iff _).mp a).1⟩,
   fun h => ⟨(empty_holds h REF).2 (by decide), (empty_holds h ASM).2 (by decide)⟩⟩

theorem ref_ant_empty : Holds R REF ∧ Holds R ANT ↔ Empty R :=
  ⟨fun ⟨r,a⟩ => ref_irf_empty.mp ⟨r, ant_irf a⟩,
   fun h => ⟨(empty_holds h REF).2 (by decide), (empty_holds h ANT).2 (by decide)⟩⟩

theorem ref_acc_empty : Holds R REF ∧ Holds R ACC ↔ Empty R :=
  ⟨fun ⟨r,a⟩ => ref_asm_empty.mp ⟨r, acc_asm a⟩,
   fun h => ⟨(empty_holds h REF).2 (by decide), (empty_holds h ACC).2 (by decide)⟩⟩

theorem sym_asm_empty : Holds R SYM ∧ Holds R ASM ↔ Empty R :=
  ⟨fun ⟨s,a⟩ x y e => a x y e (s x y e),
   fun h => ⟨(empty_holds h SYM).2 (by decide), (empty_holds h ASM).2 (by decide)⟩⟩

theorem sym_acc_empty : Holds R SYM ∧ Holds R ACC ↔ Empty R :=
  ⟨fun ⟨s,a⟩ => sym_asm_empty.mp ⟨s, acc_asm a⟩,
   fun h => ⟨(empty_holds h SYM).2 (by decide), (empty_holds h ACC).2 (by decide)⟩⟩


/-- Extend a relation by isolated vertices along an injective map. -/
def pad (f : α → β) (R : Rel α) : Rel β :=
  fun x y => ∃ a b, f a = x ∧ f b = y ∧ R a b

theorem pad_edge (inj : ∀ {a b}, f a = f b → a = b) :
    pad f R (f x) (f y) ↔ R x y := by
  constructor
  · rintro ⟨a,b,ha,hb,e⟩
    cases inj ha
    cases inj hb
    exact e
  · exact fun e => ⟨x,y,rfl,rfl,e⟩

theorem walk_pad (f : α → β) (h : Walk R x y) : Walk (pad f R) (f x) (f y) := by
  induction h with
  | edge e => exact .edge ⟨_,_,rfl,rfl,e⟩
  | tail _ e ih => exact .tail ih ⟨_,_,rfl,rfl,e⟩

theorem walk_unpad (inj : ∀ {a b}, f a = f b → a = b) (h : Walk (pad f R) x y) :
    ∃ a b, f a = x ∧ f b = y ∧ Walk R a b := by
  induction h with
  | edge e =>
    obtain ⟨a,b,ha,hb,e⟩ := e
    exact ⟨a,b,ha,hb,.edge e⟩
  | tail _ e ih =>
    obtain ⟨a,b,ha,hb,w⟩ := ih
    obtain ⟨c,d,hc,hd,e⟩ := e
    cases inj (hb.trans hc.symm)
    exact ⟨a,d,ha,hd,.tail w e⟩

theorem holds_pad (inj : ∀ {a b}, f a = f b → a = b) (p : Property) :
    Holds (pad f R) p ↔ Holds R p := by
  have edge {a b} : pad f R (f a) (f b) ↔ R a b := pad_edge inj
  have ref : Holds (pad f R) REF → Holds R REF := by
    rintro h x ⟨y,e | e⟩
    · exact edge.mp (h (f x) ⟨f y, Or.inl (edge.mpr e)⟩)
    · exact edge.mp (h (f x) ⟨f y, Or.inr (edge.mpr e)⟩)
  have sym : Holds (pad f R) SYM → Holds R SYM :=
    fun h x y e => edge.mp (h (f x) (f y) (edge.mpr e))
  have tra : Holds (pad f R) TRA → Holds R TRA :=
    fun h x y z e g => edge.mp (h (f x) (f y) (f z) (edge.mpr e) (edge.mpr g))
  have irf : Holds (pad f R) IRF → Holds R IRF :=
    fun h x e => h (f x) (edge.mpr e)
  have ans : Holds (pad f R) ANS → Holds R ANS :=
    fun h x y e g => inj (h (f x) (f y) (edge.mpr e) (edge.mpr g))
  have asm : Holds (pad f R) ASM → Holds R ASM :=
    fun h x y e g => h (f x) (f y) (edge.mpr e) (edge.mpr g)
  have ant : Holds (pad f R) ANT → Holds R ANT :=
    fun h x y z e g k => h (f x) (f y) (f z) (edge.mpr e) (edge.mpr g) (edge.mpr k)
  have traBack : Holds R TRA → Holds (pad f R) TRA := by
    simp only [Holds]
    grind [pad]
  cases p
  case NTR => exact (ntr_iff _).trans ((not_congr ⟨tra,traBack⟩).trans (ntr_iff _).symm)
  case TRA => exact ⟨tra,traBack⟩
  case ACC =>
    constructor
    · exact fun h x w => h (f x) (walk_pad f w)
    · intro h x w
      obtain ⟨a,b,ha,hb,w⟩ := walk_unpad inj w
      cases inj (ha.trans hb.symm)
      exact h a w
  all_goals
    constructor
    · first | exact ref | exact sym | exact irf | exact ans | exact asm | exact ant
    · simp only [Holds, Active]
      grind [pad]

end BRC
