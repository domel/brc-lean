import BRC.Tightness

namespace BRC
universe u

theorem models_eq_iff_equivalent : models C = models D ↔ Equivalent.{u} C D := by
  constructor
  · intro h
    exact ⟨implication_models.mpr (h ▸ List.Subset.refl _),
      implication_models.mpr (h ▸ List.Subset.refl _)⟩
  · rintro ⟨cd,dc⟩
    apply List.filter_congr
    intro p hp
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => (mem_models.mp (implication_models.mp cd (mem_models.mpr ⟨hp,h⟩))).2,
      fun h => (mem_models.mp (implication_models.mp dc (mem_models.mpr ⟨hp,h⟩))).2⟩

def Satisfiable (C : Declaration) : Prop :=
  ∃ (α : Type u) (_ : FiniteCarrier α) (R : Rel α), Sat R C

def EmptyOnly (C : Declaration) : Prop :=
  Satisfiable.{u} C ∧ ∀ (α : Type u), FiniteCarrier α → ∀ R : Rel α, Sat R C → Empty R

def NonemptyModel (C : Declaration) : Prop :=
  ∃ (α : Type u) (_ : FiniteCarrier α) (R : Rel α), Sat R C ∧ ¬ Empty R

theorem satisfiable_iff : Satisfiable.{u} C ↔ ∃ p, p ∈ models C := by
  constructor
  · rintro ⟨_,_,R,h⟩
    exact ⟨_, mem_models.mpr ⟨profile_mem R, accepts_correct.mpr h⟩⟩
  · rintro ⟨p,h⟩
    obtain ⟨hp,hc⟩ := mem_models.mp h
    obtain ⟨α,f,R,rfl⟩ := profile_realized_finite.{u}.mp hp
    exact ⟨α,f,R,accepts_correct.mp hc⟩

theorem unsatisfiable_iff : ¬ Satisfiable.{u} C ↔ models C = [] := by
  rw [satisfiable_iff]
  cases models C <;> simp

theorem emptyOnly_iff : EmptyOnly.{u} C ↔ models C = [emptyProfile] := by
  constructor
  · rintro ⟨sat, only⟩
    have single (p) (hp : p ∈ models C) : p = emptyProfile := by
      obtain ⟨member, acceptsC⟩ := mem_models.mp hp
      obtain ⟨α, f, R, rfl⟩ := profile_realized_finite.{u}.mp member
      exact profile_empty (only α f R (accepts_correct.mp acceptsC))
    obtain ⟨p,hp⟩ := satisfiable_iff.mp sat
    have he := single p hp
    have hc := (mem_models.mp hp).2
    rw [he] at hc
    have hempty : emptyProfile ∈ models C := mem_models.mpr ⟨emptyProfile_mem,hc⟩
    have nodup : (models C).Nodup := profiles_nodup.filter (accepts C)
    generalize hk : models C = key at single hempty nodup ⊢
    cases key with
    | nil => cases hempty
    | cons h t =>
      have eh := single h (by simp)
      subst h
      cases t with
      | nil => rfl
      | cons q qs =>
        have eq := single q (by simp)
        subst q
        simp at nodup
  · intro key
    refine ⟨satisfiable_iff.mpr ⟨emptyProfile, by simp [key]⟩, ?_⟩
    intro α _ R sat
    have hp := mem_models.mpr ⟨profile_mem R, accepts_correct.mpr sat⟩
    rw [key] at hp
    exact empty_of_profile (List.mem_singleton.mp hp)

theorem nonemptyModel_iff :
    NonemptyModel.{u} C ↔ ∃ p ∈ models C, p ≠ emptyProfile := by
  constructor
  · rintro ⟨_,_,R,sat,nonempty⟩
    exact ⟨_, mem_models.mpr ⟨profile_mem R, accepts_correct.mpr sat⟩,
      fun eq => nonempty (empty_of_profile eq)⟩
  · rintro ⟨p,hp,ne⟩
    obtain ⟨member, acceptsC⟩ := mem_models.mp hp
    obtain ⟨α,f,R,rfl⟩ := profile_realized_finite.{u}.mp member
    exact ⟨α,f,R,accepts_correct.mp acceptsC,fun h => ne (profile_empty h)⟩

def classKeys : List (List Flags) := (declarations.map models).eraseDups

theorem mem_classKeys : key ∈ classKeys ↔ ∃ C, models C = key := by
  simp [classKeys, List.mem_eraseDups, List.mem_map, declaration_mem]

def inconsistentDeclarations : List Declaration :=
  declarations.filter fun C => (models C).isEmpty

def emptyOnlyDeclarations : List Declaration :=
  declarations.filter fun C => models C == [emptyProfile]

def nonemptyDeclarations : List Declaration :=
  declarations.filter fun C => (models C).any fun p => p != emptyProfile

theorem mem_inconsistentDeclarations :
    C ∈ inconsistentDeclarations ↔ ¬ Satisfiable.{u} C := by
  simp [inconsistentDeclarations, declaration_mem, unsatisfiable_iff]

theorem mem_emptyOnlyDeclarations :
    C ∈ emptyOnlyDeclarations ↔ EmptyOnly.{u} C := by
  simp [emptyOnlyDeclarations, declaration_mem, emptyOnly_iff]

theorem mem_nonemptyDeclarations :
    C ∈ nonemptyDeclarations ↔ NonemptyModel.{u} C := by
  simp [nonemptyDeclarations, declaration_mem, nonemptyModel_iff, List.any_eq_true]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem class_count : classKeys.length = 38 := by decide +kernel

theorem classKeys_nodup : classKeys.Nodup := by decide +kernel

set_option maxRecDepth 8192 in
theorem inconsistent_count : inconsistentDeclarations.length = 217 := by decide +kernel

set_option maxRecDepth 8192 in
theorem emptyOnly_count : emptyOnlyDeclarations.length = 177 := by decide +kernel

set_option maxRecDepth 8192 in
theorem nonempty_count : nonemptyDeclarations.length = 118 := by decide +kernel

end BRC
