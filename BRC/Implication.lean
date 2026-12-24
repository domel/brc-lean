import BRC.Witnesses

namespace BRC
universe u

def accepts (C : Declaration) (p : Flags) : Bool :=
  properties.all fun a => !C.has a || p.has a

theorem accepts_correct : accepts C (profile R) = true ↔ Sat R C := by
  simp only [accepts, List.all_eq_true, property_mem, true_implies, Bool.or_eq_true_iff,
    Bool.not_eq_true', profile_has, Sat]
  constructor
  · intro h a c
    rcases h a with no | yes
    · simp [c] at no
    · exact yes
  · intro h a
    cases hb : C.has a
    · exact Or.inl rfl
    · exact Or.inr (h a hb)

def models (C : Declaration) : List Flags := profiles.filter (accepts C)

theorem mem_models : p ∈ models C ↔ p ∈ profiles ∧ accepts C p = true :=
  List.mem_filter

theorem implication_models : Implies.{u} C D ↔ models C ⊆ models D := by
  constructor
  · intro h p hp
    obtain ⟨member, acceptsC⟩ := mem_models.mp hp
    obtain ⟨α, finite, R, rfl⟩ := profile_realized_finite.{u}.mp member
    exact mem_models.mpr ⟨member, accepts_correct.mpr (h α finite R (accepts_correct.mp acceptsC))⟩
  · intro h α _ R sat
    exact accepts_correct.mp (mem_models.mp (h (mem_models.mpr
      ⟨profile_mem R, accepts_correct.mpr sat⟩))).2

/-- Four vertices suffice to test implication over every finite carrier. -/
theorem implication_fin4 :
    Implies.{u} C D ↔ ∀ R : Rel (Fin 4), Sat R C → Sat R D := by
  constructor
  · intro h R sat
    exact accepts_correct.mp (mem_models.mp (implication_models.mp h (mem_models.mpr
      ⟨profile_mem R, accepts_correct.mpr sat⟩))).2
  · intro h
    apply implication_models.mpr
    intro p member
    have ⟨hp, hc⟩ := mem_models.mp member
    obtain ⟨R, rfl⟩ := profile_realized_fin4.mp hp
    exact mem_models.mpr ⟨hp, accepts_correct.mpr (h R (accepts_correct.mp hc))⟩

def badRow (C D : Declaration) (row : Flags × Pairs) : Bool :=
  accepts C row.1 && !accepts D row.1

def counterexample (C D : Declaration) : Option Pairs :=
  (witnesses.find? (badRow C D)).map Prod.snd

def check (C D : Declaration) : Bool := (counterexample C D).isNone

theorem check_models : check C D = true ↔ models C ⊆ models D := by
  simp only [check, Option.isNone_iff_eq_none, counterexample, Option.map_eq_none_iff,
    List.find?_eq_none, badRow, Bool.and_eq_true_iff, Bool.not_eq_true']
  constructor
  · intro h p hp
    obtain ⟨member, hc⟩ := mem_models.mp hp
    obtain ⟨⟨q,es⟩, hw, rfl⟩ := List.mem_map.mp member
    refine mem_models.mpr ⟨member, ?_⟩
    have no := h (q,es) hw
    cases hd : accepts D q <;> simp_all
  · intro h row hw ⟨hc, hd⟩
    have member : row.1 ∈ profiles := List.mem_map.mpr ⟨row, hw, rfl⟩
    have yes := (mem_models.mp (h (mem_models.mpr ⟨member,hc⟩))).2
    simp [yes] at hd

theorem implication_correct : check C D = true ↔ Implies.{u} C D :=
  check_models.trans implication_models.symm

theorem counterexample_sound (h : counterexample C D = some es) :
    Sat (asRel (pairEdges es)) C ∧ ¬ Sat (asRel (pairEdges es)) D := by
  obtain ⟨row, found, rfl⟩ := Option.map_eq_some_iff.mp h
  rcases row with ⟨p, es⟩
  have hw := List.mem_of_find?_eq_some found
  have bad : badRow C D (p,es) = true := List.find?_some found
  have ⟨hc, hd⟩ := Bool.and_eq_true_iff.mp bad
  rw [← accepts_correct, ← accepts_correct, witness_profile hw]
  exact ⟨hc, by simpa using hd⟩

theorem counterexample_complete : (∃ es, counterexample C D = some es) ↔ ¬ Implies.{u} C D := by
  rw [← implication_correct]
  unfold check
  cases counterexample C D <;> simp

end BRC
