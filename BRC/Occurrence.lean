import BRC.Typed

namespace BRC
open Property
variable {X L E I V : Type}

/-- Exact endpoint and edge labels. Node coverage can be checked on the
chosen labeling before looking for physical edges. -/
def projectEdges (T : L → E → L → Prop) (lab : X → L)
    (edges : X → E → X → Prop) : Rel X :=
  fun x y => ∃ g, edges x g y ∧ T (lab x) g (lab y)

/-- Keep all candidate edges that contribute to some type and never
create a pair outside its guessed projection. -/
def allowedEdges (T : I → L → E → L → Prop) (lab : X → L) (P : I → Rel X)
    (x : X) (g : E) (y : X) :=
  (∃ i, T i (lab x) g (lab y)) ∧ ∀ i, T i (lab x) g (lab y) → P i x y

theorem projection_cover (T : I → L → E → L → Prop) (lab : X → L) (P : I → Rel X) :
    (∃ edges, ∀ i, projectEdges (T i) lab edges = P i) ↔
    ∀ i x y, P i x y → projectEdges (T i) lab (allowedEdges T lab P) x y := by
  constructor
  · rintro ⟨edges,h⟩ i x y p
    rw [← h] at p
    obtain ⟨g,e,t⟩ := p
    refine ⟨g,⟨⟨i,t⟩,?_⟩,t⟩
    intro j tj
    rw [← h j]
    exact ⟨g,e,tj⟩
  · intro cover
    refine ⟨allowedEdges T lab P, fun i => ?_⟩
    funext x y
    apply propext
    exact ⟨fun ⟨_,a,t⟩ => a.2 i t, cover i x y⟩

/-- With one type, a compatible edge label per pair suffices. -/
theorem single_projection (T : L → E → L → Prop) (R : Rel X) :
    (∃ lab edges, projectEdges T lab edges = R) ↔ MapsTo R (fun a b => ∃ g, T a g b) := by
  constructor
  · rintro ⟨lab,edges,rfl⟩
    exact ⟨lab, fun _ _ ⟨g,_,t⟩ => ⟨g,t⟩⟩
  · rintro ⟨lab,h⟩
    refine ⟨lab,fun x g y => R x y ∧ T (lab x) g (lab y),?_⟩
    funext x y
    apply propext
    refine ⟨fun ⟨_,a,_⟩ => a.1,fun e => ?_⟩
    obtain ⟨g,t⟩ := h x y e
    exact ⟨g,⟨e,t⟩,t⟩

/-- A clause has one polarity. True is positive. -/
structure MonoClause (V : Type) where
  sign : Bool
  vars : List V

inductive Gate (V : Type) where
  | base
  | lit (v : V) (sign : Bool)

-- False denotes A and true denotes B. A positive literal runs A to B.
def reverseType : Bool → Gate V → Bool → Prop :=
  fun a g b => a ≠ b ∧ g = .base

def variableType (v : V) : Bool → Gate V → Bool → Prop :=
  fun a g b => a ≠ b ∧ g = .lit v b

def clauseType (c : MonoClause V) : Bool → Gate V → Bool → Prop :=
  fun a g b => a ≠ b ∧ ((b ≠ c.sign ∧ g = .base) ∨
    (b = c.sign ∧ ∃ v ∈ c.vars, g = .lit v b))

def OccurrenceModel (cs : List (MonoClause V)) (lab : X → Bool)
    (edges : X → Gate V → X → Prop) :=
  let base := projectEdges reverseType lab edges
  (∃ x y, base x y) ∧ Holds base SYM ∧
  (∀ v, Holds (projectEdges (variableType v) lab edges) ASM) ∧
  (∀ c ∈ cs, Holds (projectEdges (clauseType c) lab edges) SYM)

def AssignmentEdges (s : V → Bool) (x : Bool) (g : Gate V) (y : Bool) :=
  x ≠ y ∧ (g = .base ∨ ∃ v, g = .lit v y ∧ s v = y)

theorem assignment_covered (s : V → Bool) (x y : Bool) (g : Gate V)
    (e : AssignmentEdges s x g y) :
    reverseType x g y ∨ ∃ v, variableType v x g y := by
  rcases e with ⟨ne,h|⟨v,h,_⟩⟩
  · exact .inl ⟨ne,h⟩
  · exact .inr ⟨v,ne,h⟩

theorem occurrence_reduction (cs : List (MonoClause V)) :
    (∃ s : V → Bool, ∀ c ∈ cs, ∃ v ∈ c.vars, s v = c.sign) ↔
    ∃ (X : Type), FiniteCarrier X ∧ ∃ lab edges, OccurrenceModel (X := X) cs lab edges := by
  constructor
  · rintro ⟨s,h⟩
    refine ⟨Bool,⟨[true,false],by intro x; cases x <;> simp⟩,id,AssignmentEdges s,
      ⟨false,true,.base,⟨by decide,.inl rfl⟩,by decide,rfl⟩,?_,?_,?_⟩
    · rintro x y ⟨_,⟨ne,_⟩,_⟩
      exact ⟨.base,⟨Ne.symm ne,.inl rfl⟩,Ne.symm ne,rfl⟩
    · rintro v x y ⟨g,e,t⟩ ⟨f,d,u⟩
      simp [AssignmentEdges,variableType] at *
      grind
    · rintro c hc x y ⟨_,⟨ne,_⟩,_⟩
      by_cases eq : x = c.sign
      · obtain ⟨v,hv,sv⟩ := h c hc
        exact ⟨.lit v x,⟨Ne.symm ne,.inr ⟨v,rfl,sv.trans eq.symm⟩⟩,
          Ne.symm ne,.inr ⟨eq,v,hv,rfl⟩⟩
      · exact ⟨.base,⟨Ne.symm ne,.inl rfl⟩,Ne.symm ne,.inl ⟨eq,rfl⟩⟩
  · classical
    rintro ⟨X,_,l,e,⟨x,y,b⟩,sym,asym,clauses⟩
    have pair : ∃ a b, l a = false ∧ l b = true ∧ e a .base b ∧ e b .base a := by
      obtain ⟨_,d,_,rfl⟩ := sym x y b
      obtain ⟨_,f,ne,rfl⟩ := b
      cases ha : l x <;> cases hb : l y <;> simp [ha,hb] at ne
      · exact ⟨x,y,ha,hb,f,d⟩
      · exact ⟨y,x,hb,ha,d,f⟩
    obtain ⟨a,b,ha,hb,ab,ba⟩ := pair
    refine ⟨fun v => decide (e a (.lit v true) b),?_⟩
    intro c hc
    have t := clauses c hc
    simp only [Holds,projectEdges,clauseType] at t
    cases hs : c.sign
    · obtain ⟨g,hg,_,h⟩ := t a b ⟨.base,ab,by simp [ha,hb,hs]⟩
      simp [ha,hs] at h
      obtain ⟨v,hv,rfl⟩ := h
      refine ⟨v,hv,decide_eq_false ?_⟩
      intro pos
      exact asym v a b ⟨_,pos,by simp [variableType,ha,hb]⟩
        ⟨_,hg,by simp [variableType,ha,hb]⟩
    · obtain ⟨g,hg,_,h⟩ := t b a ⟨.base,ba,by simp [ha,hb,hs]⟩
      simp [hb,hs] at h
      obtain ⟨v,hv,rfl⟩ := h
      exact ⟨v,hv,decide_eq_true hg⟩

end BRC
