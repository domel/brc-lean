import BRC.Occurrence
namespace BRC
open Property
variable {L E I X Y : Type}

abbrev Triples (I L E : Type) := I → L → E → L → Prop

/-- Labels range over the permitted node labels. Unmatched edges may be
dropped by projection_cover, so strict edge coverage costs no extra pairs. -/
def Projects (T : Triples I L E) (P : I → Rel X) :=
  ∃ lab edges, ∀ i, projectEdges (T i) lab edges = P i

private theorem join_projects {T : Triples I L E} {P : I → Rel X} {Q : I → Rel Y}
    (a : Projects T P) (b : Projects T Q) :
    Projects T (fun i => joinRel (P i) (Q i)) := by
  obtain ⟨f,e,h⟩ := a
  obtain ⟨g,d,k⟩ := b
  refine ⟨Sum.elim f g,fun x t y => joinRel (fun u v => e u t v) (fun u v => d u t v) x y,?_⟩
  intro i
  dsimp only
  rw [← h i,← k i]
  funext x y
  cases x <;> cases y <;> simp [joinRel,projectEdges]

private def cut (xs : List X) (R : Rel X) : Rel {x // x ∈ xs} := fun a b => R a.val b.val

private theorem cut_holds (xs : List X) {R : Rel X} {p} (ne : p ≠ NTR) (h : Holds R p) :
    Holds (cut xs R) p := by
  cases p
  · rintro x ⟨y,e⟩
    exact h x.val ⟨y.val,e⟩
  · exact fun _ _ e => h _ _ e
  · exact fun _ _ _ a b => h _ _ _ a b
  · exact fun _ => h _
  · exact fun _ _ a b => Subtype.ext (h _ _ a b)
  · exact fun _ _ a b => h _ _ a b
  · exact fun x w => h _ (walk_map Subtype.val (fun _ _ a => a) w)
  · contradiction
  · exact fun _ _ _ a b c => h _ _ _ a b c

/-- None requests occurrence. Some p requests a violation of p.
A required NTR is encoded by a violation of TRA. -/
abbrev Request (I : Type) := I × Option Property

def Required (r : Request I) (P : I → Rel X) : Prop :=
  match r.2 with
  | none => ¬ Empty (P r.1)
  | some p => ¬ Holds (P r.1) p

def LocalRequest (r : Request I) : Prop := r.2 ≠ some ACC ∧ r.2 ≠ some NTR

private theorem cut_bad {p} (ac : p ≠ ACC) (nt : p ≠ NTR) {R : Rel X}
    (bad : ¬ Holds R p) :
    ∃ xs : List X, xs.length ≤ 3 ∧ ¬ Holds (cut xs R) p := by
  classical
  cases p <;> try contradiction
  all_goals simp [Holds,Active,Classical.not_forall] at bad
  · obtain ⟨x,⟨y,e⟩,no⟩ := bad
    exact ⟨[x,y],by simp,fun h => no (h ⟨x,by simp⟩ ⟨⟨y,by simp⟩,e⟩)⟩
  · obtain ⟨x,y,e,no⟩ := bad
    exact ⟨[x,y],by simp,fun h => no (h ⟨x,by simp⟩ ⟨y,by simp⟩ e)⟩
  · obtain ⟨x,y,e,z,d,no⟩ := bad
    exact ⟨[x,y,z],by simp,fun h => no (h ⟨x,by simp⟩ ⟨y,by simp⟩ ⟨z,by simp⟩ e d)⟩
  · obtain ⟨x,e⟩ := bad
    exact ⟨[x],by simp,fun h => h ⟨x,by simp⟩ e⟩
  · obtain ⟨x,y,e,d,no⟩ := bad
    exact ⟨[x,y],by simp,fun h => no (congrArg Subtype.val (h ⟨x,by simp⟩ ⟨y,by simp⟩ e d))⟩
  · obtain ⟨x,y,e,d⟩ := bad
    exact ⟨[x,y],by simp,fun h => h ⟨x,by simp⟩ ⟨y,by simp⟩ e d⟩
  · obtain ⟨x,y,e,z,d,t⟩ := bad
    exact ⟨[x,y,z],by simp,fun h => h ⟨x,by simp⟩ ⟨y,by simp⟩ ⟨z,by simp⟩ e d t⟩

private theorem cut_request {r : Request I} {P : I → Rel X}
    (ok : LocalRequest r) (h : Required r P) :
    ∃ xs : List X, xs.length ≤ 3 ∧ Required r (fun i => cut xs (P i)) := by
  classical
  rcases r with ⟨i,_|p⟩
  · simp [Required,Empty,Classical.not_forall] at h
    obtain ⟨x,y,e⟩ := h
    exact ⟨[x,y],by simp,fun k => k ⟨x,by simp⟩ ⟨y,by simp⟩ e⟩
  · simp [LocalRequest] at ok
    exact cut_bad ok.1 ok.2 (R := P i) h

def Background (B : I → Property → Prop) (P : I → Rel X) :=
  ∀ i p, p ≠ NTR → B i p → Holds (P i) p

def HasModel (T : Triples I L E) (B : I → Property → Prop) (rs : List (Request I)) :=
  ∃ (X : Type), FiniteCarrier X ∧ ∃ P : I → Rel X,
    Projects T P ∧ Background B P ∧ ∀ r ∈ rs, Required r P

def Small (T : Triples I L E) (B : I → Property → Prop) (r : Request I) :=
  ∃ (X : Type) (xs : List X), xs.length ≤ 3 ∧ (∀ x, x ∈ xs) ∧
    ∃ (lab : X → L) (P : I → Rel X), Background B P ∧ Required r P ∧
      ∀ i x y, P i x y → projectEdges (T i) lab (allowedEdges T lab P) x y

private theorem join_required {r : Request I} {P : I → Rel X} {Q : I → Rel Y}
    (ok : LocalRequest r) (h : Required r P ∨ Required r Q) :
    Required r (fun i => joinRel (P i) (Q i)) := by
  rcases r with ⟨i,_|p⟩
  · intro no
    exact h.elim (fun a => a (fun x y => no (.inl x) (.inl y)))
      (fun a => a (fun x y => no (.inr x) (.inr y)))
  · simp [LocalRequest] at ok
    simp [Required,join_holds,ok.2] at *
    grind

theorem certificate_iff (T : Triples I L E) (B : I → Property → Prop)
    (rs : List (Request I)) (ok : ∀ r ∈ rs, LocalRequest r) :
    HasModel T B rs ↔ ∀ r ∈ rs, Small T B r := by
  constructor
  · rintro ⟨X,_,P,⟨lab,e,h⟩,bg,req⟩ r hr
    obtain ⟨xs,n,w⟩ := cut_request (ok r hr) (req r hr)
    refine ⟨{x // x ∈ xs},xs.attach,by simpa using n,List.mem_attach _,
      fun x => lab x.val,fun i => cut xs (P i),?_,w,?_⟩
    · exact fun i p ne b => cut_holds xs ne (bg i p ne b)
    · apply (projection_cover _ _ _).mp
      refine ⟨fun x g y => e x.val g y.val,?_⟩
      intro i
      rw [← h i]
      rfl
  · intro small
    induction rs with
    | nil =>
      refine ⟨Fin 0,finite_fin 0,fun _ _ _ => False,⟨Fin.elim0,fun _ _ _ => False,?_⟩,?_,by simp⟩
      · intro i
        funext x
        exact Fin.elim0 x
      · exact fun _ p ne _ => (empty_holds (fun _ _ h => h) p).mpr ne
    | cons r rs ih =>
      obtain ⟨X,xs,_,hx,lab,P,bg,w,c⟩ := small r (by simp)
      obtain ⟨Y,⟨ys,hy⟩,Q,pq,bq,rq⟩ := ih (fun s h => ok s (by simp [h]))
        (fun s h => small s (by simp [h]))
      refine ⟨X ⊕ Y,⟨xs.map Sum.inl ++ ys.map Sum.inr,?_⟩,_,
        join_projects (P := P) ⟨lab,(projection_cover _ _ _).mpr c⟩ pq,?_,?_⟩
      · rintro (x|y) <;> simp [hx,hy]
      · intro i p ne b
        exact (join_holds _ _ _).mpr (by simp [ne,bg i p ne b,bq i p ne b])
      · intro s hs
        apply join_required (ok s hs)
        rcases List.mem_cons.mp hs with rfl|h
        · exact .inl w
        · exact .inr (rq s h)

def requirements (ids : List I) (B : I → Declaration) (Q : List I) : List (Request I) :=
  ((ids.filter (fun i => (B i).has NTR)).map fun i => (i,some TRA)) ++
    Q.map fun i => (i,none)

def declared (B : I → Declaration) (i : I) (p : Property) := (B i).has p = true

private theorem req_ok (ids : List I) (B : I → Declaration) (Q : List I) :
    ∀ r ∈ requirements ids B Q, LocalRequest r := by
  simp [requirements,LocalRequest]
  grind

private theorem requirements_spec (ids : List I) (all : ∀ i, i ∈ ids)
    (B : I → Declaration) (Q : List I) (P : I → Rel X) :
    (Background (declared B) P ∧ ∀ r ∈ requirements ids B Q, Required r P) ↔
    (∀ i, Sat (P i) (B i)) ∧ ∀ i ∈ Q, ¬ Empty (P i) := by
  simp only [requirements,List.forall_mem_append,List.forall_mem_map,List.mem_filter,
    all,true_and,Required,← ntr_iff,Background,declared,Sat]
  grind

def Feasible (T : Triples I L E) (B : I → Declaration) (Q : List I) :=
  ∃ (X : Type), FiniteCarrier X ∧ ∃ P : I → Rel X, Projects T P ∧
    (∀ i, Sat (P i) (B i)) ∧ ∀ i ∈ Q, ¬ Empty (P i)

theorem feasible_iff (T : Triples I L E) (B : I → Declaration) (Q ids : List I)
    (all : ∀ i, i ∈ ids) :
    Feasible T B Q ↔ ∀ r ∈ requirements ids B Q, Small T (declared B) r := by
  rw [← certificate_iff _ _ _ (req_ok ids B Q)]
  simp only [Feasible,HasModel,requirements_spec ids all]

/-- B already contains the premise at the selected type. -/
def SchemaImplies (T : Triples I L E) (B : I → Declaration) (i : I) (D : Declaration) :=
  ∀ (X : Type), FiniteCarrier X → ∀ P : I → Rel X, Projects T P →
    (∀ j, Sat (P j) (B j)) → Sat (P i) D

theorem impossible_conclusion (T : Triples I L E) (B : I → Declaration) (i : I)
    (D : Declaration) (t : D.has TRA = true) (n : D.has NTR = true) :
    SchemaImplies T B i D ↔ ¬ Feasible T B [] := by
  constructor
  · rintro h ⟨X,f,P,m,s,_⟩
    have d := h X f P m s
    exact (ntr_iff _).mp (d NTR n) (d TRA t)
  · intro h X f P m s
    exact (h ⟨X,f,P,m,s,by simp⟩).elim

def violationRequests (ids : List I) (B : I → Declaration) (i : I) (p : Property) :=
  if p = NTR then requirements ids B [] else (i,some p) :: requirements ids B []

def violationBackground (B : I → Declaration) (i : I) (p : Property) (j : I) (q : Property) :=
  declared B j q ∨ (p = NTR ∧ i = j ∧ q = TRA)

private theorem violation_spec (ids : List I) (all : ∀ i, i ∈ ids)
    (B : I → Declaration) (i : I) (p : Property) (P : I → Rel X) :
    (Background (violationBackground B i p) P ∧
      ∀ r ∈ violationRequests ids B i p, Required r P) ↔
    (∀ j, Sat (P j) (B j)) ∧ ¬ Holds (P i) p := by
  classical
  have h := requirements_spec ids all B [] P
  simp only [List.not_mem_nil,false_implies,implies_true,and_true] at h
  by_cases e : p = NTR
  · subst p
    simp only [violationRequests,ite_true,ntr_iff,Classical.not_not]
    rw [← h]
    unfold Background violationBackground
    grind
  · simp [violationRequests,violationBackground,Background,e,Required] at *
    grind

theorem countermodel_iff (T : Triples I L E) (B : I → Declaration) (i : I)
    (D : Declaration) (noAcc : D.has ACC = false) (ids : List I) (all : ∀ j, j ∈ ids) :
    ¬ SchemaImplies T B i D ↔ ∃ p, D.has p = true ∧
      ∀ r ∈ violationRequests ids B i p, Small T (violationBackground B i p) r := by
  classical
  have ok (p) (hp : D.has p = true) :
      ∀ r ∈ violationRequests ids B i p, LocalRequest r := by
    unfold violationRequests
    split
    · exact req_ok ids B []
    · simp only [List.forall_mem_cons]
      exact ⟨by simp [LocalRequest]; grind,req_ok ids B []⟩
  constructor
  · intro h
    simp only [SchemaImplies,Classical.not_forall] at h
    obtain ⟨X,f,P,m,s,bad⟩ := h
    simp only [Sat,Classical.not_forall] at bad
    obtain ⟨p,hp,v⟩ := bad
    exact ⟨p,hp,(certificate_iff _ _ _ (ok p hp)).mp
      ⟨X,f,P,m,(violation_spec ids all B i p P).mpr ⟨s,v⟩⟩⟩
  · rintro ⟨p,hp,h⟩ impl
    obtain ⟨X,f,P,m,b⟩ := (certificate_iff _ _ _ (ok p hp)).mpr h
    obtain ⟨s,v⟩ := (violation_spec ids all B i p P).mp b
    exact v (impl X f P m s p hp)

/-- One bit for each (type, source, target), even with shared triples. -/
def slots (ids : List I) (xs : List X) : List (I × X × X) :=
  ids.flatMap fun i => xs.flatMap fun x => xs.map fun y => (i,x,y)

private theorem flat_length {A B : Type} (xs : List A) (f : A → List B)
    (n : Nat) (h : ∀ a, (f a).length = n) : (xs.flatMap f).length = n * xs.length := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [h,ih,Nat.mul_add,Nat.add_comm]

theorem slot_bound (ids : List I) (xs : List X) (small : xs.length ≤ 3) :
    (slots ids xs).length ≤ 9 * ids.length := by
  unfold slots
  rw [flat_length _ _ (xs.length * xs.length) (by
    intro i
    exact flat_length _ _ _ (by simp))]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul small small)

noncomputable def projectionBits (ids : List I) (xs : List X) (P : I → Rel X) :=
  letI := Classical.propDecidable
  (slots ids xs).map fun t => decide (P t.1 t.2.1 t.2.2)

theorem projectionBits_injective (ids : List I) (xs : List X)
    (hi : ∀ i, i ∈ ids) (hx : ∀ x, x ∈ xs) (P Q : I → Rel X)
    (eq : projectionBits ids xs P = projectionBits ids xs Q) : P = Q := by
  classical
  unfold projectionBits at eq
  funext i x y
  have h := List.map_inj_left.mp eq (i,x,y)
    (List.mem_flatMap.mpr ⟨i,hi i,List.mem_flatMap.mpr
      ⟨x,hx x,List.mem_map.mpr ⟨y,hx y,rfl⟩⟩⟩)
  exact propext (by simpa using Bool.eq_iff_iff.mp h)

end BRC
