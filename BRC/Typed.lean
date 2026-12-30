import BRC.Implication

namespace BRC
open Property

variable {L X Y : Type}

def MapsTo (R : Rel X) (H : Rel L) : Prop :=
  ∃ f : X → L, ∀ x y, R x y → H (f x) (f y)

def Realizes (H : Rel L) (p : Flags) : Prop :=
  ∃ (X : Type), FiniteCarrier X ∧ ∃ R : Rel X, MapsTo R H ∧ profile R = p

def TypeImplies (H : Rel L) (C D : Declaration) : Prop :=
  ∀ (X : Type), FiniteCarrier X → ∀ R : Rel X, MapsTo R H → Sat R C → Sat R D

def joinRel (R : Rel X) (S : Rel Y) : Rel (X ⊕ Y)
  | .inl x, .inl y => R x y
  | .inr x, .inr y => S x y
  | _, _ => False

private theorem joinWalk {R : Rel X} {S : Rel Y} {a b : X ⊕ Y}
    (h : Walk (joinRel R S) a b) : joinRel (Walk R) (Walk S) a b := by
  induction h with
  | @edge y e =>
    cases a <;> cases y <;> simp [joinRel] at * <;> exact .edge e
  | @tail y z _ e ih =>
    cases a <;> cases y <;> cases z <;> simp [joinRel] at * <;> exact .tail ih e

theorem walk_map {R : Rel X} {S : Rel Y} (f : X → Y)
    (h : ∀ a b, R a b → S (f a) (f b)) {x y} (w : Walk R x y) : Walk S (f x) (f y) := by
  induction w with
  | edge e => exact .edge (h _ _ e)
  | tail _ e ih => exact .tail ih (h _ _ e)

theorem join_holds (R : Rel X) (S : Rel Y) (p : Property) :
    Holds (joinRel R S) p ↔ if p = NTR then Holds R p ∨ Holds S p
    else Holds R p ∧ Holds S p := by
  cases p
  case ACC =>
    simp only [Holds, reduceCtorEq, ↓reduceIte]
    constructor
    · intro h
      exact ⟨fun x w => h (.inl x) (walk_map Sum.inl (fun _ _ e => e) w),
             fun x w => h (.inr x) (walk_map Sum.inr (fun _ _ e => e) w)⟩
    · rintro ⟨h,k⟩ (x|x) w
      · exact h x (joinWalk w)
      · exact k x (joinWalk w)
  all_goals simp [Holds, Active, Sum.forall, Sum.exists, joinRel]

def combine (a b : Flags) : Flags :=
  Flags.ofMembership fun p => if p = NTR then a.has p || b.has p else a.has p && b.has p

theorem Realizes.join {H : Rel L} {a b : Flags} (ha : Realizes H a)
    (hb : Realizes H b) : Realizes H (combine a b) := by
  obtain ⟨X, ⟨xs,hx⟩, R, ⟨f,hf⟩, rfl⟩ := ha
  obtain ⟨Y, ⟨ys,hy⟩, S, ⟨g,hg⟩, rfl⟩ := hb
  refine ⟨X ⊕ Y, ⟨xs.map Sum.inl ++ ys.map Sum.inr, ?_⟩, joinRel R S,
    ⟨Sum.elim f g, ?_⟩, ?_⟩
  · rintro (x|y) <;> simp [hx,hy]
  · rintro (x|x) (y|y) e
    · exact hf x y e
    · contradiction
    · contradiction
    · exact hg x y e
  · apply Flags.ext_has
    intro p
    apply Bool.eq_iff_iff.mpr
    rw [combine, Flags.has_ofMembership, profile_has, join_holds]
    split <;> simp [profile_has]

/-- A three-layer lift turns even a reciprocal pair into a cycle
without reverse pairs or shortcuts. -/
private def lift3 (H : Rel L) : Rel (L × Fin 3) :=
  fun x y => H x.1 y.1 ∧ y.2 = x.2 + 1

private theorem lift_walk {H : Rel L} {x y} (w : Walk H x y) :
    ∃ d : Fin 3, ∀ i, Walk (lift3 H) (x,i) (y,i+d) := by
  induction w with
  | edge e => exact ⟨1, fun _ => .edge ⟨e,rfl⟩⟩
  | tail _ e ih =>
    obtain ⟨d,h⟩ := ih
    exact ⟨d+1, fun i => .tail (h i) ⟨e, (by decide : ∀ i d : Fin 3, i+(d+1)=i+d+1) i d⟩⟩

private abbrev cycP : Flags := ⟨false,false,false,true,true,true,false,true,true⟩

private theorem cycle_profile {H : Rel L} (fin : FiniteCarrier L)
    (c : ¬ Holds H ACC) : Realizes H cycP := by
  classical
  obtain ⟨xs,hx⟩ := fin
  have f : FiniteCarrier (L × Fin 3) := by
    refine ⟨xs.flatMap (fun x => (List.finRange 3).map (fun i => (x,i))), ?_⟩
    rintro ⟨x,i⟩
    exact List.mem_flatMap.mpr ⟨x,hx x,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩⟩
  refine ⟨_,f,lift3 H,⟨Prod.fst, fun _ _ e => e.1⟩,?_⟩
  have bad : ¬ Holds (lift3 H) ACC := by
    obtain ⟨x,w⟩ := Classical.not_forall.mp c
    obtain ⟨d,h⟩ := lift_walk (Classical.byContradiction w)
    have t := ((h 0).trans (h (0+d))).trans (h (0+d+d))
    rw [show (0:Fin 3)+d+d+d=0 from (by decide : ∀ i : Fin 3, 0+i+i+i=0) d] at t
    exact fun a => a _ t
  have a : Holds (lift3 H) ASM := by
    rintro ⟨x,i⟩ ⟨y,j⟩ ⟨_,h⟩ ⟨_,k⟩
    exact (by decide : ∀ i j : Fin 3, j=i+1 → i=j+1 → False) i j h k
  have b : Holds (lift3 H) ANT := by
    rintro ⟨x,i⟩ ⟨y,j⟩ ⟨z,k⟩ ⟨_,u⟩ ⟨_,v⟩ ⟨_,w⟩
    exact (by decide : ∀ i j k : Fin 3, j=i+1 → k=j+1 → k=i+1 → False) i j k u v w
  obtain ⟨ir,an⟩ := (asm_iff _).mp a
  have nt : ¬ Holds (lift3 H) TRA := fun t => bad (tra_irf_acc t ir)
  have ns : ¬ Holds (lift3 H) SYM := fun s => nt (sym_ans_tra s an)
  have nr : ¬ Holds (lift3 H) REF := fun r =>
    nt ((empty_holds (ref_irf_empty.mp ⟨r,ir⟩) TRA).mpr (by decide))
  apply Flags.ext_has
  intro p
  apply Bool.eq_iff_iff.mpr
  rw [profile_has]
  cases p <;> simp [Flags.has,ntr_iff,a,b,bad,ir,an,nt,ns,nr]

def Fits (H : Rel L) (p : Flags) : Prop :=
  p = emptyProfile ∨ (∃ x, H x x) ∨
    (p.irf = true ∧ (∃ x y, H x y) ∧
     (p.ans = false → ∃ x y, H x y ∧ H y x) ∧
     (p.acc = false → ¬ Holds H ACC) ∧
     (p.ntr = true → ∃ x y z, H x y ∧ H y z) ∧
     (p.ant = false → ∃ x y z, H x y ∧ H y z ∧ H x z ∧
       (p.sym = true → H y x ∧ H z y ∧ H z x)))

theorem typed_necessary {H : Rel L} {p} (r : Realizes H p) : p ∈ profiles ∧ Fits H p := by
  classical
  obtain ⟨X,_,R,⟨f,h⟩,rfl⟩ := r
  refine ⟨profile_mem R,?_⟩
  by_cases e : Empty R
  · exact .inl (profile_empty e)
  by_cases l : ∃ x, H x x
  · exact .inr (.inl l)
  have ir : Holds R IRF := fun x a => l ⟨_,h x x a⟩
  simp [Empty,Classical.not_forall] at e
  obtain ⟨x,y,a⟩ := e
  refine .inr (.inr ⟨(profile_has R IRF).mpr ir, ⟨_,_,h x y a⟩,?_,?_,?_,?_⟩)
  · intro no
    have n : ¬ Holds R ANS := fun t => Bool.noConfusion (no.symm.trans ((profile_has R ANS).mpr t))
    simp [Holds,Classical.not_forall] at n
    obtain ⟨i,j,u,v,_⟩ := n
    exact ⟨_,_,h i j u,h j i v⟩
  · intro no ac
    have t : Holds R ACC := fun i w => ac _ (walk_map f h w)
    exact Bool.noConfusion (no.symm.trans ((profile_has R ACC).mpr t))
  · intro nt
    obtain ⟨i,j,k,u,v,_⟩ := (profile_has R NTR).mp nt
    exact ⟨_,_,_,h i j u,h j k v⟩
  · intro no
    have n : ¬ Holds R ANT := fun t => Bool.noConfusion (no.symm.trans ((profile_has R ANT).mpr t))
    simp [Holds,Classical.not_forall] at n
    obtain ⟨i,j,u,k,v,w⟩ := n
    refine ⟨_,_,_,h i j u,h j k v,h i k w,fun s => ?_⟩
    have t := (profile_has R SYM).mp s
    exact ⟨h j i (t _ _ u),h k j (t _ _ v),h k i (t _ _ w)⟩

private theorem pattern {H : Rel L} (p : Flags) (es : Pairs)
    (row : (p,es) ∈ witnesses) (f : Fin 4 → L)
    (ok : ∀ e ∈ es, H (f e.1) (f e.2)) : Realizes H p := by
  refine ⟨_,finite_fin 4,_,⟨f,?_⟩,witness_profile row⟩
  intro i j h
  exact ok (i,j) (by simpa [asRel,pairEdges] using h)

private def lab (x y z : L) (i : Fin 4) := if i=0 then x else if i=1 then y else z

private abbrev arcP : Flags := ⟨false,false,true,true,true,true,true,false,true⟩
private abbrev pairP : Flags := ⟨false,true,false,true,false,false,false,true,true⟩
private abbrev triP : Flags := ⟨false,false,true,true,true,true,true,false,false⟩
private abbrev pathP : Flags := ⟨false,false,false,true,true,true,true,true,true⟩

theorem typed_sufficient {H : Rel L} (fin : FiniteCarrier L) {p}
    (mem : p ∈ profiles) (fit : Fits H p) : Realizes H p := by
  rcases fit with rfl|⟨l,h⟩|⟨ir,⟨x,y,a⟩,rev,cyc,path,tri⟩
  · exact ⟨Fin 0,finite_fin 0,fun _ _ => False,⟨Fin.elim0,fun _ _ h => h.elim⟩,
      profile_empty (fun _ _ h => h)⟩
  · obtain ⟨R,r⟩ := profile_realized_fin4.mp mem
    exact ⟨_,finite_fin 4,R,⟨fun _ => l,fun _ _ _ => h⟩,r⟩
  have one : Realizes H arcP :=
    pattern _ [(1,0)] (by decide) (lab y x x) (by simp [lab,a])
  have two (h : p.ans = false) : Realizes H pairP := by
    obtain ⟨i,j,u,v⟩ := rev h
    exact pattern _ [(0,1),(1,0)] (by decide) (lab i j i) (by simp [lab,u,v])
  have three (h : p.ant = false) : Realizes H triP := by
    obtain ⟨i,j,k,u,v,w,_⟩ := tri h
    exact pattern _ [(1,0),(2,0),(2,1)] (by decide) (lab k j i) (by simp [lab,u,v,w])
  have chain (h : p.ntr = true) : Realizes H pathP := by
    obtain ⟨i,j,k,u,v⟩ := path h
    exact pattern _ [(1,2),(2,0)] (by decide) (lab k i j) (by simp [lab,u,v])
  have full (h : p.ant = false) (s : p.sym = true) :
      Realizes H ⟨false,true,false,true,false,false,false,true,false⟩ := by
    obtain ⟨i,j,k,u,v,w,b⟩ := tri h
    obtain ⟨r,t,m⟩ := b s
    exact pattern _ [(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)] (by decide)
      (lab i j k) (by simp [lab,u,v,w,r,t,m])
  have loop (h : p.acc = false) := cycle_profile fin (cyc h)
  simp [profiles,witnesses] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try contradiction
  all_goals try exact one
  all_goals try exact two rfl
  all_goals try exact three rfl
  all_goals try exact chain rfl
  all_goals try exact full rfl rfl
  all_goals try exact loop rfl
  all_goals try exact (two rfl).join one
  all_goals try exact (two rfl).join (three rfl)
  all_goals try exact (loop rfl).join (three rfl)
  all_goals try exact (chain rfl).join (three rfl)
  exact ⟨Fin 0,finite_fin 0,fun _ _ => False,⟨Fin.elim0,fun _ _ h => h.elim⟩,
      profile_empty (fun _ _ h => h)⟩

theorem typed_implication {H : Rel L} (fin : FiniteCarrier L) (C D : Declaration) :
    TypeImplies H C D ↔ ∀ p ∈ profiles, Fits H p → accepts C p = true → accepts D p = true := by
  constructor
  · intro h p mem fit c
    obtain ⟨X,f,R,m,rfl⟩ := typed_sufficient fin mem fit
    exact accepts_correct.mpr (h X f R m (accepts_correct.mp c))
  · intro h X f R m c
    have t := typed_necessary (H := H) (p := profile R) ⟨X,f,R,m,rfl⟩
    exact accepts_correct.mp (h _ t.1 t.2 (accepts_correct.mpr c))

def fitsDec {n} (e : Edges (Fin n)) (p : Flags) : Decidable (Fits (asRel e) p) := by
  letI : Decidable (Holds (asRel e) ACC) := decidable_of_iff _ (finEvaluate_correct e ACC)
  unfold Fits
  letI : DecidableRel (asRel e) := fun x y => inferInstanceAs (Decidable (e x y = true))
  infer_instance

def typedCheck {n} (e : Edges (Fin n)) (C D : Declaration) : Bool :=
  profiles.all fun p => !@decide _ (fitsDec e p) || !accepts C p || accepts D p

theorem typedCheck_correct {n} (e : Edges (Fin n)) (C D : Declaration) :
    typedCheck e C D = true ↔ TypeImplies (asRel e) C D := by
  rw [typed_implication (finite_fin _)]
  simp only [typedCheck,List.all_eq_true,Bool.or_eq_true_iff,Bool.not_eq_true',decide_eq_false_iff_not]
  grind

/-- A directed ring with k exact labels. -/
def ringLabels (k : Nat) : Rel (Fin k) := fun x y =>
  x.val + 1 = y.val ∨ (x.val + 1 = k ∧ y.val = 0)

theorem ring_realized (k : Nat) (pk : 0 < k) :
    MapsTo (ringLabels k) (ringLabels k) ∧ ¬ Holds (ringLabels k) ACC := by
  refine ⟨⟨id,fun _ _ h => h⟩,?_⟩
  let z : Fin k := ⟨0,pk⟩
  have path (i : Nat) (hi : i < k) (pos : 0 < i) : Walk (ringLabels k) z ⟨i,hi⟩ := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases h : i = 0
      · exact .edge (.inl (by simp [z,h]))
      exact .tail (ih (by omega) (by omega)) (.inl rfl)
  intro ac
  apply ac z
  by_cases h : k = 1
  · exact .edge (.inr ⟨by simp [z,h],rfl⟩)
  exact .tail (path (k-1) (by omega) (by omega)) (.inr ⟨by simp; omega,rfl⟩)

theorem ring_lower_bound {k : Nat} {R : Rel X} (m : MapsTo R (ringLabels k))
    (bad : ¬ Holds R ACC) (xs : List X) (cover : ∀ x, x ∈ xs) : k ≤ xs.length := by
  classical
  obtain ⟨lab,f⟩ := m
  have sub : List.finRange k ⊆ xs.map lab := by
    intro i _
    by_cases h : i ∈ xs.map lab
    · exact h
    have miss (x : X) : (lab x).val ≠ i.val :=
      fun eq => h (List.mem_map.mpr ⟨x,cover x,Fin.ext eq⟩)
    let rank (x : X) := if (lab x).val < i.val then (lab x).val + k else (lab x).val
    have step {x y} (e : R x y) : rank x < rank y := by
      have t := f x y e
      have := miss y
      unfold ringLabels at t
      unfold rank
      split <;> split <;> omega
    have inc {x y} (w : Walk R x y) : rank x < rank y := by
      induction w with
      | edge e => exact step e
      | tail _ e ih => exact Nat.lt_trans ih (step e)
    exact (bad (fun _ w => Nat.lt_irrefl _ (inc w))).elim
  simpa using (List.nodup_finRange k).length_le_of_subset sub

end BRC
