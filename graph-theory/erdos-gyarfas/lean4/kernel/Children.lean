import GluePaths
open SimpleGraph
open scoped Classical
namespace EG
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {I J K W : Finset V} {x a b c : V} {s t r : Row}

structure Port (G : SimpleGraph V) (I : Finset V) (x a b : V) (s : Row) : Prop
where
  toFrame : Frame G I x a b
  toModel : Model G I x a b s
  ok : OK s

theorem Port.flip (p : Port G I x a b s) : Port G I x b a s.flip :=
  ⟨p.toFrame.flip,p.toModel.flip,p.ok.flip⟩
theorem Port.swap (p : Port G I x a b s) : Port G I a x b s.swap :=
  ⟨p.toFrame.swap,p.toModel.swap,p.ok.swap⟩

theorem Port.noEdge (p : Port G I x a b s) (hn : ¬ Hit G) (e : G.Adj x a) : s = S := by
  have B := p.ok.bounds
  have h := edge_block hn p.toModel.ab.full (by simp [p.toFrame.ac,p.toFrame.out])
    (by simp [p.toFrame.bc,p.toFrame.swap.out]) e (B.1.trans B.2.1)
  unfold Clear at h
  rcases B.2.2.2.2 with u|u|u
  · exact u
  · omega
  · omega

theorem Port.avoid (p : Port G I x a b s) (q : Port G J x a b t)
    (hn : ¬ Hit G) (dis : Disjoint I J) : Avoid s.ab t.ab := by
  have P := p.ok.bounds
  have Q := q.ok.bounds
  have X := p.toFrame.out
  have A := p.toFrame.swap.out
  have Y := q.toFrame.out
  have B := q.toFrame.swap.out
  have l := p.toFrame.ac
  have w := p.toFrame.bc
  constructor
  · exact ranges_clear hn p.toModel.ab.clean q.toModel.ab.full
      (by have := p.toFrame.flip.swap.out; portsets) X (by simp [l,Y]) A (by simp [w,B])
      p.toFrame.ab P.1 (Q.1.trans Q.2.1)
  · exact ranges_clear hn p.toModel.ab.full q.toModel.ab.clean
      (by have := q.toFrame.flip.swap.out; portsets) (by simp [l,X]) Y (by simp [w,A]) B
      p.toFrame.ab (P.1.trans P.2.1) Q.1

theorem Port.equal (p : Port G I x a b s) (q : Port G J x a b t)
    (hn : ¬ Hit G) (dis : Disjoint I J) :
    (s = S ∧ t = U) ∨ (s = U ∧ t = S) :=
  equal_cases p.ok q.ok (p.avoid q hn dis) (p.flip.avoid q.flip hn dis)
    (p.swap.flip.avoid q.swap.flip hn dis)

theorem Port.apart (p : Port G I x a b s) (q : Port G J x a c t)
    (hn : ¬ Hit G) (dis : Disjoint I J) (bj : b ∉ J) (ci : c ∉ I) (bc : b ≠ c) :
    Apart s.ab t.ab := by
  have P := p.ok.bounds
  have Q := q.ok.bounds
  exact ranges_clear hn p.toModel.ab.full q.toModel.ab.full (by portsets)
    (by simp [p.toFrame.ac,p.toFrame.out]) (by simp [q.toFrame.ac,q.toFrame.out])
    (by simp [p.toFrame.bc,p.toFrame.swap.out]) (by simp [q.toFrame.bc,q.toFrame.swap.out])
    p.toFrame.ab (P.1.trans P.2.1) (Q.1.trans Q.2.1)

structure Stage (G : SimpleGraph V) (W : Finset V) (x : V) : Prop where
  free : ¬ Hit G
  fresh : x ∉ W
  deg : 3 ≤ G.degree x
  cap : (bd G (insert x W)).card ≤ 3
  child : ∀ I, Component G W I → Good G I ∧ x ∈ bd G I ∧ bd G I ⊆ insert x (bd G (insert x W))

theorem Stage.root (f : Stage G W x) (i : Component G W I) :
    ∃ a b s, Port G I x a b s := by
  obtain ⟨g,h,_⟩ := f.child I i
  obtain ⟨a,b,s,p,o,m⟩ := g.root h
  exact ⟨a,b,s,p,m,o⟩

theorem Stage.outer (f : Stage G W x) (i : Component G W I) (p : Port G I x a b s) :
    a ∈ bd G (insert x W) :=
  (Finset.mem_insert.mp ((f.child I i).2.2
    (by rw [p.toFrame.bd_eq]; simp))).resolve_left (Ne.symm p.toFrame.ab)

theorem Stage.out (f : Stage G W x) (i : Component G W I) (p : Port G I x a b s) : a ∉ W :=
  fun h => ((mem_bd G).mp (f.outer i p)).1 (Finset.mem_insert_of_mem h)

theorem Stage.separate (f : Stage G W x) (i : Component G W I) (j : Component G W J)
    (ij : I ≠ J) (p : Port G I x a b s) (q : Port G J x a c t) (bc : b ≠ c) :
    Apart s.ab t.ab :=
  p.apart q f.free (i.disjoint j ij) (fun h => f.out i p.flip (j.sub h))
    (fun h => f.out j q.flip (i.sub h)) bc

theorem Stage.frame (f : Stage G W x) (ha : a ∈ bd G (insert x W))
    (hb : b ∈ bd G (insert x W)) (hc : c ∈ bd G (insert x W))
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : Frame G (insert x W) a b c := by
  have num : ({a,b,c} : Finset V).card = 3 :=
    Finset.card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩
  refine ⟨ab,ac,bc,(Finset.eq_of_subset_of_card_le ?_ (f.cap.trans num.ge)).symm⟩
  intro v hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl <;> assumption

theorem Stage.aligned (f : Stage G W x) (i : Component G W I) (j : Component G W J) :
    ∃ a b c s t, Port G I x a b s ∧ Port G J x a c t := by
  obtain ⟨a,b,s,p⟩ := f.root i
  obtain ⟨c,d,t,q⟩ := f.root j
  by_cases ac : a = c
  · subst c; exact ⟨_,_,_,_,_,p,q⟩
  by_cases bc : b = c
  · subst c; exact ⟨_,_,_,_,_,p.flip,q⟩
  have F := f.frame (f.outer i p) (f.outer i p.flip) (f.outer j q) p.toFrame.bc ac bc
  have h := f.outer j q.flip
  rw [F.bd_eq] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|h
  · exact ⟨_,_,_,_,_,p,q.flip⟩
  · exact ⟨_,_,_,_,_,p.flip,q.flip⟩
  · exact (q.toFrame.bc h.symm).elim


theorem Apart.symm {p q : Band} (h : Apart p q) : Apart q p := by
  unfold Apart at *
  simpa only [Nat.add_comm] using h

theorem Stage.triangle (f : Stage G W x) (i : Component G W I) (j : Component G W J)
    (k : Component G W K) (ij : I ≠ J) (ik : I ≠ K) (jk : J ≠ K)
    (p : Port G I x a b s) (q : Port G J x b c t) (u : Port G K x c a r) : False := by
  have A := f.separate i j ij p.flip q (Ne.symm u.toFrame.bc)
  have B := f.separate j k jk q.flip u (Ne.symm p.toFrame.bc)
  have C := f.separate k i ik.symm u.flip p (Ne.symm q.toFrame.bc)
  have hs := eligible_small (eligible p.ok u.flip.ok C.symm) (eligible p.flip.ok q.ok A)
  have ht := eligible_small (eligible q.ok p.flip.ok A.symm) (eligible q.flip.ok u.ok B)
  have hr := eligible_small (eligible u.ok q.flip.ok B.symm) (eligible u.flip.ok p.ok C)
  obtain ⟨lo,hi⟩ := parity hs ht hr A B C
  have l : s.bc.lo ≤ s.bc.clean := p.swap.flip.ok.bounds.1
  have m : t.bc.lo ≤ t.bc.clean := q.swap.flip.ok.bounds.1
  have n : r.bc.lo ≤ r.bc.clean := u.swap.flip.ok.bounds.1
  have P := p.toModel.bc.clean.add q.toModel.bc.clean (i.disjoint j ij)
    p.toFrame.flip.swap.out q.toFrame.swap.out (Finset.Subset.refl _) l m
  have dis : Disjoint (insert b (I ∪ J)) K := by
    have d := i.disjoint k ik
    have e := j.disjoint k jk
    have h : b ∉ K := fun v => f.out j q (k.sub v)
    portsets
  have ai := p.toFrame.swap.out
  have aj : a ∉ J := fun v => f.out i p (j.sub v)
  have ci : c ∉ I := fun v => f.out j q.flip (i.sub v)
  have cj := q.toFrame.flip.swap.out
  have h := (ranges_clear f.free P u.toModel.bc.clean.rev dis
    (by simp [p.toFrame.bc,ai,aj]) u.toFrame.flip.swap.out
    (by simp [Ne.symm q.toFrame.bc,ci,cj]) u.toFrame.swap.out
    (Ne.symm u.toFrame.bc) (Nat.add_le_add l m) n).2.1
  omega

theorem Good.atFrame (h : Good G I) (F : Frame G I x a b) :
    ∃ s, Port G I x a b s := by
  obtain ⟨c,d,s,p,o,m⟩ := h.root (x := x) (by rw [F.bd_eq]; simp)
  have u : c ∈ ({x,a,b} : Finset V) := by rw [← F.bd_eq,p.bd_eq]; simp
  have v : d ∈ ({x,a,b} : Finset V) := by rw [← F.bd_eq,p.bd_eq]; simp
  have cd := p.bc
  simp only [Finset.mem_insert,Finset.mem_singleton,Ne.symm p.ab,Ne.symm p.ac,false_or] at u v
  rcases u with rfl|rfl <;> rcases v with rfl|rfl
  · contradiction
  · exact ⟨_,F,m,o⟩
  · exact ⟨_,F,m.flip,o.flip⟩
  · contradiction

theorem Stage.noEqual (f : Stage G W x) (i : Component G W I) (j : Component G W J)
    (k : Component G W K) (ij : I ≠ J) (ik : I ≠ K) (jk : J ≠ K) :
    bd G I ≠ bd G J := by
  intro eq
  obtain ⟨a,b,c,s,r,p,u⟩ := f.aligned i k
  obtain ⟨t,q⟩ := (f.child J j).1.atFrame
    (show Frame G J x a b from {p.toFrame with bd_eq := eq.symm.trans p.toFrame.bd_eq})
  have e := p.equal q f.free (i.disjoint j ij)
  by_cases cb : c = b
  · subst c
    have d := p.equal u f.free (i.disjoint k ik)
    have g := q.equal u f.free (j.disjoint k jk)
    have : S ≠ U := by decide
    grind
  · have l := f.separate k i ik.symm u p cb
    have m := f.separate k j jk.symm u q cb
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact disagree u.ok l m
    · exact disagree u.ok m l


theorem Stage.noThree (f : Stage G W x) (i : Component G W I) (j : Component G W J)
    (k : Component G W K) (ij : I ≠ J) (ik : I ≠ K) (jk : J ≠ K) : False := by
  have ni := f.noEqual i j k ij ik jk
  have nj := f.noEqual i k j ik ij jk.symm
  have nk := f.noEqual j k i jk ij.symm ik.symm
  obtain ⟨a,b,c,s,t,p,q⟩ := f.aligned i j
  have bc : b ≠ c := by
    intro e
    subst c
    exact ni (p.toFrame.bd_eq.trans q.toFrame.bd_eq.symm)
  have F := f.frame (f.outer i p) (f.outer i p.flip) (f.outer j q.flip)
    p.toFrame.bc q.toFrame.bc bc
  obtain ⟨d,e,r,u⟩ := f.root k
  have md := f.outer k u
  have me := f.outer k u.flip
  rw [F.bd_eq] at md me
  have de := u.toFrame.bc
  rw [p.toFrame.bd_eq,u.toFrame.bd_eq] at nj
  rw [q.toFrame.bd_eq,u.toFrame.bd_eq] at nk
  have db : bd G K = {x,b,c} := by
    rw [u.toFrame.bd_eq]
    simp only [Finset.mem_insert,Finset.mem_singleton] at md me
    have sw : ∀ u v : V, ({x,u,v} : Finset V) = {x,v,u} := fun u v => by rw [Finset.pair_comm]
    rcases md with rfl|rfl|rfl <;> rcases me with rfl|rfl|rfl <;>
      first | contradiction | rfl | exact (nj (sw _ _)).elim
            | exact (nk (sw _ _)).elim | rw [Finset.pair_comm]
  obtain ⟨_,v⟩ := (f.child K k).1.atFrame
    (show Frame G K x b c from ⟨p.toFrame.ac,q.toFrame.ac,bc,db⟩)
  exact f.triangle i k j ik ij jk.symm p v q.flip

theorem Stage.split (f : Stage G W x) :
    W = ∅ ∨ Component G W W ∨
    ∃ I J, Component G W I ∧ Component G W J ∧ I ≠ J ∧ W = I ∪ J := by
  by_cases h : W = ∅
  · exact .inl h
  right
  obtain ⟨a,ha⟩ := Finset.ne_empty_iff_nonempty.mp h
  obtain ⟨I,i,_⟩ := component_exists G ha
  by_cases eq : W ⊆ I
  · exact .inl (Finset.Subset.antisymm eq i.sub ▸ i)
  obtain ⟨b,hb,bi⟩ := Finset.not_subset.mp eq
  obtain ⟨J,j,bj⟩ := component_exists G hb
  have ij : I ≠ J := by rintro rfl; contradiction
  refine .inr ⟨I,J,i,j,ij,Finset.Subset.antisymm ?_ (Finset.union_subset i.sub j.sub)⟩
  intro c hc
  obtain ⟨K,k,ck⟩ := component_exists G hc
  by_cases ik : I = K
  · subst K; exact Finset.mem_union_left _ ck
  by_cases jk : J = K
  · subst K; exact Finset.mem_union_right _ ck
  exact (f.noThree i j k ij ik jk).elim

end EG
