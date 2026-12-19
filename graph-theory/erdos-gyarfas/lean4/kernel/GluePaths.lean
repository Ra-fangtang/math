import Compatibility
open SimpleGraph
namespace EG
open scoped Classical
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {I J K : Finset V}
  {x a b c : V} {i j l h u v : ℕ}

omit [DecidableEq V] in
theorem RangeP.narrow (p : RangeP G I a b l h) (lo : l ≤ u) (hi : v ≤ h) :
    RangeP G I a b u v := p.sub (Finset.Subset.refl _) lo hi

macro "portsets" : tactic => `(tactic|
  ((try simp only [Finset.disjoint_left, Finset.subset_iff, Finset.mem_insert, Finset.notMem_empty,
    Finset.mem_union] at *); grind))
macro "rjoin " p:term:max " then " q:term:max : tactic => `(tactic|
  (refine RangeP.narrow (RangeP.add $p $q ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ <;>
    first | omega | (simp [s2,S]; done) | portsets))
macro "rsub " p:term:max : tactic => `(tactic|
  (refine RangeP.sub $p ?_ ?_ ?_ <;> first | omega | (simp [s2,S]; done) | portsets))

theorem Xpair (dis : Disjoint I J) (xi : x ∉ I) (xj : x ∉ J)
    (p : RangeP G I a b 2 2) (q : RangeP G J a b 3 4)
    (p' : RangeP G I a x 2 2) (q' : RangeP G J x b 3 4) :
    Paths G (I ∪ J) a b x (xp 0) := by
  have clean : RangeP G (I ∪ J) a b 2 4 :=
    (p.sub Finset.subset_union_left le_rfl le_rfl).merge
      (q.sub Finset.subset_union_right le_rfl le_rfl) (by decide)
  exact ⟨(clean.sub (Finset.subset_insert ..) le_rfl le_rfl).merge
    (p'.add q' dis xi xj (Finset.Subset.refl _) (by decide) (by decide)) (by decide),clean⟩

theorem makeX (dis : Disjoint I J) (xi : x ∉ I) (xj : x ∉ J)
    (ai : a ∉ I) (aj : a ∉ J) (bi : b ∉ I) (bj : b ∉ J)
    (m : Model G I x a b S) (n : Model G J x a b U) :
    Model G (I ∪ J) x a b (X 0 0 0) := by
  exact ⟨by rw [load_union G x dis,m.da,n.da]; rfl,
    by rw [load_union G a dis,m.db,n.db]; rfl,
    by rw [load_union G b dis,m.dc,n.dc]; rfl,
    Xpair dis bi bj m.ab.clean n.ab.clean m.ac.clean n.bc.clean.rev,
    Xpair dis ai aj m.ac.clean n.ac.clean m.ab.clean n.bc.clean,
    Xpair dis xi xj m.bc.clean n.bc.clean m.ab.clean.rev n.ac.clean,
    by rw [Finset.card_union_of_disjoint dis,m.size,n.size]; rfl⟩

/-- Strong half of Y. For i=0 the extra edge x-b completes the triangle. -/
structure StrongSide (G : SimpleGraph V) (I : Finset V) (x a b : V) (i : ℕ) : Prop where
  bit : i ≤ 1
  ax : RangeP G (insert b I) a x 2 3
  ax' : RangeP G I a x 2 (2+i)
  ab : RangeP G (insert x I) a b (2+i) (3+i)
  xb : RangeP G I x b (1+i) (2+i)
  size : I.card = 1+i

structure WeakSide (G : SimpleGraph V) (J : Finset V) (x a c : V) (j : ℕ) : Prop where
  bit : j ≤ 1
  ax : RangeP G (insert c J) a x 3 4
  ax' : RangeP G J a x 3 (3+j)
  ac : RangeP G J a c (2+j) (3+j)
  xc : RangeP G J x c (2+j) (3+j)
  size : J.card = 2+j

theorem strongStar (xi : x ∉ I) (bi : b ∉ I)
    (m : Model G I x a b S) (e : G.Adj x b) : StrongSide G I x a b 0 := by
  have p : RangeP G (insert b I) a x 3 3 := by rjoin (m.bc.clean) then (edge e.symm)
  have q : RangeP G (insert x I) a b 3 3 := by rjoin (m.ab.clean.rev) then (edge e)
  exact ⟨by decide,m.ab.full.rev.merge p (by decide),m.ab.clean.rev,
    m.bc.full.merge q (by decide), ((edge e).sub (Finset.empty_subset _) le_rfl le_rfl).merge
      m.ac.clean (by decide),m.size⟩

theorem strongT (m : Model G I x a b Ta) : StrongSide G I x a b 1 :=
  ⟨le_rfl,m.ab.full.rev,m.ab.clean.rev,m.bc.full,m.ac.clean,m.size⟩
theorem weakT (m : Model G J x a c Tc) : WeakSide G J x a c 0 :=
  ⟨by decide,m.ab.full.rev,m.ab.clean.rev,m.bc.clean,m.ac.clean,m.size⟩
theorem weakU (m : Model G J x a c U) : WeakSide G J x a c 1 :=
  ⟨le_rfl,m.ab.full.rev,m.ab.clean.rev,m.bc.clean,m.ac.clean,m.size⟩

set_option maxHeartbeats 1500000 in
theorem makeY (dis : Disjoint I J) (xi : x ∉ I) (xj : x ∉ J) (ai : a ∉ I) (aj : a ∉ J)
    (bj : b ∉ J) (ci : c ∉ I) (xb : x ≠ b) (xc : x ≠ c) (xa : x ≠ a)
    (p : StrongSide G I x a b i) (q : WeakSide G J x a c j)
    (da : load G (insert x (I ∪ J)) a = 2)
    (db : load G (insert x (I ∪ J)) b = 2-i)
    (dc : load G (insert x (I ∪ J)) c = 2-j) :
    Model G (insert x (I ∪ J)) a b c (Ya 0 i j) := by
  have hi := p.bit
  have hj := q.bit
  refine ⟨da,db,dc,?_,?_,?_,?_⟩
  case refine_4 =>
    rw [Finset.card_insert_of_notMem (by simp [xi,xj]),Finset.card_union_of_disjoint dis,p.size,q.size]
    simp only [Ya]
    omega
  · have A : RangeP G (insert x (I ∪ J)) a b (2+i) (3+i) := by rsub (p.ab)
    have B : RangeP G (insert x (I ∪ J)) a b (4+i) (5+i+j) := by rjoin (q.ax') then (p.xb)
    have C : RangeP G (insert c (insert x (I ∪ J))) a b (4+i) (6+i) := by rjoin (q.ax) then (p.xb)
    exact ⟨((A.sub (Finset.subset_insert ..) le_rfl le_rfl).merge C (by omega)).narrow
      (by simp [Ya,yp]) (by simp [Ya,yp]),(A.merge B (by omega)).narrow
      (by simp [Ya,yp]) (by simp [Ya,yp])⟩
  · have A : RangeP G (insert x (I ∪ J)) a c (2+j) (3+j) := by rsub (q.ac)
    have B : RangeP G (insert x (I ∪ J)) a c (4+j) (5+j+i) := by rjoin (p.ax') then (q.xc)
    have C : RangeP G (insert b (insert x (I ∪ J))) a c (4+j) (6+j) := by rjoin (p.ax) then (q.xc)
    exact ⟨((A.sub (Finset.subset_insert ..) le_rfl le_rfl).merge C (by omega)).narrow
      (by simp [Ya,yp]) (by simp [Ya,yp]),(A.merge B (by omega)).narrow
      (by simp [Ya,yp]) (by simp [Ya,yp])⟩
  · have A : RangeP G (insert x (I ∪ J)) b c (3+(i+j)) (5+(i+j)) := by rjoin (p.xb.rev) then (q.xc)
    have B : RangeP G (insert a (insert x (I ∪ J))) b c (4+(i+j)) (6+(i+j)) := by
      rjoin (p.ab.rev) then (q.ac)
    exact ⟨(A.sub (Finset.subset_insert ..) le_rfl le_rfl).merge B (by omega), A⟩

end EG
namespace EG
open SimpleGraph
open scoped Classical
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {I J K : Finset V}
  {x a b c : V} {i j : ℕ} {s : Row}

set_option maxHeartbeats 2000000 in
theorem makeZ (dis : Disjoint I J) (xi : x ∉ I) (xj : x ∉ J) (ai : a ∉ I) (aj : a ∉ J)
    (bj : b ∉ J) (ci : c ∉ I) (xb : x ≠ b) (xc : x ≠ c) (xa : x ≠ a)
    (hi : i ≤ 1) (hj : j ≤ 1)
    (p : Model G I x a b (Yc 0 1 i)) (q : Model G J x a c (Yc 1 1 j))
    (da : load G (insert x (I ∪ J)) a = 2)
    (db : load G (insert x (I ∪ J)) b = 2-i)
    (dc : load G (insert x (I ∪ J)) c = 2-j) :
    Model G (insert x (I ∪ J)) a b c (Z 0 i j) := by
  have P := p.ac.clean
  have Q := q.ac.clean
  have R := p.bc.full
  have T := q.bc.full
  have W := q.bc.clean
  have H := p.ab.full.rev
  have L := p.ab.clean.rev
  have M := q.ab.full.rev
  have N := q.ab.clean.rev
  simp only [Yc,yp,yt,Nat.zero_add,Nat.add_zero] at P Q R T W H L M N
  refine ⟨da,db,dc,?_,?_,?_,?_⟩
  case refine_4 =>
    rw [Finset.card_insert_of_notMem (by simp [xi,xj]),Finset.card_union_of_disjoint dis,p.size,q.size]
    simp only [Yc,Z]
    omega
  · have A : RangeP G (insert x (I ∪ J)) a b (5+i) (7+i) := by rsub R
    have B : RangeP G (insert x (I ∪ J)) a b (7+i) (13+i) := by rjoin N then P
    have C : RangeP G (insert c (insert x (I ∪ J))) a b (7+i) (14+i) := by rjoin M then P
    simp only [Z,zp,Nat.zero_add]
    exact ⟨(A.sub (Finset.subset_insert ..) le_rfl le_rfl).merge C (by omega),A.merge B (by omega)⟩
  · have A : RangeP G (insert x (I ∪ J)) a c (5+j) (7+j) := by rsub T
    have B : RangeP G (insert x (I ∪ J)) a c (7+j) (13+j) := by rjoin L then Q
    have C : RangeP G (insert b (insert x (I ∪ J))) a c (7+j) (14+j) := by rjoin H then Q
    simp only [Z,zp,Nat.zero_add]
    exact ⟨(A.sub (Finset.subset_insert ..) le_rfl le_rfl).merge C (by omega),A.merge B (by omega)⟩
  · have A : RangeP G (insert x (I ∪ J)) b c (5+(i+j)) (13+(i+j)) := by rjoin (P.rev) then Q
    have B : RangeP G (insert a (insert x (I ∪ J))) b c (6+(i+j)) (14+(i+j)) := by
      rjoin (R.rev) then W
    exact ⟨(A.sub (Finset.subset_insert ..) le_rfl le_rfl).merge B (by omega),A⟩

def Band.inc (p : Band) : Band := ⟨1+p.lo,1+p.hi,1+p.clean⟩
def raiseRow (s : Row) : Row :=
  ⟨1,s.e,s.f,s.ab.inc,s.ac.inc,⟨s.bc.lo,s.bc.hi,s.bc.hi⟩,s.n+1⟩

theorem raisePair {t : Band} (e : G.Adj c x) (xi : x ∉ I) (xb : x ≠ b)
    (p : Paths G I x a b t) (lo : t.lo ≤ t.clean) (hi : t.clean ≤ t.hi) :
    Paths G (insert x I) c a b t.inc := by
  simp only [Band.inc]
  constructor
  · rjoin (edge e) then (p.full)
  · rjoin (edge e) then (p.clean)

theorem raiseModel (e : G.Adj c x) (xi : x ∉ I) (xa : x ≠ a) (xb : x ≠ b)
    (noa : ¬G.Adj x a) (nob : ¬G.Adj x b) (zero : load G I c = 0)
    (p : Model G I x a b s) (h : OK s ∨ s = X 0 0 0) :
    Model G (insert x I) c a b (raiseRow s) := by
  have h1 : s.ab.lo ≤ s.ab.clean ∧ s.ab.clean ≤ s.ab.hi ∧
            s.ac.lo ≤ s.ac.clean ∧ s.ac.clean ≤ s.ac.hi := by
    rcases h with h|rfl
    · exact ⟨h.bounds.1,h.bounds.2.1,h.flip.bounds.1,h.flip.bounds.2.1⟩
    · decide
  exact ⟨by rw [load_add _ e xi,zero]; rfl,
    by rw [load_skip _ (fun t => noa (Adj.symm t))]; exact p.db,
    by rw [load_skip _ (fun t => nob (Adj.symm t))]; exact p.dc,
    raisePair e xi xb p.ab h1.1 h1.2.1,raisePair e xi xa p.ac h1.2.2.1 h1.2.2.2,
    ⟨p.bc.full.sub (Finset.subset_insert ..) le_rfl le_rfl,p.bc.full⟩,by rw [Finset.card_insert_of_notMem xi,p.size]; rfl⟩

def Covers (p q : Band) : Prop := p.lo ≤ q.lo ∧ q.hi ≤ p.hi ∧ q.clean ≤ p.clean
def Refines (s t : Row) : Prop := s.d = t.d ∧ s.e = t.e ∧ s.f = t.f ∧
  Covers s.ab t.ab ∧ Covers s.ac t.ac ∧ Covers s.bc t.bc ∧ s.n = t.n

theorem Paths.relax {p q : Band} (h : Paths G I x a b p) (f : Covers p q) :
    Paths G I x a b q := ⟨h.full.narrow f.1 f.2.1,h.clean.narrow f.1 f.2.2⟩

theorem Model.relax {t : Row} (h : Model G I x a b s) (f : Refines s t) :
    Model G I x a b t :=
  ⟨h.da.trans f.1,h.db.trans f.2.1,h.dc.trans f.2.2.1,h.ab.relax f.2.2.2.1,
    h.ac.relax f.2.2.2.2.1,h.bc.relax f.2.2.2.2.2.1,h.size.trans f.2.2.2.2.2.2⟩

macro "grow_simp" : tactic => `(tactic| (simp only [Refines,Covers,raiseRow,Band.inc,X,Ya,Yb,Yc,Z,xp,yp,yt,zp,true_and] at *; omega))

set_option maxHeartbeats 500000 in
theorem raise_ok (o : OK s ∨ s = X 0 0 0) (d : 2 ≤ s.d) :
    ∃ t, OK t ∧ Refines (raiseRow s) t := by
  rcases o with o|rfl
  · cases o with
    | ta => exact ⟨U,.tri,by unfold Refines Covers; decide⟩
    | x i j k _ hj hk _ => refine ⟨_,OK.x 1 j k le_rfl hj hk (by omega),?_⟩; grow_simp
    | ya i j k _ hj hk => refine ⟨_,OK.ya 1 j k le_rfl hj hk,?_⟩; grow_simp
    | yb i j k _ hj hk => refine ⟨_,OK.yb 1 j k le_rfl hj hk,?_⟩; grow_simp
    | yc i j k _ hj hk => refine ⟨_,OK.yc 1 j k le_rfl hj hk,?_⟩; grow_simp
    | z i j k _ hj hk => refine ⟨_,OK.z 1 j k le_rfl hj hk,?_⟩; grow_simp
    | _ => rowsimp; omega

  · exact ⟨_,OK.x 1 0 0 le_rfl (by decide) (by decide) (by decide),
      by unfold Refines Covers; decide⟩
end EG
