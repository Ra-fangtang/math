import IsoRules
open SimpleGraph
open scoped Classical
namespace EG.Pieces
variable {V : Type*} [DecidableEq V]
variable [Fintype V] {G : SimpleGraph V} {I J W : Finset V}
    {a b c x : V} {s t : Row}

/-- The path model and the exact edge set refer to the same ordered terminals
and the same row. This coupling is preserved under every change of order. -/
def Exact (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∃ a b c s, Port G I a b c s ∧ Layout (records G I) a b c s

theorem Exact.good (h : Exact G I) : Good G I := by
  obtain ⟨a,b,c,s,p,_⟩ := h
  exact ⟨a,b,c,s,p.toFrame,p.ok,p.toModel⟩

theorem Exact.root (h : Exact G I) (hx : x ∈ bd G I) :
    ∃ a b s, Port G I x a b s ∧ Layout (records G I) x a b s := by
  obtain ⟨a,b,c,s,p,l⟩ := h
  rw [p.toFrame.bd_eq] at hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact ⟨_,_,_,p,l⟩
  · exact ⟨_,_,_,p.swap,l.swap⟩
  · exact ⟨_,_,_,p.flip.swap,l.flip.swap⟩

theorem Exact.order (h : Exact G I) (f : Frame G I x a b) :
    ∃ s, Port G I x a b s ∧ Layout (records G I) x a b s := by
  obtain ⟨c,d,s,p,l⟩ := h.root (x := x) (by rw [f.bd_eq]; simp)
  have u : c ∈ ({x,a,b} : Finset V) := by rw [← f.bd_eq,p.toFrame.bd_eq]; simp
  have v : d ∈ ({x,a,b} : Finset V) := by rw [← f.bd_eq,p.toFrame.bd_eq]; simp
  have cd := p.toFrame.bc
  simp only [Finset.mem_insert,Finset.mem_singleton,Ne.symm p.toFrame.ab,
    Ne.symm p.toFrame.ac,false_or] at u v
  rcases u with rfl|rfl <;> rcases v with rfl|rfl
  · contradiction
  · exact ⟨_,p,l⟩
  · exact ⟨_,p.flip,l.flip⟩
  · contradiction

theorem seed (f : Stage G ∅ x) : Exact G (insert x ∅) := by
  obtain ⟨a,b,c,s,F,o,m⟩ := f.base
  have eq : s = S := by
    have n : s.n = 1 := by rw [← m.size]; simp
    cases o <;> first | rfl | (rowsimp; omega)
  subst s
  have e : ∀ u ∈ ({a,b,c} : Finset V), G.Adj x u := by
    intro u hu
    rw [← F.bd_eq] at hu
    obtain ⟨_,v,hv,h⟩ := (mem_bd G).mp hu
    have : v = x := by simpa using hv
    subst v
    exact h.symm
  refine ⟨a,b,c,S,⟨F,m,o⟩,.starG x ?_⟩
  rw [records_insert F,records_empty,incident_yes (e a (by simp)),incident_yes (e b (by simp)),
    incident_yes (e c (by simp))]
  edge_nf

theorem oriented (f : Stage G W x) (F : Frame G W x a b)
    (m : Model G W x a b s) (o : OK s ∨ s = X 0 0 0)
    (l : Layout (records G W) x a b s) (nb : ¬ G.Adj x b) :
    Exact G (insert x W) := by
  have lt : ({a,b} : Finset V).card < (bd G (insert x W)).card := by
    rw [f.finish.card]; simp [F.bc]
  obtain ⟨c,hc,ne⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  have ac : a ≠ c := fun h => ne (by simp [h])
  have bc : b ≠ c := fun h => ne (by simp [h])
  have P := f.frame (f.remain F) (f.remain F.flip) hc F.bc ac bc
  have nc : c ∉ bd G W := by
    rw [F.bd_eq]
    simp [Ne.symm ac,Ne.symm bc,show c ≠ x from fun e => P.flip.swap.out (by simp [e])]
  have z := load_zero (fun h => P.flip.swap.out (Finset.mem_insert_of_mem h)) nc
  have ec : G.Adj x c := by
    obtain ⟨out,w,hw,e⟩ := (mem_bd G).mp hc
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact e.symm
    · exact (nc ((mem_bd G).mpr ⟨fun h => out (Finset.mem_insert_of_mem h),w,hw,e⟩)).elim
  have eq := records_insert P
  rw [incident_no nb,Finset.union_empty,incident_yes ec] at eq
  by_cases ea : G.Adj x a
  · have := f.block F m o ea
    subst s
    refine ⟨a,b,c,Ta,⟨P,makeT m f.fresh F.swap.out ea nb ec z,.ta⟩,?_⟩
    rw [eq,incident_yes ea]
    exact add_to_star l c
  · have d := f.count P
    rw [m.da,ite_eq_right nb,ite_eq_right ea,ite_eq_left ec] at d
    obtain ⟨t,ot,r,L⟩ := l.grow (by omega) c
    refine ⟨c,a,b,t,⟨P.flip.swap,(raiseModel ec.symm f.fresh F.ab F.ac ea nb z m o).relax r,ot⟩,?_⟩
    rw [eq,incident_no ea,Finset.union_empty]
    exact L

theorem one (f : Stage G W x) (F : Frame G W x a b)
    (m : Model G W x a b s) (o : OK s ∨ s = X 0 0 0)
    (l : Layout (records G W) x a b s) : Exact G (insert x W) := by
  by_cases eb : G.Adj x b
  · have ofl : OK s.flip ∨ s.flip = X 0 0 0 := by
      rcases o with h|rfl
      · exact .inl h.flip
      · exact .inr rfl
    refine oriented f F.flip m.flip ofl l.flip ?_
    have h := f.block F.flip m.flip ofl eb
    exact fun ea => f.noBoth F.flip (h ▸ m.flip) eb ea
  · exact oriented f F m o l eb

theorem two_same (f : Stage G W x) (i : Component G W I) (j : Component G W J)
    (ij : I ≠ J) (w : W = I ∪ J) (p : Port G I x a b s) (q : Port G J x a b t)
    (l : Layout (records G I) x a b s) (r : Layout (records G J) x a b t) :
    Exact G (insert x W) := by
  have eq := p.toFrame.bd_eq.trans q.toFrame.bd_eq.symm
  have F : Frame G W x a b := {p.toFrame with bd_eq := by rw [w,union_bd eq,p.toFrame.bd_eq]}
  rcases p.equal q f.free (i.disjoint j ij) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have M := makeX (i.disjoint j ij) p.toFrame.out q.toFrame.out p.toFrame.swap.out
      q.toFrame.swap.out p.toFrame.flip.swap.out q.toFrame.flip.swap.out p.toModel q.toModel
    exact one f F (w.symm ▸ M) (.inr rfl) (by rw [w,records_union]; exact same_support l r)
  · have M := makeX (j.disjoint i ij.symm) q.toFrame.out p.toFrame.out q.toFrame.swap.out
      p.toFrame.swap.out q.toFrame.flip.swap.out p.toFrame.flip.swap.out q.toModel p.toModel
    have w' := w.trans (Finset.union_comm ..)
    exact one f F (w'.symm ▸ M) (.inr rfl) (by rw [w',records_union]; exact same_support r l)

/-- Different supports leave either two triangles (Y), or two copies of Y
whose shared tips make Z. In the first case only xb can be a new edge. -/
theorem two_distinct (f : Stage G W x) (i : Component G W I) (j : Component G W J)
    (ij : I ≠ J) (w : W = I ∪ J) (p : Port G I x a b s) (q : Port G J x a c t)
    (l : Layout (records G I) x a b s) (r : Layout (records G J) x a c t)
    (bc : b ≠ c) (cases' : (Strong s ∧ Weak t) ∨ (PartialY s ∧ DoubleY t)) :
    Exact G (insert x W) := by
  subst W
  have P := p.toFrame
  have Q := q.toFrame
  have F := f.frame (f.outer i p) (f.outer i p.flip) (f.outer j q.flip) P.bc Q.bc bc
  have tg : t ≠ S := by
    rcases cases' with ⟨_,rfl|rfl⟩|⟨_,u,_,rfl⟩ <;>
      intro h <;> have := congrArg (fun z : Row => z.ab.lo) h <;> rowsimp <;> omega
  obtain ⟨na,nc⟩ := q.nonstar f.free tg
  have dis := i.disjoint j ij
  have bj : b ∉ J := fun h => f.out i p.flip (j.sub h)
  have ci : c ∉ I := fun h => f.out j q.flip (i.sub h)
  have z₁ : load G J b = 0 := load_zero bj (by rw [Q.bd_eq]; simp [Ne.symm P.ac,Ne.symm P.bc,bc])
  have z₂ : load G I c = 0 := load_zero ci (by rw [P.bd_eq]; simp [Ne.symm Q.ac,Ne.symm Q.bc,Ne.symm bc])
  have da : load G (insert x (I ∪ J)) a = s.e + t.e := by
    rw [load_skip _ (fun e => na (Adj.symm e)),load_union G _ dis,p.toModel.db,q.toModel.db]
  have db : load G (insert x (I ∪ J)) b = s.f + if G.Adj x b then 1 else 0 := by
    rw [load_insert _ _ _ _ f.fresh,load_union G _ dis,p.toModel.dc,z₁,Nat.add_zero,adj_comm (u := b)]
  have dc : load G (insert x (I ∪ J)) c = t.f := by
    rw [load_skip _ (fun e => nc (Adj.symm e)),load_union G _ dis,z₂,q.toModel.dc,Nat.zero_add]
  have d := f.count F
  rw [load_union G _ dis,p.toModel.da,q.toModel.da,ite_eq_right na,ite_eq_right nc] at d
  have edge_eq : records G (insert x (I ∪ J)) =
      (records G I ∪ incident G x b) ∪ records G J := by
    rw [records_insert F,records_union,incident_no na,incident_no nc,
      Finset.union_empty,Finset.union_empty]
    ac_rfl
  rcases cases' with ⟨hs,ht⟩|⟨⟨v,hv,hs⟩,u,hu,rfl⟩
  · have H : ∃ u, WeakSide G J x a c u ∧ RightTriangle (records G J) x a c u ∧
        t.e = 1 ∧ t.d = 1 ∧ t.f = 2-u := by
      rcases ht with rfl|rfl
      · exact ⟨0,weakT q.toModel,rightT r,rfl,rfl,rfl⟩
      · exact ⟨1,weakU q.toModel,rightU r,rfl,rfl,rfl⟩
    obtain ⟨u,weak,right,te,td,tf⟩ := H
    rw [td] at d
    have h : ∃ v, StrongSide G I x a b v ∧ LeftTriangle (records G I ∪ incident G x b) x a b v ∧
        s.e = 1 ∧ (s.f + if G.Adj x b then 1 else 0) = 2-v := by
      by_cases eb : G.Adj x b
      · have e : s = S := congrArg Row.flip (p.flip.noEdge f.free eb)
        subst s
        rw [incident_yes eb,ite_eq_left eb]
        exact ⟨0,strongStar P.out P.flip.swap.out p.toModel eb,leftStar l,rfl,rfl⟩
      · rw [ite_eq_right eb] at d ⊢
        rw [incident_no eb,Finset.union_empty]
        rcases hs with rfl|rfl|rfl
        · exact (by decide : ¬(3 ≤ S.d + 1 + (0 + 0 + 0))) d |>.elim
        · exact ⟨1,strongT p.toModel,leftT l,rfl,rfl⟩
        · exact (by decide : ¬(3 ≤ Tb.d + 1 + (0 + 0 + 0))) d |>.elim
    obtain ⟨v,strong,left,se,sf⟩ := h
    have m := makeY dis P.out Q.out P.swap.out Q.swap.out bj ci P.ac Q.ac P.ab strong weak
      (by rw [da,se,te]) (db.trans sf) (dc.trans tf)
    exact ⟨_,_,_,_,⟨F,m,.ya 0 v u (by decide) strong.bit weak.bit⟩,
      by rw [edge_eq]; exact buildY left right strong.bit weak.bit⟩
  · have ns : s ≠ S := by
      rcases hs with rfl|rfl <;> intro e <;>
        have := congrArg (fun z : Row => z.ab.lo) e <;> rowsimp <;> omega
    have nb := (p.nonstar f.free ns).2
    rw [ite_eq_right nb] at d db
    rw [incident_no nb,Finset.union_empty] at edge_eq
    rcases hs with rfl|rfl
    · simp [Yc] at d
    · have m := makeZ dis P.out Q.out P.swap.out Q.swap.out bj ci P.ac Q.ac P.ab hv hu
        p.toModel q.toModel da (db.trans (Nat.add_zero _)) dc
      exact ⟨_,_,_,_,⟨F,m,.z 0 v u (by decide) hv hu⟩,by rw [edge_eq]; exact buildZ l r hv hu⟩

theorem closed_exact (hn : ¬ Hit G) : ClosedAt G 3 (Exact G) := by
  intro I x joined hx cap d child
  have f : Stage G (I.erase x) x := by
    refine ⟨hn,Finset.notMem_erase x I,d,by rwa [Finset.insert_erase hx],?_⟩
    intro J h
    rw [Finset.insert_erase hx]
    exact ⟨(child J h).good,child_boundary joined hx h⟩
  suffices g : Exact G (insert x (I.erase x)) by simpa [Finset.insert_erase hx] using g
  rcases f.split with h|i|⟨J,K,i,j,ij,w⟩
  · rw [h] at f ⊢
    exact seed f
  · obtain ⟨a,b,s,p,l⟩ := (child _ i).root (f.child _ i).2.1
    exact one f p.toFrame p.toModel (.inl p.ok) l
  · obtain ⟨a,b,c,_,_,p₀,q₀⟩ := f.aligned i j
    obtain ⟨s,p,l⟩ := (child _ i).order p₀.toFrame
    obtain ⟨t,q,r⟩ := (child _ j).order q₀.toFrame
    by_cases bc : b = c
    · subst c; exact two_same f i j ij w p q l r
    have w' := w.trans (Finset.union_comm ..)
    rcases diff_cases p.ok q.ok (f.separate i j ij p q bc) with h|h|h|h
    · exact two_distinct f i j ij w p q l r bc (.inl h)
    · exact two_distinct f j i ij.symm w' q p r l (Ne.symm bc) (.inl h.symm)
    · exact two_distinct f i j ij w p q l r bc (.inr h)
    · exact two_distinct f j i ij.symm w' q p r l (Ne.symm bc) (.inr h.symm)

end EG.Pieces
