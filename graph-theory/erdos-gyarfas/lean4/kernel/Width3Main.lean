import Single
open SimpleGraph
open scoped Classical
namespace EG
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {I J K W : Finset V} {x a b c : V} {s t r : Row}

/-- Equality of child boundaries identifies the boundary of the temporary union. -/
theorem union_bd (eq : bd G I = bd G J) : bd G (I ∪ J) = bd G I := by
  ext u
  constructor
  · intro h
    obtain ⟨hu,v,hv,e⟩ := (mem_bd G).mp h
    rcases Finset.mem_union.mp hv with v'|v'
    · exact (mem_bd G).mpr ⟨fun h => hu (Finset.mem_union_left J h),v,v',e⟩
    · rw [eq]
      exact (mem_bd G).mpr ⟨fun h => hu (Finset.mem_union_right I h),v,v',e⟩
  · intro h
    obtain ⟨hi,v,hv,e⟩ := (mem_bd G).mp h
    rw [eq] at h
    have hj := ((mem_bd G).mp h).1
    exact (mem_bd G).mpr ⟨by simp [hi,hj],v,Finset.mem_union_left _ hv,e⟩

theorem Stage.same (f : Stage G W x) (i : Component G W I) (j : Component G W J)
    (ij : I ≠ J) (w : W = I ∪ J) (p : Port G I x a b s) (q : Port G J x a b t) :
    Good G (insert x W) := by
  have eq := p.toFrame.bd_eq.trans q.toFrame.bd_eq.symm
  have F : Frame G W x a b := {p.toFrame with bd_eq := by rw [w,union_bd eq,p.toFrame.bd_eq]}
  apply f.one F (s := X 0 0 0) _ (.inr rfl)
  rcases p.equal q f.free (i.disjoint j ij) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [w]
    exact makeX (i.disjoint j ij) p.toFrame.out q.toFrame.out p.toFrame.swap.out
      q.toFrame.swap.out p.toFrame.flip.swap.out q.toFrame.flip.swap.out p.toModel q.toModel
  · rw [w,Finset.union_comm]
    exact makeX (j.disjoint i ij.symm) q.toFrame.out p.toFrame.out q.toFrame.swap.out
      p.toFrame.swap.out q.toFrame.flip.swap.out p.toFrame.flip.swap.out q.toModel p.toModel

theorem Port.nonstar (p : Port G I x a b s) (h : ¬ Hit G) (ne : s ≠ S) :
    ¬ G.Adj x a ∧ ¬ G.Adj x b := by
  refine ⟨fun e => ne (p.noEdge h e),fun e => ne ?_⟩
  exact congrArg Row.flip (p.flip.noEdge h e)

theorem Stage.pair (f : Stage G W x) (i : Component G W I) (j : Component G W J)
    (ij : I ≠ J) (w : W = I ∪ J) (p : Port G I x a b s) (q : Port G J x a c t)
    (bc : b ≠ c) (cases' : (Strong s ∧ Weak t) ∨ (PartialY s ∧ DoubleY t)) :
    Good G (insert x W) := by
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
  rcases cases' with ⟨hs,ht⟩|⟨⟨v,hv,hs⟩,u,hu,rfl⟩
  · have H : ∃ u, WeakSide G J x a c u ∧ t.e = 1 ∧ t.d = 1 ∧ t.f = 2-u := by
      rcases ht with rfl|rfl
      · exact ⟨0,weakT q.toModel,rfl,rfl,rfl⟩
      · exact ⟨1,weakU q.toModel,rfl,rfl,rfl⟩
    obtain ⟨u,weak,te,td,tf⟩ := H
    rw [td] at d
    have h : ∃ v, StrongSide G I x a b v ∧ s.e = 1 ∧
        (s.f + if G.Adj x b then 1 else 0) = 2-v := by
      by_cases eb : G.Adj x b
      · have e : s = S := congrArg Row.flip (p.flip.noEdge f.free eb)
        subst s
        exact ⟨0,strongStar P.out P.flip.swap.out p.toModel eb,rfl,by rw [ite_eq_left eb]; rfl⟩
      · rw [ite_eq_right eb] at d ⊢
        rcases hs with rfl|rfl|rfl
        · exact (by decide : ¬(3 ≤ S.d + 1 + (0 + 0 + 0))) d |>.elim
        · exact ⟨1,strongT p.toModel,rfl,rfl⟩
        · exact (by decide : ¬(3 ≤ Tb.d + 1 + (0 + 0 + 0))) d |>.elim
    obtain ⟨v,strong,se,sf⟩ := h
    exact ⟨_,_,_,_,F,.ya 0 v u (by decide) strong.bit weak.bit,
      makeY dis P.out Q.out P.swap.out Q.swap.out bj ci P.ac Q.ac P.ab strong weak
        (by rw [da,se,te]) (db.trans sf) (dc.trans tf)⟩
  · have ns : s ≠ S := by
      rcases hs with rfl|rfl <;> intro e <;>
        have := congrArg (fun z : Row => z.ab.lo) e <;> rowsimp <;> omega
    have nb := (p.nonstar f.free ns).2
    rw [ite_eq_right nb] at d db
    rcases hs with rfl|rfl
    · simp [Yc] at d
    · exact ⟨_,_,_,_,F,.z 0 v u (by decide) hv hu,
        makeZ dis P.out Q.out P.swap.out Q.swap.out bj ci P.ac Q.ac P.ab hv hu
          p.toModel q.toModel da (db.trans (Nat.add_zero _)) dc⟩

theorem Stage.finish (f : Stage G W x) : Good G (insert x W) := by
  rcases f.split with h|i|⟨I,J,i,j,ij,w⟩
  · subst W; exact f.base
  · obtain ⟨a,b,s,p⟩ := f.root i
    exact f.one p.toFrame p.toModel (.inl p.ok)
  · obtain ⟨a,b,c,s,t,p,q⟩ := f.aligned i j
    by_cases bc : b = c
    · subst c; exact f.same i j ij w p q
    have w' := w.trans (Finset.union_comm ..)
    rcases diff_cases p.ok q.ok (f.separate i j ij p q bc) with h|h|h|h
    · exact f.pair i j ij w p q bc (.inl h)
    · exact f.pair j i ij.symm w' q p (Ne.symm bc) (.inl h.symm)
    · exact f.pair i j ij w p q bc (.inr h)
    · exact f.pair j i ij.symm w' q p (Ne.symm bc) (.inr h.symm)

theorem closed3 (hn : ¬ Hit G) : ClosedAt G 3 (Good G) := by
  intro I x j hx cap d child
  have f : Stage G (I.erase x) x := by
    refine ⟨hn,Finset.notMem_erase x I,d,by rwa [Finset.insert_erase hx],?_⟩
    intro J h
    rw [Finset.insert_erase hx]
    exact ⟨child J h,child_boundary j hx h⟩
  simpa only [Finset.insert_erase hx] using f.finish

theorem local_tw3 {P : Finset V} (B : BoundaryProblem G I P)
    (D : TreeDecomposition G) (r : D.Node) (width : ∀ t, (D.bag t).card ≤ 4)
    (contains : P ⊆ D.bag r) (free : ¬ Hit G) : P.card = 3 ∧ Good G I := by
  obtain ⟨g,e⟩ := reduce_local D r width (closed3 free) B contains
  exact ⟨e ▸ g.card,g⟩
end EG

open EG

theorem erdos_gyarfas_tw3
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V)
    (hdeg : ∀ v, 3 ≤ G.degree v)
    (htw : HasTreewidthLe G 3) :
    HasSimpleCycleOfLen G 4 ∨ HasSimpleCycleOfLen G 8 ∨ HasSimpleCycleOfLen G 16 :=
  reduction hdeg htw (Hit G) (Good G) closed3 (fun _ h => h.card.ge)


