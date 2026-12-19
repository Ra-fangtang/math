import Defs

open SimpleGraph
open scoped Classical

namespace EG
variable {V : Type*} {G : SimpleGraph V}

theorem propagate {T : Type*} {H : SimpleGraph T} {S : Set T}
    (conn : (H.induce S).Connected) {P : T → Prop}
    (step : ∀ a ∈ S, ∀ b ∈ S, H.Adj a b → P a → P b)
    {a b : T} (ha : a ∈ S) (hb : b ∈ S) (pa : P a) : P b := by
  have aux : ∀ u v : S, (H.induce S).Walk u v → P u.val → P v.val := by
    intro u v w
    induction w with
    | nil => exact id
    | @cons u v z e _ ih => exact fun p => ih (step _ u.property _ v.property e p)
  exact (conn.preconnected ⟨a,ha⟩ ⟨b,hb⟩).elim fun w => aux _ _ w pa

namespace Rooted
variable (D : TreeDecomposition G) (r : D.Node)

noncomputable def branch (v : D.Node) : D.tree.Walk v r :=
  (isTree_iff_existsUnique_path.mp D.isTree).2 v r |>.exists.choose

theorem simple (v : D.Node) : (branch D r v).IsPath :=
  ((isTree_iff_existsUnique_path.mp D.isTree).2 v r).exists.choose_spec

theorem unique {v : D.Node} {p : D.tree.Walk v r} (hp : p.IsPath) : branch D r v = p :=
  congrArg Subtype.val ((D.isTree.isAcyclic.subsingleton_path _ _).allEq ⟨_,simple D r v⟩ ⟨_,hp⟩)

noncomputable def depth (v : D.Node) := (branch D r v).length
def Above (t v : D.Node) := t ∈ (branch D r v).support

theorem step {u v : D.Node} (e : D.tree.Adj u v) :
    branch D r u = .cons e (branch D r v) ∨
      branch D r v = .cons e.symm (branch D r u) := by
  by_cases h : v ∈ (branch D r u).support
  · left
    let p := branch D r u
    have h1 : p.takeUntil v h = .cons e .nil :=
      congrArg Subtype.val ((D.isTree.isAcyclic.subsingleton_path _ _).allEq
        ⟨_, (simple D r u).takeUntil h⟩ ⟨_, Walk.IsPath.nil.cons (by simpa using e.ne)⟩)
    have h2 : branch D r v = p.dropUntil v h := unique D r ((simple D r u).dropUntil h)
    change p = _
    exact (p.take_spec h).symm.trans (by rw [h1, ← h2]; rfl)
  · exact .inr (unique D r ((simple D r u).cons h))

theorem depth_le {t v : D.Node} (h : Above D r t v) :
    depth D r t ≤ depth D r v ∧ (depth D r v ≤ depth D r t → t = v) := by
  have aux : ∀ (u : D.Node) (p : D.tree.Walk u r), p.IsPath → t ∈ p.support →
      depth D r t ≤ p.length ∧ (p.length ≤ depth D r t → t = u) := by
    intro u p
    clear h
    induction p with
    | nil =>
      intro hp ht
      simp at ht
      subst t
      simp [depth, unique D _ hp]
    | @cons u v w e p ih =>
      intro hp ht
      rcases List.mem_cons.mp ht with htu | htv
      · subst t
        have hu := unique D _ hp
        simp [depth, hu]
      · have hle := (ih hp.of_cons htv).1
        rw [Walk.length_cons]
        omega
  exact aux v _ (simple D r v) h

theorem stays {t u v : D.Node} (e : D.tree.Adj u v) (ha : Above D r t u)
    (hl : t = u → depth D r t ≤ depth D r v) : Above D r t v := by
  unfold Above at *
  rcases step D r e with h | h
  · rw [h, Walk.support_cons] at ha
    rcases List.mem_cons.mp ha with ht | ht
    · subst t
      have := hl rfl
      simp [depth, h] at this
    · exact ht
  · rw [h, Walk.support_cons]
    exact List.mem_cons_of_mem _ ha

theorem hasTop (v : V) : ∃ t : D.Node, v ∈ D.bag t ∧
    ∀ z, v ∈ D.bag z → depth D r t ≤ depth D r z := by
  let A := Finset.univ.filter fun t => v ∈ D.bag t
  obtain ⟨u,hu⟩ := D.cover v
  obtain ⟨t,ht,hm⟩ := Finset.exists_min_image A (depth D r) ⟨u,by simp [A,hu]⟩
  exact ⟨t,(Finset.mem_filter.mp ht).2,fun z hz => hm z (by simp [A,hz])⟩

noncomputable def top (v : V) := (hasTop D r v).choose
theorem inside (v : V) : v ∈ D.bag (top D r v) := (hasTop D r v).choose_spec.1
noncomputable def level (v : V) := depth D r (top D r v)
theorem minimal (v : V) (z : D.Node) (hz : v ∈ D.bag z) :
    level D r v ≤ depth D r z := (hasTop D r v).choose_spec.2 z hz

theorem carry {v : V} {t s : D.Node} (hs : v ∈ D.bag s) (ht : Above D r t s)
    (hle : depth D r t ≤ level D r v) :
    ∀ z, v ∈ D.bag z → Above D r t z := by
  intro z hz
  exact propagate (D.occurrence v)
    (P := Above D r t) (fun _ _ b hb e ha =>
      stays D r e ha (fun _ => hle.trans (minimal D r v b hb))) hs hz ht

theorem intercept {v : V} {t s : D.Node} (hs : v ∈ D.bag s) (ht : Above D r t s)
    (hle : level D r v ≤ depth D r t) : v ∈ D.bag t := by
  by_contra h
  have hm : Above D r t (top D r v) := propagate (D.occurrence v)
    (P := Above D r t)
    (fun a ha _ _ e hua => stays D r e hua (fun he => False.elim (h (he.symm ▸ (show v ∈ D.bag a from ha)))))
    hs (inside D r v) ht
  exact h (((depth_le D r hm).2 hle).symm ▸ inside D r v)

end Rooted
end EG
namespace EG
open Rooted
variable {V : Type*} {G : SimpleGraph V}
  {I J K S : Finset V} {x : V}

theorem Component.equal_of_mem (h : Component G S I) (h' : Component G S J)
    (hi : x ∈ I) (hj : x ∈ J) : I = J := by
  apply Finset.Subset.antisymm
  · intro v hv
    exact h.joined.2 x hi v hv (· ∈ J) hj
      (fun a _ b hb ha e => h'.closed a ha b (h.sub hb) e)
  · intro v hv
    exact h'.joined.2 x hj v hv (· ∈ I) hi
      (fun a _ b hb ha e => h.closed a ha b (h'.sub hb) e)

theorem Component.disjoint (h : Component G S I) (h' : Component G S J)
    (ne : I ≠ J) : Disjoint I J :=
  Finset.disjoint_left.mpr fun _ hi hj => ne (h.equal_of_mem h' hi hj)

theorem component_exists (G : SimpleGraph V) (hx : x ∈ S) :
    ∃ J, Component G S J ∧ x ∈ J := by
  let C := S.filter (Related G S x)
  have mx : x ∈ C := Finset.mem_filter.mpr ⟨hx,fun _ h _ => h⟩
  have sub : C ⊆ S := Finset.filter_subset _ _
  have closed : ∀ a ∈ C, ∀ b ∈ S, G.Adj a b → b ∈ C := by
    intro a ha b hb e
    refine Finset.mem_filter.mpr ⟨hb,?_⟩
    intro U h step
    exact step a (sub ha) b hb ((Finset.mem_filter.mp ha).2 U h step) e
  refine ⟨C,⟨sub,⟨⟨x,mx⟩,?_⟩,closed⟩,mx⟩
  intro a ha b hb U hua step
  have f : ∀ y ∈ C, U x → U y := by
    intro y hy h
    exact ((Finset.mem_filter.mp hy).2 (fun z => z ∈ C ∧ U z) ⟨mx,h⟩
      (fun u _ v hv h' e =>
        ⟨closed u h'.1 v hv e,step u h'.1 v (closed u h'.1 v hv e) h'.2 e⟩)).2
  apply f b hb
  by_contra h
  exact ((Finset.mem_filter.mp ha).2 (fun z => z ∈ C ∧ ¬ U z) ⟨mx,h⟩
    (fun u _ v hv h' e =>
      ⟨closed u h'.1 v hv e, fun hu =>
        h'.2 (step v (closed u h'.1 v hv e) u h'.1 hu e.symm)⟩)).2 hua

variable [Fintype V] [DecidableEq V]

theorem child_boundary (j : Joined G I) (hx : x ∈ I)
    (c : Component G (I.erase x) J) :
    x ∈ bd G J ∧ bd G J ⊆ insert x (bd G I) := by
  have xn : x ∉ J := fun h => Finset.notMem_erase x I (c.sub h)
  constructor
  · rw [mem_bd]
    refine ⟨xn, ?_⟩
    by_contra h
    obtain ⟨a,ha⟩ := c.joined.1
    apply xn
    apply j.2 a (Finset.mem_of_mem_erase (c.sub ha)) x hx (· ∈ J) ha
    intro u _ v hv hu e
    by_cases eq : v = x
    · subst v
      exact (h ⟨u,hu,e.symm⟩).elim
    · exact c.closed u hu v (Finset.mem_erase.mpr ⟨eq,hv⟩) e
  · intro v hv
    obtain ⟨hn,w,hw,e⟩ := ((mem_bd G).mp hv)
    by_cases eq : v = x
    · exact Finset.mem_insert.mpr (.inl eq)
    · exact Finset.mem_insert.mpr (.inr ((mem_bd G).mpr
        ⟨fun vi => hn (c.closed w hw v (Finset.mem_erase.mpr ⟨eq,vi⟩) e.symm),
          w,Finset.mem_of_mem_erase (c.sub hw),e⟩))

/-- At any processing step all vertices of the component have level at least
that of x, and all its boundary vertices have level at most that of x.
Both inequalities allow equality, including unrelated equal-depth bags. -/
theorem boundary_bag (D : TreeDecomposition G) (r : D.Node)
    (j : Joined G I) (hx : x ∈ I)
    (before : ∀ u ∈ I, level D r x ≤ level D r u)
    (later : ∀ w ∈ bd G I, level D r w ≤ level D r x) :
    insert x (bd G I) ⊆ D.bag (top D r x) := by
  let t := top D r x
  have all : ∀ u ∈ I, ∀ s, u ∈ D.bag s → Above D r t s := by
    intro u hu
    apply j.2 x hx u hu (fun a => ∀ s, a ∈ D.bag s → Above D r t s)
    · exact carry D r (inside D r x) (Walk.start_mem_support _) le_rfl
    · intro a _ b hb ha e
      obtain ⟨s,as',bs⟩ := D.edge e
      exact carry D r bs (ha s as') (before b hb)
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw
  · exact inside D r _
  · obtain ⟨_,u,hu,e⟩ := (mem_bd G).mp hw
    obtain ⟨s,ws,us⟩ := D.edge e
    exact intercept D r ws (all u hu s us) (later w hw)

theorem boundary_bound {k : ℕ} (D : TreeDecomposition G) (r : D.Node)
    (size : ∀ t, (D.bag t).card ≤ k + 1)
    (j : Joined G I) (hx : x ∈ I)
    (before : ∀ u ∈ I, level D r x ≤ level D r u)
    (later : ∀ w ∈ bd G I, level D r w ≤ level D r x) :
    (bd G I).card ≤ k := by
  have h := (Finset.card_le_card (boundary_bag D r j hx before later)).trans (size _)
  rw [Finset.card_insert_of_notMem (show x ∉ bd G I from fun h => ((mem_bd G).mp h).1 hx)] at h
  exact Nat.le_of_succ_le_succ h

/-- Ambient formulation of the gluing rule. A piece records precisely the edges
incident to its interior, so it is determined by G and the interior set.
The old pieces range over *all* components after deleting x. -/
def ClosedAt (G : SimpleGraph V) (k : ℕ) (F : Finset V → Prop) : Prop :=
  ∀ (I : Finset V) (x : V), Joined G I → x ∈ I → (bd G I).card ≤ k →
    3 ≤ G.degree x → (∀ J, Component G (I.erase x) J → F J) → F I

theorem reduce_joined {k : ℕ} (D : TreeDecomposition G) (r : D.Node)
    (size : ∀ t, (D.bag t).card ≤ k + 1) {F : Finset V → Prop}
    (closed : ClosedAt G k F) (j : Joined G I)
    (deg : ∀ a ∈ I, 3 ≤ G.degree a)
    (prior : ∀ w ∈ bd G I, ∀ u ∈ I, level D r w ≤ level D r u) :
    F I := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image I (level D r) j.1
    refine closed I x j hx (boundary_bound D r size j hx hmin
      (fun w hw => prior w hw x hx)) (deg x hx) ?_
    intro J c
    have sub : J ⊆ I := c.sub.trans (Finset.erase_subset ..)
    have lt := (Finset.ssubset_iff_of_subset sub).mpr
      ⟨x,hx, fun h => Finset.notMem_erase x I (c.sub h)⟩
    refine ih J lt c.joined (fun a ha => deg a (sub ha)) ?_
    intro w hw u hu
    rcases Finset.mem_insert.mp ((child_boundary j hx c).2 hw) with rfl | h
    · exact hmin _ (sub hu)
    · exact prior _ h _ (sub hu)

theorem reduce_local {k : ℕ} (D : TreeDecomposition G) (r : D.Node)
    (size : ∀ t, (D.bag t).card ≤ k + 1) {F : Finset V → Prop}
    (closed : ClosedAt G k F) {P : Finset V} (localG : BoundaryProblem G I P)
    (root : P ⊆ D.bag r) : F I ∧ bd G I = P := by
  have eq : bd G I = P := by
    ext a
    rw [mem_bd]
    constructor
    · intro h
      exact (Finset.mem_union.mp (localG.partition.2.symm ▸
        (show a ∈ (Finset.univ : Finset V) from Finset.mem_univ _))).resolve_left h.1
    · intro h
      exact ⟨fun hi => Finset.disjoint_left.mp localG.partition.1 hi h, localG.incident _ h⟩
  refine ⟨reduce_joined D r size closed ?_ localG.degrees ?_,eq⟩
  · obtain ⟨a,ha⟩ := localG.connected.nonempty.some
    refine ⟨⟨a,ha⟩, ?_⟩
    intro a ha b hb U h st
    exact propagate localG.connected (P := U) (fun u hu v hv e p => st u hu v hv p e) ha hb h
  · rw [eq]
    intro w hw u _
    have hl := minimal D r w r (root hw)
    unfold depth at hl
    rw [unique D r Walk.IsPath.nil] at hl
    exact hl.trans (Nat.zero_le _)

theorem reduction {k : ℕ} [Nonempty V] (d : ∀ v, 3 ≤ G.degree v)
    (tw : HasTreewidthLe G k) (Bad : Prop) (F : Finset V → Prop)
    (closed : ¬ Bad → ClosedAt G k F)
    (large : ∀ C, F C → 3 ≤ (bd G C).card) : Bad := by
  by_contra hn
  obtain ⟨D,size⟩ := tw
  obtain ⟨a⟩ := ‹Nonempty V›
  obtain ⟨C,c,_⟩ := component_exists G (Finset.mem_univ a)
  have empty : bd G C = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨out,w,hw,e⟩ := (mem_bd G).mp hv
    exact out (c.closed w hw v (Finset.mem_univ _) e.symm)
  obtain ⟨r,_⟩ := D.cover a
  have good := reduce_joined D r size (closed hn) c.joined (fun v _ => d v) (by simp [empty])
  have := large C good
  simp [empty] at this

end EG
