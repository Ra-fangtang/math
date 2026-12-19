import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

namespace EgLean

open SimpleGraph

/-! ## 1. Tree decomposition definition (arbitrary width `k`) -/

/-- A tree decomposition of a simple graph `G` of width at most `k`, indexed by a finite tree on `ι`. -/
structure TreeDecomp {V : Type*} (G : SimpleGraph V) (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) where
  T : SimpleGraph ι
  isTree : T.IsTree
  bag : ι → Finset V
  cover_vert : ∀ v : V, ∃ t : ι, v ∈ bag t
  cover_edge : ∀ {u v : V}, G.Adj u v → ∃ t : ι, u ∈ bag t ∧ v ∈ bag t
  conn_vert : ∀ v : V, (T.induce {t : ι | v ∈ bag t}).Connected
  width_le : ∀ t : ι, (bag t).card ≤ k + 1

/-- `G` has treewidth at most `k` if it admits a finite tree decomposition of width at most `k`. -/
def HasTreewidthLe {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ m : ℕ, Nonempty (TreeDecomp G (Fin m) k)

/-- Any finite tree decomposition over an arbitrary `Fintype ι` transports to `HasTreewidthLe G k`. -/
lemma HasTreewidthLe.of_treeDecomp {V ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} {k : ℕ} (td : TreeDecomp G ι k) : HasTreewidthLe G k := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fintype.card ι, ⟨{
    T := td.T.comap e.symm
    isTree := by
      have iso : (td.T.comap e.symm) ≃g td.T :=
        { toEquiv := e.symm, map_rel_iff' := Iff.rfl }
      constructor
      · exact (iso.connected_iff).mpr td.isTree.1
      · intro u c hc
        exact td.isTree.2 (c.map iso.toHom) (hc.map iso.injective)
    bag := fun i => td.bag (e.symm i)
    cover_vert := fun v => by
      obtain ⟨t, ht⟩ := td.cover_vert v
      exact ⟨e t, by rw [Equiv.symm_apply_apply]; exact ht⟩
    cover_edge := fun huv => by
      obtain ⟨t, hu, hv⟩ := td.cover_edge huv
      exact ⟨e t, by rw [Equiv.symm_apply_apply]; exact hu,
                  by rw [Equiv.symm_apply_apply]; exact hv⟩
    conn_vert := fun v => by
      have hconn := td.conn_vert v
      have iso : ((td.T.comap e.symm).induce {i | v ∈ td.bag (e.symm i)}) ≃g
          (td.T.induce {t | v ∈ td.bag t}) :=
        { toEquiv :=
            { toFun := fun x => ⟨e.symm x.1, x.2⟩
              invFun := fun y => ⟨e y.1, by change v ∈ td.bag (e.symm (e y.1)); rw [Equiv.symm_apply_apply]; exact y.2⟩
              left_inv := fun x => by ext; simp
              right_inv := fun y => by ext; simp }
          map_rel_iff' := Iff.rfl }
      exact (iso.connected_iff).mpr hconn
    width_le := fun i => td.width_le (e.symm i)
  }⟩⟩

/-! ## 2. Tree path & shallowest-ancestor lemmas -/

section TreePaths

variable {ι : Type*} {T : SimpleGraph ι}

/-- The unique simple path between `u` and `v` in a tree `T`. -/
noncomputable def treePath (hT : T.IsTree) (u v : ι) : T.Walk u v :=
  (hT.existsUnique_path u v).choose

lemma treePath_isPath (hT : T.IsTree) (u v : ι) : (treePath hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

lemma treePath_unique (hT : T.IsTree) {u v : ι} (p : T.Walk u v) (hp : p.IsPath) :
    p = treePath hT u v :=
  (hT.existsUnique_path u v).choose_spec.2 p hp

lemma exists_isPath_length_le [DecidableEq ι] {u v : ι} (w : T.Walk u v) :
    ∃ p : T.Walk u v, p.IsPath ∧ p.length ≤ w.length := by
  induction w with
  | nil => exact ⟨.nil, Walk.IsPath.nil, le_rfl⟩
  | @cons a b c hab q ih =>
    obtain ⟨p, hp, hlen⟩ := ih
    by_cases ha : a ∈ p.support
    · refine ⟨p.dropUntil a ha, hp.dropUntil ha, ?_⟩
      have hspec := congrArg Walk.length (Walk.take_spec p ha)
      rw [Walk.length_append] at hspec
      rw [Walk.length_cons]
      omega
    · refine ⟨Walk.cons hab p, ?_, by simp; omega⟩
      rw [Walk.isPath_def, Walk.support_cons]
      exact List.nodup_cons.mpr ⟨ha, (Walk.isPath_def p).mp hp⟩

lemma treePath_length_eq_dist [DecidableEq ι] (hT : T.IsTree) (u v : ι) :
    (treePath hT u v).length = T.dist u v := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := hT.1.exists_walk_length_eq_dist u v
    obtain ⟨p, hp, hplen⟩ := exists_isPath_length_le w
    have hpath : p = treePath hT u v := treePath_unique hT p hp
    rw [← hpath]
    exact hplen.trans_eq hw
  · exact T.dist_le (treePath hT u v)

lemma treePath_take_eq [DecidableEq ι] (hT : T.IsTree) {a b w : ι}
    (hw : w ∈ (treePath hT a b).support) :
    (treePath hT a b).takeUntil w hw = treePath hT a w :=
  treePath_unique hT _ ((treePath_isPath hT a b).takeUntil hw)

lemma treePath_drop_eq [DecidableEq ι] (hT : T.IsTree) {a b w : ι}
    (hw : w ∈ (treePath hT a b).support) :
    (treePath hT a b).dropUntil w hw = treePath hT w b :=
  treePath_unique hT _ ((treePath_isPath hT a b).dropUntil hw)

lemma treePath_dist_add [DecidableEq ι] (hT : T.IsTree) {a b w : ι}
    (hw : w ∈ (treePath hT a b).support) :
    T.dist a w + T.dist w b = T.dist a b := by
  rw [← treePath_length_eq_dist hT a w, ← treePath_length_eq_dist hT w b,
      ← treePath_length_eq_dist hT a b]
  rw [← treePath_take_eq hT hw, ← treePath_drop_eq hT hw, ← Walk.length_append, Walk.take_spec]

lemma treePath_subset_of_connected [DecidableEq ι] (hT : T.IsTree) {S : Set ι}
    (hS : (T.induce S).Connected) {a b : ι} (ha : a ∈ S) (hb : b ∈ S) :
    ∀ x ∈ (treePath hT a b).support, x ∈ S := by
  obtain ⟨w⟩ := hS ⟨a, ha⟩ ⟨b, hb⟩
  let f : (T.induce S) →g T := { toFun := Subtype.val, map_rel' := id }
  let q : T.Walk a b := w.bypass.map f
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]
    dsimp only [q]
    rw [Walk.support_map]
    exact List.Nodup.map Subtype.val_injective ((Walk.isPath_def _).mp w.bypass_isPath)
  have hq_eq : q = treePath hT a b := treePath_unique hT q hq_path
  intro x hx
  rw [← hq_eq] at hx
  dsimp only [q] at hx
  rw [Walk.support_map, List.mem_map] at hx
  rcases hx with ⟨⟨y, hy⟩, _, rfl⟩
  exact hy

/-- Along any walk `p` whose endpoint lies in `S`, there is a first vertex of `p` in `S`. -/
lemma exists_first_mem_support [DecidableEq ι] {a b : ι} (p : T.Walk a b)
    (S : Set ι) (hb : b ∈ S) :
    ∃ (w : ι) (hw : w ∈ p.support), w ∈ S ∧
      ∀ y ∈ (p.takeUntil w hw).support, y ∈ S → y = w := by
  induction p with
  | @nil a =>
    refine ⟨a, Walk.start_mem_support _, hb, fun y hy _ => ?_⟩
    simp [Walk.takeUntil] at hy
    exact hy
  | @cons x y z hxy q ih =>
    by_cases hx : x ∈ S
    · refine ⟨x, Walk.start_mem_support _, hx, fun u hu _ => ?_⟩
      simp [Walk.takeUntil] at hu
      exact hu
    · obtain ⟨w, hwq, hwS, hmin⟩ := ih hb
      have hw : w ∈ (Walk.cons hxy q).support := List.mem_cons_of_mem _ hwq
      refine ⟨w, hw, hwS, fun u hu huS => ?_⟩
      have hwx : w ≠ x := fun h => hx (h ▸ hwS)
      simp only [Walk.takeUntil, hwx.symm, ↓reduceDIte, Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | huq
      · exact absurd huS hx
      · exact hmin u huq huS

/-- A shallowest node `m` of a connected set `S` in a tree lies on the path from root `r`
    to every node `z ∈ S`. -/
lemma tree_shallowest_mem_path [DecidableEq ι] (hT : T.IsTree) (r : ι) {S : Set ι}
    (hS : (T.induce S).Connected) {m z : ι}
    (hmS : m ∈ S) (hzS : z ∈ S)
    (hmin : ∀ u ∈ S, T.dist r m ≤ T.dist r u) :
    m ∈ (treePath hT r z).support := by
  let Pm := treePath hT r m
  let Pz := treePath hT r z
  have hr_in_Pz : r ∈ Pz.support := Walk.start_mem_support Pz
  obtain ⟨w, hwm_rev, hwPz, hfirst⟩ :=
    exists_first_mem_support Pm.reverse {x : ι | x ∈ Pz.support} hr_in_Pz
  let A : T.Walk m w := Pm.reverse.takeUntil w hwm_rev
  let B : T.Walk w z := Pz.dropUntil w hwPz
  have hPm_rev_path : Pm.reverse.IsPath := by
    rw [Walk.isPath_def, Walk.support_reverse]
    exact List.nodup_reverse.mpr ((Walk.isPath_def Pm).mp (treePath_isPath hT r m))
  have hA_path : A.IsPath := hPm_rev_path.takeUntil hwm_rev
  have hB_path : B.IsPath := (treePath_isPath hT r z).dropUntil hwPz
  have hAB_path : (A.append B).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    have hA_nd : A.support.Nodup := (Walk.isPath_def A).mp hA_path
    have hB_nd : B.support.Nodup := (Walk.isPath_def B).mp hB_path
    cases hB : B with
    | nil => simpa using hA_nd
    | @cons _ y _ hwy B' =>
      have hB_c : (w :: B'.support).Nodup := by
        have : B.support = w :: B'.support := by rw [hB, Walk.support_cons]
        rwa [← this]
      simp only [Walk.support_cons, List.tail_cons]
      refine List.nodup_append.mpr ⟨hA_nd, (List.nodup_cons.mp hB_c).2, ?_⟩
      intro x hxA x' hxB' hxx'
      subst hxx'
      have hxPz : x ∈ Pz.support := by
        have hspec := Walk.take_spec Pz hwPz
        rw [← hspec, Walk.support_append, List.mem_append]
        right
        change x ∈ B.support.tail
        rw [hB, Walk.support_cons, List.tail_cons]
        exact hxB'
      have hxw : x = w := hfirst x hxA hxPz
      subst hxw
      exact (List.nodup_cons.mp hB_c).1 hxB'
  have hAB_eq : A.append B = treePath hT m z := treePath_unique hT (A.append B) hAB_path
  have hw_in_Q : w ∈ (treePath hT m z).support := by
    rw [← hAB_eq, Walk.support_append, List.mem_append]
    left
    exact Walk.end_mem_support A
  have hwS : w ∈ S := treePath_subset_of_connected hT hS hmS hzS w hw_in_Q
  have hwPm : w ∈ Pm.support := by
    rwa [Walk.support_reverse, List.mem_reverse] at hwm_rev
  have hdist_add : T.dist r w + T.dist w m = T.dist r m := treePath_dist_add hT hwPm
  have hle : T.dist r m ≤ T.dist r w := hmin w hwS
  have hwm0 : T.dist w m = 0 := by omega
  have hwm_eq : w = m := by
    rcases (T.dist_eq_zero_iff_eq_or_not_reachable).mp hwm0 with h | hnot
    · exact h
    · exact absurd (hT.1 w m) hnot
  rwa [← hwm_eq]

/-- If both `a` and `b` lie on `treePath r z` with `dist r b ≤ dist r a`,
    then `a` lies on `treePath b z`. -/
lemma tree_mem_subpath_of_dist_le [DecidableEq ι] (hT : T.IsTree) {r z a b : ι}
    (ha : a ∈ (treePath hT r z).support) (hb : b ∈ (treePath hT r z).support)
    (hle : T.dist r b ≤ T.dist r a) :
    a ∈ (treePath hT b z).support := by
  have hspec := Walk.take_spec (treePath hT r z) hb
  rw [treePath_take_eq hT hb, treePath_drop_eq hT hb] at hspec
  have ha' : a ∈ ((treePath hT r b).append (treePath hT b z)).support := by
    rwa [hspec]
  rw [Walk.support_append, List.mem_append] at ha'
  rcases ha' with ha_rb | ha_bz_tail
  · have hadd : T.dist r a + T.dist a b = T.dist r b := treePath_dist_add hT ha_rb
    have hab0 : T.dist a b = 0 := by omega
    have hab : a = b := by
      rcases (T.dist_eq_zero_iff_eq_or_not_reachable).mp hab0 with h | hnot
      · exact h
      · exact absurd (hT.1 a b) hnot
    subst hab
    exact Walk.start_mem_support _
  · exact List.mem_of_mem_tail ha_bz_tail

end TreePaths

/-! ## 3. Lemma 1 — Boundary bound `|∂C| ≤ k` for processed components -/

section BoundaryBound

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- The external boundary `∂C = N_G(C) \ C` of a vertex subset `C : Finset V`. -/
def boundary (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : Finset V :=
  Finset.univ.filter fun w => w ∉ C ∧ ∃ u ∈ C, G.Adj u w

lemma mem_boundary {C : Finset V} {w : V} :
    w ∈ boundary G C ↔ w ∉ C ∧ ∃ u ∈ C, G.Adj u w := by
  simp [boundary]

/-- The nonempty finite set of tree nodes whose bag contains `v`. -/
def TreeDecomp.occNodes (td : TreeDecomp G ι k) (v : V) : Finset ι :=
  Finset.univ.filter fun t => v ∈ td.bag t

omit [Fintype V] [DecidableRel G.Adj] in
lemma TreeDecomp.occNodes_nonempty (td : TreeDecomp G ι k) (v : V) :
    (td.occNodes v).Nonempty := by
  obtain ⟨t, ht⟩ := td.cover_vert v
  exact ⟨t, by simp [TreeDecomp.occNodes, ht]⟩

/-- A shallowest tree node `td.topNode r v` containing vertex `v`, relative to root `r`. -/
noncomputable def TreeDecomp.topNode (td : TreeDecomp G ι k) (r : ι) (v : V) : ι :=
  (Finset.exists_min_image (td.occNodes v) (fun t => td.T.dist r t)
    (td.occNodes_nonempty v)).choose

omit [Fintype V] [DecidableRel G.Adj] in
lemma TreeDecomp.topNode_mem_bag (td : TreeDecomp G ι k) (r : ι) (v : V) :
    v ∈ td.bag (td.topNode r v) := by
  unfold TreeDecomp.topNode
  have h := (Finset.exists_min_image (td.occNodes v) (fun t => td.T.dist r t)
    (td.occNodes_nonempty v)).choose_spec.1
  simpa [TreeDecomp.occNodes] using h

omit [Fintype V] [DecidableRel G.Adj] in
lemma TreeDecomp.topNode_min_dist (td : TreeDecomp G ι k) (r : ι) (v : V)
    {t : ι} (ht : v ∈ td.bag t) :
    td.T.dist r (td.topNode r v) ≤ td.T.dist r t := by
  unfold TreeDecomp.topNode
  have h := (Finset.exists_min_image (td.occNodes v) (fun t => td.T.dist r t)
    (td.occNodes_nonempty v)).choose_spec.2
  exact h t (by simp [TreeDecomp.occNodes, ht])

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Connectedness of the union of occurrence subtrees `T_C = ⋃_{u ∈ C} T_u` when `G[C]` is connected. -/
lemma union_occ_connected (td : TreeDecomp G ι k) {C : Finset V}
    (hC_conn : (G.induce (C : Set V)).Connected) :
    (td.T.induce {t : ι | ∃ u ∈ C, u ∈ td.bag t}).Connected := by
  let S : Set ι := {t : ι | ∃ u ∈ C, u ∈ td.bag t}
  have hne : Nonempty S := by
    obtain ⟨⟨u, hu⟩⟩ := hC_conn.nonempty
    obtain ⟨t, ht⟩ := td.cover_vert u
    exact ⟨⟨t, u, hu, ht⟩⟩
  refine ⟨fun ⟨t₁, u₁, hu₁, ht₁⟩ ⟨t₂, u₂, hu₂, ht₂⟩ => ?_⟩
  obtain ⟨w⟩ := hC_conn ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
  have lift_step : ∀ {a b : V} (ha : a ∈ C) (hb : b ∈ C) (hab : G.Adj a b)
      {ta tb : ι} (hta : a ∈ td.bag ta) (htb : b ∈ td.bag tb),
      (td.T.induce S).Reachable ⟨ta, a, ha, hta⟩ ⟨tb, b, hb, htb⟩ := by
    intro a b ha hb hab ta tb hta htb
    obtain ⟨tz, hza, hzb⟩ := td.cover_edge hab
    have hr1 : (td.T.induce {t | a ∈ td.bag t}).Reachable ⟨ta, hta⟩ ⟨tz, hza⟩ :=
      td.conn_vert a ⟨ta, hta⟩ ⟨tz, hza⟩
    have hr2 : (td.T.induce {t | b ∈ td.bag t}).Reachable ⟨tz, hzb⟩ ⟨tb, htb⟩ :=
      td.conn_vert b ⟨tz, hzb⟩ ⟨tb, htb⟩
    let incA : (td.T.induce {t | a ∈ td.bag t}) →g (td.T.induce S) :=
      { toFun := fun x => ⟨x.1, a, ha, x.2⟩, map_rel' := id }
    let incB : (td.T.induce {t | b ∈ td.bag t}) →g (td.T.induce S) :=
      { toFun := fun x => ⟨x.1, b, hb, x.2⟩, map_rel' := id }
    have h1 := hr1.map incA
    have h2 := hr2.map incB
    have heq : incA ⟨tz, hza⟩ = incB ⟨tz, hzb⟩ := by ext; rfl
    exact h1.trans (heq ▸ h2)
  have walk_reach : ∀ {x y : (C : Set V)} (p : (G.induce (C : Set V)).Walk x y)
      {tx ty : ι} (htx : x.1 ∈ td.bag tx) (hty : y.1 ∈ td.bag ty),
      (td.T.induce S).Reachable ⟨tx, x.1, x.2, htx⟩ ⟨ty, y.1, y.2, hty⟩ := by
    intro x y p
    induction p with
    | @nil x =>
      intro tx ty htx hty
      have hr := td.conn_vert x.1 ⟨tx, htx⟩ ⟨ty, hty⟩
      let inc : (td.T.induce {t | x.1 ∈ td.bag t}) →g (td.T.induce S) :=
        { toFun := fun z => ⟨z.1, x.1, x.2, z.2⟩, map_rel' := id }
      exact hr.map inc
    | @cons x y z hxy q ih =>
      intro tx tz htx htz
      obtain ⟨ty, hty⟩ := td.cover_vert y.1
      exact (lift_step x.2 y.2 hxy htx hty).trans (ih hty htz)
  exact walk_reach w ht₁ ht₂

/-- **Lemma 1 (General width-`k` boundary bound).**
    If `C` is a connected induced subgraph containing `x`, every `u ∈ C` has `depth(top u) ≥ depth(top x)`,
    and every `w ∈ ∂C` has `depth(top w) ≤ depth(top x)`, then `∂C ∪ {x} ⊆ bag(top x)` and `|∂C| ≤ k`. -/
theorem boundary_subset_top_bag (td : TreeDecomp G ι k) (r : ι)
    {C : Finset V} {x : V}
    (hxC : x ∈ C)
    (hC_conn : (G.induce (C : Set V)).Connected)
    (hC_depth : ∀ u ∈ C, td.T.dist r (td.topNode r x) ≤ td.T.dist r (td.topNode r u))
    (hB_depth : ∀ w ∈ boundary G C, td.T.dist r (td.topNode r w) ≤ td.T.dist r (td.topNode r x)) :
    ∀ w ∈ boundary G C, w ∈ td.bag (td.topNode r x) := by
  let S_C : Set ι := {t : ι | ∃ u ∈ C, u ∈ td.bag t}
  have hSC_conn : (td.T.induce S_C).Connected := union_occ_connected td hC_conn
  have htx_SC : td.topNode r x ∈ S_C := ⟨x, hxC, td.topNode_mem_bag r x⟩
  have htx_min : ∀ t ∈ S_C, td.T.dist r (td.topNode r x) ≤ td.T.dist r t := by
    rintro t ⟨u, huC, hut⟩
    exact (hC_depth u huC).trans (td.topNode_min_dist r u hut)
  intro w hw
  obtain ⟨_, u, huC, huw⟩ := mem_boundary.mp hw
  obtain ⟨z, hzu, hzw⟩ := td.cover_edge huw
  have hz_SC : z ∈ S_C := ⟨u, huC, hzu⟩
  have htx_on : td.topNode r x ∈ (treePath td.isTree r z).support :=
    tree_shallowest_mem_path td.isTree r hSC_conn htx_SC hz_SC htx_min
  have htw_on : td.topNode r w ∈ (treePath td.isTree r z).support :=
    tree_shallowest_mem_path td.isTree r (td.conn_vert w) (td.topNode_mem_bag r w) hzw
      (fun t ht => td.topNode_min_dist r w ht)
  have htx_sub : td.topNode r x ∈ (treePath td.isTree (td.topNode r w) z).support :=
    tree_mem_subpath_of_dist_le td.isTree htx_on htw_on (hB_depth w hw)
  exact treePath_subset_of_connected td.isTree (td.conn_vert w)
    (td.topNode_mem_bag r w) hzw (td.topNode r x) htx_sub

/-- Corollary of Lemma 1: `|∂C| ≤ k` for every processed component at width `k`. -/
theorem boundary_card_le (td : TreeDecomp G ι k) (r : ι)
    {C : Finset V} {x : V}
    (hxC : x ∈ C)
    (hC_conn : (G.induce (C : Set V)).Connected)
    (hC_depth : ∀ u ∈ C, td.T.dist r (td.topNode r x) ≤ td.T.dist r (td.topNode r u))
    (hB_depth : ∀ w ∈ boundary G C, td.T.dist r (td.topNode r w) ≤ td.T.dist r (td.topNode r x)) :
    (boundary G C).card ≤ k := by
  have hsub : insert x (boundary G C) ⊆ td.bag (td.topNode r x) := by
    intro v hv
    rw [Finset.mem_insert] at hv
    rcases hv with rfl | hvb
    · exact td.topNode_mem_bag r v
    · exact boundary_subset_top_bag td r hxC hC_conn hC_depth hB_depth v hvb
  have hx_not_b : x ∉ boundary G C := fun h => (mem_boundary.mp h).1 hxC
  have hcard : (boundary G C).card + 1 ≤ (td.bag (td.topNode r x)).card := by
    rw [← Finset.card_insert_of_notMem hx_not_b]
    exact Finset.card_le_card hsub
  have hw := td.width_le (td.topNode r x)
  omega

end BoundaryBound

end EgLean
