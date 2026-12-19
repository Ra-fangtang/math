import EgLean.TreeDecomp
import Mathlib.Data.List.Sort
import Mathlib.Tactic

namespace EgLean

open SimpleGraph

section ProcessingOrder

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A subset `C ⊆ S` is a connected component of `G[S]` if it is nonempty, connected in `G[C]`,
    and has no edges to `S \ C`. -/
def IsInducedComp (S C : Finset V) : Prop :=
  C ⊆ S ∧ C.Nonempty ∧ (G.induce (C : Set V)).Connected ∧
    ∀ u ∈ C, ∀ v ∈ S, G.Adj u v → v ∈ C

/-- The connected component of `x ∈ S` inside `G[S]`. -/
noncomputable def inducedCompOf (S : Finset V) (x : V) : Finset V :=
  by
    classical
    exact S.filter fun y => ∃ (hx : x ∈ S) (hy : y ∈ S),
      (G.induce (S : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma mem_inducedCompOf_iff {S : Finset V} {x y : V} :
    y ∈ inducedCompOf G S x ↔
      ∃ (hx : x ∈ S) (hy : y ∈ S), (G.induce (S : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  simp only [inducedCompOf, Finset.mem_filter]
  exact ⟨fun h => h.2, fun ⟨hx, hy, hr⟩ => ⟨hy, hx, hy, hr⟩⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma mem_inducedCompOf_self {S : Finset V} {x : V} (hx : x ∈ S) :
    x ∈ inducedCompOf G S x :=
  (mem_inducedCompOf_iff G).mpr ⟨hx, hx, Reachable.refl _⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma inducedCompOf_subset {S : Finset V} {x : V} : inducedCompOf G S x ⊆ S := by
  intro y hy
  exact ((mem_inducedCompOf_iff G).mp hy).2.1

lemma inducedCompOf_isInducedComp {S : Finset V} {x : V} (hx : x ∈ S) :
    IsInducedComp G S (inducedCompOf G S x) := by
  refine ⟨inducedCompOf_subset G, ⟨x, mem_inducedCompOf_self G hx⟩, ?_, ?_⟩
  · have lift_walk : ∀ {a b : (S : Set V)} (p : (G.induce (S : Set V)).Walk a b)
        (ha : a.1 ∈ inducedCompOf G S x),
        ∃ hb : b.1 ∈ inducedCompOf G S x,
          (G.induce (inducedCompOf G S x : Set V)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      intro a b p
      induction p with
      | nil => intro ha; exact ⟨ha, Reachable.refl _⟩
      | @cons a b c hab q ih =>
        intro ha
        have hb : b.1 ∈ inducedCompOf G S x := by
          obtain ⟨_, haS, hra⟩ := (mem_inducedCompOf_iff G).mp ha
          exact (mem_inducedCompOf_iff G).mpr ⟨hx, b.2, hra.trans (Adj.reachable hab)⟩
        obtain ⟨hc, hbc⟩ := ih hb
        have hstep : (G.induce (inducedCompOf G S x : Set V)).Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ := hab
        exact ⟨hc, (Adj.reachable hstep).trans hbc⟩
    have reach_from_x : ∀ (y : V) (hy : y ∈ inducedCompOf G S x),
        (G.induce (inducedCompOf G S x : Set V)).Reachable
          ⟨x, mem_inducedCompOf_self G hx⟩ ⟨y, hy⟩ := by
      intro y hy
      obtain ⟨_, hyS, ⟨w⟩⟩ := (mem_inducedCompOf_iff G).mp hy
      obtain ⟨_, hr⟩ := lift_walk w (mem_inducedCompOf_self G hx)
      exact hr
    have : Nonempty (inducedCompOf G S x : Set V) := ⟨⟨x, mem_inducedCompOf_self G hx⟩⟩
    exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => (reach_from_x a ha).symm.trans (reach_from_x b hb)⟩
  · intro u hu v hvS huv
    obtain ⟨_, huS, hr⟩ := (mem_inducedCompOf_iff G).mp hu
    exact (mem_inducedCompOf_iff G).mpr
      ⟨hx, hvS, hr.trans (Adj.reachable (show (G.induce (S : Set V)).Adj ⟨u, huS⟩ ⟨v, hvS⟩ from huv))⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Two induced components of the same `S` that share a vertex are equal. -/
lemma isInducedComp_eq_of_mem {S C₁ C₂ : Finset V}
    (h1 : IsInducedComp G S C₁) (h2 : IsInducedComp G S C₂)
    {u : V} (hu1 : u ∈ C₁) (hu2 : u ∈ C₂) : C₁ = C₂ := by
  have sub : ∀ {A B : Finset V}, IsInducedComp G S A → IsInducedComp G S B →
      u ∈ A → u ∈ B → A ⊆ B := by
    intro A B hA hB huA huB v hvA
    obtain ⟨w⟩ := hA.2.2.1 ⟨u, huA⟩ ⟨v, hvA⟩
    have walk_in_B : ∀ {a b : (A : Set V)} (p : (G.induce (A : Set V)).Walk a b),
        a.1 ∈ B → b.1 ∈ B := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons a b c hab q ih =>
        intro haB
        exact ih (hB.2.2.2 a.1 haB b.1 (hA.1 b.2) hab)
    exact walk_in_B w huB
  exact Finset.Subset.antisymm (sub h1 h2 hu1 hu2) (sub h2 h1 hu2 hu1)

lemma isInducedComp_eq_inducedCompOf {S C : Finset V} (hC : IsInducedComp G S C)
    {u : V} (hu : u ∈ C) : C = inducedCompOf G S u :=
  isInducedComp_eq_of_mem G hC (inducedCompOf_isInducedComp G (hC.1 hu)) hu
    (mem_inducedCompOf_self G (hC.1 hu))

lemma isInducedComp_disjoint_no_edge {S C₁ C₂ : Finset V}
    (h1 : IsInducedComp G S C₁) (h2 : IsInducedComp G S C₂) (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ ∧ ∀ u ∈ C₁, ∀ v ∈ C₂, ¬ G.Adj u v := by
  have hdisj : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact hne (isInducedComp_eq_of_mem G h1 h2 hu1 hu2)
  refine ⟨hdisj, fun u hu1 v hu2 huv => ?_⟩
  have hv1 : v ∈ C₁ := h1.2.2.2 u hu1 v (h2.1 hu2) huv
  exact Finset.disjoint_left.mp hdisj hv1 hu2

/-- When adding a new vertex `x ∉ S` to `S`, the new component `C_new = inducedCompOf (insert x S) x`
    decomposes as `insert x (children.biUnion id)`, where `children` are the components of `G[S]`
    that have `x` in their boundary! -/
lemma new_comp_decomp {S : Finset V} {x : V} (hxS : x ∉ S) :
    let S' := insert x S
    let C_new := inducedCompOf G S' x
    let children : Finset (Finset V) :=
      (S.filter fun u => G.Adj x u).image (inducedCompOf G S)
    (∀ C ∈ children, IsInducedComp G S C ∧ x ∈ boundary G C ∧ x ∉ C) ∧
    (∀ C₁ ∈ children, ∀ C₂ ∈ children, C₁ ≠ C₂ →
      Disjoint C₁ C₂ ∧ ∀ u ∈ C₁, ∀ v ∈ C₂, ¬ G.Adj u v) ∧
    C_new = insert x (children.biUnion id) := by
  classical
  intro S' C_new children
  have hch_prop : ∀ C ∈ children, IsInducedComp G S C ∧ x ∈ boundary G C ∧ x ∉ C := by
    intro C hC
    rw [Finset.mem_image] at hC
    rcases hC with ⟨u, hu, rfl⟩
    rw [Finset.mem_filter] at hu
    have hcomp := inducedCompOf_isInducedComp G hu.1
    have hx_not : x ∉ inducedCompOf G S u := fun h => hxS (hcomp.1 h)
    refine ⟨hcomp, mem_boundary.mpr ⟨hx_not, u, mem_inducedCompOf_self G hu.1, hu.2.symm⟩, hx_not⟩
  have hch_disj : ∀ C₁ ∈ children, ∀ C₂ ∈ children, C₁ ≠ C₂ →
      Disjoint C₁ C₂ ∧ ∀ u ∈ C₁, ∀ v ∈ C₂, ¬ G.Adj u v := by
    intro C₁ h1 C₂ h2 hne
    exact isInducedComp_disjoint_no_edge G (hch_prop C₁ h1).1 (hch_prop C₂ h2).1 hne
  have hC_eq : C_new = insert x (children.biUnion id) := by
    ext y
    constructor
    · intro hy
      by_cases hyx : y = x
      · simp [hyx]
      · simp only [Finset.mem_insert, hyx, false_or, Finset.mem_biUnion, id_eq]
        obtain ⟨hx', hy', ⟨w⟩⟩ := (mem_inducedCompOf_iff G).mp hy
        have walk_mem : ∀ {b : (S' : Set V)} (p : (G.induce (S' : Set V)).Walk ⟨x, hx'⟩ b),
            b.1 ≠ x → ∃ C ∈ children, b.1 ∈ C := by
          intro b p
          -- Induct on `p.reverse` so we step from the END!
          have aux : ∀ {u v : (S' : Set V)} (q : (G.induce (S' : Set V)).Walk u v),
              v.1 = x → u.1 ≠ x → ∃ C ∈ children, u.1 ∈ C := by
            intro u v q
            induction q with
            | nil => intro hv hu; exact absurd hv hu
            | @cons u m v hum r ih =>
              intro hvx hux
              have huS : u.1 ∈ S := by
                have := u.2; simp only [S', Finset.mem_coe, Finset.mem_insert] at this
                exact this.resolve_left hux
              by_cases hmx : m.1 = x
              · refine ⟨inducedCompOf G S u.1, ?_, mem_inducedCompOf_self G huS⟩
                rw [Finset.mem_image]
                refine ⟨u.1, Finset.mem_filter.mpr ⟨huS, ?_⟩, rfl⟩
                have : G.Adj u.1 x := hmx ▸ hum
                exact this.symm
              · obtain ⟨C, hC_ch, hmC⟩ := ih hvx hmx
                refine ⟨C, hC_ch, (hch_prop C hC_ch).1.2.2.2 m.1 hmC u.1 huS hum.symm⟩
          exact aux p.reverse rfl
        exact walk_mem w hyx
    · intro hy
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hyU
      · exact mem_inducedCompOf_self G (Finset.mem_insert_self y S)
      · rw [Finset.mem_biUnion] at hyU
        rcases hyU with ⟨C, hC_ch, hyC⟩
        have hC_comp := (hch_prop C hC_ch).1
        obtain ⟨_, u, huC, hux⟩ := mem_boundary.mp (hch_prop C hC_ch).2.1
        have hx' : x ∈ S' := Finset.mem_insert_self x S
        have huS' : u ∈ S' := Finset.mem_insert_of_mem (hC_comp.1 huC)
        have hyS' : y ∈ S' := Finset.mem_insert_of_mem (hC_comp.1 hyC)
        have h1 : (G.induce (S' : Set V)).Reachable ⟨x, hx'⟩ ⟨u, huS'⟩ :=
          Adj.reachable hux.symm
        obtain ⟨w⟩ := hC_comp.2.2.1 ⟨u, huC⟩ ⟨y, hyC⟩
        let inc : (G.induce (C : Set V)) →g (G.induce (S' : Set V)) :=
          { toFun := fun z => ⟨z.1, Finset.mem_insert_of_mem (hC_comp.1 z.2)⟩, map_rel' := id }
        have h2 : (G.induce (S' : Set V)).Reachable ⟨u, huS'⟩ ⟨y, hyS'⟩ := ⟨w.map inc⟩
        exact (mem_inducedCompOf_iff G).mpr ⟨hx', hyS', h1.trans h2⟩
  exact ⟨hch_prop, hch_disj, hC_eq⟩

/-- **General Width-`k` Processing Induction Theorem.**
    For ANY finite nonempty simple graph `G` with `HasTreewidthLe G k`, if `Inv : Finset V → Prop`
    is closed under the exact width-`k` component-merging step and implies a nonempty boundary,
    then we derive `False`! (Directly proves both width-3 and width-4 global theorems once `Inv` closes.) -/
theorem contradiction_of_piece_invariant
    [Nonempty V] {k : ℕ}
    (htw : HasTreewidthLe G k)
    (Inv : Finset V → Prop)
    (hstep : ∀ (x : V) (children : Finset (Finset V)) (C_new : Finset V),
      (∀ C ∈ children, C.Nonempty ∧ (G.induce (C : Set V)).Connected ∧ x ∈ boundary G C ∧ Inv C) →
      (∀ C₁ ∈ children, ∀ C₂ ∈ children, C₁ ≠ C₂ →
        Disjoint C₁ C₂ ∧ ∀ u ∈ C₁, ∀ v ∈ C₂, ¬ G.Adj u v) →
      (∀ C ∈ children, x ∉ C) →
      C_new = insert x (children.biUnion id) →
      (boundary G C_new).card ≤ k →
      Inv C_new)
    (hnonempty_bd : ∀ C, Inv C → (boundary G C).Nonempty) :
    False := by
  classical
  rcases htw with ⟨m, ⟨td⟩⟩
  -- Pick any root `r : Fin m` (nonempty because `V` is nonempty and `td.cover_vert` witnesses a node).
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨r, _⟩ := td.cover_vert v₀
  -- Order all vertices by nonincreasing `depth v := td.T.dist r (td.topNode r v)`.
  let depth : V → ℕ := fun v => td.T.dist r (td.topNode r v)
  let le_rel : V → V → Bool := fun u v => decide (depth v ≤ depth u)
  let ord : List V := (Finset.univ : Finset V).toList.mergeSort le_rel
  have hord_perm : ord.Perm (Finset.univ : Finset V).toList := List.mergeSort_perm _ _
  have hord_nd : ord.Nodup := hord_perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hord_mem : ∀ v : V, v ∈ ord := fun v => hord_perm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ v))
  have hord_sorted : ord.Pairwise (fun u v => depth v ≤ depth u) := by
    have hpw := List.pairwise_mergeSort (le := le_rel)
      (by intro a b c hab hbc; simp only [le_rel, decide_eq_true_eq] at hab hbc ⊢; exact le_trans hbc hab)
      (by intro a b; simp only [le_rel, Bool.or_eq_true, decide_eq_true_eq]; exact Nat.le_total _ _)
      (Finset.univ : Finset V).toList
    exact hpw.imp (by intro a b h; simpa [le_rel] using h)
  -- Prefix `P i = (ord.take i).toFinset`.
  let P : ℕ → Finset V := fun i => (ord.take i).toFinset
  have hP_inv : ∀ i ≤ ord.length, ∀ C : Finset V, IsInducedComp G (P i) C → Inv C := by
    intro i hi
    induction i with
    | zero =>
      intro C hC
      have hP0 : P 0 = ∅ := by simp [P]
      rw [hP0] at hC
      obtain ⟨v, hv⟩ := hC.2.1
      exact absurd (hC.1 hv) (Finset.notMem_empty v)
    | succ j ih =>
      have hj : j < ord.length := Nat.lt_of_succ_le hi
      let x : V := ord[j]
      have htake : ord.take (j + 1) = ord.take j ++ [x] := List.take_succ_eq_append_getElem hj
      have hP_succ : P (j + 1) = insert x (P j) := by
        ext v
        simp [P, htake, or_comm]
      have hx_not_Pj : x ∉ P j := by
        simp only [P, List.mem_toFinset]
        intro hmem
        obtain ⟨k_idx, hk_lt, hkx⟩ := List.mem_iff_getElem.mp hmem
        have hk_j : k_idx < j := by rw [List.length_take] at hk_lt; omega
        have hk_ord : k_idx < ord.length := lt_trans hk_j hj
        have heq_elem : ord[k_idx] = ord[j] := by
          rw [List.getElem_take] at hkx
          exact hkx
        have hidx_eq : k_idx = j :=
          congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hord_nd) (a₁ := ⟨k_idx, hk_ord⟩) (a₂ := ⟨j, hj⟩) heq_elem)
        omega
      intro C hC
      by_cases hxC : x ∈ C
      · -- Case 1: `C` is the newly formed component containing `x`!
        have hC_eq : C = inducedCompOf G (insert x (P j)) x := by
          rw [← hP_succ]
          exact isInducedComp_eq_inducedCompOf G hC hxC
        obtain ⟨hch_prop, hch_disj, hdecomp⟩ := new_comp_decomp G hx_not_Pj
        let children : Finset (Finset V) :=
          ((P j).filter fun u => G.Adj x u).image (inducedCompOf G (P j))
        -- Verify Lemma 1 depth hypotheses for `C` and `boundary G C`:
        have hC_depth : ∀ u ∈ C, depth x ≤ depth u := by
          intro u hu
          have huP : u ∈ P (j + 1) := hC.1 hu
          rw [hP_succ, Finset.mem_insert] at huP
          rcases huP with rfl | huPj
          · exact le_rfl
          · simp only [P, List.mem_toFinset] at huPj
            obtain ⟨k_idx, hk_lt, hku⟩ := List.mem_iff_getElem.mp huPj
            have hk_j : k_idx < j := by rw [List.length_take] at hk_lt; omega
            have hku' : ord[k_idx]'(lt_trans hk_j hj) = u := by
              rw [List.getElem_take] at hku
              exact hku
            rw [← hku']
            exact List.pairwise_iff_getElem.mp hord_sorted k_idx j (lt_trans hk_j hj) hj hk_j
        have hB_depth : ∀ w ∈ boundary G C, depth w ≤ depth x := by
          intro w hw
          have hw_not_P : w ∉ P (j + 1) := by
            intro hwP
            obtain ⟨hw_not_C, u, huC, huw⟩ := mem_boundary.mp hw
            exact hw_not_C (hC.2.2.2 u huC w hwP huw)
          obtain ⟨k_idx, hk_lt, hkw⟩ := List.mem_iff_getElem.mp (hord_mem w)
          have hj_lt_k : j < k_idx := by
            by_contra hle
            push Not at hle
            apply hw_not_P
            simp only [P, List.mem_toFinset]
            rw [List.mem_iff_getElem]
            refine ⟨k_idx, by rw [List.length_take]; omega, ?_⟩
            rw [List.getElem_take]
            exact hkw
          rw [← hkw]
          exact List.pairwise_iff_getElem.mp hord_sorted j k_idx hj hk_lt hj_lt_k
        have hbd_le : (boundary G C).card ≤ k :=
          boundary_card_le td r hxC hC.2.2.1 hC_depth hB_depth
        refine hstep x children C ?_ hch_disj (fun D hD => (hch_prop D hD).2.2) (hC_eq.trans hdecomp) hbd_le
        intro D hD
        have hD_comp := (hch_prop D hD).1
        exact ⟨hD_comp.2.1, hD_comp.2.2.1, (hch_prop D hD).2.1, ih (Nat.le_of_lt hj) D hD_comp⟩
      · -- Case 2: `x ∉ C`, so `C` is already an induced component of `P j`!
        have hC_sub : C ⊆ P j := by
          intro u hu
          have huP := hC.1 hu
          rw [hP_succ, Finset.mem_insert] at huP
          exact huP.resolve_left (fun h => hxC (h ▸ hu))
        have hC_old : IsInducedComp G (P j) C :=
          ⟨hC_sub, hC.2.1, hC.2.2.1, fun u hu v hv huv =>
            hC.2.2.2 u hu v (by rw [hP_succ]; exact Finset.mem_insert_of_mem hv) huv⟩
        exact ih (Nat.le_of_lt hj) C hC_old
  -- At `i = ord.length`, `P ord.length = Finset.univ`, so every component has empty boundary!
  have hP_full : P ord.length = Finset.univ := by
    ext v
    simp [P, List.take_length, hord_mem v]
  let C_final := inducedCompOf G Finset.univ v₀
  have hC_final : IsInducedComp G (P ord.length) C_final := by
    rw [hP_full]
    exact inducedCompOf_isInducedComp G (Finset.mem_univ v₀)
  have hinv_final : Inv C_final := hP_inv ord.length le_rfl C_final hC_final
  obtain ⟨w, hw⟩ := hnonempty_bd C_final hinv_final
  obtain ⟨hw_not_C, u, huC, huw⟩ := mem_boundary.mp hw
  have hw_in_C : w ∈ C_final := hC_final.2.2.2 u huC w (by rw [hP_full]; exact Finset.mem_univ w) huw
  exact hw_not_C hw_in_C

end ProcessingOrder

end EgLean
