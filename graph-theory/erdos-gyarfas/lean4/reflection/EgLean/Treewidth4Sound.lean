import EgLean.Treewidth4Core
import EgLean.TreeDecompOrder
import Mathlib.Tactic

namespace EgLean.Tw4

open SimpleGraph

/-! # Soundness of the width-four checker

The theorem `EgLean.checkTw4Closure_sound` accepts any table whose
checker result is true. This module does not import the evaluation of
the concrete table.
-/

/-! ## Section 1: Exact Slot-Graph State Invariant and `emptySlotGraph` -/

/-- Exact isomorphism between an intermediate 5-slot gluing graph `H` and the union
    of slot vertices (`slot : Fin 5 → Option V`) and already-attached child interiors `done`. -/
structure ExactState {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (slot : Fin 5 → Option V) (done : Finset V) (H : AdjGraph) where
  valid : H.valid = true
  n_ge : 5 ≤ H.n
  no_slot_edge : ∀ s t : Nat, s < 5 → t < 5 → H.hasEdge s t = false
  f : Fin H.n → Option V
  f_inj : ∀ i j v, f i = some v → f j = some v → i = j
  f_slot : ∀ s : Fin 5, f ⟨s.val, by omega⟩ = slot s
  f_int_some : ∀ i : Fin H.n, 5 ≤ i.val → ∃ v ∈ done, f i = some v
  f_int_surj : ∀ v ∈ done, ∃ i : Fin H.n, 5 ≤ i.val ∧ f i = some v
  edge_iff : ∀ i j : Fin H.n, (5 ≤ i.val ∨ 5 ≤ j.val) →
    (H.hasEdge i.val j.val = true ↔ ∃ a b : V, f i = some a ∧ f j = some b ∧ G.Adj a b)

/-- Any `ExactState` gives a sound `SlotEmbed` into `G`. -/
def ExactState.toSlotEmbed {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {slot : Fin 5 → Option V}
    {done : Finset V} {H : AdjGraph} (st : ExactState G slot done H) :
    SlotEmbed G H where
  f := st.f
  inj := st.f_inj
  edge_adj := by
    intro i j he
    have hor : 5 ≤ i.val ∨ 5 ≤ j.val := by
      by_contra hlt
      push Not at hlt
      have := st.no_slot_edge i.val j.val hlt.1 hlt.2
      rw [this] at he; contradiction
    exact (st.edge_iff i j hor).mp he

lemma ExactState.slot_live_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {slot : Fin 5 → Option V}
    {done : Finset V} {H : AdjGraph} (st : ExactState G slot done H) (s : Fin 5) :
    0 < H.adj[s.val]!.size ↔ ∃ w : V, slot s = some w ∧ ∃ u ∈ done, G.Adj w u := by
  have hsz := (AdjGraph.valid_spec st.valid).1
  have hn5 := st.n_ge
  have hs5 := s.isLt
  have hs_adj : s.val < H.adj.size := by omega
  rw [getElem!_pos H.adj s.val hs_adj]
  constructor
  · intro hpos
    set v := H.adj[s.val][0]'hpos
    have he : H.hasEdge s.val v = true := hasEdge_iff.mpr ⟨hs_adj, 0, hpos, rfl⟩
    have hv_lt : v < H.n := (AdjGraph.valid_spec st.valid).2.2 s.val v he |>.2.1
    have hv_ge : 5 ≤ v := by
      by_contra hlt
      have := st.no_slot_edge s.val v s.isLt (by omega)
      rw [this] at he; contradiction
    obtain ⟨a, b, ha, hb, hadj⟩ := (st.edge_iff ⟨s.val, by omega⟩ ⟨v, hv_lt⟩ (Or.inr hv_ge)).mp he
    rw [st.f_slot s] at ha
    obtain ⟨u, hu_done, hu_eq⟩ := st.f_int_some ⟨v, hv_lt⟩ hv_ge
    have hbu : b = u := Option.some.inj (hb.symm.trans hu_eq)
    exact ⟨a, ha, u, hu_done, hbu ▸ hadj⟩
  · rintro ⟨w, hsw, u, hu_done, hadj⟩
    obtain ⟨j, hj5, hfj⟩ := st.f_int_surj u hu_done
    have he : H.hasEdge s.val j.val = true :=
      (st.edge_iff ⟨s.val, by omega⟩ j (Or.inr hj5)).mpr ⟨w, u, by rw [st.f_slot s]; exact hsw, hfj, hadj⟩
    obtain ⟨_, k, hk, _⟩ := hasEdge_iff.mp he
    omega

lemma ExactState.deg0_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {slot : Fin 5 → Option V}
    {done : Finset V} {H : AdjGraph} (st : ExactState G slot done H)
    {x : V} (hs0 : slot 0 = some x) :
    H.adj[0]!.size = (G.neighborFinset x ∩ done).card := by
  have hvalid := AdjGraph.valid_spec st.valid
  have hsz := hvalid.1
  have hn5 := st.n_ge
  have h0_adj : 0 < H.adj.size := by omega
  have h0_eq : H.adj[0]! = H.adj[0] := getElem!_pos H.adj 0 h0_adj
  have hnd0 := arrayNoDup_iff.mp (hvalid.2.1 0 (by omega))
  rw [h0_eq] at hnd0 ⊢
  have hmap_ex : ∀ k : Fin H.adj[0].size,
      ∃ (hv : H.adj[0][k.val] < H.n) (u : V),
        u ∈ G.neighborFinset x ∩ done ∧ st.f ⟨H.adj[0][k.val], hv⟩ = some u := by
    intro k
    have he : H.hasEdge 0 H.adj[0][k.val] = true := hasEdge_iff.mpr ⟨h0_adj, k.val, k.isLt, rfl⟩
    have hv_lt : H.adj[0][k.val] < H.n := (hvalid.2.2 0 _ he).2.1
    have hv_ge : 5 ≤ H.adj[0][k.val] := by
      by_contra hlt
      have := st.no_slot_edge 0 H.adj[0][k.val] (by omega) (by omega)
      rw [this] at he; contradiction
    obtain ⟨a, b, ha, hb, hadj⟩ := (st.edge_iff ⟨0, by omega⟩ ⟨H.adj[0][k.val], hv_lt⟩ (Or.inr hv_ge)).mp he
    have hf0 : st.f ⟨0, by omega⟩ = some x := (st.f_slot 0).trans hs0
    rw [hf0] at ha
    have hax : a = x := Option.some.inj ha.symm
    obtain ⟨u, hu_done, hu_eq⟩ := st.f_int_some ⟨H.adj[0][k.val], hv_lt⟩ hv_ge
    have hbu : b = u := Option.some.inj (hb.symm.trans hu_eq)
    refine ⟨hv_lt, u, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x u).mpr (hax ▸ hbu ▸ hadj), hu_done⟩, hu_eq⟩
  let φ : Fin H.adj[0].size → V := fun k => (hmap_ex k).choose_spec.choose
  have hφ_mem : ∀ k : Fin H.adj[0].size, k ∈ (Finset.univ : Finset (Fin H.adj[0].size)) →
      φ k ∈ G.neighborFinset x ∩ done :=
    fun k _ => (hmap_ex k).choose_spec.choose_spec.1
  have hφ_f : ∀ k, st.f ⟨H.adj[0][k.val], (hmap_ex k).choose⟩ = some (φ k) :=
    fun k => (hmap_ex k).choose_spec.choose_spec.2
  have hcard := Finset.card_nbij (s := (Finset.univ : Finset (Fin H.adj[0].size)))
    (t := G.neighborFinset x ∩ done) φ hφ_mem
    (by
      intro k₁ _ k₂ _ heq
      have h1 := hφ_f k₁; rw [heq] at h1
      have hidx := congrArg Fin.val (st.f_inj _ _ _ h1 (hφ_f k₂))
      exact Fin.ext (hnd0 k₁.val k₂.val k₁.isLt k₂.isLt hidx))
    (by
      intro u hu
      rw [Finset.mem_coe, Finset.mem_inter] at hu
      have hadj : G.Adj x u := (G.mem_neighborFinset x u).mp hu.1
      obtain ⟨j, hj5, hfj⟩ := st.f_int_surj u hu.2
      have hf0 : st.f ⟨0, by omega⟩ = some x := (st.f_slot 0).trans hs0
      have he : H.hasEdge 0 j.val = true :=
        (st.edge_iff ⟨0, by omega⟩ j (Or.inr hj5)).mpr ⟨x, u, hf0, hfj, hadj⟩
      obtain ⟨_, k, hk, hkj⟩ := hasEdge_iff.mp he
      refine ⟨⟨k, hk⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      have h1 := hφ_f ⟨k, hk⟩
      have hj_eq : (⟨H.adj[0][k], (hmap_ex ⟨k, hk⟩).choose⟩ : Fin H.n) = j := Fin.ext hkj
      rw [hj_eq] at h1
      exact Option.some.inj (h1.symm.trans hfj))
  simpa using hcard

private lemma emptySlotGraph_valid : emptySlotGraph.valid = true := by decide

def exactState_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (slot : Fin 5 → Option V)
    (hslot_inj : ∀ s t : Fin 5, ∀ v : V, slot s = some v → slot t = some v → s = t) :
    ExactState G slot ∅ emptySlotGraph where
  valid := emptySlotGraph_valid
  n_ge := le_rfl
  no_slot_edge := by
    intro s t hs ht
    unfold AdjGraph.hasEdge emptySlotGraph
    simp [hs]
  f := slot
  f_inj := hslot_inj
  f_slot := fun _ => rfl
  f_int_some := fun i hi => by have := i.isLt; simp [emptySlotGraph] at this; omega
  f_int_surj := fun v hv => by simp at hv
  edge_iff := fun i j hor => by
    have hi := i.isLt; have hj := j.isLt; simp [emptySlotGraph] at hi hj; omega

/-! ## Section 2: Soundness of `attachSlot` -/

private lemma arrayNoDup_push {a : Array Nat} {x : Nat}
    (hnd : arrayNoDup a = true) (hnot : ∀ i (hi : i < a.size), a[i] ≠ x) :
    arrayNoDup (a.push x) = true := by
  rw [arrayNoDup_iff] at hnd ⊢
  intro i j hi hj heq
  simp only [Array.size_push] at hi hj
  by_cases hi' : i < a.size <;> by_cases hj' : j < a.size
  · rw [Array.getElem_push_lt hi', Array.getElem_push_lt hj'] at heq
    exact hnd i j hi' hj' heq
  · have hjeq : j = a.size := by omega
    subst hjeq
    rw [Array.getElem_push_lt hi', Array.getElem_push_eq] at heq
    exact absurd heq (hnot i hi')
  · have hieq : i = a.size := by omega
    subst hieq
    rw [Array.getElem_push_eq, Array.getElem_push_lt hj'] at heq
    exact absurd heq.symm (hnot j hj')
  · omega

private lemma attachSlotRow_spec (trans : Nat → Nat) (row : Array Nat) :
    ∀ (d k : Nat) (acc : Array Nat),
      row.size - k ≤ d → k ≤ row.size →
      arrayNoDup acc = true →
      (∀ i j (hi : i < row.size) (hj : j < row.size), k ≤ i → k ≤ j → trans row[i] = trans row[j] → i = j) →
      (∀ i (hi : i < row.size), k ≤ i → ∀ m (hm : m < acc.size), acc[m] ≠ trans row[i]) →
      let res := attachSlotRow trans row k acc
      arrayNoDup res = true ∧
      (∀ x, (∃ m, ∃ (hm : m < res.size), res[m] = x) ↔
        (∃ m, ∃ (hm : m < acc.size), acc[m] = x) ∨
        (∃ i, ∃ (hi : i < row.size), k ≤ i ∧ trans row[i] = x)) := by
  intro d
  induction d with
  | zero =>
    intro k acc hdk hkle hnd _ _
    have hkeq : k = row.size := by omega
    subst hkeq
    rw [attachSlotRow, dite_eq_right (by omega : ¬ row.size < row.size)]
    refine ⟨hnd, fun x => ⟨Or.inl, ?_⟩⟩
    rintro (h | ⟨i, hi, hle, _⟩)
    · exact h
    · omega
  | succ d ih =>
    intro k acc hdk hkle hnd hinj hdisj
    rw [attachSlotRow]
    by_cases hk : k < row.size
    · rw [dite_eq_left hk]
      have hnd1 : arrayNoDup (acc.push (trans row[k])) = true :=
        arrayNoDup_push hnd (fun m hm => hdisj k hk le_rfl m hm)
      have hdisj1 : ∀ i (hi : i < row.size), k + 1 ≤ i →
          ∀ m (hm : m < (acc.push (trans row[k])).size), (acc.push (trans row[k]))[m] ≠ trans row[i] := by
        intro i hi hki m hm
        by_cases hm' : m < acc.size
        · rw [Array.getElem_push_lt hm']; exact hdisj i hi (by omega) m hm'
        · have hmeq : m = acc.size := by simp at hm; omega
          subst hmeq
          rw [Array.getElem_push_eq]
          intro heq
          have := hinj k i hk hi le_rfl (by omega) heq
          omega
      have hres := ih (k + 1) (acc.push (trans row[k])) (by omega) (by omega) hnd1
        (fun i j hi hj h1 h2 => hinj i j hi hj (by omega) (by omega)) hdisj1
      refine ⟨hres.1, fun x => ?_⟩
      rw [hres.2 x]
      constructor
      · rintro (⟨m, hm, hmx⟩ | ⟨i, hi, hki, hix⟩)
        · by_cases hm' : m < acc.size
          · left; rw [Array.getElem_push_lt hm'] at hmx; exact ⟨m, hm', hmx⟩
          · right; have hmeq : m = acc.size := by simp at hm; omega
            subst hmeq; rw [Array.getElem_push_eq] at hmx
            exact ⟨k, hk, le_rfl, hmx⟩
        · right; exact ⟨i, hi, by omega, hix⟩
      · rintro (⟨m, hm, hmx⟩ | ⟨i, hi, hki, hix⟩)
        · left; exact ⟨m, by simp; omega, by rwa [Array.getElem_push_lt hm]⟩
        · by_cases hik : i = k
          · left; subst hik; exact ⟨acc.size, by simp, by rwa [Array.getElem_push_eq]⟩
          · right; exact ⟨i, hi, by omega, hix⟩
    · rw [dite_eq_right hk]
      refine ⟨hnd, fun x => ⟨Or.inl, ?_⟩⟩
      rintro (h | ⟨i, hi, hle, _⟩)
      · exact h
      · omega

private lemma attachSlotLoop_spec (p : PieceGraph) (hp : p.valid = true)
    (mp : Array Nat) (hmp_sz : mp.size = p.b) (hmp_nd : arrayNoDup mp = true)
    (hmp_lt : ∀ i < p.b, mp[i]! < 5)
    (base : Nat) (hbase5 : 5 ≤ base)
    (adj0 : Array (Array Nat))
    (hadj0_sz : adj0.size = base + (p.g.n - p.b))
    (hadj0_nd : ∀ w < adj0.size, arrayNoDup adj0[w]! = true)
    (hadj0_lt : ∀ w < adj0.size, ∀ m (hm : m < adj0[w]!.size), (adj0[w]!)[m] < base)
    (hadj0_new : ∀ w, base ≤ w → w < adj0.size → adj0[w]! = #[]) :
    let trans (u : Nat) : Nat := if u < p.b then mp[u]! else base + (u - p.b)
    let res := attachSlotLoop p trans 0 adj0
    res.size = adj0.size ∧
    (∀ w < adj0.size, arrayNoDup res[w]! = true) ∧
    (∀ w (_hw : w < adj0.size) (x : Nat),
      (∃ m, ∃ (hm : m < res[w]!.size), (res[w]!)[m] = x) ↔
        (∃ m, ∃ (hm : m < adj0[w]!.size), (adj0[w]!)[m] = x) ∨
        (∃ u < p.g.n, ∃ v < p.g.n, p.g.hasEdge u v = true ∧ trans u = w ∧ trans v = x)) := by
  obtain ⟨hpgv, hb3, hb4, hbn, hterm⟩ := PieceGraph.valid_spec hp
  obtain ⟨hpg_sz, hpg_nd, hpg_sym⟩ := AdjGraph.valid_spec hpgv
  set n' := base + (p.g.n - p.b)
  set trans : Nat → Nat := fun u => if u < p.b then mp[u]! else base + (u - p.b)
  have htrans_lt : ∀ u < p.g.n, trans u < n' := by
    intro u hu
    dsimp [trans]
    split_ifs with hub
    · have := hmp_lt u hub; omega
    · omega
  have htrans_inj : ∀ u₁ u₂, u₁ < p.g.n → u₂ < p.g.n → trans u₁ = trans u₂ → u₁ = u₂ := by
    intro u₁ u₂ hu₁ hu₂ heq
    dsimp [trans] at heq
    by_cases h1 : u₁ < p.b <;> by_cases h2 : u₂ < p.b
    · rw [ite_eq_left h1, ite_eq_left h2] at heq
      have hnd := arrayNoDup_iff.mp hmp_nd
      rw [getElem!_pos mp u₁ (by omega), getElem!_pos mp u₂ (by omega)] at heq
      exact hnd u₁ u₂ (by omega) (by omega) heq
    · rw [ite_eq_left h1, ite_eq_right h2] at heq; have := hmp_lt u₁ h1; omega
    · rw [ite_eq_right h1, ite_eq_left h2] at heq; have := hmp_lt u₂ h2; omega
    · rw [ite_eq_right h1, ite_eq_right h2] at heq; omega
  suffices ∀ d (u : Nat) (adj : Array (Array Nat)),
      p.g.n - u ≤ d → u ≤ p.g.n →
      adj.size = n' →
      (∀ w < n', arrayNoDup adj[w]! = true) →
      (∀ w < n', (∀ u' < u, trans u' ≠ w) → adj[w]! = adj0[w]!) →
      (∀ w < n', ∀ x : Nat,
        (∃ m, ∃ (hm : m < adj[w]!.size), (adj[w]!)[m] = x) ↔
          (∃ m, ∃ (hm : m < adj0[w]!.size), (adj0[w]!)[m] = x) ∨
          (∃ u' < u, ∃ v < p.g.n, p.g.hasEdge u' v = true ∧ trans u' = w ∧ trans v = x)) →
      let res := attachSlotLoop p trans u adj
      res.size = n' ∧
      (∀ w < n', arrayNoDup res[w]! = true) ∧
      (∀ w < n', ∀ x : Nat,
        (∃ m, ∃ (hm : m < res[w]!.size), (res[w]!)[m] = x) ↔
          (∃ m, ∃ (hm : m < adj0[w]!.size), (adj0[w]!)[m] = x) ∨
          (∃ u' < p.g.n, ∃ v < p.g.n, p.g.hasEdge u' v = true ∧ trans u' = w ∧ trans v = x)) by
    have hmain := this p.g.n 0 adj0 le_rfl (Nat.zero_le _) hadj0_sz
      (fun w hw => hadj0_nd w (by omega))
      (fun w hw _ => rfl)
      (fun w hw x => ⟨Or.inl, by rintro (h | ⟨u', hu', _⟩); exact h; omega⟩)
    exact ⟨by omega, fun w hw => hmain.2.1 w (by omega), fun w hw x => hmain.2.2 w (by omega) x⟩
  intro d
  induction d with
  | zero =>
    intro u adj hdu hule hasz hand hunm hmem
    have hueq : u = p.g.n := by omega
    subst hueq
    rw [attachSlotLoop, dite_eq_right (by omega : ¬ p.g.n < p.g.n)]
    exact ⟨hasz, hand, hmem⟩
  | succ d ih =>
    intro u adj hdu hule hasz hand hunm hmem
    rw [attachSlotLoop]
    by_cases hu : u < p.g.n
    · rw [dite_eq_left hu]
      set w₀ := trans u
      have hw₀ : w₀ < n' := htrans_lt u hu
      have hw₀_old : adj[w₀]! = adj0[w₀]! :=
        hunm w₀ hw₀ (fun u' hu' heq => by have := htrans_inj u' u (by omega) hu heq; omega)
      set row := p.g.adj[u]!
      have hrow_eq : row = p.g.adj[u]'(by omega) := getElem!_pos p.g.adj u (by omega)
      have hrow_nd := arrayNoDup_iff.mp (hpg_nd u hu)
      have hrow_lt : ∀ k (hk : k < row.size), row[k] < p.g.n := by
        intro k hk
        have he : p.g.hasEdge u row[k] = true :=
          hasEdge_iff.mpr ⟨by omega, k, by rwa [← hrow_eq], by simp [hrow_eq]⟩
        exact (hpg_sym u _ he).2.1
      have hrow_spec := attachSlotRow_spec trans row row.size 0 adj[w₀]!
        le_rfl (Nat.zero_le _) (hand w₀ hw₀)
        (by
          intro i j hi hj _ _ heq
          have hv := htrans_inj _ _ (hrow_lt i hi) (hrow_lt j hj) heq
          exact hrow_nd i j hi hj hv)
        (by
          intro i hi _ m hm
          simp only [hw₀_old] at hm ⊢
          have hm_lt : (adj0[w₀]!)[m] < base := hadj0_lt w₀ (by omega) m hm
          by_cases hub : u < p.b
          · have he : p.g.hasEdge u row[i] = true :=
              hasEdge_iff.mpr ⟨by omega, i, by rwa [← hrow_eq], by simp [hrow_eq]⟩
            have hv_ge : p.b ≤ row[i] := (hterm u hub).2 _ he
            have htv_ge : base ≤ trans row[i] := by
              dsimp [trans]; rw [ite_eq_right (by omega : ¬ row[i] < p.b)]; omega
            omega
          · have hw₀_ge : base ≤ w₀ := by
              dsimp [w₀, trans]; rw [ite_eq_right hub]; omega
            have hempty : adj0[w₀]! = #[] := hadj0_new w₀ hw₀_ge (by omega)
            rw [hempty] at hm; simp at hm)
      set adj' := adj.modify w₀ (fun cur => attachSlotRow trans row 0 cur)
      have hadj'_sz : adj'.size = n' := by simp [adj', hasz]
      have hadj'_at : ∀ w (hw : w < n'),
          adj'[w]! = if w = w₀ then attachSlotRow trans row 0 adj[w₀]! else adj[w]! := by
        intro w hw
        rw [getElem!_pos adj' w (by omega)]
        dsimp [adj']
        rw [Array.getElem_modify]
        by_cases heq : w = w₀
        · subst heq
          rw [ite_eq_left rfl, ite_eq_left rfl, getElem!_pos adj w₀ (by omega)]
        · rw [ite_eq_right (Ne.symm heq), ite_eq_right heq, getElem!_pos adj w (by omega)]
      apply ih (u + 1) adj' (by omega) (by omega) hadj'_sz
      · intro w hw
        rw [hadj'_at w hw]
        split_ifs with heq
        · exact hrow_spec.1
        · exact hand w hw
      · intro w hw hne
        rw [hadj'_at w hw, ite_eq_right (by intro heq; exact hne u (by omega) heq.symm)]
        exact hunm w hw (fun u' hu' => hne u' (by omega))
      · intro w hw x
        rw [hadj'_at w hw]
        split_ifs with heq
        · subst heq
          rw [hrow_spec.2 x]
          constructor
          · rintro (h | ⟨k, hk, _, hkx⟩)
            · rw [hw₀_old] at h; exact Or.inl h
            · right
              have he : p.g.hasEdge u row[k] = true :=
                hasEdge_iff.mpr ⟨by omega, k, by rwa [← hrow_eq], by simp [hrow_eq]⟩
              exact ⟨u, by omega, row[k], hrow_lt k hk, he, rfl, hkx⟩
          · rintro (h | ⟨u', hu', v, hv, huv, htu, htv⟩)
            · left; rwa [hw₀_old]
            · have hu'u : u' = u := htrans_inj u' u (by omega) hu htu
              subst hu'u
              right
              obtain ⟨_, k, hk, hkv⟩ := hasEdge_iff.mp huv
              refine ⟨k, by rwa [hrow_eq], Nat.zero_le _, ?_⟩
              have hvk : row[k]'(by rwa [hrow_eq]) = v := by simp only [hrow_eq]; exact hkv
              rwa [hvk]
        · rw [hmem w hw x]
          constructor
          · rintro (h | ⟨u', hu', v, hv, huv, htu, htv⟩)
            · exact Or.inl h
            · exact Or.inr ⟨u', by omega, v, hv, huv, htu, htv⟩
          · rintro (h | ⟨u', hu', v, hv, huv, htu, htv⟩)
            · exact Or.inl h
            · have hne : u' ≠ u := by intro h; subst h; exact heq htu.symm
              exact Or.inr ⟨u', by omega, v, hv, huv, htu, htv⟩
    · rw [dite_eq_right hu]
      have hueq : u = p.g.n := by omega
      subst hueq
      exact ⟨hasz, hand, hmem⟩

/-- Attaching a fresh disjoint non-adjacent child `C` preserves `ExactState`. -/
def exactState_attach {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {slot : Fin 5 → Option V} {done : Finset V} {H : AdjGraph}
    (st : ExactState G slot done H)
    (hslot_inj : ∀ s t : Fin 5, ∀ v : V, slot s = some v → slot t = some v → s = t)
    {C : Finset V} {p : PieceGraph} {mp : Array Nat}
    (hp : p.valid = true)
    (iso : PieceIso G C p)
    (hdisj : Disjoint done C)
    (hnoadj : ∀ a ∈ done, ∀ b ∈ C, ¬ G.Adj a b)
    (hslot_not_C : ∀ s : Fin 5, ∀ v : V, slot s = some v → v ∉ C)
    (hmp_sz : mp.size = p.b) (hmp_nd : arrayNoDup mp = true)
    (hmp_slot : ∀ u < p.b, ∃ (hs : mp[u]! < 5) (hun : u < p.g.n),
      slot ⟨mp[u]!, hs⟩ = some (iso.f ⟨u, hun⟩)) :
    ExactState G slot (done ∪ C) (attachSlot H p mp) := by
  obtain ⟨hpgv, hb3, hb4, hbn, hterm⟩ := PieceGraph.valid_spec hp
  obtain ⟨hpg_sz, _, hpg_sym⟩ := AdjGraph.valid_spec hpgv
  obtain ⟨hH_sz, hH_nd, hH_sym⟩ := AdjGraph.valid_spec st.valid
  set base := H.n
  have hbase5 : 5 ≤ base := st.n_ge
  set intCount := p.g.n - p.b
  set n' := base + intCount
  set adj0 := H.adj ++ Array.replicate intCount #[]
  set trans : Nat → Nat := fun u => if u < p.b then mp[u]! else base + (u - p.b)
  have hmp_lt : ∀ i < p.b, mp[i]! < 5 := fun i hi => (hmp_slot i hi).choose
  have hadj0_sz : adj0.size = n' := by simp [adj0, hH_sz, base, n']
  have hadj0_lt_base : ∀ w (hw : w < base), adj0[w]! = H.adj[w]'(by omega) := by
    intro w hw
    rw [getElem!_pos adj0 w (by omega)]
    dsimp [adj0]; rw [Array.getElem_append_left (by omega)]
  have hadj0_ge_base : ∀ w (hw1 : base ≤ w) (hw2 : w < n'), adj0[w]! = #[] := by
    intro w hw1 hw2
    rw [getElem!_pos adj0 w (by omega)]
    dsimp [adj0]
    rw [Array.getElem_append_right (by omega), Array.getElem_replicate]
  have hloop := attachSlotLoop_spec p hp mp hmp_sz hmp_nd hmp_lt base hbase5 adj0 hadj0_sz
    (by
      intro w hw
      by_cases hwb : w < base
      · rw [hadj0_lt_base w hwb, ← getElem!_pos H.adj w (by omega)]; exact hH_nd w hwb
      · rw [hadj0_ge_base w (by omega) (by omega)]; decide)
    (by
      intro w hw m hm
      by_cases hwb : w < base
      · have hrow := hadj0_lt_base w hwb
        simp only [hrow] at hm ⊢
        have he : H.hasEdge w (H.adj[w]'(by omega))[m] = true :=
          hasEdge_iff.mpr ⟨by omega, m, hm, rfl⟩
        exact (hH_sym w _ he).2.1
      · have hrow := hadj0_ge_base w (by omega) (by omega)
        simp only [hrow, Array.size_empty] at hm; omega)
    (fun w hw1 hw2 => hadj0_ge_base w hw1 (by omega))
  set H' := attachSlot H p mp
  have hH'_n : H'.n = n' := rfl
  have hH'_sz : H'.adj.size = n' := by
    change (attachSlotLoop p trans 0 adj0).size = n'
    rw [hloop.1, hadj0_sz]
  have hH'_edge : ∀ w x, H'.hasEdge w x = true ↔
      (w < base ∧ H.hasEdge w x = true) ∨
      (∃ u < p.g.n, ∃ v < p.g.n, p.g.hasEdge u v = true ∧ trans u = w ∧ trans v = x) := by
    intro w x
    rw [hasEdge_iff]
    have arr_mem_eq : ∀ {a b : Array Nat} (hab : a = b) {x : Nat},
        (∃ m, ∃ (hm : m < a.size), a[m] = x) ↔ (∃ m, ∃ (hm : m < b.size), b[m] = x) := by
      rintro a _ rfl _; exact Iff.rfl
    constructor
    · rintro ⟨hw, m, hm, hmx⟩
      have hw0 : w < adj0.size := by omega
      have hrow_eq : (attachSlotLoop p trans 0 adj0)[w]! = H'.adj[w] := getElem!_pos H'.adj w hw
      have hmem := (hloop.2.2 w hw0 x).mp ((arr_mem_eq hrow_eq).mpr ⟨m, hm, hmx⟩)
      rcases hmem with ⟨m0, hm0, hm0x⟩ | hnew
      · by_cases hwb : w < base
        · left
          have hrow := hadj0_lt_base w hwb
          obtain ⟨m1, hm1, hm1x⟩ := (arr_mem_eq hrow).mp ⟨m0, hm0, hm0x⟩
          exact ⟨hwb, hasEdge_iff.mpr ⟨by omega, m1, hm1, hm1x⟩⟩
        · have hrow := hadj0_ge_base w (by omega) (by omega)
          simp only [hrow, Array.size_empty] at hm0; omega
      · exact Or.inr hnew
    · rintro (⟨hwb, he⟩ | ⟨u, hu, v, hv, huv, htu, htv⟩)
      · have hw : w < H'.adj.size := by omega
        have hw0 : w < adj0.size := by omega
        obtain ⟨_, m0, hm0, hm0x⟩ := hasEdge_iff.mp he
        have hm0' : ∃ m, ∃ (hm : m < adj0[w]!.size), (adj0[w]!)[m] = x :=
          (arr_mem_eq (hadj0_lt_base w hwb)).mpr ⟨m0, hm0, hm0x⟩
        have hrow_eq : (attachSlotLoop p trans 0 adj0)[w]! = H'.adj[w] := getElem!_pos H'.adj w hw
        obtain ⟨m, hm, hmx⟩ := (arr_mem_eq hrow_eq).mp ((hloop.2.2 w hw0 x).mpr (Or.inl hm0'))
        exact ⟨hw, m, hm, hmx⟩
      · have htu_lt : trans u < n' := by
          dsimp [trans]; split_ifs with hub
          · have := hmp_lt u hub; omega
          · omega
        have hw : w < H'.adj.size := by omega
        have hw0 : w < adj0.size := by omega
        have hrow_eq : (attachSlotLoop p trans 0 adj0)[w]! = H'.adj[w] := getElem!_pos H'.adj w hw
        obtain ⟨m, hm, hmx⟩ := (arr_mem_eq hrow_eq).mp ((hloop.2.2 w hw0 x).mpr (Or.inr ⟨u, hu, v, hv, huv, htu, htv⟩))
        exact ⟨hw, m, hm, hmx⟩
  have htrans_lt : ∀ u < p.g.n, trans u < n' := by
    intro u hu; dsimp [trans]; split_ifs with hub
    · have := hmp_lt u hub; omega
    · omega
  have htrans_inj : ∀ u₁ u₂, u₁ < p.g.n → u₂ < p.g.n → trans u₁ = trans u₂ → u₁ = u₂ := by
    intro u₁ u₂ hu₁ hu₂ heq
    dsimp [trans] at heq
    by_cases h1 : u₁ < p.b <;> by_cases h2 : u₂ < p.b
    · rw [ite_eq_left h1, ite_eq_left h2] at heq
      have hnd := arrayNoDup_iff.mp hmp_nd
      rw [getElem!_pos mp u₁ (by omega), getElem!_pos mp u₂ (by omega)] at heq
      exact hnd u₁ u₂ (by omega) (by omega) heq
    · rw [ite_eq_left h1, ite_eq_right h2] at heq; have := hmp_lt u₁ h1; omega
    · rw [ite_eq_right h1, ite_eq_left h2] at heq; have := hmp_lt u₂ h2; omega
    · rw [ite_eq_right h1, ite_eq_right h2] at heq; omega
  have hH'_valid : H'.valid = true := by
    simp only [AdjGraph.valid, Bool.and_eq_true, beq_iff_eq, allNat_eq_true,
      decide_eq_true_eq, bne_iff_ne]
    refine ⟨hH'_sz, fun w hw => ⟨hloop.2.1 w (by omega), fun k hk => ?_⟩⟩
    have hw_adj : w < H'.adj.size := by omega
    rw [getElem!_pos H'.adj w hw_adj] at hk ⊢
    set x := H'.adj[w][k]'hk
    have hkx : H'.adj[w][k]! = x := getElem!_pos H'.adj[w] k hk
    rw [hkx]
    have he : H'.hasEdge w x = true := hasEdge_iff.mpr ⟨hw_adj, k, hk, rfl⟩
    rcases (hH'_edge w x).mp he with ⟨hwb, hHe⟩ | ⟨u, hu, v, hv, huv, htu, htv⟩
    · obtain ⟨_, hx_lt, hne, hsym⟩ := hH_sym w x hHe
      refine ⟨⟨by omega, hne.symm⟩, (hH'_edge x w).mpr (Or.inl ⟨hx_lt, hsym⟩)⟩
    · obtain ⟨_, _, huv_ne, hpsym⟩ := hpg_sym u v huv
      have hxw_ne : x ≠ w := by
        intro heq; exact huv_ne (htrans_inj u v hu hv (htu.trans (heq.symm.trans htv.symm)))
      exact ⟨⟨htv ▸ htrans_lt v hv, hxw_ne⟩,
        (hH'_edge x w).mpr (Or.inr ⟨v, hv, u, hu, hpsym, htv, htu⟩)⟩
  have hH'_noslot : ∀ s t : Nat, s < 5 → t < 5 → H'.hasEdge s t = false := by
    intro s t hs ht
    by_contra hne
    have he : H'.hasEdge s t = true := by
      cases h : H'.hasEdge s t
      · exact absurd h hne
      · rfl
    rcases (hH'_edge s t).mp he with ⟨_, hHe⟩ | ⟨u, hu, v, hv, huv, htu, htv⟩
    · rw [st.no_slot_edge s t hs ht] at hHe; contradiction
    · have hub : u < p.b := by
        by_contra hge; dsimp [trans] at htu; rw [ite_eq_right hge] at htu; omega
      have hvb : v < p.b := by
        by_contra hge; dsimp [trans] at htv; rw [ite_eq_right hge] at htv; omega
      have := (hterm u hub).2 v huv
      omega
  let f' : Fin H'.n → Option V := fun i =>
    if hi : i.val < base then st.f ⟨i.val, hi⟩
    else some (iso.f ⟨p.b + (i.val - base), by omega⟩)
  have hf'_old_not_C : ∀ i : Fin H.n, ∀ v, st.f i = some v → v ∉ C := by
    intro i v hfv
    by_cases hi5 : i.val < 5
    · rw [st.f_slot ⟨i.val, hi5⟩] at hfv
      exact hslot_not_C ⟨i.val, hi5⟩ v hfv
    · obtain ⟨w, hw_done, hfw⟩ := st.f_int_some i (by omega)
      have hvw : v = w := Option.some.inj (hfv.symm.trans hfw)
      rw [hvw]; exact Finset.disjoint_left.mp hdisj hw_done
  have hf'_trans : ∀ u (hu : u < p.g.n), f' ⟨trans u, htrans_lt u hu⟩ = some (iso.f ⟨u, hu⟩) := by
    intro u hu
    dsimp only [f']
    by_cases hub : u < p.b
    · have htu : trans u = mp[u]! := by dsimp [trans]; rw [ite_eq_left hub]
      obtain ⟨hs, hun, hsm⟩ := hmp_slot u hub
      have hlt : trans u < base := by omega
      rw [dite_eq_left hlt]
      have hfi : st.f ⟨trans u, hlt⟩ = slot ⟨mp[u]!, hs⟩ := by
        have := st.f_slot ⟨mp[u]!, hs⟩
        convert this using 2; exact Fin.ext htu
      rw [hfi, hsm]
    · have htu : trans u = base + (u - p.b) := by dsimp [trans]; rw [ite_eq_right hub]
      have hge : ¬ trans u < base := by omega
      rw [dite_eq_right hge]
      congr 2; apply Fin.ext; dsimp only; omega
  refine {
    valid := hH'_valid
    n_ge := by omega
    no_slot_edge := hH'_noslot
    f := f'
    f_inj := by
      intro i j v hfi hfj
      dsimp only [f'] at hfi hfj
      by_cases hi : i.val < base <;> by_cases hj : j.val < base
      · rw [dite_eq_left hi] at hfi; rw [dite_eq_left hj] at hfj
        exact Fin.ext (congrArg (Fin.val : Fin H.n → Nat) (st.f_inj ⟨i.val, hi⟩ ⟨j.val, hj⟩ v hfi hfj))
      · rw [dite_eq_left hi] at hfi; rw [dite_eq_right hj] at hfj
        have hvC : v ∈ C := by
          have := Option.some.inj hfj.symm
          rw [this]; exact (iso.int_iff _).mp (by dsimp; omega)
        exact absurd hvC (hf'_old_not_C ⟨i.val, hi⟩ v hfi)
      · rw [dite_eq_right hi] at hfi; rw [dite_eq_left hj] at hfj
        have hvC : v ∈ C := by
          have := Option.some.inj hfi.symm
          rw [this]; exact (iso.int_iff _).mp (by dsimp; omega)
        exact absurd hvC (hf'_old_not_C ⟨j.val, hj⟩ v hfj)
      · rw [dite_eq_right hi] at hfi; rw [dite_eq_right hj] at hfj
        have heq := congrArg (Fin.val : Fin p.g.n → Nat) (iso.inj (Option.some.inj (hfi.trans hfj.symm)))
        dsimp only at heq
        exact Fin.ext (by omega)
    f_slot := by
      intro s
      dsimp only [f']
      rw [dite_eq_left (by omega : s.val < base)]
      exact st.f_slot s
    f_int_some := by
      intro i hi5
      dsimp only [f']
      split_ifs with hi
      · obtain ⟨v, hv, hfv⟩ := st.f_int_some ⟨i.val, hi⟩ hi5
        exact ⟨v, Finset.mem_union_left C hv, hfv⟩
      · refine ⟨iso.f ⟨p.b + (i.val - base), by omega⟩,
          Finset.mem_union_right done ((iso.int_iff _).mp (by dsimp; omega)), rfl⟩
    f_int_surj := by
      intro v hv
      rw [Finset.mem_union] at hv
      rcases hv with hvd | hvC
      · obtain ⟨i, hi5, hfi⟩ := st.f_int_surj v hvd
        exact ⟨⟨i.val, by omega⟩, hi5, by dsimp [f']; rw [dite_eq_left i.isLt]; exact hfi⟩
      · obtain ⟨u, hub, hfu⟩ := iso.surj_C v hvC
        refine ⟨⟨base + (u.val - p.b), by omega⟩, by dsimp; omega, ?_⟩
        dsimp only [f']
        rw [dite_eq_right (by omega : ¬ base + (u.val - p.b) < base)]
        congr 1; convert hfu using 2; exact Fin.ext (by dsimp; omega)
    edge_iff := by
      intro i j hor
      rw [hH'_edge i.val j.val]
      constructor
      · rintro (⟨hib, hHe⟩ | ⟨u, hu, v, hv, huv, htu, htv⟩)
        · have hjb : j.val < base := (hH_sym i.val j.val hHe).2.1
          obtain ⟨a, b, ha, hb, hadj⟩ := (st.edge_iff ⟨i.val, hib⟩ ⟨j.val, hjb⟩ hor).mp hHe
          exact ⟨a, b, by dsimp [f']; rw [dite_eq_left hib]; exact ha,
            by dsimp [f']; rw [dite_eq_left hjb]; exact hb, hadj⟩
        · have hfi : f' i = some (iso.f ⟨u, hu⟩) := by
            have := hf'_trans u hu
            convert this using 2; exact Fin.ext htu.symm
          have hfj : f' j = some (iso.f ⟨v, hv⟩) := by
            have := hf'_trans v hv
            convert this using 2; exact Fin.ext htv.symm
          exact ⟨iso.f ⟨u, hu⟩, iso.f ⟨v, hv⟩, hfi, hfj, iso.hasEdge_imp_adj hp huv⟩
      · rintro ⟨a, b, hfa, hfb, hadj⟩
        by_cases hib : i.val < base <;> by_cases hjb : j.val < base
        · left
          dsimp only [f'] at hfa hfb
          rw [dite_eq_left hib] at hfa
          rw [dite_eq_left hjb] at hfb
          exact ⟨hib, (st.edge_iff ⟨i.val, hib⟩ ⟨j.val, hjb⟩ hor).mpr ⟨a, b, hfa, hfb, hadj⟩⟩
        · -- `i < base`, `base ≤ j` (`b ∈ C`)
          dsimp only [f'] at hfa hfb
          rw [dite_eq_left hib] at hfa
          rw [dite_eq_right hjb] at hfb
          set v := p.b + (j.val - base)
          have hv_n : v < p.g.n := by omega
          have hbv : b = iso.f ⟨v, hv_n⟩ := Option.some.inj hfb.symm
          have hbC : b ∈ C := hbv ▸ (iso.int_iff ⟨v, hv_n⟩).mp (by dsimp [v]; omega)
          by_cases hi5 : i.val < 5
          · right
            have ha_not_C : a ∉ C := hf'_old_not_C ⟨i.val, hib⟩ a hfa
            have ha_bd : a ∈ boundary G C := mem_boundary.mpr ⟨ha_not_C, b, hbC, hadj.symm⟩
            obtain ⟨u, hub, hfu⟩ := iso.surj_bd a ha_bd
            obtain ⟨hs, hun, hsm⟩ := hmp_slot u.val hub
            have hs_eq : (⟨mp[u.val]!, hs⟩ : Fin 5) = ⟨i.val, hi5⟩ := by
              apply hslot_inj _ _ a
              · rw [hsm, hfu]
              · rw [← st.f_slot ⟨i.val, hi5⟩]; exact hfa
            have htu : trans u.val = i.val := by
              dsimp [trans]; rw [ite_eq_left hub]; exact congrArg Fin.val hs_eq
            have htv : trans v = j.val := by
              dsimp [trans]; rw [ite_eq_right (by omega : ¬ v < p.b)]; omega
            have huv : p.g.hasEdge u.val v = true :=
              (iso.edge_iff u ⟨v, hv_n⟩ (Or.inr (by dsimp [v]; omega))).mp (by rw [hfu, ← hbv]; exact hadj)
            exact ⟨u.val, u.isLt, v, hv_n, huv, htu, htv⟩
          · obtain ⟨a', ha'_done, hfa'⟩ := st.f_int_some ⟨i.val, hib⟩ (by dsimp; omega)
            have haa' : a = a' := Option.some.inj (hfa.symm.trans hfa')
            exact absurd hadj (hnoadj a (haa' ▸ ha'_done) b hbC)
        · -- `base ≤ i` (`a ∈ C`), `j < base`
          dsimp only [f'] at hfa hfb
          rw [dite_eq_right hib] at hfa
          rw [dite_eq_left hjb] at hfb
          set u := p.b + (i.val - base)
          have hu_n : u < p.g.n := by omega
          have hau : a = iso.f ⟨u, hu_n⟩ := Option.some.inj hfa.symm
          have haC : a ∈ C := hau ▸ (iso.int_iff ⟨u, hu_n⟩).mp (by dsimp [u]; omega)
          by_cases hj5 : j.val < 5
          · right
            have hb_not_C : b ∉ C := hf'_old_not_C ⟨j.val, hjb⟩ b hfb
            have hb_bd : b ∈ boundary G C := mem_boundary.mpr ⟨hb_not_C, a, haC, hadj⟩
            obtain ⟨v, hvb, hfv⟩ := iso.surj_bd b hb_bd
            obtain ⟨hs, hvn, hsm⟩ := hmp_slot v.val hvb
            have hs_eq : (⟨mp[v.val]!, hs⟩ : Fin 5) = ⟨j.val, hj5⟩ := by
              apply hslot_inj _ _ b
              · rw [hsm, hfv]
              · rw [← st.f_slot ⟨j.val, hj5⟩]; exact hfb
            have htu : trans u = i.val := by
              dsimp [trans]; rw [ite_eq_right (by omega : ¬ u < p.b)]; omega
            have htv : trans v.val = j.val := by
              dsimp [trans]; rw [ite_eq_left hvb]; exact congrArg Fin.val hs_eq
            have huv : p.g.hasEdge u v.val = true :=
              (iso.edge_iff ⟨u, hu_n⟩ v (Or.inl (by dsimp [u]; omega))).mp (by rw [← hau, hfv]; exact hadj)
            exact ⟨u, hu_n, v.val, v.isLt, huv, htu, htv⟩
          · obtain ⟨b', hb'_done, hfb'⟩ := st.f_int_some ⟨j.val, hjb⟩ (by dsimp; omega)
            have hbb' : b = b' := Option.some.inj (hfb.symm.trans hfb')
            exact absurd hadj.symm (hnoadj b (hbb' ▸ hb'_done) a haC)
        · -- `base ≤ i`, `base ≤ j`
          right
          dsimp only [f'] at hfa hfb
          rw [dite_eq_right hib] at hfa
          rw [dite_eq_right hjb] at hfb
          set u := p.b + (i.val - base)
          set v := p.b + (j.val - base)
          have hu_n : u < p.g.n := by omega
          have hv_n : v < p.g.n := by omega
          have hau : a = iso.f ⟨u, hu_n⟩ := Option.some.inj hfa.symm
          have hbv : b = iso.f ⟨v, hv_n⟩ := Option.some.inj hfb.symm
          have htu : trans u = i.val := by dsimp [trans]; rw [ite_eq_right (by omega : ¬ u < p.b)]; omega
          have htv : trans v = j.val := by dsimp [trans]; rw [ite_eq_right (by omega : ¬ v < p.b)]; omega
          have huv : p.g.hasEdge u v = true :=
            (iso.edge_iff ⟨u, hu_n⟩ ⟨v, hv_n⟩ (Or.inl (by dsimp [u]; omega))).mp (by rw [← hau, ← hbv]; exact hadj)
          exact ⟨u, hu_n, v, hv_n, huv, htu, htv⟩
  }

/-! ## Section 3: `addEdge`, `addEdgesFrom0`, `stripToPiece`, and `finishSlot_sound` -/

lemma hasValidatedCycleAt_sound {V : Type*} {G : SimpleGraph V} {H : AdjGraph}
    (emb : SlotEmbed G H) {start : Nat} (h : hasValidatedCycleAt H start = true) :
    HasDyadic4 G := by
  unfold hasValidatedCycleAt at h
  cases ho : oracleFindCycle H start with
  | none => rw [ho] at h; contradiction
  | some cyc =>
    rw [ho] at h
    exact isValidForbiddenCycle_sound emb h

lemma hasValidatedCycleOnShared_sound {V : Type*} {G : SimpleGraph V} {g gNext : AdjGraph}
    {mp : Array Nat} (emb : SlotEmbed G gNext)
    (h : hasValidatedCycleOnShared g gNext mp = true) : HasDyadic4 G := by
  unfold hasValidatedCycleOnShared at h
  obtain ⟨s, _, hs⟩ := anyNat_eq_true.mp h
  simp only [Bool.and_eq_true] at hs
  exact hasValidatedCycleAt_sound emb hs.2

lemma addEdge_spec {g : AdjGraph} (hg : g.valid = true) {u v : Nat}
    (hu : u < g.n) (hv : v < g.n) (huv : u ≠ v) :
    let g' := addEdge g u v
    g'.n = g.n ∧ g'.valid = true ∧
    (∀ a b, g'.hasEdge a b = true ↔ g.hasEdge a b = true ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧
    (∀ w < g.n, 0 < g'.adj[w]!.size ↔ 0 < g.adj[w]!.size ∨ w = u ∨ w = v) := by
  obtain ⟨hsz, hnd, hsym⟩ := AdjGraph.valid_spec hg
  unfold addEdge
  by_cases he : g.hasEdge u v = true
  · have hcond : (u < g.n && v < g.n && u != v && !g.hasEdge u v) = false := by simp [he]
    rw [ite_eq_right (by simp [hcond])]
    have he_sym : g.hasEdge v u = true := (hsym u v he).2.2.2
    refine ⟨rfl, hg, fun a b => ⟨Or.inl, ?_⟩, fun w hw => ⟨Or.inl, ?_⟩⟩
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h
      · exact he
      · exact he_sym
    · rintro (h | rfl | rfl)
      · exact h
      · obtain ⟨ha, k, hk, _⟩ := hasEdge_iff.mp he; rw [getElem!_pos g.adj w ha]; omega
      · obtain ⟨ha, k, hk, _⟩ := hasEdge_iff.mp he_sym; rw [getElem!_pos g.adj w ha]; omega
  · have he_f : g.hasEdge u v = false := by cases h : g.hasEdge u v <;> simp_all
    have he_sym_f : g.hasEdge v u = false := by
      by_contra h; have ht : g.hasEdge v u = true := by cases hh : g.hasEdge v u <;> simp_all
      rw [(hsym v u ht).2.2.2] at he_f; contradiction
    have hcond : (u < g.n && v < g.n && u != v && !g.hasEdge u v) = true := by
      simp [hu, hv, huv, he_f]
    rw [ite_eq_left (by simp [hcond])]
    set adj1 := g.adj.modify u (·.push v)
    set adj2 := adj1.modify v (·.push u)
    set g' : AdjGraph := { n := g.n, adj := adj2 }
    have hadj1_sz : adj1.size = g.n := by simp [adj1, hsz]
    have hadj2_sz : adj2.size = g.n := by simp [adj2, hadj1_sz]
    have hg'_sz : g'.adj.size = g.n := hadj2_sz
    have hrow : ∀ w (hw : w < g.n),
        g'.adj[w]'(by omega) =
          if w = v then (g.adj[v]'(by omega)).push u
          else if w = u then (g.adj[u]'(by omega)).push v
          else g.adj[w]'(by omega) := by
      intro w hw
      change adj2[w]'(by omega) = _
      dsimp [adj2, adj1]
      rw [Array.getElem_modify]
      by_cases hwv : w = v
      · subst hwv
        rw [ite_eq_left rfl, ite_eq_left rfl, Array.getElem_modify, ite_eq_right huv]
      · have hvw : v ≠ w := Ne.symm hwv
        rw [ite_eq_right hvw, ite_eq_right hwv, Array.getElem_modify]
        by_cases hwu : w = u
        · subst hwu; rw [ite_eq_left rfl]
        · rw [ite_eq_right (Ne.symm hwu), ite_eq_right hwu]
    have hedge : ∀ a b, g'.hasEdge a b = true ↔ g.hasEdge a b = true ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
      intro a b
      rw [hasEdge_iff, hasEdge_iff]
      constructor
      · rintro ⟨ha, k, hk, hkb⟩
        have ha' : a < g.n := by omega
        have hwa := hrow a ha'
        simp only [hwa] at hk hkb
        split_ifs at hk hkb with hav hau
        · subst hav
          by_cases hk' : k < (g.adj[a]'(by omega)).size
          · left; rw [Array.getElem_push_lt hk'] at hkb; exact ⟨by omega, k, hk', hkb⟩
          · have hkeq : k = (g.adj[a]'(by omega)).size := by simp at hk; omega
            simp only [hkeq, Array.getElem_push_eq] at hkb
            exact Or.inr (Or.inr ⟨rfl, hkb.symm⟩)
        · subst hau
          by_cases hk' : k < (g.adj[a]'(by omega)).size
          · left; rw [Array.getElem_push_lt hk'] at hkb; exact ⟨by omega, k, hk', hkb⟩
          · have hkeq : k = (g.adj[a]'(by omega)).size := by simp at hk; omega
            simp only [hkeq, Array.getElem_push_eq] at hkb
            exact Or.inr (Or.inl ⟨rfl, hkb.symm⟩)
        · exact Or.inl ⟨by omega, k, hk, hkb⟩
      · rintro (⟨ha, k, hk, hkb⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · have ha' : a < g.n := by omega
          have hwa := hrow a ha'
          refine ⟨by omega, k, ?_, ?_⟩
          · simp only [hwa]; split_ifs with h1 h2
            · subst h1; simp; omega
            · subst h2; simp; omega
            · exact hk
          · simp only [hwa]; split_ifs with h1 h2
            · subst h1; rw [Array.getElem_push_lt hk]; exact hkb
            · subst h2; rw [Array.getElem_push_lt hk]; exact hkb
            · exact hkb
        · have hwa := hrow a hu
          rw [ite_eq_right huv, ite_eq_left rfl] at hwa
          refine ⟨by omega, (g.adj[a]'(by omega)).size, ?_, ?_⟩
          · simp only [hwa, Array.size_push]; omega
          · simp only [hwa, Array.getElem_push_eq]
        · have hwa := hrow a hv
          rw [ite_eq_left rfl] at hwa
          refine ⟨by omega, (g.adj[a]'(by omega)).size, ?_, ?_⟩
          · simp only [hwa, Array.size_push]; omega
          · simp only [hwa, Array.getElem_push_eq]
    have hg'_n : g'.n = g.n := rfl
    have hvalid' : g'.valid = true := by
      simp only [AdjGraph.valid, Bool.and_eq_true, beq_iff_eq, allNat_eq_true,
        decide_eq_true_eq, bne_iff_ne]
      refine ⟨by omega, fun w hw => ⟨?_, fun k hk => ?_⟩⟩
      · have hw' : w < g.n := by omega
        rw [getElem!_pos g'.adj w (by omega), hrow w hw']
        split_ifs with hwv hwu
        · subst hwv
          apply arrayNoDup_push (by rw [← getElem!_pos g.adj w (by omega)]; exact hnd w hw')
          intro i hi heq
          have : g.hasEdge w u = true := hasEdge_iff.mpr ⟨by omega, i, hi, heq⟩
          rw [he_sym_f] at this; contradiction
        · subst hwu
          apply arrayNoDup_push (by rw [← getElem!_pos g.adj w (by omega)]; exact hnd w hw')
          intro i hi heq
          have : g.hasEdge w v = true := hasEdge_iff.mpr ⟨by omega, i, hi, heq⟩
          rw [he_f] at this; contradiction
        · rw [← getElem!_pos g.adj w (by omega)]; exact hnd w hw'
      · have hw_adj : w < g'.adj.size := by omega
        rw [getElem!_pos g'.adj w hw_adj] at hk ⊢
        set x := g'.adj[w][k]'hk
        rw [getElem!_pos g'.adj[w] k hk]
        have hew : g'.hasEdge w x = true := hasEdge_iff.mpr ⟨hw_adj, k, hk, rfl⟩
        rcases (hedge w x).mp hew with hgold | ⟨hwu, hxv⟩ | ⟨hwv, hxu⟩
        · obtain ⟨_, hx_lt, hne, hgsym⟩ := hsym w x hgold
          exact ⟨⟨by omega, hne.symm⟩, (hedge x w).mpr (Or.inl hgsym)⟩
        · refine ⟨⟨by omega, by omega⟩, ?_⟩
          exact (hedge _ _).mpr (Or.inr (Or.inr ⟨hxv, hwu⟩))
        · refine ⟨⟨by omega, by omega⟩, ?_⟩
          exact (hedge _ _).mpr (Or.inr (Or.inl ⟨hxu, hwv⟩))
    refine ⟨rfl, hvalid', hedge, fun w hw => ?_⟩
    rw [getElem!_pos g'.adj w (by omega), getElem!_pos g.adj w (by omega), hrow w hw]
    split_ifs with hwv hwu
    · subst hwv; simp
    · subst hwu; simp
    · simp [hwv, hwu]

/-- Adding an existing edge of `G` preserves `SlotEmbed`. -/
def addEdge_slotEmbed {V : Type*} {G : SimpleGraph V} {g : AdjGraph}
    (hg : g.valid = true) (emb : SlotEmbed G g) {u v : Nat}
    (hu : u < g.n) (hv : v < g.n) (huv : u ≠ v)
    {a b : V} (ha : emb.f ⟨u, hu⟩ = some a) (hb : emb.f ⟨v, hv⟩ = some b) (hadj : G.Adj a b) :
    SlotEmbed G (addEdge g u v) := by
  have hsp := addEdge_spec hg hu hv huv
  have hn_eq : (addEdge g u v).n = g.n := hsp.1
  refine {
    f := fun i => emb.f ⟨i.val, by have := i.isLt; omega⟩
    inj := fun i j w h1 h2 =>
      Fin.ext (congrArg (Fin.val : Fin g.n → Nat)
        (emb.inj ⟨i.val, by have := i.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩ w h1 h2))
    edge_adj := by
      intro i j he
      rcases (hsp.2.2.1 i.val j.val).mp he with hold | ⟨hiu, hjv⟩ | ⟨hiv, hju⟩
      · exact emb.edge_adj ⟨i.val, by have := i.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩ hold
      · exact ⟨a, b, by convert ha using 2; exact Fin.ext hiu,
          by convert hb using 2; exact Fin.ext hjv, hadj⟩
      · exact ⟨b, a, by convert hb using 2; exact Fin.ext hiv,
          by convert ha using 2; exact Fin.ext hju, hadj.symm⟩
  }

/-- Characterization of `addEdgesFrom0` on a valid graph `g` with `5 ≤ g.n`. -/
lemma addEdgesFrom0_spec {g : AdjGraph} (hg : g.valid = true) (hn5 : 5 ≤ g.n) (mask : Nat) :
    let g' := addEdgesFrom0 g mask
    g'.n = g.n ∧ g'.valid = true ∧
    (∀ a b, g'.hasEdge a b = true ↔
      g.hasEdge a b = true ∨
      (a = 0 ∧ b = 1 ∧ (mask &&& 1) != 0) ∨ (a = 1 ∧ b = 0 ∧ (mask &&& 1) != 0) ∨
      (a = 0 ∧ b = 2 ∧ (mask &&& 2) != 0) ∨ (a = 2 ∧ b = 0 ∧ (mask &&& 2) != 0) ∨
      (a = 0 ∧ b = 3 ∧ (mask &&& 4) != 0) ∨ (a = 3 ∧ b = 0 ∧ (mask &&& 4) != 0) ∨
      (a = 0 ∧ b = 4 ∧ (mask &&& 8) != 0) ∨ (a = 4 ∧ b = 0 ∧ (mask &&& 8) != 0)) ∧
    (∀ s : Nat, 1 ≤ s → s < 5 →
      (0 < g'.adj[s]!.size ↔
        0 < g.adj[s]!.size ∨
        (s = 1 ∧ (mask &&& 1) != 0) ∨ (s = 2 ∧ (mask &&& 2) != 0) ∨
        (s = 3 ∧ (mask &&& 4) != 0) ∨ (s = 4 ∧ (mask &&& 8) != 0))) := by
  have step : ∀ (h : AdjGraph) (t bit : Nat), h.valid = true → 5 ≤ h.n → 1 ≤ t → t < 5 →
      let h' := if (mask &&& bit) != 0 then addEdge h 0 t else h
      h'.n = h.n ∧ h'.valid = true ∧
      (∀ a b, h'.hasEdge a b = true ↔
        h.hasEdge a b = true ∨ ((a = 0 ∧ b = t) ∨ (a = t ∧ b = 0)) ∧ (mask &&& bit) != 0) ∧
      (∀ w < h.n, 0 < h'.adj[w]!.size ↔ 0 < h.adj[w]!.size ∨ (w = 0 ∨ w = t) ∧ (mask &&& bit) != 0) := by
    intro h t bit hh hn ht1 ht5
    dsimp only
    split_ifs with hbit
    · have sp := addEdge_spec hh (by omega : 0 < h.n) (by omega : t < h.n) (by omega : 0 ≠ t)
      refine ⟨sp.1, sp.2.1, fun a b => ?_, fun w hw => ?_⟩
      · rw [sp.2.2.1 a b]; simp [hbit]
      · rw [sp.2.2.2 w hw]; simp [hbit]
    · refine ⟨rfl, hh, fun a b => by simp [hbit], fun w hw => by simp [hbit]⟩
  unfold addEdgesFrom0
  set g1 := if (mask &&& 1) != 0 then addEdge g 0 1 else g
  set g2 := if (mask &&& 2) != 0 then addEdge g1 0 2 else g1
  set g3 := if (mask &&& 4) != 0 then addEdge g2 0 3 else g2
  set g4 := if (mask &&& 8) != 0 then addEdge g3 0 4 else g3
  have s1 := step g 1 1 hg hn5 (by omega) (by omega)
  have hn1 : g1.n = g.n := s1.1
  have s2 := step g1 2 2 s1.2.1 (by omega) (by omega) (by omega)
  have hn2 : g2.n = g.n := s2.1.trans hn1
  have s3 := step g2 3 4 s2.2.1 (by omega) (by omega) (by omega)
  have hn3 : g3.n = g.n := s3.1.trans hn2
  have s4 := step g3 4 8 s3.2.1 (by omega) (by omega) (by omega)
  have hn4 : g4.n = g.n := s4.1.trans hn3
  refine ⟨hn4, s4.2.1, fun a b => ?_, fun s hs1 hs5 => ?_⟩
  · rw [s4.2.2.1 a b, s3.2.2.1 a b, s2.2.2.1 a b, s1.2.2.1 a b]
    constructor
    · rintro ((((h | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hb⟩) | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hb⟩) | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hb⟩) | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hb⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h1, h2, hb⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, hb⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, hb⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, hb⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, hb⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, hb⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, hb⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, hb⟩)))))))
    · rintro (h | ⟨h1, h2, hb⟩ | ⟨h1, h2, hb⟩ | ⟨h1, h2, hb⟩ | ⟨h1, h2, hb⟩ | ⟨h1, h2, hb⟩ | ⟨h1, h2, hb⟩ | ⟨h1, h2, hb⟩ | ⟨h1, h2, hb⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inl ⟨h1, h2⟩, hb⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inr ⟨h1, h2⟩, hb⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨Or.inl ⟨h1, h2⟩, hb⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨Or.inr ⟨h1, h2⟩, hb⟩))
      · exact Or.inl (Or.inr ⟨Or.inl ⟨h1, h2⟩, hb⟩)
      · exact Or.inl (Or.inr ⟨Or.inr ⟨h1, h2⟩, hb⟩)
      · exact Or.inr ⟨Or.inl ⟨h1, h2⟩, hb⟩
      · exact Or.inr ⟨Or.inr ⟨h1, h2⟩, hb⟩
  · rw [s4.2.2.2 s (by omega), s3.2.2.2 s (by omega), s2.2.2.2 s (by omega), s1.2.2.2 s (by omega)]
    have hs0 : s ≠ 0 := by omega
    simp only [hs0, false_or]
    constructor
    · rintro ((((h | ⟨h1, hb⟩) | ⟨h1, hb⟩) | ⟨h1, hb⟩) | ⟨h1, hb⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h1, hb⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, hb⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hb⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, hb⟩)))
    · rintro (h | ⟨h1, hb⟩ | ⟨h1, hb⟩ | ⟨h1, hb⟩ | ⟨h1, hb⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, hb⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨h1, hb⟩))
      · exact Or.inl (Or.inr ⟨h1, hb⟩)
      · exact Or.inr ⟨h1, hb⟩

/-- `stripToPiece` turns any completed 5-slot graph `g'` (satisfying the `addEdgesFrom0` spec)
    into an exact `PieceIso` for `C_new = insert x done`. Taking `g'` abstractly prevents Lean
    from unfolding `addEdgesFrom0` during typechecking. -/
noncomputable def stripToPiece_iso {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {slot : Fin 5 → Option V} {done : Finset V} {H : AdjGraph}
    (st : ExactState G slot done H)
    {x : V} (hx_not : x ∉ done) (hs0 : slot 0 = some x)
    (hbd_surj : ∀ w ∈ boundary G (insert x done), ∃ t : Fin 5, t.val ≠ 0 ∧ slot t = some w)
    (hbd_mem : ∀ t : Fin 5, t.val ≠ 0 → ∀ w, slot t = some w → w ∈ boundary G (insert x done))
    {mask : Nat}
    (hmask_iff : ∀ t : Fin 5, t.val ≠ 0 →
      (((mask &&& (1 <<< (t.val - 1))) != 0) = true ↔ ∃ w, slot t = some w ∧ G.Adj x w))
    {g' : AdjGraph}
    (hg'_n : g'.n = H.n) (hg'_valid : g'.valid = true)
    (hg'_edge : ∀ a b, g'.hasEdge a b = true ↔
      H.hasEdge a b = true ∨
      (a = 0 ∧ b = 1 ∧ (mask &&& 1) != 0) ∨ (a = 1 ∧ b = 0 ∧ (mask &&& 1) != 0) ∨
      (a = 0 ∧ b = 2 ∧ (mask &&& 2) != 0) ∨ (a = 2 ∧ b = 0 ∧ (mask &&& 2) != 0) ∨
      (a = 0 ∧ b = 3 ∧ (mask &&& 4) != 0) ∨ (a = 3 ∧ b = 0 ∧ (mask &&& 4) != 0) ∨
      (a = 0 ∧ b = 4 ∧ (mask &&& 8) != 0) ∨ (a = 4 ∧ b = 0 ∧ (mask &&& 8) != 0))
    (hg'_live : ∀ s : Nat, 1 ≤ s → s < 5 →
      (0 < g'.adj[s]!.size ↔
        0 < H.adj[s]!.size ∨
        (s = 1 ∧ (mask &&& 1) != 0) ∨ (s = 2 ∧ (mask &&& 2) != 0) ∨
        (s = 3 ∧ (mask &&& 4) != 0) ∨ (s = 4 ∧ (mask &&& 8) != 0))) :
    PieceIso G (insert x done) (stripToPiece g') := by
  have hn5 : 5 ≤ H.n := st.n_ge
  obtain ⟨hg'_sz, _, hg'_sym⟩ := AdjGraph.valid_spec hg'_valid
  have hmask_bit : ∀ t : Fin 5, t.val ≠ 0 →
      (((t.val = 1 ∧ (mask &&& 1) != 0) ∨ (t.val = 2 ∧ (mask &&& 2) != 0) ∨
        (t.val = 3 ∧ (mask &&& 4) != 0) ∨ (t.val = 4 ∧ (mask &&& 8) != 0)) ↔
       ∃ w, slot t = some w ∧ G.Adj x w) := by
    intro t ht
    have h1 := hmask_iff t ht
    fin_cases t
    · exact absurd rfl ht
    · simpa using h1
    · simpa using h1
    · simpa using h1
    · simpa using h1
  have hlive_iff : ∀ s : Fin 5, s.val ≠ 0 → (0 < g'.adj[s.val]!.size ↔ (slot s).isSome) := by
    intro s hs0'
    rw [hg'_live s.val (by omega) s.isLt, st.slot_live_iff s, hmask_bit s hs0']
    constructor
    · rintro (⟨w, hsw, _⟩ | ⟨w, hsw, _⟩) <;> simp [hsw]
    · intro his
      cases hsw : slot s with
      | none => simp [hsw] at his
      | some w =>
        have hwbd := hbd_mem s hs0' w hsw
        obtain ⟨_, u, huC, huw⟩ := mem_boundary.mp hwbd
        rw [Finset.mem_insert] at huC
        rcases huC with rfl | hud
        · right; exact ⟨w, rfl, huw⟩
        · left; exact ⟨w, rfl, u, hud, huw.symm⟩
  set liveSlots : Array Nat := #[1, 2, 3, 4].filter (fun s => g'.adj[s]!.size > 0)
  set order : Array Nat := liveSlots.push 0 ++ (Array.range (g'.n - 5)).map (· + 5)
  have hlive_sub : ∀ s, s ∈ liveSlots ↔ 1 ≤ s ∧ s < 5 ∧ 0 < g'.adj[s]!.size := by
    intro s
    simp only [liveSlots, Array.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hm, hp⟩
      have : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by
        simpa [Array.mem_def] using hm
      rcases this with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega, hp⟩
    · rintro ⟨h1, h5, hp⟩
      refine ⟨?_, hp⟩
      have : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp
  have hlive_nd : ∀ i j (hi : i < liveSlots.size) (hj : j < liveSlots.size),
      liveSlots[i] = liveSlots[j] → i = j := by
    have hnd4 : (#[1, 2, 3, 4] : Array Nat).toList.Nodup := by decide
    have hndf : liveSlots.toList.Nodup := by
      dsimp [liveSlots]
      rw [Array.toList_filter]
      exact hnd4.filter _
    intro i j hi hj heq
    have := List.nodup_iff_injective_getElem.mp hndf (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
    exact congrArg Fin.val this
  have hord_lt : ∀ i (hi : i < order.size), order[i] < g'.n := by
    intro i hi
    dsimp [order] at hi ⊢
    by_cases h1 : i < (liveSlots.push 0).size
    · rw [Array.getElem_append_left h1]
      by_cases h2 : i < liveSlots.size
      · rw [Array.getElem_push_lt h2]
        have := (hlive_sub liveSlots[i]).mp (Array.getElem_mem h2)
        omega
      · have hieq : i = liveSlots.size := by simp at h1; omega
        subst hieq; rw [Array.getElem_push_eq]; omega
    · rw [Array.getElem_append_right (by omega)]
      simp only [Array.getElem_map, Array.getElem_range, Array.size_push]
      simp only [Array.size_push] at h1
      simp only [Array.size_append, Array.size_push, Array.size_map, Array.size_range] at hi
      omega
  have hord_cases : ∀ i (hi : i < order.size),
      (i < liveSlots.size → 1 ≤ order[i] ∧ order[i] < 5 ∧ 0 < g'.adj[order[i]]!.size) ∧
      (i = liveSlots.size → order[i] = 0) ∧
      (liveSlots.size < i → 5 ≤ order[i]) := by
    intro i hi
    refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
    · dsimp [order]
      rw [Array.getElem_append_left (by simp; omega), Array.getElem_push_lt h1]
      exact (hlive_sub liveSlots[i]).mp (Array.getElem_mem h1)
    · dsimp [order]
      rw [Array.getElem_append_left (by simp; omega)]
      subst h2; rw [Array.getElem_push_eq]
    · dsimp [order]
      rw [Array.getElem_append_right (by simp; omega)]
      simp only [Array.getElem_map, Array.getElem_range]; omega
  have hord_nd : ∀ i j (hi : i < order.size) (hj : j < order.size), order[i] = order[j] → i = j := by
    intro i j hi hj heq
    by_cases hi1 : i < liveSlots.size <;> by_cases hj1 : j < liveSlots.size
    · dsimp [order] at heq
      rw [Array.getElem_append_left (by simp; omega), Array.getElem_push_lt hi1,
          Array.getElem_append_left (by simp; omega), Array.getElem_push_lt hj1] at heq
      exact hlive_nd i j hi1 hj1 heq
    · have h1 := (hord_cases i hi).1 hi1
      by_cases hj2 : j = liveSlots.size
      · have h2 := (hord_cases j hj).2.1 hj2; omega
      · have h2 := (hord_cases j hj).2.2 (by omega); omega
    · have h1 := (hord_cases j hj).1 hj1
      by_cases hi2 : i = liveSlots.size
      · have h2 := (hord_cases i hi).2.1 hi2; omega
      · have h2 := (hord_cases i hi).2.2 (by omega); omega
    · by_cases hi2 : i = liveSlots.size <;> by_cases hj2 : j = liveSlots.size
      · omega
      · have := (hord_cases i hi).2.1 hi2; have := (hord_cases j hj).2.2 (by omega); omega
      · have := (hord_cases i hi).2.2 (by omega); have := (hord_cases j hj).2.1 hj2; omega
      · dsimp [order] at heq
        rw [Array.getElem_append_right (by simp; omega), Array.getElem_append_right (by simp; omega)] at heq
        simp only [Array.getElem_map, Array.getElem_range, Array.size_push] at heq
        omega
  have hord_mem : ∀ u (hu : u < g'.n), (u = 0 ∨ 5 ≤ u ∨ 0 < g'.adj[u]!.size) →
      ∃ k, ∃ (hk : k < order.size), order[k] = u := by
    intro u hu hor
    by_cases hu0 : u = 0
    · have hls_lt : liveSlots.size < order.size := by dsimp [order]; simp; omega
      refine ⟨liveSlots.size, hls_lt, ?_⟩
      rw [(hord_cases liveSlots.size hls_lt).2.1 rfl, hu0]
    · by_cases hu5 : 5 ≤ u
      · refine ⟨liveSlots.size + 1 + (u - 5), by dsimp [order]; simp; omega, ?_⟩
        dsimp [order]
        rw [Array.getElem_append_right (by simp)]
        simp only [Array.getElem_map, Array.getElem_range, Array.size_push]; omega
      · have hpos : 0 < g'.adj[u]!.size := by rcases hor with h | h | h <;> omega
        have hmem : u ∈ liveSlots := (hlive_sub u).mpr ⟨by omega, by omega, hpos⟩
        obtain ⟨k, hk, hku⟩ := Array.mem_iff_getElem.mp hmem
        refine ⟨k, by dsimp [order]; simp; omega, ?_⟩
        dsimp [order]
        rw [Array.getElem_append_left (by simp; omega), Array.getElem_push_lt hk]
        exact hku
  have hord_some : ∀ i : Fin order.size, ∃ v : V, st.f ⟨order[i.val], by have := hord_lt i.val i.isLt; omega⟩ = some v := by
    intro i
    by_cases h1 : i.val < liveSlots.size
    · have h1c := (hord_cases i.val i.isLt).1 h1
      have hne0 : (⟨order[i.val], h1c.2.1⟩ : Fin 5).val ≠ 0 := by dsimp; omega
      have his := (hlive_iff ⟨order[i.val], h1c.2.1⟩ hne0).mp h1c.2.2
      cases hsw : slot ⟨order[i.val], h1c.2.1⟩ with
      | none => simp [hsw] at his
      | some w =>
        refine ⟨w, ?_⟩
        have := st.f_slot ⟨order[i.val], h1c.2.1⟩
        convert this.trans hsw using 2
    · by_cases h2 : i.val = liveSlots.size
      · have h0 := (hord_cases i.val i.isLt).2.1 h2
        refine ⟨x, ?_⟩
        have := st.f_slot 0
        convert this.trans hs0 using 2; exact Fin.ext h0
      · have h5 := (hord_cases i.val i.isLt).2.2 (by omega)
        obtain ⟨v, _, hfv⟩ := st.f_int_some ⟨order[i.val], by have := hord_lt i.val i.isLt; omega⟩ h5
        exact ⟨v, hfv⟩
  let fP : Fin (stripToPiece g').g.n → V := fun i => (hord_some i).choose
  have hfP : ∀ i : Fin order.size,
      st.f ⟨order[i.val], by have := hord_lt i.val i.isLt; omega⟩ = some (fP i) :=
    fun i => (hord_some i).choose_spec
  have hstrip_edge : ∀ i j : Fin order.size,
      (stripToPiece g').g.hasEdge i.val j.val = true ↔ g'.hasEdge order[i.val] order[j.val] = true := by
    intro i j
    rw [hasEdge_iff, hasEdge_iff]
    change (∃ (hi : i.val < (order.map fun u : Nat => (g'.adj[u]!).map (indexIn order)).size),
      ∃ k, ∃ (hk : k < ((order.map fun u : Nat => (g'.adj[u]!).map (indexIn order))[i.val]'hi).size),
        ((order.map fun u : Nat => (g'.adj[u]!).map (indexIn order))[i.val]'hi)[k]'hk = j.val) ↔ _
    have hg'_sz' : g'.adj.size = g'.n := hg'_sz
    have hiu_lt : order[i.val] < g'.adj.size := by have := hord_lt i.val i.isLt; omega
    constructor
    · rintro ⟨_, k, hk, hkj⟩
      simp only [Array.getElem_map, Array.size_map, getElem!_pos g'.adj order[i.val] hiu_lt] at hk hkj
      set v := g'.adj[order[i.val]][k]'hk
      have hev : g'.hasEdge order[i.val] v = true := hasEdge_iff.mpr ⟨hiu_lt, k, hk, rfl⟩
      have hvsym := hg'_sym order[i.val] v hev
      have hv_pos : 0 < g'.adj[v]!.size := by
        obtain ⟨hva, k', hk', _⟩ := hasEdge_iff.mp hvsym.2.2.2
        rw [getElem!_pos g'.adj v hva]; omega
      obtain ⟨m, hm, hmv⟩ := hord_mem v hvsym.2.1 (Or.inr (Or.inr hv_pos))
      rw [← hmv, indexIn_getElem_of_nodup hm hord_nd] at hkj
      subst hkj
      exact ⟨hiu_lt, k, hk, hmv.symm⟩
    · rintro ⟨_, k, hk, hkj⟩
      refine ⟨by simp, k, ?_, ?_⟩
      · simp only [Array.getElem_map, Array.size_map]
        rwa [getElem!_pos g'.adj order[i.val] hiu_lt]
      · simp only [Array.getElem_map]
        have hv_eq : (g'.adj[order[i.val]]!)[k]'(by rw [getElem!_pos g'.adj order[i.val] hiu_lt]; exact hk) = order[j.val] := by
          simp only [getElem!_pos g'.adj order[i.val] hiu_lt]; exact hkj
        rw [hv_eq]
        exact indexIn_getElem_of_nodup j.isLt hord_nd
  refine {
    f := fP
    inj := by
      intro i j heq
      have h1 := hfP i; rw [heq] at h1
      have hidx := congrArg Fin.val (st.f_inj _ _ _ h1 (hfP j))
      exact Fin.ext (hord_nd i.val j.val i.isLt j.isLt hidx)
    term_iff := by
      intro i
      change i.val < liveSlots.size ↔ fP i ∈ boundary G (insert x done)
      constructor
      · intro hlt
        have h1c := (hord_cases i.val i.isLt).1 hlt
        have hfi := hfP i
        have hfs : st.f ⟨order[i.val], by have := hord_lt i.val i.isLt; omega⟩ = slot ⟨order[i.val], h1c.2.1⟩ :=
          st.f_slot ⟨order[i.val], h1c.2.1⟩
        exact hbd_mem ⟨order[i.val], h1c.2.1⟩ (by dsimp; omega) (fP i) (hfs.symm.trans hfi)
      · intro hbd
        by_contra hge
        have hnotC : fP i ∉ insert x done := (mem_boundary.mp hbd).1
        apply hnotC
        by_cases h2 : i.val = liveSlots.size
        · have h0 := (hord_cases i.val i.isLt).2.1 h2
          have hfi := hfP i
          have hfs : st.f ⟨order[i.val], by have := hord_lt i.val i.isLt; omega⟩ = some x := by
            have := st.f_slot 0; convert this.trans hs0 using 2; exact Fin.ext h0
          have : fP i = x := Option.some.inj (hfi.symm.trans hfs)
          rw [this]; exact Finset.mem_insert_self x done
        · have h5 := (hord_cases i.val i.isLt).2.2 (by omega)
          obtain ⟨v, hvd, hfv⟩ := st.f_int_some ⟨order[i.val], by have := hord_lt i.val i.isLt; omega⟩ h5
          have : fP i = v := Option.some.inj ((hfP i).symm.trans hfv)
          rw [this]; exact Finset.mem_insert_of_mem hvd
    int_iff := by
      intro i
      change liveSlots.size ≤ i.val ↔ fP i ∈ insert x done
      constructor
      · intro hge
        by_cases h2 : i.val = liveSlots.size
        · have h0 := (hord_cases i.val i.isLt).2.1 h2
          have hfi := hfP i
          have hfs : st.f ⟨order[i.val], by have := hord_lt i.val i.isLt; omega⟩ = some x := by
            have := st.f_slot 0; convert this.trans hs0 using 2; exact Fin.ext h0
          have : fP i = x := Option.some.inj (hfi.symm.trans hfs)
          rw [this]; exact Finset.mem_insert_self x done
        · have h5 := (hord_cases i.val i.isLt).2.2 (by omega)
          obtain ⟨v, hvd, hfv⟩ := st.f_int_some ⟨order[i.val], by have := hord_lt i.val i.isLt; omega⟩ h5
          have : fP i = v := Option.some.inj ((hfP i).symm.trans hfv)
          rw [this]; exact Finset.mem_insert_of_mem hvd
      · intro hin
        by_contra hlt
        have h1c := (hord_cases i.val i.isLt).1 (by omega)
        have hfs : st.f ⟨order[i.val], by have := hord_lt i.val i.isLt; omega⟩ = slot ⟨order[i.val], h1c.2.1⟩ :=
          st.f_slot ⟨order[i.val], h1c.2.1⟩
        have hbd := hbd_mem ⟨order[i.val], h1c.2.1⟩ (by dsimp; omega) (fP i) (hfs.symm.trans (hfP i))
        exact (mem_boundary.mp hbd).1 hin
    surj_bd := by
      intro w hw
      obtain ⟨t, ht0, hst⟩ := hbd_surj w hw
      have hpos : 0 < g'.adj[t.val]!.size := (hlive_iff t ht0).mpr (by simp [hst])
      have hmem : t.val ∈ liveSlots := (hlive_sub t.val).mpr ⟨by omega, t.isLt, hpos⟩
      obtain ⟨k, hk, hkt⟩ := Array.mem_iff_getElem.mp hmem
      have hk_ord : k < order.size := by dsimp [order]; simp; omega
      have hok : order[k] = t.val := by
        dsimp [order]; rw [Array.getElem_append_left (by simp; omega), Array.getElem_push_lt hk]; exact hkt
      refine ⟨⟨k, hk_ord⟩, hk, ?_⟩
      have hfi := hfP ⟨k, hk_ord⟩
      have hfs : st.f ⟨order[k], by have := hord_lt k hk_ord; omega⟩ = some w := by
        have := st.f_slot t; convert this.trans hst using 2; exact Fin.ext hok
      exact Option.some.inj (hfi.symm.trans hfs)
    surj_C := by
      intro v hv
      rw [Finset.mem_insert] at hv
      rcases hv with rfl | hvd
      · have hk_ord : liveSlots.size < order.size := by dsimp [order]; simp; omega
        have h0 := (hord_cases liveSlots.size hk_ord).2.1 rfl
        refine ⟨⟨liveSlots.size, hk_ord⟩, le_rfl, ?_⟩
        have hfi := hfP ⟨liveSlots.size, hk_ord⟩
        have hfs : st.f ⟨order[liveSlots.size], by have := hord_lt liveSlots.size hk_ord; omega⟩ = some v := by
          have := st.f_slot 0; convert this.trans hs0 using 2; exact Fin.ext h0
        exact Option.some.inj (hfi.symm.trans hfs)
      · obtain ⟨j, hj5, hfj⟩ := st.f_int_surj v hvd
        have hjlt := j.isLt
        have hk_ord : liveSlots.size + 1 + (j.val - 5) < order.size := by
          dsimp [order]; simp; omega
        have hok : order[liveSlots.size + 1 + (j.val - 5)] = j.val := by
          dsimp [order]
          rw [Array.getElem_append_right (by simp)]
          simp only [Array.getElem_map, Array.getElem_range, Array.size_push]; omega
        refine ⟨⟨liveSlots.size + 1 + (j.val - 5), hk_ord⟩, by change liveSlots.size ≤ liveSlots.size + 1 + (j.val - 5); omega, ?_⟩
        have hfi := hfP ⟨liveSlots.size + 1 + (j.val - 5), hk_ord⟩
        have hfs : st.f ⟨order[liveSlots.size + 1 + (j.val - 5)], by have := hord_lt _ hk_ord; omega⟩ = some v := by
          convert hfj using 2; exact Fin.ext hok
        exact Option.some.inj (hfi.symm.trans hfs)
    edge_iff := by
      have hg'_ge5 : ∀ a b, (5 ≤ a ∨ 5 ≤ b) → (g'.hasEdge a b = true ↔ H.hasEdge a b = true) := by
        intro a b hab
        rw [hg'_edge a b]
        constructor
        · rintro (h | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ |
                      ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩)
          · exact h
          all_goals omega
        · exact Or.inl
      intro i j hor
      rw [hstrip_edge i j]
      have hfi := hfP i
      have hfj := hfP j
      by_cases hor5 : 5 ≤ order[i.val] ∨ 5 ≤ order[j.val]
      · rw [hg'_ge5 order[i.val] order[j.val] hor5]
        have hiff := st.edge_iff ⟨order[i.val], by have := hord_lt i.val i.isLt; omega⟩
          ⟨order[j.val], by have := hord_lt j.val j.isLt; omega⟩ hor5
        rw [hiff]
        exact ⟨fun h => ⟨fP i, fP j, hfi, hfj, h⟩,
          fun ⟨a, b, ha, hb, hadj⟩ => by
            have ha' : fP i = a := Option.some.inj (hfi.symm.trans ha)
            have hb' : fP j = b := Option.some.inj (hfj.symm.trans hb)
            rw [ha', hb']; exact hadj⟩
      · -- Both `order[i] < 5` and `order[j] < 5`; since `liveSlots.size ≤ i ∨ liveSlots.size ≤ j`, at least one is `0`!
        push Not at hor5
        have hor0 : order[i.val] = 0 ∨ order[j.val] = 0 := by
          change liveSlots.size ≤ i.val ∨ liveSlots.size ≤ j.val at hor
          rcases hor with hi_ge | hj_ge
          · by_cases hi2 : i.val = liveSlots.size
            · left; exact (hord_cases i.val i.isLt).2.1 hi2
            · have := (hord_cases i.val i.isLt).2.2 (by omega); omega
          · by_cases hj2 : j.val = liveSlots.size
            · right; exact (hord_cases j.val j.isLt).2.1 hj2
            · have := (hord_cases j.val j.isLt).2.2 (by omega); omega
        have hlt_a : order[i.val] < H.n := by have := hord_lt i.val i.isLt; omega
        have hlt_b : order[j.val] < H.n := by have := hord_lt j.val j.isLt; omega
        have hfi' : st.f ⟨order[i.val], hlt_a⟩ = some (fP i) := hfi
        have hfj' : st.f ⟨order[j.val], hlt_b⟩ = some (fP j) := hfj
        generalize ha_eq : order[i.val] = a at hor5 hor0 hlt_a hfi' ⊢
        generalize hb_eq : order[j.val] = b at hor5 hor0 hlt_b hfj' ⊢
        rw [hg'_edge a b]
        have hH0 : H.hasEdge a b = false := st.no_slot_edge a b hor5.1 hor5.2
        simp only [hH0, Bool.false_eq_true, false_or]
        have hedge0_l : ∀ a b : Nat, a = 0 → b ≠ 0 →
            (((a = 0 ∧ b = 1 ∧ ((mask &&& 1) != 0) = true) ∨
              (a = 1 ∧ b = 0 ∧ ((mask &&& 1) != 0) = true) ∨
              (a = 0 ∧ b = 2 ∧ ((mask &&& 2) != 0) = true) ∨
              (a = 2 ∧ b = 0 ∧ ((mask &&& 2) != 0) = true) ∨
              (a = 0 ∧ b = 3 ∧ ((mask &&& 4) != 0) = true) ∨
              (a = 3 ∧ b = 0 ∧ ((mask &&& 4) != 0) = true) ∨
              (a = 0 ∧ b = 4 ∧ ((mask &&& 8) != 0) = true) ∨
              (a = 4 ∧ b = 0 ∧ ((mask &&& 8) != 0) = true)) ↔
             ((b = 1 ∧ ((mask &&& 1) != 0) = true) ∨
              (b = 2 ∧ ((mask &&& 2) != 0) = true) ∨
              (b = 3 ∧ ((mask &&& 4) != 0) = true) ∨
              (b = 4 ∧ ((mask &&& 8) != 0) = true))) := by
          intro a b ha0 hb0; subst ha0; simp [hb0]
        have hedge0_r : ∀ a b : Nat, a ≠ 0 → b = 0 →
            (((a = 0 ∧ b = 1 ∧ ((mask &&& 1) != 0) = true) ∨
              (a = 1 ∧ b = 0 ∧ ((mask &&& 1) != 0) = true) ∨
              (a = 0 ∧ b = 2 ∧ ((mask &&& 2) != 0) = true) ∨
              (a = 2 ∧ b = 0 ∧ ((mask &&& 2) != 0) = true) ∨
              (a = 0 ∧ b = 3 ∧ ((mask &&& 4) != 0) = true) ∨
              (a = 3 ∧ b = 0 ∧ ((mask &&& 4) != 0) = true) ∨
              (a = 0 ∧ b = 4 ∧ ((mask &&& 8) != 0) = true) ∨
              (a = 4 ∧ b = 0 ∧ ((mask &&& 8) != 0) = true)) ↔
             ((a = 1 ∧ ((mask &&& 1) != 0) = true) ∨
              (a = 2 ∧ ((mask &&& 2) != 0) = true) ∨
              (a = 3 ∧ ((mask &&& 4) != 0) = true) ∨
              (a = 4 ∧ ((mask &&& 8) != 0) = true))) := by
          intro a b ha0 hb0; subst hb0; simp [ha0]
        rcases hor0 with ha0 | hb0
        · have hfi_x : fP i = x := by
            have hfs : st.f ⟨a, hlt_a⟩ = some x := by
              have := st.f_slot 0; convert this.trans hs0 using 2; exact Fin.ext ha0
            exact Option.some.inj (hfi'.symm.trans hfs)
          by_cases hb0' : b = 0
          · have hfj_x : fP j = x := by
              have hfs : st.f ⟨b, hlt_b⟩ = some x := by
                have := st.f_slot 0; convert this.trans hs0 using 2; exact Fin.ext hb0'
              exact Option.some.inj (hfj'.symm.trans hfs)
            rw [hfi_x, hfj_x]
            constructor
            · intro h; exact absurd rfl h.ne
            · rintro (⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩) <;> omega
          · have hfj_s : slot ⟨b, hor5.2⟩ = some (fP j) := by
              rw [← st.f_slot ⟨b, hor5.2⟩]; exact hfj'
            have hmb := hmask_bit ⟨b, hor5.2⟩ hb0'
            dsimp only at hmb
            rw [hedge0_l a b ha0 hb0', hmb, hfi_x]
            exact ⟨fun h => ⟨fP j, hfj_s, h⟩,
              fun ⟨w, hsw, hadj⟩ => by rw [Option.some.inj (hfj_s.symm.trans hsw)]; exact hadj⟩
        · have hfj_x : fP j = x := by
            have hfs : st.f ⟨b, hlt_b⟩ = some x := by
              have := st.f_slot 0; convert this.trans hs0 using 2; exact Fin.ext hb0
            exact Option.some.inj (hfj'.symm.trans hfs)
          by_cases ha0' : a = 0
          · have hfi_x : fP i = x := by
              have hfs : st.f ⟨a, hlt_a⟩ = some x := by
                have := st.f_slot 0; convert this.trans hs0 using 2; exact Fin.ext ha0'
              exact Option.some.inj (hfi'.symm.trans hfs)
            rw [hfi_x, hfj_x]
            constructor
            · intro h; exact absurd rfl h.ne
            · rintro (⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩) <;> omega
          · have hfi_s : slot ⟨a, hor5.1⟩ = some (fP i) := by
              rw [← st.f_slot ⟨a, hor5.1⟩]; exact hfi'
            have hmb := hmask_bit ⟨a, hor5.1⟩ ha0'
            dsimp only at hmb
            rw [hedge0_r a b ha0' hb0, hmb, hfj_x]
            exact ⟨fun h => ⟨fP i, hfi_s, h.symm⟩,
              fun ⟨w, hsw, hadj⟩ => by rw [Option.some.inj (hfi_s.symm.trans hsw)]; exact hadj.symm⟩
  }

private lemma card_filter_fin4 (b1 b2 b3 b4 : Bool) :
    (({1, 2, 3, 4} : Finset (Fin 5)).filter (fun t =>
      (match t with
      | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | _ => false) = true)).card =
    (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0) := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private lemma mask4_props (b1 b2 b3 b4 : Bool) :
    let m := (if b1 then 1 else 0) + (if b2 then 2 else 0) + (if b3 then 4 else 0) + (if b4 then 8 else 0)
    m < 16 ∧
    ((m &&& 1) != 0) = b1 ∧ ((m &&& 2) != 0) = b2 ∧
    ((m &&& 4) != 0) = b3 ∧ ((m &&& 8) != 0) = b4 ∧
    popcount4 m = (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0) := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

/-- Soundness of `finishSlot`: if `finishSlot tbl pieces H = true` and `G` avoids `C_4, C_8, C_{16}, C_{32}`
    and `deg(x) ≥ 3`, then `insert x done` is isomorphic to some piece in `pieces`. -/
lemma finishSlot_sound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno : ¬ HasDyadic4 G)
    (tbl : CanonTable) (pieces : Array PieceGraph)
    {slot : Fin 5 → Option V} {done : Finset V} {H : AdjGraph}
    (st : ExactState G slot done H)
    (hslot_inj : ∀ s t : Fin 5, ∀ v : V, slot s = some v → slot t = some v → s = t)
    {x : V} (hx_not : x ∉ done) (hs0 : slot 0 = some x) (hdeg : 3 ≤ G.degree x)
    (hbd_surj : ∀ w ∈ boundary G (insert x done), ∃ t : Fin 5, t.val ≠ 0 ∧ slot t = some w)
    (hbd_mem : ∀ t : Fin 5, t.val ≠ 0 → ∀ w, slot t = some w → w ∈ boundary G (insert x done))
    (hfin : finishSlot tbl pieces H = true) :
    ∃ i < pieces.size, Nonempty (PieceIso G (insert x done) pieces[i]!) := by
  let has0 (t : Fin 5) : Bool :=
    match slot t with
    | some w => decide (G.Adj x w)
    | none => false
  have hhas0 : ∀ t : Fin 5, has0 t = true ↔ ∃ w, slot t = some w ∧ G.Adj x w := by
    intro t; dsimp [has0]
    cases hst : slot t with
    | none => simp
    | some w => simp
  set mask := (if has0 1 then 1 else 0) + (if has0 2 then 2 else 0) +
              (if has0 3 then 4 else 0) + (if has0 4 then 8 else 0)
  have hmp := mask4_props (has0 1) (has0 2) (has0 3) (has0 4)
  rcases hmp with ⟨hmlt, hm1, hm2, hm3, hm4, hpop⟩
  have hmask_iff : ∀ t : Fin 5, t.val ≠ 0 →
      (((mask &&& (1 <<< (t.val - 1))) != 0) = true ↔ ∃ w, slot t = some w ∧ G.Adj x w) := by
    intro t ht
    rw [← hhas0 t]
    fin_cases t
    · exact absurd rfl ht
    · simpa using congrArg (· = true) hm1
    · simpa using congrArg (· = true) hm2
    · simpa using congrArg (· = true) hm3
    · simpa using congrArg (· = true) hm4
  -- Count `x`'s neighbors in `boundary G (insert x done)` = `popcount4 mask`
  have hbd_card : popcount4 mask = (G.neighborFinset x ∩ boundary G (insert x done)).card := by
    let S : Finset (Fin 5) := ({1, 2, 3, 4} : Finset (Fin 5)).filter (fun t => has0 t = true)
    have hScard : S.card = popcount4 mask := by
      rw [hpop, ← card_filter_fin4 (has0 1) (has0 2) (has0 3) (has0 4)]
      apply congrArg Finset.card
      ext t; fin_cases t <;> simp [S] <;> rfl
    rw [← hScard]
    have hbij : ∀ t ∈ S, ∃ w, slot t = some w ∧ w ∈ G.neighborFinset x ∩ boundary G (insert x done) := by
      intro t ht
      simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ht
      have ht0 : t.val ≠ 0 := by rcases ht.1 with rfl | rfl | rfl | rfl <;> decide
      obtain ⟨w, hsw, hadj⟩ := (hhas0 t).mp ht.2
      exact ⟨w, hsw, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x w).mpr hadj, hbd_mem t ht0 w hsw⟩⟩
    let ψ : Fin 5 → V := fun t => (slot t).getD x
    have hψ_eq : ∀ t, ∀ w, slot t = some w → ψ t = w := fun t w h => by simp [ψ, h]
    exact Finset.card_nbij ψ
      (by intro t ht; obtain ⟨w, hsw, hwm⟩ := hbij t ht; rwa [hψ_eq t w hsw])
      (by
        intro t₁ ht₁ t₂ ht₂ heq
        obtain ⟨w₁, hs1, _⟩ := hbij t₁ ht₁
        obtain ⟨w₂, hs2, _⟩ := hbij t₂ ht₂
        rw [hψ_eq t₁ w₁ hs1, hψ_eq t₂ w₂ hs2] at heq
        exact hslot_inj t₁ t₂ w₂ (heq ▸ hs1) hs2)
      (by
        intro w hw
        rw [Finset.mem_coe, Finset.mem_inter] at hw
        have hadj : G.Adj x w := (G.mem_neighborFinset x w).mp hw.1
        obtain ⟨t, ht0, hst⟩ := hbd_surj w hw.2
        refine ⟨t, Finset.mem_coe.mpr ?_, hψ_eq t w hst⟩
        simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨by fin_cases t <;> (try exact absurd rfl ht0) <;> simp, (hhas0 t).mpr ⟨w, hst, hadj⟩⟩)
  -- Total degree of `x` = `H.adj[0]!.size + popcount4 mask`
  have hdeg_eq : H.adj[0]!.size + popcount4 mask = G.degree x := by
    rw [st.deg0_eq hs0, hbd_card]
    have hdisj_nb : Disjoint (G.neighborFinset x ∩ done) (G.neighborFinset x ∩ boundary G (insert x done)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact (mem_boundary.mp (Finset.mem_inter.mp hw2).2).1 (Finset.mem_insert_of_mem (Finset.mem_inter.mp hw1).2)
    rw [← Finset.card_union_of_disjoint hdisj_nb]
    have hunion : (G.neighborFinset x ∩ done) ∪ (G.neighborFinset x ∩ boundary G (insert x done)) = G.neighborFinset x := by
      ext w
      simp only [Finset.mem_union, Finset.mem_inter, G.mem_neighborFinset]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hadj
        by_cases hwd : w ∈ done
        · exact Or.inl ⟨hadj, hwd⟩
        · right
          refine ⟨hadj, mem_boundary.mpr ⟨?_, x, Finset.mem_insert_self x done, hadj⟩⟩
          rw [Finset.mem_insert]; push Not; exact ⟨hadj.ne.symm, hwd⟩
    rw [hunion, G.card_neighborFinset_eq_degree]
  -- Evaluate `finishSlot` at `mask`
  unfold finishSlot at hfin
  have hcheck := allNat_eq_true.mp hfin mask hmlt
  have hdeg_ok : ¬ (H.adj[0]!.size + popcount4 mask < 3) := by omega
  rw [ite_eq_right hdeg_ok] at hcheck
  have hnot_bad : ∀ (t : Fin 5), t.val ≠ 0 →
      (((mask &&& (1 <<< (t.val - 1))) != 0) && (H.adj[t.val]!.size > 0 && hasValidatedCycleAt (addEdge H 0 t.val) 0)) = false := by
    intro t ht0
    by_contra hne
    have ht : (((mask &&& (1 <<< (t.val - 1))) != 0) &&
        (H.adj[t.val]!.size > 0 && hasValidatedCycleAt (addEdge H 0 t.val) 0)) = true := by
      cases h : (((mask &&& (1 <<< (t.val - 1))) != 0) &&
        (H.adj[t.val]!.size > 0 && hasValidatedCycleAt (addEdge H 0 t.val) 0)) <;> simp_all
    simp only [Bool.and_eq_true] at ht
    obtain ⟨w, hsw, hadj⟩ := (hmask_iff t ht0).mp ht.1
    have hn5 := st.n_ge
    have ht5 := t.isLt
    have hemb := addEdge_slotEmbed st.valid st.toSlotEmbed (by omega : 0 < H.n)
      (by omega : t.val < H.n) (by omega)
      (by exact (st.f_slot 0).trans hs0)
      (by exact (st.f_slot t).trans hsw)
      hadj
    exact hno (hasValidatedCycleAt_sound hemb ht.2.2)
  have hb1 : (((mask &&& 1) != 0) && (decide (H.adj[1]!.size > 0) && hasValidatedCycleAt (addEdge H 0 1) 0)) = false :=
    hnot_bad 1 (by decide)
  have hb2 : (((mask &&& 2) != 0) && (decide (H.adj[2]!.size > 0) && hasValidatedCycleAt (addEdge H 0 2) 0)) = false :=
    hnot_bad 2 (by decide)
  have hb3 : (((mask &&& 4) != 0) && (decide (H.adj[3]!.size > 0) && hasValidatedCycleAt (addEdge H 0 3) 0)) = false :=
    hnot_bad 3 (by decide)
  have hb4 : (((mask &&& 8) != 0) && (decide (H.adj[4]!.size > 0) && hasValidatedCycleAt (addEdge H 0 4) 0)) = false :=
    hnot_bad 4 (by decide)
  have hbad_all :
      (((mask &&& 1) != 0 && (decide (H.adj[1]!.size > 0) && hasValidatedCycleAt (addEdge H 0 1) 0)) ||
       ((mask &&& 2) != 0 && (decide (H.adj[2]!.size > 0) && hasValidatedCycleAt (addEdge H 0 2) 0)) ||
       ((mask &&& 4) != 0 && (decide (H.adj[3]!.size > 0) && hasValidatedCycleAt (addEdge H 0 3) 0)) ||
       ((mask &&& 8) != 0 && (decide (H.adj[4]!.size > 0) && hasValidatedCycleAt (addEdge H 0 4) 0))) = false := by
    rw [hb1, hb2, hb3, hb4]; rfl
  rw [hbad_all] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  -- Show `SlotEmbed G (addEdgesFrom0 H mask)` so `hasValidatedCycleAt g' 0 = false`
  set g' := addEdgesFrom0 H mask
  have hg'_sp := addEdgesFrom0_spec st.valid st.n_ge mask
  have hg'_n : g'.n = H.n := hg'_sp.1
  have hn5 := st.n_ge
  have hemb' : SlotEmbed G g' := {
    f := fun i => st.f ⟨i.val, by have := i.isLt; omega⟩
    inj := fun i j w h1 h2 =>
      Fin.ext (congrArg (Fin.val : Fin H.n → Nat)
        (st.f_inj ⟨i.val, by have := i.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩ w h1 h2))
    edge_adj := by
      intro i j he
      rcases (hg'_sp.2.2.1 i.val j.val).mp he with hold | hnew
      · exact st.toSlotEmbed.edge_adj ⟨i.val, by have := i.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩ hold
      · have h0t : ∀ t : Fin 5, t.val ≠ 0 → ((mask &&& (1 <<< (t.val - 1))) != 0) = true →
            ∃ w, st.f ⟨0, by omega⟩ = some x ∧ st.f ⟨t.val, by have := t.isLt; omega⟩ = some w ∧ G.Adj x w := by
          intro t ht0 hbit
          obtain ⟨w, hsw, hadj⟩ := (hmask_iff t ht0).mp hbit
          exact ⟨w, (st.f_slot 0).trans hs0, (st.f_slot t).trans hsw, hadj⟩
        rcases hnew with ⟨hi0, hj1, hb⟩ | ⟨hi1, hj0, hb⟩ | ⟨hi0, hj2, hb⟩ | ⟨hi2, hj0, hb⟩ |
                         ⟨hi0, hj3, hb⟩ | ⟨hi3, hj0, hb⟩ | ⟨hi0, hj4, hb⟩ | ⟨hi4, hj0, hb⟩
        · obtain ⟨w, hx', hw', hadj⟩ := h0t 1 (by decide) hb
          exact ⟨x, w, by convert hx' using 2; exact Fin.ext hi0, by convert hw' using 2; exact Fin.ext hj1, hadj⟩
        · obtain ⟨w, hx', hw', hadj⟩ := h0t 1 (by decide) hb
          exact ⟨w, x, by convert hw' using 2; exact Fin.ext hi1, by convert hx' using 2; exact Fin.ext hj0, hadj.symm⟩
        · obtain ⟨w, hx', hw', hadj⟩ := h0t 2 (by decide) hb
          exact ⟨x, w, by convert hx' using 2; exact Fin.ext hi0, by convert hw' using 2; exact Fin.ext hj2, hadj⟩
        · obtain ⟨w, hx', hw', hadj⟩ := h0t 2 (by decide) hb
          exact ⟨w, x, by convert hw' using 2; exact Fin.ext hi2, by convert hx' using 2; exact Fin.ext hj0, hadj.symm⟩
        · obtain ⟨w, hx', hw', hadj⟩ := h0t 3 (by decide) hb
          exact ⟨x, w, by convert hx' using 2; exact Fin.ext hi0, by convert hw' using 2; exact Fin.ext hj3, hadj⟩
        · obtain ⟨w, hx', hw', hadj⟩ := h0t 3 (by decide) hb
          exact ⟨w, x, by convert hw' using 2; exact Fin.ext hi3, by convert hx' using 2; exact Fin.ext hj0, hadj.symm⟩
        · obtain ⟨w, hx', hw', hadj⟩ := h0t 4 (by decide) hb
          exact ⟨x, w, by convert hx' using 2; exact Fin.ext hi0, by convert hw' using 2; exact Fin.ext hj4, hadj⟩
        · obtain ⟨w, hx', hw', hadj⟩ := h0t 4 (by decide) hb
          exact ⟨w, x, by convert hw' using 2; exact Fin.ext hi4, by convert hx' using 2; exact Fin.ext hj0, hadj.symm⟩
  }
  have hnocyc : hasValidatedCycleAt g' 0 = false := by
    by_contra hne
    have ht : hasValidatedCycleAt g' 0 = true := by cases h : hasValidatedCycleAt g' 0 <;> simp_all
    exact hno (hasValidatedCycleAt_sound hemb' ht)
  change (if hasValidatedCycleAt g' 0 = true then true else
    match oracleFindIso tbl (stripToPiece g') with
    | some (targetIdx, bij, inv) => (targetIdx < pieces.size) && isPieceIso (stripToPiece g') pieces[targetIdx]! bij inv
    | none => false) = true at hcheck
  rw [ite_eq_right (by simp [hnocyc])] at hcheck
  cases ho : oracleFindIso tbl (stripToPiece g') with
  | none => rw [ho] at hcheck; contradiction
  | some val =>
    rcases val with ⟨targetIdx, bij, inv⟩
    rw [ho] at hcheck
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
    have hiso_f := stripToPiece_iso st hx_not hs0 hbd_surj hbd_mem hmask_iff
      hg'_sp.1 hg'_sp.2.1 hg'_sp.2.2.1 hg'_sp.2.2.2
    exact ⟨targetIdx, hcheck.1, ⟨isPieceIso_transfer hiso_f hcheck.2⟩⟩

/-! ## Section 4: Soundness of `visitBits`, `visitWords`, and `visitSlot` -/

lemma visitBits_spec (labelsSize wIdx : Nat) (stepFn : Nat → Array UInt64 → Bool) :
    ∀ (bRem : Nat) (c : Array UInt64), wIdx < c.size → bRem ≤ 64 →
      (visitBits labelsSize wIdx stepFn bRem c).1 = true →
      (visitBits labelsSize wIdx stepFn bRem c).2.size = c.size ∧
      (∀ j < wIdx * 64, bitsetGet (visitBits labelsSize wIdx stepFn bRem c).2 j = bitsetGet c j) ∧
      (∀ b < bRem, let idx := wIdx * 64 + b
        bitsetGet c idx = true → idx < labelsSize →
        ∃ c' : Array UInt64, c'.size = c.size ∧
          (∀ j ≤ idx, bitsetGet c' j = bitsetGet c j) ∧
          stepFn idx c' = true) := by
  intro bRem
  induction bRem with
  | zero =>
    intro c _ _ _
    exact ⟨rfl, fun _ _ => rfl, fun _ hb => by omega⟩
  | succ b ih =>
    intro c hw hb hok
    unfold visitBits at hok ⊢
    set idx := wIdx * 64 + b
    have hbit_eq : (((c[wIdx]! >>> b.toUInt64) &&& 1) != 0) = bitsetGet c idx := by
      unfold bitsetGet
      have hdiv : idx / 64 = wIdx := by dsimp [idx]; omega
      have hmod : idx % 64 = b := by dsimp [idx]; omega
      rw [hdiv, hmod, dite_eq_left hw, getElem!_pos c wIdx hw]
    dsimp only at hok ⊢
    by_cases hcond : ((((c[wIdx]! >>> b.toUInt64) &&& 1) != 0) && decide (idx < labelsSize)) = true
    · rw [ite_eq_left hcond] at hok ⊢
      by_cases hstep : (!stepFn idx c) = true
      · rw [ite_eq_left hstep] at hok; simp at hok
      · rw [ite_eq_right hstep] at hok ⊢
        have hstep_t : stepFn idx c = true := by cases hs : stepFn idx c <;> simp_all
        set c1 := bitsetClear c idx
        have hc1_sz : c1.size = c.size := bitsetClear_size c idx
        have hres := ih c1 (by omega) (by omega) hok
        refine ⟨hres.1.trans hc1_sz, ?_, ?_⟩
        · intro j hj
          rw [hres.2.1 j hj, bitsetGet_clear, ite_eq_right (by simp; omega)]
        · intro b' hb' hget' hlt'
          by_cases heq : b' = b
          · subst heq
            exact ⟨c, rfl, fun _ _ => rfl, hstep_t⟩
          · have hlt_b : b' < b := by omega
            have hget1 : bitsetGet c1 (wIdx * 64 + b') = true := by
              rw [bitsetGet_clear, ite_eq_right (by simp; omega)]; exact hget'
            obtain ⟨c', hc'sz, hc'eq, hsf⟩ := hres.2.2 b' hlt_b hget1 hlt'
            refine ⟨c', hc'sz.trans hc1_sz, fun j hj => ?_, hsf⟩
            rw [hc'eq j hj, bitsetGet_clear, ite_eq_right (by simp; omega)]
    · rw [ite_eq_right hcond] at hok ⊢
      have hres := ih c hw (by omega) hok
      refine ⟨hres.1, hres.2.1, ?_⟩
      intro b' hb' hget' hlt'
      by_cases heq : b' = b
      · subst heq
        exfalso; apply hcond
        change bitsetGet c idx = true at hget'
        change idx < labelsSize at hlt'
        simp [hbit_eq, hget', hlt']
      · exact hres.2.2 b' (by omega) hget' hlt'

private lemma visitWords_succ_ne_zero (labelsSize : Nat) (stepFn : Nat → Array UInt64 → Bool)
    (wIdx : Nat) (c : Array UInt64)
    (hw0 : (c[wIdx]! == 0) = false)
    (hok : visitWords labelsSize stepFn (wIdx + 1) c = true) :
    (visitBits labelsSize wIdx stepFn 64 c).1 = true ∧
    visitWords labelsSize stepFn wIdx (visitBits labelsSize wIdx stepFn 64 c).2 = true := by
  rw [visitWords.eq_2] at hok
  simp only [hw0, Bool.false_eq_true, ↓reduceIte] at hok
  generalize visitBits labelsSize wIdx stepFn 64 c = p at hok ⊢
  rcases p with ⟨ok, curCand'⟩
  cases ok
  · simp at hok
  · exact ⟨rfl, by simpa using hok⟩

lemma visitWords_spec (labelsSize : Nat) (stepFn : Nat → Array UInt64 → Bool) :
    ∀ (wRem : Nat) (c : Array UInt64), wRem ≤ c.size →
      visitWords labelsSize stepFn wRem c = true →
      ∀ idx < labelsSize, idx / 64 < wRem → bitsetGet c idx = true →
      ∃ c' : Array UInt64, c'.size = c.size ∧
        (∀ j ≤ idx, bitsetGet c' j = bitsetGet c j) ∧
        stepFn idx c' = true := by
  intro wRem
  induction wRem with
  | zero => intro _ _ _ _ h; omega
  | succ wIdx ih =>
    intro c hw hok idx hlt hdiv hget
    cases hw0 : (c[wIdx]! == 0)
    · obtain ⟨hvb_ok, hvb_rest⟩ := visitWords_succ_ne_zero labelsSize stepFn wIdx c hw0 hok
      have hvb_sp := visitBits_spec labelsSize wIdx stepFn 64 c (by omega) le_rfl hvb_ok
      have hcur_sz : (visitBits labelsSize wIdx stepFn 64 c).2.size = c.size := hvb_sp.1
      by_cases heq : idx / 64 = wIdx
      · have hidx_eq : wIdx * 64 + idx % 64 = idx := by omega
        have hres := hvb_sp.2.2 (idx % 64) (Nat.mod_lt _ (by omega))
        rw [hidx_eq] at hres
        exact hres hget hlt
      · have hdiv_lt : idx / 64 < wIdx := by omega
        have hidx_lt : idx < wIdx * 64 := by omega
        have hget1 : bitsetGet (visitBits labelsSize wIdx stepFn 64 c).2 idx = true := by
          rw [hvb_sp.2.1 idx hidx_lt]; exact hget
        obtain ⟨c', hc'sz, hc'eq, hsf⟩ := ih _ (by omega) hvb_rest idx hlt hdiv_lt hget1
        refine ⟨c', hc'sz.trans hcur_sz, fun j hj => ?_, hsf⟩
        rw [hc'eq j hj, hvb_sp.2.1 j (by omega)]
    · rw [visitWords.eq_2] at hok
      simp only [hw0, ↓reduceIte] at hok
      have hw_eq0 : c[wIdx]! = 0 := by simpa using hw0
      have hne : idx / 64 ≠ wIdx := by
        intro heq
        unfold bitsetGet at hget
        rw [heq, dite_eq_left (by omega : wIdx < c.size)] at hget
        rw [getElem!_pos c wIdx (by omega)] at hw_eq0
        rw [uint64_eq_zero_bit_false hw_eq0 (idx % 64) (Nat.mod_lt _ (by omega))] at hget
        contradiction
      exact ih c (by omega) hok idx hlt (by omega) hget

private lemma filterCompatible_size (labels : Array (Nat × Array Nat))
    (vProfs : Array (Array (Nat × Nat × Bool × Nat)))
    (masks : Array (Array UInt64)) (idx : Nat) (cand : Array UInt64) (limit : Nat) :
    (filterCompatible labels vProfs masks idx cand limit).1.size = cand.size := by
  have happ : ∀ (key : Nat) (a : Array UInt64) (l : Nat),
      (applyMaskOne masks key a l).1.size = a.size := by
    intro key a l
    unfold applyMaskOne
    split_ifs with h0
    · rfl
    · generalize hbn : bitsetAndNotLim a masks[key]! l = p
      rcases p with ⟨c', nz⟩
      have hsz : c'.size = a.size := by
        have := (bitsetAndNotLim_spec a masks[key]! l).1
        rwa [hbn] at this
      cases nz <;> simpa using hsz
  have hloop : ∀ (mp : Array Nat) (feats : Array (Nat × Nat × Bool × Nat)) (d k : Nat)
      (cur : Array UInt64) (lim : Nat),
      feats.size - k ≤ d →
      (filterCompatLoop masks mp feats k cur lim).1.size = cur.size := by
    intro mp feats d
    induction d with
    | zero =>
      intro k cur lim hdk
      rw [filterCompatLoop]
      split_ifs with h1 h2
      · rfl
      · omega
      · rfl
    | succ d ihd =>
      intro k cur lim hdk
      rw [filterCompatLoop]
      split_ifs with h1 h2
      · rfl
      · rw [ihd (k + 1) _ _ (by omega)]
        set s1 := if feats[k].2.2.2 + 2 ≤ 4 then applyMaskOne masks
          (featureKey mp[feats[k].1]! mp[feats[k].2.1]! (!feats[k].2.2.1) (4 - feats[k].2.2.2)) cur lim
          else (cur, lim)
        have hs1 : s1.1.size = cur.size := by dsimp [s1]; split_ifs; exact happ _ _ _; rfl
        set s2 := if feats[k].2.2.2 + 2 ≤ 8 then applyMaskOne masks
          (featureKey mp[feats[k].1]! mp[feats[k].2.1]! (!feats[k].2.2.1) (8 - feats[k].2.2.2)) s1.1 s1.2
          else (s1.1, s1.2)
        have hs2 : s2.1.size = cur.size := by dsimp [s2]; split_ifs; exact (happ _ _ _).trans hs1; exact hs1
        split_ifs
        · exact (happ _ _ _).trans hs2
        · exact hs2
      · rfl
  unfold filterCompatible
  split_ifs with h0
  · rfl
  · exact hloop labels[idx]!.2 vProfs[labels[idx]!.1]! vProfs[labels[idx]!.1]!.size 0 cand limit le_rfl

/-- Soundness of `visitSlot`: by induction on `fuel`, ANY remaining sorted list `rem` of valid
    disjoint non-adjacent children (with arbitrary length!) closes into `pieces`. -/
lemma visitSlot_sound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno : ¬ HasDyadic4 G)
    (tbl : CanonTable) (pieces : Array PieceGraph)
    (hvalid : ∀ i < pieces.size, pieces[i]!.valid = true)
    (slot : Fin 5 → Option V)
    (hslot_inj : ∀ s t : Fin 5, ∀ v : V, slot s = some v → slot t = some v → s = t)
    {x : V} (hs0 : slot 0 = some x) (hdeg : 3 ≤ G.degree x)
    (C_new : Finset V)
    (hbd_surj : ∀ w ∈ boundary G C_new, ∃ t : Fin 5, t.val ≠ 0 ∧ slot t = some w)
    (hbd_mem : ∀ t : Fin 5, t.val ≠ 0 → ∀ w, slot t = some w → w ∈ boundary G C_new) :
    let labels := (buildLabels pieces).1
    let vProfs := pieces.map validatedFeatures
    let masks := buildFeatureMasks labels vProfs
    ∀ (fuel : Nat) (done : Finset V) (H : AdjGraph) (cand : Array UInt64) (limit : Nat)
      (rem : List (Finset V × Nat)),
      ExactState G slot done H →
      x ∉ done →
      C_new = insert x (done ∪ rem.foldr (fun p acc => p.1 ∪ acc) ∅) →
      cand.size = (labels.size + 63) / 64 →
      rem.Pairwise (fun a b => b.2 ≤ a.2) →
      rem.Pairwise (fun a b => Disjoint a.1 b.1 ∧ ∀ u ∈ a.1, ∀ v ∈ b.1, ¬ G.Adj u v) →
      (∀ p ∈ rem,
        p.2 < labels.size ∧
        bitsetGet cand p.2 = true ∧
        p.2 / 64 < limit ∧
        Disjoint done p.1 ∧
        (∀ a ∈ done, ∀ b ∈ p.1, ¬ G.Adj a b) ∧
        (∀ s : Fin 5, ∀ v : V, slot s = some v → v ∉ p.1) ∧
        ∃ iso : PieceIso G p.1 pieces[labels[p.2]!.1]!,
          ∀ u < pieces[labels[p.2]!.1]!.b,
            ∃ (hs : labels[p.2]!.2[u]! < 5) (hun : u < pieces[labels[p.2]!.1]!.g.n),
              slot ⟨labels[p.2]!.2[u]!, hs⟩ = some (iso.f ⟨u, hun⟩)) →
      visitSlot tbl pieces labels vProfs masks H cand limit fuel = true →
      ∃ i < pieces.size, Nonempty (PieceIso G C_new pieces[i]!) := by
  intro labels vProfs masks fuel
  obtain ⟨hlab_v, _, _⟩ := buildLabels_spec pieces
  change ∀ idx < labels.size, labels[idx]!.1 < pieces.size ∧
    ∃ k < (permsFor pieces[labels[idx]!.1]!.b).size,
      labels[idx]!.2 = (permsFor pieces[labels[idx]!.1]!.b)[k]! at hlab_v
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hvis
    unfold visitSlot at hvis; contradiction
  | succ fuel ih =>
    intro done H cand limit rem st hx_not hCeq hcand_sz hsort hpw hrem hvis
    unfold visitSlot at hvis
    have hfin : finishSlot tbl pieces H = true := by
      cases hf : finishSlot tbl pieces H
      · simp [hf] at hvis
      · rfl
    rw [hfin] at hvis
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvis
    cases rem with
    | nil =>
      simp only [List.foldr_nil, Finset.union_empty] at hCeq
      rw [hCeq] at hbd_surj hbd_mem ⊢
      exact finishSlot_sound hno tbl pieces st hslot_inj hx_not hs0 hdeg hbd_surj hbd_mem hfin
    | cons hd tl =>
      rcases hd with ⟨C, idx⟩
      have hhd := hrem (C, idx) (List.mem_cons_self ..)
      dsimp only at hhd
      obtain ⟨hidx_lt, hget, hlim, hdisj_d, hnoadj_d, hslot_not_C, isoC, hmpC⟩ := hhd
      have hidx_div : idx / 64 < min limit cand.size := by omega
      obtain ⟨c', hc'sz, hc'eq, hstep_ok⟩ := visitWords_spec labels.size _ (min limit cand.size) cand
        (Nat.min_le_right _ _) hvis idx hidx_lt hidx_div hget
      let pi := labels[idx]!.1
      let mp := labels[idx]!.2
      obtain ⟨hpi_lt, k_p, hk_p, hmp_eq⟩ := hlab_v idx hidx_lt
      have hp_valid := hvalid pi hpi_lt
      obtain ⟨_, hb3, hb4, _, _⟩ := PieceGraph.valid_spec hp_valid
      obtain ⟨hmp_sz, hmp_nd, _, _⟩ := hmp_eq ▸ permsFor_valid (by omega : pieces[pi]!.b = 3 ∨ pieces[pi]!.b = 4) hk_p
      set gNext := attachSlot H pieces[pi]! mp
      have stNext : ExactState G slot (done ∪ C) gNext :=
        exactState_attach st hslot_inj hp_valid isoC hdisj_d hnoadj_d hslot_not_C hmp_sz hmp_nd hmpC
      have hno_shared : hasValidatedCycleOnShared H gNext labels[idx]!.2 = false := by
        by_contra hne
        have ht : hasValidatedCycleOnShared H gNext labels[idx]!.2 = true := by
          cases h : hasValidatedCycleOnShared H gNext labels[idx]!.2
          · exact absurd h hne
          · rfl
        exact hno (hasValidatedCycleOnShared_sound stNext.toSlotEmbed ht)
      rw [hno_shared] at hstep_ok
      simp only [Bool.false_eq_true, ↓reduceIte] at hstep_ok
      set flt := filterCompatible labels vProfs masks idx c' (idx / 64 + 1)
      have hsort_hd := List.pairwise_cons.mp hsort
      have hpw_hd := List.pairwise_cons.mp hpw
      have hx_not' : x ∉ done ∪ C := by
        rw [Finset.mem_union]; push Not; exact ⟨hx_not, hslot_not_C 0 x hs0⟩
      have hCeq' : C_new = insert x ((done ∪ C) ∪ tl.foldr (fun p acc => p.1 ∪ acc) ∅) := by
        simpa [List.foldr_cons, Finset.union_assoc] using hCeq
      have hflt_sz : flt.1.size = (labels.size + 63) / 64 :=
        (filterCompatible_size labels vProfs masks idx c' (idx / 64 + 1)).trans (hc'sz.trans hcand_sz)
      apply ih (done ∪ C) gNext flt.1 flt.2 tl stNext hx_not' hCeq' hflt_sz hsort_hd.2 hpw_hd.2 _ hstep_ok
      intro q hq
      obtain ⟨hq_lt, hq_get, _, hq_disj_d, hq_noadj_d, hq_slot, isoQ, hmpQ⟩ :=
        hrem q (List.mem_cons_of_mem _ hq)
      have hq_le : q.2 ≤ idx := hsort_hd.1 q hq
      obtain ⟨hdisj_cq, hnoadj_cq⟩ := hpw_hd.1 q hq
      dsimp only at hdisj_cq hnoadj_cq
      have hflt := filterCompatible_sound hno pieces hvalid slot hdisj_cq hnoadj_cq
        idx q.2 hidx_lt hq_lt isoC isoQ hmpC hmpQ c' (idx / 64 + 1)
        (hc'sz.trans hcand_sz) (by rw [hc'eq q.2 hq_le]; exact hq_get) (by omega)
      refine ⟨hq_lt, hflt.2.1, hflt.2.2, Finset.disjoint_union_left.mpr ⟨hq_disj_d, hdisj_cq⟩,
        ?_, hq_slot, isoQ, hmpQ⟩
      intro a ha b hb
      rw [Finset.mem_union] at ha
      rcases ha with had | haC
      · exact hq_noadj_d a had b hb
      · exact hnoadj_cq a haC b hb

/-! ## Section 5: Choosing Normalized Slots & Pure-Kernel Soundness Theorem -/

private lemma normalized_first_3 :
    isNormalizedFirst #[0, 1, 2] = true ∧
    isNormalizedFirst #[1, 0, 2] = true ∧
    isNormalizedFirst #[1, 2, 0] = true := by decide

private lemma normalized_first_4 :
    isNormalizedFirst #[0, 1, 2, 3] = true ∧
    isNormalizedFirst #[1, 0, 2, 3] = true ∧
    isNormalizedFirst #[1, 2, 0, 3] = true ∧
    isNormalizedFirst #[1, 2, 3, 0] = true := by decide

private lemma range_filter_getElem? (b u₀ u : Nat) (hb : b = 3 ∨ b = 4)
    (hu₀ : u₀ < b) (hu : u < b) (hne : u ≠ u₀) :
    ((List.range b).filter (· != u₀))[if u < u₀ then u else u - 1]? = some u := by
  rcases hb with rfl | rfl
  · interval_cases u₀ <;> interval_cases u <;> (try omega) <;> decide
  · interval_cases u₀ <;> interval_cases u <;> (try omega) <;> decide

private lemma pieceIso_cast_hmp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (pieces : Array PieceGraph) (slot : Fin 5 → Option V)
    {C : Finset V} {mp : Array Nat} {i j : Nat} (heq : j = i)
    (iso : PieceIso G C pieces[i]!)
    (hmp : ∀ u < pieces[i]!.b, ∃ (hs : mp[u]! < 5) (hun : u < pieces[i]!.g.n),
      slot ⟨mp[u]!, hs⟩ = some (iso.f ⟨u, hun⟩)) :
    ∃ iso' : PieceIso G C pieces[j]!,
      ∀ u < pieces[j]!.b, ∃ (hs : mp[u]! < 5) (hun : u < pieces[j]!.g.n),
        slot ⟨mp[u]!, hs⟩ = some (iso'.f ⟨u, hun⟩) := by
  subst heq; exact ⟨iso, hmp⟩

/-- Helper: given any piece `C` with `iso : PieceIso G C p`, `p.valid = true`, `x ∈ boundary G C`,
    `boundary G C ⊆ insert x (boundary G C_new)`, and an injective `slot` mapping `0 ↦ x` and
    `{1..4}` onto `boundary G C_new`, find its placement index `idx < labels.size`. -/
private lemma exists_placement_idx {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (pieces : Array PieceGraph) (hvalid : ∀ i < pieces.size, pieces[i]!.valid = true)
    (slot : Fin 5 → Option V)
    (hslot_inj : ∀ s t : Fin 5, ∀ v : V, slot s = some v → slot t = some v → s = t)
    {x : V} (hs0 : slot 0 = some x)
    {C_new : Finset V}
    (hbd_surj : ∀ w ∈ boundary G C_new, ∃ t : Fin 5, t.val ≠ 0 ∧ slot t = some w)
    {C : Finset V} {i : Nat} (hi : i < pieces.size)
    (hx_bd : x ∈ boundary G C)
    (hbd_sub : boundary G C ⊆ insert x (boundary G C_new))
    (iso : PieceIso G C pieces[i]!) :
    let labels := (buildLabels pieces).1
    ∃ (idx : Nat), idx < labels.size ∧ labels[idx]!.1 = i ∧
      (∀ u < pieces[i]!.b,
        ∃ (hs : labels[idx]!.2[u]! < 5) (hun : u < pieces[i]!.g.n),
          slot ⟨labels[idx]!.2[u]!, hs⟩ = some (iso.f ⟨u, hun⟩)) := by
  intro labels
  obtain ⟨_, hcomp, _⟩ := buildLabels_spec pieces
  obtain ⟨_, hb3, hb4, hbn, _⟩ := PieceGraph.valid_spec (hvalid i hi)
  have hslot_of : ∀ u : Fin pieces[i]!.b, ∃ s : Fin 5, slot s = some (iso.f ⟨u.val, by omega⟩) := by
    intro u
    have hw : iso.f ⟨u.val, by omega⟩ ∈ boundary G C := (iso.term_iff ⟨u.val, by omega⟩).mp u.isLt
    have hw' := hbd_sub hw
    rw [Finset.mem_insert] at hw'
    rcases hw' with hwx | hwbd
    · exact ⟨0, hwx ▸ hs0⟩
    · obtain ⟨t, _, hst⟩ := hbd_surj _ hwbd
      exact ⟨t, hst⟩
  let sl : Fin pieces[i]!.b → Fin 5 := fun u => (hslot_of u).choose
  have hsl_eq : ∀ u : Fin pieces[i]!.b, slot (sl u) = some (iso.f ⟨u.val, by omega⟩) :=
    fun u => (hslot_of u).choose_spec
  have hsl_inj : Function.Injective sl := by
    intro u₁ u₂ heq
    have h1 := hsl_eq u₁; rw [heq] at h1
    have h2 := Option.some.inj (h1.symm.trans (hsl_eq u₂))
    exact Fin.ext (congrArg (Fin.val : Fin pieces[i]!.g.n → Nat) (iso.inj h2))
  obtain ⟨u₀, hu₀b, hfu₀⟩ := iso.surj_bd x hx_bd
  have hsl0 : sl ⟨u₀.val, hu₀b⟩ = 0 := by
    apply hslot_inj _ _ x
    · rw [hsl_eq ⟨u₀.val, hu₀b⟩, hfu₀]
    · exact hs0
  have hcase : pieces[i]!.b = 3 ∨ pieces[i]!.b = 4 := by omega
  rcases hcase with hb_eq | hb_eq
  · set s0 := sl ⟨0, by omega⟩
    set s1 := sl ⟨1, by omega⟩
    set s2 := sl ⟨2, by omega⟩
    have h0_in : s0 = 0 ∨ s1 = 0 ∨ s2 = 0 := by
      have : u₀.val = 0 ∨ u₀.val = 1 ∨ u₀.val = 2 := by omega
      rcases this with h | h | h
      · left; exact (congrArg sl (Fin.ext h.symm)).trans hsl0
      · right; left; exact (congrArg sl (Fin.ext h.symm)).trans hsl0
      · right; right; exact (congrArg sl (Fin.ext h.symm)).trans hsl0
    obtain ⟨k, hk, hmp_eq⟩ := perms3_complete
      (hsl_inj.ne (by simp)) (hsl_inj.ne (by simp)) (hsl_inj.ne (by simp)) h0_in
    have hk' : k < (permsFor pieces[i]!.b).size := by simpa [permsFor, hb_eq] using hk
    obtain ⟨idx, hidx, hlab⟩ := hcomp i hi k hk'
    change labels[idx]! = (i, (permsFor pieces[i]!.b)[k]!) at hlab
    refine ⟨idx, hidx, by rw [hlab], fun u hu => ?_⟩
    have hmp2 : labels[idx]!.2 = #[s0.val, s1.val, s2.val] := by
      rw [hlab]; simpa [permsFor, hb_eq] using hmp_eq
    have hu_cases : u = 0 ∨ u = 1 ∨ u = 2 := by omega
    rcases hu_cases with rfl | rfl | rfl
    · refine ⟨by rw [hmp2]; exact s0.isLt, by omega, ?_⟩
      convert hsl_eq ⟨0, by omega⟩ using 2; exact Fin.ext (by simp [hmp2]; rfl)
    · refine ⟨by rw [hmp2]; exact s1.isLt, by omega, ?_⟩
      convert hsl_eq ⟨1, by omega⟩ using 2; exact Fin.ext (by simp [hmp2]; rfl)
    · refine ⟨by rw [hmp2]; exact s2.isLt, by omega, ?_⟩
      convert hsl_eq ⟨2, by omega⟩ using 2; exact Fin.ext (by simp [hmp2]; rfl)
  · set s0 := sl ⟨0, by omega⟩
    set s1 := sl ⟨1, by omega⟩
    set s2 := sl ⟨2, by omega⟩
    set s3 := sl ⟨3, by omega⟩
    have h0_in : s0 = 0 ∨ s1 = 0 ∨ s2 = 0 ∨ s3 = 0 := by
      have : u₀.val = 0 ∨ u₀.val = 1 ∨ u₀.val = 2 ∨ u₀.val = 3 := by omega
      rcases this with h | h | h | h
      · left; exact (congrArg sl (Fin.ext h.symm)).trans hsl0
      · right; left; exact (congrArg sl (Fin.ext h.symm)).trans hsl0
      · right; right; left; exact (congrArg sl (Fin.ext h.symm)).trans hsl0
      · right; right; right; exact (congrArg sl (Fin.ext h.symm)).trans hsl0
    obtain ⟨k, hk, hmp_eq⟩ := perms4_complete
      (hsl_inj.ne (by simp)) (hsl_inj.ne (by simp)) (hsl_inj.ne (by simp))
      (hsl_inj.ne (by simp)) (hsl_inj.ne (by simp)) (hsl_inj.ne (by simp)) h0_in
    have hk' : k < (permsFor pieces[i]!.b).size := by simpa [permsFor, hb_eq] using hk
    obtain ⟨idx, hidx, hlab⟩ := hcomp i hi k hk'
    change labels[idx]! = (i, (permsFor pieces[i]!.b)[k]!) at hlab
    refine ⟨idx, hidx, by rw [hlab], fun u hu => ?_⟩
    have hmp2 : labels[idx]!.2 = #[s0.val, s1.val, s2.val, s3.val] := by
      rw [hlab]; simpa [permsFor, hb_eq] using hmp_eq
    have hu_cases : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
    rcases hu_cases with rfl | rfl | rfl | rfl
    · refine ⟨by rw [hmp2]; exact s0.isLt, by omega, ?_⟩
      convert hsl_eq ⟨0, by omega⟩ using 2; exact Fin.ext (by simp [hmp2]; rfl)
    · refine ⟨by rw [hmp2]; exact s1.isLt, by omega, ?_⟩
      convert hsl_eq ⟨1, by omega⟩ using 2; exact Fin.ext (by simp [hmp2]; rfl)
    · refine ⟨by rw [hmp2]; exact s2.isLt, by omega, ?_⟩
      convert hsl_eq ⟨2, by omega⟩ using 2; exact Fin.ext (by simp [hmp2]; rfl)
    · refine ⟨by rw [hmp2]; exact s3.isLt, by omega, ?_⟩
      convert hsl_eq ⟨3, by omega⟩ using 2; exact Fin.ext (by simp [hmp2]; rfl)

/-- **Pure-Kernel Soundness Metatheorem for `checkTw4Closure`.**
    If `checkTw4Closure pieces = true` for ANY finite table `pieces`, then every nonempty
    finite simple graph `G` with `δ(G) ≥ 3` and `tw(G) ≤ 4` contains `C_4, C_8, C_{16},` or `C_{32}`.
    This theorem depends ONLY on `[propext, Classical.choice, Quot.sound]`. -/
theorem _root_.EgLean.checkTw4Closure_sound
    (pieces : Array PieceGraph)
    (hchk : checkTw4Closure pieces = true)
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (htw : HasTreewidthLe G 4) :
    HasCycleLen G 4 ∨ HasCycleLen G 8 ∨ HasCycleLen G 16 ∨ HasCycleLen G 32 := by
  classical
  -- Unpack `checkTw4Closure pieces = true`
  unfold checkTw4Closure at hchk
  have hne0 : pieces.size ≠ 0 := by
    intro h0; simp [h0] at hchk
  rw [ite_eq_right (by simp [hne0])] at hchk
  have hvalid : ∀ i < pieces.size, pieces[i]!.valid = true := by
    have hall : allNat pieces.size (fun i => pieces[i]!.valid) = true := by
      cases h : allNat pieces.size (fun i => pieces[i]!.valid)
      · simp [h] at hchk
      · rfl
    exact allNat_eq_true.mp hall
  have hall_t : allNat pieces.size (fun i => pieces[i]!.valid) = true := allNat_eq_true.mpr hvalid
  rw [ite_eq_right (by simp [hall_t])] at hchk
  set tbl := oracleBuildCanonTable pieces
  have hfin0 : finishSlot tbl pieces emptySlotGraph = true := by
    cases h : finishSlot tbl pieces emptySlotGraph
    · simp [h] at hchk
    · rfl
  rw [ite_eq_right (by simp [hfin0])] at hchk
  set labels := (buildLabels pieces).1
  set firsts := (buildLabels pieces).2
  set vProfs := pieces.map validatedFeatures
  set masks := buildFeatureMasks labels vProfs
  have hfirsts_ok : ∀ fi < firsts.size,
      let (firstIdx, startIdx) := firsts[fi]!
      let (pi, mp) := labels[firstIdx]!
      let g1 := attachSlot emptySlotGraph pieces[pi]! mp
      let cand0 := bitsetRange labels.size startIdx
      let (cand1, lim1) := filterCompatible labels vProfs masks firstIdx cand0 cand0.size
      visitSlot tbl pieces labels vProfs masks g1 cand1 lim1 6 = true :=
    allNat_eq_true.mp hchk
  obtain ⟨hlab_v, hlab_c, hlab_nf⟩ := buildLabels_spec pieces
  change ∀ idx < labels.size, labels[idx]!.1 < pieces.size ∧
    ∃ k < (permsFor pieces[labels[idx]!.1]!.b).size,
      labels[idx]!.2 = (permsFor pieces[labels[idx]!.1]!.b)[k]! at hlab_v
  change ∀ idx < labels.size, isNormalizedFirst labels[idx]!.2 = true →
    ∃ fi < firsts.size, firsts[fi]!.1 = idx ∧
      ∀ j < labels.size, labels[idx]!.1 ≤ labels[j]!.1 → firsts[fi]!.2 ≤ j at hlab_nf
  -- Apply general width-4 processing induction by contradiction
  by_contra hno
  change ¬ HasDyadic4 G at hno
  let Inv : Finset V → Prop := fun C => ∃ i < pieces.size, Nonempty (PieceIso G C pieces[i]!)
  apply contradiction_of_piece_invariant G htw Inv _ (fun C ⟨i, hi, ⟨iso⟩⟩ => iso.boundary_nonempty (hvalid i hi))
  intro x children C_new hch hdisj hx_not hC_new hbd_le
  -- Geometric inclusion: every child's boundary lies in `insert x (boundary G C_new)`
  have hchild_bd_sub : ∀ C ∈ children, boundary G C ⊆ insert x (boundary G C_new) := by
    intro C hC w hw
    rw [Finset.mem_insert]
    by_cases hwx : w = x
    · exact Or.inl hwx
    · right
      obtain ⟨hw_notC, u, huC, huw⟩ := mem_boundary.mp hw
      refine mem_boundary.mpr ⟨?_, u, ?_, huw⟩
      · intro hw_new
        rw [hC_new, Finset.mem_insert, Finset.mem_biUnion] at hw_new
        rcases hw_new with rfl | ⟨C', hC', hwC'⟩
        · exact hwx rfl
        · have hne : C ≠ C' := fun h => hw_notC (h ▸ hwC')
          exact (hdisj C hC C' hC' hne).2 u huC w hwC' huw
      · rw [hC_new, Finset.mem_insert, Finset.mem_biUnion]
        exact Or.inr ⟨C, hC, huC⟩
  have hbd_not_child : ∀ C ∈ children, ∀ w ∈ boundary G C_new, w ∉ C := by
    intro C hC w hw hwC
    exact (mem_boundary.mp hw).1 (by rw [hC_new, Finset.mem_insert, Finset.mem_biUnion]; exact Or.inr ⟨C, hC, hwC⟩)
  -- Helper to turn any nodup list `L` of `boundary G C_new` (length ≤ 4) into a `slot` function
  have mk_slot : ∀ (L : List V), L.Nodup → (∀ w, w ∈ L ↔ w ∈ boundary G C_new) → L.length ≤ 4 →
      ∃ slot : Fin 5 → Option V,
        slot 0 = some x ∧
        (∀ t : Fin 4, slot ⟨t.val + 1, by omega⟩ = L[t.val]?) ∧
        (∀ s t : Fin 5, ∀ v : V, slot s = some v → slot t = some v → s = t) ∧
        (∀ w ∈ boundary G C_new, ∃ t : Fin 5, t.val ≠ 0 ∧ slot t = some w) ∧
        (∀ t : Fin 5, t.val ≠ 0 → ∀ w, slot t = some w → w ∈ boundary G C_new) := by
    intro L hLnd hLmem hLlen
    let slot : Fin 5 → Option V := fun s => if s.val = 0 then some x else L[s.val - 1]?
    have hx_not_L : x ∉ L := fun h => by
      have hbd := (hLmem x).mp h
      exact (mem_boundary.mp hbd).1 (by rw [hC_new]; exact Finset.mem_insert_self x _)
    refine ⟨slot, rfl, fun t => by simp [slot], ?_, ?_, ?_⟩
    · intro s t v hs ht
      dsimp [slot] at hs ht
      split_ifs at hs ht with hs0 ht0
      · exact Fin.ext (hs0.trans ht0.symm)
      · have hvx : v = x := Option.some.inj hs.symm
        rw [hvx] at ht
        exact absurd (List.mem_of_getElem? ht) hx_not_L
      · have hvx : v = x := Option.some.inj ht.symm
        rw [hvx] at hs
        exact absurd (List.mem_of_getElem? hs) hx_not_L
      · rw [List.getElem?_eq_some_iff] at hs ht
        rcases hs with ⟨hs_lt, hs_eq⟩
        rcases ht with ⟨ht_lt, ht_eq⟩
        have hidx := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hLnd
          (a₁ := ⟨s.val - 1, hs_lt⟩) (a₂ := ⟨t.val - 1, ht_lt⟩) (hs_eq.trans ht_eq.symm))
        dsimp only at hidx
        exact Fin.ext (by omega)
    · intro w hw
      obtain ⟨k, hk, hkw⟩ := List.mem_iff_getElem.mp ((hLmem w).mpr hw)
      refine ⟨⟨k + 1, by omega⟩, by simp, ?_⟩
      dsimp [slot]; simp [List.getElem?_eq_getElem hk, hkw]
    · intro t ht0 w hst
      dsimp [slot] at hst
      rw [ite_eq_right ht0] at hst
      exact (hLmem w).mp (List.mem_of_getElem? hst)
  -- Case split: `children = ∅` vs `children.Nonempty`
  by_cases hch_empty : children = ∅
  · subst hch_empty
    have hC_eq : C_new = insert x ∅ := by simpa using hC_new
    set L := (boundary G C_new).toList
    have hLlen : L.length ≤ 4 := by simpa [L] using hbd_le
    obtain ⟨slot, hs0, _, hslot_inj, hbd_surj, hbd_mem⟩ :=
      mk_slot L (Finset.nodup_toList _) (fun w => Finset.mem_toList) hLlen
    rw [hC_eq] at hbd_surj hbd_mem ⊢
    exact finishSlot_sound hno tbl pieces (exactState_empty G slot hslot_inj) hslot_inj
      (Finset.notMem_empty x) hs0 (hdeg x) hbd_surj hbd_mem hfin0
  · have hch_ne : children.Nonempty := Finset.ne_empty_iff_nonempty.mp hch_empty
    -- Assign each child `C ∈ children` a piece index `< pieces.size` and `PieceIso`
    let pieceIdx (C : Finset V) : Nat :=
      if h : C ∈ children then (hch C h).2.2.2.choose else 0
    have hpieceIdx_lt : ∀ C ∈ children, pieceIdx C < pieces.size := fun C hC => by
      dsimp [pieceIdx]; rw [dite_eq_left hC]; exact (hch C hC).2.2.2.choose_spec.1
    have hisoOf : ∀ C ∈ children, Nonempty (PieceIso G C pieces[pieceIdx C]!) := fun C hC => by
      dsimp [pieceIdx]; rw [dite_eq_left hC]; exact (hch C hC).2.2.2.choose_spec.2
    -- Pick child `C₀ ∈ children` minimizing `pieceIdx`
    obtain ⟨C₀, hC₀_mem, hC₀_min⟩ := Finset.exists_min_image children pieceIdx hch_ne
    set i₀ := pieceIdx C₀
    have hi₀_lt : i₀ < pieces.size := hpieceIdx_lt C₀ hC₀_mem
    obtain ⟨iso₀⟩ := hisoOf C₀ hC₀_mem
    change PieceIso G C₀ pieces[i₀]! at iso₀
    have hp₀_valid := hvalid i₀ hi₀_lt
    obtain ⟨_, hb₀3, hb₀4, hb₀n, _⟩ := PieceGraph.valid_spec hp₀_valid
    -- Find `u₀ < p₀.b` mapping to `x`
    obtain ⟨u₀, hu₀b, hfu₀⟩ := iso₀.surj_bd x (hch C₀ hC₀_mem).2.2.1
    -- Order `C₀`'s remaining `p₀.b - 1` boundary vertices first in `L`, so `mp₀` is normalized!
    let idxList : List Nat := (List.range pieces[i₀]!.b).filter (· != u₀.val)
    let rest0 : List V := idxList.map fun u => if h : u < pieces[i₀]!.g.n then iso₀.f ⟨u, h⟩ else x
    have hidxList_nd : idxList.Nodup := (List.nodup_range).filter _
    have hidxList_mem : ∀ u, u ∈ idxList ↔ u < pieces[i₀]!.b ∧ u ≠ u₀.val := by
      intro u; simp [idxList]
    have hrest0_nd : rest0.Nodup := by
      refine hidxList_nd.map_on ?_
      intro u₁ hu₁ u₂ hu₂ heq
      have h1 := (hidxList_mem u₁).mp hu₁
      have h2 := (hidxList_mem u₂).mp hu₂
      rw [dite_eq_left (by omega : u₁ < pieces[i₀]!.g.n),
          dite_eq_left (by omega : u₂ < pieces[i₀]!.g.n)] at heq
      exact congrArg Fin.val (iso₀.inj heq)
    have hrest0_sub : ∀ w ∈ rest0, w ∈ boundary G C_new := by
      intro w hw
      rw [List.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩
      have hu' := (hidxList_mem u).mp hu
      rw [dite_eq_left (by omega : u < pieces[i₀]!.g.n)]
      have hbd0 : iso₀.f ⟨u, by omega⟩ ∈ boundary G C₀ := (iso₀.term_iff _).mp hu'.1
      have hsub := hchild_bd_sub C₀ hC₀_mem hbd0
      rw [Finset.mem_insert] at hsub
      refine hsub.resolve_left ?_
      intro heq
      have : u = u₀.val := congrArg Fin.val (iso₀.inj (heq.trans hfu₀.symm))
      exact hu'.2 this
    let extra : List V := (boundary G C_new \ rest0.toFinset).toList
    let L : List V := rest0 ++ extra
    have hL_nd : L.Nodup := by
      rw [List.nodup_append]
      refine ⟨hrest0_nd, Finset.nodup_toList _, fun a ha b hb heq => ?_⟩
      subst heq
      have := Finset.mem_toList.mp hb
      rw [Finset.mem_sdiff, List.mem_toFinset] at this
      exact this.2 ha
    have hL_mem : ∀ w, w ∈ L ↔ w ∈ boundary G C_new := by
      intro w
      rw [List.mem_append]
      constructor
      · rintro (h | h)
        · exact hrest0_sub w h
        · exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp h)).1
      · intro hw
        by_cases hr : w ∈ rest0
        · exact Or.inl hr
        · exact Or.inr (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hw, by simpa using hr⟩))
    have hL_len : L.length ≤ 4 := by
      have hcard : L.toFinset = boundary G C_new := by ext w; simp [hL_mem]
      rw [← List.toFinset_card_of_nodup hL_nd, hcard]
      exact hbd_le
    obtain ⟨slot, hs0, hslot_L, hslot_inj, hbd_surj, hbd_mem⟩ := mk_slot L hL_nd hL_mem hL_len
    -- Check exact slot values for `C₀`'s terminals and obtain `idx₀` + `isNormalizedFirst`!
    obtain ⟨idx₀, hidx₀_lt, hidx₀_i, hmp₀⟩ :=
      exists_placement_idx pieces hvalid slot hslot_inj hs0 hbd_surj hi₀_lt
        (hch C₀ hC₀_mem).2.2.1 (hchild_bd_sub C₀ hC₀_mem) iso₀
    have hmp₀_norm : isNormalizedFirst labels[idx₀]!.2 = true := by
      obtain ⟨_, k₀, hk₀, hmp₀_eq⟩ := hlab_v idx₀ hidx₀_lt
      have hmp₀_sz : labels[idx₀]!.2.size = pieces[i₀]!.b := by
        rw [hidx₀_i] at hmp₀_eq hk₀
        exact (hmp₀_eq ▸ permsFor_valid (by omega) hk₀).1
      -- Pin down `labels[idx₀]!.2[u]!` for every `u < pieces[i₀]!.b`
      have hslot_u : ∀ u (hu : u < pieces[i₀]!.b),
          labels[idx₀]!.2[u]! = if u = u₀.val then 0 else if u < u₀.val then u + 1 else u := by
        intro u hu
        obtain ⟨hs, hun, hsm⟩ := hmp₀ u hu
        by_cases heq : u = u₀.val
        · rw [ite_eq_left heq]
          have h0 : (⟨labels[idx₀]!.2[u]!, hs⟩ : Fin 5) = 0 := by
            apply hslot_inj _ _ x
            · rw [hsm]; congr 1; exact (congrArg iso₀.f (Fin.ext heq)).trans hfu₀
            · exact hs0
          exact congrArg Fin.val h0
        · rw [ite_eq_right heq]
          set pos := if u < u₀.val then u else u - 1
          have hpos_val : pos + 1 = if u < u₀.val then u + 1 else u := by dsimp [pos]; split_ifs <;> omega
          have hidx_pos : idxList[pos]? = some u :=
            range_filter_getElem? pieces[i₀]!.b u₀.val u (by omega) hu₀b hu heq
          have hL_pos : L[pos]? = some (iso₀.f ⟨u, hun⟩) := by
            have hpos_lt : pos < idxList.length := by
              rw [List.getElem?_eq_some_iff] at hidx_pos; exact hidx_pos.1
            have hr_lt : pos < rest0.length := by simpa [rest0] using hpos_lt
            have hL_eq : L[pos]? = rest0[pos]? := by
              dsimp [L]; rw [List.getElem?_append_left hr_lt]
            rw [hL_eq]
            dsimp [rest0]
            rw [List.getElem?_map, hidx_pos]
            simp [hun]
          have hpos4 : pos < 4 := by dsimp [pos]; split_ifs <;> omega
          have hsl_pos : slot ⟨pos + 1, by omega⟩ = some (iso₀.f ⟨u, hun⟩) := by
            rw [hslot_L ⟨pos, hpos4⟩, hL_pos]
          have heq_fin := hslot_inj ⟨labels[idx₀]!.2[u]!, hs⟩ ⟨pos + 1, by omega⟩ _ hsm hsl_pos
          exact (congrArg Fin.val heq_fin).trans hpos_val
      have hb_cases : pieces[i₀]!.b = 3 ∨ pieces[i₀]!.b = 4 := by omega
      rcases hb_cases with hb | hb
      · have harr : labels[idx₀]!.2 = #[labels[idx₀]!.2[0]!, labels[idx₀]!.2[1]!, labels[idx₀]!.2[2]!] := by
          apply Array.ext
          · simp [hmp₀_sz, hb]
          · intro j hj1 hj2
            have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by simp at hj2; omega
            rcases hj3 with rfl | rfl | rfl <;> simp [getElem!_pos, hmp₀_sz, hb]
        rw [harr, hslot_u 0 (by omega), hslot_u 1 (by omega), hslot_u 2 (by omega)]
        have : u₀.val = 0 ∨ u₀.val = 1 ∨ u₀.val = 2 := by omega
        rcases this with h | h | h
        · simpa [h] using normalized_first_3.1
        · simpa [h] using normalized_first_3.2.1
        · simpa [h] using normalized_first_3.2.2
      · have harr : labels[idx₀]!.2 = #[labels[idx₀]!.2[0]!, labels[idx₀]!.2[1]!, labels[idx₀]!.2[2]!, labels[idx₀]!.2[3]!] := by
          apply Array.ext
          · simp [hmp₀_sz, hb]
          · intro j hj1 hj2
            have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by simp at hj2; omega
            rcases hj4 with rfl | rfl | rfl | rfl <;> simp [getElem!_pos, hmp₀_sz, hb]
        rw [harr, hslot_u 0 (by omega), hslot_u 1 (by omega), hslot_u 2 (by omega), hslot_u 3 (by omega)]
        have : u₀.val = 0 ∨ u₀.val = 1 ∨ u₀.val = 2 ∨ u₀.val = 3 := by omega
        rcases this with h | h | h | h
        · simpa [h] using normalized_first_4.1
        · simpa [h] using normalized_first_4.2.1
        · simpa [h] using normalized_first_4.2.2.1
        · simpa [h] using normalized_first_4.2.2.2
    -- Obtain `(firstIdx, startIdx)` from `firsts`!
    obtain ⟨fi, hfi_lt, hfi_eq, hfi_start⟩ := hlab_nf idx₀ hidx₀_lt hmp₀_norm
    set startIdx := firsts[fi]!.2
    have hvisit := hfirsts_ok fi hfi_lt
    dsimp only at hvisit
    rw [hfi_eq] at hvisit
    -- Attach `C₀` to `emptySlotGraph`
    obtain ⟨_, k₀, hk₀, hmp₀_eq⟩ := hlab_v idx₀ hidx₀_lt
    obtain ⟨hmp₀_sz, hmp₀_nd, _, _⟩ := hmp₀_eq ▸ permsFor_valid
      (by have := PieceGraph.valid_spec (hvalid _ (hlab_v idx₀ hidx₀_lt).1); omega) hk₀
    have hslot_not_child : ∀ C ∈ children, ∀ s : Fin 5, ∀ v : V, slot s = some v → v ∉ C := by
      intro C hC s v hsv
      by_cases hs0' : s.val = 0
      · have hs_eq : s = 0 := Fin.ext hs0'
        rw [hs_eq, hs0] at hsv
        have hvx : v = x := Option.some.inj hsv.symm
        exact hvx ▸ hx_not C hC
      · exact hbd_not_child C hC v (hbd_mem s hs0' v hsv)
    obtain ⟨iso₀', hmp₀'⟩ := pieceIso_cast_hmp pieces slot hidx₀_i iso₀ hmp₀
    have st1 : ExactState G slot C₀ (attachSlot emptySlotGraph pieces[labels[idx₀]!.1]! labels[idx₀]!.2) := by
      simpa using exactState_attach (exactState_empty G slot hslot_inj) hslot_inj
        (hvalid _ (hlab_v idx₀ hidx₀_lt).1) iso₀' (Finset.disjoint_empty_left C₀)
        (fun a ha => absurd ha (Finset.notMem_empty a))
        (hslot_not_child C₀ hC₀_mem) hmp₀_sz hmp₀_nd hmp₀'
    -- Build sorted list `rem` of remaining children `(children.erase C₀)` paired with their placement index!
    have hex_rem : ∀ C ∈ children.erase C₀,
        ∃ idx < labels.size, labels[idx]!.1 = pieceIdx C ∧
          ∃ iso : PieceIso G C pieces[labels[idx]!.1]!,
            ∀ u < pieces[labels[idx]!.1]!.b,
              ∃ (hs : labels[idx]!.2[u]! < 5) (hun : u < pieces[labels[idx]!.1]!.g.n),
                slot ⟨labels[idx]!.2[u]!, hs⟩ = some (iso.f ⟨u, hun⟩) := by
      intro C hC
      have hCm : C ∈ children := Finset.mem_of_mem_erase hC
      obtain ⟨isoC⟩ := hisoOf C hCm
      obtain ⟨idx, hidx, hpi, hmpC⟩ :=
        exists_placement_idx pieces hvalid slot hslot_inj hs0 hbd_surj (hpieceIdx_lt C hCm)
          (hch C hCm).2.2.1 (hchild_bd_sub C hCm) isoC
      obtain ⟨isoC', hmpC'⟩ := pieceIso_cast_hmp pieces slot hpi isoC hmpC
      exact ⟨idx, hidx, hpi, isoC', hmpC'⟩
    let idxOf (C : Finset V) : Nat := if h : C ∈ children.erase C₀ then (hex_rem C h).choose else 0
    let remRaw : List (Finset V × Nat) := (children.erase C₀).toList.map (fun C => (C, idxOf C))
    let rem : List (Finset V × Nat) := remRaw.mergeSort (fun a b => decide (b.2 ≤ a.2))
    have hrem_perm : rem.Perm remRaw := List.mergeSort_perm _ _
    have hrem_sort : rem.Pairwise (fun a b => b.2 ≤ a.2) := by
      have hpw := List.pairwise_mergeSort (le := fun a b : Finset V × Nat => decide (b.2 ≤ a.2))
        (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hbc hab)
        (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Nat.le_total _ _)
        remRaw
      exact hpw.imp (by intro a b h; simpa using h)
    have hrem_mem_iff : ∀ p, p ∈ rem ↔ p.1 ∈ children.erase C₀ ∧ p.2 = idxOf p.1 := by
      intro p
      rw [hrem_perm.mem_iff]
      simp only [remRaw, List.mem_map, Finset.mem_toList]
      constructor
      · rintro ⟨C, hC, rfl⟩; exact ⟨hC, rfl⟩
      · rintro ⟨hC, hp2⟩; exact ⟨p.1, hC, Prod.ext rfl hp2.symm⟩
    have hrem_nd_fst : (rem.map Prod.fst).Nodup := by
      have hperm1 : (rem.map Prod.fst).Perm (remRaw.map Prod.fst) := hrem_perm.map Prod.fst
      have hmap : remRaw.map Prod.fst = (children.erase C₀).toList := by
        simp [remRaw, Function.comp_def]
      rw [hperm1.nodup_iff, hmap]
      exact Finset.nodup_toList _
    have hrem_pw : rem.Pairwise (fun a b => Disjoint a.1 b.1 ∧ ∀ u ∈ a.1, ∀ v ∈ b.1, ¬ G.Adj u v) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      have ha_mem := (hrem_mem_iff rem[a]).mp (List.getElem_mem ha)
      have hb_mem := (hrem_mem_iff rem[b]).mp (List.getElem_mem hb)
      have hne : rem[a].1 ≠ rem[b].1 := by
        intro heq
        have h1 : (rem.map Prod.fst)[a]'(by simp; exact ha) = (rem.map Prod.fst)[b]'(by simp; exact hb) := by
          simpa using heq
        have := List.nodup_iff_injective_getElem.mp hrem_nd_fst
          (a₁ := ⟨a, by simp; exact ha⟩) (a₂ := ⟨b, by simp; exact hb⟩) h1
        have : a = b := congrArg Fin.val this
        omega
      exact hdisj rem[a].1 (Finset.mem_of_mem_erase ha_mem.1) rem[b].1 (Finset.mem_of_mem_erase hb_mem.1) hne
    have hfold_eq : C₀ ∪ rem.foldr (fun p acc => p.1 ∪ acc) ∅ = children.biUnion id := by
      have hfold_mem : ∀ v, v ∈ rem.foldr (fun p acc => p.1 ∪ acc) ∅ ↔ ∃ p ∈ rem, v ∈ p.1 := by
        intro v
        induction rem with
        | nil => simp
        | cons hd tl ih => simp [ih]
      ext v
      rw [Finset.mem_union, hfold_mem, Finset.mem_biUnion]
      constructor
      · rintro (hv0 | ⟨p, hp, hvp⟩)
        · exact ⟨C₀, hC₀_mem, hv0⟩
        · exact ⟨p.1, Finset.mem_of_mem_erase ((hrem_mem_iff p).mp hp).1, hvp⟩
      · rintro ⟨C, hC, hvC⟩
        by_cases hCC₀ : C = C₀
        · exact Or.inl (hCC₀ ▸ hvC)
        · right
          have hCe : C ∈ children.erase C₀ := Finset.mem_erase.mpr ⟨hCC₀, hC⟩
          exact ⟨(C, idxOf C), (hrem_mem_iff (C, idxOf C)).mpr ⟨hCe, rfl⟩, hvC⟩
    -- Set up `cand0 = bitsetRange labels.size startIdx` and `(cand1, lim1)`
    set cand0 := bitsetRange labels.size startIdx
    have hcand0_sz : cand0.size = (labels.size + 63) / 64 := by
      dsimp [cand0, bitsetRange]; simp
    set flt0 := filterCompatible labels vProfs masks idx₀ cand0 cand0.size
    have hflt0_sz : flt0.1.size = (labels.size + 63) / 64 :=
      (filterCompatible_size labels vProfs masks idx₀ cand0 cand0.size).trans hcand0_sz
    -- Apply `visitSlot_sound`!
    apply visitSlot_sound hno tbl pieces hvalid slot hslot_inj hs0 (hdeg x) C_new hbd_surj hbd_mem
      6 C₀ (attachSlot emptySlotGraph pieces[labels[idx₀]!.1]! labels[idx₀]!.2) flt0.1 flt0.2 rem
      st1 (hx_not C₀ hC₀_mem) (by rw [hfold_eq]; exact hC_new) hflt0_sz hrem_sort hrem_pw _ hvisit
    intro q hq
    obtain ⟨hqe, hq2⟩ := (hrem_mem_iff q).mp hq
    have hq_spec := (hex_rem q.1 hqe).choose_spec
    have hq_idx : q.2 = (hex_rem q.1 hqe).choose := by
      rw [hq2]; dsimp [idxOf]; rw [dite_eq_left hqe]
    rw [hq_idx]
    obtain ⟨hq_lt, hq_pi, isoQ, hmpQ⟩ := hq_spec
    have hqm : q.1 ∈ children := Finset.mem_of_mem_erase hqe
    have hq_ne : q.1 ≠ C₀ := (Finset.mem_erase.mp hqe).1
    obtain ⟨hdisj0q, hnoadj0q⟩ := hdisj C₀ hC₀_mem q.1 hqm hq_ne.symm
    have hstart_le : startIdx ≤ (hex_rem q.1 hqe).choose := by
      apply hfi_start _ hq_lt
      rw [hidx₀_i, hq_pi]
      exact hC₀_min q.1 hqm
    have hget0 : bitsetGet cand0 (hex_rem q.1 hqe).choose = true :=
      bitsetGet_range hstart_le hq_lt
    have hflt := filterCompatible_sound hno pieces hvalid slot hdisj0q hnoadj0q
      idx₀ (hex_rem q.1 hqe).choose hidx₀_lt hq_lt iso₀' isoQ hmp₀' hmpQ cand0 cand0.size
      hcand0_sz hget0 (by omega)
    exact ⟨hq_lt, hflt.2.1, hflt.2.2, hdisj0q, hnoadj0q, hslot_not_child q.1 hqm, isoQ, hmpQ⟩

end EgLean.Tw4
