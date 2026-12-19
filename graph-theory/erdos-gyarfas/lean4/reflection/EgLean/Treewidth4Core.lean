import EgLean.Treewidth4Helpers
import EgLean.TreeDecomp
import Mathlib.Tactic

namespace EgLean.Tw4

open SimpleGraph

/-! # Pure-Kernel Soundness Core for the Treewidth-4 Reflexive Checker

These lemmas use only the standard axioms.
-/

/-- `G` contains a simple cycle of length `4, 8, 16, or 32`. -/
def HasDyadic4 {V : Type*} (G : SimpleGraph V) : Prop :=
  HasCycleLen G 4 ∨ HasCycleLen G 8 ∨ HasCycleLen G 16 ∨ HasCycleLen G 32

/-! ## Section 1: Concrete Piece Isomorphism and Slot Embedding -/

/-- Exact isomorphism between the processed piece `(C, boundary G C)` in `G` and concrete piece `p`. -/
structure PieceIso {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (p : PieceGraph) where
  f : Fin p.g.n → V
  inj : Function.Injective f
  term_iff : ∀ i : Fin p.g.n, i.val < p.b ↔ f i ∈ boundary G C
  int_iff : ∀ i : Fin p.g.n, p.b ≤ i.val ↔ f i ∈ C
  surj_bd : ∀ w ∈ boundary G C, ∃ i : Fin p.g.n, i.val < p.b ∧ f i = w
  surj_C : ∀ v ∈ C, ∃ i : Fin p.g.n, p.b ≤ i.val ∧ f i = v
  edge_iff : ∀ i j : Fin p.g.n, (p.b ≤ i.val ∨ p.b ≤ j.val) →
    (G.Adj (f i) (f j) ↔ p.g.hasEdge i.val j.val = true)

/-- Sound subgraph embedding of a concrete `AdjGraph` into `G` (unused vertices map to `none`). -/
structure SlotEmbed {V : Type*} (G : SimpleGraph V) (H : AdjGraph) where
  f : Fin H.n → Option V
  inj : ∀ i j v, f i = some v → f j = some v → i = j
  edge_adj : ∀ i j : Fin H.n, H.hasEdge i.val j.val = true →
    ∃ a b : V, f i = some a ∧ f j = some b ∧ G.Adj a b

lemma PieceIso.hasEdge_imp_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {p : PieceGraph}
    (iso : PieceIso G C p) (hp : p.valid = true) {i j : Fin p.g.n}
    (he : p.g.hasEdge i.val j.val = true) : G.Adj (iso.f i) (iso.f j) := by
  obtain ⟨_, _, _, _, hterm⟩ := PieceGraph.valid_spec hp
  have hor : p.b ≤ i.val ∨ p.b ≤ j.val := by
    by_cases hi : i.val < p.b
    · right; exact (hterm i.val hi).2 j.val he
    · left; omega
  exact (iso.edge_iff i j hor).mpr he

lemma PieceIso.boundary_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {p : PieceGraph}
    (iso : PieceIso G C p) (hp : p.valid = true) : (boundary G C).Nonempty := by
  obtain ⟨_, hb3, _, hbn, _⟩ := PieceGraph.valid_spec hp
  exact ⟨iso.f ⟨0, by omega⟩, (iso.term_iff ⟨0, by omega⟩).mp (by dsimp; omega)⟩

/-- Soundness of `isPieceIso`: an explicit validated bijection transfers `PieceIso`. -/
def isPieceIso_transfer {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {f q : PieceGraph}
    (iso : PieceIso G C f)
    {bij inv : Array Nat} (hchk : isPieceIso f q bij inv = true) :
    PieceIso G C q := by
  simp only [isPieceIso, Bool.and_eq_true, beq_iff_eq, allNat_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hb_eq, hn_eq⟩, hbij_sz⟩, hinv_sz⟩, hfwd_raw⟩, hbwd_raw⟩
  have hfwd : ∀ u < f.g.n,
      bij[u]! < q.g.n ∧ inv[bij[u]!]! = u ∧ ((u < f.b) ↔ (bij[u]! < q.b)) ∧
      (∀ v, f.g.hasEdge u v = true → v < f.g.n ∧ q.g.hasEdge bij[u]! bij[v]! = true) := by
    intro u hu
    have h1 := hfwd_raw u hu
    refine ⟨h1.1.1.1, h1.1.1.2, ?_, ?_⟩
    · simpa using h1.1.2
    · intro v huv
      obtain ⟨hu_adj, k, hk, hvk⟩ := hasEdge_iff.mp huv
      have hu_eq : f.g.adj[u]! = f.g.adj[u] := getElem!_pos f.g.adj u hu_adj
      have h2 := h1.2 k (by rw [hu_eq]; exact hk)
      rwa [hu_eq, getElem!_pos f.g.adj[u] k hk, hvk] at h2
  have hbwd : ∀ u < q.g.n,
      inv[u]! < f.g.n ∧ bij[inv[u]!]! = u ∧
      (∀ v, q.g.hasEdge u v = true → v < q.g.n ∧ f.g.hasEdge inv[u]! inv[v]! = true) := by
    intro u hu
    have h1 := hbwd_raw u hu
    refine ⟨h1.1.1, h1.1.2, ?_⟩
    intro v huv
    obtain ⟨hu_adj, k, hk, hvk⟩ := hasEdge_iff.mp huv
    have hu_eq : q.g.adj[u]! = q.g.adj[u] := getElem!_pos q.g.adj u hu_adj
    have h2 := h1.2 k (by rw [hu_eq]; exact hk)
    rwa [hu_eq, getElem!_pos q.g.adj[u] k hk, hvk] at h2
  refine {
    f := fun j => iso.f ⟨inv[j.val]!, (hbwd j.val j.isLt).1⟩
    inj := by
      intro j₁ j₂ heq
      have h1 := iso.inj heq
      have hinv_eq : inv[j₁.val]! = inv[j₂.val]! := congrArg Fin.val h1
      have h2 := (hbwd j₁.val j₁.isLt).2.1
      have h3 := (hbwd j₂.val j₂.isLt).2.1
      exact Fin.ext (by rw [← h2, ← h3, hinv_eq])
    term_iff := by
      intro j
      rw [← iso.term_iff]
      have hinv_lt := (hbwd j.val j.isLt).1
      have hbij_inv := (hbwd j.val j.isLt).2.1
      have hiff := (hfwd inv[j.val]! hinv_lt).2.2.1
      rw [hbij_inv] at hiff
      simpa using hiff.symm
    int_iff := by
      intro j
      rw [← iso.int_iff]
      have hinv_lt := (hbwd j.val j.isLt).1
      have hbij_inv := (hbwd j.val j.isLt).2.1
      have hiff := (hfwd inv[j.val]! hinv_lt).2.2.1
      rw [hbij_inv] at hiff
      dsimp only
      constructor <;> intro h <;> omega
    surj_bd := by
      intro w hw
      obtain ⟨i, hi_lt, rfl⟩ := iso.surj_bd w hw
      have hbi := hfwd i.val i.isLt
      refine ⟨⟨bij[i.val]!, hbi.1⟩, hbi.2.2.1.mp hi_lt, ?_⟩
      congr 1; exact Fin.ext hbi.2.1
    surj_C := by
      intro v hv
      obtain ⟨i, hi_ge, rfl⟩ := iso.surj_C v hv
      have hbi := hfwd i.val i.isLt
      refine ⟨⟨bij[i.val]!, hbi.1⟩, ?_, ?_⟩
      · dsimp only
        by_contra hlt
        have := hbi.2.2.1.mpr (by omega)
        omega
      · congr 1; exact Fin.ext hbi.2.1
    edge_iff := by
      intro i j hor
      have hi := hbwd i.val i.isLt
      have hj := hbwd j.val j.isLt
      have hor' : f.b ≤ inv[i.val]! ∨ f.b ≤ inv[j.val]! := by
        rcases hor with h | h
        · left
          have hiff := (hfwd inv[i.val]! hi.1).2.2.1
          rw [hi.2.1] at hiff; by_contra hlt; have := hiff.mp (by omega); omega
        · right
          have hiff := (hfwd inv[j.val]! hj.1).2.2.1
          rw [hj.2.1] at hiff; by_contra hlt; have := hiff.mp (by omega); omega
      rw [iso.edge_iff ⟨inv[i.val]!, hi.1⟩ ⟨inv[j.val]!, hj.1⟩ hor']
      dsimp only
      constructor
      · intro he
        have := ((hfwd inv[i.val]! hi.1).2.2.2 inv[j.val]! he).2
        rwa [hi.2.1, hj.2.1] at this
      · intro he
        exact (hi.2.2 j.val he).2
  }

/-! ## Section 2: Soundness of `isValidForbiddenCycle` and `isValidTerminalPath` -/

/-- Soundness of `isValidForbiddenCycle`: a validated cycle in any embedded graph yields `HasDyadic4 G`. -/
lemma isValidForbiddenCycle_sound {V : Type*} {G : SimpleGraph V} {H : AdjGraph}
    (emb : SlotEmbed G H) {cyc : Array Nat}
    (hchk : isValidForbiddenCycle H cyc = true) : HasDyadic4 G := by
  simp only [isValidForbiddenCycle, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    allNat_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hlen, hnd⟩, hedges⟩
  have hge3 : 3 ≤ cyc.size := by rcases hlen with ((h | h) | h) | h <;> omega
  have hnd_spec := arrayNoDup_iff.mp hnd
  have hvert : ∀ i (hi : i < cyc.size), ∃ (hu : cyc[i] < H.n) (v : V), emb.f ⟨cyc[i], hu⟩ = some v := by
    intro i hi
    have he := hedges i hi
    rw [getElem!_pos cyc i hi] at he
    have hn_next : (i + 1) % cyc.size < cyc.size := Nat.mod_lt _ (by omega)
    have hnext_lt : cyc[(i + 1) % cyc.size] < H.n := by
      have h2 := (hedges ((i + 1) % cyc.size) hn_next).1
      rwa [getElem!_pos cyc _ hn_next] at h2
    rw [getElem!_pos cyc _ hn_next] at he
    obtain ⟨a, _, ha, _, _⟩ := emb.edge_adj ⟨cyc[i], he.1⟩ ⟨cyc[(i + 1) % cyc.size], hnext_lt⟩ he.2
    exact ⟨he.1, a, ha⟩
  let arr : Array V := Array.ofFn fun i : Fin cyc.size =>
    (hvert i.val i.isLt).choose_spec.choose
  have harr_sz : arr.size = cyc.size := by simp [arr]
  have harr_f : ∀ i (hi : i < cyc.size),
      ∃ (hu : cyc[i] < H.n), emb.f ⟨cyc[i], hu⟩ = some (arr[i]'(by omega)) := by
    intro i hi
    have hspec := (hvert i hi).choose_spec.choose_spec
    exact ⟨(hvert i hi).choose, by simpa [arr] using hspec⟩
  have hcyc_len : HasCycleLen G arr.size := by
    apply hasCycleLen_of_array G arr (by omega)
    · intro i j hi hj heq
      obtain ⟨hui, hfi⟩ := harr_f i (by omega)
      obtain ⟨huj, hfj⟩ := harr_f j (by omega)
      rw [heq] at hfi
      have hidx := emb.inj _ _ _ hfi hfj
      exact hnd_spec i j (by omega) (by omega) (congrArg Fin.val hidx)
    · intro i hi
      have hi' : i < cyc.size := by omega
      have hni : (i + 1) % cyc.size < cyc.size := Nat.mod_lt _ (by omega)
      obtain ⟨hui, hfi⟩ := harr_f i hi'
      obtain ⟨huj, hfj⟩ := harr_f ((i + 1) % cyc.size) hni
      have he := (hedges i hi').2
      rw [getElem!_pos cyc i hi', getElem!_pos cyc _ hni] at he
      obtain ⟨a, b, ha, hb, hadj⟩ := emb.edge_adj ⟨cyc[i], hui⟩ ⟨cyc[(i + 1) % cyc.size], huj⟩ he
      have ha_eq : a = arr[i] := Option.some.inj (ha.symm.trans hfi)
      have hb_eq : b = arr[(i + 1) % arr.size]'(Nat.mod_lt _ (by omega)) := by
        have h1 : Option.some b = Option.some (arr[(i + 1) % cyc.size]'(by omega)) := hb.symm.trans hfj
        have h2 := Option.some.inj h1
        simpa [harr_sz] using h2
      rwa [ha_eq, hb_eq] at hadj
  rw [harr_sz] at hcyc_len
  rcases hlen with ((h | h) | h) | h
  · left; rwa [h] at hcyc_len
  · right; left; rwa [h] at hcyc_len
  · right; right; left; rwa [h] at hcyc_len
  · right; right; right; rwa [h] at hcyc_len

/-- Soundness of `isValidTerminalPath`: a validated path yields `HasInteriorPath` in `G`. -/
lemma isValidTerminalPath_sound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {p : PieceGraph}
    (iso : PieceIso G C p) (hp : p.valid = true)
    {u v d : Nat} {clean : Bool} {path : Array Nat}
    (hchk : isValidTerminalPath p u v d clean path = true) :
    ∃ (hu : u < p.g.n) (hv : v < p.g.n),
      u < p.b ∧ v < p.b ∧ u ≠ v ∧ 2 ≤ d ∧ d ≤ 14 ∧
      HasInteriorPath G (iso.f ⟨u, hu⟩) (iso.f ⟨v, hv⟩) d
        (if clean then (C : Set V) else ((C ∪ boundary G C : Finset V) : Set V)) := by
  simp only [isValidTerminalPath, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    decide_eq_true_eq, allNat_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu_b, hv_b⟩, huv⟩, hd2⟩, hd14⟩, hsz⟩, hp0⟩, hpd⟩, hnd⟩, hsteps⟩, hclean_chk⟩
  have hbn := (PieceGraph.valid_spec hp).2.2.2.1
  have hu_n : u < p.g.n := by omega
  have hv_n : v < p.g.n := by omega
  have hnd_spec := arrayNoDup_iff.mp hnd
  have hlt_n : ∀ i (hi : i < path.size), path[i] < p.g.n := by
    intro i hi
    by_cases hlast : i < d
    · have h1 := (hsteps i hlast).1.1
      rwa [getElem!_pos path i hi] at h1
    · have hid : i = d := by omega
      have h1 := (hsteps (d - 1) (by omega)).1.2
      have hstep_eq : d - 1 + 1 = d := by omega
      rw [hstep_eq, getElem!_pos path d (by omega)] at h1
      simpa [hid] using h1
  let arr : Array V := Array.ofFn fun i : Fin path.size => iso.f ⟨path[i.val], hlt_n i.val i.isLt⟩
  have harr_sz : arr.size = d + 1 := by simp [arr, hsz]
  have hpath := hasInteriorPath_of_array G arr (by omega)
    (by
      intro i j hi hj heq
      simp only [arr, Array.getElem_ofFn] at heq
      have := congrArg Fin.val (iso.inj heq)
      exact hnd_spec i j (by omega) (by omega) this)
    (by
      intro i hi
      simp only [arr, Array.getElem_ofFn]
      have hid : i < d := by omega
      have he := (hsteps i hid).2
      rw [getElem!_pos path i (by omega), getElem!_pos path (i + 1) (by omega)] at he
      exact iso.hasEdge_imp_adj hp he)
    (if clean then (C : Set V) else ((C ∪ boundary G C : Finset V) : Set V))
    (by
      intro i hi1 hi2
      simp only [arr, Array.getElem_ofFn]
      split_ifs with hcl
      · have hge : p.b ≤ path[i]'(by omega) := by
          rcases hclean_chk with hfalse | hall
          · rw [hcl] at hfalse; contradiction
          · have h2 := hall (i - 1) (by omega)
            have hieq : i - 1 + 1 = i := by omega
            rwa [hieq, getElem!_pos path i (by omega)] at h2
        exact Finset.mem_coe.mpr ((iso.int_iff _).mp hge)
      · rw [Finset.mem_coe, Finset.mem_union]
        by_cases hge : p.b ≤ path[i]'(by omega)
        · left; exact (iso.int_iff _).mp hge
        · right; exact (iso.term_iff _).mp (by dsimp only; omega))
  have h0_eq : arr[0]'(by omega) = iso.f ⟨u, hu_n⟩ := by
    simp only [arr, Array.getElem_ofFn]
    congr 1; apply Fin.ext; dsimp only
    rw [← getElem!_pos path 0 (by omega), hp0]
  have hd_eq : arr[arr.size - 1]'(by omega) = iso.f ⟨v, hv_n⟩ := by
    have hidx : arr.size - 1 = d := by omega
    simp only [arr, Array.getElem_ofFn]
    congr 1; apply Fin.ext; dsimp only
    have hpe : path[arr.size - 1]'(by omega) = path[d]'(by omega) := by congr 1
    rw [hpe, ← getElem!_pos path d (by omega), hpd]
  refine ⟨hu_n, hv_n, hu_b, hv_b, huv, hd2, hd14, ?_⟩
  rw [h0_eq, hd_eq, harr_sz, Nat.add_sub_cancel] at hpath
  exact hpath

/-! ## Section 3: `buildLabels`, `buildFeatureMasks`, and `filterCompatible` Soundness -/

lemma pairIndex_lt (s t : Nat) : pairIndex s t < 10 := by
  unfold pairIndex; dsimp only
  split <;> omega

lemma featureKey_lt {s t d : Nat} (hd : d ≤ 14) (clean : Bool) : featureKey s t clean d < 300 := by
  unfold featureKey
  have := pairIndex_lt s t
  cases clean <;> simp <;> omega

private lemma pairIndex_inj_check :
    (List.finRange 5).all (fun s1 =>
      (List.finRange 5).all (fun t1 =>
        (List.finRange 5).all (fun s2 =>
          (List.finRange 5).all (fun t2 =>
            (s1 == t1) || (s2 == t2) ||
            !(pairIndex s1.val t1.val == pairIndex s2.val t2.val) ||
            (s1 == s2 && t1 == t2) || (s1 == t2 && t1 == s2))))) = true := by
  decide

lemma pairIndex_inj {s1 t1 s2 t2 : Nat}
    (hs1 : s1 < 5) (ht1 : t1 < 5) (hs2 : s2 < 5) (ht2 : t2 < 5)
    (hne1 : s1 ≠ t1) (hne2 : s2 ≠ t2)
    (heq : pairIndex s1 t1 = pairIndex s2 t2) :
    (s1 = s2 ∧ t1 = t2) ∨ (s1 = t2 ∧ t1 = s2) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp pairIndex_inj_check ⟨s1, hs1⟩ (List.mem_finRange _))
    ⟨t1, ht1⟩ (List.mem_finRange _)) ⟨s2, hs2⟩ (List.mem_finRange _)) ⟨t2, ht2⟩ (List.mem_finRange _)
  have h1 : (⟨s1, hs1⟩ == (⟨t1, ht1⟩ : Fin 5)) = false := by
    rw [beq_eq_false_iff_ne]; intro he; exact hne1 (congrArg Fin.val he)
  have h2 : (⟨s2, hs2⟩ == (⟨t2, ht2⟩ : Fin 5)) = false := by
    rw [beq_eq_false_iff_ne]; intro he; exact hne2 (congrArg Fin.val he)
  simp only [h1, h2, heq, beq_self_eq_true, Bool.false_or, Bool.not_true,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Fin.ext_iff] at h
  exact h

lemma featureKey_inj {s1 t1 s2 t2 d1 d2 : Nat} {c1 c2 : Bool}
    (hs1 : s1 < 5) (ht1 : t1 < 5) (hs2 : s2 < 5) (ht2 : t2 < 5)
    (hne1 : s1 ≠ t1) (hne2 : s2 ≠ t2) (hd1 : d1 < 15) (hd2 : d2 < 15)
    (heq : featureKey s1 t1 c1 d1 = featureKey s2 t2 c2 d2) :
    ((s1 = s2 ∧ t1 = t2) ∨ (s1 = t2 ∧ t1 = s2)) ∧ c1 = c2 ∧ d1 = d2 := by
  unfold featureKey at heq
  have hd_eq : d1 = d2 := by omega
  have hpair_c : pairIndex s1 t1 * 2 + (if c1 then 1 else 0) =
      pairIndex s2 t2 * 2 + (if c2 then 1 else 0) := by omega
  have hc_eq : c1 = c2 := by cases c1 <;> cases c2 <;> simp at hpair_c ⊢ <;> omega
  have hp_eq : pairIndex s1 t1 = pairIndex s2 t2 := by subst hc_eq; omega
  exact ⟨pairIndex_inj hs1 ht1 hs2 ht2 hne1 hne2 hp_eq, hc_eq, hd_eq⟩

lemma validatedFeatures_sound {p : PieceGraph} {u v d : Nat} {clean : Bool}
    (hx : (u, v, clean, d) ∈ validatedFeatures p) :
    ∃ path : Array Nat, isValidTerminalPath p u v d clean path = true := by
  unfold validatedFeatures at hx
  rw [Array.mem_filterMap] at hx
  rcases hx with ⟨⟨u', v', clean', d', path⟩, _, hsome⟩
  dsimp only at hsome
  split_ifs at hsome with hvalid
  · cases hsome; exact ⟨path, hvalid⟩

/-- Structural specification of `buildLabels`. -/
lemma buildLabels_spec (pieces : Array PieceGraph) :
    let (labels, firsts) := buildLabels pieces
    (∀ idx < labels.size,
      labels[idx]!.1 < pieces.size ∧
      ∃ k < (permsFor pieces[labels[idx]!.1]!.b).size, labels[idx]!.2 = (permsFor pieces[labels[idx]!.1]!.b)[k]!) ∧
    (∀ i < pieces.size, ∀ k < (permsFor pieces[i]!.b).size,
      ∃ idx < labels.size, labels[idx]! = (i, (permsFor pieces[i]!.b)[k]!)) ∧
    (∀ idx < labels.size, isNormalizedFirst labels[idx]!.2 = true →
      ∃ fi < firsts.size, firsts[fi]!.1 = idx ∧
        ∀ j < labels.size, labels[idx]!.1 ≤ labels[j]!.1 → firsts[fi]!.2 ≤ j) := by
  have hPiece : ∀ (i : Nat) (hi : i < pieces.size) (ps : Array (Array Nat))
      (hps : ps = permsFor pieces[i].b) (start d k : Nat)
      (ls : Array (Nat × Array Nat)) (fs : Array (Nat × Nat)),
      ps.size - k ≤ d → k ≤ ps.size → ls.size = start + k →
      (∀ idx < ls.size, (idx < start → ls[idx]!.1 < i) ∧ (start ≤ idx → ls[idx]!.1 = i)) →
      (∀ idx < ls.size, ls[idx]!.1 < pieces.size ∧
        ∃ m < (permsFor pieces[ls[idx]!.1]!.b).size, ls[idx]!.2 = (permsFor pieces[ls[idx]!.1]!.b)[m]!) →
      (∀ m < k, ls[start + m]! = (i, ps[m]!)) →
      (∀ idx < ls.size, isNormalizedFirst ls[idx]!.2 = true →
        ∃ fi < fs.size, fs[fi]!.1 = idx ∧
          ∀ j < ls.size, ls[idx]!.1 ≤ ls[j]!.1 → fs[fi]!.2 ≤ j) →
      (∀ fi < fs.size, fs[fi]!.1 < ls.size ∧ fs[fi]!.2 ≤ ls.size ∧
        (fs[fi]!.1 < start → ls[fs[fi]!.1]!.1 < i) ∧
        (start ≤ fs[fi]!.1 → fs[fi]!.2 = start)) →
      let (ls', fs') := buildLabelsPiece i ps start k ls fs
      ls'.size = start + ps.size ∧
      (∀ idx < ls.size, ls'[idx]! = ls[idx]!) ∧
      (∀ idx < ls'.size, idx < start → ls'[idx]!.1 < i) ∧
      (∀ idx < ls'.size, start ≤ idx → ls'[idx]!.1 = i) ∧
      (∀ idx < ls'.size, ls'[idx]!.1 < pieces.size ∧
        ∃ m < (permsFor pieces[ls'[idx]!.1]!.b).size, ls'[idx]!.2 = (permsFor pieces[ls'[idx]!.1]!.b)[m]!) ∧
      (∀ m < ps.size, ls'[start + m]! = (i, ps[m]!)) ∧
      (∀ idx < ls'.size, isNormalizedFirst ls'[idx]!.2 = true →
        ∃ fi < fs'.size, fs'[fi]!.1 = idx ∧
          ∀ j < ls'.size, ls'[idx]!.1 ≤ ls'[j]!.1 → fs'[fi]!.2 ≤ j) ∧
      (∀ fi < fs'.size, fs'[fi]!.1 < ls'.size ∧ fs'[fi]!.2 ≤ ls'.size) := by
    intro i hi ps hps start d
    have hpi_eq : pieces[i]! = pieces[i] := getElem!_pos pieces i hi
    induction d with
    | zero =>
      intro k ls fs hdk hkle hsz hord hv hm hnf hf
      have hkeq : k = ps.size := by omega
      subst hkeq
      rw [buildLabelsPiece, dite_eq_right (by omega : ¬ ps.size < ps.size)]
      exact ⟨hsz, fun _ _ => rfl, fun idx h1 h2 => (hord idx h1).1 h2,
        fun idx h1 h2 => (hord idx h1).2 h2, hv, hm, hnf,
        fun fi hfi => ⟨(hf fi hfi).1, (hf fi hfi).2.1⟩⟩
    | succ d ih =>
      intro k ls fs hdk hkle hsz hord hv hm hnf hf
      rw [buildLabelsPiece]
      by_cases hk : k < ps.size
      · rw [dite_eq_left hk]
        set mp := ps[k]
        set ls1 := ls.push (i, mp)
        set fs1 := if isNormalizedFirst mp then fs.push (ls.size, start) else fs
        have hls1_sz : ls1.size = start + (k + 1) := by simp [ls1, hsz]; omega
        have hls1_lt : ∀ idx < ls.size, ls1[idx]! = ls[idx]! := fun idx hidx => by
          simp only [ls1]
          rw [getElem!_pos _ idx (by simp; omega), Array.getElem_push_lt hidx, getElem!_pos ls idx hidx]
        have hls1_last : ls1[ls.size]! = (i, mp) := by
          simp only [ls1]
          rw [getElem!_pos _ ls.size (by simp), Array.getElem_push_eq]
        have hres := ih (k + 1) ls1 fs1 (by omega) (by omega) hls1_sz
          (by
            intro idx hidx
            by_cases hlt : idx < ls.size
            · rw [hls1_lt idx hlt]; exact hord idx hlt
            · have heq : idx = ls.size := by simp [ls1] at hidx; omega
              subst heq; rw [hls1_last]; exact ⟨fun h => by omega, fun _ => rfl⟩)
          (by
            intro idx hidx
            by_cases hlt : idx < ls.size
            · rw [hls1_lt idx hlt]; exact hv idx hlt
            · have heq : idx = ls.size := by simp [ls1] at hidx; omega
              subst heq; rw [hls1_last]
              refine ⟨hi, k, by simpa [hps, hpi_eq] using hk, ?_⟩
              simp only [mp, hpi_eq, ← hps, getElem!_pos ps k hk]
          )
          (by
            intro m hm_lt
            by_cases hmk : m < k
            · rw [hls1_lt (start + m) (by omega)]; exact hm m hmk
            · have heq : m = k := by omega
              rw [heq]
              have hidx : start + k = ls.size := by omega
              rw [hidx, hls1_last, getElem!_pos ps k hk])
          (by
            intro idx hidx hnorm
            by_cases hlt : idx < ls.size
            · rw [hls1_lt idx hlt] at hnorm ⊢
              obtain ⟨fi, hfi, hfi1, hfi2⟩ := hnf idx hlt hnorm
              have hfs1_lt : fi < fs1.size ∧ fs1[fi]! = fs[fi]! := by
                dsimp [fs1]; split_ifs
                · exact ⟨by simp; omega, by
                    rw [getElem!_pos _ fi (by simp; omega), Array.getElem_push_lt hfi, getElem!_pos fs fi hfi]⟩
                · exact ⟨hfi, rfl⟩
              refine ⟨fi, hfs1_lt.1, hfs1_lt.2 ▸ hfi1, fun j hj hle => ?_⟩
              rw [hfs1_lt.2]
              by_cases hjlt : j < ls.size
              · rw [hls1_lt j hjlt] at hle; exact hfi2 j hjlt hle
              · have hjeq : j = ls.size := by simp [ls1] at hj; omega
                subst hjeq; exact (hf fi hfi).2.1
            · have heq : idx = ls.size := by simp [ls1] at hidx; omega
              subst heq
              rw [hls1_last] at hnorm ⊢
              have hfs1_eq : fs1 = fs.push (ls.size, start) := by dsimp [fs1]; rw [ite_eq_left hnorm]
              refine ⟨fs.size, by rw [hfs1_eq]; simp, ?_, ?_⟩
              · rw [hfs1_eq, getElem!_pos _ fs.size (by simp), Array.getElem_push_eq]
              · intro j hj hle
                rw [hfs1_eq, getElem!_pos _ fs.size (by simp), Array.getElem_push_eq]
                by_contra hlt_s
                have hjlt : j < ls.size := by omega
                rw [hls1_lt j hjlt] at hle
                have := (hord j hjlt).1 (by omega)
                omega)
          (by
            intro fi hfi
            dsimp [fs1] at hfi ⊢
            split_ifs at hfi ⊢ with hnorm
            · by_cases hlt : fi < fs.size
              · rw [getElem!_pos _ fi (by simp; omega), Array.getElem_push_lt hlt, ← getElem!_pos fs fi hlt]
                have h1 := hf fi hlt
                refine ⟨by simp [ls1]; omega, by simp [ls1]; omega, ?_, h1.2.2.2⟩
                intro hs; rw [hls1_lt _ h1.1]; exact h1.2.2.1 hs
              · have hfeq : fi = fs.size := by simp at hfi; omega
                subst hfeq
                rw [getElem!_pos _ fs.size (by simp), Array.getElem_push_eq]
                exact ⟨by simp [ls1], by simp [ls1]; omega, fun h => by omega, fun _ => rfl⟩
            · have h1 := hf fi hfi
              refine ⟨by simp [ls1]; omega, by simp [ls1]; omega, ?_, h1.2.2.2⟩
              intro hs; rw [hls1_lt _ h1.1]; exact h1.2.2.1 hs)
        rcases hres with ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩
        exact ⟨r1, fun idx hidx => by rw [r2 idx (by simp [ls1]; omega), hls1_lt idx hidx],
          r3, r4, r5, r6, r7, r8⟩
      · rw [dite_eq_right hk]
        have hkeq : k = ps.size := by omega
        subst hkeq
        exact ⟨hsz, fun _ _ => rfl, fun idx h1 h2 => (hord idx h1).1 h2,
          fun idx h1 h2 => (hord idx h1).2 h2, hv, hm, hnf,
          fun fi hfi => ⟨(hf fi hfi).1, (hf fi hfi).2.1⟩⟩
  suffices ∀ d (i : Nat) (ls : Array (Nat × Array Nat)) (fs : Array (Nat × Nat)),
      pieces.size - i ≤ d → i ≤ pieces.size →
      (∀ idx < ls.size, ls[idx]!.1 < i) →
      (∀ idx < ls.size, ls[idx]!.1 < pieces.size ∧
        ∃ m < (permsFor pieces[ls[idx]!.1]!.b).size, ls[idx]!.2 = (permsFor pieces[ls[idx]!.1]!.b)[m]!) →
      (∀ i' < i, ∀ k < (permsFor pieces[i']!.b).size,
        ∃ idx < ls.size, ls[idx]! = (i', (permsFor pieces[i']!.b)[k]!)) →
      (∀ idx < ls.size, isNormalizedFirst ls[idx]!.2 = true →
        ∃ fi < fs.size, fs[fi]!.1 = idx ∧
          ∀ j < ls.size, ls[idx]!.1 ≤ ls[j]!.1 → fs[fi]!.2 ≤ j) →
      (∀ fi < fs.size, fs[fi]!.1 < ls.size ∧ fs[fi]!.2 ≤ ls.size) →
      let (labels, firsts) := buildLabelsLoop pieces i ls fs
      (∀ idx < labels.size,
        labels[idx]!.1 < pieces.size ∧
        ∃ k < (permsFor pieces[labels[idx]!.1]!.b).size, labels[idx]!.2 = (permsFor pieces[labels[idx]!.1]!.b)[k]!) ∧
      (∀ i' < pieces.size, ∀ k < (permsFor pieces[i']!.b).size,
        ∃ idx < labels.size, labels[idx]! = (i', (permsFor pieces[i']!.b)[k]!)) ∧
      (∀ idx < labels.size, isNormalizedFirst labels[idx]!.2 = true →
        ∃ fi < firsts.size, firsts[fi]!.1 = idx ∧
          ∀ j < labels.size, labels[idx]!.1 ≤ labels[j]!.1 → firsts[fi]!.2 ≤ j) by
    exact this pieces.size 0 #[] #[] le_rfl (Nat.zero_le _)
      (fun _ h => by simp at h) (fun _ h => by simp at h)
      (fun _ h => by omega) (fun _ h => by simp at h) (fun _ h => by simp at h)
  intro d
  induction d with
  | zero =>
    intro i ls fs hdi hile _ hv hcomp hnf _
    have hieq : i = pieces.size := by omega
    subst hieq
    rw [buildLabelsLoop, dite_eq_right (by omega : ¬ pieces.size < pieces.size)]
    exact ⟨hv, hcomp, hnf⟩
  | succ d ih =>
    intro i ls fs hdi hile hlt hv hcomp hnf hf
    rw [buildLabelsLoop]
    by_cases hi : i < pieces.size
    · rw [dite_eq_left hi]
      set resP := buildLabelsPiece i (permsFor pieces[i].b) ls.size 0 ls fs
      have hP := hPiece i hi (permsFor pieces[i].b) rfl ls.size (permsFor pieces[i].b).size 0 ls fs le_rfl (Nat.zero_le _) (by omega)
        (fun idx hidx => ⟨fun _ => hlt idx hidx, fun h => by omega⟩)
        hv (fun _ h => by omega) hnf
        (fun fi hfi => ⟨(hf fi hfi).1, (hf fi hfi).2, fun _ => hlt _ (hf fi hfi).1,
          fun h => by have := (hf fi hfi).1; omega⟩)
      rcases hP with ⟨p_sz, p_old, p_lt, p_eq, p_v, p_m, p_nf, p_f⟩
      change resP.1.size = ls.size + (permsFor pieces[i].b).size at p_sz
      change ∀ idx < resP.1.size, ls.size ≤ idx → resP.1[idx]!.1 = i at p_eq
      change ∀ idx < resP.1.size, idx < ls.size → resP.1[idx]!.1 < i at p_lt
      change ∀ idx < ls.size, resP.1[idx]! = ls[idx]! at p_old
      change ∀ m < (permsFor pieces[i].b).size, resP.1[ls.size + m]! = (i, (permsFor pieces[i].b)[m]!) at p_m
      exact ih (i + 1) resP.1 resP.2 (by omega) (by omega)
        (by
          intro idx hidx
          by_cases hs : idx < ls.size
          · exact Nat.lt_succ_of_lt (p_lt idx hidx hs)
          · have := p_eq idx hidx (by omega); omega)
        p_v
        (by
          intro i' hi' k hk
          by_cases hlt' : i' < i
          · obtain ⟨idx, hidx, hval⟩ := hcomp i' hlt' k hk
            exact ⟨idx, by omega, by rw [p_old idx hidx, hval]⟩
          · have heq' : i' = i := by omega
            subst heq'
            have hpi_eq : pieces[i']! = pieces[i'] := getElem!_pos pieces i' hi
            rw [hpi_eq] at hk ⊢
            exact ⟨ls.size + k, by omega, p_m k hk⟩)
        p_nf p_f
    · rw [dite_eq_right hi]
      have hieq : i = pieces.size := by omega
      subst hieq
      exact ⟨hv, hcomp, hnf⟩

/-- Soundness of `buildFeatureMasks`. -/
lemma buildFeatureMasks_sound (labels : Array (Nat × Array Nat))
    (vProfs : Array (Array (Nat × Nat × Bool × Nat))) :
    let masks := buildFeatureMasks labels vProfs
    masks.size = 300 ∧
    (∀ k < 300, masks[k]!.size = (labels.size + 63) / 64) ∧
    (∀ k < 300, ∀ idx, bitsetGet masks[k]! idx = true →
      idx < labels.size ∧
      ∃ (u v d : Nat) (clean : Bool),
        (u, v, clean, d) ∈ vProfs[labels[idx]!.1]! ∧
        featureKey labels[idx]!.2[u]! labels[idx]!.2[v]! clean d = k) := by
  set nWords := (labels.size + 63) / 64
  let Good (ms : Array (Array UInt64)) : Prop :=
    ms.size = 300 ∧
    (∀ k < 300, ms[k]!.size = nWords) ∧
    (∀ k < 300, ∀ idx, bitsetGet ms[k]! idx = true →
      idx < labels.size ∧
      ∃ (u v d : Nat) (clean : Bool),
        (u, v, clean, d) ∈ vProfs[labels[idx]!.1]! ∧
        featureKey labels[idx]!.2[u]! labels[idx]!.2[v]! clean d = k)
  have hGood_modify : ∀ (ms : Array (Array UInt64)) (idx : Nat) (hidx : idx < labels.size)
      (u v d : Nat) (clean : Bool),
      Good ms →
      (u, v, clean, d) ∈ vProfs[labels[idx]!.1]! →
      Good (ms.modify (featureKey labels[idx]!.2[u]! labels[idx]!.2[v]! clean d) (fun bs => bitsetSet bs idx)) := by
    intro ms idx hidx u v d clean ⟨hsz, hwsz, hbits⟩ hmem
    set key := featureKey labels[idx]!.2[u]! labels[idx]!.2[v]! clean d
    have hmsz : (ms.modify key (fun bs => bitsetSet bs idx)).size = 300 := by simp [hsz]
    refine ⟨hmsz, ?_, ?_⟩
    · intro k hk
      rw [getElem!_pos _ k (by omega), Array.getElem_modify]
      split_ifs with hkeq
      · rw [bitsetSet_size, ← getElem!_pos ms k (by omega)]; exact hwsz k hk
      · rw [← getElem!_pos ms k (by omega)]; exact hwsz k hk
    · intro k hk j hget
      rw [getElem!_pos _ k (by omega), Array.getElem_modify] at hget
      split_ifs at hget with hkeq
      · rcases bitsetGet_set ms[k] idx j hget with hold | rfl
        · rw [← getElem!_pos ms k (by omega)] at hold
          exact hbits k hk j hold
        · exact ⟨hidx, u, v, d, clean, hmem, hkeq⟩
      · rw [← getElem!_pos ms k (by omega)] at hget
        exact hbits k hk j hget
  have hFeats : ∀ (idx : Nat) (hidx : idx < labels.size) (mp : Array Nat)
      (feats : Array (Nat × Nat × Bool × Nat)),
      mp = labels[idx]!.2 → feats = vProfs[labels[idx]!.1]! →
      ∀ (d k : Nat) (ms : Array (Array UInt64)),
      feats.size - k ≤ d → Good ms → Good (buildMasksFeats idx mp feats k ms) := by
    intro idx hidx mp feats hmp hfeats d
    induction d with
    | zero =>
      intro k ms hdk hgood
      rw [buildMasksFeats, dite_eq_right (by omega : ¬ k < feats.size)]
      exact hgood
    | succ d ih =>
      intro k ms hdk hgood
      rw [buildMasksFeats]
      by_cases hk : k < feats.size
      · rw [dite_eq_left hk]
        apply ih (k + 1) _ (by omega)
        have hmem : feats[k] ∈ vProfs[labels[idx]!.1]! := hfeats ▸ Array.getElem_mem hk
        have hmod := hGood_modify ms idx hidx feats[k].1 feats[k].2.1 feats[k].2.2.2 feats[k].2.2.1 hgood hmem
        simpa [hmp] using hmod
      · rw [dite_eq_right hk]; exact hgood
  have hLoop : ∀ (d idx : Nat) (ms : Array (Array UInt64)),
      labels.size - idx ≤ d → Good ms → Good (buildMasksLoop labels vProfs idx ms) := by
    intro d
    induction d with
    | zero =>
      intro idx ms hd hgood
      rw [buildMasksLoop, dite_eq_right (by omega : ¬ idx < labels.size)]
      exact hgood
    | succ d ih =>
      intro idx ms hd hgood
      rw [buildMasksLoop]
      by_cases hidx : idx < labels.size
      · rw [dite_eq_left hidx]
        apply ih (idx + 1) _ (by omega)
        have hl : labels[idx]! = labels[idx] := getElem!_pos labels idx hidx
        exact hFeats idx hidx labels[idx].2 vProfs[labels[idx].1]! (by rw [hl]) (by rw [hl])
          vProfs[labels[idx].1]!.size 0 ms (by omega) hgood
      · rw [dite_eq_right hidx]; exact hgood
  apply hLoop labels.size 0 _ (by omega)
  refine ⟨by simp, fun k hk => ?_, ?_⟩
  · rw [getElem!_pos _ k (by simp; omega), Array.getElem_replicate, Array.size_replicate]
  · intro k hk idx hget
    rw [getElem!_pos _ k (by simp; omega), Array.getElem_replicate, bitsetGet_replicate_zero] at hget
    contradiction

/-- Soundness of `filterCompatible`: if `¬ HasDyadic4 G` and children `C₁, C₂` are disjoint and
non-adjacent, then filtering against `C₁`'s placement `idx₁` NEVER removes `C₂`'s placement `idx₂`! -/
lemma filterCompatible_sound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno : ¬ HasDyadic4 G)
    (pieces : Array PieceGraph) (hvalid : ∀ i < pieces.size, pieces[i]!.valid = true)
    (slot : Fin 5 → Option V)
    {C₁ C₂ : Finset V} (hdisj : Disjoint C₁ C₂) (hnoadj : ∀ a ∈ C₁, ∀ b ∈ C₂, ¬ G.Adj a b)
    (idx₁ idx₂ : Nat)
    (hidx₁ : idx₁ < (buildLabels pieces).1.size)
    (hidx₂ : idx₂ < (buildLabels pieces).1.size)
    (iso₁ : PieceIso G C₁ pieces[(buildLabels pieces).1[idx₁]!.1]!)
    (iso₂ : PieceIso G C₂ pieces[(buildLabels pieces).1[idx₂]!.1]!)
    (hmp₁ : ∀ u < pieces[(buildLabels pieces).1[idx₁]!.1]!.b,
      ∃ (hs : (buildLabels pieces).1[idx₁]!.2[u]! < 5) (hun : u < pieces[(buildLabels pieces).1[idx₁]!.1]!.g.n),
        slot ⟨(buildLabels pieces).1[idx₁]!.2[u]!, hs⟩ = some (iso₁.f ⟨u, hun⟩))
    (hmp₂ : ∀ u < pieces[(buildLabels pieces).1[idx₂]!.1]!.b,
      ∃ (hs : (buildLabels pieces).1[idx₂]!.2[u]! < 5) (hun : u < pieces[(buildLabels pieces).1[idx₂]!.1]!.g.n),
        slot ⟨(buildLabels pieces).1[idx₂]!.2[u]!, hs⟩ = some (iso₂.f ⟨u, hun⟩))
    (cand : Array UInt64) (limit : Nat)
    (hcand_sz : cand.size = ((buildLabels pieces).1.size + 63) / 64)
    (hget₂ : bitsetGet cand idx₂ = true) (hlim₂ : idx₂ / 64 < limit) :
    let labels := (buildLabels pieces).1
    let vProfs := pieces.map validatedFeatures
    let masks := buildFeatureMasks labels vProfs
    let res := filterCompatible labels vProfs masks idx₁ cand limit
    res.1.size = cand.size ∧ bitsetGet res.1 idx₂ = true ∧ idx₂ / 64 < res.2 := by
  let labels := (buildLabels pieces).1
  let vProfs := pieces.map validatedFeatures
  let masks := buildFeatureMasks labels vProfs
  obtain ⟨hlab_v, _, _⟩ := buildLabels_spec pieces
  change ∀ idx < labels.size, labels[idx]!.1 < pieces.size ∧
    ∃ k < (permsFor pieces[labels[idx]!.1]!.b).size,
      labels[idx]!.2 = (permsFor pieces[labels[idx]!.1]!.b)[k]! at hlab_v
  obtain ⟨hmsz, hmwsz, hmbits⟩ := buildFeatureMasks_sound labels vProfs
  have hbd1_disj_C2 : Disjoint ((C₁ ∪ boundary G C₁ : Finset V) : Set V) (C₂ : Set V) := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    intro v hv1 hv2
    rw [Finset.mem_union] at hv1
    rcases hv1 with h1 | hbd
    · exact Finset.disjoint_left.mp hdisj h1 hv2
    · obtain ⟨_, a, ha1, hav⟩ := mem_boundary.mp hbd
      exact hnoadj a ha1 v hv2 hav
  have hbd2_disj_C1 : Disjoint (C₁ : Set V) ((C₂ ∪ boundary G C₂ : Finset V) : Set V) := by
    rw [Finset.disjoint_coe, Finset.disjoint_right]
    intro v hv2 hv1
    rw [Finset.mem_union] at hv2
    rcases hv2 with h2 | hbd
    · exact Finset.disjoint_left.mp hdisj hv1 h2
    · obtain ⟨_, b, hb2, hbv⟩ := mem_boundary.mp hbd
      exact hnoadj v hv1 b hb2 hbv.symm
  have hi₁_lt : labels[idx₁]!.1 < pieces.size := (hlab_v idx₁ hidx₁).1
  have hi₂_lt : labels[idx₂]!.1 < pieces.size := (hlab_v idx₂ hidx₂).1
  have hvP₁ : vProfs[labels[idx₁]!.1]! = validatedFeatures pieces[labels[idx₁]!.1]! := by
    have hlt : labels[idx₁]!.1 < vProfs.size := by simp [vProfs, hi₁_lt]
    rw [getElem!_pos vProfs _ hlt, getElem!_pos pieces _ hi₁_lt]
    simp [vProfs]
  have hvP₂ : vProfs[labels[idx₂]!.1]! = validatedFeatures pieces[labels[idx₂]!.1]! := by
    have hlt : labels[idx₂]!.1 < vProfs.size := by simp [vProfs, hi₂_lt]
    rw [getElem!_pos vProfs _ hlt, getElem!_pos pieces _ hi₂_lt]
    simp [vProfs]
  have hfeat_d2 : ∀ (u v d : Nat) (clean : Bool),
      (u, v, clean, d) ∈ vProfs[labels[idx₁]!.1]! → 2 ≤ d ∧ d ≤ 14 := by
    intro u v d clean hm
    rw [hvP₁] at hm
    obtain ⟨path, hvp⟩ := validatedFeatures_sound hm
    obtain ⟨_, _, _, _, _, hd2, hd14, _⟩ := isValidTerminalPath_sound iso₁ (hvalid _ hi₁_lt) hvp
    exact ⟨hd2, hd14⟩
  have hno_clash : ∀ (u v d : Nat) (clean : Bool) (L : Nat),
      (u, v, clean, d) ∈ vProfs[labels[idx₁]!.1]! →
      (L = 4 ∨ L = 8 ∨ L = 16) → d + 2 ≤ L →
      bitsetGet masks[featureKey labels[idx₁]!.2[u]! labels[idx₁]!.2[v]! (!clean) (L - d)]! idx₂ = false := by
    intro u v d clean L hmem₁ hL hdL
    by_contra htrue
    have hbit : bitsetGet masks[featureKey labels[idx₁]!.2[u]! labels[idx₁]!.2[v]! (!clean) (L - d)]! idx₂ = true := by
      cases h : bitsetGet masks[featureKey labels[idx₁]!.2[u]! labels[idx₁]!.2[v]! (!clean) (L - d)]! idx₂ <;> simp_all
    have hp₁_v := hvalid _ hi₁_lt
    have hp₂_v := hvalid _ hi₂_lt
    rw [hvP₁] at hmem₁
    obtain ⟨path₁, hvp₁⟩ := validatedFeatures_sound hmem₁
    obtain ⟨hu₁n, hv₁n, hu₁b, hv₁b, huv₁, hd₁_2, hd₁_14, hpath₁⟩ :=
      isValidTerminalPath_sound iso₁ hp₁_v hvp₁
    have hLd_le : L - d ≤ 14 := by rcases hL with hL | hL | hL <;> omega
    have hkey_lt : featureKey labels[idx₁]!.2[u]! labels[idx₁]!.2[v]! (!clean) (L - d) < 300 :=
      featureKey_lt hLd_le (!clean)
    obtain ⟨_, u2, v2, d2, clean2, hmem₂, hkey_eq⟩ := hmbits _ hkey_lt idx₂ hbit
    rw [hvP₂] at hmem₂
    obtain ⟨path₂, hvp₂⟩ := validatedFeatures_sound hmem₂
    obtain ⟨hu₂n, hv₂n, hu₂b, hv₂b, huv₂, hd₂_2, hd₂_14, hpath₂⟩ :=
      isValidTerminalPath_sound iso₂ hp₂_v hvp₂
    obtain ⟨hs1, _, hsl_u1⟩ := hmp₁ u hu₁b
    obtain ⟨ht1, _, hsl_v1⟩ := hmp₁ v hv₁b
    obtain ⟨hs2, _, hsl_u2⟩ := hmp₂ u2 hu₂b
    obtain ⟨ht2, _, hsl_v2⟩ := hmp₂ v2 hv₂b
    have hne1 : labels[idx₁]!.2[u]! ≠ labels[idx₁]!.2[v]! := by
      intro heq
      have hsm : some (iso₁.f ⟨u, hu₁n⟩) = some (iso₁.f ⟨v, hv₁n⟩) := by
        rw [← hsl_u1, ← hsl_v1]; congr 1; exact Fin.ext heq
      exact huv₁ (congrArg Fin.val (iso₁.inj (Option.some.inj hsm)))
    have hne2 : labels[idx₂]!.2[u2]! ≠ labels[idx₂]!.2[v2]! := by
      intro heq
      have hsm : some (iso₂.f ⟨u2, hu₂n⟩) = some (iso₂.f ⟨v2, hv₂n⟩) := by
        rw [← hsl_u2, ← hsl_v2]; congr 1; exact Fin.ext heq
      exact huv₂ (congrArg Fin.val (iso₂.inj (Option.some.inj hsm)))
    obtain ⟨hpair_eq, hclean_eq, hd2_eq⟩ := featureKey_inj hs2 ht2 hs1 ht1 hne2 hne1
      (by omega) (by omega) hkey_eq
    have hpath₂' : HasInteriorPath G (iso₁.f ⟨u, hu₁n⟩) (iso₁.f ⟨v, hv₁n⟩) d2
        (if clean2 then (C₂ : Set V) else ((C₂ ∪ boundary G C₂ : Finset V) : Set V)) := by
      rcases hpair_eq with ⟨hsu, htv⟩ | ⟨hsu, htv⟩
      · have hfu : iso₂.f ⟨u2, hu₂n⟩ = iso₁.f ⟨u, hu₁n⟩ := by
          apply Option.some.inj; rw [← hsl_u2, ← hsl_u1]; congr 1; exact Fin.ext hsu
        have hfv : iso₂.f ⟨v2, hv₂n⟩ = iso₁.f ⟨v, hv₁n⟩ := by
          apply Option.some.inj; rw [← hsl_v2, ← hsl_v1]; congr 1; exact Fin.ext htv
        rwa [hfu, hfv] at hpath₂
      · have hfu : iso₂.f ⟨u2, hu₂n⟩ = iso₁.f ⟨v, hv₁n⟩ := by
          apply Option.some.inj; rw [← hsl_u2, ← hsl_v1]; congr 1; exact Fin.ext hsu
        have hfv : iso₂.f ⟨v2, hv₂n⟩ = iso₁.f ⟨u, hu₁n⟩ := by
          apply Option.some.inj; rw [← hsl_v2, ← hsl_u1]; congr 1; exact Fin.ext htv
        have hrev : HasInteriorPath G (iso₂.f ⟨v2, hv₂n⟩) (iso₂.f ⟨u2, hu₂n⟩) d2
            (if clean2 then (C₂ : Set V) else ((C₂ ∪ boundary G C₂ : Finset V) : Set V)) := by
          rcases hpath₂ with ⟨p, hp, hlen, hI⟩
          refine ⟨p.reverse, ?_, Walk.length_reverse p ▸ hlen, fun w hw => ?_⟩
          · rw [Walk.isPath_def, Walk.support_reverse]; exact List.nodup_reverse.mpr ((Walk.isPath_def p).mp hp)
          · rw [Walk.support_reverse, List.mem_reverse] at hw
            rcases hI w hw with rfl | rfl | hwi
            · right; left; rfl
            · left; rfl
            · right; right; exact hwi
        rwa [hfu, hfv] at hrev
    have hdisj_int : Disjoint
        (if clean then (C₁ : Set V) else ((C₁ ∪ boundary G C₁ : Finset V) : Set V))
        (if clean2 then (C₂ : Set V) else ((C₂ ∪ boundary G C₂ : Finset V) : Set V)) := by
      rw [hclean_eq]
      cases clean <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      · exact hbd1_disj_C2
      · exact hbd2_disj_C1
    have hcyc := hasCycleLen_of_two_paths hpath₁ hpath₂' (by omega) (by omega) (by omega) hdisj_int
    have hsum : d + d2 = L := by omega
    rw [hsum] at hcyc
    apply hno
    rcases hL with rfl | rfl | rfl
    · exact Or.inl hcyc
    · exact Or.inr (Or.inl hcyc)
    · exact Or.inr (Or.inr (Or.inl hcyc))
  -- Apply `applyMaskOne`
  have happly : ∀ (u v d : Nat) (clean : Bool) (L : Nat) (cur : Array UInt64) (lim : Nat),
      (u, v, clean, d) ∈ vProfs[labels[idx₁]!.1]! → (L = 4 ∨ L = 8 ∨ L = 16) → d + 2 ≤ L →
      cur.size = cand.size → bitsetGet cur idx₂ = true → idx₂ / 64 < lim →
      let res := applyMaskOne masks (featureKey labels[idx₁]!.2[u]! labels[idx₁]!.2[v]! (!clean) (L - d)) cur lim
      res.1.size = cand.size ∧ bitsetGet res.1 idx₂ = true ∧ idx₂ / 64 < res.2 := by
    intro u v d clean L cur lim hmem hL hdL hcsz hcg hclim
    have ⟨hd2, _⟩ := hfeat_d2 u v d clean hmem
    unfold applyMaskOne
    have hlim0 : (lim == 0) = false := by rw [beq_eq_false_iff_ne]; omega
    rw [ite_eq_right (by simp [hlim0])]
    set key := featureKey labels[idx₁]!.2[u]! labels[idx₁]!.2[v]! (!clean) (L - d)
    have hkey_lt : key < 300 := featureKey_lt (by rcases hL with rfl | rfl | rfl <;> omega) (!clean)
    have hmsz_eq : cur.size = masks[key]!.size := by rw [hcsz, hcand_sz, hmwsz key hkey_lt]
    obtain ⟨hrsz, _, hzero⟩ := bitsetAndNotLim_spec cur masks[key]! lim
    have hget' : bitsetGet (bitsetAndNotLim cur masks[key]! lim).1 idx₂ = true := by
      rw [bitsetGet_andNotLim hclim hmsz_eq, hcg, hno_clash u v d clean L hmem hL hdL]; rfl
    have hw_lt_cur : idx₂ / 64 < cur.size := by
      unfold bitsetGet at hcg; dsimp only at hcg
      by_contra hge; rw [dite_eq_right hge] at hcg; simp at hcg
    have hnz : (bitsetAndNotLim cur masks[key]! lim).2 = true := by
      cases hnz_eq : (bitsetAndNotLim cur masks[key]! lim).2
      · have hw0 := hzero hnz_eq (idx₂ / 64) (by omega)
        unfold bitsetGet at hget'; dsimp only at hget'
        rw [dite_eq_left (by omega)] at hget'
        rw [getElem!_pos _ _ (by omega)] at hw0
        rw [uint64_eq_zero_bit_false hw0 _ (Nat.mod_lt _ (by omega))] at hget'
        simp at hget'
      · rfl
    dsimp only
    rw [ite_eq_left hnz]
    refine ⟨by dsimp only; omega, hget', ?_⟩
    dsimp only
    obtain ⟨_, htop⟩ := bitsetTopWord_spec (bitsetAndNotLim cur masks[key]! lim).1 lim
    by_contra hle
    have hw0 := htop (idx₂ / 64) (by omega) (by omega)
    unfold bitsetGet at hget'; dsimp only at hget'
    rw [dite_eq_left (by omega)] at hget'
    rw [getElem!_pos _ _ (by omega)] at hw0
    rw [uint64_eq_zero_bit_false hw0 _ (Nat.mod_lt _ (by omega))] at hget'
    simp at hget'
  -- Induction over `filterCompatLoop`
  set feats1 := vProfs[labels[idx₁]!.1]!
  have hLoop : ∀ (d k : Nat) (cur : Array UInt64) (lim : Nat),
      feats1.size - k ≤ d →
      cur.size = cand.size → bitsetGet cur idx₂ = true → idx₂ / 64 < lim →
      let res := filterCompatLoop masks labels[idx₁]!.2 feats1 k cur lim
      res.1.size = cand.size ∧ bitsetGet res.1 idx₂ = true ∧ idx₂ / 64 < res.2 := by
    intro d
    induction d with
    | zero =>
      intro k cur lim hdk hcsz hcg hclim
      have hlim0 : (lim == 0) = false := by rw [beq_eq_false_iff_ne]; omega
      rw [filterCompatLoop, ite_eq_right (by simp [hlim0]), dite_eq_right (by omega)]
      exact ⟨hcsz, hcg, hclim⟩
    | succ d ih =>
      intro k cur lim hdk hcsz hcg hclim
      have hlim0 : (lim == 0) = false := by rw [beq_eq_false_iff_ne]; omega
      rw [filterCompatLoop, ite_eq_right (by simp [hlim0])]
      by_cases hk : k < feats1.size
      · rw [dite_eq_left hk]
        have hmem : feats1[k] ∈ vProfs[labels[idx₁]!.1]! := Array.getElem_mem hk
        set feat := feats1[k]
        dsimp only
        have step1 : (if feat.2.2.2 + 2 ≤ 4 then
            applyMaskOne masks (featureKey labels[idx₁]!.2[feat.1]! labels[idx₁]!.2[feat.2.1]! (!feat.2.2.1) (4 - feat.2.2.2)) cur lim
            else (cur, lim)) |> fun r => r.1.size = cand.size ∧ bitsetGet r.1 idx₂ = true ∧ idx₂ / 64 < r.2 := by
          split_ifs with h4
          · exact happly feat.1 feat.2.1 feat.2.2.2 feat.2.2.1 4 cur lim hmem (Or.inl rfl) h4 hcsz hcg hclim
          · exact ⟨hcsz, hcg, hclim⟩
        set r1 := if feat.2.2.2 + 2 ≤ 4 then
            applyMaskOne masks (featureKey labels[idx₁]!.2[feat.1]! labels[idx₁]!.2[feat.2.1]! (!feat.2.2.1) (4 - feat.2.2.2)) cur lim
            else (cur, lim)
        have step2 : (if feat.2.2.2 + 2 ≤ 8 then
            applyMaskOne masks (featureKey labels[idx₁]!.2[feat.1]! labels[idx₁]!.2[feat.2.1]! (!feat.2.2.1) (8 - feat.2.2.2)) r1.1 r1.2
            else r1) |> fun r => r.1.size = cand.size ∧ bitsetGet r.1 idx₂ = true ∧ idx₂ / 64 < r.2 := by
          split_ifs with h8
          · exact happly feat.1 feat.2.1 feat.2.2.2 feat.2.2.1 8 r1.1 r1.2 hmem (Or.inr (Or.inl rfl)) h8 step1.1 step1.2.1 step1.2.2
          · exact step1
        set r2 := if feat.2.2.2 + 2 ≤ 8 then
            applyMaskOne masks (featureKey labels[idx₁]!.2[feat.1]! labels[idx₁]!.2[feat.2.1]! (!feat.2.2.1) (8 - feat.2.2.2)) r1.1 r1.2
            else r1
        have step3 : (if feat.2.2.2 + 2 ≤ 16 then
            applyMaskOne masks (featureKey labels[idx₁]!.2[feat.1]! labels[idx₁]!.2[feat.2.1]! (!feat.2.2.1) (16 - feat.2.2.2)) r2.1 r2.2
            else r2) |> fun r => r.1.size = cand.size ∧ bitsetGet r.1 idx₂ = true ∧ idx₂ / 64 < r.2 := by
          split_ifs with h16
          · exact happly feat.1 feat.2.1 feat.2.2.2 feat.2.2.1 16 r2.1 r2.2 hmem (Or.inr (Or.inr rfl)) h16 step2.1 step2.2.1 step2.2.2
          · exact step2
        exact ih (k + 1) _ _ (by omega) step3.1 step3.2.1 step3.2.2
      · rw [dite_eq_right hk]; exact ⟨hcsz, hcg, hclim⟩
  dsimp only
  unfold filterCompatible
  dsimp only
  have hlim0 : (limit == 0) = false := by rw [beq_eq_false_iff_ne]; omega
  rw [ite_eq_right (by simp [hlim0])]
  exact hLoop feats1.size 0 cand limit (by omega) rfl hget₂ hlim₂

end EgLean.Tw4
