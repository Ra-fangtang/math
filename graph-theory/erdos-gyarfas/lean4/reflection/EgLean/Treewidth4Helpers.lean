import EgLeanTw4.Cert
import EgLean.CycleGluing
import Mathlib.Tactic

namespace EgLean.Tw4

open SimpleGraph

/-! # Pure-Kernel Combinator, BitSet, and Graph-Walk Lemmas for `Treewidth4`

These lemmas use only the standard axioms.
-/

/-! ## Section 1: `allNat`, `anyNat`, `arrayNoDup`, `AdjGraph.hasEdge`, `valid` -/

lemma allNat_eq_true {n : Nat} {P : Nat → Bool} :
    allNat n P = true ↔ ∀ i < n, P i = true := by
  induction n with
  | zero => simp [allNat]
  | succ k ih =>
    simp only [allNat, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases heq : i = k
      · subst heq; exact h2
      · exact h1 i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega), h k (by omega)⟩

lemma anyNat_eq_true {n : Nat} {P : Nat → Bool} :
    anyNat n P = true ↔ ∃ i < n, P i = true := by
  induction n with
  | zero => simp [anyNat]
  | succ k ih =>
    simp only [anyNat, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, hp⟩ | hk)
      · exact ⟨i, by omega, hp⟩
      · exact ⟨k, by omega, hk⟩
    · rintro ⟨i, hi, hp⟩
      by_cases heq : i = k
      · right; subst heq; exact hp
      · left; exact ⟨i, by omega, hp⟩

lemma arrayNoDup_iff {a : Array Nat} :
    arrayNoDup a = true ↔
      ∀ i j (hi : i < a.size) (hj : j < a.size), a[i] = a[j] → i = j := by
  simp only [arrayNoDup, allNat_eq_true, bne_iff_ne, ne_eq]
  constructor
  · intro h i j hi hj heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := h j hj i hlt
      simp only [getElem!_pos a j hj, getElem!_pos a i hi] at this
      exact this heq.symm
    · have := h i hi j hgt
      simp only [getElem!_pos a i hi, getElem!_pos a j hj] at this
      exact this heq
  · intro h i hi j hj heq
    simp only [getElem!_pos a i hi, getElem!_pos a j (Nat.lt_trans hj hi)] at heq
    have := h i j hi (Nat.lt_trans hj hi) heq
    omega

lemma array_contains_iff_exists {a : Array Nat} {x : Nat} :
    a.contains x = true ↔ ∃ k, ∃ (hk : k < a.size), a[k] = x := by
  rw [Array.contains_iff_mem, Array.mem_iff_getElem]

lemma hasEdge_iff {g : AdjGraph} {u v : Nat} :
    g.hasEdge u v = true ↔ ∃ (hu : u < g.adj.size), ∃ (k : Nat) (hk : k < g.adj[u].size), g.adj[u][k] = v := by
  unfold AdjGraph.hasEdge
  split_ifs with hu
  · rw [array_contains_iff_exists]
    exact ⟨fun ⟨k, hk, he⟩ => ⟨hu, k, hk, he⟩, fun ⟨_, k, hk, he⟩ => ⟨k, hk, he⟩⟩
  · simp [hu]

lemma AdjGraph.valid_spec {g : AdjGraph} (hv : g.valid = true) :
    g.adj.size = g.n ∧
    (∀ u < g.n, arrayNoDup g.adj[u]! = true) ∧
    (∀ u v, g.hasEdge u v = true → u < g.n ∧ v < g.n ∧ u ≠ v ∧ g.hasEdge v u = true) := by
  simp only [AdjGraph.valid, Bool.and_eq_true, beq_iff_eq, allNat_eq_true,
    decide_eq_true_eq, bne_iff_ne] at hv
  rcases hv with ⟨hsz, hrows⟩
  refine ⟨hsz, fun u hu => (hrows u hu).1, ?_⟩
  intro u v huv
  obtain ⟨hu_adj, k, hk, hvk⟩ := hasEdge_iff.mp huv
  have hu : u < g.n := by omega
  have hrow := (hrows u hu).2
  have hu_eq : g.adj[u]! = g.adj[u] := getElem!_pos g.adj u hu_adj
  have h2 := hrow k (by rw [hu_eq]; exact hk)
  rw [hu_eq, getElem!_pos g.adj[u] k hk, hvk] at h2
  exact ⟨hu, h2.1.1, Ne.symm h2.1.2, h2.2⟩

lemma PieceGraph.valid_spec {p : PieceGraph} (hv : p.valid = true) :
    p.g.valid = true ∧ 3 ≤ p.b ∧ p.b ≤ 4 ∧ p.b < p.g.n ∧
    (∀ u < p.b, 0 < p.g.adj[u]!.size ∧
      ∀ v, p.g.hasEdge u v = true → p.b ≤ v) := by
  simp only [PieceGraph.valid, Bool.and_eq_true, decide_eq_true_eq, allNat_eq_true] at hv
  rcases hv with ⟨⟨⟨⟨hgv, hb3⟩, hb4⟩, hbn⟩, hterm⟩
  refine ⟨hgv, hb3, hb4, hbn, ?_⟩
  intro u hu
  have htu := hterm u hu
  refine ⟨htu.1, ?_⟩
  intro v huv
  obtain ⟨hu_adj, k, hk, hvk⟩ := hasEdge_iff.mp huv
  have hu_eq : p.g.adj[u]! = p.g.adj[u] := getElem!_pos p.g.adj u hu_adj
  have hge := htu.2 k (by rw [hu_eq]; exact hk)
  rwa [hu_eq, getElem!_pos p.g.adj[u] k hk, hvk] at hge

/-! ## Section 2: `UInt64` & BitSet Lemmas -/

private lemma bv_shr (w : UInt64) (b : Nat) (hb : b < 64) :
    (w >>> b.toUInt64).toBitVec = w.toBitVec >>> b := by
  rw [UInt64.toBitVec_shiftRight]
  have h1 : (b.toUInt64.toBitVec % (64 : BitVec 64)).toNat = b := by
    simp [BitVec.toNat_umod, UInt64.toNat_toBitVec, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : b < 18446744073709551616), Nat.mod_eq_of_lt hb]
  exact congrArg (w.toBitVec >>> ·) h1

private lemma bv_shl (w : UInt64) (b : Nat) (hb : b < 64) :
    (w <<< b.toUInt64).toBitVec = w.toBitVec <<< b := by
  rw [UInt64.toBitVec_shiftLeft]
  have h1 : (b.toUInt64.toBitVec % (64 : BitVec 64)).toNat = b := by
    simp [BitVec.toNat_umod, UInt64.toNat_toBitVec, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : b < 18446744073709551616), Nat.mod_eq_of_lt hb]
  exact congrArg (w.toBitVec <<< ·) h1

private lemma uint64_shift_and_one (w : UInt64) (b : Nat) (hb : b < 64) :
    (((w >>> b.toUInt64) &&& 1) != 0) = w.toBitVec.getLsbD b := by
  have hsh := bv_shr w b hb
  cases h : w.toBitVec.getLsbD b
  · rw [bne_eq_false_iff_eq]
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_one, UInt64.toBitVec_zero,
      BitVec.getLsbD_and, BitVec.getLsbD_one, BitVec.getLsbD_zero, hsh]
    by_cases hi : i = 0
    · subst hi; simp [h]
    · simp [hi]
  · rw [bne_iff_ne]
    intro h0
    have := congrArg (fun x : UInt64 => x.toBitVec.getLsbD 0) h0
    simp [UInt64.toBitVec_and, hsh, h] at this

private lemma uint64_bit_or (w : UInt64) (b b' : Nat) (hb : b < 64) (hb' : b' < 64) :
    ((((w ||| ((1 : UInt64) <<< b.toUInt64)) >>> b'.toUInt64) &&& 1) != 0) =
    ((((w >>> b'.toUInt64) &&& 1) != 0) || (b' == b)) := by
  rw [uint64_shift_and_one _ b' hb', uint64_shift_and_one _ b' hb',
      UInt64.toBitVec_or, BitVec.getLsbD_or, bv_shl 1 b hb,
      BitVec.getLsbD_shiftLeft, UInt64.toBitVec_one, BitVec.getLsbD_one]
  by_cases h : b' = b
  · subst h; simp [hb']
  · by_cases hbl : b' < b
    · simp [h, hbl]
    · have hne0 : b' - b ≠ 0 := by omega
      simp [h, hbl, hne0]

private lemma uint64_bit_and_not (w m : UInt64) (b : Nat) (hb : b < 64) :
    ((((w &&& ~~~m) >>> b.toUInt64) &&& 1) != 0) =
    ((((w >>> b.toUInt64) &&& 1) != 0) && !(((m >>> b.toUInt64) &&& 1) != 0)) := by
  rw [uint64_shift_and_one _ b hb, uint64_shift_and_one _ b hb, uint64_shift_and_one _ b hb]
  simp [UInt64.toBitVec_and, UInt64.toBitVec_not, hb]

private lemma uint64_bit_zero (b : Nat) (hb : b < 64) :
    ((((0 : UInt64) >>> b.toUInt64) &&& 1) != 0) = false := by
  rw [uint64_shift_and_one 0 b hb]
  simp

private lemma uint64_bit_one_shift (b b' : Nat) (hb : b < 64) (hb' : b' < 64) :
    (((((1 : UInt64) <<< b.toUInt64) >>> b'.toUInt64) &&& 1) != 0) = (b' == b) := by
  have := uint64_bit_or 0 b b' hb hb'
  simpa [uint64_bit_zero b' hb'] using this

lemma uint64_eq_zero_bit_false {w : UInt64} (hw : w = 0) (b : Nat) (hb : b < 64) :
    (((w >>> b.toUInt64) &&& 1) != 0) = false := by
  subst hw; exact uint64_bit_zero b hb

lemma bitsetGet_replicate_zero (n idx : Nat) :
    bitsetGet (Array.replicate n (0 : UInt64)) idx = false := by
  unfold bitsetGet; dsimp only
  split_ifs with h
  · simp
  · rfl

lemma bitsetSet_size (bs : Array UInt64) (idx : Nat) :
    (bitsetSet bs idx).size = bs.size := by
  unfold bitsetSet; dsimp only; split_ifs <;> simp

lemma bitsetClear_size (bs : Array UInt64) (idx : Nat) :
    (bitsetClear bs idx).size = bs.size := by
  unfold bitsetClear; dsimp only; split_ifs <;> simp

lemma bitsetGet_set (bs : Array UInt64) (idx j : Nat) :
    bitsetGet (bitsetSet bs idx) j = true → bitsetGet bs j = true ∨ j = idx := by
  unfold bitsetGet bitsetSet; dsimp only
  by_cases hidx : idx / 64 < bs.size
  · rw [dite_eq_left hidx]
    by_cases hw : j / 64 < bs.size
    · have hw' : j / 64 < (bs.set (idx / 64) (bs[idx / 64] ||| (1 : UInt64) <<< (idx % 64).toUInt64)).size := by
        simpa using hw
      rw [dite_eq_left hw', dite_eq_left hw]
      by_cases hweq : j / 64 = idx / 64
      · intro hget
        have hget1 : (((bs[idx / 64] ||| (1 : UInt64) <<< (idx % 64).toUInt64) >>>
            (j % 64).toUInt64) &&& 1 != 0) = true := by
          have hs : (bs.set (idx / 64) (bs[idx / 64] ||| (1 : UInt64) <<< (idx % 64).toUInt64))[j / 64] =
              bs[idx / 64] ||| (1 : UInt64) <<< (idx % 64).toUInt64 := by
            simp [hweq]
          rwa [hs] at hget
        rw [uint64_bit_or _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
            Bool.or_eq_true, beq_iff_eq] at hget1
        rcases hget1 with h1 | h2
        · left; simpa [hweq] using h1
        · right; omega
      · intro hget
        left
        rwa [Array.getElem_set_ne (by omega) (by omega) (Ne.symm hweq)] at hget
    · have hw' : ¬ j / 64 < (bs.set (idx / 64) (bs[idx / 64] ||| (1 : UInt64) <<< (idx % 64).toUInt64)).size := by
        simpa using hw
      rw [dite_eq_right hw']; simp
  · rw [dite_eq_right hidx]; intro h; left; exact h

lemma bitsetGet_clear (bs : Array UInt64) (idx j : Nat) :
    bitsetGet (bitsetClear bs idx) j = if j == idx then false else bitsetGet bs j := by
  unfold bitsetGet bitsetClear; dsimp only
  by_cases hidx : idx / 64 < bs.size
  · rw [dite_eq_left hidx]
    by_cases hw : j / 64 < bs.size
    · have hw' : j / 64 < (bs.set (idx / 64) (bs[idx / 64] &&& ~~~((1 : UInt64) <<< (idx % 64).toUInt64))).size := by
        simpa using hw
      rw [dite_eq_left hw', dite_eq_left hw]
      by_cases hj : j = idx
      · subst hj
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [Array.getElem_set_self (by omega),
            uint64_bit_and_not _ _ _ (Nat.mod_lt _ (by omega)),
            uint64_bit_one_shift _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
        simp
      · simp only [beq_false_of_ne hj, Bool.false_eq_true, ↓reduceIte]
        by_cases hweq : j / 64 = idx / 64
        · have hmod : j % 64 ≠ idx % 64 := by omega
          have hs : (bs.set (idx / 64) (bs[idx / 64] &&& ~~~((1 : UInt64) <<< (idx % 64).toUInt64)))[j / 64] =
              bs[idx / 64] &&& ~~~((1 : UInt64) <<< (idx % 64).toUInt64) := by
            simp [hweq]
          rw [hs, uint64_bit_and_not _ _ _ (Nat.mod_lt _ (by omega)),
              uint64_bit_one_shift _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
              beq_false_of_ne hmod]
          simp [hweq]
        · rw [Array.getElem_set_ne (by omega) (by omega) (Ne.symm hweq)]
    · have hw' : ¬ j / 64 < (bs.set (idx / 64) (bs[idx / 64] &&& ~~~((1 : UInt64) <<< (idx % 64).toUInt64))).size := by
        simpa using hw
      rw [dite_eq_right hw', dite_eq_right hw]; split_ifs <;> rfl
  · rw [dite_eq_right hidx]
    by_cases hj : j = idx
    · subst hj; simp [dite_eq_right hidx]
    · simp [beq_false_of_ne hj]

lemma bitsetAndNotLim_spec (bs mask : Array UInt64) (limit : Nat) :
    let res := bitsetAndNotLim bs mask limit
    res.1.size = bs.size ∧
    (∀ w < limit, w < bs.size → w < mask.size →
      res.1[w]! = (bs[w]! &&& ~~~mask[w]!)) ∧
    (res.2 = false → ∀ w < min limit (min bs.size mask.size), res.1[w]! = 0) := by
  unfold bitsetAndNotLim
  set n := min limit (min bs.size mask.size)
  have hinv : ∀ (i : Nat) (out : Array UInt64) (nz : Bool),
      out.size = bs.size →
      (∀ w < i, w < n → out[w]! = (bs[w]! &&& ~~~mask[w]!)) →
      (∀ w, i ≤ w → w < bs.size → out[w]! = bs[w]!) →
      (nz = false → ∀ w < i, w < n → out[w]! = 0) →
      let r := bitsetAndNotLim.loop mask n i out nz
      r.1.size = bs.size ∧
      (∀ w < n, r.1[w]! = (bs[w]! &&& ~~~mask[w]!)) ∧
      (r.2 = false → ∀ w < n, r.1[w]! = 0) := by
    intro i
    -- Strong induction on `n - i`
    suffices ∀ d (i : Nat) (out : Array UInt64) (nz : Bool),
        n - i ≤ d →
        out.size = bs.size →
        (∀ w < i, w < n → out[w]! = (bs[w]! &&& ~~~mask[w]!)) →
        (∀ w, i ≤ w → w < bs.size → out[w]! = bs[w]!) →
        (nz = false → ∀ w < i, w < n → out[w]! = 0) →
        let r := bitsetAndNotLim.loop mask n i out nz
        r.1.size = bs.size ∧
        (∀ w < n, r.1[w]! = (bs[w]! &&& ~~~mask[w]!)) ∧
        (r.2 = false → ∀ w < n, r.1[w]! = 0) from
      fun out nz hsz h1 h2 h3 => this (n - i) i out nz le_rfl hsz h1 h2 h3
    intro d
    induction d with
    | zero =>
      intro i out nz hdi hsz h1 _ h3
      have hge : ¬ i < n := by omega
      rw [bitsetAndNotLim.loop, dite_eq_right hge]
      exact ⟨hsz, fun w hw => h1 w (by omega) hw, fun hnz w hw => h3 hnz w (by omega) hw⟩
    | succ d ih =>
      intro i out nz hdi hsz h1 h2 h3
      rw [bitsetAndNotLim.loop]
      split_ifs with hi
      · have hi_bs : i < bs.size := by omega
        have hi_out : i < out.size := by omega
        have hout_i : out[i]! = bs[i]! := h2 i le_rfl hi_bs
        by_cases hbw : out[i]! != 0
        · simp only [hbw, ↓reduceIte]
          set mw := mask[i]!
          set nw := if mw != 0 then out[i]! &&& ~~~mw else out[i]!
          set out' := if mw != 0 then out.set! i nw else out
          have hnw_eq : nw = (bs[i]! &&& ~~~mask[i]!) := by
            dsimp [nw, mw]; rw [hout_i]
            split_ifs with hmw
            · rfl
            · have hmw0 : mask[i]! = 0 := by simpa using hmw
              rw [hmw0]; simp
          have hout'_sz : out'.size = bs.size := by
            dsimp [out']; split_ifs <;> simp [hsz]
          have hout'_get : ∀ w < bs.size, out'[w]! = if w = i then nw else out[w]! := by
            intro w hw
            dsimp [out']
            by_cases hmw : (mw != 0) = true
            · rw [ite_eq_left hmw]
              by_cases hwi : w = i
              · rw [ite_eq_left hwi]; subst hwi
                have hsz_s : w < (out.setIfInBounds w nw).size := by rw [Array.size_setIfInBounds]; exact hi_out
                rw [getElem!_pos (out.setIfInBounds w nw) w hsz_s, Array.getElem_setIfInBounds_self hsz_s]
              · rw [ite_eq_right hwi]
                have hsz_s : w < (out.setIfInBounds i nw).size := by rw [Array.size_setIfInBounds]; omega
                rw [getElem!_pos (out.setIfInBounds i nw) w hsz_s,
                    Array.getElem_setIfInBounds_ne (by omega) (Ne.symm hwi),
                    getElem!_pos out w (by omega)]
            · rw [ite_eq_right hmw]
              by_cases hwi : w = i
              · rw [ite_eq_left hwi]; subst hwi; dsimp [nw]; rw [ite_eq_right hmw]
              · rw [ite_eq_right hwi]
          refine ih (i + 1) out' (nz || (nw != 0)) (by omega) hout'_sz ?_ ?_ ?_
          · intro w hwi hwn
            rw [hout'_get w (by omega)]
            by_cases heq : w = i
            · simp [heq, hnw_eq]
            · simp [heq, h1 w (by omega) hwn]
          · intro w hwi hwbs
            rw [hout'_get w hwbs]
            have hne : w ≠ i := by omega
            simp [hne, h2 w (by omega) hwbs]
          · intro hnz w hwi hwn
            have hnz1 : nz = false := by cases nz <;> simp at hnz ⊢
            have hnz2 : nw = 0 := by
              cases nz
              · simpa using hnz
              · simp at hnz
            rw [hout'_get w (by omega)]
            by_cases heq : w = i
            · simp [heq, hnz2]
            · simp [heq, h3 hnz1 w (by omega) hwn]
        · simp only [hbw, Bool.false_eq_true, ↓reduceIte]
          have hbw0 : out[i]! = 0 := by simpa using hbw
          have hbs0 : bs[i]! = 0 := hout_i ▸ hbw0
          refine ih (i + 1) out nz (by omega) hsz ?_ ?_ ?_
          · intro w hwi hwn
            by_cases heq : w = i
            · subst heq; rw [hbw0, hbs0]; simp
            · exact h1 w (by omega) hwn
          · intro w hwi hwbs; exact h2 w (by omega) hwbs
          · intro hnz w hwi hwn
            by_cases heq : w = i
            · subst heq; exact hbw0
            · exact h3 hnz w (by omega) hwn
      · exact ⟨hsz, fun w hw => h1 w (by omega) hw, fun hnz w hw => h3 hnz w (by omega) hw⟩
  obtain ⟨hsz, heq, hzero⟩ := hinv 0 bs false rfl (fun _ h => by omega) (fun _ _ _ => rfl) (fun _ _ h => by omega)
  exact ⟨hsz, fun w hw1 hw2 hw3 => heq w (by omega), hzero⟩

lemma bitsetGet_andNotLim {bs mask : Array UInt64} {limit j : Nat}
    (hlim : j / 64 < limit) (hm : bs.size = mask.size) :
    bitsetGet (bitsetAndNotLim bs mask limit).1 j = (bitsetGet bs j && !bitsetGet mask j) := by
  obtain ⟨hsz, hwords, _⟩ := bitsetAndNotLim_spec bs mask limit
  set r := (bitsetAndNotLim bs mask limit).1
  unfold bitsetGet; dsimp only
  by_cases hw : j / 64 < bs.size
  · have hw1 : j / 64 < r.size := by omega
    have hw2 : j / 64 < mask.size := by omega
    rw [dite_eq_left hw1, dite_eq_left hw, dite_eq_left hw2]
    have hweq := hwords (j / 64) hlim hw hw2
    rw [getElem!_pos r (j / 64) hw1, getElem!_pos bs (j / 64) hw, getElem!_pos mask (j / 64) hw2] at hweq
    rw [hweq, uint64_bit_and_not _ _ _ (Nat.mod_lt _ (by omega))]
  · have hw1 : ¬ j / 64 < r.size := by omega
    rw [dite_eq_right hw1, dite_eq_right hw]; simp

lemma bitsetTopWord_spec (bs : Array UInt64) (limit : Nat) :
    bitsetTopWord bs limit ≤ min limit bs.size ∧
    ∀ w, bitsetTopWord bs limit ≤ w → w < min limit bs.size → bs[w]! = 0 := by
  unfold bitsetTopWord
  set m := min limit bs.size
  suffices ∀ k ≤ m, bitsetTopWord.go bs k ≤ k ∧ ∀ w, bitsetTopWord.go bs k ≤ w → w < k → bs[w]! = 0 from
    this m le_rfl
  intro k hk
  induction k with
  | zero => simp [bitsetTopWord.go]
  | succ k ih =>
    rw [bitsetTopWord.go]
    split_ifs with hne
    · exact ⟨le_rfl, fun w h1 h2 => by omega⟩
    · have hk0 : bs[k]! = 0 := by simpa using hne
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨by omega, fun w hw1 hw2 => ?_⟩
      by_cases heq : w = k
      · subst heq; exact hk0
      · exact h2 w hw1 (by omega)

lemma bitsetGet_range {total start j : Nat} (h1 : start ≤ j) (h2 : j < total) :
    bitsetGet (bitsetRange total start) j = true := by
  unfold bitsetGet bitsetRange
  set nWords := (total + 63) / 64
  have hw : j / 64 < nWords := by omega
  rw [dite_eq_left (by simp [hw]), Array.getElem_ofFn]
  set base := j / 64 * 64
  set target := j % 64
  have htarget : target < 64 := Nat.mod_lt _ (by omega)
  have hinv : ∀ d (b : Nat) (acc : UInt64), 64 - b ≤ d →
      ((b ≤ target) ∨ (((acc >>> target.toUInt64) &&& 1) != 0) = true) →
      (((bitsetRange.buildWord total start base b acc >>> target.toUInt64) &&& 1) != 0) = true := by
    intro d
    induction d with
    | zero =>
      intro b acc hdb hor
      have hb64 : ¬ b < 64 := by omega
      rw [bitsetRange.buildWord, ite_eq_right hb64]
      rcases hor with hle | hok
      · omega
      · exact hok
    | succ d ih =>
      intro b acc hdb hor
      rw [bitsetRange.buildWord]
      split_ifs with hb
      · apply ih (b + 1) _ (by omega)
        by_cases heq : b = target
        · right
          subst heq
          have hidx : base + target = j := by dsimp [base, target]; omega
          rw [hidx, ite_eq_left (by simp [h1, h2])]
          rw [uint64_bit_or _ _ _ htarget htarget]
          simp
        · rcases hor with hle | hok
          · left; omega
          · right
            split_ifs
            · rw [uint64_bit_or _ _ _ hb htarget, hok]; simp
            · exact hok
      · rcases hor with hle | hok
        · omega
        · exact hok
  exact hinv 64 0 0 le_rfl (Or.inl (Nat.zero_le _))

/-! ## Section 3: Placement Table Completeness (Pure Kernel `decide`) -/

lemma perms3_size : perms3.size = 36 := by decide
lemma perms4_size : perms4.size = 96 := by decide

private lemma perms3_valid_check :
    allNat perms3.size (fun k =>
      let mp := perms3[k]!
      (mp.size == 3) && arrayNoDup mp &&
      allNat 3 (fun i => mp[i]! < 5) &&
      anyNat 3 (fun i => mp[i]! == 0)) = true := by decide

private lemma perms4_valid_check :
    allNat perms4.size (fun k =>
      let mp := perms4[k]!
      (mp.size == 4) && arrayNoDup mp &&
      allNat 4 (fun i => mp[i]! < 5) &&
      anyNat 4 (fun i => mp[i]! == 0)) = true := by decide

private lemma perms3_complete_check :
    (List.finRange 5).all (fun a =>
      (List.finRange 5).all (fun b =>
        (List.finRange 5).all (fun c =>
          (a == b) || (a == c) || (b == c) ||
          !(a == 0 || b == 0 || c == 0) ||
          anyNat perms3.size (fun k => perms3[k]! == #[a.val, b.val, c.val])))) = true := by
  decide

private lemma perms4_complete_check :
    (List.finRange 5).all (fun a =>
      (List.finRange 5).all (fun b =>
        (List.finRange 5).all (fun c =>
          (List.finRange 5).all (fun d =>
            (a == b) || (a == c) || (a == d) || (b == c) || (b == d) || (c == d) ||
            !(a == 0 || b == 0 || c == 0 || d == 0) ||
            anyNat perms4.size (fun k => perms4[k]! == #[a.val, b.val, c.val, d.val]))))) = true := by
  decide

lemma perms3_complete {a b c : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h0 : a = 0 ∨ b = 0 ∨ c = 0) :
    ∃ k < perms3.size, perms3[k]! = #[a.val, b.val, c.val] := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp perms3_complete_check
    a (List.mem_finRange a)) b (List.mem_finRange b)) c (List.mem_finRange c)
  have h0b : (a == 0 || b == 0 || c == 0) = true := by
    rcases h0 with rfl | rfl | rfl <;> simp
  simp only [beq_false_of_ne hab, beq_false_of_ne hac, beq_false_of_ne hbc,
    h0b, Bool.false_or, Bool.not_true] at h1
  obtain ⟨k, hk, heq⟩ := anyNat_eq_true.mp h1
  exact ⟨k, hk, by simpa using heq⟩

lemma perms4_complete {a b c d : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h0 : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0) :
    ∃ k < perms4.size, perms4[k]! = #[a.val, b.val, c.val, d.val] := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp perms4_complete_check a (List.mem_finRange a))
    b (List.mem_finRange b)) c (List.mem_finRange c)) d (List.mem_finRange d)
  have h0b : (a == 0 || b == 0 || c == 0 || d == 0) = true := by
    rcases h0 with rfl | rfl | rfl | rfl <;> simp
  simp only [beq_false_of_ne hab, beq_false_of_ne hac, beq_false_of_ne had,
    beq_false_of_ne hbc, beq_false_of_ne hbd, beq_false_of_ne hcd,
    h0b, Bool.false_or, Bool.not_true] at h1
  obtain ⟨k, hk, heq⟩ := anyNat_eq_true.mp h1
  exact ⟨k, hk, by simpa using heq⟩

lemma permsFor_valid {b k : Nat} (hb : b = 3 ∨ b = 4) (hk : k < (permsFor b).size) :
    let mp := (permsFor b)[k]!
    mp.size = b ∧ arrayNoDup mp = true ∧ (∀ i < b, mp[i]! < 5) ∧ (∃ i < b, mp[i]! = 0) := by
  rcases hb with rfl | rfl
  · simp only [permsFor] at hk ⊢
    have h1 := allNat_eq_true.mp perms3_valid_check k hk
    simp only [Bool.and_eq_true, beq_iff_eq, allNat_eq_true, anyNat_eq_true, decide_eq_true_eq] at h1
    exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
  · simp only [permsFor] at hk ⊢
    have h1 := allNat_eq_true.mp perms4_valid_check k hk
    simp only [Bool.and_eq_true, beq_iff_eq, allNat_eq_true, anyNat_eq_true, decide_eq_true_eq] at h1
    exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

/-! ## Section 4: Building Simple Walks and Cycles from Arrays of Vertices -/

/-- Build a simple path in `G` from a nodup array of vertices with consecutive edges. -/
lemma hasInteriorPath_of_array {V : Type*} (G : SimpleGraph V)
    (arr : Array V) (hsz : 1 ≤ arr.size)
    (hnd : ∀ i j (hi : i < arr.size) (hj : j < arr.size), arr[i] = arr[j] → i = j)
    (hadj : ∀ i (hi : i + 1 < arr.size), G.Adj arr[i] arr[i + 1])
    (I : Set V) (hI : ∀ i (_hi1 : 0 < i) (_hi2 : i + 1 < arr.size), arr[i] ∈ I) :
    HasInteriorPath G arr[0] arr[arr.size - 1] (arr.size - 1) I := by
  -- Build walk by induction on `k` from `arr[k]` to `arr[arr.size - 1]`
  suffices ∀ d (k : Nat) (hk : k < arr.size), arr.size - 1 - k = d →
      ∃ p : G.Walk arr[k] arr[arr.size - 1],
        p.length = d ∧
        (∀ w ∈ p.support, ∃ j, ∃ (hj : j < arr.size), k ≤ j ∧ arr[j] = w) ∧
        p.IsPath by
    obtain ⟨p, hlen, hsupp, hpath⟩ := this (arr.size - 1) 0 (by omega) (by omega)
    refine ⟨p, hpath, hlen, fun w hw => ?_⟩
    obtain ⟨j, hj, _, rfl⟩ := hsupp w hw
    by_cases hj0 : j = 0
    · left; subst hj0; rfl
    · by_cases hjl : j = arr.size - 1
      · right; left; subst hjl; rfl
      · right; right; exact hI j (by omega) (by omega)
  intro d
  induction d with
  | zero =>
    intro k hk hd
    have hkeq : k = arr.size - 1 := by omega
    subst hkeq
    refine ⟨Walk.nil, rfl, ?_, Walk.IsPath.nil⟩
    intro w hw; simp at hw; exact ⟨arr.size - 1, hk, le_rfl, hw.symm⟩
  | succ d ih =>
    intro k hk hd
    have hk1 : k + 1 < arr.size := by omega
    obtain ⟨q, hqlen, hqsupp, hqpath⟩ := ih (k + 1) hk1 (by omega)
    refine ⟨Walk.cons (hadj k hk1) q, by simp [hqlen], ?_, ?_⟩
    · intro w hw
      simp only [Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hmem
      · exact ⟨k, hk, le_rfl, rfl⟩
      · obtain ⟨j, hj, hkj, rfl⟩ := hqsupp w hmem
        exact ⟨j, hj, by omega, rfl⟩
    · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
      refine ⟨?_, (Walk.isPath_def q).mp hqpath⟩
      intro hmem
      obtain ⟨j, hj, hkj, heq⟩ := hqsupp arr[k] hmem
      have := hnd j k hj hk heq
      omega

/-- Build a simple cycle in `G` of length `arr.size` from a nodup array of `≥ 3` vertices
with cyclic adjacency `arr[i] ~ arr[(i + 1) % arr.size]`. -/
lemma hasCycleLen_of_array {V : Type*} (G : SimpleGraph V)
    (arr : Array V) (hsz : 3 ≤ arr.size)
    (hnd : ∀ i j (hi : i < arr.size) (hj : j < arr.size), arr[i] = arr[j] → i = j)
    (hadj : ∀ i (hi : i < arr.size), G.Adj arr[i] (arr[(i + 1) % arr.size]'(Nat.mod_lt _ (by omega)))) :
    HasCycleLen G arr.size := by
  have hadj_lin : ∀ i (hi : i + 1 < arr.size), G.Adj arr[i] arr[i + 1] := fun i hi => by
    have h := hadj i (by omega)
    have hmod : (i + 1) % arr.size = i + 1 := Nat.mod_eq_of_lt hi
    simpa [hmod] using h
  obtain ⟨p, hp, hplen, _⟩ := hasInteriorPath_of_array G arr (by omega) hnd hadj_lin Set.univ (fun _ _ _ => trivial)
  have hclose : G.Adj arr[arr.size - 1] arr[0] := by
    have h := hadj (arr.size - 1) (by omega)
    have hmod : (arr.size - 1 + 1) % arr.size = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    simpa [hmod] using h
  have hcyc := hasCycleLen_of_edge_and_path hclose.symm p hp hplen (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at hcyc

/-- `indexIn a a[k] = k` whenever `a` has no duplicate elements. -/
lemma indexIn_getElem_of_nodup {a : Array Nat} {k : Nat} (hk : k < a.size)
    (hnd : ∀ i j (hi : i < a.size) (hj : j < a.size), a[i] = a[j] → i = j) :
    indexIn a a[k] = k := by
  unfold indexIn
  suffices ∀ d (i : Nat), i ≤ k → k - i ≤ d → indexIn.go a a[k] i = k from
    this k 0 (Nat.zero_le _) le_rfl
  intro d
  induction d with
  | zero =>
    intro i hik hki
    have heq : i = k := by omega
    subst heq
    rw [indexIn.go, dite_eq_left hk]
    simp
  | succ d ih =>
    intro i hik hki
    rw [indexIn.go, dite_eq_left (by omega : i < a.size)]
    by_cases heq : i = k
    · subst heq; simp
    · have hne : (a[i]'(by omega) == a[k]) = false := by
        rw [beq_eq_false_iff_ne]
        intro hval
        exact heq (hnd i k (by omega) hk hval)
      rw [hne]; exact ih (i + 1) (by omega) (by omega)

end EgLean.Tw4
