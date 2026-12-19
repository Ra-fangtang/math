import EgLeanTw4.Data
import Std.Data.HashMap

namespace EgLean.Tw4

/-! # Verified Reflexive Closure Checker for Treewidth ≤ 4 (2,460 Pieces)

This module is intentionally split into two strictly separated layers:

1. **Layer 1 — Trusted Validators & Exhaustive Traversal**:
   Pure, structurally simple predicates (`AdjGraph.valid`, `PieceGraph.valid`,
   `isValidForbiddenCycle`, `isValidTerminalPath`, `isPieceIso`, `attachSlot`,
   `addEdgesFrom0`, `stripToPiece`, `finishSlot`, `visitSlot`, `checkTw4Closure`).
   Every single rejection and acceptance in the closure search passes through these
   validators, and `EgLean/Treewidth4Sound.lean` proves their soundness in the pure Lean 4 kernel.

2. **Layer 2 — Untrusted Fast Oracles**:
   Fast half-path cycle finder (`oracleFindCycle`), DFS terminal-path finder
   (`oracleFindTermPaths`), and partition-refinement canonicalizer + `Std.HashMap`
   (`oracleBuildCanonTable`, `oracleFindIso`).
   Their implementations are **never trusted**: every witness they return is explicitly
   checked by Layer 1 validators before it can prune a branch or certify membership.
-/

/-! ## Layer 1A: Pure Combinators and Core Graph Operations -/

/-- Check `P i = true` for all `0 ≤ i < n`. -/
def allNat : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, P => allNat n P && P n

/-- Check `P i = true` for some `0 ≤ i < n`. -/
def anyNat : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, P => anyNat n P || P n

/-- Check that an array of `Nat` has no duplicate entries. -/
def arrayNoDup (a : Array Nat) : Bool :=
  allNat a.size fun i => allNat i fun j => a[i]! != a[j]!

/-- Edge membership test on `AdjGraph`. -/
def AdjGraph.hasEdge (g : AdjGraph) (u v : Nat) : Bool :=
  if h : u < g.adj.size then g.adj[u].contains v else false

/-- Validity of an undirected simple graph on `0, ..., g.n - 1`. -/
def AdjGraph.valid (g : AdjGraph) : Bool :=
  (g.adj.size == g.n) &&
  allNat g.n fun u =>
    let row := g.adj[u]!
    arrayNoDup row &&
    allNat row.size fun k =>
      let v := row[k]!
      (v < g.n) && (v != u) && g.hasEdge v u

/-- Validity of a concrete treewidth-4 piece (`3 ≤ b ≤ 4`, `b < n`, no edges within terminals,
every terminal adjacent to at least one interior vertex). -/
def PieceGraph.valid (p : PieceGraph) : Bool :=
  p.g.valid && (3 ≤ p.b) && (p.b ≤ 4) && (p.b < p.g.n) &&
  allNat p.b fun u =>
    let row := p.g.adj[u]!
    (0 < row.size) && allNat row.size fun k => p.b ≤ row[k]!

/-- Trusted validator: `cyc` is a simple cycle in `g` of forbidden length `4, 8, 16, or 32`. -/
def isValidForbiddenCycle (g : AdjGraph) (cyc : Array Nat) : Bool :=
  (cyc.size == 4 || cyc.size == 8 || cyc.size == 16 || cyc.size == 32) &&
  arrayNoDup cyc &&
  allNat cyc.size fun i =>
    let u := cyc[i]!
    let v := cyc[(i + 1) % cyc.size]!
    (u < g.n) && g.hasEdge u v

/-- Trusted validator: `path` is a simple `u`–`v` path of length `d ∈ [2, 14]` in piece `p`;
when `clean = true`, every internal vertex of `path` is in the interior (`≥ p.b`). -/
def isValidTerminalPath (p : PieceGraph) (u v d : Nat) (clean : Bool) (path : Array Nat) : Bool :=
  (u < p.b) && (v < p.b) && (u != v) && (2 ≤ d) && (d ≤ 14) &&
  (path.size == d + 1) && (path[0]! == u) && (path[d]! == v) &&
  arrayNoDup path &&
  (allNat d fun i =>
    let a := path[i]!
    let b := path[i + 1]!
    (a < p.g.n) && (b < p.g.n) && p.g.hasEdge a b) &&
  (!clean || allNat (d - 1) fun i => p.b ≤ path[i + 1]!)

/-- Trusted validator: `(bij, inv)` is a terminal-preserving graph isomorphism from `f` to `q`. -/
def isPieceIso (f q : PieceGraph) (bij inv : Array Nat) : Bool :=
  (f.b == q.b) && (f.g.n == q.g.n) && (bij.size == f.g.n) && (inv.size == q.g.n) &&
  (allNat f.g.n fun u =>
    let bu := bij[u]!
    (bu < q.g.n) && (inv[bu]! == u) && ((u < f.b) == (bu < q.b)) &&
    allNat f.g.adj[u]!.size fun k =>
      let v := f.g.adj[u]![k]!
      (v < f.g.n) && q.g.hasEdge bu bij[v]!) &&
  (allNat q.g.n fun u =>
    let iu := inv[u]!
    (iu < f.g.n) && (bij[iu]! == u) &&
    allNat q.g.adj[u]!.size fun k =>
      let v := q.g.adj[u]![k]!
      (v < q.g.n) && f.g.hasEdge iu inv[v]!)

/-- Empty 5-slot graph on slots `0, 1, 2, 3, 4`. -/
def emptySlotGraph : AdjGraph :=
  { n := 5, adj := Array.replicate 5 #[] }

/-- Add an undirected edge `(u, v)` to `g` (if not already present). -/
def addEdge (g : AdjGraph) (u v : Nat) : AdjGraph :=
  if u < g.n && v < g.n && u != v && !g.hasEdge u v then
    let adj1 := g.adj.modify u (·.push v)
    let adj2 := adj1.modify v (·.push u)
    { n := g.n, adj := adj2 }
  else g

/-- Add edges from slot `0` to every positive slot `t ∈ {1,2,3,4}` whose bit `(t-1)` is set in `mask`. -/
def addEdgesFrom0 (g : AdjGraph) (mask : Nat) : AdjGraph :=
  let g1 := if (mask &&& 1) != 0 then addEdge g 0 1 else g
  let g2 := if (mask &&& 2) != 0 then addEdge g1 0 2 else g1
  let g3 := if (mask &&& 4) != 0 then addEdge g2 0 3 else g2
  if (mask &&& 8) != 0 then addEdge g3 0 4 else g3

def popcount4 (mask : Nat) : Nat :=
  (if (mask &&& 1) != 0 then 1 else 0) +
  (if (mask &&& 2) != 0 then 1 else 0) +
  (if (mask &&& 4) != 0 then 1 else 0) +
  (if (mask &&& 8) != 0 then 1 else 0)

/-- Helper: append translated neighbors from `row[k .. row.size - 1]` onto `acc`. -/
def attachSlotRow (trans : Nat → Nat) (row : Array Nat) (k : Nat) (acc : Array Nat) : Array Nat :=
  if hk : k < row.size then
    attachSlotRow trans row (k + 1) (acc.push (trans row[k]))
  else acc
termination_by row.size - k

/-- Helper: splice piece `p` rows `u .. p.g.n - 1` into `adj`. -/
def attachSlotLoop (p : PieceGraph) (trans : Nat → Nat) (u : Nat)
    (adj : Array (Array Nat)) : Array (Array Nat) :=
  if hu : u < p.g.n then
    let adj' := adj.modify (trans u) (fun cur => attachSlotRow trans p.g.adj[u]! 0 cur)
    attachSlotLoop p trans (u + 1) adj'
  else adj
termination_by p.g.n - u

/-- Attach a fresh copy of piece `p` into slot-graph `g`, mapping terminal `i < p.b` to `mp[i]!`
and interior vertex `p.b + j` to `g.n + j`. -/
def attachSlot (g : AdjGraph) (p : PieceGraph) (mp : Array Nat) : AdjGraph :=
  let intCount := p.g.n - p.b
  let base := g.n
  let trans (u : Nat) : Nat := if u < p.b then mp[u]! else base + (u - p.b)
  { n := base + intCount, adj := attachSlotLoop p trans 0 (g.adj ++ Array.replicate intCount #[]) }

/-- Pure linear lookup returning the first index `i < a.size` with `a[i] == x` (or `0` if absent). -/
def indexIn (a : Array Nat) (x : Nat) : Nat :=
  let rec go (i : Nat) : Nat :=
    if h : i < a.size then
      if a[i] == x then i else go (i + 1)
    else 0
  go 0

/-- Convert a finished 5-slot graph `g` (with `5 ≤ g.n`) into a `PieceGraph`:
live positive slots in `{1,2,3,4}` become terminals `0..b-1`, slot `0` becomes `b`,
and interior vertices `5..g.n-1` become `b+1..`. -/
def stripToPiece (g : AdjGraph) : PieceGraph :=
  let liveSlots : Array Nat :=
    #[1, 2, 3, 4].filter (fun s => g.adj[s]!.size > 0)
  let b := liveSlots.size
  let order : Array Nat :=
    liveSlots.push 0 ++ (Array.range (g.n - 5)).map (· + 5)
  let adj := order.map fun u => (g.adj[u]!).map fun v => indexIn order v
  { b := b, g := { n := order.size, adj := adj } }

/-! ## Layer 1B: Exact Placement Tables (`36` for 3-terminal, `96` for 4-terminal) -/

/-- All 36 injective placements of `Fin 3` into `Fin 5` containing `0`. -/
def perms3 : Array (Array Nat) :=
  ((List.range 5).flatMap fun a =>
    (List.range 5).flatMap fun b =>
      if b == a then [] else
        (List.range 5).flatMap fun c =>
          if c == a || c == b then [] else
            if a == 0 || b == 0 || c == 0 then [#[a, b, c]] else []).toArray

/-- All 96 injective placements of `Fin 4` into `Fin 5` containing `0`. -/
def perms4 : Array (Array Nat) :=
  ((List.range 5).flatMap fun a =>
    (List.range 5).flatMap fun b =>
      if b == a then [] else
        (List.range 5).flatMap fun c =>
          if c == a || c == b then [] else
            (List.range 5).flatMap fun d =>
              if d == a || d == b || d == c then [] else
                if a == 0 || b == 0 || c == 0 || d == 0 then [#[a, b, c, d]] else []).toArray

def permsFor (b : Nat) : Array (Array Nat) :=
  if b == 3 then perms3 else if b == 4 then perms4 else #[]

/-- True iff the nonzero slots of `mp` appear in strictly increasing canonical order `1, 2, ..., b-1`. -/
def isNormalizedFirst (mp : Array Nat) : Bool :=
  let pos := mp.filter (· != 0)
  (pos.size + 1 == mp.size) && allNat pos.size fun i => pos[i]! == i + 1

/-- Encode an unordered pair `{s, t} ⊆ {0..4}` with `s < t` into `0..9`. -/
def pairIndex (s t : Nat) : Nat :=
  let a := min s t
  let b := max s t
  match a, b with
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3
  | 1, 2 => 4 | 1, 3 => 5 | 1, 4 => 6
  | 2, 3 => 7 | 2, 4 => 8
  | 3, 4 => 9
  | _, _ => 0

/-- Feature mask key in `0..299` for `(unordered slot pair, clean?, length d ≤ 14)`. -/
def featureKey (s t : Nat) (clean : Bool) (d : Nat) : Nat :=
  (pairIndex s t * 2 + (if clean then 1 else 0)) * 15 + d

/-! ## Layer 1C: BitSet Operations on `Array UInt64` -/

def bitsetGet (bs : Array UInt64) (idx : Nat) : Bool :=
  let w := idx / 64
  let b := idx % 64
  if h : w < bs.size then
    ((bs[w] >>> b.toUInt64) &&& 1) != 0
  else false

def bitsetSet (bs : Array UInt64) (idx : Nat) : Array UInt64 :=
  let w := idx / 64
  let b := idx % 64
  if h : w < bs.size then
    bs.set w (bs[w] ||| ((1 : UInt64) <<< b.toUInt64))
  else bs

def bitsetClear (bs : Array UInt64) (idx : Nat) : Array UInt64 :=
  let w := idx / 64
  let b := idx % 64
  if h : w < bs.size then
    bs.set w (bs[w] &&& ~~~((1 : UInt64) <<< b.toUInt64))
  else bs

/-- Bitwise `bs &&& ~~~mask` over words `0 .. limit - 1`, returning `(result, anyNonZero)`. -/
def bitsetAndNotLim (bs mask : Array UInt64) (limit : Nat) : Array UInt64 × Bool :=
  let n := min limit (min bs.size mask.size)
  let rec loop (i : Nat) (out : Array UInt64) (nz : Bool) : Array UInt64 × Bool :=
    if hi : i < n then
      let bw := out[i]!
      if bw != 0 then
        let mw := mask[i]!
        let nw := if mw != 0 then bw &&& ~~~mw else bw
        let out' := if mw != 0 then out.set! i nw else out
        loop (i + 1) out' (nz || (nw != 0))
      else
        loop (i + 1) out nz
    else (out, nz)
  loop 0 bs false

/-- Highest index `< limit` with a nonzero word, plus 1 (so `0` means all-zero). -/
def bitsetTopWord (bs : Array UInt64) (limit : Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => 0
    | k + 1 => if bs[k]! != 0 then k + 1 else go k
  go (min limit bs.size)

/-- Construct bitset with bits `[start, total)` set to 1 and all others 0. -/
def bitsetRange (total start : Nat) : Array UInt64 :=
  let nWords := (total + 63) / 64
  Array.ofFn (n := nWords) fun ⟨w, _⟩ =>
    let base := w * 64
    let rec buildWord (b : Nat) (acc : UInt64) : UInt64 :=
      if b < 64 then
        let idx := base + b
        let acc' := if start ≤ idx && idx < total then acc ||| ((1 : UInt64) <<< b.toUInt64) else acc
        buildWord (b + 1) acc'
      else acc
    buildWord 0 0

/-! ## Layer 2: Untrusted Fast Oracles (Cycle Finder, Path Finder, Canonicalizer) -/

/-- 128-bit vertex mask for fast half-path cycle search (`n ≤ 128`, falls back gracefully). -/
structure Mask128 where
  lo : UInt64
  hi : UInt64
  deriving BEq, Inhabited

@[inline] def Mask128.bit (v : Nat) : Mask128 :=
  if v < 64 then { lo := (1 : UInt64) <<< v.toUInt64, hi := 0 }
  else { lo := 0, hi := (1 : UInt64) <<< (v - 64).toUInt64 }

@[inline] def Mask128.has (m : Mask128) (v : Nat) : Bool :=
  if v < 64 then ((m.lo >>> v.toUInt64) &&& 1) != 0
  else ((m.hi >>> (v - 64).toUInt64) &&& 1) != 0

@[inline] def Mask128.set (m : Mask128) (v : Nat) : Mask128 :=
  if v < 64 then { m with lo := m.lo ||| ((1 : UInt64) <<< v.toUInt64) }
  else { m with hi := m.hi ||| ((1 : UInt64) <<< (v - 64).toUInt64) }

@[inline] def Mask128.xor (a b : Mask128) : Mask128 :=
  { lo := a.lo ^^^ b.lo, hi := a.hi ^^^ b.hi }

@[inline] def Mask128.disjoint (a b : Mask128) : Bool :=
  (a.lo &&& b.lo) == 0 && (a.hi &&& b.hi) == 0

/-- Half-path node for cycle reconstruction: vertex `v`, visited mask, parent index in previous layer. -/
structure PathNode where
  v : Nat
  mask : Mask128
  parent : Nat
  deriving Inhabited

/-- Reconstruct path from `start` to node `idx` at layer `d` (`layers[0]` = `[start]`, `layers[d][idx]`). -/
def reconstructHalf (layers : Array (Array PathNode)) (d idx : Nat) : Array Nat := Id.run do
  let mut rev : Array Nat := Array.mkEmpty (d + 1)
  let mut curIdx := idx
  let mut step := d
  while step > 0 do
    let nd := layers[step]![curIdx]!
    rev := rev.push nd.v
    curIdx := nd.parent
    step := step - 1
  rev := rev.push layers[0]![0]!.v
  return rev.reverse

/-- Untrusted fast oracle: find a simple cycle of length `4, 8, 16, or 32` passing through `start`. -/
def oracleFindCycle (g : AdjGraph) (start : Nat) : Option (Array Nat) := Id.run do
  if g.n > 128 || start ≥ g.n then
    return none
  let mut deg2Count := 0
  for u in [:g.n] do
    if g.adj[u]!.size ≥ 2 then
      deg2Count := deg2Count + 1
  let maxD := if deg2Count ≥ 32 then 16 else 8
  let startBit := Mask128.bit start
  let mut layers : Array (Array PathNode) := Array.mkEmpty (maxD + 1)
  layers := layers.push #[{ v := start, mask := startBit, parent := 0 }]
  for d in [1:maxD + 1] do
    let prev := layers[d - 1]!
    let mut next : Array PathNode := Array.mkEmpty (prev.size * 2)
    for pi in [:prev.size] do
      let nd := prev[pi]!
      let row := g.adj[nd.v]!
      for k in [:row.size] do
        let w := row[k]!
        if !nd.mask.has w then
          next := next.push { v := w, mask := nd.mask.set w, parent := pi }
    layers := layers.push next
    if d == 2 || d == 4 || d == 8 || d == 16 then
      let mut buckets : Array (Array (Mask128 × Nat)) := Array.replicate g.n #[]
      for idx in [:next.size] do
        let nd := next[idx]!
        let intr := (nd.mask.xor startBit).xor (Mask128.bit nd.v)
        let buck := buckets[nd.v]!
        for j in [:buck.size] do
          let (otherMask, otherIdx) := buck[j]!
          if intr.disjoint otherMask then
            let p1 := reconstructHalf layers d idx
            let p2 := reconstructHalf layers d otherIdx
            let mut cyc : Array Nat := Array.mkEmpty (2 * d)
            for i in [:d + 1] do
              cyc := cyc.push p1[i]!
            for i in [1:d] do
              cyc := cyc.push p2[d - i]!
            return some cyc
        buckets := buckets.modify nd.v (fun b => b.push (intr, idx))
  return none

/-- Untrusted fast oracle: find explicit simple terminal-to-terminal witness paths up to length 14. -/
def oracleFindTermPaths (p : PieceGraph) : Array (Nat × Nat × Bool × Nat × Array Nat) := Id.run do
  let b := p.b
  let mut out : Array (Nat × Nat × Bool × Nat × Array Nat) := #[]
  for x in [:b] do
    let mut seenAll : Array UInt32 := Array.replicate b 0
    let mut seenCln : Array UInt32 := Array.replicate b 0
    let mut stack : Array (Nat × Nat × Bool × UInt64 × Array Nat) :=
      #[(x, 0, true, (1 : UInt64) <<< x.toUInt64, #[x])]
    while !stack.isEmpty do
      let (u, depth, free, mask, path) := stack.back!
      stack := stack.pop
      let mut nextFree := free
      if u < b && u != x then
        if x < u then
          let bit : UInt32 := (1 : UInt32) <<< depth.toUInt32
          if (seenAll[u]! &&& bit) == 0 then
            seenAll := seenAll.set! u (seenAll[u]! ||| bit)
            out := out.push (x, u, false, depth, path)
          if free && (seenCln[u]! &&& bit) == 0 then
            seenCln := seenCln.set! u (seenCln[u]! ||| bit)
            out := out.push (x, u, true, depth, path)
        nextFree := false
      if depth < 14 then
        let row := p.g.adj[u]!
        for k in [:row.size] do
          let v := row[k]!
          if ((mask >>> v.toUInt64) &&& 1) == 0 then
            stack := stack.push (v, depth + 1, nextFree, mask ||| ((1 : UInt64) <<< v.toUInt64), path.push v)
  return out

/-- Canonical code of a piece (each vertex `0..n-1` gets `(isTerminal, adjMask : UInt64)`). -/
abbrev CanonCode := Array (UInt8 × UInt64)

private def cmpRow (a b : Nat × Array Nat) : Ordering :=
  match compare a.1 b.1 with
  | .eq =>
    let la := a.2; let lb := b.2
    let n := min la.size lb.size
    Id.run do
      for i in [:n] do
        match compare la[i]! lb[i]! with
        | .eq => pure ()
        | o => return o
      return compare la.size lb.size
  | o => o

private def cmpCode (a b : CanonCode) : Ordering :=
  let n := min a.size b.size
  Id.run do
    for i in [:n] do
      let (ta, ma) := a[i]!
      let (tb, mb) := b[i]!
      match compare ta tb with
      | .eq =>
        match compare ma mb with
        | .eq => pure ()
        | o => return o
      | o => return o
    return compare a.size b.size

/-- Untrusted partition-refinement canonicalizer returning `(code, perm)` where `perm[u] = canonIdx`. -/
partial def canonicalWithPerm (p : PieceGraph) : CanonCode × Array Nat :=
  let n := p.g.n
  let b := p.b
  let rec refine (colors0 : Array Nat) : CanonCode × Array Nat := Id.run do
    let mut colors := colors0
    let mut numColors := 0
    while true do
      let mut oldMax := 0
      for i in [:n] do
        if colors[i]! + 1 > oldMax then oldMax := colors[i]! + 1
      let mut rows : Array (Nat × Array Nat) := Array.mkEmpty n
      for u in [:n] do
        let row := p.g.adj[u]!
        let mut nc := Array.mkEmpty row.size
        for k in [:row.size] do
          nc := nc.push colors[row[k]!]!
        nc := nc.qsort (· < ·)
        rows := rows.push (colors[u]!, nc)
      let idxs := (Array.range n).qsort fun i j => cmpRow rows[i]! rows[j]! == .lt
      let mut newColors := Array.replicate n 0
      let mut cid := 0
      if n > 0 then
        newColors := newColors.set! idxs[0]! 0
        for t in [1:n] do
          let prev := idxs[t - 1]!
          let cur := idxs[t]!
          if cmpRow rows[prev]! rows[cur]! != .eq then
            cid := cid + 1
          newColors := newColors.set! cur cid
      numColors := cid + 1
      colors := newColors
      if numColors == n then
        let mut code : CanonCode := Array.replicate n (0, 0)
        for u in [:n] do
          let cu := colors[u]!
          let row := p.g.adj[u]!
          let mut mask : UInt64 := 0
          for k in [:row.size] do
            mask := mask ||| ((1 : UInt64) <<< colors[row[k]!]!.toUInt64)
          code := code.set! cu (if u < b then 1 else 0, mask)
        return (code, colors)
      if numColors == oldMax then
        break
    let mut counts := Array.replicate numColors 0
    for u in [:n] do
      let c := colors[u]!
      counts := counts.set! c (counts[c]! + 1)
    let mut bestCell := 0
    let mut bestSize := n + 1
    for c in [:numColors] do
      let sz := counts[c]!
      if sz > 1 && sz < bestSize then
        bestSize := sz
        bestCell := c
    let mut bestRes : Option (CanonCode × Array Nat) := none
    for u in [:n] do
      if colors[u]! == bestCell then
        let res := refine (colors.set! u n)
        match bestRes with
        | none => bestRes := some res
        | some cur =>
          if cmpCode res.1 cur.1 == .lt then
            bestRes := some res
    return bestRes.get!
  let initColors := Array.ofFn (n := n) fun ⟨u, _⟩ => if u < b then 1 else 0
  refine initColors

abbrev CanonTable := Std.HashMap CanonCode (Nat × Array Nat)

/-- Untrusted lookup table mapping each piece's canonical code to `(pieceIdx, invPerm)`. -/
def oracleBuildCanonTable (pieces : Array PieceGraph) : CanonTable := Id.run do
  let mut tbl : CanonTable := Std.HashMap.emptyWithCapacity (pieces.size * 2)
  for i in [:pieces.size] do
    let p := pieces[i]!
    let (code, perm) := canonicalWithPerm p
    let mut inv := Array.replicate p.g.n 0
    for u in [:p.g.n] do
      inv := inv.set! perm[u]! u
    tbl := tbl.insert code (i, inv)
  return tbl

/-- Untrusted isomorphism oracle: given piece `f`, returns `some (targetIdx, bij, inv)`. -/
def oracleFindIso (tbl : CanonTable) (f : PieceGraph) : Option (Nat × Array Nat × Array Nat) :=
  let (code, permF) := canonicalWithPerm f
  match tbl.get? code with
  | none => none
  | some (targetIdx, invT) =>
    let n := f.g.n
    let bij := Array.ofFn (n := n) fun ⟨u, _⟩ => invT[permF[u]!]!
    let inv := Id.run do
      let mut arr := Array.replicate n 0
      for u in [:n] do
        let bu := bij[u]!
        if bu < n then
          arr := arr.set! bu u
      return arr
    some (targetIdx, bij, inv)

/-! ## Layer 1D: Validated Feature Construction and Exhaustive Closure Checker -/

/-- Validated terminal-path features for piece `p`: EVERY entry `(u, v, clean, d)` returned
here passed `isValidTerminalPath p u v d clean path = true`. -/
def validatedFeatures (p : PieceGraph) : Array (Nat × Nat × Bool × Nat) :=
  (oracleFindTermPaths p).filterMap fun (u, v, clean, d, path) =>
    if isValidTerminalPath p u v d clean path then some (u, v, clean, d) else none

/-- Helper: append all placements of piece `i` from `ps` starting at `k`. -/
def buildLabelsPiece (i : Nat) (ps : Array (Array Nat)) (start k : Nat)
    (ls : Array (Nat × Array Nat)) (fs : Array (Nat × Nat)) :
    Array (Nat × Array Nat) × Array (Nat × Nat) :=
  if hk : k < ps.size then
    let mp := ps[k]
    let fs' := if isNormalizedFirst mp then fs.push (ls.size, start) else fs
    buildLabelsPiece i ps start (k + 1) (ls.push (i, mp)) fs'
  else (ls, fs)
termination_by ps.size - k

/-- Helper: outer loop over pieces `i .. pieces.size - 1`. -/
def buildLabelsLoop (pieces : Array PieceGraph) (i : Nat)
    (ls : Array (Nat × Array Nat)) (fs : Array (Nat × Nat)) :
    Array (Nat × Array Nat) × Array (Nat × Nat) :=
  if hi : i < pieces.size then
    let (ls', fs') := buildLabelsPiece i (permsFor pieces[i].b) ls.size 0 ls fs
    buildLabelsLoop pieces (i + 1) ls' fs'
  else (ls, fs)
termination_by pieces.size - i

/-- Build the flat array of all labeled placements `(pieceIdx, slotMap)` plus normalized-first list. -/
def buildLabels (pieces : Array PieceGraph) : Array (Nat × Array Nat) × Array (Nat × Nat) :=
  buildLabelsLoop pieces 0 #[] #[]

/-- Helper: set feature mask bits for placement `idx` over features `k .. feats.size - 1`. -/
def buildMasksFeats (idx : Nat) (mp : Array Nat)
    (feats : Array (Nat × Nat × Bool × Nat)) (k : Nat)
    (ms : Array (Array UInt64)) : Array (Array UInt64) :=
  if hk : k < feats.size then
    let (u, v, clean, d) := feats[k]
    let key := featureKey mp[u]! mp[v]! clean d
    buildMasksFeats idx mp feats (k + 1) (ms.modify key (fun bs => bitsetSet bs idx))
  else ms
termination_by feats.size - k

/-- Helper: outer loop building feature masks over placements `idx .. labels.size - 1`. -/
def buildMasksLoop (labels : Array (Nat × Array Nat))
    (vProfs : Array (Array (Nat × Nat × Bool × Nat))) (idx : Nat)
    (ms : Array (Array UInt64)) : Array (Array UInt64) :=
  if hidx : idx < labels.size then
    let (i, mp) := labels[idx]
    buildMasksLoop labels vProfs (idx + 1) (buildMasksFeats idx mp vProfs[i]! 0 ms)
  else ms
termination_by labels.size - idx

/-- Build the 300 feature bitsets `masks[key]` where bit `idx` is set ONLY when
`labels[idx] = (i, mp)` has a validated feature matching `key`. -/
def buildFeatureMasks (labels : Array (Nat × Array Nat))
    (vProfs : Array (Array (Nat × Nat × Bool × Nat))) : Array (Array UInt64) :=
  let nWords := (labels.size + 63) / 64
  let init : Array (Array UInt64) := Array.replicate 300 (Array.replicate nWords 0)
  buildMasksLoop labels vProfs 0 init

/-- Helper: apply a single feature mask subtraction with early zero exit. -/
def applyMaskOne (masks : Array (Array UInt64)) (key : Nat)
    (cur : Array UInt64) (lim : Nat) : Array UInt64 × Nat :=
  if lim == 0 then (cur, 0)
  else
    let (c', nz) := bitsetAndNotLim cur masks[key]! lim
    if nz then (c', bitsetTopWord c' lim) else (c', 0)

/-- Helper: filter candidate bitset over features `k .. feats.size - 1`. -/
def filterCompatLoop (masks : Array (Array UInt64)) (mp : Array Nat)
    (feats : Array (Nat × Nat × Bool × Nat)) (k : Nat)
    (cur : Array UInt64) (lim : Nat) : Array UInt64 × Nat :=
  if lim == 0 then (cur, 0)
  else if hk : k < feats.size then
    let (u, v, clean, d) := feats[k]
    let s := mp[u]!; let t := mp[v]!
    let (c1, l1) := if d + 2 ≤ 4 then applyMaskOne masks (featureKey s t (!clean) (4 - d)) cur lim else (cur, lim)
    let (c2, l2) := if d + 2 ≤ 8 then applyMaskOne masks (featureKey s t (!clean) (8 - d)) c1 l1 else (c1, l1)
    let (c3, l3) := if d + 2 ≤ 16 then applyMaskOne masks (featureKey s t (!clean) (16 - d)) c2 l2 else (c2, l2)
    filterCompatLoop masks mp feats (k + 1) c3 l3
  else (cur, lim)
termination_by feats.size - k

/-- Filter candidate bitset `cand` (restricted to words `< limit`) by removing every placement `j`
that conflicts with placement `idx` on a shared slot pair `{s, t}` via a validated path sum in
`{4, 8, 16}` (Lemma 3). Returns `(filteredCand, newLimit)` where `newLimit = 0` means empty. -/
def filterCompatible (labels : Array (Nat × Array Nat))
    (vProfs : Array (Array (Nat × Nat × Bool × Nat)))
    (masks : Array (Array UInt64))
    (idx : Nat) (cand : Array UInt64) (limit : Nat) : Array UInt64 × Nat :=
  if limit == 0 then (cand, 0)
  else
    let (i, mp) := labels[idx]!
    filterCompatLoop masks mp vProfs[i]! 0 cand limit

/-- Trusted check that `g` has a validated forbidden cycle through `start`. -/
def hasValidatedCycleAt (g : AdjGraph) (start : Nat) : Bool :=
  match oracleFindCycle g start with
  | some cyc => isValidForbiddenCycle g cyc
  | none => false

/-- Trusted check that `g` has a validated forbidden cycle through any slot shared by `g` and `mp`. -/
def hasValidatedCycleOnShared (g : AdjGraph) (gNext : AdjGraph) (mp : Array Nat) : Bool :=
  anyNat 5 fun s =>
    (g.adj[s]!.size > 0) && mp.contains s && hasValidatedCycleAt gNext s

/-- Trusted exhaustive check of all 16 subsets `mask ∈ 0..15` of direct edges from slot `0` to `{1..4}`. -/
def finishSlot (tbl : CanonTable) (pieces : Array PieceGraph) (g : AdjGraph) : Bool :=
  let bad1 := g.adj[1]!.size > 0 && hasValidatedCycleAt (addEdge g 0 1) 0
  let bad2 := g.adj[2]!.size > 0 && hasValidatedCycleAt (addEdge g 0 2) 0
  let bad3 := g.adj[3]!.size > 0 && hasValidatedCycleAt (addEdge g 0 3) 0
  let bad4 := g.adj[4]!.size > 0 && hasValidatedCycleAt (addEdge g 0 4) 0
  let deg0Base := g.adj[0]!.size
  allNat 16 fun mask =>
    if deg0Base + popcount4 mask < 3 then
      true
    else if ((mask &&& 1) != 0 && bad1) || ((mask &&& 2) != 0 && bad2) ||
            ((mask &&& 4) != 0 && bad3) || ((mask &&& 8) != 0 && bad4) then
      true
    else
      let g' := addEdgesFrom0 g mask
      if hasValidatedCycleAt g' 0 then
        true
      else
        let f := stripToPiece g'
        match oracleFindIso tbl f with
        | some (targetIdx, bij, inv) =>
          (targetIdx < pieces.size) && isPieceIso f pieces[targetIdx]! bij inv
        | none => false

/-- Helper: step through bits `bRem - 1` down to `0` of word `wIdx`, invoking `stepFn idx c`. -/
def visitBits (labelsSize : Nat) (wIdx : Nat) (stepFn : Nat → Array UInt64 → Bool) :
    Nat → Array UInt64 → Bool × Array UInt64
  | 0, c => (true, c)
  | b + 1, c =>
    let idx := wIdx * 64 + b
    if ((c[wIdx]! >>> b.toUInt64) &&& 1) != 0 && idx < labelsSize then
      if !stepFn idx c then (false, c)
      else visitBits labelsSize wIdx stepFn b (bitsetClear c idx)
    else
      visitBits labelsSize wIdx stepFn b c

/-- Helper: step through words `wRem - 1` down to `0`, skipping zero words. -/
def visitWords (labelsSize : Nat) (stepFn : Nat → Array UInt64 → Bool) :
    Nat → Array UInt64 → Bool
  | 0, _ => true
  | wIdx + 1, curCand =>
    if curCand[wIdx]! == 0 then
      visitWords labelsSize stepFn wIdx curCand
    else
      let (ok, curCand') := visitBits labelsSize wIdx stepFn 64 curCand
      if !ok then false
      else visitWords labelsSize stepFn wIdx curCand'

/-- Trusted exhaustive downward traversal of all remaining candidate placements in `cand`
(with all nonzero words strictly below `limit`). -/
def visitSlot (tbl : CanonTable) (pieces : Array PieceGraph)
    (labels : Array (Nat × Array Nat))
    (vProfs : Array (Array (Nat × Nat × Bool × Nat)))
    (masks : Array (Array UInt64))
    (g : AdjGraph) (cand : Array UInt64) (limit : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if !finishSlot tbl pieces g then false
    else
      let stepFn (idx : Nat) (c : Array UInt64) : Bool :=
        let (pi, mp) := labels[idx]!
        let gNext := attachSlot g pieces[pi]! mp
        if hasValidatedCycleOnShared g gNext mp then true
        else
          let (candNext, limNext) := filterCompatible labels vProfs masks idx c (idx / 64 + 1)
          visitSlot tbl pieces labels vProfs masks gNext candNext limNext fuel
      visitWords labels.size stepFn (min limit cand.size) cand

/-- Top-level executable treewidth-4 closure verifier for ANY candidate piece table `pieces`. -/
def checkTw4Closure (pieces : Array PieceGraph) : Bool :=
  if pieces.size == 0 then false
  else if !allNat pieces.size (fun i => pieces[i]!.valid) then false
  else
    let tbl := oracleBuildCanonTable pieces
    if !finishSlot tbl pieces emptySlotGraph then false
    else
      let (labels, firsts) := buildLabels pieces
      let vProfs := pieces.map validatedFeatures
      let masks := buildFeatureMasks labels vProfs
      allNat firsts.size fun fi =>
        let (firstIdx, startIdx) := firsts[fi]!
        let (pi, mp) := labels[firstIdx]!
        let g1 := attachSlot emptySlotGraph pieces[pi]! mp
        let cand0 := bitsetRange labels.size startIdx
        let (cand1, lim1) := filterCompatible labels vProfs masks firstIdx cand0 cand0.size
        visitSlot tbl pieces labels vProfs masks g1 cand1 lim1 6

end EgLean.Tw4
