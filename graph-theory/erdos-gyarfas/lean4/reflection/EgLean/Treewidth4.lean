import EgLean.Treewidth4Sound
import EgLeanTw4.Check

namespace EgLean

open SimpleGraph EgLean.Tw4

/-- **Main Theorem A (Width 4 — Proof by reflection).**
    Every nonempty finite simple undirected graph `G` with minimum degree `δ(G) ≥ 3`
    and treewidth `tw(G) ≤ 4` contains a simple cycle of length `4`, `8`, `16`, or `32`.

    Trust boundary:
    - All graph-theoretic reductions and validator soundness (`EgLean.checkTw4Closure_sound`)
      are proved in the **pure Lean 4 kernel** (`[propext, Classical.choice, Quot.sound]`).
    - The finite witness-checked evaluation `tw4_closure_certified : checkTw4Closure types4Pieces = true`
      on the 2,460 width-4 pieces (234,360 placements) uses one native evaluation
      in `EgLeanTw4/Check.lean`. -/
theorem erdos_gyarfas_treewidth_le_four
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (htw : HasTreewidthLe G 4) :
    HasCycleLen G 4 ∨ HasCycleLen G 8 ∨ HasCycleLen G 16 ∨ HasCycleLen G 32 :=
  checkTw4Closure_sound types4Pieces tw4_closure_certified G hdeg htw

end EgLean
