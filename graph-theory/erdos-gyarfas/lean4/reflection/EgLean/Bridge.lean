import Defs
import EgLean.Treewidth4Sound

/-! This file does not import the evaluation of the concrete table. -/

open scoped Classical

namespace EG
variable {V : Type*} (G : SimpleGraph V)

/-- Changing the node type of the indexing tree to a finite ordinal does
not change the width predicate. The same bags witness the reverse direction. -/
theorem treewidth_iff_reflection (k : ℕ) :
    HasTreewidthLe G k ↔ EgLean.HasTreewidthLe G k := by
  constructor
  · rintro ⟨D, width⟩
    exact EgLean.HasTreewidthLe.of_treeDecomp (ι := D.Node) {
      T := D.tree
      isTree := D.isTree
      bag := D.bag
      cover_vert := D.cover
      cover_edge := by intro u v h; exact D.edge h
      conn_vert := D.occurrence
      width_le := width }
  · rintro ⟨m, ⟨D⟩⟩
    exact ⟨{
      Node := Fin m
      tree := D.T
      isTree := D.isTree
      bag := D.bag
      cover := D.cover_vert
      edge := by intro u v h; exact D.cover_edge h
      occurrence := D.conn_vert }, D.width_le⟩

/-- Both predicates use the very same closed Mathlib walk and IsCycle. -/
theorem cycle_iff_reflection (n : ℕ) :
    HasSimpleCycleOfLen G n ↔ EgLean.HasCycleLen G n := Iff.rfl
end EG

/-- Kernel-checked implication for any candidate table. No assertion about
the evaluation of a particular table is made here. -/
theorem erdos_gyarfas_tw4_of_check
    (pieces : Array EgLean.Tw4.PieceGraph)
    (ok : EgLean.Tw4.checkTw4Closure pieces = true)
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V)
    (hdeg : ∀ v, 3 ≤ G.degree v)
    (htw : HasTreewidthLe G 4) :
    HasSimpleCycleOfLen G 4 ∨ HasSimpleCycleOfLen G 8 ∨
      HasSimpleCycleOfLen G 16 ∨ HasSimpleCycleOfLen G 32 :=
  EgLean.checkTw4Closure_sound pieces ok G hdeg ((EG.treewidth_iff_reflection G 4).mp htw)

