import EgLean.Bridge
import EgLean.Treewidth4
import EgLeanTw4

open scoped Classical

/-- Global width-four bound using the same predicates as erdos_gyarfas_tw3.
The only extra trust dependency is the compiled evaluation in EgLeanTw4.Check. -/
theorem erdos_gyarfas_tw4
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V)
    (hdeg : ∀ v, 3 ≤ G.degree v)
    (htw : HasTreewidthLe G 4) :
    HasSimpleCycleOfLen G 4 ∨ HasSimpleCycleOfLen G 8 ∨
      HasSimpleCycleOfLen G 16 ∨ HasSimpleCycleOfLen G 32 :=
  EgLean.erdos_gyarfas_treewidth_le_four G hdeg ((EG.treewidth_iff_reflection G 4).mp htw)

#print axioms EG.treewidth_iff_reflection
#print axioms EG.cycle_iff_reflection
#print axioms EgLean.checkTw4Closure_sound
#print axioms erdos_gyarfas_tw4_of_check
#print axioms EgLean.Tw4.tw4_closure_certified
#print axioms EgLean.erdos_gyarfas_treewidth_le_four
#print axioms erdos_gyarfas_tw4

