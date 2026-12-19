import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.FinCases

open SimpleGraph
open scoped Classical

variable {V : Type*}

/-- The nodes form a finite Mathlib tree. Occurrences induce connected subgraphs. -/
structure TreeDecomposition (G : SimpleGraph V) where
  Node : Type
  [nodes : Fintype Node]
  tree : SimpleGraph Node
  isTree : tree.IsTree
  bag : Node → Finset V
  cover : ∀ v, ∃ t, v ∈ bag t
  edge : ∀ ⦃v w⦄, G.Adj v w → ∃ t, v ∈ bag t ∧ w ∈ bag t
  occurrence : ∀ v, (tree.induce {t | v ∈ bag t}).Connected

attribute [instance] TreeDecomposition.nodes

def HasTreewidthLe (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : TreeDecomposition G, ∀ t, (D.bag t).card ≤ k + 1

def HasSimpleCycleOfLen (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = L

namespace EG

def Hit (G : SimpleGraph V) : Prop :=
  HasSimpleCycleOfLen G 4 ∨ HasSimpleCycleOfLen G 8 ∨ HasSimpleCycleOfLen G 16

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V)

noncomputable def bd (I : Finset V) : Finset V :=
  Finset.univ.filter fun v => v ∉ I ∧ ∃ w ∈ I, G.Adj v w

@[simp] theorem mem_bd {I : Finset V} {x : V} :
    x ∈ bd G I ↔ x ∉ I ∧ ∃ w ∈ I, G.Adj x w := by simp [bd]

/-- A local problem on exactly the vertices of the piece. -/
structure BoundaryProblem (I P : Finset V) : Prop where
  partition : Disjoint I P ∧ I ∪ P = Finset.univ
  connected : (G.induce (I : Set V)).Connected
  degrees : ∀ v ∈ I, 3 ≤ G.degree v
  independent : ∀ a ∈ P, ∀ b ∈ P, ¬ G.Adj a b
  incident : ∀ p ∈ P, ∃ v ∈ I, G.Adj p v

/-- Use the ambient graph to carry the labels. Only edges incident with I are recorded. -/
def Related (S : Finset V) (a b : V) : Prop :=
  ∀ U : V → Prop, U a → (∀ u ∈ S, ∀ v ∈ S, U u → G.Adj u v → U v) → U b

def Joined (I : Finset V) : Prop :=
  I.Nonempty ∧ ∀ a ∈ I, ∀ b ∈ I, Related G I a b

structure Component (S I : Finset V) : Prop where
  sub : I ⊆ S
  joined : Joined G I
  closed : ∀ a ∈ I, ∀ b ∈ S, G.Adj a b → b ∈ I

end EG
