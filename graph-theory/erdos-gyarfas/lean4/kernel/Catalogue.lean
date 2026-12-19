import PieceBook
import Width3Main
namespace EG.Pieces
open SimpleGraph
open scoped Classical

/-- A row of the book with an arbitrary ordering of the terminals. -/
inductive Listed : Row → Prop
  | start (kind : Kind) : Listed (row kind)
  | flip {r} : Listed r → Listed r.flip
  | swap {r} : Listed r → Listed r.swap

private theorem bits {i : ℕ} (h : i ≤ 1) : i = 0 ∨ i = 1 := by omega

private theorem ylisted {i j k : ℕ} (hi : i ≤ 1) (hj : j ≤ 1) (hk : k ≤ 1) :
    Listed (Ya i j k) := by
  rcases bits hi with rfl|rfl <;> rcases bits hj with rfl|rfl <;> rcases bits hk with rfl|rfl
  · exact .start .y000
  · exact (Listed.start .y010).flip
  · exact .start .y010
  · exact .start .y011
  · exact .start .y100
  · exact (Listed.start .y110).flip
  · exact .start .y110
  · exact .start .y111

theorem profiles {r : Row} : OK r ↔ Listed r := by
  constructor
  · intro h
    cases h with
    | star => exact .start .s
    | ta => exact .start .t
    | tb => exact (Listed.start .t).swap
    | tc => exact (Listed.start .t).swap.flip
    | tri => exact .start .u
    | x i j k hi hj hk ext =>
      rcases bits hi with rfl|rfl <;> rcases bits hj with rfl|rfl <;> rcases bits hk with rfl|rfl
      · omega
      · exact (Listed.start .x100).swap.flip
      · exact (Listed.start .x100).swap
      · exact (Listed.start .x110).flip.swap
      · exact .start .x100
      · exact (Listed.start .x110).flip
      · exact .start .x110
      · exact .start .x111
    | ya i j k hi hj hk => exact ylisted hi hj hk
    | yb i j k hi hj hk =>
      simpa only [Row.swap,Ya,Yb,Nat.add_comm j i] using (ylisted hj hi hk).swap
    | yc i j k hi hj hk =>
      simpa only [Row.swap,Row.flip,Ya,Yc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
        (ylisted hk hi hj).swap.flip
    | z i j k hi hj hk =>
      rcases bits hi with rfl|rfl <;> rcases bits hj with rfl|rfl <;> rcases bits hk with rfl|rfl
      · exact .start .z000
      · exact (Listed.start .z010).flip
      · exact .start .z010
      · exact .start .z011
      · exact .start .z100
      · exact (Listed.start .z110).flip
      · exact .start .z110
      · exact .start .z111
  · intro h
    induction h with
    | start kind => exact allowed kind
    | flip _ ih => exact ih.flip
    | swap _ ih => exact ih.swap

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {I P : Finset V}

/-- The invariant used in the gluing proof is exactly the disjunction of the
eighteen tabulated size, degree and path specifications, up to terminal names. -/
theorem good_iff : Good G I ↔ ∃ (kind : Kind) (a b c : V),
    Frame G I a b c ∧ Model G I a b c (row kind) := by
  constructor
  · rintro ⟨a,b,c,r,f,o,m⟩
    have h := profiles.mp o
    clear o
    induction h generalizing a b c with
    | start kind => exact ⟨kind,_,_,_,f,m⟩
    | flip _ ih => exact ih _ _ _ f.flip m.flip
    | swap _ ih => exact ih _ _ _ f.swap m.swap
  · rintro ⟨kind,a,b,c,f,m⟩
    exact ⟨_,_,_,_,f,allowed kind,m⟩

theorem concrete (kind : Kind) :
    BoundaryProblem (specimen kind).graph (specimen kind).inside.toFinset {0,1,2} ∧
    Good (specimen kind).graph (specimen kind).inside.toFinset :=
  ⟨(specimen kind).valid,_,_,_,_,(specimen kind).frame,allowed kind,section3 kind⟩

theorem row_size (kind : Kind) : (row kind).n = size kind ∧ size kind ≤ 15 := by
  cases kind <;> decide

/-- The connected interior must have one of the tabulated sizes. -/
theorem boundary (B : BoundaryProblem G I P) (D : TreeDecomposition G)
    (r : D.Node) (width : ∀ t, (D.bag t).card ≤ 4)
    (contains : P ⊆ D.bag r) (free : ¬ Hit G) :
    P.card = 3 ∧ I.card ≤ 15 ∧ ∃ (kind : Kind) (a b c : V),
      I.card = size kind ∧
      Frame G I a b c ∧ Model G I a b c (row kind) := by
  obtain ⟨sz,good⟩ := local_tw3 B D r width contains free
  obtain ⟨kind,a,b,c,f,m⟩ := good_iff.mp good
  have eq := m.size.trans (row_size kind).1
  exact ⟨sz,eq.le.trans (row_size kind).2,kind,a,b,c,eq,f,m⟩

end EG.Pieces
