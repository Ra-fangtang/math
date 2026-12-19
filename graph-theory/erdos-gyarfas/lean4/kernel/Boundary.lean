import Reduction
open SimpleGraph
open scoped Classical
namespace EG
open Rooted

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {I J P C S : Finset V} {x : V} {k : ℕ}

/-- S is an arbitrary prefix of the processed interior, ending at x. Its
definition allows any ordering of vertices at the level of x. -/
theorem prefix_bound (D : TreeDecomposition G) (r : D.Node)
    (width : ∀ t, (D.bag t).card ≤ k + 1)
    (partition : Disjoint I P ∧ I ∪ P = Finset.univ) (root : P ⊆ D.bag r)
    (_sub : S ⊆ I) (before : ∀ u ∈ S, level D r x ≤ level D r u)
    (after : ∀ v ∈ I, v ∉ S → level D r v ≤ level D r x)
    (comp : Component G S C) (hx : x ∈ C) :
    (bd G C).card ≤ k := by
  refine boundary_bound D r width comp.joined hx (fun u hu => before u (comp.sub hu)) ?_
  intro v hv
  obtain ⟨out,w,hw,e⟩ := (mem_bd G).mp hv
  have no : v ∉ S := fun h => out (comp.closed w hw v h e.symm)
  have all : v ∈ I ∪ P := by rw [partition.2]; exact Finset.mem_univ _
  rcases Finset.mem_union.mp all with h|h
  · exact after v h no
  · have l := minimal D r v r (root h)
    unfold depth at l
    rw [unique D r Walk.IsPath.nil] at l
    exact l.trans (Nat.zero_le _)

namespace Record
abbrev Vertex (G : SimpleGraph V) (I : Finset V) := ↥(I ∪ bd G I : Finset V)

def graph (G : SimpleGraph V) (I : Finset V) : SimpleGraph (Vertex G I) where
  Adj u v := G.Adj u.val v.val ∧ (u.val ∈ I ∨ v.val ∈ I)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

noncomputable def core (G : SimpleGraph V) (I : Finset V) : Finset (Vertex G I) :=
  Finset.univ.filter (fun v => v.val ∈ I)

noncomputable def ports (G : SimpleGraph V) (I : Finset V) : Finset (Vertex G I) :=
  Finset.univ.filter (fun v => v.val ∈ bd G I)

@[simp] theorem core_iff {v : Vertex G I} : v ∈ core G I ↔ v.val ∈ I := by simp [core]
@[simp] theorem port_iff {v : Vertex G I} : v ∈ ports G I ↔ v.val ∈ bd G I := by simp [ports]

def inn (G : SimpleGraph V) {v : V} (hv : v ∈ I) : Vertex G I :=
  ⟨v,Finset.mem_union_left _ hv⟩

theorem degree (v : Vertex G I) (hv : v.val ∈ I) :
    (graph G I).degree v = G.degree v.val := by
  let toOrig : (graph G I).neighborSet v → G.neighborSet v.val :=
    fun u => ⟨u.val.val,u.property.1⟩
  have inv : ∀ w : G.neighborSet v.val, w.val ∈ I ∪ bd G I := by
    intro w
    by_cases h : w.val ∈ I
    · exact Finset.mem_union_left _ h
    exact Finset.mem_union_right _ ((mem_bd G).mpr
      ⟨h,v.val,hv,(G.mem_neighborSet .. |>.mp w.property).symm⟩)
  let fromOrig : G.neighborSet v.val → (graph G I).neighborSet v :=
    fun w => ⟨⟨w.val,inv w⟩,w.property,.inl hv⟩
  let equiv : (graph G I).neighborSet v ≃ G.neighborSet v.val :=
    ⟨toOrig,fromOrig,fun _ => rfl,fun _ => rfl⟩
  rw [← card_neighborSet_eq_degree,← card_neighborSet_eq_degree]
  exact Fintype.card_congr equiv

theorem admissible (c : Joined G I) (d : ∀ v ∈ I, 3 ≤ G.degree v) :
    BoundaryProblem (graph G I) (core G I) (ports G I) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun _ h p => ((mem_bd G).mp (port_iff.mp p)).1 (core_iff.mp h)
  · ext v
    simp only [Finset.mem_union,core_iff,port_iff,Finset.mem_univ,iff_true]
    exact Finset.mem_union.mp v.property
  · obtain ⟨x,hx⟩ := c.1
    apply (connected_iff _).mpr
    refine ⟨?_,⟨inn G hx,core_iff.mpr hx⟩⟩
    intro a b
    let H := (graph G I).induce (core G I : Set (Vertex G I))
    let w : ∀ u, u ∈ I → ↥(core G I : Set (Vertex G I)) :=
      fun _ h => ⟨inn G h,core_iff.mpr h⟩
    have r := c.2 a.val.val (core_iff.mp a.property) b.val.val (core_iff.mp b.property)
    have path : ∀ h : b.val.val ∈ I, H.Reachable a (w _ h) := by
      apply r (fun v => ∀ h : v ∈ I, H.Reachable a (w v h))
      · exact fun _ => .refl a
      · intro u hu v _ reach e hv
        exact (reach hu).trans (Adj.reachable (G := H) (induce_adj.mpr ⟨e,.inl hu⟩))
    exact path (core_iff.mp b.property)
  · intro v h
    rw [degree v (core_iff.mp h)]
    exact d _ (core_iff.mp h)
  · intro u hu v hv e
    exact e.2.elim ((mem_bd G).mp (port_iff.mp hu)).1 ((mem_bd G).mp (port_iff.mp hv)).1
  · intro u hu
    obtain ⟨_,v,hv,e⟩ := (mem_bd G).mp (port_iff.mp hu)
    exact ⟨inn G hv,core_iff.mpr hv,e,.inr hv⟩

theorem lift_cycle {n : ℕ} (h : HasSimpleCycleOfLen (graph G I) n) :
    HasSimpleCycleOfLen G n := by
  obtain ⟨v,p,h,l⟩ := h
  let f : graph G I →g G := ⟨Subtype.val,fun e => e.1⟩
  exact ⟨_,p.map f,h.map (f := f) Subtype.val_injective,(Walk.length_map f p).trans l⟩

theorem size : (ports G I).card = (bd G I).card := by
  let equiv : ↥(ports G I) ≃ ↥(bd G I) :=
    ⟨fun u => ⟨u.val.val,port_iff.mp u.property⟩,
      fun v => ⟨⟨v.val,Finset.mem_union_right _ v.property⟩,port_iff.mpr v.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  simpa only [Fintype.card_coe] using Fintype.card_congr equiv

/-- Every recorded edge either belongs to a child or joins x to the new boundary. -/
theorem glue_edges (hx : x ∈ I) (u v : V) (adj : G.Adj u v) :
    (u ∈ I ∨ v ∈ I) ↔ (u = x ∧ v ∈ bd G I) ∨ (v = x ∧ u ∈ bd G I) ∨
      ∃ J, Component G (I.erase x) J ∧ (u ∈ J ∨ v ∈ J) := by
  constructor
  · intro inc
    by_cases hu : u ∈ I.erase x
    · obtain ⟨J,h,j⟩ := component_exists G hu
      exact .inr (.inr ⟨J,h,.inl j⟩)
    by_cases hv : v ∈ I.erase x
    · obtain ⟨J,h,j⟩ := component_exists G hv
      exact .inr (.inr ⟨J,h,.inr j⟩)
    rcases inc with h|h
    · have ux : u = x := by by_contra b; exact hu (Finset.mem_erase.mpr ⟨b,h⟩)
      subst u
      exact .inl ⟨rfl,(mem_bd G).mpr ⟨fun t => hv (Finset.mem_erase.mpr ⟨adj.ne.symm,t⟩),
        x,hx,adj.symm⟩⟩
    · have vx : v = x := by by_contra b; exact hv (Finset.mem_erase.mpr ⟨b,h⟩)
      subst v
      exact .inr (.inl ⟨rfl,(mem_bd G).mpr ⟨fun t => hu (Finset.mem_erase.mpr ⟨adj.ne,t⟩),
        x,hx,adj⟩⟩)
  · rintro (⟨rfl,_⟩|⟨rfl,_⟩|⟨_,c,h|h⟩)
    · exact .inl hx
    · exact .inr hx
    · exact .inl (Finset.mem_of_mem_erase (c.sub h))
    · exact .inr (Finset.mem_of_mem_erase (c.sub h))

/-- The family can use the ambient labels I to refer to the concrete graph,
its core and ports. Only admissible pieces free of lengths in L require closure. -/
theorem gluing_reduction [Nonempty V] (degreeG : ∀ v, 3 ≤ G.degree v)
    (tw : HasTreewidthLe G k) (L : Set ℕ) (F : Finset V → Prop)
    (closed : ∀ I x, Joined G I → x ∈ I →
      BoundaryProblem (graph G I) (core G I) (ports G I) →
      (∀ n ∈ L, ¬ HasSimpleCycleOfLen (graph G I) n) →
      (ports G I).card ≤ k →
      (∀ J, Component G (I.erase x) J → x ∈ bd G J ∧ bd G J ⊆ insert x (bd G I) ∧
        (ports G J).card ≤ k ∧ F J) → F I)
    (large : ∀ I, F I → 3 ≤ (ports G I).card) :
    ∃ n ∈ L, HasSimpleCycleOfLen G n := by
  refine reduction degreeG tw _ (fun I => (ports G I).card ≤ k ∧ F I) ?_ ?_
  · intro hn I x c hx cap _ children
    have bound : (ports G I).card ≤ k := by rwa [size]
    refine ⟨bound,closed I x c hx (admissible c (fun v _ => degreeG v))
      (fun n h p => hn ⟨n,h,lift_cycle p⟩) bound ?_⟩
    intro J comp
    obtain ⟨a,b⟩ := child_boundary c hx comp
    exact ⟨a,b,children J comp⟩
  · intro I h
    rw [← size]
    exact large I h.2

end Record
end EG
