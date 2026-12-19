import Classification

open SimpleGraph
namespace EG.Pieces

/-- Counts walks of length d from a given vertex to the terminal set. The
walks may repeat vertices. This statistic is used only to distinguish types. -/
def toPorts (k : Kind) : ℕ → Nodes k → ℕ
  | 0, u => if u ∈ ({0,1,2} : Finset (Nodes k)) then 1 else 0
  | d+1, u => (((specimen k).nb u).map (toPorts k d)).sum

def portWalks (k : Kind) := ([0,1,2].map (toPorts k 5)).sum

private theorem nodup_nb (k : Kind) : ∀ u, ((specimen k).nb u).Nodup := by
  cases k <;> decide +kernel

private theorem nodup_ports (k : Kind) : ([0,1,2] : List (Nodes k)).Nodup := by
  cases k <;> decide +kernel

variable {k l : Kind}

private theorem transport_sum (e : (specimen k).graph ≃g (specimen l).graph)
    {U : List (Nodes k)} {W : List (Nodes l)}
    (nu : U.Nodup) (nw : W.Nodup) (mem : ∀ u, u ∈ U ↔ e u ∈ W)
    {p : Nodes k → ℕ} {q : Nodes l → ℕ} (eq : ∀ u, p u = q (e u)) :
    (U.map p).sum = (W.map q).sum := by
  have perm : (U.map e).Perm W := by
    rw [List.perm_ext_iff_of_nodup (nu.map e.injective) nw]
    intro v
    obtain ⟨u,rfl⟩ := e.surjective v
    simp only [List.mem_map,e.injective.eq_iff,exists_eq_right,mem]
  have h := (perm.map q).sum_eq
  rw [List.map_map,← show p = q ∘ e from funext eq] at h
  exact h

theorem walks_invariant (e : (specimen k).graph ≃g (specimen l).graph)
    (ports : ({0,1,2} : Finset (Nodes k)).image e = {0,1,2}) :
    portWalks k = portWalks l := by
  have mem : ∀ u : Nodes k, u ∈ ({0,1,2} : Finset (Nodes k)) ↔
      e u ∈ ({0,1,2} : Finset (Nodes l)) := by
    intro u
    rw [← ports]
    simp only [Finset.mem_image,e.injective.eq_iff,exists_eq_right]
  have cnt : ∀ d u, toPorts k d u = toPorts l d (e u) := by
    intro d
    induction d with
    | zero => intro u; simp only [toPorts,mem]
    | succ d ih =>
      intro u
      rw [toPorts,toPorts]
      exact transport_sum e (nodup_nb k u) (nodup_nb l (e u))
        (fun v => (e.map_adj_iff (v := u) (w := v)).symm) ih
  exact transport_sum e (nodup_ports k) (nodup_ports l)
    (by intro u; simpa using mem u) (cnt 5)

/-- Counts in the same order as the constructors in PieceBook. -/
def walkNumber : Kind → ℕ
  | .s => 0
  | .t => 56
  | .u => 36
  | .x100 => 58
  | .x110 => 36
  | .x111 => 6
  | .y000 => 94
  | .y010 => 62
  | .y011 => 40
  | .y100 => 76
  | .y110 => 38
  | .y111 => 10
  | .z000 => 50
  | .z010 => 28
  | .z011 => 8
  | .z100 => 18
  | .z110 => 10
  | .z111 => 4

set_option maxHeartbeats 1600000 in
theorem counts (k : Kind) : portWalks k = walkNumber k := by
  cases k <;> decide +kernel

private theorem codes : ∀ i j : Kind, size i = size j → walkNumber i = walkNumber j → i = j := by
  decide +kernel

/-- The catalogue contains no duplicate terminal-preserving isomorphism classes. -/
theorem kind_eq_of_iso (e : (specimen k).graph ≃g (specimen l).graph)
    (ports : ({0,1,2} : Finset (Nodes k)).image e = {0,1,2}) : k = l := by
  have card := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_fin] at card
  have n := walks_invariant e ports
  rw [counts,counts] at n
  exact codes k l (by omega) n


/-- Exactly one kind works. An isomorphism witnessing it can be composed
with automorphisms, so uniqueness is asserted only for the kind. -/
theorem classification_unique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {I P : Finset V}
    (B : BoundaryProblem G I P) (D : TreeDecomposition G)
    (r : D.Node) (width : ∀ t, (D.bag t).card ≤ 4) (contains : P ⊆ D.bag r)
    (free : ¬ Hit G) :
    ∃! kind : Kind, ∃ e : G ≃g (specimen kind).graph,
      P.image e = {0,1,2} ∧ I.image e = (specimen kind).inside.toFinset := by
  obtain ⟨k,e,pe,ie⟩ := classification B D r width contains free
  refine ⟨k,⟨e,pe,ie⟩,?_⟩
  rintro l ⟨g,pg,_⟩
  apply kind_eq_of_iso (g.symm.trans e)
  rw [← pg,Finset.image_image]
  have eq : (g.symm.trans e) ∘ g = ⇑e := by
    funext v
    simp only [Function.comp_apply,RelIso.trans_apply,RelIso.symm_apply_apply]
  rw [eq,pe]

end EG.Pieces
