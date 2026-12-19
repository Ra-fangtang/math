import Links
open SimpleGraph
namespace EG.Cert
variable {n k : ℕ} {V : Type*} {G : SimpleGraph V}

/-- A decreasing rank gives explicit paths to a common root. -/
theorem connected (r : V) (rank : V → ℕ)
    (step : ∀ v, v ≠ r → ∃ w, G.Adj v w ∧ rank w < rank v) : G.Connected := by
  have h : ∀ v, G.Reachable v r := by
    intro v
    induction v using WellFounded.induction (measure rank).wf with
    | h v ih =>
      by_cases e : v = r
      · exact e ▸ Reachable.refl v
      obtain ⟨w,a,l⟩ := step v e
      exact a.reachable.trans (ih w l)
  exact (connected_iff G).mpr ⟨fun v w => (h v).trans (h w).symm,⟨r⟩⟩

abbrev Idx (n : ℕ) := Fin (n + 1)
def parentTree (p : Idx n → Idx n) := fromRel fun i j => p i = j

theorem parentAdj {p : Idx n → Idx n} {i} (lt : i < p i) :
    (parentTree p).Adj i (p i) := (fromRel_adj ..).mpr ⟨lt.ne,.inl rfl⟩

theorem smaller {i j : Idx n} (h : i < j) : n - j.val < n - i.val := by
  have l : i.val < j.val := h
  have := j.isLt
  omega

theorem tree {p : Idx n → Idx n}
    (up : ∀ i, i = Fin.last n ∨ i < p i) (root : p (Fin.last n) = Fin.last n) :
    (parentTree p).IsTree := by
  have c : (parentTree p).Connected := by
    apply connected (Fin.last n) (fun v => n - v.val)
    intro v h
    have hv := (up v).resolve_left h
    exact ⟨p v,parentAdj hv,smaller hv⟩
  let edge : Idx n → Sym2 (Idx n) := fun i => s(i,p i)
  have adj : ∀ i : Fin n, edge i.castSucc ∈ (parentTree p).edgeSet :=
    fun i => parentAdj ((up i.castSucc).resolve_left i.castSucc_lt_last.ne)
  let f : Fin n → (parentTree p).edgeSet := fun i => ⟨edge i.castSucc,adj i⟩
  have onto : Function.Surjective f := by
    have lift : ∀ i : Idx n, i ≠ p i → ∃ a : Fin n, edge a.castSucc = s(i,p i) := by
      intro i ne
      have h : i ≠ Fin.last n := by rintro rfl; exact ne root.symm
      exact ⟨⟨i.val,by have u : i.val ≠ n := fun e => h (Fin.ext e); have := i.isLt; omega⟩,rfl⟩
    rintro ⟨e,h⟩
    induction e using Sym2.inductionOn with
    | mk i j =>
      rw [mem_edgeSet,parentTree,fromRel_adj] at h
      obtain ⟨ne,h|h⟩ := h
      · subst j
        obtain ⟨a,eq⟩ := lift i ne
        exact ⟨a,Subtype.ext eq⟩
      · subst i
        obtain ⟨a,eq⟩ := lift j ne.symm
        exact ⟨a,Subtype.ext (eq.trans (Sym2.eq_iff.mpr (.inr ⟨rfl,rfl⟩)))⟩
  have low := c.card_vert_le_card_edgeSet_add_one
  have hi := Nat.card_le_card_of_surjective f onto
  rw [Nat.card_fin] at low hi
  exact isTree_iff_connected_and_card.mpr ⟨c,by rw [Nat.card_fin]; omega⟩

/-- An elimination certificate consists of bags and their attachment indices.
Each nonfinal occurrence of v propagates one step closer to its own bag. -/
theorem width [DecidableEq V] (p : Idx n → Idx n) (pos : V → Idx n)
    (bags : Idx n → List V)
    (up : ∀ i, i = Fin.last n ∨ i < p i)
    (root : p (Fin.last n) = Fin.last n)
    (cover : ∀ v, v ∈ bags (pos v))
    (edge : ∀ u v, G.Adj u v → v ∈ bags (pos u) ∨ u ∈ bags (pos v))
    (run : ∀ i, ∀ v ∈ bags i, i = pos v ∨ i < p i ∧ v ∈ bags (p i))
    (size : ∀ i, (bags i).length ≤ k + 1) : HasTreewidthLe G k := by
  refine ⟨{ Node := Idx n, tree := parentTree p, isTree := tree up root,
            bag := fun i => (bags i).toFinset
            cover := fun v => ⟨pos v,List.mem_toFinset.mpr (cover v)⟩
            edge := ?_
            occurrence := ?_ },?_⟩
  · intro u v e
    rcases edge u v e with h|h
    · exact ⟨pos u,List.mem_toFinset.mpr (cover u),List.mem_toFinset.mpr h⟩
    · exact ⟨pos v,List.mem_toFinset.mpr h,List.mem_toFinset.mpr (cover v)⟩
  · intro v
    apply connected ⟨pos v,List.mem_toFinset.mpr (cover v)⟩ (fun i => n - i.val.val)
    rintro ⟨i,hi⟩ ne
    rcases run i v (List.mem_toFinset.mp hi) with h|⟨h,m⟩
    · exact (ne (Subtype.ext h)).elim
    exact ⟨⟨p i,List.mem_toFinset.mpr m⟩,induce_adj.mpr (parentAdj h),smaller h⟩
  · intro t
    exact (List.toFinset_card_le (l := bags t)).trans (size t)

def graph (nb : V → List V)
    (recip : ∀ u, ∀ v ∈ nb u, u ∈ nb v)
    (loop : ∀ u, u ∉ nb u) : SimpleGraph V :=
  ⟨fun u v => v ∈ nb u,⟨fun u v h => recip u v h⟩,⟨loop⟩⟩

open scoped Classical in
theorem regular [Fintype V] [DecidableEq V] (nb : V → List V)
    (edge : ∀ u v, G.Adj u v ↔ v ∈ nb u)
    (h : ∀ v, (nb v).Nodup ∧ (nb v).length = k) : ∀ v, G.degree v = k := by
  intro v
  have eq : G.neighborFinset v = (nb v).toFinset := by ext w; simp [edge]
  rw [← G.card_neighborFinset_eq_degree,eq,List.toFinset_card_of_nodup (h v).1,(h v).2]

end EG.Cert
