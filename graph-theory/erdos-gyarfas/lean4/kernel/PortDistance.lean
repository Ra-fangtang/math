import Certificate
open SimpleGraph
namespace EG.Cert

variable {V : Type*} {G : SimpleGraph V} {a b x y : V} {k : ℕ}

/-- Every edge in the walk stays in its class. -/
def Stays (colour : V → ℕ) (p : G.Walk a b) : Prop :=
  ∀ u v, s(u,v) ∈ p.edges → colour u = colour v

def gap (a b : ℕ) := (a-b) + (b-a)

/-- A distance label for one exceptional undirected edge. -/
def MetricWitness (G : SimpleGraph V) (colour : V → ℕ)
    (x y : V) (k : ℕ) (d : V → ℕ) : Prop :=
  k ≤ gap (d x) (d y) ∧ ∀ u v, G.Adj u v → colour u = colour v →
    s(u,v) ≠ s(x,y) → gap (d u) (d v) ≤ 1

theorem jump {colour : V → ℕ} {d : V → ℕ}
    (hw : MetricWitness G colour x y k d)
    (p : G.Walk a b) (nd : p.edges.Nodup) (safe : Stays colour p) :
    (s(x,y) ∉ p.edges → gap (d a) (d b) ≤ p.length) ∧
    (s(x,y) ∈ p.edges → k+1 ≤ p.length + gap (d a) (d b)) := by
  induction p with
  | nil => simp [gap]
  | @cons a u b e p ih =>
    rw [Walk.edges_cons,List.nodup_cons] at nd
    have sub : Stays colour p := fun i j h => safe i j (by simp [h])
    obtain ⟨lo,hi⟩ := ih nd.2 sub
    have same := safe a u (by simp)
    rw [Walk.edges_cons,Walk.length_cons,List.mem_cons]
    by_cases eq : s(a,u) = s(x,y)
    · rw [eq] at nd
      have small := lo nd.1
      have big := hw.1
      refine ⟨fun h => (h (.inl eq.symm)).elim,fun _ => ?_⟩
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        unfold gap at * <;> omega
    · have h := hw.2 a u e same eq
      constructor
      · intro hn
        have l := lo fun he => hn (.inr he)
        unfold gap at *
        omega
      · intro hm
        have l := hi (hm.resolve_left (Ne.symm eq))
        unfold gap at *
        omega

theorem narrow {colour next : V → ℕ} {p : G.Walk a a}
    (cycle : p.IsCycle) (safe : Stays colour p) (short : p.length ≤ k)
    (cert : ∀ u v, G.Adj u v → colour u = colour v → next u ≠ next v →
      ∃ d, MetricWitness G colour u v k d) : Stays next p := by
  intro u v h
  by_contra ne
  obtain ⟨d,hw⟩ := cert u v (p.adj_of_mem_edges h) (safe u v h) ne
  have nd := ((Walk.isCycle_def p).mp cycle).1.edges_nodup
  have H := (jump hw p nd safe).2 h
  simp [gap] at H
  omega

theorem constant_on {colour : V → ℕ} (p : G.Walk a b) (h : Stays colour p) :
    ∀ v ∈ p.support, colour v = colour a := by
  induction p with
  | nil => simp
  | @cons a u b e p ih =>
    have t := h a u (by simp)
    have s := ih (fun i j hv => h i j (by simp [hv]))
    rw [Walk.support_cons,List.forall_mem_cons]
    exact ⟨rfl,fun v hv => (s v hv).trans t.symm⟩

theorem small {colour : V → ℕ} {p : G.Walk a a} (cy : p.IsCycle) (h : Stays colour p)
    (labels : V → Fin k) (inj : ∀ u v, colour u = colour v → labels u = labels v → u = v) :
    p.length ≤ k := by
  have H : ∀ v ∈ p.support.tail, colour v = colour a :=
    fun v hv => constant_on p h _ (List.mem_of_mem_tail hv)
  have nd := List.Nodup.map_on
    (f := labels) (fun u hu v hv => inj u v ((H u hu).trans (H v hv).symm)) cy.support_nodup
  simpa [Walk.length_support] using nd.length_le_card


theorem refine_classes [LinearOrder V] {nb : V → List V}
    (edge : ∀ u v, G.Adj u v ↔ v ∈ nb u)
    {colour next : V → ℕ} {p : G.Walk a a}
    (cycle : p.IsCycle) (safe : Stays colour p) (short : p.length ≤ k)
    (D : V → V → V → ℕ)
    (check : ∀ u, ∀ v ∈ nb u, u < v → colour u = colour v → next u ≠ next v →
      k ≤ gap (D u v u) (D u v v) ∧
      ∀ i, ∀ j ∈ nb i, i < j → colour i = colour j → (i ≠ u ∨ j ≠ v) →
        gap (D u v i) (D u v j) ≤ 1) : Stays next p := by
  have ordered : ∀ u v, G.Adj u v → u < v → colour u = colour v → next u ≠ next v →
      ∃ d, MetricWitness G colour u v k d := by
    intro u v e lt h ne
    obtain ⟨l,t⟩ := check u v ((edge ..).mp e) lt h ne
    refine ⟨D u v,l,?_⟩
    intro i j ij c bad
    rcases lt_or_gt_of_ne ij.ne with le|le
    · exact t i j ((edge ..).mp ij) le c (by simp only [ne_eq,Sym2.eq_iff] at bad ⊢; tauto)
    · rw [show gap (D u v i) (D u v j) = gap (D u v j) (D u v i) by unfold gap; omega]
      exact t j i ((edge ..).mp ij.symm) le c.symm (by simp only [ne_eq,Sym2.eq_iff] at bad ⊢; tauto)
  apply narrow cycle safe short
  intro u v e h ne
  rcases lt_or_gt_of_ne e.ne with lt|lt
  · exact ordered u v e lt h ne
  · obtain ⟨d,l,r⟩ := ordered v u e.symm lt h.symm (Ne.symm ne)
    refine ⟨d,by unfold gap at *; omega,?_⟩
    intro i j a b bad
    apply r i j a b
    rwa [show s(v,u) = s(u,v) from Sym2.eq_iff.mpr (.inr ⟨rfl,rfl⟩)]

theorem class_limit {colour : V → ℕ} {p : G.Walk a a} (cy : p.IsCycle) (h : Stays colour p)
    (labels : V → Fin k) (back : ℕ → Fin k → V)
    (correct : ∀ v, back (colour v) (labels v) = v) : p.length ≤ k :=
  small cy h labels fun u v same lab =>
    (correct u).symm.trans (by rw [same,lab,correct])

end EG.Cert
