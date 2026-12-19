import PortDistance
open SimpleGraph
namespace EG.Cert
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {a : Fin n}

def allEdges (nb : Fin n → List (Fin n)) (check : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).all fun u => (nb u).all (check u)

theorem onEdge {nb : Fin n → List (Fin n)} {test}
    (h : allEdges nb test = true) (u v : Fin n) (e : v ∈ nb u) : test u v = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h u (List.mem_finRange _)) v e

def labelsOK (nb : Fin n → List (Fin n)) (colour next : Fin n → ℕ)
    (k : ℕ) (D : Fin n → Fin n → Fin n → ℕ) : Bool :=
  allEdges nb fun u v =>
    decide (v ≤ u) || decide (colour u ≠ colour v) || decide (next u = next v) ||
    (decide (k ≤ gap (D u v u) (D u v v)) &&
      allEdges nb fun i j =>
        decide (j ≤ i) || decide (colour i ≠ colour j) || (decide (i = u) && decide (j = v)) ||
        decide (gap (D u v i) (D u v j) ≤ 1))

theorem certified {nb : Fin n → List (Fin n)}
    (edge : ∀ u v, G.Adj u v ↔ v ∈ nb u)
    {colour next : Fin n → ℕ} {p : G.Walk a a}
    (cycle : p.IsCycle) (safe : Stays colour p) (short : p.length ≤ k)
    (D : Fin n → Fin n → Fin n → ℕ)
    (check : labelsOK nb colour next k D = true) : Stays next p := by
  refine refine_classes edge cycle safe short D ?_
  intro u v e lt same diff
  have h := onEdge check u v e
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,not_le.mpr lt,same,
    ne_eq,not_true_eq_false,diff,false_or] at h
  refine ⟨h.1,?_⟩
  intro i j adj low col n
  have l := onEdge h.2 i j adj
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,not_le.mpr low,col,
    not_true_eq_false,false_or] at l
  exact l.resolve_left (fun t => n.elim (fun z => z t.1) (fun z => z t.2))

end EG.Cert
