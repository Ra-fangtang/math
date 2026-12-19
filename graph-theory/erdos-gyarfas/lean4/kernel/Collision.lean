import Lifting

open SimpleGraph
namespace EG.Voltage

variable {V H : Type*} [AddCommGroup H] [DecidableEq V] {G : SimpleGraph V}
    {a b : ℕ} {u v : H}

/-- Four sheet positions for the two arms. Each occurrence of the second
arm uses the two copies of its connecting path indexed by its endpoints. -/
theorem collision (X : H → V) (inj : Function.Injective X)
    (A R : H → Finset V)
    (ax : ∀ s t, X s ∉ A t) (rx : ∀ s t, X s ∉ R t)
    (aa : ∀ s t, s ≠ t → Disjoint (A s) (A t))
    (rr : ∀ s t, s ≠ t → Disjoint (R s) (R t))
    (ar : ∀ s t, Disjoint (A s) (R t))
    (p : ∀ s, Link G (A s) (X s) (X (s+u)) a)
    (q : ∀ s, Link G (R s ∪ R (s+v)) (X s) (X (s+v)) b)
    (ha : 3 ≤ a) (hu : u ≠ 0) (hv : v ≠ 0) :
    HasSimpleCycleOfLen G (a+b) ∨ HasSimpleCycleOfLen G (2*(a+b)) := by
  have P : Link G (A 0) (X 0) (X u) a := by simpa using p 0
  have Q : Link G (R 0 ∪ R v) (X 0) (X v) b := by simpa using q 0
  have x0 : X 0 ≠ X u := fun h => hu (inj h.symm)
  by_cases uv : u = v
  · subst v
    exact .inl (P.close Q (by simp [ar]) (ax _ _)
      (by simp [rx]) (ax _ _) (by simp [rx]) x0 (by omega))
  by_cases sum : u+v = 0
  · have Q' : Link G (R u ∪ R 0) (X 0) (X u) b := by simpa [sum] using (q u).rev
    exact .inl (P.close Q' (by simp [ar]) (ax _ _)
      (by simp [rx]) (ax _ _) (by simp [rx]) x0 (by omega))
  right
  have Pv : Link G (A v) (X v) (X (u+v)) a := by simpa [add_comm v u] using p v
  have path₁ := P.join (q u) (by simp [ar])
    (ax _ _) (by simp [rx])
  have path₂ := Q.join Pv (by simp [fun s t => (ar s t).symm])
    (by simp [rx]) (ax _ _)
  have us : u ≠ u+v := fun h => hv (add_eq_left.mp h.symm)
  have vs : v ≠ u+v := fun h => hu (add_eq_right.mp h.symm)
  have dis : Disjoint (insert (X u) (A 0 ∪ (R u ∪ R (u+v))))
      (insert (X v) ((R 0 ∪ R v) ∪ A v)) := by
    simp [inj.eq_iff,Ne.symm uv,ax,rx,ar,fun s t => (ar s t).symm,
      aa _ _ hv.symm,rr _ _ hu,rr _ _ uv,rr _ _ sum,rr _ _ vs.symm]
  have cycle := path₁.close path₂ dis
    (by simp [inj.eq_iff,Ne.symm hu,ax,rx]) (by simp [inj.eq_iff,Ne.symm hv,ax,rx])
    (by simp [inj.eq_iff,Ne.symm us,ax,rx]) (by simp [inj.eq_iff,Ne.symm vs,ax,rx])
    (fun h => sum (inj h.symm)) (by omega)
  rwa [show 2*(a+b) = a+b+(b+a) by omega]

end EG.Voltage
