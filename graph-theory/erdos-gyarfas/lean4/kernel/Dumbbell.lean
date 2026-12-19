import Collision
open SimpleGraph
namespace EG.Voltage
variable {V H : Type*} [AddCommGroup H] [DecidableEq V] [DecidableEq H]
    {G : SimpleGraph V} {a b d : ℕ} {x y : V} {A B D : Finset V}

def side (B D : Finset V) (g h : V → H) (y : V) (t s : H) : Finset (V × H) :=
  insert (y,s+t) (lane D h s ∪ lane B g (s+t))

theorem side_disjoint (g h : V → H) (yb : y ∉ B) (yd : y ∉ D) (bd : Disjoint B D)
    (t : H) {s r : H} (ne : s ≠ r) :
    Disjoint (side B D g h y t s) (side B D g h y t r) := by
  have ne' : s+t ≠ r+t := fun h => ne (add_right_cancel h)
  simp [side,ne.symm,avoids yb,avoids yd,distinct D h ne,distinct B g ne',
    separate bd,separate bd.symm]

theorem via (α : Assignment G H) {g h : V → H} {t v : H}
    (yb : y ∉ B) (yd : y ∉ D) (bd : Disjoint B D) (nv : v ≠ 0)
    (q : ∀ s, Link (lift α) (lane B g s) (y,s) (y,s+v) b)
    (r : ∀ s, Link (lift α) (lane D h s) (x,s) (y,s+t) d) (s : H) :
    Link (lift α) (side B D g h y t s ∪ side B D g h y t (s+v)) (x,s) (x,s+v) (d+b+d) := by
  have f := (r s).join (q (s+t)) (separate bd.symm ..) (avoids yd _ _ _) (avoids yb _ _ _)
  rw [show s+t+v = s+v+t by rw [add_assoc, add_comm t v,← add_assoc]] at f
  have ne : s ≠ s+v := fun e => nv (add_eq_left.mp e.symm)
  have left : Link (lift α) (side B D g h y t s) (x,s) (y,s+v+t) (d+b) := f
  have mid : (y,s+v+t) ∉ side B D g h y t s := by
    simp [side,avoids yd,avoids yb,nv]
  have both := left.join (r (s+v)).rev
    (show Disjoint (side B D g h y t s) (lane D h (s+v)) by
      simp [side,avoids yd,distinct D h ne,separate bd])
    mid (avoids yd _ _ _)
  apply both.mono
  intro u hu
  simp only [side,Finset.mem_insert,Finset.mem_union] at hu ⊢
  tauto

/-- A dumbbell in a simple graph. A, B, D are the three interior sets.
Both endpoints are outside all three sets. Chords are allowed. -/
structure Dumbbell (G : SimpleGraph V) (x y : V) (A B D : Finset V) (a b d : ℕ) : Prop where
  left : Link G A x x a
  right : Link G B y y b
  bridge : Link G D x y d
  left_len : 3 ≤ a
  right_len : 3 ≤ b
  bridge_len : 1 ≤ d
  xy : x ≠ y
  xa : x ∉ A
  xb : x ∉ B
  xd : x ∉ D
  ya : y ∉ A
  yb : y ∉ B
  yd : y ∉ D
  ab : Disjoint A B
  ad : Disjoint A D
  bd : Disjoint B D

theorem dumbbell (α : Assignment G H) (P : Dumbbell G x y A B D a b d) :
    HasSimpleCycleOfLen (lift α) a ∨ HasSimpleCycleOfLen (lift α) b ∨
    HasSimpleCycleOfLen (lift α) (a+b+2*d) ∨
    HasSimpleCycleOfLen (lift α) (2*(a+b+2*d)) := by
  obtain ⟨u,f,p⟩ := lift_link α P.left
  obtain ⟨v,g,q⟩ := lift_link α P.right
  obtain ⟨t,h,r⟩ := lift_link α P.bridge
  by_cases hu : u = 0
  · have l := p 0
    rw [hu,zero_add] at l
    exact .inl (loop_cycle l (avoids P.xa _ _ _) P.left_len)
  right
  by_cases hv : v = 0
  · have l := q 0
    rw [hv,zero_add] at l
    exact .inl (loop_cycle l (avoids P.yb _ _ _) P.right_len)
  right
  rw [show a+b+2*d = a+(d+b+d) by omega]
  refine collision (fun s => (x,s)) (fun _ _ e => (Prod.mk.inj e).2)
    (lane A f) (side B D g h y t) ?_ ?_ ?_ ?_ ?_
    p (via α P.yb P.yd P.bd hv q r) P.left_len hu hv
  · exact fun _ _ => avoids P.xa _ _ _
  · intro s z; simp [side,P.xy,avoids P.xb,avoids P.xd]
  · exact fun _ _ ne => distinct A f ne
  · exact fun _ _ ne => side_disjoint g h P.yb P.yd P.bd t ne
  · intro s z; simp [side,avoids P.ya,separate P.ab,separate P.ad]

end EG.Voltage
