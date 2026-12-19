import Links
import Mathlib.Algebra.Group.Basic
open SimpleGraph
namespace EG.Voltage

variable {V H : Type*} [AddCommGroup H] {G : SimpleGraph V} {a b : V}
    {I J : Finset V} {n : ℕ}

structure Assignment (G : SimpleGraph V) (H : Type*) [AddCommGroup H] where
  val : V → V → H
  reverse : ∀ {x y}, G.Adj x y → val y x = -val x y

def lift (α : Assignment G H) : SimpleGraph (V × H) where
  Adj u v := G.Adj u.1 v.1 ∧ v.2 = u.2 + α.val u.1 v.1
  symm := by
    refine ⟨fun u v h => ⟨h.1.symm,?_⟩⟩
    rw [α.reverse h.1,h.2,add_neg_cancel_right]
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem loop_cycle (p : Link G I a a n) (ha : a ∉ I) (long : 3 ≤ n) :
    HasSimpleCycleOfLen G n := by
  obtain ⟨L,c,d,s,l⟩ := p
  exact chain_cycle c (List.nodup_cons.mpr ⟨fun h => ha (s a h),d⟩) l long

variable [DecidableEq V] [DecidableEq H]

/-- The sheet over each interior vertex is a translate of its fixed prefix sum. -/
def lane (I : Finset V) (f : V → H) (s : H) := I.image (fun v => (v,s+f v))

theorem avoids {v : V} (h : v ∉ I) (f : V → H) (s t : H) : (v,t) ∉ lane I f s := by
  simp [lane,h]

theorem separate (h : Disjoint I J) (f g : V → H) (s t : H) :
    Disjoint (lane I f s) (lane J g t) := by
  rw [Finset.disjoint_left]
  intro u a b
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp a
  obtain ⟨w,hw,e⟩ := Finset.mem_image.mp b
  have : w = v := congrArg Prod.fst e
  exact Finset.disjoint_left.mp h hv (this ▸ hw)

theorem distinct (I : Finset V) (f : V → H) {s t : H} (h : s ≠ t) :
    Disjoint (lane I f s) (lane I f t) := by
  rw [Finset.disjoint_left]
  intro u a b
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp a
  obtain ⟨w,_,e⟩ := Finset.mem_image.mp b
  obtain ⟨rfl,eq⟩ := Prod.mk.inj e
  exact h (add_right_cancel eq.symm)

theorem lift_link (α : Assignment G H) (p : Link G I a b n) :
    ∃ (u : H) (f : V → H), ∀ s : H,
      Link (lift α) (lane I f s) (a,s) (b,s+u) n := by
  obtain ⟨L,ch,nd,sub,rfl⟩ := p
  induction L generalizing a I with
  | nil =>
    have e : G.Adj a b := by simpa using ch
    refine ⟨α.val a b,fun _ => 0,fun s => ?_⟩
    have j : (lift α).Adj (a,s) (b,s+α.val a b) := ⟨e,rfl⟩
    exact ((edge j) 1 le_rfl le_rfl).mono (Finset.empty_subset _)
  | cons v vs ih =>
    obtain ⟨e,ch'⟩ := List.isChain_cons_cons.mp ch
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    have old : ∀ w ∈ vs, w ∈ I.erase v := by
      intro w hw
      exact Finset.mem_erase.mpr ⟨fun f => fresh (f ▸ hw),sub w (List.mem_cons_of_mem _ hw)⟩
    obtain ⟨u,f,t⟩ := ih (I := I.erase v) ch' nd' old
    let z := α.val a v
    refine ⟨z+u,fun w => if w = v then z else z + f w,fun s => ?_⟩
    have ev : (lift α).Adj (a,s) (v,s+z) := ⟨e,rfl⟩
    have step := ((edge ev) 1 le_rfl le_rfl).join (t (s+z)) (by simp) (by simp)
      (avoids (Finset.notMem_erase v I) f _ _)
    rw [add_assoc s z u, Nat.add_comm 1] at step
    refine step.mono ?_
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|h
    · exact Finset.mem_image.mpr ⟨v,sub v (by simp),by simp⟩
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (Finset.mem_union.mp h |>.resolve_left (by simp))
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hx
      exact Finset.mem_image.mpr ⟨x,mem,by simp [ne,add_assoc]⟩
end EG.Voltage
