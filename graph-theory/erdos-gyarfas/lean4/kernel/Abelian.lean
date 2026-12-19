import Rings
open SimpleGraph
namespace EG.Voltage

variable {V U H : Type*} [DecidableEq V] {G : SimpleGraph V} {Q : SimpleGraph U}
    {L : ℕ}

/-- Each incident edge of Q is assigned to one vertex on the corresponding
ring. The conclusion also holds when G contains additional vertices or edges. -/
structure Replacement (Q : SimpleGraph U) (G : SimpleGraph V) (L : ℕ) where
  R : U → Finset V
  ring : ∀ i, Ring G (R i) L
  apart : ∀ i j, i ≠ j → Disjoint (R i) (R j)
  port : ∀ i, Q.neighborSet i ≃ ↥(R i)
  link : ∀ i j (e : Q.Adj i j),
    G.Adj (port i ⟨j,e⟩).val (port j ⟨i,e.symm⟩).val

theorem Replacement.configuration [Nonempty U] (P : Replacement Q G L) (four : 4 ≤ L) :
    ∃ x y A B D, Dumbbell G x y A B D L L L := by
  obtain ⟨i⟩ := ‹Nonempty U›
  obtain ⟨a,b,D,ha,hb,ab,sub,ao,bo,path⟩ := (P.ring i).arc four
  let j := (P.port i).symm ⟨a,ha⟩
  let k := (P.port i).symm ⟨b,hb⟩
  have ej : Q.Adj i j.val := j.property
  have ek : Q.Adj i k.val := k.property
  have jk : j.val ≠ k.val := by
    intro e
    exact ab (congrArg Subtype.val ((P.port i).symm.injective (Subtype.ext e)))
  let x := P.port j.val ⟨i,ej.symm⟩
  let y := P.port k.val ⟨i,ek.symm⟩
  have ax : G.Adj a x.val := by
    have h : G.Adj (P.port i j).val x.val := P.link i j.val ej
    simpa only [j,Equiv.apply_symm_apply] using h
  have by' : G.Adj b y.val := by
    have h : G.Adj (P.port i k).val y.val := P.link i k.val ek
    simpa only [k,Equiv.apply_symm_apply] using h
  have br := extend_arc ax by' ha hb ab sub ao bo path four
  have ij := P.apart _ _ ej.ne
  have ik := P.apart _ _ ek.ne
  have sep := P.apart _ _ jk
  have xb : x.val ∉ P.R k.val := fun hx => Finset.disjoint_left.mp sep x.property hx
  have ya : y.val ∉ P.R j.val := fun hy => Finset.disjoint_left.mp sep hy y.property
  have xy : x.val ≠ y.val := fun h => xb (h.symm ▸ y.property)
  refine ⟨x.val,y.val,(P.R j.val).erase x.val,(P.R k.val).erase y.val,P.R i,
    (P.ring _).atVertex x.property,(P.ring _).atVertex y.property,br,by omega,by omega,
    by omega,xy,Finset.notMem_erase _ _,fun h => xb (Finset.mem_of_mem_erase h),
    fun h => Finset.disjoint_left.mp ij h x.property,
    fun h => ya (Finset.mem_of_mem_erase h),Finset.notMem_erase _ _,
    fun h => Finset.disjoint_left.mp ik h y.property,?_,?_,?_⟩
  · exact sep.mono (Finset.erase_subset ..) (Finset.erase_subset ..)
  · exact ij.symm.mono_left (Finset.erase_subset ..)
  · exact ik.symm.mono_left (Finset.erase_subset ..)

variable [AddCommGroup H]
open scoped Classical

theorem upper [Nonempty U] (P : Replacement Q G L) (four : 4 ≤ L) (α : Assignment G H) :
    HasSimpleCycleOfLen (lift α) L ∨ HasSimpleCycleOfLen (lift α) (4*L) ∨
    HasSimpleCycleOfLen (lift α) (8*L) := by
  obtain ⟨x,y,A,B,D,p⟩ := P.configuration four
  have h := dumbbell α p
  rw [show L+L+2*L = 4*L by omega,show 2*(4*L) = 8*L by omega] at h
  exact h.elim Or.inl id

theorem theorem_C [Nonempty U] {r : ℕ} (hr : 2 ≤ r)
    (P : Replacement Q G (2^r)) (α : Assignment G H) :
    HasSimpleCycleOfLen (lift α) (2^r) ∨ HasSimpleCycleOfLen (lift α) (4*2^r) ∨
    HasSimpleCycleOfLen (lift α) (8*2^r) := by
  have h : 2^2 ≤ (2:ℕ)^r := Nat.pow_le_pow_right (by decide) hr
  exact upper P h α

end EG.Voltage
