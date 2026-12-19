import IsoEdges
open SimpleGraph
open scoped Classical
namespace EG.Pieces
variable {V : Type*} [DecidableEq V]

variable {E : Edges V} {a b c x : V} {i j k : ℕ}

def tri (a b c : V) := line a b ∪ line b c ∪ line c a
def star (a b c u : V) := line a u ∪ line b u ∪ line c u
def tee (h a b u v : V) := tri h u v ∪ line a u ∪ line b v
def triple (a b c u v w : V) := tri u v w ∪ line a u ∪ line b v ∪ line c w
def doubleTri (p q r a b u v : V) :=
  tri a u q ∪ tri b v r ∪ line p a ∪ line p b ∪ line u v

abbrev Seed (V : Type*) := Edges V → V → V → V → Prop

def SX : Seed V := fun E a b c =>
  ∃ u v w h, E = triple a b c u v w ∪ star a b c h

def SY : Seed V := fun E a b c =>
  ∃ u v w h, E = doubleTri a b c u v w h

def SZ : Seed V := fun E z p q =>
  ∃ l r l' r' M N, SY M p l r ∧ SY N q l' r' ∧
    E = M ∪ N ∪ line l l' ∪ line r z ∪ line z r'

def extra (i : ℕ) (a u : V) : Edges V := if i = 0 then ∅ else line a u

/-- An extended endpoint keeps its new leaf as terminal. A zero bit identifies
the terminal with its original vertex. Distinctness will follow from the order
of the graph and surjectivity, so no step silently assumes it. -/
def Extended (B : Seed V) (i j k : ℕ) (E : Edges V) (a b c : V) : Prop :=
  ∃ u v w M, B M u v w ∧ (i = 0 → u = a) ∧ (j = 0 → v = b) ∧ (k = 0 → w = c) ∧
    E = M ∪ extra i a u ∪ extra j b v ∪ extra k c w

macro "edge_nf" : tactic => `(tactic|
  (simp only [star,tee,triple,doubleTri,tri,extra,ite_true,one_ne_zero,ite_false,
    Finset.union_empty,Finset.empty_union,line_symm] <;> ac_rfl))

theorem Extended.flip {B : Seed V}
    (sym : ∀ M u v w, B M u v w → B M u w v) (e : Extended B i j k E a b c) :
    Extended B i k j E a c b := by
  obtain ⟨u,v,w,M,h,l,m,n,rfl⟩ := e
  exact ⟨u,w,v,M,sym _ _ _ _ h,l,n,m,by ac_rfl⟩

theorem Extended.swapX (e : Extended SX i j k E a b c) :
    Extended SX j i k E b a c := by
  obtain ⟨u,v,w,M,⟨p,q,r,h,rfl⟩,l,m,n,rfl⟩ := e
  exact ⟨v,u,w,_,⟨q,p,r,h,rfl⟩,m,l,n,by edge_nf⟩

theorem SX_flip (M : Edges V) (a b c : V) (h : SX M a b c) : SX M a c b := by
  obtain ⟨p,q,r,y,rfl⟩ := h
  exact ⟨p,r,q,y,by edge_nf⟩
theorem SY_flip (M : Edges V) (a b c : V) (h : SY M a b c) : SY M a c b := by
  obtain ⟨p,q,r,y,rfl⟩ := h
  exact ⟨q,p,y,r,by edge_nf⟩
theorem SZ_flip (M : Edges V) (a b c : V) (h : SZ M a b c) : SZ M a c b := by
  obtain ⟨l,r,u,v,L,R,p,q,rfl⟩ := h
  exact ⟨u,v,l,r,R,L,q,p,by edge_nf⟩

theorem Extended.first {B : Seed V} (e : Extended B 0 j k E x b c) (a : V) :
    Extended B 1 j k (E ∪ line x a) a b c := by
  obtain ⟨u,v,w,M,h,l,m,n,rfl⟩ := e
  exact ⟨x,v,w,M,by rwa [← l rfl],by simp,m,n,by edge_nf⟩

theorem Extended.second {B : Seed V} (e : Extended B i 0 k E a x c) (b : V) :
    Extended B i 1 k (E ∪ line x b) a b c := by
  obtain ⟨u,v,w,M,h,l,m,n,rfl⟩ := e
  exact ⟨u,x,w,M,by rwa [← m rfl],l,by simp,n,by edge_nf⟩

theorem Extended.third {B : Seed V} (e : Extended B i j 0 E a b x) (c : V) :
    Extended B i j 1 (E ∪ line x c) a b c := by
  obtain ⟨u,v,w,M,h,l,m,n,rfl⟩ := e
  exact ⟨u,v,x,M,by rwa [← n rfl],l,m,by simp,by edge_nf⟩

/-- Ordered roles are retained even when two distinct roles have the same
path guarantees. In particular, Za, Zb, Zc remember the location of z. -/
inductive Layout (E : Edges V) (a b c : V) : Row → Prop
| starG (u : V) (h : E = star a b c u) : Layout E a b c S
| ta (u v : V) (h : E = tee a b c u v) : Layout E a b c Ta
| tb (u v : V) (h : E = tee b a c u v) : Layout E a b c Tb
| tc (u v : V) (h : E = tee c a b u v) : Layout E a b c Tc
| triG (u v w : V) (h : E = triple a b c u v w) : Layout E a b c U
| Xg {i j k : ℕ} : i ≤ 1 → j ≤ 1 → k ≤ 1 → Extended SX i j k E a b c → Layout E a b c (X i j k)
| ya {i j k : ℕ} : i ≤ 1 → j ≤ 1 → k ≤ 1 → Extended SY i j k E a b c → Layout E a b c (Ya i j k)
| yb {i j k : ℕ} : i ≤ 1 → j ≤ 1 → k ≤ 1 → Extended SY j i k E b a c → Layout E a b c (Yb i j k)
| yc {i j k : ℕ} : i ≤ 1 → j ≤ 1 → k ≤ 1 → Extended SY k i j E c a b → Layout E a b c (Yc i j k)
| za {i j k : ℕ} : i ≤ 1 → j ≤ 1 → k ≤ 1 → Extended SZ i j k E a b c → Layout E a b c (Z i j k)
| zb {i j k : ℕ} : i ≤ 1 → j ≤ 1 → k ≤ 1 → Extended SZ j i k E b a c → Layout E a b c (Z i j k)
| zc {i j k : ℕ} : i ≤ 1 → j ≤ 1 → k ≤ 1 → Extended SZ k i j E c a b → Layout E a b c (Z i j k)

variable {s : Row}

macro "role_eq" : tactic => `(tactic|
  simp only [Row.flip,Row.swap,X,Ya,Yb,Yc,Z,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm])

theorem Layout.flip (h : Layout E a b c s) : Layout E a c b s.flip := by
  cases h with
  | starG u e => exact .starG u (by rw [e]; edge_nf)
  | ta u v e => exact .ta v u (by rw [e]; edge_nf)
  | tb u v e => exact .tc u v e
  | tc u v e => exact .tb u v e
  | triG u v w e => exact .triG u w v (by rw [e]; edge_nf)
  | @Xg i j k p q r e => rw [show (X i j k).flip = X i k j by role_eq]; exact .Xg p r q (e.flip SX_flip)
  | @ya i j k p q r e => rw [show (Ya i j k).flip = Ya i k j by role_eq]; exact .ya p r q (e.flip SY_flip)
  | @yb i j k p q r e => rw [show (Yb i j k).flip = Yc i k j by role_eq]; exact .yc p r q e
  | @yc i j k p q r e => rw [show (Yc i j k).flip = Yb i k j by role_eq]; exact .yb p r q e
  | @za i j k p q r e => rw [show (Z i j k).flip = Z i k j by role_eq]; exact .za p r q (e.flip SZ_flip)
  | @zb i j k p q r e => rw [show (Z i j k).flip = Z i k j by role_eq]; exact .zc p r q e
  | @zc i j k p q r e => rw [show (Z i j k).flip = Z i k j by role_eq]; exact .zb p r q e

theorem Layout.swap (h : Layout E a b c s) : Layout E b a c s.swap := by
  cases h with
  | starG u e => exact .starG u (by rw [e]; edge_nf)
  | ta u v e => exact .tb u v e
  | tb u v e => exact .ta u v e
  | tc u v e => exact .tc v u (by rw [e]; edge_nf)
  | triG u v w e => exact .triG v u w (by rw [e]; edge_nf)
  | @Xg i j k p q r e => rw [show (X i j k).swap = X j i k by role_eq]; exact .Xg q p r e.swapX
  | @ya i j k p q r e => rw [show (Ya i j k).swap = Yb j i k by role_eq]; exact .yb q p r e
  | @yb i j k p q r e => rw [show (Yb i j k).swap = Ya j i k by role_eq]; exact .ya q p r e
  | @yc i j k p q r e => rw [show (Yc i j k).swap = Yc j i k by role_eq]; exact .yc q p r (e.flip SY_flip)
  | @za i j k p q r e => rw [show (Z i j k).swap = Z j i k by role_eq]; exact .zb q p r e
  | @zb i j k p q r e => rw [show (Z i j k).swap = Z j i k by role_eq]; exact .za q p r e
  | @zc i j k p q r e => rw [show (Z i j k).swap = Z j i k by role_eq]; exact .zc q p r (e.flip SZ_flip)

end EG.Pieces
