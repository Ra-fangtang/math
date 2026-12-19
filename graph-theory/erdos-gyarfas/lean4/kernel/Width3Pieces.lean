import Reduction
import Links

open SimpleGraph
open scoped Classical

namespace EG
/-- The intervals [lo,hi] and [lo,clean] for the same pair of terminals. -/
structure Band where
  lo : ℕ
  hi : ℕ
  clean : ℕ
  deriving DecidableEq, Repr

structure Row where
  d : ℕ
  e : ℕ
  f : ℕ
  ab : Band
  ac : Band
  bc : Band
  n : ℕ
  deriving DecidableEq, Repr

def Row.flip (r : Row) : Row := ⟨r.d,r.f,r.e,r.ac,r.ab,r.bc,r.n⟩
def Row.swap (r : Row) : Row := ⟨r.e,r.d,r.f,r.ab,r.bc,r.ac,r.n⟩

def s2 : Band := ⟨2,2,2⟩
def t2 : Band := ⟨2,3,3⟩
def t3 : Band := ⟨3,4,3⟩
def u3 : Band := ⟨3,4,4⟩
def S : Row := ⟨1,1,1,s2,s2,s2,1⟩
def Ta : Row := ⟨2,1,1,t2,t2,t3,2⟩
def Tb : Row := ⟨1,2,1,t2,t3,t2,2⟩
def Tc : Row := ⟨1,1,2,t3,t2,t2,2⟩
def U : Row := ⟨1,1,1,u3,u3,u3,3⟩

def xp (t : ℕ) : Band := ⟨2+t,6+t,4+t⟩
def yp (t o : ℕ) : Band := ⟨2+t,6+t,5+t+o⟩
def yt (t o : ℕ) : Band := ⟨3+t,6+t,5+t+o⟩
def zp (t : ℕ) : Band := ⟨5+t,14+t,13+t⟩

def X (i j k : ℕ) : Row :=
  ⟨2-i,2-j,2-k,xp (i+j),xp (i+k),xp (j+k),4+(i+j+k)⟩
def Ya (i j k : ℕ) : Row :=
  ⟨2-i,2-j,2-k,yp (i+j) k,yp (i+k) j,yt (j+k) i,4+(i+j+k)⟩
def Yb (i j k : ℕ) : Row :=
  ⟨2-i,2-j,2-k,yp (i+j) k,yt (i+k) j,yp (j+k) i,4+(i+j+k)⟩
def Yc (i j k : ℕ) : Row :=
  ⟨2-i,2-j,2-k,yt (i+j) k,yp (i+k) j,yp (j+k) i,4+(i+j+k)⟩
def Z (i j k : ℕ) : Row :=
  ⟨2-i,2-j,2-k,zp (i+j),zp (i+k),zp (j+k),12+(i+j+k)⟩

/-- Labelled versions of the boundary profiles. X with zero extensions
only occurs as an intermediate union and is excluded from OK. -/
inductive OK : Row → Prop
| star : OK S
| ta : OK Ta
| tb : OK Tb
| tc : OK Tc
| tri : OK U
| x (i j k : ℕ) : i ≤ 1 → j ≤ 1 → k ≤ 1 → 0 < i+j+k → OK (X i j k)
| ya (i j k : ℕ) : i ≤ 1 → j ≤ 1 → k ≤ 1 → OK (Ya i j k)
| yb (i j k : ℕ) : i ≤ 1 → j ≤ 1 → k ≤ 1 → OK (Yb i j k)
| yc (i j k : ℕ) : i ≤ 1 → j ≤ 1 → k ≤ 1 → OK (Yc i j k)
| z (i j k : ℕ) : i ≤ 1 → j ≤ 1 → k ≤ 1 → OK (Z i j k)

theorem OK.flip {s} (h : OK s) : OK s.flip := by
  cases h with
  | star => exact .star
  | ta => exact .ta
  | tb => exact .tc
  | tc => exact .tb
  | tri => exact .tri
  | x i j k a b c d => simpa [Row.flip,X, Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using OK.x i k j a c b (by omega)
  | ya i j k a b c => simpa [Row.flip,Ya, Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using OK.ya i k j a c b
  | yb i j k a b c => simpa [Row.flip,Yb,Yc, Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using OK.yc i k j a c b
  | yc i j k a b c => simpa [Row.flip,Yb,Yc, Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using OK.yb i k j a c b
  | z i j k a b c => simpa [Row.flip,Z, Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using OK.z i k j a c b

theorem OK.swap {s} (h : OK s) : OK s.swap := by
  cases h with
  | star => exact .star
  | ta => exact .tb
  | tb => exact .ta
  | tc => exact .tc
  | tri => exact .tri
  | x i j k a b c d => simpa [Row.swap,X, Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using OK.x j i k b a c (by omega)
  | ya i j k a b c => simpa [Row.swap,Ya,Yb,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using OK.yb j i k b a c
  | yb i j k a b c => simpa [Row.swap,Ya,Yb,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using OK.ya j i k b a c
  | yc i j k a b c => simpa [Row.swap,Yc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using OK.yc j i k b a c
  | z i j k a b c => simpa [Row.swap,Z,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using OK.z j i k b a c

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}
  {a b c x : V} {s t : Row}

noncomputable def load (G : SimpleGraph V) (I : Finset V) (a : V) :=
  (I.filter (G.Adj a)).card

structure Paths (G : SimpleGraph V) (I : Finset V) (a b c : V) (p : Band) : Prop where
  full : RangeP G (insert c I) a b p.lo p.hi
  clean : RangeP G I a b p.lo p.clean

theorem Paths.rev {p} (h : Paths G I a b c p) : Paths G I b a c p :=
  ⟨h.full.rev,h.clean.rev⟩

structure Model (G : SimpleGraph V) (I : Finset V) (a b c : V) (s : Row) : Prop where
  da : load G I a = s.d
  db : load G I b = s.e
  dc : load G I c = s.f
  ab : Paths G I a b c s.ab
  ac : Paths G I a c b s.ac
  bc : Paths G I b c a s.bc
  size : I.card = s.n

theorem Model.flip (m : Model G I a b c s) : Model G I a c b s.flip :=
  ⟨m.da,m.dc,m.db,m.ac,m.ab,m.bc.rev,m.size⟩

theorem Model.swap (m : Model G I a b c s) : Model G I b a c s.swap :=
  ⟨m.db,m.da,m.dc,m.ab.rev,m.bc,m.ac,m.size⟩

variable [Fintype V]
structure Frame (G : SimpleGraph V) (I : Finset V) (a b c : V) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  bd_eq : bd G I = {a,b,c}

theorem Frame.flip (h : Frame G I a b c) : Frame G I a c b :=
  ⟨h.ac,h.ab,Ne.symm h.bc,by rw [h.bd_eq]; ext; simp; tauto⟩
theorem Frame.swap (h : Frame G I a b c) : Frame G I b a c :=
  ⟨Ne.symm h.ab,h.bc,h.ac,by rw [h.bd_eq]; ext; simp; tauto⟩
theorem Frame.out (h : Frame G I a b c) : a ∉ I :=
  ((mem_bd G).mp (by rw [h.bd_eq]; simp : a ∈ bd G I)).1

def Good (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∃ (a b c : V) (s : Row), Frame G I a b c ∧ OK s ∧ Model G I a b c s

theorem Good.card (h : Good G I) : (bd G I).card = 3 := by
  obtain ⟨a,b,c,_,f,_⟩ := h
  exact Finset.card_eq_three.mpr ⟨a,b,c,f.ab,f.ac,f.bc,f.bd_eq⟩

theorem Good.root (h : Good G I) (hx : x ∈ bd G I) :
    ∃ a b s, Frame G I x a b ∧ OK s ∧ Model G I x a b s := by
  obtain ⟨a,b,c,s,f,o,m⟩ := h
  rw [f.bd_eq] at hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact ⟨_,_,_,f,o,m⟩
  · exact ⟨_,_,_,f.swap,o.swap,m.swap⟩
  · exact ⟨_,_,_,f.flip.swap,o.flip.swap,m.flip.swap⟩
end EG
