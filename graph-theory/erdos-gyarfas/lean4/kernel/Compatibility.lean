import Intervals
open SimpleGraph
namespace EG

def Strong (s : Row) := s = S ∨ s = Ta ∨ s = Tb
def Weak (s : Row) := s = Tc ∨ s = U
def PartialY (s : Row) := ∃ k, k ≤ 1 ∧ (s = Yc 1 0 k ∨ s = Yc 0 1 k)
def DoubleY (s : Row) := ∃ k, k ≤ 1 ∧ s = Yc 1 1 k
def Eligible (s : Row) := Strong s ∨ Weak s ∨ PartialY s ∨ DoubleY s
def Small (s : Row) := Strong s ∨ Weak s

variable {s t r : Row}

macro "rowsimp" : tactic => `(tactic|
  simp only [S,Ta,Tb,Tc,U,X,Ya,Yb,Yc,Z,s2,t2,t3,u3,xp,yp,yt,zp,Row.flip,
    Band.mk.injEq, Row.mk.injEq, Apart, Avoid, Clear] at *)

theorem OK.bounds (hs : OK s) :
    s.ab.lo ≤ s.ab.clean ∧ s.ab.clean ≤ s.ab.hi ∧
    1 ≤ s.d ∧ s.d ≤ 2 ∧
    (s = S ∨ (s.ab.lo ≤ 3 ∧ 3 ≤ s.ab.hi) ∨ (s.ab.lo ≤ 7 ∧ 7 ≤ s.ab.hi)) := by
  cases hs <;> first | (exact ⟨by decide, by decide, by decide, by decide, Or.inl rfl⟩) | (refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> rowsimp <;> omega)

set_option maxHeartbeats 6000000 in
theorem equal_cases (hs : OK s) (ht : OK t)
    (a : Avoid s.ab t.ab) (b : Avoid s.ac t.ac) (c : Avoid s.bc t.bc) :
    (s = S ∧ t = U) ∨ (s = U ∧ t = S) := by
  cases hs <;> cases ht <;> first
    | exact .inl ⟨rfl,rfl⟩
    | exact .inr ⟨rfl,rfl⟩
    | (exfalso; clear b c; rowsimp; omega)
    | (exfalso; clear a c; rowsimp; omega)
    | (exfalso; clear a b; rowsimp; omega)

set_option maxHeartbeats 4000000 in
theorem diff_cases (hs : OK s) (ht : OK t) (a : Apart s.ab t.ab) :
    (Strong s ∧ Weak t) ∨ (Weak s ∧ Strong t) ∨
    (PartialY s ∧ DoubleY t) ∨ (DoubleY s ∧ PartialY t) := by
  cases hs <;> cases ht <;>
    try first | (exfalso; rowsimp; omega)
              | (left; constructor <;> first | exact .inl rfl | exact .inr rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl))
              | (right; left; constructor <;> first | exact .inl rfl | exact .inr rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl))
  · rename_i i j k hi hj hk a' b c ha hb hc
    have h : (i+j = 1 ∧ a'+b = 2) ∨ (i+j = 2 ∧ a'+b = 1) := by rowsimp; omega
    rcases h with h|h
    · right; right; left
      have ha' : a' = 1 := by omega
      have hb' : b = 1 := by omega
      subst a' b
      refine ⟨⟨k,hk,?_⟩, ⟨c,hc,rfl⟩⟩
      rcases (show i = 1 ∧ j = 0 ∨ i = 0 ∧ j = 1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl rfl
      · exact .inr rfl
    · right; right; right
      have hi' : i = 1 := by omega
      have hj' : j = 1 := by omega
      subst i j
      refine ⟨⟨k,hk,rfl⟩, ⟨c,hc,?_⟩⟩
      rcases (show a' = 1 ∧ b = 0 ∨ a' = 0 ∧ b = 1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl rfl
      · exact .inr rfl

theorem eligible (hs : OK s) (ht : OK t) (a : Apart s.ab t.ab) : Eligible s := by
  rcases diff_cases hs ht a with h|h|h|h
  · exact .inl h.1
  · exact .inr (.inl h.1)
  · exact .inr (.inr (.inl h.1))
  · exact .inr (.inr (.inr h.1))

theorem eligible_small (h : Eligible s) (g : Eligible s.flip) : Small s := by
  rcases h with h|h|⟨k,hk,rfl|rfl⟩|⟨k,hk,rfl⟩
  · exact .inl h
  · exact .inr h
  all_goals
    rcases g with (a|a|a)|(a|a)|⟨i,hi,a|a⟩|⟨i,hi,a⟩ <;>
      have e := congrArg (fun z : Row => z.ab.lo) a <;>
      have f := congrArg (fun z : Row => z.ab.hi) a <;>
      clear a <;> rowsimp <;> omega

theorem disagree (h : OK s) (a : Apart s.ab S.ab) (b : Apart s.ab U.ab) : False := by
  cases h <;> rowsimp <;> omega

/- Strong/weak parity on three distinct supports. Each strong endpoint
forces a weak one across the shared pair. The remaining clean intervals span 8. -/
set_option maxHeartbeats 3000000 in
theorem parity (hs : Small s) (ht : Small t) (hr : Small r)
    (a : Apart s.ac t.ab) (b : Apart t.ac r.ab) (c : Apart r.ac s.ab) :
    s.bc.lo + t.bc.lo + r.bc.lo ≤ 8 ∧ 8 ≤ s.bc.clean + t.bc.clean + r.bc.clean := by
  rcases hs with (rfl|rfl|rfl)|(rfl|rfl) <;>
    rcases ht with (rfl|rfl|rfl)|(rfl|rfl) <;>
    rcases hr with (rfl|rfl|rfl)|(rfl|rfl) <;> rowsimp <;> omega

end EG
