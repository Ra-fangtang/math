import IsoTables
open SimpleGraph
open scoped Classical
namespace EG.Pieces
variable {V : Type*} [DecidableEq V]
variable {E F : Edges V} {a b c x : V} {i j k : ℕ} {s : Row}

private theorem bit_cases {i : ℕ} (h : i ≤ 1) : i = 0 ∨ i = 1 := by omega

private theorem drawX (L : Extended SX i j k E a b c) (hi : i ≤ 1) (hj : j ≤ 1)
    (hk : k ≤ 1) (ok : OK (X i j k)) : Draw E a b c (4+(i+j+k)) := by
  rcases bit_cases hi with rfl|rfl <;> rcases bit_cases hj with rfl|rfl <;>
    rcases bit_cases hk with rfl|rfl
  · have no : ¬ OK (X 0 0 0) := by
      intro o
      generalize eq : X 0 0 0 = t at o
      cases o <;> rowsimp <;> omega
    exact (no ok).elim
  · exact (draw_x100 (L.flip SX_flip).swapX).swap.flip
  · exact (draw_x100 L.swapX).swap
  · exact (draw_x110 (L.swapX.flip SX_flip)).flip.swap
  · exact draw_x100 L
  · exact (draw_x110 (L.flip SX_flip)).flip
  · exact draw_x110 L
  · exact draw_x111 L

private theorem drawY (L : Extended SY i j k E a b c) (hi : i ≤ 1) (hj : j ≤ 1)
    (hk : k ≤ 1) : Draw E a b c (4+(i+j+k)) := by
  rcases bit_cases hi with rfl|rfl <;> rcases bit_cases hj with rfl|rfl <;>
    rcases bit_cases hk with rfl|rfl
  · exact draw_y000 L
  · exact (draw_y010 (L.flip SY_flip)).flip
  · exact draw_y010 L
  · exact draw_y011 L
  · exact draw_y100 L
  · exact (draw_y110 (L.flip SY_flip)).flip
  · exact draw_y110 L
  · exact draw_y111 L

private theorem drawZ (L : Extended SZ i j k E a b c) (hi : i ≤ 1) (hj : j ≤ 1)
    (hk : k ≤ 1) : Draw E a b c (12+(i+j+k)) := by
  rcases bit_cases hi with rfl|rfl <;> rcases bit_cases hj with rfl|rfl <;>
    rcases bit_cases hk with rfl|rfl
  · exact draw_z000 L
  · exact (draw_z010 (L.flip SZ_flip)).flip
  · exact draw_z010 L
  · exact draw_z011 L
  · exact draw_z100 L
  · exact (draw_z110 (L.flip SZ_flip)).flip
  · exact draw_z110 L
  · exact draw_z111 L

theorem Layout.draw (l : Layout E a b c s) (ok : OK s) : Draw E a b c s.n := by
  cases l with
  | starG u e => exact draw_s u e
  | ta u v e => exact draw_t u v e
  | tb u v e => exact (draw_t u v e).swap
  | tc u v e => exact (draw_t u v e).swap.flip
  | triG u v w e => exact draw_u u v w e
  | Xg p q r e => exact drawX e p q r ok
  | ya p q r e => exact drawY e p q r
  | yb p q r e =>
    simpa only [Yb,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using (drawY e q p r).swap
  | yc p q r e =>
    simpa only [Yc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using (drawY e r p q).swap.flip
  | za p q r e => exact drawZ e p q r
  | zb p q r e =>
    simpa only [Z,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using (drawZ e q p r).swap
  | zc p q r e =>
    simpa only [Z,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using (drawZ e r p q).swap.flip
end EG.Pieces
