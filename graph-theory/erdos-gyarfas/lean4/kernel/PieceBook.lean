-- Generated from the six seed graphs and extensions by piece_book.py.
import PieceCheck
namespace EG.Pieces

/-- X bits indicate extended leaves. The leading bit for Y is p and for Z is z.
The last two positions in Y and Z are interchangeable. -/
inductive Kind where
  | s
  | t
  | u
  | x100
  | x110
  | x111
  | y000
  | y010
  | y011
  | y100
  | y110
  | y111
  | z000
  | z010
  | z011
  | z100
  | z110
  | z111
  deriving DecidableEq, Repr

def size : Kind → ℕ
  | .s => 1
  | .t => 2
  | .u => 3
  | .x100 => 5
  | .x110 => 6
  | .x111 => 7
  | .y000 => 4
  | .y010 => 5
  | .y011 => 6
  | .y100 => 5
  | .y110 => 6
  | .y111 => 7
  | .z000 => 12
  | .z010 => 13
  | .z011 => 14
  | .z100 => 13
  | .z110 => 14
  | .z111 => 15

def row : Kind → Row
  | .s => S
  | .t => Ta
  | .u => U
  | .x100 => X 1 0 0
  | .x110 => X 1 1 0
  | .x111 => X 1 1 1
  | .y000 => Ya 0 0 0
  | .y010 => Ya 0 1 0
  | .y011 => Ya 0 1 1
  | .y100 => Ya 1 0 0
  | .y110 => Ya 1 1 0
  | .y111 => Ya 1 1 1
  | .z000 => Z 0 0 0
  | .z010 => Z 0 1 0
  | .z011 => Z 0 1 1
  | .z100 => Z 1 0 0
  | .z110 => Z 1 1 0
  | .z111 => Z 1 1 1

theorem allowed (kind : Kind) : OK (row kind) := by
  cases kind
  · exact .star
  · exact .ta
  · exact .tri
  · exact .x 1 0 0 (by decide) (by decide) (by decide) (by decide)
  · exact .x 1 1 0 (by decide) (by decide) (by decide) (by decide)
  · exact .x 1 1 1 (by decide) (by decide) (by decide) (by decide)
  · exact .ya 0 0 0 (by decide) (by decide) (by decide)
  · exact .ya 0 1 0 (by decide) (by decide) (by decide)
  · exact .ya 0 1 1 (by decide) (by decide) (by decide)
  · exact .ya 1 0 0 (by decide) (by decide) (by decide)
  · exact .ya 1 1 0 (by decide) (by decide) (by decide)
  · exact .ya 1 1 1 (by decide) (by decide) (by decide)
  · exact .z 0 0 0 (by decide) (by decide) (by decide)
  · exact .z 0 1 0 (by decide) (by decide) (by decide)
  · exact .z 0 1 1 (by decide) (by decide) (by decide)
  · exact .z 1 0 0 (by decide) (by decide) (by decide)
  · exact .z 1 1 0 (by decide) (by decide) (by decide)
  · exact .z 1 1 1 (by decide) (by decide) (by decide)

set_option maxHeartbeats 1200000

def ex_s : Concrete 1 (S) where
  nb u := (#[[3], [3], [3], [0, 1, 2]] : Array (List (Fin 4)))[u.val]'(by exact u.isLt)
  inside := [3]
  ab := [[3]]
  ac := [[3]]
  bc := [[3]]
  recip := by decide +kernel
  loop := by decide +kernel
  partition := by decide +kernel
  terms := by decide +kernel
  deg := by decide +kernel
  first := by decide +kernel
  step := by decide +kernel
  size := by decide +kernel
  da := by decide +kernel
  db := by decide +kernel
  dc := by decide +kernel
  checkAB := by decide +kernel
  checkAC := by decide +kernel
  checkBC := by decide +kernel

def ex_t : Concrete 2 (Ta) where
  nb u := (#[[3, 4], [3], [4], [0, 1, 4], [0, 2, 3]] : Array (List (Fin 5)))[u.val]'(by exact u.isLt)
  inside := [3, 4]
  ab := [[3], [4, 3]]
  ac := [[4], [3, 4]]
  bc := [[3, 4], [3, 0, 4]]
  recip := by decide +kernel
  loop := by decide +kernel
  partition := by decide +kernel
  terms := by decide +kernel
  deg := by decide +kernel
  first := by decide +kernel
  step := by decide +kernel
  size := by decide +kernel
  da := by decide +kernel
  db := by decide +kernel
  dc := by decide +kernel
  checkAB := by decide +kernel
  checkAC := by decide +kernel
  checkBC := by decide +kernel

def ex_u : Concrete 3 (U) where
  nb u := (#[[3], [4], [5], [0, 4, 5], [1, 3, 5], [2, 3, 4]] : Array (List (Fin 6)))[u.val]'(by exact u.isLt)
  inside := [3, 4, 5]
  ab := [[3, 4], [3, 5, 4]]
  ac := [[3, 5], [3, 4, 5]]
  bc := [[4, 5], [4, 3, 5]]
  recip := by decide +kernel
  loop := by decide +kernel
  partition := by decide +kernel
  terms := by decide +kernel
  deg := by decide +kernel
  first := by decide +kernel
  step := by decide +kernel
  size := by decide +kernel
  da := by decide +kernel
  db := by decide +kernel
  dc := by decide +kernel
  checkAB := by decide +kernel
  checkAC := by decide +kernel
  checkBC := by decide +kernel

def ex_x100 : Concrete 5 (X 1 0 0) where
  nb u := (#[[7], [4, 6], [5, 6], [4, 5, 7], [1, 3, 5], [2, 3, 4], [1, 2, 7], [0, 3, 6]] : Array (List (Fin 8)))[u.val]'(by exact u.isLt)
  inside := [3, 4, 5, 7, 6]
  ab := [[7, 6], [7, 3, 4], [7, 3, 5, 4], [7, 6, 2, 5, 4], [7, 6, 2, 5, 3, 4]]
  ac := [[7, 6], [7, 3, 5], [7, 3, 4, 5], [7, 6, 1, 4, 5], [7, 6, 1, 4, 3, 5]]
  bc := [[6], [4, 5], [4, 3, 5], [6, 7, 3, 5], [6, 7, 3, 4, 5]]
  recip := by decide +kernel
  loop := by decide +kernel
  partition := by decide +kernel
  terms := by decide +kernel
  deg := by decide +kernel
  first := by decide +kernel
  step := by decide +kernel
  size := by decide +kernel
  da := by decide +kernel
  db := by decide +kernel
  dc := by decide +kernel
  checkAB := by decide +kernel
  checkAC := by decide +kernel
  checkBC := by decide +kernel

def ex_x110 : Concrete 6 (X 1 1 0) where
  nb u := (#[[7], [8], [5, 6], [4, 5, 7], [3, 5, 8], [2, 3, 4], [2, 7, 8], [0, 3, 6], [1, 4, 6]] : Array (List (Fin 9)))[u.val]'(by exact u.isLt)
  inside := [3, 4, 5, 7, 8, 6]
  ab := [[7, 6, 8], [7, 3, 4, 8], [7, 3, 5, 4, 8], [7, 6, 2, 5, 4, 8], [7, 6, 2, 5, 3, 4, 8]]
  ac := [[7, 6], [7, 3, 5], [7, 3, 4, 5], [7, 6, 8, 4, 5], [7, 6, 8, 4, 3, 5]]
  bc := [[8, 6], [8, 4, 5], [8, 4, 3, 5], [8, 6, 7, 3, 5], [8, 6, 7, 3, 4, 5]]
  recip := by decide +kernel
  loop := by decide +kernel
  partition := by decide +kernel
  terms := by decide +kernel
  deg := by decide +kernel
  first := by decide +kernel
  step := by decide +kernel
  size := by decide +kernel
  da := by decide +kernel
  db := by decide +kernel
  dc := by decide +kernel
  checkAB := by decide +kernel
  checkAC := by decide +kernel
  checkBC := by decide +kernel

def ex_x111 : Concrete 7 (X 1 1 1) where
  nb u := (#[[7], [8], [9], [4, 5, 7], [3, 5, 8], [3, 4, 9], [7, 8, 9], [0, 3, 6], [1, 4, 6], [2, 5, 6]] : Array (List (Fin 10)))[u.val]'(by exact u.isLt)
  inside := [3, 4, 5, 7, 8, 9, 6]
  ab := [[7, 6, 8], [7, 3, 4, 8], [7, 3, 5, 4, 8], [7, 6, 9, 5, 4, 8], [7, 6, 9, 5, 3, 4, 8]]
  ac := [[7, 6, 9], [7, 3, 5, 9], [7, 3, 4, 5, 9], [7, 6, 8, 4, 5, 9], [7, 6, 8, 4, 3, 5, 9]]
  bc := [[8, 6, 9], [8, 4, 5, 9], [8, 4, 3, 5, 9], [8, 6, 7, 3, 5, 9], [8, 6, 7, 3, 4, 5, 9]]
  recip := by decide +kernel
  loop := by decide +kernel
  partition := by decide +kernel
  terms := by decide +kernel
  deg := by decide +kernel
  first := by decide +kernel
  step := by decide +kernel
  size := by decide +kernel
  da := by decide +kernel
  db := by decide +kernel
  dc := by decide +kernel
  checkAB := by decide +kernel
  checkAC := by decide +kernel
  checkBC := by decide +kernel

def ex_y000 : Concrete 4 (Ya 0 0 0) where
  nb u := (#[[3, 4], [3, 5], [4, 6], [0, 1, 5], [0, 2, 6], [1, 3, 6], [2, 4, 5]] : Array (List (Fin 7)))[u.val]'(by exact u.isLt)
  inside := [3, 5, 6, 4]
  ab := [[3], [3, 5], [4, 6, 5], [4, 6, 5, 3], [4, 2, 6, 5, 3]]
  ac := [[4], [4, 6], [3, 5, 6], [3, 5, 6, 4], [3, 1, 5, 6, 4]]
  bc := [[5, 6], [5, 6, 4], [3, 5, 6, 4], [5, 3, 0, 4, 6]]
  recip := by decide +kernel
  loop := by decide +kernel
  partition := by decide +kernel
  terms := by decide +kernel
  deg := by decide +kernel
  first := by decide +kernel
  step := by decide +kernel
  size := by decide +kernel
  da := by decide +kernel
  db := by decide +kernel
  dc := by decide +kernel
  checkAB := by decide +kernel
  checkAC := by decide +kernel
  checkBC := by decide +kernel

def ex_y010 : Concrete 5 (Ya 0 1 0) where
  nb u := (#[[3, 4], [7], [4, 6], [0, 5, 7], [0, 2, 6], [3, 6, 7], [2, 4, 5], [1, 3, 5]] : Array (List (Fin 8)))[u.val]'(by exact u.isLt)
  inside := [3, 5, 7, 6, 4]
  ab := [[3, 7], [3, 5, 7], [4, 6, 5, 7], [4, 6, 5, 3, 7], [4, 2, 6, 5, 3, 7]]
  ac := [[4], [4, 6], [3, 5, 6], [3, 7, 5, 6], [3, 7, 5, 6, 4]]
  bc := [[7, 5, 6], [7, 5, 6, 4], [7, 3, 5, 6, 4], [7, 5, 3, 0, 4, 6]]
  recip := by decide +kernel
  loop := by decide +kernel
  partition := by decide +kernel
  terms := by decide +kernel
  deg := by decide +kernel
  first := by decide +kernel
  step := by decide +kernel
  size := by decide +kernel
  da := by decide +kernel
  db := by decide +kernel
  dc := by decide +kernel
  checkAB := by decide +kernel
  checkAC := by decide +kernel
  checkBC := by decide +kernel

def ex_y011 : Concrete 6 (Ya 0 1 1) where
  nb u := (#[[3, 4], [7], [8], [0, 5, 7], [0, 6, 8], [3, 6, 7], [4, 5, 8], [1, 3, 5], [2, 4, 6]] : Array (List (Fin 9)))[u.val]'(by exact u.isLt)
  inside := [3, 5, 7, 6, 4, 8]
  ab := [[3, 7], [3, 5, 7], [4, 6, 5, 7], [4, 8, 6, 5, 7], [4, 8, 6, 5, 3, 7]]
  ac := [[4, 8], [4, 6, 8], [3, 5, 6, 8], [3, 7, 5, 6, 8], [3, 7, 5, 6, 4, 8]]
  bc := [[7, 5, 6, 8], [7, 5, 6, 4, 8], [7, 3, 5, 6, 4, 8], [7, 5, 3, 0, 4, 6, 8]]
  recip := by decide +kernel
  loop := by decide +kernel
  partition := by decide +kernel
  terms := by decide +kernel
  deg := by decide +kernel
  first := by decide +kernel
  step := by decide +kernel
  size := by decide +kernel
  da := by decide +kernel
  db := by decide +kernel
  dc := by decide +kernel
  checkAB := by decide +kernel
  checkAC := by decide +kernel
  checkBC := by decide +kernel

def ex_y100 : Concrete 5 (Ya 1 0 0) where
  nb u := (#[[7], [3, 5], [4, 6], [1, 5, 7], [2, 6, 7], [1, 3, 6], [2, 4, 5], [0, 3, 4]] : Array (List (Fin 8)))[u.val]'(by exact u.isLt)
  inside := [3, 5, 7, 6, 4]
  ab := [[7, 3], [7, 3, 5], [7, 4, 6, 5], [7, 4, 6, 5, 3], [7, 4, 2, 6, 5, 3]]
  ac := [[7, 4], [7, 4, 6], [7, 3, 5, 6], [7, 3, 5, 6, 4], [7, 3, 1, 5, 6, 4]]
  bc := [[5, 6], [5, 6, 4], [5, 3, 7, 4], [5, 3, 7, 4, 6]]
  recip := by decide +kernel
  loop := by decide +kernel
  partition := by decide +kernel
  terms := by decide +kernel
  deg := by decide +kernel
  first := by decide +kernel
  step := by decide +kernel
  size := by decide +kernel
  da := by decide +kernel
  db := by decide +kernel
  dc := by decide +kernel
  checkAB := by decide +kernel
  checkAC := by decide +kernel
  checkBC := by decide +kernel

def ex_y110 : Concrete 6 (Ya 1 1 0) where
  nb u := (#[[7], [8], [4, 6], [5, 7, 8], [2, 6, 7], [3, 6, 8], [2, 4, 5], [0, 3, 4], [1, 3, 5]] : Array (List (Fin 9)))[u.val]'(by exact u.isLt)
  inside := [3, 5, 7, 8, 6, 4]
  ab := [[7, 3, 8], [7, 3, 5, 8], [7, 4, 6, 5, 8], [7, 4, 6, 5, 3, 8], [7, 4, 2, 6, 5, 3, 8]]
  ac := [[7, 4], [7, 4, 6], [7, 3, 5, 6], [7, 3, 8, 5, 6], [7, 3, 8, 5, 6, 4]]
  bc := [[8, 5, 6], [8, 5, 6, 4], [8, 5, 3, 7, 4], [8, 5, 3, 7, 4, 6]]
  recip := by decide +kernel
  loop := by decide +kernel
  partition := by decide +kernel
  terms := by decide +kernel
  deg := by decide +kernel
  first := by decide +kernel
  step := by decide +kernel
  size := by decide +kernel
  da := by decide +kernel
  db := by decide +kernel
  dc := by decide +kernel
  checkAB := by decide +kernel
  checkAC := by decide +kernel
  checkBC := by decide +kernel

def ex_y111 : Concrete 7 (Ya 1 1 1) where
  nb u := (#[[7], [8], [9], [5, 7, 8], [6, 7, 9], [3, 6, 8], [4, 5, 9], [0, 3, 4], [1, 3, 5], [2, 4, 6]] : Array (List (Fin 10)))[u.val]'(by exact u.isLt)
  inside := [3, 5, 7, 8, 6, 4, 9]
  ab := [[7, 3, 8], [7, 3, 5, 8], [7, 4, 6, 5, 8], [7, 4, 9, 6, 5, 8], [7, 4, 9, 6, 5, 3, 8]]
  ac := [[7, 4, 9], [7, 4, 6, 9], [7, 3, 5, 6, 9], [7, 3, 8, 5, 6, 9], [7, 3, 8, 5, 6, 4, 9]]
  bc := [[8, 5, 6, 9], [8, 5, 6, 4, 9], [8, 5, 3, 7, 4, 9], [8, 5, 3, 7, 4, 6, 9]]
  recip := by decide +kernel
  loop := by decide +kernel
  partition := by decide +kernel
  terms := by decide +kernel
  deg := by decide +kernel
  first := by decide +kernel
  step := by decide +kernel
  size := by decide +kernel
  da := by decide +kernel
  db := by decide +kernel
  dc := by decide +kernel
  checkAB := by decide +kernel
  checkAC := by decide +kernel
  checkBC := by decide +kernel

def ex_z000 : Concrete 12 (Z 0 0 0) where
  nb u := (#[[4, 10], [5, 6], [11, 12], [5, 7, 9], [0, 6, 8], [1, 3, 7], [1, 4, 8], [3, 5, 8], [4, 6, 7], [3, 11, 13], [0, 12, 14], [2, 9, 13], [2, 10, 14], [9, 11, 14], [10, 12, 13]] : Array (List (Fin 15)))[u.val]'(by exact u.isLt)
  inside := [3, 5, 7, 9, 8, 11, 13, 4, 6, 14, 10, 12]
  ab := [[4, 8, 7, 5], [4, 8, 7, 3, 5], [10, 14, 13, 9, 3, 5], [10, 14, 13, 11, 9, 3, 5], [10, 14, 13, 11, 9, 3, 7, 5], [10, 14, 13, 11, 9, 3, 7, 8, 6], [10, 14, 13, 11, 9, 3, 7, 8, 4, 6], [10, 14, 13, 11, 9, 3, 5, 7, 8, 4, 6], [10, 12, 14, 13, 11, 9, 3, 5, 7, 8, 4, 6], [10, 14, 12, 2, 11, 13, 9, 3, 5, 7, 8, 4, 6]]
  ac := [[10, 14, 13, 11], [10, 14, 13, 9, 11], [10, 12, 14, 13, 9, 11], [4, 8, 7, 5, 3, 9, 11], [4, 8, 7, 5, 3, 9, 13, 11], [4, 8, 7, 5, 3, 9, 13, 14, 12], [4, 8, 7, 5, 3, 9, 13, 14, 10, 12], [4, 8, 7, 5, 3, 9, 11, 13, 14, 10, 12], [4, 6, 8, 7, 5, 3, 9, 11, 13, 14, 10, 12], [4, 8, 6, 1, 5, 7, 3, 9, 11, 13, 14, 10, 12]]
  bc := [[5, 3, 9, 11], [5, 7, 3, 9, 11], [6, 8, 7, 3, 9, 11], [6, 8, 7, 5, 3, 9, 11], [6, 8, 7, 5, 3, 9, 13, 11], [6, 8, 7, 5, 3, 9, 13, 14, 12], [6, 8, 7, 5, 3, 9, 13, 14, 10, 12], [6, 8, 7, 5, 3, 9, 11, 13, 14, 10, 12], [6, 4, 8, 7, 5, 3, 9, 11, 13, 14, 10, 12], [5, 3, 7, 8, 6, 4, 0, 10, 12, 14, 13, 9, 11]]
  recip := by decide +kernel
  loop := by decide +kernel
  partition := by decide +kernel
  terms := by decide +kernel
  deg := by decide +kernel
  first := by decide +kernel
  step := by decide +kernel
  size := by decide +kernel
  da := by decide +kernel
  db := by decide +kernel
  dc := by decide +kernel
  checkAB := by decide +kernel
  checkAC := by decide +kernel
  checkBC := by decide +kernel

def ex_z010 : Concrete 13 (Z 0 1 0) where
  nb u := (#[[4, 10], [15], [11, 12], [5, 7, 9], [0, 6, 8], [3, 7, 15], [4, 8, 15], [3, 5, 8], [4, 6, 7], [3, 11, 13], [0, 12, 14], [2, 9, 13], [2, 10, 14], [9, 11, 14], [10, 12, 13], [1, 5, 6]] : Array (List (Fin 16)))[u.val]'(by exact u.isLt)
  inside := [3, 5, 7, 9, 15, 8, 11, 13, 6, 4, 14, 10, 12]
  ab := [[4, 8, 7, 5, 15], [4, 8, 7, 3, 5, 15], [10, 14, 13, 9, 3, 5, 15], [10, 14, 13, 11, 9, 3, 5, 15], [10, 14, 13, 11, 9, 3, 7, 5, 15], [10, 14, 13, 11, 9, 3, 7, 8, 6, 15], [10, 14, 13, 11, 9, 3, 7, 8, 4, 6, 15], [10, 14, 13, 11, 9, 3, 5, 7, 8, 4, 6, 15], [10, 12, 14, 13, 11, 9, 3, 5, 7, 8, 4, 6, 15], [10, 14, 12, 2, 11, 13, 9, 3, 5, 7, 8, 4, 6, 15]]
  ac := [[10, 14, 13, 11], [10, 14, 13, 9, 11], [10, 12, 14, 13, 9, 11], [4, 8, 7, 5, 3, 9, 11], [4, 8, 7, 5, 3, 9, 13, 11], [4, 8, 7, 5, 3, 9, 13, 14, 12], [4, 8, 7, 5, 3, 9, 13, 14, 10, 12], [4, 8, 7, 5, 3, 9, 11, 13, 14, 10, 12], [4, 8, 6, 15, 5, 7, 3, 9, 13, 14, 10, 12], [4, 8, 6, 15, 5, 7, 3, 9, 11, 13, 14, 10, 12]]
  bc := [[15, 5, 3, 9, 11], [15, 5, 7, 3, 9, 11], [15, 6, 8, 7, 3, 9, 11], [15, 6, 8, 7, 5, 3, 9, 11], [15, 6, 8, 7, 5, 3, 9, 13, 11], [15, 6, 8, 7, 5, 3, 9, 13, 14, 12], [15, 6, 8, 7, 5, 3, 9, 13, 14, 10, 12], [15, 6, 8, 7, 5, 3, 9, 11, 13, 14, 10, 12], [15, 6, 4, 8, 7, 5, 3, 9, 11, 13, 14, 10, 12], [15, 5, 3, 7, 8, 6, 4, 0, 10, 12, 14, 13, 9, 11]]
  recip := by decide +kernel
  loop := by decide +kernel
  partition := by decide +kernel
  terms := by decide +kernel
  deg := by decide +kernel
  first := by decide +kernel
  step := by decide +kernel
  size := by decide +kernel
  da := by decide +kernel
  db := by decide +kernel
  dc := by decide +kernel
  checkAB := by decide +kernel
  checkAC := by decide +kernel
  checkBC := by decide +kernel

def ex_z011 : Concrete 14 (Z 0 1 1) where
  nb u := (#[[4, 10], [15], [16], [5, 7, 9], [0, 6, 8], [3, 7, 15], [4, 8, 15], [3, 5, 8], [4, 6, 7], [3, 11, 13], [0, 12, 14], [9, 13, 16], [10, 14, 16], [9, 11, 14], [10, 12, 13], [1, 5, 6], [2, 11, 12]] : Array (List (Fin 17)))[u.val]'(by exact u.isLt)
  inside := [3, 5, 7, 9, 15, 8, 11, 13, 6, 4, 16, 14, 12, 10]
  ab := [[4, 8, 7, 5, 15], [4, 8, 7, 3, 5, 15], [10, 14, 13, 9, 3, 5, 15], [10, 14, 13, 11, 9, 3, 5, 15], [10, 14, 13, 11, 9, 3, 7, 5, 15], [10, 14, 13, 11, 9, 3, 7, 8, 6, 15], [10, 14, 13, 11, 9, 3, 7, 8, 4, 6, 15], [10, 14, 13, 11, 9, 3, 5, 7, 8, 4, 6, 15], [10, 14, 12, 16, 11, 13, 9, 3, 7, 8, 4, 6, 15], [10, 14, 12, 16, 11, 13, 9, 3, 5, 7, 8, 4, 6, 15]]
  ac := [[10, 14, 13, 11, 16], [10, 14, 13, 9, 11, 16], [10, 12, 14, 13, 9, 11, 16], [4, 8, 7, 5, 3, 9, 11, 16], [4, 8, 7, 5, 3, 9, 13, 11, 16], [4, 8, 7, 5, 3, 9, 13, 14, 12, 16], [4, 8, 7, 5, 3, 9, 13, 14, 10, 12, 16], [4, 8, 7, 5, 3, 9, 11, 13, 14, 10, 12, 16], [4, 8, 6, 15, 5, 7, 3, 9, 13, 14, 10, 12, 16], [4, 8, 6, 15, 5, 7, 3, 9, 11, 13, 14, 10, 12, 16]]
  bc := [[15, 5, 3, 9, 11, 16], [15, 5, 7, 3, 9, 11, 16], [15, 6, 8, 7, 3, 9, 11, 16], [15, 6, 8, 7, 5, 3, 9, 11, 16], [15, 6, 8, 7, 5, 3, 9, 13, 11, 16], [15, 6, 8, 7, 5, 3, 9, 13, 14, 12, 16], [15, 6, 8, 7, 5, 3, 9, 13, 14, 10, 12, 16], [15, 6, 8, 7, 5, 3, 9, 11, 13, 14, 10, 12, 16], [15, 6, 4, 8, 7, 5, 3, 9, 11, 13, 14, 10, 12, 16], [15, 5, 3, 7, 8, 6, 4, 0, 10, 12, 14, 13, 9, 11, 16]]
  recip := by decide +kernel
  loop := by decide +kernel
  partition := by decide +kernel
  terms := by decide +kernel
  deg := by decide +kernel
  first := by decide +kernel
  step := by decide +kernel
  size := by decide +kernel
  da := by decide +kernel
  db := by decide +kernel
  dc := by decide +kernel
  checkAB := by decide +kernel
  checkAC := by decide +kernel
  checkBC := by decide +kernel

def ex_z100 : Concrete 13 (Z 1 0 0) where
  nb u := (#[[15], [5, 6], [11, 12], [5, 7, 9], [6, 8, 15], [1, 3, 7], [1, 4, 8], [3, 5, 8], [4, 6, 7], [3, 11, 13], [12, 14, 15], [2, 9, 13], [2, 10, 14], [9, 11, 14], [10, 12, 13], [0, 4, 10]] : Array (List (Fin 16)))[u.val]'(by exact u.isLt)
  inside := [3, 5, 7, 9, 8, 11, 13, 4, 6, 14, 15, 10, 12]
  ab := [[15, 4, 8, 7, 5], [15, 4, 8, 7, 3, 5], [15, 10, 14, 13, 9, 3, 5], [15, 10, 14, 13, 11, 9, 3, 5], [15, 10, 14, 13, 11, 9, 3, 7, 5], [15, 10, 14, 13, 11, 9, 3, 7, 8, 6], [15, 10, 14, 13, 11, 9, 3, 7, 8, 4, 6], [15, 10, 14, 13, 11, 9, 3, 5, 7, 8, 4, 6], [15, 10, 12, 14, 13, 11, 9, 3, 5, 7, 8, 4, 6], [15, 10, 14, 12, 2, 11, 13, 9, 3, 5, 7, 8, 4, 6]]
  ac := [[15, 10, 14, 13, 11], [15, 10, 14, 13, 9, 11], [15, 10, 12, 14, 13, 9, 11], [15, 4, 8, 7, 5, 3, 9, 11], [15, 4, 8, 7, 5, 3, 9, 13, 11], [15, 4, 8, 7, 5, 3, 9, 13, 14, 12], [15, 4, 8, 7, 5, 3, 9, 13, 14, 10, 12], [15, 4, 8, 7, 5, 3, 9, 11, 13, 14, 10, 12], [15, 4, 6, 8, 7, 5, 3, 9, 11, 13, 14, 10, 12], [15, 4, 8, 6, 1, 5, 7, 3, 9, 11, 13, 14, 10, 12]]
  bc := [[5, 3, 9, 11], [6, 4, 15, 10, 12], [6, 8, 7, 3, 9, 11], [6, 8, 7, 5, 3, 9, 11], [6, 8, 7, 5, 3, 9, 13, 11], [6, 8, 7, 5, 3, 9, 13, 14, 12], [6, 8, 7, 5, 3, 9, 13, 14, 10, 12], [6, 8, 7, 5, 3, 9, 11, 13, 14, 10, 12], [6, 4, 8, 7, 5, 3, 9, 11, 13, 14, 10, 12], [5, 3, 7, 8, 6, 4, 15, 10, 12, 14, 13, 9, 11]]
  recip := by decide +kernel
  loop := by decide +kernel
  partition := by decide +kernel
  terms := by decide +kernel
  deg := by decide +kernel
  first := by decide +kernel
  step := by decide +kernel
  size := by decide +kernel
  da := by decide +kernel
  db := by decide +kernel
  dc := by decide +kernel
  checkAB := by decide +kernel
  checkAC := by decide +kernel
  checkBC := by decide +kernel

def ex_z110 : Concrete 14 (Z 1 1 0) where
  nb u := (#[[15], [16], [11, 12], [5, 7, 9], [6, 8, 15], [3, 7, 16], [4, 8, 16], [3, 5, 8], [4, 6, 7], [3, 11, 13], [12, 14, 15], [2, 9, 13], [2, 10, 14], [9, 11, 14], [10, 12, 13], [0, 4, 10], [1, 5, 6]] : Array (List (Fin 17)))[u.val]'(by exact u.isLt)
  inside := [3, 5, 7, 9, 16, 8, 11, 13, 6, 4, 14, 15, 10, 12]
  ab := [[15, 4, 8, 7, 5, 16], [15, 4, 8, 7, 3, 5, 16], [15, 10, 14, 13, 9, 3, 5, 16], [15, 10, 14, 13, 11, 9, 3, 5, 16], [15, 10, 14, 13, 11, 9, 3, 7, 5, 16], [15, 10, 14, 13, 11, 9, 3, 7, 8, 6, 16], [15, 10, 14, 13, 11, 9, 3, 7, 8, 4, 6, 16], [15, 10, 14, 13, 11, 9, 3, 5, 7, 8, 4, 6, 16], [15, 10, 12, 14, 13, 11, 9, 3, 5, 7, 8, 4, 6, 16], [15, 10, 14, 12, 2, 11, 13, 9, 3, 5, 7, 8, 4, 6, 16]]
  ac := [[15, 10, 14, 13, 11], [15, 10, 14, 13, 9, 11], [15, 10, 12, 14, 13, 9, 11], [15, 4, 8, 7, 5, 3, 9, 11], [15, 4, 8, 7, 5, 3, 9, 13, 11], [15, 4, 8, 7, 5, 3, 9, 13, 14, 12], [15, 4, 8, 7, 5, 3, 9, 13, 14, 10, 12], [15, 4, 8, 7, 5, 3, 9, 11, 13, 14, 10, 12], [15, 4, 8, 6, 16, 5, 7, 3, 9, 13, 14, 10, 12], [15, 4, 8, 6, 16, 5, 7, 3, 9, 11, 13, 14, 10, 12]]
  bc := [[16, 5, 3, 9, 11], [16, 6, 4, 15, 10, 12], [16, 6, 8, 7, 3, 9, 11], [16, 6, 8, 7, 5, 3, 9, 11], [16, 6, 8, 7, 5, 3, 9, 13, 11], [16, 6, 8, 7, 5, 3, 9, 13, 14, 12], [16, 6, 8, 7, 5, 3, 9, 13, 14, 10, 12], [16, 6, 8, 7, 5, 3, 9, 11, 13, 14, 10, 12], [16, 6, 4, 8, 7, 5, 3, 9, 11, 13, 14, 10, 12], [16, 5, 3, 7, 8, 6, 4, 15, 10, 12, 14, 13, 9, 11]]
  recip := by decide +kernel
  loop := by decide +kernel
  partition := by decide +kernel
  terms := by decide +kernel
  deg := by decide +kernel
  first := by decide +kernel
  step := by decide +kernel
  size := by decide +kernel
  da := by decide +kernel
  db := by decide +kernel
  dc := by decide +kernel
  checkAB := by decide +kernel
  checkAC := by decide +kernel
  checkBC := by decide +kernel

def ex_z111 : Concrete 15 (Z 1 1 1) where
  nb u := (#[[15], [16], [17], [5, 7, 9], [6, 8, 15], [3, 7, 16], [4, 8, 16], [3, 5, 8], [4, 6, 7], [3, 11, 13], [12, 14, 15], [9, 13, 17], [10, 14, 17], [9, 11, 14], [10, 12, 13], [0, 4, 10], [1, 5, 6], [2, 11, 12]] : Array (List (Fin 18)))[u.val]'(by exact u.isLt)
  inside := [3, 5, 7, 9, 16, 8, 11, 13, 6, 4, 17, 14, 15, 12, 10]
  ab := [[15, 4, 8, 7, 5, 16], [15, 4, 8, 7, 3, 5, 16], [15, 10, 14, 13, 9, 3, 5, 16], [15, 10, 14, 13, 11, 9, 3, 5, 16], [15, 10, 14, 13, 11, 9, 3, 7, 5, 16], [15, 10, 14, 13, 11, 9, 3, 7, 8, 6, 16], [15, 10, 14, 13, 11, 9, 3, 7, 8, 4, 6, 16], [15, 10, 14, 13, 11, 9, 3, 5, 7, 8, 4, 6, 16], [15, 10, 14, 12, 17, 11, 13, 9, 3, 7, 8, 4, 6, 16], [15, 10, 14, 12, 17, 11, 13, 9, 3, 5, 7, 8, 4, 6, 16]]
  ac := [[15, 10, 14, 13, 11, 17], [15, 10, 14, 13, 9, 11, 17], [15, 10, 12, 14, 13, 9, 11, 17], [15, 4, 8, 7, 5, 3, 9, 11, 17], [15, 4, 8, 7, 5, 3, 9, 13, 11, 17], [15, 4, 8, 7, 5, 3, 9, 13, 14, 12, 17], [15, 4, 8, 7, 5, 3, 9, 13, 14, 10, 12, 17], [15, 4, 8, 7, 5, 3, 9, 11, 13, 14, 10, 12, 17], [15, 4, 8, 6, 16, 5, 7, 3, 9, 13, 14, 10, 12, 17], [15, 4, 8, 6, 16, 5, 7, 3, 9, 11, 13, 14, 10, 12, 17]]
  bc := [[16, 5, 3, 9, 11, 17], [16, 6, 4, 15, 10, 12, 17], [16, 6, 8, 7, 3, 9, 11, 17], [16, 6, 8, 7, 5, 3, 9, 11, 17], [16, 6, 8, 7, 5, 3, 9, 13, 11, 17], [16, 6, 8, 7, 5, 3, 9, 13, 14, 12, 17], [16, 6, 8, 7, 5, 3, 9, 13, 14, 10, 12, 17], [16, 6, 8, 7, 5, 3, 9, 11, 13, 14, 10, 12, 17], [16, 6, 4, 8, 7, 5, 3, 9, 11, 13, 14, 10, 12, 17], [16, 5, 3, 7, 8, 6, 4, 15, 10, 12, 14, 13, 9, 11, 17]]
  recip := by decide +kernel
  loop := by decide +kernel
  partition := by decide +kernel
  terms := by decide +kernel
  deg := by decide +kernel
  first := by decide +kernel
  step := by decide +kernel
  size := by decide +kernel
  da := by decide +kernel
  db := by decide +kernel
  dc := by decide +kernel
  checkAB := by decide +kernel
  checkAC := by decide +kernel
  checkBC := by decide +kernel

def specimen : (kind : Kind) → Concrete (size kind) (row kind)
  | .s => ex_s
  | .t => ex_t
  | .u => ex_u
  | .x100 => ex_x100
  | .x110 => ex_x110
  | .x111 => ex_x111
  | .y000 => ex_y000
  | .y010 => ex_y010
  | .y011 => ex_y011
  | .y100 => ex_y100
  | .y110 => ex_y110
  | .y111 => ex_y111
  | .z000 => ex_z000
  | .z010 => ex_z010
  | .z011 => ex_z011
  | .z100 => ex_z100
  | .z110 => ex_z110
  | .z111 => ex_z111

theorem section3 (kind : Kind) :
    Model (specimen kind).graph (specimen kind).inside.toFinset 0 1 2 (row kind) :=
  (specimen kind).model

end EG.Pieces
