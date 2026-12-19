-- Generated from sharp3.edges by generate.py. All facts below use kernel reduction.
import PortDistance

open SimpleGraph EG.Cert
namespace Sharp3
abbrev V := Fin 60

def nb (u : V) : List V :=
  (#[[3, 4, 15], [3, 5, 8], [4, 6, 14], [0, 1, 5], [0, 2, 6], [1, 3, 6],
   [2, 4, 5], [10, 11, 22], [1, 10, 12], [11, 13, 14], [7, 8, 12], [7, 9, 13],
   [8, 10, 13], [9, 11, 12], [2, 9, 59], [0, 18, 19], [18, 20, 23], [19, 21, 29],
   [15, 16, 20], [15, 17, 21], [16, 18, 21], [17, 19, 20], [7, 25, 26], [16, 25, 27],
   [26, 28, 29], [22, 23, 27], [22, 24, 28], [23, 25, 28], [24, 26, 27], [17, 24, 44],
   [33, 34, 45], [33, 35, 38], [34, 36, 44], [30, 31, 35], [30, 32, 36], [31, 33, 36],
   [32, 34, 35], [40, 41, 52], [31, 40, 42], [41, 43, 44], [37, 38, 42], [37, 39, 43],
   [38, 40, 43], [39, 41, 42], [29, 32, 39], [30, 48, 49], [48, 50, 53], [49, 51, 59],
   [45, 46, 50], [45, 47, 51], [46, 48, 51], [47, 49, 50], [37, 55, 56], [46, 55, 57],
   [56, 58, 59], [52, 53, 57], [52, 54, 58], [53, 55, 58], [54, 56, 57], [14, 47, 54]] : Array (List V))[u.val]'(by exact u.isLt)

def rank (u : V) : ℕ :=
  (#[0, 2, 2, 1, 1, 2, 2, 5, 3, 4, 4, 5, 4, 5, 3,
   1, 3, 3, 2, 2, 3, 3, 6, 4, 5, 5, 6, 5, 6, 4,
   8, 9, 6, 9, 7, 8, 7, 8, 9, 6, 9, 7, 8, 7, 5,
   7, 8, 5, 8, 6, 7, 6, 7, 8, 5, 8, 6, 7, 6, 4] : Array (ℕ))[u.val]'(by exact u.isLt)

def order (u : V) : V :=
  (#[3, 4, 5, 6, 10, 11, 12, 13, 1, 2, 9, 8, 18, 19, 20,
   21, 25, 26, 27, 28, 16, 17, 24, 23, 33, 34, 35, 36, 40, 41,
   42, 43, 31, 32, 39, 38, 48, 49, 50, 51, 55, 56, 57, 58, 46,
   47, 54, 53, 0, 7, 15, 22, 30, 37, 45, 52, 14, 29, 44, 59] : Array (V))[u.val]'(by exact u.isLt)

def pos (u : V) : V :=
  (#[48, 8, 9, 0, 1, 2, 3, 49, 11, 10, 4, 5, 6, 7, 56,
   50, 20, 21, 12, 13, 14, 15, 51, 23, 22, 16, 17, 18, 19, 57,
   52, 32, 33, 24, 25, 26, 27, 53, 35, 34, 28, 29, 30, 31, 58,
   54, 44, 45, 36, 37, 38, 39, 55, 47, 46, 40, 41, 42, 43, 59] : Array (V))[u.val]'(by exact u.isLt)

def bags (u : V) : List V :=
  (#[[3, 5, 1, 0], [4, 6, 2, 0], [5, 6, 1, 0], [6, 1, 2, 0], [10, 12, 8, 7], [11, 13, 9, 7],
   [12, 13, 8, 7], [13, 9, 8, 7], [1, 2, 8, 0], [2, 8, 0, 14], [9, 8, 7, 14], [8, 0, 7, 14],
   [18, 20, 16, 15], [19, 21, 17, 15], [20, 21, 16, 15], [21, 16, 17, 15], [25, 27, 23, 22], [26, 28, 24, 22],
   [27, 28, 23, 22], [28, 24, 23, 22], [16, 17, 23, 15], [17, 23, 15, 29], [24, 23, 22, 29], [23, 15, 22, 29],
   [33, 35, 31, 30], [34, 36, 32, 30], [35, 36, 31, 30], [36, 31, 32, 30], [40, 42, 38, 37], [41, 43, 39, 37],
   [42, 43, 38, 37], [43, 39, 38, 37], [31, 32, 38, 30], [32, 38, 30, 44], [39, 38, 37, 44], [38, 30, 37, 44],
   [48, 50, 46, 45], [49, 51, 47, 45], [50, 51, 46, 45], [51, 46, 47, 45], [55, 57, 53, 52], [56, 58, 54, 52],
   [57, 58, 53, 52], [58, 54, 53, 52], [46, 47, 53, 45], [47, 53, 45, 59], [54, 53, 52, 59], [53, 45, 52, 59],
   [0, 7, 15, 14], [7, 15, 22, 14], [15, 22, 14, 29], [22, 14, 29], [30, 37, 45, 44], [37, 45, 52, 44],
   [45, 52, 44, 59], [52, 44, 59], [14, 29, 59], [29, 44, 59], [44, 59], [59]] : Array (List V))[u.val]'(by exact u.isLt)

def parent (u : V) : V :=
  (#[2, 3, 3, 8, 6, 7, 7, 10, 9, 11, 11, 48, 14, 15, 15,
   20, 18, 19, 19, 22, 21, 23, 23, 50, 26, 27, 27, 32, 30, 31,
   31, 34, 33, 35, 35, 52, 38, 39, 39, 44, 42, 43, 43, 46, 45,
   47, 47, 54, 49, 50, 51, 56, 53, 54, 55, 58, 57, 58, 59, 59] : Array (V))[u.val]'(by exact u.isLt)

set_option maxHeartbeats 3000000
theorem reciprocal : ∀ u, ∀ v ∈ nb u, u ∈ nb v := by decide +kernel
theorem loopless : ∀ u, u ∉ nb u := by decide +kernel

end Sharp3
open Sharp3

def sharp3 : SimpleGraph Sharp3.V := graph Sharp3.nb Sharp3.reciprocal Sharp3.loopless

namespace Sharp3
theorem edge : ∀ u v, sharp3.Adj u v ↔ v ∈ nb u := fun _ _ => Iff.rfl

set_option maxHeartbeats 3000000

theorem enumeration : ∀ i, pos (order i) = i ∧ (bags i).head? = some (order i) := by
  decide +kernel

open scoped Classical in
theorem cubic : ∀ v, sharp3.degree v = 3 := by
  apply regular nb edge
  decide +kernel

theorem conn : sharp3.Connected := by
  apply connected 0 rank
  change ∀ v, v ≠ 0 → ∃ w ∈ nb v, rank w < rank v
  decide +kernel

theorem tw : HasTreewidthLe sharp3 3 := by
  refine width (n := 59) parent pos bags ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change ∀ u, ∀ v ∈ nb u, v ∈ bags (pos u) ∨ u ∈ bags (pos v)
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem witness : HasSimpleCycleOfLen sharp3 16 := by
  apply EG.chain_cycle (a := 0) (L := [4, 2, 14, 59, 47, 49, 45, 30, 34, 32, 44, 29, 17, 19, 15])
  · change List.IsChain (fun u v : V => v ∈ nb u) [0, 4, 2, 14, 59, 47, 49, 45, 30, 34, 32, 44, 29, 17, 19, 15, 0]
    decide +kernel
  · decide +kernel
  · rfl
  · decide

end Sharp3
