import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open Finset
open scoped ComplexConjugate

namespace WhatIsnt

/-! ## Five levels: the third length

`A n` are three 2-forms on five levels, `H` is a 3-form. The product `A n ∧ H` is a 5-form, and on five
levels that is a single number, `five`. Its squared absolute value is computed in `five_mul_five`. -/

/-- the antisymmetric 5 x 5 matrix with ten given entries -/
def two (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℂ) : Fin 5 → Fin 5 → ℂ :=
  ![![0, a0, a1, a2, a3], ![-a0, 0, a4, a5, a6], ![-a1, -a4, 0, a7, a8], ![-a2, -a5, -a7, 0, a9], ![-a3, -a6, -a8, -a9, 0]]

/-- the alternating 5 x 5 x 5 table with ten given entries; `h0` stands at 2 3 4, `h1` at 1 3 4, ..., `h9` at 0 1 2 -/
def three (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 : ℂ) : Fin 5 → Fin 5 → Fin 5 → ℂ := ![
  ![![0,0,0,0,0], ![0,0,h9,h8,h7], ![0,-h9,0,h6,h5], ![0,-h8,-h6,0,h4], ![0,-h7,-h5,-h4,0]],
  ![![0,0,-h9,-h8,-h7], ![0,0,0,0,0], ![h9,0,0,h3,h2], ![h8,0,-h3,0,h1], ![h7,0,-h2,-h1,0]],
  ![![0,h9,0,-h6,-h5], ![-h9,0,0,-h3,-h2], ![0,0,0,0,0], ![h6,h3,0,0,h0], ![h5,h2,0,-h0,0]],
  ![![0,h8,h6,0,-h4], ![-h8,0,h3,0,-h1], ![-h6,-h3,0,0,-h0], ![0,0,0,0,0], ![h4,h1,h0,0,0]],
  ![![0,h7,h5,h4,0], ![-h7,0,h2,h1,0], ![-h5,-h2,0,h0,0], ![-h4,-h1,-h0,0,0], ![0,0,0,0,0]]]

/-- the one number that `A ∧ H` is on five levels -/
def five (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 : ℂ) : ℂ :=
  a0*h0 - a1*h1 + a2*h2 - a3*h3 + a4*h4 - a5*h5 + a6*h6 + a7*h7 - a8*h8 + a9*h9

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem five_mul_five (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 : ℂ) :
    12 * (five a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 * five b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 g0 g1 g2 g3 g4 g5 g6 g7 g8 g9) =
      (∑ i, ∑ j, two b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 i j * two a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 i j) * (∑ i, ∑ j, ∑ k, three g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 i j k * three h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 i j k)
      - 6 * ∑ j, ∑ l, (∑ i, two b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 i l * two a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 i j) * (∑ k, ∑ m, three g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 j k m * three h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 l k m)
      + 3 * ∑ k, (∑ i, ∑ j, two b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 i j * three h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 i j k) * (∑ i, ∑ j, two a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 i j * three g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 i j k) := by
  simp only [Fin.sum_univ_five, two, three, five]
  simp only [Fin.isValue, Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add, neg_mul, mul_neg, neg_neg, neg_zero]
  ring

lemma two_eq (A : Fin 5 → Fin 5 → ℂ) (h : ∀ i j, A j i = -A i j) :
    A = two (A 0 1) (A 0 2) (A 0 3) (A 0 4) (A 1 2) (A 1 3) (A 1 4) (A 2 3) (A 2 4) (A 3 4) := by
  have h0 : ∀ i, A i i = 0 := fun i => by linear_combination (h i i) / 2
  funext i j
  fin_cases i <;> fin_cases j <;> first | exact h0 _ | rfl | exact h _ _

lemma three_eq (H : Fin 5 → Fin 5 → Fin 5 → ℂ) (h1 : ∀ i j k, H j i k = -H i j k) (h2 : ∀ i j k, H i k j = -H i j k) :
    H = three (H 2 3 4) (H 1 3 4) (H 1 2 4) (H 1 2 3) (H 0 3 4) (H 0 2 4) (H 0 2 3) (H 0 1 4) (H 0 1 3) (H 0 1 2) := by
  have z1 : ∀ i k, H i i k = 0 := fun i k => by linear_combination (h1 i i k) / 2
  have z2 : ∀ i k, H i k k = 0 := fun i k => by linear_combination (h2 i k k) / 2
  have z3 : ∀ i k, H i k i = 0 := fun i k => by rw [h2, z1, neg_zero]
  have c1 : ∀ i j k, H j k i = H i j k := fun i j k => by rw [h2, h1, neg_neg]
  have c2 : ∀ i j k, H k i j = H i j k := fun i j k => by rw [h1, h2, neg_neg]
  have c3 : ∀ i j k, H k j i = -H i j k := fun i j k => by rw [h1, c1]
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact z1 _ _ | exact z2 _ _ | exact z3 _ _ | rfl | exact h1 _ _ _ | exact h2 _ _ _ | exact c1 _ _ _ | exact c2 _ _ _ | exact c3 _ _ _

/-- the squared length of `A ∧ H` for any 2-form and 3-form on five levels -/
theorem length_five (A : Fin 5 → Fin 5 → ℂ) (H : Fin 5 → Fin 5 → Fin 5 → ℂ) (hA : ∀ i j, A j i = -A i j)
    (h1 : ∀ i j k, H j i k = -H i j k) (h2 : ∀ i j k, H i k j = -H i j k) :
    ∃ r : ℝ, 0 ≤ r ∧ (r : ℂ) =
      (∑ i, ∑ j, star (A i j) * A i j) * (∑ i, ∑ j, ∑ k, star (H i j k) * H i j k)
      - 6 * ∑ j, ∑ l, (∑ i, star (A i l) * A i j) * (∑ k, ∑ m, star (H j k m) * H l k m)
      + 3 * ∑ k, (∑ i, ∑ j, star (A i j) * H i j k) * (∑ i, ∑ j, A i j * star (H i j k)) := by
  have eA := two_eq A hA
  have eA' := two_eq (fun i j => star (A i j)) (fun i j => by rw [hA, star_neg])
  have eH := three_eq H h1 h2
  have eH' := three_eq (fun i j k => star (H i j k)) (fun i j k => by rw [h1, star_neg]) (fun i j k => by rw [h2, star_neg])
  have key := five_mul_five (A 0 1) (A 0 2) (A 0 3) (A 0 4) (A 1 2) (A 1 3) (A 1 4) (A 2 3) (A 2 4) (A 3 4) (H 2 3 4) (H 1 3 4) (H 1 2 4) (H 1 2 3) (H 0 3 4) (H 0 2 4) (H 0 2 3) (H 0 1 4) (H 0 1 3) (H 0 1 2) (star (A 0 1)) (star (A 0 2)) (star (A 0 3)) (star (A 0 4)) (star (A 1 2)) (star (A 1 3)) (star (A 1 4)) (star (A 2 3)) (star (A 2 4)) (star (A 3 4)) (star (H 2 3 4)) (star (H 1 3 4)) (star (H 1 2 4)) (star (H 1 2 3)) (star (H 0 3 4)) (star (H 0 2 4)) (star (H 0 2 3)) (star (H 0 1 4)) (star (H 0 1 3)) (star (H 0 1 2))
  refine ⟨12 * Complex.normSq (five (A 0 1) (A 0 2) (A 0 3) (A 0 4) (A 1 2) (A 1 3) (A 1 4) (A 2 3) (A 2 4) (A 3 4) (H 2 3 4) (H 1 3 4) (H 1 2 4) (H 1 2 3) (H 0 3 4) (H 0 2 4) (H 0 2 3) (H 0 1 4) (H 0 1 3) (H 0 1 2)), by have := Complex.normSq_nonneg (five (A 0 1) (A 0 2) (A 0 3) (A 0 4) (A 1 2) (A 1 3) (A 1 4) (A 2 3) (A 2 4) (A 3 4) (H 2 3 4) (H 1 3 4) (H 1 2 4) (H 1 2 3) (H 0 3 4) (H 0 2 4) (H 0 2 3) (H 0 1 4) (H 0 1 3) (H 0 1 2)); linarith, ?_⟩
  have e1 : ∀ i j, two (A 0 1) (A 0 2) (A 0 3) (A 0 4) (A 1 2) (A 1 3) (A 1 4) (A 2 3) (A 2 4) (A 3 4) i j = A i j := fun i j => (congrFun (congrFun eA i) j).symm
  have e2 : ∀ i j, two (star (A 0 1)) (star (A 0 2)) (star (A 0 3)) (star (A 0 4)) (star (A 1 2)) (star (A 1 3)) (star (A 1 4)) (star (A 2 3)) (star (A 2 4)) (star (A 3 4)) i j = star (A i j) := fun i j => (congrFun (congrFun eA' i) j).symm
  have e3 : ∀ i j k, three (H 2 3 4) (H 1 3 4) (H 1 2 4) (H 1 2 3) (H 0 3 4) (H 0 2 4) (H 0 2 3) (H 0 1 4) (H 0 1 3) (H 0 1 2) i j k = H i j k := fun i j k => (congrFun (congrFun (congrFun eH i) j) k).symm
  have e4 : ∀ i j k, three (star (H 2 3 4)) (star (H 1 3 4)) (star (H 1 2 4)) (star (H 1 2 3)) (star (H 0 3 4)) (star (H 0 2 4)) (star (H 0 2 3)) (star (H 0 1 4)) (star (H 0 1 3)) (star (H 0 1 2)) i j k = star (H i j k) := fun i j k => (congrFun (congrFun (congrFun eH' i) j) k).symm
  simp only [e1, e2, e3, e4] at key
  rw [← key]
  push_cast
  rw [← Complex.mul_conj]
  congr 2
  simp [five]

end WhatIsnt
