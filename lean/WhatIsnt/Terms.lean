import WhatIsnt.Statement
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # States with few terms

A state is given by a list of terms `|z⟩` and a weight for each. If the parties outside of a group can always tell two
terms apart, the state of the group is diagonal, and it only remains to count weights. -/

open Finset
open scoped ComplexConjugate

namespace WhatIsnt

variable {n : ℕ} {dim : Fin n → ℕ} {T : Type} [Fintype T] [DecidableEq T]

/-- `∑ t, √(wt t / N) |term t⟩` -/
noncomputable def ofTerms (term : T → ∀ i, Fin (dim i)) (wt : T → ℕ) (N : ℕ) : PureState dim :=
  fun z => ∑ t, if term t = z then ((Real.sqrt ((wt t : ℝ) / N) : ℝ) : ℂ) else 0

theorem ofTerms_mixed (term : T → ∀ i, Fin (dim i)) (wt : T → ℕ) {N : ℕ} (hN : N ≠ 0) {S : Finset (Fin n)}
    (h1 : ∀ t u, (∀ i ∉ S, term u i = term t i) → u = t)
    (h2 : ∀ x : (∀ i, Fin (dim i)), (∏ i ∈ S, dim i) * ∑ t, (if ∀ i ∈ S, term t i = x i then wt t else 0) = N) :
    MaximallyMixed (ofTerms term wt N) S := by
  intro x y
  set s : T → ℂ := fun t => ((Real.sqrt ((wt t : ℝ) / N) : ℝ) : ℂ) with hs
  have hsr : ∀ t, conj (s t) = s t := fun t => Complex.conj_ofReal _
  have hss : ∀ t, s t * s t = (wt t : ℂ) / N := fun t => by
    rw [hs]
    simp only
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast; rfl
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  -- the sum over all levels is a sum over the terms
  have e1 : reduced (ofTerms term wt N) S x y = ∑ t, if ∀ i ∈ S, term t i = x i then
      s t * conj (ofTerms term wt N fun i => if i ∈ S then y i else term t i) else 0 := by
    have : ∀ z : (∀ i, Fin (dim i)), (if ∀ i ∈ S, z i = x i then
        ofTerms term wt N z * conj (ofTerms term wt N fun i => if i ∈ S then y i else z i) else 0)
        = ∑ t, if term t = z then
            (if ∀ i ∈ S, z i = x i then s t * conj (ofTerms term wt N fun i => if i ∈ S then y i else z i) else 0) else 0 := by
      intro z
      by_cases hz : ∀ i ∈ S, z i = x i
      · simp only [if_pos hz]
        conv_lhs => rw [ofTerms, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        split <;> simp [hs]
      · simp only [if_neg hz]; simp
    rw [reduced]
    simp only [this]
    rw [Finset.sum_comm]
    simp
  -- the second factor is not zero only if `y` agrees with the same term
  have e2 : ∀ t, ofTerms term wt N (fun i => if i ∈ S then y i else term t i) = if ∀ i ∈ S, term t i = y i then s t else 0 := by
    intro t
    have : ∀ u, (term u = fun i => if i ∈ S then y i else term t i) ↔ (u = t ∧ ∀ i ∈ S, term t i = y i) := by
      intro u
      constructor
      · intro h
        have hu : u = t := h1 t u fun i hi => by rw [h]; simp [hi]
        subst hu
        exact ⟨rfl, fun i hi => by
          have := congrFun h i
          simpa [hi] using this⟩
      · rintro ⟨rfl, h⟩
        funext i
        by_cases hi : i ∈ S
        · simp [hi, h i hi]
        · simp [hi]
    rw [ofTerms]
    simp only [this, ite_and]
    simp [hs]
  rw [e1]
  simp only [e2]
  by_cases hxy : ∀ i ∈ S, x i = y i
  · rw [if_pos hxy]
    have h3 : ∀ t, (∀ i ∈ S, term t i = y i) ↔ ∀ i ∈ S, term t i = x i := fun t =>
      ⟨fun h i hi => (h i hi).trans (hxy i hi).symm, fun h i hi => (h i hi).trans (hxy i hi)⟩
    have h4 := congrArg (Nat.cast : ℕ → ℂ) (h2 x)
    rw [Nat.cast_mul, Nat.cast_sum] at h4
    have h5 : ∑ t, (if ∀ i ∈ S, term t i = x i then s t * conj (if ∀ i ∈ S, term t i = y i then s t else 0) else 0)
        = (∑ t, ((if ∀ i ∈ S, term t i = x i then wt t else 0 : ℕ) : ℂ)) / N := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : ∀ i ∈ S, term t i = x i
      · rw [if_pos ht, if_pos ((h3 t).mpr ht), if_pos ht, hsr, hss, div_eq_mul_inv]
      · rw [if_neg ht, if_neg ht]; simp
    have hP : ((∏ i ∈ S, dim i : ℕ) : ℂ) ≠ 0 := fun h => hN' (by rw [← h4, h, zero_mul])
    rw [h5, div_eq_div_iff hN' hP, one_mul, mul_comm]
    exact h4
  · rw [if_neg hxy]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : ∀ i ∈ S, term t i = x i
    · rw [if_pos ht, if_neg fun h => hxy fun i hi => (ht i hi).symm.trans (h i hi)]
      simp
    · rw [if_neg ht]

end WhatIsnt
