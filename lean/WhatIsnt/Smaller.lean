import WhatIsnt.Statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Smaller groups

If a group of parties is maximally mixed, then so is every part of it. -/

open Finset
open scoped ComplexConjugate

namespace WhatIsnt

variable {n : ℕ} {dim : Fin n → ℕ}

/-- tracing out one more party -/
lemma reduced_erase (ψ : PureState dim) {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) (x y : ∀ i, Fin (dim i)) :
    reduced ψ S x y = ∑ l, reduced ψ (insert i S) (Function.update x i l) (Function.update y i l) := by
  simp only [reduced]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single (z i)]
  · have h1 : (∀ j ∈ insert i S, z j = Function.update x i (z i) j) ↔ ∀ j ∈ S, z j = x j := by
      constructor
      · intro h j hj
        have hji : j ≠ i := fun e => hi (e ▸ hj)
        have := h j (mem_insert_of_mem hj)
        rwa [Function.update_of_ne hji] at this
      · intro h j hj
        rcases mem_insert.mp hj with rfl | hj
        · simp
        · have hji : j ≠ i := fun e => hi (e ▸ hj)
          rw [Function.update_of_ne hji]; exact h j hj
    have h2 : (fun j => if j ∈ insert i S then Function.update y i (z i) j else z j)
        = fun j => if j ∈ S then y j else z j := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [hi]
      · simp [hji]
    simp only [h1, h2]
  · intro l _ hl
    rw [if_neg]
    intro h
    exact hl (by simpa using (h i (mem_insert_self i S)).symm)
  · simp

lemma MaximallyMixed.erase {ψ : PureState dim} {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S)
    (h : MaximallyMixed ψ (insert i S)) : MaximallyMixed ψ S := by
  intro x y
  have h0 : (dim i : ℂ) ≠ 0 := by
    have := (x i).pos
    exact Nat.cast_ne_zero.mpr (by omega)
  have h1 : ∀ l, (∀ j ∈ insert i S, Function.update x i l j = Function.update y i l j) ↔ ∀ j ∈ S, x j = y j := by
    intro l
    constructor
    · intro h j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      have := h j (mem_insert_of_mem hj)
      rwa [Function.update_of_ne hji, Function.update_of_ne hji] at this
    · intro h j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp
      · have hji : j ≠ i := fun e => hi (e ▸ hj)
        rw [Function.update_of_ne hji, Function.update_of_ne hji]; exact h j hj
  rw [reduced_erase ψ hi]
  simp only [h _ _, h1, Finset.prod_insert hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  split
  · push_cast
    rw [one_div, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  · simp

theorem MaximallyMixed.mono {ψ : PureState dim} {S S' : Finset (Fin n)} (h : MaximallyMixed ψ S) (hS : S' ⊆ S) :
    MaximallyMixed ψ S' := by
  have key : ∀ T : Finset (Fin n), Disjoint S' T → MaximallyMixed ψ (S' ∪ T) → MaximallyMixed ψ S' := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ h; simpa using h
    | insert i T hi ih =>
      intro hd h
      rw [Finset.disjoint_insert_right] at hd
      refine ih hd.2 (MaximallyMixed.erase (i := i) ?_ ?_)
      · simp [hd.1, hi]
      · rwa [Finset.union_insert] at h
  refine key (S \ S') Finset.disjoint_sdiff ?_
  rwa [Finset.union_sdiff_of_subset hS]

end WhatIsnt
