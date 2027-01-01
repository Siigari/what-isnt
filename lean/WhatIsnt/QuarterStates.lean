import WhatIsnt.QuarterStatement
import WhatIsnt.QuarterBlocks

/-!
# The best states reach the quarter
-/

open Finset
open scoped ComplexConjugate

namespace WhatIsnt

/-- a diagonal matrix has its entries as eigenvalues -/
lemma between_diag {k : ℕ} {m M : ℝ} {ρ : Fin k → Fin k → ℂ} (d : Fin k → ℝ)
    (hρ : ∀ i j, ρ i j = if i = j then (d i : ℂ) else 0) (h : ∀ i, m ≤ d i ∧ d i ≤ M) : Between m M ρ := by
  intro v
  have e : (∑ i, ∑ j, conj (v i) * ρ i j * v j).re = ∑ i, d i * ‖v i‖ ^ 2 := by
    have : ∀ i, ∑ j, conj (v i) * ρ i j * v j = ((d i * ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      intro i
      simp only [hρ, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      push_cast
      rw [← Complex.conj_mul' (v i)]
      ring
    rw [Finset.sum_congr rfl fun i _ => this i, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [e, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i).1 (by positivity),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i).2 (by positivity)⟩

variable {k x y S R : ℕ}

/-- the glued state, with the levels of B and C numbered -/
noncomputable def best (eB : LB k x y ≃ Fin S) (eC : LC k x y ≃ Fin R) (s t : ℝ) : Triple S R :=
  fun a i j => (glued s t a (eB.symm i) (eC.symm j) : ℂ)

lemma best_B (eB : LB k x y ≃ Fin S) (eC : LC k x y ≃ Fin R) (s t : ℝ) (i j : Fin S) :
    stateB (best eB eC s t) i j = if i = j then (wB s t (eB.symm i) : ℂ) else 0 := by
  have : stateB (best eB eC s t) i j
      = ((∑ a, ∑ c, glued s t a (eB.symm i) c * glued s t a (eB.symm j) c : ℝ) : ℂ) := by
    unfold stateB best
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp eC.symm]
    simp only [Complex.conj_ofReal]
  rw [this, glued_B]
  by_cases h : i = j
  · subst h; simp
  · have : eB.symm i ≠ eB.symm j := fun h' => h (eB.symm.injective h')
    simp [h, this]

lemma best_C (eB : LB k x y ≃ Fin S) (eC : LC k x y ≃ Fin R) (s t : ℝ) (i j : Fin R) :
    stateC (best eB eC s t) i j = if i = j then (wC s t (eC.symm i) : ℂ) else 0 := by
  have : stateC (best eB eC s t) i j
      = ((∑ a, ∑ b, glued s t a b (eC.symm i) * glued s t a b (eC.symm j) : ℝ) : ℂ) := by
    unfold stateC best
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp eB.symm]
    simp only [Complex.conj_ofReal]
  rw [this, glued_C]
  by_cases h : i = j
  · subst h; simp
  · have : eC.symm i ≠ eC.symm j := fun h' => h (eC.symm.injective h')
    simp [h, this]

/-- the eigenvalue of A -/
noncomputable def wA (k x y : ℕ) (s t : ℝ) : ℝ :=
  x * (s ^ 2 * (k * (k + 1) / 2)) + y * (t ^ 2 * ((k + 1) * (k + 2) / 2))

lemma best_A (eB : LB k x y ≃ Fin S) (eC : LC k x y ≃ Fin R) (s t : ℝ) (i j : Fin 2) :
    stateA (best eB eC s t) i j = if i = j then (wA k x y s t : ℂ) else 0 := by
  have : stateA (best eB eC s t) i j
      = ((∑ b : LB k x y, ∑ c : LC k x y, glued s t i b c * glued s t j b c : ℝ) : ℂ) := by
    unfold stateA best
    push_cast
    rw [← Equiv.sum_comp eB.symm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Equiv.sum_comp eC.symm]
    simp only [Complex.conj_ofReal]
  rw [this, glued_A]
  by_cases h : i = j <;> simp [h, wA]

theorem best_even (eB : LB k x y ≃ Fin S) (eC : LC k x y ≃ Fin R) {s t p q cB cC : ℝ}
    (hA : 0 < wA k x y s t) (hB : 0 < cB) (hC : 0 < cC)
    (h1 : 0 < x → cB * Real.exp (-p) ≤ s ^ 2 * k ∧ s ^ 2 * k ≤ cB * Real.exp p)
    (h2 : 0 < y → cB * Real.exp (-p) ≤ t ^ 2 * (k + 1) ∧ t ^ 2 * (k + 1) ≤ cB * Real.exp p)
    (h3 : 0 < x → cC * Real.exp (-q) ≤ s ^ 2 * (k + 1) ∧ s ^ 2 * (k + 1) ≤ cC * Real.exp q)
    (h4 : 0 < y → cC * Real.exp (-q) ≤ t ^ 2 * (k + 2) ∧ t ^ 2 * (k + 2) ≤ cC * Real.exp q) :
    OffBy 0 (stateA (best eB eC s t)) ∧ OffBy p (stateB (best eB eC s t)) ∧ OffBy q (stateC (best eB eC s t)) := by
  refine ⟨⟨_, hA, between_diag (fun _ => wA k x y s t) (best_A eB eC s t) fun _ => by simp⟩,
    ⟨cB, hB, between_diag _ (best_B eB eC s t) fun i => ?_⟩, ⟨cC, hC, between_diag _ (best_C eB eC s t) fun i => ?_⟩⟩
  · rcases eB.symm i with ⟨u, _⟩ | ⟨u, _⟩
    · exact h1 (Fin.pos u)
    · exact h2 (Fin.pos u)
  · rcases eC.symm i with ⟨u, _⟩ | ⟨u, _⟩
    · exact h3 (Fin.pos u)
    · exact h4 (Fin.pos u)

end WhatIsnt
