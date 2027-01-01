import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# What goes from `P` arrives in `Q`

If several maps send all of `P` into `Q`, then `Q` has to carry at least as much weight as `P`.
-/

open Module Finset
open scoped InnerProductSpace

namespace WhatIsnt

variable {E F ι : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem weight_le (T : ι → (E →ₗ[ℂ] F)) (T' : ι → (F →ₗ[ℂ] E)) (adj : ∀ a x y, ⟪T a x, y⟫_ℂ = ⟪x, T' a y⟫_ℂ)
    (P : Submodule ℂ E) (Q : Submodule ℂ F) (hPQ : ∀ a, ∀ x ∈ P, T a x ∈ Q) {m M : ℝ}
    (hm : ∀ x, m * ‖x‖ ^ 2 ≤ ∑ a, ‖T a x‖ ^ 2) (hM : ∀ y, ∑ a, ‖T' a y‖ ^ 2 ≤ M * ‖y‖ ^ 2) :
    m * finrank ℂ P ≤ M * finrank ℂ Q := by
  let p := stdOrthonormalBasis ℂ P
  let q := stdOrthonormalBasis ℂ Q
  have np : ∀ i, ‖(p i : E)‖ = 1 := fun i => p.orthonormal.1 i
  have nq : ∀ i, ‖(q i : F)‖ = 1 := fun i => q.orthonormal.1 i
  have op : Orthonormal ℂ (fun i => (p i : E)) := p.orthonormal.comp_linearIsometry P.subtypeₗᵢ
  -- the length of a vector in `Q`, measured along `q`
  have parseval : ∀ a i, ‖T a (p i)‖ ^ 2 = ∑ j, ‖⟪(p i : E), T' a (q j)⟫_ℂ‖ ^ 2 := by
    intro a i
    have h := q.sum_sq_norm_inner_right ⟨T a (p i), hPQ a _ (p i).2⟩
    calc ‖T a (p i)‖ ^ 2 = ∑ j, ‖⟪q j, (⟨T a (p i), hPQ a _ (p i).2⟩ : Q)⟫_ℂ‖ ^ 2 := h.symm
      _ = ∑ j, ‖⟪(p i : E), T' a (q j)⟫_ℂ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Submodule.coe_inner, ← adj, norm_inner_symm]
  calc m * finrank ℂ P = ∑ i, m * ‖(p i : E)‖ ^ 2 := by simp [np, mul_comm]
    _ ≤ ∑ i, ∑ a, ‖T a (p i)‖ ^ 2 := Finset.sum_le_sum fun i _ => hm _
    _ = ∑ i, ∑ a, ∑ j, ‖⟪(p i : E), T' a (q j)⟫_ℂ‖ ^ 2 := by simp only [parseval]
    _ = ∑ j, ∑ a, ∑ i, ‖⟪(p i : E), T' a (q j)⟫_ℂ‖ ^ 2 := by
      rw [Finset.sum_comm, Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    _ ≤ ∑ j, ∑ a, ‖T' a (q j)‖ ^ 2 :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => op.sum_inner_products_le (s := Finset.univ) _
    _ ≤ ∑ j, M * ‖(q j : F)‖ ^ 2 := Finset.sum_le_sum fun j _ => hM _
    _ = M * finrank ℂ Q := by simp [nq, mul_comm]

end WhatIsnt
