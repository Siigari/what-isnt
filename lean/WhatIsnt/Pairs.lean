import WhatIsnt.Shadow

open Matrix Finset
open scoped ComplexConjugate

namespace WhatIsnt

variable {c : ℕ}

/-- for a system C with `c` levels there is one matrix for every pair of levels `k < l`: `|k⟩⟨l| - |l⟩⟨k|` -/
def pairs (p : Fin c × Fin c) : Matrix (Fin c) (Fin c) ℂ :=
  if p.1 < p.2 then Matrix.single p.1 p.2 1 - Matrix.single p.2 p.1 1 else 0

lemma pairs_conj (p : Fin c × Fin c) : (pairs p)ᴴ = -pairs p := by
  unfold pairs
  split
  · rw [conjTranspose_sub, conjTranspose_single, conjTranspose_single, star_one, neg_sub]
  · simp

lemma pairs_sandwich (X : Matrix (Fin c) (Fin c) ℂ) :
    ∑ p, pairs p * X * pairs p = Xᵀ - trace X • (1 : Matrix (Fin c) (Fin c) ℂ) := by
  -- without the condition `k < l` everything is counted twice
  let S : Fin c → Fin c → Matrix (Fin c) (Fin c) ℂ := fun k l =>
    (Matrix.single k l 1 - Matrix.single l k 1) * X * (Matrix.single k l 1 - Matrix.single l k 1)
  have h1 : ∑ p, pairs p * X * pairs p = ∑ k, ∑ l, if k < l then S k l else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases h : k < l <;> simp [pairs, S, h]
  have h2 : ∑ k, ∑ l, (if k < l then S k l else 0) = ∑ k, ∑ l, if l < k then S k l else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have : S l k = S k l := by
      simp only [S]
      rw [← neg_sub (Matrix.single k l (1 : ℂ)) (Matrix.single l k 1), Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [this]
  have h3 : ∑ k, ∑ l, (if k < l then S k l else 0) + ∑ k, ∑ l, (if k < l then S k l else 0) = ∑ k, ∑ l, S k l := by
    nth_rewrite 2 [h2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases lt_trichotomy k l with hl | hl | hl
    · simp [hl, hl.not_gt]
    · simp [hl, S]
    · simp [hl, hl.not_gt]
  have h4 : ∑ k, ∑ l, S k l = (2 : ℂ) • (Xᵀ - trace X • (1 : Matrix (Fin c) (Fin c) ℂ)) := by
    ext i j
    simp only [S, Matrix.sum_apply, Matrix.sub_mul, Matrix.mul_sub, Matrix.single_mul_mul_single, one_mul, mul_one,
      Matrix.sub_apply, Matrix.single_apply, ite_and, Matrix.smul_apply, Matrix.one_apply, transpose_apply, smul_eq_mul,
      trace, diag_apply]
    by_cases hij : i = j
    · subst hij; simp [Finset.sum_sub_distrib]; ring
    · simp [Finset.sum_sub_distrib, hij]; ring
  rw [h1]
  rw [h4, ← two_smul ℂ] at h3
  exact smul_right_injective _ (two_ne_zero' ℂ) h3

end WhatIsnt
