import WhatIsnt.Shadow
import WhatIsnt.Pairs
import WhatIsnt.Three
import WhatIsnt.Room
import WhatIsnt.Columns

open Matrix Finset
open scoped ComplexConjugate

namespace WhatIsnt

/-! ## Projectors with even parts -/

/-- `P` projects onto a `d`-dimensional space of A ⊗ B ⊗ C (two qubits and `c` levels),
and every two of A, B, C together are maximally mixed. -/
structure EvenProjector (c d : ℕ) (P : Matrix (Two × Fin c) (Two × Fin c) ℂ) : Prop where
  herm : Pᴴ = P
  idem : P * P = P
  ab : ∀ x y : Two, ∑ k, P (x, k) (y, k) = if x = y then (d : ℂ) / 4 else 0
  ac : ∀ a a' k l, ∑ b, P ((a, b), k) ((a', b), l) = if a = a' ∧ k = l then (d : ℂ) / (2 * c) else 0
  bc : ∀ b b' k l, ∑ a, P ((a, b), k) ((a, b'), l) = if b = b' ∧ k = l then (d : ℂ) / (2 * c) else 0

variable {c d : ℕ} {P : Matrix (Two × Fin c) (Two × Fin c) ℂ}

lemma EvenProjector.trace_eq (h : EvenProjector c d P) : trace P = d := by
  rw [trace, Fintype.sum_prod_type]
  simp only [diag_apply, h.ab, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast; ring

/-- the mirror image: with `P` also `1 - P` is even, of dimension `4 c - d` -/
lemma EvenProjector.mirror (h : EvenProjector c d P) (hc : c ≠ 0) (hd : d ≤ 4 * c) :
    EvenProjector c (4 * c - d) (1 - P) where
  herm := by rw [conjTranspose_sub, conjTranspose_one, h.herm]
  idem := by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h.idem]; simp
  ab x y := by
    simp only [Matrix.sub_apply, Finset.sum_sub_distrib, h.ab]
    by_cases hxy : x = y
    · subst hxy; simp [Nat.cast_sub hd]; ring
    · simp [hxy]
  ac a a' k l := by
    have hc' : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc
    simp only [Matrix.sub_apply, Finset.sum_sub_distrib, h.ac]
    by_cases hh : a = a' ∧ k = l
    · obtain ⟨rfl, rfl⟩ := hh
      simp [Nat.cast_sub hd]; field_simp; ring
    · rw [if_neg hh, if_neg hh]
      have : ∀ b, (1 : Matrix (Two × Fin c) (Two × Fin c) ℂ) ((a, b), k) ((a', b), l) = 0 := fun b => by
        rw [Matrix.one_apply, if_neg]; intro e; simp only [Prod.mk.injEq] at e; exact hh ⟨e.1.1, e.2⟩
      simp [this]
  bc b b' k l := by
    have hc' : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc
    simp only [Matrix.sub_apply, Finset.sum_sub_distrib, h.bc]
    by_cases hh : b = b' ∧ k = l
    · obtain ⟨rfl, rfl⟩ := hh
      simp [Nat.cast_sub hd]; field_simp; ring
    · rw [if_neg hh, if_neg hh]
      have : ∀ a, (1 : Matrix (Two × Fin c) (Two × Fin c) ℂ) ((a, b), k) ((a, b'), l) = 0 := fun a => by
        rw [Matrix.one_apply, if_neg]; intro e; simp only [Prod.mk.injEq] at e; exact hh ⟨e.1.2, e.2⟩
      simp [this]

/-- turning both qubits over transposes `P` on them -/
lemma EvenProjector.flip (h : EvenProjector c d P) (x y : Two) (k l : Fin c) :
    P (x, k) (y, l) = sg y * sg x * P (turn y, k) (turn x, l) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨a', b'⟩ := y
  have hac := fun a a' => h.ac a a' k l
  have hbc := fun b b' => h.bc b b' k l
  simp only [Fin.sum_univ_two] at hac hbc
  have a00 := hac 0 0; have a01 := hac 0 1; have a10 := hac 1 0; have a11 := hac 1 1
  have b00 := hbc 0 0; have b01 := hbc 0 1; have b10 := hbc 1 0; have b11 := hbc 1 1
  simp only [Fin.isValue, zero_ne_one, one_ne_zero, false_and, if_false, true_and] at a00 a01 a10 a11 b00 b01 b10 b11
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [turn, sg, Fin.rev] <;>
    first
      | linear_combination a00 - b11
      | linear_combination b01
      | linear_combination b10
      | linear_combination a01
      | linear_combination a10
      | linear_combination a00 - b00
      | linear_combination b00 - a00
      | linear_combination a11 - b00

/-- the columns of an even projector -/
lemma EvenProjector.exists_fine (h : EvenProjector c d P) :
    ∃ V : Two → Matrix (Fin c) (Fin d) ℂ, Fine V ∧ ∀ x y k l, (V x * (V y)ᴴ) k l = P (x, k) (y, l) := by
  obtain ⟨W, hW1, hW2⟩ := exists_factor d P h.herm h.idem h.trace_eq
  have e : ∀ x y k l, ((Matrix.of fun k i => W (x, k) i : Matrix (Fin c) (Fin d) ℂ)
      * (Matrix.of fun k i => W (y, k) i : Matrix (Fin c) (Fin d) ℂ)ᴴ) k l = P (x, k) (y, l) := by
    intro x y k l
    rw [← hW1, Matrix.mul_apply, Matrix.mul_apply]; rfl
  refine ⟨fun x => Matrix.of fun k i => W (x, k) i, ⟨?_, ?_, ?_⟩, e⟩
  · rw [← hW2]
    ext i j
    rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type (f := fun p => Wᴴ i p * W p j)]
    exact Finset.sum_congr rfl fun x _ => by rw [Matrix.mul_apply]; rfl
  · intro x y
    ext k l
    simp only [tw, conjTranspose_smul, star_sg, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, e]
    rw [h.flip x y k l]; ring
  · intro x y
    simp only [trace, diag_apply, e]
    exact h.ab x y

/-- **The first length.** The shadow has the squared length `(d / 4 - 1) d`, which must not be negative. -/
lemma Fine.first_length {M : Type} [Fintype M] {E : M → Matrix (Fin c) (Fin c) ℂ} {V : Two → Matrix (Fin c) (Fin d) ℂ}
    (h : Fine V) (hE : ∀ X, ∑ m, E m * X * E m = Xᵀ - trace X • (1 : Matrix (Fin c) (Fin c) ℂ))
    (hE' : ∀ m, (E m)ᴴ = -E m) : 0 ≤ ((d : ℝ) / 4 - 1) * d := by
  have h1 := congrArg trace (h.square E hE hE')
  rw [trace_sum, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at h1
  have h2 : ∀ m, trace ((shadow E V m)ᴴ * shadow E V m)
      = ((∑ i, ∑ j, Complex.normSq ((shadow E V m)ᴴ i j) : ℝ) : ℂ) := fun m => by
    have := trace_mul_conjTranspose_eq ((shadow E V m)ᴴ)
    rwa [conjTranspose_conjTranspose] at this
  simp only [h2] at h1
  have h3 : ∑ m, ∑ i, ∑ j, Complex.normSq ((shadow E V m)ᴴ i j) = ((d : ℝ) / 4 - 1) * d := by
    apply Complex.ofReal_injective
    push_cast at h1 ⊢
    exact h1
  rw [← h3]
  exact Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

/-- **Theorem 8 (i).** Fewer than four levels are impossible, whatever C is. -/
theorem EvenProjector.four_le (h : EvenProjector c d P) (h0 : 0 < d) : 4 ≤ d := by
  obtain ⟨V, hV, -⟩ := h.exists_fine
  have := hV.first_length pairs_sandwich pairs_conj
  by_contra hd
  have h1 : (d : ℝ) ≤ 3 := by exact_mod_cast (by omega : d ≤ 3)
  have h2 : (1 : ℝ) ≤ d := by exact_mod_cast h0
  nlinarith

/-- The same for the mirror image. -/
theorem EvenProjector.le_sub_four (h : EvenProjector c d P) (hc : c ≠ 0) (hd : d < 4 * c) : d ≤ 4 * c - 4 := by
  have := (h.mirror hc hd.le).four_le (by omega)
  omega

/-- **Theorem 8 (ii).** With three levels in C also five is impossible: there is no room. -/
theorem not_even_five {P : Matrix (Two × Fin 3) (Two × Fin 3) ℂ} : ¬ EvenProjector 3 5 P := by
  intro h
  obtain ⟨V, hV, hP⟩ := h.exists_fine
  have h4 : ∑ x, V x * (V x)ᴴ = (((5 : ℕ) : ℂ) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext k l
    rw [Matrix.sum_apply]
    simp only [hP, Fintype.sum_prod_type, h.ac, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, true_and]
    by_cases hkl : k = l
    · simp [hkl]; norm_num
    · simp [hkl]
  have hY : ∀ x, V x = 0 := by
    intro x
    refine no_room (Y := V x) (A := fun m => shadow eps V m) ?_ ?_ ?_ ?_
    · intro m i j
      exact congrFun (congrFun (shadow_transpose eps V eps_transpose m) i) j
    · intro j k
      have := congrFun (congrFun (hV.square eps eps_sandwich eps_conj) j) k
      rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply] at this
      simp only [Matrix.mul_apply, conjTranspose_apply] at this
      rw [this]; split <;> norm_num
    · intro m n
      have := hV.fourth h4 m n
      simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply] at this
      rw [Finset.sum_comm, this]; split <;> norm_num
    · intro n k
      have := hV.third x n k
      simp only [Matrix.mul_apply, conjTranspose_apply, Finset.mul_sum, ← mul_assoc] at this
      rw [this]; norm_num
  have h1 := hV.one
  simp only [hY, Matrix.mul_zero, Finset.sum_const_zero] at h1
  have := congrFun (congrFun h1 0) 0
  simp at this

/-- The mirror image of the last one. -/
theorem not_even_seven {P : Matrix (Two × Fin 3) (Two × Fin 3) ℂ} : ¬ EvenProjector 3 7 P :=
  fun h => not_even_five (h.mirror (by norm_num) (by norm_num))

end WhatIsnt
