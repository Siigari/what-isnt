import WhatIsnt.Shadow

open Matrix Finset
open scoped ComplexConjugate

namespace WhatIsnt

/-! ## Three levels in C: the matrices of the cross product -/

/-- the three matrices of the cross product -/
def eps : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![0, 0, 0; 0, 0, 1; 0, -1, 0], !![0, 0, -1; 0, 0, 0; 1, 0, 0], !![0, 1, 0; -1, 0, 0; 0, 0, 0]]

lemma eps_transpose (m : Fin 3) : (eps m)ᵀ = -eps m := by
  ext i j; fin_cases m <;> fin_cases i <;> fin_cases j <;> simp [eps]

lemma eps_conj (m : Fin 3) : (eps m)ᴴ = -eps m := by
  ext i j; fin_cases m <;> fin_cases i <;> fin_cases j <;> simp [eps, conjTranspose_apply]

lemma eps_sandwich (X : Matrix (Fin 3) (Fin 3) ℂ) :
    ∑ m, eps m * X * eps m = Xᵀ - trace X • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j
  simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, trace, diag_apply]
  fin_cases i <;> fin_cases j <;> simp [eps] <;> ring

lemma eps_mul (m n k q : Fin 3) :
    (eps m * eps n) k q = (if m = q ∧ k = n then 1 else 0) - (if m = n ∧ k = q then 1 else 0) := by
  fin_cases m <;> fin_cases n <;> fin_cases k <;> fin_cases q <;> simp [eps, Matrix.mul_apply, Fin.sum_univ_three]

lemma eps_trace (G H : Matrix (Fin 3) (Fin 3) ℂ) (m n : Fin 3) :
    trace ((eps m)ᴴ * Gᵀ * eps n * H) = (if m = n then trace G * trace H - trace (G * H) else 0)
      - trace H * G m n - trace G * H m n + (G * H) m n + (H * G) m n := by
  rw [eps_conj]
  simp only [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.neg_apply, transpose_apply]
  fin_cases m <;> fin_cases n <;> simp [eps] <;> ring

/-! ## The two further rules for a system C with three levels -/

variable {d : ℕ} {V : Two → Matrix (Fin 3) (Fin d) ℂ}

/-- entrywise complex conjugate -/
def cj {p q : Type*} (X : Matrix p q ℂ) : Matrix p q ℂ := (Xᴴ)ᵀ

lemma cj_cj {p q : Type*} (X : Matrix p q ℂ) : cj (cj X) = X := by ext i j; simp [cj]
lemma cj_mul {p q r : Type*} [Fintype q] (X : Matrix p q ℂ) (Z : Matrix q r ℂ) : cj (X * Z) = cj X * cj Z := by
  simp [cj, conjTranspose_mul, transpose_mul]
lemma cj_sum {p q ι : Type*} (s : Finset ι) (f : ι → Matrix p q ℂ) : cj (∑ i ∈ s, f i) = ∑ i ∈ s, cj (f i) := by
  simp [cj, conjTranspose_sum, transpose_sum]
lemma cj_smul {p q : Type*} (z : ℂ) (X : Matrix p q ℂ) : cj (z • X) = star z • cj X := by
  simp [cj, conjTranspose_smul, transpose_smul]
lemma cj_eps (m : Fin 3) : cj (eps m) = eps m := by rw [cj, eps_conj, transpose_neg, eps_transpose, neg_neg]
lemma cj_anti {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (h : Aᵀ = -A) : cj A = -Aᴴ := by
  have : cj A = (Aᵀ)ᴴ := rfl
  rw [this, h, conjTranspose_neg]

/-- the first rule, complex conjugated -/
lemma Fine.back_conj (h : Fine V) (x : Two) :
    ∑ n, eps n * V x * (shadow eps V n)ᴴ = ((d : ℂ) / 4 - 1) • cj (tw V x) := by
  have h0 := congrArg cj (h.back eps eps_sandwich (turn x))
  have e : ((tw V (turn x))ᴴ)ᵀ = cj (sg x • V x) := by rw [tw_turn]; rfl
  simp only [e, cj_sum, cj_mul, cj_cj, cj_eps, cj_smul, star_sg, cj_anti (shadow_transpose eps V eps_transpose _)] at h0
  have h1 : star (1 - (d : ℂ) / 4) = 1 - (d : ℂ) / 4 := by simp
  rw [h1] at h0
  have h2 : cj (tw V x) = sg x • cj (V (turn x)) := by rw [tw, cj_smul, star_sg]
  have h3 : ∑ n, eps n * V x * (shadow eps V n)ᴴ = -(sg x • ∑ m, eps m * (sg x • V x) * -(shadow eps V m)ᴴ) := by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, sg_sg, one_smul, Matrix.mul_neg, neg_neg]
  rw [h3, h0, h2, smul_smul, smul_smul, ← neg_smul]
  congr 1; ring

/-- third rule: `Y ↦ ∑ m, Y m (A k)ᴴ (A m)` multiplies the state by a number -/
lemma Fine.third (h : Fine V) (x : Two) (k : Fin 3) (j : Fin d) :
    ∑ m, (V x * ((shadow eps V k)ᴴ * shadow eps V m)) m j = (((d : ℂ) / 4 - 1) * (2 - (d : ℂ) / 4)) * V x k j := by
  have h1 := h.back eps eps_sandwich x
  have h2 := h.back_conj x
  have h3 : (((d : ℂ) / 4 - 1) * (1 - (d : ℂ) / 4)) • V x
      = ∑ m, ∑ n, (eps m * eps n) * (V x * ((shadow eps V n)ᴴ * shadow eps V m)) := by
    rw [← smul_smul, ← h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : ((tw V x)ᴴ)ᵀ = cj (tw V x) := rfl
    rw [this, ← Matrix.smul_mul, ← Matrix.mul_smul, ← h2, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun n _ => by simp only [Matrix.mul_assoc]
  have h4 := congrFun (congrFun h3 k) j
  have h5 : ∀ (m n : Fin 3) (F : Matrix (Fin 3) (Fin d) ℂ), ((eps m * eps n) * F) k j
      = (if n = k then F m j else 0) - (if n = m then F k j else 0) := by
    intro m n F
    rw [Matrix.mul_apply]
    simp only [eps_mul, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
    congr 1
    · by_cases hk : n = k
      · subst hk; simp
      · have : ¬ k = n := fun e => hk e.symm
        simp [hk, this]
    · by_cases hm : n = m
      · subst hm; simp
      · have : ¬ m = n := fun e => hm e.symm
        simp [hm, this]
  have h6 : ∑ m, (V x * ((shadow eps V m)ᴴ * shadow eps V m)) k j = ((d : ℂ) / 4 - 1) * V x k j := by
    rw [← Matrix.sum_apply, ← Matrix.mul_sum, h.square eps eps_sandwich eps_conj, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, h5, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, h6] at h4
  linear_combination -h4

/-- fourth rule: the three matrices are orthogonal and equally long -/
lemma Fine.fourth (h : Fine V) (h4 : ∑ x, V x * (V x)ᴴ = ((d : ℂ) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) (m n : Fin 3) :
    trace ((shadow eps V m)ᴴ * shadow eps V n) = if m = n then (d : ℂ) * (d - 4) / 12 else 0 := by
  have e1 : ∀ x y, trace (((V x)ᵀ * eps m * tw V x)ᴴ * ((V y)ᵀ * eps n * tw V y))
      = trace ((eps m)ᴴ * (V y * (V x)ᴴ)ᵀ * eps n * (V x * (V y)ᴴ)) := by
    intro x y
    rw [h.swap x y, transpose_mul]
    have : ((V x)ᴴ)ᵀ = ((V x)ᵀ)ᴴ := rfl
    rw [this, conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e2 : trace ((shadow eps V m)ᴴ * shadow eps V n)
      = ∑ x, ∑ y, trace ((eps m)ᴴ * (V y * (V x)ᴴ)ᵀ * eps n * (V x * (V y)ᴴ)) := by
    unfold shadow
    rw [conjTranspose_sum, Matrix.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_sum, trace_sum]
    exact Finset.sum_congr rfl fun y _ => e1 x y
  have g1 : ∑ x, ∑ y, trace (V y * (V x)ᴴ) * trace (V x * (V y)ᴴ) = (d : ℂ) ^ 2 / 4 := by
    have : ∀ x, ∑ y, trace (V y * (V x)ᴴ) * trace (V x * (V y)ᴴ) = ((d : ℂ) / 4) ^ 2 := by
      intro x
      rw [Finset.sum_eq_single x (fun y _ hy => by rw [h.tr y x, if_neg hy, zero_mul]) (by simp), h.tr x x, if_pos rfl]; ring
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    simp only [nsmul_eq_mul]; push_cast; ring
  have g2 : ∑ x, ∑ y, trace (V y * (V x)ᴴ * (V x * (V y)ᴴ)) = (d : ℂ) := by
    rw [Finset.sum_comm]
    have : ∀ y, ∑ x, trace (V y * (V x)ᴴ * (V x * (V y)ᴴ)) = (d : ℂ) / 4 := by
      intro y
      have e : ∀ x, V y * (V x)ᴴ * (V x * (V y)ᴴ) = V y * ((V x)ᴴ * V x) * (V y)ᴴ := fun x => by simp only [Matrix.mul_assoc]
      simp only [e]
      rw [← trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, h.one, Matrix.mul_one, h.tr y y, if_pos rfl]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    simp only [nsmul_eq_mul]; push_cast; ring
  have h4' : ∑ x, (V x * (V x)ᴴ) m n = if m = n then (d : ℂ) / 3 else 0 := by
    have := congrFun (congrFun h4 m) n
    rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply] at this
    rw [this]; split <;> simp
  have g3 : ∑ x, ∑ y, trace (V x * (V y)ᴴ) * (V y * (V x)ᴴ) m n = if m = n then (d : ℂ) ^ 2 / 12 else 0 := by
    have : ∀ x, ∑ y, trace (V x * (V y)ᴴ) * (V y * (V x)ᴴ) m n = (d : ℂ) / 4 * (V x * (V x)ᴴ) m n := by
      intro x
      rw [Finset.sum_eq_single x (fun y _ hy => by rw [h.tr x y, if_neg hy.symm, zero_mul]) (by simp), h.tr x x, if_pos rfl]
    simp only [this]
    rw [← Finset.mul_sum, h4']; split <;> ring
  have g4 : ∑ x, ∑ y, trace (V y * (V x)ᴴ) * (V x * (V y)ᴴ) m n = if m = n then (d : ℂ) ^ 2 / 12 else 0 := by
    have : ∀ x, ∑ y, trace (V y * (V x)ᴴ) * (V x * (V y)ᴴ) m n = (d : ℂ) / 4 * (V x * (V x)ᴴ) m n := by
      intro x
      rw [Finset.sum_eq_single x (fun y _ hy => by rw [h.tr y x, if_neg hy, zero_mul]) (by simp), h.tr x x, if_pos rfl]
    simp only [this]
    rw [← Finset.mul_sum, h4']; split <;> ring
  have g5 : ∑ x, ∑ y, (V y * (V x)ᴴ * (V x * (V y)ᴴ)) m n = if m = n then (d : ℂ) / 3 else 0 := by
    rw [Finset.sum_comm, ← h4']
    refine Finset.sum_congr rfl fun y _ => ?_
    have e : ∀ x, V y * (V x)ᴴ * (V x * (V y)ᴴ) = V y * ((V x)ᴴ * V x) * (V y)ᴴ := fun x => by simp only [Matrix.mul_assoc]
    simp only [e]
    rw [← Matrix.sum_apply, ← Matrix.sum_mul, ← Matrix.mul_sum, h.one, Matrix.mul_one]
  have g6 : ∑ x, ∑ y, (V x * (V y)ᴴ * (V y * (V x)ᴴ)) m n = if m = n then (d : ℂ) / 3 else 0 := by
    rw [← h4']
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : ∀ y, V x * (V y)ᴴ * (V y * (V x)ᴴ) = V x * ((V y)ᴴ * V y) * (V x)ᴴ := fun y => by simp only [Matrix.mul_assoc]
    simp only [e]
    rw [← Matrix.sum_apply, ← Matrix.sum_mul, ← Matrix.mul_sum, h.one, Matrix.mul_one]
  rw [e2]
  simp only [eps_trace, Finset.sum_add_distrib, Finset.sum_sub_distrib, g3, g4, g5, g6]
  by_cases hmn : m = n
  · simp only [hmn, if_true, Finset.sum_sub_distrib, g1, g2]; ring
  · simp [hmn]

end WhatIsnt
