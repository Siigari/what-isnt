import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Matrix Finset
open scoped ComplexConjugate

namespace WhatIsnt

/-- `trace (X Xᴴ)` is the sum of the squared absolute values of the entries -/
lemma trace_mul_conjTranspose_eq {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℂ) :
    trace (X * Xᴴ) = ((∑ i, ∑ j, Complex.normSq (X i j) : ℝ) : ℂ) := by
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact Complex.mul_conj (X i j)

lemma eq_zero_of_trace {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℂ) (h : trace (X * Xᴴ) = 0) : X = 0 := by
  rw [trace_mul_conjTranspose_eq] at h
  have h' : ∑ i, ∑ j, Complex.normSq (X i j) = 0 := by exact_mod_cast h
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (X i j))).mp h'
  ext i j
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (X i j))).mp (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp h2

/-- A projector whose trace is the whole number `r` is `W Wᴴ` with `r` orthonormal columns. (Gram and Schmidt.) -/
lemma exists_factor {J : Type} [Fintype J] [DecidableEq J] :
    ∀ (r : ℕ) (Q : Matrix J J ℂ), Qᴴ = Q → Q * Q = Q → trace Q = (r : ℂ) →
      ∃ W : Matrix J (Fin r) ℂ, W * Wᴴ = Q ∧ Wᴴ * W = 1 := by
  intro r
  induction r with
  | zero =>
    intro Q h1 h2 h3
    have hQ : Q = 0 := eq_zero_of_trace Q (by rw [h1, h2, h3]; simp)
    exact ⟨0, by simp [hQ], by ext i; exact i.elim0⟩
  | succ r ih =>
    intro Q h1 h2 h3
    obtain ⟨j, hj⟩ : ∃ j, Q j j ≠ 0 := by
      by_contra hc
      push Not at hc
      have : trace Q = 0 := by simp [trace, hc]
      rw [h3] at this
      exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)) this
    have hh : ∀ i k, star (Q i k) = Q k i := fun i k => congrFun (congrFun h1 k) i
    set t : ℝ := ∑ i, Complex.normSq (Q i j) with ht
    have hjt : Q j j = (t : ℂ) := by
      have : (Q * Q) j j = Q j j := by rw [h2]
      rw [← this, Matrix.mul_apply, ht]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hh i j, mul_comm]
      exact Complex.mul_conj (Q i j)
    have ht0 : 0 < t := by
      have h0 : 0 ≤ t := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
      refine lt_of_le_of_ne h0 fun h => hj ?_
      rw [hjt, ← h]; simp
    set s : ℂ := ((Real.sqrt t : ℝ) : ℂ) with hs
    have hss : s * s = Q j j := by
      rw [hjt, hs, ← Complex.ofReal_mul, Real.mul_self_sqrt ht0.le]
    have hs0 : s ≠ 0 := fun h => hj (by rw [← hss, h, mul_zero])
    have hsr : star s = s := Complex.conj_ofReal _
    -- the first column
    set u : Matrix J (Fin 1) ℂ := Matrix.of fun i _ => Q i j * s⁻¹ with hudef
    have ua : ∀ i k, u i k = Q i j * s⁻¹ := fun i k => rfl
    have hsi : star s⁻¹ = s⁻¹ := by rw [star_inv₀, hsr]
    have hu : Q * u = u := by
      ext i k
      have : (Q * Q) i j = Q i j := by rw [h2]
      rw [Matrix.mul_apply] at this ⊢
      simp only [ua, ← mul_assoc]
      rw [← Finset.sum_mul, this]
    have huu : uᴴ * u = 1 := by
      ext a b
      have hab : a = b := Subsingleton.elim a b
      subst hab
      have h5 : (Q * Q) j j = Q j j := by rw [h2]
      rw [Matrix.mul_apply] at h5
      rw [Matrix.mul_apply, Matrix.one_apply_eq]
      simp only [conjTranspose_apply, ua, star_mul', hsi, hh]
      have h6 : ∀ i, Q j i * s⁻¹ * (Q i j * s⁻¹) = Q j i * Q i j * (s⁻¹ * s⁻¹) := fun i => by ring
      simp only [h6]
      rw [← Finset.sum_mul, h5, ← mul_inv, hss, mul_inv_cancel₀ hj]
    have hu' : uᴴ * Q = uᴴ := by
      have := congrArg conjTranspose hu
      rwa [conjTranspose_mul, h1] at this
    obtain ⟨W, hW1, hW2⟩ := ih (Q - u * uᴴ)
      (by rw [conjTranspose_sub, h1, conjTranspose_mul, conjTranspose_conjTranspose])
      (by
        have e1 : Q * (u * uᴴ) = u * uᴴ := by rw [← Matrix.mul_assoc, hu]
        have e2 : u * uᴴ * Q = u * uᴴ := by rw [Matrix.mul_assoc, hu']
        have e3 : u * uᴴ * (u * uᴴ) = u * uᴴ := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc uᴴ, huu, Matrix.one_mul]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h2, e1, e2, e3]; abel)
      (by
        rw [trace_sub, h3, trace_mul_comm, huu]; simp)
    have hWu : Wᴴ * u = 0 := by
      have e : W * (Wᴴ * u) = 0 := by
        rw [← Matrix.mul_assoc, hW1, Matrix.sub_mul, hu, Matrix.mul_assoc, huu, Matrix.mul_one, sub_self]
      calc Wᴴ * u = Wᴴ * W * (Wᴴ * u) := by rw [hW2, Matrix.one_mul]
        _ = 0 := by rw [Matrix.mul_assoc, e, Matrix.mul_zero]
    refine ⟨Matrix.of fun i (k : Fin (r + 1)) => (Fin.cons (u i 0) (W i) : Fin (r + 1) → ℂ) k, ?_, ?_⟩
    · ext a b
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      have := congrFun (congrFun hW1 a) b
      rw [Matrix.mul_apply] at this
      simp only [conjTranspose_apply, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ] at this ⊢
      rw [this]
      simp [Matrix.mul_apply]
    · ext a b
      rw [Matrix.mul_apply]
      simp only [conjTranspose_apply, Matrix.of_apply]
      refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
      · have := congrFun (congrFun huu 0) 0
        rw [Matrix.mul_apply] at this
        simpa using this
      · have := congrArg star (congrFun (congrFun hWu b) 0)
        rw [Matrix.mul_apply] at this
        simp only [conjTranspose_apply, star_sum, star_mul', star_star, Matrix.zero_apply, star_zero] at this
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [Matrix.one_apply_ne (Fin.succ_ne_zero b).symm, ← this]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      · have := congrFun (congrFun hWu a) 0
        rw [Matrix.mul_apply] at this
        simp only [conjTranspose_apply, Matrix.zero_apply] at this
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [Matrix.one_apply_ne (Fin.succ_ne_zero a), ← this]
      · have := congrFun (congrFun hW2 a) b
        rw [Matrix.mul_apply] at this
        simp only [conjTranspose_apply] at this
        simp only [Fin.cons_succ]
        rw [this, Matrix.one_apply, Matrix.one_apply]
        simp [Fin.succ_inj]

end WhatIsnt
