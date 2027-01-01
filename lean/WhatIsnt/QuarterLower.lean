import WhatIsnt.QuarterStatement
import WhatIsnt.TwoSpaces
import WhatIsnt.Count

/-!
# Nothing is closer than a quarter

The two levels of the qubit give two maps from B to C. `two_spaces` finds a part `P` of B that goes into a part `Q` of C that is
too small for it. So either the levels in `P` get too little, or those in `Q` get too much. For the rest it is the other way round.
-/

open Finset Module
open scoped ComplexConjugate InnerProductSpace

namespace WhatIsnt

variable {S R : ℕ}

lemma swap4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (F : α → β → γ → δ → ℂ) :
    ∑ i, ∑ j, ∑ a, ∑ c, F i j a c = ∑ a, ∑ c, ∑ i, ∑ j, F i j a c :=
  calc ∑ i, ∑ j, ∑ a, ∑ c, F i j a c = ∑ i, ∑ a, ∑ j, ∑ c, F i j a c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ c, F i j a c := Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ c, ∑ j, F i j a c := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ i, ∑ j, F i j a c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma form_B (ψ : Triple S R) (v : Fin S → ℂ) :
    (∑ i, ∑ j, conj (v i) * stateB ψ i j * v j).re = ∑ a, ∑ c, ‖∑ b, conj (ψ a b c) * v b‖ ^ 2 := by
  have : ∑ i, ∑ j, conj (v i) * stateB ψ i j * v j = ((∑ a, ∑ c, ‖∑ b, conj (ψ a b c) * v b‖ ^ 2 : ℝ) : ℂ) := by
    calc ∑ i, ∑ j, conj (v i) * stateB ψ i j * v j
        = ∑ i, ∑ j, ∑ a, ∑ c, (ψ a i c * conj (v i)) * (conj (ψ a j c) * v j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [stateB, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ a, ∑ c, ∑ i, ∑ j, (ψ a i c * conj (v i)) * (conj (ψ a j c) * v j) := swap4 _
      _ = _ := by
          push_cast
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
          rw [← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
          simp only [map_mul, Complex.conj_conj]
  rw [this, Complex.ofReal_re]

lemma form_C (ψ : Triple S R) (u : Fin R → ℂ) :
    (∑ i, ∑ j, conj (u i) * stateC ψ i j * u j).re = ∑ a, ∑ b, ‖∑ c, conj (ψ a b c) * u c‖ ^ 2 := by
  have : ∑ i, ∑ j, conj (u i) * stateC ψ i j * u j = ((∑ a, ∑ b, ‖∑ c, conj (ψ a b c) * u c‖ ^ 2 : ℝ) : ℂ) := by
    calc ∑ i, ∑ j, conj (u i) * stateC ψ i j * u j
        = ∑ i, ∑ j, ∑ a, ∑ b, (ψ a b i * conj (u i)) * (conj (ψ a b j) * u j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [stateC, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ a, ∑ b, ∑ i, ∑ j, (ψ a b i * conj (u i)) * (conj (ψ a b j) * u j) := swap4 _
      _ = _ := by
          push_cast
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
          rw [← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
          simp only [map_mul, Complex.conj_conj]
  rw [this, Complex.ofReal_re]

/-- a level of the qubit as a map from B to C -/
noncomputable def toC (ψ : Triple S R) (a : Fin 2) : EuclideanSpace ℂ (Fin S) →ₗ[ℂ] EuclideanSpace ℂ (Fin R) where
  toFun v := WithLp.toLp 2 fun c => ∑ b, conj (ψ a b c) * v b
  map_add' v w := by ext c; simp [mul_add, Finset.sum_add_distrib]
  map_smul' z v := by ext c; simp [Finset.mul_sum, mul_left_comm]

/-- and back -/
noncomputable def toB (ψ : Triple S R) (a : Fin 2) : EuclideanSpace ℂ (Fin R) →ₗ[ℂ] EuclideanSpace ℂ (Fin S) where
  toFun u := WithLp.toLp 2 fun b => ∑ c, ψ a b c * u c
  map_add' v w := by ext c; simp [mul_add, Finset.sum_add_distrib]
  map_smul' z v := by ext c; simp [Finset.mul_sum, mul_left_comm]

lemma adj (ψ : Triple S R) (a : Fin 2) (x : EuclideanSpace ℂ (Fin S)) (y : EuclideanSpace ℂ (Fin R)) :
    ⟪toC ψ a x, y⟫_ℂ = ⟪x, toB ψ a y⟫_ℂ := by
  simp only [PiLp.inner_apply, toC, toB, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, map_sum, map_mul,
    Complex.conj_conj, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

lemma norm_toC (ψ : Triple S R) (x : EuclideanSpace ℂ (Fin S)) :
    ∑ a, ‖toC ψ a x‖ ^ 2 = (∑ i, ∑ j, conj (x i) * stateB ψ i j * x j).re := by
  rw [form_B]
  exact Finset.sum_congr rfl fun a _ => by rw [EuclideanSpace.norm_sq_eq]; rfl

lemma norm_toB (ψ : Triple S R) (y : EuclideanSpace ℂ (Fin R)) :
    ∑ a, ‖toB ψ a y‖ ^ 2 = (∑ i, ∑ j, conj (conj (y i)) * stateC ψ i j * conj (y j)).re := by
  rw [form_C ψ fun c => conj (y c)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun b _ => ?_
  have : ∑ c, conj (ψ a b c) * conj (y c) = conj (∑ c, ψ a b c * y c) := by simp [map_sum]
  rw [this, RCLike.norm_conj]
  rfl

/-- **The lower bound.** If `R / S` lies between `n/(n+1)` and `(n+1)/(n+2)`, then the smallest eigenvalue of B is at most
`n/(n+1)` times the largest one of C, and the smallest one of C is at most `(n+2)/(n+1)` times the largest one of B. -/
theorem lower {n : ℕ} (ψ : Triple S R) {m M m' M' : ℝ} (hB : Between m M (stateB ψ)) (hC : Between m' M' (stateC ψ))
    (hM : 0 ≤ M) (hM' : 0 ≤ M') (h1 : n * S < (n + 1) * R) (h2 : (n + 2) * R < (n + 1) * S) :
    (n + 1) * m ≤ n * M' ∧ (n + 1) * m' ≤ (n + 2) * M := by
  obtain ⟨P, Q, hf, hg, k1, k2⟩ := two_spaces (n + 1) _ (EuclideanSpace ℂ (Fin S)) (EuclideanSpace ℂ (Fin R)) (toC ψ 0) (toC ψ 1) rfl
  have hPQ : ∀ a, ∀ x ∈ P, toC ψ a x ∈ Q := by
    intro a x hx
    fin_cases a
    · exact hf ⟨x, hx, rfl⟩
    · exact hg ⟨x, hx, rfl⟩
  have bB : ∀ x : EuclideanSpace ℂ (Fin S), m * ‖x‖ ^ 2 ≤ ∑ a, ‖toC ψ a x‖ ^ 2 ∧ ∑ a, ‖toC ψ a x‖ ^ 2 ≤ M * ‖x‖ ^ 2 := by
    intro x; rw [norm_toC, EuclideanSpace.norm_sq_eq]; exact hB x
  have bC : ∀ y : EuclideanSpace ℂ (Fin R), m' * ‖y‖ ^ 2 ≤ ∑ a, ‖toB ψ a y‖ ^ 2 ∧ ∑ a, ‖toB ψ a y‖ ^ 2 ≤ M' * ‖y‖ ^ 2 := by
    intro y
    have := hC fun c => conj (y c)
    simp only [RCLike.norm_conj] at this
    rw [norm_toB, EuclideanSpace.norm_sq_eq]; exact this
  -- what goes from `P` arrives in `Q`
  have w1 := weight_le (toC ψ) (toB ψ) (adj ψ) P Q hPQ (fun x => (bB x).1) (fun y => (bC y).2)
  -- what goes from outside `Q` arrives outside `P`
  have hQP : ∀ a, ∀ y ∈ Qᗮ, toB ψ a y ∈ Pᗮ := by
    intro a y hy
    rw [Submodule.mem_orthogonal]
    intro x hx
    rw [← adj]
    exact (Submodule.mem_orthogonal _ _).1 hy _ (hPQ a x hx)
  have adj' : ∀ a y x, ⟪toB ψ a y, x⟫_ℂ = ⟪y, toC ψ a x⟫_ℂ := fun a y x => by
    rw [← inner_conj_symm, ← adj, inner_conj_symm]
  have w2 := weight_le (toB ψ) (toC ψ) adj' Qᗮ Pᗮ hQP (fun y => (bC y).1) (fun x => (bB x).2)
  have dP := Submodule.finrank_add_finrank_orthogonal P
  have dQ := Submodule.finrank_add_finrank_orthogonal Q
  rw [finrank_euclideanSpace_fin] at dP dQ k2
  rw [finrank_euclideanSpace_fin] at k2
  generalize finrank ℂ P = p at *
  generalize finrank ℂ Q = r at *
  generalize finrank ℂ Pᗮ = p' at *
  generalize finrank ℂ Qᗮ = r' at *
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h
      have : r = 0 := by nlinarith
      subst this; nlinarith
    · exact h
  have hr : 0 < r' := by
    rcases Nat.eq_zero_or_pos r' with h | h
    · subst h
      nlinarith
    · exact h
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hr' : (0 : ℝ) < r' := by exact_mod_cast hr
  have k1' : ((n : ℝ) + 1) * r ≤ n * p := by
    have : (n + 1) * r ≤ n * p := by nlinarith
    exact_mod_cast this
  have k2' : ((n : ℝ) + 1) * p' ≤ (n + 2) * r' := by
    have : (n + 1) * p' ≤ (n + 2) * r' := by nlinarith
    exact_mod_cast this
  constructor
  · refine le_of_mul_le_mul_right ?_ hp'
    calc ((n : ℝ) + 1) * m * p = (n + 1) * (m * p) := by ring
      _ ≤ (n + 1) * (M' * r) := by gcongr
      _ = M' * ((n + 1) * r) := by ring
      _ ≤ M' * (n * p) := by gcongr
      _ = n * M' * p := by ring
  · refine le_of_mul_le_mul_right ?_ hr'
    calc ((n : ℝ) + 1) * m' * r' = (n + 1) * (m' * r') := by ring
      _ ≤ (n + 1) * (M * p') := by gcongr
      _ = M * ((n + 1) * p') := by ring
      _ ≤ M * ((n + 2) * r') := by gcongr
      _ = (n + 2) * M * r' := by ring

end WhatIsnt
