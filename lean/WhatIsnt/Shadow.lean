import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

open Matrix Finset
open scoped ComplexConjugate

namespace WhatIsnt

/-- labels of the four levels of the two qubits A and B -/
abbrev Two := Fin 2 × Fin 2

/-- both qubits turned over -/
def turn (x : Two) : Two := (x.1.rev, x.2.rev)

/-- the sign that goes with it -/
def sg (x : Two) : ℂ := if x.1 = x.2 then 1 else -1

@[simp] lemma turn_turn (x : Two) : turn (turn x) = x := by simp [turn]
@[simp] lemma sg_turn (x : Two) : sg (turn x) = sg x := by simp [sg, turn]
@[simp] lemma sg_sg (x : Two) : sg x * sg x = 1 := by unfold sg; split <;> norm_num
@[simp] lemma star_sg (x : Two) : star (sg x) = sg x := by unfold sg; split <;> simp

/-- `turn` as a permutation of the labels -/
def turnPerm : Equiv.Perm Two := ⟨turn, turn, turn_turn, turn_turn⟩

lemma sum_turn {β : Type*} [AddCommMonoid β] (f : Two → β) : ∑ x, f (turn x) = ∑ x, f x :=
  Equiv.sum_comp turnPerm f

section Shadow

variable {c d : ℕ} {M : Type} [Fintype M]
variable (E : M → Matrix (Fin c) (Fin c) ℂ) (V : Two → Matrix (Fin c) (Fin d) ℂ)

/-- the partner of `V x`, with both qubits turned over -/
def tw (x : Two) : Matrix (Fin c) (Fin d) ℂ := sg x • V (turn x)

/-- the shadow of the state: one antisymmetric matrix on D for every `m` -/
def shadow (m : M) : Matrix (Fin d) (Fin d) ℂ := ∑ x, (V x)ᵀ * E m * tw V x

lemma tw_turn (x : Two) : tw V (turn x) = sg x • V x := by simp [tw]

lemma sg_smul_tw_turn (x : Two) : sg x • tw V (turn x) = V x := by
  rw [tw_turn, smul_smul, sg_sg, one_smul]

omit [Fintype M] in
/-- the shadow is antisymmetric -/
lemma shadow_transpose (hE : ∀ m, (E m)ᵀ = -E m) (m : M) : (shadow E V m)ᵀ = -shadow E V m := by
  unfold shadow
  rw [transpose_sum, ← sum_turn, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [transpose_mul, transpose_transpose, hE, tw_turn, transpose_smul]
  simp [tw, Matrix.mul_assoc]

variable {V}

/-- the four facts about `V` that make the state even -/
structure Fine (V : Two → Matrix (Fin c) (Fin d) ℂ) : Prop where
  one : ∑ x, (V x)ᴴ * V x = 1
  swap : ∀ x y, V x * (V y)ᴴ = tw V y * (tw V x)ᴴ
  tr : ∀ x y, trace (V x * (V y)ᴴ) = if x = y then (d : ℂ) / 4 else 0

lemma Fine.one_tw (h : Fine V) : ∑ x, (tw V x)ᴴ * tw V x = 1 := by
  rw [← h.one, ← sum_turn (fun x => (V x)ᴴ * V x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [tw, conjTranspose_smul, smul_smul]

lemma Fine.swap_tw (h : Fine V) (x y : Two) : V y * (tw V x)ᴴ = V x * (tw V y)ᴴ := by
  have := h.swap y (turn x)
  rw [tw_turn] at this
  simp only [tw, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, star_sg] at this ⊢
  rw [this, smul_smul, smul_smul]
  congr 1
  linear_combination sg y * sg_sg x

/-- first rule: the shadow gives the state back -/
lemma Fine.back (h : Fine V) (hE : ∀ X, ∑ m, E m * X * E m = Xᵀ - trace X • (1 : Matrix (Fin c) (Fin c) ℂ))
    (x : Two) : ∑ m, E m * ((tw V x)ᴴ)ᵀ * shadow E V m = (1 - (d : ℂ) / 4) • V x := by
  have h1 : ∑ m, E m * ((tw V x)ᴴ)ᵀ * shadow E V m
      = ∑ y, (∑ m, E m * (((tw V x)ᴴ)ᵀ * (V y)ᵀ) * E m) * tw V y := by
    unfold shadow
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    exact Finset.sum_comm
  have h2 : ∀ y, (∑ m, E m * (((tw V x)ᴴ)ᵀ * (V y)ᵀ) * E m) * tw V y
      = V x * ((tw V y)ᴴ * tw V y) - (sg x * if y = turn x then (d : ℂ) / 4 else 0) • tw V y := by
    intro y
    rw [hE, ← transpose_mul, transpose_transpose, trace_transpose, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, h.swap_tw x y, Matrix.mul_assoc, ← h.swap_tw x y]
    congr 2
    have := h.tr y (turn x)
    simp only [tw, conjTranspose_smul, Matrix.mul_smul, trace_smul, star_sg, smul_eq_mul, this]
  rw [h1, Finset.sum_congr rfl fun y _ => h2 y, Finset.sum_sub_distrib, ← Matrix.mul_sum, h.one_tw, Matrix.mul_one]
  have h3 : ∑ y, (sg x * if y = turn x then (d : ℂ) / 4 else 0) • tw V y = ((d : ℂ) / 4) • V x := by
    rw [Finset.sum_eq_single (turn x)]
    · rw [if_pos rfl, tw_turn, smul_smul]; congr 1; linear_combination ((d : ℂ) / 4) * sg_sg x
    · intro y _ hy; simp [hy]
    · simp
  rw [h3, sub_smul, one_smul]

/-- second rule: the square of the shadow -/
lemma Fine.square (h : Fine V) (hE : ∀ X, ∑ m, E m * X * E m = Xᵀ - trace X • (1 : Matrix (Fin c) (Fin c) ℂ))
    (hE' : ∀ m, (E m)ᴴ = -E m) :
    ∑ m, (shadow E V m)ᴴ * shadow E V m = ((d : ℂ) / 4 - 1) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have h1 : ∀ x, ∑ m, E m * ((V x)ᴴ)ᵀ * shadow E V m = (1 - (d : ℂ) / 4) • tw V x := by
    intro x
    have := h.back E hE (turn x)
    rw [tw_turn] at this
    simp only [conjTranspose_smul, star_sg, transpose_smul, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum] at this
    calc _ = sg x • (sg x • ∑ m, E m * ((V x)ᴴ)ᵀ * shadow E V m) := by rw [smul_smul, sg_sg, one_smul]
      _ = _ := by rw [this, tw, smul_smul, smul_smul, mul_comm]
  have h2 : ∀ m, (shadow E V m)ᴴ * shadow E V m = -∑ x, (tw V x)ᴴ * (E m * ((V x)ᴴ)ᵀ * shadow E V m) := by
    intro m
    conv_lhs => enter [1]; unfold shadow
    rw [conjTranspose_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : ((V x)ᵀ)ᴴ = ((V x)ᴴ)ᵀ := rfl
    rw [conjTranspose_mul, conjTranspose_mul, hE', this]
    simp [Matrix.mul_assoc]
  rw [Finset.sum_congr rfl fun m _ => h2 m, Finset.sum_neg_distrib, Finset.sum_comm]
  simp_rw [← Matrix.mul_sum, h1, Matrix.mul_smul, ← Finset.smul_sum, h.one_tw]
  rw [← neg_smul]; congr 1; ring

end Shadow
end WhatIsnt
