import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The best states

They are glued from blocks. In a block, `k + 1` levels of B stand against `k` levels of C, and all three are maximally mixed.
-/

open Finset

namespace WhatIsnt

/-- one block -/
noncomputable def block (k : ℕ) (a : Fin 2) (i : Fin (k + 1)) (j : Fin k) : ℝ :=
  if a = 0 then (if i = j.castSucc then √((k : ℝ) - j) else 0) else (if i = j.succ then √((j : ℝ) + 1) else 0)

lemma room {k : ℕ} (j : Fin k) : (0 : ℝ) ≤ (k : ℝ) - j := by
  have : (j : ℝ) ≤ k := by exact_mod_cast j.isLt.le
  linarith

lemma sq_room {k : ℕ} (j : Fin k) : √((k : ℝ) - j) * √((k : ℝ) - j) = (k : ℝ) - j := Real.mul_self_sqrt (room j)
lemma sq_succ {k : ℕ} (j : Fin k) : √((j : ℝ) + 1) * √((j : ℝ) + 1) = (j : ℝ) + 1 := Real.mul_self_sqrt (by positivity)

lemma block_down (k : ℕ) (i i' : Fin (k + 1)) :
    ∑ j : Fin k, (if i = j.castSucc then √((k : ℝ) - j) else 0) * (if i' = j.castSucc then √((k : ℝ) - j) else 0)
      = if i = i' then (k : ℝ) - i else 0 := by
  refine Fin.lastCases ?_ (fun i₀ => ?_) i
  · have : ∀ j : Fin k, ¬ (Fin.last k = j.castSucc) := fun j => (Fin.castSucc_lt_last j).ne'
    simp [this]
  · simp only [Fin.castSucc_inj, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases h : i' = i₀.castSucc
    · subst h; simp
    · simp [h, Ne.symm h]

lemma block_up (k : ℕ) (i i' : Fin (k + 1)) :
    ∑ j : Fin k, (if i = j.succ then √((j : ℝ) + 1) else 0) * (if i' = j.succ then √((j : ℝ) + 1) else 0)
      = if i = i' then (i : ℝ) else 0 := by
  refine Fin.cases ?_ (fun i₀ => ?_) i
  · have : ∀ j : Fin k, ¬ ((0 : Fin (k + 1)) = j.succ) := fun j => (Fin.succ_ne_zero j).symm
    simp [this]
  · simp only [Fin.succ_inj, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases h : i' = i₀.succ
    · subst h; simp [sq_succ]
    · simp [h, Ne.symm h]

lemma block_B (k : ℕ) (i i' : Fin (k + 1)) :
    ∑ a, ∑ j, block k a i j * block k a i' j = if i = i' then (k : ℝ) else 0 := by
  rw [Fin.sum_univ_two]
  simp only [block, if_true, one_ne_zero, if_false]
  rw [block_down, block_up]
  split_ifs <;> ring

lemma block_C (k : ℕ) (j j' : Fin k) :
    ∑ a, ∑ i, block k a i j * block k a i j' = if j = j' then (k : ℝ) + 1 else 0 := by
  rw [Fin.sum_univ_two]
  simp only [block, if_true, one_ne_zero, if_false, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, Fin.castSucc_inj,
    Fin.succ_inj]
  by_cases h : j = j'
  · subst h; simp only [if_true, sq_room, sq_succ]; ring
  · simp [h]

lemma sum_id (k : ℕ) : ∑ j : Fin k, (j : ℝ) = (k : ℝ) * (k - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (j : ℝ)) k]
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- both levels of the qubit get the same weight -/
lemma block_A (k : ℕ) (a a' : Fin 2) :
    ∑ i, ∑ j, block k a i j * block k a' i j = if a = a' then (k : ℝ) * (k + 1) / 2 else 0 := by
  rw [Finset.sum_comm]
  have e00 : ∀ j : Fin k, ∑ i, block k 0 i j * block k 0 i j = (k : ℝ) - j := fun j => by
    simp [block]
  have e11 : ∀ j : Fin k, ∑ i, block k 1 i j * block k 1 i j = (j : ℝ) + 1 := fun j => by
    simp [block, sq_succ]
  have e01 : ∀ j : Fin k, ∑ i, block k 0 i j * block k 1 i j = 0 := fun j => by
    simp [block, (Fin.castSucc_lt_succ (i := j)).ne']
  have e10 : ∀ j : Fin k, ∑ i, block k 1 i j * block k 0 i j = 0 := fun j => by
    simp [block, (Fin.castSucc_lt_succ (i := j)).ne]
  fin_cases a <;> fin_cases a'
  · simp only [Fin.zero_eta, if_true]
    rw [Finset.sum_congr rfl fun j _ => e00 j, Finset.sum_sub_distrib, sum_id]
    simp; ring
  · simp only [Fin.zero_eta, Fin.mk_one, zero_ne_one, if_false]
    rw [Finset.sum_congr rfl fun j _ => e01 j]; simp
  · simp only [Fin.zero_eta, Fin.mk_one, one_ne_zero, if_false]
    rw [Finset.sum_congr rfl fun j _ => e10 j]; simp
  · simp only [Fin.mk_one, if_true]
    rw [Finset.sum_congr rfl fun j _ => e11 j, Finset.sum_add_distrib, sum_id]
    simp; ring

/-! ## Gluing: `x` blocks of size `k + 1` against `k` and `y` blocks of size `k + 2` against `k + 1` -/

variable {k x y : ℕ}

/-- the levels of B -/
abbrev LB (k x y : ℕ) := (Fin x × Fin (k + 1)) ⊕ (Fin y × Fin (k + 1 + 1))
/-- the levels of C -/
abbrev LC (k x y : ℕ) := (Fin x × Fin k) ⊕ (Fin y × Fin (k + 1))

/-- the glued state; the small blocks get the factor `s`, the large ones the factor `t` -/
noncomputable def glued (s t : ℝ) (a : Fin 2) : LB k x y → LC k x y → ℝ
  | .inl (u, i), .inl (v, j) => if u = v then s * block k a i j else 0
  | .inr (u, i), .inr (v, j) => if u = v then t * block (k + 1) a i j else 0
  | .inl _, .inr _ => 0
  | .inr _, .inl _ => 0

/-- the eigenvalues that B will get -/
def wB (s t : ℝ) : LB k x y → ℝ
  | .inl _ => s ^ 2 * k
  | .inr _ => t ^ 2 * (k + 1)

/-- the eigenvalues that C will get -/
def wC (s t : ℝ) : LC k x y → ℝ
  | .inl _ => s ^ 2 * (k + 1)
  | .inr _ => t ^ 2 * (k + 2)

/-- copies on different levels do not see each other -/
lemma copies {n : ℕ} {β : Type*} [Fintype β] (s : ℝ) (f g : β → ℝ) (u v : Fin n) :
    ∑ w : Fin n, ∑ c, (if u = w then s * f c else 0) * (if v = w then s * g c else 0)
      = if u = v then s ^ 2 * ∑ c, f c * g c else 0 := by
  by_cases huv : u = v
  · subst huv
    rw [Finset.sum_eq_single u (fun w _ hw => by simp [hw.symm]) (by simp), if_pos rfl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by simp only [if_true]; ring
  · rw [if_neg huv]
    refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun c _ => ?_
    by_cases hw : u = w
    · have : ¬ v = w := fun h' => huv (hw.trans h'.symm)
      simp [this]
    · simp [hw]

lemma copies' {n : ℕ} {β : Type*} [Fintype β] (s : ℝ) (f g : β → ℝ) (u v : Fin n) :
    ∑ w : Fin n, ∑ c, (if w = u then s * f c else 0) * (if w = v then s * g c else 0)
      = if u = v then s ^ 2 * ∑ c, f c * g c else 0 := by
  rw [← copies]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun c _ => by
    rw [if_congr (eq_comm (a := w) (b := u)) rfl rfl, if_congr (eq_comm (a := w) (b := v)) rfl rfl]

lemma glued_B (s t : ℝ) (b b' : LB k x y) :
    ∑ a, ∑ c, glued s t a b c * glued s t a b' c =
      if b = b' then wB s t b else 0 := by
  rcases b with ⟨u, i⟩ | ⟨u, i⟩ <;> rcases b' with ⟨v, j⟩ | ⟨v, j⟩
  · simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, glued, mul_zero, Finset.sum_const_zero, add_zero, Sum.inl.injEq,
      Prod.mk.injEq, copies]
    have h := block_B k i j
    by_cases huv : u = v <;> by_cases hij : i = j <;> simp_all [← Finset.mul_sum, wB]
  · simp [Fintype.sum_sum_type, glued]
  · simp [Fintype.sum_sum_type, glued]
  · simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, glued, mul_zero, Finset.sum_const_zero, zero_add, Sum.inr.injEq,
      Prod.mk.injEq, copies]
    have h := block_B (k + 1) i j
    by_cases huv : u = v <;> by_cases hij : i = j <;> simp_all [← Finset.mul_sum, wB]

lemma glued_C (s t : ℝ) (c c' : LC k x y) :
    ∑ a, ∑ b, glued s t a b c * glued s t a b c' =
      if c = c' then wC s t c else 0 := by
  rcases c with ⟨u, i⟩ | ⟨u, i⟩ <;> rcases c' with ⟨v, j⟩ | ⟨v, j⟩
  · simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, glued, mul_zero, Finset.sum_const_zero, add_zero, Sum.inl.injEq,
      Prod.mk.injEq, copies']
    have h := block_C k i j
    by_cases huv : u = v <;> by_cases hij : i = j <;> simp_all [← Finset.mul_sum, wC]
  · simp [Fintype.sum_sum_type, glued]
  · simp [Fintype.sum_sum_type, glued]
  · simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, glued, mul_zero, Finset.sum_const_zero, zero_add, Sum.inr.injEq,
      Prod.mk.injEq, copies']
    have h := block_C (k + 1) i j
    by_cases huv : u = v <;> by_cases hij : i = j <;> simp_all [← Finset.mul_sum, wC]
    left; ring

/-- the total weight of one level of the qubit -/
lemma glued_A (s t : ℝ) (a a' : Fin 2) :
    ∑ b : LB k x y, ∑ c : LC k x y, glued s t a b c * glued s t a' b c =
      if a = a' then x * (s ^ 2 * (k * (k + 1) / 2)) + y * (t ^ 2 * ((k + 1) * (k + 2) / 2)) else 0 := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, glued, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  have h1 := block_A k a a'
  have h2 := block_A (k + 1) a a'
  have c1 : ∀ (u : Fin x) (i : Fin (k + 1)), ∑ w : Fin x, ∑ c, (if u = w then s * block k a i c else 0) *
      (if u = w then s * block k a' i c else 0) = s ^ 2 * ∑ c, block k a i c * block k a' i c := fun u i => by
    rw [copies, if_pos rfl]
  have c2 : ∀ (u : Fin y) (i : Fin (k + 1 + 1)), ∑ w : Fin y, ∑ c, (if u = w then t * block (k + 1) a i c else 0) *
      (if u = w then t * block (k + 1) a' i c else 0) = t ^ 2 * ∑ c, block (k + 1) a i c * block (k + 1) a' i c := fun u i => by
    rw [copies, if_pos rfl]
  simp only [c1, c2, ← Finset.mul_sum, h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  split_ifs
  · push_cast; ring
  · simp

end WhatIsnt
