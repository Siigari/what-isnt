import WhatIsnt.Five
import Mathlib.Algebra.Star.BigOperators

open Finset
open scoped ComplexConjugate

namespace WhatIsnt

lemma rot3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ i, ∑ j, ∑ m, f i j m = ∑ m, ∑ i, ∑ j, f i j m :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

variable (Y : Fin 3 → Fin 5 → ℂ) (A : Fin 3 → Fin 5 → Fin 5 → ℂ)

/-- the 3-form `∑ m, A m ∧ Y m` -/
def form (i j k : Fin 5) : ℂ := ∑ m, (A m i j * Y m k + A m j k * Y m i + A m k i * Y m j)

variable {Y A}

lemma form_swap1 (hA : ∀ m i j, A m j i = -A m i j) (i j k : Fin 5) : form Y A j i k = -form Y A i j k := by
  unfold form
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hA m i j, hA m k i, hA m j k]; ring

lemma form_swap2 (hA : ∀ m i j, A m j i = -A m i j) (i j k : Fin 5) : form Y A i k j = -form Y A i j k := by
  unfold form
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hA m k i, hA m j k, hA m i j]; ring

lemma form_cycle (i j k : Fin 5) : form Y A j k i = form Y A i j k := by
  unfold form
  exact Finset.sum_congr rfl fun m _ => by ring

/-- What is left of the 3-form when one of the matrices is taken out again. -/
lemma take_out (hA : ∀ m i j, A m j i = -A m i j)
    (r2 : ∀ m n, ∑ i, ∑ j, star (A m i j) * A n i j = if m = n then 5 / 12 else 0)
    (r3 : ∀ n k, ∑ m, ∑ j, ∑ i, Y m j * star (A n i j) * A m i k = 3 / 16 * Y n k) (n : Fin 3) (k : Fin 5) :
    ∑ i, ∑ j, star (A n i j) * form Y A i j k = 1 / 24 * Y n k := by
  have t1 : ∑ i, ∑ j, ∑ m, star (A n i j) * (A m i j * Y m k) = 5 / 12 * Y n k := by
    rw [rot3]
    calc _ = ∑ m, (∑ i, ∑ j, star (A n i j) * A m i j) * Y m k :=
          Finset.sum_congr rfl fun m _ => by simp only [Finset.sum_mul, mul_assoc]
      _ = ∑ m, (if n = m then 5 / 12 else 0) * Y m k := Finset.sum_congr rfl fun m _ => by rw [r2]
      _ = 5 / 12 * Y n k := by simp
  have t2 : ∑ i, ∑ j, ∑ m, star (A n i j) * (A m j k * Y m i) = -(3 / 16 * Y n k) := by
    rw [rot3, ← r3]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hA n i j, star_neg]; ring
  have t3 : ∑ i, ∑ j, ∑ m, star (A n i j) * (A m k i * Y m j) = -(3 / 16 * Y n k) := by
    rw [rot3, ← r3]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hA m i k]; ring
  have : ∑ i, ∑ j, star (A n i j) * form Y A i j k
      = ∑ i, ∑ j, ∑ m, star (A n i j) * (A m i j * Y m k) + ∑ i, ∑ j, ∑ m, star (A n i j) * (A m j k * Y m i)
        + ∑ i, ∑ j, ∑ m, star (A n i j) * (A m k i * Y m j) := by
    simp only [form, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [this, t1, t2, t3]; ring

/-- the second length: the 3-form is `1/48` as long as `Y` (here with all 6 orders of the three labels) -/
lemma second_length (h : ∀ n k, ∑ i, ∑ j, star (A n i j) * form Y A i j k = 1 / 24 * Y n k) :
    ∑ i, ∑ j, ∑ k, star (form Y A i j k) * form Y A i j k = 1 / 8 * ∑ m, ∑ k, star (Y m k) * Y m k := by
  have p1 : ∑ i, ∑ j, ∑ k, ∑ m, star (A m i j) * star (Y m k) * form Y A i j k
      = 1 / 24 * ∑ m, ∑ k, star (Y m k) * Y m k := by
    calc _ = ∑ i, ∑ j, ∑ m, ∑ k, star (A m i j) * star (Y m k) * form Y A i j k :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ m, ∑ i, ∑ j, ∑ k, star (A m i j) * star (Y m k) * form Y A i j k := rot3 _
      _ = ∑ m, ∑ k, star (Y m k) * ∑ i, ∑ j, star (A m i j) * form Y A i j k := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [rot3]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
          simp only [h, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have p2 : ∑ i, ∑ j, ∑ k, ∑ m, star (A m j k) * star (Y m i) * form Y A i j k
      = 1 / 24 * ∑ m, ∑ k, star (Y m k) * Y m k := by
    rw [← p1, rot3 (fun i j k => ∑ m, star (A m i j) * star (Y m k) * form Y A i j k)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun m _ => by rw [form_cycle i j k]
  have p3 : ∑ i, ∑ j, ∑ k, ∑ m, star (A m k i) * star (Y m j) * form Y A i j k
      = 1 / 24 * ∑ m, ∑ k, star (Y m k) * Y m k := by
    rw [← p1, rot3 (fun i j k => ∑ m, star (A m k i) * star (Y m j) * form Y A i j k)]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun m _ => by rw [← form_cycle k i j]
  have e : ∀ i j k, star (form Y A i j k) * form Y A i j k
      = ∑ m, star (A m i j) * star (Y m k) * form Y A i j k + ∑ m, star (A m j k) * star (Y m i) * form Y A i j k
        + ∑ m, star (A m k i) * star (Y m j) * form Y A i j k := by
    intro i j k
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, ← add_mul]
    congr 1
    simp only [form, star_sum, star_add, star_mul', Finset.sum_add_distrib]
  simp only [e, Finset.sum_add_distrib]
  rw [p1, p2, p3]; ring

/-- **No room.** There are no three antisymmetric matrices on five levels with these three rules,
except next to `Y = 0`. (In the language of spins: 3/16 is not one of the numbers that belong to
the packs of 3, 5 and 7 levels in spin 1 with spin 2.) -/
theorem no_room (hA : ∀ m i j, A m j i = -A m i j)
    (r1 : ∀ j k, ∑ m, ∑ i, star (A m i j) * A m i k = if j = k then 1 / 4 else 0)
    (r2 : ∀ m n, ∑ i, ∑ j, star (A m i j) * A n i j = if m = n then 5 / 12 else 0)
    (r3 : ∀ n k, ∑ m, ∑ j, ∑ i, Y m j * star (A n i j) * A m i k = 3 / 16 * Y n k) :
    Y = 0 := by
  have s4 := take_out hA r2 r3
  have s5 := second_length s4
  have s4' : ∀ n k, ∑ i, ∑ j, A n i j * star (form Y A i j k) = 1 / 24 * star (Y n k) := by
    intro n k
    have := congrArg star (s4 n k)
    simpa [star_sum, star_mul'] using this
  choose r hr0 hr using fun n => length_five (A n) (form Y A) (hA n) (form_swap1 hA) (form_swap2 hA)
  have total : ((∑ n, r n : ℝ) : ℂ) = -(5 / 192) * ∑ m, ∑ k, star (Y m k) * Y m k := by
    push_cast
    simp only [hr, s4, s4', Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have a1 : ∑ n, ∑ i, ∑ j, star (A n i j) * A n i j = 5 / 4 := by simp only [r2]; norm_num
    have a2 : ∑ n, ∑ j, ∑ l, (∑ i, star (A n i l) * A n i j) * (∑ k, ∑ m, star (form Y A j k m) * form Y A l k m)
        = 1 / 4 * ∑ i, ∑ j, ∑ k, star (form Y A i j k) * form Y A i j k := by
      rw [← rot3 (fun j l n => (∑ i, star (A n i l) * A n i j) * (∑ k, ∑ m, star (form Y A j k m) * form Y A l k m))]
      calc _ = ∑ j, ∑ l, (∑ n, ∑ i, star (A n i l) * A n i j) * (∑ k, ∑ m, star (form Y A j k m) * form Y A l k m) :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ j, ∑ l, (if l = j then 1 / 4 else 0) * (∑ k, ∑ m, star (form Y A j k m) * form Y A l k m) := by
            simp only [r1]
        _ = ∑ j, 1 / 4 * (∑ k, ∑ m, star (form Y A j k m) * form Y A j k m) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single j (fun l _ hl => by rw [if_neg hl, zero_mul]) (by simp), if_pos rfl]
        _ = _ := (Finset.mul_sum _ _ _).symm
    have a3 : ∑ n, ∑ k, 1 / 24 * Y n k * (1 / 24 * star (Y n k)) = 1 / 576 * ∑ m, ∑ k, star (Y m k) * Y m k := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [a1, a2, a3, s5]; ring
  have hY : ∑ m, ∑ k, star (Y m k) * Y m k = ((∑ m, ∑ k, Complex.normSq (Y m k) : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]; exact Complex.mul_conj _
  rw [hY] at total
  have total' : ∑ n, r n = -(5 / 192) * ∑ m, ∑ k, Complex.normSq (Y m k) := by
    apply Complex.ofReal_injective
    rw [total]; push_cast; ring
  have h1 : 0 ≤ ∑ n, r n := Finset.sum_nonneg fun n _ => hr0 n
  have h2 : 0 ≤ ∑ m, ∑ k, Complex.normSq (Y m k) :=
    Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
  have h3 : ∑ m, ∑ k, Complex.normSq (Y m k) = 0 := by linarith
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => Finset.sum_nonneg fun k _ => Complex.normSq_nonneg (Y m k))).mp h3
  funext m k
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (Y m k))).mp (h4 m (Finset.mem_univ m)) k (Finset.mem_univ k)
  exact Complex.normSq_eq_zero.mp h5

end WhatIsnt
