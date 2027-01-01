import WhatIsnt.Statement
import WhatIsnt.Projector

open Matrix Finset
open scoped ComplexConjugate

namespace WhatIsnt

/-! ## From states to projectors -/

variable {c d : ℕ}

/-- four levels, one for each party -/
def lev (a b : Fin 2) (k : Fin c) (i : Fin d) : ∀ j : Fin 4, Fin (![2, 2, c, d] j)
  | 0 => a
  | 1 => b
  | 2 => k
  | 3 => i

def levEquiv : (Fin 2 × Fin 2 × Fin c × Fin d) ≃ (∀ j : Fin 4, Fin (![2, 2, c, d] j)) where
  toFun p := lev p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun z := (z 0, z 1, z 2, z 3)
  left_inv p := rfl
  right_inv z := by funext j; fin_cases j <;> rfl

lemma sum_lev (f : (∀ j : Fin 4, Fin (![2, 2, c, d] j)) → ℂ) :
    ∑ z, f z = ∑ a, ∑ b, ∑ k, ∑ i, f (lev a b k i) := by
  rw [← levEquiv.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

variable (ψ : PureState ![2, 2, c, d])

lemma reduced_AB (a b a' b' : Fin 2) (k : Fin c) (i : Fin d) :
    reduced ψ {0, 1} (lev a b k i) (lev a' b' k i) = ∑ k, ∑ i, ψ (lev a b k i) * conj (ψ (lev a' b' k i)) := by
  have e : ∀ a1 b1 k1 i1, (fun j : Fin 4 => if j ∈ ({0, 1} : Finset (Fin 4)) then lev a' b' k i j else lev a1 b1 k1 i1 j)
      = lev a' b' k1 i1 := fun a1 b1 k1 i1 => by funext j; fin_cases j <;> rfl
  have e' : ∀ a1 b1 k1 i1, (∀ j ∈ ({0, 1} : Finset (Fin 4)), lev a1 b1 k1 i1 j = lev a b k i j) ↔ (a1 = a ∧ b1 = b) := by
    intro a1 b1 k1 i1
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    rfl
  rw [reduced, sum_lev]
  simp only [e, e', ite_and]
  simp

lemma reduced_AC (a a' : Fin 2) (b : Fin 2) (k k' : Fin c) (i : Fin d) :
    reduced ψ {0, 2} (lev a b k i) (lev a' b k' i) = ∑ b, ∑ i, ψ (lev a b k i) * conj (ψ (lev a' b k' i)) := by
  have e : ∀ a1 b1 k1 i1, (fun j : Fin 4 => if j ∈ ({0, 2} : Finset (Fin 4)) then lev a' b k' i j else lev a1 b1 k1 i1 j)
      = lev a' b1 k' i1 := fun a1 b1 k1 i1 => by funext j; fin_cases j <;> rfl
  have e' : ∀ a1 b1 k1 i1, (∀ j ∈ ({0, 2} : Finset (Fin 4)), lev a1 b1 k1 i1 j = lev a b k i j) ↔ (a1 = a ∧ k1 = k) := by
    intro a1 b1 k1 i1
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    rfl
  rw [reduced, sum_lev]
  simp only [e, e', ite_and]
  simp

lemma reduced_BC (a : Fin 2) (b b' : Fin 2) (k k' : Fin c) (i : Fin d) :
    reduced ψ {1, 2} (lev a b k i) (lev a b' k' i) = ∑ a, ∑ i, ψ (lev a b k i) * conj (ψ (lev a b' k' i)) := by
  have e : ∀ a1 b1 k1 i1, (fun j : Fin 4 => if j ∈ ({1, 2} : Finset (Fin 4)) then lev a b' k' i j else lev a1 b1 k1 i1 j)
      = lev a1 b' k' i1 := fun a1 b1 k1 i1 => by funext j; fin_cases j <;> rfl
  have e' : ∀ a1 b1 k1 i1, (∀ j ∈ ({1, 2} : Finset (Fin 4)), lev a1 b1 k1 i1 j = lev a b k i j) ↔ (b1 = b ∧ k1 = k) := by
    intro a1 b1 k1 i1
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    rfl
  rw [reduced, sum_lev]
  simp only [e, e', ite_and]
  simp

lemma reduced_D (a b : Fin 2) (k : Fin c) (i i' : Fin d) :
    reduced ψ {3} (lev a b k i) (lev a b k i') = ∑ a, ∑ b, ∑ k, ψ (lev a b k i) * conj (ψ (lev a b k i')) := by
  have e : ∀ a1 b1 k1 i1, (fun j : Fin 4 => if j ∈ ({3} : Finset (Fin 4)) then lev a b k i' j else lev a1 b1 k1 i1 j)
      = lev a1 b1 k1 i' := fun a1 b1 k1 i1 => by funext j; fin_cases j <;> rfl
  have e' : ∀ a1 b1 k1 i1, (∀ j ∈ ({3} : Finset (Fin 4)), lev a1 b1 k1 i1 j = lev a b k i j) ↔ i1 = i := by
    intro a1 b1 k1 i1
    simp only [Finset.mem_singleton, forall_eq]
    rfl
  rw [reduced, sum_lev]
  simp only [e, e']
  simp

/-- the projector that belongs to a state: `d` times the state of A, B and C -/
def proj : Matrix (Two × Fin c) (Two × Fin c) ℂ := fun p q =>
  d * ∑ i, ψ (lev p.1.1 p.1.2 p.2 i) * conj (ψ (lev q.1.1 q.1.2 q.2 i))

variable {ψ}

/-- An AME state of two qubits, `c` levels and `d` levels gives an even projector, if `c ≤ d ≤ 4 c`. -/
theorem IsAME.evenProjector (h : IsAME ψ) (hc : 2 ≤ c) (hcd : c ≤ d) (hd : d ≤ 4 * c) : EvenProjector c d (proj ψ) := by
  have k0 : Fin c := ⟨0, by omega⟩
  have i0 : Fin d := ⟨0, by omega⟩
  have c0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have d0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- the four groups that are used
  have p01 : ∏ i ∈ ({0, 1} : Finset (Fin 4)), ![2, 2, c, d] i = 2 * 2 := Finset.prod_pair (by decide)
  have p23 : ∏ i ∈ ({2, 3} : Finset (Fin 4)), ![2, 2, c, d] i = c * d := Finset.prod_pair (by decide)
  have p02 : ∏ i ∈ ({0, 2} : Finset (Fin 4)), ![2, 2, c, d] i = 2 * c := Finset.prod_pair (by decide)
  have p13 : ∏ i ∈ ({1, 3} : Finset (Fin 4)), ![2, 2, c, d] i = 2 * d := Finset.prod_pair (by decide)
  have p12 : ∏ i ∈ ({1, 2} : Finset (Fin 4)), ![2, 2, c, d] i = 2 * c := Finset.prod_pair (by decide)
  have p03 : ∏ i ∈ ({0, 3} : Finset (Fin 4)), ![2, 2, c, d] i = 2 * d := Finset.prod_pair (by decide)
  have p3 : ∏ i ∈ ({3} : Finset (Fin 4)), ![2, 2, c, d] i = d := Finset.prod_singleton _ _
  have p012 : ∏ i ∈ ({0, 1, 2} : Finset (Fin 4)), ![2, 2, c, d] i = 2 * (2 * c) := by
    rw [Finset.prod_insert (by decide), p12]; rfl
  have hAB := h {0, 1} (by
    rw [show ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} by decide, p01, p23]; nlinarith)
  have hAC := h {0, 2} (by
    rw [show ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} by decide, p02, p13]; omega)
  have hBC := h {1, 2} (by
    rw [show ({1, 2} : Finset (Fin 4))ᶜ = {0, 3} by decide, p12, p03]; omega)
  have hD := h {3} (by
    rw [show ({3} : Finset (Fin 4))ᶜ = {0, 1, 2} by decide, p3, p012]; omega)
  -- what they say
  have eAB : ∀ a b a' b', ∑ k, ∑ i, ψ (lev a b k i) * conj (ψ (lev a' b' k i)) = if a = a' ∧ b = b' then 1 / 4 else 0 := by
    intro a b a' b'
    rw [← reduced_AB ψ a b a' b' k0 i0, hAB, p01]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    norm_num; rfl
  have eAC : ∀ a a' k k', ∑ b, ∑ i, ψ (lev a b k i) * conj (ψ (lev a' b k' i)) = if a = a' ∧ k = k' then 1 / (2 * c : ℂ) else 0 := by
    intro a a' k k'
    rw [← reduced_AC ψ a a' 0 k k' i0, hAC, p02]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    push_cast; rfl
  have eBC : ∀ b b' k k', ∑ a, ∑ i, ψ (lev a b k i) * conj (ψ (lev a b' k' i)) = if b = b' ∧ k = k' then 1 / (2 * c : ℂ) else 0 := by
    intro b b' k k'
    rw [← reduced_BC ψ 0 b b' k k' i0, hBC, p12]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    push_cast; rfl
  have eD : ∀ i i', ∑ a, ∑ b, ∑ k, ψ (lev a b k i) * conj (ψ (lev a b k i')) = if i = i' then 1 / (d : ℂ) else 0 := by
    intro i i'
    rw [← reduced_D ψ 0 0 k0 i i', hD, p3]
    simp only [Finset.mem_singleton, forall_eq]
    rfl
  -- the amplitudes as a matrix: `P = d G Gᴴ`, and `Gᴴ G = 1 / d`
  let G : Matrix (Two × Fin c) (Fin d) ℂ := fun p i => ψ (lev p.1.1 p.1.2 p.2 i)
  have hP : proj ψ = (d : ℂ) • (G * Gᴴ) := rfl
  have hG : Gᴴ * G = (1 / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext i i'
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have e1 : ∀ a b k, Gᴴ i ((a, b), k) * G ((a, b), k) i' = ψ (lev a b k i') * conj (ψ (lev a b k i)) :=
      fun a b k => mul_comm _ _
    simp only [e1, eD]
    by_cases hi : i = i'
    · simp [hi]
    · simp [hi, Ne.symm hi]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hP, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, star_natCast]
  · rw [hP, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc Gᴴ, hG, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, smul_smul, mul_assoc, mul_one_div_cancel d0, mul_one]
  · intro x y
    simp only [proj, ← Finset.mul_sum, eAB]
    by_cases hxy : x = y
    · simp [hxy]; ring
    · rw [if_neg hxy, if_neg fun e => hxy (Prod.ext e.1 e.2), mul_zero]
  · intro a a' k l
    simp only [proj, ← Finset.mul_sum, eAC]
    split <;> ring
  · intro b b' k l
    simp only [proj, ← Finset.mul_sum, eBC]
    split <;> ring

end WhatIsnt
