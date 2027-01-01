import WhatIsnt.QuarterProof
import Mathlib.Data.ZMod.Basic

/-!
# The whole ladder

For which sizes can all three be maximally mixed? As in `QuarterProof.lean`, B is the larger system.
-/

open Finset
open scoped ComplexConjugate

namespace WhatIsnt

/-- Two systems of the same size: the two levels of the qubit go with the identity and with a shift that moves every level. -/
theorem same_size {S : ℕ} (hS : 2 ≤ S) : ∃ ψ : Triple S S, EvenUpTo 0 ψ := by
  obtain ⟨m, rfl⟩ : ∃ m, S = m + 2 := ⟨S - 2, by omega⟩
  let σ : Fin 2 → Equiv.Perm (Fin (m + 2)) := fun a => if a = 0 then Equiv.refl _ else Equiv.addRight 1
  have hσ : ∀ i j b, i ≠ j → σ i b ≠ σ j b := by
    intro i j b hij
    fin_cases i <;> fin_cases j <;> simp [σ] at hij ⊢
  let ψ : Triple (m + 2) (m + 2) := fun a b c => if σ a b = c then 1 else 0
  have A : ∀ i j, stateA ψ i j = if i = j then (((m : ℝ) + 2 : ℝ) : ℂ) else 0 := by
    intro i j
    by_cases h : i = j
    · subst h
      simp [stateA, ψ, apply_ite, Finset.sum_ite_eq]
    · simp only [stateA, ψ, if_neg h]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases h1 : σ i b = c
      · have : σ j b ≠ c := fun h2 => hσ i j b h (h1.trans h2.symm)
        simp [this]
      · simp [h1]
  have B : ∀ i j, stateB ψ i j = if i = j then ((2 : ℝ) : ℂ) else 0 := by
    intro i j
    by_cases h : i = j
    · subst h
      simp [stateB, ψ, apply_ite, Finset.sum_ite_eq]
    · simp only [stateB, ψ, if_neg h]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases h1 : σ a i = c
      · have : σ a j ≠ c := fun h2 => h ((σ a).injective (h1.trans h2.symm))
        simp [this]
      · simp [h1]
  have C : ∀ i j, stateC ψ i j = if i = j then ((2 : ℝ) : ℂ) else 0 := by
    intro i j
    by_cases h : i = j
    · subst h
      have : ∀ a, ∑ b, (if σ a b = i then (1 : ℂ) else 0) * conj (if σ a b = i then (1 : ℂ) else 0) = 1 := by
        intro a
        rw [Equiv.sum_comp (σ a) fun c => (if c = i then (1 : ℂ) else 0) * conj (if c = i then (1 : ℂ) else 0)]
        simp
      simp only [stateC, ψ, this]; simp
    · simp only [stateC, ψ, if_neg h]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases h1 : σ a b = i
      · have : σ a b ≠ j := fun h2 => h (h1.symm.trans h2)
        simp [this]
      · simp [h1]
  refine ⟨ψ, ⟨m + 2, by positivity, between_diag (fun _ => (m : ℝ) + 2) A fun _ => by simp⟩,
    ⟨2, by norm_num, between_diag (fun _ => 2) B fun _ => by simp⟩, ⟨2, by norm_num, between_diag (fun _ => 2) C fun _ => by simp⟩⟩

/-- **The ladder.** Let `R ≤ S`. A qubit, a system with `S` and one with `R` levels can all three be maximally mixed if and only if
`R = S` or `R / S` is one of the rungs 1/2, 2/3, 3/4, ... -/
theorem ladder {S R : ℕ} (hS : 2 ≤ S) (hR : R ≤ S) :
    (∃ ψ : Triple S R, EvenUpTo 0 ψ) ↔ R = S ∨ ∃ n, 1 ≤ n ∧ (R : ℝ) / S = rung n := by
  constructor
  · rintro ⟨ψ, _, hB, hC⟩
    by_cases hRS : R = S
    · exact Or.inl hRS
    right
    obtain ⟨d, hd⟩ : ∃ d, S = R + d := ⟨S - R, by omega⟩
    have d0 : 0 < d := by omega
    have S0 : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
    have hdiv := Nat.div_add_mod R d
    have hmod := Nat.mod_lt R d0
    generalize hn : R / d = n at hdiv
    generalize R % d = e at hdiv hmod
    rcases Nat.eq_zero_or_pos n with n0 | n0
    · -- B is more than twice as large as C
      exfalso
      subst n0
      obtain ⟨c, hc, hB⟩ := hB
      obtain ⟨c', hc', hC⟩ := hC
      rcases Nat.eq_zero_or_pos R with R0 | R0
      · subst R0
        have := (hB fun _ => 1).1
        simp [stateB] at this
        have : 0 < c * (S : ℝ) := by positivity
        linarith
      · have := (lower (n := 0) ψ hB hC (by positivity) (by positivity) (by omega) (by omega)).1
        simp at this
        linarith
    · refine ⟨n, n0, ?_⟩
      have hS' : (S : ℝ) = (n + 1) * d + e := by
        have : S = (n + 1) * d + e := by rw [hd, ← hdiv]; ring
        exact_mod_cast this
      have hR' : (R : ℝ) = n * d + e := by
        have : R = n * d + e := by rw [← hdiv]; ring
        exact_mod_cast this
      have d0' : (0 : ℝ) < d := by exact_mod_cast d0
      rcases Nat.eq_zero_or_pos e with e0 | e0
      · subst e0
        unfold rung
        rw [hS', hR']; push_cast; field_simp
        ring
      · -- between two rungs
        exfalso
        have e0' : (0 : ℝ) < e := by exact_mod_cast e0
        have e1' : (e : ℝ) < d := by exact_mod_cast hmod
        have h1 : rung n < R / S := by
          unfold rung
          rw [div_lt_div_iff₀ (by positivity) S0, hS', hR']; nlinarith
        have h2 : (R : ℝ) / S < rung (n + 1) := by
          unfold rung
          rw [div_lt_div_iff₀ S0 (by positivity), hS', hR']; push_cast; nlinarith
        have := closer n0 h1 h2 ψ hB hC
        have := (gap n0 h1 h2).2.2.2.2.2
        linarith
  · rintro (h | ⟨n, n0, h⟩)
    · subst h; exact same_size hS
    · exact on_rung n0 h

end WhatIsnt
