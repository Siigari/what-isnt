import WhatIsnt.Bridge
import WhatIsnt.Terms
import WhatIsnt.Smaller

/-! # Large systems D

If D has at least as many levels as A, B and C together, an AME state exists: D holds a copy of everything. -/

open Finset
open scoped ComplexConjugate

namespace WhatIsnt

variable {c d : ℕ}

/-- a product over a group of four parties, written out -/
lemma prod_group (S : Finset (Fin 4)) (f : Fin 4 → ℕ) : ∏ i ∈ S, f i =
    (if 0 ∈ S then f 0 else 1) * (if 1 ∈ S then f 1 else 1) * (if 2 ∈ S then f 2 else 1) * (if 3 ∈ S then f 3 else 1) := by
  have := Finset.prod_ite_mem univ S f
  rw [Finset.univ_inter] at this
  rw [← this, Fin.prod_univ_four]

/-- the copy of `a, b, k` in D -/
def copy (h : 4 * c ≤ d) (t : Fin 2 × Fin 2 × Fin c) : Fin d :=
  ⟨t.1.val + 2 * t.2.1.val + 4 * t.2.2.val, by have := t.1.isLt; have := t.2.1.isLt; have := t.2.2.isLt; omega⟩

lemma copy_inj (h : 4 * c ≤ d) {t u : Fin 2 × Fin 2 × Fin c} (e : copy h t = copy h u) : t = u := by
  obtain ⟨a, b, k⟩ := t
  obtain ⟨a', b', k'⟩ := u
  have := congrArg Fin.val e
  simp only [copy] at this
  have := a.isLt; have := b.isLt; have := a'.isLt; have := b'.isLt
  have h1 : a = a' := Fin.ext (by omega)
  have h2 : b = b' := Fin.ext (by omega)
  have h3 : k = k' := Fin.ext (by omega)
  rw [h1, h2, h3]

theorem hasAME_large (hc : 2 ≤ c) (h : 4 * c ≤ d) : HasAME ![2, 2, c, d] := by
  let term : Fin 2 × Fin 2 × Fin c → ∀ i, Fin (![2, 2, c, d] i) := fun t => lev t.1 t.2.1 t.2.2 (copy h t)
  have hN : 4 * c ≠ 0 := by omega
  refine ⟨ofTerms term (fun _ => 1) (4 * c), fun S hS => ?_⟩
  -- A, B and C together
  have hABC : MaximallyMixed (ofTerms term (fun _ => 1) (4 * c)) {0, 1, 2} := by
    refine ofTerms_mixed term _ hN (fun t u e => ?_) (fun x => ?_)
    · exact copy_inj h (e 3 (by decide))
    · let t0 : Fin 2 × Fin 2 × Fin c := ((x 0 : Fin 2), (x 1 : Fin 2), (x 2 : Fin c))
      have e : ∀ t : Fin 2 × Fin 2 × Fin c, (∀ i ∈ ({0, 1, 2} : Finset (Fin 4)), term t i = x i) ↔ t = t0 := by
        intro t
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        exact ⟨fun ⟨h0, h1, h2⟩ => Prod.ext h0 (Prod.ext h1 h2), fun h => by subst h; exact ⟨rfl, rfl, rfl⟩⟩
      refine (congrArg (_ * ·) (Finset.sum_congr rfl fun t _ => if_congr (e t) rfl rfl)).trans ?_
      rw [Finset.sum_ite_eq' univ _ (fun _ => 1), if_pos (Finset.mem_univ _), mul_one]
      refine (prod_group _ _).trans ?_
      simp
  by_cases h3 : 3 ∈ S
  · -- D is in the group: then the group is D alone, and `d = 4 c`
    rw [prod_group, prod_group] at hS
    have hd : 8 ≤ d := by omega
    have h012 : (0 ∉ S ∧ 1 ∉ S ∧ 2 ∉ S) ∧ d = 4 * c := by
      by_cases h0 : 0 ∈ S <;> by_cases h1 : 1 ∈ S <;> by_cases h2 : 2 ∈ S <;>
        simp [h0, h1, h2, h3] at hS ⊢ <;> nlinarith
    have hS3 : S = {3} := by
      ext i; fin_cases i <;> simp [h012.1.1, h012.1.2.1, h012.1.2.2, h3]
    subst hS3
    refine ofTerms_mixed term _ hN (fun t u e => ?_) (fun x => ?_)
    · obtain ⟨a, b, k⟩ := t
      obtain ⟨a', b', k'⟩ := u
      have e0 : a' = a := e 0 (by decide)
      have e1 : b' = b := e 1 (by decide)
      have e2 : k' = k := e 2 (by decide)
      rw [e0, e1, e2]
    · -- every level of D is used once
      have hx : (x 3 : Fin d).val < 4 * c := lt_of_lt_of_eq (Fin.isLt (x 3 : Fin d)) h012.2
      let t0 : Fin 2 × Fin 2 × Fin c := (⟨(x 3 : Fin d).val % 2, by omega⟩, ⟨(x 3 : Fin d).val / 2 % 2, by omega⟩,
        ⟨(x 3 : Fin d).val / 4, by omega⟩)
      have ht0 : copy h t0 = (x 3 : Fin d) := Fin.ext (by simp only [copy, t0]; omega)
      have e : ∀ t : Fin 2 × Fin 2 × Fin c, (∀ i ∈ ({3} : Finset (Fin 4)), term t i = x i) ↔ t = t0 := by
        intro t
        simp only [Finset.mem_singleton, forall_eq]
        exact ⟨fun e => copy_inj h (e.trans ht0.symm), fun e => by rw [e]; exact ht0⟩
      refine (congrArg (_ * ·) (Finset.sum_congr rfl fun t _ => if_congr (e t) rfl rfl)).trans ?_
      rw [Finset.sum_ite_eq' univ _ (fun _ => 1), if_pos (Finset.mem_univ _), mul_one, Finset.prod_singleton]
      exact h012.2
  · -- D is not in the group
    refine hABC.mono fun i hi => ?_
    fin_cases i
    · simp
    · simp
    · simp
    · exact absurd hi h3

end WhatIsnt
