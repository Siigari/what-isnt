import WhatIsnt.QuarterLower
import WhatIsnt.QuarterStates

/-!
# From the two halves to the quarter

In this file and in the ones before it, B is the larger system, with `S` levels, and C the smaller one, with `R` levels.
`Quarter.lean` puts them in the usual order.
-/

namespace WhatIsnt

lemma OffBy.mono {k : ℕ} {q q' : ℝ} {ρ : Fin k → Fin k → ℂ} (h : OffBy q ρ) (hq : q ≤ q') : OffBy q' ρ := by
  obtain ⟨c, hc, hb⟩ := h
  refine ⟨c, hc, fun v => ?_⟩
  have h0 : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  exact ⟨le_trans (by gcongr) (hb v).1, (hb v).2.trans (by gcongr)⟩

lemma OffBy.nonneg {k : ℕ} {q : ℝ} {ρ : Fin k → Fin k → ℂ} (h : OffBy q ρ) (hk : 0 < k) : 0 ≤ q := by
  obtain ⟨c, hc, hb⟩ := h
  have h1 := (hb fun _ => 1).1.trans (hb fun _ => 1).2
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [norm_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  have h2 : Real.exp (-q) ≤ Real.exp q := by
    have h3 := le_of_mul_le_mul_right h1 k0
    exact le_of_mul_le_mul_left h3 hc
  have := Real.exp_le_exp.1 h2
  linarith

/-- **On a rung** all three can be maximally mixed. -/
theorem on_rung {n S R : ℕ} (hn : 1 ≤ n) (h : (R : ℝ) / S = rung n) : ∃ ψ : Triple S R, EvenUpTo 0 ψ := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have S0 : (S : ℝ) ≠ 0 := by
    intro h0
    have : 0 < rung n := by unfold rung; positivity
    rw [h0, div_zero] at h; linarith
  have e : (n + 1) * R = n * S := by
    unfold rung at h
    rw [div_eq_div_iff S0 (by positivity)] at h
    have : (((n + 1) * R : ℕ) : ℝ) = (n * S : ℕ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨x, hx⟩ : n + 1 ∣ S := by
    have : n + 1 ∣ n * S := ⟨R, e.symm⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_left (by simp) this)
  have hR : R = x * n := by
    have : (n + 1) * R = (n + 1) * (x * n) := by rw [e, hx]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) this
  have x0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; simp at hx; exact absurd (by exact_mod_cast hx) S0
    · exact h
  let eB : LB n x 0 ≃ Fin S := Fintype.equivFinOfCardEq (by simp [hx]; ring)
  let eC : LC n x 0 ≃ Fin R := Fintype.equivFinOfCardEq (by simp [hR])
  have x0' : (0 : ℝ) < x := by exact_mod_cast x0
  refine ⟨best eB eC 1 1, best_even eB eC (cB := n) (cC := n + 1) ?_ n0 (by positivity) ?_ ?_ ?_ ?_⟩
  · unfold wA; positivity
  · intro _; simp
  · intro h; exact absurd h (lt_irrefl 0)
  · intro _; simp
  · intro h; exact absurd h (lt_irrefl 0)

/-- What both directions use: the gap in whole numbers, and the size of the step. -/
lemma gap {n S R : ℕ} (hn : 1 ≤ n) (h1 : rung n < R / S) (h2 : (R : ℝ) / S < rung (n + 1)) :
    n * S < (n + 1) * R ∧ (n + 2) * R < (n + 1) * S ∧ 0 < S ∧ 0 < R ∧
      rung (n + 1) / rung n = ((n : ℝ) + 1) ^ 2 / (n * (n + 2)) ∧ 0 < Real.log (rung (n + 1) / rung n) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have S0 : (0 : ℝ) < S := by
    rcases Nat.eq_zero_or_pos S with h | h
    · subst h
      have : 0 < rung n := by unfold rung; positivity
      simp at h1; linarith
    · exact_mod_cast h
  have g1 : n * S < (n + 1) * R := by
    unfold rung at h1
    rw [div_lt_div_iff₀ (by positivity) S0] at h1
    have : ((n * S : ℕ) : ℝ) < ((n + 1) * R : ℕ) := by push_cast; linarith
    exact_mod_cast this
  have g2 : (n + 2) * R < (n + 1) * S := by
    unfold rung at h2
    rw [div_lt_div_iff₀ S0 (by positivity)] at h2
    push_cast at h2
    have : (((n + 2) * R : ℕ) : ℝ) < ((n + 1) * S : ℕ) := by push_cast; linarith
    exact_mod_cast this
  have R1 : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · subst h; omega
    · exact h
  have step : rung (n + 1) / rung n = ((n : ℝ) + 1) ^ 2 / (n * (n + 2)) := by
    unfold rung; push_cast; field_simp; ring
  refine ⟨g1, g2, by exact_mod_cast S0, R1, step, Real.log_pos ?_⟩
  rw [step, one_lt_div (by positivity)]; nlinarith

/-- **Nothing is closer.** Between two rungs B and C are together off by at least half of the step, whatever the qubit does. -/
theorem closer {n S R : ℕ} (hn : 1 ≤ n) (h1 : rung n < R / S) (h2 : (R : ℝ) / S < rung (n + 1)) {p q : ℝ}
    (ψ : Triple S R) (hoB : OffBy p (stateB ψ)) (hoC : OffBy q (stateC ψ)) :
    1 / 2 * Real.log (rung (n + 1) / rung n) ≤ p + q := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨g1, g2, _, _, step, _⟩ := gap hn h1 h2
  rw [step]
  obtain ⟨c, hc, hB⟩ := hoB
  obtain ⟨c', hc', hC⟩ := hoC
  obtain ⟨l1, l2⟩ := lower ψ hB hC (by positivity) (by positivity) g1 g2
  have hp := Real.exp_pos p
  have hq := Real.exp_pos q
  have hmul : ((n : ℝ) + 1) ^ 2 * (Real.exp (-p) * Real.exp (-q)) ≤ n * (n + 2) * (Real.exp p * Real.exp q) := by
    have := mul_le_mul l1 l2 (by positivity) (by positivity)
    have cc : 0 < c * c' := by positivity
    refine le_of_mul_le_mul_right ?_ cc
    calc ((n : ℝ) + 1) ^ 2 * (Real.exp (-p) * Real.exp (-q)) * (c * c')
        = (n + 1) * (c * Real.exp (-p)) * ((n + 1) * (c' * Real.exp (-q))) := by ring
      _ ≤ n * (c' * Real.exp q) * ((n + 2) * (c * Real.exp p)) := this
      _ = n * (n + 2) * (Real.exp p * Real.exp q) * (c * c') := by ring
  have : ((n : ℝ) + 1) ^ 2 / (n * (n + 2)) ≤ Real.exp (2 * (p + q)) := by
    rw [div_le_iff₀ (by positivity)]
    have e2 : Real.exp (2 * (p + q)) = (Real.exp p * Real.exp q) ^ 2 := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]; norm_num
    have e1 : Real.exp (-p) * Real.exp (-q) * (Real.exp p * Real.exp q) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf; simp
    rw [e2]
    calc ((n : ℝ) + 1) ^ 2 = ((n : ℝ) + 1) ^ 2 * (Real.exp (-p) * Real.exp (-q) * (Real.exp p * Real.exp q)) := by rw [e1]; ring
      _ = ((n : ℝ) + 1) ^ 2 * (Real.exp (-p) * Real.exp (-q)) * (Real.exp p * Real.exp q) := by ring
      _ ≤ n * (n + 2) * (Real.exp p * Real.exp q) * (Real.exp p * Real.exp q) := by gcongr
      _ = (Real.exp p * Real.exp q) ^ 2 * (n * (n + 2)) := by ring
  have := Real.log_le_log (by positivity) this
  rw [Real.log_exp] at this
  linarith

/-- **And every way of sharing the half step is possible,** with the qubit maximally mixed. -/
theorem sharing {n S R : ℕ} (hn : 1 ≤ n) (h1 : rung n < R / S) (h2 : (R : ℝ) / S < rung (n + 1)) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 1 / 2 * Real.log (rung (n + 1) / rung n) ≤ p + q) :
    ∃ ψ : Triple S R, OffBy 0 (stateA ψ) ∧ OffBy p (stateB ψ) ∧ OffBy q (stateC ψ) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨g1, g2, _, _, step, L0⟩ := gap hn h1 h2
  rw [step] at hpq L0
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le g2.le
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le g1.le
  have x0 : 0 < x := by omega
  have x0' : (0 : ℝ) < x := by exact_mod_cast x0
  -- `x` small blocks and `y` large ones fill B and C
  have hxz : (x : ℤ) = (n + 1) * S - (n + 2) * R := by
    have : (((n + 1) * S : ℕ) : ℤ) = ((n + 2) * R + x : ℕ) := by rw [hx]
    push_cast at this; linarith
  have hyz : (y : ℤ) = (n + 1) * R - n * S := by
    have : (((n + 1) * R : ℕ) : ℤ) = (n * S + y : ℕ) := by rw [hy]
    push_cast at this; linarith
  have cB : x * (n + 1) + y * (n + 1 + 1) = S := by
    have : ((x * (n + 1) + y * (n + 1 + 1) : ℕ) : ℤ) = S := by push_cast; rw [hxz, hyz]; ring
    exact_mod_cast this
  have cC : x * n + y * (n + 1) = R := by
    have : ((x * n + y * (n + 1) : ℕ) : ℤ) = R := by push_cast; rw [hxz, hyz]; ring
    exact_mod_cast this
  let eB : LB n x y ≃ Fin S := Fintype.equivFinOfCardEq (by simpa using cB)
  let eC : LC n x y ≃ Fin R := Fintype.equivFinOfCardEq (by simpa using cC)
  -- share exactly half of the step
  obtain ⟨p₀, q₀, p0, q0, hp₀, hq₀, hsum⟩ : ∃ p₀ q₀ : ℝ, 0 ≤ p₀ ∧ 0 ≤ q₀ ∧ p₀ ≤ p ∧ q₀ ≤ q ∧
      p₀ + q₀ = 1 / 2 * Real.log (((n : ℝ) + 1) ^ 2 / (n * (n + 2))) := by
    rcases le_total p (1 / 2 * Real.log (((n : ℝ) + 1) ^ 2 / (n * (n + 2)))) with h | h
    · exact ⟨p, _ - p, hp, sub_nonneg.2 h, le_rfl, by linarith, by ring⟩
    · exact ⟨_, 0, by positivity, le_rfl, h, hq, add_zero _⟩
  have EG : (Real.exp p₀ * Real.exp q₀) ^ 2 = ((n : ℝ) + 1) ^ 2 / (n * (n + 2)) := by
    rw [← Real.exp_add, ← Real.exp_nat_mul, hsum]
    have : ((2 : ℕ) : ℝ) * (1 / 2 * Real.log (((n : ℝ) + 1) ^ 2 / (n * (n + 2)))) = Real.log (((n : ℝ) + 1) ^ 2 / (n * (n + 2))) := by
      push_cast; ring
    rw [this, Real.exp_log (by positivity)]
  have E1 : 1 ≤ Real.exp p₀ := Real.one_le_exp p0
  have G1 : 1 ≤ Real.exp q₀ := Real.one_le_exp q0
  have Em : Real.exp (-p₀) = (Real.exp p₀)⁻¹ := Real.exp_neg p₀
  have Gm : Real.exp (-q₀) = (Real.exp q₀)⁻¹ := Real.exp_neg q₀
  obtain ⟨E, hE⟩ : ∃ E, Real.exp p₀ = E := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, Real.exp q₀ = G := ⟨_, rfl⟩
  rw [hE] at EG E1 Em
  rw [hG] at EG G1 Gm
  have E0 : 0 < E := by linarith
  have G0 : 0 < G := by linarith
  have Einv : E⁻¹ ≤ E := (inv_le_one_of_one_le₀ E1).trans E1
  have Ginv : G⁻¹ ≤ G := (inv_le_one_of_one_le₀ G1).trans G1
  have EG' : (E * G) ^ 2 * (n * (n + 2)) = ((n : ℝ) + 1) ^ 2 := by rw [EG]; field_simp
  have hs : √(E⁻¹ / n) ^ 2 = E⁻¹ / n := Real.sq_sqrt (by positivity)
  have ht : √(E / (n + 1)) ^ 2 = E / (n + 1) := Real.sq_sqrt (by positivity)
  -- the eigenvalues are `E⁻¹` and `E` for B, and the two in `e3` and `e4` for C
  have e1 : E⁻¹ / n * n = E⁻¹ := by field_simp
  have e2 : E / (n + 1) * (n + 1) = E := by field_simp
  have e3 : E⁻¹ / n * (n + 1) = E * G * (n + 2) / (n + 1) * G := by
    field_simp
    linear_combination -EG'
  have e4 : E / (n + 1) * (n + 2) = E * G * (n + 2) / (n + 1) * G⁻¹ := by field_simp
  have c0 : 0 ≤ E * G * (n + 2) / (n + 1) := by positivity
  have key := best_even eB eC (s := √(E⁻¹ / n)) (t := √(E / (n + 1))) (p := p₀) (q := q₀) (cB := 1)
    (cC := E * G * (n + 2) / (n + 1)) (by unfold wA; rw [hs, ht]; positivity) one_pos (by positivity)
    (fun _ => by rw [hs, Em, hE, e1, one_mul, one_mul]; exact ⟨le_rfl, Einv⟩)
    (fun _ => by rw [ht, Em, hE, e2, one_mul, one_mul]; exact ⟨Einv, le_rfl⟩)
    (fun _ => by rw [hs, Gm, hG, e3]; exact ⟨mul_le_mul_of_nonneg_left Ginv c0, le_rfl⟩)
    (fun _ => by rw [ht, Gm, hG, e4]; exact ⟨le_rfl, mul_le_mul_of_nonneg_left Ginv c0⟩)
  exact ⟨_, key.1, key.2.1.mono hp₀, key.2.2.mono hq₀⟩

/-- **The quarter.** Let `R / S` lie between two neighboring rungs. All three parties can be even up to `q` if and only if `q` is at least
a quarter of the step between the two rungs, measured as a logarithm. -/
theorem quarter {n S R : ℕ} (hn : 1 ≤ n) (h1 : rung n < R / S) (h2 : (R : ℝ) / S < rung (n + 1)) (q : ℝ) :
    (∃ ψ : Triple S R, EvenUpTo q ψ) ↔ 1 / 4 * Real.log (rung (n + 1) / rung n) ≤ q := by
  obtain ⟨_, _, _, _, _, L0⟩ := gap hn h1 h2
  constructor
  · rintro ⟨ψ, _, hB, hC⟩
    linarith [closer hn h1 h2 ψ hB hC]
  · intro hq
    have q0 : 0 ≤ q := by linarith
    obtain ⟨ψ, hA, hB, hC⟩ := sharing hn h1 h2 q0 q0 (by linarith)
    exact ⟨ψ, hA.mono q0, hB, hC⟩

end WhatIsnt
