import WhatIsnt.Ladder

/-!
# The quarter

A qubit A, a system B with `R` levels and a system C with `S` levels are in a pure state, and `R ≤ S`.
`QuarterStatement.lean` says what `Triple`, `stateA`, `stateB`, `stateC`, `OffBy`, `EvenUpTo` and `rung` mean.

* `the_ladder`: for which sizes all three can be maximally mixed. This was known (Bryan, Reichstein and Van Raamsdonk 2018, and
  with Leutheusser 2019).
* `nothing_is_closer` and `every_sharing`: what is possible for all the other sizes.
* `the_quarter`: the same in one number.
-/

open Finset
open scoped ComplexConjugate

namespace WhatIsnt

variable {n R S : ℕ}

/-- the same state with B and C exchanged -/
def swap {k l : ℕ} (ψ : Triple k l) : Triple l k := fun a c b => ψ a b c

lemma stateA_swap {k l : ℕ} (ψ : Triple k l) : stateA (swap ψ) = stateA ψ := by
  funext i j; exact Finset.sum_comm
lemma stateB_swap {k l : ℕ} (ψ : Triple k l) : stateB (swap ψ) = stateC ψ := rfl
lemma stateC_swap {k l : ℕ} (ψ : Triple k l) : stateC (swap ψ) = stateB ψ := rfl

lemma evenUpTo_swap {k l : ℕ} (q : ℝ) : (∃ ψ : Triple k l, EvenUpTo q ψ) ↔ ∃ ψ : Triple l k, EvenUpTo q ψ := by
  have : ∀ {k l : ℕ}, (∃ ψ : Triple k l, EvenUpTo q ψ) → ∃ ψ : Triple l k, EvenUpTo q ψ := by
    rintro k l ⟨ψ, hA, hB, hC⟩
    exact ⟨swap ψ, by rwa [stateA_swap], by rwa [stateB_swap], by rwa [stateC_swap]⟩
  exact ⟨this, this⟩

/-- **The ladder.** All three can be maximally mixed if and only if `R = S` or `R / S` is one of the rungs 1/2, 2/3, 3/4, ... -/
theorem the_ladder (hS : 2 ≤ S) (hR : R ≤ S) :
    (∃ ψ : Triple R S, EvenUpTo 0 ψ) ↔ R = S ∨ ∃ n, 1 ≤ n ∧ (R : ℝ) / S = rung n := by
  rw [evenUpTo_swap]; exact ladder hS hR

/-- **Nothing is closer.** Let `R / S` lie between two neighboring rungs. In every pure state B and C are together off by at least half
of the step between the two rungs, measured as a logarithm. -/
theorem nothing_is_closer (hn : 1 ≤ n) (h1 : rung n < R / S) (h2 : (R : ℝ) / S < rung (n + 1)) (ψ : Triple R S) {p q : ℝ}
    (hB : OffBy p (stateB ψ)) (hC : OffBy q (stateC ψ)) :
    1 / 2 * Real.log (rung (n + 1) / rung n) ≤ p + q := by
  have := closer hn h1 h2 (swap ψ) (p := q) (q := p) (by rwa [stateB_swap]) (by rwa [stateC_swap])
  linarith

/-- **And every sharing occurs.** B and C can share this half step between them in every way, with the qubit maximally mixed. -/
theorem every_sharing (hn : 1 ≤ n) (h1 : rung n < R / S) (h2 : (R : ℝ) / S < rung (n + 1)) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 1 / 2 * Real.log (rung (n + 1) / rung n) ≤ p + q) :
    ∃ ψ : Triple R S, OffBy 0 (stateA ψ) ∧ OffBy p (stateB ψ) ∧ OffBy q (stateC ψ) := by
  obtain ⟨ψ, hA, hC, hB⟩ := sharing hn h1 h2 hq hp (by linarith)
  exact ⟨swap ψ, by rwa [stateA_swap], by rwa [stateB_swap], by rwa [stateC_swap]⟩

/-- **The quarter.** Let `R / S` lie between two neighboring rungs. All three can be even up to `q` if and only if `q` is at least a quarter
of the step between the two rungs, measured as a logarithm. -/
theorem the_quarter (hn : 1 ≤ n) (h1 : rung n < R / S) (h2 : (R : ℝ) / S < rung (n + 1)) (q : ℝ) :
    (∃ ψ : Triple R S, EvenUpTo q ψ) ↔ 1 / 4 * Real.log (rung (n + 1) / rung n) ≤ q := by
  rw [evenUpTo_swap]; exact quarter hn h1 h2 q

end WhatIsnt

#print axioms WhatIsnt.the_ladder
#print axioms WhatIsnt.nothing_is_closer
#print axioms WhatIsnt.every_sharing
#print axioms WhatIsnt.the_quarter
