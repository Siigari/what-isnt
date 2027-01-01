import Mathlib.Data.Complex.BigOperators
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The quarter: the statement

Everything that the theorems in `Quarter.lean` talk about is defined on this page. A qubit A and two larger systems B and C are in
a pure state. How close can all three be to maximally mixed? Read this page and `Quarter.lean`, and you know what has been proven.
The other files are only the way there; Lean has checked them.
-/

open Finset
open scoped ComplexConjugate

namespace WhatIsnt

/-- A pure state of a qubit A, a system B with `k` levels and a system C with `l` levels: one complex number for every way to choose
one level in each. (Its length does not have to be 1.) -/
abbrev Triple (k l : ℕ) : Type := Fin 2 → Fin k → Fin l → ℂ

/-- the state of A alone, as a matrix -/
def stateA {k l : ℕ} (ψ : Triple k l) (i j : Fin 2) : ℂ := ∑ b, ∑ c, ψ i b c * conj (ψ j b c)

/-- the state of B alone, as a matrix -/
def stateB {k l : ℕ} (ψ : Triple k l) (i j : Fin k) : ℂ := ∑ a, ∑ c, ψ a i c * conj (ψ a j c)

/-- the state of C alone, as a matrix -/
def stateC {k l : ℕ} (ψ : Triple k l) (i j : Fin l) : ℂ := ∑ a, ∑ b, ψ a b i * conj (ψ a b j)

/-- All eigenvalues of `ρ` lie between `m` and `M`. It is said without eigenvalues:
`m |v|² ≤ ⟨v, ρ v⟩ ≤ M |v|²` for every vector `v`. -/
def Between {k : ℕ} (m M : ℝ) (ρ : Fin k → Fin k → ℂ) : Prop :=
  ∀ v : Fin k → ℂ, m * ∑ i, ‖v i‖ ^ 2 ≤ (∑ i, ∑ j, conj (v i) * ρ i j * v j).re ∧
    (∑ i, ∑ j, conj (v i) * ρ i j * v j).re ≤ M * ∑ i, ‖v i‖ ^ 2

/-- All eigenvalues of `ρ` are equal to one positive number `c`, up to factors between `exp (-q)` and `exp q`.
On a logarithmic scale none of them is further than `q` from `c`. For `q = 0` they are all equal: `ρ` is maximally mixed. -/
def OffBy {k : ℕ} (q : ℝ) (ρ : Fin k → Fin k → ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Between (c * Real.exp (-q)) (c * Real.exp q) ρ

/-- Each of the three is off by at most `q`. For `q = 0` all three are maximally mixed. -/
def EvenUpTo {k l : ℕ} (q : ℝ) (ψ : Triple k l) : Prop :=
  OffBy q (stateA ψ) ∧ OffBy q (stateB ψ) ∧ OffBy q (stateC ψ)

/-- The rungs of the ladder: 1/2, 2/3, 3/4, 4/5, ... for `n` = 1, 2, 3, 4, ... -/
noncomputable def rung (n : ℕ) : ℝ := n / (n + 1)

end WhatIsnt
