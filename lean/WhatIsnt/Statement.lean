import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-!
# What Isn't: the statement

Everything that the theorem at the end talks about is defined on this page. Read this page and the theorems
in `EightHoles.lean` and `TwoOrThree.lean`, and you know what has been proven. The other files are only the way there;
Lean has checked them.
-/

open Finset
open scoped ComplexConjugate

namespace WhatIsnt

/-- A pure state of `n` systems with `dim i` levels each: one complex number for every way to choose
one level in each system. -/
abbrev PureState {n : ℕ} (dim : Fin n → ℕ) : Type := (∀ i, Fin (dim i)) → ℂ

variable {n : ℕ} {dim : Fin n → ℕ}

/-- The state of the parties in `S` when all others are traced out, as a matrix. The row `x` and the column `y`
are choices of levels; only the levels of the parties in `S` matter. The sum runs over all `z` that agree with `x`
on `S`, which means over all levels of the parties that are not in `S`. -/
def reduced (ψ : PureState dim) (S : Finset (Fin n)) (x y : ∀ i, Fin (dim i)) : ℂ :=
  ∑ z : (∀ i, Fin (dim i)), if ∀ i ∈ S, z i = x i then ψ z * conj (ψ fun i => if i ∈ S then y i else z i) else 0

/-- The parties in `S` are maximally mixed: their state is the unit matrix divided by its size. -/
def MaximallyMixed (ψ : PureState dim) (S : Finset (Fin n)) : Prop :=
  ∀ x y, reduced ψ S x y = if ∀ i ∈ S, x i = y i then 1 / ((∏ i ∈ S, dim i : ℕ) : ℂ) else 0

/-- Absolutely maximally entangled: every group of parties whose dimension is not larger than that of the rest is
maximally mixed. (For the empty group this says that `ψ` has length 1.) -/
def IsAME (ψ : PureState dim) : Prop :=
  ∀ S : Finset (Fin n), ∏ i ∈ S, dim i ≤ ∏ i ∈ Sᶜ, dim i → MaximallyMixed ψ S

/-- The systems with these numbers of levels can be in an AME state. -/
def HasAME (dim : Fin n → ℕ) : Prop := ∃ ψ : PureState dim, IsAME ψ

/-! ## The known test

Bryan, Reichstein and Van Raamsdonk found out for which `x`, `y`, `z` three systems with `x`, `y` and `z` levels can all be
maximally mixed in one pure state. Here is only their formula, not a proof of it. -/

/-- formula (1) of the paper -/
def Test (x y z : ℕ) : Prop :=
  x ^ 2 + y ^ 2 + z ^ 2 + (x.gcd (y.gcd z)) ^ 2 ≤ x * y * z + (x.gcd y) ^ 2 + (x.gcd z) ^ 2 + (y.gcd z) ^ 2

/-- Four systems are allowed if the test is passed by every way of putting them into three groups, none of them larger
than the product of the other two. -/
def Allowed (a b c d : ℕ) : Prop :=
  ∀ g ∈ [(a * b, c, d), (a * c, b, d), (a * d, b, c), (b * c, a, d), (b * d, a, c), (c * d, a, b)],
    g.1 ≤ g.2.1 * g.2.2 → g.2.1 ≤ g.1 * g.2.2 → g.2.2 ≤ g.1 * g.2.1 → Test g.1 g.2.1 g.2.2

instance (x y z : ℕ) : Decidable (Test x y z) := by unfold Test; infer_instance
instance (a b c d : ℕ) : Decidable (Allowed a b c d) := by unfold Allowed; infer_instance

end WhatIsnt
