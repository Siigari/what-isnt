import WhatIsnt.Bridge
import WhatIsnt.Terms
import WhatIsnt.Smaller

/-! # What is

Two qubits and a system C with two or three levels. Four states that exist, and the large ones. -/

open Finset
open scoped ComplexConjugate

namespace WhatIsnt

/-- the test for a list of terms, for every group that has to be maximally mixed -/
def Good {n T : ℕ} (dim : Fin n → ℕ) (term : Fin T → ∀ i, Fin (dim i)) (wt : Fin T → ℕ) (N : ℕ) : Prop :=
  ∀ S : Finset (Fin n), ∏ i ∈ S, dim i ≤ ∏ i ∈ Sᶜ, dim i →
    (∀ t u, (∀ i ∉ S, term u i = term t i) → u = t) ∧
    ∀ x : (∀ i, Fin (dim i)), (∏ i ∈ S, dim i) * ∑ t, (if ∀ i ∈ S, term t i = x i then wt t else 0) = N

lemma Good.hasAME {n T : ℕ} {dim : Fin n → ℕ} {term : Fin T → ∀ i, Fin (dim i)} {wt : Fin T → ℕ} {N : ℕ} (hN : N ≠ 0)
    (h : Good dim term wt N) : HasAME dim :=
  ⟨ofTerms term wt N, fun S hS => ofTerms_mixed term wt hN (h S hS).1 (h S hS).2⟩

/-- 2224: `(|0000⟩ + |0111⟩ + |1012⟩ + |1103⟩) / 2` -/
theorem hasAME_2224 : HasAME ![2, 2, 2, 4] := by
  refine Good.hasAME (T := 4) (N := 4) (term := fun t =>
    lev (c := 2) (d := 4) (![0, 0, 1, 1] t) (![0, 1, 0, 1] t) (![0, 1, 1, 0] t) t) (wt := fun _ => 1) (by norm_num) ?_
  unfold Good; decide +kernel

/-- 2234: `|1000⟩, |0021⟩, |1122⟩, |0103⟩` with the weight 2/12 and `|0110⟩, |1111⟩, |0012⟩, |1013⟩` with 1/12 -/
theorem hasAME_2234 : HasAME ![2, 2, 3, 4] := by
  refine Good.hasAME (T := 8) (N := 12) (term := fun t =>
    lev (c := 3) (d := 4) (![1, 0, 1, 0, 0, 1, 0, 1] t) (![0, 0, 1, 1, 1, 1, 0, 0] t) (![0, 2, 2, 0, 1, 1, 1, 1] t)
      (![0, 1, 2, 3, 0, 1, 2, 3] t)) (wt := ![2, 2, 2, 2, 1, 1, 1, 1]) (by norm_num) ?_
  unfold Good; decide +kernel

end WhatIsnt
