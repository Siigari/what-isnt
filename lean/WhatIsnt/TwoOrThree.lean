import WhatIsnt.EightHoles
import WhatIsnt.ExistEight
import WhatIsnt.Large

/-!
# Where the holes live

All eight holes are two qubits with a system C of two or three levels. For these C the question is answered completely here,
for every size of D. `Statement.lean` says what `HasAME` and `Allowed` mean.
-/

namespace WhatIsnt

/-- **Two qubits and C with two levels.** An AME state exists for D with 4 levels, and from 8 levels on. -/
theorem two_levels {d : ℕ} (hd : 2 ≤ d) : HasAME ![2, 2, 2, d] ↔ d = 4 ∨ 8 ≤ d := by
  constructor
  · intro h
    by_cases h8 : 8 ≤ d
    · exact Or.inr h8
    · have := four_levels h (by norm_num) hd (by omega)
      left; omega
  · rintro (rfl | h)
    · exact hasAME_2224
    · exact hasAME_large (by norm_num) (by omega)

/-- **Two qubits and C with three levels.** An AME state exists for D with 4, 6 or 8 levels, and from 12 levels on. -/
theorem three_levels {d : ℕ} (hd : 3 ≤ d) : HasAME ![2, 2, 3, d] ↔ d = 4 ∨ d = 6 ∨ d = 8 ∨ 12 ≤ d := by
  constructor
  · intro h
    by_cases h12 : 12 ≤ d
    · exact Or.inr (Or.inr (Or.inr h12))
    · have := four_levels h (by norm_num) hd (by omega)
      have h5 : d ≠ 5 := fun e => no_2235 (e ▸ h)
      have h7 : d ≠ 7 := fun e => no_2237 (e ▸ h)
      omega
  · rintro (rfl | rfl | rfl | h)
    · exact hasAME_2234
    · exact hasAME_2236
    · exact hasAME_2238
    · exact hasAME_large (by norm_num) (by omega)

/-- So these are exactly the systems of two qubits with a C of two or three levels that pass the known test
and still have no AME state: the eight holes. -/
theorem exactly_the_eight {c d : ℕ} (hc : c = 2 ∨ c = 3) (hcd : c ≤ d) :
    (Allowed 2 2 c d ∧ ¬ HasAME ![2, 2, c, d]) ↔ (c, d) ∈ holes := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases hc with rfl | rfl
    · rw [two_levels hcd] at h2
      have : d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · decide
      · exact absurd h1 (by decide)
    · rw [three_levels hcd] at h2
      have : d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · decide
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
  · exact fun h => eight_holes (c, d) h

end WhatIsnt

#print axioms WhatIsnt.eight_holes
#print axioms WhatIsnt.two_levels
#print axioms WhatIsnt.three_levels
#print axioms WhatIsnt.exactly_the_eight
