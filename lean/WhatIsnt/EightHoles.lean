import WhatIsnt.Bridge

/-!
# The eight holes

`Statement.lean` says what `HasAME` and `Allowed` mean.
-/

namespace WhatIsnt

/-- **Theorem 8 (i).** Two qubits, a system C with `c` levels and a system D with `d` levels, `c ≤ d < 4 c`:
an AME state needs at least four levels in D, and at most `4 c - 4`. -/
theorem four_levels {c d : ℕ} (h : HasAME ![2, 2, c, d]) (hc : 2 ≤ c) (hcd : c ≤ d) (hd : d < 4 * c) :
    4 ≤ d ∧ d ≤ 4 * c - 4 := by
  obtain ⟨ψ, hψ⟩ := h
  have hP := hψ.evenProjector hc hcd hd.le
  exact ⟨hP.four_le (by omega), hP.le_sub_four (by omega) hd⟩

/-- **Theorem 8 (ii).** 2235 has no AME state. -/
theorem no_2235 : ¬ HasAME ![2, 2, 3, 5] := by
  rintro ⟨ψ, h⟩
  exact not_even_five (h.evenProjector (by norm_num) (by norm_num) (by norm_num))

/-- Its mirror image 2237 has none either. -/
theorem no_2237 : ¬ HasAME ![2, 2, 3, 7] := by
  rintro ⟨ψ, h⟩
  exact not_even_seven (h.evenProjector (by norm_num) (by norm_num) (by norm_num))

/-- the eight: `(c, d)` stands for `2 × 2 × c × d` -/
def holes : List (ℕ × ℕ) := [(2, 2), (2, 3), (2, 5), (2, 6), (3, 3), (3, 5), (3, 7), (3, 9)]

/-- **Theorem 1 of "What Isn't".** These eight systems pass the known test, and none of them has an absolutely
maximally entangled state. -/
theorem eight_holes : ∀ p ∈ holes, Allowed 2 2 p.1 p.2 ∧ ¬ HasAME ![2, 2, p.1, p.2] := by
  intro p hp
  simp only [holes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, fun h => by have := four_levels h (by norm_num) (by norm_num) (by norm_num); omega⟩
  · exact ⟨by decide, fun h => by have := four_levels h (by norm_num) (by norm_num) (by norm_num); omega⟩
  · exact ⟨by decide, fun h => by have := four_levels h (by norm_num) (by norm_num) (by norm_num); omega⟩
  · exact ⟨by decide, fun h => by have := four_levels h (by norm_num) (by norm_num) (by norm_num); omega⟩
  · exact ⟨by decide, fun h => by have := four_levels h (by norm_num) (by norm_num) (by norm_num); omega⟩
  · exact ⟨by decide, no_2235⟩
  · exact ⟨by decide, no_2237⟩
  · exact ⟨by decide, fun h => by have := four_levels h (by norm_num) (by norm_num) (by norm_num); omega⟩

end WhatIsnt
