import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

/-!
# Two maps into a space that is too small

Two linear maps `f` and `g` go from `V` to `W`. If `W` is smaller than `V`, some part of `V` is squeezed.
`two_spaces` says how much. This is all that is needed to know about the qubit: its two levels give the two maps.
-/

open Module Submodule

namespace WhatIsnt

universe u

variable {K : Type*} [Field K]

section
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- `f` applied to `u 0, ..., u (n-1)`, plus `g` applied to the same list moved on by one place:
`(f u₀, f u₁ + g u₀, ..., f uₙ₋₁ + g uₙ₋₂, g uₙ₋₁)` -/
def chain (f g : V →ₗ[K] W) (n : ℕ) : (Fin n → V) →ₗ[K] (Fin (n + 1) → W) :=
  LinearMap.pi fun i : Fin (n + 1) =>
    (if h : i.val < n then f ∘ₗ LinearMap.proj ⟨i.val, h⟩ else 0) +
    (if h : 0 < i.val then g ∘ₗ LinearMap.proj ⟨i.val - 1, by omega⟩ else 0)

lemma chain_apply (f g : V →ₗ[K] W) (n : ℕ) (u : Fin n → V) (i : Fin (n + 1)) :
    chain f g n u i = (if h : i.val < n then f (u ⟨i.val, h⟩) else 0) +
      (if h : 0 < i.val then g (u ⟨i.val - 1, by omega⟩) else 0) := by
  unfold chain
  simp only [LinearMap.pi_apply, LinearMap.add_apply]
  congr 1 <;> split_ifs <;> simp

variable [FiniteDimensional K V] [FiniteDimensional K W]

/-- If `W` is too small by the factor `n / (n+1)`, then some `k ≤ n` dimensions of `V` go into `k - 1` dimensions or fewer. -/
theorem exists_small (f g : V →ₗ[K] W) (n : ℕ) (h : (n + 1) * finrank K W < n * finrank K V) :
    ∃ P : Submodule K V, 0 < finrank K P ∧ finrank K P ≤ n ∧ P.map g ≤ P.map f ∧
      finrank K (P.map f) < finrank K P := by
  have hk : LinearMap.ker (chain f g n) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa [Module.finrank_pi_fintype] using h
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have eq : ∀ i : Fin (n + 1), (if h : i.val < n then f (u ⟨i.val, h⟩) else 0) +
      (if h : 0 < i.val then g (u ⟨i.val - 1, by omega⟩) else 0) = 0 := fun i => by
    have := congrFun (LinearMap.mem_ker.1 hu) i
    rwa [chain_apply] at this
  -- every `g (u i)` is one of the `f (u j)`, up to a sign
  have hg : ∀ i : Fin n, g (u i) ∈ (span K (Set.range u)).map f := by
    intro i
    have e := eq i.succ
    simp only [Fin.val_succ, Nat.succ_pos, dif_pos, Nat.add_sub_cancel] at e
    by_cases hi : i.val + 1 < n
    · rw [dif_pos hi] at e
      have : g (u i) = f (-(u ⟨i.val + 1, hi⟩)) := by rw [map_neg]; exact (eq_neg_of_add_eq_zero_right e)
      rw [this]
      exact Submodule.mem_map_of_mem (Submodule.neg_mem _ (subset_span ⟨_, rfl⟩))
    · rw [dif_neg hi, zero_add] at e
      have e' : g (u i) = 0 := e
      rw [e']; exact Submodule.zero_mem _
  -- the first `u i` that is not zero is sent to zero by `f`
  have hf : ∃ i, u i ≠ 0 ∧ f (u i) = 0 := by
    have hex : ∃ i : ℕ, ∃ h : i < n, u ⟨i, h⟩ ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hu0 (funext fun i => hc i.val i.isLt)
    classical
    obtain ⟨hi, hne⟩ := Nat.find_spec hex
    refine ⟨⟨Nat.find hex, hi⟩, hne, ?_⟩
    have e := eq ⟨Nat.find hex, by omega⟩
    simp only at e
    rw [dif_pos hi] at e
    by_cases h0 : 0 < Nat.find hex
    · rw [dif_pos h0] at e
      have hz : u ⟨Nat.find hex - 1, by omega⟩ = 0 := by
        by_contra hc
        exact Nat.find_min hex (m := Nat.find hex - 1) (by omega) ⟨by omega, hc⟩
      rw [hz, map_zero, add_zero] at e
      exact e
    · rw [dif_neg h0, add_zero] at e
      exact e
  obtain ⟨i, hi, hfi⟩ := hf
  have mem : ∀ j, u j ∈ span K (Set.range u) := fun j => subset_span ⟨j, rfl⟩
  refine ⟨span K (Set.range u), ?_, ?_, ?_, ?_⟩
  · refine Submodule.one_le_finrank_iff.mpr fun hb => hi ?_
    have := mem i
    rw [hb] at this
    simpa using this
  · exact (finrank_range_le_card u).trans (by simp)
  · rw [Submodule.map_span_le]
    rintro _ ⟨j, rfl⟩
    exact hg j
  · have h1 := (f.domRestrict (span K (Set.range u))).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict] at h1
    have h2 : 0 < finrank K (LinearMap.ker (f.domRestrict (span K (Set.range u)))) := by
      refine Submodule.one_le_finrank_iff.mpr fun hb => hi ?_
      have : (⟨u i, mem i⟩ : span K (Set.range u)) ∈ LinearMap.ker (f.domRestrict (span K (Set.range u))) := by
        simpa using hfi
      rw [hb] at this
      simpa using this
    omega

omit [FiniteDimensional K W] in
/-- a subspace of a quotient, pulled back -/
lemma finrank_comap_mkQ (P₁ : Submodule K V) (P' : Submodule K (V ⧸ P₁)) :
    finrank K (P'.comap P₁.mkQ) = finrank K P' + finrank K P₁ := by
  have h1 := Submodule.finrank_quotient_add_finrank (P'.comap P₁.mkQ)
  have h2 := Submodule.finrank_quotient_add_finrank P₁
  have h3 := Submodule.finrank_quotient_add_finrank P'
  have hm : (P'.comap P₁.mkQ).map P₁.mkQ = P' := Submodule.map_comap_eq_of_surjective P₁.mkQ_surjective P'
  have h4 : finrank K ((V ⧸ P₁) ⧸ P') = finrank K (V ⧸ P'.comap P₁.mkQ) :=
    ((Submodule.quotEquivOfEq _ _ hm).symm.trans
      (Submodule.quotientQuotientEquivQuotient P₁ (P'.comap P₁.mkQ) (Submodule.le_comap_mkQ P₁ P'))).finrank_eq
  omega

end

/-- **Two spaces.** For every `n` there are a part `P` of `V` and a part `Q` of `W` such that both maps send `P` into `Q`,
the ratio of their dimensions is at most `(n-1)/n`, and the ratio of what is left is at least `n/(n+1)`. -/
theorem two_spaces (n : ℕ) (d : ℕ) : ∀ (V W : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (f g : V →ₗ[K] W), finrank K V = d →
    ∃ (P : Submodule K V) (Q : Submodule K W), P.map f ≤ Q ∧ P.map g ≤ Q ∧
      n * finrank K Q + finrank K P ≤ n * finrank K P ∧
      n * finrank K V + (n + 1) * finrank K Q ≤ (n + 1) * finrank K W + n * finrank K P := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro V W _ _ _ _ _ _ f g hd
    by_cases h : n * finrank K V ≤ (n + 1) * finrank K W
    · exact ⟨⊥, ⊥, by simp, by simp, by simp, by simpa using h⟩
    · obtain ⟨P₁, hpos, hle, hgf, hlt⟩ := exists_small f g n (by omega)
      have hf1 : P₁ ≤ (P₁.map f).comap f := Submodule.le_comap_map f P₁
      have hg1 : P₁ ≤ (P₁.map f).comap g := Submodule.map_le_iff_le_comap.1 hgf
      have hq := Submodule.finrank_quotient_add_finrank P₁
      have hq' := Submodule.finrank_quotient_add_finrank (P₁.map f)
      obtain ⟨P', Q', h1, h2, h3, h4⟩ := ih (finrank K (V ⧸ P₁)) (by omega) (V ⧸ P₁) (W ⧸ P₁.map f)
        (P₁.mapQ (P₁.map f) f hf1) (P₁.mapQ (P₁.map f) g hg1) rfl
      refine ⟨P'.comap P₁.mkQ, Q'.comap (P₁.map f).mkQ, ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact h1 ⟨P₁.mkQ x, hx, by simp⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact h2 ⟨P₁.mkQ x, hx, by simp⟩
      · rw [finrank_comap_mkQ, finrank_comap_mkQ]
        have : n * finrank K (P₁.map f) + finrank K P₁ ≤ n * finrank K P₁ := by
          have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hlt)
          rw [Nat.mul_succ] at this
          omega
        rw [Nat.mul_add, Nat.mul_add]
        omega
      · rw [finrank_comap_mkQ, finrank_comap_mkQ, ← hq, ← hq']
        simp only [Nat.mul_add]
        omega

end WhatIsnt
