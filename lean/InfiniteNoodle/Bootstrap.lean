import Mathlib.Data.ENat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Section 1: The Two-Step Parity Bootstrap and Finite-Annulus Corollary

This module formalizes the deduction of the main theorem (`Theorem 1.1`,
`E₀ = 0` almost surely, i.e., `npaths(G₀) = 0` a.s.) and the finite-annulus
corollary (`Corollary 1.4`) from the parity comparison of ends (`Proposition 1.3`)
and the Curien--Kozma--Sidoravicius--Tournier at-most-one theorem.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace InfiniteNoodle

/-- Abstract interface for the parity comparison of ends (`Proposition 1.3`).
For `j ∈ {1, 2}` and `ε ≡ j + 1 (mod 2)`, if `E_ε ≥ m` has positive probability
and `E_{1-ε} ≤ h` almost surely, then `C(m, j) ≤ j * C(h, j)`. -/
def ParityComparison {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    (μ₀ : Measure Ω₀) (μ₁ : Measure Ω₁) (E₀ : Ω₀ → ℕ∞) (E₁ : Ω₁ → ℕ∞) : Prop :=
  (∀ m h : ℕ,
      0 < μ₁ {ω | (m : ℕ∞) ≤ E₁ ω} →
      (∀ᵐ ω ∂μ₀, E₀ ω ≤ (h : ℕ∞)) →
      Nat.choose m 2 ≤ 2 * Nat.choose h 2) ∧
  (∀ m h : ℕ,
      0 < μ₀ {ω | (m : ℕ∞) ≤ E₀ ω} →
      (∀ᵐ ω ∂μ₁, E₁ ω ≤ (h : ℕ∞)) →
      Nat.choose m 1 ≤ 1 * Nat.choose h 1)

/-- Step 1 of the bootstrap (`j = 2, ε = 1`): if `E₀ ∈ {0, 2}` a.s. and `E₁` is
almost surely an odd natural number or `∞`, then `ParityComparison` forces
`E₁ = 1` almost surely (since `C(3, 2) = 3 > 2 = 2 * C(2, 2)`). -/
theorem ends_odd_eq_one_ae
    {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {μ₀ : Measure Ω₀} {μ₁ : Measure Ω₁}
    {E₀ : Ω₀ → ℕ∞} {E₁ : Ω₁ → ℕ∞}
    (hE0 : ∀ᵐ ω ∂μ₀, E₀ ω = 0 ∨ E₀ ω = 2)
    (hE1 : ∀ᵐ ω ∂μ₁, E₁ ω = ⊤ ∨ ∃ k : ℕ, E₁ ω = ((2 * k + 1 : ℕ) : ℕ∞))
    (hcomp : ParityComparison μ₀ μ₁ E₀ E₁) :
    ∀ᵐ ω ∂μ₁, E₁ ω = 1 := by
  have hE0_le : ∀ᵐ ω ∂μ₀, E₀ ω ≤ (2 : ℕ∞) := by
    filter_upwards [hE0] with ω hω
    rcases hω with h0 | h2
    · simp [h0]
    · simp [h2]
  have hzero : μ₁ {ω | ((3 : ℕ) : ℕ∞) ≤ E₁ ω} = 0 := by
    by_contra hne
    have hpos : 0 < μ₁ {ω | ((3 : ℕ) : ℕ∞) ≤ E₁ ω} := pos_iff_ne_zero.mpr hne
    have hineq : Nat.choose 3 2 ≤ 2 * Nat.choose 2 2 := hcomp.1 3 2 hpos hE0_le
    norm_num [Nat.choose] at hineq
  have hlt3 : ∀ᵐ ω ∂μ₁, ¬ (((3 : ℕ) : ℕ∞) ≤ E₁ ω) := by
    rw [ae_iff]
    simpa only [not_not] using hzero
  filter_upwards [hE1, hlt3] with ω hω hlt
  rcases hω with htop | ⟨k, hk⟩
  · exfalso
    exact hlt (by simp [htop])
  · rw [hk] at hlt ⊢
    have hk_lt : ¬ (3 ≤ 2 * k + 1) := by
      intro hle
      exact hlt (Nat.cast_le.mpr hle)
    have hk0 : k = 0 := by omega
    simp [hk0]

/-- Step 2 of the bootstrap (`j = 1, ε = 0`, `Theorem 1.1`): under the same
hypotheses, `E₀ = 0` almost surely (since `C(2, 1) = 2 > 1 = 1 * C(1, 1)`). -/
theorem ends_even_eq_zero_ae
    {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {μ₀ : Measure Ω₀} {μ₁ : Measure Ω₁}
    {E₀ : Ω₀ → ℕ∞} {E₁ : Ω₁ → ℕ∞}
    (hE0 : ∀ᵐ ω ∂μ₀, E₀ ω = 0 ∨ E₀ ω = 2)
    (hE1 : ∀ᵐ ω ∂μ₁, E₁ ω = ⊤ ∨ ∃ k : ℕ, E₁ ω = ((2 * k + 1 : ℕ) : ℕ∞))
    (hcomp : ParityComparison μ₀ μ₁ E₀ E₁) :
    ∀ᵐ ω ∂μ₀, E₀ ω = 0 := by
  have hE1_one : ∀ᵐ ω ∂μ₁, E₁ ω = 1 := ends_odd_eq_one_ae hE0 hE1 hcomp
  have hE1_le : ∀ᵐ ω ∂μ₁, E₁ ω ≤ ((1 : ℕ) : ℕ∞) := by
    filter_upwards [hE1_one] with ω hω
    simp [hω]
  have hzero : μ₀ {ω | ((2 : ℕ) : ℕ∞) ≤ E₀ ω} = 0 := by
    by_contra hne
    have hpos : 0 < μ₀ {ω | ((2 : ℕ) : ℕ∞) ≤ E₀ ω} := pos_iff_ne_zero.mpr hne
    have hineq : Nat.choose 2 1 ≤ 1 * Nat.choose 1 1 := hcomp.2 2 1 hpos hE1_le
    norm_num [Nat.choose] at hineq
  have hlt2 : ∀ᵐ ω ∂μ₀, ¬ (((2 : ℕ) : ℕ∞) ≤ E₀ ω) := by
    rw [ae_iff]
    simpa only [not_not] using hzero
  filter_upwards [hE0, hlt2] with ω hω hlt
  rcases hω with h0 | h2
  · exact h0
  · exfalso
    exact hlt (by simp [h2])

/-- `Corollary 1.4`: for a fixed port count `r ≥ 1`, if `M ≡ r (mod 2)`
deterministically and `P_N(M > r % 2) → 0`, then `P_N(M = r % 2) → 1`. -/
theorem annulus_through_paths_tendsto_mod_two
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (M : ∀ n, Ω n → ℕ) (r : ℕ)
    (hpar : ∀ n ω, M n ω % 2 = r % 2)
    (hmeas : ∀ n, MeasurableSet {ω | r % 2 < M n ω})
    (hgt : Tendsto (fun n => P n {ω | r % 2 < M n ω}) atTop (𝓝 0)) :
    Tendsto (fun n => P n {ω | M n ω = r % 2}) atTop (𝓝 1) := by
  have heq : ∀ n, {ω | M n ω = r % 2} = {ω | r % 2 < M n ω}ᶜ := by
    intro n
    ext ω
    change M n ω = r % 2 ↔ ¬ (r % 2 < M n ω)
    have hp := hpar n ω
    have hmod : r % 2 < 2 := Nat.mod_lt r (by decide)
    omega
  have hprob : ∀ n, P n {ω | M n ω = r % 2} = 1 - P n {ω | r % 2 < M n ω} := by
    intro n
    rw [heq n, prob_compl_eq_one_sub (hmeas n)]
  simp_rw [hprob]
  simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hgt (Or.inl ENNReal.one_ne_top)

end InfiniteNoodle
