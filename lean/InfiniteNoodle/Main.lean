import InfiniteNoodle.Bootstrap
import InfiniteNoodle.CKST
import InfiniteNoodle.Limits
import InfiniteNoodle.ParityComparison
import InfiniteNoodle.UpperBound
import InfiniteNoodle.LowerBound

/-!
# Main Theorems: Absence of Infinite Paths in the Infinite Noodle (`Theorem 1.1`) & Annulus Limit (`Corollary 1.4`)

This module assembles the parity proof, including the uniqueness theorem
proved in `InfiniteNoodle.CKST`. It uses only the standard Lean axioms.
1. `proposition_1_3` (`ParityComparison noodleMeasure noodleMeasure (EInf 0) (EInf 1)`):
   combines `Proposition 3.1` (`ParityComparison.lean`), `Proposition 4.1` (`UpperBound.lean`),
   `Proposition 5.1` (`LowerBound.lean`), `tendsto_ZN` (`Asymptotics.lean`), and the iterated
   limits engine (`Limits.lean`).
2. `ends_one_ae`: almost surely `EInf 1 ω = 1` (the odd defect model `G₁` has a unique end).
3. `theorem_1_1` and `npaths_zero_ae`: almost surely `EInf 0 ω = 0` and `npaths ω = 0`.
4. `corollary_1_4`: for every fixed lower port count `r ≥ 1`, under the uniform annulus law
   `ℙ_{2m + r, r}`, the probability that `M = r % 2` tends to `1` as `m → ∞`.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace InfiniteNoodle

/-- Unified Section 6 assembly (`Proposition 1.3` for either `(j, ε) = (2, 1)` or `(1, 0)`). -/
theorem parity_comparison_step {j ε m h : ℕ}
    (hj : j = 1 ∨ j = 2) (hε : ε < 2) (hε_par : ε = (j + 1) % 2)
    (hpos : 0 < noodleMeasure {ω | (m : ℕ∞) ≤ EInf ε ω})
    (hE_opp : ∀ᵐ ω ∂noodleMeasure, EInf (1 - ε) ω ≤ (h : ℕ∞)) :
    Nat.choose m j ≤ j * Nat.choose h j := by
  by_cases hm0 : m = 0
  · subst hm0
    rcases hj with rfl | rfl <;> simp
  have hm1 : 1 ≤ m := by omega
  set c₀ : ℝ := 1 / Real.sqrt (2 * Real.pi)
  have hc₀ : 0 < c₀ := by
    dsimp only [c₀]
    exact one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  let D : ℕ → ℕ → ℝ := fun r X => if 1 ≤ r ∧ 1 ≤ X then annulusD j r X else 0
  let Z : ℕ → ℕ → ℝ := fun r X => if 1 ≤ r ∧ 1 ≤ X then ZN X r else 0
  let nuBad : ℕ → ℕ → ℝ := fun r X => if 1 ≤ r ∧ 1 ≤ X then annulusNuLt X r m else 0
  have hnonneg : ∀ r X, 0 ≤ D r X := by
    intro r X; dsimp only [D]; split_ifs with hc
    · exact (annulusD_nonneg_and_le_pow j hc.1 hc.2).1
    · exact le_rfl
  have hdom : ∃ C : ℝ, 0 ≤ C ∧ ∀ r X, D r X ≤ C * (r : ℝ) ^ j := by
    refine ⟨1, zero_le_one, fun r X => ?_⟩
    rw [one_mul]; dsimp only [D]; split_ifs with hc
    · exact (annulusD_nonneg_and_le_pow j hc.1 hc.2).2
    · positivity
  have hparity : ∀ (X : ℕ) (y : ℝ), 1 ≤ X → 0 < y → y < 1 →
      (∑' r : ℕ, if 1 ≤ r ∧ r % 2 = ε then y ^ r * D r X else 0) ≤
      (j : ℝ) * (∑' r : ℕ, if 1 ≤ r ∧ r % 2 = 1 - ε then y ^ r * D r X else 0) := by
    intro X y hX hy0 hy1
    have hS := proposition_3_1 hj hε hε_par hX hy0 hy1.le
    have hmul := mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr (Real.sqrt_nonneg (X : ℝ)))
    rw [show (Real.sqrt (X : ℝ))⁻¹ * ((j : ℝ) * annulusS j (1 - ε) X y) =
        (j : ℝ) * ((Real.sqrt (X : ℝ))⁻¹ * annulusS j (1 - ε) X y) by ring] at hmul
    rw [annulusS_eq_tsum_D j ε hX, annulusS_eq_tsum_D j (1 - ε) hX] at hmul
    have hmod1 : ε % 2 = ε := Nat.mod_eq_of_lt hε
    have hmod2 : (1 - ε) % 2 = 1 - ε := Nat.mod_eq_of_lt (by omega)
    rw [hmod1, hmod2] at hmul
    have hcongr : ∀ σ : ℕ,
        (fun r : ℕ => if 1 ≤ r ∧ r % 2 = σ then y ^ r * D r X else 0) =
        (fun r : ℕ => if 1 ≤ r ∧ r % 2 = σ then y ^ r * annulusD j r X else 0) := by
      intro σ; funext r
      by_cases hc : 1 ≤ r ∧ r % 2 = σ
      · simp only [hc, and_self, ite_true, D, hX]
      · simp only [hc, ite_false]
    rw [hcongr ε, hcongr (1 - ε)]
    exact hmul
  have hupper : ∀ r : ℕ, 1 ≤ r → r % 2 = 1 - ε →
      ∀ δ > 0, ∀ᶠ X in atTop, D r X ≤ c₀ * (Nat.choose h j : ℝ) + δ := by
    intro r hr1 hr_par δ hδ
    have hE_bound : ∀ N : ℕ, annulusE N r j ≤ (r : ℝ) ^ j := by
      intro N
      unfold annulusE
      split_ifs with hN0 hcard0
      · positivity
      · positivity
      · have : NeZero N := ⟨hN0⟩
        have hle : ∀ p ∈ negPairsWithR N r,
            (Nat.choose (throughPaths p.1 p.2) j : ℝ) ≤ (r : ℝ) ^ j := by
          intro p hp
          have hp' := (Finset.mem_filter.mp hp).2
          have hL : circSum p.1 < 0 := by omega
          have hM_le_r : throughPaths p.1 p.2 ≤ r := by
            have h1 := (throughPaths_bounds_and_parity hL hp'.2).1
            simpa [hp'.1] using h1
          have hch : Nat.choose (throughPaths p.1 p.2) j ≤ r ^ j := by
            calc Nat.choose (throughPaths p.1 p.2) j
                ≤ (throughPaths p.1 p.2) ^ j := by
                  rw [Nat.choose_eq_descFactorial_div_factorial]
                  exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow _ _)
              _ ≤ r ^ j := Nat.pow_le_pow_left hM_le_r j
          exact_mod_cast hch
        calc ((negPairsWithR N r).card : ℝ)⁻¹ *
              ∑ p ∈ negPairsWithR N r, (Nat.choose (throughPaths p.1 p.2) j : ℝ)
            ≤ ((negPairsWithR N r).card : ℝ)⁻¹ * ∑ _p ∈ negPairsWithR N r, (r : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hle) (by positivity)
          _ = ((negPairsWithR N r).card : ℝ)⁻¹ * (((negPairsWithR N r).card : ℝ) * (r : ℝ) ^ j) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (r : ℝ) ^ j := by
              have hne : ((negPairsWithR N r).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard0
              field_simp
    have h41 := proposition_4_1 (ε := 1 - ε) (h := h) (r := r) (j := j) (by omega) hr1 hr_par hE_opp
    have hDu := D_upper_from_E_upper (r := r) (c₀ := c₀) (B := (Nat.choose h j : ℝ)) (B₀ := (r : ℝ) ^ j)
      hc₀ (Nat.cast_nonneg _) (by positivity)
      (fun N => uN N * pN N r) (fun N => annulusE N r j)
      (fun N => mul_nonneg (uN_nonneg N) (pN_nonneg N r))
      hE_bound (tendsto_ZN hr1) h41 δ hδ
    filter_upwards [hDu, eventually_ge_atTop 1] with X hX_le hX1
    simpa only [D, hr1, hX1, and_self, ite_true, annulusD] using hX_le
  have hlower : ∀ γ > 0, ∃ R : ℕ, ∀ r ≥ R, r % 2 = ε →
      ∀ᶠ X in atTop, c₀ * (Nat.choose m j : ℝ) - γ ≤ D r X := by
    refine D_lower_from_nu_lower (ε := ε) (m := m) (j := j) (c₀ := c₀) D Z nuBad ?_ ?_ ?_
    · intro r X
      dsimp only [D, Z, nuBad]
      split_ifs with hc
      · exact annulusD_ge_choose_mul_sub_nu j m hc.1 hc.2
      · simp
    · intro r hr1 _
      refine (tendsto_ZN hr1).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with X hX1
      simp [Z, hr1, hX1]
    · intro ζ hζ
      obtain ⟨R, hR⟩ := proposition_5_1 hε hm1 hpos ζ hζ
      refine ⟨max 1 R, fun r hr hmod X hX => ?_⟩
      have hr1 : 1 ≤ r := le_trans (le_max_left 1 R) hr
      have hrR : R ≤ r := le_trans (le_max_right 1 R) hr
      simpa only [nuBad, hr1, hX, and_self, ite_true] using hR r hrR hmod X hX
  exact parity_comparison_from_D hε hc₀ D hnonneg hdom hparity hupper hlower

/-- **`Proposition 1.3` (Parity comparison of ends between `G₀` and `G₁`).** -/
theorem proposition_1_3 :
    ParityComparison noodleMeasure noodleMeasure (EInf 0) (EInf 1) := by
  constructor
  · intro m h hpos hE0
    exact parity_comparison_step (j := 2) (ε := 1) (Or.inr rfl) (by omega) (by decide) hpos hE0
  · intro m h hpos hE1
    exact parity_comparison_step (j := 1) (ε := 0) (Or.inl rfl) (by omega) (by decide) hpos hE1

/-- **Intermediate bootstrap theorem:** Almost surely `G₁` has a unique end (`E₁ = 1` a.s.). -/
theorem ends_one_ae : ∀ᵐ ω ∂noodleMeasure, EInf 1 ω = 1 :=
  ends_odd_eq_one_ae ckst_at_most_one E1_odd_ae proposition_1_3

/-- **`Theorem 1.1` (Absence of infinite paths in the infinite noodle):**
Almost surely `E₀ = 0`, i.e., every connected component of the infinite noodle `G₀` is a finite cycle. -/
theorem theorem_1_1 : ∀ᵐ ω ∂noodleMeasure, EInf 0 ω = 0 :=
  ends_even_eq_zero_ae ckst_at_most_one E1_odd_ae proposition_1_3

/-- The absence theorem in the notation of CKST, resolving their dichotomy. -/
theorem npaths_zero_ae : ∀ᵐ ω ∂noodleMeasure, npaths ω = 0 := by
  filter_upwards [CKST.good_ae, theorem_1_1] with ω hw h
  rw [EInf_zero_eq_twice_npaths hw] at h
  exact (mul_eq_zero.mp h).resolve_right (by norm_num)

/-- Exact finite-annulus probability `ℙ_{N, r}(M = k)` under the uniform law on `negPairsWithR N r`. -/
noncomputable def annulusProbEq (N r k : ℕ) : ℝ := by
  classical
  exact if hN : N = 0 then 0
  else
    haveI : NeZero N := ⟨hN⟩
    if (negPairsWithR N r).card = 0 then 0
    else
      ((negPairsWithR N r).card : ℝ)⁻¹ *
        (((negPairsWithR N r).filter (fun p => throughPaths p.1 p.2 = k)).card : ℝ)

/-- **`Corollary 1.4` (Finite-annulus limit at fixed lower port count `r`):**
For every fixed `r ≥ 1`, as `m → ∞` along `N = 2m + r ≡ r (mod 2)`, the probability under `ℙ_{N, r}`
that the number of through paths equals `r % 2` converges to `1`! -/
theorem corollary_1_4 {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun m : ℕ => annulusProbEq (2 * m + r) r (r % 2)) atTop (𝓝 1) := by
  classical
  have hE : ∀ᵐ ω ∂noodleMeasure, EInf (r % 2) ω ≤ ((r % 2 : ℕ) : ℕ∞) := by
    rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
    · rw [h0]; filter_upwards [theorem_1_1] with ω hω; simp [hω]
    · rw [h1]; filter_upwards [ends_one_ae] with ω hω; simp [hω]
  have hgt := annulus_prob_gt_tendsto_zero (ε := r % 2) (h := r % 2) (r := r)
    (Nat.mod_lt r (by decide)) hr rfl hE
  have hsub_tend : Tendsto (fun m : ℕ => 1 - annulusProbGt (2 * m + r) r (r % 2)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hgt
  refine hsub_tend.congr (fun m => ?_)
  set N := 2 * m + r
  have hN0 : N ≠ 0 := by omega
  have : NeZero N := ⟨hN0⟩
  have hcard_pos : (negPairsWithR N r).card ≠ 0 := by
    have hmass := card_negPairsWithR_eq N r hr
    have hu : (1 / 4 : ℝ) ≤ uN N := uN_ge_quarter (by omega)
    have hp : 0 < pN N r := by
      unfold pN; simp only [show r ≤ N ∧ (N + r) % 2 = 0 by omega, and_self, ite_true]
      have hch : 0 < Nat.choose N ((N - r) / 2) := Nat.choose_pos (by omega)
      positivity
    intro h0; rw [h0, Nat.cast_zero, mul_zero] at hmass; nlinarith
  unfold annulusProbEq annulusProbGt
  simp only [hN0, dite_false, hcard_pos, ite_false]
  have heq_filt : (negPairsWithR N r).filter (fun p => throughPaths p.1 p.2 = r % 2) =
      (negPairsWithR N r).filter (fun p => ¬ r % 2 < throughPaths p.1 p.2) := by
    ext p; simp only [Finset.mem_filter, not_lt]
    refine and_congr_right (fun hp => ?_)
    have hp' := (Finset.mem_filter.mp hp).2
    have hL : circSum p.1 < 0 := by omega
    have hpar := (throughPaths_bounds_and_parity hL hp'.2).2.2.1
    rw [hp'.1] at hpar
    have hto : (-( -(r : ℤ) )).toNat = r := by omega
    rw [hto] at hpar
    have hlt2 : r % 2 < 2 := Nat.mod_lt r (by decide)
    omega
  have htot := Finset.card_filter_add_card_filter_not (s := negPairsWithR N r)
    (p := fun p => r % 2 < throughPaths p.1 p.2)
  rw [← heq_filt] at htot
  have htotR : (((negPairsWithR N r).filter (fun p => r % 2 < throughPaths p.1 p.2)).card : ℝ) +
      (((negPairsWithR N r).filter (fun p => throughPaths p.1 p.2 = r % 2)).card : ℝ) =
      ((negPairsWithR N r).card : ℝ) := by exact_mod_cast htot
  have hne : ((negPairsWithR N r).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos
  field_simp; linarith

end InfiniteNoodle
