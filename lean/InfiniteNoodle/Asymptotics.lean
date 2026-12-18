import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic
import InfiniteNoodle.TailBounds

/-!
# Stirling Asymptotics, Catalan Identities, and Bridge Reflection Bijection

This module proves with zero `sorry`:
1. Exact Stirling identity `4⁻¹ ^ n * C(2n, n) * √n = stirlingSeq (2n) / (stirlingSeq n)^2`
   and its limit `1 / √π`.
2. Fixed-excess local limit `pN (2m + r) r * √(2m + r) → √(2 / π)`, `uN N → 1 / 2`,
   and the total mass limit `ZN X r → 1 / √(2 * π)` (`Eq. (2.5)` / `(14)`).
3. Giant-gap Stirling asymptotics (`Lemma 4.2`, `Eq. (9)`):
   `C_{m - a} / ((r / (2m + r)) * C(2m + r, m)) → (1 / r) * 2^(1 - r) * 4^(-a)`,
   local Dyck ratio `C_{b - c} / C_b → 4^(-c)`, and exact telescoping sum
   `∑' b, C_b * 4^(-b) = 2`.
4. Combinatorial sign-word counts (`card_words_with_sum`, `card_words_neg_sum`) and the
   exact first-hitting reflection bijection (`card_bridge_hit_below`, `Lemma 5.4`):
   `# {w ∈ allWords N | wordSum w = -r ∧ minPrefixSum w ≤ -(r + a)} = C(N, (N-r)/2 - a)`.
-/

namespace InfiniteNoodle

open Filter Topology

-- ============================================================================
-- 1. Central binomial and pN(r) Stirling asymptotics
-- ============================================================================

/-- Exact algebraic identity linking central binomial coefficients to `Stirling.stirlingSeq`:
for `n ≥ 1`, `4⁻¹ ^ n * C(2n, n) * √n = stirlingSeq (2n) / (stirlingSeq n)^2`. -/
lemma centralBinom_mul_sqrt_eq_stirling {n : ℕ} (hn : 1 ≤ n) :
    (4 : ℝ)⁻¹ ^ n * (Nat.choose (2 * n) n : ℝ) * Real.sqrt (n : ℝ) =
      Stirling.stirlingSeq (2 * n) / (Stirling.stirlingSeq n) ^ 2 := by
  have hn0 : n ≠ 0 := by omega
  have h2n0 : 2 * n ≠ 0 := by omega
  have hchoose_nat : Nat.choose (2 * n) n * (Nat.factorial n * Nat.factorial n) =
      Nat.factorial (2 * n) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at h
    linarith
  have hchooseR : (Nat.choose (2 * n) n : ℝ) =
      (Nat.factorial (2 * n) : ℝ) / ((Nat.factorial n : ℝ) ^ 2) := by
    have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [eq_div_iff (pow_ne_zero 2 (ne_of_gt hfac_pos))]
    have hR : (Nat.choose (2 * n) n : ℝ) * ((Nat.factorial n : ℝ) * (Nat.factorial n : ℝ)) =
        (Nat.factorial (2 * n) : ℝ) := by exact_mod_cast hchoose_nat
    linarith
  have hst_n : (Nat.factorial n : ℝ) =
      Stirling.stirlingSeq n * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
    unfold Stirling.stirlingSeq
    have hden : Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    field_simp
  have hst_2n : (Nat.factorial (2 * n) : ℝ) =
      Stirling.stirlingSeq (2 * n) *
        (Real.sqrt (2 * ((2 * n : ℕ) : ℝ)) * (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n)) := by
    unfold Stirling.stirlingSeq
    have hden : Real.sqrt (2 * ((2 * n : ℕ) : ℝ)) *
        (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) ≠ 0 := by
      have h2n_pos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    field_simp
  have hst_n_ne : Stirling.stirlingSeq n ≠ 0 := by
    have hpos := Stirling.stirlingSeq'_pos (n - 1)
    have heq : n - 1 + 1 = n := by omega
    rw [heq] at hpos
    exact ne_of_gt hpos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_ne : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
  have hsqrt_2n : Real.sqrt (2 * ((2 * n : ℕ) : ℝ)) = 2 * Real.sqrt (n : ℝ) := by
    push_cast
    rw [show (2 : ℝ) * (2 * (n : ℝ)) = 2 ^ 2 * (n : ℝ) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hpow_2n : (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) =
      (4 : ℝ) ^ n * (((n : ℝ) / Real.exp 1) ^ n) ^ 2 := by
    push_cast
    rw [show (2 * (n : ℝ)) / Real.exp 1 = 2 * ((n : ℝ) / Real.exp 1) by ring,
      mul_pow, pow_mul (2 : ℝ), pow_mul ((n : ℝ) / Real.exp 1)]
    norm_num
    rw [pow_two]
    ring
  have hsqrt_sq : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * (n : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hsqrt_n_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt hn_pos.le
  rw [hchooseR, hst_2n, hst_n, hsqrt_2n, hpow_2n]
  have h4cancel : (4 : ℝ)⁻¹ ^ n * (4 : ℝ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  rw [mul_pow, mul_pow, hsqrt_sq]
  have h2n_ne : (2 : ℝ) * (n : ℝ) ≠ 0 := by positivity
  have hpow2_ne : (((n : ℝ) / Real.exp 1) ^ n) ^ 2 ≠ 0 := pow_ne_zero 2 hpow_ne
  calc (4 : ℝ)⁻¹ ^ n *
        (Stirling.stirlingSeq (2 * n) * (2 * Real.sqrt (n : ℝ) * ((4 : ℝ) ^ n * (((n : ℝ) / Real.exp 1) ^ n) ^ 2)) /
          (Stirling.stirlingSeq n ^ 2 * (2 * (n : ℝ) * (((n : ℝ) / Real.exp 1) ^ n) ^ 2))) *
        Real.sqrt (n : ℝ)
      = ((4 : ℝ)⁻¹ ^ n * (4 : ℝ) ^ n) *
        (Stirling.stirlingSeq (2 * n) * (2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) * (((n : ℝ) / Real.exp 1) ^ n) ^ 2) /
        (Stirling.stirlingSeq n ^ 2 * (2 * (n : ℝ)) * (((n : ℝ) / Real.exp 1) ^ n) ^ 2) := by ring
    _ = 1 * (Stirling.stirlingSeq (2 * n) * (2 * (n : ℝ)) * (((n : ℝ) / Real.exp 1) ^ n) ^ 2) /
        (Stirling.stirlingSeq n ^ 2 * (2 * (n : ℝ)) * (((n : ℝ) / Real.exp 1) ^ n) ^ 2) := by
          rw [h4cancel, hsqrt_n_sq]
    _ = Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n ^ 2 := by
          field_simp

/-- Stirling limit for central binomials: `4⁻¹ ^ n * C(2n, n) * √n → 1 / √π`. -/
theorem tendsto_centralBinom_mul_sqrt :
    Tendsto (fun n : ℕ => (4 : ℝ)⁻¹ ^ n * (Nat.choose (2 * n) n : ℝ) * Real.sqrt (n : ℝ))
      atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
  have hst := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hst2 : Tendsto (fun n : ℕ => Stirling.stirlingSeq (2 * n)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    hst.comp (Filter.tendsto_atTop_mono (fun n => by omega : ∀ n, n ≤ 2 * n) tendsto_id)
  have hden : Tendsto (fun n : ℕ => (Stirling.stirlingSeq n) ^ 2) atTop (𝓝 (Real.sqrt Real.pi ^ 2)) :=
    hst.pow 2
  have hpi_ne : Real.sqrt Real.pi ^ 2 ≠ 0 := by
    rw [Real.sq_sqrt Real.pi_pos.le]; exact ne_of_gt Real.pi_pos
  have hdiv : Tendsto (fun n : ℕ => Stirling.stirlingSeq (2 * n) / (Stirling.stirlingSeq n) ^ 2)
      atTop (𝓝 (Real.sqrt Real.pi / Real.sqrt Real.pi ^ 2)) :=
    hst2.div hden hpi_ne
  have hlim_eq : Real.sqrt Real.pi / Real.sqrt Real.pi ^ 2 = 1 / Real.sqrt Real.pi := by
    have hne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    field_simp
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (centralBinom_mul_sqrt_eq_stirling hn).symm

/-- Fixed-shift binomial ratio limit: for fixed `r : ℕ`,
`2⁻¹ ^ r * C(2m + r, m) / C(2m, m) → 1` as `m → ∞`. -/
lemma tendsto_choose_shift_ratio (r : ℕ) :
    Tendsto (fun m : ℕ => (2 : ℝ)⁻¹ ^ r * (Nat.choose (2 * m + r) m : ℝ) / (Nat.choose (2 * m) m : ℝ))
      atTop (𝓝 1) := by
  induction r with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m _
    have hpos : (Nat.choose (2 * m) m : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
    simp [div_self hpos]
  | succ r ihr =>
    have hstep : Tendsto (fun m : ℕ => ((2 * m + r + 1 : ℕ) : ℝ) / (2 * ((m + r + 1 : ℕ) : ℝ)))
        atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ => (2 + ((r + 1 : ℕ) : ℝ) / (m : ℝ)) /
          (2 + 2 * (((r + 1 : ℕ) : ℝ) / (m : ℝ)))) atTop (𝓝 ((2 + 0) / (2 + 2 * 0))) := by
        have hinv : Tendsto (fun m : ℕ => ((r + 1 : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
          tendsto_const_div_atTop_nhds_zero_nat _
        exact (tendsto_const_nhds.add hinv).div
          (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)) (by norm_num)
      have hlim : (2 + (0 : ℝ)) / (2 + 2 * 0) = 1 := by norm_num
      rw [hlim] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp
      ring
    have hmul := ihr.mul hstep
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hrec_nat : (m + r + 1) * Nat.choose (2 * m + r + 1) m =
        (2 * m + r + 1) * Nat.choose (2 * m + r) m := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + r + 1 by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + r by omega)
      have hs1 : 2 * m + r + 1 - m = m + r + 1 := by omega
      have hs2 : 2 * m + r - m = m + r := by omega
      rw [hs1, Nat.factorial_succ] at h1
      rw [hs2] at h2
      have hfac : Nat.factorial (2 * m + r + 1) = (2 * m + r + 1) * Nat.factorial (2 * m + r) :=
        Nat.factorial_succ (2 * m + r)
      have hpos : 0 < Nat.factorial m * Nat.factorial (m + r) :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      have hmul_eq : ((m + r + 1) * Nat.choose (2 * m + r + 1) m) *
          (Nat.factorial m * Nat.factorial (m + r)) =
          ((2 * m + r + 1) * Nat.choose (2 * m + r) m) *
          (Nat.factorial m * Nat.factorial (m + r)) := by
        calc ((m + r + 1) * Nat.choose (2 * m + r + 1) m) *
              (Nat.factorial m * Nat.factorial (m + r))
            = Nat.choose (2 * m + r + 1) m * Nat.factorial m *
              ((m + r + 1) * Nat.factorial (m + r)) := by ring
          _ = Nat.factorial (2 * m + r + 1) := h1
          _ = (2 * m + r + 1) * Nat.factorial (2 * m + r) := hfac
          _ = (2 * m + r + 1) * (Nat.choose (2 * m + r) m * Nat.factorial m * Nat.factorial (m + r)) := by
              rw [h2]
          _ = ((2 * m + r + 1) * Nat.choose (2 * m + r) m) *
              (Nat.factorial m * Nat.factorial (m + r)) := by ring
      exact Nat.eq_of_mul_eq_mul_right hpos hmul_eq
    have hrec : ((m + r + 1 : ℕ) : ℝ) * (Nat.choose (2 * m + r + 1) m : ℝ) =
        ((2 * m + r + 1 : ℕ) : ℝ) * (Nat.choose (2 * m + r) m : ℝ) := by
      exact_mod_cast hrec_nat
    have hden1 : (Nat.choose (2 * m) m : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
    have hden2 : ((m + r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hchoose_eq : (Nat.choose (2 * m + (r + 1)) m : ℝ) =
        ((2 * m + r + 1 : ℕ) : ℝ) / ((m + r + 1 : ℕ) : ℝ) * (Nat.choose (2 * m + r) m : ℝ) := by
      rw [show 2 * m + (r + 1) = 2 * m + r + 1 by omega]
      field_simp
      linarith
    rw [hchoose_eq, pow_succ]
    field_simp

/-- Local limit for `pN (2m + r) r`: `pN (2m + r) r * √(2m + r) → √(2 / π)` as `m → ∞`. -/
theorem tendsto_pN_mul_sqrt (r : ℕ) :
    Tendsto (fun m : ℕ => pN (2 * m + r) r * Real.sqrt ((2 * m + r : ℕ) : ℝ))
      atTop (𝓝 (Real.sqrt (2 / Real.pi))) := by
  have hratio := tendsto_choose_shift_ratio r
  have hcent := tendsto_centralBinom_mul_sqrt
  have hsqrt_rat : Tendsto (fun m : ℕ => Real.sqrt (((2 * m + r : ℕ) : ℝ) / (m : ℝ)))
      atTop (𝓝 (Real.sqrt 2)) := by
    have hinner : Tendsto (fun m : ℕ => ((2 * m + r : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 2) := by
      have h1 : Tendsto (fun m : ℕ => 2 + (r : ℝ) / (m : ℝ)) atTop (𝓝 (2 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp
    exact (Real.continuous_sqrt.tendsto 2).comp hinner
  have hprod := (hratio.mul hcent).mul hsqrt_rat
  have hlim : 1 * (1 / Real.sqrt Real.pi) * Real.sqrt 2 = Real.sqrt (2 / Real.pi) := by
    rw [Real.sqrt_div (by norm_num)]
    ring
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hcm_ne : (Nat.choose (2 * m) m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtm_ne : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm_pos)
  have hp_eq : pN (2 * m + r) r = (2 : ℝ)⁻¹ ^ (2 * m + r) * (Nat.choose (2 * m + r) m : ℝ) := by
    unfold pN
    have h1 : r ≤ 2 * m + r := by omega
    have h2 : (2 * m + r + r) % 2 = 0 := by omega
    have h3 : (2 * m + r - r) / 2 = m := by omega
    simp only [h1, h2, and_self, ite_true, h3]
  have h2pow : (2 : ℝ)⁻¹ ^ (2 * m + r) = (2 : ℝ)⁻¹ ^ r * (4 : ℝ)⁻¹ ^ m := by
    rw [pow_add, pow_mul]
    have : ((2 : ℝ)⁻¹ ^ 2) = (4 : ℝ)⁻¹ := by norm_num
    rw [this]; ring
  have hsq : Real.sqrt (((2 * m + r : ℕ) : ℝ) / (m : ℝ)) =
      Real.sqrt ((2 * m + r : ℕ) : ℝ) / Real.sqrt (m : ℝ) :=
    Real.sqrt_div (by positivity) _
  rw [hp_eq, h2pow, hsq]
  field_simp

/-- `uN N → 1 / 2` as `N → ∞`. -/
theorem tendsto_uN : Tendsto uN atTop (𝓝 (1 / 2 : ℝ)) := by
  have hp0 : Tendsto (fun N : ℕ => pN N 0) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun N : ℕ => 1 / Real.sqrt (N : ℝ))
      (Eventually.of_forall (fun N => pN_nonneg N 0)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      exact pN_le_inv_sqrt hN 0
    · have hsq : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsq
  have hu : Tendsto (fun N : ℕ => (1 - pN N 0) / 2) atTop (𝓝 ((1 - 0) / 2)) :=
    (tendsto_const_nhds.sub hp0).div_const 2
  have hlim : ((1 - (0 : ℝ)) / 2) = 1 / 2 := by norm_num
  rw [hlim] at hu
  refine hu.congr (fun N => ?_)
  have h := two_mul_uN_add_pN_zero N
  linarith

-- ============================================================================
-- 2. Total mass convergence `ZN X r → 1 / √(2 * π)` (`Eq. (2.5)` / `(14)`)
-- ============================================================================

/-- Elementary telescoping sandwich: for `t > 0`,
`1 / √(t + 2) ≤ √(t + 2) - √t ≤ 1 / √t`. -/
private lemma inv_sqrt_step_bounds {t : ℝ} (ht : 0 < t) :
    1 / Real.sqrt (t + 2) ≤ Real.sqrt (t + 2) - Real.sqrt t ∧
    Real.sqrt (t + 2) - Real.sqrt t ≤ 1 / Real.sqrt t := by
  have ht2 : 0 < t + 2 := by linarith
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hst2 : 0 < Real.sqrt (t + 2) := Real.sqrt_pos.mpr ht2
  have hsum_pos : 0 < Real.sqrt (t + 2) + Real.sqrt t := by positivity
  have hdiff : Real.sqrt (t + 2) - Real.sqrt t = 2 / (Real.sqrt (t + 2) + Real.sqrt t) := by
    rw [eq_div_iff (ne_of_gt hsum_pos)]
    have h1 := Real.sq_sqrt ht.le
    have h2 := Real.sq_sqrt ht2.le
    nlinarith
  have hle : Real.sqrt t ≤ Real.sqrt (t + 2) := Real.sqrt_le_sqrt (by linarith)
  rw [hdiff]
  constructor
  · rw [div_le_div_iff₀ hst2 hsum_pos]; linarith
  · rw [div_le_div_iff₀ hsum_pos hst]; linarith

/-- Telescoping sandwich for `∑_{k=0}^{M-1} 1 / √(r + 2k)`:
for `r ≥ 1`, `√(r + 2M) - √r ≤ ∑_{k < M} 1/√(r + 2k) ≤ 1/√r + √(r + 2M) - √r`. -/
private lemma sum_inv_sqrt_parity_bounds {r : ℕ} (hr : 1 ≤ r) (M : ℕ) :
    Real.sqrt ((r + 2 * M : ℕ) : ℝ) - Real.sqrt (r : ℝ) ≤
      ∑ k ∈ Finset.range M, 1 / Real.sqrt ((r + 2 * k : ℕ) : ℝ) ∧
    ∑ k ∈ Finset.range M, 1 / Real.sqrt ((r + 2 * k : ℕ) : ℝ) ≤
      1 / Real.sqrt (r : ℝ) + Real.sqrt ((r + 2 * M : ℕ) : ℝ) - Real.sqrt (r : ℝ) := by
  induction M with
  | zero =>
    simp only [mul_zero, add_zero, sub_self, Finset.range_zero, Finset.sum_empty, add_sub_cancel_right]
    exact ⟨le_rfl, by positivity⟩
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have ht : (0 : ℝ) < ((r + 2 * M : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep := inv_sqrt_step_bounds ht
    have hcast : ((r + 2 * (M + 1) : ℕ) : ℝ) = ((r + 2 * M : ℕ) : ℝ) + 2 := by
      push_cast; ring
    rw [hcast]
    constructor
    · linarith [ih.1, hstep.2]
    · by_cases hM0 : M = 0
      · subst hM0
        simp only [mul_zero, add_zero, Finset.range_zero, Finset.sum_empty, zero_add]
        have hle : Real.sqrt (r : ℝ) ≤ Real.sqrt ((r : ℝ) + 2) :=
          Real.sqrt_le_sqrt (by linarith)
        linarith
      · have ht' : (0 : ℝ) < ((r + 2 * (M - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hstep' := inv_sqrt_step_bounds ht'
        have hcast' : ((r + 2 * M : ℕ) : ℝ) = ((r + 2 * (M - 1) : ℕ) : ℝ) + 2 := by
          have : r + 2 * M = r + 2 * (M - 1) + 2 := by omega
          exact_mod_cast this
        -- Actually even simpler: 1 / √(r + 2M) ≤ √(r + 2M) - √(r + 2M - 2) isn't needed;
        -- just use 1/√(r+2M) ≤ 1/√(r+2(M-1))? No, sharper:
        -- use step bound at t = r + 2M - 2: 1/√(r+2M) ≤ √(r+2M) - √(r+2M-2)!
        -- Wait: we only need the sum up to M to be ≤ 1/√r + √(r+2M) - √r, which at M+1
        -- needs 1/√(r+2M) ≤ √(r+2M+2) - √(r+2M) which is FALSE (wrong direction)!
        -- Instead prove upper bound `≤ 1/√r + √(r + 2*(M-1)) - √r`? No, prove by induction directly:
        -- `∑_{k=0}^{M} 1/√(r+2k) ≤ 1/√r + ∑_{k=0}^{M-1} (√(r+2k+2) - √(r+2k)) = 1/√r + √(r+2M) - √r`!
        -- Ah! At M+1 that gives `1/√r + √(r + 2*M) - √r ≤ 1/√r + √(r + 2*M + 2) - √r`!!
        have hupper_shift :
            ∑ k ∈ Finset.range (M + 1), 1 / Real.sqrt ((r + 2 * k : ℕ) : ℝ) ≤
            1 / Real.sqrt (r : ℝ) + Real.sqrt ((r + 2 * M : ℕ) : ℝ) - Real.sqrt (r : ℝ) := by
          clear ih hstep hstep' hcast hcast' ht ht' hM0
          induction M with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ]
            have htm : (0 : ℝ) < ((r + 2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hst := (inv_sqrt_step_bounds htm).1
            have hc : ((r + 2 * (m + 1) : ℕ) : ℝ) = ((r + 2 * m : ℕ) : ℝ) + 2 := by
              push_cast; ring
            rw [hc]
            linarith
        have hmono : Real.sqrt ((r + 2 * M : ℕ) : ℝ) ≤ Real.sqrt (((r + 2 * M : ℕ) : ℝ) + 2) :=
          Real.sqrt_le_sqrt (by linarith)
        rw [Finset.sum_range_succ] at hupper_shift
        linarith

/-- Parity-filtered reciprocal square root sum:
for every fixed `r ≥ 1`, `(√X)⁻¹ * ∑_{r ≤ N ≤ X, N ≡ r (2)} 1 / √N → 1`. -/
lemma tendsto_parity_inv_sqrt_sum {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun X : ℕ => (Real.sqrt (X : ℝ))⁻¹ *
      ∑ N ∈ Finset.Icc 1 X, if r ≤ N ∧ N % 2 = r % 2 then 1 / Real.sqrt (N : ℝ) else 0)
      atTop (𝓝 1) := by
  have hrewrite : ∀ X : ℕ, r ≤ X →
      (∑ N ∈ Finset.Icc 1 X, if r ≤ N ∧ N % 2 = r % 2 then 1 / Real.sqrt (N : ℝ) else 0) =
      ∑ k ∈ Finset.range ((X - r) / 2 + 1), 1 / Real.sqrt ((r + 2 * k : ℕ) : ℝ) := by
    intro X hX
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun N => (N - r) / 2) ?_ ?_ ?_ ?_
    · intro N hN
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hN ⊢
      omega
    · intro a ha b hb heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
      dsimp only at heq
      omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_range] at hk
      refine ⟨r + 2 * k, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      omega
    · intro N hN
      simp only [Finset.mem_filter, Finset.mem_Icc] at hN
      congr 2; exact_mod_cast (by omega : N = r + 2 * ((N - r) / 2))
  -- Lower and upper bounding functions tending to 1
  have hlow_lim : Tendsto (fun X : ℕ =>
      (Real.sqrt (X : ℝ))⁻¹ * (Real.sqrt ((r + 2 * ((X - r) / 2 + 1) : ℕ) : ℝ) - Real.sqrt (r : ℝ)))
      atTop (𝓝 1) := by
    have hrat : Tendsto (fun X : ℕ =>
        Real.sqrt (((r + 2 * ((X - r) / 2 + 1) : ℕ) : ℝ) / (X : ℝ))) atTop (𝓝 (Real.sqrt 1)) := by
      have hinner : Tendsto (fun X : ℕ => ((r + 2 * ((X - r) / 2 + 1) : ℕ) : ℝ) / (X : ℝ))
          atTop (𝓝 1) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (show Tendsto (fun X : ℕ => 1 + (2 : ℝ) / (X : ℝ)) atTop (𝓝 1) by
            simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))) ?_ ?_
        · filter_upwards [eventually_ge_atTop (max r 1)] with X hX
          have hX1 : 1 ≤ X := le_of_max_le_right hX
          have hXr : r ≤ X := le_of_max_le_left hX
          have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [le_div_iff₀ hXpos, one_mul]
          exact_mod_cast (by omega : X ≤ r + 2 * ((X - r) / 2 + 1))
        · filter_upwards [eventually_ge_atTop (max r 1)] with X hX
          have hX1 : 1 ≤ X := le_of_max_le_right hX
          have hXr : r ≤ X := le_of_max_le_left hX
          have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
          have hle : ((r + 2 * ((X - r) / 2 + 1) : ℕ) : ℝ) ≤ (X : ℝ) + 2 := by
            exact_mod_cast (by omega : r + 2 * ((X - r) / 2 + 1) ≤ X + 2)
          calc ((r + 2 * ((X - r) / 2 + 1) : ℕ) : ℝ) / (X : ℝ)
              ≤ ((X : ℝ) + 2) / (X : ℝ) := div_le_div_of_nonneg_right hle hXpos.le
            _ = 1 + 2 / (X : ℝ) := by field_simp
      exact (Real.continuous_sqrt.tendsto 1).comp hinner
    have hconst : Tendsto (fun X : ℕ => (Real.sqrt (X : ℝ))⁻¹ * Real.sqrt (r : ℝ)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun X : ℕ => (Real.sqrt (X : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa using hsq.mul tendsto_const_nhds
    have hsub := hrat.sub hconst
    simp only [Real.sqrt_one, sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX
    have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.sqrt_div (by positivity), div_eq_inv_mul, mul_sub]
  have hup_lim : Tendsto (fun X : ℕ =>
      (Real.sqrt (X : ℝ))⁻¹ * (1 / Real.sqrt (r : ℝ) +
        Real.sqrt ((r + 2 * ((X - r) / 2 + 1) : ℕ) : ℝ) - Real.sqrt (r : ℝ)))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun X : ℕ => (Real.sqrt (X : ℝ))⁻¹ * (1 / Real.sqrt (r : ℝ))) atTop (𝓝 0) := by
      have hsq : Tendsto (fun X : ℕ => (Real.sqrt (X : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa using hsq.mul tendsto_const_nhds
    have hadd := h1.add hlow_lim
    rw [zero_add] at hadd
    refine hadd.congr (fun X => by ring)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop r] with X hX
    rw [hrewrite X hX]
    exact mul_le_mul_of_nonneg_left (sum_inv_sqrt_parity_bounds hr _).1 (by positivity)
  · filter_upwards [eventually_ge_atTop r] with X hX
    rw [hrewrite X hX]
    exact mul_le_mul_of_nonneg_left (sum_inv_sqrt_parity_bounds hr _).2 (by positivity)

/-- **Total mass limit (`Eq. (2.5)` / `(14)`):**
For every fixed `r ≥ 1`, `ZN X r → 1 / √(2 * π)` as `X → ∞`. -/
theorem tendsto_ZN {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun X : ℕ => ZN X r) atTop (𝓝 (1 / Real.sqrt (2 * Real.pi))) := by
  set c0 : ℝ := 1 / Real.sqrt (2 * Real.pi)
  have hc0_eq : (1 / 2 : ℝ) * Real.sqrt (2 / Real.pi) = c0 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp only [c0]
    rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
    have hne1 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hne2 : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpi)
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  -- Step 1: uN (2m + r) * pN (2m + r) r * √(2m + r) → c0
  have hterm : Tendsto (fun m : ℕ => uN (2 * m + r) * pN (2 * m + r) r *
      Real.sqrt ((2 * m + r : ℕ) : ℝ)) atTop (𝓝 c0) := by
    have hu_sub : Tendsto (fun m : ℕ => uN (2 * m + r)) atTop (𝓝 (1 / 2 : ℝ)) :=
      tendsto_uN.comp (Filter.tendsto_atTop_mono (fun m => by omega : ∀ m, m ≤ 2 * m + r) tendsto_id)
    have hmul := hu_sub.mul (tendsto_pN_mul_sqrt r)
    rw [hc0_eq] at hmul
    exact hmul.congr (fun m => by ring)
  -- Step 2: ε-N argument splitting at cutoff N₀
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hterm (ε / 4) hε4
  let N₀ := 2 * M₀ + r
  have hS := Metric.tendsto_atTop.mp (tendsto_parity_inv_sqrt_sum hr)
  -- S(X) → 1, so eventually |S(X) - 1| < min 1 (ε / (4 * (c0 + 1)))
  have hc0_pos : 0 < c0 := by positivity
  obtain ⟨X₁, hX₁⟩ := hS (min 1 (ε / (4 * (c0 + 1)))) (lt_min one_pos (by positivity))
  -- Head error is bounded by C_head / √X → 0
  let C_head : ℝ := ∑ N ∈ Finset.Icc 1 N₀, (|uN N * pN N r| + c0 / Real.sqrt (N : ℝ))
  have hC_nn : 0 ≤ C_head := Finset.sum_nonneg (fun N _ => by positivity)
  have hhead_tend : Tendsto (fun X : ℕ => (Real.sqrt (X : ℝ))⁻¹ * C_head) atTop (𝓝 0) := by
    have hsq : Tendsto (fun X : ℕ => (Real.sqrt (X : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using hsq.mul tendsto_const_nhds
  obtain ⟨X₂, hX₂⟩ := Metric.tendsto_atTop.mp hhead_tend (ε / 4) hε4
  refine ⟨max (max X₁ X₂) (max N₀ 1), fun X hX => ?_⟩
  have hX_X1 : X₁ ≤ X := le_trans (le_max_left _ _) (le_of_max_le_left hX)
  have hX_X2 : X₂ ≤ X := le_trans (le_max_right _ _) (le_of_max_le_left hX)
  have hX_N0 : N₀ ≤ X := le_trans (le_max_left _ _) (le_of_max_le_right hX)
  have hX_1 : 1 ≤ X := le_trans (le_max_right _ _) (le_of_max_le_right hX)
  set SX : ℝ := (Real.sqrt (X : ℝ))⁻¹ *
    ∑ N ∈ Finset.Icc 1 X, if r ≤ N ∧ N % 2 = r % 2 then 1 / Real.sqrt (N : ℝ) else 0
  have hSX_nn : 0 ≤ SX := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun N _ => ?_))
    split_ifs <;> positivity
  have hSX_close : |SX - 1| < min 1 (ε / (4 * (c0 + 1))) := by
    have h := hX₁ X hX_X1
    rw [Real.dist_eq] at h
    exact h
  have hSX_le2 : SX ≤ 2 := by
    have := (abs_lt.mp (lt_of_lt_of_le hSX_close (min_le_left _ _))).2; linarith
  have hSX_c0 : c0 * |SX - 1| < ε / 4 := by
    have h1 := lt_of_lt_of_le hSX_close (min_le_right _ _)
    calc c0 * |SX - 1| ≤ c0 * (ε / (4 * (c0 + 1))) := mul_le_mul_of_nonneg_left h1.le hc0_pos.le
      _ < (c0 + 1) * (ε / (4 * (c0 + 1))) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε / 4 := by field_simp
  have hhead_small : (Real.sqrt (X : ℝ))⁻¹ * C_head < ε / 4 := by
    have h := hX₂ X hX_X2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  -- Express ZN X r - c0 * SX as a sum over Icc 1 X
  have hZN_eq : ZN X r = (Real.sqrt (X : ℝ))⁻¹ *
      ∑ N ∈ Finset.Icc 1 X, if r ≤ N ∧ N % 2 = r % 2 then uN N * pN N r else 0 := by
    unfold ZN
    congr 1
    apply Finset.sum_congr rfl
    intro N _
    by_cases hp : N % 2 = r % 2
    · by_cases hrN : r ≤ N
      · simp [hp, hrN]
      · have hzero : pN N r = 0 := by unfold pN; simp [hrN]
        simp [hp, hrN, hzero]
    · simp [hp]
  have hdiff_eq : ZN X r - c0 * SX = (Real.sqrt (X : ℝ))⁻¹ *
      ∑ N ∈ Finset.Icc 1 X,
        if r ≤ N ∧ N % 2 = r % 2 then (uN N * pN N r - c0 / Real.sqrt (N : ℝ)) else 0 := by
    rw [hZN_eq]
    have hmul : c0 * SX = (Real.sqrt (X : ℝ))⁻¹ *
        ∑ N ∈ Finset.Icc 1 X, if r ≤ N ∧ N % 2 = r % 2 then c0 / Real.sqrt (N : ℝ) else 0 := by
      dsimp only [SX]
      rw [← mul_assoc, mul_comm c0, mul_assoc, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro N _
      split_ifs <;> ring
    rw [hmul, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; apply Finset.sum_congr rfl; intro N _
    split_ifs <;> ring
  have hdiff_bound : |ZN X r - c0 * SX| ≤ (Real.sqrt (X : ℝ))⁻¹ * C_head + (ε / 4) * SX := by
    rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity)]
    have hsum_abs :
        |∑ N ∈ Finset.Icc 1 X,
          if r ≤ N ∧ N % 2 = r % 2 then (uN N * pN N r - c0 / Real.sqrt (N : ℝ)) else 0| ≤
        ∑ N ∈ Finset.Icc 1 X,
          if r ≤ N ∧ N % 2 = r % 2 then |uN N * pN N r - c0 / Real.sqrt (N : ℝ)| else 0 := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun N _ => ?_))
      split_ifs <;> simp
    have hsplit :
        (∑ N ∈ Finset.Icc 1 X,
          if r ≤ N ∧ N % 2 = r % 2 then |uN N * pN N r - c0 / Real.sqrt (N : ℝ)| else 0) ≤
        C_head + (ε / 4) *
          (∑ N ∈ Finset.Icc 1 X, if r ≤ N ∧ N % 2 = r % 2 then 1 / Real.sqrt (N : ℝ) else 0) := by
      -- Bound each term by head indicator + tail indicator
      have hterm_le : ∀ N ∈ Finset.Icc 1 X,
          (if r ≤ N ∧ N % 2 = r % 2 then |uN N * pN N r - c0 / Real.sqrt (N : ℝ)| else 0) ≤
          (if N ≤ N₀ then (|uN N * pN N r| + c0 / Real.sqrt (N : ℝ)) else 0) +
          (ε / 4) * (if r ≤ N ∧ N % 2 = r % 2 then 1 / Real.sqrt (N : ℝ) else 0) := by
        intro N hN
        by_cases hc : r ≤ N ∧ N % 2 = r % 2
        · simp only [hc, and_self, ite_true]
          by_cases hle : N ≤ N₀
          · simp only [hle, ite_true]
            have htri : |uN N * pN N r - c0 / Real.sqrt (N : ℝ)| ≤
                |uN N * pN N r| + |c0 / Real.sqrt (N : ℝ)| := abs_sub _ _
            have hdiv_nn : 0 ≤ c0 / Real.sqrt (N : ℝ) := by positivity
            rw [abs_of_nonneg hdiv_nn] at htri
            linarith [show (0 : ℝ) ≤ ε / 4 * (1 / Real.sqrt (N : ℝ)) by positivity]
          · simp only [hle, ite_false, zero_add]
            have hm_ge : M₀ ≤ (N - r) / 2 := by omega
            have hNeq : 2 * ((N - r) / 2) + r = N := by omega
            have hclose := hM₀ ((N - r) / 2) hm_ge
            rw [hNeq, Real.dist_eq] at hclose
            have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
            have hrew : |uN N * pN N r - c0 / Real.sqrt (N : ℝ)| =
                |uN N * pN N r * Real.sqrt (N : ℝ) - c0| * (1 / Real.sqrt (N : ℝ)) := by
              rw [show uN N * pN N r - c0 / Real.sqrt (N : ℝ) =
                  (uN N * pN N r * Real.sqrt (N : ℝ) - c0) * (1 / Real.sqrt (N : ℝ)) by
                    field_simp,
                abs_mul, abs_of_nonneg (show 0 ≤ 1 / Real.sqrt (N : ℝ) by positivity)]
            rw [hrew]
            exact mul_le_mul_of_nonneg_right hclose.le (by positivity)
        · simp only [hc, ite_false, mul_zero, add_zero]
          split_ifs <;> positivity
      calc ∑ N ∈ Finset.Icc 1 X,
            (if r ≤ N ∧ N % 2 = r % 2 then |uN N * pN N r - c0 / Real.sqrt (N : ℝ)| else 0)
          ≤ ∑ N ∈ Finset.Icc 1 X,
            ((if N ≤ N₀ then (|uN N * pN N r| + c0 / Real.sqrt (N : ℝ)) else 0) +
             (ε / 4) * (if r ≤ N ∧ N % 2 = r % 2 then 1 / Real.sqrt (N : ℝ) else 0)) :=
            Finset.sum_le_sum hterm_le
        _ = (∑ N ∈ Finset.Icc 1 X, if N ≤ N₀ then (|uN N * pN N r| + c0 / Real.sqrt (N : ℝ)) else 0) +
            (ε / 4) * (∑ N ∈ Finset.Icc 1 X, if r ≤ N ∧ N % 2 = r % 2 then 1 / Real.sqrt (N : ℝ) else 0) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = C_head + (ε / 4) *
              (∑ N ∈ Finset.Icc 1 X, if r ≤ N ∧ N % 2 = r % 2 then 1 / Real.sqrt (N : ℝ) else 0) := by
            congr 1
            rw [← Finset.sum_filter]
            have hfilt : (Finset.Icc 1 X).filter (fun N => N ≤ N₀) = Finset.Icc 1 N₀ := by
              ext N; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
            rw [hfilt]
    calc (Real.sqrt (X : ℝ))⁻¹ *
          |∑ N ∈ Finset.Icc 1 X,
            if r ≤ N ∧ N % 2 = r % 2 then (uN N * pN N r - c0 / Real.sqrt (N : ℝ)) else 0|
        ≤ (Real.sqrt (X : ℝ))⁻¹ *
          (C_head + (ε / 4) *
            (∑ N ∈ Finset.Icc 1 X, if r ≤ N ∧ N % 2 = r % 2 then 1 / Real.sqrt (N : ℝ) else 0)) :=
          mul_le_mul_of_nonneg_left (le_trans hsum_abs hsplit) (by positivity)
      _ = (Real.sqrt (X : ℝ))⁻¹ * C_head + (ε / 4) * SX := by
          simp only [SX]; ring
  rw [Real.dist_eq]
  have htri : |ZN X r - c0| ≤ |ZN X r - c0 * SX| + c0 * |SX - 1| := by
    have h1 : ZN X r - c0 = (ZN X r - c0 * SX) + c0 * (SX - 1) := by ring
    rw [h1]
    calc |(ZN X r - c0 * SX) + c0 * (SX - 1)|
        ≤ |ZN X r - c0 * SX| + |c0 * (SX - 1)| := abs_add_le _ _
      _ = |ZN X r - c0 * SX| + c0 * |SX - 1| := by rw [abs_mul, abs_of_pos hc0_pos]
  linarith [show (ε / 4) * SX ≤ ε / 2 by nlinarith]

-- ============================================================================
-- 3. Catalan telescoping sum and Giant-Gap Stirling limits (`Lemma 4.2` & `4.3`)
-- ============================================================================

/-- Telescoping identity: `catalan b * 4⁻¹^b = 2 * (4⁻¹^b C(2b, b) - 4⁻¹^(b+1) C(2b+2, b+1))`. -/
lemma catalan_inv_four_telescope (b : ℕ) :
    (catalan b : ℝ) * (4 : ℝ)⁻¹ ^ b =
      2 * ((4 : ℝ)⁻¹ ^ b * (Nat.choose (2 * b) b : ℝ) -
           (4 : ℝ)⁻¹ ^ (b + 1) * (Nat.choose (2 * (b + 1)) (b + 1) : ℝ)) := by
  have hcat_nat := succ_mul_catalan_eq_centralBinom b
  have hcat : ((b : ℝ) + 1) * (catalan b : ℝ) = (Nat.choose (2 * b) b : ℝ) := by
    have : (b + 1) * catalan b = Nat.choose (2 * b) b := by
      simpa [Nat.centralBinom] using hcat_nat
    exact_mod_cast this
  have hcb_nat := Nat.succ_mul_centralBinom_succ b
  have hcb : ((b : ℝ) + 1) * (Nat.choose (2 * (b + 1)) (b + 1) : ℝ) =
      2 * (2 * (b : ℝ) + 1) * (Nat.choose (2 * b) b : ℝ) := by
    have : (b + 1) * Nat.choose (2 * (b + 1)) (b + 1) =
        2 * (2 * b + 1) * Nat.choose (2 * b) b := by
      simpa [Nat.centralBinom] using hcb_nat
    exact_mod_cast this
  have hb1 : ((b : ℝ) + 1) ≠ 0 := by positivity
  have hcat' : (catalan b : ℝ) = (Nat.choose (2 * b) b : ℝ) / ((b : ℝ) + 1) := by
    rw [eq_div_iff hb1]; linarith
  have hcb' : (Nat.choose (2 * (b + 1)) (b + 1) : ℝ) =
      2 * (2 * (b : ℝ) + 1) / ((b : ℝ) + 1) * (Nat.choose (2 * b) b : ℝ) := by
    rw [div_mul_eq_mul_div, eq_div_iff hb1]; linarith
  rw [hcat', hcb', pow_succ]
  field_simp
  ring

/-- Partial sum of `catalan b * 4⁻¹ ^ b`:
`∑_{b < M} C_b * 4⁻¹^b = 2 * (1 - 4⁻¹^M * C(2M, M))`. -/
lemma sum_catalan_inv_four_partial (M : ℕ) :
    ∑ b ∈ Finset.range M, (catalan b : ℝ) * (4 : ℝ)⁻¹ ^ b =
      2 * (1 - (4 : ℝ)⁻¹ ^ M * (Nat.choose (2 * M) M : ℝ)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, catalan_inv_four_telescope M]
    ring

/-- **Exact Catalan generating value at `1/4`:** `∑' b, C_b * 4⁻¹^b = 2`. -/
theorem hasSum_catalan_inv_four :
    HasSum (fun b : ℕ => (catalan b : ℝ) * (4 : ℝ)⁻¹ ^ b) 2 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun b => by positivity)]
  have hzero : Tendsto (fun M : ℕ => (4 : ℝ)⁻¹ ^ M * (Nat.choose (2 * M) M : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun M : ℕ => Real.sqrt (1 / (2 * (M : ℝ) + 1)))
      (fun M => by positivity) (fun M => ?_) ?_
    · have hsq := central_binom_sq_le M
      have hnn : 0 ≤ (4 : ℝ)⁻¹ ^ M * (Nat.choose (2 * M) M : ℝ) := by positivity
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt hsq
    · have h1 : Tendsto (fun M : ℕ => 1 / (2 * (M : ℝ) + 1)) atTop (𝓝 0) := by
        have hlin : Tendsto (fun M : ℕ => 2 * (M : ℝ) + 1) atTop atTop :=
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds
        simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hlin
      simpa [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h1
  have hlim : Tendsto (fun M : ℕ => 2 * (1 - (4 : ℝ)⁻¹ ^ M * (Nat.choose (2 * M) M : ℝ)))
      atTop (𝓝 (2 * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hzero)
  have h2 : (2 : ℝ) * (1 - 0) = 2 := by ring
  rw [h2] at hlim
  exact hlim.congr (fun M => (sum_catalan_inv_four_partial M).symm)

theorem tsum_catalan_inv_four :
    (∑' b : ℕ, (catalan b : ℝ) * (4 : ℝ)⁻¹ ^ b) = 2 :=
  hasSum_catalan_inv_four.tsum_eq

/-- Local Dyck ratio limit (`Lemma 4.3`):
for fixed `c : ℕ`, `C_{b - c} / C_b → 4⁻¹ ^ c` as `b → ∞`. -/
theorem tendsto_catalan_sub_div (c : ℕ) :
    Tendsto (fun b : ℕ => (catalan (b - c) : ℝ) / (catalan b : ℝ))
      atTop (𝓝 ((4 : ℝ)⁻¹ ^ c)) := by
  have hstep : Tendsto (fun k : ℕ => (catalan k : ℝ) / (catalan (k + 1) : ℝ))
      atTop (𝓝 (4 : ℝ)⁻¹) := by
    have hrat : Tendsto (fun k : ℕ => ((k : ℝ) + 2) / (2 * (2 * (k : ℝ) + 1)))
        atTop (𝓝 (4 : ℝ)⁻¹) := by
      have h1 : Tendsto (fun k : ℕ => (1 + 2 / (k : ℝ)) / (4 + 2 / (k : ℝ)))
          atTop (𝓝 ((1 + 0) / (4 + 0))) := by
        have hinv := tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)
        exact (tendsto_const_nhds.add hinv).div (tendsto_const_nhds.add hinv) (by norm_num)
      have hlim : (1 + (0 : ℝ)) / (4 + 0) = (4 : ℝ)⁻¹ := by norm_num
      rw [hlim] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp; ring
    refine hrat.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k _
    have hc1 : ((k : ℝ) + 1) * (catalan k : ℝ) = (Nat.choose (2 * k) k : ℝ) := by
      have := succ_mul_catalan_eq_centralBinom k
      exact_mod_cast (by simpa [Nat.centralBinom] using this : (k + 1) * catalan k = Nat.choose (2 * k) k)
    have hc2 : ((k : ℝ) + 2) * (catalan (k + 1) : ℝ) = (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) := by
      have := succ_mul_catalan_eq_centralBinom (k + 1)
      exact_mod_cast (by simpa [Nat.centralBinom] using this : (k + 1 + 1) * catalan (k + 1) = Nat.choose (2 * (k + 1)) (k + 1))
    have hcb : ((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
      have := Nat.succ_mul_centralBinom_succ k
      exact_mod_cast (by simpa [Nat.centralBinom] using this : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) = 2 * (2 * k + 1) * Nat.choose (2 * k) k)
    have hck_pos : (0 : ℝ) < (catalan k : ℝ) := by
      have h1 : 0 < Nat.choose (2 * k) k := Nat.choose_pos (by omega)
      have h2 : (k + 1) * catalan k = Nat.choose (2 * k) k := by
        simpa [Nat.centralBinom] using succ_mul_catalan_eq_centralBinom k
      have h3 : 0 < catalan k := by nlinarith
      exact Nat.cast_pos.mpr h3
    have hck1_pos : (0 : ℝ) < (catalan (k + 1) : ℝ) := by
      have h1 : 0 < Nat.choose (2 * (k + 1)) (k + 1) := Nat.choose_pos (by omega)
      have h2 : (k + 2) * catalan (k + 1) = Nat.choose (2 * (k + 1)) (k + 1) := by
        simpa [Nat.centralBinom] using succ_mul_catalan_eq_centralBinom (k + 1)
      have h3 : 0 < catalan (k + 1) := by nlinarith
      exact Nat.cast_pos.mpr h3
    have hrel : ((k : ℝ) + 2) * (catalan (k + 1) : ℝ) = 2 * (2 * (k : ℝ) + 1) * (catalan k : ℝ) := by
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      nlinarith
    rw [div_eq_div_iff (by positivity) (ne_of_gt hck1_pos)]
    linarith
  induction c with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with b _
    have hpos : (0 : ℝ) < (catalan b : ℝ) := by
      have h1 : 0 < Nat.choose (2 * b) b := Nat.choose_pos (by omega)
      have h2 : (b + 1) * catalan b = Nat.choose (2 * b) b := by
        simpa [Nat.centralBinom] using succ_mul_catalan_eq_centralBinom b
      exact Nat.cast_pos.mpr (by nlinarith)
    simp [div_self (ne_of_gt hpos)]
  | succ c ihc =>
    have hsh : Tendsto (fun b : ℕ => (catalan (b - (c + 1)) : ℝ) / (catalan (b - c) : ℝ))
        atTop (𝓝 (4 : ℝ)⁻¹) := by
      have hcomp := hstep.comp (tendsto_sub_atTop_nat (c + 1))
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop (c + 1)] with b hb
      dsimp only [Function.comp_def]
      have : b - (c + 1) + 1 = b - c := by omega
      rw [this]
    have hmul := ihc.mul hsh
    rw [← pow_succ] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (c + 1)] with b hb
    have hpos : (catalan (b - c) : ℝ) ≠ 0 := by
      have h1 : 0 < Nat.choose (2 * (b - c)) (b - c) := Nat.choose_pos (by omega)
      have h2 : (b - c + 1) * catalan (b - c) = Nat.choose (2 * (b - c)) (b - c) := by
        simpa [Nat.centralBinom] using succ_mul_catalan_eq_centralBinom (b - c)
      exact ne_of_gt (Nat.cast_pos.mpr (by nlinarith))
    field_simp

/-- **Giant-gap Stirling asymptotics (`Lemma 4.2`, `Eq. (9)`):**
for fixed `r ≥ 1` and `a : ℕ`, along `N = 2*m + r` (`m → ∞`),
`C_{m - a} / ((r / (2m + r)) * C(2m + r, m)) → (1 / r) * 2^(1 - r) * 4^(-a)`. -/
theorem tendsto_giant_gap_ratio {r : ℕ} (hr : 1 ≤ r) (a : ℕ) :
    Tendsto (fun m : ℕ =>
      (catalan (m - a) : ℝ) / (((r : ℝ) / ((2 * m + r : ℕ) : ℝ)) * (Nat.choose (2 * m + r) m : ℝ)))
      atTop (𝓝 ((1 / (r : ℝ)) * (2 : ℝ) ^ (1 - (r : ℤ)) * (4 : ℝ)⁻¹ ^ a)) := by
  -- Factor as: (1/r) * ((2m+r)/(m+1)) * 2^{-r} * (C_{m-a} / C_m) * (2^{-r} C(2m+r, m) / C(2m, m))^{-1}
  have h1 : Tendsto (fun m : ℕ => ((2 * m + r : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 2) := by
    have ht : Tendsto (fun m : ℕ => (2 + (r : ℝ) / (m : ℝ)) / (1 + 1 / (m : ℝ)))
        atTop (𝓝 ((2 + 0) / (1 + 0))) := by
      exact (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)).div
        (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)) (by norm_num)
    have h2 : (2 + (0 : ℝ)) / (1 + 0) = 2 := by norm_num
    rw [h2] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp
  have h2 := tendsto_catalan_sub_div a
  have h3 := (tendsto_choose_shift_ratio r).inv₀ one_ne_zero
  rw [inv_one] at h3
  have hprod := (((tendsto_const_nhds (x := (1 / (r : ℝ)) * (2 : ℝ)⁻¹ ^ r)).mul h1).mul h2).mul h3
  have hlim : (1 / (r : ℝ)) * (2 : ℝ)⁻¹ ^ r * 2 * (4 : ℝ)⁻¹ ^ a * 1 =
      (1 / (r : ℝ)) * (2 : ℝ) ^ (1 - (r : ℤ)) * (4 : ℝ)⁻¹ ^ a := by
    have hz : (2 : ℝ) ^ (1 - (r : ℤ)) = (2 : ℝ)⁻¹ ^ r * 2 := by
      rw [zpow_sub₀ (by norm_num), zpow_one, zpow_natCast, div_eq_mul_inv, inv_pow]
      ring
    rw [hz]; ring
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (max a 1)] with m hm
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : ((2 * m + r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcm_ne : (Nat.choose (2 * m) m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
  have hcmr_ne : (Nat.choose (2 * m + r) m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
  have hcat_eq : ((m + 1 : ℕ) : ℝ) * (catalan m : ℝ) = (Nat.choose (2 * m) m : ℝ) := by
    have := succ_mul_catalan_eq_centralBinom m
    exact_mod_cast (by simpa [Nat.centralBinom] using this : (m + 1) * catalan m = Nat.choose (2 * m) m)
  have hcat_ne : (catalan m : ℝ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hcat_eq; exact hcm_ne hcat_eq.symm
  have h2r_ne : (2 : ℝ)⁻¹ ^ r ≠ 0 := by positivity
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [inv_div]
  have hrew : (Nat.choose (2 * m) m : ℝ) = ((m + 1 : ℕ) : ℝ) * (catalan m : ℝ) := hcat_eq.symm
  rw [hrew]
  field_simp

-- ============================================================================
-- 4. Sign-word counts and Bridge Reflection Bijection (`Lemma 5.4`)
-- ============================================================================

/-- Negate every step in a sign word. -/
def negWord (w : List Bool) : List Bool := w.map (!·)

lemma negWord_length (w : List Bool) : (negWord w).length = w.length := by
  simp [negWord]

lemma negWord_involutive (w : List Bool) : negWord (negWord w) = w := by
  induction w with
  | nil => rfl
  | cons b t ih => simp [negWord] at ih ⊢; exact ih

lemma wordSum_negWord (w : List Bool) : wordSum (negWord w) = -wordSum w := by
  induction w with
  | nil => simp [negWord, wordSum]
  | cons b t ih =>
    cases b <;> simp [negWord, wordSum, signVal] at ih ⊢ <;> omega

lemma wordSum_take_step (w : List Bool) {t : ℕ} (ht : t < w.length) :
    wordSum (w.take (t + 1)) = wordSum (w.take t) + signVal (w[t]) := by
  induction w generalizing t with
  | nil => simp at ht
  | cons b tail ih =>
    cases t with
    | zero => simp [wordSum]
    | succ t' =>
      simp only [List.length_cons] at ht
      simp only [List.take_succ_cons, List.getElem_cons_succ]
      change signVal b + wordSum (tail.take (t' + 1)) =
        signVal b + wordSum (tail.take t') + signVal tail[t']
      rw [ih (by omega)]
      ring

/-- Discrete intermediate value theorem for ±1 walks: if `wordSum (w.take b) ≤ target ≤ 0`,
there exists a time `t ≤ b` with `wordSum (w.take t) = target`. -/
lemma exists_hit_of_wordSum_le (w : List Bool) {b : ℕ} (hb : b ≤ w.length)
    {target : ℤ} (hlo : wordSum (w.take b) ≤ target) (hhi : target ≤ 0) :
    ∃ t ≤ b, wordSum (w.take t) = target := by
  induction b with
  | zero =>
    simp only [List.take_zero, wordSum, List.map_nil, List.sum_nil] at hlo
    exact ⟨0, le_rfl, by simp [wordSum]; omega⟩
  | succ b ih =>
    by_cases hprev : wordSum (w.take b) ≤ target
    · obtain ⟨t, ht, heq⟩ := ih (by omega) hprev
      exact ⟨t, by omega, heq⟩
    · have hstep := wordSum_take_step w (by omega : b < w.length)
      have hsign : signVal (w[b]'(by omega)) = 1 ∨ signVal (w[b]'(by omega)) = -1 := by
        cases w[b]'(by omega) <;> simp [signVal]
      exact ⟨b + 1, le_rfl, by omega⟩

/-- Number of `true` (`+1`) steps in a word. -/
def countTrue (w : List Bool) : ℕ := w.count true

lemma wordSum_eq_two_mul_countTrue_sub (w : List Bool) :
    wordSum w = 2 * (countTrue w : ℤ) - (w.length : ℤ) := by
  induction w with
  | nil => simp [wordSum, countTrue]
  | cons b t ih =>
    cases b <;> simp [wordSum, countTrue, signVal] at ih ⊢ <;> omega

/-- Exact binomial count of sign words of length `N` with `k` `+1` steps. -/
lemma card_allWords_countTrue (N k : ℕ) :
    ((allWords N).filter (fun w => countTrue w = k)).card = Nat.choose N k := by
  induction N generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k =>
      have : ((allWords 0).filter (fun w => countTrue w = k + 1)) = ∅ := by
        ext w
        simp only [allWords, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, h⟩
        simp [countTrue] at h
      simp [this]
  | succ N ih =>
    -- Split by first step `true` vs `false`
    set S := (allWords (N + 1)).filter (fun w => countTrue w = k)
    let Strue := S.filter (fun w => w.head? = some true)
    let Sfalse := S.filter (fun w => w.head? = some false)
    have hdisj : Disjoint Strue Sfalse := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [Strue, Sfalse, Finset.mem_filter] at h1 h2
      rw [h1.2] at h2; cases h2.2
    have hunion : Strue ∪ Sfalse = S := by
      ext w
      simp only [Strue, Sfalse, S, Finset.mem_union, Finset.mem_filter, mem_allWords_iff]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hw
        cases w with
        | nil => simp at hw
        | cons b t => cases b <;> simp [hw]
    have hcard_false : Sfalse.card = Nat.choose N k := by
      rw [← ih k]
      refine Finset.card_bij (fun w _ => w.tail) ?_ ?_ ?_
      · intro w hw
        simp only [Sfalse, S, Finset.mem_filter, mem_allWords_iff] at hw ⊢
        cases w with
        | nil => simp at hw
        | cons b t =>
          simp only [List.head?_cons, Option.some.injEq] at hw
          have hb := hw.2; subst hb
          simpa [countTrue] using hw.1
      · intro u hu v hv heq
        simp only [Sfalse, S, Finset.mem_filter, mem_allWords_iff] at hu hv
        cases u with
        | nil => simp at hu
        | cons bu tu =>
          cases v with
          | nil => simp at hv
          | cons bv tv =>
            simp only [List.head?_cons, Option.some.injEq] at hu hv
            simp only [List.tail_cons] at heq
            rw [hu.2, hv.2, heq]
      · intro t ht
        simp only [Finset.mem_filter, mem_allWords_iff] at ht
        refine ⟨false :: t, ?_, rfl⟩
        simp only [Sfalse, S, Finset.mem_filter, mem_allWords_iff, List.length_cons,
          List.head?_cons, and_true]
        exact ⟨by omega, by simpa [countTrue] using ht.2⟩
    cases k with
    | zero =>
      have htrue_empty : Strue = ∅ := by
        ext w
        simp only [Strue, S, Finset.mem_filter, mem_allWords_iff, Finset.notMem_empty, iff_false]
        intro hw
        cases w with
        | nil => simp at hw
        | cons b t =>
          simp only [List.head?_cons, Option.some.injEq] at hw
          have hb := hw.2; subst hb
          have hc := hw.1.2
          simp [countTrue] at hc
      rw [← hunion, Finset.card_union_of_disjoint hdisj, htrue_empty, Finset.card_empty,
        zero_add, hcard_false]
      simp
    | succ k =>
      have hcard_true : Strue.card = Nat.choose N k := by
        rw [← ih k]
        refine Finset.card_bij (fun w _ => w.tail) ?_ ?_ ?_
        · intro w hw
          simp only [Strue, S, Finset.mem_filter, mem_allWords_iff] at hw ⊢
          cases w with
          | nil => simp at hw
          | cons b t =>
            simp only [List.head?_cons, Option.some.injEq] at hw
            have hb := hw.2; subst hb
            have hlen : t.length = N := by have := hw.1.1; simp at this; exact this
            have hc : countTrue t = k := by
              have := hw.1.2; unfold countTrue at this ⊢; simp at this; omega
            exact ⟨hlen, hc⟩
        · intro u hu v hv heq
          simp only [Strue, S, Finset.mem_filter, mem_allWords_iff] at hu hv
          cases u with
          | nil => simp at hu
          | cons bu tu =>
            cases v with
            | nil => simp at hv
            | cons bv tv =>
              simp only [List.head?_cons, Option.some.injEq] at hu hv
              simp only [List.tail_cons] at heq
              rw [hu.2, hv.2, heq]
        · intro t ht
          simp only [Finset.mem_filter, mem_allWords_iff] at ht
          refine ⟨true :: t, ?_, rfl⟩
          simp only [Strue, S, Finset.mem_filter, mem_allWords_iff, List.length_cons,
            List.head?_cons, and_true]
          exact ⟨by omega, by unfold countTrue at ht ⊢; simp [ht.2]⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_true, hcard_false,
        Nat.choose_succ_succ]

/-- Exact count of sign words of length `N` with total sum `-r`. -/
theorem card_words_with_neg_sum (N r : ℕ) :
    ((allWords N).filter (fun w => wordSum w = -(r : ℤ))).card =
      if r ≤ N ∧ (N + r) % 2 = 0 then Nat.choose N ((N - r) / 2) else 0 := by
  by_cases hc : r ≤ N ∧ (N + r) % 2 = 0
  · simp only [hc, and_self, ite_true]
    rw [← card_allWords_countTrue N ((N - r) / 2)]
    congr 1; ext w
    simp only [Finset.mem_filter, mem_allWords_iff]
    constructor
    · rintro ⟨hlen, hsum⟩
      rw [wordSum_eq_two_mul_countTrue_sub, hlen] at hsum
      exact ⟨hlen, by omega⟩
    · rintro ⟨hlen, hct⟩
      refine ⟨hlen, ?_⟩
      rw [wordSum_eq_two_mul_countTrue_sub, hlen, hct]
      omega
  · simp only [hc, ite_false]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw hsum
    rw [mem_allWords_iff] at hw
    rw [wordSum_eq_two_mul_countTrue_sub, hw] at hsum
    have hle : countTrue w ≤ N := by
      rw [← hw]; exact List.count_le_length
    omega

/-- Word-level probability formula for `pN N r`. -/
theorem prob_words_with_neg_sum (N r : ℕ) :
    (2 : ℝ)⁻¹ ^ N * (((allWords N).filter (fun w => wordSum w = -(r : ℤ))).card : ℝ) = pN N r := by
  rw [card_words_with_neg_sum]
  unfold pN
  split_ifs <;> simp

/-- Word-level probability formula for `uN N`:
`2⁻¹ ^ N * #{w ∈ allWords N | wordSum w < 0} = uN N`. -/
theorem prob_words_neg_sum (N : ℕ) :
    (2 : ℝ)⁻¹ ^ N * (((allWords N).filter (fun w => wordSum w < 0)).card : ℝ) = uN N := by
  unfold uN
  have hmaps : ∀ w ∈ (allWords N).filter (fun w => wordSum w < 0),
      (-wordSum w).toNat ∈ Finset.Icc 1 N := by
    intro w hw
    simp only [Finset.mem_filter, mem_allWords_iff] at hw
    rw [Finset.mem_Icc]
    have hge : -(N : ℤ) ≤ wordSum w := by
      rw [wordSum_eq_two_mul_countTrue_sub, hw.1]; omega
    omega
  have hcard :
      (((allWords N).filter (fun w => wordSum w < 0)).card : ℝ) =
      ∑ s ∈ Finset.Icc 1 N,
        (((allWords N).filter (fun w => wordSum w = -(s : ℤ))).card : ℝ) := by
    norm_cast
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_Icc] at hs
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hw, hlt⟩, hto⟩; exact ⟨hw, by omega⟩
    · rintro ⟨hw, hsum⟩; exact ⟨⟨hw, by omega⟩, by omega⟩
  rw [hcard, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  exact prob_words_with_neg_sum N s

/-- Predicate that a word `w` hits height `≤ target` at some prefix `0 ≤ t ≤ w.length`. -/
def hitsBelow (w : List Bool) (target : ℤ) : Prop :=
  ∃ t ≤ w.length, wordSum (w.take t) ≤ target

instance (w : List Bool) (target : ℤ) : Decidable (hitsBelow w target) := by
  unfold hitsBelow
  infer_instance

/-- First hitting time of exact height `target` (or `w.length` if never hit). -/
def firstHitTime (w : List Bool) (target : ℤ) : ℕ :=
  match ((Finset.range (w.length + 1)).filter (fun t => wordSum (w.take t) = target)).min with
  | some t => t
  | none => w.length

lemma firstHitTime_spec {w : List Bool} {target : ℤ}
    (hex : ∃ t ≤ w.length, wordSum (w.take t) = target) :
    firstHitTime w target ≤ w.length ∧
    wordSum (w.take (firstHitTime w target)) = target ∧
    ∀ t < firstHitTime w target, wordSum (w.take t) ≠ target := by
  set S := (Finset.range (w.length + 1)).filter (fun t => wordSum (w.take t) = target)
  have hne : S.Nonempty := by
    obtain ⟨t, ht, heq⟩ := hex
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩⟩
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have hval : firstHitTime w target = m := by simp [firstHitTime, S, hm]
  rw [hval]
  have hmem : m ∈ S := Finset.mem_of_min hm
  have hm_spec := Finset.mem_filter.mp hmem
  refine ⟨by have := Finset.mem_range.mp hm_spec.1; omega, hm_spec.2, ?_⟩
  intro t ht heq
  have ht_mem : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hm_spec.1; omega), heq⟩
  have hle : m ≤ t := Finset.min_le_of_eq ht_mem hm
  omega

/-- Suffix-reflection map at the first hitting time of `target`. -/
def reflectAtHit (target : ℤ) (w : List Bool) : List Bool :=
  let τ := firstHitTime w target
  w.take τ ++ negWord (w.drop τ)

lemma reflectAtHit_length (target : ℤ) (w : List Bool) :
    (reflectAtHit target w).length = w.length := by
  unfold reflectAtHit
  simp only [List.length_append, List.length_take, negWord_length, List.length_drop]
  omega

lemma reflectAtHit_take_le {target : ℤ} {w : List Bool}
    (hex : ∃ t ≤ w.length, wordSum (w.take t) = target)
    {t : ℕ} (ht : t ≤ firstHitTime w target) :
    (reflectAtHit target w).take t = w.take t := by
  unfold reflectAtHit
  set τ := firstHitTime w target
  have hτ : τ ≤ w.length := (firstHitTime_spec hex).1
  rw [List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take, Nat.min_eq_left ht]

lemma firstHitTime_reflectAtHit {target : ℤ} {w : List Bool}
    (hex : ∃ t ≤ w.length, wordSum (w.take t) = target) :
    firstHitTime (reflectAtHit target w) target = firstHitTime w target := by
  set τ := firstHitTime w target
  have hspec := firstHitTime_spec hex
  have hex' : ∃ t ≤ (reflectAtHit target w).length, wordSum ((reflectAtHit target w).take t) = target := by
    refine ⟨τ, by rw [reflectAtHit_length]; exact hspec.1, ?_⟩
    rw [reflectAtHit_take_le hex le_rfl]
    exact hspec.2.1
  have hspec' := firstHitTime_spec hex'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hspec'.2.1
    rw [reflectAtHit_take_le hex hlt.le] at h1
    exact hspec.2.2 _ hlt h1
  · have h1 := hspec'.2.2 τ hgt
    rw [reflectAtHit_take_le hex le_rfl] at h1
    exact h1 hspec.2.1

lemma reflectAtHit_involutive {target : ℤ} {w : List Bool}
    (hex : ∃ t ≤ w.length, wordSum (w.take t) = target) :
    reflectAtHit target (reflectAtHit target w) = w := by
  have hτ_eq := firstHitTime_reflectAtHit hex
  have hτ_le := (firstHitTime_spec hex).1
  have hdef : reflectAtHit target (reflectAtHit target w) =
      (reflectAtHit target w).take (firstHitTime (reflectAtHit target w) target) ++
        negWord ((reflectAtHit target w).drop (firstHitTime (reflectAtHit target w) target)) := rfl
  rw [hdef, hτ_eq]
  unfold reflectAtHit
  set τ := firstHitTime w target
  have htake : (w.take τ ++ negWord (w.drop τ)).take τ = w.take τ := by
    rw [List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_self]
  have hdrop : (w.take τ ++ negWord (w.drop τ)).drop τ = negWord (w.drop τ) := by
    rw [List.drop_append_of_le_length (by simp; omega)]
    have : (w.take τ).drop τ = [] := by simp
    rw [this, List.nil_append]
  rw [htake, hdrop, negWord_involutive, List.take_append_drop]

lemma wordSum_reflectAtHit {target : ℤ} {w : List Bool}
    (hex : ∃ t ≤ w.length, wordSum (w.take t) = target) :
    wordSum (reflectAtHit target w) = 2 * target - wordSum w := by
  unfold reflectAtHit
  set τ := firstHitTime w target
  have hspec := firstHitTime_spec hex
  have hsplit : wordSum w = wordSum (w.take τ) + wordSum (w.drop τ) := by
    rw [← wordSum_append, List.take_append_drop]
  rw [wordSum_append, wordSum_negWord, hspec.2.1]
  linarith

/-- **Combinatorial Bridge Reflection Principle (`Lemma 5.4`, exact count):**
For any `N, r, a : ℕ` with `1 ≤ r ≤ N` and `(N + r) % 2 = 0`, the number of words of length `N`
with total sum `-r` that hit height `≤ -(r + a)` at some prefix equals
`Nat.choose N ((N - r) / 2 - a)` if `a ≤ (N - r) / 2` and `0` otherwise. -/
theorem card_bridge_hit_below {N r a : ℕ} (hrN : r ≤ N) (hpar : (N + r) % 2 = 0) :
    ((allWords N).filter (fun w => wordSum w = -(r : ℤ) ∧ hitsBelow w (-(r : ℤ) - (a : ℤ)))).card =
      if a ≤ (N - r) / 2 then Nat.choose N ((N - r) / 2 - a) else 0 := by
  set target : ℤ := -(r : ℤ) - (a : ℤ)
  have hbij :
      ((allWords N).filter (fun w => wordSum w = -(r : ℤ) ∧ hitsBelow w target)).card =
      ((allWords N).filter (fun w => wordSum w = -((r + 2 * a : ℕ) : ℤ))).card := by
    refine Finset.card_bij (fun w _ => reflectAtHit target w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, mem_allWords_iff] at hw ⊢
      obtain ⟨hlen, hsum, ⟨b, hb, hblo⟩⟩ := hw
      have hex : ∃ t ≤ w.length, wordSum (w.take t) = target := by
        obtain ⟨t, ht, heq⟩ := exists_hit_of_wordSum_le w hb hblo (by omega)
        exact ⟨t, by omega, heq⟩
      refine ⟨by rw [reflectAtHit_length, hlen], ?_⟩
      rw [wordSum_reflectAtHit hex, hsum]
      push_cast; ring
    · intro u hu v hv heq
      simp only [Finset.mem_filter, mem_allWords_iff] at hu hv
      have hexu : ∃ t ≤ u.length, wordSum (u.take t) = target := by
        obtain ⟨b, hb, hblo⟩ := hu.2.2
        obtain ⟨t, ht, heq⟩ := exists_hit_of_wordSum_le u hb hblo (by omega)
        exact ⟨t, by omega, heq⟩
      have hexv : ∃ t ≤ v.length, wordSum (v.take t) = target := by
        obtain ⟨b, hb, hblo⟩ := hv.2.2
        obtain ⟨t, ht, heq⟩ := exists_hit_of_wordSum_le v hb hblo (by omega)
        exact ⟨t, by omega, heq⟩
      have := congrArg (reflectAtHit target) heq
      rwa [reflectAtHit_involutive hexu, reflectAtHit_involutive hexv] at this
    · intro w' hw'
      simp only [Finset.mem_filter, mem_allWords_iff] at hw'
      have hex' : ∃ t ≤ w'.length, wordSum (w'.take t) = target := by
        have hlo : wordSum (w'.take w'.length) ≤ target := by
          rw [List.take_length, hw'.2]; push_cast; omega
        exact exists_hit_of_wordSum_le w' le_rfl hlo (by omega)
      refine ⟨reflectAtHit target w', ?_, reflectAtHit_involutive hex'⟩
      simp only [Finset.mem_filter, mem_allWords_iff]
      refine ⟨by rw [reflectAtHit_length, hw'.1], ?_, ?_⟩
      · rw [wordSum_reflectAtHit hex', hw'.2]; push_cast; ring
      · have hspec := firstHitTime_spec hex'
        refine ⟨firstHitTime w' target, by rw [reflectAtHit_length]; exact hspec.1, ?_⟩
        rw [reflectAtHit_take_le hex' le_rfl, hspec.2.1]
  rw [hbij, card_words_with_neg_sum]
  by_cases ha : a ≤ (N - r) / 2
  · have hc : r + 2 * a ≤ N ∧ (N + (r + 2 * a)) % 2 = 0 := by omega
    have hdiv : (N - (r + 2 * a)) / 2 = (N - r) / 2 - a := by omega
    simp only [ha, hc, and_self, ite_true, hdiv]
  · have hc : ¬(r + 2 * a ≤ N ∧ (N + (r + 2 * a)) % 2 = 0) := by omega
    simp only [ha, hc, ite_false]

/-- **Bridge excess probability bound (`Lemma 5.4`, word-level + exponential combined):**
Under the uniform distribution on words of length `N` and sum `-r` (`1 ≤ r ≤ N`, `(N+r)%2 = 0`),
the fraction of words hitting height `≤ -(r + a)` is at most `exp(-a² / N)`. -/
theorem bridge_hit_below_prob_le_exp {N r a : ℕ}
    (hN : 1 ≤ N) (hr1 : 1 ≤ r) (hrN : r ≤ N) (hpar : (N + r) % 2 = 0) :
    (((allWords N).filter (fun w => wordSum w = -(r : ℤ) ∧ hitsBelow w (-(r : ℤ) - (a : ℤ)))).card : ℝ) /
      (((allWords N).filter (fun w => wordSum w = -(r : ℤ))).card : ℝ) ≤
      Real.exp (-((a : ℝ) ^ 2 / (N : ℝ))) := by
  rw [card_bridge_hit_below hrN hpar, card_words_with_neg_sum]
  simp only [hrN, hpar, and_self, ite_true]
  by_cases ha : a ≤ (N - r) / 2
  · simp only [ha, ite_true]
    exact bridge_ratio_le_exp hN hr1 hrN hpar ha
  · simp only [ha, ite_false, Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le

end InfiniteNoodle
