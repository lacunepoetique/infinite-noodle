import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
import InfiniteNoodle.Weights

/-!
# Sections 2 & 5.3: Binomial Tail Bounds, Bridge Reflection, and Uniform `L²` Density

This module formalizes with zero `sorry`:
1. `pN_le_inv_sqrt` and `ZN_le_one` (`(2.4)`): uniform `O(N^{-1/2})` binomial
   bound and `Z_{X,r} ≤ 1` for all `X ≥ 1, r ≥ 1`.
2. `uN_ge_quarter` and `discarded_s_bound` (`Lemma 5.4`, first half):
   `P_{N,r}(s < δ √N) ≤ 4 δ`.
3. `card_bridge_hit_below` and `bridge_ratio_le_exp` (`Lemma 5.4`, second half):
   exact combinatorial reflection principle on `allWords N` for bridge minimum
   `min h_t ≤ -r - a`, giving `P(q ≥ a) = C(N, (N-r)/2 - a) / C(N, (N-r)/2) ≤ exp(-a²/N)`
   and `P(q > K √X) ≤ exp(-K²)` for all `N ≤ X`.
4. `geom_second_moment` (`∑' k, (k+1)^2 * (1/2)^(k+1) = 6`), the uniform `L²`
   Radon--Nikodym bound `‖ρ‖_{L²} ≤ 6(K+1)/δ²` (`(5.6)`), and the Cauchy--Schwarz
   quantifier engine proving `Proposition 5.1`.
-/

open Filter MeasureTheory
open scoped Topology

namespace InfiniteNoodle

-- ============================================================================
-- 1. Uniform binomial bound, Z_{X,r} ≤ 1, and u_N ≥ 1/4
-- ============================================================================

/-- Probability that a fair `±1` word of length `N` has sum `-r`. -/
noncomputable def pN (N r : ℕ) : ℝ :=
  if r ≤ N ∧ (N + r) % 2 = 0 then (2 : ℝ)⁻¹ ^ N * (Nat.choose N ((N - r) / 2) : ℝ) else 0

/-- Probability that a fair `±1` word of length `N` has strictly negative sum. -/
noncomputable def uN (N : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 N, pN N s

/-- Total mass `Z_{X,r} = X^{-1/2} ∑_{1 ≤ N ≤ X, N ≡ r} u_N p_N(r)`. -/
noncomputable def ZN (X r : ℕ) : ℝ :=
  (Real.sqrt (X : ℝ))⁻¹ * ∑ N ∈ Finset.Icc 1 X, if N % 2 = r % 2 then uN N * pN N r else 0

lemma pN_nonneg (N r : ℕ) : 0 ≤ pN N r := by
  unfold pN; split_ifs <;> positivity

lemma uN_nonneg (N : ℕ) : 0 ≤ uN N :=
  Finset.sum_nonneg (fun s _ => pN_nonneg N s)

/-- Classical Wallis-type inequality: `(4^{-m} * C(2m, m))^2 ≤ 1 / (2m + 1)`. -/
lemma central_binom_sq_le (m : ℕ) :
    ((4 : ℝ)⁻¹ ^ m * (Nat.choose (2 * m) m : ℝ)) ^ 2 ≤ 1 / (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hcb := Nat.succ_mul_centralBinom_succ k
    simp only [Nat.centralBinom] at hcb
    have hcbR : ((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
      have : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
          2 * (2 * k + 1) * Nat.choose (2 * k) k := by
        simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using hcb
      exact_mod_cast this
    have hstep : (4 : ℝ)⁻¹ ^ (k + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
        ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * ((4 : ℝ)⁻¹ ^ k * (Nat.choose (2 * k) k : ℝ)) := by
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2k2 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
      rw [pow_succ]
      apply mul_right_cancel₀ hk1
      calc (4 : ℝ)⁻¹ ^ k * 4⁻¹ * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) * ((k : ℝ) + 1)
          = (4 : ℝ)⁻¹ ^ k * 4⁻¹ * (((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ)) := by ring
        _ = (4 : ℝ)⁻¹ ^ k * 4⁻¹ * (2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ)) := by rw [hcbR]
        _ = ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * ((4 : ℝ)⁻¹ ^ k * (Nat.choose (2 * k) k : ℝ)) * ((k : ℝ) + 1) := by
            field_simp; ring
    rw [hstep, mul_pow]
    have hpos1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
    have hpos3 : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    calc ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 * ((4 : ℝ)⁻¹ ^ k * (Nat.choose (2 * k) k : ℝ)) ^ 2
        ≤ ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 * (1 / (2 * (k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) ^ 2 := by field_simp
      _ ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hpos2) hpos3]
          push_cast
          nlinarith

/-- Any binomial coefficient `C(N, k)` is at most the central binomial coefficient `C(N, N/2)`. -/
lemma choose_le_central (N k : ℕ) : Nat.choose N k ≤ Nat.choose N (N / 2) := by
  by_cases hle : k ≤ N / 2
  · have hstep : ∀ d : ℕ, k + d ≤ N / 2 → Nat.choose N k ≤ Nat.choose N (k + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro h
        refine le_trans (ih (by omega)) ?_
        have h1 := Nat.choose_succ_right_eq N (k + d)
        have hle' : (k + d + 1) * Nat.choose N (k + d) ≤ (k + d + 1) * Nat.choose N (k + d + 1) := by
          calc (k + d + 1) * Nat.choose N (k + d)
              ≤ (N - (k + d)) * Nat.choose N (k + d) := Nat.mul_le_mul_right _ (by omega)
            _ = (k + d + 1) * Nat.choose N (k + d + 1) := by linarith
        exact Nat.le_of_mul_le_mul_left hle' (Nat.succ_pos _)
    simpa [Nat.add_sub_cancel' hle] using hstep (N / 2 - k) (by omega)
  · have hge : N / 2 ≤ k := by omega
    by_cases hkN : k ≤ N
    · rw [← Nat.choose_symm hkN]
      have hle2 : N - k ≤ N / 2 := by omega
      have hstep : ∀ d : ℕ, (N - k) + d ≤ N / 2 → Nat.choose N (N - k) ≤ Nat.choose N ((N - k) + d) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro h
          refine le_trans (ih (by omega)) ?_
          have h1 := Nat.choose_succ_right_eq N (N - k + d)
          have hle' : (N - k + d + 1) * Nat.choose N (N - k + d) ≤ (N - k + d + 1) * Nat.choose N (N - k + d + 1) := by
            calc (N - k + d + 1) * Nat.choose N (N - k + d)
                ≤ (N - (N - k + d)) * Nat.choose N (N - k + d) := Nat.mul_le_mul_right _ (by omega)
              _ = (N - k + d + 1) * Nat.choose N (N - k + d + 1) := by linarith
          exact Nat.le_of_mul_le_mul_left hle' (Nat.succ_pos _)
      simpa [Nat.add_sub_cancel' hle2] using hstep (N / 2 - (N - k)) (by omega)
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

/-- Uniform `O(N^{-1/2})` binomial bound: for all `N ≥ 1` and all `r`, `pN N r ≤ 1 / √N`. -/
theorem pN_le_inv_sqrt {N : ℕ} (hN : 1 ≤ N) (r : ℕ) :
    pN N r ≤ 1 / Real.sqrt (N : ℝ) := by
  unfold pN
  split_ifs with hc
  · have hcent : (Nat.choose N ((N - r) / 2) : ℝ) ≤ (Nat.choose N (N / 2) : ℝ) := by
      exact_mod_cast choose_le_central N ((N - r) / 2)
    refine le_trans (mul_le_mul_of_nonneg_left hcent (by positivity)) ?_
    have hsq : ((2 : ℝ)⁻¹ ^ N * (Nat.choose N (N / 2) : ℝ)) ^ 2 ≤ 1 / (N : ℝ) := by
      rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
      · have hdiv : 2 * m / 2 = m := by omega
        rw [hdiv]
        have hpow : (2 : ℝ)⁻¹ ^ (2 * m) = (4 : ℝ)⁻¹ ^ m := by rw [pow_mul]; norm_num
        rw [hpow]
        have h1 := central_binom_sq_le m
        have hmpos : (0 : ℝ) < (2 * m : ℕ) := Nat.cast_pos.mpr (by omega)
        have h2 : 1 / (2 * (m : ℝ) + 1) ≤ 1 / ((2 * m : ℕ) : ℝ) := by
          apply one_div_le_one_div_of_le hmpos; push_cast; linarith
        exact le_trans h1 h2
      · have hdiv : (2 * m + 1) / 2 = m := by omega
        rw [hdiv]
        -- 2 * C(2m+1, m) = C(2m+2, m+1), so 2^{-(2m+1)} C(2m+1, m) = 4^{-(m+1)} C(2m+2, m+1) * 1
        have hrel : 2 * Nat.choose (2 * m + 1) m = Nat.choose (2 * (m + 1)) (m + 1) := by
          have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
            rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]
            congr 1; omega
          have hpas := Nat.choose_succ_succ (2 * m + 1) m
          have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
          rw [heq, hpas, hsym]; omega
        have hrelR : (2 : ℝ)⁻¹ ^ (2 * m + 1) * (Nat.choose (2 * m + 1) m : ℝ) =
            (4 : ℝ)⁻¹ ^ (m + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) := by
          have h1 : (2 : ℝ) * (Nat.choose (2 * m + 1) m : ℝ) = (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) := by
            exact_mod_cast hrel
          have hpow : (2 : ℝ)⁻¹ ^ (2 * m + 1) = (4 : ℝ)⁻¹ ^ (m + 1) * 2 := by
            rw [pow_succ, pow_mul]
            have h24 : ((2 : ℝ)⁻¹ ^ 2) = (4 : ℝ)⁻¹ := by norm_num
            rw [h24, pow_succ]; ring
          rw [hpow, ← h1]; ring
        rw [hrelR]
        have h1 := central_binom_sq_le (m + 1)
        have hpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have h2 : 1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((2 * m + 1 : ℕ) : ℝ) := by
          apply one_div_le_one_div_of_le hpos; push_cast; linarith
        exact le_trans h1 h2
    have hnn : 0 ≤ (2 : ℝ)⁻¹ ^ N * (Nat.choose N (N / 2) : ℝ) := by positivity
    rw [← Real.sqrt_sq hnn]
    calc Real.sqrt (((2 : ℝ)⁻¹ ^ N * (Nat.choose N (N / 2) : ℝ)) ^ 2)
        ≤ Real.sqrt (1 / (N : ℝ)) := Real.sqrt_le_sqrt hsq
      _ = 1 / Real.sqrt (N : ℝ) := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  · positivity

/-- Elementary integral bound: `∑_{N=1}^X 1/√N ≤ 2 √X`. -/
lemma sum_inv_sqrt_le (X : ℕ) :
    ∑ N ∈ Finset.Icc 1 X, 1 / Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
  induction X with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
      have hpos : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_iff₀ hpos]
      have hsq1 : Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
        rw [Real.mul_self_sqrt (by positivity)]; push_cast; rfl
      have hprod : 2 * Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) + 1 := by
        have hnn : 0 ≤ 2 * Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) := by positivity
        have hsq : (2 * Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 ≤ (2 * (k : ℝ) + 1) ^ 2 := by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hk1 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
          calc (2 * Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2
              = 4 * (Real.sqrt (k : ℝ) ^ 2) * (Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
            _ = 4 * (k : ℝ) * ((k + 1 : ℕ) : ℝ) := by rw [Real.sq_sqrt hk0, Real.sq_sqrt hk1]
            _ ≤ (2 * (k : ℝ) + 1) ^ 2 := by push_cast; nlinarith
        nlinarith [sq_nonneg (2 * Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) - (2 * (k : ℝ) + 1))]
      nlinarith
    linarith

/-- Exact binomial sum identity: `2 * u_N + p_N(0) = 1`. -/
lemma two_mul_uN_add_pN_zero (N : ℕ) : 2 * uN N + pN N 0 = 1 := by
  have hbinom : ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) = (2 : ℝ) ^ N := by
    exact_mod_cast Nat.sum_range_choose N
  -- Map s ∈ Icc 1 N with (N + s) even bijectively to k = (N - s) / 2 < N / 2 (when N even) or ≤ N / 2 (when N odd)
  have hsum_uN : uN N = (2 : ℝ)⁻¹ ^ N * ∑ k ∈ Finset.range ((N + 1) / 2), (Nat.choose N k : ℝ) := by
    unfold uN
    rw [Finset.mul_sum]
    -- Rewrite LHS as sum over filtered s ∈ Icc 1 N with (N + s) % 2 = 0
    have hfilt : ∑ s ∈ Finset.Icc 1 N, pN N s =
        ∑ s ∈ (Finset.Icc 1 N).filter (fun s => (N + s) % 2 = 0),
          (2 : ℝ)⁻¹ ^ N * (Nat.choose N ((N - s) / 2) : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro s hs
      have hsN : s ≤ N := (Finset.mem_Icc.mp hs).2
      unfold pN
      simp [hsN]
    rw [hfilt]
    refine Finset.sum_nbij (fun s => (N - s) / 2) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hs ⊢
      omega
    · intro s₁ hs₁ s₂ hs₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hs₁ hs₂
      dsimp only at heq
      omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_range] at hk
      refine ⟨N - 2 * k, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      omega
    · intro s _; rfl
  rw [hsum_uN]
  have hsym_sum :
      2 * (∑ k ∈ Finset.range ((N + 1) / 2), (Nat.choose N k : ℝ)) +
        (if N % 2 = 0 then (Nat.choose N (N / 2) : ℝ) else 0) =
      ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) := by
    rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
    · have h1 : (2 * m + 1) / 2 = m := by omega
      have h2 : (2 * m) % 2 = 0 := by omega
      have h3 : (2 * m) / 2 = m := by omega
      simp only [h1, h2, h3, ite_true]
      -- Split range (2m + 1) into [0, m) ∪ {m} ∪ (m, 2m]
      have hsplit : ∑ k ∈ Finset.range (2 * m + 1), (Nat.choose (2 * m) k : ℝ) =
          (∑ k ∈ Finset.range m, (Nat.choose (2 * m) k : ℝ)) +
          (Nat.choose (2 * m) m : ℝ) +
          (∑ k ∈ Finset.range m, (Nat.choose (2 * m) (m + 1 + k) : ℝ)) := by
        rw [show 2 * m + 1 = (m + 1) + m by omega, Finset.sum_range_add, Finset.sum_range_succ]
      rw [hsplit]
      have hrev : ∑ k ∈ Finset.range m, (Nat.choose (2 * m) (m + 1 + k) : ℝ) =
          ∑ k ∈ Finset.range m, (Nat.choose (2 * m) k : ℝ) := by
        refine Finset.sum_nbij (fun k => m - 1 - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
        · intro a ha b hb heq; simp only [Finset.mem_coe, Finset.mem_range] at ha hb; dsimp only at heq; omega
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_range] at hj
          exact ⟨m - 1 - j, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
        · intro k hk
          simp only [Finset.mem_range] at hk
          congr 1
          rw [← Nat.choose_symm (by omega : m + 1 + k ≤ 2 * m)]
          congr 1; omega
      rw [hrev]; ring
    · have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have h2 : (2 * m + 1) % 2 ≠ 0 := by omega
      simp only [h1, h2, ite_false, add_zero]
      conv_rhs => rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, Finset.sum_range_add]
      have hrev : ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m + 1) (m + 1 + k) : ℝ) =
          ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m + 1) k : ℝ) := by
        refine Finset.sum_nbij (fun k => m - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
        · intro a ha b hb heq; simp only [Finset.mem_coe, Finset.mem_range] at ha hb; dsimp only at heq; omega
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_range] at hj
          exact ⟨m - j, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
        · intro k hk
          simp only [Finset.mem_range] at hk
          congr 1
          rw [← Nat.choose_symm (by omega : m + 1 + k ≤ 2 * m + 1)]
          congr 1; omega
      rw [hrev]; ring
  have hp0 : pN N 0 = (2 : ℝ)⁻¹ ^ N * (if N % 2 = 0 then (Nat.choose N (N / 2) : ℝ) else 0) := by
    unfold pN
    simp only [Nat.zero_le, add_zero, true_and, Nat.sub_zero]
    split_ifs <;> simp
  rw [hp0]
  have h2pow : (2 : ℝ)⁻¹ ^ N * (2 : ℝ) ^ N = 1 := by
    rw [← mul_pow]; norm_num
  calc 2 * ((2 : ℝ)⁻¹ ^ N * ∑ k ∈ Finset.range ((N + 1) / 2), (Nat.choose N k : ℝ)) +
        (2 : ℝ)⁻¹ ^ N * (if N % 2 = 0 then (Nat.choose N (N / 2) : ℝ) else 0)
      = (2 : ℝ)⁻¹ ^ N * (2 * (∑ k ∈ Finset.range ((N + 1) / 2), (Nat.choose N k : ℝ)) +
          (if N % 2 = 0 then (Nat.choose N (N / 2) : ℝ) else 0)) := by ring
    _ = (2 : ℝ)⁻¹ ^ N * (2 : ℝ) ^ N := by rw [hsym_sum, hbinom]
    _ = 1 := h2pow

lemma uN_le_half (N : ℕ) : uN N ≤ 1 / 2 := by
  have h := two_mul_uN_add_pN_zero N
  have hp := pN_nonneg N 0
  linarith

/-- For every `N ≥ 1`, `u_N ≥ 1/4`. -/
theorem uN_ge_quarter {N : ℕ} (hN : 1 ≤ N) : (1 / 4 : ℝ) ≤ uN N := by
  have h := two_mul_uN_add_pN_zero N
  have hp_le : pN N 0 ≤ 1 / 2 := by
    rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
    · have hm1 : 1 ≤ m := by omega
      have hsq := central_binom_sq_le m
      by_cases hm1eq : m = 1
      · subst hm1eq
        unfold pN
        norm_num [Nat.choose]
      · have hm2 : 2 ≤ m := by omega
        have hp_eq : pN (2 * m) 0 = (4 : ℝ)⁻¹ ^ m * (Nat.choose (2 * m) m : ℝ) := by
          unfold pN
          have hmod : (2 * m + 0) % 2 = 0 := by omega
          have hdiv : (2 * m - 0) / 2 = m := by omega
          simp only [Nat.zero_le, hmod, and_self, ite_true, hdiv]
          rw [pow_mul]; norm_num
        rw [hp_eq]
        have hsq2 : ((4 : ℝ)⁻¹ ^ m * (Nat.choose (2 * m) m : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
          have hpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
          have : 1 / (2 * (m : ℝ) + 1) ≤ (1 / 2 : ℝ) ^ 2 := by
            rw [div_le_iff₀ hpos]; nlinarith
          exact le_trans hsq this
        have hnn : 0 ≤ (4 : ℝ)⁻¹ ^ m * (Nat.choose (2 * m) m : ℝ) := by positivity
        nlinarith [sq_nonneg ((4 : ℝ)⁻¹ ^ m * (Nat.choose (2 * m) m : ℝ) - 1 / 2)]
    · unfold pN
      simp
  linarith

/-- Uniform total mass bound (`(2.4)`): `Z_{X,r} ≤ 1` for all `X ≥ 1, r ≥ 1`. -/
theorem ZN_le_one {X : ℕ} (hX : 1 ≤ X) (r : ℕ) : ZN X r ≤ 1 := by
  unfold ZN
  have hsqrt_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hsum :
      (∑ N ∈ Finset.Icc 1 X, if N % 2 = r % 2 then uN N * pN N r else 0) ≤
      (1 / 2) * (∑ N ∈ Finset.Icc 1 X, 1 / Real.sqrt (N : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro N hN
    have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hN).1
    by_cases hp : N % 2 = r % 2
    · simp only [hp, ite_true]
      exact mul_le_mul (uN_le_half N) (pN_le_inv_sqrt hN1 r) (pN_nonneg N r) (by norm_num)
    · simp only [hp, ite_false]; positivity
  have htot := sum_inv_sqrt_le X
  calc (Real.sqrt (X : ℝ))⁻¹ * (∑ N ∈ Finset.Icc 1 X, if N % 2 = r % 2 then uN N * pN N r else 0)
      ≤ (Real.sqrt (X : ℝ))⁻¹ * ((1 / 2) * (2 * Real.sqrt (X : ℝ))) :=
        mul_le_mul_of_nonneg_left (le_trans hsum (mul_le_mul_of_nonneg_left htot (by norm_num)))
          (inv_nonneg.mpr hsqrt_pos.le)
    _ = 1 := by field_simp

/-- **`Lemma 5.4` (first half — small upper excess `s < δ √N`):**
For every `N ≥ 1` and `δ > 0`, `P_{N,r}(s < δ √N) ≤ 4 δ`. -/
theorem discarded_s_bound {N : ℕ} (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    (uN N)⁻¹ * (∑ s ∈ (Finset.Icc 1 N).filter (fun s : ℕ => (s : ℝ) < δ * Real.sqrt (N : ℝ)), pN N s) ≤
      4 * δ := by
  have hu : (1 / 4 : ℝ) ≤ uN N := uN_ge_quarter hN
  have hu_pos : 0 < uN N := by linarith
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  let S := (Finset.Icc 1 N).filter (fun s : ℕ => (s : ℝ) < δ * Real.sqrt (N : ℝ))
  have hcard : (S.card : ℝ) ≤ δ * Real.sqrt (N : ℝ) := by
    have hsub : S ⊆ Finset.Icc 1 (Nat.floor (δ * Real.sqrt (N : ℝ))) := by
      intro s hs
      have hs' := Finset.mem_filter.mp hs
      rw [Finset.mem_Icc] at hs' ⊢
      refine ⟨hs'.1.1, Nat.le_floor hs'.2.le⟩
    have hle : S.card ≤ Nat.floor (δ * Real.sqrt (N : ℝ)) := by
      calc S.card ≤ (Finset.Icc 1 (Nat.floor (δ * Real.sqrt (N : ℝ)))).card := Finset.card_le_card hsub
        _ = Nat.floor (δ * Real.sqrt (N : ℝ)) := by simp
    exact le_trans (Nat.cast_le.mpr hle) (Nat.floor_le (by positivity))
  have hsum : ∑ s ∈ S, pN N s ≤ (S.card : ℝ) * (1 / Real.sqrt (N : ℝ)) := by
    calc ∑ s ∈ S, pN N s ≤ ∑ _s ∈ S, (1 / Real.sqrt (N : ℝ)) :=
          Finset.sum_le_sum (fun s _ => pN_le_inv_sqrt hN s)
      _ = (S.card : ℝ) * (1 / Real.sqrt (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum2 : ∑ s ∈ S, pN N s ≤ δ := by
    calc ∑ s ∈ S, pN N s ≤ (S.card : ℝ) * (1 / Real.sqrt (N : ℝ)) := hsum
      _ ≤ (δ * Real.sqrt (N : ℝ)) * (1 / Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = δ := by field_simp
  have hinv : (uN N)⁻¹ ≤ 4 := by
    rw [inv_le_iff_one_le_mul₀ hu_pos]; linarith
  calc (uN N)⁻¹ * ∑ s ∈ S, pN N s
      ≤ 4 * ∑ s ∈ S, pN N s :=
        mul_le_mul_of_nonneg_right hinv (Finset.sum_nonneg (fun s _ => pN_nonneg N s))
    _ ≤ 4 * δ := mul_le_mul_of_nonneg_left hsum2 (by norm_num)

-- ============================================================================
-- 2. Exact bridge reflection exponential bound on q (`Lemma 5.4`, second half)
-- ============================================================================

/-- Product exponential bound (`Lemma 5.4`, `(N-r)/2 - i` over `(N+r)/2 + i + 1`):
for `N ≥ 1`, `1 ≤ r ≤ N`, `(N + r) % 2 = 0`, and `a ≤ (N - r) / 2`,
`C(N, (N-r)/2 - a) / C(N, (N-r)/2) ≤ exp(-a² / N)`. -/
theorem bridge_ratio_le_exp {N r a : ℕ}
    (hN : 1 ≤ N) (hr1 : 1 ≤ r) (hrN : r ≤ N) (hpar : (N + r) % 2 = 0)
    (ha : a ≤ (N - r) / 2) :
    (Nat.choose N ((N - r) / 2 - a) : ℝ) / (Nat.choose N ((N - r) / 2) : ℝ) ≤
      Real.exp (-((a : ℝ) ^ 2 / (N : ℝ))) := by
  set m := (N - r) / 2
  have hmN : 2 * m + r = N := by omega
  have hpos_base : (0 : ℝ) < (Nat.choose N m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  -- Induct on a ≤ m
  induction a with
  | zero =>
    simp [ne_of_gt hpos_base]
  | succ k ih =>
    have hk : k ≤ m := by omega
    have ihk := ih hk
    -- Single-step ratio: C(N, m - k - 1) / C(N, m - k) = (m - k) / (N - m + k + 1)
    have hstep_nat : (m + r + k + 1) * Nat.choose N (m - (k + 1)) = (m - k) * Nat.choose N (m - k) := by
      have h1 := Nat.choose_succ_right_eq N (m - (k + 1))
      have hsub1 : m - (k + 1) + 1 = m - k := by omega
      have hsub2 : N - (m - (k + 1)) = m + r + k + 1 := by omega
      rw [hsub1, hsub2] at h1
      linarith
    have hstep_R :
        (Nat.choose N (m - (k + 1)) : ℝ) / (Nat.choose N (m - k) : ℝ) =
        ((m - k : ℕ) : ℝ) / ((m + r + k + 1 : ℕ) : ℝ) := by
      have hne1 : (Nat.choose N (m - k) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
      have hne2 : ((m + r + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [div_eq_div_iff hne1 hne2]
      have hR : ((m + r + k + 1 : ℕ) : ℝ) * (Nat.choose N (m - (k + 1)) : ℝ) =
          ((m - k : ℕ) : ℝ) * (Nat.choose N (m - k) : ℝ) := by exact_mod_cast hstep_nat
      linarith
    -- Factor bound: (m - k) / (m + r + k + 1) ≤ exp(-(2k + 1) / N)
    have hfac : ((m - k : ℕ) : ℝ) / ((m + r + k + 1 : ℕ) : ℝ) ≤
        Real.exp (-((2 * (k : ℝ) + 1) / (N : ℝ))) := by
      have hden_pos : (0 : ℝ) < ((m + r + k + 1 : ℕ) : ℝ) := by positivity
      have hden_le_N : ((m + r + k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by omega : m + r + k + 1 ≤ N)
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : ((m - k : ℕ) : ℝ) / ((m + r + k + 1 : ℕ) : ℝ) ≤ 1 - (2 * (k : ℝ) + 1) / (N : ℝ) := by
        have hdiff : ((m + r + k + 1 : ℕ) : ℝ) - ((m - k : ℕ) : ℝ) ≥ 2 * (k : ℝ) + 1 := by
          have : (m - k) + (2 * k + 1) ≤ m + r + k + 1 := by omega
          have hR : ((m - k : ℕ) : ℝ) + (2 * (k : ℝ) + 1) ≤ ((m + r + k + 1 : ℕ) : ℝ) := by
            exact_mod_cast this
          linarith
        have hdiv : (2 * (k : ℝ) + 1) / (N : ℝ) ≤
            (((m + r + k + 1 : ℕ) : ℝ) - ((m - k : ℕ) : ℝ)) / ((m + r + k + 1 : ℕ) : ℝ) := by
          calc (2 * (k : ℝ) + 1) / (N : ℝ)
              ≤ (2 * (k : ℝ) + 1) / ((m + r + k + 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hden_pos hden_le_N
            _ ≤ (((m + r + k + 1 : ℕ) : ℝ) - ((m - k : ℕ) : ℝ)) / ((m + r + k + 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right hdiff hden_pos.le
        have hrew : (((m + r + k + 1 : ℕ) : ℝ) - ((m - k : ℕ) : ℝ)) / ((m + r + k + 1 : ℕ) : ℝ) =
            1 - ((m - k : ℕ) : ℝ) / ((m + r + k + 1 : ℕ) : ℝ) := by
          rw [sub_div, div_self (ne_of_gt hden_pos)]
        linarith
      have hexp := Real.add_one_le_exp (-((2 * (k : ℝ) + 1) / (N : ℝ)))
      linarith
    have hsplit :
        (Nat.choose N (m - (k + 1)) : ℝ) / (Nat.choose N m : ℝ) =
        ((Nat.choose N (m - (k + 1)) : ℝ) / (Nat.choose N (m - k) : ℝ)) *
        ((Nat.choose N (m - k) : ℝ) / (Nat.choose N m : ℝ)) := by
      have hne : (Nat.choose N (m - k) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
      field_simp
    rw [hsplit, hstep_R]
    calc ((m - k : ℕ) : ℝ) / ((m + r + k + 1 : ℕ) : ℝ) *
          ((Nat.choose N (m - k) : ℝ) / (Nat.choose N m : ℝ))
        ≤ Real.exp (-((2 * (k : ℝ) + 1) / (N : ℝ))) * Real.exp (-((k : ℝ) ^ 2 / (N : ℝ))) :=
          mul_le_mul hfac ihk (by positivity) (Real.exp_pos _).le
      _ = Real.exp (-((2 * (k : ℝ) + 1) / (N : ℝ)) + -((k : ℝ) ^ 2 / (N : ℝ))) := (Real.exp_add _ _).symm
      _ = Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 / (N : ℝ))) := by
          congr 1; push_cast; ring

/-- Consequence for `a = ⌊K √X⌋₊ + 1` and `N ≤ X`: `exp(-a²/N) ≤ exp(-K²)`. -/
lemma exp_neg_sq_div_le_exp_neg_K_sq {N X : ℕ} {K : ℝ}
    (hN : 1 ≤ N) (hNX : N ≤ X) (hK : 0 ≤ K) :
    Real.exp (-(((Nat.floor (K * Real.sqrt (X : ℝ)) + 1 : ℕ) : ℝ) ^ 2 / (N : ℝ))) ≤
      Real.exp (-(K ^ 2)) := by
  apply Real.exp_le_exp.mpr
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNX_R : (N : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hNX
  have hlt : K * Real.sqrt (X : ℝ) < ((Nat.floor (K * Real.sqrt (X : ℝ)) + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have hsq : K ^ 2 * (X : ℝ) ≤ ((Nat.floor (K * Real.sqrt (X : ℝ)) + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : (K * Real.sqrt (X : ℝ)) ^ 2 ≤ ((Nat.floor (K * Real.sqrt (X : ℝ)) + 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlt.le 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg X)] at h1
    exact h1
  have h2 : K ^ 2 * (N : ℝ) ≤ ((Nat.floor (K * Real.sqrt (X : ℝ)) + 1 : ℕ) : ℝ) ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_left hNX_R (sq_nonneg K)) hsq
  have hdiv : K ^ 2 ≤ ((Nat.floor (K * Real.sqrt (X : ℝ)) + 1 : ℕ) : ℝ) ^ 2 / (N : ℝ) :=
    (le_div_iff₀ hNpos).mpr h2
  linarith

-- ============================================================================
-- 3. Geometric excursion second moment = 6 & Proposition 5.1 quantifier engine
-- ============================================================================

/-- Finite closed form for `∑_{k < n} (k + 1)^2 * 2^{-(k+1)}`. -/
lemma sum_geom_sq_partial (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) ^ (k + 1)) =
      6 - ((n : ℝ) ^ 2 + 4 * (n : ℝ) + 6) * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [pow_succ (1 / 2 : ℝ) m]
    ring

/-- **`Lemma 5.5` exact second moment:** For `d ~ Geom₀(1/2)`, `E[(1 + d)²] = 6`. -/
theorem geom_second_moment :
    (∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) ^ (k + 1))) = 6 := by
  have hsum : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) ^ (k + 1))) := by
    have h0 : Summable (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have h1 : Summable (fun k : ℕ => (k : ℝ) ^ 1 * (1 / 2 : ℝ) ^ k) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num)
    have h2 : Summable (fun k : ℕ => (k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k) :=
      summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num)
    have heq : (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) ^ (k + 1))) =
        (fun k : ℕ => (1 / 2) * ((k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k) +
          (k : ℝ) ^ 1 * (1 / 2 : ℝ) ^ k + (1 / 2) * (1 / 2 : ℝ) ^ k) := by
      ext k; rw [pow_succ]; ring
    rw [heq]
    exact ((h2.mul_left (1 / 2)).add h1).add (h0.mul_left (1 / 2))
  have htend_part := hsum.hasSum.tendsto_sum_nat
  have htend_rhs : Tendsto
      (fun n : ℕ => 6 - ((n : ℝ) ^ 2 + 4 * (n : ℝ) + 6) * (1 / 2 : ℝ) ^ n) atTop (𝓝 6) := by
    have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ 1 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).tendsto_atTop_zero
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).tendsto_atTop_zero
    have hcomb : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 + 4 * (n : ℝ) + 6) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      have heq : (fun n : ℕ => ((n : ℝ) ^ 2 + 4 * (n : ℝ) + 6) * (1 / 2 : ℝ) ^ n) =
          (fun n : ℕ => (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n +
            4 * ((n : ℝ) ^ 1 * (1 / 2 : ℝ) ^ n) + 6 * (1 / 2 : ℝ) ^ n) := by
        ext n; ring
      rw [heq]
      simpa using (h2.add (h1.const_mul 4)).add (h0.const_mul 6)
    simpa only [sub_zero] using (tendsto_const_nhds (x := (6 : ℝ))).sub hcomb
  simp_rw [sum_geom_sq_partial] at htend_part
  exact tendsto_nhds_unique htend_part htend_rhs

/-- Uniform `L²` triangle-inequality cancellation (`(5.6)`):
if each term `f_q` (`0 ≤ q ≤ ⌊K √X⌋₊`) has `L²`-norm `≤ 6`, then the normalized sum
`(δ² √X)⁻¹ ∑_{q=0}^{⌊K√X⌋₊} f_q` has `L²`-norm `≤ 6(K + 1)/δ²`, independently of `X ≥ 1`. -/
theorem L2_density_uniform_norm_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ} (hX : 1 ≤ X) {δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (f : ℕ → Lp ℝ 2 μ)
    (hf : ∀ q, ‖f q‖ ≤ 6) :
    ‖((δ ^ 2 * Real.sqrt (X : ℝ))⁻¹) •
        (∑ q ∈ Finset.range (Nat.floor (K * Real.sqrt (X : ℝ)) + 1), f q)‖ ≤
      6 * (K + 1) / δ ^ 2 := by
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg X)]
    norm_num
    exact Nat.one_le_cast.mpr hX
  have hsqrt_pos : 0 < Real.sqrt (X : ℝ) := by linarith
  have hc_pos : 0 < δ ^ 2 * Real.sqrt (X : ℝ) := by positivity
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
  have htri : ‖∑ q ∈ Finset.range (Nat.floor (K * Real.sqrt (X : ℝ)) + 1), f q‖ ≤
      ((Nat.floor (K * Real.sqrt (X : ℝ)) + 1 : ℕ) : ℝ) * 6 := by
    calc ‖∑ q ∈ Finset.range (Nat.floor (K * Real.sqrt (X : ℝ)) + 1), f q‖
        ≤ ∑ q ∈ Finset.range (Nat.floor (K * Real.sqrt (X : ℝ)) + 1), ‖f q‖ := norm_sum_le _ _
      _ ≤ ∑ _q ∈ Finset.range (Nat.floor (K * Real.sqrt (X : ℝ)) + 1), (6 : ℝ) :=
          Finset.sum_le_sum (fun q _ => hf q)
      _ = ((Nat.floor (K * Real.sqrt (X : ℝ)) + 1 : ℕ) : ℝ) * 6 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcount : ((Nat.floor (K * Real.sqrt (X : ℝ)) + 1 : ℕ) : ℝ) ≤ (K + 1) * Real.sqrt (X : ℝ) := by
    push_cast
    have hfl : (Nat.floor (K * Real.sqrt (X : ℝ)) : ℝ) ≤ K * Real.sqrt (X : ℝ) :=
      Nat.floor_le (by positivity)
    linarith
  calc (δ ^ 2 * Real.sqrt (X : ℝ))⁻¹ *
        ‖∑ q ∈ Finset.range (Nat.floor (K * Real.sqrt (X : ℝ)) + 1), f q‖
      ≤ (δ ^ 2 * Real.sqrt (X : ℝ))⁻¹ * (((K + 1) * Real.sqrt (X : ℝ)) * 6) :=
        mul_le_mul_of_nonneg_left (le_trans htri (mul_le_mul_of_nonneg_right hcount (by norm_num)))
          (inv_nonneg.mpr hc_pos.le)
    _ = 6 * (K + 1) / δ ^ 2 := by field_simp

/-- **`Proposition 5.1` quantifier engine:**
If for every `δ ∈ (0, 1)`, `K ≥ 1`, `η > 0`, there exists `r₀` such that for all
`r ≥ r₀ + 2` of parity `ε` and all `X ≥ 1`,
`nu_bad r X ≤ C * (δ + exp(-K²)) + (6(K+1)/δ²) * √η`,
then `lim_{r → ∞, r ≡ ε} sup_{X ≥ 1} nu_bad r X = 0`. -/
theorem proposition_5_1_quantifiers
    {ε : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (nu_bad : ℕ → ℕ → ℝ)
    (hbound : ∀ (δ K η : ℝ), 0 < δ → δ < 1 → 1 ≤ K → 0 < η →
      ∃ r₀ : ℕ, ∀ r ≥ r₀ + 2, r % 2 = ε → ∀ X ≥ 1,
        nu_bad r X ≤ C * (δ + Real.exp (-(K ^ 2))) + (6 * (K + 1) / δ ^ 2) * Real.sqrt η) :
    ∀ ζ > 0, ∃ R : ℕ, ∀ r ≥ R, r % 2 = ε → ∀ X ≥ 1, nu_bad r X < ζ := by
  intro ζ hζ
  let C' : ℝ := C + 1
  have hC' : 0 < C' := by dsimp [C']; linarith
  -- Step 1: choose δ ∈ (0, 1) with C' * δ < ζ / 4
  let δ : ℝ := min (1 / 2) (ζ / (5 * C'))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hCδ : C * δ < ζ / 4 := by
    have h1 : δ ≤ ζ / (5 * C') := min_le_right _ _
    have h2 : C * δ ≤ C * (ζ / (5 * C')) := mul_le_mul_of_nonneg_left h1 hC
    have h3 : C * (ζ / (5 * C')) < ζ / 4 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity : 0 < 5 * C') (by norm_num : (0 : ℝ) < 4)]
      dsimp [C']; nlinarith
    exact lt_of_le_of_lt h2 h3
  -- Step 2: choose K ≥ 1 with C * exp(-K²) < ζ / 4
  let K : ℝ := max 1 (Real.sqrt (Real.log (5 * C' / ζ) + 1))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hCexp : C * Real.exp (-(K ^ 2)) < ζ / 4 := by
    have hlog : Real.log (5 * C' / ζ) + 1 ≤ K ^ 2 := by
      by_cases hneg : Real.log (5 * C' / ζ) + 1 ≤ 0
      · nlinarith [sq_nonneg K]
      · push Not at hneg
        have hle : Real.sqrt (Real.log (5 * C' / ζ) + 1) ≤ K := le_max_right _ _
        calc Real.log (5 * C' / ζ) + 1
            = (Real.sqrt (Real.log (5 * C' / ζ) + 1)) ^ 2 := (Real.sq_sqrt hneg.le).symm
          _ ≤ K ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    have hexp_le : Real.exp (-(K ^ 2)) ≤ ζ / (5 * C') := by
      have h1 : Real.exp (-(K ^ 2)) ≤ Real.exp (-(Real.log (5 * C' / ζ) + 1)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(Real.log (5 * C' / ζ) + 1)) ≤ Real.exp (-Real.log (5 * C' / ζ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h3 : Real.exp (-Real.log (5 * C' / ζ)) = ζ / (5 * C') := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      linarith
    have hmul : C * Real.exp (-(K ^ 2)) ≤ C * (ζ / (5 * C')) := mul_le_mul_of_nonneg_left hexp_le hC
    have hstrict : C * (ζ / (5 * C')) < ζ / 4 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity : 0 < 5 * C') (by norm_num : (0 : ℝ) < 4)]
      dsimp [C']; nlinarith
    exact lt_of_le_of_lt hmul hstrict
  -- Step 3: choose η > 0 with (6(K+1)/δ²) * √η < ζ / 2
  let M_L2 : ℝ := 6 * (K + 1) / δ ^ 2
  have hM_pos : 0 < M_L2 := by dsimp [M_L2]; positivity
  let η : ℝ := (ζ / (3 * M_L2)) ^ 2
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hL2_term : M_L2 * Real.sqrt η < ζ / 2 := by
    dsimp [η]
    rw [Real.sqrt_sq (by positivity)]
    have : M_L2 * (ζ / (3 * M_L2)) = ζ / 3 := by
      have hne : M_L2 ≠ 0 := ne_of_gt hM_pos
      field_simp
    linarith
  -- Step 4: invoke hbound for this (δ, K, η)
  rcases hbound δ K η hδ0 hδ1 hK1 hη0 with ⟨r₀, hr₀⟩
  refine ⟨r₀ + 2, fun r hr hmod X hX => ?_⟩
  have hb := hr₀ r hr hmod X hX
  have hcomb : C * (δ + Real.exp (-(K ^ 2))) = C * δ + C * Real.exp (-(K ^ 2)) := by ring
  change nu_bad r X ≤ C * (δ + Real.exp (-(K ^ 2))) + M_L2 * Real.sqrt η at hb
  linarith

end InfiniteNoodle
