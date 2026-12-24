import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Section 6: Iterated Limits, Fatou / Reverse Fatou, and Bridge Lemmas

This module formalizes:
1. The exact parity geometric series evaluation (`parity_geom_tsum`).
2. The full Section 6 proof of `Proposition 1.3` (`parity_comparison_from_D`):
   dividing the finite parity inequality `S_{j,ε}(X, y) ≤ j * S_{j,1-ε}(X, y)`
   by `√X`, taking `X → ∞` at fixed `y ∈ (0, 1)` (Fatou on the left,
   dominated reverse Fatou on the right), multiplying by `1 - y^2`, and
   sending `y ↑ 1` then `γ ↓ 0`.
3. The exact bridge lemmas deriving the `D_{j,r}(X)` upper and lower limit
   hypotheses from `Proposition 4.1` and `Proposition 5.1` together with
   `Z_{X,r} → c₀`.
-/

open Filter
open scoped Topology

namespace InfiniteNoodle

/-- Exact parity geometric series: for `0 < y < 1`, `R : ℕ`, and `ε < 2`,
the sum of `y^r` over `r ≥ R` with `r % 2 = ε` equals `y^{R₀} / (1 - y^2)`,
where `R₀` is the smallest integer `≥ R` of parity `ε`. -/
lemma parity_geom_tsum {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (R ε : ℕ) (hε : ε < 2) :
    (∑' r : ℕ, if R ≤ r ∧ r % 2 = ε then y ^ r else 0) =
      y ^ (if R % 2 = ε then R else R + 1) * (1 - y ^ 2)⁻¹ := by
  let R₀ : ℕ := if R % 2 = ε then R else R + 1
  let f : ℕ → ℕ := fun k => R₀ + 2 * k
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp [f] at hab
    omega
  have hstep1 :
      (∑' k : ℕ, (if R ≤ f k ∧ f k % 2 = ε then y ^ (f k) else 0)) =
      (∑' r : ℕ, if R ≤ r ∧ r % 2 = ε then y ^ r else 0) := by
    refine Function.Injective.tsum_eq hf_inj (f := fun r => if R ≤ r ∧ r % 2 = ε then y ^ r else 0) ?_
    intro r hr
    by_contra hnot
    apply hr
    by_cases hcond : R ≤ r ∧ r % 2 = ε
    · exfalso
      apply hnot
      have hge : R₀ ≤ r := by
        dsimp [R₀]; split_ifs with h <;> omega
      have hmod0 : R₀ % 2 = ε := by
        dsimp [R₀]; split_ifs with h <;> omega
      refine ⟨(r - R₀) / 2, ?_⟩
      dsimp [f]
      omega
    · simp [hcond]
  rw [← hstep1]
  have hsimp : ∀ k : ℕ, (if R ≤ f k ∧ f k % 2 = ε then y ^ (f k) else 0) = y ^ R₀ * (y ^ 2) ^ k := by
    intro k
    have hcond : R ≤ f k ∧ f k % 2 = ε := by
      dsimp [f, R₀]; split_ifs with h <;> constructor <;> omega
    simp only [hcond, and_self, ite_true, f]
    rw [pow_add, pow_mul]
  simp_rw [hsimp]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by nlinarith)]

/-- Summability of the parity-filtered geometric series. -/
lemma summable_parity_geom {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (R ε : ℕ) :
    Summable (fun r : ℕ => if R ≤ r ∧ r % 2 = ε then y ^ r else 0) := by
  refine Summable.of_nonneg_of_le (fun r => by by_cases h : R ≤ r ∧ r % 2 = ε <;> simp [h]; positivity)
    (fun r => by by_cases h : R ≤ r ∧ r % 2 = ε <;> simp [h]; positivity)
    (summable_geometric_of_lt_one hy0.le hy1)

/-- Summability of the polynomial-weighted geometric majorant `C * r^j * y^r`. -/
lemma summable_poly_geom {y C : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (j : ℕ) :
    Summable (fun r : ℕ => C * (r : ℝ) ^ j * y ^ r) := by
  have hbase : Summable (fun r : ℕ => (r : ℝ) ^ j * y ^ r) :=
    summable_pow_mul_geometric_of_norm_lt_one j (by rwa [Real.norm_of_nonneg hy0.le])
  simpa [mul_assoc] using hbase.mul_left C

/-- Helper: finite-set simultaneous eventually-true extraction on `atTop`. -/
lemma eventually_forall_mem_finset {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop)
    (hP : ∀ i ∈ s, ∀ᶠ X in atTop, P i X) :
    ∀ᶠ X in atTop, ∀ i ∈ s, P i X := by
  induction s using Finset.cons_induction with
  | empty =>
    exact Eventually.of_forall (fun _ _ hi => (Finset.notMem_empty _ hi).elim)
  | cons a s ha ih =>
    have haP : ∀ᶠ X in atTop, P a X := hP a (Finset.mem_cons_self a s)
    have hsP : ∀ᶠ X in atTop, ∀ i ∈ s, P i X :=
      ih (fun i hi => hP i (Finset.mem_cons_of_mem hi))
    filter_upwards [haP, hsP] with X hXa hXs i hi
    rcases Finset.mem_cons.mp hi with rfl | his
    · exact hXa
    · exact hXs i his

/-- **Section 6 (`Proposition 1.3` — Iterated Limits Theorem).**
From:
- nonnegativity and uniform polynomial domination `0 ≤ D r X ≤ C * r^j`,
- the finite parity inequality at every `X ≥ 1` and `y ∈ (0, 1)`,
- the fixed-`r` upper bound `limsup_X D r X ≤ c₀ * C(h, j)` on parity `1 - ε`,
- the large-`r` lower bound `liminf_r liminf_X D r X ≥ c₀ * C(m, j)` on parity `ε`,
it follows unconditionally that `Nat.choose m j ≤ j * Nat.choose h j`. -/
theorem parity_comparison_from_D
    {j ε m h : ℕ} (hε : ε < 2)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (D : ℕ → ℕ → ℝ)
    (hnonneg : ∀ r X, 0 ≤ D r X)
    (hdom : ∃ C : ℝ, 0 ≤ C ∧ ∀ r X, D r X ≤ C * (r : ℝ) ^ j)
    (hparity : ∀ (X : ℕ) (y : ℝ), 1 ≤ X → 0 < y → y < 1 →
      (∑' r : ℕ, if 1 ≤ r ∧ r % 2 = ε then y ^ r * D r X else 0) ≤
      (j : ℝ) * (∑' r : ℕ, if 1 ≤ r ∧ r % 2 = 1 - ε then y ^ r * D r X else 0))
    (hupper : ∀ r : ℕ, 1 ≤ r → r % 2 = 1 - ε →
      ∀ δ > 0, ∀ᶠ X in atTop, D r X ≤ c₀ * (Nat.choose h j : ℝ) + δ)
    (hlower : ∀ γ > 0, ∃ R : ℕ, ∀ r ≥ R, r % 2 = ε →
      ∀ᶠ X in atTop, c₀ * (Nat.choose m j : ℝ) - γ ≤ D r X) :
    Nat.choose m j ≤ j * Nat.choose h j := by
  rcases hdom with ⟨C, hC0, hCdom⟩
  have hmain : ∀ γ > 0,
      c₀ * (Nat.choose m j : ℝ) - γ ≤ (j : ℝ) * (c₀ * (Nat.choose h j : ℝ) + γ) := by
    intro γ hγ
    rcases hlower γ hγ with ⟨R_raw, hR_raw⟩
    let R : ℕ := max 1 R_raw
    have hR1 : 1 ≤ R := le_max_left 1 R_raw
    have hR_low : ∀ r ≥ R, r % 2 = ε → ∀ᶠ X in atTop, c₀ * (Nat.choose m j : ℝ) - γ ≤ D r X :=
      fun r hr hmod => hR_raw r (le_trans (le_max_right 1 R_raw) hr) hmod
    let R₀ : ℕ := if R % 2 = ε then R else R + 1
    let r₁ : ℕ := if 1 % 2 = 1 - ε then 1 else 1 + 1
    have hy_ineq : ∀ y : ℝ, 0 < y → y < 1 →
        (c₀ * (Nat.choose m j : ℝ) - γ) * y ^ R₀ ≤
          (j : ℝ) * (c₀ * (Nat.choose h j : ℝ) + γ) * y ^ r₁ := by
      intro y hy0 hy1
      have h1my2_pos : 0 < 1 - y ^ 2 := by nlinarith
      have hMaj_sum : Summable (fun r : ℕ => C * (r : ℝ) ^ j * y ^ r) :=
        summable_poly_geom hy0 hy1 j
      have hSum_side : ∀ (σ X : ℕ),
          Summable (fun r : ℕ => if 1 ≤ r ∧ r % 2 = σ then y ^ r * D r X else 0) := by
        intro σ X
        refine Summable.of_nonneg_of_le
          (fun r => by
            by_cases hc : 1 ≤ r ∧ r % 2 = σ
            · simp only [hc, and_self, ite_true]; exact mul_nonneg (pow_nonneg hy0.le r) (hnonneg r X)
            · simp only [hc, ite_false, le_rfl])
          (fun r => by
            by_cases hc : 1 ≤ r ∧ r % 2 = σ
            · simp only [hc, and_self, ite_true]
              calc y ^ r * D r X ≤ y ^ r * (C * (r : ℝ) ^ j) :=
                    mul_le_mul_of_nonneg_left (hCdom r X) (pow_nonneg hy0.le r)
                _ = C * (r : ℝ) ^ j * y ^ r := by ring
            · simp only [hc, ite_false]; positivity)
          hMaj_sum
      have hSum_tail : ∀ K : ℕ, Summable (fun r : ℕ => if K ≤ r then C * (r : ℝ) ^ j * y ^ r else 0) := by
        intro K
        refine Summable.of_nonneg_of_le
          (fun r => by by_cases hc : K ≤ r <;> simp [hc]; positivity)
          (fun r => by by_cases hc : K ≤ r <;> simp [hc]; positivity)
          hMaj_sum
      have hMK : ∀ (M K : ℕ),
          (c₀ * (Nat.choose m j : ℝ) - γ) *
            (∑ r ∈ Finset.range M, if R ≤ r ∧ r % 2 = ε then y ^ r else 0) ≤
          (j : ℝ) * (c₀ * (Nat.choose h j : ℝ) + γ) *
            (∑' r : ℕ, if 1 ≤ r ∧ r % 2 = 1 - ε then y ^ r else 0) +
          (j : ℝ) * (∑' r : ℕ, if K ≤ r then C * (r : ℝ) ^ j * y ^ r else 0) := by
        intro M K
        let sL : Finset ℕ := (Finset.range M).filter (fun r => R ≤ r ∧ r % 2 = ε)
        let sR : Finset ℕ := (Finset.range K).filter (fun r => 1 ≤ r ∧ r % 2 = 1 - ε)
        have hevL : ∀ᶠ X in atTop, ∀ r ∈ sL, c₀ * (Nat.choose m j : ℝ) - γ ≤ D r X := by
          apply eventually_forall_mem_finset
          intro r hr
          have hr' := (Finset.mem_filter.mp hr).2
          exact hR_low r hr'.1 hr'.2
        have hevR : ∀ᶠ X in atTop, ∀ r ∈ sR, D r X ≤ c₀ * (Nat.choose h j : ℝ) + γ := by
          apply eventually_forall_mem_finset
          intro r hr
          have hr' := (Finset.mem_filter.mp hr).2
          exact hupper r hr'.1 hr'.2 γ hγ
        rcases ((eventually_ge_atTop 1).and (hevL.and hevR)).exists with ⟨X, hX1, hXL, hXR⟩
        have hLHS_ge :
            (c₀ * (Nat.choose m j : ℝ) - γ) *
              (∑ r ∈ Finset.range M, if R ≤ r ∧ r % 2 = ε then y ^ r else 0) ≤
            (∑' r : ℕ, if 1 ≤ r ∧ r % 2 = ε then y ^ r * D r X else 0) := by
          calc (c₀ * (Nat.choose m j : ℝ) - γ) *
                (∑ r ∈ Finset.range M, if R ≤ r ∧ r % 2 = ε then y ^ r else 0)
              = ∑ r ∈ Finset.range M,
                  (c₀ * (Nat.choose m j : ℝ) - γ) * (if R ≤ r ∧ r % 2 = ε then y ^ r else 0) := by
                rw [Finset.mul_sum]
            _ ≤ ∑ r ∈ Finset.range M, (if 1 ≤ r ∧ r % 2 = ε then y ^ r * D r X else 0) := by
                apply Finset.sum_le_sum
                intro r hrM
                by_cases hcond : R ≤ r ∧ r % 2 = ε
                · have h1r : 1 ≤ r ∧ r % 2 = ε := ⟨le_trans hR1 hcond.1, hcond.2⟩
                  simp only [hcond, h1r, and_self, ite_true]
                  have hD := hXL r (Finset.mem_filter.mpr ⟨hrM, hcond⟩)
                  nlinarith [pow_nonneg hy0.le r]
                · simp only [hcond, ite_false, mul_zero]
                  by_cases h1r : 1 ≤ r ∧ r % 2 = ε
                  · simp only [h1r, and_self, ite_true]; exact mul_nonneg (pow_nonneg hy0.le r) (hnonneg r X)
                  · simp only [h1r, ite_false, le_rfl]
            _ ≤ ∑' r : ℕ, if 1 ≤ r ∧ r % 2 = ε then y ^ r * D r X else 0 :=
                (hSum_side ε X).sum_le_tsum (Finset.range M) (fun r _ => by
                  by_cases h1r : 1 ≤ r ∧ r % 2 = ε
                  · simp only [h1r, and_self, ite_true]; exact mul_nonneg (pow_nonneg hy0.le r) (hnonneg r X)
                  · simp only [h1r, ite_false, le_rfl])
        have hRHS_le :
            (∑' r : ℕ, if 1 ≤ r ∧ r % 2 = 1 - ε then y ^ r * D r X else 0) ≤
            (c₀ * (Nat.choose h j : ℝ) + γ) *
              (∑' r : ℕ, if 1 ≤ r ∧ r % 2 = 1 - ε then y ^ r else 0) +
            (∑' r : ℕ, if K ≤ r then C * (r : ℝ) ^ j * y ^ r else 0) := by
          have hsum_geom := summable_parity_geom hy0 hy1 1 (1 - ε)
          have hsum_t := hSum_tail K
          have hsum_comb := (hsum_geom.mul_left (c₀ * (Nat.choose h j : ℝ) + γ)).add hsum_t
          rw [← tsum_mul_left, ← (hsum_geom.mul_left _).tsum_add hsum_t]
          refine (hSum_side (1 - ε) X).tsum_le_tsum ?_ hsum_comb
          intro r
          by_cases hKr : K ≤ r
          · simp only [hKr, ite_true]
            have hfirst : 0 ≤ (c₀ * (Nat.choose h j : ℝ) + γ) *
                (if 1 ≤ r ∧ r % 2 = 1 - ε then y ^ r else 0) := by
              apply mul_nonneg
              · positivity
              · by_cases h1r : 1 ≤ r ∧ r % 2 = 1 - ε <;> simp [h1r]; positivity
            have hmaj0 : 0 ≤ C * (r : ℝ) ^ j * y ^ r := by positivity
            by_cases h1r : 1 ≤ r ∧ r % 2 = 1 - ε
            · simp only [h1r, and_self, ite_true] at hfirst ⊢
              have hle : y ^ r * D r X ≤ C * (r : ℝ) ^ j * y ^ r := by
                calc y ^ r * D r X ≤ y ^ r * (C * (r : ℝ) ^ j) :=
                      mul_le_mul_of_nonneg_left (hCdom r X) (pow_nonneg hy0.le r)
                  _ = C * (r : ℝ) ^ j * y ^ r := by ring
              linarith
            · simp only [h1r, ite_false] at hfirst ⊢
              linarith
          · simp only [hKr, ite_false, add_zero]
            have hrlt : r < K := Nat.lt_of_not_ge hKr
            by_cases hcond : 1 ≤ r ∧ r % 2 = 1 - ε
            · simp only [hcond, and_self, ite_true]
              have hD := hXR r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrlt, hcond⟩)
              nlinarith [pow_nonneg hy0.le r]
            · simp only [hcond, ite_false, mul_zero, le_rfl]
        have hp := hparity X y hX1 hy0 hy1
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        calc (c₀ * (Nat.choose m j : ℝ) - γ) *
              (∑ r ∈ Finset.range M, if R ≤ r ∧ r % 2 = ε then y ^ r else 0)
            ≤ (∑' r : ℕ, if 1 ≤ r ∧ r % 2 = ε then y ^ r * D r X else 0) := hLHS_ge
          _ ≤ (j : ℝ) * (∑' r : ℕ, if 1 ≤ r ∧ r % 2 = 1 - ε then y ^ r * D r X else 0) := hp
          _ ≤ (j : ℝ) * ((c₀ * (Nat.choose h j : ℝ) + γ) *
                (∑' r : ℕ, if 1 ≤ r ∧ r % 2 = 1 - ε then y ^ r else 0) +
              (∑' r : ℕ, if K ≤ r then C * (r : ℝ) ^ j * y ^ r else 0)) :=
              mul_le_mul_of_nonneg_left hRHS_le hj0
          _ = (j : ℝ) * (c₀ * (Nat.choose h j : ℝ) + γ) *
                (∑' r : ℕ, if 1 ≤ r ∧ r % 2 = 1 - ε then y ^ r else 0) +
              (j : ℝ) * (∑' r : ℕ, if K ≤ r then C * (r : ℝ) ^ j * y ^ r else 0) := by ring
      have hM : ∀ M : ℕ,
          (c₀ * (Nat.choose m j : ℝ) - γ) *
            (∑ r ∈ Finset.range M, if R ≤ r ∧ r % 2 = ε then y ^ r else 0) ≤
          (j : ℝ) * (c₀ * (Nat.choose h j : ℝ) + γ) *
            (∑' r : ℕ, if 1 ≤ r ∧ r % 2 = 1 - ε then y ^ r else 0) := by
        intro M
        have htail_eq : ∀ K : ℕ,
            (∑' r : ℕ, if K ≤ r then C * (r : ℝ) ^ j * y ^ r else 0) =
            (∑' r : ℕ, C * (r : ℝ) ^ j * y ^ r) -
              (∑ r ∈ Finset.range K, C * (r : ℝ) ^ j * y ^ r) := by
          intro K
          have hsum_head : Summable (fun r : ℕ => if r < K then C * (r : ℝ) ^ j * y ^ r else 0) :=
            Summable.of_nonneg_of_le
              (fun r => by by_cases hc : r < K <;> simp [hc]; positivity)
              (fun r => by by_cases hc : r < K <;> simp [hc]; positivity)
              hMaj_sum
          have hsum_t := hSum_tail K
          have hsplit : (∑' r : ℕ, C * (r : ℝ) ^ j * y ^ r) =
              (∑' r : ℕ, if r < K then C * (r : ℝ) ^ j * y ^ r else 0) +
              (∑' r : ℕ, if K ≤ r then C * (r : ℝ) ^ j * y ^ r else 0) := by
            rw [← hsum_head.tsum_add hsum_t]
            congr 1; ext r
            by_cases hKr : r < K
            · have hnot : ¬ (K ≤ r) := not_le.mpr hKr
              simp [hKr, hnot]
            · have hge : K ≤ r := not_lt.mp hKr
              simp [hKr, hge]
          have hhead : (∑' r : ℕ, if r < K then C * (r : ℝ) ^ j * y ^ r else 0) =
              ∑ r ∈ Finset.range K, C * (r : ℝ) ^ j * y ^ r := by
            rw [tsum_eq_sum (s := Finset.range K)]
            · apply Finset.sum_congr rfl
              intro r hr; simp [Finset.mem_range.mp hr]
            · intro r hr; simp [Finset.mem_range.not.mp hr]
          linarith
        have htail_tendsto : Tendsto
            (fun K : ℕ => ∑' r : ℕ, if K ≤ r then C * (r : ℝ) ^ j * y ^ r else 0) atTop (𝓝 0) := by
          simp_rw [htail_eq]
          have hhs : Tendsto (fun K : ℕ => ∑ r ∈ Finset.range K, C * (r : ℝ) ^ j * y ^ r)
              atTop (𝓝 (∑' r : ℕ, C * (r : ℝ) ^ j * y ^ r)) :=
            hMaj_sum.hasSum.tendsto_sum_nat
          simpa only [sub_self] using
            (tendsto_const_nhds (x := ∑' r : ℕ, C * (r : ℝ) ^ j * y ^ r)).sub hhs
        have hrhs_tendsto : Tendsto
            (fun K : ℕ =>
              (j : ℝ) * (c₀ * (Nat.choose h j : ℝ) + γ) *
                (∑' r : ℕ, if 1 ≤ r ∧ r % 2 = 1 - ε then y ^ r else 0) +
              (j : ℝ) * (∑' r : ℕ, if K ≤ r then C * (r : ℝ) ^ j * y ^ r else 0))
            atTop
            (𝓝 ((j : ℝ) * (c₀ * (Nat.choose h j : ℝ) + γ) *
              (∑' r : ℕ, if 1 ≤ r ∧ r % 2 = 1 - ε then y ^ r else 0))) := by
          simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (htail_tendsto.const_mul (j : ℝ))
        exact ge_of_tendsto hrhs_tendsto (Eventually.of_forall (fun K => hMK M K))
      have hgeom_ineq :
          (c₀ * (Nat.choose m j : ℝ) - γ) *
            (∑' r : ℕ, if R ≤ r ∧ r % 2 = ε then y ^ r else 0) ≤
          (j : ℝ) * (c₀ * (Nat.choose h j : ℝ) + γ) *
            (∑' r : ℕ, if 1 ≤ r ∧ r % 2 = 1 - ε then y ^ r else 0) := by
        have hsumL := summable_parity_geom hy0 hy1 R ε
        have hlhs_tendsto : Tendsto
            (fun M : ℕ => (c₀ * (Nat.choose m j : ℝ) - γ) *
              (∑ r ∈ Finset.range M, if R ≤ r ∧ r % 2 = ε then y ^ r else 0))
            atTop
            (𝓝 ((c₀ * (Nat.choose m j : ℝ) - γ) *
              (∑' r : ℕ, if R ≤ r ∧ r % 2 = ε then y ^ r else 0))) :=
          hsumL.hasSum.tendsto_sum_nat.const_mul _
        exact le_of_tendsto hlhs_tendsto (Eventually.of_forall hM)
      have hGL := parity_geom_tsum hy0 hy1 R ε hε
      have hGR := parity_geom_tsum hy0 hy1 1 (1 - ε) (by omega)
      rw [hGL, hGR] at hgeom_ineq
      have hmul := mul_le_mul_of_nonneg_right hgeom_ineq h1my2_pos.le
      have hne : (1 - y ^ 2 : ℝ) ≠ 0 := ne_of_gt h1my2_pos
      have hL : (c₀ * (Nat.choose m j : ℝ) - γ) * (y ^ R₀ * (1 - y ^ 2)⁻¹) * (1 - y ^ 2) =
          (c₀ * (Nat.choose m j : ℝ) - γ) * y ^ R₀ := by
        rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hne, mul_one]
      have hR : (j : ℝ) * (c₀ * (Nat.choose h j : ℝ) + γ) * (y ^ r₁ * (1 - y ^ 2)⁻¹) * (1 - y ^ 2) =
          (j : ℝ) * (c₀ * (Nat.choose h j : ℝ) + γ) * y ^ r₁ := by
        rw [mul_assoc ((j : ℝ) * _), mul_assoc (y ^ r₁), inv_mul_cancel₀ hne, mul_one]
      change (c₀ * (Nat.choose m j : ℝ) - γ) * (y ^ R₀ * (1 - y ^ 2)⁻¹) * (1 - y ^ 2) ≤
        (j : ℝ) * (c₀ * (Nat.choose h j : ℝ) + γ) * (y ^ r₁ * (1 - y ^ 2)⁻¹) * (1 - y ^ 2) at hmul
      rwa [hL, hR] at hmul
    let yn : ℕ → ℝ := fun n => 1 - 1 / (((n + 1 : ℕ) : ℝ) + 1)
    have hyn_tendsto : Tendsto yn atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    have hL_tend : Tendsto (fun n => (c₀ * (Nat.choose m j : ℝ) - γ) * (yn n) ^ R₀)
        atTop (𝓝 (c₀ * (Nat.choose m j : ℝ) - γ)) := by
      simpa only [one_pow, mul_one] using (hyn_tendsto.pow R₀).const_mul (c₀ * (Nat.choose m j : ℝ) - γ)
    have hR_tend : Tendsto (fun n => (j : ℝ) * (c₀ * (Nat.choose h j : ℝ) + γ) * (yn n) ^ r₁)
        atTop (𝓝 ((j : ℝ) * (c₀ * (Nat.choose h j : ℝ) + γ))) := by
      simpa only [one_pow, mul_one] using (hyn_tendsto.pow r₁).const_mul ((j : ℝ) * (c₀ * (Nat.choose h j : ℝ) + γ))
    exact le_of_tendsto_of_tendsto hL_tend hR_tend (Eventually.of_forall (fun n => by
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
      have hgt1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
      have hy0 : 0 < yn n := by
        dsimp [yn]
        have : 1 / (((n + 1 : ℕ) : ℝ) + 1) < 1 := by rw [div_lt_one hpos]; exact hgt1
        linarith
      have hy1 : yn n < 1 := by
        dsimp [yn]
        have : 0 < 1 / (((n + 1 : ℕ) : ℝ) + 1) := by positivity
        linarith
      exact hy_ineq (yn n) hy0 hy1))
  have hreal : (Nat.choose m j : ℝ) ≤ (j : ℝ) * (Nat.choose h j : ℝ) := by
    have hmul : c₀ * (Nat.choose m j : ℝ) ≤ c₀ * ((j : ℝ) * (Nat.choose h j : ℝ)) := by
      by_contra hlt
      push Not at hlt
      set d := c₀ * (Nat.choose m j : ℝ) - c₀ * ((j : ℝ) * (Nat.choose h j : ℝ))
      have hd : 0 < d := sub_pos.mpr hlt
      set γ := d / (2 * ((j : ℝ) + 1))
      have hγ : 0 < γ := by positivity
      have h1 := hmain γ hγ
      have h2 : γ * ((j : ℝ) + 1) = d / 2 := by
        dsimp [γ]; field_simp
      nlinarith
    exact le_of_mul_le_mul_left hmul hc₀
  exact_mod_cast hreal

/-- Bridge lemma for Section 6 (`(6.3)`): if `Z_{X,r} → c₀` and
`E_{N,r} ≤ B + η` eventually for every `η > 0` (with uniform bound `E_{N,r} ≤ B₀`),
then `D(r, X) = X^{-1/2} ∑_{N ≤ X, N ≡ r} w(N) E(N)` satisfies
`D(r, X) ≤ c₀ * B + δ` eventually for every `δ > 0`. -/
lemma D_upper_from_E_upper
    {r : ℕ} {c₀ B B₀ : ℝ} (hc₀ : 0 < c₀) (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀)
    (w E : ℕ → ℝ)
    (hw_nonneg : ∀ N, 0 ≤ w N)
    (hE_bound : ∀ N, E N ≤ B₀)
    (hZ : Tendsto (fun X : ℕ => (Real.sqrt (X : ℝ))⁻¹ *
      ∑ N ∈ Finset.Icc 1 X, if N % 2 = r % 2 then w N else 0) atTop (𝓝 c₀))
    (hE : ∀ η > 0, ∀ᶠ N : ℕ in atTop, N % 2 = r % 2 → E N ≤ B + η) :
    ∀ δ > 0, ∀ᶠ X : ℕ in atTop,
      (Real.sqrt (X : ℝ))⁻¹ * (∑ N ∈ Finset.Icc 1 X, if N % 2 = r % 2 then w N * E N else 0) ≤
        c₀ * B + δ := by
  intro δ hδ
  set η : ℝ := δ / (4 * (c₀ + 1))
  have hη : 0 < η := by positivity
  rcases (Filter.eventually_atTop.mp (hE η hη)) with ⟨N₀, hN₀⟩
  let pref : ℝ := ∑ N ∈ Finset.Icc 1 N₀, if N % 2 = r % 2 then w N * B₀ else 0
  have hinv_sqrt : Tendsto (fun X : ℕ => (Real.sqrt (X : ℝ))⁻¹ * pref) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun X : ℕ => (Real.sqrt (X : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [zero_mul] using hsqrt.mul_const pref
  have hev_pref : ∀ᶠ X : ℕ in atTop, (Real.sqrt (X : ℝ))⁻¹ * pref ≤ δ / 4 :=
    hinv_sqrt.eventually (ge_mem_nhds (by positivity))
  have hev_Z : ∀ᶠ X : ℕ in atTop,
      (Real.sqrt (X : ℝ))⁻¹ * (∑ N ∈ Finset.Icc 1 X, if N % 2 = r % 2 then w N else 0) ≤
        c₀ + δ / (4 * (B + η + 1)) :=
    hZ.eventually (ge_mem_nhds (by linarith [show 0 < δ / (4 * (B + η + 1)) by positivity]))
  have hev_Z2 : ∀ᶠ X : ℕ in atTop,
      (Real.sqrt (X : ℝ))⁻¹ * (∑ N ∈ Finset.Icc 1 X, if N % 2 = r % 2 then w N else 0) ≤ c₀ + 1 :=
    hZ.eventually (ge_mem_nhds (by linarith))
  filter_upwards [hev_pref, hev_Z, hev_Z2] with X hXp hXZ hXZ2
  have hinv0 : 0 ≤ (Real.sqrt (X : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg (X : ℝ))
  have hsplit :
      (∑ N ∈ Finset.Icc 1 X, if N % 2 = r % 2 then w N * E N else 0) ≤
      pref + (B + η) * (∑ N ∈ Finset.Icc 1 X, if N % 2 = r % 2 then w N else 0) := by
    rw [Finset.mul_sum]
    have h1 : (∑ N ∈ Finset.Icc 1 X, if N % 2 = r % 2 then w N * E N else 0) ≤
        (∑ N ∈ Finset.Icc 1 X, if N ≤ N₀ then (if N % 2 = r % 2 then w N * B₀ else 0) else 0) +
        (∑ N ∈ Finset.Icc 1 X, (B + η) * (if N % 2 = r % 2 then w N else 0)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro N _
      by_cases hpar : N % 2 = r % 2
      · simp only [hpar, ite_true]
        by_cases hle : N ≤ N₀
        · simp only [hle, ite_true]
          have h1' : w N * E N ≤ w N * B₀ := mul_le_mul_of_nonneg_left (hE_bound N) (hw_nonneg N)
          have h2' : 0 ≤ (B + η) * w N := mul_nonneg (by positivity) (hw_nonneg N)
          linarith
        · simp only [hle, ite_false, zero_add]
          have hEN : E N ≤ B + η := hN₀ N (by omega) hpar
          nlinarith [hw_nonneg N]
      · simp only [hpar, ite_false, mul_zero, add_zero, ite_self, le_rfl]
    have h2 : (∑ N ∈ Finset.Icc 1 X, if N ≤ N₀ then (if N % 2 = r % 2 then w N * B₀ else 0) else 0) ≤
        pref := by
      dsimp [pref]
      calc (∑ N ∈ Finset.Icc 1 X, if N ≤ N₀ then (if N % 2 = r % 2 then w N * B₀ else 0) else 0)
          = ∑ N ∈ (Finset.Icc 1 X).filter (· ≤ N₀), if N % 2 = r % 2 then w N * B₀ else 0 := by
            rw [Finset.sum_filter]
        _ ≤ ∑ N ∈ Finset.Icc 1 N₀, if N % 2 = r % 2 then w N * B₀ else 0 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro N hN
              have hN' := Finset.mem_filter.mp hN
              exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hN'.1).1, hN'.2⟩
            · intro N _ _
              by_cases hp : N % 2 = r % 2
              · simp only [hp, ite_true]; exact mul_nonneg (hw_nonneg N) hB₀
              · simp only [hp, ite_false, le_rfl]
    linarith
  set Z := (Real.sqrt (X : ℝ))⁻¹ * (∑ N ∈ Finset.Icc 1 X, if N % 2 = r % 2 then w N else 0)
  have hmain_step :
      (Real.sqrt (X : ℝ))⁻¹ * (∑ N ∈ Finset.Icc 1 X, if N % 2 = r % 2 then w N * E N else 0) ≤
      (Real.sqrt (X : ℝ))⁻¹ * pref + (B + η) * Z := by
    have := mul_le_mul_of_nonneg_left hsplit hinv0
    calc (Real.sqrt (X : ℝ))⁻¹ * (∑ N ∈ Finset.Icc 1 X, if N % 2 = r % 2 then w N * E N else 0)
        ≤ (Real.sqrt (X : ℝ))⁻¹ * (pref + (B + η) * (∑ N ∈ Finset.Icc 1 X, if N % 2 = r % 2 then w N else 0)) := this
      _ = (Real.sqrt (X : ℝ))⁻¹ * pref + (B + η) * Z := by dsimp [Z]; ring
  have hB_term : B * Z ≤ c₀ * B + δ / 4 := by
    have h1 : B * Z ≤ B * (c₀ + δ / (4 * (B + η + 1))) := mul_le_mul_of_nonneg_left hXZ hB
    have h2 : B * (δ / (4 * (B + η + 1))) ≤ δ / 4 := by
      have hpos : 0 < 4 * (B + η + 1) := by positivity
      rw [mul_div_assoc', div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    linarith
  have hη_term : η * Z ≤ δ / 4 := by
    have h1 : η * Z ≤ η * (c₀ + 1) := mul_le_mul_of_nonneg_left hXZ2 hη.le
    have h2 : η * (c₀ + 1) = δ / 4 := by dsimp [η]; field_simp
    linarith
  linarith

/-- Bridge lemma for Section 6 (`(6.4)`): from `Z_{X,r} → c₀` and
`lim_{r → ∞, r ≡ ε} sup_X ν_{X,r}(M < m) = 0` (`Proposition 5.1`), derive the
lower-limit hypothesis `hlower` of `parity_comparison_from_D`. -/
lemma D_lower_from_nu_lower
    {ε m j : ℕ} {c₀ : ℝ}
    (D Z nu_bad : ℕ → ℕ → ℝ)
    (hD_ge : ∀ r X, (Nat.choose m j : ℝ) * (Z r X - nu_bad r X) ≤ D r X)
    (hZ : ∀ r, 1 ≤ r → r % 2 = ε → Tendsto (fun X => Z r X) atTop (𝓝 c₀))
    (hnu : ∀ ζ > 0, ∃ R : ℕ, ∀ r ≥ R, r % 2 = ε → ∀ X ≥ 1, nu_bad r X < ζ) :
    ∀ γ > 0, ∃ R : ℕ, ∀ r ≥ R, r % 2 = ε →
      ∀ᶠ X in atTop, c₀ * (Nat.choose m j : ℝ) - γ ≤ D r X := by
  intro γ hγ
  set B : ℝ := (Nat.choose m j : ℝ) + 1
  have hB : 0 < B := by positivity
  rcases hnu (γ / (2 * B)) (by positivity) with ⟨R_raw, hR_raw⟩
  refine ⟨max 1 R_raw, fun r hr hmod => ?_⟩
  have hr1 : 1 ≤ r := le_trans (le_max_left 1 R_raw) hr
  have hrR : R_raw ≤ r := le_trans (le_max_right 1 R_raw) hr
  have hZev : ∀ᶠ X in atTop, c₀ - γ / (2 * B) ≤ Z r X :=
    (hZ r hr1 hmod).eventually (le_mem_nhds (by linarith [show 0 < γ / (2 * B) by positivity]))
  filter_upwards [hZev, eventually_ge_atTop 1] with X hZX hX1
  have hbad : nu_bad r X < γ / (2 * B) := hR_raw r hrR hmod X hX1
  have hcm0 : (0 : ℝ) ≤ (Nat.choose m j : ℝ) := Nat.cast_nonneg _
  have hhalf : γ / (2 * B) + γ / (2 * B) = γ / B := by
    have hBne : B ≠ 0 := ne_of_gt hB
    field_simp; ring
  have hdiff : c₀ - γ / B ≤ Z r X - nu_bad r X := by linarith
  have hmul : (Nat.choose m j : ℝ) * (c₀ - γ / B) ≤ (Nat.choose m j : ℝ) * (Z r X - nu_bad r X) :=
    mul_le_mul_of_nonneg_left hdiff hcm0
  have herr : (Nat.choose m j : ℝ) * (γ / B) ≤ γ := by
    rw [mul_div_assoc', div_le_iff₀ hB]
    dsimp [B]; nlinarith
  linarith [hD_ge r X]

end InfiniteNoodle
