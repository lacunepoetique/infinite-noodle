import InfiniteNoodle.InfiniteSpace
import InfiniteNoodle.Lemma32

/-!
# Section 5: Uniform Lower Bound from a Witness Interval (`Proposition 5.1`)

This module formalizes with zero `sorry` the complete Section 5 proof of
`Proposition 5.1`:
If `ε < 2`, `1 ≤ m`, and `0 < noodleMeasure {ω | (m : ℕ∞) ≤ EInf ε ω}`, then
`∀ ζ > 0, ∃ R, ∀ r ≥ R, r % 2 = ε → ∀ X ≥ 1, annulusNuLt X r m < ζ`.

## Structure
1. **Prefix minima, upper linear split (`Step 1`), and lower seam-crossing transform (`Step 2`):**
   - `minPref w`, `seamCrossCount w`, `endsAtMin_of_port_zero`,
   - `flipUpper wU k` with exact prefix-sum height identity and injective recovery of `(wU, k)`,
   - `firstHitL` (ports & seam closings) and `lastRevL` (seam openings) of `wL`,
   - `lowerLeftWord` / `lowerRightWord` (`n_L`, `n_R`), exact outward minimum properties,
     closed Dyck concatenation `L ++ wI ++ R`, and injective recovery of `wL` from `(L, R, q)`.
2. **Deterministic through-path lower bound (`Lemma 5.3`):**
   - `bInf ε I (plugI ω_ext) ≤ throughPaths wL_rot wU_rot` for every good completion `ω_ext ∈ B_ξ`,
     via `exists_unique_last_exit`, `last_exit_tails_vertex_disjoint`, and exact annulus-step
     agreement from the last original lower port before first exit from `J_big`.
3. **Retained/discarded mass split & bridge tail bound (`Lemma 5.4`):**
   - Total discarded mass `≤ 4 * (δ + exp(-K²))` via `discarded_s_bound`,
     `bridge_hit_below_prob_le_exp`, `exp_neg_sq_div_le_exp_neg_K_sq`, and `ZN_le_one`.
4. **Exterior `L²` density bound & Cauchy–Schwarz (`Lemma 5.5` & `Proposition 5.1`):**
   - Pointwise counting bound by `∑_{q ≤ ⌊K√X⌋} minVisitCount (l+p+q) sL * minVisitCount (t+p+q) sR`,
   - Elementary `ℝ≥0∞` Cauchy–Schwarz + `lintegral_mul_indep` + `lintegral_minVisitCount_sq` (`= 6`),
   - Quantifier assembly via `TailBounds.proposition_5_1_quantifiers`.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace InfiniteNoodle

-- ============================================================================
-- 1. Prefix Minima, Seam-Crossing Count, Upper Split, and Lower Transform
-- ============================================================================

/-- Minimum prefix sum `min_{0 ≤ t ≤ w.length} wordSum (w.take t)` of a finite sign word. -/
def minPref (w : List Bool) : ℤ :=
  ((Finset.range (w.length + 1)).image (fun t => wordSum (w.take t))).min'
    (Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ _)

lemma minPref_le (w : List Bool) {t : ℕ} (ht : t ≤ w.length) :
    minPref w ≤ wordSum (w.take t) :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩)

lemma minPref_nonpos (w : List Bool) : minPref w ≤ 0 := by
  have h := minPref_le w (Nat.zero_le w.length)
  simpa [wordSum] using h

lemma minPref_le_wordSum (w : List Bool) : minPref w ≤ wordSum w := by
  have h := minPref_le w le_rfl
  rwa [List.take_length] at h

lemma exists_minPref (w : List Bool) :
    ∃ t ≤ w.length, wordSum (w.take t) = minPref w := by
  have hm := Finset.min'_mem
    ((Finset.range (w.length + 1)).image (fun t => wordSum (w.take t)))
    (Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ _)
  obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hm
  exact ⟨t, by have := Finset.mem_range.mp ht; omega, heq⟩

lemma endsAtMin_iff_minPref_eq (w : List Bool) :
    endsAtMin w ↔ minPref w = wordSum w := by
  constructor
  · intro h
    apply le_antisymm (minPref_le_wordSum w)
    obtain ⟨t, ht, hteq⟩ := exists_minPref w
    rw [← hteq]
    exact h t ht
  · intro heq t ht
    rw [← heq]
    exact minPref_le w ht

/-- Number `q` of seam-crossing arcs of a circular word `w` cut between `N - 1` and `0`. -/
def seamCrossCount {N : ℕ} (w : CircWord N) : ℕ :=
  (circSum w - minPref (circToList w)).toNat

lemma seamCrossCount_eq_sub {N : ℕ} (w : CircWord N) :
    (seamCrossCount w : ℤ) = circSum w - minPref (circToList w) := by
  unfold seamCrossCount
  have h := minPref_le_wordSum (circToList w)
  rw [wordSum_circToList] at h
  omega

lemma minPref_circToList_eq {N : ℕ} (w : CircWord N) :
    minPref (circToList w) = circSum w - (seamCrossCount w : ℤ) := by
  have h := seamCrossCount_eq_sub w
  omega

lemma seamCrossCount_ge_iff_hitsBelow {N r : ℕ} {w : CircWord N}
    (hsum : circSum w = -(r : ℤ)) (a : ℕ) :
    a ≤ seamCrossCount w ↔ hitsBelow (circToList w) (-(r : ℤ) - (a : ℤ)) := by
  have hq := seamCrossCount_eq_sub w
  rw [hsum] at hq
  unfold hitsBelow
  constructor
  · intro ha
    obtain ⟨t, ht, hteq⟩ := exists_minPref (circToList w)
    exact ⟨t, ht, by omega⟩
  · rintro ⟨t, ht, hle⟩
    have hm := minPref_le (circToList w) ht
    omega

/-- If `circSum w < 0` and `0` is a port of `w`, then `circToList w` ends at its minimum! -/
lemma endsAtMin_of_port_zero {N : ℕ} [NeZero N] {w : CircWord N}
    (hneg : circSum w < 0) (h0 : circMatch w 0 = 0) :
    endsAtMin (circToList w) := by
  have hstrict := (port_iff_strict_first_min hneg 0).mp h0
  have hw0 : w 0 = false := ((circMatch_fixed_iff hneg 0).mp h0).1
  intro t ht
  rw [circToList_length] at ht
  rw [wordSum_circToList, ← circWalk_eq_wordSum_take w ht]
  cases t with
  | zero => rw [circWalk_zero]; omega
  | succ k =>
    have hlt : k < N := by omega
    have h1 := hstrict k hlt
    rw [circWalk_rot, zero_add] at h1
    have hadd := circWalk_add w 0 1 k
    have hstep1 : circWalk w 0 1 = -1 := by
      rw [circWalk_succ, circWalk_zero]
      have hf0 : finOfNat N 0 = 0 := by ext; simp [finOfNat]
      rw [hf0, add_zero, zero_add, hw0]; rfl
    have hf1 : (0 : Fin N) + finOfNat N 1 = 0 + 1 := by
      rw [zero_add, zero_add]; ext; simp [finOfNat]
    rw [hstep1, hf1, show 1 + k = k + 1 by omega] at hadd
    omega

/-- Helper: `circWalk w 0 (i.1 + 1) = circWalk w 0 i.1 + signVal (w i)` for any `i : Fin N`. -/
lemma circWalk_step_fin {N : ℕ} [NeZero N] (w : CircWord N) (i : Fin N) :
    circWalk w 0 (i.1 + 1) = circWalk w 0 i.1 + signVal (w i) := by
  rw [circWalk_succ, zero_add, finOfNat_eq_of_lt i]

/-- Helper: in any `CircWord N` with `circSum w < 0` and `endsAtMin (circToList w)`,
a site `p : Fin N` is a port iff `circWalk w 0 (p.1 + 1) < circWalk w 0 t` for all `t ≤ p.1`! -/
lemma port_iff_strict_record_low {N : ℕ} [NeZero N] {w : CircWord N}
    (hneg : circSum w < 0) (hmin : endsAtMin (circToList w)) (p : Fin N) :
    circMatch w p = p ↔ ∀ t ≤ p.1, circWalk w 0 (p.1 + 1) < circWalk w 0 t := by
  rw [port_iff_strict_first_min hneg p]
  constructor
  · intro hstrict t ht
    have hlen : N - (p.1 + 1) + t < N := by omega
    have hgt := hstrict (N - (p.1 + 1) + t) hlen
    rw [circWalk_rot, zero_add] at hgt
    have hp1_fin : p + 1 = finOfNat N (p.1 + 1) := by
      have hf1 : finOfNat N 1 = 1 := by ext; simp [finOfNat]
      rw [finOfNat_add, finOfNat_eq_of_lt p, hf1]
    rw [hp1_fin, circWalk_add] at hgt
    have hwrap : finOfNat N (p.1 + 1) + finOfNat N (N - (p.1 + 1)) = 0 := by
      rw [← finOfNat_add, Nat.add_sub_of_le (by omega), finOfNat_self]
    rw [hwrap] at hgt
    have hadd := circWalk_add w 0 (p.1 + 1) (N - (p.1 + 1))
    rw [zero_add, Nat.add_sub_of_le (by omega), circWalk_full] at hadd
    omega
  · intro hrec d hd
    rw [circWalk_rot, zero_add]
    have hp1_fin : p + 1 = finOfNat N (p.1 + 1) := by
      have hf1 : finOfNat N 1 = 1 := by ext; simp [finOfNat]
      rw [finOfNat_add, finOfNat_eq_of_lt p, hf1]
    rw [hp1_fin]
    by_cases hwrap : p.1 + 1 + d ≤ N
    · have hadd := circWalk_add w 0 (p.1 + 1) d
      rw [zero_add] at hadd
      have hge := hmin (p.1 + 1 + d) (by rw [circToList_length]; exact hwrap)
      rw [wordSum_circToList, ← circWalk_eq_wordSum_take w hwrap] at hge
      have h0 : circWalk w 0 (p.1 + 1) < 0 := by simpa [circWalk_zero] using hrec 0 (Nat.zero_le _)
      omega
    · set t := p.1 + 1 + d - N
      have ht_le : t ≤ p.1 := by omega
      have hsplit : d = (N - (p.1 + 1)) + t := by omega
      rw [hsplit, circWalk_add]
      have hwrap0 : finOfNat N (p.1 + 1) + finOfNat N (N - (p.1 + 1)) = 0 := by
        rw [← finOfNat_add, Nat.add_sub_of_le (by omega), finOfNat_self]
      rw [hwrap0]
      have hadd := circWalk_add w 0 (p.1 + 1) (N - (p.1 + 1))
      rw [zero_add, Nat.add_sub_of_le (by omega), circWalk_full] at hadd
      have hlt := hrec t ht_le
      omega

/-- First hitting index `i : Fin N` where `circWalk w 0 (i.1 + 1) = -c`
(for `1 ≤ c` and `minPref (circToList w) ≤ -c`). -/
noncomputable def firstHitNeg {N : ℕ} [NeZero N] (w : CircWord N) (c : ℕ) : Fin N := by
  classical
  exact if h : ∃ k < N, circWalk w 0 (k + 1) = -(c : ℤ)
    then ⟨Nat.find h, (Nat.find_spec h).1⟩
    else 0

lemma exists_firstHitNeg {N : ℕ} [NeZero N] {w : CircWord N} {c : ℕ}
    (hc : 1 ≤ c) (hmin : minPref (circToList w) ≤ -(c : ℤ)) :
    ∃ k < N, circWalk w 0 (k + 1) = -(c : ℤ) := by
  obtain ⟨t₀, ht₀_le, ht₀_eq⟩ := exists_minPref (circToList w)
  rw [circToList_length] at ht₀_le
  rw [← circWalk_eq_wordSum_take w ht₀_le] at ht₀_eq
  obtain ⟨t, _, ht_le, ht_eq⟩ := circWalk_exists_hit_down w 0 (Nat.zero_le t₀) (target := -(c : ℤ))
    (by rw [circWalk_zero]; omega) (by omega)
  have ht_pos : 1 ≤ t := by
    by_contra h0; have ht0 : t = 0 := by omega
    rw [ht0, circWalk_zero] at ht_eq; omega
  exact ⟨t - 1, by omega, by rwa [Nat.sub_add_cancel ht_pos]⟩

lemma firstHitNeg_spec {N : ℕ} [NeZero N] {w : CircWord N} {c : ℕ}
    (hc : 1 ≤ c) (hmin : minPref (circToList w) ≤ -(c : ℤ)) :
    circWalk w 0 ((firstHitNeg w c).1 + 1) = -(c : ℤ) ∧
    w (firstHitNeg w c) = false ∧
    circWalk w 0 (firstHitNeg w c).1 = -(c : ℤ) + 1 ∧
    ∀ t ≤ (firstHitNeg w c).1, -(c : ℤ) < circWalk w 0 t := by
  classical
  have hex := exists_firstHitNeg hc hmin
  have hval : (firstHitNeg w c).1 = Nat.find hex := by unfold firstHitNeg; simp [hex]
  have hsp := Nat.find_spec hex
  have heq : circWalk w 0 ((firstHitNeg w c).1 + 1) = -(c : ℤ) := by rw [hval]; exact hsp.2
  have hgt : ∀ t ≤ (firstHitNeg w c).1, -(c : ℤ) < circWalk w 0 t := by
    intro t ht
    by_contra hle
    push Not at hle
    obtain ⟨t', _, ht'_le, ht'_eq⟩ := circWalk_exists_hit_down w 0 (Nat.zero_le t) (target := -(c : ℤ))
      (by rw [circWalk_zero]; omega) hle
    have ht'_pos : 1 ≤ t' := by
      by_contra h0; have ht0 : t' = 0 := by omega
      rw [ht0, circWalk_zero] at ht'_eq; omega
    have hmin_find := Nat.find_min hex (show t' - 1 < Nat.find hex by omega)
    exact hmin_find ⟨by omega, by rwa [Nat.sub_add_cancel ht'_pos]⟩
  have hprev := hgt (firstHitNeg w c).1 le_rfl
  have hstep := circWalk_step_fin w (firstHitNeg w c)
  have hw_f : w (firstHitNeg w c) = false := by
    cases h : w (firstHitNeg w c)
    · rfl
    · rw [h, heq] at hstep; simp [signVal] at hstep; omega
  have hprev_eq : circWalk w 0 (firstHitNeg w c).1 = -(c : ℤ) + 1 := by
    rw [hw_f, heq] at hstep; simp [signVal] at hstep; omega
  exact ⟨heq, hw_f, hprev_eq, hgt⟩

lemma firstHitNeg_strictMono {N : ℕ} [NeZero N] {w : CircWord N} {c₁ c₂ : ℕ}
    (hc₁ : 1 ≤ c₁) (hlt : c₁ < c₂) (hmin : minPref (circToList w) ≤ -(c₂ : ℤ)) :
    (firstHitNeg w c₁).1 < (firstHitNeg w c₂).1 := by
  have h1 := firstHitNeg_spec hc₁ (by omega : minPref (circToList w) ≤ -(c₁ : ℤ))
  have h2 := firstHitNeg_spec (by omega : 1 ≤ c₂) hmin
  by_contra hge
  rcases lt_or_eq_of_le (show (firstHitNeg w c₂).1 ≤ (firstHitNeg w c₁).1 by omega) with hlt' | heq
  · have h := h1.2.2.2 ((firstHitNeg w c₂).1 + 1) (by omega); omega
  · have h1' := h1.1; rw [← heq] at h1'; omega

/-- Largest index `i : Fin N` where `circWalk w 0 i.1 = h`
(for `minPref (circToList w) ≤ h < circSum w`). -/
noncomputable def lastVisit {N : ℕ} [NeZero N] (w : CircWord N) (h : ℤ) : Fin N := by
  classical
  let S := (Finset.univ : Finset (Fin N)).filter (fun i => circWalk w 0 i.1 = h)
  exact if hne : S.Nonempty then S.max' hne else 0

lemma exists_lastVisit {N : ℕ} [NeZero N] {w : CircWord N} {h : ℤ}
    (hlo : minPref (circToList w) ≤ h) (hhi : h < circSum w) :
    ((Finset.univ : Finset (Fin N)).filter (fun i => circWalk w 0 i.1 = h)).Nonempty := by
  obtain ⟨t₀, ht₀_le, ht₀_eq⟩ := exists_minPref (circToList w)
  rw [circToList_length] at ht₀_le
  rw [← circWalk_eq_wordSum_take w ht₀_le] at ht₀_eq
  -- Walk from `t₀` (height `minPref ≤ h`) up to `N` (height `circSum w > h`): discrete IVT upward!
  have hup : ∀ (b : ℕ), t₀ ≤ b → b ≤ N → h ≤ circWalk w 0 b →
      ∃ t, t₀ ≤ t ∧ t ≤ b ∧ circWalk w 0 t = h := by
    intro b
    induction b with
    | zero =>
      intro h1 _ h3
      have ht0_0 : t₀ = 0 := by omega
      rw [ht0_0] at ht₀_eq ⊢
      exact ⟨0, le_rfl, le_rfl, by omega⟩
    | succ k ih =>
      intro h1 h2 h3
      by_cases htk : t₀ ≤ k
      · by_cases hk : h ≤ circWalk w 0 k
        · obtain ⟨t, ht1, ht2, hteq⟩ := ih htk (by omega) hk
          exact ⟨t, ht1, by omega, hteq⟩
        · have hstep := circWalk_step_fin w ⟨k, by omega⟩
          have hs : signVal (w ⟨k, by omega⟩) = 1 ∨ signVal (w ⟨k, by omega⟩) = -1 := by
            cases w ⟨k, by omega⟩ <;> simp [signVal]
          dsimp only at hstep
          exact ⟨k + 1, by omega, le_rfl, by omega⟩
      · have ht0_eqk : t₀ = k + 1 := by omega
        rw [ht0_eqk] at ht₀_eq ⊢
        exact ⟨k + 1, le_rfl, le_rfl, by omega⟩
  obtain ⟨t, _, ht_le, ht_eq⟩ := hup N ht₀_le le_rfl (by rw [circWalk_full]; omega)
  have ht_lt : t < N := by
    by_contra hge; have : t = N := by omega
    rw [this, circWalk_full] at ht_eq; omega
  exact ⟨⟨t, ht_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_eq⟩⟩

lemma lastVisit_spec {N : ℕ} [NeZero N] {w : CircWord N} {h : ℤ}
    (hlo : minPref (circToList w) ≤ h) (hhi : h < circSum w) :
    circWalk w 0 (lastVisit w h).1 = h ∧
    w (lastVisit w h) = true ∧
    circWalk w 0 ((lastVisit w h).1 + 1) = h + 1 ∧
    ∀ t, (lastVisit w h).1 < t → t ≤ N → h < circWalk w 0 t := by
  classical
  have hne := exists_lastVisit hlo hhi
  set S := (Finset.univ : Finset (Fin N)).filter (fun i => circWalk w 0 i.1 = h)
  have hval : lastVisit w h = S.max' hne := by unfold lastVisit; simp [S, hne]
  have hmem : lastVisit w h ∈ S := by rw [hval]; exact Finset.max'_mem S hne
  have heq : circWalk w 0 (lastVisit w h).1 = h := (Finset.mem_filter.mp hmem).2
  have hgt : ∀ t, (lastVisit w h).1 < t → t ≤ N → h < circWalk w 0 t := by
    intro t ht1 ht2
    by_contra hle
    push Not at hle
    -- Walk from `t` (height `≤ h`) up to `N` (height `circSum > h`) hits `h` at some `t' ≥ t` (`t' < N`)!
    have hup : ∀ (b : ℕ), t ≤ b → b ≤ N → h ≤ circWalk w 0 b →
        ∃ t', t ≤ t' ∧ t' ≤ b ∧ circWalk w 0 t' = h := by
      intro b
      induction b with
      | zero => intro h1 _ _; omega
      | succ k ih =>
        intro h1 h2 h3
        by_cases htk : t ≤ k
        · by_cases hk : h ≤ circWalk w 0 k
          · obtain ⟨t', ht1', ht2', hteq'⟩ := ih htk (by omega) hk
            exact ⟨t', ht1', by omega, hteq'⟩
          · have hstep := circWalk_step_fin w ⟨k, by omega⟩
            have hs : signVal (w ⟨k, by omega⟩) = 1 ∨ signVal (w ⟨k, by omega⟩) = -1 := by
              cases w ⟨k, by omega⟩ <;> simp [signVal]
            dsimp only at hstep
            exact ⟨k + 1, by omega, le_rfl, by omega⟩
        · have htk1 : t = k + 1 := by omega
          rw [htk1] at hle ⊢
          exact ⟨k + 1, le_rfl, le_rfl, by omega⟩
    obtain ⟨t', ht'1, ht'2, ht'eq⟩ := hup N ht2 le_rfl (by rw [circWalk_full]; omega)
    have ht'_lt : t' < N := by
      by_contra hge; have : t' = N := by omega
      rw [this, circWalk_full] at ht'eq; omega
    have hmem' : (⟨t', ht'_lt⟩ : Fin N) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'eq⟩
    have hle_max := Finset.le_max' S ⟨t', ht'_lt⟩ hmem'
    rw [← hval] at hle_max
    exact absurd hle_max (not_le.mpr (show (lastVisit w h).1 < t' by omega))
  have hnext := hgt ((lastVisit w h).1 + 1) (by omega) (by omega)
  have hstep := circWalk_step_fin w (lastVisit w h)
  have hw_t : w (lastVisit w h) = true := by
    cases h' : w (lastVisit w h)
    · rw [h', heq] at hstep; simp [signVal] at hstep; omega
    · rfl
  have hnext_eq : circWalk w 0 ((lastVisit w h).1 + 1) = h + 1 := by
    rw [hw_t, heq] at hstep; simp [signVal] at hstep; omega
  exact ⟨heq, hw_t, hnext_eq, hgt⟩

lemma lastVisit_strictMono {N : ℕ} [NeZero N] {w : CircWord N} {h₁ h₂ : ℤ}
    (hlo : minPref (circToList w) ≤ h₁) (hlt : h₁ < h₂) (hhi : h₂ < circSum w) :
    (lastVisit w h₁).1 < (lastVisit w h₂).1 := by
  have s1 := lastVisit_spec hlo (by omega)
  have s2 := lastVisit_spec (by omega) hhi
  by_contra hge
  rcases lt_or_eq_of_le (show (lastVisit w h₂).1 ≤ (lastVisit w h₁).1 by omega) with h | heq
  · have := s2.2.2.2 (lastVisit w h₁).1 h (lastVisit w h₁).2.le; omega
  · have : circWalk w 0 (lastVisit w h₁).1 = circWalk w 0 (lastVisit w h₂).1 := by rw [heq]
    omega

/-- In ANY negative-sum circular word `w` with `circSum w = -r` and `q = seamCrossCount w`:
1. The `r` ports of `w` are precisely `firstHitNeg w (q + j)` (`1 ≤ j ≤ r`).
2. The `q` seam-crossing arcs pair `lastVisit w (-(q+r) + c - 1)` (`1 ≤ c ≤ q`) with
   `firstHitNeg w (q + 1 - c)`.
3. Every `firstHitNeg w c` (`1 ≤ c ≤ q + r`) lies strictly before every `lastVisit w (-(q+r) + d - 1)`
   (`1 ≤ d ≤ q`). -/
lemma ports_and_seam_arcs_spec {N r : ℕ} [NeZero N] {w : CircWord N}
    (hr : 1 ≤ r) (hsum : circSum w = -(r : ℤ)) :
    let q := seamCrossCount w
    (∀ p : Fin N, circMatch w p = p ↔ ∃ j, 1 ≤ j ∧ j ≤ r ∧ p = firstHitNeg w (q + j)) ∧
    (∀ c, 1 ≤ c → c ≤ q →
      let i := lastVisit w (-((q + r : ℕ) : ℤ) + ((c - 1 : ℕ) : ℤ))
      let j := firstHitNeg w (q + 1 - c)
      w i = true ∧ w j = false ∧ j.1 < i.1 ∧ circMatch w i = j ∧ circMatch w j = i) ∧
    (∀ c d, 1 ≤ c → c ≤ q + r → 1 ≤ d → d ≤ q →
      (firstHitNeg w c).1 < (lastVisit w (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))).1) := by
  classical
  have hneg : circSum w < 0 := by omega
  set q := seamCrossCount w
  have hmin_eq : minPref (circToList w) = -((q + r : ℕ) : ℤ) := by
    have := minPref_circToList_eq w; rw [hsum] at this; push_cast; omega
  have hport_mem : ∀ j, 1 ≤ j → j ≤ r → circMatch w (firstHitNeg w (q + j)) = firstHitNeg w (q + j) := by
    intro j hj1 hjr
    have hf := firstHitNeg_spec (w := w) (c := q + j) (by omega) (by rw [hmin_eq]; push_cast; omega)
    rw [port_iff_strict_first_min hneg]
    intro d hd
    set x := firstHitNeg w (q + j)
    rw [circWalk_rot, zero_add]
    have hx1_fin : x + 1 = finOfNat N (x.1 + 1) := by
      have h1 : finOfNat N 1 = 1 := by ext; simp [finOfNat]
      rw [finOfNat_add, finOfNat_eq_of_lt x, h1]
    rw [hx1_fin]
    by_cases hwrap : x.1 + 1 + d ≤ N
    · have hadd := circWalk_add w 0 (x.1 + 1) d
      rw [zero_add] at hadd
      have hge : minPref (circToList w) ≤ circWalk w 0 (x.1 + 1 + d) := by
        rw [circWalk_eq_wordSum_take w hwrap]
        exact minPref_le (circToList w) (by rw [circToList_length]; exact hwrap)
      rw [hmin_eq] at hge
      have h1 := hf.1; push_cast at hge h1 ⊢; omega
    · set t := x.1 + 1 + d - N
      have ht_le : t ≤ x.1 := by omega
      have hsplit : d = (N - (x.1 + 1)) + t := by omega
      rw [hsplit, circWalk_add]
      have hwrap0 : finOfNat N (x.1 + 1) + finOfNat N (N - (x.1 + 1)) = 0 := by
        rw [← finOfNat_add, Nat.add_sub_of_le (by omega), finOfNat_self]
      rw [hwrap0]
      have hadd := circWalk_add w 0 (x.1 + 1) (N - (x.1 + 1))
      rw [zero_add, Nat.add_sub_of_le (by omega), circWalk_full] at hadd
      have hlt := hf.2.2.2 t ht_le
      have h1 := hf.1; push_cast at hlt h1 ⊢; omega
  -- All ports = image of `Icc 1 r` under `j ↦ firstHitNeg w (q + j)` by cardinality!
  have hports_iff : ∀ p : Fin N, circMatch w p = p ↔ ∃ j, 1 ≤ j ∧ j ≤ r ∧ p = firstHitNeg w (q + j) := by
    let P_img : Finset (Fin N) := (Finset.Icc 1 r).image (fun j => firstHitNeg w (q + j))
    have hsub : P_img ⊆ portsFinset w := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
      have hj' := Finset.mem_Icc.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hport_mem j hj'.1 hj'.2⟩
    have hcard_img : P_img.card = r := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := Finset.mem_Icc.mp hj₁; have h2 := Finset.mem_Icc.mp hj₂
        by_contra hne
        have hval := congrArg Fin.val heq; dsimp only at hval
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := firstHitNeg_strictMono (w := w) (by omega) (show q + j₁ < q + j₂ by omega)
            (by rw [hmin_eq]; push_cast; omega)
          omega
        · have := firstHitNeg_strictMono (w := w) (by omega) (show q + j₂ < q + j₁ by omega)
            (by rw [hmin_eq]; push_cast; omega)
          omega
    have hcard_ports : (portsFinset w).card = r := by
      unfold portsFinset; rw [card_ports_eq hneg, hsum]; omega
    have heq_set : P_img = portsFinset w := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro p
    constructor
    · intro hp
      have : p ∈ P_img := heq_set ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp this
      have hj' := Finset.mem_Icc.mp hj
      exact ⟨j, hj'.1, hj'.2, rfl⟩
    · rintro ⟨j, hj1, hjr, rfl⟩
      exact hport_mem j hj1 hjr
  -- Seam-crossing ordering: every `firstHitNeg w c` (`1 ≤ c ≤ q + r`) < every `lastVisit` (`1 ≤ d ≤ q`)!
  have hord : ∀ c d, 1 ≤ c → c ≤ q + r → 1 ≤ d → d ≤ q →
      (firstHitNeg w c).1 < (lastVisit w (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))).1 := by
    intro c d hc1 hcr hd1 hdq
    have h1 := firstHitNeg_spec (w := w) (c := c) hc1 (by rw [hmin_eq]; push_cast; omega)
    have h2 := lastVisit_spec (w := w) (h := -((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))
      (by rw [hmin_eq]; omega) (by rw [hsum]; push_cast; omega)
    have hqr := firstHitNeg_spec (w := w) (c := q + r) (by omega) (by rw [hmin_eq])
    -- Wait: `(firstHitNeg w (q + r)).1 < (lastVisit w (-(q+r))).1` because at `lastVisit (-(q+r))` height is `-(q+r)`,
    -- whereas `firstHitNeg (q+r)` is the FIRST time `H(k+1) = -(q+r)`!
    have hqr_le_lv1 : (firstHitNeg w (q + r)).1 < (lastVisit w (-((q + r : ℕ) : ℤ))).1 := by
      have hlv1 := lastVisit_spec (w := w) (h := -((q + r : ℕ) : ℤ)) (by rw [hmin_eq]) (by rw [hsum]; push_cast; omega)
      by_contra hge
      have hlt := hqr.2.2.2 (lastVisit w (-((q + r : ℕ) : ℤ))).1 (by omega)
      rw [hlv1.1] at hlt; omega
    have hc_le : (firstHitNeg w c).1 ≤ (firstHitNeg w (q + r)).1 := by
      rcases lt_or_eq_of_le hcr with hlt | rfl
      · exact (firstHitNeg_strictMono hc1 hlt (by rw [hmin_eq])).le
      · exact le_rfl
    have hlv1_le : (lastVisit w (-((q + r : ℕ) : ℤ))).1 ≤
        (lastVisit w (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))).1 := by
      by_cases hd1eq : d = 1
      · subst hd1eq; simp
      · exact (lastVisit_strictMono (by rw [hmin_eq]) (by omega) (by rw [hsum]; push_cast; omega)).le
    omega
  -- Seam-crossing matching: `circMatch w (lastVisit (-(q+r) + c - 1)) = firstHitNeg (q + 1 - c)`!
  have hseam : ∀ c, 1 ≤ c → c ≤ q →
      let i := lastVisit w (-((q + r : ℕ) : ℤ) + ((c - 1 : ℕ) : ℤ))
      let j := firstHitNeg w (q + 1 - c)
      w i = true ∧ w j = false ∧ j.1 < i.1 ∧ circMatch w i = j ∧ circMatch w j = i := by
    intro c hc1 hcq
    set h : ℤ := -((q + r : ℕ) : ℤ) + ((c - 1 : ℕ) : ℤ)
    set i := lastVisit w h
    set j := firstHitNeg w (q + 1 - c)
    have hi := lastVisit_spec (w := w) (h := h) (by rw [hmin_eq]; dsimp [h]; omega)
      (by rw [hsum]; dsimp [h]; omega)
    change circWalk w 0 i.1 = h ∧ w i = true ∧ circWalk w 0 (i.1 + 1) = h + 1 ∧
      ∀ t, i.1 < t → t ≤ N → h < circWalk w 0 t at hi
    have hj := firstHitNeg_spec (w := w) (c := q + 1 - c) (by omega)
      (by rw [hmin_eq]; push_cast; omega)
    change circWalk w 0 (j.1 + 1) = -((q + 1 - c : ℕ) : ℤ) ∧ w j = false ∧
      circWalk w 0 j.1 = -((q + 1 - c : ℕ) : ℤ) + 1 ∧
      ∀ t ≤ j.1, -((q + 1 - c : ℕ) : ℤ) < circWalk w 0 t at hj
    have hji : j.1 < i.1 := hord (q + 1 - c) c (by omega) (by omega) hc1 hcq
    -- Distance around the circle from `i` to `j` is `d := N - i.1 + j.1` (`1 ≤ d < N`)!
    set d := N - i.1 + j.1
    have hd_pos : 1 ≤ d := by omega
    have hd_lt : d < N := by omega
    have hwalk_d : circWalk w i (d + 1) = 0 := by
      have hsplit : d + 1 = (N - i.1) + (j.1 + 1) := by omega
      rw [hsplit, circWalk_add]
      have hwrap : i + finOfNat N (N - i.1) = 0 := by
        ext; simp only [Fin.val_add, finOfNat_val, Fin.val_zero]
        rw [Nat.mod_eq_of_lt (by omega : N - i.1 < N), Nat.add_sub_of_le i.2.le, Nat.mod_self]
      rw [hwrap]
      have hadd := circWalk_add w 0 i.1 (N - i.1)
      rw [zero_add, finOfNat_eq_of_lt i, Nat.add_sub_of_le i.2.le, circWalk_full, hsum] at hadd
      have hj1 := hj.1; have hi1 := hi.1
      dsimp only [h] at hi1
      have hq1c : ((q + 1 - c : ℕ) : ℤ) = (q : ℤ) + 1 - (c : ℤ) := by omega
      have hc1z : ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 := by omega
      rw [hq1c] at hj1; rw [hc1z] at hi1; push_cast at hi1; omega
    have hwalk_pos : ∀ t, 1 ≤ t → t ≤ d → 0 < circWalk w i t := by
      intro t ht1 htd
      by_cases hwrap : i.1 + t ≤ N
      · have hadd := circWalk_add w 0 i.1 t
        rw [zero_add, finOfNat_eq_of_lt i] at hadd
        have hgt := hi.2.2.2 (i.1 + t) (by omega) hwrap
        have hi1 := hi.1
        omega
      · set u := i.1 + t - N
        have hu_le : u ≤ j.1 := by omega
        have hsplit : t = (N - i.1) + u := by omega
        rw [hsplit, circWalk_add]
        have hwrap0 : i + finOfNat N (N - i.1) = 0 := by
          ext; simp only [Fin.val_add, finOfNat_val, Fin.val_zero]
          rw [Nat.mod_eq_of_lt (by omega : N - i.1 < N), Nat.add_sub_of_le i.2.le, Nat.mod_self]
        rw [hwrap0]
        have hadd := circWalk_add w 0 i.1 (N - i.1)
        rw [zero_add, finOfNat_eq_of_lt i, Nat.add_sub_of_le i.2.le, circWalk_full, hsum] at hadd
        have hgt := hj.2.2.2 u hu_le
        have hi1 := hi.1; dsimp only [h] at hi1
        have hq1c : ((q + 1 - c : ℕ) : ℤ) = (q : ℤ) + 1 - (c : ℤ) := by omega
        have hc1z : ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 := by omega
        rw [hq1c] at hgt; rw [hc1z] at hi1; push_cast at hi1; omega
    have hfrd : firstReturnDist w i = d := by
      have hsp := firstReturnDist_spec hneg hi.2.1
      have hle : firstReturnDist w i ≤ d := by
        have hex := exists_firstReturn hneg hi.2.1
        have hv : firstReturnDist w i = Nat.find hex := by unfold firstReturnDist; rw [dite_eq_left hex]
        rw [hv]; exact Nat.find_min' hex ⟨hd_pos, hd_lt, hwalk_d⟩
      by_contra hne
      have hpos := hwalk_pos (firstReturnDist w i + 1) (by omega) (by omega)
      have hret0 := hsp.2.2.1
      omega
    have hcm_i : circMatch w i = j := by
      rw [circMatch_open hneg hi.2.1]
      unfold partnerOpen; rw [hfrd]
      ext; simp only [Fin.val_add, finOfNat_val]
      rw [Nat.mod_eq_of_lt hd_lt, show i.1 + d = N + j.1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt j.2]
    have hcm_j : circMatch w j = i := by
      rw [← hcm_i]; change (circMatch w * circMatch w) i = i; rw [circMatch_sq_one]; rfl
    exact ⟨hi.2.1, hj.2.1, hji, hcm_i, hcm_j⟩
  exact ⟨hports_iff, hseam, hord⟩

set_option maxHeartbeats 600000 in
/-- Every non-seam-crossing opening `x` of `w` (`circSum w = -r`) matches `y = partnerOpen w x`
WITHOUT wrapping (`x.1 < y.1`), its interior `(x.1, y.1)` is Dyck, and `[x.1, y.1]` avoids
ALL `firstHitNeg w c` (`1 ≤ c ≤ q + r`) and ALL `lastVisit w (-(q+r) + d - 1)` (`1 ≤ d ≤ q`)! -/
lemma non_seam_arc_spec {N r : ℕ} [NeZero N] {w : CircWord N}
    (hr : 1 ≤ r) (hsum : circSum w = -(r : ℤ))
    {x : Fin N} (hx : w x = true)
    (hnot_seam : ∀ d, 1 ≤ d → d ≤ seamCrossCount w →
      x ≠ lastVisit w (-((seamCrossCount w + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))) :
    let y := circMatch w x
    x.1 < y.1 ∧ w y = false ∧
    isDyck (((circToList w).drop (x.1 + 1)).take (y.1 - (x.1 + 1))) ∧
    (∀ c, 1 ≤ c → c ≤ seamCrossCount w + r →
      ¬ (x.1 ≤ (firstHitNeg w c).1 ∧ (firstHitNeg w c).1 ≤ y.1)) ∧
    (∀ d, 1 ≤ d → d ≤ seamCrossCount w →
      let z := lastVisit w (-((seamCrossCount w + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))
      ¬ (x.1 ≤ z.1 ∧ z.1 ≤ y.1)) := by
  have hneg : circSum w < 0 := by omega
  set q := seamCrossCount w
  have hmin_eq : minPref (circToList w) = -((q + r : ℕ) : ℤ) := by
    have := minPref_circToList_eq w; rw [hsum] at this; push_cast; omega
  set Hx := circWalk w 0 x.1
  have hHx_ge : -((q + r : ℕ) : ℤ) ≤ Hx := by
    rw [← hmin_eq]; dsimp only [Hx]; rw [circWalk_eq_wordSum_take w x.2.le]
    exact minPref_le (circToList w) (by rw [circToList_length]; exact x.2.le)
  have hHx1 : circWalk w 0 (x.1 + 1) = Hx + 1 := by
    rw [circWalk_step_fin, hx]; rfl
  -- Existence of a return `t ∈ (x.1, N]` with `circWalk w 0 t = Hx`!
  have hex_ret : ∃ t, x.1 + 1 ≤ t ∧ t ≤ N ∧ circWalk w 0 t = Hx := by
    by_cases hlt : Hx < -(r : ℤ)
    · set d : ℕ := (Hx + ((q + r : ℕ) : ℤ)).toNat + 1
      have hd1 : 1 ≤ d := by omega
      have hdq : d ≤ q := by push_cast at hHx_ge ⊢; omega
      have hHx_eq : Hx = -((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ) := by
        dsimp only [d]; push_cast at hHx_ge ⊢; omega
      have hlv := lastVisit_spec (w := w) (h := Hx) (by rw [hmin_eq]; exact hHx_ge) (by rw [hsum]; exact hlt)
      have hne : x ≠ lastVisit w Hx := by rw [hHx_eq]; exact hnot_seam d hd1 hdq
      have hx_lt_lv : x.1 < (lastVisit w Hx).1 := by
        classical
        have hne_S := exists_lastVisit (w := w) (h := Hx) (by rw [hmin_eq]; exact hHx_ge) (by rw [hsum]; exact hlt)
        have hval : lastVisit w Hx = ((Finset.univ : Finset (Fin N)).filter (fun i => circWalk w 0 i.1 = Hx)).max' hne_S := by
          unfold lastVisit; simp [hne_S]
        have hle := Finset.le_max' ((Finset.univ : Finset (Fin N)).filter (fun i => circWalk w 0 i.1 = Hx)) x
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        rw [← hval] at hle
        exact lt_of_le_of_ne hle (fun heq => hne (Fin.ext heq))
      exact ⟨(lastVisit w Hx).1, by omega, (lastVisit w Hx).2.le, hlv.1⟩
    · exact circWalk_exists_hit_down w 0 (show x.1 + 1 ≤ N by omega) (target := Hx) (by omega)
        (by rw [circWalk_full, hsum]; omega)
  -- Pick minimal `t > x.1` with `circWalk w 0 t = Hx`; then `firstReturnDist w x = t - 1 - x.1`!
  classical
  have hex_nat : ∃ d, 1 ≤ d ∧ d < N - x.1 ∧ circWalk w 0 (x.1 + d + 1) = Hx := by
    obtain ⟨t, ht1, ht2, hteq⟩ := hex_ret
    have ht_ge2 : x.1 + 2 ≤ t := by
      by_contra hlt; have ht' : t = x.1 + 1 := by omega
      rw [ht', hHx1] at hteq; omega
    exact ⟨t - 1 - x.1, by omega, by omega, by rwa [show x.1 + (t - 1 - x.1) + 1 = t by omega]⟩
  set d₀ := Nat.find hex_nat
  have hd₀ := Nat.find_spec hex_nat
  have hwalk_ret : circWalk w x (d₀ + 1) = 0 := by
    have hadd := circWalk_add w 0 x.1 (d₀ + 1)
    rw [zero_add, finOfNat_eq_of_lt x, show x.1 + (d₀ + 1) = x.1 + d₀ + 1 by omega, hd₀.2.2] at hadd
    omega
  have hwalk_gt : ∀ s, 1 ≤ s → s ≤ d₀ → Hx < circWalk w 0 (x.1 + s) := by
    intro s hs1 hsd
    by_contra hle
    push Not at hle
    obtain ⟨t', ht'1, ht'2, ht'eq⟩ := circWalk_exists_hit_down w 0 (show x.1 + 1 ≤ x.1 + s by omega)
      (target := Hx) (by omega) hle
    have ht'_ge2 : x.1 + 2 ≤ t' := by
      by_contra hlt; have ht'' : t' = x.1 + 1 := by omega
      rw [ht'', hHx1] at ht'eq; omega
    have hmin_f := Nat.find_min hex_nat (show t' - 1 - x.1 < d₀ by omega)
    exact hmin_f ⟨by omega, by omega, by rwa [show x.1 + (t' - 1 - x.1) + 1 = t' by omega]⟩
  have hfrd : firstReturnDist w x = d₀ := by
    have hsp := firstReturnDist_spec hneg hx
    have hle : firstReturnDist w x ≤ d₀ := by
      have hex := exists_firstReturn hneg hx
      have hv : firstReturnDist w x = Nat.find hex := by unfold firstReturnDist; simp [hex]
      rw [hv]; exact Nat.find_min' hex ⟨hd₀.1, by omega, hwalk_ret⟩
    by_contra hne
    have hgt := hwalk_gt (firstReturnDist w x + 1) (by omega) (by omega)
    have hadd := circWalk_add w 0 x.1 (firstReturnDist w x + 1)
    rw [zero_add, finOfNat_eq_of_lt x, hsp.2.2.1, add_zero] at hadd
    omega
  have hy_val : (circMatch w x).1 = x.1 + d₀ := by
    rw [circMatch_open hneg hx]; unfold partnerOpen; rw [hfrd]
    simp only [Fin.val_add, finOfNat_val]
    rw [Nat.mod_eq_of_lt (by omega : d₀ < N), Nat.mod_eq_of_lt (by omega : x.1 + d₀ < N)]
  have hy_cl : w (circMatch w x) = false := by
    rw [circMatch_open hneg hx]; exact partnerOpen_is_closing hneg hx
  -- Prove Dyck property of interior `((circToList w).drop (x.1 + 1)).take (y.1 - (x.1 + 1))`!
  have hdyck : isDyck (((circToList w).drop (x.1 + 1)).take ((circMatch w x).1 - (x.1 + 1))) := by
    have htake_sum : ∀ k ≤ d₀ - 1,
        wordSum ((((circToList w).drop (x.1 + 1)).take ((circMatch w x).1 - (x.1 + 1))).take k) =
        circWalk w 0 (x.1 + 1 + k) - (Hx + 1) := by
      intro k hk
      rw [List.take_take, Nat.min_eq_left (by omega)]
      have hdrop_take : ((circToList w).drop (x.1 + 1)).take k =
          ((circToList w).take (x.1 + 1 + k)).drop (x.1 + 1) := by
        rw [List.drop_take, show x.1 + 1 + k - (x.1 + 1) = k by omega]
      have hsplit := List.take_append_drop (x.1 + 1) ((circToList w).take (x.1 + 1 + k))
      rw [List.take_take, Nat.min_eq_left (by omega)] at hsplit
      have hws := congrArg wordSum hsplit
      rw [wordSum_append, ← circWalk_eq_wordSum_take w (by omega), ← circWalk_eq_wordSum_take w (by omega)] at hws
      rw [hdrop_take]; omega
    constructor
    · intro k hk
      have hlen : (((circToList w).drop (x.1 + 1)).take ((circMatch w x).1 - (x.1 + 1))).length = d₀ - 1 := by
        rw [List.length_take, List.length_drop, circToList_length]; omega
      rw [hlen] at hk
      rw [htake_sum k hk]
      have hgt := hwalk_gt (1 + k) (by omega) (by omega)
      rw [show x.1 + (1 + k) = x.1 + 1 + k by omega] at hgt; omega
    · have hlen : (((circToList w).drop (x.1 + 1)).take ((circMatch w x).1 - (x.1 + 1))).length = d₀ - 1 := by
        rw [List.length_take, List.length_drop, circToList_length]; omega
      have h1 := htake_sum (d₀ - 1) le_rfl
      rw [← hlen, List.take_length, hlen] at h1
      have hstep_y := circWalk_step_fin w (circMatch w x)
      rw [hy_cl, hy_val] at hstep_y
      simp only [signVal, Bool.false_eq_true, ite_false] at hstep_y
      have hd0_pos : 1 ≤ d₀ := hd₀.1
      have hd0_eq : circWalk w 0 (x.1 + d₀ + 1) = Hx := hd₀.2.2
      rw [h1, show x.1 + 1 + (d₀ - 1) = x.1 + d₀ by omega]; omega
  -- Prove avoidance of `firstHitNeg` and `lastVisit`!
  have havoid_f : ∀ c, 1 ≤ c → c ≤ q + r →
      ¬ (x.1 ≤ (firstHitNeg w c).1 ∧ (firstHitNeg w c).1 ≤ (circMatch w x).1) := by
    rintro c hc1 hcr ⟨hlo, hhi⟩
    have hf := firstHitNeg_spec (w := w) (c := c) hc1 (by rw [hmin_eq]; push_cast; omega)
    have hlt := hf.2.2.2 x.1 hlo
    have hge : Hx ≤ circWalk w 0 ((firstHitNeg w c).1 + 1) := by
      by_cases heq : (firstHitNeg w c).1 = (circMatch w x).1
      · rw [heq, hy_val, hd₀.2.2]
      · exact (hwalk_gt ((firstHitNeg w c).1 + 1 - x.1) (by omega) (by omega)).le.trans_eq
          (by congr 1; omega)
    omega
  have havoid_l : ∀ d, 1 ≤ d → d ≤ q →
      let z := lastVisit w (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))
      ¬ (x.1 ≤ z.1 ∧ z.1 ≤ (circMatch w x).1) := by
    intro d hd1 hdq
    dsimp only
    rintro ⟨hlo, hhi⟩
    set z := lastVisit w (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))
    have hlo_z : x.1 ≤ z.1 := hlo
    have hhi_z : z.1 ≤ (circMatch w x).1 := hhi
    have hlv := lastVisit_spec (w := w) (h := -((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))
      (by rw [hmin_eq]; omega) (by rw [hsum]; push_cast; omega)
    have hlv1 : circWalk w 0 z.1 = -((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ) := hlv.1
    have hlv_gt : ∀ t, z.1 < t → t ≤ N → -((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ) < circWalk w 0 t := hlv.2.2.2
    have hne : x.1 ≠ z.1 := fun h => hnot_seam d hd1 hdq (Fin.ext h)
    have hlo' : x.1 < z.1 := by omega
    have hhi' : z.1 ≤ x.1 + d₀ := by omega
    have hgt_z := hwalk_gt (z.1 - x.1) (by omega) (by omega)
    rw [show x.1 + (z.1 - x.1) = z.1 by omega] at hgt_z
    have hd0_lt := hd₀.2.1
    have hgt_y := hlv_gt (x.1 + d₀ + 1) (by omega) (by omega)
    rw [hd₀.2.2] at hgt_y; omega
  exact ⟨by omega, hy_cl, hdyck, havoid_f, havoid_l⟩


-- ============================================================================
-- 1b. Upper Linear Split (`Step 1`) & Lower Transform (`Step 2`) + Injective Recovery
-- ============================================================================

/-- **Step 1 upper linear word (`flipUpper wU k`):**
Given `wU : CircWord N` with `circSum wU = -s < 0` and `circMatch wU 0 = 0`, and `k ≤ s`,
keep the first `k` ports (`firstHitNeg wU 1, ..., firstHitNeg wU k`) as `false`,
and flip the last `s - k` ports (`firstHitNeg wU (k + 1), ..., firstHitNeg wU s`) to `true`. -/
noncomputable def flipUpper {N : ℕ} [NeZero N] (wU : CircWord N) (k : ℕ) : CircWord N := by
  classical
  exact fun i =>
    if circMatch wU i = i ∧ circWalk wU 0 (i.1 + 1) < -(k : ℤ) then true else wU i

/-- Exact height-walk identity and unique recovery of `(wU, k)` from `flipUpper wU k` (`Step 1`). -/
lemma flipUpper_spec {N s : ℕ} [NeZero N] {wU : CircWord N}
    (hs : 1 ≤ s) (hsum : circSum wU = -(s : ℤ)) (h0 : circMatch wU 0 = 0)
    {k : ℕ} (hk : k ≤ s) :
    let wLin := flipUpper wU k
    -- (1) Exact minimum prefix sum `-k` and total sum `s - 2k`:
    minPref (circToList wLin) = -(k : ℤ) ∧
    circSum wLin = (s : ℤ) - 2 * (k : ℤ) ∧
    -- (2) First `k` ports are record lows of `wLin`, last `s - k` ports are `lastVisit`s of `wLin`:
    (∀ j, 1 ≤ j → j ≤ k →
      wLin (firstHitNeg wU j) = false ∧
      ∀ t ≤ (firstHitNeg wU j).1, circWalk wLin 0 ((firstHitNeg wU j).1 + 1) < circWalk wLin 0 t) ∧
    (∀ m, m < s - k →
      firstHitNeg wU (k + m + 1) = lastVisit wLin (-(k : ℤ) + (m : ℤ)) ∧
      wLin (firstHitNeg wU (k + m + 1)) = true ∧
      ∀ t, (firstHitNeg wU (k + m + 1)).1 < t → t ≤ N →
        circWalk wLin 0 (firstHitNeg wU (k + m + 1)).1 < circWalk wLin 0 t) ∧
    -- (3) Exact agreement on all non-port sites of `wU`:
    (∀ i : Fin N, circMatch wU i ≠ i → wLin i = wU i) := by
  classical
  have hneg : circSum wU < 0 := by omega
  have hmin_U : endsAtMin (circToList wU) := endsAtMin_of_port_zero hneg h0
  have hq0 : seamCrossCount wU = 0 := by
    have h1 := (endsAtMin_iff_minPref_eq (circToList wU)).mp hmin_U
    have h2 := seamCrossCount_eq_sub wU
    rw [wordSum_circToList] at h1; omega
  have hmin_eq : minPref (circToList wU) = -(s : ℤ) := by
    have := (endsAtMin_iff_minPref_eq (circToList wU)).mp hmin_U
    rwa [wordSum_circToList, hsum] at this
  have hps := ports_and_seam_arcs_spec hs hsum
  simp only [hq0, zero_add] at hps
  set wLin := flipUpper wU k
  -- Characterization of flipped sites: `i` is flipped iff `∃ m < s - k, i = firstHitNeg wU (k + m + 1)`!
  have hflip_iff : ∀ i : Fin N,
      (circMatch wU i = i ∧ circWalk wU 0 (i.1 + 1) < -(k : ℤ)) ↔
      ∃ m < s - k, i = firstHitNeg wU (k + m + 1) := by
    intro i
    constructor
    · rintro ⟨hfix, hlt⟩
      obtain ⟨j, hj1, hjs, rfl⟩ := (hps.1 i).mp hfix
      have hf := firstHitNeg_spec (w := wU) hj1 (by rw [hmin_eq]; omega)
      rw [hf.1] at hlt
      exact ⟨j - k - 1, by omega, by congr 1; omega⟩
    · rintro ⟨m, hm, rfl⟩
      have hf := firstHitNeg_spec (w := wU) (c := k + m + 1) (by omega) (by rw [hmin_eq]; omega)
      exact ⟨(hps.1 _).mpr ⟨k + m + 1, by omega, by omega, rfl⟩, by rw [hf.1]; omega⟩
  -- For any `t ≤ N`, let `c(t)` count flipped sites `< t`:
  let c : ℕ → ℕ := fun t => ((Finset.range (s - k)).filter (fun m => (firstHitNeg wU (k + m + 1)).1 < t)).card
  have hc_step : ∀ i : Fin N,
      circWalk wLin 0 (i.1 + 1) - circWalk wU 0 (i.1 + 1) =
        (circWalk wLin 0 i.1 - circWalk wU 0 i.1) +
        if ∃ m < s - k, i = firstHitNeg wU (k + m + 1) then 2 else 0 := by
    intro i
    rw [circWalk_step_fin wLin i, circWalk_step_fin wU i]
    dsimp only [wLin, flipUpper]
    by_cases hf : circMatch wU i = i ∧ circWalk wU 0 (i.1 + 1) < -(k : ℤ)
    · have hex := (hflip_iff i).mp hf
      rw [ite_eq_left hf, ite_eq_left hex]
      have hwf : wU i = false := ((circMatch_fixed_iff hneg i).mp hf.1).1
      rw [hwf]; simp [signVal]; ring
    · have hnex : ¬ ∃ m < s - k, i = firstHitNeg wU (k + m + 1) := fun h => hf ((hflip_iff i).mpr h)
      rw [ite_eq_right hf, ite_eq_right hnex]; ring
  have hwalk_rel : ∀ t ≤ N, circWalk wLin 0 t = circWalk wU 0 t + 2 * (c t : ℤ) := by
    intro t ht
    induction t with
    | zero => simp [c, circWalk_zero]
    | succ t ih =>
      have h1 := ih (by omega)
      have h2 := hc_step ⟨t, by omega⟩
      have hc_succ : c (t + 1) = c t + if ∃ m < s - k, (⟨t, by omega⟩ : Fin N) = firstHitNeg wU (k + m + 1) then 1 else 0 := by
        by_cases hex : ∃ m < s - k, (⟨t, by omega⟩ : Fin N) = firstHitNeg wU (k + m + 1)
        · rw [ite_eq_left hex]
          obtain ⟨m₀, hm₀, heq₀⟩ := hex
          have hset : (Finset.range (s - k)).filter (fun m => (firstHitNeg wU (k + m + 1)).1 < t + 1) =
              insert m₀ ((Finset.range (s - k)).filter (fun m => (firstHitNeg wU (k + m + 1)).1 < t)) := by
            ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
            constructor
            · rintro ⟨hm, hlt⟩
              by_cases hmt : (firstHitNeg wU (k + m + 1)).1 < t
              · exact Or.inr ⟨hm, hmt⟩
              · left
                have heqv : (firstHitNeg wU (k + m + 1)).1 = (firstHitNeg wU (k + m₀ + 1)).1 := by
                  have := congrArg Fin.val heq₀; dsimp only at this; omega
                by_contra hne
                rcases lt_or_gt_of_ne hne with h1' | h2'
                · have := firstHitNeg_strictMono (w := wU) (by omega) (show k + m + 1 < k + m₀ + 1 by omega)
                    (by rw [hmin_eq]; omega)
                  omega
                · have := firstHitNeg_strictMono (w := wU) (by omega) (show k + m₀ + 1 < k + m + 1 by omega)
                    (by rw [hmin_eq]; omega)
                  omega
            · rintro (rfl | ⟨hm, hlt⟩)
              · exact ⟨hm₀, by have := congrArg Fin.val heq₀; dsimp only at this; omega⟩
              · exact ⟨hm, by omega⟩
          have hnot : m₀ ∉ (Finset.range (s - k)).filter (fun m => (firstHitNeg wU (k + m + 1)).1 < t) := by
            simp only [Finset.mem_filter, Finset.mem_range, not_and]
            intro _; have := congrArg Fin.val heq₀; dsimp only at this; omega
          dsimp only [c]; rw [hset, Finset.card_insert_of_notMem hnot]
        · rw [ite_eq_right hex, add_zero]
          dsimp only [c]; congr 1; ext m
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hm, hlt⟩
            refine ⟨hm, ?_⟩
            by_contra hge
            exact hex ⟨m, hm, Fin.ext (by dsimp only; omega)⟩
          · rintro ⟨hm, hlt⟩; exact ⟨hm, by omega⟩
      dsimp only at h2
      rw [hc_succ]; split_ifs at h2 ⊢ <;> push_cast <;> omega
  -- Key monotonicity bound on `circWalk wLin 0 t`:
  -- For ANY `t ≤ N`, `c t = m` implies `-(k + m : ℤ) ≤ circWalk wU 0 t`, hence `circWalk wLin 0 t ≥ -k + m ≥ -k`!
  have hge_c : ∀ t ≤ N, -((k + c t : ℕ) : ℤ) ≤ circWalk wU 0 t := by
    intro t ht
    by_cases hct : c t < s - k
    · -- `c t` is NOT in the filter (since filter is an initial segment of `range (s - k)` by strictMono!),
      -- so `t ≤ (firstHitNeg wU (k + c t + 1)).1`!
      have hle_fh : t ≤ (firstHitNeg wU (k + c t + 1)).1 := by
        by_contra hgt
        have hsub : Finset.range (c t + 1) ⊆
            (Finset.range (s - k)).filter (fun m => (firstHitNeg wU (k + m + 1)).1 < t) := by
          intro m hm
          have hm_lt := Finset.mem_range.mp hm
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
          rcases lt_or_eq_of_le (show m ≤ c t by omega) with hlt | rfl
          · exact lt_trans (firstHitNeg_strictMono (w := wU) (by omega) (show k + m + 1 < k + c t + 1 by omega)
              (by rw [hmin_eq]; omega)) (by omega)
          · omega
        have := Finset.card_le_card hsub
        rw [Finset.card_range] at this; dsimp only [c] at this; omega
      have hf := firstHitNeg_spec (w := wU) (c := k + c t + 1) (by omega) (by rw [hmin_eq]; omega)
      have hgt_w := hf.2.2.2 t hle_fh
      push_cast at hgt_w ⊢; omega
    · have hceq : c t = s - k := by
        have hle : c t ≤ s - k := by
          calc c t ≤ (Finset.range (s - k)).card := Finset.card_filter_le _ _
            _ = s - k := Finset.card_range _
        omega
      have hge := hmin_U t (by rw [circToList_length]; exact ht)
      rw [wordSum_circToList, hsum, ← circWalk_eq_wordSum_take wU ht] at hge
      rw [hceq]; push_cast; omega
  have hLin_ge : ∀ t ≤ N, -(k : ℤ) + (c t : ℤ) ≤ circWalk wLin 0 t := by
    intro t ht
    rw [hwalk_rel t ht]
    have := hge_c t ht; push_cast at this; omega
  have hsum_Lin : circSum wLin = (s : ℤ) - 2 * (k : ℤ) := by
    have hcN : c N = s - k := by
      dsimp only [c]
      rw [Finset.filter_true_of_mem (fun m _ => (firstHitNeg wU (k + m + 1)).2), Finset.card_range]
    have h := hwalk_rel N le_rfl
    rw [circWalk_full, circWalk_full, hsum, hcN] at h
    omega
  have hmin_Lin : minPref (circToList wLin) = -(k : ℤ) := by
    apply le_antisymm
    · by_cases hk0 : k = 0
      · subst hk0; simpa using minPref_nonpos (circToList wLin)
      · have hf := firstHitNeg_spec (w := wU) (c := k) (by omega) (by rw [hmin_eq]; omega)
        have hct0 : c ((firstHitNeg wU k).1 + 1) = 0 := by
          dsimp only [c]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro m hm
          have hm' := Finset.mem_range.mp hm
          have hlt := firstHitNeg_strictMono (w := wU) (by omega) (show k < k + m + 1 by omega)
            (by rw [hmin_eq]; omega)
          omega
        have hrel := hwalk_rel ((firstHitNeg wU k).1 + 1) (firstHitNeg wU k).2
        rw [hf.1, hct0] at hrel
        simp only [Nat.cast_zero, mul_zero, add_zero] at hrel
        have hle := minPref_le (circToList wLin) (t := (firstHitNeg wU k).1 + 1)
          (by rw [circToList_length]; exact (firstHitNeg wU k).2)
        rw [← circWalk_eq_wordSum_take wLin (firstHitNeg wU k).2, hrel] at hle
        exact hle
    · obtain ⟨t, ht, hteq⟩ := exists_minPref (circToList wLin)
      rw [circToList_length] at ht
      rw [← circWalk_eq_wordSum_take wLin ht] at hteq
      have := hLin_ge t ht; omega
  -- Exact value of `c` at `(firstHitNeg wU (k + m + 1)).1` is `m`, and for `t > ...` is `≥ m + 1`!
  have hc_at : ∀ m < s - k, c (firstHitNeg wU (k + m + 1)).1 = m := by
    intro m hm
    have heq_set : (Finset.range (s - k)).filter (fun j => (firstHitNeg wU (k + j + 1)).1 < (firstHitNeg wU (k + m + 1)).1) =
        Finset.range m := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hj, hlt⟩
        by_contra hge
        rcases lt_or_eq_of_le (show m ≤ j by omega) with h | rfl
        · have := firstHitNeg_strictMono (w := wU) (by omega) (show k + m + 1 < k + j + 1 by omega)
            (by rw [hmin_eq]; omega)
          omega
        · omega
      · intro hj
        exact ⟨by omega, firstHitNeg_strictMono (w := wU) (by omega) (show k + j + 1 < k + m + 1 by omega)
          (by rw [hmin_eq]; omega)⟩
    dsimp only [c]; rw [heq_set, Finset.card_range]
  have hc_after : ∀ m < s - k, ∀ t, (firstHitNeg wU (k + m + 1)).1 < t → m + 1 ≤ c t := by
    intro m hm t ht
    have hsub : Finset.range (m + 1) ⊆ (Finset.range (s - k)).filter (fun j => (firstHitNeg wU (k + j + 1)).1 < t) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rcases lt_or_eq_of_le (show j ≤ m by omega) with hlt | rfl
      · exact lt_trans (firstHitNeg_strictMono (w := wU) (by omega) (show k + j + 1 < k + m + 1 by omega)
          (by rw [hmin_eq]; omega)) ht
      · exact ht
    have := Finset.card_le_card hsub; rwa [Finset.card_range] at this
  refine ⟨hmin_Lin, hsum_Lin, ?_, ?_, ?_⟩
  · intro j hj1 hjk
    have hf := firstHitNeg_spec (w := wU) hj1 (by rw [hmin_eq]; omega)
    have hct_zero : ∀ t ≤ (firstHitNeg wU j).1 + 1, c t = 0 := by
      intro t ht
      dsimp only [c]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m hm
      have hm' := Finset.mem_range.mp hm
      have hlt := firstHitNeg_strictMono (w := wU) hj1 (show j < k + m + 1 by omega)
        (by rw [hmin_eq]; omega)
      omega
    have hw_eq : wLin (firstHitNeg wU j) = false := by
      dsimp only [wLin, flipUpper]
      rw [ite_eq_right (by rw [hf.1]; omega)]; exact hf.2.1
    refine ⟨hw_eq, fun t ht => ?_⟩
    have h1 := hwalk_rel ((firstHitNeg wU j).1 + 1) (firstHitNeg wU j).2
    have h2 := hwalk_rel t (by omega)
    rw [hct_zero _ le_rfl, hf.1] at h1
    rw [hct_zero t (by omega)] at h2
    have hgt := hf.2.2.2 t ht
    omega
  · intro m hm
    have hf := firstHitNeg_spec (w := wU) (c := k + m + 1) (by omega) (by rw [hmin_eq]; omega)
    have hH_at : circWalk wLin 0 (firstHitNeg wU (k + m + 1)).1 = -(k : ℤ) + (m : ℤ) := by
      have h1 := hwalk_rel (firstHitNeg wU (k + m + 1)).1 (firstHitNeg wU (k + m + 1)).2.le
      rw [hc_at m hm, hf.2.2.1] at h1; push_cast at h1; omega
    have hH_gt : ∀ t, (firstHitNeg wU (k + m + 1)).1 < t → t ≤ N → -(k : ℤ) + (m : ℤ) < circWalk wLin 0 t := by
      intro t ht1 ht2
      have := hLin_ge t ht2
      have := hc_after m hm t ht1
      omega
    have hlv_eq : firstHitNeg wU (k + m + 1) = lastVisit wLin (-(k : ℤ) + (m : ℤ)) := by
      have hlv := lastVisit_spec (w := wLin) (h := -(k : ℤ) + (m : ℤ))
        (by rw [hmin_Lin]; omega) (by rw [hsum_Lin]; omega)
      by_contra hne
      rcases lt_or_gt_of_ne (show (firstHitNeg wU (k + m + 1)).1 ≠ (lastVisit wLin (-(k : ℤ) + (m : ℤ))).1
          from fun h => hne (Fin.ext h)) with hlt | hgt
      · have := hH_gt _ hlt (lastVisit wLin _).2.le; omega
      · have := hlv.2.2.2 _ hgt (firstHitNeg wU (k + m + 1)).2.le; omega
    have hw_t : wLin (firstHitNeg wU (k + m + 1)) = true := by
      dsimp only [wLin, flipUpper]
      rw [ite_eq_left ((hflip_iff _).mpr ⟨m, hm, rfl⟩)]
    exact ⟨hlv_eq, hw_t, fun t ht1 ht2 => by rw [hH_at]; exact hH_gt t ht1 ht2⟩
  · intro i hne
    dsimp only [wLin, flipUpper]
    rw [ite_eq_right (fun h => hne h.1)]

/-- **Step 1 injectivity:** On pairs `(wU, k)` with `circSum wU < 0`, `circMatch wU 0 = 0`, and
`k ≤ (-circSum wU).toNat`, the map `(wU, k) ↦ flipUpper wU k` is injective! -/
theorem flipUpper_injective {N : ℕ} [NeZero N]
    {wU₁ wU₂ : CircWord N} {k₁ k₂ : ℕ}
    (hneg₁ : circSum wU₁ < 0) (h0₁ : circMatch wU₁ 0 = 0) (hk₁ : k₁ ≤ (-circSum wU₁).toNat)
    (hneg₂ : circSum wU₂ < 0) (h0₂ : circMatch wU₂ 0 = 0) (hk₂ : k₂ ≤ (-circSum wU₂).toNat)
    (heq : flipUpper wU₁ k₁ = flipUpper wU₂ k₂) :
    wU₁ = wU₂ ∧ k₁ = k₂ := by
  set s₁ := (-circSum wU₁).toNat
  set s₂ := (-circSum wU₂).toNat
  have hs₁ : 1 ≤ s₁ := by omega
  have hs₂ : 1 ≤ s₂ := by omega
  have hsum₁ : circSum wU₁ = -(s₁ : ℤ) := by omega
  have hsum₂ : circSum wU₂ = -(s₂ : ℤ) := by omega
  have sp₁ := flipUpper_spec hs₁ hsum₁ h0₁ hk₁
  have sp₂ := flipUpper_spec hs₂ hsum₂ h0₂ hk₂
  rw [heq] at sp₁
  have hk_eq : k₁ = k₂ := by omega
  have hs_eq : s₁ = s₂ := by omega
  subst hk_eq
  refine ⟨?_, rfl⟩
  -- Every site `i` is flipped in `wU₁` iff `∃ m < s₁ - k₁, i = lastVisit (flipUpper wU₂ k₁) (-k₁ + m)` iff flipped in `wU₂`!
  funext i
  have hmin₁ : minPref (circToList wU₁) = -(s₁ : ℤ) := by
    have := (endsAtMin_iff_minPref_eq (circToList wU₁)).mp (endsAtMin_of_port_zero hneg₁ h0₁)
    rwa [wordSum_circToList, hsum₁] at this
  have hmin₂ : minPref (circToList wU₂) = -(s₂ : ℤ) := by
    have := (endsAtMin_iff_minPref_eq (circToList wU₂)).mp (endsAtMin_of_port_zero hneg₂ h0₂)
    rwa [wordSum_circToList, hsum₂] at this
  have hq₁ : seamCrossCount wU₁ = 0 := by
    have := seamCrossCount_eq_sub wU₁; rw [hsum₁, hmin₁] at this; omega
  have hq₂ : seamCrossCount wU₂ = 0 := by
    have := seamCrossCount_eq_sub wU₂; rw [hsum₂, hmin₂] at this; omega
  have hps₁ := ports_and_seam_arcs_spec hs₁ hsum₁
  have hps₂ := ports_and_seam_arcs_spec hs₂ hsum₂
  simp only [hq₁, hq₂, zero_add] at hps₁ hps₂
  by_cases hm : ∃ m < s₁ - k₁, i = lastVisit (flipUpper wU₂ k₁) (-(k₁ : ℤ) + (m : ℤ))
  · obtain ⟨m, hm_lt, rfl⟩ := hm
    have h1 := (sp₁.2.2.2.1 m hm_lt).1
    have h2 := (sp₂.2.2.2.1 m (hs_eq ▸ hm_lt)).1
    conv_lhs => rw [← h1]
    conv_rhs => rw [← h2]
    have hf1 := firstHitNeg_spec (w := wU₁) (c := k₁ + m + 1) (by omega) (by rw [hmin₁]; omega)
    have hf2 := firstHitNeg_spec (w := wU₂) (c := k₁ + m + 1) (by omega) (by rw [hmin₂]; omega)
    rw [hf1.2.1, hf2.2.1]
  · have h1 : wU₁ i = flipUpper wU₁ k₁ i := by
      dsimp only [flipUpper]
      rw [ite_eq_right]
      rintro ⟨hfix, hlt⟩
      obtain ⟨j, hj1, hjs, rfl⟩ := (hps₁.1 i).mp hfix
      have hf := firstHitNeg_spec (w := wU₁) hj1 (by rw [hmin₁]; omega)
      rw [hf.1] at hlt
      exact hm ⟨j - k₁ - 1, by omega, by
        have := (sp₁.2.2.2.1 (j - k₁ - 1) (by omega)).1
        rwa [show k₁ + (j - k₁ - 1) + 1 = j by omega] at this⟩
    have h2 : wU₂ i = flipUpper wU₂ k₁ i := by
      dsimp only [flipUpper]
      rw [ite_eq_right]
      rintro ⟨hfix, hlt⟩
      obtain ⟨j, hj1, hjs, rfl⟩ := (hps₂.1 i).mp hfix
      have hf := firstHitNeg_spec (w := wU₂) hj1 (by rw [hmin₂]; omega)
      rw [hf.1] at hlt
      exact hm ⟨j - k₁ - 1, by omega, by
        have := (sp₂.2.2.2.1 (j - k₁ - 1) (by omega)).1
        rwa [show k₁ + (j - k₁ - 1) + 1 = j by omega] at this⟩
    rw [h1, h2, heq]

/-- **Step 2 lower split length `n_L`:** position immediately after the `(p + l)`-th lower port
`firstHitNeg wL (seamCrossCount wL + p + l)`. -/
noncomputable def lowerSplitLen {N : ℕ} [NeZero N] (wL : CircWord N) (p l : ℕ) : ℕ :=
  (firstHitNeg wL (seamCrossCount wL + p + l)).1 + 1

/-- **Step 2 transformed lower word (`lowerTransform wL r p l`):**
Flips `firstHitNeg wL c` (`1 ≤ c ≤ q + p + l`) from `false` to `true`,
and flips `lastVisit wL (-(q + r) + c - 1)` (`1 ≤ c ≤ q`) from `true` to `false`. -/
noncomputable def lowerTransform {N : ℕ} [NeZero N] (wL : CircWord N) (r p l : ℕ) : CircWord N := by
  classical
  let q := seamCrossCount wL
  exact fun i =>
    if (∃ c, 1 ≤ c ∧ c ≤ q + p + l ∧ i = firstHitNeg wL c) then true
    else if (∃ d, 1 ≤ d ∧ d ≤ q ∧ i = lastVisit wL (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))) then false
    else wL i

/-- Left and right exterior lower words produced by Step 2 (lengths `n_L` and `N - n_L`). -/
noncomputable def lowerLeftWord {N : ℕ} [NeZero N] (wL : CircWord N) (r p l : ℕ) : List Bool :=
  (circToList (lowerTransform wL r p l)).take (lowerSplitLen wL p l)

noncomputable def lowerRightWord {N : ℕ} [NeZero N] (wL : CircWord N) (r p l : ℕ) : List Bool :=
  (circToList (lowerTransform wL r p l)).drop (lowerSplitLen wL p l)

/-- **Master height-walk & recovery theorem for Step 2 (`lowerLeftWord` & `lowerRightWord`):**
For `r = 2*p + l + t` (`p ≥ 1`), `circSum wL = -r`, `q = seamCrossCount wL`, `n_L = lowerSplitLen wL p l`,
`L_w = lowerLeftWord wL r p l`, `R_w = lowerRightWord wL r p l`:
1. `1 ≤ n_L ∧ n_L < N`, `L_w.length = n_L`, `R_w.length = N - n_L`.
2. **Left outward minimum:** `wordSum L_w = +(l + p + q)` and `∀ u ≤ n_L, 0 ≤ wordSum (L_w.take u)`
   (equivalently, `negWord L_w.reverse` ends at its minimum `-(l + p + q)`!).
3. **Right outward minimum:** `wordSum R_w = -(t + p + q)` and `endsAtMin R_w`!
4. **Dyck concatenation:** for ANY `wI` with `minPref wI = -l` and `wordSum wI = t - l`,
   `isDyck (L_w ++ wI ++ R_w)`!
5. **Exact seam-arc heights in `L_w ++ wI ++ R_w`:**
   for `1 ≤ c ≤ q`, `j := firstHitNeg wL (q + 1 - c)` (`j.1 < n_L`) and
   `i := lastVisit wL (-(q + r) + c - 1)` (`n_L ≤ i.1`) have matching endpoints with Dyck interior!
6. **Unique recovery:** `L_w`, `R_w`, and `q` uniquely determine `wL`! -/
theorem lowerTransform_spec {N r p l t : ℕ} [NeZero N] {wL : CircWord N}
    (hp : 1 ≤ p) (hr_eq : r = 2 * p + l + t) (hsum : circSum wL = -(r : ℤ)) :
    let q := seamCrossCount wL
    let nL := lowerSplitLen wL p l
    let Lw := lowerLeftWord wL r p l
    let Rw := lowerRightWord wL r p l
    (1 ≤ nL ∧ nL < N ∧ Lw.length = nL ∧ Rw.length = N - nL) ∧
    (wordSum Lw = ((l + p + q : ℕ) : ℤ) ∧ ∀ u ≤ nL, 0 ≤ wordSum (Lw.take u)) ∧
    (wordSum Rw = -((t + p + q : ℕ) : ℤ) ∧ endsAtMin Rw) ∧
    (∀ c, 1 ≤ c → c ≤ q + p + l →
      (firstHitNeg wL c).1 < nL ∧
      wordSum (Lw.take (firstHitNeg wL c).1) = ((c - 1 : ℕ) : ℤ) ∧
      ∀ u, (firstHitNeg wL c).1 < u → u ≤ nL → ((c - 1 : ℕ) : ℤ) < wordSum (Lw.take u)) ∧
    (∀ d, 1 ≤ d → d ≤ q →
      let z := lastVisit wL (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))
      nL ≤ z.1 ∧
      wordSum (Rw.take (z.1 - nL + 1)) = -((p + t + d : ℕ) : ℤ) ∧
      ∀ u ≤ z.1 - nL, -((p + t + d : ℕ) : ℤ) < wordSum (Rw.take u)) := by
  classical
  have hr1 : 1 ≤ r := by omega
  set q := seamCrossCount wL
  have hmin_eq : minPref (circToList wL) = -((q + r : ℕ) : ℤ) := by
    have := minPref_circToList_eq wL; rw [hsum] at this; push_cast; omega
  have hps := ports_and_seam_arcs_spec hr1 hsum
  set nL := lowerSplitLen wL p l
  set wT := lowerTransform wL r p l
  set Lw := lowerLeftWord wL r p l
  set Rw := lowerRightWord wL r p l
  -- `1 ≤ nL < N` because `firstHitNeg wL (q + p + l) < firstHitNeg wL (q + r) < N`!
  have hnL_def : nL = (firstHitNeg wL (q + p + l)).1 + 1 := rfl
  have hnL_lt : nL < N := by
    have hlt := firstHitNeg_strictMono (w := wL) (c₁ := q + p + l) (c₂ := q + r)
      (by omega) (by omega) (by rw [hmin_eq])
    have hltN := (firstHitNeg wL (q + r)).2
    omega
  have hnL_ge1 : 1 ≤ nL := by omega
  have hLw_len : Lw.length = nL := by
    dsimp only [Lw, lowerLeftWord]; rw [List.length_take, circToList_length]; omega
  have hRw_len : Rw.length = N - nL := by
    dsimp only [Rw, lowerRightWord]; rw [List.length_drop, circToList_length]
  -- Left flip positions are strictly `< nL`, right flip positions are `≥ nL`!
  have hleft_lt : ∀ c, 1 ≤ c → c ≤ q + p + l → (firstHitNeg wL c).1 < nL := by
    intro c hc1 hcu
    rcases lt_or_eq_of_le hcu with hlt | rfl
    · have := firstHitNeg_strictMono (w := wL) hc1 hlt (by rw [hmin_eq]; push_cast; omega)
      omega
    · omega
  have hright_ge : ∀ d, 1 ≤ d → d ≤ q → nL ≤ (lastVisit wL (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))).1 := by
    intro d hd1 hdq
    have hlt : (firstHitNeg wL (q + p + l)).1 < (lastVisit wL (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))).1 :=
      hps.2.2 (q + p + l) d (by omega) (by omega) hd1 hdq
    omega
  -- Left walk formula: `wordSum (Lw.take u) = circWalk wL 0 u + 2 * cL u` for `u ≤ nL`!
  let cL : ℕ → ℕ := fun u => ((Finset.Icc 1 (q + p + l)).filter (fun c => (firstHitNeg wL c).1 < u)).card
  have hL_rel : ∀ u ≤ nL, wordSum (Lw.take u) = circWalk wL 0 u + 2 * (cL u : ℤ) := by
    intro u hu
    induction u with
    | zero => simp [cL, wordSum, circWalk_zero]
    | succ u ih =>
      have h1 := ih (by omega)
      have hstep_L : wordSum (Lw.take (u + 1)) = wordSum (Lw.take u) + signVal (wT ⟨u, by omega⟩) := by
        rw [wordSum_take_step Lw (by rw [hLw_len]; omega)]
        congr 2
        simp only [Lw, lowerLeftWord, List.getElem_take, circToList, List.getElem_ofFn]; rfl
      have hstep_w : circWalk wL 0 (u + 1) = circWalk wL 0 u + signVal (wL ⟨u, by omega⟩) :=
        circWalk_step_fin wL ⟨u, by omega⟩
      have hnot_R : ¬ ∃ d, 1 ≤ d ∧ d ≤ q ∧ (⟨u, by omega⟩ : Fin N) =
          lastVisit wL (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ)) := by
        rintro ⟨d, hd1, hdq, heq⟩
        have hge := hright_ge d hd1 hdq
        have := congrArg Fin.val heq; dsimp only at this; omega
      by_cases hex : ∃ c, 1 ≤ c ∧ c ≤ q + p + l ∧ (⟨u, by omega⟩ : Fin N) = firstHitNeg wL c
      · obtain ⟨c₀, hc1, hcu, heq₀⟩ := hex
        have hwT : wT ⟨u, by omega⟩ = true := by dsimp only [wT, lowerTransform]; rw [ite_eq_left ⟨c₀, hc1, hcu, heq₀⟩]
        have hwL : wL ⟨u, by omega⟩ = false := by
          rw [heq₀]; exact (firstHitNeg_spec (w := wL) hc1 (by rw [hmin_eq]; push_cast; omega)).2.1
        have hcL_succ : cL (u + 1) = cL u + 1 := by
          have hset : (Finset.Icc 1 (q + p + l)).filter (fun c => (firstHitNeg wL c).1 < u + 1) =
              insert c₀ ((Finset.Icc 1 (q + p + l)).filter (fun c => (firstHitNeg wL c).1 < u)) := by
            ext c; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
            constructor
            · rintro ⟨⟨hc1', hcu'⟩, hlt⟩
              by_cases hct : (firstHitNeg wL c).1 < u
              · exact Or.inr ⟨⟨hc1', hcu'⟩, hct⟩
              · left
                have heqv : (firstHitNeg wL c).1 = (firstHitNeg wL c₀).1 := by
                  have := congrArg Fin.val heq₀; dsimp only at this; omega
                by_contra hne
                rcases lt_or_gt_of_ne hne with h' | h'
                · have := firstHitNeg_strictMono (w := wL) hc1' h' (by rw [hmin_eq]; push_cast; omega); omega
                · have := firstHitNeg_strictMono (w := wL) hc1 h' (by rw [hmin_eq]; push_cast; omega); omega
            · rintro (rfl | ⟨hI, hlt⟩)
              · exact ⟨⟨hc1, hcu⟩, by have := congrArg Fin.val heq₀; dsimp only at this; omega⟩
              · exact ⟨hI, by omega⟩
          have hnot : c₀ ∉ (Finset.Icc 1 (q + p + l)).filter (fun c => (firstHitNeg wL c).1 < u) := by
            simp only [Finset.mem_filter, Finset.mem_Icc, not_and]
            intro _; have := congrArg Fin.val heq₀; dsimp only at this; omega
          dsimp only [cL]; rw [hset, Finset.card_insert_of_notMem hnot]
        rw [hstep_L, hwT, h1, hstep_w, hwL, hcL_succ]; simp [signVal]; ring
      · have hwT : wT ⟨u, by omega⟩ = wL ⟨u, by omega⟩ := by
          dsimp only [wT, lowerTransform]; rw [ite_eq_right hex, ite_eq_right hnot_R]
        have hcL_eq : cL (u + 1) = cL u := by
          dsimp only [cL]; congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hc1, hcu⟩, hlt⟩
            refine ⟨⟨hc1, hcu⟩, ?_⟩
            by_contra hge; exact hex ⟨c, hc1, hcu, Fin.ext (by dsimp only; omega)⟩
          · rintro ⟨hI, hlt⟩; exact ⟨hI, by omega⟩
        rw [hstep_L, hwT, h1, hstep_w, hcL_eq]; ring
  -- Lower bound `cL u ≤ wordSum (Lw.take u)` for all `u ≤ nL`:
  have hL_ge_cL : ∀ u ≤ nL, (cL u : ℤ) ≤ wordSum (Lw.take u) := by
    intro u hu
    rw [hL_rel u hu]
    by_cases hlt : cL u < q + p + l
    · have hle_fh : u ≤ (firstHitNeg wL (cL u + 1)).1 := by
        by_contra hgt
        have hsub : Finset.Icc 1 (cL u + 1) ⊆
            (Finset.Icc 1 (q + p + l)).filter (fun c => (firstHitNeg wL c).1 < u) := by
          intro c hc
          have hc' := Finset.mem_Icc.mp hc
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc'.1, by omega⟩, ?_⟩
          rcases lt_or_eq_of_le hc'.2 with h' | rfl
          · exact lt_trans (firstHitNeg_strictMono (w := wL) hc'.1 h' (by rw [hmin_eq]; push_cast; omega)) (by omega)
          · omega
        have := Finset.card_le_card hsub
        simp only [Nat.card_Icc] at this; dsimp only [cL] at this; omega
      have hf := firstHitNeg_spec (w := wL) (c := cL u + 1) (by omega) (by rw [hmin_eq]; push_cast; omega)
      have hgt := hf.2.2.2 u hle_fh
      push_cast at hgt; omega
    · have hceq : cL u = q + p + l := by
        have hle : cL u ≤ q + p + l := by
          calc cL u ≤ (Finset.Icc 1 (q + p + l)).card := Finset.card_filter_le _ _
            _ = q + p + l := by simp
        omega
      -- `u = nL` because `cL u = q + p + l` implies `(firstHitNeg (q+p+l)).1 < u ≤ nL = (firstHitNeg (q+p+l)).1 + 1`!
      have hu_eq : u = nL := by
        have hmem : q + p + l ∈ (Finset.Icc 1 (q + p + l)).filter (fun c => (firstHitNeg wL c).1 < u) := by
          have hcard_le : (Finset.Icc 1 (q + p + l)).card ≤ ((Finset.Icc 1 (q + p + l)).filter (fun c => (firstHitNeg wL c).1 < u)).card := by
            rw [Nat.card_Icc]; change _ ≤ cL u; omega
          have heq_f := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard_le
          rw [heq_f]; exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        have hlt_u := (Finset.mem_filter.mp hmem).2
        omega
      rw [hceq, hu_eq]
      have hf := firstHitNeg_spec (w := wL) (c := q + p + l) (by omega) (by rw [hmin_eq]; push_cast; omega)
      have h1 := hf.1; rw [hnL_def, h1]; push_cast; omega
  have hcL_nL : cL nL = q + p + l := by
    dsimp only [cL]
    rw [Finset.filter_true_of_mem (fun c hc => hleft_lt c (Finset.mem_Icc.mp hc).1 (Finset.mem_Icc.mp hc).2)]
    simp
  have hLw_sum : wordSum Lw = ((l + p + q : ℕ) : ℤ) := by
    have h := hL_rel nL le_rfl
    rw [← hLw_len, List.take_length, hLw_len, hcL_nL] at h
    have hf := firstHitNeg_spec (w := wL) (c := q + p + l) (by omega) (by rw [hmin_eq]; push_cast; omega)
    dsimp only [nL, lowerSplitLen] at h; rw [hf.1] at h; push_cast at h ⊢; omega
  have hLw_last : ∀ c, 1 ≤ c → c ≤ q + p + l →
      (firstHitNeg wL c).1 < nL ∧
      wordSum (Lw.take (firstHitNeg wL c).1) = ((c - 1 : ℕ) : ℤ) ∧
      ∀ u, (firstHitNeg wL c).1 < u → u ≤ nL → ((c - 1 : ℕ) : ℤ) < wordSum (Lw.take u) := by
    intro c hc1 hcu
    have hlt := hleft_lt c hc1 hcu
    have hcL_at : cL (firstHitNeg wL c).1 = c - 1 := by
      have heq_s : (Finset.Icc 1 (q + p + l)).filter (fun j => (firstHitNeg wL j).1 < (firstHitNeg wL c).1) =
          Finset.Icc 1 (c - 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hj1, _⟩, hlt'⟩
          refine ⟨hj1, ?_⟩
          by_contra hge
          rcases lt_or_eq_of_le (show c ≤ j by omega) with h' | rfl
          · have := firstHitNeg_strictMono (w := wL) hc1 h' (by rw [hmin_eq]; push_cast; omega); omega
          · omega
        · rintro ⟨hj1, hjc⟩
          exact ⟨⟨hj1, by omega⟩, firstHitNeg_strictMono (w := wL) hj1 (by omega) (by rw [hmin_eq]; push_cast; omega)⟩
      dsimp only [cL]; rw [heq_s]; simp
    have hval := hL_rel (firstHitNeg wL c).1 hlt.le
    have hf := firstHitNeg_spec (w := wL) hc1 (by rw [hmin_eq]; push_cast; omega)
    rw [hf.2.2.1, hcL_at] at hval
    refine ⟨hlt, by omega, fun u hu1 hu2 => ?_⟩
    have hcL_ge : c ≤ cL u := by
      have hsub : Finset.Icc 1 c ⊆ (Finset.Icc 1 (q + p + l)).filter (fun j => (firstHitNeg wL j).1 < u) := by
        intro j hj; have hj' := Finset.mem_Icc.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩, ?_⟩
        rcases lt_or_eq_of_le hj'.2 with h' | rfl
        · exact lt_trans (firstHitNeg_strictMono (w := wL) hj'.1 h' (by rw [hmin_eq]; push_cast; omega)) hu1
        · exact hu1
      have := Finset.card_le_card hsub; simpa using this
    have := hL_ge_cL u hu2; omega
  -- Right walk formula: `wordSum (Rw.take u) = circWalk wL 0 (nL + u) + (q + p + l) - 2 * cR u` for `u ≤ N - nL`!
  let cR : ℕ → ℕ := fun u =>
    ((Finset.Icc 1 q).filter (fun d => (lastVisit wL (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))).1 < nL + u)).card
  have hR_rel : ∀ u ≤ N - nL,
      wordSum (Rw.take u) = circWalk wL 0 (nL + u) + ((q + p + l : ℕ) : ℤ) - 2 * (cR u : ℤ) := by
    intro u hu
    induction u with
    | zero =>
      have hcR0 : cR 0 = 0 := by
        dsimp only [cR]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro d hd; have hd' := Finset.mem_Icc.mp hd; have := hright_ge d hd'.1 hd'.2; omega
      have hf := firstHitNeg_spec (w := wL) (c := q + p + l) (by omega) (by rw [hmin_eq]; push_cast; omega)
      simp only [List.take_zero, wordSum, List.map_nil, List.sum_nil, add_zero, hcR0, Nat.cast_zero, mul_zero, sub_zero]
      dsimp only [nL, lowerSplitLen]; rw [hf.1]; omega
    | succ u ih =>
      have h1 := ih (by omega)
      have hstep_R : wordSum (Rw.take (u + 1)) = wordSum (Rw.take u) + signVal (wT ⟨nL + u, by omega⟩) := by
        rw [wordSum_take_step Rw (by rw [hRw_len]; omega)]
        congr 2; simp only [Rw, lowerRightWord, List.getElem_drop, circToList, List.getElem_ofFn]; rfl
      have hstep_w : circWalk wL 0 (nL + (u + 1)) = circWalk wL 0 (nL + u) + signVal (wL ⟨nL + u, by omega⟩) := by
        rw [show nL + (u + 1) = (nL + u) + 1 by omega]; exact circWalk_step_fin wL ⟨nL + u, by omega⟩
      have hnot_L : ¬ ∃ c, 1 ≤ c ∧ c ≤ q + p + l ∧ (⟨nL + u, by omega⟩ : Fin N) = firstHitNeg wL c := by
        rintro ⟨c, hc1, hcu, heq⟩
        have hlt := hleft_lt c hc1 hcu
        have := congrArg Fin.val heq; dsimp only at this; omega
      by_cases hex : ∃ d, 1 ≤ d ∧ d ≤ q ∧
          (⟨nL + u, by omega⟩ : Fin N) = lastVisit wL (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))
      · obtain ⟨d₀, hd1, hdq, heq₀⟩ := hex
        have hwT : wT ⟨nL + u, by omega⟩ = false := by
          dsimp only [wT, lowerTransform]; rw [ite_eq_right hnot_L, ite_eq_left ⟨d₀, hd1, hdq, heq₀⟩]
        have hwL : wL ⟨nL + u, by omega⟩ = true := by
          rw [heq₀]; exact (lastVisit_spec (w := wL) (by rw [hmin_eq]; omega) (by rw [hsum]; push_cast; omega)).2.1
        have hcR_succ : cR (u + 1) = cR u + 1 := by
          have hset : (Finset.Icc 1 q).filter (fun d => (lastVisit wL (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))).1 < nL + (u + 1)) =
              insert d₀ ((Finset.Icc 1 q).filter (fun d => (lastVisit wL (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))).1 < nL + u)) := by
            ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
            constructor
            · rintro ⟨⟨hd1', hdq'⟩, hlt⟩
              by_cases hlt' : (lastVisit wL (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))).1 < nL + u
              · exact Or.inr ⟨⟨hd1', hdq'⟩, hlt'⟩
              · left
                have heqv : (lastVisit wL (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))).1 =
                    (lastVisit wL (-((q + r : ℕ) : ℤ) + ((d₀ - 1 : ℕ) : ℤ))).1 := by
                  have := congrArg Fin.val heq₀; dsimp only at this; omega
                by_contra hne
                rcases lt_or_gt_of_ne hne with h' | h'
                · have := lastVisit_strictMono (w := wL)
                    (h₁ := -((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))
                    (h₂ := -((q + r : ℕ) : ℤ) + ((d₀ - 1 : ℕ) : ℤ))
                    (by rw [hmin_eq]; omega) (by omega) (by rw [hsum]; push_cast; omega)
                  omega
                · have := lastVisit_strictMono (w := wL)
                    (h₁ := -((q + r : ℕ) : ℤ) + ((d₀ - 1 : ℕ) : ℤ))
                    (h₂ := -((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))
                    (by rw [hmin_eq]; omega) (by omega) (by rw [hsum]; push_cast; omega)
                  omega
            · rintro (rfl | ⟨hI, hlt⟩)
              · exact ⟨⟨hd1, hdq⟩, by have := congrArg Fin.val heq₀; dsimp only at this; omega⟩
              · exact ⟨hI, by omega⟩
          have hnot : d₀ ∉ (Finset.Icc 1 q).filter (fun d => (lastVisit wL (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))).1 < nL + u) := by
            simp only [Finset.mem_filter, Finset.mem_Icc, not_and]
            intro _; have := congrArg Fin.val heq₀; dsimp only at this; omega
          dsimp only [cR]; rw [hset, Finset.card_insert_of_notMem hnot]
        rw [hstep_R, hwT, h1, hstep_w, hwL, hcR_succ]; simp [signVal]; ring
      · have hwT : wT ⟨nL + u, by omega⟩ = wL ⟨nL + u, by omega⟩ := by
          dsimp only [wT, lowerTransform]; rw [ite_eq_right hnot_L, ite_eq_right hex]
        have hcR_eq : cR (u + 1) = cR u := by
          dsimp only [cR]; congr 1; ext d; simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hd1, hdq⟩, hlt⟩
            refine ⟨⟨hd1, hdq⟩, ?_⟩
            by_contra hge; exact hex ⟨d, hd1, hdq, Fin.ext (by dsimp only; omega)⟩
          · rintro ⟨hI, hlt⟩; exact ⟨hI, by omega⟩
        rw [hstep_R, hwT, h1, hstep_w, hcR_eq]; ring
  -- Lower bound `-(p + t + cR u) ≤ wordSum (Rw.take u)` for all `u ≤ N - nL`:
  have hR_ge_cR : ∀ u ≤ N - nL, -((p + t + cR u : ℕ) : ℤ) ≤ wordSum (Rw.take u) := by
    intro u hu
    rw [hR_rel u hu]
    by_cases hc0 : cR u = 0
    · rw [hc0]
      have hge : minPref (circToList wL) ≤ circWalk wL 0 (nL + u) := by
        rw [circWalk_eq_wordSum_take wL (by omega)]
        exact minPref_le (circToList wL) (by rw [circToList_length]; omega)
      rw [hmin_eq] at hge; push_cast at hge ⊢; omega
    · have hc_le_q : cR u ≤ q := by
        calc cR u ≤ (Finset.Icc 1 q).card := Finset.card_filter_le _ _
          _ = q := by simp
      have hmem_cR : cR u ∈ (Finset.Icc 1 q).filter
          (fun d => (lastVisit wL (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))).1 < nL + u) := by
        -- Filter is an initial segment of `Icc 1 q`, so if `cR u ≥ 1` then `cR u` is in it!
        by_contra hnot
        have hsub : (Finset.Icc 1 q).filter
            (fun d => (lastVisit wL (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))).1 < nL + u) ⊆
            Finset.Icc 1 (cR u - 1) := by
          intro d hd
          have hd' := Finset.mem_filter.mp hd
          have hdI := Finset.mem_Icc.mp hd'.1
          refine Finset.mem_Icc.mpr ⟨hdI.1, ?_⟩
          by_contra hge
          apply hnot
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hc_le_q⟩, ?_⟩
          rcases lt_or_eq_of_le (show cR u ≤ d by omega) with hlt | rfl
          · exact lt_trans (lastVisit_strictMono (w := wL) (by rw [hmin_eq]; omega) (by omega)
              (by rw [hsum]; push_cast; omega)) hd'.2
          · exact hd'.2
        have hcard_le := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hcard_le; change cR u ≤ _ at hcard_le; omega
      have hlt_lv := (Finset.mem_filter.mp hmem_cR).2
      have hlv := lastVisit_spec (w := wL) (h := -((q + r : ℕ) : ℤ) + ((cR u - 1 : ℕ) : ℤ))
        (by rw [hmin_eq]; omega) (by rw [hsum]; push_cast; omega)
      have hgt := hlv.2.2.2 (nL + u) hlt_lv (by omega)
      push_cast at hgt ⊢; omega
  have hcR_end : cR (N - nL) = q := by
    dsimp only [cR]
    rw [Finset.filter_true_of_mem (fun d _ => by rw [Nat.add_sub_of_le hnL_lt.le]; exact (lastVisit wL _).2)]
    simp
  have hRw_sum : wordSum Rw = -((t + p + q : ℕ) : ℤ) := by
    have h := hR_rel (N - nL) le_rfl
    rw [← hRw_len, List.take_length, hRw_len, Nat.add_sub_of_le hnL_lt.le, circWalk_full, hsum, hcR_end] at h
    push_cast at h ⊢; omega
  have hRw_min : endsAtMin Rw := by
    intro u hu; rw [hRw_len] at hu
    have hc_le : cR u ≤ q := by
      calc cR u ≤ (Finset.Icc 1 q).card := Finset.card_filter_le _ _
        _ = q := by simp
    have := hR_ge_cR u hu
    rw [hRw_sum]; push_cast at this ⊢; omega
  have hRw_first : ∀ d, 1 ≤ d → d ≤ q →
      let z := lastVisit wL (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))
      nL ≤ z.1 ∧
      wordSum (Rw.take (z.1 - nL + 1)) = -((p + t + d : ℕ) : ℤ) ∧
      ∀ u ≤ z.1 - nL, -((p + t + d : ℕ) : ℤ) < wordSum (Rw.take u) := by
    intro d hd1 hdq
    set z := lastVisit wL (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))
    have hge := hright_ge d hd1 hdq
    have hcR_at : cR (z.1 - nL + 1) = d := by
      have heq_s : (Finset.Icc 1 q).filter
          (fun j => (lastVisit wL (-((q + r : ℕ) : ℤ) + ((j - 1 : ℕ) : ℤ))).1 < nL + (z.1 - nL + 1)) =
          Finset.Icc 1 d := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hj1, _⟩, hlt⟩
          refine ⟨hj1, ?_⟩
          by_contra hgt
          have := lastVisit_strictMono (w := wL) (h₁ := -((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))
            (h₂ := -((q + r : ℕ) : ℤ) + ((j - 1 : ℕ) : ℤ))
            (by rw [hmin_eq]; omega) (by omega) (by rw [hsum]; push_cast; omega)
          change z.1 < _ at this; omega
        · rintro ⟨hj1, hjd⟩
          refine ⟨⟨hj1, by omega⟩, ?_⟩
          rcases lt_or_eq_of_le hjd with hlt | rfl
          · have := lastVisit_strictMono (w := wL) (h₁ := -((q + r : ℕ) : ℤ) + ((j - 1 : ℕ) : ℤ))
              (h₂ := -((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))
              (by rw [hmin_eq]; omega) (by omega) (by rw [hsum]; push_cast; omega)
            change _ < z.1 at this; omega
          · omega
      dsimp only [cR]; rw [heq_s]; simp
    have hlv := lastVisit_spec (w := wL) (h := -((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))
      (by rw [hmin_eq]; omega) (by rw [hsum]; push_cast; omega)
    have hval := hR_rel (z.1 - nL + 1) (by omega)
    rw [show nL + (z.1 - nL + 1) = z.1 + 1 by omega, hlv.2.2.1, hcR_at] at hval
    refine ⟨hge, by push_cast at hval ⊢; omega, fun u hu => ?_⟩
    have hcR_lt : cR u ≤ d - 1 := by
      have hsub : (Finset.Icc 1 q).filter
          (fun j => (lastVisit wL (-((q + r : ℕ) : ℤ) + ((j - 1 : ℕ) : ℤ))).1 < nL + u) ⊆
          Finset.Icc 1 (d - 1) := by
        intro j hj; have hj' := Finset.mem_filter.mp hj; have hjI := Finset.mem_Icc.mp hj'.1
        refine Finset.mem_Icc.mpr ⟨hjI.1, ?_⟩
        by_contra hge'
        rcases lt_or_eq_of_le (show d ≤ j by omega) with hlt | rfl
        · have := lastVisit_strictMono (w := wL) (h₁ := -((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))
            (h₂ := -((q + r : ℕ) : ℤ) + ((j - 1 : ℕ) : ℤ))
            (by rw [hmin_eq]; omega) (by omega) (by rw [hsum]; push_cast; omega)
          change z.1 < _ at this; omega
        · have hj2 := hj'.2; change z.1 < nL + u at hj2; omega
      have hcard_le := Finset.card_le_card hsub; rw [Nat.card_Icc] at hcard_le; change cR u ≤ _ at hcard_le; omega
    have := hR_ge_cR u (by omega)
    push_cast at this ⊢; omega
  exact ⟨⟨hnL_ge1, hnL_lt, hLw_len, hRw_len⟩,
    ⟨hLw_sum, fun u hu => le_trans (Nat.cast_nonneg _) (hL_ge_cL u hu)⟩,
    ⟨hRw_sum, hRw_min⟩, hLw_last, hRw_first⟩

/-- **Step 2 injectivity:** Given `Lw`, `Rw`, and `q = seamCrossCount wL`, the circular word
`wL : CircWord N` (`N = Lw.length + Rw.length`) is UNIQUELY recovered! -/
theorem lowerTransform_injective {N r p l t : ℕ} [NeZero N] {wL₁ wL₂ : CircWord N}
    (hp : 1 ≤ p) (hr_eq : r = 2 * p + l + t)
    (hsum₁ : circSum wL₁ = -(r : ℤ)) (hsum₂ : circSum wL₂ = -(r : ℤ))
    (hq : seamCrossCount wL₁ = seamCrossCount wL₂)
    (hLw : lowerLeftWord wL₁ r p l = lowerLeftWord wL₂ r p l)
    (hRw : lowerRightWord wL₁ r p l = lowerRightWord wL₂ r p l) :
    wL₁ = wL₂ := by
  have sp₁ := lowerTransform_spec hp hr_eq hsum₁
  have sp₂ := lowerTransform_spec hp hr_eq hsum₂
  have hnL_eq : lowerSplitLen wL₁ p l = lowerSplitLen wL₂ p l := by
    have := congrArg List.length hLw; rw [sp₁.1.2.2.1, sp₂.1.2.2.1] at this; exact this
  set q := seamCrossCount wL₁
  set nL := lowerSplitLen wL₁ p l
  -- The transformed words `lowerTransform wL₁ r p l` and `lowerTransform wL₂ r p l` are IDENTICAL!
  have hwT_eq : lowerTransform wL₁ r p l = lowerTransform wL₂ r p l := by
    have hlist : circToList (lowerTransform wL₁ r p l) = circToList (lowerTransform wL₂ r p l) := by
      rw [← List.take_append_drop nL (circToList (lowerTransform wL₁ r p l)),
          ← List.take_append_drop nL (circToList (lowerTransform wL₂ r p l))]
      change lowerLeftWord wL₁ r p l ++ lowerRightWord wL₁ r p l =
        (circToList (lowerTransform wL₂ r p l)).take nL ++ (circToList (lowerTransform wL₂ r p l)).drop nL
      rw [hnL_eq]
      change lowerLeftWord wL₁ r p l ++ lowerRightWord wL₁ r p l =
        lowerLeftWord wL₂ r p l ++ lowerRightWord wL₂ r p l
      rw [hLw, hRw]
    funext i
    have := congrArg (fun L => L[i.1]?) hlist
    simpa [circToList] using this
  -- Every `firstHitNeg` (`1 ≤ c ≤ q + p + l`) matches between `wL₁` and `wL₂`!
  have hfh_eq : ∀ c, 1 ≤ c → c ≤ q + p + l → firstHitNeg wL₁ c = firstHitNeg wL₂ c := by
    intro c hc1 hcu
    have a1 := sp₁.2.2.2.1 c hc1 hcu
    have a2 := sp₂.2.2.2.1 c hc1 (hq ▸ hcu)
    rw [← hLw, ← hnL_eq] at a2
    by_contra hne
    rcases lt_or_gt_of_ne (show (firstHitNeg wL₁ c).1 ≠ (firstHitNeg wL₂ c).1 from fun h => hne (Fin.ext h)) with hlt | hgt
    · have := a1.2.2 _ hlt a2.1.le; omega
    · have := a2.2.2 _ hgt a1.1.le; omega
  -- Every `lastVisit` (`1 ≤ d ≤ q`) matches between `wL₁` and `wL₂`!
  have hlv_eq : ∀ d, 1 ≤ d → d ≤ q →
      lastVisit wL₁ (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ)) =
      lastVisit wL₂ (-((seamCrossCount wL₂ + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ)) := by
    intro d hd1 hdq
    set z₁ := lastVisit wL₁ (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))
    set z₂ := lastVisit wL₂ (-((seamCrossCount wL₂ + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))
    have b1 := sp₁.2.2.2.2 d hd1 hdq
    have b2 := sp₂.2.2.2.2 d hd1 (hq ▸ hdq)
    rw [← hRw, ← hnL_eq] at b2
    have hge1 : nL ≤ z₁.1 := b1.1
    have hge2 : nL ≤ z₂.1 := b2.1
    have heq1 : wordSum ((lowerRightWord wL₁ r p l).take (z₁.1 - nL + 1)) = -((p + t + d : ℕ) : ℤ) := b1.2.1
    have heq2 : wordSum ((lowerRightWord wL₁ r p l).take (z₂.1 - nL + 1)) = -((p + t + d : ℕ) : ℤ) := b2.2.1
    by_contra hne
    rcases lt_or_gt_of_ne (show z₁.1 ≠ z₂.1 from fun h => hne (Fin.ext h)) with hlt | hgt
    · have hgt2 := b2.2.2 (z₁.1 - nL + 1) (by omega); omega
    · have hgt1 := b1.2.2 (z₂.1 - nL + 1) (by omega); omega
  -- Hence `wL₁ i = wL₂ i` for every `i : Fin N`!
  have hmin₁ : minPref (circToList wL₁) = -((q + r : ℕ) : ℤ) := by
    have := minPref_circToList_eq wL₁; rw [hsum₁] at this; push_cast; omega
  have hmin₂ : minPref (circToList wL₂) = -((seamCrossCount wL₂ + r : ℕ) : ℤ) := by
    have := minPref_circToList_eq wL₂; rw [hsum₂] at this; push_cast; omega
  funext i
  by_cases h1 : ∃ c, 1 ≤ c ∧ c ≤ q + p + l ∧ i = firstHitNeg wL₁ c
  · obtain ⟨c, hc1, hcu, rfl⟩ := h1
    have hf1 := (firstHitNeg_spec (w := wL₁) hc1 (by rw [hmin₁]; push_cast; omega)).2.1
    have hf2 := (firstHitNeg_spec (w := wL₂) hc1 (by rw [hmin₂]; push_cast; omega)).2.1
    rw [hf1, hfh_eq c hc1 hcu, hf2]
  · by_cases h2 : ∃ d, 1 ≤ d ∧ d ≤ q ∧ i = lastVisit wL₁ (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))
    · obtain ⟨d, hd1, hdq, rfl⟩ := h2
      have hl1 := (lastVisit_spec (w := wL₁) (h := -((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))
        (by rw [hmin₁]; omega) (by rw [hsum₁]; push_cast; omega)).2.1
      have hl2 := (lastVisit_spec (w := wL₂) (h := -((seamCrossCount wL₂ + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))
        (by rw [hmin₂]; omega) (by rw [hsum₂]; push_cast; omega)).2.1
      rw [hl1, hlv_eq d hd1 hdq, hl2]
    · have h1' : ¬ ∃ c, 1 ≤ c ∧ c ≤ seamCrossCount wL₂ + p + l ∧ i = firstHitNeg wL₂ c := by
        rintro ⟨c, hc1, hcu, rfl⟩
        exact h1 ⟨c, hc1, hq.symm ▸ hcu, (hfh_eq c hc1 (hq.symm ▸ hcu)).symm⟩
      have h2' : ¬ ∃ d, 1 ≤ d ∧ d ≤ seamCrossCount wL₂ ∧
          i = lastVisit wL₂ (-((seamCrossCount wL₂ + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ)) := by
        rintro ⟨d, hd1, hdq, rfl⟩
        exact h2 ⟨d, hd1, hq.symm ▸ hdq, (hlv_eq d hd1 (hq.symm ▸ hdq)).symm⟩
      have heqi := congrFun hwT_eq i
      dsimp only [lowerTransform] at heqi
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1', ite_eq_right h2'] at heqi
      exact heqi

/-- Concatenation `Lw ++ wI ++ Rw` is Dyck whenever `minPref wI = -l` and `wordSum wI = t - l`! -/
lemma isDyck_lower_concat {Lw wI Rw : List Bool} {p l t q : ℕ}
    (hLw : wordSum Lw = ((l + p + q : ℕ) : ℤ) ∧ ∀ u ≤ Lw.length, 0 ≤ wordSum (Lw.take u))
    (hwI : minPref wI = -(l : ℤ) ∧ wordSum wI = (t : ℤ) - (l : ℤ))
    (hRw : wordSum Rw = -((t + p + q : ℕ) : ℤ) ∧ endsAtMin Rw) :
    isDyck (Lw ++ wI ++ Rw) := by
  constructor
  · intro u hu
    rw [List.length_append, List.length_append] at hu
    by_cases h1 : u ≤ Lw.length
    · rw [List.append_assoc, List.take_append_of_le_length h1]
      exact hLw.2 u h1
    · by_cases h2 : u ≤ Lw.length + wI.length
      · rw [List.take_append_of_le_length (by rw [List.length_append]; exact h2),
            List.take_append, List.take_of_length_le (by omega), wordSum_append, hLw.1]
        have hm := minPref_le wI (t := u - Lw.length) (by omega)
        rw [hwI.1] at hm; push_cast; omega
      · rw [List.take_append, List.take_of_length_le (by rw [List.length_append]; omega),
            List.length_append, wordSum_append, wordSum_append, hLw.1, hwI.2]
        have hr := hRw.2 (u - (Lw.length + wI.length)) (by omega)
        rw [hRw.1] at hr; push_cast at hr ⊢; omega
  · rw [wordSum_append, wordSum_append, hLw.1, hwI.2, hRw.1]; push_cast; ring

/-- Outward left walk property: if `wordSum Lw = +K` and all prefix sums of `Lw` are `≥ 0`,
then `negWord Lw.reverse` has sum `-K` and `endsAtMin (negWord Lw.reverse)`! -/
lemma endsAtMin_neg_reverse {Lw : List Bool} {K : ℕ}
    (hsum : wordSum Lw = (K : ℤ)) (hnn : ∀ u ≤ Lw.length, 0 ≤ wordSum (Lw.take u)) :
    wordSum (negWord Lw.reverse) = -(K : ℤ) ∧ endsAtMin (negWord Lw.reverse) := by
  have hrev_sum : ∀ w : List Bool, wordSum w.reverse = wordSum w := by
    intro w; induction w with
    | nil => rfl
    | cons a tl ih => simp [wordSum]; ring
  have htot : wordSum (negWord Lw.reverse) = -(K : ℤ) := by
    rw [wordSum_negWord, hrev_sum, hsum]
  refine ⟨htot, fun u hu => ?_⟩
  rw [negWord_length, List.length_reverse] at hu
  have htake_neg : (negWord Lw.reverse).take u = negWord (Lw.reverse.take u) := by
    unfold negWord; rw [List.map_take]
  have htake_rev : Lw.reverse.take u = (Lw.drop (Lw.length - u)).reverse := by
    have h := List.reverse_take (l := Lw.reverse) (i := u)
    simpa [List.reverse_reverse] using congrArg List.reverse h
  rw [htot, htake_neg, wordSum_negWord, htake_rev, hrev_sum]
  have hsplit := congrArg wordSum (List.take_append_drop (Lw.length - u) Lw)
  rw [wordSum_append, hsum] at hsplit
  have hge := hnn (Lw.length - u) (Nat.sub_le _ _)
  omega

-- ============================================================================
-- 2. Deterministic Through-Path Lower Bound (`Lemma 5.3`: `b(I) ≤ M`)
-- ============================================================================

/-- Split embedding `Fin N ↪ ℤ` mapping `[0, nL)` to `[a - nL, a)` and `[nL, N)` to `(b, b + N - nL]`. -/
def posExt (a b : ℤ) (nL : ℕ) {N : ℕ} (x : Fin N) : ℤ :=
  if x.1 < nL then a - (nL : ℤ) + (x.1 : ℤ)
  else b + 1 + ((x.1 - nL : ℕ) : ℤ)

lemma posExt_strictMono (a b : ℤ) (hab : a ≤ b) (nL : ℕ) {N : ℕ} :
    StrictMono (posExt a b nL (N := N)) := by
  intro x y hxy
  unfold posExt
  split_ifs <;> omega

lemma posExt_injective (a b : ℤ) (hab : a ≤ b) (nL : ℕ) {N : ℕ} :
    Function.Injective (posExt a b nL (N := N)) :=
  (posExt_strictMono a b hab nL).injective

lemma posExt_mem_sdiff {a b : ℤ} (hab : a ≤ b) {N nL : ℕ} (hnL : nL ≤ N) (x : Fin N) :
    posExt a b nL x ∈ Finset.Icc (a - (nL : ℤ)) (b + ((N - nL : ℕ) : ℤ)) \ Finset.Icc a b := by
  simp only [Finset.mem_sdiff, Finset.mem_Icc, posExt]
  split_ifs <;> omega

lemma exists_posExt_of_mem_sdiff {a b : ℤ} (_hab : a ≤ b) {N nL : ℕ} (hnL : nL ≤ N)
    {z : ℤ} (hz : z ∈ Finset.Icc (a - (nL : ℤ)) (b + ((N - nL : ℕ) : ℤ)) \ Finset.Icc a b) :
    ∃ x : Fin N, posExt a b nL x = z := by
  simp only [Finset.mem_sdiff, Finset.mem_Icc] at hz
  by_cases hlt : z < a
  · refine ⟨⟨(z - (a - (nL : ℤ))).toNat, by omega⟩, ?_⟩
    unfold posExt; simp only [show (z - (a - (nL : ℤ))).toNat < nL by omega, ite_true]; omega
  · refine ⟨⟨nL + (z - (b + 1)).toNat, by omega⟩, ?_⟩
    unfold posExt; simp only [show ¬ nL + (z - (b + 1)).toNat < nL by omega, ite_false]; omega

/-- Unified lower-layer coordinate map (`id` for `ε % 2 = 0`, `skipZeroMap` for `ε % 2 = 1`). -/
def coordL (ε : ℕ) (n : ℤ) : ℤ :=
  if ε % 2 = 0 then n else skipZeroMap n

def bLower (ε : ℕ) (b : ℤ) : ℤ :=
  if ε % 2 = 0 then b else b - 1

def sLower (ε : ℕ) (ω : NoodleSpace) (n : ℤ) : Bool :=
  lowerWord ω (coordL ε n)

lemma sLower_goodLine {ε : ℕ} {ω : NoodleSpace} (hω : ω ∈ goodNoodle) :
    sLower ε ω ∈ goodLine := by
  unfold sLower coordL
  by_cases h0 : ε % 2 = 0
  · simp only [h0, ite_true]; exact hω.2.1
  · simp only [h0, ite_false]; exact hω.2.2

lemma coordL_posExt {ε : ℕ} {a b : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b) {N nL : ℕ} (x : Fin N) :
    coordL ε (posExt a (bLower ε b) nL x) = posExt a b nL x := by
  unfold coordL bLower posExt skipZeroMap skipInterval
  split_ifs <;> omega

lemma coordL_injective (ε : ℕ) : Function.Injective (coordL ε) := by
  unfold coordL; split_ifs
  · exact Function.injective_id
  · exact skipZeroMap_injective

/-- Helper: in a finite dihedral system `(α, β)`, any fixed point `q ≠ p` of `α` lying on the
forward `g`-orbit of a fixed point `p` of `α` MUST equal `portPartner α β p`! -/
lemma eq_portPartner_of_fixed_on_orbit {X : Type*} [Fintype X]
    {α β : Equiv.Perm X} (hα : α * α = 1) (hβ : β * β = 1) (hβ_fpf : ∀ x, β x ≠ x)
    {p q : X} (hp : α p = p) (hq : α q = q) (hne : q ≠ p)
    {k : ℕ} (hk : ((α * β) ^ k) p = q) :
    portPartner α β p = q := by
  set g := α * β
  set L := minPeriod g p
  have hL_pos : 0 < L := minPeriod_pos g p
  have hL_even : Even L := even_minPeriod_of_fixed α β hα hβ hβ_fpf hp
  obtain ⟨d, hd⟩ := hL_even
  have hd_eq : L / 2 = d := by omega
  -- Reduce `k` modulo `L`: `r := k % L`, `0 < r < L`, `(g ^ r) p = q`, and `(g ^ (2 * r)) p = p`!
  set r := k % L
  have hr_lt : r < L := Nat.mod_lt k hL_pos
  have hpow_L : ∀ m : ℕ, (g ^ (L * m)) p = p := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [mul_add, mul_one, add_comm, pow_add]
      change (g ^ L) ((g ^ (L * m)) p) = p
      rw [ih, pow_minPeriod]
  have hr_eq : (g ^ r) p = q := by
    have hdiv : k = L * (k / L) + r := (Nat.div_add_mod k L).symm
    rw [← hk, hdiv, add_comm, pow_add]
    change (g ^ r) p = (g ^ r) ((g ^ (L * (k / L))) p)
    rw [hpow_L]
  have hr_pos : 0 < r := by
    by_contra h0; have : r = 0 := by omega
    rw [this, pow_zero] at hr_eq; exact hne hr_eq.symm
  have h2r : (g ^ (2 * r)) p = p := by
    have h := zpow_two_mul_eq_of_two_fixed α β hα hβ hp (k := (r : ℤ))
      (by rwa [zpow_natCast, hr_eq])
    dsimp only [g]
    simpa [← zpow_natCast] using h
  -- Since `0 < r < L = 2d` and `(g ^ (2 * r)) p = p`, `L ∣ 2 * r`, so `r = d`!
  have hdvd : L ∣ 2 * r := by
    have hmod_fix : (g ^ ((2 * r) % L)) p = p := by
      have hdiv := (Nat.div_add_mod (2 * r) L).symm
      rw [hdiv, add_comm, pow_add] at h2r
      change (g ^ ((2 * r) % L)) ((g ^ (L * (2 * r / L))) p) = p at h2r
      rwa [hpow_L] at h2r
    by_contra hndvd
    have hpos_m : 0 < (2 * r) % L := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
    have hle := minPeriod_minimal g p hpos_m hmod_fix
    have hlt := Nat.mod_lt (2 * r) hL_pos
    omega
  obtain ⟨c, hc⟩ := hdvd
  have hc_pos : 1 ≤ c := by
    by_contra h0; have : c = 0 := by omega
    subst this; simp at hc; omega
  have hc_le1 : c ≤ 1 := by
    by_contra h2
    have h2' : 2 ≤ c := by omega
    nlinarith
  have hc1 : c = 1 := by omega
  have hrd : r = d := by rw [hc1, mul_one] at hc; omega
  unfold portPartner
  rw [hd_eq, ← hrd, hr_eq]

/-- Exterior configuration space `Ω_ext I` outside a finite interval `I : Finset ℤ`. -/
abbrev ExtSpace (I : Finset ℤ) := {p : ℤ × Bool // p.1 ∉ I} → Bool

/-- Pasting a fixed pattern `(patL, patU)` on `I` with an exterior configuration `ω_ext`. -/
def plugI (I : Finset ℤ) (patL patU : ℤ → Bool) (ω_ext : ExtSpace I) : NoodleSpace :=
  fun p => if h : p.1 ∈ I then (if p.2 then patU p.1 else patL p.1) else ω_ext ⟨p, h⟩

lemma measurable_plugI (I : Finset ℤ) (patL patU : ℤ → Bool) :
    Measurable (plugI I patL patU) := by
  refine Measurable.of_eval (fun p => ?_)
  dsimp only [plugI]
  by_cases h : p.1 ∈ I
  · simp only [h, dite_true]; exact measurable_const
  · simp only [h, dite_false]; exact measurable_pi_apply (⟨p, h⟩ : {q : ℤ × Bool // q.1 ∉ I})

/-- The exterior cylinder event `B_ξ ⊆ ExtSpace I` prescribing both layers on `J_big \ I`
for a Step-1 outcome `(N, wL, wU, k)` with `nL = lowerSplitLen wL p l`. -/
noncomputable def insertCyl (a b : ℤ) (r p l : ℕ) {N : ℕ} [NeZero N]
    (wL wU : CircWord N) (k : ℕ) : Set (ExtSpace (Finset.Icc a b)) :=
  let I := Finset.Icc a b
  let nL := lowerSplitLen wL p l
  {ω_ext | ∀ x : Fin N, ∀ h : posExt a b nL x ∉ I,
      ω_ext ⟨(posExt a b nL x, false), h⟩ = lowerTransform wL r p l x ∧
      ω_ext ⟨(posExt a b nL x, true), h⟩ = flipUpper wU k x}

lemma insertCyl_eq_cyl_and_measure {a b : ℤ} (hab : a ≤ b) {r p l N : ℕ} [NeZero N]
    (wL wU : CircWord N) (k : ℕ) :
    MeasurableSet (insertCyl a b r p l wL wU k) ∧
    fairProd {q : ℤ × Bool // q.1 ∉ Finset.Icc a b} (insertCyl a b r p l wL wU k) =
      ENNReal.ofReal ((4 : ℝ)⁻¹ ^ N) := by
  classical
  set I := Finset.Icc a b
  set nL := lowerSplitLen wL p l
  have hnotI : ∀ x : Fin N, posExt a b nL x ∉ I := by
    intro x; simp only [I, Finset.mem_Icc, posExt]; split_ifs <;> omega
  let emb : Fin N × Bool → {q : ℤ × Bool // q.1 ∉ I} :=
    fun xb => ⟨(posExt a b nL xb.1, xb.2), hnotI xb.1⟩
  have hemb_inj : Function.Injective emb := by
    rintro ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ heq
    have h1 := congrArg (fun z => z.1.1) heq
    have h2 := congrArg (fun z => z.1.2) heq
    exact Prod.ext (posExt_injective a b hab nL h1) h2
  let S : Finset {q : ℤ × Bool // q.1 ∉ I} := (Finset.univ : Finset (Fin N × Bool)).image emb
  have hS_card : S.card = 2 * N := by
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool, mul_comm]
  let pat : {q : ℤ × Bool // q.1 ∉ I} → Bool := fun q =>
    if h : ∃ x : Fin N, posExt a b nL x = q.1.1 then
      if q.1.2 then flipUpper wU k (Classical.choose h)
      else lowerTransform wL r p l (Classical.choose h)
    else false
  have hcyl_eq : insertCyl a b r p l wL wU k = cyl S pat := by
    ext ω_ext
    simp only [insertCyl, Set.mem_ofPred_eq, mem_cyl_iff, S, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro h q ⟨⟨x, side⟩, rfl⟩
      have hex : ∃ y : Fin N, posExt a b nL y = posExt a b nL x := ⟨x, rfl⟩
      have hch : Classical.choose hex = x := posExt_injective a b hab nL (Classical.choose_spec hex)
      dsimp only [pat, emb]
      rw [dite_eq_left hex, hch]
      cases side
      · simp only [Bool.false_eq_true, ite_false]; exact (h x (hnotI x)).1
      · simp only [ite_true]; exact (h x (hnotI x)).2
    · intro h x hx
      have hF := h (emb (x, false)) ⟨(x, false), rfl⟩
      have hT := h (emb (x, true)) ⟨(x, true), rfl⟩
      have hex : ∃ y : Fin N, posExt a b nL y = posExt a b nL x := ⟨x, rfl⟩
      have hch : Classical.choose hex = x := posExt_injective a b hab nL (Classical.choose_spec hex)
      dsimp only [pat, emb] at hF hT
      rw [dite_eq_left hex, hch] at hF hT
      simpa using And.intro hF hT
  rw [hcyl_eq]
  refine ⟨measurableSet_cyl S pat, ?_⟩
  rw [fairProd_cyl, hS_card, pow_mul, ENNReal.ofReal_pow (by positivity)]
  congr 1
  rw [show (4 : ℝ)⁻¹ = (2 : ℝ)⁻¹ ^ 2 by norm_num, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

/-- **`Lemma 5.3` (Deterministic through-path lower bound `b(I) ≤ M`):**
For every good completion `ω_ext ∈ insertCyl a b r p l wL wU k`, the infinite noodle
`ω := plugI (Finset.Icc a b) patL patU ω_ext` satisfies `bInf ε (Finset.Icc a b) ω ≤ throughPaths wL wU`! -/
theorem lemma_5_3 {ε : ℕ} (_hε : ε < 2)
    {a b : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {patL patU : ℤ → Bool} (hpatU_dyck : isDyck (subword patU a (b + 1)))
    {r p l t : ℕ} (hp : 1 ≤ p) (hr_eq : r = 2 * p + l + t)
    (hwI_min : minPref (subword (fun n => patL (coordL ε n)) a (bLower ε b + 1)) = -(l : ℤ))
    (hwI_sum : wordSum (subword (fun n => patL (coordL ε n)) a (bLower ε b + 1)) = (t : ℤ) - (l : ℤ))
    {N : ℕ} [NeZero N] {wL wU : CircWord N} {k : ℕ}
    (hsumL : circSum wL = -(r : ℤ)) (hnegU : circSum wU < 0)
    (h0U : circMatch wU 0 = 0) (hk : k ≤ (-circSum wU).toNat)
    {ω_ext : ExtSpace (Finset.Icc a b)}
    (hmem : ω_ext ∈ insertCyl a b r p l wL wU k)
    (hgood : plugI (Finset.Icc a b) patL patU ω_ext ∈ goodNoodle) :
    bInf ε (Finset.Icc a b) (plugI (Finset.Icc a b) patL patU ω_ext) ≤ (throughPaths wL wU : ℕ∞) := by
  classical
  have hab : a ≤ b := le_trans ha hb
  have hr1 : 1 ≤ r := by omega
  let I := Finset.Icc a b
  set ω := plugI I patL patU ω_ext
  change ω ∈ goodNoodle at hgood
  set nL := lowerSplitLen wL p l
  set q := seamCrossCount wL
  set s := (-circSum wU).toNat
  have hs1 : 1 ≤ s := by omega
  have hsumU : circSum wU = -(s : ℤ) := by omega
  have hspL := lowerTransform_spec hp hr_eq hsumL
  have hnL1 : 1 ≤ nL := hspL.1.1
  have hnL_lt : nL < N := hspL.1.2.1
  set Jbig : Finset ℤ := Finset.Icc (a - (nL : ℤ)) (b + ((N - nL : ℕ) : ℤ))
  have hI_sub_J : I ⊆ Jbig := by intro z hz; simp only [I, Jbig, Finset.mem_Icc] at hz ⊢; omega
  have hnotI : ∀ x : Fin N, posExt a b nL x ∉ I := by
    intro x; exact (Finset.mem_sdiff.mp (posExt_mem_sdiff hab hnL_lt.le x)).2
  -- Extract exact word agreement on `I` and `Jbig \ I`:
  have hU_on_I : ∀ z ∈ I, upperWord ω z = patU z := by
    intro z hz; simp [upperWord, ω, plugI, hz]
  have hL_on_I : ∀ z ∈ I, lowerWord ω z = patL z := by
    intro z hz; simp [lowerWord, ω, plugI, hz]
  have hU_on_ext : ∀ x : Fin N, upperWord ω (posExt a b nL x) = flipUpper wU k x := by
    intro x; simp only [upperWord, ω, plugI, dite_eq_right (hnotI x)]; exact (hmem x (hnotI x)).2
  have hL_on_ext : ∀ x : Fin N, lowerWord ω (posExt a b nL x) = lowerTransform wL r p l x := by
    intro x; simp only [lowerWord, ω, plugI, dite_eq_right (hnotI x)]; exact (hmem x (hnotI x)).1
  -- (A) UPPER LAYER MATCHING PROPERTIES ON `I` AND `Jbig \ I`:
  have hU_dyck_ω : isDyck (subword (upperWord ω) a (b + 1)) := by
    have heq : subword (upperWord ω) a (b + 1) = subword patU a (b + 1) := by
      apply List.ext_getElem
      · simp [subword]
      · intro i hi1 _
        rw [subword_length] at hi1
        simp only [subword, List.getElem_ofFn]
        exact hU_on_I (a + (i : ℤ)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rwa [heq]
  have hU_I_closed : ∀ z ∈ I, lineMatch (upperWord ω) z ∈ I := by
    intro z hz; have hz' := Finset.mem_Icc.mp hz
    have h := lineMatch_dyck_closed hgood.1 (by omega) hU_dyck_ω z hz'.1 hz'.2
    exact Finset.mem_Icc.mpr h
  -- Compress out `I = [a, a + L)` in upper layer via `lineMatch_skipInterval`!
  set LI : ℕ := (b + 1 - a).toNat
  have hskip_eq : ∀ x : Fin N, skipInterval a LI (a - (nL : ℤ) + (x.1 : ℤ)) = posExt a b nL x := by
    intro x; unfold skipInterval posExt; split_ifs <;> omega
  have hU_skip := lineMatch_skipInterval hgood.1 a LI (by rwa [show a + (LI : ℤ) = b + 1 by omega])
  set sU_c : ℤ → Bool := fun n => upperWord ω (skipInterval a LI n)
  change sU_c ∈ goodLine ∧ ∀ n : ℤ, lineMatch (upperWord ω) (skipInterval a LI n) = skipInterval a LI (lineMatch sU_c n) at hU_skip
  have hsU_c_eq : ∀ x : Fin N, sU_c (a - (nL : ℤ) + (x.1 : ℤ)) = flipUpper wU k x := by
    intro x; dsimp only [sU_c]; rw [hskip_eq x, hU_on_ext x]
  have hwalk_sU_c : ∀ t ≤ N, walkFwd sU_c (a - (nL : ℤ)) t = circWalk (flipUpper wU k) 0 t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      show walkNat (fun i => sU_c (a - (nL : ℤ) + (i : ℤ))) (t + 1) = circWalk (flipUpper wU k) 0 (t + 1)
      rw [walkNat_succ]
      change walkFwd sU_c (a - (nL : ℤ)) t + signVal (sU_c (a - (nL : ℤ) + (t : ℤ))) = _
      rw [ih (by omega), circWalk_step_fin _ ⟨t, by omega⟩, hsU_c_eq ⟨t, by omega⟩]
  have hU_sp := flipUpper_spec hs1 hsumU h0U hk
  have hU_nonport : ∀ x : Fin N, circMatch wU x ≠ x →
      lineMatch (upperWord ω) (posExt a b nL x) = posExt a b nL (circMatch wU x) := by
    -- Suffices to prove for openings `wU x = true`, then apply involution symmetry!
    have hopen : ∀ x : Fin N, wU x = true →
        lineMatch (upperWord ω) (posExt a b nL x) = posExt a b nL (circMatch wU x) := by
      intro x hx
      have hqU : seamCrossCount wU = 0 := by
        have h1 := (endsAtMin_iff_minPref_eq (circToList wU)).mp (endsAtMin_of_port_zero hnegU h0U)
        have h2 := seamCrossCount_eq_sub wU; rw [wordSum_circToList] at h1; omega
      have hns := non_seam_arc_spec hs1 hsumU hx (fun d hd1 hdq => by rw [hqU] at hdq; omega)
      set y := circMatch wU x
      have hxy : x.1 < y.1 := hns.1
      have hU_lin_xy : ∀ z : Fin N, x.1 ≤ z.1 → z.1 ≤ y.1 → flipUpper wU k z = wU z := by
        intro z hz1 hz2
        apply hU_sp.2.2.2.2 z
        intro hfix
        have hpsU := ports_and_seam_arcs_spec hs1 hsumU
        simp only [hqU, zero_add] at hpsU
        obtain ⟨j, hj1, hjs, rfl⟩ := (hpsU.1 z).mp hfix
        exact hns.2.2.2.1 j hj1 (by omega) ⟨hz1, hz2⟩
      have hsc_match : lineMatch sU_c (a - (nL : ℤ) + (x.1 : ℤ)) = a - (nL : ℤ) + (y.1 : ℤ) := by
        rw [lineMatch_eq_iff_of_lt hU_skip.1 (by omega)]
        refine ⟨by rw [hsU_c_eq x, hU_lin_xy x le_rfl hxy.le, hx],
                by rw [hsU_c_eq y, hU_lin_xy y hxy.le le_rfl, hns.2.1], ?_⟩
        have hsub_eq : subword sU_c (a - (nL : ℤ) + (x.1 : ℤ) + 1) (a - (nL : ℤ) + (y.1 : ℤ)) =
            ((circToList wU).drop (x.1 + 1)).take (y.1 - (x.1 + 1)) := by
          apply List.ext_getElem
          · simp [subword, circToList]; omega
          · intro i hi1 hi2
            rw [subword_length] at hi1
            simp only [subword, List.getElem_ofFn, List.getElem_take, List.getElem_drop, circToList]
            have hidx : a - (nL : ℤ) + (x.1 : ℤ) + 1 + (i : ℤ) = a - (nL : ℤ) + ((x.1 + 1 + i : ℕ) : ℤ) := by push_cast; ring
            rw [hidx, hsU_c_eq ⟨x.1 + 1 + i, by omega⟩,
                hU_lin_xy ⟨x.1 + 1 + i, by omega⟩ (show x.1 ≤ x.1 + 1 + i by omega) (show x.1 + 1 + i ≤ y.1 by omega)]
        rw [hsub_eq]; exact hns.2.2.1
      rw [← hskip_eq x, ← hskip_eq y, hU_skip.2, hsc_match]
    intro x hne
    by_cases hxo : wU x = true
    · exact hopen x hxo
    · have hxf : wU x = false := Bool.eq_false_iff.mpr hxo
      set y := circMatch wU x
      have hyo : wU y = true := by
        by_contra hyn
        have hyf : wU y = false := Bool.eq_false_iff.mpr hyn
        have h1 := (circMatch_fixed_iff hnegU x).not.mp hne
        push Not at h1
        obtain ⟨i, hi1, hi2⟩ := h1 hxf
        have hyi : y = i := by
          have := congrArg (circMatch wU) hi2.symm
          rw [← circMatch_open hnegU hi1] at this
          have hsq : circMatch wU (circMatch wU i) = i := by
            change (circMatch wU * circMatch wU) i = i; rw [circMatch_sq_one]; rfl
          rwa [hsq] at this
        rw [hyi, hi1] at hyf; cases hyf
      have h1 := hopen y hyo
      have hsq_U : circMatch wU y = x := by
        change (circMatch wU * circMatch wU) x = x; rw [circMatch_sq_one]; rfl
      rw [hsq_U] at h1
      have h2 := congrArg (lineMatch (upperWord ω)) h1.symm
      change lineMatch (upperWord ω) (posExt a b nL x) = (lineMatch (upperWord ω) * lineMatch (upperWord ω)) _ at h2
      rwa [lineMatch_sq_one] at h2
  have hU_port_leaves : ∀ x : Fin N, circMatch wU x = x →
      lineMatch (upperWord ω) (posExt a b nL x) ∉ Jbig := by
    intro x hfix hmemJ
    have hqU : seamCrossCount wU = 0 := by
      have h1 := (endsAtMin_iff_minPref_eq (circToList wU)).mp (endsAtMin_of_port_zero hnegU h0U)
      have h2 := seamCrossCount_eq_sub wU; rw [wordSum_circToList] at h1; omega
    have hpsU := ports_and_seam_arcs_spec hs1 hsumU
    simp only [hqU, zero_add] at hpsU
    obtain ⟨j, hj1, hjs, rfl⟩ := (hpsU.1 x).mp hfix
    have hnotI_lm : lineMatch (upperWord ω) (posExt a b nL (firstHitNeg wU j)) ∉ I := by
      intro hInI
      have hback := hU_I_closed _ hInI
      have hsq : lineMatch (upperWord ω) (lineMatch (upperWord ω) (posExt a b nL (firstHitNeg wU j))) =
          posExt a b nL (firstHitNeg wU j) := by
        change (lineMatch (upperWord ω) * lineMatch (upperWord ω)) _ = _; rw [lineMatch_sq_one]; rfl
      rw [hsq] at hback; exact hnotI _ hback
    obtain ⟨y, hy_eq⟩ := exists_posExt_of_mem_sdiff hab hnL_lt.le (Finset.mem_sdiff.mpr ⟨hmemJ, hnotI_lm⟩)
    -- Transport to compressed `sU_c`: `lineMatch sU_c (a - nL + x) = a - nL + y`!
    have hsc_lm : lineMatch sU_c (a - (nL : ℤ) + ((firstHitNeg wU j).1 : ℤ)) = a - (nL : ℤ) + (y.1 : ℤ) := by
      apply skipInterval_injective a LI
      rw [← hU_skip.2, hskip_eq, hskip_eq, hy_eq]
    by_cases hjk : j ≤ k
    · -- `j ≤ k`: `wLin (firstHitNeg wU j) = false` is a strict record low, so partner in `sU_c` is `< a - nL`!
      have hrec := hU_sp.2.2.1 j hj1 hjk
      have hy_lt : y.1 < (firstHitNeg wU j).1 := by
        have hlt_c : a - (nL : ℤ) + (y.1 : ℤ) < a - (nL : ℤ) + ((firstHitNeg wU j).1 : ℤ) := by
          rcases lt_or_gt_of_ne (lineMatch_ne_self hU_skip.1 (a - (nL : ℤ) + ((firstHitNeg wU j).1 : ℤ))) with h | h
          · rw [hsc_lm] at h; exact h
          · exfalso
            have h1 := ((lineMatch_eq_iff_of_lt hU_skip.1 h).mp rfl).1
            rw [hsU_c_eq, hrec.1] at h1; cases h1
        omega
      have hlm_sym : lineMatch sU_c (a - (nL : ℤ) + (y.1 : ℤ)) = a - (nL : ℤ) + ((firstHitNeg wU j).1 : ℤ) := by
        rw [← hsc_lm]; change (lineMatch sU_c * lineMatch sU_c) _ = _; rw [lineMatch_sq_one]; rfl
      have hdy := ((lineMatch_eq_iff_of_lt hU_skip.1 (by omega)).mp hlm_sym)
      have hH_eq : walkFwd sU_c (a - (nL : ℤ)) ((firstHitNeg wU j).1 + 1) = walkFwd sU_c (a - (nL : ℤ)) y.1 := by
        have h1 := walkFwd_add sU_c (a - (nL : ℤ)) y.1 ((firstHitNeg wU j).1 + 1 - y.1)
        rw [Nat.add_sub_of_le (by omega)] at h1
        have h2 := walkFwd_add sU_c (a - (nL : ℤ) + (y.1 : ℤ)) 1 ((firstHitNeg wU j).1 - y.1)
        have h3 := walkFwd_add sU_c (a - (nL : ℤ) + (y.1 : ℤ) + 1) ((firstHitNeg wU j).1 - (y.1 + 1)) 1
        have hstep1 : walkFwd sU_c (a - (nL : ℤ) + (y.1 : ℤ)) 1 = 1 := by
          unfold walkFwd; rw [walkNat_succ, walkNat_zero, Nat.cast_zero, add_zero, hdy.1]; rfl
        have hstep2 : walkFwd sU_c (a - (nL : ℤ) + (y.1 : ℤ) + 1 + (((firstHitNeg wU j).1 - (y.1 + 1) : ℕ) : ℤ)) 1 = -1 := by
          unfold walkFwd; rw [walkNat_succ, walkNat_zero, Nat.cast_zero, add_zero]
          have hidx : a - (nL : ℤ) + (y.1 : ℤ) + 1 + (((firstHitNeg wU j).1 - (y.1 + 1) : ℕ) : ℤ) =
              a - (nL : ℤ) + ((firstHitNeg wU j).1 : ℤ) := by omega
          rw [hidx, hdy.2.1]; rfl
        have hmid : walkFwd sU_c (a - (nL : ℤ) + (y.1 : ℤ) + 1) ((firstHitNeg wU j).1 - (y.1 + 1)) = 0 := by
          have := hdy.2.2.2; rw [wordSum_subword sU_c (by omega)] at this
          simpa [show (a - (nL : ℤ) + ((firstHitNeg wU j).1 : ℤ) - (a - (nL : ℤ) + (y.1 : ℤ) + 1)).toNat =
              (firstHitNeg wU j).1 - (y.1 + 1) by omega] using this
        rw [hmid, hstep2, zero_add, show (firstHitNeg wU j).1 - (y.1 + 1) + 1 = (firstHitNeg wU j).1 - y.1 by omega] at h3
        rw [show a - (nL : ℤ) + (y.1 : ℤ) + ((1 : ℕ) : ℤ) = a - (nL : ℤ) + (y.1 : ℤ) + 1 by push_cast; ring,
            hstep1, h3, show 1 + ((firstHitNeg wU j).1 - y.1) = (firstHitNeg wU j).1 + 1 - y.1 by omega] at h2
        omega
      rw [hwalk_sU_c _ (firstHitNeg wU j).2, hwalk_sU_c _ y.2.le] at hH_eq
      have hgt := hrec.2 y.1 hy_lt.le
      exact ne_of_lt hgt hH_eq
    · -- `k < j`: `wLin (firstHitNeg wU j) = true` is a `lastVisit`, so partner in `sU_c` is `≥ a - nL + N`!
      set m := j - k - 1
      have hm : m < s - k := by omega
      have hj_eq : k + m + 1 = j := by omega
      have hlv := hU_sp.2.2.2.1 m hm
      rw [hj_eq] at hlv
      have hy_gt : (firstHitNeg wU j).1 < y.1 := by
        have hgt_c : a - (nL : ℤ) + ((firstHitNeg wU j).1 : ℤ) < a - (nL : ℤ) + (y.1 : ℤ) := by
          rcases lt_or_gt_of_ne (lineMatch_ne_self hU_skip.1 (a - (nL : ℤ) + ((firstHitNeg wU j).1 : ℤ))) with h | h
          · exfalso
            have hsym : lineMatch sU_c (lineMatch sU_c (a - (nL : ℤ) + ((firstHitNeg wU j).1 : ℤ))) =
                a - (nL : ℤ) + ((firstHitNeg wU j).1 : ℤ) := by
              change (lineMatch sU_c * lineMatch sU_c) _ = _; rw [lineMatch_sq_one]; rfl
            have h1 := ((lineMatch_eq_iff_of_lt hU_skip.1 h).mp hsym).2.1
            rw [hsU_c_eq, hlv.2.1] at h1; cases h1
          · rw [hsc_lm] at h; exact h
        omega
      have hdy := (lineMatch_eq_iff_of_lt hU_skip.1 (by omega)).mp hsc_lm
      have hH_eq : walkFwd sU_c (a - (nL : ℤ)) (y.1 + 1) = walkFwd sU_c (a - (nL : ℤ)) (firstHitNeg wU j).1 := by
        have h1 := walkFwd_add sU_c (a - (nL : ℤ)) (firstHitNeg wU j).1 (y.1 + 1 - (firstHitNeg wU j).1)
        rw [Nat.add_sub_of_le (by omega)] at h1
        have h2 := walkFwd_add sU_c (a - (nL : ℤ) + ((firstHitNeg wU j).1 : ℤ)) 1 (y.1 - (firstHitNeg wU j).1)
        have h3 := walkFwd_add sU_c (a - (nL : ℤ) + ((firstHitNeg wU j).1 : ℤ) + 1) (y.1 - ((firstHitNeg wU j).1 + 1)) 1
        have hstep1 : walkFwd sU_c (a - (nL : ℤ) + ((firstHitNeg wU j).1 : ℤ)) 1 = 1 := by
          unfold walkFwd; rw [walkNat_succ, walkNat_zero, Nat.cast_zero, add_zero, hdy.1]; rfl
        have hstep2 : walkFwd sU_c (a - (nL : ℤ) + ((firstHitNeg wU j).1 : ℤ) + 1 +
            ((y.1 - ((firstHitNeg wU j).1 + 1) : ℕ) : ℤ)) 1 = -1 := by
          unfold walkFwd; rw [walkNat_succ, walkNat_zero, Nat.cast_zero, add_zero]
          have hidx : a - (nL : ℤ) + ((firstHitNeg wU j).1 : ℤ) + 1 + ((y.1 - ((firstHitNeg wU j).1 + 1) : ℕ) : ℤ) =
              a - (nL : ℤ) + (y.1 : ℤ) := by omega
          rw [hidx, hdy.2.1]; rfl
        have hmid : walkFwd sU_c (a - (nL : ℤ) + ((firstHitNeg wU j).1 : ℤ) + 1) (y.1 - ((firstHitNeg wU j).1 + 1)) = 0 := by
          have := hdy.2.2.2; rw [wordSum_subword sU_c (by omega)] at this
          simpa [show (a - (nL : ℤ) + (y.1 : ℤ) - (a - (nL : ℤ) + ((firstHitNeg wU j).1 : ℤ) + 1)).toNat =
              y.1 - ((firstHitNeg wU j).1 + 1) by omega] using this
        rw [hmid, hstep2, zero_add, show y.1 - ((firstHitNeg wU j).1 + 1) + 1 = y.1 - (firstHitNeg wU j).1 by omega] at h3
        rw [show a - (nL : ℤ) + ((firstHitNeg wU j).1 : ℤ) + ((1 : ℕ) : ℤ) = a - (nL : ℤ) + ((firstHitNeg wU j).1 : ℤ) + 1 by push_cast; ring,
            hstep1, h3, show 1 + (y.1 - (firstHitNeg wU j).1) = y.1 + 1 - (firstHitNeg wU j).1 by omega] at h2
        omega
      rw [hwalk_sU_c _ y.2, hwalk_sU_c _ (firstHitNeg wU j).2.le] at hH_eq
      have hgt := hlv.2.2 (y.1 + 1) (by omega) y.2
      exact ne_of_lt hgt hH_eq.symm
  -- (B) LOWER LAYER MATCHING PROPERTIES ON `Jbig` AND `Jbig \ I`:
  set bL := bLower ε b
  set wI := subword (fun n => patL (coordL ε n)) a (bL + 1)
  have hbL_ge : a ≤ bL + 1 := by unfold bL bLower; split_ifs <;> omega
  have hsub_L_big : subword (sLower ε ω) (a - (nL : ℤ)) (bL + 1 + ((N - nL : ℕ) : ℤ)) =
      lowerLeftWord wL r p l ++ wI ++ lowerRightWord wL r p l := by
    apply List.ext_getElem
    · simp only [subword_length, List.length_append, hspL.1.2.2.1, hspL.1.2.2.2, wI]; omega
    · intro i hi1 hi2
      rw [subword_length] at hi1
      simp only [subword, List.getElem_ofFn]
      by_cases h1 : i < nL
      · rw [List.getElem_append_left (by rw [List.length_append, hspL.1.2.2.1]; omega),
            List.getElem_append_left (by rw [hspL.1.2.2.1]; exact h1)]
        simp only [lowerLeftWord, List.getElem_take, circToList, List.getElem_ofFn]
        have hpos : posExt a bL nL (N := N) ⟨i, by omega⟩ = a - (nL : ℤ) + (i : ℤ) := by
          unfold posExt; simp only [h1, ite_true]
        dsimp only [sLower]; rw [← hpos, coordL_posExt ha hb, hL_on_ext]
      · by_cases h2 : i < nL + wI.length
        · rw [List.getElem_append_left (by rw [List.length_append, hspL.1.2.2.1]; exact h2),
              List.getElem_append_right (by rw [hspL.1.2.2.1]; omega)]
          have hlen_wI : wI.length = (bL + 1 - a).toNat := subword_length _ _ _
          simp only [wI, subword, List.getElem_ofFn, hspL.1.2.2.1]
          have hidx : a - (nL : ℤ) + (i : ℤ) = a + ((i - nL : ℕ) : ℤ) := by omega
          rw [hidx]
          have hc_in_I : coordL ε (a + ((i - nL : ℕ) : ℤ)) ∈ I := by
            unfold coordL skipZeroMap skipInterval I
            rw [Finset.mem_Icc]
            unfold bL bLower at hlen_wI
            split_ifs at hlen_wI ⊢ <;> omega
          exact hL_on_I _ hc_in_I
        · rw [List.getElem_append_right (by rw [List.length_append, hspL.1.2.2.1]; omega)]
          have hlen_wI : wI.length = (bL + 1 - a).toNat := subword_length _ _ _
          simp only [lowerRightWord, List.getElem_drop, circToList, List.getElem_ofFn]
          have hidx : posExt a bL nL (N := N) ⟨nL + (i - (nL + wI.length)), by omega⟩ = a - (nL : ℤ) + (i : ℤ) := by
            unfold posExt
            simp only [show ¬ nL + (i - (nL + wI.length)) < nL by omega, ite_false]
            omega
          dsimp only [sLower]
          rw [← hidx, coordL_posExt ha hb, hL_on_ext]
          congr 1; ext; simp [hspL.1.2.2.1, nL]
  have hL_dyck_big : isDyck (subword (sLower ε ω) (a - (nL : ℤ)) ((bL + ((N - nL : ℕ) : ℤ)) + 1)) := by
    rw [show (bL + ((N - nL : ℕ) : ℤ)) + 1 = bL + 1 + ((N - nL : ℕ) : ℤ) by ring, hsub_L_big]
    exact isDyck_lower_concat ⟨hspL.2.1.1, by simpa [hspL.1.2.2.1] using hspL.2.1.2⟩
      ⟨hwI_min, hwI_sum⟩ hspL.2.2.1
  have hL_J_closed : ∀ z ∈ Jbig, (alphaInf ε ω (z, false)).1 ∈ Jbig := by
    intro z hz
    have hz' := Finset.mem_Icc.mp hz
    dsimp only [alphaInf, Equiv.coe_fn_mk]
    simp only [Bool.false_eq_true, ite_false]
    by_cases h0 : ε % 2 = 0
    · simp only [h0, ite_true]
      have h1 := lineMatch_dyck_closed (sLower_goodLine (ε := ε) hgood)
        (by unfold bL bLower; simp only [h0, ite_true]; omega) hL_dyck_big z
        hz'.1 (by unfold bL bLower; simp only [h0, ite_true]; omega)
      have hsL_eq : sLower ε ω = lowerWord ω := by funext n; simp [sLower, coordL, h0]
      rw [hsL_eq] at h1
      exact Finset.mem_Icc.mpr (by unfold bL bLower at h1; simp only [h0, ite_true] at h1; omega)
    · simp only [h0, ite_false]
      unfold skipZeroMatch; dsimp only [Equiv.coe_fn_mk]
      by_cases hz0 : z = 0
      · rw [ite_eq_left hz0]; exact hI_sub_J (Finset.mem_Icc.mpr ⟨ha, hb⟩)
      · rw [ite_eq_right hz0]
        have hu1 : a - (nL : ℤ) ≤ unskipZero z := by unfold unskipZero; split_ifs <;> omega
        have hu2 : unskipZero z ≤ bL + ((N - nL : ℕ) : ℤ) := by
          unfold unskipZero bL bLower; simp only [h0, ite_false]; split_ifs <;> omega
        have hsL_eq : sLower ε ω = compressZero (lowerWord ω) := by
          funext n; simp [sLower, coordL, compressZero, h0]
        have h1 := lineMatch_dyck_closed (sLower_goodLine (ε := ε) hgood)
          (by unfold bL bLower; simp only [h0, ite_false]; omega) hL_dyck_big
          (unskipZero z) hu1 hu2
        rw [hsL_eq] at h1
        exact Finset.mem_Icc.mpr (by
          unfold bL bLower at h1; simp only [h0, ite_false] at h1
          unfold skipZeroMap skipInterval; split_ifs <;> omega)
  have hL_nonport : ∀ x : Fin N, circMatch wL x ≠ x →
      alphaInf ε ω (posExt a b nL x, false) = (posExt a b nL (circMatch wL x), false) := by
    have hα_posExt : ∀ x y : Fin N,
        lineMatch (sLower ε ω) (posExt a bL nL x) = posExt a bL nL y →
        alphaInf ε ω (posExt a b nL x, false) = (posExt a b nL y, false) := by
      intro x y hlm
      refine Prod.ext ?_ rfl
      dsimp only [alphaInf, Equiv.coe_fn_mk]
      simp only [Bool.false_eq_true, ite_false]
      by_cases h0 : ε % 2 = 0
      · simp only [h0, ite_true]
        have hsL : sLower ε ω = lowerWord ω := by funext n; simp [sLower, coordL, h0]
        have hbL_eq : bL = b := by simp [bL, bLower, h0]
        rwa [hsL, hbL_eq] at hlm
      · simp only [h0, ite_false]
        have hsL : sLower ε ω = compressZero (lowerWord ω) := by
          funext n; simp [sLower, coordL, compressZero, h0]
        have hne0 : posExt a b nL x ≠ 0 := fun h => hnotI x (h ▸ Finset.mem_Icc.mpr ⟨ha, hb⟩)
        have hcx : skipZeroMap (posExt a bL nL x) = posExt a b nL x := by
          simpa [coordL, h0] using coordL_posExt (ε := ε) ha hb x
        have hcy : skipZeroMap (posExt a bL nL y) = posExt a b nL y := by
          simpa [coordL, h0] using coordL_posExt (ε := ε) ha hb y
        unfold skipZeroMatch; dsimp only [Equiv.coe_fn_mk]
        rw [ite_eq_right hne0, ← hcx, unskipZero_skipZeroMap, ← hsL, hlm, hcy]
    -- Helper: walk prefix sums along `sLower ε ω` from `a - nL`!
    have hwalk_big : ∀ u ≤ (bL + 1 + ((N - nL : ℕ) : ℤ) - (a - (nL : ℤ))).toNat,
        walkFwd (sLower ε ω) (a - (nL : ℤ)) u =
        wordSum ((lowerLeftWord wL r p l ++ wI ++ lowerRightWord wL r p l).take u) := by
      intro u hu
      rw [← hsub_L_big, subword_take (sLower ε ω) _ _ hu, wordSum_prefWord]; rfl
    have hopen : ∀ x : Fin N, wL x = true →
        lineMatch (sLower ε ω) (posExt a bL nL x) = posExt a bL nL (circMatch wL x) := by
      intro x hx
      by_cases hseam : ∃ d, 1 ≤ d ∧ d ≤ q ∧ x = lastVisit wL (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))
      · -- Seam-crossing arc! `x = lastVisit ...` (on right `≥ nL`), partner `j = firstHitNeg (q + 1 - d)` (on left `< nL`)!
        obtain ⟨d, hd1, hdq, rfl⟩ := hseam
        have hps := ports_and_seam_arcs_spec hr1 hsumL
        have hs_arc := hps.2.1 d hd1 hdq
        set j := firstHitNeg wL (q + 1 - d)
        set z := lastVisit wL (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ))
        have hLj := hspL.2.2.2.1 (q + 1 - d) (by omega) (by omega)
        have hRz := hspL.2.2.2.2 d hd1 hdq
        have hz_ge_nL : nL ≤ z.1 := hRz.1
        have hj_lt_z : posExt a bL nL j < posExt a bL nL z := by
          unfold posExt; simp only [show ¬ z.1 < nL by omega, ite_false]; split_ifs <;> omega
        -- Prove `lineMatch (sLower ε ω) (posExt a bL nL j) = posExt a bL nL z` via `lineMatch_eq_iff_of_lt`!
        have hlm_jz : lineMatch (sLower ε ω) (posExt a bL nL j) = posExt a bL nL z := by
          rw [lineMatch_eq_iff_of_lt (sLower_goodLine (ε := ε) hgood) hj_lt_z]
          have hsj : sLower ε ω (posExt a bL nL j) = true := by
            dsimp only [sLower]; rw [coordL_posExt ha hb, hL_on_ext]
            dsimp only [lowerTransform]; rw [ite_eq_left ⟨q + 1 - d, by omega, by omega, rfl⟩]
          have hsz : sLower ε ω (posExt a bL nL z) = false := by
            dsimp only [sLower]; rw [coordL_posExt ha hb, hL_on_ext]
            have hnotL : ¬ ∃ c, 1 ≤ c ∧ c ≤ q + p + l ∧ z = firstHitNeg wL c := by
              rintro ⟨c, hc1, hcu, heq⟩
              have h1 := (hspL.2.2.2.1 c hc1 hcu).1; rw [← heq] at h1; omega
            dsimp only [lowerTransform]; rw [ite_eq_right hnotL, ite_eq_left ⟨d, hd1, hdq, rfl⟩]
          refine ⟨hsj, hsz, ?_⟩
          -- Compute prefix sums relative to `posExt j + 1` via `hwalk_big`:
          -- At `u_j = j.1`, `H_big(j.1) = q - d`; at `u_j + 1`, `H_big(j.1 + 1) = q - d + 1`!
          -- At `u_z = nL + wI.length + (z.1 - nL)`, `H_big(u_z + 1) = (q + p + t) - (p + t + d) = q - d`, so `H_big(u_z) = q - d + 1`!
          -- And for EVERY `u ∈ [j.1 + 1, u_z]`, `H_big(u) ≥ q - d + 1`!
          set u_j := j.1
          set u_z := nL + wI.length + (z.1 - nL)
          have hu_j_pos : posExt a bL nL j = a - (nL : ℤ) + (u_j : ℤ) := by
            unfold posExt; simp only [show j.1 < nL from hLj.1, ite_true]; rfl
          have hu_z_pos : posExt a bL nL z = a - (nL : ℤ) + (u_z : ℤ) := by
            unfold posExt; simp only [show ¬ z.1 < nL by omega, ite_false]
            have hlen : wI.length = (bL + 1 - a).toNat := subword_length _ _ _
            omega
          have hbig_len : (bL + 1 + ((N - nL : ℕ) : ℤ) - (a - (nL : ℤ))).toNat = nL + wI.length + (N - nL) := by
            have hlen : wI.length = (bL + 1 - a).toNat := subword_length _ _ _; omega
          have hLw_len : (lowerLeftWord wL r p l).length = nL := hspL.1.2.2.1
          have hLw_sum_q : wordSum (lowerLeftWord wL r p l) = ((q + p + l : ℕ) : ℤ) := by
            have h := hspL.2.1.1; change wordSum (lowerLeftWord wL r p l) = ((l + p + q : ℕ) : ℤ) at h; push_cast at h ⊢; omega
          have hRz' : nL ≤ z.1 ∧
              wordSum ((lowerRightWord wL r p l).take (z.1 - nL + 1)) = -((p + t + d : ℕ) : ℤ) ∧
              ∀ u ≤ z.1 - nL, -((p + t + d : ℕ) : ℤ) < wordSum ((lowerRightWord wL r p l).take u) := hRz
          have hz_ge : nL ≤ z.1 := hRz'.1
          have hH_ge : ∀ u, u_j + 1 ≤ u → u ≤ u_z →
              ((q - d : ℕ) : ℤ) + 1 ≤ walkFwd (sLower ε ω) (a - (nL : ℤ)) u := by
            intro u hu1 hu2
            rw [hwalk_big u (by omega)]
            by_cases h1 : u ≤ nL
            · rw [List.append_assoc, List.take_append_of_le_length (by rw [hLw_len]; exact h1)]
              have := hLj.2.2 u hu1 h1; omega
            · by_cases h2 : u ≤ nL + wI.length
              · rw [List.take_append_of_le_length (by rw [List.length_append, hLw_len]; exact h2),
                    List.take_append, List.take_of_length_le (by rw [hLw_len]; omega),
                    wordSum_append, hLw_sum_q, hLw_len]
                have hm := minPref_le wI (t := u - nL) (by omega)
                rw [hwI_min] at hm; push_cast; omega
              · rw [List.take_append, List.take_of_length_le (by rw [List.length_append, hLw_len]; omega),
                    List.length_append, wordSum_append, wordSum_append, hLw_sum_q, hwI_sum, hLw_len]
                have hr := hRz'.2.2 (u - (nL + wI.length)) (by omega)
                push_cast at hr ⊢; omega
          have hH_uj1 : walkFwd (sLower ε ω) (a - (nL : ℤ)) (u_j + 1) = ((q - d : ℕ) : ℤ) + 1 := by
            have hstep : walkFwd (sLower ε ω) (a - (nL : ℤ)) (u_j + 1) =
                walkFwd (sLower ε ω) (a - (nL : ℤ)) u_j + 1 := by
              unfold walkFwd; rw [walkNat_succ, ← hu_j_pos, hsj]; rfl
            rw [hstep, hwalk_big u_j (by omega), List.append_assoc,
                List.take_append_of_le_length (by rw [hspL.1.2.2.1]; omega), hLj.2.1]
            omega
          have hH_uz : walkFwd (sLower ε ω) (a - (nL : ℤ)) u_z = ((q - d : ℕ) : ℤ) + 1 := by
            have hstep : walkFwd (sLower ε ω) (a - (nL : ℤ)) (u_z + 1) =
                walkFwd (sLower ε ω) (a - (nL : ℤ)) u_z - 1 := by
              unfold walkFwd; rw [walkNat_succ, ← hu_z_pos, hsz]; simp [signVal]; ring
            have hval : walkFwd (sLower ε ω) (a - (nL : ℤ)) (u_z + 1) = ((q - d : ℕ) : ℤ) := by
              rw [hwalk_big (u_z + 1) (by omega), List.take_append,
                  List.take_of_length_le (by rw [List.length_append, hspL.1.2.2.1]; omega),
                  List.length_append, wordSum_append, wordSum_append, hspL.2.1.1, hwI_sum, hspL.1.2.2.1,
                  show u_z + 1 - (nL + wI.length) = z.1 - nL + 1 by omega, hRz.2.1]
              push_cast; omega
            omega
          constructor
          · intro k' hk'
            rw [subword_length] at hk'
            rw [subword_take _ _ _ hk', wordSum_prefWord]
            change 0 ≤ walkFwd (sLower ε ω) (posExt a bL nL j + 1) k'
            have hadd := walkFwd_add (sLower ε ω) (a - (nL : ℤ)) (u_j + 1) k'
            have hidx : a - (nL : ℤ) + ((u_j + 1 : ℕ) : ℤ) = posExt a bL nL j + 1 := by rw [hu_j_pos]; push_cast; ring
            rw [hidx, hH_uj1] at hadd
            have hge := hH_ge (u_j + 1 + k') (by omega) (by rw [hu_j_pos, hu_z_pos] at hk'; omega)
            omega
          · rw [wordSum_subword _ (by omega)]
            have hadd := walkFwd_add (sLower ε ω) (a - (nL : ℤ)) (u_j + 1) (u_z - (u_j + 1))
            have hidx : a - (nL : ℤ) + ((u_j + 1 : ℕ) : ℤ) = posExt a bL nL j + 1 := by rw [hu_j_pos]; push_cast; ring
            have hlen : (posExt a bL nL z - (posExt a bL nL j + 1)).toNat = u_z - (u_j + 1) := by
              rw [hu_j_pos, hu_z_pos]; omega
            rw [hidx, hH_uj1, Nat.add_sub_of_le (by omega), hH_uz] at hadd
            rw [hlen]; omega
        rw [hs_arc.2.2.2.1, ← hlm_jz]
        change (lineMatch (sLower ε ω) * lineMatch (sLower ε ω)) _ = _
        rw [lineMatch_sq_one]; rfl
      · -- Non-seam-crossing opening `x` (`x.1 < y.1`, untouched by `lowerTransform`, same side of `nL`!)
        push Not at hseam
        have hns := non_seam_arc_spec hr1 hsumL hx hseam
        set y := circMatch wL x
        have hxy : x.1 < y.1 := hns.1
        have hsame_side : (x.1 < nL ∧ y.1 < nL) ∨ (nL ≤ x.1 ∧ nL ≤ y.1) := by
          have hno_split : ¬ (x.1 ≤ (firstHitNeg wL (q + p + l)).1 ∧ (firstHitNeg wL (q + p + l)).1 ≤ y.1) :=
            hns.2.2.2.1 (q + p + l) (by omega) (by omega)
          change (x.1 < (firstHitNeg wL (q + p + l)).1 + 1 ∧ y.1 < (firstHitNeg wL (q + p + l)).1 + 1) ∨
            ((firstHitNeg wL (q + p + l)).1 + 1 ≤ x.1 ∧ (firstHitNeg wL (q + p + l)).1 + 1 ≤ y.1)
          omega
        have huntouched : ∀ z : Fin N, x.1 ≤ z.1 → z.1 ≤ y.1 → lowerTransform wL r p l z = wL z := by
          intro z hz1 hz2
          have hnot1 : ¬ ∃ c, 1 ≤ c ∧ c ≤ q + p + l ∧ z = firstHitNeg wL c := by
            rintro ⟨c, hc1, hcu, rfl⟩; exact hns.2.2.2.1 c hc1 (by omega) ⟨hz1, hz2⟩
          have hnot2 : ¬ ∃ d, 1 ≤ d ∧ d ≤ q ∧ z = lastVisit wL (-((q + r : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ)) := by
            rintro ⟨d, hd1, hdq, rfl⟩; exact hns.2.2.2.2 d hd1 hdq ⟨hz1, hz2⟩
          dsimp only [lowerTransform]; rw [ite_eq_right hnot1, ite_eq_right hnot2]
        have hpos_diff : posExt a bL nL y - posExt a bL nL x = (y.1 : ℤ) - (x.1 : ℤ) := by
          unfold posExt; rcases hsame_side with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp only [h1, h2, ite_true]; ring
          · simp only [show ¬ x.1 < nL by omega, show ¬ y.1 < nL by omega, ite_false]; omega
        rw [lineMatch_eq_iff_of_lt (sLower_goodLine (ε := ε) hgood) (by omega)]
        refine ⟨by dsimp only [sLower]; rw [coordL_posExt ha hb, hL_on_ext, huntouched x le_rfl hxy.le, hx],
                by dsimp only [sLower]; rw [coordL_posExt ha hb, hL_on_ext, huntouched y hxy.le le_rfl, hns.2.1], ?_⟩
        have hsub_eq : subword (sLower ε ω) (posExt a bL nL x + 1) (posExt a bL nL y) =
            ((circToList wL).drop (x.1 + 1)).take (y.1 - (x.1 + 1)) := by
          apply List.ext_getElem
          · simp [subword, circToList]; omega
          · intro i hi1 _
            rw [subword_length] at hi1
            simp only [subword, List.getElem_ofFn, List.getElem_take, List.getElem_drop, circToList]
            have hidx : posExt a bL nL x + 1 + (i : ℤ) = posExt a bL nL (N := N) ⟨x.1 + 1 + i, by omega⟩ := by
              unfold posExt; rcases hsame_side with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · simp only [h1, show x.1 + 1 + i < nL by omega, ite_true]; push_cast; ring
              · simp only [show ¬ x.1 < nL by omega, show ¬ x.1 + 1 + i < nL by omega, ite_false]; omega
            dsimp only [sLower]; rw [hidx, coordL_posExt ha hb, hL_on_ext,
                huntouched ⟨x.1 + 1 + i, by omega⟩ (show x.1 ≤ x.1 + 1 + i by omega) (show x.1 + 1 + i ≤ y.1 by omega)]
        rw [hsub_eq]; exact hns.2.2.1
    intro x hne
    apply hα_posExt x (circMatch wL x)
    by_cases hxo : wL x = true
    · exact hopen x hxo
    · have hxf : wL x = false := Bool.eq_false_iff.mpr hxo
      set y := circMatch wL x
      have hyo : wL y = true := by
        by_contra hyn
        have hyf : wL y = false := Bool.eq_false_iff.mpr hyn
        have h1 := (circMatch_fixed_iff (by omega : circSum wL < 0) x).not.mp hne
        push Not at h1
        obtain ⟨i, hi1, hi2⟩ := h1 hxf
        have hyi : y = i := by
          have := congrArg (circMatch wL) hi2.symm
          rw [← circMatch_open (by omega : circSum wL < 0) hi1] at this
          have hsq : circMatch wL (circMatch wL i) = i := by
            change (circMatch wL * circMatch wL) i = i; rw [circMatch_sq_one]; rfl
          rwa [hsq] at this
        rw [hyi, hi1] at hyf; cases hyf
      have h1 := hopen y hyo
      have hsq_L : circMatch wL y = x := by
        change (circMatch wL * circMatch wL) x = x; rw [circMatch_sq_one]; rfl
      rw [hsq_L] at h1
      have h2 := congrArg (lineMatch (sLower ε ω)) h1.symm
      change lineMatch (sLower ε ω) (posExt a bL nL x) = (lineMatch (sLower ε ω) * lineMatch (sLower ε ω)) _ at h2
      rwa [lineMatch_sq_one] at h2
  -- (C) INJECTIVE MAP FROM `infOrbitsMeeting (gInf ε ω) I` INTO `throughLowerPorts wL wU`:
  set α := alphaInf ε ω
  set β := siteFlip ℤ
  set g := gInf ε ω
  have hα : α * α = 1 := alphaInf_sq_one ε ω
  have hβ : β * β = 1 := siteFlip_sq_one ℤ
  set α_ann := annulusAlpha wL wU
  set β_ann := siteFlip (Fin N)
  set g_ann := α_ann * β_ann
  have hα_ann : α_ann * α_ann = 1 := annulusAlpha_sq_one wL wU
  have hβ_ann : β_ann * β_ann = 1 := siteFlip_sq_one (Fin N)
  have horbit_to_port : ∀ O ∈ infOrbitsMeeting g I,
      ∃ (x_exit : ℤ × Bool) (t_last : ℕ) (w_start : Fin N),
        (x_exit ∈ O ∧ x_exit.1 ∈ I ∧ ∀ t ≥ 1, ((g ^ t) x_exit).1 ∉ I) ∧
        1 ≤ t_last ∧
        ((g ^ t_last) x_exit).1 = posExt a b nL w_start ∧
        (w_start, false) ∈ throughLowerPorts wL wU := by
    intro O hO
    obtain ⟨x_exit, hx_spec, _⟩ := exists_unique_last_exit α hα I hO
    -- Step 1: `g x_exit` lands at `(posExt p_start, false)` for some lower port `p_start` of `wL`!
    have hg1_spec : ∃ p_start : Fin N, (g ^ 1) x_exit = (posExt a b nL p_start, false) ∧ circMatch wL p_start = p_start := by
      have hnotI1 : ((g ^ 1) x_exit).1 ∉ I := hx_spec.2.2 1 le_rfl
      have hx_true : x_exit.2 = true := by
        cases hside : x_exit.2
        · exfalso
          have h1 : (g ^ 1) x_exit = (lineMatch (upperWord ω) x_exit.1, true) := by
            simp [g, gInf, alphaInf, siteFlip, hside]
          rw [h1] at hnotI1
          exact hnotI1 (hU_I_closed x_exit.1 hx_spec.2.1)
        · rfl
      have hg1_eq : (g ^ 1) x_exit = α (x_exit.1, false) := by
        simp [g, gInf, α, siteFlip, hx_true]
      have hg1_inJ : ((g ^ 1) x_exit).1 ∈ Jbig := by
        rw [hg1_eq]; exact hL_J_closed x_exit.1 (hI_sub_J hx_spec.2.1)
      have hg1_snd : ((g ^ 1) x_exit).2 = false := by
        rw [hg1_eq]; rfl
      obtain ⟨p_start, hp_eq⟩ := exists_posExt_of_mem_sdiff hab hnL_lt.le (Finset.mem_sdiff.mpr ⟨hg1_inJ, hnotI1⟩)
      refine ⟨p_start, Prod.ext hp_eq.symm hg1_snd, ?_⟩
      by_contra hnp
      have hback := hL_nonport p_start hnp
      have hα_back : α (posExt a b nL p_start, false) = (x_exit.1, false) := by
        have hg1_p : (g ^ 1) x_exit = (posExt a b nL p_start, false) := Prod.ext hp_eq.symm hg1_snd
        rw [← hg1_p, hg1_eq]
        change (α * α) (x_exit.1, false) = _; rw [hα]; rfl
      rw [hα_back] at hback
      have h1 := congrArg Prod.fst hback
      dsimp only at h1
      exact hnotI (circMatch wL p_start) (h1 ▸ hx_spec.2.1)
    obtain ⟨p_start, hp_start_eq, hp_start_port⟩ := hg1_spec
    -- Step 2: First exit time `t_out ≥ 2` from `Jbig` (exists because `O` is infinite & `Jbig` finite)!
    have hex_out : ∃ t ≥ 1, ((g ^ t) x_exit).1 ∉ Jbig := by
      by_contra hall; push Not at hall
      have hO_eq : O = gOrbit g x_exit := by
        obtain ⟨⟨s₀, rfl, _⟩, _⟩ := hO
        exact (gOrbit_eq_of_mem hx_spec.1).symm
      have hinf : (gOrbit g x_exit).Infinite := by
        rw [← hO_eq]; obtain ⟨⟨s₀, rfl, hinf₀⟩, _⟩ := hO; exact hinf₀
      have hinj := zpow_injective_of_infinite_gOrbit hinf
      have hnat_inj : Function.Injective (fun t : ℕ => (g ^ (t + 1)) x_exit) := by
        intro t₁ t₂ heq
        have h1 : ((t₁ + 1 : ℕ) : ℤ) = ((t₂ + 1 : ℕ) : ℤ) :=
          hinj (by dsimp only; rw [zpow_natCast, zpow_natCast]; exact heq)
        omega
      have hsub : Set.range (fun t : ℕ => (g ^ (t + 1)) x_exit) ⊆ (Jbig : Set ℤ) ×ˢ (Set.univ : Set Bool) := by
        rintro _ ⟨t, rfl⟩; exact ⟨hall (t + 1) (by omega), Set.mem_univ _⟩
      exact (Set.infinite_range_of_injective hnat_inj)
        ((Jbig.finite_toSet.prod Set.finite_univ).subset hsub)
    set t_out := Nat.find hex_out
    have ht_out_sp : 1 ≤ t_out ∧ ((g ^ t_out) x_exit).1 ∉ Jbig := Nat.find_spec hex_out
    have ht_out_ge2 : 2 ≤ t_out := by
      by_contra hlt; have ht1 : t_out = 1 := by omega
      have hmemJ : ((g ^ 1) x_exit).1 ∈ Jbig := by
        rw [hp_start_eq]; exact (Finset.mem_sdiff.mp (posExt_mem_sdiff hab hnL_lt.le p_start)).1
      rw [ht1] at ht_out_sp; exact ht_out_sp.2 hmemJ
    have hinside : ∀ t, 1 ≤ t → t < t_out → ((g ^ t) x_exit).1 ∈ Jbig \ I := by
      intro t ht1 htt
      refine Finset.mem_sdiff.mpr ⟨?_, hx_spec.2.2 t ht1⟩
      by_contra hnotJ; exact Nat.find_min hex_out htt ⟨ht1, hnotJ⟩
    -- Step 3: At `t_out - 1`, the stub is `(posExt v_end, false)` where `v_end` is an UPPER port of `wU`!
    obtain ⟨v_end, hv_eq⟩ := exists_posExt_of_mem_sdiff hab hnL_lt.le (hinside (t_out - 1) (by omega) (by omega))
    have hv_false : ((g ^ (t_out - 1)) x_exit).2 = false := by
      cases hside : ((g ^ (t_out - 1)) x_exit).2
      · rfl
      · exfalso
        have hstep : (g ^ t_out) x_exit = α (((g ^ (t_out - 1)) x_exit).1, false) := by
          rw [show t_out = (t_out - 1) + 1 by omega, pow_succ']
          change α (β ((g ^ (t_out - 1)) x_exit)) = _
          simp [β, siteFlip, hside]
        have hmemJ : ((g ^ t_out) x_exit).1 ∈ Jbig := by
          rw [hstep]; exact hL_J_closed _ (Finset.mem_sdiff.mp (hinside (t_out - 1) (by omega) (by omega))).1
        exact ht_out_sp.2 hmemJ
    have hv_port : circMatch wU v_end = v_end := by
      by_contra hnp
      have hstep : (g ^ t_out) x_exit = (lineMatch (upperWord ω) (posExt a b nL v_end), true) := by
        rw [show t_out = (t_out - 1) + 1 by omega, pow_succ']
        change α (β ((g ^ (t_out - 1)) x_exit)) = _
        have hy_p : (g ^ (t_out - 1)) x_exit = (posExt a b nL v_end, false) := Prod.ext hv_eq.symm hv_false
        rw [hy_p]; rfl
      rw [hU_nonport v_end hnp] at hstep
      have hmemJ : ((g ^ t_out) x_exit).1 ∈ Jbig := by
        rw [hstep]; exact (Finset.mem_sdiff.mp (posExt_mem_sdiff hab hnL_lt.le (circMatch wU v_end))).1
      exact ht_out_sp.2 hmemJ
    -- Step 4: Pick the LAST `t_last ∈ [1, t_out - 1]` with `((g ^ t) x_exit) = (posExt w, false)` and `w` a lower port!
    let GoodT : Finset ℕ := (Finset.Icc 1 (t_out - 1)).filter (fun t =>
      ∃ w : Fin N, (g ^ t) x_exit = (posExt a b nL w, false) ∧ circMatch wL w = w)
    have hGoodT_ne : GoodT.Nonempty :=
      ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, p_start, hp_start_eq, hp_start_port⟩⟩
    set t_last := GoodT.max' hGoodT_ne
    have ht_last_mem := Finset.mem_filter.mp (Finset.max'_mem GoodT hGoodT_ne)
    have ht_last_ge1 : 1 ≤ t_last := (Finset.mem_Icc.mp ht_last_mem.1).1
    have ht_last_le : t_last ≤ t_out - 1 := (Finset.mem_Icc.mp ht_last_mem.1).2
    obtain ⟨w_start, hw_start_eq, hw_start_port⟩ := ht_last_mem.2
    -- Step 5: Exact step-by-step agreement with `g_ann` for `0 ≤ d ≤ t_out - 1 - t_last`!
    have hagree : ∀ d ≤ t_out - 1 - t_last,
        (g ^ (t_last + d)) x_exit =
          (posExt a b nL ((g_ann ^ d) (w_start, false)).1, ((g_ann ^ d) (w_start, false)).2) := by
      intro d hd
      induction d with
      | zero => simpa using hw_start_eq
      | succ d ih =>
        have hprev := ih (by omega)
        set u := ((g_ann ^ d) (w_start, false)).1
        set side := ((g_ann ^ d) (w_start, false)).2
        have hstep_g : (g ^ (t_last + (d + 1))) x_exit = α (β ((g ^ (t_last + d)) x_exit)) := by
          rw [show t_last + (d + 1) = (t_last + d) + 1 by omega, pow_succ']; rfl
        have hstep_ann : (g_ann ^ (d + 1)) (w_start, false) = α_ann (β_ann (u, side)) := by
          rw [pow_succ']; rfl
        rw [hstep_g, hprev, hstep_ann]
        cases hside : side
        · -- `side = false`: `β (posExt u, false) = (posExt u, true)`. Since `t_last + d + 1 < t_out`,
          -- `u` CANNOT be an upper port (otherwise `α` leaves `Jbig`!).
          have hu_not_U : circMatch wU u ≠ u := by
            intro hfixU
            have hleaves := hU_port_leaves u hfixU
            have hmemJ := (Finset.mem_sdiff.mp (hinside (t_last + d + 1) (by omega) (by omega))).1
            rw [show t_last + d + 1 = t_last + (d + 1) by omega, hstep_g, hprev, hside] at hmemJ
            exact hleaves hmemJ
          change (lineMatch (upperWord ω) (posExt a b nL u), true) = (posExt a b nL (circMatch wU u), true)
          rw [hU_nonport u hu_not_U]
        · -- `side = true`: `β (posExt u, true) = (posExt u, false)`. `u` CANNOT be a lower port:
          -- Wait: if `u` were a lower port, could `α (posExt u, false)` land at a NON-port of `wL`?
          -- NO! If `α (posExt u, false) = (posExt u', false)` with `u'` a non-port, then `α` applied back
          -- gives `posExt (circMatch wL u') = posExt u` ⇒ `u = circMatch wL u'`, NOT a port!
          -- And it can't land in `I` (`hx_spec.2.2`), so `u'` would be a lower port at `t_last + d + 1 ≤ t_out - 1`,
          -- contradicting maximality of `t_last`!!
          have hu_not_L : circMatch wL u ≠ u := by
            intro hfixL
            have hmemJI := hinside (t_last + d + 1) (by omega) (by omega)
            rw [show t_last + d + 1 = t_last + (d + 1) by omega, hstep_g, hprev, hside] at hmemJI
            obtain ⟨u', hu'_eq⟩ := exists_posExt_of_mem_sdiff hab hnL_lt.le hmemJI
            have hα_eq : α (posExt a b nL u, false) = (posExt a b nL u', false) :=
              Prod.ext hu'_eq.symm rfl
            have hu'_port : circMatch wL u' = u' := by
              by_contra hnp'
              have hb := hL_nonport u' hnp'
              have hback : α (posExt a b nL u', false) = (posExt a b nL u, false) := by
                rw [← hα_eq]; exact Equiv.Perm.ext_iff.mp hα (posExt a b nL u, false)
              rw [hback] at hb
              have heq := posExt_injective a b hab nL (congrArg Prod.fst hb).symm
              have hsq : circMatch wL (circMatch wL u') = u' := by
                change (circMatch wL * circMatch wL) u' = u'; rw [circMatch_sq_one]; rfl
              rw [← heq, hsq] at hfixL
              exact hnp' hfixL.symm
            have hmem_Good : t_last + d + 1 ∈ GoodT := Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, u',
               by rw [show t_last + d + 1 = t_last + (d + 1) by omega, hstep_g, hprev, hside]; exact hα_eq, hu'_port⟩
            have hle_max := Finset.le_max' GoodT _ hmem_Good
            change t_last + d + 1 ≤ t_last at hle_max; omega
          change α (posExt a b nL u, false) = (posExt a b nL (circMatch wL u), false)
          exact hL_nonport u hu_not_L
    -- Step 6: At `d = t_out - 1 - t_last`, `(g_ann ^ d) (w_start, false) = (v_end, false)`,
    -- so `(g_ann ^ (d + 1)) (w_start, false) = (v_end, true)` is an upper fixed point of `α_ann`!
    have hfinal := hagree (t_out - 1 - t_last) le_rfl
    rw [Nat.add_sub_of_le ht_last_le] at hfinal
    have hg_d_eq : (g_ann ^ (t_out - 1 - t_last)) (w_start, false) = (v_end, false) := by
      have h1 := congrArg Prod.fst hfinal; have h2 := congrArg Prod.snd hfinal
      dsimp only at h1 h2
      rw [← hv_eq] at h1; rw [hv_false] at h2
      exact Prod.ext (posExt_injective a b hab nL h1.symm) h2.symm
    have hg_d1 : (g_ann ^ (t_out - 1 - t_last + 1)) (w_start, false) = (v_end, true) := by
      rw [pow_succ']
      change α_ann (β_ann ((g_ann ^ (t_out - 1 - t_last)) (w_start, false))) = (v_end, true)
      rw [hg_d_eq]; exact Prod.ext hv_port rfl
    have hpp : portPartner α_ann β_ann (w_start, false) = (v_end, true) :=
      eq_portPartner_of_fixed_on_orbit hα_ann hβ_ann (siteFlip_fpf (Fin N))
        (Prod.ext hw_start_port rfl) (Prod.ext hv_port rfl) (by simp) hg_d1
    have hmem_th : (w_start, false) ∈ throughLowerPorts wL wU := by
      simp only [throughLowerPorts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Prod.ext hw_start_port rfl, by rw [hpp]⟩
    exact ⟨x_exit, t_last, w_start, hx_spec, ht_last_ge1, congrArg Prod.fst hw_start_eq, hmem_th⟩
  -- Build the injective map `infOrbitsMeeting g I → throughLowerPorts wL wU`!
  let φ : (O : Set (ℤ × Bool)) → (O ∈ infOrbitsMeeting g I) → Fin N × Bool := fun O hO =>
    ((horbit_to_port O hO).choose_spec.choose_spec.choose, false)
  have hφ_mem : ∀ O (hO : O ∈ infOrbitsMeeting g I), φ O hO ∈ throughLowerPorts wL wU :=
    fun O hO => (horbit_to_port O hO).choose_spec.choose_spec.choose_spec.2.2.2
  have hφ_inj : ∀ O₁ (hO₁ : O₁ ∈ infOrbitsMeeting g I) O₂ (hO₂ : O₂ ∈ infOrbitsMeeting g I),
      φ O₁ hO₁ = φ O₂ hO₂ → O₁ = O₂ := by
    intro O₁ hO₁ O₂ hO₂ heq
    by_contra hne
    have hsp₁ := (horbit_to_port O₁ hO₁).choose_spec.choose_spec.choose_spec
    have hsp₂ := (horbit_to_port O₂ hO₂).choose_spec.choose_spec.choose_spec
    have hw_eq : (horbit_to_port O₁ hO₁).choose_spec.choose_spec.choose =
        (horbit_to_port O₂ hO₂).choose_spec.choose_spec.choose := congrArg Prod.fst heq
    have hdisj := last_exit_tails_vertex_disjoint α hα I hO₁ hO₂ hne hsp₁.1 hsp₂.1 hsp₁.2.1 hsp₂.2.1
    exact hdisj (hsp₁.2.2.1.trans (by rw [hw_eq]; exact hsp₂.2.2.1.symm))
  -- Conclude `bInf ε I ω = (infOrbitsMeeting g I).encard ≤ (throughLowerPorts wL wU).card`!
  unfold bInf bCount throughPaths
  rw [← Set.encard_coe_eq_coe_finsetCard]
  let f : Set (ℤ × Bool) → Fin N × Bool := fun O =>
    if hO : O ∈ infOrbitsMeeting g I then φ O hO else (0, false)
  have hf_maps : Set.MapsTo f (infOrbitsMeeting g I) (throughLowerPorts wL wU : Set (Fin N × Bool)) := by
    intro O hO; simp only [f, dite_eq_left hO, Finset.mem_coe]; exact hφ_mem O hO
  have hf_inj : Set.InjOn f (infOrbitsMeeting g I) := by
    intro O₁ hO₁ O₂ hO₂ heq
    simp only [f, dite_eq_left hO₁, dite_eq_left hO₂] at heq
    exact hφ_inj O₁ hO₁ O₂ hO₂ heq
  exact Set.encard_le_encard_of_injOn hf_maps hf_inj

-- ============================================================================
-- 3. Retained / Discarded Mass Split & Bridge Tail Bound (`Lemma 5.4`)
-- ============================================================================

/-- Finite set of retained bad Step-1 outputs `(wL, wU, k)` of size `N` (`circMatch wU 0 = 0`). -/
noncomputable def retainedBad (N r m Q : ℕ) (δ : ℝ) [NeZero N] :
    Finset ((CircWord N × CircWord N) × ℕ) := by
  classical
  exact (((negPairsWithR N r).filter (fun p =>
      circMatch p.2 0 = 0 ∧
      throughPaths p.1 p.2 < m ∧
      δ * Real.sqrt (N : ℝ) ≤ ((-circSum p.2).toNat : ℝ) ∧
      seamCrossCount p.1 ≤ Q)) ×ˢ (Finset.range (N + 1))).filter
    (fun t => t.2 ≤ (-circSum t.1.2).toNat)

/-- **`Lemma 5.4` (Retained/discarded split & discarded mass bound):**
For all `X ≥ 1`, `r ≥ 1`, `m : ℕ`, `δ > 0`, `K ≥ 0`, setting `Q := ⌊K √X⌋₊`:
`annulusNuLt X r m ≤ 4 * (δ + exp(-K²)) + (δ² √X)⁻¹ * ∑_{N=1}^X 4⁻¹^N * #(retainedBad N r m Q δ)`. -/
theorem annulusNuLt_le_discarded_add_retained
    {X r m : ℕ} (hX : 1 ≤ X) (hr : 1 ≤ r) {δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) :
    let Q := Nat.floor (K * Real.sqrt (X : ℝ))
    annulusNuLt X r m ≤
      4 * (δ + Real.exp (-(K ^ 2))) +
      (δ ^ 2 * Real.sqrt (X : ℝ))⁻¹ *
        ∑ N ∈ Finset.Icc 1 X,
          if hN : N = 0 then 0
          else
            haveI : NeZero N := ⟨hN⟩
            (4 : ℝ)⁻¹ ^ N * ((retainedBad N r m Q δ).card : ℝ) := by
  classical
  set Q := Nat.floor (K * Real.sqrt (X : ℝ))
  have hsqrtX_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  -- Prove the per-N bound for every `N ∈ Finset.Icc 1 X`:
  have hperN : ∀ N ∈ Finset.Icc 1 X,
      (if hN : N = 0 then (0 : ℝ) else
        haveI : NeZero N := ⟨hN⟩
        (4 : ℝ)⁻¹ ^ N * (((negPairsWithR N r).filter (fun p => throughPaths p.1 p.2 < m)).card : ℝ)) ≤
      (if N % 2 = r % 2 then (4 * δ + Real.exp (-(K ^ 2))) * (uN N * pN N r) else 0) +
      (δ ^ 2)⁻¹ * (if hN : N = 0 then (0 : ℝ) else
        haveI : NeZero N := ⟨hN⟩
        (4 : ℝ)⁻¹ ^ N * ((retainedBad N r m Q δ).card : ℝ)) := by
    intro N hNmem
    have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hNmem).1
    have hNX : N ≤ X := (Finset.mem_Icc.mp hNmem).2
    have hN0 : N ≠ 0 := by omega
    have : NeZero N := ⟨hN0⟩
    simp only [hN0, dite_false]
    by_cases hadm : r ≤ N ∧ (N + r) % 2 = 0
    · have hrN : r ≤ N := hadm.1
      have hpar : (N + r) % 2 = 0 := hadm.2
      have hmod : N % 2 = r % 2 := by omega
      simp only [hmod, ite_true]
      -- Expand `1` over `(u₀ ∈ portsFinset p.2, k ∈ range (s + 1))` for each `p ∈ badPairs`!
      set badP := (negPairsWithR N r).filter (fun p => throughPaths p.1 p.2 < m)
      have hcard_split : (badP.card : ℝ) ≤
          (((negPairsWithR N r).filter (fun p => ((-circSum p.2).toNat : ℝ) < δ * Real.sqrt (N : ℝ))).card : ℝ) +
          (∑ p ∈ negPairsWithR N r,
            (((-circSum p.2).toNat : ℝ)⁻¹ *
              (((portsFinset p.2).filter (fun u₀ => Q + 1 ≤ seamCrossCount (rot u₀ p.1))).card : ℝ))) +
          (δ ^ 2)⁻¹ * ((retainedBad N r m Q δ).card : ℝ) := by
        -- For each `p ∈ badP`, let `s = (-circSum p.2).toNat` (`1 ≤ s ≤ N`, `(portsFinset p.2).card = s`)!
        have hp_bound : ∀ p ∈ badP,
            (1 : ℝ) ≤
              (if ((-circSum p.2).toNat : ℝ) < δ * Real.sqrt (N : ℝ) then (1 : ℝ) else 0) +
              (((-circSum p.2).toNat : ℝ)⁻¹ *
                (((portsFinset p.2).filter (fun u₀ => Q + 1 ≤ seamCrossCount (rot u₀ p.1))).card : ℝ)) +
              (δ ^ 2 * (N : ℝ))⁻¹ *
                ((((portsFinset p.2).filter (fun u₀ =>
                  δ * Real.sqrt (N : ℝ) ≤ ((-circSum p.2).toNat : ℝ) ∧
                  seamCrossCount (rot u₀ p.1) ≤ Q)).card : ℝ) * (((-circSum p.2).toNat : ℝ) + 1)) := by
          intro p hp
          have hp_mem := (Finset.mem_filter.mp hp).1
          have hp_neg := (Finset.mem_filter.mp hp_mem).2
          set s := (-circSum p.2).toNat
          have hs1 : 1 ≤ s := by omega
          have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
          have hcard_p : (portsFinset p.2).card = s := by
            unfold portsFinset; rw [card_ports_eq hp_neg.2]
          by_cases hs_lt : (s : ℝ) < δ * Real.sqrt (N : ℝ)
          · simp only [hs_lt, ite_true]
            have hnn1 : 0 ≤ (s : ℝ)⁻¹ * (((portsFinset p.2).filter (fun u₀ => Q + 1 ≤ seamCrossCount (rot u₀ p.1))).card : ℝ) := by positivity
            have hnn2 : 0 ≤ (δ ^ 2 * (N : ℝ))⁻¹ *
                ((((portsFinset p.2).filter (fun u₀ => δ * Real.sqrt (N : ℝ) ≤ (s : ℝ) ∧ seamCrossCount (rot u₀ p.1) ≤ Q)).card : ℝ) * ((s : ℝ) + 1)) := by positivity
            linarith
          · simp only [hs_lt, ite_false, zero_add]
            have hs_ge : δ * Real.sqrt (N : ℝ) ≤ (s : ℝ) := not_lt.mp hs_lt
            have hsq_ge : δ ^ 2 * (N : ℝ) ≤ (s : ℝ) ^ 2 := by
              have h1 := pow_le_pow_left₀ (by positivity) hs_ge 2
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)] at h1; exact h1
            have hinv_le : (s : ℝ)⁻¹ ≤ (δ ^ 2 * (N : ℝ))⁻¹ * ((s : ℝ) + 1) := by
              have hdN_pos : 0 < δ ^ 2 * (N : ℝ) := by positivity
              rw [inv_le_iff_one_le_mul₀ hs_pos]
              have : (δ ^ 2 * (N : ℝ))⁻¹ * ((s : ℝ) + 1) * (s : ℝ) = ((s : ℝ) ^ 2 + (s : ℝ)) / (δ ^ 2 * (N : ℝ)) := by
                field_simp
              rw [this, one_le_div hdN_pos]; linarith
            have hpart : ((portsFinset p.2).filter (fun u₀ => Q + 1 ≤ seamCrossCount (rot u₀ p.1))).card +
                ((portsFinset p.2).filter (fun u₀ => δ * Real.sqrt (N : ℝ) ≤ (s : ℝ) ∧ seamCrossCount (rot u₀ p.1) ≤ Q)).card = s := by
              have heq2 : (portsFinset p.2).filter (fun u₀ => δ * Real.sqrt (N : ℝ) ≤ (s : ℝ) ∧ seamCrossCount (rot u₀ p.1) ≤ Q) =
                  (portsFinset p.2).filter (fun u₀ => ¬ (Q + 1 ≤ seamCrossCount (rot u₀ p.1))) := by
                ext u₀; simp only [Finset.mem_filter, hs_ge, true_and]
                exact and_congr_right (fun _ => by omega)
              rw [heq2, Finset.card_filter_add_card_filter_not, hcard_p]
            have hpartR : (((portsFinset p.2).filter (fun u₀ => Q + 1 ≤ seamCrossCount (rot u₀ p.1))).card : ℝ) +
                (((portsFinset p.2).filter (fun u₀ => δ * Real.sqrt (N : ℝ) ≤ (s : ℝ) ∧ seamCrossCount (rot u₀ p.1) ≤ Q)).card : ℝ) = (s : ℝ) := by
              exact_mod_cast hpart
            have h1 : (1 : ℝ) = (s : ℝ)⁻¹ * (((portsFinset p.2).filter (fun u₀ => Q + 1 ≤ seamCrossCount (rot u₀ p.1))).card : ℝ) +
                (s : ℝ)⁻¹ * (((portsFinset p.2).filter (fun u₀ => δ * Real.sqrt (N : ℝ) ≤ (s : ℝ) ∧ seamCrossCount (rot u₀ p.1) ≤ Q)).card : ℝ) := by
              rw [← mul_add, hpartR, inv_mul_cancel₀ hs_pos.ne']
            have h2 : (s : ℝ)⁻¹ * (((portsFinset p.2).filter (fun u₀ => δ * Real.sqrt (N : ℝ) ≤ (s : ℝ) ∧ seamCrossCount (rot u₀ p.1) ≤ Q)).card : ℝ) ≤
                (δ ^ 2 * (N : ℝ))⁻¹ *
                  ((((portsFinset p.2).filter (fun u₀ => δ * Real.sqrt (N : ℝ) ≤ (s : ℝ) ∧ seamCrossCount (rot u₀ p.1) ≤ Q)).card : ℝ) * ((s : ℝ) + 1)) := by
              calc (s : ℝ)⁻¹ * _ ≤ ((δ ^ 2 * (N : ℝ))⁻¹ * ((s : ℝ) + 1)) * _ :=
                    mul_le_mul_of_nonneg_right hinv_le (Nat.cast_nonneg _)
                _ = _ := by ring
            linarith [h1, h2]
        have hsum_bad := Finset.sum_le_sum hp_bound
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_bad
        -- Bound each of the 3 sums:
        have hterm1 : ∑ p ∈ badP, (if ((-circSum p.2).toNat : ℝ) < δ * Real.sqrt (N : ℝ) then (1 : ℝ) else 0) ≤
            (((negPairsWithR N r).filter (fun p => ((-circSum p.2).toNat : ℝ) < δ * Real.sqrt (N : ℝ))).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast Finset.card_le_card (fun p hp => by
            simp only [badP, Finset.mem_filter] at hp ⊢; exact ⟨hp.1.1, hp.2⟩)
        have hterm2 : ∑ p ∈ badP,
              (((-circSum p.2).toNat : ℝ)⁻¹ *
                (((portsFinset p.2).filter (fun u₀ => Q + 1 ≤ seamCrossCount (rot u₀ p.1))).card : ℝ)) ≤
            ∑ p ∈ negPairsWithR N r,
              (((-circSum p.2).toNat : ℝ)⁻¹ *
                (((portsFinset p.2).filter (fun u₀ => Q + 1 ≤ seamCrossCount (rot u₀ p.1))).card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        -- Term 3: exact bijection `(p, u₀, k) ↔ (u₀, ((rot u₀ p.1, rot u₀ p.2), k))` with `Fin N × retainedBad`!
        have hterm3 : ∑ p ∈ badP, (δ ^ 2 * (N : ℝ))⁻¹ *
              ((((portsFinset p.2).filter (fun u₀ =>
                δ * Real.sqrt (N : ℝ) ≤ ((-circSum p.2).toNat : ℝ) ∧
                seamCrossCount (rot u₀ p.1) ≤ Q)).card : ℝ) * (((-circSum p.2).toNat : ℝ) + 1)) =
            (δ ^ 2)⁻¹ * ((retainedBad N r m Q δ).card : ℝ) := by
          rw [← Finset.mul_sum]
          have hcount_eq :
              ∑ p ∈ badP,
                ((portsFinset p.2).filter (fun u₀ =>
                  δ * Real.sqrt (N : ℝ) ≤ ((-circSum p.2).toNat : ℝ) ∧
                  seamCrossCount (rot u₀ p.1) ≤ Q)).card * ((-circSum p.2).toNat + 1) =
              N * (retainedBad N r m Q δ).card := by
            -- Rewrite LHS as cardinality of triples `(p, u₀, k)` and biject with `Fin N × retainedBad`!
            let S_pre : Finset ((CircWord N × CircWord N) × Fin N × ℕ) :=
              badP.biUnion (fun p =>
                ((portsFinset p.2).filter (fun u₀ =>
                  δ * Real.sqrt (N : ℝ) ≤ ((-circSum p.2).toNat : ℝ) ∧
                  seamCrossCount (rot u₀ p.1) ≤ Q) ×ˢ
                 Finset.range ((-circSum p.2).toNat + 1)).image (fun uk => (p, uk)))
            have hS_card : S_pre.card =
                ∑ p ∈ badP,
                  ((portsFinset p.2).filter (fun u₀ =>
                    δ * Real.sqrt (N : ℝ) ≤ ((-circSum p.2).toNat : ℝ) ∧
                    seamCrossCount (rot u₀ p.1) ≤ Q)).card * ((-circSum p.2).toNat + 1) := by
              rw [Finset.card_biUnion]
              · apply Finset.sum_congr rfl; intro p _
                rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
                    Finset.card_product, Finset.card_range]
              · intro p₁ _ p₂ _ hne
                rw [Function.onFun, Finset.disjoint_left]; intro x hx1 hx2
                obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
                obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx2
                exact hne (congrArg Prod.fst heq).symm
            rw [← hS_card, show N * (retainedBad N r m Q δ).card =
                ((Finset.univ : Finset (Fin N)) ×ˢ retainedBad N r m Q δ).card by
                  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]]
            refine Finset.card_bij (fun x _ => (x.2.1, ((rot x.2.1 x.1.1, rot x.2.1 x.1.2), x.2.2))) ?_ ?_ ?_
            · rintro ⟨⟨wL, wU⟩, u₀, k⟩ hx
              obtain ⟨p, hp, hmem_i⟩ := Finset.mem_biUnion.mp hx
              obtain ⟨⟨u', k'⟩, huk, heq⟩ := Finset.mem_image.mp hmem_i
              rcases Prod.mk.inj heq with ⟨rfl, huk_eq⟩
              rcases Prod.mk.inj huk_eq with ⟨rfl, rfl⟩
              have hp' := Finset.mem_filter.mp hp
              have hp_neg := (Finset.mem_filter.mp hp'.1).2
              have hu_f := Finset.mem_filter.mp (Finset.mem_product.mp huk).1
              have hk_r := Finset.mem_range.mp (Finset.mem_product.mp huk).2
              dsimp only at hk_r
              have hu_port : circMatch wU u' = u' := (Finset.mem_filter.mp hu_f.1).2
              have hs_le_N : (-circSum wU).toNat ≤ N := by
                have h := wordSum_eq_two_mul_countTrue_sub (circToList wU)
                rw [wordSum_circToList, circToList_length] at h; omega
              simp only [Finset.mem_product, Finset.mem_univ, true_and, retainedBad, Finset.mem_filter,
                negPairsWithR, Finset.mem_range, circSum_rot, throughPaths_rot]
              refine ⟨⟨⟨⟨hp_neg.1, hp_neg.2⟩, ?_, hp'.2, hu_f.2.1, hu_f.2.2⟩, by omega⟩, by omega⟩
              rw [circMatch_rot, zero_add, hu_port, sub_self]
            · rintro ⟨⟨wL₁, wU₁⟩, u₁, k₁⟩ _ ⟨⟨wL₂, wU₂⟩, u₂, k₂⟩ _ heq
              have hu : u₁ = u₂ := congrArg Prod.fst heq; subst hu
              have hL := congrArg (fun z => rot (-u₁) z.2.1.1) heq
              have hU := congrArg (fun z => rot (-u₁) z.2.1.2) heq
              have hk := congrArg (fun z => z.2.2) heq
              dsimp only at hL hU hk
              rw [rot_add, rot_add, neg_add_cancel, rot_zero, rot_zero] at hL hU
              rw [hL, hU, hk]
            · rintro ⟨u₀, ⟨wL_r, wU_r⟩, k⟩ hmem
              simp only [Finset.mem_product, Finset.mem_univ, true_and, retainedBad, Finset.mem_filter,
                negPairsWithR, Finset.mem_range] at hmem
              refine ⟨((rot (-u₀) wL_r, rot (-u₀) wU_r), u₀, k), ?_, ?_⟩
              · rw [Finset.mem_biUnion]
                refine ⟨(rot (-u₀) wL_r, rot (-u₀) wU_r), ?_, Finset.mem_image.mpr ⟨(u₀, k), ?_, rfl⟩⟩
                · simp only [badP, negPairsWithR, Finset.mem_filter, Finset.mem_univ, true_and,
                    circSum_rot, throughPaths_rot]
                  exact ⟨hmem.1.1.1, hmem.1.1.2.2.1⟩
                · simp only [Finset.mem_product, Finset.mem_filter, portsFinset, Finset.mem_univ, true_and,
                    Finset.mem_range, circSum_rot, rot_add, add_neg_cancel, rot_zero]
                  refine ⟨⟨?_, hmem.1.1.2.2.2.1, hmem.1.1.2.2.2.2⟩, by omega⟩
                  rw [circMatch_rot, add_neg_cancel, hmem.1.1.2.1, sub_neg_eq_add, zero_add]
              · simp only [rot_add, add_neg_cancel, rot_zero]
          have hcountR : (∑ p ∈ badP,
              (((portsFinset p.2).filter (fun u₀ =>
                δ * Real.sqrt (N : ℝ) ≤ ((-circSum p.2).toNat : ℝ) ∧
                seamCrossCount (rot u₀ p.1) ≤ Q)).card : ℝ) * (((-circSum p.2).toNat : ℝ) + 1)) =
              (N : ℝ) * ((retainedBad N r m Q δ).card : ℝ) := by
            have := congrArg (Nat.cast (R := ℝ)) hcount_eq
            push_cast at this; exact this
          rw [hcountR]
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
          have hδ_ne : δ ≠ 0 := hδ.ne'
          field_simp
        linarith
      -- Now multiply `hcard_split` by `4⁻¹ ^ N` and bound the first two terms!
      have hpart1_bound : (4 : ℝ)⁻¹ ^ N *
          (((negPairsWithR N r).filter (fun p => ((-circSum p.2).toNat : ℝ) < δ * Real.sqrt (N : ℝ))).card : ℝ) ≤
          4 * δ * (uN N * pN N r) := by
        have hprod : (negPairsWithR N r).filter (fun p => ((-circSum p.2).toNat : ℝ) < δ * Real.sqrt (N : ℝ)) =
            ((Finset.univ : Finset (CircWord N)).filter (fun w => circSum w = -(r : ℤ))) ×ˢ
            ((Finset.univ : Finset (CircWord N)).filter (fun w => circSum w < 0 ∧ ((-circSum w).toNat : ℝ) < δ * Real.sqrt (N : ℝ))) := by
          ext ⟨wL, wU⟩; simp only [negPairsWithR, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]; tauto
        rw [hprod, Finset.card_product, Nat.cast_mul]
        have h4 : (4 : ℝ)⁻¹ ^ N = (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ N := by rw [← mul_pow]; norm_num
        have hL_pN : (2 : ℝ)⁻¹ ^ N * (((Finset.univ : Finset (CircWord N)).filter (fun w => circSum w = -(r : ℤ))).card : ℝ) = pN N r := by
          rw [← prob_words_with_neg_sum N r]; congr 2
          refine Finset.card_bij (fun w _ => circToList w) ?_ ?_ ?_
          · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_allWords_iff] at hw ⊢
            exact ⟨circToList_length w, by rwa [wordSum_circToList]⟩
          · intro u _ v _ heq; funext i; have := congrArg (fun l => l[i.1]?) heq; simpa [circToList] using this
          · intro l hl; simp only [Finset.mem_filter, mem_allWords_iff] at hl
            refine ⟨listToCirc l hl.1, ?_, circToList_listToCirc l hl.1⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← wordSum_circToList, circToList_listToCirc]; exact hl.2
        have hU_sum : (2 : ℝ)⁻¹ ^ N *
            (((Finset.univ : Finset (CircWord N)).filter (fun w => circSum w < 0 ∧ ((-circSum w).toNat : ℝ) < δ * Real.sqrt (N : ℝ))).card : ℝ) =
            ∑ s ∈ (Finset.Icc 1 N).filter (fun s : ℕ => (s : ℝ) < δ * Real.sqrt (N : ℝ)), pN N s := by
          have hfib : (((Finset.univ : Finset (CircWord N)).filter (fun w => circSum w < 0 ∧ ((-circSum w).toNat : ℝ) < δ * Real.sqrt (N : ℝ))).card : ℝ) =
              ∑ s ∈ (Finset.Icc 1 N).filter (fun s : ℕ => (s : ℝ) < δ * Real.sqrt (N : ℝ)),
                (((allWords N).filter (fun l => wordSum l = -(s : ℤ))).card : ℝ) := by
            norm_cast
            rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := fun w : CircWord N => (-circSum w).toNat)
                (t := (Finset.Icc 1 N).filter (fun s : ℕ => (s : ℝ) < δ * Real.sqrt (N : ℝ)))]
            · apply Finset.sum_congr rfl; intro s hs
              have hs' := Finset.mem_filter.mp hs; have hsI := Finset.mem_Icc.mp hs'.1
              rw [Finset.sum_const, smul_eq_mul, mul_one]
              refine Finset.card_bij (fun w _ => circToList w) ?_ ?_ ?_
              · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_allWords_iff] at hw ⊢
                exact ⟨circToList_length w, by rw [wordSum_circToList]; omega⟩
              · intro u _ v _ heq; funext i; have := congrArg (fun l => l[i.1]?) heq; simpa [circToList] using this
              · intro l hl; simp only [Finset.mem_filter, mem_allWords_iff] at hl
                refine ⟨listToCirc l hl.1, ?_, circToList_listToCirc l hl.1⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                have hcs : circSum (listToCirc l hl.1) = -(s : ℤ) := by
                  rw [← wordSum_circToList, circToList_listToCirc]; exact hl.2
                rw [hcs]; exact ⟨⟨by omega, by simpa using hs'.2⟩, by omega⟩
            · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hw ⊢
              have hge : -(N : ℤ) ≤ circSum w := by
                have h := wordSum_eq_two_mul_countTrue_sub (circToList w); rw [wordSum_circToList, circToList_length] at h; omega
              exact ⟨⟨by omega, by omega⟩, hw.2⟩
          rw [hfib, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun s _ => prob_words_with_neg_sum N s)
        have hdisc := discarded_s_bound hN1 hδ
        have hu_pos : 0 < uN N := lt_of_lt_of_le (by norm_num) (uN_ge_quarter hN1)
        have hU_le : ∑ s ∈ (Finset.Icc 1 N).filter (fun s : ℕ => (s : ℝ) < δ * Real.sqrt (N : ℝ)), pN N s ≤ 4 * δ * uN N := by
          have := mul_le_mul_of_nonneg_left hdisc hu_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul, mul_comm (uN N)] at this
        calc (4 : ℝ)⁻¹ ^ N * _
            = ((2 : ℝ)⁻¹ ^ N * (((Finset.univ : Finset (CircWord N)).filter (fun w => circSum w = -(r : ℤ))).card : ℝ)) *
              ((2 : ℝ)⁻¹ ^ N * (((Finset.univ : Finset (CircWord N)).filter (fun w => circSum w < 0 ∧ ((-circSum w).toNat : ℝ) < δ * Real.sqrt (N : ℝ))).card : ℝ)) := by
                rw [h4]; ring
          _ = pN N r * ∑ s ∈ (Finset.Icc 1 N).filter (fun s : ℕ => (s : ℝ) < δ * Real.sqrt (N : ℝ)), pN N s := by
                rw [hL_pN, hU_sum]
          _ ≤ pN N r * (4 * δ * uN N) := mul_le_mul_of_nonneg_left hU_le (pN_nonneg N r)
          _ = 4 * δ * (uN N * pN N r) := by ring
      have hpart2_bound : (4 : ℝ)⁻¹ ^ N *
          (∑ p ∈ negPairsWithR N r,
            (((-circSum p.2).toNat : ℝ)⁻¹ *
              (((portsFinset p.2).filter (fun u₀ => Q + 1 ≤ seamCrossCount (rot u₀ p.1))).card : ℝ))) ≤
          Real.exp (-(K ^ 2)) * (uN N * pN N r) := by
        set W_r := (Finset.univ : Finset (CircWord N)).filter (fun w => circSum w = -(r : ℤ))
        set W_U := (Finset.univ : Finset (CircWord N)).filter (fun w => circSum w < 0)
        have hprod : negPairsWithR N r = W_r ×ˢ W_U := by
          ext ⟨wL, wU⟩; simp [negPairsWithR, W_r, W_U]
        rw [hprod, Finset.sum_product_right]
        -- For every fixed `wU ∈ W_U` and every `u₀ ∈ portsFinset wU`:
        have hper_u0 : ∀ u₀ : Fin N,
            ((W_r.filter (fun wL => Q + 1 ≤ seamCrossCount (rot u₀ wL))).card : ℝ) ≤
              Real.exp (-(K ^ 2)) * (W_r.card : ℝ) := by
          intro u₀
          have hbij1 : (W_r.filter (fun wL => Q + 1 ≤ seamCrossCount (rot u₀ wL))).card =
              ((allWords N).filter (fun l => wordSum l = -(r : ℤ) ∧ hitsBelow l (-(r : ℤ) - ((Q + 1 : ℕ) : ℤ)))).card := by
            refine Finset.card_bij (fun wL _ => circToList (rot u₀ wL)) ?_ ?_ ?_
            · intro wL hwL
              simp only [W_r, Finset.mem_filter, Finset.mem_univ, true_and, mem_allWords_iff] at hwL ⊢
              refine ⟨circToList_length _, by rw [wordSum_circToList, circSum_rot, hwL.1], ?_⟩
              exact (seamCrossCount_ge_iff_hitsBelow (by rw [circSum_rot, hwL.1]) (Q + 1)).mp hwL.2
            · intro a _ b _ heq
              have hrot_eq : rot u₀ a = rot u₀ b := by
                funext i; have := congrArg (fun l => l[i.1]?) heq; simpa [circToList] using this
              have := congrArg (rot (-u₀)) hrot_eq
              rwa [rot_add, rot_add, neg_add_cancel, rot_zero, rot_zero] at this
            · intro l hl; simp only [Finset.mem_filter, mem_allWords_iff] at hl
              refine ⟨rot (-u₀) (listToCirc l hl.1), ?_, by rw [rot_add, add_neg_cancel, rot_zero, circToList_listToCirc]⟩
              simp only [W_r, Finset.mem_filter, Finset.mem_univ, true_and, circSum_rot, rot_add, add_neg_cancel, rot_zero]
              have hcs : circSum (listToCirc l hl.1) = -(r : ℤ) := by rw [← wordSum_circToList, circToList_listToCirc]; exact hl.2.1
              exact ⟨hcs, (seamCrossCount_ge_iff_hitsBelow hcs (Q + 1)).mpr (by simpa [circToList_listToCirc] using hl.2.2)⟩
          have hbij2 : W_r.card = ((allWords N).filter (fun l => wordSum l = -(r : ℤ))).card := by
            refine Finset.card_bij (fun wL _ => circToList wL) ?_ ?_ ?_
            · intro wL hwL; simp only [W_r, Finset.mem_filter, Finset.mem_univ, true_and, mem_allWords_iff] at hwL ⊢
              exact ⟨circToList_length _, by rwa [wordSum_circToList]⟩
            · intro a _ b _ heq; funext i; have := congrArg (fun l => l[i.1]?) heq; simpa [circToList] using this
            · intro l hl; simp only [Finset.mem_filter, mem_allWords_iff] at hl
              refine ⟨listToCirc l hl.1, ?_, circToList_listToCirc l hl.1⟩
              simp only [W_r, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [← wordSum_circToList, circToList_listToCirc]; exact hl.2
          rw [hbij1, hbij2]
          have hpos_den : (0 : ℝ) < (((allWords N).filter (fun l => wordSum l = -(r : ℤ))).card : ℝ) := by
            rw [card_words_with_neg_sum, ite_eq_left hadm]; exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
          have hbr := bridge_hit_below_prob_le_exp (a := Q + 1) hN1 hr hrN hpar
          have hexp := exp_neg_sq_div_le_exp_neg_K_sq hN1 hNX hK
          exact (div_le_iff₀ hpos_den).mp (hbr.trans hexp)
        have hper_wU : ∀ wU ∈ W_U,
            ∑ wL ∈ W_r, (((-circSum wU).toNat : ℝ)⁻¹ *
              (((portsFinset wU).filter (fun u₀ => Q + 1 ≤ seamCrossCount (rot u₀ wL))).card : ℝ)) ≤
            Real.exp (-(K ^ 2)) * (W_r.card : ℝ) := by
          intro wU hwU
          have hnegU : circSum wU < 0 := (Finset.mem_filter.mp hwU).2
          have hcard_p : (portsFinset wU).card = (-circSum wU).toNat := by
            unfold portsFinset; rw [card_ports_eq hnegU]
          have hs_pos : (0 : ℝ) < ((-circSum wU).toNat : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [← Finset.mul_sum]
          have hswap : (∑ wL ∈ W_r, (((portsFinset wU).filter (fun u₀ => Q + 1 ≤ seamCrossCount (rot u₀ wL))).card : ℝ)) =
              ∑ u₀ ∈ portsFinset wU, ((W_r.filter (fun wL => Q + 1 ≤ seamCrossCount (rot u₀ wL))).card : ℝ) := by
            norm_cast
            simp only [Finset.card_filter]
            exact Finset.sum_comm
          rw [hswap]
          calc ((-circSum wU).toNat : ℝ)⁻¹ * ∑ u₀ ∈ portsFinset wU, ((W_r.filter (fun wL => Q + 1 ≤ seamCrossCount (rot u₀ wL))).card : ℝ)
              ≤ ((-circSum wU).toNat : ℝ)⁻¹ * ∑ _u₀ ∈ portsFinset wU, (Real.exp (-(K ^ 2)) * (W_r.card : ℝ)) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u₀ _ => hper_u0 u₀)) (by positivity)
            _ = ((-circSum wU).toNat : ℝ)⁻¹ * (((portsFinset wU).card : ℝ) * (Real.exp (-(K ^ 2)) * (W_r.card : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = Real.exp (-(K ^ 2)) * (W_r.card : ℝ) := by
                rw [hcard_p]; field_simp
        have hsum_U : (∑ wU ∈ W_U, ∑ wL ∈ W_r, (((-circSum wU).toNat : ℝ)⁻¹ *
              (((portsFinset wU).filter (fun u₀ => Q + 1 ≤ seamCrossCount (rot u₀ wL))).card : ℝ))) ≤
            Real.exp (-(K ^ 2)) * ((negPairsWithR N r).card : ℝ) := by
          calc _ ≤ ∑ _wU ∈ W_U, (Real.exp (-(K ^ 2)) * (W_r.card : ℝ)) := Finset.sum_le_sum hper_wU
            _ = (W_U.card : ℝ) * (Real.exp (-(K ^ 2)) * (W_r.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = Real.exp (-(K ^ 2)) * ((negPairsWithR N r).card : ℝ) := by
                rw [hprod, Finset.card_product, Nat.cast_mul]; ring
        calc (4 : ℝ)⁻¹ ^ N * _ ≤ (4 : ℝ)⁻¹ ^ N * (Real.exp (-(K ^ 2)) * ((negPairsWithR N r).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_U (by positivity)
          _ = Real.exp (-(K ^ 2)) * ((4 : ℝ)⁻¹ ^ N * ((negPairsWithR N r).card : ℝ)) := by ring
          _ = Real.exp (-(K ^ 2)) * (uN N * pN N r) := by rw [card_negPairsWithR_eq N r hr]
      have hmul4 := mul_le_mul_of_nonneg_left hcard_split (by positivity : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ N)
      linarith
    · -- Inadmissible `(N, r)`: `negPairsWithR N r = ∅`, so LHS = 0 ≤ RHS!
      have hempty : negPairsWithR N r = ∅ := by
        ext ⟨wL, wU⟩
        simp only [negPairsWithR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hsum, _⟩
        have h := wordSum_eq_two_mul_countTrue_sub (circToList wL)
        rw [wordSum_circToList, circToList_length, hsum] at h
        have hle : countTrue (circToList wL) ≤ N := by
          simpa [countTrue, circToList_length] using (List.count_le_length (a := true) (l := circToList wL))
        omega
      rw [hempty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, mul_zero]
      have hnn1 : 0 ≤ if N % 2 = r % 2 then (4 * δ + Real.exp (-(K ^ 2))) * (uN N * pN N r) else 0 := by
        split_ifs
        · exact mul_nonneg (by positivity) (mul_nonneg (uN_nonneg N) (pN_nonneg N r))
        · exact le_rfl
      have hnn2 : 0 ≤ (δ ^ 2)⁻¹ * ((4 : ℝ)⁻¹ ^ N * ((retainedBad N r m Q δ).card : ℝ)) := by positivity
      linarith
  -- Sum `hperN` over `N ∈ Finset.Icc 1 X` and multiply by `(√X)⁻¹`:
  unfold annulusNuLt
  have hsum := Finset.sum_le_sum hperN
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hsqrtX_pos.le)
  have hdisc_pull :
      (Real.sqrt (X : ℝ))⁻¹ * ∑ N ∈ Finset.Icc 1 X,
        (if N % 2 = r % 2 then (4 * δ + Real.exp (-(K ^ 2))) * (uN N * pN N r) else 0) =
      (4 * δ + Real.exp (-(K ^ 2))) * ZN X r := by
    unfold ZN
    have hcongr : ∑ N ∈ Finset.Icc 1 X, (if N % 2 = r % 2 then (4 * δ + Real.exp (-(K ^ 2))) * (uN N * pN N r) else 0) =
        (4 * δ + Real.exp (-(K ^ 2))) * ∑ N ∈ Finset.Icc 1 X, if N % 2 = r % 2 then uN N * pN N r else 0 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro N _; split_ifs <;> ring
    rw [hcongr]; ring
  have hZ_le : (4 * δ + Real.exp (-(K ^ 2))) * ZN X r ≤ 4 * (δ + Real.exp (-(K ^ 2))) := by
    have h1 : (4 * δ + Real.exp (-(K ^ 2))) * ZN X r ≤ (4 * δ + Real.exp (-(K ^ 2))) * 1 :=
      mul_le_mul_of_nonneg_left (ZN_le_one hX r) (by positivity)
    have hexp_pos : 0 < Real.exp (-(K ^ 2)) := Real.exp_pos _
    linarith
  have hret_eq : (Real.sqrt (X : ℝ))⁻¹ * ((δ ^ 2)⁻¹ *
      ∑ N ∈ Finset.Icc 1 X,
        if hN : N = 0 then (0 : ℝ) else
          haveI : NeZero N := ⟨hN⟩
          (4 : ℝ)⁻¹ ^ N * ((retainedBad N r m Q δ).card : ℝ)) =
      (δ ^ 2 * Real.sqrt (X : ℝ))⁻¹ *
      ∑ N ∈ Finset.Icc 1 X,
        if hN : N = 0 then (0 : ℝ) else
          haveI : NeZero N := ⟨hN⟩
          (4 : ℝ)⁻¹ ^ N * ((retainedBad N r m Q δ).card : ℝ) := by
    rw [mul_inv, ← mul_assoc, mul_comm (Real.sqrt (X : ℝ))⁻¹]
  rw [mul_add, hdisc_pull, hret_eq] at hmul
  linarith

-- ============================================================================
-- 4. Exterior `L²` Density Bound (`Lemma 5.5`) & `Proposition 5.1`
-- ============================================================================

/-- Elementary `ℝ≥0∞` Cauchy–Schwarz inequality for `1_A * f` when `∫⁻ f² ≤ 36` and `μ A ≤ ofReal η`. -/
lemma lintegral_indicator_mul_le_six_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Set Ω} (hA : MeasurableSet A) {f : Ω → ℝ≥0∞} (_hf : Measurable f)
    {η : ℝ} (hη : 0 < η) (hμA : μ A ≤ ENNReal.ofReal η)
    (hf2 : (∫⁻ ω, f ω ^ 2 ∂μ) ≤ 36) :
    (∫⁻ ω, A.indicator 1 ω * f ω ∂μ) ≤ ENNReal.ofReal (6 * Real.sqrt η) := by
  have hsqrt_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  set t : ℝ≥0∞ := ENNReal.ofReal (6 / Real.sqrt η)
  have ht_pos : 0 < t := ENNReal.ofReal_pos.mpr (by positivity)
  have ht_ne_top : t ≠ ⊤ := ENNReal.ofReal_ne_top
  have ht_inv : t⁻¹ = ENNReal.ofReal (Real.sqrt η / 6) := by
    dsimp only [t]; rw [← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]
  -- Pointwise Young inequality: `2 * (x * y) ≤ t * x² + t⁻¹ * y²` in `ℝ≥0∞`!
  have hyoung : ∀ x y : ℝ≥0∞, 2 * (x * y) ≤ t * x ^ 2 + t⁻¹ * y ^ 2 := by
    intro x y
    by_cases hx0 : x = 0
    · simp [hx0]
    by_cases hy0 : y = 0
    · simp [hy0]
    by_cases hxt : x = ⊤
    · subst hxt
      have : t * (⊤ : ℝ≥0∞) ^ 2 = ⊤ := by
        rw [sq, ENNReal.top_mul_top, ENNReal.mul_top ht_pos.ne']
      rw [this]; simp
    by_cases hyt : y = ⊤
    · subst hyt
      have hti_pos : 0 < t⁻¹ := ENNReal.inv_pos.mpr ht_ne_top
      have : t⁻¹ * (⊤ : ℝ≥0∞) ^ 2 = ⊤ := by
        rw [sq, ENNReal.top_mul_top, ENNReal.mul_top hti_pos.ne']
      rw [this]; simp
    -- Both `x, y` are finite nonnegative reals!
    rw [← ENNReal.ofReal_toReal hxt, ← ENNReal.ofReal_toReal hyt]
    have hx_nn : 0 ≤ x.toReal := ENNReal.toReal_nonneg
    have hy_nn : 0 ≤ y.toReal := ENNReal.toReal_nonneg
    rw [ht_inv]
    dsimp only [t]
    rw [← ENNReal.ofReal_mul hx_nn, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_pow hx_nn, ← ENNReal.ofReal_pow hy_nn,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hsq : 0 ≤ (Real.sqrt (6 / Real.sqrt η) * x.toReal - Real.sqrt (Real.sqrt η / 6) * y.toReal) ^ 2 := sq_nonneg _
    have hmul_sq : Real.sqrt (6 / Real.sqrt η) * Real.sqrt (Real.sqrt η / 6) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have h1 : (6 / Real.sqrt η) * (Real.sqrt η / 6) = 1 := by field_simp
      rw [h1, Real.sqrt_one]
    have h2 : (Real.sqrt (6 / Real.sqrt η) * x.toReal - Real.sqrt (Real.sqrt η / 6) * y.toReal) ^ 2 =
        (6 / Real.sqrt η) * x.toReal ^ 2 + (Real.sqrt η / 6) * y.toReal ^ 2 - 2 * (x.toReal * y.toReal) := by
      have h1a : Real.sqrt (6 / Real.sqrt η) ^ 2 = 6 / Real.sqrt η := Real.sq_sqrt (by positivity)
      have h1b : Real.sqrt (Real.sqrt η / 6) ^ 2 = Real.sqrt η / 6 := Real.sq_sqrt (by positivity)
      calc (Real.sqrt (6 / Real.sqrt η) * x.toReal - Real.sqrt (Real.sqrt η / 6) * y.toReal) ^ 2
          = Real.sqrt (6 / Real.sqrt η) ^ 2 * x.toReal ^ 2 + Real.sqrt (Real.sqrt η / 6) ^ 2 * y.toReal ^ 2 -
              2 * (Real.sqrt (6 / Real.sqrt η) * Real.sqrt (Real.sqrt η / 6)) * (x.toReal * y.toReal) := by ring
        _ = (6 / Real.sqrt η) * x.toReal ^ 2 + (Real.sqrt η / 6) * y.toReal ^ 2 - 2 * (x.toReal * y.toReal) := by
              rw [h1a, h1b, hmul_sq]; ring
    linarith
  have hm_ind : Measurable (A.indicator (1 : Ω → ℝ≥0∞)) := measurable_const.indicator hA
  have hint_le : 2 * (∫⁻ ω, A.indicator 1 ω * f ω ∂μ) ≤
      t * (∫⁻ ω, (A.indicator 1 ω) ^ 2 ∂μ) + t⁻¹ * (∫⁻ ω, f ω ^ 2 ∂μ) := by
    rw [← lintegral_const_mul' (2 : ℝ≥0∞) _ (by norm_num),
        ← lintegral_const_mul' t _ ht_ne_top,
        ← lintegral_const_mul' t⁻¹ _ (ENNReal.inv_ne_top.mpr ht_pos.ne'),
        ← lintegral_add_left ((hm_ind.pow_const 2).const_mul t)]
    exact lintegral_mono (fun ω => hyoung (A.indicator 1 ω) (f ω))
  have hind_sq : (∫⁻ ω, (A.indicator (1 : Ω → ℝ≥0∞) ω) ^ 2 ∂μ) = μ A := by
    have hpt : ∀ ω, (A.indicator (1 : Ω → ℝ≥0∞) ω) ^ 2 = A.indicator 1 ω := by
      intro ω; by_cases hω : ω ∈ A <;> simp [hω]
    simp_rw [hpt]
    rw [lintegral_indicator hA]
    simp only [Pi.one_apply, lintegral_one, Measure.restrict_apply_univ]
  rw [hind_sq] at hint_le
  have hrhs_le : t * μ A + t⁻¹ * (∫⁻ ω, f ω ^ 2 ∂μ) ≤ 2 * ENNReal.ofReal (6 * Real.sqrt η) := by
    have h1 : t * μ A ≤ ENNReal.ofReal (6 * Real.sqrt η) := by
      calc t * μ A ≤ t * ENNReal.ofReal η := by gcongr
        _ = ENNReal.ofReal ((6 / Real.sqrt η) * η) := by rw [← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (6 * Real.sqrt η) := by
            congr 1
            have hsq_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
            calc (6 / Real.sqrt η) * η
                = (6 / Real.sqrt η) * (Real.sqrt η * Real.sqrt η) := by rw [Real.mul_self_sqrt hη.le]
              _ = 6 * Real.sqrt η := by field_simp [hsq_pos.ne']
    have h2 : t⁻¹ * (∫⁻ ω, f ω ^ 2 ∂μ) ≤ ENNReal.ofReal (6 * Real.sqrt η) := by
      calc t⁻¹ * (∫⁻ ω, f ω ^ 2 ∂μ) ≤ t⁻¹ * 36 := by gcongr
        _ = ENNReal.ofReal ((Real.sqrt η / 6) * 36) := by
            rw [ht_inv, show (36 : ℝ≥0∞) = ENNReal.ofReal 36 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (6 * Real.sqrt η) := by congr 1; ring
    calc t * μ A + t⁻¹ * (∫⁻ ω, f ω ^ 2 ∂μ)
        ≤ ENNReal.ofReal (6 * Real.sqrt η) + ENNReal.ofReal (6 * Real.sqrt η) := add_le_add h1 h2
      _ = 2 * ENNReal.ofReal (6 * Real.sqrt η) := by ring
  have h2le : 2 * (∫⁻ ω, A.indicator 1 ω * f ω ∂μ) ≤ 2 * ENNReal.ofReal (6 * Real.sqrt η) :=
    le_trans hint_le hrhs_le
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2le

set_option maxHeartbeats 1200000 in
/-- **`Proposition 5.1` (Uniform lower bound on `ν_{X, r}(M < m)`):**
If `ε < 2`, `1 ≤ m`, and `0 < noodleMeasure {ω | (m : ℕ∞) ≤ EInf ε ω}`, then
`∀ ζ > 0, ∃ R, ∀ r ≥ R, r % 2 = ε → ∀ X ≥ 1, annulusNuLt X r m < ζ`. -/
theorem proposition_5_1 {ε m : ℕ} (hε : ε < 2) (hm : 1 ≤ m)
    (hpos : 0 < noodleMeasure {ω | (m : ℕ∞) ≤ EInf ε ω}) :
    ∀ ζ > 0, ∃ R : ℕ, ∀ r ≥ R, r % 2 = ε → ∀ X ≥ 1, annulusNuLt X r m < ζ := by
  classical
  -- Apply `TailBounds.proposition_5_1_quantifiers` with `C := 4`!
  refine proposition_5_1_quantifiers (ε := ε) (C := 4) (by norm_num)
    (fun r X => annulusNuLt X r m) (fun δ K η hδ0 hδ1 hK1 hη0 => ?_)
  -- Step 1: Invoke `Lemma 5.2` to get witness interval `I = [a, b] ∋ 0` with Dyck upper word!
  obtain ⟨a, b, patL, patU, ha, hb, heven, hpatU_dyck, hC_lt⟩ := lemma_5_2 hε hm hpos hη0
  have hab : a ≤ b := le_trans ha hb
  set I := Finset.Icc a b
  set C := cyl (I ×ˢ (Finset.univ : Finset Bool)) (fun p => if p.2 then patU p.1 else patL p.1)
  -- Extract `l`, `t`, `r₀ := l + t` from the linear lower word `wI` on `I`!
  set bL := bLower ε b
  set wI := subword (fun n => patL (coordL ε n)) a (bL + 1)
  set l : ℕ := (-minPref wI).toNat
  set t : ℕ := (wordSum wI - minPref wI).toNat
  have hwI_min : minPref wI = -(l : ℤ) := by have := minPref_nonpos wI; dsimp only [l]; omega
  have hwI_sum : wordSum wI = (t : ℤ) - (l : ℤ) := by have := minPref_le_wordSum wI; dsimp only [l, t]; omega
  set r₀ : ℕ := l + t
  have hr₀_par : r₀ % 2 = ε := by
    have hlen : wI.length = (b - a + 1).toNat - ε := by
      dsimp only [wI, bL, bLower]; rw [subword_length]
      have hmod : ε % 2 = ε := Nat.mod_eq_of_lt hε
      rw [hmod]
      rcases (show ε = 0 ∨ ε = 1 by omega) with rfl | rfl <;> simp <;> omega
    have hws := wordSum_eq_two_mul_countTrue_sub wI
    rw [hwI_sum, hlen] at hws
    omega
  -- Exterior probability space `Ω_ext := ExtSpace I` and `μ_ext := fairProd _`!
  set μ_ext : Measure (ExtSpace I) := fairProd {p : ℤ × Bool // p.1 ∉ I}
  set A_ext : Set (ExtSpace I) := {ω_ext | bInf ε I (plugI I patL patU ω_ext) < (m : ℕ∞)}
  have hA_meas : MeasurableSet A_ext :=
    ((measurable_bInf ε I).comp (measurable_plugI I patL patU))
      (MeasurableSet.of_discrete : MeasurableSet (Set.Iio (m : ℕ∞)))
  -- Prove `μ_ext A_ext ≤ ENNReal.ofReal η` and `μ_ext {plugI ∉ goodNoodle} = 0` via `fairProd_inter_indep`!
  have hC_pos : 0 < noodleMeasure C := fairProd_cyl_pos _ _
  have hC_ne_top : noodleMeasure C ≠ ⊤ := measure_ne_top _ _
  have hsplit_cyl : ∀ (E : Set (ExtSpace I)), MeasurableSet E →
      noodleMeasure ({ω | (fun q : {p : ℤ × Bool // p.1 ∉ I} => ω q.1) ∈ E} ∩ C) =
      μ_ext E * noodleMeasure C := by
    intro E hE
    let Cin : Set ({p : ℤ × Bool // p.1 ∈ I} → Bool) :=
      {f | ∀ q : {p : ℤ × Bool // p.1 ∈ I}, f q = if q.1.2 then patU q.1.1 else patL q.1.1}
    have hCin_eq : Cin = ⋂ q : {p : ℤ × Bool // p.1 ∈ I},
        (fun f : {p : ℤ × Bool // p.1 ∈ I} → Bool => f q) ⁻¹' {if q.1.2 then patU q.1.1 else patL q.1.1} := by
      ext f; simp [Cin]
    have hCin_meas : MeasurableSet Cin := by
      rw [hCin_eq]
      exact MeasurableSet.iInter (fun q => measurable_pi_apply q (MeasurableSet.singleton _))
    have hC_eq : C = {ω : NoodleSpace | (fun q : {p : ℤ × Bool // p.1 ∈ I} => ω q.1) ∈ Cin} := by
      ext ω; simp only [C, mem_cyl_iff, Cin, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_univ, and_true]
      exact ⟨fun h ⟨p, hp⟩ => h p hp, fun h p hp => h ⟨p, hp⟩⟩
    rw [Set.inter_comm, hC_eq, fairProd_inter_indep (fun p : ℤ × Bool => p.1 ∈ I) hCin_meas hE, mul_comm]
    congr 1
    rw [← fairProd_map_comp_inj (Subtype.val_injective : Function.Injective (Subtype.val : {p : ℤ × Bool // p.1 ∈ I} → ℤ × Bool)),
        Measure.map_apply (Measurable.of_eval (fun q : {p : ℤ × Bool // p.1 ∈ I} => measurable_pi_apply q.1)) hCin_meas]
    rfl
  have hμA_le : μ_ext A_ext ≤ ENNReal.ofReal η := by
    have hset_eq : {ω | bInf ε I ω < (m : ℕ∞)} ∩ C =
        {ω | (fun q : {p : ℤ × Bool // p.1 ∉ I} => ω q.1) ∈ A_ext} ∩ C := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, A_ext]
      refine and_congr_left (fun hωC => ?_)
      have hplug_eq : plugI I patL patU (fun q => ω q.1) = ω := by
        funext ⟨z, side⟩; dsimp only [plugI]
        by_cases hz : z ∈ I
        · rw [dite_eq_left hz]; exact (mem_cyl_iff.mp hωC (z, side) (Finset.mem_product.mpr ⟨hz, Finset.mem_univ _⟩)).symm
        · rw [dite_eq_right hz]
      rw [hplug_eq]
    dsimp only at hC_lt
    rw [hset_eq, hsplit_cyl A_ext hA_meas] at hC_lt
    exact (ENNReal.mul_lt_mul_iff_left hC_pos.ne' hC_ne_top).mp hC_lt |>.le
  have hgood_ae : μ_ext {ω_ext | plugI I patL patU ω_ext ∉ goodNoodle} = 0 := by
    have hG_meas : MeasurableSet {ω_ext : ExtSpace I | plugI I patL patU ω_ext ∉ goodNoodle} :=
      (measurable_plugI I patL patU) measurableSet_goodNoodle.compl
    have hset_eq : goodNoodleᶜ ∩ C =
        {ω | (fun q : {p : ℤ × Bool // p.1 ∉ I} => ω q.1) ∈ {ω_ext | plugI I patL patU ω_ext ∉ goodNoodle}} ∩ C := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
      refine and_congr_left (fun hωC => ?_)
      have hplug_eq : plugI I patL patU (fun q => ω q.1) = ω := by
        funext ⟨z, side⟩; dsimp only [plugI]
        by_cases hz : z ∈ I
        · rw [dite_eq_left hz]; exact (mem_cyl_iff.mp hωC (z, side) (Finset.mem_product.mpr ⟨hz, Finset.mem_univ _⟩)).symm
        · rw [dite_eq_right hz]
      rw [hplug_eq]
    have hzero : noodleMeasure (goodNoodleᶜ ∩ C) = 0 := by
      have hcompl : noodleMeasure goodNoodleᶜ = 0 := by
        rw [prob_compl_eq_one_sub measurableSet_goodNoodle, noodleMeasure_goodNoodle, tsub_self]
      exact le_antisymm ((measure_mono Set.inter_subset_left).trans hcompl.le) bot_le
    rw [hset_eq, hsplit_cyl _ hG_meas] at hzero
    exact (mul_eq_zero.mp hzero).resolve_right hC_pos.ne'
  -- Define outward lower walks `sL`, `sR : ExtSpace I → (ℕ → Bool)` and establish independence + `hitAll` a.s.!
  let embL : ℕ → {p : ℤ × Bool // p.1 ∉ I} := fun i => ⟨(a - 1 - (i : ℤ), false), by simp [I, Finset.mem_Icc]; omega⟩
  let embR : ℕ → {p : ℤ × Bool // p.1 ∉ I} := fun i => ⟨(b + 1 + (i : ℤ), false), by simp [I, Finset.mem_Icc]; omega⟩
  let sL : ExtSpace I → (ℕ → Bool) := fun ω_ext i => !(ω_ext (embL i))
  let sR : ExtSpace I → (ℕ → Bool) := fun ω_ext i => ω_ext (embR i)
  have hsL_meas : Measurable sL :=
    Measurable.of_eval (fun i => (measurable_of_countable (fun b : Bool => !b)).comp (measurable_pi_apply (embL i)))
  have hsR_meas : Measurable sR :=
    Measurable.of_eval (fun i => measurable_pi_apply (embR i))
  have hsL_law : μ_ext.map sL = fairProd ℕ := by
    have hinj : Function.Injective embL := by
      intro i j h; have := congrArg (fun q => q.1.1) h; dsimp only [embL] at this; omega
    have hcomp : sL = (fun f : ℕ → Bool => fun i => xor true (f i)) ∘ (fun ω_ext : ExtSpace I => fun i => ω_ext (embL i)) := by
      funext ω_ext i; simp [sL]
    have hmeas_x : Measurable (fun f : ℕ → Bool => fun i => xor true (f i)) :=
      Measurable.of_eval (fun i : ℕ => (measurable_of_countable (xor true)).comp (measurable_pi_apply i))
    have hmeas_s : Measurable (fun ω_ext : ExtSpace I => fun i : ℕ => ω_ext (embL i)) :=
      Measurable.of_eval (fun i : ℕ => measurable_pi_apply (embL i))
    rw [hcomp, ← Measure.map_map hmeas_x hmeas_s, fairProd_map_comp_inj hinj, fairProd_map_xor]
  have hsR_law : μ_ext.map sR = fairProd ℕ :=
    fairProd_map_comp_inj (fun i j h => by have := congrArg (fun q => q.1.1) h; dsimp only [embR] at this; omega)
  have hhit_ae : μ_ext {ω_ext | sL ω_ext ∈ hitAll ∧ sR ω_ext ∈ hitAll}ᶜ = 0 := by
    have h1 : μ_ext (sL ⁻¹' hitAllᶜ) = 0 := by
      rw [← Measure.map_apply hsL_meas measurableSet_hitAll.compl, hsL_law,
          prob_compl_eq_one_sub measurableSet_hitAll, fairProd_hitAll, tsub_self]
    have h2 : μ_ext (sR ⁻¹' hitAllᶜ) = 0 := by
      rw [← Measure.map_apply hsR_meas measurableSet_hitAll.compl, hsR_law,
          prob_compl_eq_one_sub measurableSet_hitAll, fairProd_hitAll, tsub_self]
    have heq : {ω_ext | sL ω_ext ∈ hitAll ∧ sR ω_ext ∈ hitAll}ᶜ = (sL ⁻¹' hitAllᶜ) ∪ (sR ⁻¹' hitAllᶜ) := by
      ext ω_ext; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage]; tauto
    rw [heq]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [h1, h2]; simp)) bot_le
  -- Second moment `∫⁻ (minVisitCount k₁ (sL ω) * minVisitCount k₂ (sR ω))² = 36` by `lintegral_mul_indep`!
  have hsq_36 : ∀ k₁ k₂ : ℕ,
      (∫⁻ ω_ext, (((minVisitCount k₁ (sL ω_ext) : ℝ≥0∞) * (minVisitCount k₂ (sR ω_ext) : ℝ≥0∞)) ^ 2) ∂μ_ext) = 36 := by
    intro k₁ k₂
    let PL : {p : ℤ × Bool // p.1 ∉ I} → Prop := fun q => q.1.1 < a
    let g₁ : ({q : {p : ℤ × Bool // p.1 ∉ I} // PL q} → Bool) → ℝ≥0∞ :=
      fun f => ((minVisitCount k₁ (fun i => !(f ⟨embL i, by dsimp [PL, embL]; omega⟩)) : ℝ≥0∞) ^ 2)
    let g₂ : ({q : {p : ℤ × Bool // p.1 ∉ I} // ¬ PL q} → Bool) → ℝ≥0∞ :=
      fun f => ((minVisitCount k₂ (fun i => f ⟨embR i, by dsimp [PL, embR]; omega⟩) : ℝ≥0∞) ^ 2)
    have hg₁_m : Measurable g₁ :=
      ((measurable_of_countable _).comp ((measurable_minVisitCount k₁).comp
        (Measurable.of_eval (fun i => (measurable_of_countable _).comp (measurable_pi_apply _))))).pow_const 2
    have hg₂_m : Measurable g₂ :=
      ((measurable_of_countable _).comp ((measurable_minVisitCount k₂).comp
        (Measurable.of_eval (fun i => measurable_pi_apply _)))).pow_const 2
    have hpt : ∀ ω_ext : ExtSpace I,
        ((minVisitCount k₁ (sL ω_ext) : ℝ≥0∞) * (minVisitCount k₂ (sR ω_ext) : ℝ≥0∞)) ^ 2 =
        g₁ (fun q => ω_ext q.1) * g₂ (fun q => ω_ext q.1) := by
      intro ω_ext; dsimp only [g₁, g₂, sL, sR]; rw [mul_pow]
    simp_rw [hpt]
    rw [lintegral_mul_indep PL hg₁_m hg₂_m]
    have hI1 : (∫⁻ f, g₁ f ∂fairProd {q : {p : ℤ × Bool // p.1 ∉ I} // PL q}) = 6 := by
      let φ₁ : ({q : {p : ℤ × Bool // p.1 ∉ I} // PL q} → Bool) → (ℕ → Bool) :=
        fun f i => !(f ⟨embL i, by dsimp [PL, embL]; omega⟩)
      have hφ₁_m : Measurable φ₁ :=
        Measurable.of_eval (fun i => (measurable_of_countable _).comp (measurable_pi_apply _))
      have hφ₁_law : (fairProd {q : {p : ℤ × Bool // p.1 ∉ I} // PL q}).map φ₁ = fairProd ℕ := by
        have hinj : Function.Injective (fun i : ℕ => (⟨embL i, by dsimp [PL, embL]; omega⟩ : {q // PL q})) := by
          intro i j h; have := congrArg (fun x => x.1.1.1) h; dsimp only [embL] at this; omega
        have hcomp : φ₁ = (fun s : ℕ → Bool => fun i => xor true (s i)) ∘
            (fun f => fun i => f ⟨embL i, by dsimp [PL, embL]; omega⟩) := by funext f i; simp [φ₁]
        have hmeas_x : Measurable (fun s : ℕ → Bool => fun i => xor true (s i)) :=
          Measurable.of_eval (fun i : ℕ => (measurable_of_countable (xor true)).comp (measurable_pi_apply i))
        have hmeas_s : Measurable (fun f : {q : {p : ℤ × Bool // p.1 ∉ I} // PL q} → Bool =>
            fun i : ℕ => f ⟨embL i, by dsimp [PL, embL]; omega⟩) :=
          Measurable.of_eval (fun i : ℕ => measurable_pi_apply _)
        rw [hcomp, ← Measure.map_map hmeas_x hmeas_s, fairProd_map_comp_inj hinj, fairProd_map_xor]
      change (∫⁻ f, ((minVisitCount k₁ (φ₁ f) : ℝ≥0∞) ^ 2) ∂fairProd {q : {p : ℤ × Bool // p.1 ∉ I} // PL q}) = 6
      rw [← lintegral_minVisitCount_sq k₁, ← hφ₁_law,
          lintegral_map (f := fun s => (minVisitCount k₁ s : ℝ≥0∞) ^ 2)
            (((measurable_of_countable _).comp (measurable_minVisitCount k₁)).pow_const 2) hφ₁_m]
    have hI2 : (∫⁻ f, g₂ f ∂fairProd {q : {p : ℤ × Bool // p.1 ∉ I} // ¬ PL q}) = 6 := by
      let φ₂ : ({q : {p : ℤ × Bool // p.1 ∉ I} // ¬ PL q} → Bool) → (ℕ → Bool) :=
        fun f i => f ⟨embR i, by dsimp [PL, embR]; omega⟩
      have hφ₂_m : Measurable φ₂ := Measurable.of_eval (fun i => measurable_pi_apply _)
      have hφ₂_law : (fairProd {q : {p : ℤ × Bool // p.1 ∉ I} // ¬ PL q}).map φ₂ = fairProd ℕ :=
        fairProd_map_comp_inj (fun i j h => by have := congrArg (fun x => x.1.1.1) h; dsimp only [embR] at this; omega)
      change (∫⁻ f, ((minVisitCount k₂ (φ₂ f) : ℝ≥0∞) ^ 2) ∂fairProd {q : {p : ℤ × Bool // p.1 ∉ I} // ¬ PL q}) = 6
      rw [← lintegral_minVisitCount_sq k₂, ← hφ₂_law,
          lintegral_map (f := fun s => (minVisitCount k₂ s : ℝ≥0∞) ^ 2)
            (((measurable_of_countable _).comp (measurable_minVisitCount k₂)).pow_const 2) hφ₂_m]
    rw [hI1, hI2]; norm_num
  -- Now return `r₀` and prove the uniform bound for all `r ≥ r₀ + 2`, `r % 2 = ε`, `X ≥ 1`!
  refine ⟨r₀, fun r hr_ge hr_par X hX => ?_⟩
  set p : ℕ := (r - r₀) / 2
  have hp1 : 1 ≤ p := by omega
  have hr_eq : r = 2 * p + l + t := by omega
  have hr1 : 1 ≤ r := by omega
  set Q := Nat.floor (K * Real.sqrt (X : ℝ))
  have h54 := annulusNuLt_le_discarded_add_retained (X := X) (r := r) (m := m) (δ := δ) (K := K) hX hr1 hδ0 (by linarith)
  dsimp only at h54
  -- Bound the retained sum `∑_{N=1}^X 4⁻¹^N * #(retainedBad N r m Q δ)` by `(Q + 1) * (6 * √η)`!
  suffices hret_sum :
      (∑ N ∈ Finset.Icc 1 X,
        if hN : N = 0 then (0 : ℝ)
        else
          haveI : NeZero N := ⟨hN⟩
          (4 : ℝ)⁻¹ ^ N * ((retainedBad N r m Q δ).card : ℝ)) ≤
      ((Q + 1 : ℕ) : ℝ) * (6 * Real.sqrt η) by
    have hsqrtX_ge1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg X)]; norm_num; exact Nat.one_le_cast.mpr hX
    have hsqrtX_pos : 0 < Real.sqrt (X : ℝ) := by linarith
    have hQ_le : ((Q + 1 : ℕ) : ℝ) ≤ (K + 1) * Real.sqrt (X : ℝ) := by
      push_cast; have := Nat.floor_le (by positivity : 0 ≤ K * Real.sqrt (X : ℝ)); linarith
    have hret_scaled : (δ ^ 2 * Real.sqrt (X : ℝ))⁻¹ *
        (∑ N ∈ Finset.Icc 1 X,
          if hN : N = 0 then (0 : ℝ) else
            haveI : NeZero N := ⟨hN⟩
            (4 : ℝ)⁻¹ ^ N * ((retainedBad N r m Q δ).card : ℝ)) ≤
        (6 * (K + 1) / δ ^ 2) * Real.sqrt η := by
      calc _ ≤ (δ ^ 2 * Real.sqrt (X : ℝ))⁻¹ * (((Q + 1 : ℕ) : ℝ) * (6 * Real.sqrt η)) :=
            mul_le_mul_of_nonneg_left hret_sum (by positivity)
        _ ≤ (δ ^ 2 * Real.sqrt (X : ℝ))⁻¹ * (((K + 1) * Real.sqrt (X : ℝ)) * (6 * Real.sqrt η)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ_le (by positivity)) (by positivity)
        _ = (6 * (K + 1) / δ ^ 2) * Real.sqrt η := by field_simp
    linarith
  -- Prove `hret_sum` in `ℝ≥0∞` via `Lemma 5.3` + `Lemma 5.5` pointwise counting + `lintegral_indicator_mul_le_six_sqrt`!
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  rw [ENNReal.ofReal_sum_of_nonneg (fun N _ => by
    split_ifs with hN
    · exact le_rfl
    · exact mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))]
  -- Flatten `∑_{N ∈ Icc 1 X} ∑_{ξ ∈ retainedBad N}` into a single `Finset` `Ξ`:
  let Ξ : Finset (Σ N : {N : ℕ // N ∈ Finset.Icc 1 X}, (CircWord N.1 × CircWord N.1) × ℕ) :=
    (Finset.univ : Finset {N : ℕ // N ∈ Finset.Icc 1 X}).sigma (fun N =>
      haveI : NeZero N.1 := ⟨by have := (Finset.mem_Icc.mp N.2).1; omega⟩
      retainedBad N.1 r m Q δ)
  let cylOf : (Σ N : {N : ℕ // N ∈ Finset.Icc 1 X}, (CircWord N.1 × CircWord N.1) × ℕ) → Set (ExtSpace I) := fun ξ =>
    haveI : NeZero ξ.1.1 := ⟨by have := (Finset.mem_Icc.mp ξ.1.2).1; omega⟩
    insertCyl a b r p l ξ.2.1.1 ξ.2.1.2 ξ.2.2
  have hLHS_eq :
      ∑ N ∈ Finset.Icc 1 X,
        ENNReal.ofReal (if hN : N = 0 then (0 : ℝ) else
          haveI : NeZero N := ⟨hN⟩
          (4 : ℝ)⁻¹ ^ N * ((retainedBad N r m Q δ).card : ℝ)) =
      ∑ ξ ∈ Ξ, μ_ext (cylOf ξ) := by
    rw [Finset.sum_sigma, ← Finset.sum_coe_sort (Finset.Icc 1 X)]
    apply Finset.sum_congr rfl
    rintro ⟨N, hNmem⟩ _
    have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hNmem).1
    have hN0 : N ≠ 0 := by omega
    have : NeZero N := ⟨hN0⟩
    simp only [hN0, dite_false]
    have hterm : ∀ ξ ∈ retainedBad N r m Q δ,
        μ_ext (cylOf ⟨⟨N, hNmem⟩, ξ⟩) = ENNReal.ofReal ((4 : ℝ)⁻¹ ^ N) := by
      intro ξ _
      exact (insertCyl_eq_cyl_and_measure hab ξ.1.1 ξ.1.2 ξ.2).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_comm]
  rw [hLHS_eq]
  -- By `Lemma 5.3`, for every `ξ ∈ Ξ`, `μ_ext (cylOf ξ) ≤ ∫⁻ ω_ext, A_ext.indicator 1 ω_ext * (cylOf ξ).indicator 1 ω_ext ∂μ_ext`!
  have hξ_le : ∀ ξ ∈ Ξ,
      μ_ext (cylOf ξ) ≤ ∫⁻ ω_ext, A_ext.indicator 1 ω_ext * (cylOf ξ).indicator 1 ω_ext ∂μ_ext := by
    intro ξ hξ
    rcases ξ with ⟨⟨N, hNmem⟩, ⟨⟨wL, wU⟩, k⟩⟩
    have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hNmem).1
    have : NeZero N := ⟨by omega⟩
    have hξ' := Finset.mem_sigma.mp hξ
    have hrb := hξ'.2
    simp only [retainedBad, Finset.mem_filter, Finset.mem_product, negPairsWithR, Finset.mem_univ, true_and] at hrb
    have hcyl_m := (insertCyl_eq_cyl_and_measure hab (r := r) (p := p) (l := l) wL wU k).1
    have hsub : cylOf ⟨⟨N, hNmem⟩, ((wL, wU), k)⟩ ∩ {ω_ext | plugI I patL patU ω_ext ∈ goodNoodle} ⊆
        A_ext ∩ cylOf ⟨⟨N, hNmem⟩, ((wL, wU), k)⟩ := by
      rintro ω_ext ⟨hB, hG⟩
      refine ⟨?_, hB⟩
      have hle := lemma_5_3 hε ha hb hpatU_dyck hp1 hr_eq hwI_min hwI_sum
        hrb.1.1.1.1 hrb.1.1.1.2 hrb.1.1.2.1 hrb.2 hB hG
      have hlt : (throughPaths wL wU : ℕ∞) < (m : ℕ∞) := Nat.cast_lt.mpr hrb.1.1.2.2.1
      exact lt_of_le_of_lt hle hlt
    have hmeas_eq : μ_ext (cylOf ⟨⟨N, hNmem⟩, ((wL, wU), k)⟩) =
        μ_ext (cylOf ⟨⟨N, hNmem⟩, ((wL, wU), k)⟩ ∩ {ω_ext | plugI I patL patU ω_ext ∈ goodNoodle}) :=
      (measure_inter_eq_of_compl_zero hgood_ae).symm
    rw [hmeas_eq]
    calc μ_ext (cylOf ⟨⟨N, hNmem⟩, ((wL, wU), k)⟩ ∩ {ω_ext | plugI I patL patU ω_ext ∈ goodNoodle})
        ≤ μ_ext (A_ext ∩ cylOf ⟨⟨N, hNmem⟩, ((wL, wU), k)⟩) := measure_mono hsub
      _ = ∫⁻ ω_ext, A_ext.indicator 1 ω_ext * (cylOf ⟨⟨N, hNmem⟩, ((wL, wU), k)⟩).indicator 1 ω_ext ∂μ_ext := by
          have hpt : ∀ ω_ext, A_ext.indicator (1 : ExtSpace I → ℝ≥0∞) ω_ext *
              (cylOf ⟨⟨N, hNmem⟩, ((wL, wU), k)⟩).indicator 1 ω_ext =
              (A_ext ∩ cylOf ⟨⟨N, hNmem⟩, ((wL, wU), k)⟩).indicator 1 ω_ext := by
            intro ω_ext
            by_cases h1 : ω_ext ∈ A_ext <;> by_cases h2 : ω_ext ∈ cylOf ⟨⟨N, hNmem⟩, ((wL, wU), k)⟩ <;>
              simp [h1, h2]
          simp_rw [hpt]
          rw [lintegral_indicator (hA_meas.inter hcyl_m)]
          simp only [Pi.one_apply, lintegral_one, Measure.restrict_apply_univ]
          rfl
  -- Pointwise counting bound (`Lemma 5.5`) on `{sL ∈ hitAll ∧ sR ∈ hitAll}`!
  have hpointwise : ∀ ω_ext : ExtSpace I, sL ω_ext ∈ hitAll ∧ sR ω_ext ∈ hitAll →
      (∑ ξ ∈ Ξ, (cylOf ξ).indicator (1 : ExtSpace I → ℝ≥0∞) ω_ext) ≤
      ∑ q ∈ Finset.range (Q + 1),
        (minVisitCount (l + p + q) (sL ω_ext) : ℝ≥0∞) * (minVisitCount (t + p + q) (sR ω_ext) : ℝ≥0∞) := by
    intro ω_ext ⟨hL_hit, hR_hit⟩
    set Active := Ξ.filter (fun ξ => ω_ext ∈ cylOf ξ)
    have hsum_eq : (∑ ξ ∈ Ξ, (cylOf ξ).indicator (1 : ExtSpace I → ℝ≥0∞) ω_ext) = (Active.card : ℝ≥0∞) := by
      have hpt : ∀ ξ ∈ Ξ, (cylOf ξ).indicator (1 : ExtSpace I → ℝ≥0∞) ω_ext = if ω_ext ∈ cylOf ξ then 1 else 0 := by
        intro ξ _; by_cases h : ω_ext ∈ cylOf ξ <;> simp [h]
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_eq]
    norm_cast
    -- Group `Active` by `q(ξ) = seamCrossCount ξ.2.1.1 ∈ Finset.range (Q + 1)`!
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := fun ξ : (Σ N : {N : ℕ // N ∈ Finset.Icc 1 X}, (CircWord N.1 × CircWord N.1) × ℕ) => seamCrossCount ξ.2.1.1)
      (t := Finset.range (Q + 1))]
    · apply Finset.sum_le_sum
      intro q _
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      let VL : Finset ℕ := (Finset.range (hitTime (l + p + q + 1) (sL ω_ext))).filter
        (fun n => walkNat (sL ω_ext) n = -((l + p + q : ℕ) : ℤ))
      let VR : Finset ℕ := (Finset.range (hitTime (t + p + q + 1) (sR ω_ext))).filter
        (fun n => walkNat (sR ω_ext) n = -((t + p + q : ℕ) : ℤ))
      change (Active.filter (fun ξ => seamCrossCount ξ.2.1.1 = q)).card ≤ VL.card * VR.card
      rw [← Finset.card_product]
      -- Inject `ξ ↦ (lowerSplitLen ξ.2.1.1 p l, ξ.1.1 - lowerSplitLen ξ.2.1.1 p l)` into `VL ×ˢ VR`!
      let splitMap : (Σ N : {N : ℕ // N ∈ Finset.Icc 1 X}, (CircWord N.1 × CircWord N.1) × ℕ) → ℕ × ℕ := fun ξ =>
        haveI : NeZero ξ.1.1 := ⟨by have := (Finset.mem_Icc.mp ξ.1.2).1; omega⟩
        (lowerSplitLen ξ.2.1.1 p l, ξ.1.1 - lowerSplitLen ξ.2.1.1 p l)
      refine Finset.card_le_card_of_injOn splitMap ?_ ?_
      · intro ξ hξ
        rcases ξ with ⟨⟨N, hNmem⟩, ⟨⟨wL, wU⟩, k⟩⟩
        have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hNmem).1
        have : NeZero N := ⟨by omega⟩
        have hξ1 := Finset.mem_filter.mp hξ
        have hξA := Finset.mem_filter.mp hξ1.1
        have hrb := (Finset.mem_sigma.mp hξA.1).2
        simp only [retainedBad, Finset.mem_filter, Finset.mem_product, negPairsWithR, Finset.mem_univ, true_and] at hrb
        have hq_eq : seamCrossCount wL = q := hξ1.2
        have hmemC : ω_ext ∈ insertCyl a b r p l wL wU k := hξA.2
        have hsp := lowerTransform_spec hp1 hr_eq hrb.1.1.1.1
        set nL := lowerSplitLen wL p l
        set nR := N - nL
        have hnL_lt : nL < N := hsp.1.2.1
        dsimp only at hmemC
        -- `prefWord (sL ω_ext) nL = negWord (lowerLeftWord wL r p l).reverse`:
        have hprefL : prefWord (sL ω_ext) nL = negWord (lowerLeftWord wL r p l).reverse := by
          apply List.ext_getElem
          · simp [prefWord, negWord_length, hsp.1.2.2.1]
          · intro i hi1 hi2
            rw [prefWord_length] at hi1
            simp only [prefWord, List.getElem_ofFn, negWord, List.getElem_map, List.getElem_reverse,
              lowerLeftWord, List.getElem_take, circToList, List.length_take, List.length_ofFn]
            have hnotI : posExt a b nL (N := N) ⟨nL - 1 - i, by omega⟩ ∉ I :=
              (Finset.mem_sdiff.mp (posExt_mem_sdiff hab hnL_lt.le _)).2
            have hpos_eq : posExt a b nL (N := N) ⟨nL - 1 - i, by omega⟩ = a - 1 - (i : ℤ) := by
              unfold posExt; simp only [show nL - 1 - i < nL by omega, ite_true]; omega
            have hc := (hmemC ⟨nL - 1 - i, by omega⟩ hnotI).1
            dsimp only [sL, embL]; congr 1
            convert hc using 2
            · exact Subtype.ext (Prod.ext hpos_eq.symm rfl)
            · ext; simp [Nat.min_eq_left hnL_lt.le, nL]
        -- `prefWord (sR ω_ext) nR = lowerRightWord wL r p l`:
        have hprefR : prefWord (sR ω_ext) nR = lowerRightWord wL r p l := by
          apply List.ext_getElem
          · simp [prefWord, hsp.1.2.2.2, nR]
          · intro i hi1 hi2
            rw [prefWord_length] at hi1
            simp only [prefWord, List.getElem_ofFn, lowerRightWord, List.getElem_drop, circToList]
            have hnotI : posExt a b nL (N := N) ⟨nL + i, by omega⟩ ∉ I :=
              (Finset.mem_sdiff.mp (posExt_mem_sdiff hab hnL_lt.le _)).2
            have hpos_eq : posExt a b nL (N := N) ⟨nL + i, by omega⟩ = b + 1 + (i : ℤ) := by
              unfold posExt; simp only [show ¬ nL + i < nL by omega, ite_false]; omega
            have hc := (hmemC ⟨nL + i, by omega⟩ hnotI).1
            dsimp only [sR, embR]
            convert hc using 2; exact Subtype.ext (Prod.ext hpos_eq.symm rfl)
        have hL_out := endsAtMin_neg_reverse (K := l + p + q)
          (by rw [← hq_eq]; exact hsp.2.1.1) (by simpa [hsp.1.2.2.1] using hsp.2.1.2)
        have hL_vis : nL < hitTime (l + p + q + 1) (sL ω_ext) ∧ walkNat (sL ω_ext) nL = -((l + p + q : ℕ) : ℤ) := by
          rw [mem_minVisits_iff hL_hit]
          refine ⟨by rw [← wordSum_prefWord, hprefL]; exact hL_out.1, fun u hu => ?_⟩
          rw [← wordSum_prefWord, ← prefWord_take (sL ω_ext) hu, hprefL]
          have h1 := hL_out.2 u (by rw [negWord_length, List.length_reverse, hsp.1.2.2.1]; exact hu)
          rwa [hL_out.1] at h1
        have hR_vis : nR < hitTime (t + p + q + 1) (sR ω_ext) ∧ walkNat (sR ω_ext) nR = -((t + p + q : ℕ) : ℤ) := by
          rw [mem_minVisits_iff hR_hit]
          refine ⟨by rw [← wordSum_prefWord, hprefR, ← hq_eq]; exact hsp.2.2.1.1, fun u hu => ?_⟩
          rw [← wordSum_prefWord, ← prefWord_take (sR ω_ext) hu, hprefR]
          have h1 := hsp.2.2.1.2 u (by rw [hsp.1.2.2.2]; exact hu)
          rwa [hsp.2.2.1.1, hq_eq] at h1
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hL_vis.1, hL_vis.2⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hR_vis.1, hR_vis.2⟩⟩)
      · intro ξ₁ hξ₁ ξ₂ hξ₂ heq
        rcases ξ₁ with ⟨⟨N₁, hN₁⟩, ⟨⟨wL₁, wU₁⟩, k₁⟩⟩
        rcases ξ₂ with ⟨⟨N₂, hN₂⟩, ⟨⟨wL₂, wU₂⟩, k₂⟩⟩
        have h1f := Finset.mem_filter.mp (Finset.mem_coe.mp hξ₁)
        have h2f := Finset.mem_filter.mp (Finset.mem_coe.mp hξ₂)
        have h1A := Finset.mem_filter.mp h1f.1
        have h2A := Finset.mem_filter.mp h2f.1
        have hrb₁ := (Finset.mem_sigma.mp h1A.1).2
        have hrb₂ := (Finset.mem_sigma.mp h2A.1).2
        have hN1_1 : 1 ≤ N₁ := (Finset.mem_Icc.mp hN₁).1
        have hN2_1 : 1 ≤ N₂ := (Finset.mem_Icc.mp hN₂).1
        have : NeZero N₁ := ⟨by omega⟩
        have : NeZero N₂ := ⟨by omega⟩
        simp only [retainedBad, Finset.mem_filter, Finset.mem_product, negPairsWithR, Finset.mem_univ, true_and] at hrb₁ hrb₂
        have hsp₁ := lowerTransform_spec hp1 hr_eq hrb₁.1.1.1.1
        have hsp₂ := lowerTransform_spec hp1 hr_eq hrb₂.1.1.1.1
        have hnL_eq : lowerSplitLen wL₁ p l = lowerSplitLen wL₂ p l := congrArg Prod.fst heq
        have hnR_eq : N₁ - lowerSplitLen wL₁ p l = N₂ - lowerSplitLen wL₂ p l := congrArg Prod.snd heq
        have hN_eq : N₁ = N₂ := by have := hsp₁.1.2.1; have := hsp₂.1.2.1; omega
        subst hN_eq
        -- Now both live in `CircWord N₁`, read off identical `Lw`, `Rw`, and `flipUpper` from `ω_ext`!
        have hmem₁ : ω_ext ∈ insertCyl a b r p l wL₁ wU₁ k₁ := h1A.2
        have hmem₂ : ω_ext ∈ insertCyl a b r p l wL₂ wU₂ k₂ := h2A.2
        have hpos_same : ∀ x : Fin N₁, posExt a b (lowerSplitLen wL₁ p l) x = posExt a b (lowerSplitLen wL₂ p l) x :=
          fun x => by rw [hnL_eq]
        have hLT_eq : lowerTransform wL₁ r p l = lowerTransform wL₂ r p l := by
          funext x
          have hnotI := (Finset.mem_sdiff.mp (posExt_mem_sdiff hab hsp₁.1.2.1.le x)).2
          have e1 := (hmem₁ x hnotI).1
          have e2 := (hmem₂ x (hpos_same x ▸ hnotI)).1
          rw [← e1, ← e2]; congr 1; exact Subtype.ext (Prod.ext (hpos_same x) rfl)
        have hFU_eq : flipUpper wU₁ k₁ = flipUpper wU₂ k₂ := by
          funext x
          have hnotI := (Finset.mem_sdiff.mp (posExt_mem_sdiff hab hsp₁.1.2.1.le x)).2
          have e1 := (hmem₁ x hnotI).2
          have e2 := (hmem₂ x (hpos_same x ▸ hnotI)).2
          rw [← e1, ← e2]; congr 1; exact Subtype.ext (Prod.ext (hpos_same x) rfl)
        have hwL_eq : wL₁ = wL₂ := lowerTransform_injective hp1 hr_eq hrb₁.1.1.1.1 hrb₂.1.1.1.1
          (h1f.2.trans h2f.2.symm)
          (by unfold lowerLeftWord; rw [hLT_eq, hnL_eq])
          (by unfold lowerRightWord; rw [hLT_eq, hnL_eq])
        have hwUk_eq := flipUpper_injective hrb₁.1.1.1.2 hrb₁.1.1.2.1 hrb₁.2
          hrb₂.1.1.1.2 hrb₂.1.1.2.1 hrb₂.2 hFU_eq
        rcases hwUk_eq with ⟨rfl, rfl⟩; subst hwL_eq; rfl
    · intro ξ hξ
      have hξA := Finset.mem_filter.mp hξ
      have hrb := (Finset.mem_sigma.mp hξA.1).2
      have : NeZero ξ.1.1 := ⟨by have := (Finset.mem_Icc.mp ξ.1.2).1; omega⟩
      simp only [retainedBad, Finset.mem_filter, Finset.mem_product] at hrb
      exact Finset.mem_range.mpr (by have := hrb.1.1.2.2.2.2; omega)
  -- Elementary finite-sum linearity of `lintegral`:
  have lintegral_sum_eq : ∀ {ι : Type} (s : Finset ι) (F : ι → ExtSpace I → ℝ≥0∞),
      (∀ i ∈ s, Measurable (F i)) →
      (∫⁻ ω_ext, ∑ i ∈ s, F i ω_ext ∂μ_ext) = ∑ i ∈ s, ∫⁻ ω_ext, F i ω_ext ∂μ_ext := by
    intro ι s F hF
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [lintegral_add_left (hF a (Finset.mem_insert_self a s)),
          ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]
  -- Integrate the pointwise bound over `A_ext` and apply `lintegral_indicator_mul_le_six_sqrt` term-by-term!
  calc ∑ ξ ∈ Ξ, μ_ext (cylOf ξ)
      ≤ ∑ ξ ∈ Ξ, ∫⁻ ω_ext, A_ext.indicator 1 ω_ext * (cylOf ξ).indicator 1 ω_ext ∂μ_ext :=
        Finset.sum_le_sum hξ_le
    _ = ∫⁻ ω_ext, A_ext.indicator 1 ω_ext * (∑ ξ ∈ Ξ, (cylOf ξ).indicator 1 ω_ext) ∂μ_ext := by
        have h1 := (lintegral_sum_eq Ξ
          (fun (ξ : Σ N : {N : ℕ // N ∈ Finset.Icc 1 X}, (CircWord N.1 × CircWord N.1) × ℕ) ω_ext =>
            A_ext.indicator (1 : ExtSpace I → ℝ≥0∞) ω_ext * (cylOf ξ).indicator 1 ω_ext)
          (fun ξ _ => by
            have : NeZero ξ.1.1 := ⟨by have := (Finset.mem_Icc.mp ξ.1.2).1; omega⟩
            exact (measurable_const.indicator hA_meas).mul
              (measurable_const.indicator (insertCyl_eq_cyl_and_measure hab (r := r) (p := p) (l := l) ξ.2.1.1 ξ.2.1.2 ξ.2.2).1))).symm
        rw [h1]
        congr 1; funext ω_ext; rw [Finset.mul_sum]
    _ ≤ ∫⁻ ω_ext, A_ext.indicator 1 ω_ext * (∑ q ∈ Finset.range (Q + 1),
          (minVisitCount (l + p + q) (sL ω_ext) : ℝ≥0∞) * (minVisitCount (t + p + q) (sR ω_ext) : ℝ≥0∞)) ∂μ_ext := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_iff.mpr hhit_ae] with ω_ext hhit
        gcongr
        exact hpointwise ω_ext hhit
    _ = ∑ q ∈ Finset.range (Q + 1),
          ∫⁻ ω_ext, A_ext.indicator 1 ω_ext *
            ((minVisitCount (l + p + q) (sL ω_ext) : ℝ≥0∞) * (minVisitCount (t + p + q) (sR ω_ext) : ℝ≥0∞)) ∂μ_ext := by
        have hcongr : ∀ ω_ext, A_ext.indicator (1 : ExtSpace I → ℝ≥0∞) ω_ext *
            (∑ q ∈ Finset.range (Q + 1),
              (minVisitCount (l + p + q) (sL ω_ext) : ℝ≥0∞) * (minVisitCount (t + p + q) (sR ω_ext) : ℝ≥0∞)) =
            ∑ q ∈ Finset.range (Q + 1), A_ext.indicator 1 ω_ext *
              ((minVisitCount (l + p + q) (sL ω_ext) : ℝ≥0∞) * (minVisitCount (t + p + q) (sR ω_ext) : ℝ≥0∞)) :=
          fun ω_ext => Finset.mul_sum _ _ _
        simp_rw [hcongr]
        exact lintegral_sum_eq (Finset.range (Q + 1))
          (fun q ω_ext => A_ext.indicator (1 : ExtSpace I → ℝ≥0∞) ω_ext *
            ((minVisitCount (l + p + q) (sL ω_ext) : ℝ≥0∞) * (minVisitCount (t + p + q) (sR ω_ext) : ℝ≥0∞)))
          (fun q _ => (measurable_const.indicator hA_meas).mul
            (((measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp ((measurable_minVisitCount (l + p + q)).comp hsL_meas)).mul
             ((measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp ((measurable_minVisitCount (t + p + q)).comp hsR_meas))))
    _ ≤ ∑ _q ∈ Finset.range (Q + 1), ENNReal.ofReal (6 * Real.sqrt η) := by
        refine Finset.sum_le_sum (fun q _ => lintegral_indicator_mul_le_six_sqrt hA_meas
          (((measurable_of_countable _).comp ((measurable_minVisitCount _).comp hsL_meas)).mul
           ((measurable_of_countable _).comp ((measurable_minVisitCount _).comp hsR_meas)))
          hη0 hμA_le (hsq_36 (l + p + q) (t + p + q)).le)
    _ = ENNReal.ofReal (((Q + 1 : ℕ) : ℝ) * (6 * Real.sqrt η)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]

end InfiniteNoodle
