import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Section 3.3: Exact Dyck / Minimum-Ending Weights and Monotonicity (`Lemma 3.5`)

This module proves from first principles (with zero `sorry`):
1. The combinatorial word definitions (`wordSum`, `endsAtMin`, `nonnegWalk`) on
   `List Bool` and the exact reversal-negation bijection `endsAtMin ↔ nonnegWalk`.
2. The recursive nonnegative-walk count `nnWalks L h` and its closed-form
   reflection formula `nnWalks L h = bal L h - bal L (h + 2)` via Pascal's identity.
3. The exact combinatorial equivalence between the word-level generating function
   `A_comb L z` and `A L z := 2⁻¹^L * ∑ h ≤ L, nnWalks L h * z^h`.
4. The last-step recurrence `A (2*a+1) z = ½(z + z⁻¹) A (2*a) z - (2z)⁻¹ b a`.
5. `Lemma 3.5(1)`: `A (2*a+1) z ≤ A (2*a) z` for all `a : ℕ` and `z ∈ (0, 1]`.
6. `Lemma 3.5(2)`: `A (2*c) 1 / A (2*c+1) 1 = 1 + 1/(2*c+1)` and
   `b (a - 1) / b a = 1 + 3/(2*a - 1)`.
7. `Lemma 3.5(3)`: `N * W ≤ (N - d) * W'` along any odd root-to-root path of
   length `1 ≤ d ≤ k`.
-/

namespace InfiniteNoodle

-- ============================================================================
-- 1. Combinatorial sign words, minimum-ending words, and nonnegative walks
-- ============================================================================

/-- Step value of a boolean sign (`true = +1`, `false = -1`). -/
def signVal (b : Bool) : ℤ := if b then 1 else -1

/-- Sum of signs of a word. -/
def wordSum (w : List Bool) : ℤ := (w.map signVal).sum

/-- A word ends at its minimum if every prefix sum is `≥` its total sum. -/
def endsAtMin (w : List Bool) : Prop :=
  ∀ k ≤ w.length, wordSum w ≤ wordSum (w.take k)

/-- A word is a nonnegative walk if every prefix sum is `≥ 0`. -/
def nonnegWalk (w : List Bool) : Prop :=
  ∀ k ≤ w.length, 0 ≤ wordSum (w.take k)

instance (w : List Bool) : Decidable (endsAtMin w) := by
  unfold endsAtMin
  exact Nat.decidableBallLE w.length (fun k _ => wordSum w ≤ wordSum (w.take k))

instance (w : List Bool) : Decidable (nonnegWalk w) := by
  unfold nonnegWalk
  exact Nat.decidableBallLE w.length (fun k _ => 0 ≤ wordSum (w.take k))

/-- Reversal and negation of a word (`true ↔ false`, reversed). -/
def revNeg (w : List Bool) : List Bool := (w.map (! ·)).reverse

lemma revNeg_length (w : List Bool) : (revNeg w).length = w.length := by
  simp [revNeg]

lemma revNeg_involutive (w : List Bool) : revNeg (revNeg w) = w := by
  simp only [revNeg, List.map_reverse, List.reverse_reverse, List.map_map]
  induction w with
  | nil => rfl
  | cons b t ih => cases b <;> simp [ih]

lemma wordSum_append (u v : List Bool) : wordSum (u ++ v) = wordSum u + wordSum v := by
  simp [wordSum, List.map_append, List.sum_append]

lemma wordSum_revNeg (w : List Bool) : wordSum (revNeg w) = -wordSum w := by
  induction w with
  | nil => simp [revNeg, wordSum]
  | cons b t ih =>
    simp only [revNeg, List.map_cons, List.reverse_cons, wordSum_append] at ih ⊢
    cases b <;> simp [wordSum, signVal] at ih ⊢ <;> omega

lemma revNeg_take (w : List Bool) (k : ℕ) :
    (revNeg w).take k = revNeg (w.drop (w.length - k)) := by
  simp only [revNeg]
  rw [← List.map_reverse, ← List.map_take, List.take_reverse, List.map_drop]
  simp

lemma endsAtMin_iff_nonnegWalk_revNeg (w : List Bool) :
    endsAtMin w ↔ nonnegWalk (revNeg w) := by
  constructor
  · intro h k hk
    rw [revNeg_length] at hk
    rw [revNeg_take w k, wordSum_revNeg]
    have hsplit : wordSum w = wordSum (w.take (w.length - k)) + wordSum (w.drop (w.length - k)) := by
      conv_lhs => rw [← List.take_append_drop (w.length - k) w]
      exact wordSum_append _ _
    have hmin := h (w.length - k) (Nat.sub_le _ _)
    omega
  · intro h k hk
    have hlen : w.length - k ≤ (revNeg w).length := by rw [revNeg_length]; omega
    have hnn := h (w.length - k) hlen
    rw [revNeg_take w (w.length - k), Nat.sub_sub_self hk, wordSum_revNeg] at hnn
    have hsplit : wordSum w = wordSum (w.take k) + wordSum (w.drop k) := by
      conv_lhs => rw [← List.take_append_drop k w]
      exact wordSum_append _ _
    omega

/-- All boolean words of length `L`, built by appending steps at the right end. -/
def allWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | L + 1 =>
    (allWords L).image (fun w => w ++ [true]) ∪
    (allWords L).image (fun w => w ++ [false])

lemma mem_allWords_length {L : ℕ} {w : List Bool} (hw : w ∈ allWords L) : w.length = L := by
  induction L generalizing w with
  | zero =>
    simp only [allWords, Finset.mem_singleton] at hw
    simp [hw]
  | succ L ih =>
    simp only [allWords, Finset.mem_union, Finset.mem_image] at hw
    rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> simp [ih hu]

lemma mem_allWords_iff {L : ℕ} {w : List Bool} : w ∈ allWords L ↔ w.length = L := by
  refine ⟨mem_allWords_length, ?_⟩
  induction L generalizing w with
  | zero =>
    intro hlen
    have : w = [] := List.eq_nil_of_length_eq_zero hlen
    simp [allWords, this]
  | succ L ih =>
    intro hlen
    have hne : w ≠ [] := by intro h; simp [h] at hlen
    have hdrop : w = w.dropLast ++ [w.getLast hne] := (List.dropLast_append_getLast hne).symm
    have hdlen : w.dropLast.length = L := by simp [hlen]
    have hmem : w.dropLast ∈ allWords L := ih hdlen
    rw [hdrop]
    simp only [allWords, Finset.mem_union, Finset.mem_image]
    cases w.getLast hne
    · exact Or.inr ⟨w.dropLast, hmem, rfl⟩
    · exact Or.inl ⟨w.dropLast, hmem, rfl⟩

lemma nonnegWalk_append_singleton (w : List Bool) (b : Bool) :
    nonnegWalk (w ++ [b]) ↔ nonnegWalk w ∧ 0 ≤ wordSum w + signVal b := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have hk' : k ≤ (w ++ [b]).length := by simp; omega
      have h1 := h k hk'
      rwa [List.take_append_of_le_length hk] at h1
    · have h1 := h (w ++ [b]).length le_rfl
      rw [List.take_length, wordSum_append] at h1
      simpa [wordSum] using h1
  · rintro ⟨hw, hlast⟩ k hk
    rw [List.length_append, List.length_singleton] at hk
    by_cases hkw : k ≤ w.length
    · rw [List.take_append_of_le_length hkw]
      exact hw k hkw
    · have hk_eq : k = w.length + 1 := by omega
      rw [hk_eq, ← List.length_singleton (a := b), ← List.length_append, List.take_length, wordSum_append]
      simpa [wordSum] using hlast

-- ============================================================================
-- 2. Recursive nonnegative-walk counts & closed-form reflection identity
-- ============================================================================

/-- Number of nonnegative `±1` walks of length `L` ending at height `h`. -/
def nnWalks : ℕ → ℕ → ℕ
  | 0, h => if h = 0 then 1 else 0
  | L + 1, h => (if h = 0 then 0 else nnWalks L (h - 1)) + nnWalks L (h + 1)

lemma nnWalks_eq_zero_of_gt {L h : ℕ} (hlt : L < h) : nnWalks L h = 0 := by
  induction L generalizing h with
  | zero =>
    have hne : h ≠ 0 := by omega
    simp [nnWalks, hne]
  | succ L ih =>
    simp only [nnWalks]
    have h1 : (if h = 0 then 0 else nnWalks L (h - 1)) = 0 := by
      by_cases hz : h = 0
      · simp [hz]
      · simp only [hz, ite_false]
        exact ih (by omega)
    have h2 : nnWalks L (h + 1) = 0 := ih (by omega)
    omega

/-- Exact combinatorial cardinality of nonnegative walks of length `L` ending at height `h`. -/
theorem card_nonnegWalk_eq_nnWalks (L h : ℕ) :
    ((allWords L).filter (fun w => nonnegWalk w ∧ wordSum w = (h : ℤ))).card = nnWalks L h := by
  induction L generalizing h with
  | zero =>
    by_cases hz : h = 0
    · subst hz
      have hset : ((allWords 0).filter (fun w => nonnegWalk w ∧ wordSum w = ((0 : ℕ) : ℤ))) = {[]} := by
        ext w
        simp only [allWords, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, _⟩; rfl
        · rintro rfl
          refine ⟨rfl, fun k hk => ?_, by simp [wordSum]⟩
          simp only [List.length_nil, Nat.le_zero] at hk
          simp [hk, wordSum]
      rw [hset]; simp [nnWalks]
    · have hset : ((allWords 0).filter (fun w => nonnegWalk w ∧ wordSum w = (h : ℤ))) = ∅ := by
        ext w
        simp only [allWords, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, _, hsum⟩
        simp [wordSum] at hsum
        exact hz (by omega)
      rw [hset]; simp [nnWalks, hz]
  | succ L ih =>
    let S_true := ((allWords L).filter (fun w => nonnegWalk w ∧ wordSum w = (h : ℤ) - 1)).image (· ++ [true])
    let S_false := ((allWords L).filter (fun w => nonnegWalk w ∧ wordSum w = (h : ℤ) + 1)).image (· ++ [false])
    have hdisj : Disjoint S_true S_false := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      rcases Finset.mem_image.mp h1 with ⟨u1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨u2, _, heq⟩
      have hlast := congrArg List.getLast? heq
      simp at hlast
    have hunion :
        (allWords (L + 1)).filter (fun w => nonnegWalk w ∧ wordSum w = (h : ℤ)) =
        S_true ∪ S_false := by
      ext w
      simp only [Finset.mem_filter, mem_allWords_iff, Finset.mem_union, S_true, S_false, Finset.mem_image]
      constructor
      · rintro ⟨hlen, hnn, hsum⟩
        have hne : w ≠ [] := by intro he; simp [he] at hlen
        have hdecomp : w = w.dropLast ++ [w.getLast hne] := (List.dropLast_append_getLast hne).symm
        have hdlen : w.dropLast.length = L := by simp [hlen]
        rw [hdecomp] at hnn hsum
        have hnn' := (nonnegWalk_append_singleton w.dropLast (w.getLast hne)).mp hnn
        rw [wordSum_append] at hsum
        cases hlast : w.getLast hne
        · right
          refine ⟨w.dropLast, ⟨hdlen, hnn'.1, ?_⟩, by rw [← hlast, ← hdecomp]⟩
          rw [hlast] at hsum
          have hs : wordSum [false] = -1 := by decide
          rw [hs] at hsum
          omega
        · left
          refine ⟨w.dropLast, ⟨hdlen, hnn'.1, ?_⟩, by rw [← hlast, ← hdecomp]⟩
          rw [hlast] at hsum
          have hs : wordSum [true] = 1 := by decide
          rw [hs] at hsum
          omega
      · rintro (⟨u, ⟨hu_len, hu_nn, hu_sum⟩, rfl⟩ | ⟨u, ⟨hu_len, hu_nn, hu_sum⟩, rfl⟩)
        · refine ⟨?_, (nonnegWalk_append_singleton u true).mpr ⟨hu_nn, ?_⟩, ?_⟩
          · simp [hu_len]
          · change 0 ≤ wordSum u + 1; omega
          · rw [wordSum_append]
            have hs : wordSum [true] = 1 := by decide
            omega
        · refine ⟨?_, (nonnegWalk_append_singleton u false).mpr ⟨hu_nn, ?_⟩, ?_⟩
          · simp [hu_len]
          · change 0 ≤ wordSum u + (-1); omega
          · rw [wordSum_append]
            have hs : wordSum [false] = -1 := by decide
            omega
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hinj_t : Function.Injective (fun u : List Bool => u ++ [true]) :=
      fun _ _ h => List.append_inj_left' h rfl
    have hinj_f : Function.Injective (fun u : List Bool => u ++ [false]) :=
      fun _ _ h => List.append_inj_left' h rfl
    have hc_f : S_false.card = nnWalks L (h + 1) := by
      dsimp [S_false]
      rw [Finset.card_image_of_injective _ hinj_f]
      simpa [Nat.cast_add] using ih (h + 1)
    have hc_t : S_true.card = if h = 0 then 0 else nnWalks L (h - 1) := by
      dsimp [S_true]
      rw [Finset.card_image_of_injective _ hinj_t]
      by_cases hz : h = 0
      · subst hz
        simp only [ite_true]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _ ⟨hnn, hsum⟩
        have h0 := hnn w.length le_rfl
        rw [List.take_length] at h0
        omega
      · simp only [hz, ite_false]
        have hcast : ((h - 1 : ℕ) : ℤ) = (h : ℤ) - 1 := by omega
        rw [← hcast]
        exact ih (h - 1)
    rw [hc_t, hc_f, nnWalks]

/-- Unconstrained balanced binomial count `bal L h = choose L ((L + h) / 2)` when `L + h` is even. -/
def bal (L h : ℕ) : ℕ :=
  if (L + h) % 2 = 0 then Nat.choose L ((L + h) / 2) else 0

lemma choose_succ_le_of_two_mul_ge {L m : ℕ} (hm : L ≤ 2 * m) :
    Nat.choose L (m + 1) ≤ Nat.choose L m := by
  have h := Nat.choose_succ_right_eq L m
  have hle : (m + 1) * Nat.choose L (m + 1) ≤ (m + 1) * Nat.choose L m := by
    calc (m + 1) * Nat.choose L (m + 1)
        = Nat.choose L m * (L - m) := by linarith
      _ ≤ Nat.choose L m * (m + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (m + 1) * Nat.choose L m := mul_comm _ _
  exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos m)

lemma bal_add_two_le (L h : ℕ) : bal L (h + 2) ≤ bal L h := by
  unfold bal
  have hmod : (L + (h + 2)) % 2 = (L + h) % 2 := by omega
  rw [hmod]
  split_ifs with hp
  · have hdiv : (L + (h + 2)) / 2 = (L + h) / 2 + 1 := by omega
    rw [hdiv]
    exact choose_succ_le_of_two_mul_ge (by omega)
  · exact le_rfl

lemma bal_succ_pos {L h : ℕ} (hh : 1 ≤ h) :
    bal (L + 1) h = bal L (h - 1) + bal L (h + 1) := by
  unfold bal
  have hm1 : (L + (h - 1)) % 2 = (L + 1 + h) % 2 := by omega
  have hm2 : (L + (h + 1)) % 2 = (L + 1 + h) % 2 := by omega
  rw [hm1, hm2]
  split_ifs with hp
  · have hd1 : (L + 1 + h) / 2 = (L + (h - 1)) / 2 + 1 := by omega
    have hd2 : (L + (h + 1)) / 2 = (L + (h - 1)) / 2 + 1 := by omega
    rw [hd1, hd2, Nat.choose_succ_succ]
  · simp

lemma bal_succ_zero (L : ℕ) : bal (L + 1) 0 = 2 * bal L 1 := by
  unfold bal
  have hm : (L + 1 + 0) % 2 = (L + 1) % 2 := by omega
  rw [hm]
  split_ifs with hp
  · have hd : (L + 1 + 0) / 2 = (L + 1) / 2 := by omega
    rw [hd]
    set m := (L + 1) / 2
    have hm1 : 1 ≤ m := by omega
    have hsucc : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hsucc]
    rw [Nat.choose_succ_succ]
    have hsym : Nat.choose L (m - 1) = Nat.choose L m := by
      rw [← Nat.choose_symm (by omega : m - 1 ≤ L)]
      congr 1; omega
    have hsucc' : (m - 1).succ = m := by omega
    rw [hsucc', hsym]
    omega
  · simp

/-- **Closed-form reflection principle:** for all `L, h : ℕ`,
`nnWalks L h = bal L h - bal L (h + 2)`. -/
theorem nnWalks_eq_bal_sub (L h : ℕ) : nnWalks L h = bal L h - bal L (h + 2) := by
  induction L generalizing h with
  | zero =>
    by_cases hz : h = 0
    · subst hz; simp [nnWalks, bal]
    · simp only [nnWalks, hz, ite_false]
      have hb0 : bal 0 h = 0 := by
        unfold bal; split_ifs with hp
        · exact Nat.choose_eq_zero_of_lt (by omega)
        · rfl
      rw [hb0]; simp
  | succ L ih =>
    by_cases hz : h = 0
    · subst hz
      simp only [nnWalks, ite_true, zero_add]
      rw [ih 1, bal_succ_zero L, bal_succ_pos (L := L) (h := 2) (by omega)]
      have hsub1 : (2 : ℕ) - 1 = 1 := rfl
      have hadd1 : (2 : ℕ) + 1 = 3 := rfl
      rw [hsub1, hadd1]
      have hle : bal L 3 ≤ bal L 1 := bal_add_two_le L 1
      omega
    · simp only [nnWalks, hz, ite_false]
      rw [ih (h - 1), ih (h + 1), bal_succ_pos (L := L) (h := h) (by omega),
          bal_succ_pos (L := L) (h := h + 2) (by omega)]
      have h1 : h - 1 + 2 = h + 1 := by omega
      have h2 : h + 1 + 2 = h + 3 := by omega
      have h3 : h + 2 - 1 = h + 1 := by omega
      have h4 : h + 2 + 1 = h + 3 := by omega
      rw [h1, h2, h3, h4]
      have hle1 : bal L (h + 1) ≤ bal L (h - 1) := by
        simpa [h1] using bal_add_two_le L (h - 1)
      have hle2 : bal L (h + 3) ≤ bal L (h + 1) := bal_add_two_le L (h + 1)
      omega

-- ============================================================================
-- 3. Dyck probability b_a, generating function A_L(z), and Lemma 3.5
-- ============================================================================

/-- Dyck probability `b_a = 4^{-a} * C(2a, a) / (a + 1)`. -/
noncomputable def bWeight (a : ℕ) : ℝ :=
  (4 : ℝ)⁻¹ ^ a * (Nat.choose (2 * a) a : ℝ) / ((a : ℝ) + 1)

/-- Combinatorial minimum-ending generating function `A_comb L z` on `allWords L`. -/
noncomputable def AComb (L : ℕ) (z : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ L * ∑ w ∈ (allWords L).filter endsAtMin, z ^ ((-wordSum w).toNat)

/-- Walk-height representation `A L z = 2^{-L} * ∑_{h ≤ L} nnWalks L h * z^h`. -/
noncomputable def AWeight (L : ℕ) (z : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ L * ∑ h ∈ Finset.range (L + 1), (nnWalks L h : ℝ) * z ^ h

/-- Exact equality between the word-level sum `AComb L z` and `AWeight L z`. -/
theorem AComb_eq_AWeight (L : ℕ) (z : ℝ) : AComb L z = AWeight L z := by
  unfold AComb AWeight
  congr 1
  -- Biject `endsAtMin` words with `nonnegWalk` words via `revNeg`
  have hbij :
      (∑ w ∈ (allWords L).filter endsAtMin, z ^ ((-wordSum w).toNat)) =
      (∑ w ∈ (allWords L).filter nonnegWalk, z ^ ((wordSum w).toNat)) := by
    refine Finset.sum_nbij revNeg ?_ ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, mem_allWords_iff] at hw ⊢
      exact ⟨by rw [revNeg_length, hw.1], (endsAtMin_iff_nonnegWalk_revNeg w).mp hw.2⟩
    · intro u _ v _ h
      have := congrArg revNeg h
      rwa [revNeg_involutive, revNeg_involutive] at this
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter, mem_allWords_iff] at hw
      refine ⟨revNeg w, ?_, revNeg_involutive w⟩
      simp only [Finset.mem_coe, Finset.mem_filter, mem_allWords_iff]
      exact ⟨by rw [revNeg_length, hw.1],
        (endsAtMin_iff_nonnegWalk_revNeg (revNeg w)).mpr (by rw [revNeg_involutive]; exact hw.2)⟩
    · intro w _
      rw [wordSum_revNeg]
  rw [hbij]
  -- Group `nonnegWalk` words by their final height `h = (wordSum w).toNat ∈ range (L + 1)`
  have hmaps : ∀ w ∈ (allWords L).filter nonnegWalk, (wordSum w).toNat ∈ Finset.range (L + 1) := by
    intro w hw
    simp only [Finset.mem_filter, mem_allWords_iff] at hw
    rw [Finset.mem_range]
    have hle : wordSum w ≤ (w.length : ℤ) := by
      clear hw
      induction w with
      | nil => simp [wordSum]
      | cons b t ih =>
        cases b <;> simp [wordSum, signVal] at ih ⊢ <;> omega
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro h _
  have hfilt :
      ((allWords L).filter nonnegWalk).filter (fun w => (wordSum w).toNat = h) =
      (allWords L).filter (fun w => nonnegWalk w ∧ wordSum w = (h : ℤ)) := by
    ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hw, hnn⟩, hto⟩
      have h0 := hnn w.length le_rfl
      rw [List.take_length] at h0
      exact ⟨hw, hnn, by omega⟩
    · rintro ⟨hw, hnn, hsum⟩
      exact ⟨⟨hw, hnn⟩, by omega⟩
  rw [Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.mp hw).2]),
      Finset.sum_const, nsmul_eq_mul, hfilt, card_nonnegWalk_eq_nnWalks]

lemma nnWalks_even_zero (a : ℕ) :
    ((a : ℝ) + 1) * (nnWalks (2 * a) 0 : ℝ) = (Nat.choose (2 * a) a : ℝ) := by
  have h1 : nnWalks (2 * a) 0 = Nat.choose (2 * a) a - Nat.choose (2 * a) (a + 1) := by
    rw [nnWalks_eq_bal_sub]
    unfold bal
    have hm2 : (2 * a + 2) % 2 = 0 := by omega
    have hd2 : (2 * a + 2) / 2 = a + 1 := by omega
    simp [hm2, hd2]
  have hle : Nat.choose (2 * a) (a + 1) ≤ Nat.choose (2 * a) a :=
    choose_succ_le_of_two_mul_ge (by omega)
  have hrel : (a + 1) * Nat.choose (2 * a) (a + 1) = a * Nat.choose (2 * a) a := by
    have := Nat.choose_succ_right_eq (2 * a) a
    have hsub : 2 * a - a = a := by omega
    rw [hsub] at this
    linarith
  have hnat : (a + 1) * nnWalks (2 * a) 0 = Nat.choose (2 * a) a := by
    rw [h1, Nat.mul_sub_left_distrib, hrel, ← Nat.sub_mul]
    simp
  exact_mod_cast hnat

lemma bWeight_eq_nnWalks (a : ℕ) :
    bWeight a = (4 : ℝ)⁻¹ ^ a * (nnWalks (2 * a) 0 : ℝ) := by
  unfold bWeight
  have hpos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  rw [eq_comm, eq_div_iff (ne_of_gt hpos)]
  calc (4 : ℝ)⁻¹ ^ a * (nnWalks (2 * a) 0 : ℝ) * ((a : ℝ) + 1)
      = (4 : ℝ)⁻¹ ^ a * (((a : ℝ) + 1) * (nnWalks (2 * a) 0 : ℝ)) := by ring
    _ = (4 : ℝ)⁻¹ ^ a * (Nat.choose (2 * a) a : ℝ) := by rw [nnWalks_even_zero a]

lemma bWeight_pos (a : ℕ) : 0 < bWeight a := by
  unfold bWeight
  have hc : 0 < Nat.choose (2 * a) a := Nat.choose_pos (by omega)
  positivity

/-- Last-step recurrence (`(3.7)`): for all `a : ℕ` and `z ≠ 0`,
`A (2*a + 1) z = ½(z + z⁻¹) * A (2*a) z - (1 / (2*z)) * b_a`. -/
theorem AWeight_odd_recurrence (a : ℕ) {z : ℝ} (hz : z ≠ 0) :
    AWeight (2 * a + 1) z = (1 / 2) * (z + z⁻¹) * AWeight (2 * a) z - (1 / (2 * z)) * bWeight a := by
  unfold AWeight
  have hpow2 : (2 : ℝ)⁻¹ ^ (2 * a + 1) = (1 / 2) * (2 : ℝ)⁻¹ ^ (2 * a) := by
    rw [pow_succ]; ring
  have hpow4 : (2 : ℝ)⁻¹ ^ (2 * a) = (4 : ℝ)⁻¹ ^ a := by
    rw [pow_mul]; norm_num
  rw [hpow2, bWeight_eq_nnWalks, ← hpow4]
  -- Split the sum over h ∈ range (2a + 2) using nnWalks (2a + 1) h
  have hsum :
      (∑ h ∈ Finset.range (2 * a + 2), (nnWalks (2 * a + 1) h : ℝ) * z ^ h) =
      (z + z⁻¹) * (∑ h ∈ Finset.range (2 * a + 1), (nnWalks (2 * a) h : ℝ) * z ^ h) -
      z⁻¹ * (nnWalks (2 * a) 0 : ℝ) := by
    have hdecomp :
        (∑ h ∈ Finset.range (2 * a + 2), (nnWalks (2 * a + 1) h : ℝ) * z ^ h) =
        (∑ h ∈ Finset.range (2 * a + 2), (if h = 0 then (0 : ℝ) else (nnWalks (2 * a) (h - 1) : ℝ)) * z ^ h) +
        (∑ h ∈ Finset.range (2 * a + 2), (nnWalks (2 * a) (h + 1) : ℝ) * z ^ h) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro h _
      simp only [nnWalks, Nat.cast_add, add_mul]
      by_cases h0 : h = 0 <;> simp [h0]
    -- First sum: shift h = k + 1
    have hsum1 :
        (∑ h ∈ Finset.range (2 * a + 2), (if h = 0 then (0 : ℝ) else (nnWalks (2 * a) (h - 1) : ℝ)) * z ^ h) =
        z * (∑ k ∈ Finset.range (2 * a + 1), (nnWalks (2 * a) k : ℝ) * z ^ k) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [ite_true, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel]
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_succ]; ring
    -- Second sum: shift k = h + 1 (last term h = 2a + 1 has nnWalks (2a) (2a + 2) = 0)
    have hsum2 :
        (∑ h ∈ Finset.range (2 * a + 2), (nnWalks (2 * a) (h + 1) : ℝ) * z ^ h) =
        z⁻¹ * (∑ k ∈ Finset.range (2 * a + 1), (nnWalks (2 * a) k : ℝ) * z ^ k) -
        z⁻¹ * (nnWalks (2 * a) 0 : ℝ) := by
      have htop : nnWalks (2 * a) (2 * a + 2) = 0 := nnWalks_eq_zero_of_gt (by omega)
      have htop2 : nnWalks (2 * a) (2 * a + 1) = 0 := nnWalks_eq_zero_of_gt (by omega)
      rw [Finset.sum_range_succ, htop, Nat.cast_zero, zero_mul, add_zero]
      rw [Finset.sum_range_succ, htop2, Nat.cast_zero, zero_mul, add_zero]
      rw [Finset.sum_range_succ' (fun k => (nnWalks (2 * a) k : ℝ) * z ^ k) (2 * a)]
      simp only [pow_zero, mul_one, mul_add, add_sub_cancel_right, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      rw [pow_succ]
      field_simp
    rw [hdecomp, hsum1, hsum2]
    ring
  rw [hsum]
  field_simp

/-- Finite closed-form identity for `(1 - x)^2 * ∑_{i < n} (2i + 1) x^i`. -/
lemma one_sub_sq_mul_sum_odd (n : ℕ) (x : ℝ) :
    (1 - x) ^ 2 * (∑ i ∈ Finset.range n, (2 * (i : ℝ) + 1) * x ^ i) =
      1 + x - (2 * (n : ℝ) + 1) * x ^ n + (2 * (n : ℝ) - 1) * x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    rw [pow_succ x (n + 1), pow_succ x n]
    ring

lemma choose_central_ge (a i : ℕ) : Nat.choose (2 * a) (a + i) ≤ Nat.choose (2 * a) a := by
  induction i with
  | zero => simp
  | succ k ihk =>
    exact le_trans (choose_succ_le_of_two_mul_ge (L := 2 * a) (m := a + k) (by omega)) ihk

lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hf_a : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfg_a : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hprod_f : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hprod_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfg_a hprod_le hprod_f (le_trans hf_a hfg_a)

/-- **Lemma 3.5(1) (`(3.4)`):** For all `a : ℕ` and `z ∈ (0, 1]`, `A (2*a + 1) z ≤ A (2*a) z`. -/
theorem AWeight_odd_le_even (a : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    AWeight (2 * a + 1) z ≤ AWeight (2 * a) z := by
  rw [AWeight_odd_recurrence a (ne_of_gt hz0)]
  -- Equivalent to (1 - z)^2 * AWeight (2a) z ≤ bWeight a
  suffices hkey : (1 - z) ^ 2 * AWeight (2 * a) z ≤ bWeight a by
    have h2z : 0 < 2 * z := by positivity
    have hdiff : AWeight (2 * a) z - ((1 / 2) * (z + z⁻¹) * AWeight (2 * a) z - (1 / (2 * z)) * bWeight a) =
        (bWeight a - (1 - z) ^ 2 * AWeight (2 * a) z) / (2 * z) := by
      field_simp; ring
    have hnonneg : 0 ≤ (bWeight a - (1 - z) ^ 2 * AWeight (2 * a) z) / (2 * z) :=
      div_nonneg (by linarith) h2z.le
    linarith
  -- Step 1: bound AWeight (2*a) z by bWeight a * ∑_{i ≤ a} (2i + 1) z^(2i)
  have hA_le : AWeight (2 * a) z ≤ bWeight a * ∑ i ∈ Finset.range (a + 1), (2 * (i : ℝ) + 1) * (z ^ 2) ^ i := by
    unfold AWeight
    have hpow4 : (2 : ℝ)⁻¹ ^ (2 * a) = (4 : ℝ)⁻¹ ^ a := by rw [pow_mul]; norm_num
    rw [hpow4]
    -- Keep only even heights h = 2i (since nnWalks (2a) (2i + 1) = 0)
    have hodd_zero : ∀ i, nnWalks (2 * a) (2 * i + 1) = 0 := by
      intro i
      rw [nnWalks_eq_bal_sub]
      unfold bal
      simp
    have hsum_even :
        (∑ h ∈ Finset.range (2 * a + 1), (nnWalks (2 * a) h : ℝ) * z ^ h) =
        ∑ i ∈ Finset.range (a + 1), (nnWalks (2 * a) (2 * i) : ℝ) * (z ^ 2) ^ i := by
      -- Induct on m to collapse range (2m + 1) when odd terms vanish
      have hcoll : ∀ m : ℕ,
          (∑ h ∈ Finset.range (2 * m + 1), (nnWalks (2 * a) h : ℝ) * z ^ h) =
          ∑ i ∈ Finset.range (m + 1), (nnWalks (2 * a) (2 * i) : ℝ) * (z ^ 2) ^ i := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega]
          rw [Finset.sum_range_succ, Finset.sum_range_succ, ihm]
          conv_rhs => rw [Finset.sum_range_succ]
          have hpow : z ^ (2 * m + 1 + 1) = (z ^ 2) ^ (m + 1) := by
            rw [← pow_mul]
            congr 1
          have heq : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
          rw [hpow, heq, hodd_zero m]
          ring
      exact hcoll a
    rw [hsum_even, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hcoeff : (4 : ℝ)⁻¹ ^ a * (nnWalks (2 * a) (2 * i) : ℝ) ≤ (2 * (i : ℝ) + 1) * bWeight a := by
      -- Reflection coefficient bound: (a + i + 1) * nnWalks (2a) (2i) = (2i + 1) * choose (2a) (a + i)
      have hbal_eq : nnWalks (2 * a) (2 * i) = Nat.choose (2 * a) (a + i) - Nat.choose (2 * a) (a + i + 1) := by
        rw [nnWalks_eq_bal_sub]
        unfold bal
        have hm1 : (2 * a + 2 * i) % 2 = 0 := by omega
        have hm2 : (2 * a + (2 * i + 2)) % 2 = 0 := by omega
        have hd1 : (2 * a + 2 * i) / 2 = a + i := by omega
        have hd2 : (2 * a + (2 * i + 2)) / 2 = a + i + 1 := by omega
        simp [hm1, hm2, hd1, hd2]
      have hrel : (a + i + 1) * Nat.choose (2 * a) (a + i + 1) = (a - i) * Nat.choose (2 * a) (a + i) := by
        have := Nat.choose_succ_right_eq (2 * a) (a + i)
        have hsub : 2 * a - (a + i) = a - i := by omega
        rw [hsub] at this
        linarith
      have hle_choose : Nat.choose (2 * a) (a + i + 1) ≤ Nat.choose (2 * a) (a + i) :=
        choose_succ_le_of_two_mul_ge (by omega)
      have hmid_le : Nat.choose (2 * a) (a + i) ≤ Nat.choose (2 * a) a := choose_central_ge a i
      have hnat_bound : (a + 1) * nnWalks (2 * a) (2 * i) ≤ (2 * i + 1) * Nat.choose (2 * a) a := by
        have h1 : (a + 1) * nnWalks (2 * a) (2 * i) ≤ (a + i + 1) * nnWalks (2 * a) (2 * i) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (a + i + 1) * nnWalks (2 * a) (2 * i) ≤ (2 * i + 1) * Nat.choose (2 * a) (a + i) := by
          rw [hbal_eq, Nat.mul_sub_left_distrib, hrel]
          by_cases hia : i ≤ a
          · have : (a + i + 1) - (a - i) = 2 * i + 1 := by omega
            rw [← Nat.sub_mul, this]
          · have hzero : Nat.choose (2 * a) (a + i) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            simp [hzero]
        exact le_trans h1 (le_trans h2 (Nat.mul_le_mul_left _ hmid_le))
      have hreal_bound : ((a : ℝ) + 1) * (nnWalks (2 * a) (2 * i) : ℝ) ≤
          (2 * (i : ℝ) + 1) * (Nat.choose (2 * a) a : ℝ) := by
        exact_mod_cast hnat_bound
      unfold bWeight
      have hpos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
      rw [mul_div_assoc', le_div_iff₀ hpos]
      have h4pos : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ a := by positivity
      calc (4 : ℝ)⁻¹ ^ a * (nnWalks (2 * a) (2 * i) : ℝ) * ((a : ℝ) + 1)
          = (4 : ℝ)⁻¹ ^ a * (((a : ℝ) + 1) * (nnWalks (2 * a) (2 * i) : ℝ)) := by ring
        _ ≤ (4 : ℝ)⁻¹ ^ a * ((2 * (i : ℝ) + 1) * (Nat.choose (2 * a) a : ℝ)) :=
            mul_le_mul_of_nonneg_left hreal_bound h4pos
        _ = (2 * (i : ℝ) + 1) * ((4 : ℝ)⁻¹ ^ a * (Nat.choose (2 * a) a : ℝ)) := by ring
    calc (4 : ℝ)⁻¹ ^ a * ((nnWalks (2 * a) (2 * i) : ℝ) * (z ^ 2) ^ i)
        = ((4 : ℝ)⁻¹ ^ a * (nnWalks (2 * a) (2 * i) : ℝ)) * (z ^ 2) ^ i := by ring
      _ ≤ ((2 * (i : ℝ) + 1) * bWeight a) * (z ^ 2) ^ i :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = bWeight a * ((2 * (i : ℝ) + 1) * (z ^ 2) ^ i) := by ring
  -- Step 2: apply the closed-form identity for (1 - z^2)^2 * ∑ (2i + 1) z^(2i)
  have hsum_bound :
      (1 - z) ^ 2 * (∑ i ∈ Finset.range (a + 1), (2 * (i : ℝ) + 1) * (z ^ 2) ^ i) ≤ 1 := by
    have hid := one_sub_sq_mul_sum_odd (a + 1) (z ^ 2)
    have hz2_le1 : z ^ 2 ≤ 1 := by nlinarith
    have hz2_nn : 0 ≤ z ^ 2 := sq_nonneg z
    have htail_le : -(2 * ((a + 1 : ℕ) : ℝ) + 1) * (z ^ 2) ^ (a + 1) +
        (2 * ((a + 1 : ℕ) : ℝ) - 1) * (z ^ 2) ^ (a + 1 + 1) ≤ 0 := by
      rw [pow_succ (z ^ 2) (a + 1)]
      have hfactor : (2 * ((a + 1 : ℕ) : ℝ) - 1) * z ^ 2 ≤ 2 * ((a + 1 : ℕ) : ℝ) + 1 := by
        have hpos : (0 : ℝ) ≤ 2 * ((a + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
        nlinarith
      nlinarith [pow_nonneg hz2_nn (a + 1)]
    have h1 : (1 - z ^ 2) ^ 2 * (∑ i ∈ Finset.range (a + 1), (2 * (i : ℝ) + 1) * (z ^ 2) ^ i) ≤ 1 + z ^ 2 := by
      linarith
    have hfact : (1 - z ^ 2) ^ 2 = (1 + z) ^ 2 * (1 - z) ^ 2 := by ring
    rw [hfact, mul_assoc] at h1
    have h1pz_pos : 0 < (1 + z) ^ 2 := by positivity
    have hnum : 1 + z ^ 2 ≤ (1 + z) ^ 2 := by nlinarith
    nlinarith
  calc (1 - z) ^ 2 * AWeight (2 * a) z
      ≤ (1 - z) ^ 2 * (bWeight a * ∑ i ∈ Finset.range (a + 1), (2 * (i : ℝ) + 1) * (z ^ 2) ^ i) :=
        mul_le_mul_of_nonneg_left hA_le (sq_nonneg _)
    _ = bWeight a * ((1 - z) ^ 2 * ∑ i ∈ Finset.range (a + 1), (2 * (i : ℝ) + 1) * (z ^ 2) ^ i) := by ring
    _ ≤ bWeight a * 1 := mul_le_mul_of_nonneg_left hsum_bound (bWeight_pos a).le
    _ = bWeight a := mul_one _

/-- Exact evaluation `A (2*c) 1 = 4^{-c} * C(2c, c) = (c + 1) * b_c`. -/
lemma AWeight_even_one (c : ℕ) :
    AWeight (2 * c) 1 = ((c : ℝ) + 1) * bWeight c := by
  unfold AWeight bWeight
  have hpow4 : (2 : ℝ)⁻¹ ^ (2 * c) = (4 : ℝ)⁻¹ ^ c := by rw [pow_mul]; norm_num
  rw [hpow4]
  have hpos : ((c : ℝ) + 1) ≠ 0 := by positivity
  -- Telescoping sum of nnWalks (2c) (2i) = choose (2c) (c + i) - choose (2c) (c + i + 1)
  have hsum_nat : ∑ h ∈ Finset.range (2 * c + 1), nnWalks (2 * c) h = Nat.choose (2 * c) c := by
    have hodd : ∀ i, nnWalks (2 * c) (2 * i + 1) = 0 := by
      intro i; rw [nnWalks_eq_bal_sub]; unfold bal; simp
    have hcoll : ∀ m : ℕ, ∑ h ∈ Finset.range (2 * m + 1), nnWalks (2 * c) h =
        ∑ i ∈ Finset.range (m + 1), nnWalks (2 * c) (2 * i) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ihm]
        conv_rhs => rw [Finset.sum_range_succ]
        have heq : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        rw [heq, hodd m, add_zero]
    rw [hcoll c]
    have htele : ∀ m : ℕ, m ≤ c + 1 →
        ∑ i ∈ Finset.range m, nnWalks (2 * c) (2 * i) =
          Nat.choose (2 * c) c - Nat.choose (2 * c) (c + m) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm (by omega)]
        have hstep : nnWalks (2 * c) (2 * m) = Nat.choose (2 * c) (c + m) - Nat.choose (2 * c) (c + m + 1) := by
          rw [nnWalks_eq_bal_sub]; unfold bal
          have hm1 : (2 * c + 2 * m) % 2 = 0 := by omega
          have hm2 : (2 * c + (2 * m + 2)) % 2 = 0 := by omega
          have hd1 : (2 * c + 2 * m) / 2 = c + m := by omega
          have hd2 : (2 * c + (2 * m + 2)) / 2 = c + m + 1 := by omega
          simp [hm1, hm2, hd1, hd2]
        rw [hstep]
        have hle1 : Nat.choose (2 * c) (c + m) ≤ Nat.choose (2 * c) c := by
          clear ihm hstep
          induction m with
          | zero => simp
          | succ k ihk =>
            exact le_trans (choose_succ_le_of_two_mul_ge (L := 2 * c) (m := c + k) (by omega)) (ihk (by omega))
        have hle2 : Nat.choose (2 * c) (c + m + 1) ≤ Nat.choose (2 * c) (c + m) :=
          choose_succ_le_of_two_mul_ge (by omega)
        have hle3 : Nat.choose (2 * c) (c + m + 1) ≤ Nat.choose (2 * c) c := le_trans hle2 hle1
        rw [show c + (m + 1) = c + m + 1 by omega]
        omega
    rw [htele (c + 1) le_rfl]
    have hzero : Nat.choose (2 * c) (c + (c + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero, Nat.sub_zero]
  simp only [one_pow, mul_one]
  rw [← Nat.cast_sum, hsum_nat]
  field_simp

lemma AWeight_odd_one (c : ℕ) :
    AWeight (2 * c + 1) 1 = ((2 * (c : ℝ) + 1) / (2 * (c : ℝ) + 2)) * AWeight (2 * c) 1 := by
  rw [AWeight_odd_recurrence c (by norm_num : (1 : ℝ) ≠ 0), AWeight_even_one c]
  have hpos : (0 : ℝ) < (c : ℝ) + 1 := by positivity
  field_simp
  ring

lemma AWeight_even_one_pos (c : ℕ) : 0 < AWeight (2 * c) 1 := by
  rw [AWeight_even_one]
  exact mul_pos (by positivity) (bWeight_pos c)

lemma AWeight_odd_one_pos (c : ℕ) : 0 < AWeight (2 * c + 1) 1 := by
  rw [AWeight_odd_one]
  exact mul_pos (by positivity) (AWeight_even_one_pos c)

/-- **Lemma 3.5(2a) (`(3.5)` left):** `A (2*c) 1 / A (2*c + 1) 1 = 1 + 1 / (2*c + 1)`. -/
theorem AWeight_one_ratio (c : ℕ) :
    AWeight (2 * c) 1 / AWeight (2 * c + 1) 1 = 1 + 1 / (2 * (c : ℝ) + 1) := by
  rw [AWeight_odd_one c]
  have hA : AWeight (2 * c) 1 ≠ 0 := ne_of_gt (AWeight_even_one_pos c)
  have h1 : (2 * (c : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (2 * (c : ℝ) + 2) ≠ 0 := by positivity
  field_simp
  ring

/-- **Lemma 3.5(2b) (`(3.5)` right):** For `a ≥ 1`, `b (a - 1) / b a = 1 + 3 / (2*a - 1)`. -/
theorem bWeight_ratio {a : ℕ} (ha : 1 ≤ a) :
    bWeight (a - 1) / bWeight a = 1 + 3 / (2 * (a : ℝ) - 1) := by
  cases a with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    unfold bWeight
    have hrec : (2 * k + 2) * (2 * k + 1) * Nat.choose (2 * k) k =
        (k + 1) * (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) := by
      have hcb := Nat.succ_mul_centralBinom_succ k
      simp only [Nat.centralBinom] at hcb
      have h1 : 2 * k + 2 = 2 * (k + 1) := by omega
      rw [h1]
      nlinarith
    have hrecR : (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) =
        ((k : ℝ) + 1) * ((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) := by
      exact_mod_cast hrec
    have hc0 : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
    have hpow : (4 : ℝ)⁻¹ ^ (k + 1) = (4 : ℝ)⁻¹ * (4 : ℝ)⁻¹ ^ k := by rw [pow_succ]; ring
    have h4k : (4 : ℝ)⁻¹ ^ k ≠ 0 := by positivity
    rw [hpow]
    push_cast
    have hd1 : (2 * ((k : ℝ) + 1) - 1) ≠ 0 := by linarith
    have hd2 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hd3 : ((k : ℝ) + 1 + 1) ≠ 0 := by positivity
    have h13 : (1 : ℝ) + 3 / (2 * ((k : ℝ) + 1) - 1) = (2 * (k : ℝ) + 4) / (2 * (k : ℝ) + 1) := by
      field_simp; ring
    rw [h13]
    have hd4 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    have hkey : 4 * (Nat.choose (2 * k) k : ℝ) * ((k : ℝ) + 1 + 1) * (2 * (k : ℝ) + 1) * ((k : ℝ) + 1) =
        ((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) * (2 * (k : ℝ) + 4) * ((k : ℝ) + 1) := by
      calc 4 * (Nat.choose (2 * k) k : ℝ) * ((k : ℝ) + 1 + 1) * (2 * (k : ℝ) + 1) * ((k : ℝ) + 1)
          = 2 * ((k : ℝ) + 2) * ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ)) := by ring
        _ = 2 * ((k : ℝ) + 2) * (((k : ℝ) + 1) * ((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ)) := by rw [hrecR]
        _ = ((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) * (2 * (k : ℝ) + 4) * ((k : ℝ) + 1) := by ring
    have hcancel := mul_right_cancel₀ hd2 hkey
    linarith

/-- **Lemma 3.5(3) (`(3.6)`):** Along an odd root-to-root path of length `d` (`1 ≤ d ≤ k < N`),
with lower root odd length `2*a₀ + 1`, upper root odd length `2*c + 1 ≤ N - k`, and
`d - 1` internal ordinary even lengths `2*a_i` (`1 ≤ a_i`, `2*a_i ≤ N - k`),
we have `N * W ≤ (N - d) * W'`. -/
theorem weight_path_shortening_ineq
    {N k d a₀ c : ℕ} {y : ℝ}
    (hd1 : 1 ≤ d) (hdk : d ≤ k) (hkN : k < N)
    (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hc : 2 * c + 1 ≤ N - k)
    (a : Fin (d - 1) → ℕ)
    (ha_pos : ∀ i, 1 ≤ a i)
    (ha_le : ∀ i, 2 * a i ≤ N - k) :
    (N : ℝ) * (AWeight (2 * a₀ + 1) y * AWeight (2 * c + 1) 1 * ∏ i : Fin (d - 1), bWeight (a i)) ≤
    ((N - d : ℕ) : ℝ) * (AWeight (2 * a₀) y * AWeight (2 * c) 1 * ∏ i : Fin (d - 1), bWeight (a i - 1)) := by
  have hS_pos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNd_pos : (0 : ℝ) < ((N - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  set q : ℝ := 1 + 1 / ((N - k : ℕ) : ℝ)
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  -- Lower root factor: A(2a₀ + 1, y) ≤ A(2a₀, y)
  have hlow : AWeight (2 * a₀ + 1) y ≤ AWeight (2 * a₀) y := AWeight_odd_le_even a₀ hy0 hy1
  have hlow_nn : 0 ≤ AWeight (2 * a₀ + 1) y := by
    unfold AWeight
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun h _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy0.le _)))
  -- Upper root factor: q * A(2c + 1, 1) ≤ A(2c, 1)
  have hup : q * AWeight (2 * c + 1) 1 ≤ AWeight (2 * c) 1 := by
    have hrat := AWeight_one_ratio c
    have hpos := AWeight_odd_one_pos c
    have hq_le : q ≤ 1 + 1 / (2 * (c : ℝ) + 1) := by
      dsimp [q]
      have h1 : (2 * (c : ℝ) + 1) ≤ ((N - k : ℕ) : ℝ) := by exact_mod_cast hc
      have h2 : 0 < 2 * (c : ℝ) + 1 := by positivity
      linarith [one_div_le_one_div_of_le h2 h1]
    rw [← hrat, le_div_iff₀ hpos] at hq_le
    exact hq_le
  -- Each of the d - 1 internal vertices: q * b(a_i) ≤ b(a_i - 1)
  have hint : ∀ i : Fin (d - 1), q * bWeight (a i) ≤ bWeight (a i - 1) := by
    intro i
    have hrat := bWeight_ratio (ha_pos i)
    have hpos := bWeight_pos (a i)
    have hq_le : q ≤ 1 + 3 / (2 * (a i : ℝ) - 1) := by
      dsimp [q]
      have h1 : 2 * (a i : ℝ) - 1 ≤ ((N - k : ℕ) : ℝ) := by
        have hle : (2 * a i : ℝ) ≤ ((N - k : ℕ) : ℝ) := by exact_mod_cast ha_le i
        linarith
      have h2 : 0 < 2 * (a i : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast ha_pos i
        linarith
      have hinv : 1 / ((N - k : ℕ) : ℝ) ≤ 1 / (2 * (a i : ℝ) - 1) :=
        one_div_le_one_div_of_le h2 h1
      have h3 : 1 / (2 * (a i : ℝ) - 1) ≤ 3 / (2 * (a i : ℝ) - 1) := by
        rw [div_le_div_iff_of_pos_right h2]; norm_num
      linarith
    rw [← hrat, le_div_iff₀ hpos] at hq_le
    exact hq_le
  -- Product over the d - 1 internal vertices
  have hprod : q ^ (d - 1) * (∏ i : Fin (d - 1), bWeight (a i)) ≤ ∏ i : Fin (d - 1), bWeight (a i - 1) := by
    have h1 : (∏ i ∈ (Finset.univ : Finset (Fin (d - 1))), (q * bWeight (a i))) ≤
        ∏ i ∈ (Finset.univ : Finset (Fin (d - 1))), bWeight (a i - 1) :=
      finset_prod_le_prod Finset.univ _ _
        (fun i _ => mul_nonneg hq_nn (bWeight_pos (a i)).le) (fun i _ => hint i)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  -- Bernoulli + d ≤ k: N ≤ (N - d) * q^d
  have hbern : (N : ℝ) ≤ ((N - d : ℕ) : ℝ) * q ^ d := by
    have hb : 1 + (d : ℝ) * (1 / ((N - k : ℕ) : ℝ)) ≤ q ^ d := by
      dsimp [q]
      have hge : (-2 : ℝ) ≤ 1 / ((N - k : ℕ) : ℝ) := by
        linarith [show (0 : ℝ) ≤ 1 / ((N - k : ℕ) : ℝ) by positivity]
      exact one_add_mul_le_pow hge d
    have hdk_ineq : (d : ℝ) / ((N - d : ℕ) : ℝ) ≤ (d : ℝ) / ((N - k : ℕ) : ℝ) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg d) hS_pos
      exact_mod_cast (by omega : N - k ≤ N - d)
    have hstep : 1 + (d : ℝ) / ((N - d : ℕ) : ℝ) ≤ q ^ d := by
      have : (d : ℝ) * (1 / ((N - k : ℕ) : ℝ)) = (d : ℝ) / ((N - k : ℕ) : ℝ) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hstep hNd_pos.le
    have hcast : ((N - d : ℕ) : ℝ) + (d : ℝ) = (N : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel (by omega : d ≤ N))
    have hsimpl : ((N - d : ℕ) : ℝ) * (1 + (d : ℝ) / ((N - d : ℕ) : ℝ)) = (N : ℝ) := by
      have hne : ((N - d : ℕ) : ℝ) ≠ 0 := ne_of_gt hNd_pos
      field_simp; linarith
    linarith
  -- Combine all factors!
  have hqd : q ^ d = q * q ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  have hprod_nn : 0 ≤ ∏ i : Fin (d - 1), bWeight (a i) :=
    Finset.prod_nonneg (fun i _ => (bWeight_pos (a i)).le)
  have hW_nn : 0 ≤ AWeight (2 * a₀ + 1) y * AWeight (2 * c + 1) 1 * ∏ i : Fin (d - 1), bWeight (a i) :=
    mul_nonneg (mul_nonneg hlow_nn (AWeight_odd_one_pos c).le) hprod_nn
  have hratio :
      q ^ d * (AWeight (2 * a₀ + 1) y * AWeight (2 * c + 1) 1 * ∏ i : Fin (d - 1), bWeight (a i)) ≤
      AWeight (2 * a₀) y * AWeight (2 * c) 1 * ∏ i : Fin (d - 1), bWeight (a i - 1) := by
    rw [hqd]
    calc (q * q ^ (d - 1)) * (AWeight (2 * a₀ + 1) y * AWeight (2 * c + 1) 1 * ∏ i : Fin (d - 1), bWeight (a i))
        = AWeight (2 * a₀ + 1) y * (q * AWeight (2 * c + 1) 1) * (q ^ (d - 1) * ∏ i : Fin (d - 1), bWeight (a i)) := by ring
      _ ≤ AWeight (2 * a₀) y * AWeight (2 * c) 1 * ∏ i : Fin (d - 1), bWeight (a i - 1) := by
          apply mul_le_mul
          · exact mul_le_mul hlow hup (mul_nonneg hq_nn (AWeight_odd_one_pos c).le) (le_trans hlow_nn hlow)
          · exact hprod
          · exact mul_nonneg (pow_nonneg hq_nn _) hprod_nn
          · exact mul_nonneg (le_trans hlow_nn hlow) (AWeight_even_one_pos c).le
  calc (N : ℝ) * (AWeight (2 * a₀ + 1) y * AWeight (2 * c + 1) 1 * ∏ i : Fin (d - 1), bWeight (a i))
      ≤ (((N - d : ℕ) : ℝ) * q ^ d) * (AWeight (2 * a₀ + 1) y * AWeight (2 * c + 1) 1 * ∏ i : Fin (d - 1), bWeight (a i)) :=
        mul_le_mul_of_nonneg_right hbern hW_nn
    _ = ((N - d : ℕ) : ℝ) * (q ^ d * (AWeight (2 * a₀ + 1) y * AWeight (2 * c + 1) 1 * ∏ i : Fin (d - 1), bWeight (a i))) := by ring
    _ ≤ ((N - d : ℕ) : ℝ) * (AWeight (2 * a₀) y * AWeight (2 * c) 1 * ∏ i : Fin (d - 1), bWeight (a i - 1)) :=
        mul_le_mul_of_nonneg_left hratio hNd_pos.le

end InfiniteNoodle
