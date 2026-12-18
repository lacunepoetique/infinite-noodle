import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Tactic
import InfiniteNoodle.InfiniteSpace
import InfiniteNoodle.CircularWords
import InfiniteNoodle.RegionExpansion
import InfiniteNoodle.Lemma32
import InfiniteNoodle.Asymptotics

/-!
# Section 4: Upper Bound at Fixed Lower Port Count (`Proposition 4.1`)

This module proves with zero `sorry`:
1. Cyclic rotation bijection `rotDyck` on Dyck words of length `2 * b` via noncrossing
   perfect matchings on `Fin (2 * b)` (`Section 1`).
2. Cyclic port-rooting reduction `annulusProbGt_eq_rooted`, assembly of `L_J(short) ++ D`,
   and pairwise disjointness of bounded-short-gap cases for `N > r + 2 * r * L₀` (`Section 2`).
3. Infinite limiting graph `alphaLim short ω`, coupling to `G_ε` on cylinder `C_J` via
   `lineMatch_skipInterval`, finite-window ray bound (`DihedralPaths.card_infinite_orbit_ports_le_numEnds`),
   enclosing-arc cylinder decomposition, and finite-annulus embedding (`Section 3`).
4. Exhaustion over bounded short-gap cases via `tendsto_giant_gap_ratio` and
   `hasSum_catalan_inv_four`, yielding `annulus_prob_gt_tendsto_zero` and
   `proposition_4_1` (`Section 4`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators

namespace InfiniteNoodle

-- ============================================================================
-- 1. Noncrossing Perfect Matchings, Dyck Words, and Cyclic Rotation `rotDyck`
-- ============================================================================

/-- Finite set of all Dyck words of length `2 * b`. -/
def dyckWords (b : ℕ) : Finset (List Bool) :=
  (allWords (2 * b)).filter isDyck

lemma mem_dyckWords_iff {b : ℕ} {w : List Bool} :
    w ∈ dyckWords b ↔ w.length = 2 * b ∧ isDyck w := by
  simp [dyckWords, mem_allWords_iff]

lemma card_dyckWords_eq_catalan (b : ℕ) : (dyckWords b).card = catalan b := by
  have h1 := prob_isDyck_eq_bWeight (2 * b)
  have hmod : (2 * b) % 2 = 0 := by omega
  have hdiv : (2 * b) / 2 = b := by omega
  simp only [hmod, ite_true, hdiv] at h1
  unfold bWeight at h1
  have hcat_nat : (b + 1) * catalan b = Nat.choose (2 * b) b := by
    simpa [Nat.centralBinom] using succ_mul_catalan_eq_centralBinom b
  have hcat_R : ((b : ℝ) + 1) * (catalan b : ℝ) = (Nat.choose (2 * b) b : ℝ) := by
    exact_mod_cast hcat_nat
  have hpow : (2 : ℝ)⁻¹ ^ (2 * b) = (4 : ℝ)⁻¹ ^ b := by
    rw [pow_mul]; norm_num
  have h4pos : (4 : ℝ)⁻¹ ^ b ≠ 0 := by positivity
  have hb1 : ((b : ℝ) + 1) ≠ 0 := by positivity
  change (2 : ℝ)⁻¹ ^ (2 * b) * ((dyckWords b).card : ℝ) = _ at h1
  rw [hpow, ← hcat_R] at h1
  have hR : ((dyckWords b).card : ℝ) = (catalan b : ℝ) := by
    apply mul_left_cancel₀ h4pos
    rw [h1]; field_simp
  exact_mod_cast hR

lemma wordSum_cons (b : Bool) (l : List Bool) : wordSum (b :: l) = signVal b + wordSum l := by
  unfold wordSum; simp

lemma isDyck_nil : isDyck [] := by
  refine ⟨fun t ht => ?_, by simp [wordSum]⟩
  simp only [List.length_nil] at ht
  have : t = 0 := by omega
  subst this; simp [wordSum]

lemma isDyck_append {u v : List Bool} (hu : isDyck u) (hv : isDyck v) :
    isDyck (u ++ v) := by
  refine ⟨fun t ht => ?_, by rw [wordSum_append, hu.2, hv.2]; ring⟩
  by_cases hle : t ≤ u.length
  · rw [List.take_append_of_le_length hle]; exact hu.1 t hle
  · rw [List.take_append, List.take_of_length_le (by omega), wordSum_append, hu.2, zero_add]
    exact hv.1 (t - u.length) (by rw [List.length_append] at ht; omega)

lemma isDyck_wrap {u : List Bool} (hu : isDyck u) :
    isDyck (true :: (u ++ [false])) := by
  refine ⟨fun t ht => ?_, ?_⟩
  · cases t with
    | zero => simp [wordSum]
    | succ k =>
      rw [List.take_succ_cons]
      have hcons : wordSum (true :: (u ++ [false]).take k) = 1 + wordSum ((u ++ [false]).take k) := by
        have h : true :: (u ++ [false]).take k = [true] ++ (u ++ [false]).take k := rfl
        rw [h, wordSum_append]; simp [wordSum, signVal]
      rw [hcons]
      by_cases hk : k ≤ u.length
      · rw [List.take_append_of_le_length hk]
        have := hu.1 k hk; omega
      · have hkeq : k = u.length + 1 := by
          simp only [List.length_cons, List.length_append, List.length_nil] at ht; omega
        subst hkeq
        rw [List.take_of_length_le (by simp), wordSum_append, hu.2]
        simp [wordSum, signVal]
  · rw [show true :: (u ++ [false]) = [true] ++ u ++ [false] by simp,
        wordSum_append, wordSum_append, hu.2]
    simp [wordSum, signVal]

lemma isDyck_even_length {w : List Bool} (hw : isDyck w) : w.length % 2 = 0 := by
  have h := wordSum_eq_two_mul_countTrue_sub w
  rw [hw.2] at h; omega

/-- A noncrossing perfect matching on `Fin m`: fixed-point-free involution with no crossing arcs. -/
structure NCMatch (m : ℕ) where
  perm : Equiv.Perm (Fin m)
  sq_one : perm * perm = 1
  fpf : ∀ x : Fin m, perm x ≠ x
  noncross : ∀ x y : Fin m, x < y → y < perm x → x < perm y ∧ perm y < perm x

lemma NCMatch.ext_perm {m : ℕ} {M₁ M₂ : NCMatch m} (h : M₁.perm = M₂.perm) : M₁ = M₂ := by
  cases M₁; cases M₂; simp only [NCMatch.mk.injEq]; exact h

lemma NCMatch.invol {m : ℕ} (M : NCMatch m) (x : Fin m) : M.perm (M.perm x) = x := by
  change (M.perm * M.perm) x = x; rw [M.sq_one]; rfl

/-- The sign word `wordOfMatch M` of a noncrossing matching: `true` at left endpoints `i < M i`,
`false` at right endpoints `M i < i`. -/
def wordOfMatch {m : ℕ} (M : NCMatch m) : List Bool :=
  List.ofFn (fun i : Fin m => decide (i < M.perm i))

lemma wordOfMatch_length {m : ℕ} (M : NCMatch m) : (wordOfMatch M).length = m := by
  simp [wordOfMatch]

lemma wordOfMatch_getElem {m : ℕ} (M : NCMatch m) {i : ℕ} (hi : i < m) :
    (wordOfMatch M)[i]'(by rw [wordOfMatch_length]; exact hi) = decide ((⟨i, hi⟩ : Fin m) < M.perm ⟨i, hi⟩) := by
  simp [wordOfMatch]

/-- First-return Dyck matching of a Dyck word `w` of length `m` as an `NCMatch m`. -/
noncomputable def matchOfDyck {m : ℕ} (w : List Bool) (hlen : w.length = m) (hw : isDyck w) :
    NCMatch m := by
  classical
  -- Embed `false :: w` as a circular word of length `m + 1` with sum `-1` and unique port at `0`!
  let w0 : CircWord (m + 1) := listToCirc (false :: w) (by simp [hlen])
  have hw0_sum : circSum w0 = -1 := by
    rw [← wordSum_circToList, circToList_listToCirc]
    rw [show false :: w = [false] ++ w from rfl, wordSum_append, hw.2]
    simp [wordSum, signVal]
  have hw0_neg : circSum w0 < 0 := by omega
  have hw0_port0 : circMatch w0 0 = 0 := by
    rw [port_iff_strict_first_min hw0_neg 0]
    intro t ht
    rw [hw0_sum, circWalk_eq_wordSum_take (rot (0 + 1) w0) (by omega)]
    have htake : (circToList (rot (0 + 1) w0)).take t = w.take t := by
      apply List.ext_getElem
      · simp [circToList_length, hlen, Nat.min_eq_left (by omega : t ≤ m),
          Nat.min_eq_left (by omega : t ≤ m + 1)]
      · intro i hi1 hi2
        simp only [List.getElem_take, circToList, List.getElem_ofFn, rot, zero_add, w0, listToCirc]
        have hi_lt : i < m := by simp [circToList_length] at hi1; omega
        have hval : ((⟨i, by omega⟩ : Fin (m + 1)) + 1).1 = i + 1 := by
          simp only [Fin.val_add, Fin.val_one']
          by_cases hm0 : m = 0
          · omega
          · rw [Nat.mod_eq_of_lt (by omega : 1 < m + 1), Nat.mod_eq_of_lt (by omega : i + 1 < m + 1)]
        simp only [hval, List.getElem_cons_succ]
    rw [htake]
    have hnn := hw.1 t (by omega)
    omega
  -- Every site `i.succ` (`i : Fin m`) is NOT a port (since `card_ports_eq = 1` and `0` is a port)!
  have hne0 : ∀ i : Fin m, circMatch w0 i.succ ≠ 0 := by
    intro i h
    have h1 := congrArg (circMatch w0) h
    have hsq : circMatch w0 (circMatch w0 i.succ) = i.succ := by
      change (circMatch w0 * circMatch w0) i.succ = i.succ; rw [circMatch_sq_one]; rfl
    rw [hsq, hw0_port0] at h1
    exact Fin.succ_ne_zero i h1
  have hfpf_succ : ∀ i : Fin m, circMatch w0 i.succ ≠ i.succ := by
    intro i hfix
    have hcard := card_ports_eq hw0_neg
    rw [hw0_sum] at hcard
    have hsub : ({0, i.succ} : Finset (Fin (m + 1))) ⊆
        (Finset.univ : Finset (Fin (m + 1))).filter (fun j => circMatch w0 j = j) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair (Fin.succ_ne_zero i).symm, hcard] at hle
    omega
  -- Define `f : Fin m → Fin m` by `circMatch w0 i.succ = (f i).succ`!
  let f : Fin m → Fin m := fun i => (circMatch w0 i.succ).pred (hne0 i)
  have hf_succ : ∀ i : Fin m, (f i).succ = circMatch w0 i.succ := fun i =>
    Fin.succ_pred _ (hne0 i)
  have hf_invol : ∀ i : Fin m, f (f i) = i := by
    intro i
    apply Fin.succ_injective
    rw [hf_succ, hf_succ]
    change (circMatch w0 * circMatch w0) i.succ = i.succ
    rw [circMatch_sq_one]; rfl
  let p : Equiv.Perm (Fin m) := ⟨f, f, hf_invol, hf_invol⟩
  have hp_sq : p * p = 1 := by
    apply Equiv.Perm.ext; intro i; exact hf_invol i
  have hp_fpf : ∀ x : Fin m, p x ≠ x := by
    intro x h
    apply hfpf_succ x
    rw [← hf_succ]; exact congrArg Fin.succ h
  -- Noncrossing: `u := rot 1 w0` ends at minimum `H(m + 1) = -1` (since `w` is Dyck and last char is `false`)!
  have hu_min : endsAtMin (circToList (rot 1 w0)) := by
    intro t ht
    rw [circToList_length] at ht
    rw [wordSum_circToList, ← circWalk_eq_wordSum_take (rot 1 w0) ht, circSum_rot, hw0_sum]
    by_cases hlt : t < m + 1
    · have := (port_iff_strict_first_min hw0_neg 0).mp hw0_port0 t hlt
      rw [zero_add, hw0_sum] at this; omega
    · have : t = m + 1 := by omega
      subst this; rw [circWalk_full, circSum_rot, hw0_sum]
  have hp_noncross : ∀ x y : Fin m, x < y → y < p x → x < p y ∧ p y < p x := by
    intro x y hxy hypx
    set u := rot 1 w0
    have hu_neg : circSum u < 0 := by rw [circSum_rot]; exact hw0_neg
    have hcast : ∀ a : Fin m, (⟨a.1, by omega⟩ : Fin (m + 1)) + 1 = a.succ := by
      intro a; ext
      simp only [Fin.val_add, Fin.val_one', Fin.val_succ]
      by_cases hm0 : m = 0
      · omega
      · rw [Nat.mod_eq_of_lt (by omega : 1 < m + 1), Nat.mod_eq_of_lt (by omega : a.1 + 1 < m + 1)]
    have hu_match : ∀ a : Fin m, circMatch u ⟨a.1, by omega⟩ = ⟨(p a).1, by omega⟩ := by
      intro a
      rw [circMatch_rot, hcast a]
      change (circMatch w0 a.succ) - 1 = ⟨(f a).1, by omega⟩
      rw [← hf_succ a, ← hcast (f a), add_sub_cancel_right]
    -- Show `u ⟨x.1, _⟩ = true` (since `x < p x` and `u` ends at min!)
    have hx_open : u ⟨x.1, by omega⟩ = true := by
      by_contra hnot
      have hxf : u ⟨x.1, by omega⟩ = false := Bool.eq_false_iff.mpr hnot
      have hcm := hu_match x
      unfold circMatch at hcm
      simp only [hu_neg, dite_true, Equiv.coe_fn_mk, hxf, Bool.false_eq_true, ite_false] at hcm
      by_cases hex : ∃ i : Fin (m + 1), u i = true ∧ partnerOpen u i = ⟨x.1, by omega⟩
      · simp only [hex, dite_true] at hcm
        set c := Classical.choose hex
        have hspec : u c = true ∧ partnerOpen u c = ⟨x.1, by omega⟩ := Classical.choose_spec hex
        have hsp := endsAtMin_firstReturn_no_wrap hu_neg hu_min hspec.1
        have hd_lt : firstReturnDist u c < m + 1 := (firstReturnDist_spec hu_neg hspec.1).2.1
        have hval : (partnerOpen u c).1 = c.1 + firstReturnDist u c := by
          unfold partnerOpen
          simp only [Fin.val_add, finOfNat_val]
          rw [Nat.mod_eq_of_lt hd_lt, Nat.mod_eq_of_lt hsp.1]
        have hd1 := (firstReturnDist_spec hu_neg hspec.1).1
        have hlt_x : c.1 < x.1 := by
          have := congrArg Fin.val hspec.2; rw [hval] at this; dsimp only at this; omega
        have hpx_val := congrArg Fin.val hcm
        dsimp only at hpx_val
        have : x.1 < (p x).1 := hxy.trans hypx
        omega
      · simp only [hex, dite_false] at hcm
        have := congrArg Fin.val hcm; dsimp only at this
        have : x.1 < (p x).1 := hxy.trans hypx
        omega
    have hx_sp := endsAtMin_firstReturn_no_wrap hu_neg hu_min hx_open
    dsimp only at hx_sp
    have hpx_eq : (p x).1 = x.1 + firstReturnDist u ⟨x.1, by omega⟩ := by
      have hcm := hu_match x
      unfold circMatch at hcm
      simp only [hu_neg, dite_true, Equiv.coe_fn_mk, hx_open, ite_true] at hcm
      have hval := congrArg Fin.val hcm
      dsimp only [partnerOpen, Fin.val_add, finOfNat_val] at hval
      rw [Nat.mod_eq_of_lt (by omega : firstReturnDist u _ < m + 1), Nat.mod_eq_of_lt hx_sp.1] at hval
      exact hval.symm
    cases hy_val : u ⟨y.1, by omega⟩
    · have hpy_open : u ⟨(p y).1, by omega⟩ = true := by
        have hcm := hu_match y
        unfold circMatch at hcm
        simp only [hu_neg, dite_true, Equiv.coe_fn_mk, hy_val, Bool.false_eq_true, ite_false] at hcm
        by_cases hex : ∃ i : Fin (m + 1), u i = true ∧ partnerOpen u i = ⟨y.1, by omega⟩
        · simp only [hex, dite_true] at hcm
          rw [← hcm]; exact (Classical.choose_spec hex).1
        · simp only [hex, dite_false] at hcm
          have := congrArg Fin.val hcm; dsimp only at this
          exact absurd (Fin.ext this.symm) (hp_fpf y)
      have hpy_sp := endsAtMin_firstReturn_no_wrap hu_neg hu_min hpy_open
      dsimp only at hpy_sp
      have hy_eq : y.1 = (p y).1 + firstReturnDist u ⟨(p y).1, by omega⟩ := by
        have hcm := hu_match (p y)
        unfold circMatch at hcm
        simp only [hu_neg, dite_true, Equiv.coe_fn_mk, hpy_open, ite_true] at hcm
        have hval := congrArg Fin.val hcm
        dsimp only [partnerOpen, Fin.val_add, finOfNat_val] at hval
        rw [show p (p y) = y from hf_invol y,
            Nat.mod_eq_of_lt (by omega : firstReturnDist u _ < m + 1), Nat.mod_eq_of_lt hpy_sp.1] at hval
        exact hval.symm
      have hd1 := (firstReturnDist_spec hu_neg hpy_open).1
      refine ⟨?_, show (p y).1 < (p x).1 by change y.1 < (p x).1 at hypx; omega⟩
      by_contra hle
      have hpy_ne_x : p y ≠ x := fun h => by
        have := congrArg p h; rw [show p (p y) = y from hf_invol y] at this; exact (ne_of_lt hypx) this
      have hpy_lt_x : (p y).1 < x.1 := by
        have : (p y).1 ≠ x.1 := fun h => hpy_ne_x (Fin.ext h)
        change ¬ x.1 < (p y).1 at hle; omega
      have hH1 := hpy_sp.2.2 x.1 hpy_lt_x (by change x.1 < y.1 at hxy; omega)
      have hH2 := hx_sp.2.2 (y.1 + 1) (by change x.1 < y.1 at hxy; omega) (by change y.1 < (p x).1 at hypx; omega)
      have hHy1 : circWalk u 0 (y.1 + 1) = circWalk u 0 (p y).1 := by
        rw [← hpy_sp.2.1, ← hy_eq]
      omega
    · have hy_sp := endsAtMin_firstReturn_no_wrap hu_neg hu_min hy_val
      dsimp only at hy_sp
      have hpy_eq : (p y).1 = y.1 + firstReturnDist u ⟨y.1, by omega⟩ := by
        have hcm := hu_match y
        unfold circMatch at hcm
        simp only [hu_neg, dite_true, Equiv.coe_fn_mk, hy_val, ite_true] at hcm
        have hval := congrArg Fin.val hcm
        dsimp only [partnerOpen, Fin.val_add, finOfNat_val] at hval
        rw [Nat.mod_eq_of_lt (by omega : firstReturnDist u _ < m + 1), Nat.mod_eq_of_lt hy_sp.1] at hval
        exact hval.symm
      have hd1 := (firstReturnDist_spec hu_neg hy_val).1
      refine ⟨show x.1 < (p y).1 by change x.1 < y.1 at hxy; omega, ?_⟩
      by_contra hge
      have hpy_ne_px : p y ≠ p x := fun h => (ne_of_lt hxy) (p.injective h).symm
      have hpx_lt_py : (p x).1 < (p y).1 := by
        have : (p y).1 ≠ (p x).1 := fun h => hpy_ne_px (Fin.ext h)
        change ¬ (p y).1 < (p x).1 at hge; omega
      have hH1 := hx_sp.2.2 y.1 (by change x.1 < y.1 at hxy; omega) (by change y.1 < (p x).1 at hypx; omega)
      have hH2 := hy_sp.2.2 ((p x).1 + 1) (by change y.1 < (p x).1 at hypx; omega) (by omega)
      have hHpx1 : circWalk u 0 ((p x).1 + 1) = circWalk u 0 x.1 := by
        rw [← hx_sp.2.1, ← hpx_eq]
      omega
  exact ⟨p, hp_sq, hp_fpf, hp_noncross⟩

lemma matchOfDyck_congr {m : ℕ} {w₁ w₂ : List Bool} (h1 : w₁.length = m) (h2 : w₂.length = m)
    (hd1 : isDyck w₁) (hd2 : isDyck w₂) (heq : w₁ = w₂) :
    matchOfDyck w₁ h1 hd1 = matchOfDyck w₂ h2 hd2 := by
  subst heq; rfl

/-- `wordOfMatch (matchOfDyck w hlen hw) = w`! -/
lemma wordOfMatch_matchOfDyck {m : ℕ} (w : List Bool) (hlen : w.length = m) (hw : isDyck w) :
    wordOfMatch (matchOfDyck w hlen hw) = w := by
  classical
  apply List.ext_getElem (by rw [wordOfMatch_length, hlen])
  intro i hi1 hi2
  rw [wordOfMatch_length] at hi1
  rw [wordOfMatch_getElem _ hi1]
  -- Unpack `matchOfDyck`: site `i` in `rot 1 (false :: w)` equals `w[i]`, and `i < M i ↔ w[i] = true`!
  set w0 : CircWord (m + 1) := listToCirc (false :: w) (by simp [hlen])
  have hw0_sum : circSum w0 = -1 := by
    rw [← wordSum_circToList, circToList_listToCirc,
        show false :: w = [false] ++ w from rfl, wordSum_append, hw.2]; simp [wordSum, signVal]
  have hw0_neg : circSum w0 < 0 := by omega
  have hw0_port0 : circMatch w0 0 = 0 := by
    rw [port_iff_strict_first_min hw0_neg 0]
    intro t ht
    rw [hw0_sum, circWalk_eq_wordSum_take (rot (0 + 1) w0) (by omega)]
    have htake : (circToList (rot (0 + 1) w0)).take t = w.take t := by
      apply List.ext_getElem
      · simp [circToList_length, hlen, Nat.min_eq_left (by omega : t ≤ m),
          Nat.min_eq_left (by omega : t ≤ m + 1)]
      · intro j hj1 hj2
        simp only [List.getElem_take, circToList, List.getElem_ofFn, rot, zero_add, w0, listToCirc]
        have hj_lt : j < m := by simp [circToList_length] at hj1; omega
        have hval : ((⟨j, by omega⟩ : Fin (m + 1)) + 1).1 = j + 1 := by
          simp only [Fin.val_add, Fin.val_one']
          by_cases hm0 : m = 0
          · omega
          · rw [Nat.mod_eq_of_lt (by omega : 1 < m + 1), Nat.mod_eq_of_lt (by omega : j + 1 < m + 1)]
        simp only [hval, List.getElem_cons_succ]
    rw [htake]; have := hw.1 t (by omega); omega
  set u := rot 1 w0
  have hu_neg : circSum u < 0 := by rw [circSum_rot]; exact hw0_neg
  have hu_min : endsAtMin (circToList u) := by
    intro t ht; rw [circToList_length] at ht
    rw [wordSum_circToList, ← circWalk_eq_wordSum_take u ht, show circSum u = -1 by rw [circSum_rot, hw0_sum]]
    by_cases hlt : t < m + 1
    · have h1 := (port_iff_strict_first_min hw0_neg 0).mp hw0_port0 t hlt
      rw [zero_add, hw0_sum] at h1
      change -1 < circWalk u 0 t at h1; omega
    · have : t = m + 1 := by omega
      subst this; rw [circWalk_full, show circSum u = -1 by rw [circSum_rot, hw0_sum]]
  have hcast : ∀ a : Fin m, (⟨a.1, by omega⟩ : Fin (m + 1)) + 1 = a.succ := by
    intro a; ext; simp only [Fin.val_add, Fin.val_one', Fin.val_succ]
    by_cases hm0 : m = 0
    · omega
    · rw [Nat.mod_eq_of_lt (by omega : 1 < m + 1), Nat.mod_eq_of_lt (by omega : a.1 + 1 < m + 1)]
  have hui : u ⟨i, by omega⟩ = w[i] := by
    simp only [u, rot, hcast ⟨i, hi1⟩, w0, listToCirc, Fin.val_succ, List.getElem_cons_succ]
  have hM_val : ((matchOfDyck w hlen hw).perm ⟨i, hi1⟩).1 = (circMatch u ⟨i, by omega⟩).1 := by
    have hrot := circMatch_rot 1 w0 ⟨i, by omega⟩
    rw [hcast ⟨i, hi1⟩] at hrot
    have hsucc : ((matchOfDyck w hlen hw).perm ⟨i, hi1⟩).succ = circMatch w0 (⟨i, hi1⟩ : Fin m).succ := by
      unfold matchOfDyck; dsimp only [Equiv.coe_fn_mk]; exact Fin.succ_pred _ _
    rw [← hsucc, ← hcast ((matchOfDyck w hlen hw).perm ⟨i, hi1⟩), add_sub_cancel_right] at hrot
    exact (congrArg Fin.val hrot).symm
  cases hw_i : w[i]
  · -- `w[i] = false`, so `u ⟨i, _⟩ = false`, hence its partner is `< i`!
    simp only [decide_eq_false_iff_not, not_lt]
    have huf : u ⟨i, by omega⟩ = false := hui.trans hw_i
    have hcm : circMatch u ⟨i, by omega⟩ =
        if h : ∃ j : Fin (m + 1), u j = true ∧ partnerOpen u j = ⟨i, by omega⟩ then Classical.choose h else ⟨i, by omega⟩ := by
      unfold circMatch; simp only [hu_neg, dite_true, Equiv.coe_fn_mk, huf, Bool.false_eq_true, ite_false]
    by_cases hex : ∃ j : Fin (m + 1), u j = true ∧ partnerOpen u j = ⟨i, by omega⟩
    · simp only [hex, dite_true] at hcm
      set c := Classical.choose hex
      have hspec : u c = true ∧ partnerOpen u c = ⟨i, by omega⟩ := Classical.choose_spec hex
      have hsp := endsAtMin_firstReturn_no_wrap hu_neg hu_min hspec.1
      have hd_lt : firstReturnDist u c < m + 1 := (firstReturnDist_spec hu_neg hspec.1).2.1
      have hval : (partnerOpen u c).1 = c.1 + firstReturnDist u c := by
        unfold partnerOpen; simp only [Fin.val_add, finOfNat_val]
        rw [Nat.mod_eq_of_lt hd_lt, Nat.mod_eq_of_lt hsp.1]
      have hd1 := (firstReturnDist_spec hu_neg hspec.1).1
      have := congrArg Fin.val hspec.2; rw [hval] at this; dsimp only at this
      have hle : (circMatch u ⟨i, by omega⟩).1 ≤ i := by rw [hcm]; omega
      change ((matchOfDyck w hlen hw).perm ⟨i, hi1⟩).1 ≤ i
      omega
    · simp only [hex, dite_false] at hcm
      change ((matchOfDyck w hlen hw).perm ⟨i, hi1⟩).1 ≤ i
      rw [hM_val, hcm]
  · -- `w[i] = true`, so `u ⟨i, _⟩ = true`, hence its partner is `> i`!
    simp only [decide_eq_true_eq]
    have hut : u ⟨i, by omega⟩ = true := hui.trans hw_i
    have hsp := endsAtMin_firstReturn_no_wrap hu_neg hu_min hut
    have hd1 := (firstReturnDist_spec hu_neg hut).1
    have hcm : circMatch u ⟨i, by omega⟩ = partnerOpen u ⟨i, by omega⟩ := by
      unfold circMatch; simp only [hu_neg, dite_true, Equiv.coe_fn_mk, hut, ite_true]
    have hval : (partnerOpen u ⟨i, by omega⟩).1 = i + firstReturnDist u ⟨i, by omega⟩ := by
      unfold partnerOpen; simp only [Fin.val_add, finOfNat_val]
      rw [Nat.mod_eq_of_lt (by omega : firstReturnDist u _ < m + 1), Nat.mod_eq_of_lt hsp.1]
    change i < ((matchOfDyck w hlen hw).perm ⟨i, hi1⟩).1
    rw [hM_val, hcm, hval]; omega

/-- **Any `NCMatch m` produces a Dyck word `wordOfMatch M`!** (Strong induction on `m`.) -/
theorem isDyck_wordOfMatch : ∀ {m : ℕ} (M : NCMatch m), isDyck (wordOfMatch M) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro M
    cases m with
    | zero =>
      have : wordOfMatch M = [] := List.eq_nil_of_length_eq_zero (wordOfMatch_length M)
      rw [this]; exact isDyck_nil
    | succ m' =>
      set j : Fin (m' + 1) := M.perm 0
      have hj_pos : (0 : Fin (m' + 1)) < j := lt_of_le_of_ne (Fin.zero_le j) (M.fpf 0).symm
      have hj_val_pos : 0 < j.1 := hj_pos
      -- Inside `L = (0, j)`: `M` restricts to an `NCMatch (j.1 - 1)`!
      have hleft_cl : ∀ x : Fin (j.1 - 1),
          0 < (M.perm ⟨x.1 + 1, by omega⟩).1 ∧ (M.perm ⟨x.1 + 1, by omega⟩).1 < j.1 := by
        intro x
        have hnc := M.noncross 0 ⟨x.1 + 1, by omega⟩ (show (0 : Fin (m' + 1)).1 < x.1 + 1 by simp)
          (show x.1 + 1 < j.1 by omega)
        exact ⟨hnc.1, hnc.2⟩
      have hright_cl : ∀ x : Fin (m' - j.1), j.1 < (M.perm ⟨j.1 + 1 + x.1, by omega⟩).1 := by
        intro x
        by_contra hle
        have hne_j : M.perm ⟨j.1 + 1 + x.1, by omega⟩ ≠ j := by
          intro h
          have := congrArg M.perm h; rw [M.invol, show M.perm j = 0 from M.invol 0] at this
          have := congrArg Fin.val this; dsimp only at this; omega
        have hne_0 : M.perm ⟨j.1 + 1 + x.1, by omega⟩ ≠ 0 := by
          intro h
          have := congrArg M.perm h; rw [M.invol] at this
          have := congrArg Fin.val this; dsimp only [j] at this; omega
        have hlt_j : (M.perm ⟨j.1 + 1 + x.1, by omega⟩).1 < j.1 := by
          have : (M.perm ⟨j.1 + 1 + x.1, by omega⟩).1 ≠ j.1 := fun h => hne_j (Fin.ext h)
          omega
        have hgt_0 : 0 < (M.perm ⟨j.1 + 1 + x.1, by omega⟩).1 := by
          have : (M.perm ⟨j.1 + 1 + x.1, by omega⟩).1 ≠ 0 := fun h => hne_0 (Fin.ext h)
          omega
        rcases M.noncross 0 (M.perm ⟨j.1 + 1 + x.1, by omega⟩) hgt_0 hlt_j with ⟨_, hnc2⟩
        rw [M.invol] at hnc2
        change j.1 + 1 + x.1 < j.1 at hnc2; omega
      let ML_fn : Fin (j.1 - 1) → Fin (j.1 - 1) :=
        fun x => ⟨(M.perm ⟨x.1 + 1, by omega⟩).1 - 1, by have := hleft_cl x; omega⟩
      have hML_inv : ∀ x, ML_fn (ML_fn x) = x := by
        intro x; ext; dsimp only [ML_fn]
        have hcl := hleft_cl x
        have hidx : (⟨(M.perm ⟨x.1 + 1, by omega⟩).1 - 1 + 1, by omega⟩ : Fin (m' + 1)) =
            M.perm ⟨x.1 + 1, by omega⟩ := by ext; dsimp only; omega
        rw [hidx, M.invol]; dsimp only; omega
      let ML : NCMatch (j.1 - 1) :=
        { perm := ⟨ML_fn, ML_fn, hML_inv, hML_inv⟩
          sq_one := by apply Equiv.Perm.ext; intro x; exact hML_inv x
          fpf := fun x h => by
            have hcl := hleft_cl x
            have hv := congrArg Fin.val h; simp only [Equiv.coe_fn_mk, ML_fn] at hv
            exact M.fpf ⟨x.1 + 1, by omega⟩ (Fin.ext (by dsimp only; omega))
          noncross := fun x y hxy hyMx => by
            have hclx := hleft_cl x
            have hcly := hleft_cl y
            rcases M.noncross ⟨x.1 + 1, by omega⟩ ⟨y.1 + 1, by omega⟩
              (show x.1 + 1 < y.1 + 1 by change x.1 < y.1 at hxy; omega)
              (show y.1 + 1 < (M.perm ⟨x.1 + 1, by omega⟩).1 by change y.1 < (M.perm _).1 - 1 at hyMx; omega)
              with ⟨hnc1, hnc2⟩
            change x.1 + 1 < (M.perm ⟨y.1 + 1, by omega⟩).1 at hnc1
            change (M.perm ⟨y.1 + 1, by omega⟩).1 < (M.perm ⟨x.1 + 1, by omega⟩).1 at hnc2
            exact ⟨show x.1 < (M.perm ⟨y.1 + 1, by omega⟩).1 - 1 by omega,
                   show (M.perm ⟨y.1 + 1, by omega⟩).1 - 1 < (M.perm ⟨x.1 + 1, by omega⟩).1 - 1 by omega⟩ }
      let MR_fn : Fin (m' - j.1) → Fin (m' - j.1) :=
        fun x => ⟨(M.perm ⟨j.1 + 1 + x.1, by omega⟩).1 - (j.1 + 1), by
          have := hright_cl x; have := (M.perm ⟨j.1 + 1 + x.1, by omega⟩).2; omega⟩
      have hMR_inv : ∀ x, MR_fn (MR_fn x) = x := by
        intro x; ext; dsimp only [MR_fn]
        have hcl := hright_cl x
        have hidx : (⟨j.1 + 1 + ((M.perm ⟨j.1 + 1 + x.1, by omega⟩).1 - (j.1 + 1)), by omega⟩ : Fin (m' + 1)) =
            M.perm ⟨j.1 + 1 + x.1, by omega⟩ := by ext; dsimp only; omega
        rw [hidx, M.invol]; dsimp only; omega
      let MR : NCMatch (m' - j.1) :=
        { perm := ⟨MR_fn, MR_fn, hMR_inv, hMR_inv⟩
          sq_one := by apply Equiv.Perm.ext; intro x; exact hMR_inv x
          fpf := fun x h => by
            have hcl := hright_cl x
            have hv := congrArg Fin.val h; simp only [Equiv.coe_fn_mk, MR_fn] at hv
            exact M.fpf ⟨j.1 + 1 + x.1, by omega⟩ (Fin.ext (by dsimp only; omega))
          noncross := fun x y hxy hyMx => by
            have hclx := hright_cl x
            have hcly := hright_cl y
            rcases M.noncross ⟨j.1 + 1 + x.1, by omega⟩ ⟨j.1 + 1 + y.1, by omega⟩
              (show j.1 + 1 + x.1 < j.1 + 1 + y.1 by change x.1 < y.1 at hxy; omega)
              (show j.1 + 1 + y.1 < (M.perm ⟨j.1 + 1 + x.1, by omega⟩).1 by
                change y.1 < (M.perm _).1 - (j.1 + 1) at hyMx; omega)
              with ⟨hnc1, hnc2⟩
            change j.1 + 1 + x.1 < (M.perm ⟨j.1 + 1 + y.1, by omega⟩).1 at hnc1
            change (M.perm ⟨j.1 + 1 + y.1, by omega⟩).1 < (M.perm ⟨j.1 + 1 + x.1, by omega⟩).1 at hnc2
            exact ⟨show x.1 < (M.perm ⟨j.1 + 1 + y.1, by omega⟩).1 - (j.1 + 1) by omega,
                   show (M.perm ⟨j.1 + 1 + y.1, by omega⟩).1 - (j.1 + 1) <
                       (M.perm ⟨j.1 + 1 + x.1, by omega⟩).1 - (j.1 + 1) by omega⟩ }
      have hsplit : wordOfMatch M = (true :: (wordOfMatch ML ++ [false])) ++ wordOfMatch MR := by
        apply List.ext_getElem
        · simp [wordOfMatch_length]; omega
        · intro i hi1 hi2
          rw [wordOfMatch_length] at hi1
          rw [wordOfMatch_getElem M hi1]
          rw [List.getElem_append]
          by_cases hi_le : i ≤ j.1
          · have hlt_len : i < (true :: (wordOfMatch ML ++ [false])).length := by
              simp [wordOfMatch_length]; omega
            simp only [hlt_len, dite_true]
            cases i with
            | zero =>
              simp only [List.getElem_cons_zero, decide_eq_true_eq]
              exact hj_pos
            | succ k =>
              simp only [List.getElem_cons_succ, List.getElem_append]
              by_cases hk : k < j.1 - 1
              · have hk' : k < (wordOfMatch ML).length := by rw [wordOfMatch_length]; exact hk
                simp only [hk', dite_true, wordOfMatch_getElem ML hk]
                have hcl := hleft_cl ⟨k, hk⟩
                simp only [ML, ML_fn, Equiv.coe_fn_mk, Fin.lt_def]
                by_cases hlt : k + 1 < (M.perm ⟨k + 1, by omega⟩).1
                · have hlt' : k < (M.perm ⟨k + 1, by omega⟩).1 - 1 := by omega
                  simp [hlt, hlt']
                · have hlt' : ¬ k < (M.perm ⟨k + 1, by omega⟩).1 - 1 := by omega
                  simp [hlt, hlt']
              · have hkeq : k = j.1 - 1 := by omega
                have hk' : ¬ k < (wordOfMatch ML).length := by rw [wordOfMatch_length]; omega
                simp only [hk', dite_false, List.getElem_singleton, decide_eq_false_iff_not, not_lt]
                have hidx : (⟨k + 1, hi1⟩ : Fin (m' + 1)) = j := by ext; dsimp only; omega
                rw [hidx, show M.perm j = 0 from M.invol 0]
                exact Fin.zero_le j
          · have hnot_lt : ¬ i < (true :: (wordOfMatch ML ++ [false])).length := by
              simp [wordOfMatch_length]; omega
            simp only [hnot_lt, dite_false]
            have hidx_r : i - (true :: (wordOfMatch ML ++ [false])).length = i - (j.1 + 1) := by
              simp [wordOfMatch_length]; omega
            simp only [hidx_r, wordOfMatch_getElem MR (show i - (j.1 + 1) < m' - j.1 by omega)]
            have hcl := hright_cl ⟨i - (j.1 + 1), by omega⟩
            have hfin_eq : (⟨j.1 + 1 + (i - (j.1 + 1)), by omega⟩ : Fin (m' + 1)) = ⟨i, hi1⟩ := by
              ext; dsimp only; omega
            simp only [MR, MR_fn, Equiv.coe_fn_mk, Fin.lt_def, hfin_eq]
            by_cases hlt : i < (M.perm ⟨i, hi1⟩).1
            · have hlt' : i - (j.1 + 1) < (M.perm ⟨i, hi1⟩).1 - (j.1 + 1) := by omega
              simp [hlt, hlt']
            · have hlt' : ¬ i - (j.1 + 1) < (M.perm ⟨i, hi1⟩).1 - (j.1 + 1) := by omega
              simp [hlt, hlt']
      rw [hsplit]
      exact isDyck_append (isDyck_wrap (ih (j.1 - 1) (by omega) ML)) (ih (m' - j.1) (by omega) MR)

/-- Uniqueness: `wordOfMatch` is INJECTIVE on `NCMatch m`! (Hence `matchOfDyck (wordOfMatch M) = M`!) -/
theorem wordOfMatch_injective : ∀ {m : ℕ} {M₁ M₂ : NCMatch m},
    wordOfMatch M₁ = wordOfMatch M₂ → M₁ = M₂ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro M₁ M₂ heq
    cases m with
    | zero => exact NCMatch.ext_perm (Equiv.Perm.ext (fun x => Fin.elim0 x))
    | succ m' =>
      -- Show `M₁.perm 0 = M₂.perm 0`: both are the FIRST index `j` where `wordSum ((wordOfMatch M).take (j + 1)) = 0`!
      have hfirst0 : ∀ M : NCMatch (m' + 1),
          wordSum ((wordOfMatch M).take ((M.perm 0).1 + 1)) = 0 ∧
          ∀ t, 1 ≤ t → t ≤ (M.perm 0).1 → 0 < wordSum ((wordOfMatch M).take t) := by
        intro M
        -- Use `isDyck_wordOfMatch` decomposition `wordOfMatch M = (true :: (A ++ [false])) ++ B`!
        set j := M.perm 0
        have hj_fin : (0 : Fin (m' + 1)) < j := lt_of_le_of_ne (Fin.zero_le j) (M.fpf 0).symm
        have hj_pos : 0 < j.1 := hj_fin
        have hleft_cl : ∀ x : Fin (j.1 - 1),
            0 < (M.perm ⟨x.1 + 1, by omega⟩).1 ∧ (M.perm ⟨x.1 + 1, by omega⟩).1 < j.1 := fun x =>
          M.noncross 0 ⟨x.1 + 1, by omega⟩ (show (0 : Fin (m' + 1)).1 < x.1 + 1 by simp) (show x.1 + 1 < j.1 by omega)
        let ML_fn : Fin (j.1 - 1) → Fin (j.1 - 1) :=
          fun x => ⟨(M.perm ⟨x.1 + 1, by omega⟩).1 - 1, by have := hleft_cl x; omega⟩
        have hML_inv : ∀ x, ML_fn (ML_fn x) = x := by
          intro x; ext; dsimp only [ML_fn]; have hcl := hleft_cl x
          have hidx : (⟨(M.perm ⟨x.1 + 1, by omega⟩).1 - 1 + 1, by omega⟩ : Fin (m' + 1)) =
              M.perm ⟨x.1 + 1, by omega⟩ := by ext; dsimp only; omega
          rw [hidx, M.invol]; dsimp only; omega
        let ML : NCMatch (j.1 - 1) :=
          { perm := ⟨ML_fn, ML_fn, hML_inv, hML_inv⟩
            sq_one := by apply Equiv.Perm.ext; intro x; exact hML_inv x
            fpf := fun x h => by
              have hcl := hleft_cl x; have hv := congrArg Fin.val h; simp only [Equiv.coe_fn_mk, ML_fn] at hv
              exact M.fpf ⟨x.1 + 1, by omega⟩ (Fin.ext (by dsimp only; omega))
            noncross := fun x y hxy hyMx => by
              have hclx := hleft_cl x; have hcly := hleft_cl y
              rcases M.noncross ⟨x.1 + 1, by omega⟩ ⟨y.1 + 1, by omega⟩
                (show x.1 + 1 < y.1 + 1 by change x.1 < y.1 at hxy; omega)
                (show y.1 + 1 < (M.perm ⟨x.1 + 1, by omega⟩).1 by change y.1 < (M.perm _).1 - 1 at hyMx; omega)
                with ⟨hnc1, hnc2⟩
              change x.1 + 1 < (M.perm ⟨y.1 + 1, by omega⟩).1 at hnc1
              change (M.perm ⟨y.1 + 1, by omega⟩).1 < (M.perm ⟨x.1 + 1, by omega⟩).1 at hnc2
              exact ⟨show x.1 < (M.perm ⟨y.1 + 1, by omega⟩).1 - 1 by omega,
                     show (M.perm ⟨y.1 + 1, by omega⟩).1 - 1 < (M.perm ⟨x.1 + 1, by omega⟩).1 - 1 by omega⟩ }
        have hML_dyck : isDyck (wordOfMatch ML) := isDyck_wordOfMatch ML
        have hpref : (wordOfMatch M).take (j.1 + 1) = true :: (wordOfMatch ML ++ [false]) := by
          apply List.ext_getElem
          · simp [wordOfMatch_length]; omega
          · intro i hi1 hi2
            rw [List.getElem_take, wordOfMatch_getElem M (by simp [wordOfMatch_length] at hi1; omega)]
            cases i with
            | zero =>
              simp only [List.getElem_cons_zero, decide_eq_true_eq]
              exact hj_fin
            | succ k =>
              simp only [List.getElem_cons_succ, List.getElem_append]
              by_cases hk : k < j.1 - 1
              · have hk' : k < (wordOfMatch ML).length := by rw [wordOfMatch_length]; exact hk
                simp only [hk', dite_true, wordOfMatch_getElem ML hk]
                have hcl := hleft_cl ⟨k, hk⟩
                simp only [ML, ML_fn, Equiv.coe_fn_mk, Fin.lt_def]
                by_cases hlt : k + 1 < (M.perm ⟨k + 1, by omega⟩).1
                · simp [hlt, show k < (M.perm ⟨k + 1, by omega⟩).1 - 1 by omega]
                · simp [hlt, show ¬ k < (M.perm ⟨k + 1, by omega⟩).1 - 1 by omega]
              · have hkeq : k = j.1 - 1 := by simp [wordOfMatch_length] at hi2; omega
                have hk' : ¬ k < (wordOfMatch ML).length := by rw [wordOfMatch_length]; omega
                simp only [hk', dite_false, List.getElem_singleton, decide_eq_false_iff_not, not_lt]
                have hidx : (⟨k + 1, by omega⟩ : Fin (m' + 1)) = j := by ext; dsimp only; omega
                rw [hidx, show M.perm j = 0 from M.invol 0]; exact Fin.zero_le j
        refine ⟨by rw [hpref]; exact (isDyck_wrap hML_dyck).2, fun t ht1 htle => ?_⟩
        have htake_t : (wordOfMatch M).take t = true :: ((wordOfMatch ML).take (t - 1)) := by
          have ht_eq : t = (t - 1) + 1 := by omega
          rw [show (wordOfMatch M).take t = ((wordOfMatch M).take (j.1 + 1)).take t by
                rw [List.take_take, Nat.min_eq_left (by omega)],
              hpref]
          conv_lhs => rw [ht_eq]
          rw [List.take_succ_cons, List.take_append_of_le_length (by rw [wordOfMatch_length]; omega)]
        rw [htake_t, wordSum_cons]
        have hnn := hML_dyck.1 (t - 1) (by rw [wordOfMatch_length]; omega)
        simp only [signVal, ite_true]; omega
      have hj_eq : M₁.perm 0 = M₂.perm 0 := by
        have h1 := hfirst0 M₁
        have h2 := hfirst0 M₂
        rw [heq] at h1
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := h2.2 ((M₁.perm 0).1 + 1) (by omega) (by omega); omega
        · have := h1.2 ((M₂.perm 0).1 + 1) (by omega) (by omega); omega
      set j := M₁.perm 0
      have hj2 : M₂.perm 0 = j := hj_eq.symm
      have hj_fin : (0 : Fin (m' + 1)) < j := lt_of_le_of_ne (Fin.zero_le j) (M₁.fpf 0).symm
      have hj_pos : 0 < j.1 := hj_fin
      have hsub_eq : ∀ (M : NCMatch (m' + 1)) (hM0 : M.perm 0 = j),
          ∃ (ML : NCMatch (j.1 - 1)) (MR : NCMatch (m' - j.1)),
            (∀ x : Fin (j.1 - 1), (M.perm ⟨x.1 + 1, by omega⟩).1 = (ML.perm x).1 + 1) ∧
            (∀ x : Fin (m' - j.1), (M.perm ⟨j.1 + 1 + x.1, by omega⟩).1 = j.1 + 1 + (MR.perm x).1) ∧
            wordOfMatch ML = ((wordOfMatch M).drop 1).take (j.1 - 1) ∧
            wordOfMatch MR = (wordOfMatch M).drop (j.1 + 1) := by
        intro M hM0
        have hMj0 : M.perm j = 0 := by rw [← hM0, M.invol]
        have hleft_cl : ∀ x : Fin (j.1 - 1),
            0 < (M.perm ⟨x.1 + 1, by omega⟩).1 ∧ (M.perm ⟨x.1 + 1, by omega⟩).1 < j.1 := fun x => by
          have h := M.noncross 0 ⟨x.1 + 1, by omega⟩ (show (0 : Fin (m' + 1)).1 < x.1 + 1 by simp)
            (show x.1 + 1 < (M.perm 0).1 by rw [hM0]; omega)
          rw [hM0] at h; exact ⟨h.1, h.2⟩
        have hright_cl : ∀ x : Fin (m' - j.1), j.1 < (M.perm ⟨j.1 + 1 + x.1, by omega⟩).1 := by
          intro x; by_contra hle
          have hne_j : M.perm ⟨j.1 + 1 + x.1, by omega⟩ ≠ j := by
            intro h; have := congrArg M.perm h; rw [M.invol, hMj0] at this
            have := congrArg Fin.val this; dsimp only at this; omega
          have hne_0 : M.perm ⟨j.1 + 1 + x.1, by omega⟩ ≠ 0 := by
            intro h; have := congrArg M.perm h; rw [M.invol, hM0] at this
            have := congrArg Fin.val this; dsimp only at this; omega
          rcases M.noncross 0 (M.perm ⟨j.1 + 1 + x.1, by omega⟩)
            (show (0 : Fin (m' + 1)).1 < (M.perm ⟨j.1 + 1 + x.1, by omega⟩).1 by
              simp only [Fin.val_zero]
              have : (M.perm ⟨j.1 + 1 + x.1, by omega⟩).1 ≠ 0 := fun h => hne_0 (Fin.ext h); omega)
            (show (M.perm ⟨j.1 + 1 + x.1, by omega⟩).1 < (M.perm 0).1 by
              rw [hM0]; have : (M.perm ⟨j.1 + 1 + x.1, by omega⟩).1 ≠ j.1 := fun h => hne_j (Fin.ext h); omega)
            with ⟨_, hnc2⟩
          rw [M.invol, hM0] at hnc2; change j.1 + 1 + x.1 < j.1 at hnc2; omega
        let ML_fn : Fin (j.1 - 1) → Fin (j.1 - 1) :=
          fun x => ⟨(M.perm ⟨x.1 + 1, by omega⟩).1 - 1, by have := hleft_cl x; omega⟩
        have hML_inv : ∀ x, ML_fn (ML_fn x) = x := by
          intro x; ext; dsimp only [ML_fn]; have hcl := hleft_cl x
          have hidx : (⟨(M.perm ⟨x.1 + 1, by omega⟩).1 - 1 + 1, by omega⟩ : Fin (m' + 1)) =
              M.perm ⟨x.1 + 1, by omega⟩ := by ext; dsimp only; omega
          rw [hidx, M.invol]; dsimp only; omega
        let MR_fn : Fin (m' - j.1) → Fin (m' - j.1) :=
          fun x => ⟨(M.perm ⟨j.1 + 1 + x.1, by omega⟩).1 - (j.1 + 1), by
            have := hright_cl x; have := (M.perm ⟨j.1 + 1 + x.1, by omega⟩).2; omega⟩
        have hMR_inv : ∀ x, MR_fn (MR_fn x) = x := by
          intro x; ext; dsimp only [MR_fn]; have hcl := hright_cl x
          have hidx : (⟨j.1 + 1 + ((M.perm ⟨j.1 + 1 + x.1, by omega⟩).1 - (j.1 + 1)), by omega⟩ : Fin (m' + 1)) =
              M.perm ⟨j.1 + 1 + x.1, by omega⟩ := by ext; dsimp only; omega
          rw [hidx, M.invol]; dsimp only; omega
        refine ⟨⟨⟨ML_fn, ML_fn, hML_inv, hML_inv⟩, by apply Equiv.Perm.ext; intro x; exact hML_inv x,
          fun x h => by
            have hcl := hleft_cl x; have hv := congrArg Fin.val h; simp only [Equiv.coe_fn_mk, ML_fn] at hv
            exact M.fpf ⟨x.1 + 1, by omega⟩ (Fin.ext (by dsimp only; omega)),
          fun x y hxy hyMx => by
            have hclx := hleft_cl x; have hcly := hleft_cl y
            rcases M.noncross ⟨x.1 + 1, by omega⟩ ⟨y.1 + 1, by omega⟩
              (show x.1 + 1 < y.1 + 1 by change x.1 < y.1 at hxy; omega)
              (show y.1 + 1 < (M.perm ⟨x.1 + 1, by omega⟩).1 by change y.1 < (M.perm _).1 - 1 at hyMx; omega)
              with ⟨hnc1, hnc2⟩
            change x.1 + 1 < (M.perm ⟨y.1 + 1, by omega⟩).1 at hnc1
            change (M.perm ⟨y.1 + 1, by omega⟩).1 < (M.perm ⟨x.1 + 1, by omega⟩).1 at hnc2
            exact ⟨show x.1 < (M.perm ⟨y.1 + 1, by omega⟩).1 - 1 by omega,
                   show (M.perm ⟨y.1 + 1, by omega⟩).1 - 1 < (M.perm ⟨x.1 + 1, by omega⟩).1 - 1 by omega⟩⟩,
          ⟨⟨MR_fn, MR_fn, hMR_inv, hMR_inv⟩, by apply Equiv.Perm.ext; intro x; exact hMR_inv x,
          fun x h => by
            have hcl := hright_cl x; have hv := congrArg Fin.val h; simp only [Equiv.coe_fn_mk, MR_fn] at hv
            exact M.fpf ⟨j.1 + 1 + x.1, by omega⟩ (Fin.ext (by dsimp only; omega)),
          fun x y hxy hyMx => by
            have hclx := hright_cl x; have hcly := hright_cl y
            rcases M.noncross ⟨j.1 + 1 + x.1, by omega⟩ ⟨j.1 + 1 + y.1, by omega⟩
              (show j.1 + 1 + x.1 < j.1 + 1 + y.1 by change x.1 < y.1 at hxy; omega)
              (show j.1 + 1 + y.1 < (M.perm ⟨j.1 + 1 + x.1, by omega⟩).1 by
                change y.1 < (M.perm _).1 - (j.1 + 1) at hyMx; omega)
              with ⟨hnc1, hnc2⟩
            change j.1 + 1 + x.1 < (M.perm ⟨j.1 + 1 + y.1, by omega⟩).1 at hnc1
            change (M.perm ⟨j.1 + 1 + y.1, by omega⟩).1 < (M.perm ⟨j.1 + 1 + x.1, by omega⟩).1 at hnc2
            exact ⟨show x.1 < (M.perm ⟨j.1 + 1 + y.1, by omega⟩).1 - (j.1 + 1) by omega,
                   show (M.perm ⟨j.1 + 1 + y.1, by omega⟩).1 - (j.1 + 1) <
                       (M.perm ⟨j.1 + 1 + x.1, by omega⟩).1 - (j.1 + 1) by omega⟩⟩,
          fun x => by dsimp only [Equiv.coe_fn_mk, ML_fn]; have := hleft_cl x; omega,
          fun x => by dsimp only [Equiv.coe_fn_mk, MR_fn]; have := hright_cl x; omega, ?_, ?_⟩
        · apply List.ext_getElem
          · simp [wordOfMatch_length]
          · intro k hk1 hk2
            rw [wordOfMatch_length] at hk1
            rw [wordOfMatch_getElem _ hk1, List.getElem_take, List.getElem_drop,
                wordOfMatch_getElem M (by omega)]
            have hcl := hleft_cl ⟨k, hk1⟩
            simp only [Equiv.coe_fn_mk, ML_fn, Fin.lt_def, Nat.add_comm 1 k]
            by_cases hlt : k + 1 < (M.perm ⟨k + 1, by omega⟩).1
            · simp [hlt, show k < (M.perm ⟨k + 1, by omega⟩).1 - 1 by omega]
            · simp [hlt, show ¬ k < (M.perm ⟨k + 1, by omega⟩).1 - 1 by omega]
        · apply List.ext_getElem
          · simp [wordOfMatch_length]
          · intro k hk1 hk2
            rw [wordOfMatch_length] at hk1
            rw [wordOfMatch_getElem _ hk1, List.getElem_drop, wordOfMatch_getElem M (by omega)]
            have hcl := hright_cl ⟨k, hk1⟩
            simp only [Equiv.coe_fn_mk, MR_fn, Fin.lt_def]
            by_cases hlt : j.1 + 1 + k < (M.perm ⟨j.1 + 1 + k, by omega⟩).1
            · simp [hlt, show k < (M.perm ⟨j.1 + 1 + k, by omega⟩).1 - (j.1 + 1) by omega]
            · simp [hlt, show ¬ k < (M.perm ⟨j.1 + 1 + k, by omega⟩).1 - (j.1 + 1) by omega]
      obtain ⟨ML1, MR1, hL1, hR1, hwL1, hwR1⟩ := hsub_eq M₁ rfl
      obtain ⟨ML2, MR2, hL2, hR2, hwL2, hwR2⟩ := hsub_eq M₂ hj2
      have hML_eq : ML1 = ML2 := ih (j.1 - 1) (by omega) (by rw [hwL1, hwL2, heq])
      have hMR_eq : MR1 = MR2 := ih (m' - j.1) (by omega) (by rw [hwR1, hwR2, heq])
      apply NCMatch.ext_perm; ext x
      by_cases hx0 : x.1 = 0
      · have : x = 0 := Fin.ext hx0; subst this; exact congrArg Fin.val hj_eq
      · by_cases hxlt : x.1 < j.1
        · have hx_eq : x = ⟨(x.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hx_eq, hL1 ⟨x.1 - 1, by omega⟩, hL2 ⟨x.1 - 1, by omega⟩, hML_eq]
        · by_cases hxj : x.1 = j.1
          · have hx_eq : x = j := Fin.ext hxj; subst hx_eq
            have h1 : M₁.perm j = 0 := M₁.invol 0
            have h2 : M₂.perm j = 0 := by rw [← hj2]; exact M₂.invol 0
            rw [h1, h2]
          · have hx_eq : x = ⟨j.1 + 1 + (x.1 - (j.1 + 1)), by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hx_eq, hR1 ⟨x.1 - (j.1 + 1), by omega⟩, hR2 ⟨x.1 - (j.1 + 1), by omega⟩, hMR_eq]

lemma matchOfDyck_wordOfMatch {m : ℕ} (M : NCMatch m) :
    matchOfDyck (wordOfMatch M) (wordOfMatch_length M) (isDyck_wordOfMatch M) = M :=
  wordOfMatch_injective (wordOfMatch_matchOfDyck (wordOfMatch M) (wordOfMatch_length M) (isDyck_wordOfMatch M))

/-- One-step cyclic rotation of an `NCMatch m` (`m ≥ 1`): `(rotMatchOne M).perm x = M.perm (x + 1) - 1`. -/
def rotMatchOne {m : ℕ} [NeZero m] (M : NCMatch m) : NCMatch m where
  perm := Equiv.subRight (1 : Fin m) * M.perm * (Equiv.subRight (1 : Fin m))⁻¹
  sq_one := by
    apply Equiv.Perm.ext; intro x
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.Perm.inv_def,
      Equiv.subRight_apply, Equiv.subRight_symm_apply, sub_add_cancel]
    have := M.invol (x + 1)
    rw [this, add_sub_cancel_right]
  fpf := fun x h => by
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.subRight_apply, Equiv.subRight_symm_apply] at h
    have := congrArg (· + (1 : Fin m)) h
    simp only [sub_add_cancel] at this
    exact M.fpf (x + 1) this
  noncross := by
    intro x y hxy hyMx
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
    by_cases hm1eq : m = 1
    · exfalso; have := x.2; have := y.2; omega
    have hm2 : 2 ≤ m := by omega
    have hval1 : ((1 : Fin m) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt hm2]
    have hadd1 : ∀ z : Fin m, z.1 < m - 1 → (z + 1).1 = z.1 + 1 := fun z hz => by
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : z.1 + 1 < m)]
    have hsub1 : ∀ z : Fin m, 0 < z.1 → (z - 1).1 = z.1 - 1 := fun z hz => by
      have h1 : (z - 1) + 1 = z := sub_add_cancel z 1
      by_cases hzm : (z - 1).1 < m - 1
      · have := hadd1 (z - 1) hzm; rw [h1] at this; omega
      · have hlast : (z - 1).1 = m - 1 := by omega
        have hzero : ((z - 1) + 1).1 = 0 := by
          rw [Fin.val_add, hlast, hval1, show m - 1 + 1 = m by omega, Nat.mod_self]
        rw [h1] at hzero; omega
    have hsub1_zero : ((0 : Fin m) - 1).1 = m - 1 := by
      have h := congrArg Fin.val (sub_add_cancel (0 : Fin m) 1)
      simp only [Fin.val_add, hval1, Fin.val_zero] at h
      have hlt := ((0 : Fin m) - 1).2
      by_cases hlt1 : ((0 : Fin m) - 1).1 + 1 < m
      · rw [Nat.mod_eq_of_lt hlt1] at h; omega
      · omega
    have hMx : (Equiv.subRight (1 : Fin m) * M.perm * (Equiv.subRight (1 : Fin m))⁻¹) x = M.perm (x + 1) - 1 := by
      simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    have hMy : (Equiv.subRight (1 : Fin m) * M.perm * (Equiv.subRight (1 : Fin m))⁻¹) y = M.perm (y + 1) - 1 := by
      simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    rw [hMx] at hyMx ⊢; rw [hMy]
    have hx_lt_m1 : x.1 < m - 1 := by change x.1 < y.1 at hxy; have := (M.perm (x + 1) - 1).2; change y.1 < _ at hyMx; omega
    have hy_lt_m1 : y.1 < m - 1 := by have := (M.perm (x + 1) - 1).2; change y.1 < _ at hyMx; omega
    have ha_val : (x + 1).1 = x.1 + 1 := hadd1 x hx_lt_m1
    have hb_val : (y + 1).1 = y.1 + 1 := hadd1 y hy_lt_m1
    by_cases hMx0 : M.perm (x + 1) = 0
    · have hM0 : M.perm 0 = x + 1 := by rw [← hMx0, M.invol]
      have hMy_ne0 : M.perm (y + 1) ≠ 0 := by
        intro h; have := M.perm.injective (h.trans hMx0.symm)
        have hv := congrArg Fin.val this; rw [ha_val, hb_val] at hv; change x.1 < y.1 at hxy; omega
      have hMy_pos : 0 < (M.perm (y + 1)).1 := Nat.pos_of_ne_zero (fun h => hMy_ne0 (Fin.ext h))
      have hMy_gt : (x + 1).1 < (M.perm (y + 1)).1 := by
        by_contra hle
        have hne : M.perm (y + 1) ≠ x + 1 := by
          intro h; have := M.perm.injective (h.trans hM0.symm)
          have hv := congrArg Fin.val this; rw [hb_val] at hv; simp at hv
        have hlt : M.perm (y + 1) < M.perm 0 := by
          rw [hM0]; change (M.perm (y + 1)).1 < (x + 1).1
          have : (M.perm (y + 1)).1 ≠ (x + 1).1 := fun h => hne (Fin.ext h)
          omega
        rcases M.noncross 0 (M.perm (y + 1)) hMy_pos hlt with ⟨_, hnc2⟩
        rw [M.invol, hM0] at hnc2
        change (y + 1).1 < (x + 1).1 at hnc2
        rw [ha_val, hb_val] at hnc2; change x.1 < y.1 at hxy; omega
      have hs := hsub1 (M.perm (y + 1)) hMy_pos
      have hs0 := hsub1_zero
      rw [hMx0]
      change x.1 < (M.perm (y + 1) - 1).1 ∧ (M.perm (y + 1) - 1).1 < ((0 : Fin m) - 1).1
      have hltm := (M.perm (y + 1)).2
      omega
    · have hMx_pos : 0 < (M.perm (x + 1)).1 := Nat.pos_of_ne_zero (fun h => hMx0 (Fin.ext h))
      have hsx := hsub1 (M.perm (x + 1)) hMx_pos
      rcases M.noncross (x + 1) (y + 1)
        (show (x + 1).1 < (y + 1).1 by rw [ha_val, hb_val]; change x.1 < y.1 at hxy; omega)
        (show (y + 1).1 < (M.perm (x + 1)).1 by rw [hb_val]; change y.1 < (M.perm (x + 1) - 1).1 at hyMx; omega)
        with ⟨hnc1, hnc2⟩
      change (x + 1).1 < (M.perm (y + 1)).1 at hnc1
      change (M.perm (y + 1)).1 < (M.perm (x + 1)).1 at hnc2
      have hMy_pos : 0 < (M.perm (y + 1)).1 := by omega
      have hsy := hsub1 (M.perm (y + 1)) hMy_pos
      change x.1 < (M.perm (y + 1) - 1).1 ∧ (M.perm (y + 1) - 1).1 < (M.perm (x + 1) - 1).1
      omega

/-- Iterate `rotMatchOne` `k` times: `(rotMatchNat k M).perm x = M.perm (x + finOfNat m k) - finOfNat m k`. -/
def rotMatchNat {m : ℕ} [NeZero m] : ℕ → NCMatch m → NCMatch m
  | 0, M => M
  | k + 1, M => rotMatchOne (rotMatchNat k M)

lemma rotMatchNat_perm {m : ℕ} [NeZero m] (k : ℕ) (M : NCMatch m) (x : Fin m) :
    (rotMatchNat k M).perm x = M.perm (x + finOfNat m k) - finOfNat m k := by
  induction k generalizing x with
  | zero =>
    have h0 : finOfNat m 0 = 0 := by ext; simp [finOfNat]
    simp [rotMatchNat, h0]
  | succ k ih =>
    have hstep : (rotMatchNat (k + 1) M).perm x = (rotMatchNat k M).perm (x + 1) - 1 := by
      simp [rotMatchNat, rotMatchOne, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    rw [hstep, ih (x + 1)]
    have h1 : finOfNat m 1 = 1 := by
      ext; simp [finOfNat]
    rw [finOfNat_add, h1]
    abel_nf

/-- Cyclic rotation bijection `rotDyck k : dyckWords b → dyckWords b`! -/
noncomputable def rotDyck {b : ℕ} (hb : 1 ≤ b) (k : ℕ) (w : List Bool) : List Bool :=
  if h : w.length = 2 * b ∧ isDyck w then
    haveI : NeZero (2 * b) := ⟨by omega⟩
    wordOfMatch (rotMatchNat k (matchOfDyck w h.1 h.2))
  else w

lemma rotDyck_mem {b : ℕ} (hb : 1 ≤ b) (k : ℕ) {w : List Bool} (hw : w ∈ dyckWords b) :
    rotDyck hb k w ∈ dyckWords b := by
  have h := mem_dyckWords_iff.mp hw
  unfold rotDyck
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact mem_dyckWords_iff.mpr ⟨wordOfMatch_length _, isDyck_wordOfMatch _⟩

lemma rotDyck_match {b : ℕ} (hb : 1 ≤ b) (k : ℕ) {w : List Bool} (hw : w ∈ dyckWords b) :
    haveI : NeZero (2 * b) := ⟨by omega⟩
    let h := mem_dyckWords_iff.mp hw
    let h' := mem_dyckWords_iff.mp (rotDyck_mem hb k hw)
    (matchOfDyck (rotDyck hb k w) h'.1 h'.2).perm = (rotMatchNat k (matchOfDyck w h.1 h.2)).perm := by
  have : NeZero (2 * b) := ⟨by omega⟩
  have h := mem_dyckWords_iff.mp hw
  have h' := mem_dyckWords_iff.mp (rotDyck_mem hb k hw)
  have hdef : rotDyck hb k w = wordOfMatch (rotMatchNat k (matchOfDyck w h.1 h.2)) := by
    unfold rotDyck; rw [dite_eq_left_of_eq_true (eq_true h)]
  have hM := matchOfDyck_wordOfMatch (rotMatchNat k (matchOfDyck w h.1 h.2))
  exact congrArg NCMatch.perm ((matchOfDyck_congr h'.1 _ h'.2 _ hdef).trans hM)

lemma rotDyck_injOn {b : ℕ} (hb : 1 ≤ b) (k : ℕ) :
    Set.InjOn (rotDyck hb k) (dyckWords b : Set (List Bool)) := by
  have : NeZero (2 * b) := ⟨by omega⟩
  intro w₁ hw₁ w₂ hw₂ heq
  have h1 := mem_dyckWords_iff.mp hw₁
  have h2 := mem_dyckWords_iff.mp hw₂
  have hm1 := rotDyck_match hb k hw₁
  have hm2 := rotDyck_match hb k hw₂
  have hM_eq : (rotMatchNat k (matchOfDyck w₁ h1.1 h1.2)).perm =
      (rotMatchNat k (matchOfDyck w₂ h2.1 h2.2)).perm := by
    rw [← hm1, ← hm2]
    exact congrArg NCMatch.perm (matchOfDyck_congr _ _ _ _ heq)
  have hM0_eq : matchOfDyck w₁ h1.1 h1.2 = matchOfDyck w₂ h2.1 h2.2 := by
    apply NCMatch.ext_perm; apply Equiv.Perm.ext; intro x
    have h := congrArg (fun p : Equiv.Perm (Fin (2 * b)) => p (x - finOfNat (2 * b) k)) hM_eq
    rw [rotMatchNat_perm, rotMatchNat_perm, sub_add_cancel] at h
    exact sub_left_inj.mp h
  rw [← wordOfMatch_matchOfDyck w₁ h1.1 h1.2, ← wordOfMatch_matchOfDyck w₂ h2.1 h2.2, hM0_eq]

/-- **Crucial local matching lemma:**
If a negative-sum circular word `w : CircWord N` contains a Dyck word `u` of length `L < N`
starting at position `0` (i.e. `(circToList w).take L = u`), then for EVERY `i : Fin L`,
`circMatch w ⟨i.1, _⟩ = ⟨((matchOfDyck u rfl hu).perm i).1, _⟩`! -/
lemma circMatch_dyck_prefix {N L : ℕ} [NeZero N] {w : CircWord N} (hneg : circSum w < 0)
    (hLN : L < N) {u : List Bool} (hu_len : u.length = L) (hu : isDyck u)
    (hpref : (circToList w).take L = u) (i : Fin L) :
    circMatch w ⟨i.1, by omega⟩ = ⟨((matchOfDyck u hu_len hu).perm i).1, by omega⟩ := by
  -- Both `w` and `w0 := rot 1 (listToCirc (false :: u))` agree on `[0, L - 1]` AND every opening in `u`
  -- returns to height 0 strictly inside `[0, L - 1]`!
  have hw_eq : ∀ j : Fin L, w ⟨j.1, by omega⟩ = u[j.1]'(by omega) := by
    intro j
    have h := congrArg (fun l => l[j.1]?) hpref
    have h1 : ((circToList w).take L)[j.1]? = some (w ⟨j.1, by omega⟩) := by
      rw [List.getElem?_take_of_lt j.2]; simp [circToList, show j.1 < N by omega]
    have h2 : u[j.1]? = some (u[j.1]'(by omega)) := List.getElem?_eq_getElem (by omega)
    rw [h1, h2] at h; exact Option.some.inj h
  have hwalk_eq : ∀ (a t : ℕ) (_hat : a + t ≤ L),
      circWalk w ⟨a, by omega⟩ t = wordSum ((u.drop a).take t) := by
    intro a t hat
    have hadd := circWalk_add w 0 a t
    rw [zero_add, show finOfNat N a = ⟨a, by omega⟩ from by ext; simp [finOfNat_val, Nat.mod_eq_of_lt (by omega : a < N)]] at hadd
    rw [circWalk_eq_wordSum_take w (by omega), circWalk_eq_wordSum_take w (by omega)] at hadd
    have hta : (circToList w).take a = u.take a := by
      rw [← hpref, List.take_take, Nat.min_eq_left (by omega)]
    have htat : (circToList w).take (a + t) = u.take (a + t) := by
      rw [← hpref, List.take_take, Nat.min_eq_left hat]
    rw [hta, htat] at hadd
    have hsplit : u.take (a + t) = u.take a ++ (u.drop a).take t := by
      rw [← List.take_append_drop a (u.take (a + t)), List.take_take, Nat.min_eq_left (by omega)]
      congr 1
      apply List.ext_getElem
      · simp; omega
      · intro k hk1 hk2; simp
    rw [hsplit, wordSum_append] at hadd
    omega
  set w0 : CircWord (L + 1) := listToCirc (false :: u) (by simp [hu_len])
  have hw0_sum : circSum w0 = -1 := by
    rw [← wordSum_circToList, circToList_listToCirc, wordSum_cons, hu.2]; simp [signVal]
  have hw0_neg : circSum w0 < 0 := by omega
  set v := rot 1 w0
  have hv_neg : circSum v < 0 := by rw [circSum_rot]; exact hw0_neg
  have hv_eq : ∀ j : Fin L, v ⟨j.1, by omega⟩ = u[j.1]'(by omega) := by
    intro j
    have h1 : (⟨j.1, by omega⟩ : Fin (L + 1)) + 1 = j.succ := by
      ext; simp only [Fin.val_add, Fin.val_one', Fin.val_succ]
      by_cases hL0 : L = 0
      · subst hL0; exact (Nat.not_lt_zero _ j.2).elim
      · rw [Nat.mod_eq_of_lt (by omega : 1 < L + 1), Nat.mod_eq_of_lt (by omega : j.1 + 1 < L + 1)]
    simp only [v, rot, h1, w0, listToCirc, Fin.val_succ, List.getElem_cons_succ]
  have hv_walk : ∀ (a t : ℕ) (_hat : a + t ≤ L),
      circWalk v ⟨a, by omega⟩ t = wordSum ((u.drop a).take t) := by
    intro a t hat
    have hadd := circWalk_add v 0 a t
    rw [zero_add, show finOfNat (L + 1) a = ⟨a, by omega⟩ from by ext; simp [finOfNat_val, Nat.mod_eq_of_lt (by omega : a < L + 1)]] at hadd
    rw [circWalk_eq_wordSum_take v (by omega), circWalk_eq_wordSum_take v (by omega)] at hadd
    have hpref_v : (circToList v).take L = u := by
      apply List.ext_getElem
      · simp [circToList_length, hu_len]
      · intro k hk1 hk2
        simp only [List.getElem_take, circToList, List.getElem_ofFn]
        exact hv_eq ⟨k, by omega⟩
    have hta : (circToList v).take a = u.take a := by rw [← hpref_v, List.take_take, Nat.min_eq_left (by omega)]
    have htat : (circToList v).take (a + t) = u.take (a + t) := by rw [← hpref_v, List.take_take, Nat.min_eq_left hat]
    rw [hta, htat] at hadd
    have hsplit : u.take (a + t) = u.take a ++ (u.drop a).take t := by
      rw [← List.take_append_drop a (u.take (a + t)), List.take_take, Nat.min_eq_left (by omega)]
      congr 1; apply List.ext_getElem
      · simp; omega
      · intro k hk1 hk2; simp
    rw [hsplit, wordSum_append] at hadd; omega
  have hv_min : endsAtMin (circToList v) := by
    intro t ht; rw [circToList_length] at ht
    rw [wordSum_circToList, ← circWalk_eq_wordSum_take v ht, show circSum v = -1 by rw [circSum_rot, hw0_sum]]
    by_cases hlt : t ≤ L
    · have h1 := hv_walk 0 t (by omega)
      simp only [List.drop_zero] at h1
      have h0 : (⟨0, by omega⟩ : Fin (L + 1)) = 0 := rfl
      rw [h0] at h1; rw [h1]; have := hu.1 t (by omega); omega
    · have : t = L + 1 := by omega
      subst this; rw [circWalk_full, show circSum v = -1 by rw [circSum_rot, hw0_sum]]
  have hopen_eq : ∀ a : Fin L, u[a.1]'(by omega) = true →
      firstReturnDist w ⟨a.1, by omega⟩ = firstReturnDist v ⟨a.1, by omega⟩ ∧
      a.1 + firstReturnDist v ⟨a.1, by omega⟩ < L := by
    intro a ha
    have hva : v ⟨a.1, by omega⟩ = true := (hv_eq a).trans ha
    have hwa : w ⟨a.1, by omega⟩ = true := (hw_eq a).trans ha
    have hv_sp := endsAtMin_firstReturn_no_wrap hv_neg hv_min hva
    dsimp only at hv_sp
    have hv_fsp := firstReturnDist_spec hv_neg hva
    have hlt_L : a.1 + firstReturnDist v ⟨a.1, by omega⟩ < L := by
      by_contra hge
      have heq_L : a.1 + firstReturnDist v ⟨a.1, by omega⟩ = L := by omega
      have hH := hv_sp.2.1
      rw [heq_L, circWalk_full, show circSum v = -1 by rw [circSum_rot, hw0_sum]] at hH
      have h1 := hv_walk 0 a.1 (by omega)
      simp only [List.drop_zero] at h1
      have h0 : (⟨0, by omega⟩ : Fin (L + 1)) = 0 := rfl
      rw [h0] at h1; rw [h1] at hH
      have := hu.1 a.1 (by omega); omega
    refine ⟨?_, hlt_L⟩
    have hw_fsp := firstReturnDist_spec hneg hwa
    apply le_antisymm
    · classical
      have hex := exists_firstReturn hneg hwa
      have hval : firstReturnDist w ⟨a.1, by omega⟩ = Nat.find hex := by
        unfold firstReturnDist; simp only [hex, dite_true]
      rw [hval]
      refine Nat.find_min' hex ⟨hv_fsp.1, by omega, ?_⟩
      rw [hwalk_eq a.1 (firstReturnDist v ⟨a.1, by omega⟩ + 1) (by omega),
          ← hv_walk a.1 (firstReturnDist v ⟨a.1, by omega⟩ + 1) (by omega)]
      exact hv_fsp.2.2.1
    · by_contra hgt
      have hlt : firstReturnDist w ⟨a.1, by omega⟩ < firstReturnDist v ⟨a.1, by omega⟩ := by omega
      have hpos := hv_fsp.2.2.2 (firstReturnDist w ⟨a.1, by omega⟩ + 1) (by omega) (by omega)
      rw [hv_walk a.1 (firstReturnDist w ⟨a.1, by omega⟩ + 1) (by omega),
          ← hwalk_eq a.1 (firstReturnDist w ⟨a.1, by omega⟩ + 1) (by omega),
          hw_fsp.2.2.1] at hpos
      omega
  have hpartner_val : ∀ a : Fin L, u[a.1]'(by omega) = true →
      partnerOpen w ⟨a.1, by omega⟩ = ⟨((matchOfDyck u hu_len hu).perm a).1, by omega⟩ := by
    intro a ha
    obtain ⟨hd_eq, hlt_L⟩ := hopen_eq a ha
    have hva : v ⟨a.1, by omega⟩ = true := (hv_eq a).trans ha
    have hM : ((matchOfDyck u hu_len hu).perm a).1 = (circMatch v ⟨a.1, by omega⟩).1 := by
      have hrot := circMatch_rot 1 w0 ⟨a.1, by omega⟩
      have hcast : (⟨a.1, by omega⟩ : Fin (L + 1)) + 1 = a.succ := by
        ext; simp only [Fin.val_add, Fin.val_one', Fin.val_succ]
        by_cases hL0 : L = 0
        · subst hL0; exact (Nat.not_lt_zero _ a.2).elim
        · rw [Nat.mod_eq_of_lt (by omega : 1 < L + 1), Nat.mod_eq_of_lt (by omega : a.1 + 1 < L + 1)]
      rw [hcast] at hrot
      have hsucc : ((matchOfDyck u hu_len hu).perm a).succ = circMatch w0 a.succ := by
        unfold matchOfDyck; dsimp only [Equiv.coe_fn_mk]; exact Fin.succ_pred _ _
      have hcast2 : (⟨((matchOfDyck u hu_len hu).perm a).1, by omega⟩ : Fin (L + 1)) + 1 =
          ((matchOfDyck u hu_len hu).perm a).succ := by
        ext; simp only [Fin.val_add, Fin.val_one', Fin.val_succ]
        by_cases hL0 : L = 0
        · subst hL0; exact (Nat.not_lt_zero _ a.2).elim
        · rw [Nat.mod_eq_of_lt (by omega : 1 < L + 1), Nat.mod_eq_of_lt (by omega)]
      rw [← hsucc, ← hcast2, add_sub_cancel_right] at hrot
      exact (congrArg Fin.val hrot).symm
    have hcm_v : circMatch v ⟨a.1, by omega⟩ = partnerOpen v ⟨a.1, by omega⟩ := by
      unfold circMatch; simp only [hv_neg, dite_true, Equiv.coe_fn_mk, hva, ite_true]
    ext
    rw [hM, hcm_v]
    simp only [partnerOpen, Fin.val_add, finOfNat_val, hd_eq]
    rw [Nat.mod_eq_of_lt (by omega : firstReturnDist v _ < N),
        Nat.mod_eq_of_lt (by omega : firstReturnDist v _ < L + 1),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  cases hui : u[i.1]'(by omega)
  · set a := (matchOfDyck u hu_len hu).perm i
    have hua : u[a.1]'(by omega) = true := by
      have hwm := wordOfMatch_matchOfDyck u hu_len hu
      have h1 := congrArg (fun l => l[a.1]?) hwm
      have hL1 : (wordOfMatch (matchOfDyck u hu_len hu))[a.1]? =
          some (decide (a < (matchOfDyck u hu_len hu).perm a)) := by
        rw [List.getElem?_eq_getElem (by rw [wordOfMatch_length]; exact a.2), wordOfMatch_getElem]
      have hR1 : u[a.1]? = some (u[a.1]'(by omega)) := List.getElem?_eq_getElem (by omega)
      rw [hL1, hR1] at h1
      have hlt : a < i := by
        have h2 := congrArg (fun l => l[i.1]?) hwm
        have hL2 : (wordOfMatch (matchOfDyck u hu_len hu))[i.1]? = some (decide (i < a)) := by
          rw [List.getElem?_eq_getElem (by rw [wordOfMatch_length]; exact i.2), wordOfMatch_getElem]
        have hR2 : u[i.1]? = some false := by rw [List.getElem?_eq_getElem (by omega), hui]
        rw [hL2, hR2] at h2
        have hnot : ¬ i < a := by simpa using Option.some.inj h2
        exact lt_of_le_of_ne (not_lt.mp hnot) ((matchOfDyck u hu_len hu).fpf i)
      have ha_inv : (matchOfDyck u hu_len hu).perm a = i := (matchOfDyck u hu_len hu).invol i
      rw [ha_inv] at h1
      simpa [hlt] using (Option.some.inj h1).symm
    have hp : partnerOpen w ⟨a.1, by omega⟩ = ⟨i.1, by omega⟩ := by
      have hp0 := hpartner_val a hua
      apply Fin.ext
      have := congrArg Fin.val hp0
      dsimp only at this
      rw [(matchOfDyck u hu_len hu).invol i] at this
      exact this
    have hcm_a : circMatch w ⟨a.1, by omega⟩ = ⟨i.1, by omega⟩ := by
      unfold circMatch
      simp only [hneg, dite_true, Equiv.coe_fn_mk, (hw_eq a).trans hua, ite_true]
      exact hp
    have := congrArg (circMatch w) hcm_a
    have hsq : circMatch w (circMatch w ⟨a.1, by omega⟩) = ⟨a.1, by omega⟩ := by
      change (circMatch w * circMatch w) _ = _; rw [circMatch_sq_one]; rfl
    rw [hsq] at this; exact this.symm
  · -- `u[i] = true`: direct from `hpartner_val`!
    unfold circMatch
    simp only [hneg, dite_true, Equiv.coe_fn_mk, (hw_eq i).trans hui, ite_true]
    exact hpartner_val i hui

-- ============================================================================
-- 2. Rooted Reduction, Giant-Gap Assembly, and Bounded-Case Disjointness (§4.1)
-- ============================================================================

/-- Probability under `ℙ_{N, r}` that `throughPaths > h` (`0` if `negPairsWithR N r` is empty). -/
noncomputable def annulusProbGt (N r h : ℕ) : ℝ :=
  if hN : N = 0 then 0
  else
    haveI : NeZero N := ⟨hN⟩
    if (negPairsWithR N r).card = 0 then 0
    else
      ((negPairsWithR N r).card : ℝ)⁻¹ *
        (((negPairsWithR N r).filter (fun p => h < throughPaths p.1 p.2)).card : ℝ)

/-- Rooted negative-sum circular lower words of length `N` with sum `-r` and a port at `0`. -/
noncomputable def rootedLower (N r : ℕ) [NeZero N] : Finset (CircWord N) := by
  classical
  exact (Finset.univ : Finset (CircWord N)).filter (fun w => circSum w = -(r : ℤ) ∧ circMatch w 0 = 0)

/-- Negative-sum circular upper words of length `N`. -/
def negUpper (N : ℕ) : Finset (CircWord N) :=
  (Finset.univ : Finset (CircWord N)).filter (fun w => circSum w < 0)

/-- Exact cyclic port-rooting identity: `annulusProbGt` equals the rooted fraction! -/
theorem annulusProbGt_eq_rooted {N r : ℕ} [NeZero N] (hr1 : 1 ≤ r) (hrN : r ≤ N)
    (hpar : (N + r) % 2 = 0) (h : ℕ) :
    annulusProbGt N r h =
      (((rootedLower N r).card : ℝ) * ((negUpper N).card : ℝ))⁻¹ *
        ((((rootedLower N r ×ˢ negUpper N).filter (fun p => h < throughPaths p.1 p.2)).card : ℝ)) := by
  classical
  have hN0 : N ≠ 0 := NeZero.ne N
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
  set B := (negPairsWithR N r).filter (fun p => h < throughPaths p.1 p.2)
  set B₀ := (rootedLower N r ×ˢ negUpper N).filter (fun p => h < throughPaths p.1 p.2)
  -- Double-count `(p, i)` with `p ∈ B` and `circMatch p.1 i = i`!
  have hB_rel : r * B.card = N * B₀.card := by
    have hcomm : ∑ i : Fin N, (B.filter (fun p => circMatch p.1 i = i)).card =
        ∑ p ∈ B, ((Finset.univ : Finset (Fin N)).filter (fun i => circMatch p.1 i = i)).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    have hrhs : (∑ p ∈ B, ((Finset.univ : Finset (Fin N)).filter (fun i => circMatch p.1 i = i)).card) =
        r * B.card := by
      calc ∑ p ∈ B, ((Finset.univ : Finset (Fin N)).filter (fun i => circMatch p.1 i = i)).card
          = ∑ _p ∈ B, r := Finset.sum_congr rfl (fun p hp => by
              have hsum : circSum p.1 = -(r : ℤ) := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
              have hneg : circSum p.1 < 0 := by omega
              rw [card_ports_eq hneg, hsum]; omega)
        _ = B.card * r := by rw [Finset.sum_const, smul_eq_mul]
        _ = r * B.card := mul_comm _ _
    have hrot_i : ∀ i : Fin N, (B.filter (fun p => circMatch p.1 i = i)).card = B₀.card := by
      intro i
      refine Finset.card_bij (fun p _ => (rot i p.1, rot i p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [B, B₀, negPairsWithR, rootedLower, negUpper, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and] at hp ⊢
        refine ⟨⟨⟨by rw [circSum_rot, hp.1.1.1], by rw [circMatch_rot, zero_add, hp.2, sub_self]⟩,
                 by rw [circSum_rot]; exact hp.1.1.2⟩,
                by rw [throughPaths_rot]; exact hp.1.2⟩
      · intro p₁ _ p₂ _ heq
        have h1 := congrArg (rot (-i)) (Prod.mk.inj heq).1
        have h2 := congrArg (rot (-i)) (Prod.mk.inj heq).2
        rw [rot_add, rot_add, neg_add_cancel, rot_zero, rot_zero] at h1 h2
        exact Prod.ext h1 h2
      · intro q hq
        simp only [B, B₀, negPairsWithR, rootedLower, negUpper, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and] at hq ⊢
        refine ⟨(rot (-i) q.1, rot (-i) q.2), ?_,
          Prod.ext (by dsimp only; rw [rot_add, add_neg_cancel, rot_zero])
                   (by dsimp only; rw [rot_add, add_neg_cancel, rot_zero])⟩
        refine ⟨⟨⟨by rw [circSum_rot, hq.1.1.1], by rw [circSum_rot]; exact hq.1.2⟩,
                 by rw [throughPaths_rot]; exact hq.2⟩,
                by rw [circMatch_rot, add_neg_cancel, hq.1.1.2, sub_neg_eq_add, zero_add]⟩
    have hlhs : (∑ i : Fin N, (B.filter (fun p => circMatch p.1 i = i)).card) = N * B₀.card := by
      calc ∑ i : Fin N, (B.filter (fun p => circMatch p.1 i = i)).card
          = ∑ _i : Fin N, B₀.card := Finset.sum_congr rfl (fun i _ => hrot_i i)
        _ = N * B₀.card := by simp
    omega
  -- Also relate `(negPairsWithR N r).card` to `(rootedLower N r).card * (negUpper N).card`!
  have htot_rel : r * (negPairsWithR N r).card = N * ((rootedLower N r).card * (negUpper N).card) := by
    have hprod : negPairsWithR N r =
        ((Finset.univ : Finset (CircWord N)).filter (fun w => circSum w = -(r : ℤ))) ×ˢ negUpper N := by
      ext ⟨wL, wU⟩; simp [negPairsWithR, negUpper]
    rw [hprod, Finset.card_product]
    have hL : ((Finset.univ : Finset (CircWord N)).filter (fun w => circSum w = -(r : ℤ))).card =
        Nat.choose N ((N - r) / 2) := by
      have hbij : ((Finset.univ : Finset (CircWord N)).filter (fun w => circSum w = -(r : ℤ))).card =
          ((allWords N).filter (fun l => wordSum l = -(r : ℤ))).card := by
        refine Finset.card_bij (fun w _ => circToList w) ?_ ?_ ?_
        · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_allWords_iff] at hw ⊢
          exact ⟨circToList_length w, by rw [wordSum_circToList, hw]⟩
        · intro u _ v _ heq; funext i
          have hu : u i = (circToList u)[i.1]'(by rw [circToList_length]; exact i.2) := by simp [circToList]
          have hv : v i = (circToList v)[i.1]'(by rw [circToList_length]; exact i.2) := by simp [circToList]
          rw [hu, hv]; simp [heq]
        · intro l hl; simp only [Finset.mem_filter, mem_allWords_iff] at hl
          refine ⟨listToCirc l hl.1, ?_, circToList_listToCirc l hl.1⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← wordSum_circToList, circToList_listToCirc, hl.2]
      rw [hbij, card_words_with_neg_sum]; simp [hrN, hpar]
    have hc := card_port_at_zero (N := N) hr1 hrN hpar
    change N * (rootedLower N r).card = r * Nat.choose N ((N - r) / 2) at hc
    rw [hL]
    calc r * (Nat.choose N ((N - r) / 2) * (negUpper N).card)
        = (r * Nat.choose N ((N - r) / 2)) * (negUpper N).card := by ring
      _ = (N * (rootedLower N r).card) * (negUpper N).card := by rw [hc]
      _ = N * ((rootedLower N r).card * (negUpper N).card) := by ring
  -- Nonemptiness of `negPairsWithR N r`!
  have hpos_card : 0 < (negPairsWithR N r).card := by
    have hmass := card_negPairsWithR_eq N r hr1
    have hu_pos : (0 : ℝ) < uN N := lt_of_lt_of_le (by norm_num) (uN_ge_quarter hN1)
    have hp_pos : (0 : ℝ) < pN N r := by
      unfold pN; simp only [hrN, hpar, and_self, ite_true]
      exact mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    have hprod_pos : (0 : ℝ) < (4 : ℝ)⁻¹ ^ N * ((negPairsWithR N r).card : ℝ) := by
      rw [hmass]; exact mul_pos hu_pos hp_pos
    have hcardR : (0 : ℝ) < ((negPairsWithR N r).card : ℝ) := pos_of_mul_pos_right hprod_pos (by positivity)
    exact_mod_cast hcardR
  unfold annulusProbGt
  simp only [hN0, dite_false, Nat.ne_of_gt hpos_card, ite_false]
  have hB_R : (r : ℝ) * (B.card : ℝ) = (N : ℝ) * (B₀.card : ℝ) := by exact_mod_cast hB_rel
  have htot_R : (r : ℝ) * ((negPairsWithR N r).card : ℝ) =
      (N : ℝ) * (((rootedLower N r).card : ℝ) * ((negUpper N).card : ℝ)) := by exact_mod_cast htot_rel
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hnp_ne : ((negPairsWithR N r).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos_card)
  have hden_ne : ((rootedLower N r).card : ℝ) * ((negUpper N).card : ℝ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at htot_R
    exact mul_ne_zero hr_ne hnp_ne htot_R
  change ((negPairsWithR N r).card : ℝ)⁻¹ * (B.card : ℝ) =
    (((rootedLower N r).card : ℝ) * ((negUpper N).card : ℝ))⁻¹ * (B₀.card : ℝ)
  rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff hnp_ne hden_ne]
  have h1 : (r : ℝ) * ((B.card : ℝ) * (((rootedLower N r).card : ℝ) * ((negUpper N).card : ℝ))) =
      (r : ℝ) * ((B₀.card : ℝ) * ((negPairsWithR N r).card : ℝ)) := by
    calc (r : ℝ) * ((B.card : ℝ) * (((rootedLower N r).card : ℝ) * ((negUpper N).card : ℝ)))
        = ((r : ℝ) * (B.card : ℝ)) * (((rootedLower N r).card : ℝ) * ((negUpper N).card : ℝ)) := by ring
      _ = ((N : ℝ) * (B₀.card : ℝ)) * (((rootedLower N r).card : ℝ) * ((negUpper N).card : ℝ)) := by rw [hB_R]
      _ = (B₀.card : ℝ) * ((N : ℝ) * (((rootedLower N r).card : ℝ) * ((negUpper N).card : ℝ))) := by ring
      _ = (B₀.card : ℝ) * ((r : ℝ) * ((negPairsWithR N r).card : ℝ)) := by rw [← htot_R]
      _ = (r : ℝ) * ((B₀.card : ℝ) * ((negPairsWithR N r).card : ℝ)) := by ring
  exact mul_left_cancel₀ hr_ne h1

/-- Build the central block `L_J(short) = [false] ++ (short 0 ++ [false]) ++ ...` of length
`r + ∑ k, (short k).length` for `r ≥ 1` and `short : Fin (r - 1) → List Bool`. -/
def centralBlock (r : ℕ) (short : Fin (r - 1) → List Bool) : List Bool :=
  false :: (List.ofFn (fun k : Fin (r - 1) => short k ++ [false])).flatten

lemma centralBlock_length {r : ℕ} (hr : 1 ≤ r) (short : Fin (r - 1) → List Bool) :
    (centralBlock r short).length = r + ∑ k : Fin (r - 1), (short k).length := by
  unfold centralBlock
  rw [List.length_cons, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_def, List.length_append, List.length_singleton, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- Exact positions of the `r` lower ports in `centralBlock r short` (`0 = p_0 < p_1 < ... < p_{r-1}`). -/
def centralPortPos (r : ℕ) (short : Fin (r - 1) → List Bool) (i : Fin r) : ℕ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin (r - 1) => k.1 < i.1), ((short k).length + 1)

lemma centralPortPos_zero {r : ℕ} (hr : 1 ≤ r) (short : Fin (r - 1) → List Bool) :
    centralPortPos r short ⟨0, hr⟩ = 0 := by
  unfold centralPortPos
  have : Finset.univ.filter (fun k : Fin (r - 1) => k.1 < 0) = ∅ := by ext k; simp
  rw [this, Finset.sum_empty]

lemma centralPortPos_step {r : ℕ} (short : Fin (r - 1) → List Bool) {k : ℕ} (hk : k + 1 < r) :
    centralPortPos r short ⟨k + 1, hk⟩ =
      centralPortPos r short ⟨k, by omega⟩ + (short ⟨k, by omega⟩).length + 1 := by
  unfold centralPortPos
  have hins : Finset.univ.filter (fun j : Fin (r - 1) => j.1 < k + 1) =
      insert ⟨k, by omega⟩ (Finset.univ.filter (fun j : Fin (r - 1) => j.1 < k)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hins, Finset.sum_insert (by simp)]
  ring

lemma centralPortPos_strictMono {r : ℕ} (short : Fin (r - 1) → List Bool) :
    StrictMono (centralPortPos r short) := by
  intro i j hij
  have hstep : ∀ d : ℕ, ∀ h : i.1 + d < r,
      d ≥ 1 → centralPortPos r short i < centralPortPos r short ⟨i.1 + d, h⟩ := by
    intro d
    induction d with
    | zero => intro _ h; omega
    | succ d ih =>
      intro h _
      have hs := centralPortPos_step short (k := i.1 + d) (by omega)
      have heq : (⟨i.1 + (d + 1), h⟩ : Fin r) = ⟨i.1 + d + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq, hs]
      by_cases hd0 : d = 0
      · subst hd0
        have hi_eq : (⟨i.1 + 0, by omega⟩ : Fin r) = i := Fin.ext (by dsimp only; omega)
        rw [hi_eq]; omega
      · have hprev := ih (by omega) (by omega)
        omega
  have h := hstep (j.1 - i.1) (by omega) (by change i.1 < j.1 at hij; omega)
  have hjeq : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin r) = j := Fin.ext (by dsimp only; omega)
  rwa [hjeq] at h

lemma centralPortPos_last {r : ℕ} (hr : 1 ≤ r) (short : Fin (r - 1) → List Bool) :
    centralPortPos r short ⟨r - 1, by omega⟩ = (centralBlock r short).length - 1 := by
  rw [centralBlock_length hr]
  unfold centralPortPos
  have hall : Finset.univ.filter (fun k : Fin (r - 1) => k.1 < r - 1) = Finset.univ := by
    ext k; simp
  rw [hall, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  omega

lemma centralPortPos_le_last {r : ℕ} (short : Fin (r - 1) → List Bool) (i : Fin r) :
    centralPortPos r short i ≤ centralPortPos r short ⟨r - 1, by have := i.2; omega⟩ :=
  (centralPortPos_strictMono short).monotone (show i ≤ ⟨r - 1, by have := i.2; omega⟩ from by
    change i.1 ≤ r - 1; have := i.2; omega)

lemma centralPortPos_lt_cb {r : ℕ} (short : Fin (r - 1) → List Bool) (i : Fin r) :
    centralPortPos r short i < (centralBlock r short).length := by
  have hr : 1 ≤ r := by have := i.2; omega
  have hle := centralPortPos_le_last short i
  rw [centralPortPos_last hr] at hle
  have hpos : 1 ≤ (centralBlock r short).length := by rw [centralBlock_length hr]; omega
  omega

/-- Key decomposition of `centralBlock r short`: every prefix up to `centralPortPos i + 1`
is `false :: (short 0 ++ [false]) ++ ... ++ (short (i-1) ++ [false])`. -/
lemma centralBlock_take_port {r : ℕ} (short : Fin (r - 1) → List Bool) (i : Fin r) :
    (centralBlock r short).take (centralPortPos r short i + 1) =
      false :: ((List.ofFn (fun k : Fin (r - 1) => short k ++ [false])).take i.1).flatten := by
  rcases i with ⟨idx, hidx⟩
  induction idx with
  | zero =>
    rw [centralPortPos_zero (by omega)]
    simp [centralBlock]
  | succ k ih =>
    have hstep := centralPortPos_step short (k := k) hidx
    have htake_k := ih (by omega)
    dsimp only at htake_k
    have hlt_k : centralPortPos r short ⟨k, by omega⟩ < (centralBlock r short).length :=
      centralPortPos_lt_cb short ⟨k, by omega⟩
    have hlt_k1 : centralPortPos r short ⟨k + 1, hidx⟩ < (centralBlock r short).length :=
      centralPortPos_lt_cb short ⟨k + 1, hidx⟩
    have hlist_take :
        (List.ofFn (fun j : Fin (r - 1) => short j ++ [false])).take (k + 1) =
        (List.ofFn (fun j : Fin (r - 1) => short j ++ [false])).take k ++ [short ⟨k, by omega⟩ ++ [false]] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
    have hlen_k : ((List.ofFn (fun j : Fin (r - 1) => short j ++ [false])).take k).flatten.length =
        centralPortPos r short ⟨k, by omega⟩ := by
      have := congrArg List.length htake_k
      rw [List.length_take, List.length_cons, Nat.min_eq_left (by omega)] at this
      omega
    rw [hstep, hlist_take, List.flatten_append, List.flatten_singleton]
    have hdrop_eq : ((centralBlock r short).drop (centralPortPos r short ⟨k, by omega⟩ + 1)).take
        ((short ⟨k, by omega⟩).length + 1) = short ⟨k, by omega⟩ ++ [false] := by
      have hfull : (List.ofFn (fun j : Fin (r - 1) => short j ++ [false])).flatten =
          ((List.ofFn (fun j : Fin (r - 1) => short j ++ [false])).take k).flatten ++
          (short ⟨k, by omega⟩ ++ [false]) ++
          ((List.ofFn (fun j : Fin (r - 1) => short j ++ [false])).drop (k + 1)).flatten := by
        have h1 := List.take_append_drop k (List.ofFn (fun j : Fin (r - 1) => short j ++ [false]))
        have h2 : (List.ofFn (fun j : Fin (r - 1) => short j ++ [false])).drop k =
            (short ⟨k, by omega⟩ ++ [false]) ::
            (List.ofFn (fun j : Fin (r - 1) => short j ++ [false])).drop (k + 1) := by
          rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
        rw [h2] at h1
        conv_lhs => rw [← h1]
        simp [List.flatten_append, List.append_assoc]
      set pref := ((List.ofFn (fun j : Fin (r - 1) => short j ++ [false])).take k).flatten
      set mid := short ⟨k, by omega⟩ ++ [false]
      set suf := ((List.ofFn (fun j : Fin (r - 1) => short j ++ [false])).drop (k + 1)).flatten
      have hcb_eq : centralBlock r short = (false :: pref) ++ (mid ++ suf) := by
        unfold centralBlock; rw [hfull]; simp [pref, mid, suf, List.append_assoc]
      rw [hcb_eq, show centralPortPos r short ⟨k, by omega⟩ + 1 = (false :: pref).length by simp [pref, hlen_k],
          List.drop_left, show (short ⟨k, by omega⟩).length + 1 = mid.length by simp [mid],
          List.take_left]
    have hsplit_take : (centralBlock r short).take (centralPortPos r short ⟨k, by omega⟩ + (short ⟨k, by omega⟩).length + 1 + 1) =
        (centralBlock r short).take (centralPortPos r short ⟨k, by omega⟩ + 1) ++
        ((centralBlock r short).drop (centralPortPos r short ⟨k, by omega⟩ + 1)).take ((short ⟨k, by omega⟩).length + 1) := by
      apply List.ext_getElem
      · simp [Nat.min_eq_left (by omega : centralPortPos r short ⟨k, by omega⟩ + (short ⟨k, by omega⟩).length + 1 + 1 ≤ (centralBlock r short).length),
              Nat.min_eq_left (by omega : centralPortPos r short ⟨k, by omega⟩ + 1 ≤ (centralBlock r short).length),
              Nat.min_eq_left (by omega : (short ⟨k, by omega⟩).length + 1 ≤ (centralBlock r short).length - (centralPortPos r short ⟨k, by omega⟩ + 1))]
        omega
      · intro j hj1 hj2
        rw [List.getElem_take, List.getElem_append]
        by_cases hlt : j < ((centralBlock r short).take (centralPortPos r short ⟨k, by omega⟩ + 1)).length
        · simp only [hlt, dite_true, List.getElem_take]
        · simp only [hlt, dite_false, List.getElem_take, List.getElem_drop]
          simp only [List.length_take, Nat.min_eq_left (by omega : centralPortPos r short ⟨k, by omega⟩ + 1 ≤ (centralBlock r short).length)] at hlt ⊢
          congr 1; omega
    rw [hsplit_take, htake_k, hdrop_eq]
    simp [List.append_assoc]

/-- Exact slice between consecutive ports `p_k` and `p_{k+1}` in `centralBlock r short` is `short k`! -/
lemma centralBlock_slice {r : ℕ} (short : Fin (r - 1) → List Bool) (k : Fin (r - 1)) :
    ((centralBlock r short).drop (centralPortPos r short ⟨k.1, by omega⟩ + 1)).take (short k).length = short k := by
  have h1 := centralBlock_take_port short ⟨k.1 + 1, by omega⟩
  have h2 := centralBlock_take_port short ⟨k.1, by omega⟩
  dsimp only at h1 h2
  have hstep := centralPortPos_step short (k := k.1) (by omega)
  have hlen1 : centralPortPos r short ⟨k.1, by omega⟩ + 1 ≤ (centralBlock r short).length :=
    centralPortPos_lt_cb short ⟨k.1, by omega⟩
  have hlen2 : centralPortPos r short ⟨k.1 + 1, by omega⟩ + 1 ≤ (centralBlock r short).length :=
    centralPortPos_lt_cb short ⟨k.1 + 1, by omega⟩
  have hlist_take :
      (List.ofFn (fun j : Fin (r - 1) => short j ++ [false])).take (k.1 + 1) =
      (List.ofFn (fun j : Fin (r - 1) => short j ++ [false])).take k.1 ++ [short k ++ [false]] := by
    rw [List.take_succ_eq_append_getElem (by simp)]; simp
  rw [hlist_take, List.flatten_append, List.flatten_singleton] at h1
  have hlen_pref : ((List.ofFn (fun j : Fin (r - 1) => short j ++ [false])).take k.1).flatten.length =
      centralPortPos r short ⟨k.1, by omega⟩ := by
    have := congrArg List.length h2
    rw [List.length_take, Nat.min_eq_left hlen1, List.length_cons] at this; omega
  have hdrop := congrArg (List.drop (centralPortPos r short ⟨k.1, by omega⟩ + 1)) h1
  have hL : ((centralBlock r short).take (centralPortPos r short ⟨k.1 + 1, by omega⟩ + 1)).drop
      (centralPortPos r short ⟨k.1, by omega⟩ + 1) =
      ((centralBlock r short).drop (centralPortPos r short ⟨k.1, by omega⟩ + 1)).take ((short k).length + 1) := by
    apply List.ext_getElem
    · simp only [List.length_drop, List.length_take, Nat.min_eq_left hlen2]
      rw [hstep]
      have hlen_k : (short ⟨k.1, by omega⟩).length = (short k).length := rfl
      omega
    · intro i hi1 hi2; simp [Nat.add_comm]
  rw [hL] at hdrop
  set pref := ((List.ofFn (fun j : Fin (r - 1) => short j ++ [false])).take k.1).flatten
  have hR : (false :: (pref ++ (short k ++ [false]))).drop (centralPortPos r short ⟨k.1, by omega⟩ + 1) =
      short k ++ [false] := by
    rw [show false :: (pref ++ (short k ++ [false])) = (false :: pref) ++ (short k ++ [false]) from rfl,
        show centralPortPos r short ⟨k.1, by omega⟩ + 1 = (false :: pref).length by simp [pref, hlen_pref],
        List.drop_left]
  rw [hR] at hdrop
  have htake := congrArg (List.take (short k).length) hdrop
  rw [List.take_take, Nat.min_eq_left (by omega), List.take_append_of_le_length le_rfl, List.take_length] at htake
  exact htake

/-- Exact port value `false` at every `centralPortPos r short i`! -/
lemma centralBlock_getElem_port {r : ℕ} (short : Fin (r - 1) → List Bool) (i : Fin r) :
    (centralBlock r short)[centralPortPos r short i]'(centralPortPos_lt_cb short i) = false := by
  rcases i with ⟨idx, hidx⟩
  cases idx with
  | zero =>
    have h0 := centralPortPos_zero (by omega : 1 ≤ r) short
    simp only [h0, centralBlock, List.getElem_cons_zero]
  | succ k =>
    have h1 := centralBlock_take_port short ⟨k + 1, hidx⟩
    have h2 := centralBlock_take_port short ⟨k, by omega⟩
    dsimp only at h1 h2
    have hstep := centralPortPos_step short (k := k) hidx
    have hlen1 : centralPortPos r short ⟨k, by omega⟩ + 1 ≤ (centralBlock r short).length :=
      centralPortPos_lt_cb short ⟨k, by omega⟩
    have hlen2 : centralPortPos r short ⟨k + 1, hidx⟩ + 1 ≤ (centralBlock r short).length :=
      centralPortPos_lt_cb short ⟨k + 1, hidx⟩
    have hlist_take :
        (List.ofFn (fun j : Fin (r - 1) => short j ++ [false])).take (k + 1) =
        (List.ofFn (fun j : Fin (r - 1) => short j ++ [false])).take k ++ [short ⟨k, by omega⟩ ++ [false]] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
    rw [hlist_take, List.flatten_append, List.flatten_singleton] at h1
    have hlen_pref : ((List.ofFn (fun j : Fin (r - 1) => short j ++ [false])).take k).flatten.length =
        centralPortPos r short ⟨k, by omega⟩ := by
      have := congrArg List.length h2
      rw [List.length_take, Nat.min_eq_left hlen1, List.length_cons] at this; omega
    have hget := congrArg (fun l => l[centralPortPos r short ⟨k + 1, hidx⟩]?) h1
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega)] at hget
    have hR : (false :: (((List.ofFn (fun j : Fin (r - 1) => short j ++ [false])).take k).flatten ++
        (short ⟨k, by omega⟩ ++ [false])))[centralPortPos r short ⟨k + 1, hidx⟩]? = some false := by
      rw [hstep, List.getElem?_cons_succ, List.getElem?_append_right (by omega), hlen_pref,
          Nat.add_sub_cancel_left, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    rw [hR] at hget; exact Option.some.inj hget

/-- Prefix-walk characterization of `centralBlock r short ++ D` when every `short k` and `D` are Dyck:
1. `circSum = -r`,
2. Exact set of ports (`circMatch w x = x`) is `{⟨centralPortPos i, _⟩ | i : Fin r}`! -/
lemma assembled_sum_and_ports {N r : ℕ} [NeZero N] (hr : 1 ≤ r)
    (short : Fin (r - 1) → List Bool) (hshort : ∀ k, isDyck (short k))
    (D : List Bool) (hD : isDyck D)
    (hlen : (centralBlock r short ++ D).length = N) :
    let w : CircWord N := listToCirc (centralBlock r short ++ D) hlen
    circSum w = -(r : ℤ) ∧
    (∀ x : Fin N, circMatch w x = x ↔ ∃ i : Fin r, x.1 = centralPortPos r short i) := by
  intro w
  -- Compute `wordSum (centralBlock r short) = -r`!
  have hsum_cb : wordSum (centralBlock r short) = -(r : ℤ) := by
    have hlast := centralBlock_take_port short ⟨r - 1, by omega⟩
    rw [centralPortPos_last hr, show (centralBlock r short).length - 1 + 1 = (centralBlock r short).length by
          rw [centralBlock_length hr]; omega, List.take_length] at hlast
    have hall : (List.ofFn (fun k : Fin (r - 1) => short k ++ [false])).take (r - 1) =
        List.ofFn (fun k : Fin (r - 1) => short k ++ [false]) :=
      List.take_of_length_le (by simp)
    rw [hall] at hlast
    -- Compute wordSum of flatten of List.ofFn
    have hflat : ∀ (n : ℕ) (f : Fin n → List Bool), (∀ j, wordSum (f j) = -1) →
        wordSum (List.ofFn f).flatten = -(n : ℤ) := by
      intro n
      induction n with
      | zero => intro f _; simp [wordSum]
      | succ n ih =>
        intro f hf
        rw [List.ofFn_succ, List.flatten_cons, wordSum_append, hf 0, ih (fun j => f j.succ) (fun j => hf j.succ)]
        push_cast; ring
    have hws_f : ∀ k : Fin (r - 1), wordSum (short k ++ [false]) = -1 := fun k => by
      rw [wordSum_append, (hshort k).2]; simp [wordSum, signVal]
    rw [hlast, wordSum_cons, hflat (r - 1) _ hws_f]
    simp only [signVal, Bool.false_eq_true, ite_false]
    omega
  have hsum_w : circSum w = -(r : ℤ) := by
    rw [← wordSum_circToList, circToList_listToCirc, wordSum_append, hsum_cb, hD.2, add_zero]
  have hneg : circSum w < 0 := by omega
  -- Helper: compute `circWalk w 0 t` for `1 ≤ t ≤ N`!
  have hwalk_val : ∀ (i : Fin r) (t : ℕ),
      centralPortPos r short i + 1 ≤ t →
      (∀ hi' : i.1 + 1 < r, t ≤ centralPortPos r short ⟨i.1 + 1, hi'⟩) →
      t ≤ N →
      -(i.1 : ℤ) - 1 ≤ circWalk w 0 t := by
    intro i t ht1 ht2 htN
    rw [circWalk_eq_wordSum_take w htN, circToList_listToCirc]
    have hcb_len : (centralBlock r short).length ≤ N := by rw [← hlen, List.length_append]; omega
    -- Compute `wordSum ((centralBlock r short).take (p_i + 1)) = -(i + 1)`!
    have hsum_pi : wordSum ((centralBlock r short).take (centralPortPos r short i + 1)) = -(i.1 : ℤ) - 1 := by
      rw [centralBlock_take_port short i, wordSum_cons]
      have hflat : ∀ (l : List (List Bool)), (∀ u ∈ l, wordSum u = -1) → wordSum l.flatten = -(l.length : ℤ) := by
        intro l
        induction l with
        | nil => intro _; simp [wordSum]
        | cons u tl ih =>
          intro hu; rw [List.flatten_cons, wordSum_append, hu u (by simp), ih (fun v hv => hu v (by simp [hv]))]
          simp
      have hmem_take : ∀ u ∈ (List.ofFn (fun k : Fin (r - 1) => short k ++ [false])).take i.1, wordSum u = -1 := by
        intro u hu
        have hu' := List.mem_of_mem_take hu
        rw [List.mem_ofFn] at hu'
        obtain ⟨k, rfl⟩ := hu'
        rw [wordSum_append, (hshort k).2]; simp [wordSum, signVal]
      rw [hflat _ hmem_take, List.length_take, List.length_ofFn, Nat.min_eq_left (by omega : i.1 ≤ r - 1)]
      simp [signVal]; omega
    by_cases hi_last : i.1 + 1 < r
    · have hle_next := ht2 hi_last
      have hstep := centralPortPos_step short (k := i.1) hi_last
      have hi_eta : (⟨i.1, by omega⟩ : Fin r) = i := rfl
      rw [hi_eta] at hstep
      have hlen_pi : centralPortPos r short i + 1 ≤ (centralBlock r short).length :=
        centralPortPos_lt_cb short i
      have hlen_next : centralPortPos r short ⟨i.1 + 1, hi_last⟩ < (centralBlock r short).length :=
        centralPortPos_lt_cb short ⟨i.1 + 1, hi_last⟩
      have htake_split : (centralBlock r short ++ D).take t =
          (centralBlock r short).take (centralPortPos r short i + 1) ++
          (short ⟨i.1, by omega⟩).take (t - (centralPortPos r short i + 1)) := by
        rw [List.take_append_of_le_length (by omega)]
        rw [← centralBlock_slice short ⟨i.1, by omega⟩, List.take_take,
            Nat.min_eq_left (by omega : t - (centralPortPos r short i + 1) ≤ (short ⟨i.1, by omega⟩).length)]
        apply List.ext_getElem
        · simp [Nat.min_eq_left hlen_pi]; omega
        · intro j hj1 hj2
          rw [List.getElem_take, List.getElem_append]
          by_cases hlt : j < centralPortPos r short i + 1
          · simp [Nat.min_eq_left hlen_pi, hlt]
          · simp [Nat.min_eq_left hlen_pi, hlt]; congr 1; omega
      rw [htake_split, wordSum_append, hsum_pi]
      have hnn := (hshort ⟨i.1, by omega⟩).1 (t - (centralPortPos r short i + 1)) (by omega)
      omega
    · have hi_eq : i.1 = r - 1 := by omega
      have hp_last : centralPortPos r short i + 1 = (centralBlock r short).length := by
        have h1 : i = ⟨r - 1, by omega⟩ := Fin.ext hi_eq
        rw [h1, centralPortPos_last hr]
        have hpos : 1 ≤ (centralBlock r short).length := by rw [centralBlock_length hr]; omega
        omega
      rw [List.take_append, List.take_of_length_le (by omega), wordSum_append, hsum_cb]
      have hnn := hD.1 (t - (centralBlock r short).length) (by rw [← hlen, List.length_append] at htN; omega)
      omega
  have hcb_le : (centralBlock r short).length ≤ N := by rw [← hlen, List.length_append]; omega
  have his_port : ∀ i : Fin r,
      circMatch w ⟨centralPortPos r short i, (centralPortPos_lt_cb short i).trans_le hcb_le⟩ =
      ⟨centralPortPos r short i, (centralPortPos_lt_cb short i).trans_le hcb_le⟩ := by
    intro i
    have hp_lt_cb : centralPortPos r short i < (centralBlock r short).length := centralPortPos_lt_cb short i
    rw [port_iff_strict_first_min hneg]
    intro t ht
    rw [circWalk_rot, zero_add, hsum_w]
    have hH_pi1 : circWalk w 0 (centralPortPos r short i + 1) = -(i.1 : ℤ) - 1 := by
      rw [circWalk_eq_wordSum_take w (by omega), circToList_listToCirc,
          List.take_append_of_le_length (by omega), centralBlock_take_port short i, wordSum_cons]
      have hflat : ∀ (l : List (List Bool)), (∀ u ∈ l, wordSum u = -1) → wordSum l.flatten = -(l.length : ℤ) := by
        intro l; induction l with
        | nil => intro _; simp [wordSum]
        | cons u tl ih =>
          intro hu; rw [List.flatten_cons, wordSum_append, hu u (by simp), ih (fun v hv => hu v (by simp [hv]))]
          simp
      have hmem_take : ∀ u ∈ (List.ofFn (fun k : Fin (r - 1) => short k ++ [false])).take i.1, wordSum u = -1 := by
        intro u hu; obtain ⟨k, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hu)
        rw [wordSum_append, (hshort k).2]; simp [wordSum, signVal]
      rw [hflat _ hmem_take, List.length_take, List.length_ofFn, Nat.min_eq_left (by omega : i.1 ≤ r - 1)]
      simp [signVal]; omega
    -- Compute `circWalk w 0 p_i = -i` (since `w[p_i] = false`)!
    have hH_pi : circWalk w 0 (centralPortPos r short i) = -(i.1 : ℤ) := by
      have hstep := circWalk_succ w 0 (centralPortPos r short i)
      rw [zero_add, show finOfNat N (centralPortPos r short i) = ⟨centralPortPos r short i, by omega⟩ from by
            ext; simp only [finOfNat_val]; exact Nat.mod_eq_of_lt (by omega)] at hstep
      have hwi : w ⟨centralPortPos r short i, by omega⟩ = false := by
        simp only [w, listToCirc, List.getElem_append_left hp_lt_cb]
        exact centralBlock_getElem_port short i
      rw [hwi, hH_pi1] at hstep; simp [signVal] at hstep; omega
    -- Relate `circWalk w (p_i + 1) t` to `circWalk w 0 (p_i + 1 + t)` (wrapping around `N` if needed)!
    have hfin_pi1 : (⟨centralPortPos r short i, by omega⟩ : Fin N) + 1 = finOfNat N (centralPortPos r short i + 1) := by
      by_cases hN1 : N = 1
      · subst hN1; exact Subsingleton.elim _ _
      · ext; simp only [Fin.val_add, Fin.val_one', finOfNat_val, Nat.mod_eq_of_lt (by omega : 1 < N)]
    -- Helper: for ANY `s ∈ [0, N]`, locate the largest `j : Fin r` with `p_j + 1 ≤ s` (if `s ≥ 1`)!
    have hge_of_range : ∀ s : ℕ, s ≤ N →
        (s ≤ centralPortPos r short i → -(i.1 : ℤ) ≤ circWalk w 0 s) ∧
        (centralPortPos r short i + 1 ≤ s → -(r : ℤ) ≤ circWalk w 0 s) := by
      intro s hsN
      constructor
      · intro hs_le
        by_cases hs0 : s = 0
        · subst hs0; rw [circWalk_zero]; omega
        · -- Largest `j` with `p_j + 1 ≤ s` has `j < i`!
          have hne : (Finset.univ.filter (fun j : Fin r => centralPortPos r short j + 1 ≤ s)).Nonempty :=
            ⟨⟨0, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [centralPortPos_zero hr]; omega⟩⟩
          set j := (Finset.univ.filter (fun j : Fin r => centralPortPos r short j + 1 ≤ s)).max' hne
          have hj_le : centralPortPos r short j + 1 ≤ s := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
          have hj_lt_i : j.1 < i.1 := by
            by_contra hge
            have hmono : centralPortPos r short i ≤ centralPortPos r short j := by
              by_cases heq : i = j
              · subst heq; exact le_rfl
              · exact (centralPortPos_strictMono short (show i < j from by change i.1 < j.1; omega)).le
            omega
          have hval := hwalk_val j s hj_le (fun hj' => by
            by_contra hgt
            have hmem : (⟨j.1 + 1, hj'⟩ : Fin r) ∈ Finset.univ.filter (fun k : Fin r => centralPortPos r short k + 1 ≤ s) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
            have := Finset.le_max' _ _ hmem
            change j.1 + 1 ≤ j.1 at this; omega) hsN
          omega
      · intro hs_ge
        have hne : (Finset.univ.filter (fun j : Fin r => centralPortPos r short j + 1 ≤ s)).Nonempty :=
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_ge⟩⟩
        set j := (Finset.univ.filter (fun j : Fin r => centralPortPos r short j + 1 ≤ s)).max' hne
        have hj_le : centralPortPos r short j + 1 ≤ s := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
        have hval := hwalk_val j s hj_le (fun hj' => by
          by_contra hgt
          have hmem : (⟨j.1 + 1, hj'⟩ : Fin r) ∈ Finset.univ.filter (fun k : Fin r => centralPortPos r short k + 1 ≤ s) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have := Finset.le_max' _ _ hmem
          change j.1 + 1 ≤ j.1 at this; omega) hsN
        omega
    rw [hfin_pi1]
    by_cases hwrap : centralPortPos r short i + 1 + t ≤ N
    · have hadd := circWalk_add w 0 (centralPortPos r short i + 1) t
      rw [zero_add, hH_pi1] at hadd
      have hge := (hge_of_range (centralPortPos r short i + 1 + t) hwrap).2 (by omega)
      omega
    · -- Wraps past `N`: split `t = (N - (p_i + 1)) + (p_i + 1 + t - N)`!
      have ht_split : t = (N - (centralPortPos r short i + 1)) + (centralPortPos r short i + 1 + t - N) := by omega
      rw [ht_split, circWalk_add]
      have hfin0 : finOfNat N (centralPortPos r short i + 1) + finOfNat N (N - (centralPortPos r short i + 1)) = 0 := by
        rw [← finOfNat_add, Nat.add_sub_of_le (by omega), finOfNat_self]
      rw [hfin0]
      have haddN := circWalk_add w 0 (centralPortPos r short i + 1) (N - (centralPortPos r short i + 1))
      rw [zero_add, Nat.add_sub_of_le (by omega), circWalk_full, hsum_w, hH_pi1] at haddN
      have hrem_le : centralPortPos r short i + 1 + t - N ≤ centralPortPos r short i := by omega
      have hge := (hge_of_range (centralPortPos r short i + 1 + t - N) (by omega)).1 hrem_le
      omega
  refine ⟨hsum_w, fun x => ?_⟩
  -- Since `card_ports_eq` gives EXACTLY `r` ports and we found `r` distinct ports `centralPortPos i`, that's ALL of them!
  let Pset : Finset (Fin N) := Finset.univ.image (fun i : Fin r =>
    (⟨centralPortPos r short i, (centralPortPos_lt_cb short i).trans_le hcb_le⟩ : Fin N))
  have hPset_sub : Pset ⊆ (Finset.univ : Finset (Fin N)).filter (fun y => circMatch w y = y) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, his_port i⟩
  have hPset_card : Pset.card = r := by
    rw [Finset.card_image_of_injective _ (fun i j h =>
      (centralPortPos_strictMono short).injective (congrArg Fin.val h))]
    simp
  have htot_card : ((Finset.univ : Finset (Fin N)).filter (fun y => circMatch w y = y)).card = r := by
    rw [card_ports_eq hneg, hsum_w]; omega
  have hPset_eq : Pset = (Finset.univ : Finset (Fin N)).filter (fun y => circMatch w y = y) :=
    Finset.eq_of_subset_of_card_le hPset_sub (by rw [hPset_card, htot_card])
  have hmem : x ∈ Pset ↔ circMatch w x = x := by rw [hPset_eq]; simp
  rw [← hmem]
  simp only [Pset, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩

/-- **Bounded-short-gap cases and pairwise-disjoint injection into `rootedLower N r`!**
A bounded case with cutoff `L₀` is `(i₀, short)` where `i₀ : Fin r` and `short : Fin (r - 1) → List Bool`
has each `short k ∈ dyckWords b_k` with `b_k ≤ L₀` (i.e. `isDyck (short k) ∧ (short k).length ≤ 2 * L₀`). -/
def boundedShortSet (r L₀ : ℕ) : Finset (Fin (r - 1) → List Bool) :=
  Fintype.piFinset (fun _ : Fin (r - 1) => (Finset.range (L₀ + 1)).biUnion dyckWords)

lemma mem_boundedShortSet_iff {r L₀ : ℕ} {short : Fin (r - 1) → List Bool} :
    short ∈ boundedShortSet r L₀ ↔ ∀ k : Fin (r - 1), isDyck (short k) ∧ (short k).length ≤ 2 * L₀ := by
  simp only [boundedShortSet, Fintype.mem_piFinset, Finset.mem_biUnion, Finset.mem_range, mem_dyckWords_iff]
  constructor
  · intro h k; obtain ⟨b, hb, hlen, hd⟩ := h k; exact ⟨hd, by omega⟩
  · intro h k; obtain ⟨hd, hle⟩ := h k
    have hev := isDyck_even_length hd
    exact ⟨(short k).length / 2, by omega, by omega, hd⟩

/-- Total half-length `a(short)` of the `r - 1` short Dyck words. -/
def shortHalfLen {r : ℕ} (short : Fin (r - 1) → List Bool) : ℕ :=
  (∑ k : Fin (r - 1), (short k).length) / 2

lemma two_mul_shortHalfLen {r : ℕ} {short : Fin (r - 1) → List Bool}
    (hshort : ∀ k, isDyck (short k)) :
    2 * shortHalfLen short = ∑ k : Fin (r - 1), (short k).length := by
  unfold shortHalfLen
  have hev : (∑ k : Fin (r - 1), (short k).length) % 2 = 0 := by
    have hsum : ∀ s : Finset (Fin (r - 1)), (∑ k ∈ s, (short k).length) % 2 = 0 := by
      intro s; induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons]
        have := isDyck_even_length (hshort a); omega
    exact hsum Finset.univ
  omega

lemma shortHalfLen_le {r L₀ : ℕ} {short : Fin (r - 1) → List Bool}
    (hshort : short ∈ boundedShortSet r L₀) :
    shortHalfLen short ≤ (r - 1) * L₀ := by
  have hsd := mem_boundedShortSet_iff.mp hshort
  have hsum : ∑ k : Fin (r - 1), (short k).length ≤ ∑ _k : Fin (r - 1), 2 * L₀ :=
    Finset.sum_le_sum (fun k _ => (hsd k).2)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have h2a := two_mul_shortHalfLen (fun k => (hsd k).1)
  have hmul : (r - 1) * (2 * L₀) = 2 * ((r - 1) * L₀) := by ring
  omega

lemma shortHalfLen_add_L0_le {r L₀ : ℕ} (hr : 1 ≤ r) {short : Fin (r - 1) → List Bool}
    (hshort : short ∈ boundedShortSet r L₀) :
    shortHalfLen short + L₀ ≤ r * L₀ := by
  have h1 := shortHalfLen_le hshort
  have h2 : (r - 1) * L₀ + L₀ = r * L₀ := by
    have : r = (r - 1) + 1 := by omega
    conv_rhs => rw [this]
    ring
  omega

/-- Exact giant-gap injection `Φ(i₀, short, D) ∈ rootedLower N r` for `N = 2 * m + r` and `m > r * L₀`! -/
noncomputable def giantGapEmbed {m r L₀ : ℕ} (hr : 1 ≤ r)
    (hm : r * L₀ < m) (i₀ : Fin r) (short : Fin (r - 1) → List Bool)
    (hshort : short ∈ boundedShortSet r L₀) (D : List Bool)
    (hD : D ∈ dyckWords (m - shortHalfLen short)) : CircWord (2 * m + r) :=
  haveI : NeZero (2 * m + r) := ⟨by omega⟩
  have hsd : ∀ k, isDyck (short k) ∧ (short k).length ≤ 2 * L₀ := mem_boundedShortSet_iff.mp hshort
  have ha_le : shortHalfLen short + L₀ ≤ r * L₀ := shortHalfLen_add_L0_le hr hshort
  have hlen : (centralBlock r short ++ D).length = 2 * m + r := by
    rw [List.length_append, centralBlock_length hr, (mem_dyckWords_iff.mp hD).1,
        ← two_mul_shortHalfLen (fun k => (hsd k).1)]
    omega
  have hcb_le : (centralBlock r short).length ≤ 2 * m + r := by rw [← hlen, List.length_append]; omega
  let p0 : Fin (2 * m + r) := ⟨centralPortPos r short i₀, (centralPortPos_lt_cb short i₀).trans_le hcb_le⟩
  rot p0 (listToCirc (centralBlock r short ++ D) hlen)

/-- `giantGapEmbed` lands in `rootedLower (2 * m + r) r`! -/
lemma giantGapEmbed_mem_rooted {m r L₀ : ℕ} (hr : 1 ≤ r) (hm : r * L₀ < m)
    (i₀ : Fin r) (short : Fin (r - 1) → List Bool) (hshort : short ∈ boundedShortSet r L₀)
    (D : List Bool) (hD : D ∈ dyckWords (m - shortHalfLen short)) :
    haveI : NeZero (2 * m + r) := ⟨by omega⟩
    giantGapEmbed hr hm i₀ short hshort D hD ∈ rootedLower (2 * m + r) r := by
  have : NeZero (2 * m + r) := ⟨by omega⟩
  have hsd := mem_boundedShortSet_iff.mp hshort
  have hD' := mem_dyckWords_iff.mp hD
  have ha_le := shortHalfLen_add_L0_le hr hshort
  have hlen : (centralBlock r short ++ D).length = 2 * m + r := by
    rw [List.length_append, centralBlock_length hr, hD'.1, ← two_mul_shortHalfLen (fun k => (hsd k).1)]; omega
  have hbase := assembled_sum_and_ports hr short (fun k => (hsd k).1) D hD'.2 hlen
  unfold giantGapEmbed rootedLower
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨by rw [circSum_rot]; exact hbase.1, ?_⟩
  rw [circMatch_rot, zero_add]
  have hp := (hbase.2 ⟨centralPortPos r short i₀,
      (centralPortPos_lt_cb short i₀).trans_le (by rw [← hlen, List.length_append]; omega)⟩).mpr ⟨i₀, rfl⟩
  rw [hp, sub_self]

/-- **Injectivity of `giantGapEmbed` across ALL `(i₀, short, D)` when `m > r * L₀`!**
(Because `D` is the UNIQUE inter-port gap of length `> 2 * L₀`!) -/
theorem giantGapEmbed_inj {m r L₀ : ℕ} (hr : 1 ≤ r) (hm : r * L₀ < m)
    {i₁ i₂ : Fin r} {short₁ short₂ : Fin (r - 1) → List Bool}
    (hs₁ : short₁ ∈ boundedShortSet r L₀) (hs₂ : short₂ ∈ boundedShortSet r L₀)
    {D₁ : List Bool} (hD₁ : D₁ ∈ dyckWords (m - shortHalfLen short₁))
    {D₂ : List Bool} (hD₂ : D₂ ∈ dyckWords (m - shortHalfLen short₂))
    (heq : giantGapEmbed hr hm i₁ short₁ hs₁ D₁ hD₁ = giantGapEmbed hr hm i₂ short₂ hs₂ D₂ hD₂) :
    i₁ = i₂ ∧ short₁ = short₂ ∧ D₁ = D₂ := by
  have : NeZero (2 * m + r) := ⟨by omega⟩
  set N := 2 * m + r
  have hsd₁ := mem_boundedShortSet_iff.mp hs₁
  have hsd₂ := mem_boundedShortSet_iff.mp hs₂
  have hD₁' := mem_dyckWords_iff.mp hD₁
  have hD₂' := mem_dyckWords_iff.mp hD₂
  have ha₁ := shortHalfLen_add_L0_le hr hs₁
  have ha₂ := shortHalfLen_add_L0_le hr hs₂
  have hlen₁ : (centralBlock r short₁ ++ D₁).length = N := by
    rw [List.length_append, centralBlock_length hr, hD₁'.1, ← two_mul_shortHalfLen (fun k => (hsd₁ k).1)]; omega
  have hlen₂ : (centralBlock r short₂ ++ D₂).length = N := by
    rw [List.length_append, centralBlock_length hr, hD₂'.1, ← two_mul_shortHalfLen (fun k => (hsd₂ k).1)]; omega
  have hcb_le₁ : (centralBlock r short₁).length ≤ N := by rw [← hlen₁, List.length_append]; omega
  have hcb_le₂ : (centralBlock r short₂).length ≤ N := by rw [← hlen₂, List.length_append]; omega
  set w₁ : CircWord N := listToCirc (centralBlock r short₁ ++ D₁) hlen₁
  set w₂ : CircWord N := listToCirc (centralBlock r short₂ ++ D₂) hlen₂
  set p₁ : Fin N := ⟨centralPortPos r short₁ i₁, (centralPortPos_lt_cb short₁ i₁).trans_le hcb_le₁⟩
  set p₂ : Fin N := ⟨centralPortPos r short₂ i₂, (centralPortPos_lt_cb short₂ i₂).trans_le hcb_le₂⟩
  have hrot_eq : rot p₁ w₁ = rot p₂ w₂ := heq
  have huniq_zero : ∀ (short : Fin (r - 1) → List Bool) (hs : short ∈ boundedShortSet r L₀)
      (D : List Bool) (hD : D ∈ dyckWords (m - shortHalfLen short))
      (hlen : (centralBlock r short ++ D).length = N) (x : Fin N),
      let w : CircWord N := listToCirc (centralBlock r short ++ D) hlen
      (circMatch w x = x ∧ ∀ t : ℕ, 1 ≤ t → t ≤ 2 * L₀ + 1 → circMatch w (x - finOfNat N t) ≠ x - finOfNat N t) ↔
      x = 0 := by
    intro short hs D hD hlen x
    set w : CircWord N := listToCirc (centralBlock r short ++ D) hlen
    have hsd := mem_boundedShortSet_iff.mp hs
    have hD' := mem_dyckWords_iff.mp hD
    have ha := shortHalfLen_add_L0_le hr hs
    have hports := (assembled_sum_and_ports hr short (fun k => (hsd k).1) D hD'.2 hlen).2
    have hcb_len : (centralBlock r short).length = r + 2 * shortHalfLen short := by
      rw [centralBlock_length hr, ← two_mul_shortHalfLen (fun k => (hsd k).1)]
    constructor
    · rintro ⟨hx_port, hgap⟩
      obtain ⟨idx, hidx_val⟩ := (hports x).mp hx_port
      by_contra hx_ne0
      have hidx_pos : 1 ≤ idx.1 := by
        by_contra h0
        have : idx = ⟨0, hr⟩ := Fin.ext (by dsimp only; omega)
        rw [this, centralPortPos_zero hr] at hidx_val
        exact hx_ne0 (Fin.ext hidx_val)
      have hstep := centralPortPos_step short (k := idx.1 - 1) (by omega)
      have hk1 : (⟨idx.1 - 1 + 1, by omega⟩ : Fin r) = idx := Fin.ext (by dsimp only; omega)
      rw [hk1] at hstep
      set t : ℕ := (short ⟨idx.1 - 1, by omega⟩).length + 1
      have ht_le : t ≤ 2 * L₀ + 1 := by have := (hsd ⟨idx.1 - 1, by omega⟩).2; omega
      have hsub_val : (x - finOfNat N t).1 = centralPortPos r short ⟨idx.1 - 1, by omega⟩ := by
        have heq_fin : (⟨centralPortPos r short ⟨idx.1 - 1, by omega⟩, by omega⟩ : Fin N) + finOfNat N t = x := by
          ext; simp only [Fin.val_add, finOfNat_val]
          rw [Nat.mod_eq_of_lt (by omega : t < N), Nat.mod_eq_of_lt (by omega)]
          omega
        rw [← heq_fin, add_sub_cancel_right]
      have hprev_port : circMatch w (x - finOfNat N t) = x - finOfNat N t :=
        (hports _).mpr ⟨⟨idx.1 - 1, by omega⟩, hsub_val⟩
      exact hgap t (by omega) ht_le hprev_port
    · rintro rfl
      refine ⟨(hports 0).mpr ⟨⟨0, hr⟩, (centralPortPos_zero hr short).symm⟩, fun t ht1 htle hport => ?_⟩
      obtain ⟨idx, hidx_val⟩ := (hports _).mp hport
      have hsub_val : ((0 : Fin N) - finOfNat N t).1 = N - t := by
        have heq_fin : (⟨N - t, by omega⟩ : Fin N) + finOfNat N t = 0 := by
          ext; simp only [Fin.val_add, finOfNat_val, Fin.val_zero]
          rw [Nat.mod_eq_of_lt (by omega : t < N), show N - t + t = N by omega, Nat.mod_self]
        rw [← heq_fin, add_sub_cancel_right]
      have hlt_cb := centralPortPos_lt_cb short idx
      omega
  have hp_eq : p₁ = p₂ := by
    have h1 : circMatch (rot p₁ w₁) (-p₁) = -p₁ ∧
        ∀ t, 1 ≤ t → t ≤ 2 * L₀ + 1 → circMatch (rot p₁ w₁) (-p₁ - finOfNat N t) ≠ -p₁ - finOfNat N t := by
      have h0 := (huniq_zero short₁ hs₁ D₁ hD₁ hlen₁ 0).mpr rfl
      refine ⟨by rw [circMatch_rot, neg_add_cancel, h0.1, zero_sub], fun t ht1 htle hbad => ?_⟩
      rw [circMatch_rot] at hbad
      have harg : -p₁ - finOfNat N t + p₁ = 0 - finOfNat N t := by abel
      rw [harg] at hbad
      have := congrArg (· + p₁) hbad
      rw [sub_add_cancel] at this
      have hrhs : -p₁ - finOfNat N t + p₁ = 0 - finOfNat N t := by abel
      rw [hrhs] at this
      exact h0.2 t ht1 htle this
    rw [hrot_eq] at h1
    have h2 : circMatch w₂ (-p₁ + p₂) = -p₁ + p₂ ∧
        ∀ t, 1 ≤ t → t ≤ 2 * L₀ + 1 → circMatch w₂ ((-p₁ + p₂) - finOfNat N t) ≠ (-p₁ + p₂) - finOfNat N t := by
      refine ⟨?_, fun t ht1 htle hbad => ?_⟩
      · have h := h1.1; rw [circMatch_rot] at h
        have := congrArg (· + p₂) h; rwa [sub_add_cancel] at this
      · apply h1.2 t ht1 htle
        rw [circMatch_rot]
        have harg : -p₁ - finOfNat N t + p₂ = (-p₁ + p₂) - finOfNat N t := by abel
        rw [harg, hbad]; abel
    have hzero := (huniq_zero short₂ hs₂ D₂ hD₂ hlen₂ (-p₁ + p₂)).mp h2
    have := congrArg (p₁ + ·) hzero
    simpa [add_zero] using this.symm
  have hw_eq : w₁ = w₂ := by
    rw [hp_eq] at hrot_eq
    have := congrArg (rot (-p₂)) hrot_eq
    rwa [rot_add, rot_add, neg_add_cancel, rot_zero, rot_zero] at this
  have hlist_eq : centralBlock r short₁ ++ D₁ = centralBlock r short₂ ++ D₂ := by
    have := congrArg circToList hw_eq
    rwa [circToList_listToCirc, circToList_listToCirc] at this
  have hports_eq : ∀ i : Fin r, centralPortPos r short₁ i = centralPortPos r short₂ i := by
    have hp1 := (assembled_sum_and_ports hr short₁ (fun k => (hsd₁ k).1) D₁ hD₁'.2 hlen₁).2
    have hp2 := (assembled_sum_and_ports hr short₂ (fun k => (hsd₂ k).1) D₂ hD₂'.2 hlen₂).2
    rintro ⟨idx, hidx⟩
    induction idx with
    | zero => rw [centralPortPos_zero hr, centralPortPos_zero hr]
    | succ k ih =>
      have hprev := ih (by omega)
      have hmem1 : ∃ j : Fin r, centralPortPos r short₁ ⟨k + 1, hidx⟩ = centralPortPos r short₂ j := by
        let q : Fin N := ⟨centralPortPos r short₁ ⟨k + 1, hidx⟩,
            (centralPortPos_lt_cb short₁ ⟨k + 1, hidx⟩).trans_le hcb_le₁⟩
        have hx : circMatch w₂ q = q := by
          rw [← hw_eq]; exact (hp1 q).mpr ⟨⟨k + 1, hidx⟩, rfl⟩
        exact (hp2 q).mp hx
      have hmem2 : ∃ j : Fin r, centralPortPos r short₂ ⟨k + 1, hidx⟩ = centralPortPos r short₁ j := by
        let q : Fin N := ⟨centralPortPos r short₂ ⟨k + 1, hidx⟩,
            (centralPortPos_lt_cb short₂ ⟨k + 1, hidx⟩).trans_le hcb_le₂⟩
        have hx : circMatch w₁ q = q := by
          rw [hw_eq]; exact (hp2 q).mpr ⟨⟨k + 1, hidx⟩, rfl⟩
        exact (hp1 q).mp hx
      obtain ⟨j₂, hj₂⟩ := hmem1
      obtain ⟨j₁, hj₁⟩ := hmem2
      have hj₂_gt : k < j₂.1 := by
        by_contra hle
        have : centralPortPos r short₂ j₂ ≤ centralPortPos r short₂ ⟨k, by omega⟩ :=
          (centralPortPos_strictMono short₂).monotone (show j₂ ≤ ⟨k, by omega⟩ from by change j₂.1 ≤ k; omega)
        have hlt := centralPortPos_strictMono short₁ (show (⟨k, by omega⟩ : Fin r) < ⟨k + 1, hidx⟩ from by
          change k < k + 1; omega)
        omega
      have hj₁_gt : k < j₁.1 := by
        by_contra hle
        have : centralPortPos r short₁ j₁ ≤ centralPortPos r short₁ ⟨k, by omega⟩ :=
          (centralPortPos_strictMono short₁).monotone (show j₁ ≤ ⟨k, by omega⟩ from by change j₁.1 ≤ k; omega)
        have hlt := centralPortPos_strictMono short₂ (show (⟨k, by omega⟩ : Fin r) < ⟨k + 1, hidx⟩ from by
          change k < k + 1; omega)
        omega
      have hle1 : centralPortPos r short₂ ⟨k + 1, hidx⟩ ≤ centralPortPos r short₁ ⟨k + 1, hidx⟩ := by
        rw [hj₂]
        exact (centralPortPos_strictMono short₂).monotone (show (⟨k + 1, hidx⟩ : Fin r) ≤ j₂ from by change k + 1 ≤ j₂.1; omega)
      have hle2 : centralPortPos r short₁ ⟨k + 1, hidx⟩ ≤ centralPortPos r short₂ ⟨k + 1, hidx⟩ := by
        rw [hj₁]
        exact (centralPortPos_strictMono short₁).monotone (show (⟨k + 1, hidx⟩ : Fin r) ≤ j₁ from by change k + 1 ≤ j₁.1; omega)
      omega
  have hi_eq : i₁ = i₂ := by
    have hpv := congrArg Fin.val hp_eq
    dsimp only [p₁, p₂] at hpv
    rw [hports_eq i₁] at hpv
    exact (centralPortPos_strictMono short₂).injective hpv
  have hshort_eq : short₁ = short₂ := by
    funext k
    have hlen_k : (short₁ k).length = (short₂ k).length := by
      have s1 := centralPortPos_step short₁ (k := k.1) (by omega)
      have s2 := centralPortPos_step short₂ (k := k.1) (by omega)
      have hk_eta : (⟨k.1, by omega⟩ : Fin (r - 1)) = k := rfl
      rw [hk_eta] at s1 s2
      have e1 := hports_eq ⟨k.1, by omega⟩
      have e2 := hports_eq ⟨k.1 + 1, by omega⟩
      omega
    have hcb_len1 : centralPortPos r short₁ ⟨k.1 + 1, by omega⟩ < (centralBlock r short₁).length :=
      centralPortPos_lt_cb short₁ ⟨k.1 + 1, by omega⟩
    have hcb_len2 : centralPortPos r short₂ ⟨k.1 + 1, by omega⟩ < (centralBlock r short₂).length :=
      centralPortPos_lt_cb short₂ ⟨k.1 + 1, by omega⟩
    have hslice1 : ((centralBlock r short₁ ++ D₁).drop (centralPortPos r short₁ ⟨k.1, by omega⟩ + 1)).take (short₁ k).length = short₁ k := by
      have hstep := centralPortPos_step short₁ (k := k.1) (by omega)
      rw [← centralBlock_slice short₁ k]
      apply List.ext_getElem
      · simp; omega
      · intro j hj1 hj2
        simp only [List.getElem_take, List.getElem_drop]
        rw [List.getElem_append_left (by simp at hj2; omega)]
    have hslice2 : ((centralBlock r short₂ ++ D₂).drop (centralPortPos r short₂ ⟨k.1, by omega⟩ + 1)).take (short₂ k).length = short₂ k := by
      have hstep := centralPortPos_step short₂ (k := k.1) (by omega)
      rw [← centralBlock_slice short₂ k]
      apply List.ext_getElem
      · simp; omega
      · intro j hj1 hj2
        simp only [List.getElem_take, List.getElem_drop]
        rw [List.getElem_append_left (by simp at hj2; omega)]
    rw [← hslice1, ← hslice2, hlist_eq, hports_eq ⟨k.1, by omega⟩, hlen_k]
  subst hshort_eq
  exact ⟨hi_eq, rfl, List.append_cancel_left hlist_eq⟩

-- ============================================================================
-- 3. Local Limit for a Fixed Bounded Short-Gap Tuple (§4.2)
-- ============================================================================

/-- Inverse of `skipInterval 0 L` on `ℤ \ [0, L)`. -/
def unskipInterval (L : ℕ) (z : ℤ) : ℤ :=
  if z < 0 then z else z - (L : ℤ)

lemma unskipInterval_skipInterval (L : ℕ) (n : ℤ) :
    unskipInterval L (skipInterval 0 L n) = n := by
  unfold unskipInterval skipInterval
  split_ifs <;> omega

lemma skipInterval_unskipInterval (L : ℕ) {z : ℤ} (hz : z < 0 ∨ (L : ℤ) ≤ z) :
    skipInterval 0 L (unskipInterval L z) = z := by
  unfold unskipInterval skipInterval
  split_ifs <;> omega

lemma skipInterval_not_mem_Ico (L : ℕ) (n : ℤ) :
    ¬ (0 ≤ skipInterval 0 L n ∧ skipInterval 0 L n < (L : ℤ)) := by
  unfold skipInterval
  split_ifs <;> omega

/-- Embedding `ℤ → Fin N` sending `z ≥ 0` to `z mod N` and `z < 0` to `-((-z) mod N)`. -/
def embedFin (N : ℕ) [NeZero N] (z : ℤ) : Fin N :=
  if 0 ≤ z then finOfNat N z.toNat else -finOfNat N (-z).toNat

lemma embedFin_nonneg {N : ℕ} [NeZero N] {z : ℤ} (hz0 : 0 ≤ z) (hzN : z < (N : ℤ)) :
    (embedFin N z).1 = z.toNat := by
  unfold embedFin
  rw [if_pos hz0]
  simp only [finOfNat_val]
  exact Nat.mod_eq_of_lt (by omega)

lemma embedFin_neg {N : ℕ} [NeZero N] {z : ℤ} (hz0 : z < 0) (hzN : -(N : ℤ) < z) :
    (embedFin N z).1 = N - (-z).toNat := by
  unfold embedFin
  rw [if_neg (by omega)]
  have h1 : (⟨N - (-z).toNat, by omega⟩ : Fin N) + finOfNat N (-z).toNat = 0 := by
    ext; simp only [Fin.val_add, finOfNat_val, Fin.val_zero]
    rw [Nat.mod_eq_of_lt (by omega : (-z).toNat < N),
        show N - (-z).toNat + (-z).toNat = N by omega, Nat.mod_self]
  have h2 : -finOfNat N (-z).toNat = ⟨N - (-z).toNat, by omega⟩ := by
    have := eq_neg_of_add_eq_zero_left h1; exact this.symm
  rw [h2]

lemma embedFin_add {N : ℕ} [NeZero N] (a : ℤ) (k : ℕ) :
    embedFin N (a + (k : ℤ)) = embedFin N a + finOfNat N k := by
  induction k with
  | zero =>
    have h0 : finOfNat N 0 = 0 := by ext; simp [finOfNat]
    simp [h0]
  | succ k ih =>
    have h1 : finOfNat N 1 = 1 := by ext; simp [finOfNat]
    rw [show a + ((k + 1 : ℕ) : ℤ) = (a + (k : ℤ)) + 1 by push_cast; ring,
        finOfNat_add, h1, ← add_assoc, ← ih]
    set z := a + (k : ℤ)
    unfold embedFin
    by_cases hz : 0 ≤ z
    · rw [if_pos hz, if_pos (by omega)]
      rw [show (z + 1).toNat = z.toNat + 1 by omega, finOfNat_add, h1]
    · by_cases hz1 : z = -1
      · rw [hz1]
        simp only [show ¬ (0 : ℤ) ≤ -1 by omega, ite_false, show (-1 : ℤ) + 1 = 0 by omega, le_refl, ite_true]
        have h0 : finOfNat N 0 = 0 := by ext; simp [finOfNat]
        rw [Int.toNat_zero, h0, show (-(-1 : ℤ)).toNat = 1 by omega, h1, neg_add_cancel]
      · rw [if_neg hz, if_neg (by omega)]
        have heq : (-z).toNat = (-(z + 1)).toNat + 1 := by omega
        rw [heq, finOfNat_add, h1]; abel

lemma embedFin_injOn {N K : ℕ} [NeZero N] (hNK : 2 * K + 1 < N) :
    Set.InjOn (embedFin N) {z : ℤ | -(K : ℤ) ≤ z ∧ z ≤ (K : ℤ)} := by
  intro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ heq
  have hv := congrArg Fin.val heq
  by_cases hx0 : 0 ≤ x <;> by_cases hy0 : 0 ≤ y
  · rw [embedFin_nonneg hx0 (by omega), embedFin_nonneg hy0 (by omega)] at hv; omega
  · rw [embedFin_nonneg hx0 (by omega), embedFin_neg (by omega) (by omega)] at hv; omega
  · rw [embedFin_neg (by omega) (by omega), embedFin_nonneg hy0 (by omega)] at hv; omega
  · rw [embedFin_neg (by omega) (by omega), embedFin_neg (by omega) (by omega)] at hv; omega

/-- Alternating word `[true, false, true, false, ...]` of length `2 * m` is Dyck. -/
lemma isDyck_alternating (m : ℕ) :
    isDyck (List.ofFn (fun i : Fin (2 * m) => decide (i.1 % 2 = 0))) := by
  induction m with
  | zero => exact ⟨fun t ht => by simp at ht; subst ht; simp [wordSum], rfl⟩
  | succ m ih =>
    have heq : List.ofFn (fun i : Fin (2 * (m + 1)) => decide (i.1 % 2 = 0)) =
        List.ofFn (fun i : Fin (2 * m) => decide (i.1 % 2 = 0)) ++ [true, false] := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_ofFn]
        rw [List.getElem_append]
        by_cases hlt : i < 2 * m
        · simp [hlt]
        · have hcase : i = 2 * m ∨ i = 2 * m + 1 := by simp at hi1; omega
          rcases hcase with rfl | rfl
          · simp [show (2 * m) % 2 = 0 by omega]
          · simp [show (2 * m + 1) % 2 = 1 by omega]
    rw [heq]
    have hnil : isDyck ([] : List Bool) := ⟨fun t ht => by simp at ht; subst ht; simp [wordSum], rfl⟩
    have h2 : isDyck [true, false] := isDyck_wrap hnil
    exact isDyck_append ih h2

/-- If `s ∈ goodLine` has `u < v` and `lineMatch s u = v`, then `subword s u (v + 1)` is Dyck,
and its `matchOfDyck` agrees with `lineMatch s` on EVERY `i : Fin (v + 1 - u).toNat`! -/
lemma lineMatch_eq_matchOfDyck {s : ℤ → Bool} (hs : s ∈ goodLine) {u v : ℤ}
    (huv : u < v) (hlm : lineMatch s u = v) :
    let w := subword s u (v + 1)
    let L := (v + 1 - u).toNat
    ∃ (hw : isDyck w),
      ∀ i : Fin L,
        lineMatch s (u + (i.1 : ℤ)) =
          u + (((matchOfDyck w (subword_length s u (v + 1)) hw).perm i).1 : ℤ) := by
  intro w L
  have hsp := (lineMatch_eq_iff_of_lt hs huv).mp hlm
  have hw_split : w = true :: (subword s (u + 1) v ++ [false]) := by
    apply List.ext_getElem
    · simp [w, subword]; omega
    · intro i hi1 hi2
      rw [subword_length] at hi1
      cases i with
      | zero => simp [w, subword, hsp.1]
      | succ j =>
        simp only [w, subword, List.getElem_ofFn, List.getElem_cons_succ, List.getElem_append]
        by_cases hlt : j < (v - (u + 1)).toNat
        · simp only [List.length_ofFn, hlt, dite_true, List.getElem_ofFn]; congr 1; omega
        · have hjeq : j = (v - (u + 1)).toNat := by omega
          subst hjeq
          have hnot : ¬ (v - (u + 1)).toNat < (List.ofFn (fun i : Fin (v - (u + 1)).toNat => s (u + 1 + (i.1 : ℤ)))).length := by
            simp
          rw [dif_neg hnot]
          have hidx : u + (((v - (u + 1)).toNat + 1 : ℕ) : ℤ) = v := by omega
          rw [hidx]; simpa using hsp.2.1
  have hw : isDyck w := by rw [hw_split]; exact isDyck_wrap hsp.2.2
  refine ⟨hw, ?_⟩
  have hL_pos : 2 ≤ L := by omega
  have : NeZero (L + 1) := ⟨by omega⟩
  set w0 : CircWord (L + 1) := listToCirc (false :: w) (by simp [w, L, subword_length])
  have hw0_sum : circSum w0 = -1 := by
    rw [← wordSum_circToList, circToList_listToCirc, wordSum_cons, hw.2]; simp [signVal]
  have hw0_neg : circSum w0 < 0 := by omega
  have hopen_agree : ∀ i : Fin L, s (u + (i.1 : ℤ)) = true →
      lineMatch s (u + (i.1 : ℤ)) =
        u + (((matchOfDyck w (subword_length s u (v + 1)) hw).perm i).1 : ℤ) := by
    intro i hi
    set z := u + (i.1 : ℤ)
    have hmz_gt : z < lineMatch s z := by
      have hfwd : lineMatch s z = partnerFwd s z := by unfold lineMatch; simp [hs, hi]
      rw [hfwd]; exact ((partnerFwd_eq_iff hs hi).mp rfl).1
    have hmz_le : lineMatch s z ≤ v := by
      by_cases hi0 : i.1 = 0
      · have hz_eq : z = u := by simp [z, hi0]
        rw [hz_eq, hlm]
      · have hlt_v : z < v := by
          by_contra hge
          have hzv : z = v := by omega
          rw [hzv, hsp.2.1] at hi; cases hi
        exact (lineMatch_noncrossing hs hlm (by omega) hlt_v).2.le
    have hmz_sp := (lineMatch_eq_iff_of_lt hs hmz_gt).mp rfl
    set d : ℕ := (lineMatch s z - z).toNat
    have hd_pos : 1 ≤ d := by omega
    have hd_lt : i.1 + d < L := by omega
    have hw0_i : w0 i.succ = true := by
      simp only [w0, listToCirc, Fin.val_succ, List.getElem_cons_succ, w, subword, List.getElem_ofFn]; exact hi
    have hwalk_eq : ∀ t ≤ d + 1, circWalk w0 i.succ t = walkFwd s z t := by
      intro t ht
      unfold circWalk walkFwd walkNat
      apply Finset.sum_congr rfl
      intro j hj
      have hj_lt : j < t := Finset.mem_range.mp hj
      have hidx : (i.succ + finOfNat (L + 1) j).1 = i.1 + 1 + j := by
        simp only [Fin.val_add, Fin.val_succ, finOfNat_val]
        rw [Nat.mod_eq_of_lt (by omega : j < L + 1), Nat.mod_eq_of_lt (by omega : i.1 + 1 + j < L + 1)]
      have hw0_val : w0 (i.succ + finOfNat (L + 1) j) = s (z + (j : ℤ)) := by
        simp only [w0, listToCirc, hidx, show i.1 + 1 + j = (i.1 + j) + 1 by omega, List.getElem_cons_succ]
        simp only [w, subword, List.getElem_ofFn]; congr 1; omega
      rw [hw0_val]
    have hret0 : circWalk w0 i.succ (d + 1) = 0 := by
      rw [hwalk_eq (d + 1) le_rfl]
      have h1 := walkFwd_add s z 1 d
      have h2 := walkFwd_add s (z + 1) (d - 1) 1
      have hlen_d : d - 1 + 1 = d := by omega
      rw [hlen_d] at h2
      have hdyck0 : walkFwd s (z + 1) (d - 1) = 0 := by
        have h := hmz_sp.2.2.2; rw [wordSum_subword s (by omega)] at h
        rwa [show (lineMatch s z - (z + 1)).toNat = d - 1 by omega] at h
      have hstep_end : walkFwd s (z + 1 + ((d - 1 : ℕ) : ℤ)) 1 = -1 := by
        have hidx : z + 1 + ((d - 1 : ℕ) : ℤ) = lineMatch s z := by omega
        rw [hidx]; simp [walkFwd, walkNat, hmz_sp.2.1, signVal]
      have hstep_start : walkFwd s z 1 = 1 := by simp [walkFwd, walkNat, hi, signVal]
      rw [show 1 + d = d + 1 by omega, hstep_start, Nat.cast_one, h2, hdyck0, hstep_end] at h1
      omega
    have hpos_mid : ∀ t, 1 ≤ t → t ≤ d → 0 < circWalk w0 i.succ t := by
      intro t ht1 htd
      rw [hwalk_eq t (by omega)]
      have h1 := walkFwd_add s z 1 (t - 1)
      rw [show 1 + (t - 1) = t by omega, Nat.cast_one,
          show walkFwd s z 1 = 1 by simp [walkFwd, walkNat, hi, signVal]] at h1
      have hnn : 0 ≤ walkFwd s (z + 1) (t - 1) := by
        have h := hmz_sp.2.2.1 (t - 1) (by rw [subword_length]; omega)
        rwa [subword_take s (z + 1) (lineMatch s z) (by omega), wordSum_prefWord] at h
      omega
    have hfrd : firstReturnDist w0 i.succ = d := by
      have hfr := firstReturnDist_spec hw0_neg hw0_i
      apply le_antisymm
      · classical
        have hex := exists_firstReturn hw0_neg hw0_i
        have hval : firstReturnDist w0 i.succ = Nat.find hex := by
          unfold firstReturnDist; simp only [hex, dite_true]
        rw [hval]
        exact Nat.find_min' hex ⟨hd_pos, by omega, hret0⟩
      · by_contra hlt
        have h1 := hpos_mid (firstReturnDist w0 i.succ + 1) (by omega) (by omega)
        omega
    have hcm : circMatch w0 i.succ = ⟨i.1 + d + 1, by omega⟩ := by
      rw [circMatch_open hw0_neg hw0_i]
      unfold partnerOpen; rw [hfrd]
      ext; simp only [Fin.val_add, Fin.val_succ, finOfNat_val]
      rw [Nat.mod_eq_of_lt (by omega : d < L + 1), Nat.mod_eq_of_lt (by omega : i.1 + 1 + d < L + 1)]
      omega
    have hperm_val : ((matchOfDyck w (subword_length s u (v + 1)) hw).perm i).1 = i.1 + d := by
      have hsucc : ((matchOfDyck w (subword_length s u (v + 1)) hw).perm i).succ = circMatch w0 i.succ := by
        unfold matchOfDyck; dsimp only [Equiv.coe_fn_mk]; exact Fin.succ_pred _ _
      have hval := congrArg Fin.val (hsucc.trans hcm)
      simp only [Fin.val_succ] at hval; omega
    rw [hperm_val]; omega
  intro i
  cases hsi : s (u + (i.1 : ℤ))
  · set z := u + (i.1 : ℤ)
    have hmz_lt : lineMatch s z < z := by
      have hne : lineMatch s z ≠ z := lineMatch_ne_self hs z
      by_contra hge
      have hgt : z < lineMatch s z := lt_of_le_of_ne (not_lt.mp hge) hne.symm
      have hspz := (lineMatch_eq_iff_of_lt hs hgt).mp rfl
      rw [hsi] at hspz; cases hspz.1
    have hmz_ge : u ≤ lineMatch s z := by
      by_cases hiv : u + (i.1 : ℤ) = v
      · have hsq : lineMatch s v = u := by
          rw [← hlm]; change (lineMatch s * lineMatch s) u = u; rw [lineMatch_sq_one]; rfl
        rw [show z = v from hiv, hsq]
      · exact (lineMatch_noncrossing hs hlm (by
          by_contra hle; have hzu : z = u := by omega
          have hsu : s u = false := by rw [← hzu]; exact hsi
          rw [hsp.1] at hsu; cases hsu)
          (by omega)).1.le
    set j : Fin L := ⟨(lineMatch s z - u).toNat, by omega⟩
    have hj_eq : u + (j.1 : ℤ) = lineMatch s z := by simp only [j]; omega
    have hlm_j : lineMatch s (u + (j.1 : ℤ)) = z := by
      rw [hj_eq]; change (lineMatch s * lineMatch s) z = z; rw [lineMatch_sq_one]; rfl
    have hsj : s (u + (j.1 : ℤ)) = true :=
      ((lineMatch_eq_iff_of_lt hs (by omega)).mp hlm_j).1
    have hag := hopen_agree j hsj
    rw [hlm_j] at hag
    have hperm_j : (matchOfDyck w (subword_length s u (v + 1)) hw).perm j = i :=
      Fin.ext (by omega)
    have hperm_i : (matchOfDyck w (subword_length s u (v + 1)) hw).perm i = j := by
      rw [← hperm_j]; exact (matchOfDyck w (subword_length s u (v + 1)) hw).invol j
    rw [hperm_i, hj_eq]
  · exact hopen_agree i hsi

/-- Internal matching permutation of the central block `centralBlock r short` (length `L = r + 2a`):
fixes the `r` ports `centralPortPos r short i` and matches each `short k` internally! -/
noncomputable def centralPerm {r : ℕ} (hr : 1 ≤ r) (short : Fin (r - 1) → List Bool) :
    Equiv.Perm (Fin (centralBlock r short).length) :=
  haveI : NeZero (centralBlock r short).length := ⟨by rw [centralBlock_length hr]; omega⟩
  circMatch (listToCirc (centralBlock r short) rfl)

lemma centralPerm_sq_one {r : ℕ} (hr : 1 ≤ r) (short : Fin (r - 1) → List Bool) :
    centralPerm hr short * centralPerm hr short = 1 := by
  have : NeZero (centralBlock r short).length := ⟨by rw [centralBlock_length hr]; omega⟩
  exact circMatch_sq_one _

lemma centralPerm_fixed_iff {r : ℕ} (hr : 1 ≤ r) (short : Fin (r - 1) → List Bool)
    (hshort : ∀ k, isDyck (short k)) (x : Fin (centralBlock r short).length) :
    centralPerm hr short x = x ↔ ∃ i : Fin r, x.1 = centralPortPos r short i := by
  have : NeZero (centralBlock r short).length := ⟨by rw [centralBlock_length hr]; omega⟩
  have hnil : isDyck ([] : List Bool) := ⟨fun t ht => by simp at ht; subst ht; simp [wordSum], rfl⟩
  have hlen : (centralBlock r short ++ []).length = (centralBlock r short).length := by simp
  have hbase := (assembled_sum_and_ports hr short hshort [] hnil hlen).2 x
  have heq : listToCirc (centralBlock r short ++ []) hlen = listToCirc (centralBlock r short) rfl := by
    funext i; simp [listToCirc]
  rw [heq] at hbase
  exact hbase

/-- For ANY Dyck word `D` appended to `centralBlock r short`, `circMatch` on the assembled circular word
agrees with `centralPerm` on EVERY site of the central block `[0, L)`! -/
lemma circMatch_assembled_central {r N : ℕ} [NeZero N] (hr : 1 ≤ r)
    (short : Fin (r - 1) → List Bool) (hshort : ∀ k, isDyck (short k))
    (D : List Bool) (hD : isDyck D) (hlen : (centralBlock r short ++ D).length = N)
    (x : Fin (centralBlock r short).length) :
    circMatch (listToCirc (centralBlock r short ++ D) hlen)
        ⟨x.1, x.2.trans_le (by rw [← hlen, List.length_append]; omega)⟩ =
      ⟨(centralPerm hr short x).1,
        (centralPerm hr short x).2.trans_le (by rw [← hlen, List.length_append]; omega)⟩ := by
  have hcb_le : (centralBlock r short).length ≤ N := by rw [← hlen, List.length_append]; omega
  let L := (centralBlock r short).length
  have : NeZero L := ⟨by dsimp only [L]; rw [centralBlock_length hr]; omega⟩
  set w := listToCirc (centralBlock r short ++ D) hlen
  set wcb := listToCirc (centralBlock r short) rfl
  have hbase := assembled_sum_and_ports hr short hshort D hD hlen
  have hneg_w : circSum w < 0 := by rw [hbase.1]; omega
  have hnil : isDyck ([] : List Bool) := ⟨fun t ht => by simp at ht; subst ht; simp [wordSum], rfl⟩
  have hcb_base := assembled_sum_and_ports hr short hshort [] hnil (by simp : (centralBlock r short ++ []).length = (centralBlock r short).length)
  have hwcb_eq : listToCirc (centralBlock r short ++ []) (by simp) = wcb := by
    funext i; simp [wcb, listToCirc]
  rw [hwcb_eq] at hcb_base
  have hneg_cb : circSum wcb < 0 := by rw [hcb_base.1]; omega
  by_cases hport : ∃ i : Fin r, x.1 = centralPortPos r short i
  · have h1 := (hbase.2 ⟨x.1, x.2.trans_le hcb_le⟩).mpr hport
    have h2 := (centralPerm_fixed_iff hr short hshort x).mpr hport
    apply Fin.ext
    change (circMatch w ⟨x.1, x.2.trans_le hcb_le⟩).1 = (centralPerm hr short x).1
    rw [h1, h2]
  · have hex_k : ∃ k : Fin (r - 1),
        centralPortPos r short ⟨k.1, by omega⟩ < x.1 ∧ x.1 < centralPortPos r short ⟨k.1 + 1, by omega⟩ := by
      have hx_le : x.1 ≤ centralPortPos r short ⟨r - 1, by omega⟩ := by
        rw [centralPortPos_last hr]; exact Nat.le_sub_one_of_lt x.2
      have hx0 : 0 < x.1 := by
        by_contra h0; apply hport; exact ⟨⟨0, hr⟩, by rw [centralPortPos_zero hr]; omega⟩
      have hne : ((Finset.univ : Finset (Fin r)).filter (fun i => centralPortPos r short i < x.1)).Nonempty :=
        ⟨⟨0, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [centralPortPos_zero hr]; omega⟩⟩
      let i0 := ((Finset.univ : Finset (Fin r)).filter (fun i => centralPortPos r short i < x.1)).max' hne
      have hi0_lt : centralPortPos r short i0 < x.1 := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
      have hi0_lt_r : i0.1 + 1 < r := by
        by_contra hge
        have : i0 = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [this] at hi0_lt; omega
      have hnext_ge : x.1 ≤ centralPortPos r short ⟨i0.1 + 1, hi0_lt_r⟩ := by
        by_contra hgt
        have hmem : (⟨i0.1 + 1, hi0_lt_r⟩ : Fin r) ∈
            (Finset.univ : Finset (Fin r)).filter (fun i => centralPortPos r short i < x.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hle := Finset.le_max' _ _ hmem
        change i0.1 + 1 ≤ i0.1 at hle; omega
      have hnext_ne : x.1 ≠ centralPortPos r short ⟨i0.1 + 1, hi0_lt_r⟩ :=
        fun heq => hport ⟨⟨i0.1 + 1, hi0_lt_r⟩, heq⟩
      have hi0_eta : (⟨i0.1, by omega⟩ : Fin r) = i0 := rfl
      refine ⟨⟨i0.1, by omega⟩, ?_, ?_⟩
      · simpa [hi0_eta] using hi0_lt
      · exact lt_of_le_of_ne hnext_ge hnext_ne
    obtain ⟨k, hkx1, hkx2⟩ := hex_k
    set p0 := centralPortPos r short ⟨k.1, by omega⟩
    have hstep := centralPortPos_step short (k := k.1) (by omega)
    have hk_eta : (⟨k.1, by omega⟩ : Fin (r - 1)) = k := rfl
    rw [hk_eta] at hstep
    set sLen := (short k).length
    have hp1_lt_L : p0 + 1 + sLen < L := by
      have := centralPortPos_lt_cb short ⟨k.1 + 1, by omega⟩; omega
    have hpref_w : (circToList (rot ⟨p0 + 1, by omega⟩ w)).take sLen = short k := by
      rw [circToList_rot, circToList_listToCirc]
      have hlen_p : p0 + 1 ≤ (centralBlock r short ++ D).length := by omega
      rw [List.rotate_eq_drop_append_take hlen_p, List.take_append_of_le_length (by simp; omega)]
      rw [← centralBlock_slice short k]
      apply List.ext_getElem
      · simp; omega
      · intro j hj1 hj2
        simp only [List.getElem_take, List.getElem_drop]
        rw [List.getElem_append_left (by simp at hj2; omega)]
    have hpref_cb : (circToList (rot ⟨p0 + 1, by omega⟩ wcb)).take sLen = short k := by
      rw [circToList_rot, circToList_listToCirc]
      have hlen_p : p0 + 1 ≤ (centralBlock r short).length := by omega
      rw [List.rotate_eq_drop_append_take hlen_p, List.take_append_of_le_length (by simp; omega)]
      exact centralBlock_slice short k
    set j : Fin sLen := ⟨x.1 - (p0 + 1), by omega⟩
    have hcm_w := circMatch_dyck_prefix (by rw [circSum_rot]; exact hneg_w) (by omega : sLen < N) rfl (hshort k) hpref_w j
    have hcm_cb := circMatch_dyck_prefix (by rw [circSum_rot]; exact hneg_cb) (by omega : sLen < L) rfl (hshort k) hpref_cb j
    rw [circMatch_rot] at hcm_w hcm_cb
    have hadd_w : (⟨j.1, by omega⟩ : Fin N) + ⟨p0 + 1, by omega⟩ = ⟨x.1, x.2.trans_le hcb_le⟩ := by
      ext; simp only [Fin.val_add, j]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hadd_cb : (⟨j.1, by omega⟩ : Fin L) + ⟨p0 + 1, by omega⟩ = x := by
      ext; simp only [Fin.val_add, j]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hadd_w] at hcm_w; rw [hadd_cb] at hcm_cb
    have hw_val := eq_add_of_sub_eq hcm_w
    have hcb_val := eq_add_of_sub_eq hcm_cb
    have h1 := congrArg Fin.val hw_val
    have h2 := congrArg Fin.val hcb_val
    simp only [Fin.val_add] at h1 h2
    have hlt_sLen : ((matchOfDyck (short k) rfl (hshort k)).perm j).1 < sLen := Fin.is_lt _
    rw [Nat.mod_eq_of_lt (by omega)] at h1 h2
    apply Fin.ext
    change (circMatch w ⟨x.1, x.2.trans_le hcb_le⟩).1 = (circMatch wcb x).1
    rw [h1, h2]

/-- Limit dihedral layer involution `alphaLim` on `ℤ × Bool` for a fixed central block `short`. -/
noncomputable def alphaLim {r : ℕ} (hr : 1 ≤ r) (short : Fin (r - 1) → List Bool)
    (ω : NoodleSpace) : Equiv.Perm (ℤ × Bool) :=
  let L := (centralBlock r short).length
  let f : ℤ × Bool → ℤ × Bool := fun p =>
    if p.2 then (lineMatch (upperWord ω) p.1, true)
    else if h : 0 ≤ p.1 ∧ p.1 < (L : ℤ) then
      (((centralPerm hr short ⟨p.1.toNat, by omega⟩).1 : ℤ), false)
    else (skipInterval 0 L (lineMatch (lowerWord ω) (unskipInterval L p.1)), false)
  { toFun := f
    invFun := f
    left_inv := by
      rintro ⟨z, b⟩
      cases b with
      | true =>
        simp only [f, ite_true]
        have hsq : lineMatch (upperWord ω) (lineMatch (upperWord ω) z) = z := by
          change (lineMatch (upperWord ω) * lineMatch (upperWord ω)) z = z
          rw [lineMatch_sq_one]; rfl
        rw [hsq]
      | false =>
        dsimp only [f]
        simp only [Bool.false_eq_true, ite_false]
        by_cases hz : 0 ≤ z ∧ z < (L : ℤ)
        · rw [dif_pos hz]
          have hlt := (centralPerm hr short ⟨z.toNat, by omega⟩).2
          have hz' : 0 ≤ ((centralPerm hr short ⟨z.toNat, by omega⟩).1 : ℤ) ∧
              ((centralPerm hr short ⟨z.toNat, by omega⟩).1 : ℤ) < (L : ℤ) := ⟨Nat.cast_nonneg _, by omega⟩
          rw [dif_pos hz']
          congr 1
          have hsq : centralPerm hr short (centralPerm hr short ⟨z.toNat, by omega⟩) = ⟨z.toNat, by omega⟩ := by
            change (centralPerm hr short * centralPerm hr short) _ = _; rw [centralPerm_sq_one]; rfl
          have heq_fin : (⟨(((centralPerm hr short ⟨z.toNat, by omega⟩).1 : ℤ)).toNat, by omega⟩ : Fin L) =
              centralPerm hr short ⟨z.toNat, by omega⟩ := Fin.ext (by simp)
          rw [heq_fin, hsq]; simp; omega
        · rw [dif_neg hz]
          simp only [Bool.false_eq_true, ite_false]
          rw [dif_neg (skipInterval_not_mem_Ico L _), unskipInterval_skipInterval]
          have hsq : lineMatch (lowerWord ω) (lineMatch (lowerWord ω) (unskipInterval L z)) = unskipInterval L z := by
            change (lineMatch (lowerWord ω) * lineMatch (lowerWord ω)) _ = _; rw [lineMatch_sq_one]; rfl
          rw [hsq, skipInterval_unskipInterval L (by omega)]
    right_inv := by
      rintro ⟨z, b⟩
      cases b with
      | true =>
        simp only [f, ite_true]
        have hsq : lineMatch (upperWord ω) (lineMatch (upperWord ω) z) = z := by
          change (lineMatch (upperWord ω) * lineMatch (upperWord ω)) z = z
          rw [lineMatch_sq_one]; rfl
        rw [hsq]
      | false =>
        dsimp only [f]
        simp only [Bool.false_eq_true, ite_false]
        by_cases hz : 0 ≤ z ∧ z < (L : ℤ)
        · rw [dif_pos hz]
          have hlt := (centralPerm hr short ⟨z.toNat, by omega⟩).2
          have hz' : 0 ≤ ((centralPerm hr short ⟨z.toNat, by omega⟩).1 : ℤ) ∧
              ((centralPerm hr short ⟨z.toNat, by omega⟩).1 : ℤ) < (L : ℤ) := ⟨Nat.cast_nonneg _, by omega⟩
          rw [dif_pos hz']
          congr 1
          have hsq : centralPerm hr short (centralPerm hr short ⟨z.toNat, by omega⟩) = ⟨z.toNat, by omega⟩ := by
            change (centralPerm hr short * centralPerm hr short) _ = _; rw [centralPerm_sq_one]; rfl
          have heq_fin : (⟨(((centralPerm hr short ⟨z.toNat, by omega⟩).1 : ℤ)).toNat, by omega⟩ : Fin L) =
              centralPerm hr short ⟨z.toNat, by omega⟩ := Fin.ext (by simp)
          rw [heq_fin, hsq]; simp; omega
        · rw [dif_neg hz]
          simp only [Bool.false_eq_true, ite_false]
          rw [dif_neg (skipInterval_not_mem_Ico L _), unskipInterval_skipInterval]
          have hsq : lineMatch (lowerWord ω) (lineMatch (lowerWord ω) (unskipInterval L z)) = unskipInterval L z := by
            change (lineMatch (lowerWord ω) * lineMatch (lowerWord ω)) _ = _; rw [lineMatch_sq_one]; rfl
          rw [hsq, skipInterval_unskipInterval L (by omega)] }

lemma alphaLim_sq_one {r : ℕ} (hr : 1 ≤ r) (short : Fin (r - 1) → List Bool) (ω : NoodleSpace) :
    alphaLim hr short ω * alphaLim hr short ω = 1 := by
  apply Equiv.Perm.ext; intro p
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  exact (alphaLim hr short ω).left_inv p

noncomputable def gLim {r : ℕ} (hr : 1 ≤ r) (short : Fin (r - 1) → List Bool)
    (ω : NoodleSpace) : Equiv.Perm (ℤ × Bool) :=
  alphaLim hr short ω * siteFlip ℤ

/-- Measurability of `(gLim hr short ω ^ t) x`. -/
lemma measurable_gLim_pow {r : ℕ} (hr : 1 ≤ r) (short : Fin (r - 1) → List Bool)
    (t : ℕ) (x : ℤ × Bool) :
    Measurable (fun ω : NoodleSpace => (gLim hr short ω ^ t) x) := by
  have hα_meas : ∀ y : ℤ × Bool, Measurable (fun ω : NoodleSpace => alphaLim hr short ω y) := by
    rintro ⟨z, b⟩
    cases b with
    | true =>
      exact ((measurable_lineMatch_apply z).comp measurable_upperWord).prodMk measurable_const
    | false =>
      dsimp only [alphaLim, Equiv.coe_fn_mk]
      simp only [Bool.false_eq_true, ite_false]
      by_cases hz : 0 ≤ z ∧ z < ((centralBlock r short).length : ℤ)
      · simp only [hz, dite_true]; exact measurable_const
      · simp only [hz, dite_false]
        exact ((measurable_of_countable (skipInterval 0 (centralBlock r short).length)).comp
          ((measurable_lineMatch_apply (unskipInterval (centralBlock r short).length z)).comp
            measurable_lowerWord)).prodMk measurable_const
  induction t generalizing x with
  | zero => exact measurable_const
  | succ t ih =>
    have heq : (fun ω : NoodleSpace => (gLim hr short ω ^ (t + 1)) x) =
        fun ω => alphaLim hr short ω (siteFlip ℤ ((gLim hr short ω ^ t) x)) := by
      funext ω; rw [pow_succ']; rfl
    rw [heq]
    have hstep_meas : ∀ p : ℤ × Bool, Measurable (fun ω : NoodleSpace => alphaLim hr short ω (siteFlip ℤ p)) :=
      fun p => hα_meas (siteFlip ℤ p)
    intro s _
    have hpre : (fun ω : NoodleSpace => alphaLim hr short ω (siteFlip ℤ ((gLim hr short ω ^ t) x))) ⁻¹' s =
        ⋃ p : ℤ × Bool, ({ω | (gLim hr short ω ^ t) x = p} ∩ {ω | alphaLim hr short ω (siteFlip ℤ p) ∈ s}) := by
      ext ω; simp
    rw [hpre]
    exact MeasurableSet.iUnion (fun p =>
      (ih x (MeasurableSet.singleton p)).inter (hstep_meas p (MeasurableSet.of_discrete)))

/-- The `r` lower ports of `centralBlock r short` embedded in `ℤ × Bool`. -/
def centralPortsZ {r : ℕ} (short : Fin (r - 1) → List Bool) : Finset (ℤ × Bool) :=
  (Finset.univ : Finset (Fin r)).image (fun i => ((centralPortPos r short i : ℤ), false))

lemma centralPortsZ_card {r : ℕ} (short : Fin (r - 1) → List Bool) :
    (centralPortsZ short).card = r := by
  unfold centralPortsZ
  rw [Finset.card_image_of_injective _ (fun a b h => by
    have hv := congrArg Prod.fst h; dsimp only at hv
    exact (centralPortPos_strictMono short).injective (by omega)), Finset.card_univ, Fintype.card_fin]

lemma alphaLim_fixed_iff_of_good {r : ℕ} (hr : 1 ≤ r) (short : Fin (r - 1) → List Bool)
    (hshort : ∀ k, isDyck (short k)) {ω : NoodleSpace} (hω : ω ∈ goodNoodle) (p : ℤ × Bool) :
    alphaLim hr short ω p = p ↔ p ∈ centralPortsZ short := by
  rcases p with ⟨z, b⟩
  cases b with
  | true =>
    simp only [centralPortsZ, Finset.mem_image, Finset.mem_univ, Prod.mk.injEq,
      Bool.false_eq_true, and_false, exists_false, iff_false]
    intro h
    have hz : lineMatch (upperWord ω) z = z := congrArg Prod.fst h
    exact lineMatch_ne_self hω.1 z hz
  | false =>
    dsimp only [alphaLim, Equiv.coe_fn_mk]
    simp only [Bool.false_eq_true, ite_false]
    by_cases hz : 0 ≤ z ∧ z < ((centralBlock r short).length : ℤ)
    · rw [dif_pos hz]
      simp only [Prod.mk.injEq, and_true, centralPortsZ, Finset.mem_image, Finset.mem_univ, true_and]
      have hfix := centralPerm_fixed_iff hr short hshort ⟨z.toNat, by omega⟩
      constructor
      · intro h
        have hval : (centralPerm hr short ⟨z.toNat, by omega⟩).1 = z.toNat := by omega
        have hfin : centralPerm hr short ⟨z.toNat, by omega⟩ = ⟨z.toNat, by omega⟩ := Fin.ext hval
        obtain ⟨i, hi⟩ := hfix.mp hfin
        exact ⟨i, by omega⟩
      · rintro ⟨i, hi⟩
        have hi' : z.toNat = centralPortPos r short i := by omega
        have hfin := hfix.mpr ⟨i, hi'⟩
        rw [hfin]; dsimp only; omega
    · rw [dif_neg hz]
      simp only [Prod.mk.injEq, and_true, centralPortsZ, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro h
        have heq := skipInterval_injective 0 (centralBlock r short).length
          (h.trans (skipInterval_unskipInterval _ (by omega)).symm)
        exact (lineMatch_ne_self hω.2.1 _ heq).elim
      · rintro ⟨i, hi⟩
        have hlt := centralPortPos_lt_cb short i
        omega

/-- External projection compressing out `[0, L)` from the lower layer and keeping the upper layer intact. -/
def projExt (L : ℕ) (ω : NoodleSpace) : NoodleSpace :=
  fun p => if p.2 then ω p else ω (skipInterval 0 L p.1, false)

lemma measurable_projExt (L : ℕ) : Measurable (projExt L) :=
  Measurable.of_eval (fun ⟨z, b⟩ => by
    cases b
    · exact measurable_pi_apply (skipInterval 0 L z, false)
    · exact measurable_pi_apply (z, true))

lemma noodleMeasure_map_projExt (L : ℕ) : noodleMeasure.map (projExt L) = noodleMeasure := by
  let g : ℤ × Bool → ℤ × Bool := fun p => if p.2 then p else (skipInterval 0 L p.1, false)
  have hg_inj : Function.Injective g := by
    rintro ⟨z₁, b₁⟩ ⟨z₂, b₂⟩ h
    cases b₁ <;> cases b₂ <;> simp only [g, ite_true, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
    · exact Prod.ext (skipInterval_injective 0 L h.1) rfl
    · cases h.2
    · cases h.2
    · exact Prod.ext h.1 rfl
  have hfun : projExt L = fun f a => f (g a) := by
    funext f ⟨z, b⟩; cases b <;> rfl
  rw [hfun]
  exact fairProd_map_comp_inj hg_inj

open Classical in
/-- **Almost-sure ray bound in the limit system `gLim`:**
Assuming `EInf ε ≤ h` a.s. with `r % 2 = ε`, almost surely under `noodleMeasure`,
at most `h` of the `r` lower ports in `centralPortsZ short` have an infinite `gLim`-orbit! -/
theorem ae_card_inf_gLim_le {ε h r : ℕ} (hε : ε < 2) (hr : 1 ≤ r) (hr_par : r % 2 = ε)
    (hE : ∀ᵐ ω ∂noodleMeasure, EInf ε ω ≤ (h : ℕ∞))
    (short : Fin (r - 1) → List Bool) (hshort : ∀ k, isDyck (short k)) :
    noodleMeasure {ω | ((centralPortsZ short).filter
        (fun p => (gOrbit (gLim hr short ω) p).Infinite)).card ≤ h} = 1 := by
  classical
  set L := (centralBlock r short).length
  have hL_eq : L = r + 2 * shortHalfLen short := by
    rw [show L = (centralBlock r short).length from rfl, centralBlock_length hr, ← two_mul_shortHalfLen hshort]
  have hL_pos : 1 ≤ L := by omega
  have hL_par : L % 2 = ε := by omega
  set GoodInf : Set NoodleSpace :=
    {ω | ((centralPortsZ short).filter (fun p => (gOrbit (gLim hr short ω) p).Infinite)).card ≤ h}
  have hinf_meas : ∀ p : ℤ × Bool, MeasurableSet {ω | (gOrbit (gLim hr short ω) p).Infinite} := by
    intro p
    have hcompl_eq : {ω | (gOrbit (gLim hr short ω) p).Infinite}ᶜ =
        ⋃ n : ℕ, {ω | (gLim hr short ω ^ (n + 1)) p = p} := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.not_infinite, Set.mem_iUnion]
      constructor
      · intro hfin
        have hnotinj : ¬ Function.Injective (fun k : ℕ => (gLim hr short ω ^ k) p) := by
          intro hinj
          have hsub : Set.range (fun k : ℕ => (gLim hr short ω ^ k) p) ⊆ gOrbit (gLim hr short ω) p := by
            rintro _ ⟨k, rfl⟩; exact ⟨(k : ℤ), by simp⟩
          exact (Set.infinite_range_of_injective hinj).mono hsub hfin
        rw [Function.Injective] at hnotinj; push Not at hnotinj
        obtain ⟨a, b, hab, hne⟩ := hnotinj
        wlog hlt : a < b generalizing a b
        · exact this b a hab.symm hne.symm (by omega)
        refine ⟨b - a - 1, ?_⟩
        rw [show b - a - 1 + 1 = b - a by omega]
        have h1 := congrArg (fun q => ((gLim hr short ω ^ a)⁻¹ : Equiv.Perm (ℤ × Bool)) q) hab
        change ((gLim hr short ω ^ a)⁻¹ * gLim hr short ω ^ a) p =
            ((gLim hr short ω ^ a)⁻¹ * gLim hr short ω ^ b) p at h1
        rw [inv_mul_cancel] at h1
        have hba : (gLim hr short ω ^ a)⁻¹ * gLim hr short ω ^ b = gLim hr short ω ^ (b - a) := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add,
              show -(a : ℤ) + (b : ℤ) = ((b - a : ℕ) : ℤ) by omega, zpow_natCast]
        rw [hba] at h1; exact h1.symm
      · rintro ⟨n, hn⟩
        have hsub : gOrbit (gLim hr short ω) p ⊆
            ((Finset.range (n + 1)).image (fun t => (gLim hr short ω ^ t) p) : Set (ℤ × Bool)) := by
          rintro _ ⟨k, rfl⟩
          set rem : ℕ := (k % ((n + 1 : ℕ) : ℤ)).toNat
          have hrem_lt : rem < n + 1 := by
            have := Int.emod_nonneg k (by omega : ((n + 1 : ℕ) : ℤ) ≠ 0)
            have := Int.emod_lt_of_pos k (by omega : 0 < ((n + 1 : ℕ) : ℤ))
            omega
          simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
          refine ⟨rem, hrem_lt, ?_⟩
          have hper_z : ∀ q : ℤ, (gLim hr short ω ^ (((n + 1 : ℕ) : ℤ) * q)) p = p := by
            intro q
            induction q using Int.induction_on with
            | zero => simp
            | succ m ih =>
              rw [mul_add, mul_one, add_comm, zpow_add]
              change (gLim hr short ω ^ ((n + 1 : ℕ) : ℤ)) ((gLim hr short ω ^ (((n + 1 : ℕ) : ℤ) * (m : ℤ))) p) = p
              rw [ih, zpow_natCast, hn]
            | pred m ih =>
              rw [mul_sub, mul_one, sub_eq_add_neg, add_comm, zpow_add]
              change (gLim hr short ω ^ (-((n + 1 : ℕ) : ℤ))) ((gLim hr short ω ^ (((n + 1 : ℕ) : ℤ) * -(m : ℤ))) p) = p
              rw [ih]
              have h1 := congrArg (fun q => (gLim hr short ω ^ (-((n + 1 : ℕ) : ℤ))) q) hn.symm
              change (gLim hr short ω ^ (-((n + 1 : ℕ) : ℤ))) p =
                  (gLim hr short ω ^ (-((n + 1 : ℕ) : ℤ)) * gLim hr short ω ^ ((n + 1 : ℕ) : ℤ)) p at h1
              rw [← zpow_add, neg_add_cancel, zpow_zero] at h1; exact h1
          have hdiv : k = ((n + 1 : ℕ) : ℤ) * (k / ((n + 1 : ℕ) : ℤ)) + (rem : ℤ) := by
            have := Int.emod_nonneg k (by omega : ((n + 1 : ℕ) : ℤ) ≠ 0)
            have := Int.mul_ediv_add_emod k ((n + 1 : ℕ) : ℤ); omega
          conv_rhs => rw [hdiv, add_comm, zpow_add]
          change (gLim hr short ω ^ rem) p =
              (gLim hr short ω ^ (rem : ℤ)) ((gLim hr short ω ^ (((n + 1 : ℕ) : ℤ) * (k / ((n + 1 : ℕ) : ℤ)))) p)
          rw [hper_z, zpow_natCast]
        exact (Finset.finite_toSet _).subset hsub
    rw [← compl_compl {ω | (gOrbit (gLim hr short ω) p).Infinite}, hcompl_eq]
    exact (MeasurableSet.iUnion (fun n => (measurable_gLim_pow hr short (n + 1) p) (MeasurableSet.singleton p))).compl
  have hGood_meas : MeasurableSet GoodInf := by
    have heq : GoodInf = ⋃ S ∈ (centralPortsZ short).powerset.filter (fun S => S.card ≤ h),
        (⋂ p ∈ S, {ω | (gOrbit (gLim hr short ω) p).Infinite}) ∩
        (⋂ p ∈ centralPortsZ short \ S, {ω | (gOrbit (gLim hr short ω) p).Infinite}ᶜ) := by
      ext ω
      simp only [GoodInf, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
        Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Finset.mem_sdiff]
      constructor
      · intro hcard
        refine ⟨(centralPortsZ short).filter (fun p => (gOrbit (gLim hr short ω) p).Infinite),
          ⟨Finset.filter_subset _ _, hcard⟩, fun p hp => (Finset.mem_filter.mp hp).2,
          fun p hp => by simp only [Finset.mem_filter] at hp; exact fun hi => hp.2 ⟨hp.1, hi⟩⟩
      · rintro ⟨S, ⟨hSsub, hScard⟩, h1, h2⟩
        have hsub : (centralPortsZ short).filter (fun p => (gOrbit (gLim hr short ω) p).Infinite) ⊆ S := by
          intro p hp
          by_contra hnot
          exact h2 p ⟨(Finset.mem_filter.mp hp).1, hnot⟩ (Finset.mem_filter.mp hp).2
        exact (Finset.card_le_card hsub).trans hScard
    rw [heq]
    exact Finset.measurableSet_biUnion _ (fun S _ =>
      (Finset.measurableSet_biInter _ (fun p _ => hinf_meas p)).inter
        (Finset.measurableSet_biInter _ (fun p _ => (hinf_meas p).compl)))
  let J : Finset ℤ := Finset.Ico 0 (L : ℤ)
  let S_J : Finset (ℤ × Bool) := J ×ˢ {false}
  let patJ : ℤ × Bool → Bool := fun p =>
    if ε = 0 then decide (p.1.toNat % 2 = 0)
    else if p.1 = 0 then false else decide ((p.1.toNat - 1) % 2 = 0)
  let C_J : Set NoodleSpace := cyl S_J patJ
  have hdet : ∀ ω : NoodleSpace, ω ∈ goodNoodle → ω ∈ C_J → EInf ε ω ≤ (h : ℕ∞) → projExt L ω ∈ GoodInf := by
    intro ω hω hCJ hEω
    have hagree : ∀ x : ℤ × Bool, x.1 ∉ J → alphaLim hr short (projExt L ω) x = alphaInf ε ω x := by
      rintro ⟨z, b⟩ hz
      have hz_out : z < 0 ∨ (L : ℤ) ≤ z := by
        simp only [J, Finset.mem_Ico] at hz; omega
      cases b with
      | true => rfl
      | false =>
        dsimp only [alphaLim, alphaInf, Equiv.coe_fn_mk]
        simp only [Bool.false_eq_true, ite_false]
        rw [dif_neg (by omega : ¬ (0 ≤ z ∧ z < (L : ℤ)))]
        congr 1
        by_cases hε0 : ε = 0
        · have hmod0 : ε % 2 = 0 := by omega
          rw [if_pos hmod0]
          have hsub_alt : subword (lowerWord ω) 0 (0 + (L : ℤ)) =
              List.ofFn (fun i : Fin (2 * (L / 2)) => decide (i.1 % 2 = 0)) := by
            apply List.ext_getElem
            · simp [subword]; omega
            · intro i hi1 hi2
              simp only [subword, List.getElem_ofFn]
              have hi_lt : i < L := by rw [subword_length] at hi1; omega
              have hmem : ((i : ℤ), false) ∈ S_J := Finset.mem_product.mpr
                ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Finset.mem_singleton_self _⟩
              have hval := mem_cyl_iff.mp hCJ ((i : ℤ), false) hmem
              simpa [lowerWord, patJ, hε0] using hval
          have hdyck : isDyck (subword (lowerWord ω) 0 (0 + (L : ℤ))) := by
            rw [hsub_alt]; exact isDyck_alternating (L / 2)
          have hsk := (lineMatch_skipInterval hω.2.1 0 L hdyck).2 (unskipInterval L z)
          rw [skipInterval_unskipInterval L hz_out] at hsk
          exact hsk.symm
        · have hε1 : ε = 1 := by omega
          have hmod1 : ε % 2 ≠ 0 := by omega
          rw [if_neg hmod1]
          have hsub_alt : subword (compressZero (lowerWord ω)) 0 (0 + ((L - 1 : ℕ) : ℤ)) =
              List.ofFn (fun i : Fin (2 * ((L - 1) / 2)) => decide (i.1 % 2 = 0)) := by
            apply List.ext_getElem
            · simp [subword]; omega
            · intro i hi1 hi2
              simp only [subword, List.getElem_ofFn]
              have hi_lt : i < L - 1 := by rw [subword_length] at hi1; omega
              have hmem : ((i : ℤ) + 1, false) ∈ S_J := Finset.mem_product.mpr
                ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Finset.mem_singleton_self _⟩
              have hval := mem_cyl_iff.mp hCJ ((i : ℤ) + 1, false) hmem
              have hsk0 : skipZeroMap (0 + (i : ℤ)) = (i : ℤ) + 1 := by
                unfold skipZeroMap skipInterval; rw [if_neg (by omega)]; ring
              simp only [compressZero, lowerWord, hsk0]
              rw [hval]
              simp only [patJ, hε0, ite_false, show ((i : ℤ) + 1) ≠ 0 by omega,
                show ((i : ℤ) + 1).toNat - 1 = i by omega]
          have hdyck : isDyck (subword (compressZero (lowerWord ω)) 0 (0 + ((L - 1 : ℕ) : ℤ))) := by
            rw [hsub_alt]; exact isDyck_alternating ((L - 1) / 2)
          have hcomp_eq : (fun n => compressZero (lowerWord ω) (skipInterval 0 (L - 1) n)) =
              lowerWord (projExt L ω) := by
            funext n
            simp only [compressZero, lowerWord, projExt, Bool.false_eq_true, ite_false]
            congr 1; unfold skipZeroMap skipInterval
            by_cases hn : n < 0
            · simp [hn]
            · simp [hn, show ¬ n + ((L - 1 : ℕ) : ℤ) < 0 by omega]; omega
          have hsk := (lineMatch_skipInterval hω.2.2 0 (L - 1) hdyck).2 (unskipInterval L z)
          rw [hcomp_eq] at hsk
          have hz_ne0 : z ≠ 0 := by omega
          have hunsk : unskipZero z = skipInterval 0 (L - 1) (unskipInterval L z) := by
            unfold unskipZero skipInterval unskipInterval
            by_cases hz0 : z < 0
            · simp [hz0]
            · simp [hz0, show ¬ z - (L : ℤ) < 0 by omega]; omega
          have hskip_comp : ∀ m : ℤ, skipZeroMap (skipInterval 0 (L - 1) m) = skipInterval 0 L m := by
            intro m; unfold skipZeroMap skipInterval
            by_cases hm : m < 0
            · simp [hm]
            · simp [hm, show ¬ m + ((L - 1 : ℕ) : ℤ) < 0 by omega]; omega
          unfold skipZeroMatch; dsimp only [Equiv.coe_fn_mk]
          rw [if_neg hz_ne0, hunsk, hsk, hskip_comp]
    have hP_fix : ∀ p ∈ centralPortsZ short, alphaLim hr short (projExt L ω) p = p := by
      intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      dsimp only [alphaLim, Equiv.coe_fn_mk]
      simp only [Bool.false_eq_true, ite_false]
      have hlt := centralPortPos_lt_cb short i
      rw [dif_pos ⟨Nat.cast_nonneg _, by omega⟩]
      congr 1
      have hfix := (centralPerm_fixed_iff hr short hshort ⟨centralPortPos r short i, hlt⟩).mpr ⟨i, rfl⟩
      have hfin : (⟨((centralPortPos r short i : ℤ)).toNat, by omega⟩ : Fin L) = ⟨centralPortPos r short i, hlt⟩ :=
        Fin.ext (by simp)
      rw [hfin, hfix]
    have hbound := card_infinite_orbit_ports_le_numEnds
      (alphaInf ε ω) (alphaLim hr short (projExt L ω))
      (alphaInf_sq_one ε ω) (alphaLim_sq_one hr short (projExt L ω))
      J hagree (centralPortsZ short) hP_fix
    have hle : (((centralPortsZ short).filter
        (fun p => (gOrbit (gLim hr short (projExt L ω)) p).Infinite)).card : ℕ∞) ≤ (h : ℕ∞) :=
      hbound.trans hEω
    exact Nat.cast_le.mp hle
  have hCJ_zero : noodleMeasure (C_J ∩ projExt L ⁻¹' GoodInfᶜ) = 0 := by
    have hsub : C_J ∩ projExt L ⁻¹' GoodInfᶜ ⊆ goodNoodleᶜ ∪ {ω | ¬ EInf ε ω ≤ (h : ℕ∞)} := by
      intro ω ⟨h1, h2⟩
      by_cases hω : ω ∈ goodNoodle
      · right; intro hEω; exact h2 (hdet ω hω h1 hEω)
      · exact Or.inl hω
    have hgood0 : noodleMeasure goodNoodleᶜ = 0 := by
      rw [prob_compl_eq_one_sub measurableSet_goodNoodle, noodleMeasure_goodNoodle, tsub_self]
    have hE0 : noodleMeasure {ω | ¬ EInf ε ω ≤ (h : ℕ∞)} = 0 := ae_iff.mp hE
    exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hgood0, hE0]; simp))) bot_le
  let P : ℤ × Bool → Prop := fun p => p ∈ S_J
  let A_set : Set ({p : ℤ × Bool // P p} → Bool) := {g | ∀ p : {p // P p}, g p = patJ p.1}
  have hnotP_true : ∀ p : ℤ × Bool, p.2 = true → ¬ P p := fun p hb h => by
    have := Finset.mem_singleton.mp (Finset.mem_product.mp h).2; rw [hb] at this; cases this
  let extMap : ({p : ℤ × Bool // ¬ P p} → Bool) → NoodleSpace := fun g p =>
    if hb : p.2 then g ⟨p, hnotP_true p hb⟩
    else g ⟨(skipInterval 0 L p.1, false), by
      simp only [P, S_J, J, Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton, and_true]
      exact skipInterval_not_mem_Ico L p.1⟩
  let B_set : Set ({p : ℤ × Bool // ¬ P p} → Bool) := extMap ⁻¹' GoodInfᶜ
  have hA_meas : MeasurableSet A_set := by
    have heq : A_set = ⋂ p : {p // P p}, {g | g p = patJ p.1} := by ext g; simp [A_set]
    rw [heq]; exact MeasurableSet.iInter (fun p => (measurable_pi_apply p) (MeasurableSet.singleton _))
  have hExt_meas : Measurable extMap :=
    Measurable.of_eval (fun p => by
      by_cases hb : p.2
      · simp only [extMap, hb, dite_true]; exact measurable_pi_apply _
      · simp only [extMap, hb, dite_false]; exact measurable_pi_apply _)
  have hB_meas : MeasurableSet B_set := hExt_meas hGood_meas.compl
  have hinter_eq : C_J ∩ projExt L ⁻¹' GoodInfᶜ =
      {ω | (fun p : {p // P p} => ω p.1) ∈ A_set} ∩
      {ω | (fun p : {p // ¬ P p} => ω p.1) ∈ B_set} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, C_J, mem_cyl_iff, A_set, B_set, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun p => h1 p.1 p.2, ?_⟩
      have heq : extMap (fun p : {p // ¬ P p} => ω p.1) = projExt L ω := by
        funext ⟨z, b⟩; cases b <;> rfl
      rwa [heq]
    · rintro ⟨h1, h2⟩
      refine ⟨fun p hp => h1 ⟨p, hp⟩, ?_⟩
      have heq : extMap (fun p : {p // ¬ P p} => ω p.1) = projExt L ω := by
        funext ⟨z, b⟩; cases b <;> rfl
      rwa [← heq]
  have hprod := fairProd_inter_indep P hA_meas hB_meas
  rw [← hinter_eq, hCJ_zero] at hprod
  have hA_pos : 0 < fairProd {p // P p} A_set := by
    have hA_cyl : A_set = cyl (Finset.univ : Finset {p // P p}) (fun p => patJ p.1) := by
      ext g; simp [A_set, cyl]
    rw [hA_cyl, fairProd_cyl]
    exact ENNReal.pow_pos (by norm_num) _
  have hB_eq : fairProd {p // ¬ P p} B_set = noodleMeasure GoodInfᶜ := by
    have hinj : Function.Injective (fun p : ℤ × Bool =>
        if hb : p.2 then (⟨p, hnotP_true p hb⟩ : {q // ¬ P q})
        else ⟨(skipInterval 0 L p.1, false), by
          simp only [P, S_J, J, Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton, and_true]
          exact skipInterval_not_mem_Ico L p.1⟩) := by
      rintro ⟨z₁, b₁⟩ ⟨z₂, b₂⟩ h
      cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, dite_false, dite_true, Subtype.mk.injEq, Prod.mk.injEq] at h
      · exact Prod.ext (skipInterval_injective 0 L h.1) rfl
      · cases h.2
      · cases h.2
      · exact Prod.ext h.1 rfl
    have hmap := fairProd_map_comp_inj hinj
    have hfun_eq : (fun g : {q // ¬ P q} → Bool => fun p : ℤ × Bool =>
        g (if hb : p.2 then ⟨p, hnotP_true p hb⟩
           else ⟨(skipInterval 0 L p.1, false), by
             simp only [P, S_J, J, Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton, and_true]
             exact skipInterval_not_mem_Ico L p.1⟩)) = extMap := by
      funext g ⟨z, b⟩; cases b <;> rfl
    rw [hfun_eq] at hmap
    change fairProd {p // ¬ P p} B_set = fairProd (ℤ × Bool) GoodInfᶜ
    rw [← hmap, Measure.map_apply hExt_meas hGood_meas.compl]
  rw [hB_eq] at hprod
  have hcompl0 : noodleMeasure GoodInfᶜ = 0 := by
    rcases mul_eq_zero.mp hprod.symm with hA0 | hB0
    · exact (hA_pos.ne' hA0).elim
    · exact hB0
  have h1 := prob_compl_eq_one_sub (μ := noodleMeasure) hGood_meas
  rw [hcompl0] at h1
  exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp h1.symm)

set_option maxHeartbeats 800000 in
/-- **Local-limit good-pair lower bound for a FIXED bounded short-gap tuple `short` (`§4.2`):**
For `r % 2 = ε`, `EInf ε ≤ h` a.s., fixed Dyck short gaps `short : Fin (r - 1) → List Bool`, and `δ > 0`:
for all sufficiently large `b`, setting `N := (centralBlock r short).length + 2 * b`,
the fraction of `(D, wU) ∈ dyckWords b ×ˢ negUpper N` having `throughPaths ≤ h` is at least `1 - δ`! -/
theorem fixed_short_good_liminf {ε h r : ℕ} (hε : ε < 2) (hr : 1 ≤ r) (hr_par : r % 2 = ε)
    (hE : ∀ᵐ ω ∂noodleMeasure, EInf ε ω ≤ (h : ℕ∞))
    (short : Fin (r - 1) → List Bool) (hshort : ∀ k, isDyck (short k))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B₀ : ℕ, ∀ b ≥ B₀,
      let L := (centralBlock r short).length
      let N := L + 2 * b
      haveI : NeZero N := ⟨by dsimp only [N, L]; rw [centralBlock_length hr]; omega⟩
      1 - δ ≤
        (((dyckWords b ×ˢ negUpper N).filter (fun p =>
            if hlen : (centralBlock r short ++ p.1).length = N then
              throughPaths (listToCirc (centralBlock r short ++ p.1) hlen) p.2 ≤ h
            else False)).card : ℝ) /
          (((dyckWords b).card : ℝ) * ((negUpper N).card : ℝ)) := by
  classical
  set L := (centralBlock r short).length
  have hL_pos : 1 ≤ L := by rw [show L = (centralBlock r short).length from rfl, centralBlock_length hr]; omega
  by_cases hδ1 : 1 ≤ δ
  · refine ⟨0, fun b _ => ?_⟩
    have hnn : 0 ≤ (((dyckWords b ×ˢ negUpper (L + 2 * b)).filter (fun p =>
        if hlen : (centralBlock r short ++ p.1).length = L + 2 * b then
          haveI : NeZero (L + 2 * b) := ⟨by omega⟩
          throughPaths (listToCirc (centralBlock r short ++ p.1) hlen) p.2 ≤ h
        else False)).card : ℝ) /
        (((dyckWords b).card : ℝ) * ((negUpper (L + 2 * b)).card : ℝ)) := by positivity
    linarith
  have hδ_lt1 : δ < 1 := not_le.mp hδ1
  let PortReturnsIn (R : ℕ) (ω : NoodleSpace) (p : ℤ × Bool) : Prop :=
    ∃ d : ℕ, 1 ≤ d ∧
      (∀ t ≤ d, -(R : ℤ) ≤ ((gLim hr short ω ^ t) p).1 ∧ ((gLim hr short ω ^ t) p).1 ≤ (R : ℤ)) ∧
      (∀ t : ℕ, 0 < t → t < d → alphaLim hr short ω ((gLim hr short ω ^ t) p) ≠ (gLim hr short ω ^ t) p) ∧
      (gLim hr short ω ^ d) p ∈ centralPortsZ short ∧
      (gLim hr short ω ^ d) p ≠ p
  let GoodAtRadius (R : ℕ) : Set NoodleSpace :=
    {ω ∈ goodNoodle | r - h ≤ ((centralPortsZ short).filter (PortReturnsIn R ω)).card}
  have hGoodR_mono : Monotone GoodAtRadius := by
    intro R₁ R₂ hR ω ⟨hω, hcard⟩
    refine ⟨hω, hcard.trans (Finset.card_le_card (fun p hp => ?_))⟩
    simp only [Finset.mem_filter] at hp ⊢
    obtain ⟨d, hd1, hbox, hno, hmem, hne⟩ := hp.2
    exact ⟨hp.1, d, hd1, fun t ht => ⟨by have := (hbox t ht).1; omega, by have := (hbox t ht).2; omega⟩, hno, hmem, hne⟩
  have hUnion_good : noodleMeasure (⋃ R : ℕ, GoodAtRadius R) = 1 := by
    have hGoodInf := ae_card_inf_gLim_le hε hr hr_par hE short hshort
    have hsub : goodNoodle ∩ {ω | ((centralPortsZ short).filter
        (fun p => (gOrbit (gLim hr short ω) p).Infinite)).card ≤ h} ⊆ ⋃ R : ℕ, GoodAtRadius R := by
      intro ω ⟨hω, hinf_le⟩
      set Pfin := (centralPortsZ short).filter (fun p => (gOrbit (gLim hr short ω) p).Finite)
      have hPfin_card : r - h ≤ Pfin.card := by
        have hdisj_f : Disjoint ((centralPortsZ short).filter (fun p => (gOrbit (gLim hr short ω) p).Infinite)) Pfin := by
          rw [Finset.disjoint_left]; intro p h1 h2
          exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hun_f : (centralPortsZ short).filter (fun p => (gOrbit (gLim hr short ω) p).Infinite) ∪ Pfin =
            centralPortsZ short := by
          ext p; simp only [Pfin, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
          · intro hp; by_cases hi : (gOrbit (gLim hr short ω) p).Infinite
            · exact Or.inl ⟨hp, hi⟩
            · exact Or.inr ⟨hp, Set.not_infinite.mp hi⟩
        have hpart := congrArg Finset.card hun_f
        rw [Finset.card_union_of_disjoint hdisj_f, centralPortsZ_card short] at hpart
        change ((centralPortsZ short).filter (fun p => (gOrbit (gLim hr short ω) p).Infinite)).card ≤ h at hinf_le
        omega
      have hex_ret : ∀ p ∈ Pfin, ∃ R_p : ℕ, PortReturnsIn R_p ω p := by
        intro p hp
        have hp_mem : p ∈ centralPortsZ short := (Finset.mem_filter.mp hp).1
        have hp_fin : (gOrbit (gLim hr short ω) p).Finite := (Finset.mem_filter.mp hp).2
        have hp_fix : alphaLim hr short ω p = p := (alphaLim_fixed_iff_of_good hr short hshort hω p).mpr hp_mem
        have hex_per : ∃ n : ℕ, 0 < n ∧ (gLim hr short ω ^ n) p = p := by
          have hnotinj : ¬ Function.Injective (fun k : ℕ => (gLim hr short ω ^ k) p) := by
            intro hinj
            have hsub : Set.range (fun k : ℕ => (gLim hr short ω ^ k) p) ⊆ gOrbit (gLim hr short ω) p := by
              rintro _ ⟨k, rfl⟩; exact ⟨(k : ℤ), by simp⟩
            exact (Set.infinite_range_of_injective hinj).mono hsub hp_fin
          rw [Function.Injective] at hnotinj; push Not at hnotinj
          obtain ⟨a, b, hab, hne⟩ := hnotinj
          wlog hlt : a < b generalizing a b
          · exact this b a hab.symm hne.symm (by omega)
          refine ⟨b - a, by omega, ?_⟩
          have h1 := congrArg (fun q => ((gLim hr short ω ^ a)⁻¹ : Equiv.Perm (ℤ × Bool)) q) hab
          change ((gLim hr short ω ^ a)⁻¹ * gLim hr short ω ^ a) p =
              ((gLim hr short ω ^ a)⁻¹ * gLim hr short ω ^ b) p at h1
          rw [inv_mul_cancel] at h1
          have hba : (gLim hr short ω ^ a)⁻¹ * gLim hr short ω ^ b = gLim hr short ω ^ (b - a) := by
            rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add,
                show -(a : ℤ) + (b : ℤ) = ((b - a : ℕ) : ℤ) by omega, zpow_natCast]
          rw [hba] at h1; exact h1.symm
        set n₀ := Nat.find hex_per
        have hn₀_sp := Nat.find_spec hex_per
        have hn₀_even : Even n₀ := by
          rcases Nat.even_or_odd n₀ with hev | ⟨k, hk⟩
          · exact hev
          · exfalso
            have hpow : (gLim hr short ω ^ n₀) p = p := hn₀_sp.2
            rw [hk] at hpow
            exact odd_pow_ne_of_fixed (alphaLim hr short ω) (siteFlip ℤ)
              (alphaLim_sq_one hr short ω) (siteFlip_sq_one ℤ) (siteFlip_fpf ℤ) hp_fix k hpow
        set d := n₀ / 2
        have h2d : 2 * d = n₀ := by obtain ⟨k, hk⟩ := hn₀_even; omega
        have hd_pos : 1 ≤ d := by omega
        have hgd_fix : alphaLim hr short ω ((gLim hr short ω ^ d) p) = (gLim hr short ω ^ d) p := by
          dsimp only [gLim]
          rw [dihedral_conj_pow (alphaLim hr short ω) (siteFlip ℤ) (alphaLim_sq_one hr short ω) (siteFlip_sq_one ℤ) d p, hp_fix]
          have hpow : ((alphaLim hr short ω * siteFlip ℤ) ^ ((2 * d : ℕ) : ℤ)) p = p := by
            rw [zpow_natCast, h2d]; exact hn₀_sp.2
          calc ((alphaLim hr short ω * siteFlip ℤ) ^ (-(d : ℤ))) p
              = ((alphaLim hr short ω * siteFlip ℤ) ^ (-(d : ℤ))) (((alphaLim hr short ω * siteFlip ℤ) ^ ((2 * d : ℕ) : ℤ)) p) := by rw [hpow]
            _ = ((alphaLim hr short ω * siteFlip ℤ) ^ (-(d : ℤ) + ((2 * d : ℕ) : ℤ))) p := by
                change ((alphaLim hr short ω * siteFlip ℤ) ^ (-(d : ℤ)) * (alphaLim hr short ω * siteFlip ℤ) ^ ((2 * d : ℕ) : ℤ)) p = _
                rw [← zpow_add]
            _ = ((alphaLim hr short ω * siteFlip ℤ) ^ (d : ℤ)) p := by congr 2; push_cast; ring
            _ = ((alphaLim hr short ω * siteFlip ℤ) ^ d) p := by rw [zpow_natCast]
        have hgd_mem : (gLim hr short ω ^ d) p ∈ centralPortsZ short :=
          (alphaLim_fixed_iff_of_good hr short hshort hω _).mp hgd_fix
        have hgd_ne : (gLim hr short ω ^ d) p ≠ p := by
          intro heq; exact Nat.find_min hex_per (show d < n₀ by omega) ⟨by omega, heq⟩
        have hno_mid : ∀ t : ℕ, 0 < t → t < d → alphaLim hr short ω ((gLim hr short ω ^ t) p) ≠ (gLim hr short ω ^ t) p := by
          intro t ht1 ht2 hfix
          have hfix_z : alphaLim hr short ω (((alphaLim hr short ω * siteFlip ℤ) ^ (t : ℤ)) p) =
              ((alphaLim hr short ω * siteFlip ℤ) ^ (t : ℤ)) p := by
            simpa only [gLim, zpow_natCast] using hfix
          have hper := zpow_two_mul_eq_of_two_fixed (alphaLim hr short ω) (siteFlip ℤ)
            (alphaLim_sq_one hr short ω) (siteFlip_sq_one ℤ) hp_fix hfix_z
          have h2t : (gLim hr short ω ^ (2 * t)) p = p := by
            simpa only [gLim, show 2 * (t : ℤ) = ((2 * t : ℕ) : ℤ) by push_cast; ring, zpow_natCast] using hper
          exact Nat.find_min hex_per (show 2 * t < n₀ by omega) ⟨by omega, h2t⟩
        set R_p := (Finset.range (d + 1)).sup (fun t => ((gLim hr short ω ^ t) p).1.natAbs)
        refine ⟨R_p, d, hd_pos, fun t ht => ?_, hno_mid, hgd_mem, hgd_ne⟩
        have hle : ((gLim hr short ω ^ t) p).1.natAbs ≤ R_p :=
          Finset.le_sup (f := fun t => ((gLim hr short ω ^ t) p).1.natAbs) (Finset.mem_range.mpr (by omega))
        omega
      choose R_of hR_of using hex_ret
      set R := Pfin.sup (fun p => if hp : p ∈ Pfin then R_of p hp else 0)
      refine Set.mem_iUnion.mpr ⟨R, hω, hPfin_card.trans (Finset.card_le_card (fun p hp => ?_))⟩
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, ?_⟩
      obtain ⟨d, hd1, hbox, hno, hmem, hne⟩ := hR_of p hp
      have hRp_le : R_of p hp ≤ R := by
        have hle := Finset.le_sup (f := fun q => if hq : q ∈ Pfin then R_of q hq else 0) hp
        simpa only [hp, dite_true] using hle
      exact ⟨d, hd1, fun t ht => ⟨by have := (hbox t ht).1; omega, by have := (hbox t ht).2; omega⟩, hno, hmem, hne⟩
    have hgood0 : noodleMeasure goodNoodleᶜ = 0 := by
      rw [prob_compl_eq_one_sub measurableSet_goodNoodle, noodleMeasure_goodNoodle, tsub_self]
    have hinter_one : noodleMeasure (goodNoodle ∩ {ω | ((centralPortsZ short).filter
        (fun p => (gOrbit (gLim hr short ω) p).Infinite)).card ≤ h}) = 1 := by
      rw [Set.inter_comm, measure_inter_eq_of_compl_zero hgood0, hGoodInf]
    exact le_antisymm prob_le_one (hinter_one ▸ measure_mono hsub)
  have htend_R : Tendsto (fun R => noodleMeasure (GoodAtRadius R)) atTop (𝓝 1) := by
    rw [← hUnion_good]; exact tendsto_measure_iUnion_atTop hGoodR_mono
  have h1_gt : ENNReal.ofReal (1 - δ / 4) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  obtain ⟨R_raw, hR_raw⟩ := (htend_R.eventually (lt_mem_nhds h1_gt)).exists
  set R₀ : ℕ := max L R_raw
  have hR₀_ge_L : L ≤ R₀ := le_max_left _ _
  have hR₀_meas : ENNReal.ofReal (1 - δ / 4) ≤ noodleMeasure (GoodAtRadius R₀) :=
    hR_raw.le.trans (measure_mono (hGoodR_mono (le_max_right _ _)))
  let isMinArc (u v : ℤ) (f : Finset.Icc u v → Bool) : Prop :=
    let pat : ℤ → Bool := fun z => if hz : z ∈ Finset.Icc u v then f ⟨z, hz⟩ else false
    u < -(R₀ : ℤ) ∧ (R₀ : ℤ) < v ∧
    pat u = true ∧ pat v = false ∧ isDyck (subword pat (u + 1) v) ∧
    ∀ u' v' : ℤ, u < u' → u' < -(R₀ : ℤ) → (R₀ : ℤ) < v' → v' < v →
      ¬ (pat u' = true ∧ pat v' = false ∧ isDyck (subword pat (u' + 1) v'))
  let ArcTuple := (Σ u : ℤ, Σ v : ℤ, (Finset.Icc u v → Bool))
  let TauType := ArcTuple × ArcTuple
  let isValidTau (τ : TauType) : Prop := isMinArc τ.1.1 τ.1.2.1 τ.1.2.2 ∧ isMinArc τ.2.1 τ.2.2.1 τ.2.2.2
  let tauSet (τ : TauType) : Finset (ℤ × Bool) :=
    (Finset.Icc τ.1.1 τ.1.2.1 ×ˢ {false}) ∪ (Finset.Icc τ.2.1 τ.2.2.1 ×ˢ {true})
  let tauPat (τ : TauType) : ℤ × Bool → Bool := fun p =>
    if p.2 then (if hz : p.1 ∈ Finset.Icc τ.2.1 τ.2.2.1 then τ.2.2.2 ⟨p.1, hz⟩ else false)
    else (if hz : p.1 ∈ Finset.Icc τ.1.1 τ.1.2.1 then τ.1.2.2 ⟨p.1, hz⟩ else false)
  let EncCyl (τ : TauType) : Set NoodleSpace :=
    if isValidTau τ then cyl (tauSet τ) (tauPat τ) else ∅
  have hEnc_meas : ∀ τ : TauType, MeasurableSet (EncCyl τ) := by
    intro τ; dsimp only [EncCyl]; split_ifs
    · exact measurableSet_cyl _ _
    · exact MeasurableSet.empty
  have hArc_char : ∀ (s : ℤ → Bool) (_hs : s ∈ goodLine) (u v : ℤ) (f : Finset.Icc u v → Bool),
      isMinArc u v f →
      (∀ z (hz : z ∈ Finset.Icc u v), s z = f ⟨z, hz⟩) →
      lineMatch s u = v ∧
      (∀ u' v' : ℤ, u < u' → u' < -(R₀ : ℤ) → (R₀ : ℤ) < v' → v' < v → lineMatch s u' ≠ v') := by
    intro s hs u v f hmin hagree
    have hpat_eq : ∀ z : ℤ, u ≤ z → z ≤ v →
        s z = (if hz : z ∈ Finset.Icc u v then f ⟨z, hz⟩ else false) := by
      intro z hz1 hz2
      have hmem : z ∈ Finset.Icc u v := Finset.mem_Icc.mpr ⟨hz1, hz2⟩
      simpa only [hmem, dite_true] using hagree z hmem
    have hsub_eq : ∀ u' v' : ℤ, u ≤ u' → v' ≤ v →
        subword s (u' + 1) v' =
        subword (fun z => if hz : z ∈ Finset.Icc u v then f ⟨z, hz⟩ else false) (u' + 1) v' := by
      intro u' v' hu' hv'
      apply List.ext_getElem
      · simp [subword]
      · intro i hi1 hi2
        rw [subword_length] at hi1; simp only [subword, List.getElem_ofFn]
        exact hpat_eq (u' + 1 + (i : ℤ)) (by omega) (by omega)
    obtain ⟨hu, hv, hpu, hpv, hdyck, hmin_no⟩ := hmin
    refine ⟨?_, ?_⟩
    · rw [lineMatch_eq_iff_of_lt hs (by omega)]
      exact ⟨(hpat_eq u le_rfl (by omega)).trans hpu, (hpat_eq v (by omega) le_rfl).trans hpv,
        by rw [hsub_eq u v le_rfl le_rfl]; exact hdyck⟩
    · intro u' v' h1 h2 h3 h4 hlm
      rw [lineMatch_eq_iff_of_lt hs (by omega)] at hlm
      exact hmin_no u' v' h1 h2 h3 h4
        ⟨(hpat_eq u' (by omega) (by omega)).symm.trans hlm.1,
         (hpat_eq v' (by omega) (by omega)).symm.trans hlm.2.1,
         by rw [← hsub_eq u' v' (by omega) (by omega)]; exact hlm.2.2⟩
  have hEnc_char : ∀ (ω : NoodleSpace) (τ : TauType), ω ∈ goodNoodle → ω ∈ EncCyl τ →
      isValidTau τ ∧
      lineMatch (lowerWord ω) τ.1.1 = τ.1.2.1 ∧
      (∀ u' v' : ℤ, τ.1.1 < u' → u' < -(R₀ : ℤ) → (R₀ : ℤ) < v' → v' < τ.1.2.1 → lineMatch (lowerWord ω) u' ≠ v') ∧
      lineMatch (upperWord ω) τ.2.1 = τ.2.2.1 ∧
      (∀ u' v' : ℤ, τ.2.1 < u' → u' < -(R₀ : ℤ) → (R₀ : ℤ) < v' → v' < τ.2.2.1 → lineMatch (upperWord ω) u' ≠ v') := by
    intro ω τ hω hmem
    dsimp only [EncCyl] at hmem
    by_cases hv : isValidTau τ
    · rw [if_pos hv] at hmem
      have hL_ag : ∀ z (hz : z ∈ Finset.Icc τ.1.1 τ.1.2.1), lowerWord ω z = τ.1.2.2 ⟨z, hz⟩ := by
        intro z hz
        have hp : (z, false) ∈ tauSet τ := Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hz, Finset.mem_singleton_self _⟩)
        have h := mem_cyl_iff.mp hmem (z, false) hp
        change lowerWord ω z = if h' : z ∈ Finset.Icc τ.1.1 τ.1.2.1 then τ.1.2.2 ⟨z, h'⟩ else false at h
        rwa [dif_pos hz] at h
      have hU_ag : ∀ z (hz : z ∈ Finset.Icc τ.2.1 τ.2.2.1), upperWord ω z = τ.2.2.2 ⟨z, hz⟩ := by
        intro z hz
        have hp : (z, true) ∈ tauSet τ := Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hz, Finset.mem_singleton_self _⟩)
        have h := mem_cyl_iff.mp hmem (z, true) hp
        change upperWord ω z = if h' : z ∈ Finset.Icc τ.2.1 τ.2.2.1 then τ.2.2.2 ⟨z, h'⟩ else false at h
        rwa [dif_pos hz] at h
      have hcL := hArc_char (lowerWord ω) hω.2.1 τ.1.1 τ.1.2.1 τ.1.2.2 hv.1 hL_ag
      have hcU := hArc_char (upperWord ω) hω.1 τ.2.1 τ.2.2.1 τ.2.2.2 hv.2 hU_ag
      exact ⟨hv, hcL.1, hcL.2, hcU.1, hcU.2⟩
    · rw [if_neg hv] at hmem; cases hmem
  have hEnc_disj : Pairwise (fun τ₁ τ₂ : TauType => Disjoint (EncCyl τ₁ ∩ goodNoodle) (EncCyl τ₂ ∩ goodNoodle)) := by
    intro τ₁ τ₂ hne
    rw [Set.disjoint_left]
    intro ω ⟨h1, hω⟩ ⟨h2, _⟩
    have hc1 := hEnc_char ω τ₁ hω h1
    have hc2 := hEnc_char ω τ₂ hω h2
    have huniq_arc : ∀ (s : ℤ → Bool) (hs : s ∈ goodLine) (a₁ a₂ : ArcTuple),
        isMinArc a₁.1 a₁.2.1 a₁.2.2 → isMinArc a₂.1 a₂.2.1 a₂.2.2 →
        lineMatch s a₁.1 = a₁.2.1 → lineMatch s a₂.1 = a₂.2.1 →
        (∀ u' v', a₁.1 < u' → u' < -(R₀ : ℤ) → (R₀ : ℤ) < v' → v' < a₁.2.1 → lineMatch s u' ≠ v') →
        (∀ u' v', a₂.1 < u' → u' < -(R₀ : ℤ) → (R₀ : ℤ) < v' → v' < a₂.2.1 → lineMatch s u' ≠ v') →
        (∀ z (hz : z ∈ Finset.Icc a₁.1 a₁.2.1), s z = a₁.2.2 ⟨z, hz⟩) →
        (∀ z (hz : z ∈ Finset.Icc a₂.1 a₂.2.1), s z = a₂.2.2 ⟨z, hz⟩) →
        a₁ = a₂ := by
      rintro s hs ⟨u₁, v₁, f₁⟩ ⟨u₂, v₂, f₂⟩ hm1 hm2 hl1 hl2 hno1 hno2 hag1 hag2
      dsimp only at hm1 hm2 hl1 hl2 hno1 hno2 hag1 hag2
      have huv : u₁ = u₂ ∧ v₁ = v₂ := by
        by_cases hu : u₁ = u₂
        · subst hu; exact ⟨rfl, hl1.symm.trans hl2⟩
        · exfalso; rcases lt_or_gt_of_ne hu with hlt | hgt
          · have hnc := lineMatch_noncrossing hs hl1 hlt (by have := hm1.2.1; have := hm2.1; omega)
            rw [hl2] at hnc; exact hno1 u₂ v₂ hlt hm2.1 hm2.2.1 hnc.2 hl2
          · have hnc := lineMatch_noncrossing hs hl2 hgt (by have := hm2.2.1; have := hm1.1; omega)
            rw [hl1] at hnc; exact hno2 u₁ v₁ hgt hm1.1 hm1.2.1 hnc.2 hl1
      rcases huv with ⟨rfl, rfl⟩
      congr 1; congr 1
      funext ⟨z, hz⟩
      exact (hag1 z hz).symm.trans (hag2 z hz)
    have hL1 : ∀ z (hz : z ∈ Finset.Icc τ₁.1.1 τ₁.1.2.1), lowerWord ω z = τ₁.1.2.2 ⟨z, hz⟩ := by
      intro z hz; dsimp only [EncCyl] at h1; rw [if_pos hc1.1] at h1
      have h := mem_cyl_iff.mp h1 (z, false) (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hz, Finset.mem_singleton_self _⟩))
      change lowerWord ω z = if h' : z ∈ Finset.Icc τ₁.1.1 τ₁.1.2.1 then τ₁.1.2.2 ⟨z, h'⟩ else false at h
      rwa [dif_pos hz] at h
    have hL2 : ∀ z (hz : z ∈ Finset.Icc τ₂.1.1 τ₂.1.2.1), lowerWord ω z = τ₂.1.2.2 ⟨z, hz⟩ := by
      intro z hz; dsimp only [EncCyl] at h2; rw [if_pos hc2.1] at h2
      have h := mem_cyl_iff.mp h2 (z, false) (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hz, Finset.mem_singleton_self _⟩))
      change lowerWord ω z = if h' : z ∈ Finset.Icc τ₂.1.1 τ₂.1.2.1 then τ₂.1.2.2 ⟨z, h'⟩ else false at h
      rwa [dif_pos hz] at h
    have hU1 : ∀ z (hz : z ∈ Finset.Icc τ₁.2.1 τ₁.2.2.1), upperWord ω z = τ₁.2.2.2 ⟨z, hz⟩ := by
      intro z hz; dsimp only [EncCyl] at h1; rw [if_pos hc1.1] at h1
      have h := mem_cyl_iff.mp h1 (z, true) (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hz, Finset.mem_singleton_self _⟩))
      change upperWord ω z = if h' : z ∈ Finset.Icc τ₁.2.1 τ₁.2.2.1 then τ₁.2.2.2 ⟨z, h'⟩ else false at h
      rwa [dif_pos hz] at h
    have hU2 : ∀ z (hz : z ∈ Finset.Icc τ₂.2.1 τ₂.2.2.1), upperWord ω z = τ₂.2.2.2 ⟨z, hz⟩ := by
      intro z hz; dsimp only [EncCyl] at h2; rw [if_pos hc2.1] at h2
      have h := mem_cyl_iff.mp h2 (z, true) (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hz, Finset.mem_singleton_self _⟩))
      change upperWord ω z = if h' : z ∈ Finset.Icc τ₂.2.1 τ₂.2.2.1 then τ₂.2.2.2 ⟨z, h'⟩ else false at h
      rwa [dif_pos hz] at h
    exact hne (Prod.ext
      (huniq_arc (lowerWord ω) hω.2.1 τ₁.1 τ₂.1 hc1.1.1 hc2.1.1 hc1.2.1 hc2.2.1 hc1.2.2.1 hc2.2.2.1 hL1 hL2)
      (huniq_arc (upperWord ω) hω.1 τ₁.2 τ₂.2 hc1.1.2 hc2.1.2 hc1.2.2.2.1 hc2.2.2.2.1 hc1.2.2.2.2 hc2.2.2.2.2 hU1 hU2))
  have hEnc_cover : goodNoodle = ⋃ τ : TauType, EncCyl τ ∩ goodNoodle := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hω
      have hex_min : ∀ (s : ℤ → Bool), s ∈ goodLine →
          ∃ a : ArcTuple, isMinArc a.1 a.2.1 a.2.2 ∧ ∀ z (hz : z ∈ Finset.Icc a.1 a.2.1), s z = a.2.2 ⟨z, hz⟩ := by
        intro s hs
        have hex_len : ∃ D : ℕ, ∃ u v : ℤ, u < -(R₀ : ℤ) ∧ (R₀ : ℤ) < v ∧ lineMatch s u = v ∧ (v - u).toNat = D := by
          obtain ⟨u, v, hu, hv, hlm⟩ := exists_enclosing_arc hs R₀
          exact ⟨(v - u).toNat, u, v, hu, hv, hlm, rfl⟩
        let Dmin := Nat.find hex_len
        obtain ⟨u, v, hu, hv, hlm, hlen⟩ := Nat.find_spec hex_len
        let f : Finset.Icc u v → Bool := fun z => s z.1
        have hlm_sp := (lineMatch_eq_iff_of_lt hs (by omega)).mp hlm
        have hsub_eq : ∀ u' v' : ℤ, u ≤ u' → v' ≤ v →
            subword (fun z => if hz : z ∈ Finset.Icc u v then f ⟨z, hz⟩ else false) (u' + 1) v' =
            subword s (u' + 1) v' := by
          intro u' v' hu' hv'
          apply List.ext_getElem
          · simp [subword]
          · intro i hi1 hi2
            rw [subword_length] at hi1; simp only [subword, List.getElem_ofFn, f]
            have hmem : u' + 1 + (i : ℤ) ∈ Finset.Icc u v := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            simp [hmem]
        have hu_mem : u ∈ Finset.Icc u v := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        have hv_mem : v ∈ Finset.Icc u v := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        refine ⟨⟨u, v, f⟩, ⟨hu, hv, by simpa [f, hu_mem] using hlm_sp.1,
          by simpa [f, hv_mem] using hlm_sp.2.1, by rw [hsub_eq u v le_rfl le_rfl]; exact hlm_sp.2.2, ?_⟩,
          fun _ _ => rfl⟩
        rintro u' v' h1 h2 h3 h4 ⟨hu', hv', hd'⟩
        dsimp only at h1 h4
        have hu'_mem : u' ∈ Finset.Icc u v := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hv'_mem : v' ∈ Finset.Icc u v := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [hsub_eq u' v' (by omega) (by omega)] at hd'
        have hlm' : lineMatch s u' = v' :=
          (lineMatch_eq_iff_of_lt hs (by omega)).mpr
            ⟨by simpa [f, hu'_mem] using hu', by simpa [f, hv'_mem] using hv', hd'⟩
        exact Nat.find_min hex_len (show (v' - u').toNat < Dmin by omega) ⟨u', v', h2, h3, hlm', rfl⟩
      obtain ⟨aL, haL_min, haL_ag⟩ := hex_min (lowerWord ω) hω.2.1
      obtain ⟨aU, haU_min, haU_ag⟩ := hex_min (upperWord ω) hω.1
      refine ⟨(aL, aU), ?_, hω⟩
      dsimp only [EncCyl]; rw [if_pos ⟨haL_min, haU_min⟩, mem_cyl_iff]
      intro p hp
      rcases Finset.mem_union.mp hp with hpL | hpU
      · obtain ⟨hz, hb⟩ := Finset.mem_product.mp hpL
        rw [Finset.mem_singleton] at hb
        rcases p with ⟨z, b⟩; dsimp only at hz hb; subst hb
        change lowerWord ω z = if h' : z ∈ Finset.Icc aL.1 aL.2.1 then aL.2.2 ⟨z, h'⟩ else false
        rw [dif_pos hz]; exact haL_ag z hz
      · obtain ⟨hz, hb⟩ := Finset.mem_product.mp hpU
        rw [Finset.mem_singleton] at hb
        rcases p with ⟨z, b⟩; dsimp only at hz hb; subst hb
        change upperWord ω z = if h' : z ∈ Finset.Icc aU.1 aU.2.1 then aU.2.2 ⟨z, h'⟩ else false
        rw [dif_pos hz]; exact haU_ag z hz
    · rintro ⟨_, _, hω⟩; exact hω
  let GoodTau : Set TauType := {τ | ∃ ω, ω ∈ EncCyl τ ∧ ω ∈ GoodAtRadius R₀}
  have hGoodR_sub : GoodAtRadius R₀ ⊆ ⋃ τ : {τ // τ ∈ GoodTau}, (EncCyl τ.1 ∩ goodNoodle) := by
    intro ω hωG
    have hω : ω ∈ goodNoodle := hωG.1
    have hmem : ω ∈ ⋃ τ : TauType, EncCyl τ ∩ goodNoodle := by rw [← hEnc_cover]; exact hω
    obtain ⟨τ, hτ, _⟩ := Set.mem_iUnion.mp hmem
    exact Set.mem_iUnion.mpr ⟨⟨τ, ⟨ω, hτ, hωG⟩⟩, hτ, hω⟩
  have hae_good : noodleMeasure goodNoodleᶜ = 0 := by
    rw [prob_compl_eq_one_sub measurableSet_goodNoodle, noodleMeasure_goodNoodle, tsub_self]
  have htsum_ge : ENNReal.ofReal (1 - δ / 4) ≤ ∑' τ : {τ // τ ∈ GoodTau}, noodleMeasure (EncCyl τ.1) := by
    calc ENNReal.ofReal (1 - δ / 4)
        ≤ noodleMeasure (GoodAtRadius R₀) := hR₀_meas
      _ ≤ noodleMeasure (⋃ τ : {τ // τ ∈ GoodTau}, (EncCyl τ.1 ∩ goodNoodle)) := measure_mono hGoodR_sub
      _ = ∑' τ : {τ // τ ∈ GoodTau}, noodleMeasure (EncCyl τ.1 ∩ goodNoodle) := by
          rw [measure_iUnion]
          · intro a b hne; exact hEnc_disj (fun h => hne (Subtype.ext h))
          · intro a; exact (hEnc_meas a.1).inter measurableSet_goodNoodle
      _ = ∑' τ : {τ // τ ∈ GoodTau}, noodleMeasure (EncCyl τ.1) := by
          congr 1; funext τ; exact measure_inter_eq_of_compl_zero hae_good
  have h14_pos : 0 < 1 - δ / 4 := by linarith
  have h13_lt_14 : ENNReal.ofReal (1 - δ / 3) < ENNReal.ofReal (1 - δ / 4) :=
    (ENNReal.ofReal_lt_ofReal_iff h14_pos).mpr (by linarith)
  have hsup_gt : ENNReal.ofReal (1 - δ / 3) < ⨆ (s : Finset {τ // τ ∈ GoodTau}), ∑ τ ∈ s, noodleMeasure (EncCyl τ.1) := by
    rw [← ENNReal.tsum_eq_iSup_sum]
    exact lt_of_lt_of_le h13_lt_14 htsum_ge
  obtain ⟨F_sub, hF_sub⟩ := lt_iSup_iff.mp hsup_gt
  set F : Finset TauType := F_sub.image Subtype.val
  have hF_mem : ∀ τ ∈ F, τ ∈ GoodTau := by
    intro τ hτ; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hτ; exact x.2
  have hF_sum : ENNReal.ofReal (1 - δ / 3) < ∑ τ ∈ F, noodleMeasure (EncCyl τ) := by
    rwa [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
  have hF_wit : ∀ τ ∈ F, ∃ ω : NoodleSpace, ω ∈ EncCyl τ ∧ ω ∈ GoodAtRadius R₀ := fun τ hτ => hF_mem τ hτ
  choose ωF hωF_cyl hωF_good using hF_wit
  let cOf (τ : TauType) : ℕ := (τ.1.2.1 + 1 - τ.1.1).toNat / 2
  let dOf (τ : TauType) : ℕ := (τ.2.2.1 + 1 - τ.2.1).toNat / 2
  let qLOf (τ : TauType) : ℕ := (-τ.1.1).toNat
  let wLOf (τ : TauType) : List Bool := subword (fun z => tauPat τ (z, false)) τ.1.1 (τ.1.2.1 + 1)
  let wUOf (τ : TauType) : List Bool := subword (fun z => tauPat τ (z, true)) τ.2.1 (τ.2.2.1 + 1)
  have hτ_props : ∀ τ (hτ : τ ∈ F),
      isValidTau τ ∧
      wLOf τ = subword (lowerWord (ωF τ hτ)) τ.1.1 (τ.1.2.1 + 1) ∧
      wUOf τ = subword (upperWord (ωF τ hτ)) τ.2.1 (τ.2.2.1 + 1) ∧
      (wLOf τ).length = 2 * cOf τ ∧ isDyck (wLOf τ) ∧
      (wUOf τ).length = 2 * dOf τ ∧ isDyck (wUOf τ) ∧
      noodleMeasure (EncCyl τ) = ENNReal.ofReal ((4 : ℝ)⁻¹ ^ cOf τ * (4 : ℝ)⁻¹ ^ dOf τ) := by
    intro τ hτ
    have hc := hEnc_char (ωF τ hτ) τ (hωF_good τ hτ).1 (hωF_cyl τ hτ)
    have hcyl := hωF_cyl τ hτ; dsimp only [EncCyl] at hcyl; rw [if_pos hc.1] at hcyl
    have hwL_eq : wLOf τ = subword (lowerWord (ωF τ hτ)) τ.1.1 (τ.1.2.1 + 1) := by
      apply List.ext_getElem
      · simp [wLOf, subword]
      · intro i hi1 hi2
        rw [subword_length] at hi1; simp only [wLOf, subword, List.getElem_ofFn, lowerWord]
        have hz : τ.1.1 + (i : ℤ) ∈ Finset.Icc τ.1.1 τ.1.2.1 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact (mem_cyl_iff.mp hcyl (τ.1.1 + (i : ℤ), false)
          (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hz, Finset.mem_singleton_self _⟩))).symm
    have hwU_eq : wUOf τ = subword (upperWord (ωF τ hτ)) τ.2.1 (τ.2.2.1 + 1) := by
      apply List.ext_getElem
      · simp [wUOf, subword]
      · intro i hi1 hi2
        rw [subword_length] at hi1; simp only [wUOf, subword, List.getElem_ofFn, upperWord]
        have hz : τ.2.1 + (i : ℤ) ∈ Finset.Icc τ.2.1 τ.2.2.1 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact (mem_cyl_iff.mp hcyl (τ.2.1 + (i : ℤ), true)
          (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hz, Finset.mem_singleton_self _⟩))).symm
    have hL_dyck : isDyck (wLOf τ) := by
      rw [hwL_eq]
      exact (lineMatch_eq_matchOfDyck (hωF_good τ hτ).1.2.1 (by have := hc.1.1.1; have := hc.1.1.2.1; omega) hc.2.1).choose
    have hU_dyck : isDyck (wUOf τ) := by
      rw [hwU_eq]
      exact (lineMatch_eq_matchOfDyck (hωF_good τ hτ).1.1 (by have := hc.1.2.1; have := hc.1.2.2.1; omega) hc.2.2.2.1).choose
    have hL_even : (wLOf τ).length = 2 * cOf τ := by
      have hs := wordSum_eq_two_mul_countTrue_sub (wLOf τ)
      rw [hL_dyck.2] at hs
      have hlen : (wLOf τ).length = (τ.1.2.1 + 1 - τ.1.1).toNat := subword_length _ _ _
      dsimp only [cOf]; omega
    have hU_even : (wUOf τ).length = 2 * dOf τ := by
      have hs := wordSum_eq_two_mul_countTrue_sub (wUOf τ)
      rw [hU_dyck.2] at hs
      have hlen : (wUOf τ).length = (τ.2.2.1 + 1 - τ.2.1).toNat := subword_length _ _ _
      dsimp only [dOf]; omega
    have hmeas : noodleMeasure (EncCyl τ) = ENNReal.ofReal ((4 : ℝ)⁻¹ ^ cOf τ * (4 : ℝ)⁻¹ ^ dOf τ) := by
      dsimp only [EncCyl]; rw [if_pos hc.1, fairProd_cyl]
      have hdisj : Disjoint (Finset.Icc τ.1.1 τ.1.2.1 ×ˢ ({false} : Finset Bool))
          (Finset.Icc τ.2.1 τ.2.2.1 ×ˢ ({true} : Finset Bool)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have hb1 := Finset.mem_singleton.mp (Finset.mem_product.mp h1).2
        have hb2 := Finset.mem_singleton.mp (Finset.mem_product.mp h2).2
        rw [hb1] at hb2; cases hb2
      have hcard : (tauSet τ).card = 2 * cOf τ + 2 * dOf τ := by
        unfold tauSet
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
            Finset.card_singleton, Finset.card_singleton, mul_one, mul_one,
            Int.card_Icc, Int.card_Icc]
        have hlenL : (wLOf τ).length = (τ.1.2.1 + 1 - τ.1.1).toNat := subword_length _ _ _
        have hlenU : (wUOf τ).length = (τ.2.2.1 + 1 - τ.2.1).toNat := subword_length _ _ _
        omega
      rw [hcard, pow_add, pow_mul, pow_mul]
      have h24 : ((2 : ℝ≥0∞)⁻¹ ^ 2) = ENNReal.ofReal (4 : ℝ)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ENNReal.inv_pow]
      rw [h24, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
    exact ⟨hc.1, hwL_eq, hwU_eq, hL_even, hL_dyck, hU_even, hU_dyck, hmeas⟩
  have hF_sum_R : 1 - δ / 3 < ∑ τ ∈ F, (4 : ℝ)⁻¹ ^ cOf τ * (4 : ℝ)⁻¹ ^ dOf τ := by
    have hEq : ∑ τ ∈ F, noodleMeasure (EncCyl τ) =
        ENNReal.ofReal (∑ τ ∈ F, (4 : ℝ)⁻¹ ^ cOf τ * (4 : ℝ)⁻¹ ^ dOf τ) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun τ _ => by positivity)]
      exact Finset.sum_congr rfl (fun τ hτ => (hτ_props τ hτ).2.2.2.2.2.2.2)
    rw [hEq] at hF_sum
    have hpos_sum : 0 < ∑ τ ∈ F, (4 : ℝ)⁻¹ ^ cOf τ * (4 : ℝ)⁻¹ ^ dOf τ := by
      by_contra hle
      have h0 : ∑ τ ∈ F, (4 : ℝ)⁻¹ ^ cOf τ * (4 : ℝ)⁻¹ ^ dOf τ = 0 :=
        le_antisymm (not_lt.mp hle) (Finset.sum_nonneg (fun _ _ => by positivity))
      rw [h0, ENNReal.ofReal_zero] at hF_sum; exact not_lt_of_ge bot_le hF_sum
    exact (ENNReal.ofReal_lt_ofReal_iff hpos_sum).mp hF_sum
  set K_max : ℕ := max (R₀ + L + 2)
    (F.sup (fun τ => max (2 * cOf τ + L + 2)
      (max (2 * dOf τ + 2) (max ((-τ.1.1).toNat + (τ.1.2.1).toNat + L + 2)
        ((-τ.2.1).toNat + (τ.2.2.1).toNat + 2)))))
  have hK_tau : ∀ τ ∈ F,
      cOf τ + 1 ≤ K_max ∧ 2 * dOf τ + 1 ≤ K_max ∧
      -(K_max : ℤ) ≤ τ.1.1 ∧ τ.1.2.1 + (L : ℤ) ≤ (K_max : ℤ) ∧
      -(K_max : ℤ) ≤ τ.2.1 ∧ τ.2.2.1 ≤ (K_max : ℤ) ∧ R₀ + L ≤ K_max := by
    intro τ hτ
    have hsup := Finset.le_sup (f := fun τ => max (2 * cOf τ + L + 2)
      (max (2 * dOf τ + 2) (max ((-τ.1.1).toNat + (τ.1.2.1).toNat + L + 2)
        ((-τ.2.1).toNat + (τ.2.2.1).toNat + 2)))) hτ
    have hle1 : 2 * cOf τ + L + 2 ≤ K_max := le_trans (le_max_left _ _) (le_trans hsup (le_max_right _ _))
    have hle2 : 2 * dOf τ + 2 ≤ K_max := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans hsup (le_max_right _ _))
    have hle3 : (-τ.1.1).toNat + (τ.1.2.1).toNat + L + 2 ≤ K_max :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (le_trans hsup (le_max_right _ _))
    have hle4 : (-τ.2.1).toNat + (τ.2.2.1).toNat + 2 ≤ K_max :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (le_trans hsup (le_max_right _ _))
    have hleR : R₀ + L + 2 ≤ K_max := le_max_left _ _
    have hval := (hτ_props τ hτ).1
    have huL := hval.1.1; have hvL := hval.1.2.1
    have huU := hval.2.1; have hvU := hval.2.2.1
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  let FinLower (b : ℕ) (hb : 1 ≤ b) (τ : TauType) : Finset (List Bool) :=
    (dyckWords (b - cOf τ)).image (fun D_rest => rotDyck hb (qLOf τ) (wLOf τ ++ D_rest))
  let FinUpper (N : ℕ) [NeZero N] (τ : TauType) : Finset (CircWord N) :=
    (negUpper N).filter (fun wU => (circToList (rot (embedFin N τ.2.1) wU)).take (2 * dOf τ) = wUOf τ)
  have hfin_bound : ∀ b : ℕ, K_max + 2 ≤ b →
      let N := L + 2 * b
      haveI : NeZero N := ⟨by omega⟩
      ∑ τ ∈ F, ((catalan (b - cOf τ) : ℝ) / (catalan b : ℝ)) *
          ((4 : ℝ)⁻¹ ^ dOf τ * (uN (N - 2 * dOf τ) / uN N)) ≤
        (((dyckWords b ×ˢ negUpper N).filter (fun p =>
            if hlen : (centralBlock r short ++ p.1).length = N then
              throughPaths (listToCirc (centralBlock r short ++ p.1) hlen) p.2 ≤ h
            else False)).card : ℝ) /
          (((dyckWords b).card : ℝ) * ((negUpper N).card : ℝ)) := by
    intro b hb_ge N
    have : NeZero N := ⟨by omega⟩
    have hb1 : 1 ≤ b := by omega
    have hN_gt : 2 * K_max + 1 < N := by omega
    have hinj_emb := embedFin_injOn (N := N) hN_gt
    have hFL_sub : ∀ τ ∈ F, FinLower b hb1 τ ⊆ dyckWords b := by
      intro τ hτ D hD
      obtain ⟨D_rest, hDr, rfl⟩ := Finset.mem_image.mp hD
      have hDr' := mem_dyckWords_iff.mp hDr
      have hp := hτ_props τ hτ
      have hK := hK_tau τ hτ
      apply rotDyck_mem hb1 (qLOf τ)
      exact mem_dyckWords_iff.mpr ⟨by rw [List.length_append, hp.2.2.2.1, hDr'.1]; omega,
        isDyck_append hp.2.2.2.2.1 hDr'.2⟩
    have hFL_card : ∀ τ ∈ F, (FinLower b hb1 τ).card = catalan (b - cOf τ) := by
      intro τ hτ
      have hp := hτ_props τ hτ
      have hK := hK_tau τ hτ
      rw [← card_dyckWords_eq_catalan (b - cOf τ)]
      refine Finset.card_image_of_injOn (fun D₁ hD₁ D₂ hD₂ heq => ?_)
      have hD₁' := mem_dyckWords_iff.mp hD₁
      have hD₂' := mem_dyckWords_iff.mp hD₂
      have hw1 : wLOf τ ++ D₁ ∈ dyckWords b :=
        mem_dyckWords_iff.mpr ⟨by rw [List.length_append, hp.2.2.2.1, hD₁'.1]; omega, isDyck_append hp.2.2.2.2.1 hD₁'.2⟩
      have hw2 : wLOf τ ++ D₂ ∈ dyckWords b :=
        mem_dyckWords_iff.mpr ⟨by rw [List.length_append, hp.2.2.2.1, hD₂'.1]; omega, isDyck_append hp.2.2.2.2.1 hD₂'.2⟩
      exact List.append_cancel_left (rotDyck_injOn hb1 (qLOf τ) hw1 hw2 heq)
    have hctl_inj : Function.Injective (circToList (N := N)) := fun w₁ w₂ h => funext fun i => by
      have hi := congrArg (fun l => l[i.1]?) h
      simpa [circToList] using hi
    have hnegU_card : ((negUpper N).card : ℝ) = (2 : ℝ) ^ N * uN N := by
      have hbij : (negUpper N).card = ((allWords N).filter (fun w => wordSum w < 0)).card := by
        refine Finset.card_bij (fun w _ => circToList w) ?_ ?_ ?_
        · intro w hw
          simp only [negUpper, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact Finset.mem_filter.mpr ⟨mem_allWords_iff.mpr (circToList_length w), by rwa [wordSum_circToList]⟩
        · intro w₁ _ w₂ _ h; exact hctl_inj h
        · intro l hl
          simp only [Finset.mem_filter, mem_allWords_iff] at hl
          refine ⟨listToCirc l hl.1, ?_, circToList_listToCirc l hl.1⟩
          simp only [negUpper, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← wordSum_circToList, circToList_listToCirc]; exact hl.2
      rw [hbij, ← prob_words_neg_sum N]
      have h2 : (2 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ N = 1 := by rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
      linear_combination -(((allWords N).filter (fun w => wordSum w < 0)).card : ℝ) * h2
    have hFU_card : ∀ τ ∈ F, ((FinUpper N τ).card : ℝ) = (2 : ℝ) ^ (N - 2 * dOf τ) * uN (N - 2 * dOf τ) := by
      intro τ hτ
      have hp := hτ_props τ hτ
      have hK := hK_tau τ hτ
      have hbij : (FinUpper N τ).card =
          ((allWords (N - 2 * dOf τ)).filter (fun rest => wordSum rest < 0)).card := by
        refine Finset.card_bij (fun wU _ => (circToList (rot (embedFin N τ.2.1) wU)).drop (2 * dOf τ)) ?_ ?_ ?_
        · intro wU hwU
          simp only [FinUpper, negUpper, Finset.mem_filter, Finset.mem_univ, true_and] at hwU
          refine Finset.mem_filter.mpr ⟨mem_allWords_iff.mpr (by simp [circToList_length]), ?_⟩
          have hsplit := List.take_append_drop (2 * dOf τ) (circToList (rot (embedFin N τ.2.1) wU))
          have hsum := congrArg wordSum hsplit
          rw [wordSum_append, hwU.2, hp.2.2.2.2.2.2.1.2, zero_add, wordSum_circToList, circSum_rot] at hsum
          linarith [hwU.1]
        · intro w₁ hw₁ w₂ hw₂ heq
          simp only [FinUpper, Finset.mem_filter] at hw₁ hw₂
          have hcl : circToList (rot (embedFin N τ.2.1) w₁) = circToList (rot (embedFin N τ.2.1) w₂) := by
            rw [← List.take_append_drop (2 * dOf τ) (circToList (rot (embedFin N τ.2.1) w₁)),
                ← List.take_append_drop (2 * dOf τ) (circToList (rot (embedFin N τ.2.1) w₂)),
                hw₁.2, hw₂.2, heq]
          have hrot := hctl_inj hcl
          have := congrArg (rot (-embedFin N τ.2.1)) hrot
          rwa [rot_add, rot_add, neg_add_cancel, rot_zero, rot_zero] at this
        · intro rest hrest
          simp only [Finset.mem_filter, mem_allWords_iff] at hrest
          have hlen_c : (wUOf τ ++ rest).length = N := by
            rw [List.length_append, hp.2.2.2.2.2.1, hrest.1]; omega
          set w' := listToCirc (wUOf τ ++ rest) hlen_c
          refine ⟨rot (-embedFin N τ.2.1) w', ?_, ?_⟩
          · simp only [FinUpper, negUpper, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [rot_add, add_neg_cancel, rot_zero, circSum_rot, ← wordSum_circToList,
                circToList_listToCirc, wordSum_append, hp.2.2.2.2.2.2.1.2, zero_add]
            exact ⟨hrest.2, by rw [List.take_left' hp.2.2.2.2.2.1]⟩
          · rw [rot_add, add_neg_cancel, rot_zero, circToList_listToCirc, List.drop_left' hp.2.2.2.2.2.1]
      rw [hbij, ← prob_words_neg_sum (N - 2 * dOf τ)]
      have h2 : (2 : ℝ) ^ (N - 2 * dOf τ) * (2 : ℝ)⁻¹ ^ (N - 2 * dOf τ) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
      linear_combination -(((allWords (N - 2 * dOf τ)).filter (fun w => wordSum w < 0)).card : ℝ) * h2
    have hLower_match : ∀ τ (hτ : τ ∈ F) (D : List Bool) (hD : D ∈ FinLower b hb1 τ),
        have hD' := mem_dyckWords_iff.mp (hFL_sub τ hτ hD)
        have hlen : (centralBlock r short ++ D).length = N := by rw [List.length_append, hD'.1]
        have : NeZero (2 * b) := ⟨by omega⟩
        ∀ n : ℤ, τ.1.1 ≤ n → n ≤ τ.1.2.1 →
          ((matchOfDyck D hD'.1 hD'.2).perm (embedFin (2 * b) n)).1 =
            (embedFin (2 * b) (lineMatch (lowerWord (ωF τ hτ)) n)).1 ∧
          circMatch (listToCirc (centralBlock r short ++ D) hlen) (embedFin N (skipInterval 0 L n)) =
            embedFin N (skipInterval 0 L (lineMatch (lowerWord (ωF τ hτ)) n)) := by
      intro τ hτ D hD hD' hlen _ n hn1 hn2
      obtain ⟨D_rest, hDr, rfl⟩ := Finset.mem_image.mp hD
      have hDr' := mem_dyckWords_iff.mp hDr
      have hp := hτ_props τ hτ
      have hK := hK_tau τ hτ
      have hc := hEnc_char (ωF τ hτ) τ (hωF_good τ hτ).1 (hωF_cyl τ hτ)
      have hW_mem : wLOf τ ++ D_rest ∈ dyckWords b :=
        mem_dyckWords_iff.mpr ⟨by rw [List.length_append, hp.2.2.2.1, hDr'.1]; omega, isDyck_append hp.2.2.2.2.1 hDr'.2⟩
      have hrot_m := rotDyck_match hb1 (qLOf τ) hW_mem
      have hpref_m : ∀ j : Fin (2 * cOf τ),
          ((matchOfDyck (wLOf τ ++ D_rest) (mem_dyckWords_iff.mp hW_mem).1 (mem_dyckWords_iff.mp hW_mem).2).perm
            ⟨j.1, by omega⟩).1 =
          ((matchOfDyck (wLOf τ) hp.2.2.2.1 hp.2.2.2.2.1).perm j).1 := by
        intro j
        set w0 : CircWord (2 * b + 1) := listToCirc (false :: (wLOf τ ++ D_rest))
          (by simp [(mem_dyckWords_iff.mp hW_mem).1])
        have hw0_sum : circSum w0 = -1 := by
          rw [← wordSum_circToList, circToList_listToCirc, wordSum_cons,
              (mem_dyckWords_iff.mp hW_mem).2.2]; simp [signVal]
        have hpref_r : (circToList (rot 1 w0)).take (2 * cOf τ) = wLOf τ := by
          rw [circToList_rot, circToList_listToCirc]
          have h1 : (1 : Fin (2 * b + 1)).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * b + 1)]
          rw [h1, List.rotate_cons_succ, List.rotate_zero, List.append_assoc,
              List.take_left' hp.2.2.2.1]
        have hcm := circMatch_dyck_prefix (by rw [circSum_rot]; omega : circSum (rot 1 w0) < 0)
          (by omega : 2 * cOf τ < 2 * b + 1) hp.2.2.2.1 hp.2.2.2.2.1 hpref_r j
        rw [circMatch_rot] at hcm
        have hj1 : (⟨j.1, by omega⟩ : Fin (2 * b + 1)) + 1 = (⟨j.1, by omega⟩ : Fin (2 * b)).succ := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * b + 1),
            Nat.mod_eq_of_lt (by omega : j.1 + 1 < 2 * b + 1)]
        rw [hj1] at hcm
        have hval := eq_add_of_sub_eq hcm
        have hsucc : ((matchOfDyck (wLOf τ ++ D_rest) (mem_dyckWords_iff.mp hW_mem).1
            (mem_dyckWords_iff.mp hW_mem).2).perm ⟨j.1, by omega⟩).succ =
            circMatch w0 (⟨j.1, by omega⟩ : Fin (2 * b)).succ := by
          unfold matchOfDyck; dsimp only [Equiv.coe_fn_mk]; exact Fin.succ_pred _ _
        have hpred := congrArg Fin.val (hsucc.trans hval)
        simp only [Fin.val_succ, Fin.val_add, Fin.val_one'] at hpred
        rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * b + 1),
            Nat.mod_eq_of_lt (by have := ((matchOfDyck (wLOf τ) hp.2.2.2.1 hp.2.2.2.2.1).perm j).2; omega)] at hpred
        omega
      have hlm_m := lineMatch_eq_matchOfDyck (hωF_good τ hτ).1.2.1 (by have := hc.1.1.1; have := hc.1.1.2.1; omega) hc.2.1
      have hlm_eq : ∀ j : Fin (2 * cOf τ),
          lineMatch (lowerWord (ωF τ hτ)) (τ.1.1 + (j.1 : ℤ)) =
            τ.1.1 + (((matchOfDyck (wLOf τ) hp.2.2.2.1 hp.2.2.2.2.1).perm j).1 : ℤ) := by
        intro j
        have hL_eq : (τ.1.2.1 + 1 - τ.1.1).toNat = 2 * cOf τ := by rw [← subword_length (lowerWord (ωF τ hτ)), ← hp.2.1, hp.2.2.2.1]
        have h1 := hlm_m.choose_spec ⟨j.1, by omega⟩
        have hcongr := matchOfDyck_congr (subword_length (lowerWord (ωF τ hτ)) τ.1.1 (τ.1.2.1 + 1))
          (by rw [hL_eq]; exact hp.2.2.2.1) hlm_m.choose hp.2.2.2.2.1 hp.2.1.symm
        have hp_eq : ((matchOfDyck (subword (lowerWord (ωF τ hτ)) τ.1.1 (τ.1.2.1 + 1))
            (subword_length _ _ _) hlm_m.choose).perm ⟨j.1, by omega⟩).1 =
            ((matchOfDyck (wLOf τ) hp.2.2.2.1 hp.2.2.2.2.1).perm j).1 := by
          have h2 := congrArg (fun M => (M.perm ⟨j.1, by omega⟩).1) hcongr
          rw [h2]
          have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (w : List Bool) (hl1 : w.length = m₁) (hl2 : w.length = m₂)
              (hd : isDyck w) (k : ℕ) (hk1 : k < m₁) (hk2 : k < m₂),
              ((matchOfDyck w hl1 hd).perm ⟨k, hk1⟩).1 = ((matchOfDyck w hl2 hd).perm ⟨k, hk2⟩).1 := by
            intro m₁ m₂ hm; subst hm; intro _ _ _ _ _ _ _; rfl
          exact hcast _ _ hL_eq (wLOf τ) _ hp.2.2.2.1 hp.2.2.2.2.1 j.1 (by omega) j.2
        rw [h1, hp_eq]
      have hidx_n : (embedFin (2 * b) n + finOfNat (2 * b) (qLOf τ)).1 = (n - τ.1.1).toNat := by
        have heq := embedFin_add (N := 2 * b) n (qLOf τ)
        rw [← heq, embedFin_nonneg (by dsimp only [qLOf]; have := hc.1.1.1; omega)
          (by dsimp only [qLOf]; have := hc.1.1.1; have := hc.1.1.2.1; omega)]
        dsimp only [qLOf]; have := hc.1.1.1; omega
      have hjn_lt : (n - τ.1.1).toNat < 2 * cOf τ := by
        have hlen : (wLOf τ).length = (τ.1.2.1 + 1 - τ.1.1).toNat := subword_length _ _ _
        omega
      set m := lineMatch (lowerWord (ωF τ hτ)) n
      have hm_eq : m = τ.1.1 + (((matchOfDyck (wLOf τ) hp.2.2.2.1 hp.2.2.2.2.1).perm ⟨(n - τ.1.1).toNat, hjn_lt⟩).1 : ℤ) := by
        have h := hlm_eq ⟨(n - τ.1.1).toNat, hjn_lt⟩
        have hn_eq : τ.1.1 + (((n - τ.1.1).toNat : ℕ) : ℤ) = n := by omega
        rwa [hn_eq] at h
      have hm_range : τ.1.1 ≤ m ∧ m ≤ τ.1.2.1 := by
        have hlt := ((matchOfDyck (wLOf τ) hp.2.2.2.1 hp.2.2.2.2.1).perm ⟨(n - τ.1.1).toNat, hjn_lt⟩).2
        have hlen : (wLOf τ).length = (τ.1.2.1 + 1 - τ.1.1).toNat := subword_length _ _ _
        omega
      have hM_perm : (matchOfDyck (rotDyck hb1 (qLOf τ) (wLOf τ ++ D_rest)) hD'.1 hD'.2).perm (embedFin (2 * b) n) =
          embedFin (2 * b) m := by
        have h1 := congrArg (fun p : Equiv.Perm (Fin (2 * b)) => p (embedFin (2 * b) n)) hrot_m
        rw [rotMatchNat_perm] at h1
        rw [h1]
        have harg : embedFin (2 * b) n + finOfNat (2 * b) (qLOf τ) = ⟨(n - τ.1.1).toNat, by omega⟩ :=
          Fin.ext hidx_n
        rw [harg]
        have hval := hpref_m ⟨(n - τ.1.1).toNat, hjn_lt⟩
        have hres : (matchOfDyck (wLOf τ ++ D_rest) (mem_dyckWords_iff.mp hW_mem).1
            (mem_dyckWords_iff.mp hW_mem).2).perm ⟨(n - τ.1.1).toNat, by omega⟩ =
            embedFin (2 * b) m + finOfNat (2 * b) (qLOf τ) := by
          apply Fin.ext
          rw [hval]
          have hidx_m : (embedFin (2 * b) m + finOfNat (2 * b) (qLOf τ)).1 = (m - τ.1.1).toNat := by
            rw [← embedFin_add, embedFin_nonneg (by dsimp only [qLOf]; have := hc.1.1.1; omega)
              (by dsimp only [qLOf]; have := hc.1.1.1; have := hc.1.1.2.1; omega)]
            dsimp only [qLOf]; have := hc.1.1.1; omega
          rw [hidx_m]; omega
        rw [hres, add_sub_cancel_right]
      refine ⟨congrArg Fin.val hM_perm, ?_⟩
      set wL_fin := listToCirc (centralBlock r short ++ rotDyck hb1 (qLOf τ) (wLOf τ ++ D_rest)) hlen
      have hneg_wL : circSum wL_fin < 0 := by
        have hb_sp := assembled_sum_and_ports hr short hshort _ hD'.2 hlen
        rw [hb_sp.1]; omega
      have hpref_D : (circToList (rot (finOfNat N L) wL_fin)).take (2 * b) =
          rotDyck hb1 (qLOf τ) (wLOf τ ++ D_rest) := by
        rw [circToList_rot, circToList_listToCirc]
        have hL_mod : (finOfNat N L).1 = L := by simp [finOfNat_val, Nat.mod_eq_of_lt (by omega : L < N)]
        rw [hL_mod, List.rotate_eq_drop_append_take (by omega),
            List.drop_left' (rfl : (centralBlock r short).length = L), List.take_left' hD'.1]
      have hcm_D := circMatch_dyck_prefix (by rw [circSum_rot]; exact hneg_wL)
        (by omega : 2 * b < N) hD'.1 hD'.2 hpref_D (embedFin (2 * b) n)
      rw [circMatch_rot] at hcm_D
      have hcm_D' : circMatch wL_fin (⟨(embedFin (2 * b) n).1, by omega⟩ + finOfNat N L) - finOfNat N L =
          ⟨(embedFin (2 * b) m).1, by omega⟩ :=
        hcm_D.trans (Fin.ext (congrArg (Fin.val (n := 2 * b)) hM_perm))
      have hshift_eq : ∀ z : ℤ, -(K_max : ℤ) ≤ z → z ≤ (K_max : ℤ) →
          (⟨(embedFin (2 * b) z).1, by omega⟩ : Fin N) + finOfNat N L = embedFin N (skipInterval 0 L z) := by
        intro z hz1 hz2
        unfold skipInterval
        by_cases hz0 : z < 0
        · rw [if_pos hz0]
          ext; simp only [Fin.val_add, finOfNat_val]
          rw [embedFin_neg hz0 (by omega), embedFin_neg hz0 (by omega),
              Nat.mod_eq_of_lt (by omega : L < N), Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [if_neg hz0]
          ext; simp only [Fin.val_add, finOfNat_val]
          rw [embedFin_nonneg (by omega) (by omega), embedFin_nonneg (by omega) (by omega),
              Nat.mod_eq_of_lt (by omega : L < N), Nat.mod_eq_of_lt (by omega)]
          omega
      rw [hshift_eq n (by omega) (by omega)] at hcm_D'
      have hval := eq_add_of_sub_eq hcm_D'
      rw [hval, hshift_eq m (by omega) (by omega)]
    have hUpper_match : ∀ τ (hτ : τ ∈ F) (wU : CircWord N) (hwU : wU ∈ FinUpper N τ),
        ∀ z : ℤ, τ.2.1 ≤ z → z ≤ τ.2.2.1 →
          circMatch wU (embedFin N z) = embedFin N (lineMatch (upperWord (ωF τ hτ)) z) := by
      intro τ hτ wU hwU z hz1 hz2
      simp only [FinUpper, negUpper, Finset.mem_filter, Finset.mem_univ, true_and] at hwU
      have hp := hτ_props τ hτ
      have hK := hK_tau τ hτ
      have hc := hEnc_char (ωF τ hτ) τ (hωF_good τ hτ).1 (hωF_cyl τ hτ)
      have hlen_U : (wUOf τ).length = (τ.2.2.1 + 1 - τ.2.1).toNat := subword_length _ _ _
      have hj_lt : (z - τ.2.1).toNat < 2 * dOf τ := by omega
      have hcm := circMatch_dyck_prefix (by rw [circSum_rot]; exact hwU.1)
        (by omega : 2 * dOf τ < N) hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hwU.2 ⟨(z - τ.2.1).toNat, hj_lt⟩
      rw [circMatch_rot] at hcm
      have harg : (⟨(z - τ.2.1).toNat, by omega⟩ : Fin N) + embedFin N τ.2.1 = embedFin N z := by
        have hfn : (⟨(z - τ.2.1).toNat, by omega⟩ : Fin N) = finOfNat N (z - τ.2.1).toNat := by
          ext; simp only [finOfNat_val]; exact (Nat.mod_eq_of_lt (by omega)).symm
        rw [add_comm, hfn, ← embedFin_add]
        congr 1; omega
      rw [harg] at hcm
      have hval := eq_add_of_sub_eq hcm
      rw [hval]
      have hlm_m := lineMatch_eq_matchOfDyck (hωF_good τ hτ).1.1 (by have := hc.1.2.1; have := hc.1.2.2.1; omega) hc.2.2.2.1
      have hL_eq : (τ.2.2.1 + 1 - τ.2.1).toNat = 2 * dOf τ := by omega
      have h1 := hlm_m.choose_spec ⟨(z - τ.2.1).toNat, by omega⟩
      have hz_eq : τ.2.1 + (((z - τ.2.1).toNat : ℕ) : ℤ) = z := by omega
      rw [hz_eq] at h1
      have hcongr := matchOfDyck_congr (subword_length (upperWord (ωF τ hτ)) τ.2.1 (τ.2.2.1 + 1))
        (by rw [hL_eq]; exact hp.2.2.2.2.2.1) hlm_m.choose hp.2.2.2.2.2.2.1 hp.2.2.1.symm
      have hp_eq : ((matchOfDyck (subword (upperWord (ωF τ hτ)) τ.2.1 (τ.2.2.1 + 1))
          (subword_length _ _ _) hlm_m.choose).perm ⟨(z - τ.2.1).toNat, by omega⟩).1 =
          ((matchOfDyck (wUOf τ) hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1).perm ⟨(z - τ.2.1).toNat, hj_lt⟩).1 := by
        have h2 := congrArg (fun M => (M.perm ⟨(z - τ.2.1).toNat, by omega⟩).1) hcongr
        rw [h2]
        have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (w : List Bool) (hl1 : w.length = m₁) (hl2 : w.length = m₂)
            (hd : isDyck w) (k : ℕ) (hk1 : k < m₁) (hk2 : k < m₂),
            ((matchOfDyck w hl1 hd).perm ⟨k, hk1⟩).1 = ((matchOfDyck w hl2 hd).perm ⟨k, hk2⟩).1 := by
          intro m₁ m₂ hm; subst hm; intro _ _ _ _ _ _ _; rfl
        exact hcast _ _ hL_eq (wUOf τ) _ hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 (z - τ.2.1).toNat (by omega) hj_lt
      rw [h1, hp_eq, embedFin_add, add_comm]
      congr 1; ext; simp [finOfNat_val, Nat.mod_eq_of_lt (by omega :
        ((matchOfDyck (wUOf τ) hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1).perm ⟨(z - τ.2.1).toNat, hj_lt⟩).1 < N)]
    have hdisj_F : Set.PairwiseDisjoint (F : Set TauType) (fun τ => FinLower b hb1 τ ×ˢ FinUpper N τ) := by
      intro τ₁ hτ₁ τ₂ hτ₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨D, wU⟩ h1 h2
      rw [Finset.mem_product] at h1 h2
      have hc1 := hEnc_char (ωF τ₁ hτ₁) τ₁ (hωF_good τ₁ hτ₁).1 (hωF_cyl τ₁ hτ₁)
      have hc2 := hEnc_char (ωF τ₂ hτ₂) τ₂ (hωF_good τ₂ hτ₂).1 (hωF_cyl τ₂ hτ₂)
      have hK1 := hK_tau τ₁ hτ₁; have hK2 := hK_tau τ₂ hτ₂
      have : NeZero (2 * b) := ⟨by omega⟩
      have hinj_2b := embedFin_injOn (N := 2 * b) (K := K_max) (by omega)
      have hL_eq : τ₁.1 = τ₂.1 := by
        have hM1 := fun n hn1 hn2 => (hLower_match τ₁ hτ₁ D h1.1 n hn1 hn2).1
        have hM2 := fun n hn1 hn2 => (hLower_match τ₂ hτ₂ D h2.1 n hn1 hn2).1
        have huv : τ₁.1.1 = τ₂.1.1 ∧ τ₁.1.2.1 = τ₂.1.2.1 := by
          by_cases hu : τ₁.1.1 = τ₂.1.1
          · refine ⟨hu, ?_⟩
            have e1 := hM1 τ₁.1.1 le_rfl (by have := hc1.1.1.1; have := hc1.1.1.2.1; omega)
            have e2 := hM2 τ₂.1.1 le_rfl (by have := hc2.1.1.1; have := hc2.1.1.2.1; omega)
            rw [hc1.2.1] at e1; rw [hc2.2.1] at e2
            have e2' : ((matchOfDyck D (mem_dyckWords_iff.mp (hFL_sub τ₂ hτ₂ h2.1)).1
                (mem_dyckWords_iff.mp (hFL_sub τ₂ hτ₂ h2.1)).2).perm (embedFin (2 * b) τ₁.1.1)).1 =
                (embedFin (2 * b) τ₂.1.2.1).1 := by rw [hu]; exact e2
            exact hinj_2b ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Fin.ext (e1.symm.trans e2'))
          · exfalso; rcases lt_or_gt_of_ne hu with hlt | hgt
            · have e1 := hM1 τ₂.1.1 hlt.le (by have := hc2.1.1.1; have := hc1.1.1.2.1; omega)
              have e2 := hM2 τ₂.1.1 le_rfl (by have := hc2.1.1.1; have := hc2.1.1.2.1; omega)
              rw [hc2.2.1] at e2
              have hnc := lineMatch_noncrossing (hωF_good τ₁ hτ₁).1.2.1 hc1.2.1 hlt
                (by have := hc2.1.1.1; have := hc1.1.1.2.1; omega)
              have hm_eq : lineMatch (lowerWord (ωF τ₁ hτ₁)) τ₂.1.1 = τ₂.1.2.1 :=
                hinj_2b ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Fin.ext (e1.symm.trans e2))
              rw [hm_eq] at hnc
              exact hc1.2.2.1 τ₂.1.1 τ₂.1.2.1 hlt hc2.1.1.1 hc2.1.1.2.1 hnc.2 hm_eq
            · have e2 := hM2 τ₁.1.1 hgt.le (by have := hc1.1.1.1; have := hc2.1.1.2.1; omega)
              have e1 := hM1 τ₁.1.1 le_rfl (by have := hc1.1.1.1; have := hc1.1.1.2.1; omega)
              rw [hc1.2.1] at e1
              have hnc := lineMatch_noncrossing (hωF_good τ₂ hτ₂).1.2.1 hc2.2.1 hgt
                (by have := hc1.1.1.1; have := hc2.1.1.2.1; omega)
              have hm_eq : lineMatch (lowerWord (ωF τ₂ hτ₂)) τ₁.1.1 = τ₁.1.2.1 :=
                hinj_2b ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Fin.ext (e2.symm.trans e1))
              rw [hm_eq] at hnc
              exact hc2.2.2.1 τ₁.1.1 τ₁.1.2.1 hgt hc1.1.1.1 hc1.1.1.2.1 hnc.2 hm_eq
        rcases τ₁ with ⟨⟨u₁, v₁, f₁⟩, U₁⟩; rcases τ₂ with ⟨⟨u₂, v₂, f₂⟩, U₂⟩
        dsimp only [isValidTau, isMinArc] at huv hM1 hM2 hc1 hc2 hK1 hK2
        rcases huv with ⟨rfl, rfl⟩
        refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
        funext ⟨z, hz⟩
        have hz_le := Finset.mem_Icc.mp hz
        have hz1 : u₁ ≤ z := hz_le.1
        have hz2 : z ≤ v₁ := hz_le.2
        have hu1_lt_v1 : u₁ < v₁ := by have := hc1.1.1.1; have := hc1.1.1.2.1; omega
        have e1 := hM1 z hz_le.1 hz_le.2
        have e2 := hM2 z hz_le.1 hz_le.2
        set s₁ := lowerWord (ωF _ hτ₁)
        set s₂ := lowerWord (ωF _ hτ₂)
        have hm1_in : u₁ ≤ lineMatch s₁ z ∧ lineMatch s₁ z ≤ v₁ := by
          by_cases hzu : z = u₁
          · rw [hzu, hc1.2.1]; exact ⟨by omega, le_rfl⟩
          · by_cases hzv : z = v₁
            · have h1 : lineMatch s₁ u₁ = v₁ := hc1.2.1
              have hsq : lineMatch s₁ v₁ = u₁ := by
                rw [← h1]; change (lineMatch s₁ * lineMatch s₁) u₁ = u₁; rw [lineMatch_sq_one]; rfl
              rw [hzv, hsq]; exact ⟨le_rfl, by omega⟩
            · have hnc := lineMatch_noncrossing (hωF_good _ hτ₁).1.2.1 (hc1.2.1 : lineMatch s₁ u₁ = v₁)
                (show u₁ < z by omega) (show z < v₁ by omega)
              exact ⟨hnc.1.le, hnc.2.le⟩
        have hm2_in : u₁ ≤ lineMatch s₂ z ∧ lineMatch s₂ z ≤ v₁ := by
          by_cases hzu : z = u₁
          · rw [hzu, hc2.2.1]; exact ⟨by omega, le_rfl⟩
          · by_cases hzv : z = v₁
            · have h2 : lineMatch s₂ u₁ = v₁ := hc2.2.1
              have hsq : lineMatch s₂ v₁ = u₁ := by
                rw [← h2]; change (lineMatch s₂ * lineMatch s₂) u₁ = u₁; rw [lineMatch_sq_one]; rfl
              rw [hzv, hsq]; exact ⟨le_rfl, by omega⟩
            · have hnc := lineMatch_noncrossing (hωF_good _ hτ₂).1.2.1 (hc2.2.1 : lineMatch s₂ u₁ = v₁)
                (show u₁ < z by omega) (show z < v₁ by omega)
              exact ⟨hnc.1.le, hnc.2.le⟩
        have hlm_same : lineMatch s₁ z = lineMatch s₂ z :=
          hinj_2b ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Fin.ext (e1.symm.trans e2))
        have hcyl1 := hωF_cyl _ hτ₁; dsimp only [EncCyl] at hcyl1; rw [if_pos hc1.1] at hcyl1
        have hcyl2 := hωF_cyl _ hτ₂; dsimp only [EncCyl] at hcyl2; rw [if_pos hc2.1] at hcyl2
        have hs1 : lowerWord (ωF _ hτ₁) z = f₁ ⟨z, hz⟩ := by
          have h := mem_cyl_iff.mp hcyl1 (z, false)
            (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hz, Finset.mem_singleton_self _⟩))
          change lowerWord (ωF _ hτ₁) z = if h' : z ∈ Finset.Icc u₁ v₁ then f₁ ⟨z, h'⟩ else false at h
          rwa [dif_pos hz] at h
        have hs2 : lowerWord (ωF _ hτ₂) z = f₂ ⟨z, hz⟩ := by
          have h := mem_cyl_iff.mp hcyl2 (z, false)
            (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hz, Finset.mem_singleton_self _⟩))
          change lowerWord (ωF _ hτ₂) z = if h' : z ∈ Finset.Icc u₁ v₁ then f₂ ⟨z, h'⟩ else false at h
          rwa [dif_pos hz] at h
        have hs_iff : ∀ (s : ℤ → Bool), s ∈ goodLine → (s z = true ↔ z < lineMatch s z) := by
          intro s hs
          constructor
          · intro ht; have hfwd : lineMatch s z = partnerFwd s z := by unfold lineMatch; simp [hs, ht]
            rw [hfwd]; exact ((partnerFwd_eq_iff hs ht).mp rfl).1
          · intro hlt; exact ((lineMatch_eq_iff_of_lt hs hlt).mp rfl).1
        dsimp only
        rw [← hs1, ← hs2]
        cases h1z : lowerWord (ωF _ hτ₁) z <;> cases h2z : lowerWord (ωF _ hτ₂) z
        · rfl
        · have hgt := (hs_iff _ (hωF_good _ hτ₂).1.2.1).mp h2z
          rw [← hlm_same] at hgt
          have := (hs_iff _ (hωF_good _ hτ₁).1.2.1).mpr hgt; rw [h1z] at this; cases this
        · have hgt := (hs_iff _ (hωF_good _ hτ₁).1.2.1).mp h1z
          rw [hlm_same] at hgt
          have := (hs_iff _ (hωF_good _ hτ₂).1.2.1).mpr hgt; rw [h2z] at this; cases this
        · rfl
      have hU_eq : τ₁.2 = τ₂.2 := by
        have hM1 := hUpper_match τ₁ hτ₁ wU h1.2
        have hM2 := hUpper_match τ₂ hτ₂ wU h2.2
        have huv : τ₁.2.1 = τ₂.2.1 ∧ τ₁.2.2.1 = τ₂.2.2.1 := by
          by_cases hu : τ₁.2.1 = τ₂.2.1
          · refine ⟨hu, ?_⟩
            have e1 := hM1 τ₁.2.1 le_rfl (by have := hc1.1.2.1; have := hc1.1.2.2.1; omega)
            have e2 := hM2 τ₂.2.1 le_rfl (by have := hc2.1.2.1; have := hc2.1.2.2.1; omega)
            rw [hc1.2.2.2.1] at e1; rw [hc2.2.2.2.1] at e2
            have e2' : circMatch wU (embedFin N τ₁.2.1) = embedFin N τ₂.2.2.1 := by rw [hu]; exact e2
            exact hinj_emb ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (e1.symm.trans e2')
          · exfalso; rcases lt_or_gt_of_ne hu with hlt | hgt
            · have e1 := hM1 τ₂.2.1 hlt.le (by have := hc2.1.2.1; have := hc1.1.2.2.1; omega)
              have e2 := hM2 τ₂.2.1 le_rfl (by have := hc2.1.2.1; have := hc2.1.2.2.1; omega)
              rw [hc2.2.2.2.1] at e2
              have hnc := lineMatch_noncrossing (hωF_good τ₁ hτ₁).1.1 hc1.2.2.2.1 hlt
                (by have := hc2.1.2.1; have := hc1.1.2.2.1; omega)
              have hm_eq : lineMatch (upperWord (ωF τ₁ hτ₁)) τ₂.2.1 = τ₂.2.2.1 :=
                hinj_emb ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (e1.symm.trans e2)
              rw [hm_eq] at hnc
              exact hc1.2.2.2.2 τ₂.2.1 τ₂.2.2.1 hlt hc2.1.2.1 hc2.1.2.2.1 hnc.2 hm_eq
            · have e2 := hM2 τ₁.2.1 hgt.le (by have := hc1.1.2.1; have := hc2.1.2.2.1; omega)
              have e1 := hM1 τ₁.2.1 le_rfl (by have := hc1.1.2.1; have := hc1.1.2.2.1; omega)
              rw [hc1.2.2.2.1] at e1
              have hnc := lineMatch_noncrossing (hωF_good τ₂ hτ₂).1.1 hc2.2.2.2.1 hgt
                (by have := hc1.1.2.1; have := hc2.1.2.2.1; omega)
              have hm_eq : lineMatch (upperWord (ωF τ₂ hτ₂)) τ₁.2.1 = τ₁.2.2.1 :=
                hinj_emb ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (e2.symm.trans e1)
              rw [hm_eq] at hnc
              exact hc2.2.2.2.2 τ₁.2.1 τ₁.2.2.1 hgt hc1.1.2.1 hc1.1.2.2.1 hnc.2 hm_eq
        rcases τ₁ with ⟨L₁, ⟨u₁, v₁, f₁⟩⟩; rcases τ₂ with ⟨L₂, ⟨u₂, v₂, f₂⟩⟩
        dsimp only at huv
        rcases huv with ⟨rfl, rfl⟩
        refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
        have hw1 := (Finset.mem_filter.mp h1.2).2
        have hw2 := (Finset.mem_filter.mp h2.2).2
        have hwu_same : wUOf (L₁, ⟨u₁, v₁, f₁⟩) = wUOf (L₂, ⟨u₁, v₁, f₂⟩) := hw1.symm.trans hw2
        funext ⟨z, hz⟩
        have hz_le := Finset.mem_Icc.mp hz
        have hz1 : u₁ ≤ z := hz_le.1
        have hz2 : z ≤ v₁ := hz_le.2
        dsimp only at hz_le
        have hi_lt : (z - u₁).toNat < (wUOf (L₁, ⟨u₁, v₁, f₁⟩)).length := by
          dsimp only [wUOf]; rw [subword_length]; omega
        have hget := congrArg (fun l => l[(z - u₁).toNat]?) hwu_same
        rw [List.getElem?_eq_getElem hi_lt, List.getElem?_eq_getElem (by rwa [← hwu_same])] at hget
        have hv := Option.some.inj hget
        simp only [wUOf, subword, List.getElem_ofFn, tauPat, ite_true] at hv
        have hz_eq : u₁ + ((z - u₁).toNat : ℤ) = z := by omega
        have hv' : (if h' : z ∈ Finset.Icc u₁ v₁ then f₁ ⟨z, h'⟩ else false) =
            (if h' : z ∈ Finset.Icc u₁ v₁ then f₂ ⟨z, h'⟩ else false) := by
          simpa only [hz_eq] using hv
        simpa only [dif_pos hz] using hv'
      exact hne (Prod.ext hL_eq hU_eq)
    have hgood_F : ∀ τ ∈ F, FinLower b hb1 τ ×ˢ FinUpper N τ ⊆
        (dyckWords b ×ˢ negUpper N).filter (fun p =>
          if hlen : (centralBlock r short ++ p.1).length = N then
            throughPaths (listToCirc (centralBlock r short ++ p.1) hlen) p.2 ≤ h
          else False) := by
      intro τ hτ ⟨D, wU⟩ hmem
      rw [Finset.mem_product] at hmem
      have hD_dyck := hFL_sub τ hτ hmem.1
      have hD' := mem_dyckWords_iff.mp hD_dyck
      have hlen : (centralBlock r short ++ D).length = N := by rw [List.length_append, hD'.1]
      have hwU_neg : wU ∈ negUpper N := (Finset.mem_filter.mp hmem.2).1
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨hD_dyck, hwU_neg⟩, ?_⟩
      rw [dif_pos hlen]
      set wL_fin := listToCirc (centralBlock r short ++ D) hlen
      set α_fin := annulusAlpha wL_fin wU
      set g_fin := α_fin * siteFlip (Fin N)
      set ω₀ := ωF τ hτ
      have hω₀_good := (hωF_good τ hτ).1
      have hω₀_card := (hωF_good τ hτ).2
      have hc := hEnc_char ω₀ τ hω₀_good (hωF_cyl τ hτ)
      have hK := hK_tau τ hτ
      have hα_agree : ∀ p : ℤ × Bool, -(R₀ : ℤ) ≤ p.1 → p.1 ≤ (R₀ : ℤ) →
          α_fin (embedFin N p.1, p.2) = (embedFin N (alphaLim hr short ω₀ p).1, (alphaLim hr short ω₀ p).2) := by
        rintro ⟨z, side⟩ hz1 hz2
        cases side with
        | true =>
          change (circMatch wU (embedFin N z), true) = (embedFin N (lineMatch (upperWord ω₀) z), true)
          rw [hUpper_match τ hτ wU hmem.2 z (by have := hc.1.2.1; omega) (by have := hc.1.2.2.1; omega)]
        | false =>
          dsimp only [α_fin, annulusAlpha, alphaLim, Equiv.coe_fn_mk]
          simp only [Bool.false_eq_true, ite_false]
          by_cases hzJ : 0 ≤ z ∧ z < (L : ℤ)
          · rw [dif_pos hzJ]; congr 1
            have hemb : embedFin N z = ⟨z.toNat, by omega⟩ := Fin.ext (embedFin_nonneg hzJ.1 (by omega))
            rw [hemb, circMatch_assembled_central hr short hshort D hD'.2 hlen ⟨z.toNat, by omega⟩]
            ext; rw [embedFin_nonneg (Nat.cast_nonneg _) (by have := (centralPerm hr short ⟨z.toNat, by omega⟩).2; omega)]
            simp
          · rw [dif_neg hzJ]; congr 1
            set n := unskipInterval L z
            have hn_in : τ.1.1 ≤ n ∧ n ≤ τ.1.2.1 := by
              unfold n unskipInterval; split_ifs <;> (have := hc.1.1.1; have := hc.1.1.2.1; omega)
            have hz_eq : skipInterval 0 L n = z := skipInterval_unskipInterval L (by omega)
            have hLm := (hLower_match τ hτ D hmem.1 n hn_in.1 hn_in.2).2
            rwa [hz_eq] at hLm
      have hα_range : ∀ p : ℤ × Bool, -(R₀ : ℤ) ≤ p.1 → p.1 ≤ (R₀ : ℤ) →
          -(K_max : ℤ) ≤ (alphaLim hr short ω₀ p).1 ∧ (alphaLim hr short ω₀ p).1 ≤ (K_max : ℤ) := by
        rintro ⟨z, side⟩ hz1 hz2
        cases side with
        | true =>
          have hnc : τ.2.1 < lineMatch (upperWord ω₀) z ∧ lineMatch (upperWord ω₀) z < τ.2.2.1 :=
            lineMatch_noncrossing hω₀_good.1 hc.2.2.2.1
              (by have := hc.1.2.1; omega) (by have := hc.1.2.2.1; omega)
          change -(K_max : ℤ) ≤ lineMatch (upperWord ω₀) z ∧ lineMatch (upperWord ω₀) z ≤ (K_max : ℤ)
          have := hK.2.2.2.2.1; have := hK.2.2.2.2.2.1; omega
        | false =>
          dsimp only [alphaLim, Equiv.coe_fn_mk]
          simp only [Bool.false_eq_true, ite_false]
          by_cases hzJ : 0 ≤ z ∧ z < (L : ℤ)
          · rw [dif_pos hzJ]; dsimp only
            have hlt := (centralPerm hr short ⟨z.toNat, by omega⟩).2
            have := hK.2.2.2.2.2.2; omega
          · rw [dif_neg hzJ]; dsimp only
            set n := unskipInterval L z
            have hn1 : τ.1.1 < n := by unfold n unskipInterval; split_ifs <;> (have := hc.1.1.1; omega)
            have hn2 : n < τ.1.2.1 := by unfold n unskipInterval; split_ifs <;> (have := hc.1.1.2.1; omega)
            have hnc : τ.1.1 < lineMatch (lowerWord ω₀) n ∧ lineMatch (lowerWord ω₀) n < τ.1.2.1 :=
              lineMatch_noncrossing hω₀_good.2.1 hc.2.1 hn1 hn2
            have h1 := hK.2.2.1; have h2 := hK.2.2.2.1; have h3 := hK.2.2.2.2.2.2
            unfold skipInterval; split_ifs <;> omega
      set PRet := (centralPortsZ short).filter (PortReturnsIn R₀ ω₀)
      let PFinRet : Finset (Fin N × Bool) := PRet.image (fun p => (embedFin N p.1, false))
      have hPFin_card : r - h ≤ PFinRet.card := by
        rw [Finset.card_image_of_injOn (fun a ha b hb heq => by
          have ha_m := Finset.mem_image.mp (Finset.mem_filter.mp ha).1
          have hb_m := Finset.mem_image.mp (Finset.mem_filter.mp hb).1
          obtain ⟨ia, _, rfl⟩ := ha_m; obtain ⟨ib, _, rfl⟩ := hb_m
          have h1 := congrArg Prod.fst heq; dsimp only at h1
          have hza := centralPortPos_lt_cb short ia; have hzb := centralPortPos_lt_cb short ib
          have hzeq := hinj_emb ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h1
          exact Prod.ext hzeq rfl)]
        exact hω₀_card
      let PFinAll : Finset (Fin N × Bool) :=
        (Finset.univ : Finset (Fin r)).image (fun i => (embedFin N (centralPortPos r short i : ℤ), false))
      have hPAll_card : PFinAll.card = r := by
        rw [Finset.card_image_of_injective _ (fun i j heq => by
          have h1 := congrArg Prod.fst heq; dsimp only at h1
          have hi := centralPortPos_lt_cb short i; have hj := centralPortPos_lt_cb short j
          have := hinj_emb ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h1
          exact (centralPortPos_strictMono short).injective (by omega)), Finset.card_univ, Fintype.card_fin]
      have hPRet_sub : PFinRet ⊆ PFinAll := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      have hThru_sub : throughLowerPorts wL_fin wU ⊆ PFinAll \ PFinRet := by
        intro x hx
        rw [Finset.mem_sdiff]
        have hx_lp := Finset.mem_filter.mp (Finset.mem_filter.mp hx).1
        have hx_up := (Finset.mem_filter.mp hx).2
        have hbase := assembled_sum_and_ports hr short hshort D hD'.2 hlen
        have hx_port : circMatch wL_fin x.1 = x.1 := by
          have h1 := hx_lp.2.2
          rcases x with ⟨xi, xb⟩; dsimp only at hx_lp h1
          rw [hx_lp.2.1] at h1
          exact congrArg Prod.fst h1
        obtain ⟨i₀, hi₀⟩ := (hbase.2 x.1).mp hx_port
        have hx_in_all : x ∈ PFinAll := by
          refine Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, ?_⟩
          rcases x with ⟨xi, xb⟩; dsimp only at hx_lp hi₀
          rw [hx_lp.2.1]
          congr 1; ext; rw [embedFin_nonneg (Nat.cast_nonneg _) (by have := centralPortPos_lt_cb short i₀; omega)]
          simp [hi₀]
        refine ⟨hx_in_all, fun hx_ret => ?_⟩
        obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp hx_ret
        obtain ⟨hp_cz, d, hd1, hbox, hno, hgd_cz, hgd_ne⟩ := Finset.mem_filter.mp hp
        have hp_snd : p.2 = false := by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp_cz; rfl
        have hp_fin : (embedFin N p.1, p.2) = x := by rw [hp_snd, hp_eq]
        have hpow_tr : ∀ t ≤ d, (g_fin ^ t) x = (embedFin N ((gLim hr short ω₀ ^ t) p).1, ((gLim hr short ω₀ ^ t) p).2) := by
          intro t ht
          induction t with
          | zero => simp [hp_fin]
          | succ t ih =>
            rw [pow_succ', pow_succ']
            change α_fin (siteFlip (Fin N) ((g_fin ^ t) x)) =
              (embedFin N (alphaLim hr short ω₀ (siteFlip ℤ ((gLim hr short ω₀ ^ t) p))).1,
               (alphaLim hr short ω₀ (siteFlip ℤ ((gLim hr short ω₀ ^ t) p))).2)
            rw [ih (by omega)]
            exact hα_agree (siteFlip ℤ ((gLim hr short ω₀ ^ t) p)) (hbox t (by omega)).1 (hbox t (by omega)).2
        have hα_x : α_fin x = x := hx_lp.2.2
        have hα_y : α_fin ((g_fin ^ d) x) = (g_fin ^ d) x := by
          rw [hpow_tr d le_rfl, hα_agree _ (hbox d le_rfl).1 (hbox d le_rfl).2]
          have hfix_gd : alphaLim hr short ω₀ ((gLim hr short ω₀ ^ d) p) = (gLim hr short ω₀ ^ d) p :=
            (alphaLim_fixed_iff_of_good hr short hshort hω₀_good _).mpr hgd_cz
          rw [hfix_gd]
        have hα_sq : α_fin * α_fin = 1 := annulusAlpha_sq_one wL_fin wU
        have hper_le : minPeriod g_fin x ≤ 2 * d := by
          have hα_y' : α_fin (((α_fin * siteFlip (Fin N)) ^ (d : ℤ)) x) =
              ((α_fin * siteFlip (Fin N)) ^ (d : ℤ)) x := by
            simpa only [g_fin, zpow_natCast] using hα_y
          have h2d := zpow_two_mul_eq_of_two_fixed α_fin (siteFlip (Fin N)) hα_sq (siteFlip_sq_one (Fin N))
            hα_x hα_y'
          have hnat : (g_fin ^ (2 * d)) x = x := by
            simpa only [g_fin, show 2 * (d : ℤ) = ((2 * d : ℕ) : ℤ) by push_cast; ring, zpow_natCast] using h2d
          exact minPeriod_minimal g_fin x (by omega) hnat
        have heven : Even (minPeriod g_fin x) := even_minPeriod_of_fixed α_fin (siteFlip (Fin N)) hα_sq (siteFlip_sq_one (Fin N))
          (siteFlip_fpf (Fin N)) hα_x
        set d_fin := minPeriod g_fin x / 2
        have hd_fin_pos : 1 ≤ d_fin := by obtain ⟨k, hk⟩ := heven; have := minPeriod_pos g_fin x; omega
        have hd_fin_le : d_fin ≤ d := by obtain ⟨k, hk⟩ := heven; omega
        have hd_eq : d_fin = d := by
          by_contra hne_d
          have hlt_d : d_fin < d := by omega
          have hfix_pf := portPartner_fixed α_fin (siteFlip (Fin N)) hα_sq (siteFlip_sq_one (Fin N))
            (siteFlip_fpf (Fin N)) hα_x
          change α_fin ((g_fin ^ d_fin) x) = (g_fin ^ d_fin) x at hfix_pf
          rw [hpow_tr d_fin hlt_d.le, hα_agree _ (hbox d_fin hlt_d.le).1 (hbox d_fin hlt_d.le).2] at hfix_pf
          have h1 := congrArg Prod.fst hfix_pf; have h2 := congrArg Prod.snd hfix_pf
          dsimp only at h1 h2
          have hr1 := hα_range _ (hbox d_fin hlt_d.le).1 (hbox d_fin hlt_d.le).2
          have hzeq := hinj_emb hr1 ⟨by have := (hbox d_fin hlt_d.le).1; omega, by have := (hbox d_fin hlt_d.le).2; omega⟩ h1
          exact hno d_fin hd_fin_pos hlt_d (Prod.ext hzeq h2)
        have hpp : portPartner α_fin (siteFlip (Fin N)) x = (g_fin ^ d) x := by
          unfold portPartner; change (g_fin ^ d_fin) x = (g_fin ^ d) x; rw [hd_eq]
        rw [hpp, hpow_tr d le_rfl] at hx_up
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hgd_cz
        rw [← hi] at hx_up; simp at hx_up
      change (throughLowerPorts wL_fin wU).card ≤ h
      have hcard_le : (throughLowerPorts wL_fin wU).card ≤ (PFinAll \ PFinRet).card :=
        Finset.card_le_card hThru_sub
      rw [Finset.card_sdiff_of_subset hPRet_sub, hPAll_card] at hcard_le
      omega
    have hcard_sum :
        ∑ τ ∈ F, (FinLower b hb1 τ).card * (FinUpper N τ).card ≤
        ((dyckWords b ×ˢ negUpper N).filter (fun p =>
          if hlen : (centralBlock r short ++ p.1).length = N then
            throughPaths (listToCirc (centralBlock r short ++ p.1) hlen) p.2 ≤ h
          else False)).card := by
      have hbi : (F.biUnion (fun τ => FinLower b hb1 τ ×ˢ FinUpper N τ)).card =
          ∑ τ ∈ F, (FinLower b hb1 τ).card * (FinUpper N τ).card := by
        rw [Finset.card_biUnion (fun a ha b hb hne => hdisj_F ha hb hne)]
        exact Finset.sum_congr rfl (fun τ _ => Finset.card_product _ _)
      rw [← hbi]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr hgood_F)
    have hcat_pos : (0 : ℝ) < (catalan b : ℝ) := by
      rw [← card_dyckWords_eq_catalan]
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨List.ofFn (fun i : Fin (2 * b) => decide (i.1 % 2 = 0)),
        mem_dyckWords_iff.mpr ⟨by simp, isDyck_alternating b⟩⟩)
    have huN_pos : (0 : ℝ) < uN N := by
      have := uN_ge_quarter (by omega : 1 ≤ N); linarith
    have hden_pos : (0 : ℝ) < ((dyckWords b).card : ℝ) * ((negUpper N).card : ℝ) := by
      rw [card_dyckWords_eq_catalan, hnegU_card]; positivity
    rw [le_div_iff₀ hden_pos, Finset.sum_mul]
    have hcast : (∑ τ ∈ F, ((FinLower b hb1 τ).card : ℝ) * ((FinUpper N τ).card : ℝ)) ≤
        (((dyckWords b ×ˢ negUpper N).filter (fun p =>
          if hlen : (centralBlock r short ++ p.1).length = N then
            throughPaths (listToCirc (centralBlock r short ++ p.1) hlen) p.2 ≤ h
          else False)).card : ℝ) := by exact_mod_cast hcard_sum
    refine le_trans ?_ hcast
    apply Finset.sum_le_sum; intro τ hτ
    rw [hFL_card τ hτ, hFU_card τ hτ, card_dyckWords_eq_catalan, hnegU_card]
    have hK := hK_tau τ hτ
    have h2pow : (2 : ℝ) ^ (N - 2 * dOf τ) = (4 : ℝ)⁻¹ ^ dOf τ * (2 : ℝ) ^ N := by
      have h4 : (4 : ℝ)⁻¹ ^ dOf τ = ((2 : ℝ) ^ (2 * dOf τ))⁻¹ := by
        rw [pow_mul, ← inv_pow]; congr 1; norm_num
      rw [h4]
      conv_rhs => rw [show N = (N - 2 * dOf τ) + 2 * dOf τ by omega, pow_add]
      field_simp
    rw [h2pow]
    have hne_cat : (catalan b : ℝ) ≠ 0 := hcat_pos.ne'
    have hne_uN : uN N ≠ 0 := huN_pos.ne'
    have hne_2 : (2 : ℝ) ^ N ≠ 0 := by positivity
    exact le_of_eq (by field_simp)
  have hterm_tend : ∀ τ ∈ F,
      Tendsto (fun b : ℕ => ((catalan (b - cOf τ) : ℝ) / (catalan b : ℝ)) *
          ((4 : ℝ)⁻¹ ^ dOf τ * (uN (L + 2 * b - 2 * dOf τ) / uN (L + 2 * b))))
        atTop (𝓝 ((4 : ℝ)⁻¹ ^ cOf τ * (4 : ℝ)⁻¹ ^ dOf τ)) := by
    intro τ _
    have h1 := tendsto_catalan_sub_div (cOf τ)
    have hsub1 : Tendsto (fun b : ℕ => L + 2 * b - 2 * dOf τ) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr (fun M => ⟨M + 2 * dOf τ, fun b hb => by omega⟩)
    have hsub2 : Tendsto (fun b : ℕ => L + 2 * b) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr (fun M => ⟨M, fun b hb => by omega⟩)
    have h2 : Tendsto (fun b : ℕ => uN (L + 2 * b - 2 * dOf τ) / uN (L + 2 * b)) atTop (𝓝 1) := by
      have hd := (tendsto_uN.comp hsub1).div (tendsto_uN.comp hsub2) (by norm_num)
      rw [div_self (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hd
      exact hd
    have h3 := h1.mul ((tendsto_const_nhds (x := (4 : ℝ)⁻¹ ^ dOf τ)).mul h2)
    simpa only [mul_one] using h3
  have hsum_tend : Tendsto (fun b : ℕ => ∑ τ ∈ F, ((catalan (b - cOf τ) : ℝ) / (catalan b : ℝ)) *
        ((4 : ℝ)⁻¹ ^ dOf τ * (uN (L + 2 * b - 2 * dOf τ) / uN (L + 2 * b))))
      atTop (𝓝 (∑ τ ∈ F, (4 : ℝ)⁻¹ ^ cOf τ * (4 : ℝ)⁻¹ ^ dOf τ)) := by
    have hgen : ∀ (S : Finset TauType), (∀ τ ∈ S, τ ∈ F) →
        Tendsto (fun b : ℕ => ∑ τ ∈ S, ((catalan (b - cOf τ) : ℝ) / (catalan b : ℝ)) *
          ((4 : ℝ)⁻¹ ^ dOf τ * (uN (L + 2 * b - 2 * dOf τ) / uN (L + 2 * b))))
        atTop (𝓝 (∑ τ ∈ S, (4 : ℝ)⁻¹ ^ cOf τ * (4 : ℝ)⁻¹ ^ dOf τ)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp [tendsto_const_nhds]
      | insert a s ha ih =>
        intro hsub
        simp_rw [Finset.sum_insert ha]
        exact (hterm_tend a (hsub a (Finset.mem_insert_self _ _))).add
          (ih (fun x hx => hsub x (Finset.mem_insert_of_mem hx)))
    exact hgen F (fun _ h => h)
  have hlt_lim : 1 - δ < ∑ τ ∈ F, (4 : ℝ)⁻¹ ^ cOf τ * (4 : ℝ)⁻¹ ^ dOf τ := by linarith
  obtain ⟨B₁, hB₁⟩ := Filter.eventually_atTop.mp (hsum_tend.eventually (lt_mem_nhds hlt_lim))
  refine ⟨max (K_max + 2) B₁, fun b hb => ?_⟩
  exact (hB₁ b (le_trans (le_max_right _ _) hb)).le.trans (hfin_bound b (le_trans (le_max_left _ _) hb))

-- ============================================================================
-- 4. Summing Over Bounded Cases (`annulus_prob_gt_tendsto_zero` & `Proposition 4.1`)
-- ============================================================================

/-- Exact weighted sum of `(2 : ℝ)^(1 - r) * 4⁻¹^(shortHalfLen short)` over `boundedShortSet r L₀`. -/
lemma boundedShortSet_weighted_sum {r : ℕ} (hr : 1 ≤ r) (L₀ : ℕ) :
    ∑ short ∈ boundedShortSet r L₀, (2 : ℝ) ^ (1 - (r : ℤ)) * (4 : ℝ)⁻¹ ^ (shortHalfLen short) =
      ((2 : ℝ)⁻¹ * ∑ k ∈ Finset.range (L₀ + 1), (catalan k : ℝ) * (4 : ℝ)⁻¹ ^ k) ^ (r - 1) := by
  have h2pow : (2 : ℝ) ^ (1 - (r : ℤ)) = (2 : ℝ)⁻¹ ^ (r - 1) := by
    have h1 : (1 - (r : ℤ)) = -((r - 1 : ℕ) : ℤ) := by omega
    rw [h1, zpow_neg, zpow_natCast, inv_pow]
  rw [← Finset.mul_sum, h2pow, mul_pow]
  congr 1
  set S : Finset (List Bool) := (Finset.range (L₀ + 1)).biUnion dyckWords
  have hS_sum : ∑ w ∈ S, (4 : ℝ)⁻¹ ^ (w.length / 2) =
      ∑ k ∈ Finset.range (L₀ + 1), (catalan k : ℝ) * (4 : ℝ)⁻¹ ^ k := by
    have hdisj : Set.PairwiseDisjoint (Finset.range (L₀ + 1) : Set ℕ) dyckWords := by
      intro a _ b _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro w h1 h2
      have l1 := (mem_dyckWords_iff.mp h1).1; have l2 := (mem_dyckWords_iff.mp h2).1
      omega
    rw [Finset.sum_biUnion (fun a ha b hb hne => hdisj ha hb hne)]
    apply Finset.sum_congr rfl; intro k _
    have hcongr : ∑ w ∈ dyckWords k, (4 : ℝ)⁻¹ ^ (w.length / 2) = ∑ _w ∈ dyckWords k, (4 : ℝ)⁻¹ ^ k := by
      apply Finset.sum_congr rfl; intro w hw
      rw [(mem_dyckWords_iff.mp hw).1]; simp
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_dyckWords_eq_catalan]
  rw [← hS_sum]
  have hterm : ∀ short ∈ boundedShortSet r L₀,
      (4 : ℝ)⁻¹ ^ (shortHalfLen short) = ∏ k : Fin (r - 1), (4 : ℝ)⁻¹ ^ ((short k).length / 2) := by
    intro short hshort
    have hsd := mem_boundedShortSet_iff.mp hshort
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    have h2a := two_mul_shortHalfLen (fun k => (hsd k).1)
    have hsum_div : 2 * ∑ k : Fin (r - 1), (short k).length / 2 = ∑ k : Fin (r - 1), (short k).length := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      have hev := isDyck_even_length (hsd k).1; omega
    omega
  rw [Finset.sum_congr rfl hterm]
  unfold boundedShortSet
  rw [← Finset.prod_univ_sum (t := fun _ : Fin (r - 1) => S)
      (f := fun _ w => (4 : ℝ)⁻¹ ^ (w.length / 2))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Helper: `annulusProbGt` is nonnegative and at most `1`. -/
lemma annulusProbGt_nonneg_le_one (N r h : ℕ) :
    0 ≤ annulusProbGt N r h ∧ annulusProbGt N r h ≤ 1 := by
  unfold annulusProbGt
  split_ifs with hN hc
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos : (0 : ℝ) < ((negPairsWithR N r).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
    refine ⟨by positivity, ?_⟩
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact_mod_cast Finset.card_filter_le _ _

set_option maxHeartbeats 600000 in
/-- **Main probability decay theorem (`Corollary 1.4` core & `Proposition 4.1` core):**
If `EInf ε ≤ h` almost surely, then for every fixed `r ≥ 1` with `r % 2 = ε`,
`ℙ_{2m + r, r}(M > h) → 0` as `m → ∞`! -/
theorem annulus_prob_gt_tendsto_zero {ε h r : ℕ} (hε : ε < 2) (hr : 1 ≤ r) (hr_par : r % 2 = ε)
    (hE : ∀ᵐ ω ∂noodleMeasure, EInf ε ω ≤ (h : ℕ∞)) :
    Tendsto (fun m : ℕ => annulusProbGt (2 * m + r) r h) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hδ'_lt1 : δ' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  -- Step 1: Choose cutoff `L₀` so the bounded-short-gap weight sum is `≥ 1 - δ' / 4`!
  have hcat_tend : Tendsto (fun L₀ : ℕ =>
      ((2 : ℝ)⁻¹ * ∑ k ∈ Finset.range (L₀ + 1), (catalan k : ℝ) * (4 : ℝ)⁻¹ ^ k) ^ (r - 1))
      atTop (𝓝 1) := by
    have hsum := hasSum_catalan_inv_four.tendsto_sum_nat
    have hshift : Tendsto (fun L₀ : ℕ => ∑ k ∈ Finset.range (L₀ + 1), (catalan k : ℝ) * (4 : ℝ)⁻¹ ^ k)
        atTop (𝓝 2) := hsum.comp (Filter.tendsto_add_atTop_nat 1)
    have hmul : Tendsto (fun L₀ : ℕ => (2 : ℝ)⁻¹ * ∑ k ∈ Finset.range (L₀ + 1), (catalan k : ℝ) * (4 : ℝ)⁻¹ ^ k)
        atTop (𝓝 1) := by
      have := tendsto_const_nhds (x := (2 : ℝ)⁻¹).mul hshift
      simpa using this
    simpa using hmul.pow (r - 1)
  obtain ⟨L₀, hL₀⟩ := (hcat_tend.eventually (lt_mem_nhds (by linarith : 1 - δ' / 4 < 1))).exists
  -- Step 2: For each `short ∈ boundedShortSet r L₀`, pick thresholds from `fixed_short_good_liminf`
  -- and `tendsto_giant_gap_ratio`!
  have hloc : ∀ short ∈ boundedShortSet r L₀,
      ∃ B₁ : ℕ, ∀ b ≥ B₁,
        let N := (centralBlock r short).length + 2 * b
        haveI : NeZero N := ⟨by dsimp only [N]; rw [centralBlock_length hr]; omega⟩
        1 - δ' / 4 ≤
          (((dyckWords b ×ˢ negUpper N).filter (fun p =>
              if hlen : (centralBlock r short ++ p.1).length = N then
                throughPaths (listToCirc (centralBlock r short ++ p.1) hlen) p.2 ≤ h
              else False)).card : ℝ) /
            (((dyckWords b).card : ℝ) * ((negUpper N).card : ℝ)) := fun short hshort =>
    fixed_short_good_liminf hε hr hr_par hE short (fun k => (mem_boundedShortSet_iff.mp hshort k).1) (by linarith)
  choose B_loc hB_loc using hloc
  have hgap : ∀ short ∈ boundedShortSet r L₀,
      ∃ M₁ : ℕ, ∀ m ≥ M₁,
        (1 - δ' / 4) * ((1 / (r : ℝ)) * (2 : ℝ) ^ (1 - (r : ℤ)) * (4 : ℝ)⁻¹ ^ (shortHalfLen short)) ≤
          (catalan (m - shortHalfLen short) : ℝ) /
            (((r : ℝ) / ((2 * m + r : ℕ) : ℝ)) * (Nat.choose (2 * m + r) m : ℝ)) := by
    intro short _
    have ht := tendsto_giant_gap_ratio hr (shortHalfLen short)
    have hpos_lim : 0 < (1 / (r : ℝ)) * (2 : ℝ) ^ (1 - (r : ℤ)) * (4 : ℝ)⁻¹ ^ (shortHalfLen short) := by
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have hz_pos : (0 : ℝ) < (2 : ℝ) ^ (1 - (r : ℤ)) := zpow_pos (by norm_num) _
      positivity
    have hlt : (1 - δ' / 4) * ((1 / (r : ℝ)) * (2 : ℝ) ^ (1 - (r : ℤ)) * (4 : ℝ)⁻¹ ^ (shortHalfLen short)) <
        (1 / (r : ℝ)) * (2 : ℝ) ^ (1 - (r : ℤ)) * (4 : ℝ)⁻¹ ^ (shortHalfLen short) := by nlinarith
    obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (ht.eventually (lt_mem_nhds hlt))
    exact ⟨M₁, fun m hm => (hM₁ m hm).le⟩
  choose M_gap hM_gap using hgap
  set M₀ : ℕ := max (r * L₀ + 1)
    ((boundedShortSet r L₀).sup (fun short =>
      if hs : short ∈ boundedShortSet r L₀ then max (shortHalfLen short + B_loc short hs) (M_gap short hs) else 0))
  refine ⟨M₀, fun m hm => ?_⟩
  have hm_gt : r * L₀ < m := by have := le_trans (le_max_left _ _) hm; omega
  set N : ℕ := 2 * m + r
  have : NeZero N := ⟨by omega⟩
  have hprob_nn := annulusProbGt_nonneg_le_one N r h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hprob_nn.1]
  -- Step 3: Rewrite `1 - annulusProbGt N r h` as the rooted good fraction!
  have hpar : (N + r) % 2 = 0 := by omega
  have hrN : r ≤ N := by omega
  have hroot_eq := annulusProbGt_eq_rooted (N := N) hr hrN hpar h
  have hroot_card_nat : N * (rootedLower N r).card = r * Nat.choose N m := by
    have h := card_port_at_zero (N := N) hr hrN hpar
    have hsub : (N - r) / 2 = m := by omega
    rwa [hsub] at h
  have hroot_card_R : ((rootedLower N r).card : ℝ) = ((r : ℝ) / (N : ℝ)) * (Nat.choose N m : ℝ) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hR : (N : ℝ) * ((rootedLower N r).card : ℝ) = (r : ℝ) * (Nat.choose N m : ℝ) := by exact_mod_cast hroot_card_nat
    field_simp; linarith
  have hroot_pos : (0 : ℝ) < ((rootedLower N r).card : ℝ) := by
    rw [hroot_card_R]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hch_pos : (0 : ℝ) < (Nat.choose N m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    positivity
  have hnegU_pos : (0 : ℝ) < ((negUpper N).card : ℝ) := by
    have hbij : (negUpper N).card = ((allWords N).filter (fun w => wordSum w < 0)).card := by
      refine Finset.card_bij (fun w _ => circToList w) ?_ ?_ ?_
      · intro w hw; simp only [negUpper, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact Finset.mem_filter.mpr ⟨mem_allWords_iff.mpr (circToList_length w), by rwa [wordSum_circToList]⟩
      · intro w₁ _ w₂ _ heq; funext i; have := congrArg (fun l => l[i.1]?) heq; simpa [circToList] using this
      · intro l hl; simp only [Finset.mem_filter, mem_allWords_iff] at hl
        refine ⟨listToCirc l hl.1, ?_, circToList_listToCirc l hl.1⟩
        simp only [negUpper, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← wordSum_circToList, circToList_listToCirc]; exact hl.2
    have h2pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ N := by positivity
    have hu : (1 / 4 : ℝ) ≤ uN N := uN_ge_quarter (by omega)
    rw [← prob_words_neg_sum N, ← hbij] at hu
    nlinarith
  have hden_pos : (0 : ℝ) < ((rootedLower N r).card : ℝ) * ((negUpper N).card : ℝ) := mul_pos hroot_pos hnegU_pos
  have h1_sub : 1 - annulusProbGt N r h =
      (((rootedLower N r ×ˢ negUpper N).filter (fun p => throughPaths p.1 p.2 ≤ h)).card : ℝ) /
        (((rootedLower N r).card : ℝ) * ((negUpper N).card : ℝ)) := by
    rw [hroot_eq]
    have htot := Finset.card_filter_add_card_filter_not (s := rootedLower N r ×ˢ negUpper N)
      (p := fun p => h < throughPaths p.1 p.2)
    rw [Finset.card_product] at htot
    have hle_eq : (rootedLower N r ×ˢ negUpper N).filter (fun p => ¬ h < throughPaths p.1 p.2) =
        (rootedLower N r ×ˢ negUpper N).filter (fun p => throughPaths p.1 p.2 ≤ h) := by
      ext p; simp only [Finset.mem_filter, not_lt]
    rw [hle_eq] at htot
    have htotR : (((rootedLower N r ×ˢ negUpper N).filter (fun p => h < throughPaths p.1 p.2)).card : ℝ) +
        (((rootedLower N r ×ˢ negUpper N).filter (fun p => throughPaths p.1 p.2 ≤ h)).card : ℝ) =
        ((rootedLower N r).card : ℝ) * ((negUpper N).card : ℝ) := by exact_mod_cast htot
    have hne : ((rootedLower N r).card : ℝ) * ((negUpper N).card : ℝ) ≠ 0 := hden_pos.ne'
    field_simp; linarith
  -- Step 4: Embed disjoint bounded cases `(i₀, short, D, wU)` into `goodRooted`!
  let goodFixed (short : Fin (r - 1) → List Bool) : Finset (List Bool × CircWord N) :=
    (dyckWords (m - shortHalfLen short) ×ˢ negUpper N).filter (fun p =>
      if hlen : (centralBlock r short ++ p.1).length = N then
        throughPaths (listToCirc (centralBlock r short ++ p.1) hlen) p.2 ≤ h
      else False)
  let caseImg (i₀ : Fin r) (short : Fin (r - 1) → List Bool) : Finset (CircWord N × CircWord N) :=
    if hs : short ∈ boundedShortSet r L₀ then
      (goodFixed short).attach.image (fun (p : {x // x ∈ goodFixed short}) =>
        have hD : p.1.1 ∈ dyckWords (m - shortHalfLen short) := (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).1
        have hD' := mem_dyckWords_iff.mp hD
        have hsd := mem_boundedShortSet_iff.mp hs
        have ha_le := shortHalfLen_add_L0_le hr hs
        have hlen : (centralBlock r short ++ p.1.1).length = N := by
          rw [List.length_append, centralBlock_length hr, hD'.1, ← two_mul_shortHalfLen (fun k => (hsd k).1)]; omega
        have hcb_le : (centralBlock r short).length ≤ N := by rw [← hlen, List.length_append]; omega
        let p0 : Fin N := ⟨centralPortPos r short i₀, (centralPortPos_lt_cb short i₀).trans_le hcb_le⟩
        (giantGapEmbed hr hm_gt i₀ short hs p.1.1 hD, rot p0 p.1.2))
    else ∅
  have hcase_card : ∀ (i₀ : Fin r) (short : Fin (r - 1) → List Bool), short ∈ boundedShortSet r L₀ →
      (caseImg i₀ short).card = (goodFixed short).card := by
    intro i₀ short hs
    dsimp only [caseImg]; rw [dif_pos hs]
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro p₁ p₂ heq
    have hfst := congrArg Prod.fst heq; have hsnd := congrArg Prod.snd heq
    dsimp only at hfst hsnd
    have hD1 : p₁.1.1 ∈ dyckWords (m - shortHalfLen short) := (Finset.mem_product.mp (Finset.mem_filter.mp p₁.2).1).1
    have hD2 : p₂.1.1 ∈ dyckWords (m - shortHalfLen short) := (Finset.mem_product.mp (Finset.mem_filter.mp p₂.2).1).1
    have hinj := giantGapEmbed_inj hr hm_gt hs hs hD1 hD2 hfst
    have hwU_eq : p₁.1.2 = p₂.1.2 := by
      have h1 := congrArg (rot (-⟨centralPortPos r short i₀, by
        have hsd := mem_boundedShortSet_iff.mp hs; have ha_le := shortHalfLen_add_L0_le hr hs
        have hlt := centralPortPos_lt_cb short i₀; rw [centralBlock_length hr, ← two_mul_shortHalfLen (fun k => (hsd k).1)] at hlt
        omega⟩)) hsnd
      simpa only [rot_add, neg_add_cancel, rot_zero] using h1
    exact Subtype.ext (Prod.ext hinj.2.2 hwU_eq)
  have hcase_sub : ∀ (i₀ : Fin r) (short : Fin (r - 1) → List Bool),
      caseImg i₀ short ⊆ (rootedLower N r ×ˢ negUpper N).filter (fun p => throughPaths p.1 p.2 ≤ h) := by
    intro i₀ short x hx
    dsimp only [caseImg] at hx
    by_cases hs : short ∈ boundedShortSet r L₀
    · rw [dif_pos hs] at hx
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
      have hp_f := Finset.mem_filter.mp p.2
      have hp_p := Finset.mem_product.mp hp_f.1
      have hD : p.1.1 ∈ dyckWords (m - shortHalfLen short) := hp_p.1
      have hD' := mem_dyckWords_iff.mp hD
      have hsd := mem_boundedShortSet_iff.mp hs
      have ha_le := shortHalfLen_add_L0_le hr hs
      have hlen : (centralBlock r short ++ p.1.1).length = N := by
        rw [List.length_append, centralBlock_length hr, hD'.1, ← two_mul_shortHalfLen (fun k => (hsd k).1)]; omega
      have hcb_le : (centralBlock r short).length ≤ N := by rw [← hlen, List.length_append]; omega
      let p0 : Fin N := ⟨centralPortPos r short i₀, (centralPortPos_lt_cb short i₀).trans_le hcb_le⟩
      have hmem_L := giantGapEmbed_mem_rooted hr hm_gt i₀ short hs p.1.1 hD
      have hmem_U : rot p0 p.1.2 ∈ negUpper N := by
        simp only [negUpper, Finset.mem_filter, Finset.mem_univ, true_and, circSum_rot]
        exact (Finset.mem_filter.mp hp_p.2).2
      have hth : throughPaths (giantGapEmbed hr hm_gt i₀ short hs p.1.1 hD) (rot p0 p.1.2) ≤ h := by
        unfold giantGapEmbed
        rw [throughPaths_rot]
        have h2 := hp_f.2; rw [dif_pos hlen] at h2; exact h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem_L, hmem_U⟩, hth⟩
    · rw [dif_neg hs] at hx; cases hx
  have hcase_disj : Set.PairwiseDisjoint
      (↑((Finset.univ : Finset (Fin r)) ×ˢ boundedShortSet r L₀) : Set (Fin r × (Fin (r - 1) → List Bool)))
      (fun c => caseImg c.1 c.2) := by
    rintro ⟨i₁, s₁⟩ h₁ ⟨i₂, s₂⟩ h₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    have hs₁ : s₁ ∈ boundedShortSet r L₀ := (Finset.mem_product.mp (Finset.mem_coe.mp h₁)).2
    have hs₂ : s₂ ∈ boundedShortSet r L₀ := (Finset.mem_product.mp (Finset.mem_coe.mp h₂)).2
    dsimp only [caseImg] at hx1 hx2
    rw [dif_pos hs₁] at hx1; rw [dif_pos hs₂] at hx2
    obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨p₂, _, heq⟩ := Finset.mem_image.mp hx2
    have hfst := congrArg Prod.fst heq; dsimp only at hfst
    have hD1 := (Finset.mem_product.mp (Finset.mem_filter.mp p₁.2).1).1
    have hD2 := (Finset.mem_product.mp (Finset.mem_filter.mp p₂.2).1).1
    have hinj := giantGapEmbed_inj hr hm_gt hs₁ hs₂ hD1 hD2 hfst.symm
    exact hne (Prod.ext hinj.1 hinj.2.1)
  have hcard_ge :
      r * ∑ short ∈ boundedShortSet r L₀, (goodFixed short).card ≤
      ((rootedLower N r ×ˢ negUpper N).filter (fun p => throughPaths p.1 p.2 ≤ h)).card := by
    have hbi := Finset.card_biUnion (s := (Finset.univ : Finset (Fin r)) ×ˢ boundedShortSet r L₀)
      (t := fun c => caseImg c.1 c.2) (fun a ha b hb hne => hcase_disj ha hb hne)
    have hsub := Finset.card_le_card
      ((Finset.biUnion_subset (s := (Finset.univ : Finset (Fin r)) ×ˢ boundedShortSet r L₀)).mpr
        (fun c _ => hcase_sub c.1 c.2))
    rw [hbi, Finset.sum_product] at hsub
    have hinner : ∑ _i₀ : Fin r, ∑ short ∈ boundedShortSet r L₀, (caseImg _i₀ short).card =
        r * ∑ short ∈ boundedShortSet r L₀, (goodFixed short).card := by
      have h1 : ∀ i₀ : Fin r, ∑ short ∈ boundedShortSet r L₀, (caseImg i₀ short).card =
          ∑ short ∈ boundedShortSet r L₀, (goodFixed short).card :=
        fun i₀ => Finset.sum_congr rfl (fun short hs => hcase_card i₀ short hs)
      rw [Finset.sum_congr rfl (fun i₀ _ => h1 i₀), Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rwa [← hinner]
  -- Step 5: Combine the 3 factors `(1 - δ' / 4) ^ 3 > 1 - δ'`!
  have hlower : (1 - δ' / 4) * (1 - δ' / 4) * (1 - δ' / 4) ≤ 1 - annulusProbGt N r h := by
    rw [h1_sub, le_div_iff₀ hden_pos]
    have hcast_ge : (r : ℝ) * ∑ short ∈ boundedShortSet r L₀, ((goodFixed short).card : ℝ) ≤
        (((rootedLower N r ×ˢ negUpper N).filter (fun p => throughPaths p.1 p.2 ≤ h)).card : ℝ) := by
      exact_mod_cast hcard_ge
    refine le_trans ?_ hcast_ge
    have hterm_ge : ∀ short ∈ boundedShortSet r L₀,
        (1 - δ' / 4) * (1 - δ' / 4) *
          ((1 / (r : ℝ)) * (2 : ℝ) ^ (1 - (r : ℤ)) * (4 : ℝ)⁻¹ ^ (shortHalfLen short)) *
          (((rootedLower N r).card : ℝ) * ((negUpper N).card : ℝ)) ≤
        ((goodFixed short).card : ℝ) := by
      intro short hs
      have hsd := mem_boundedShortSet_iff.mp hs
      have ha_le := shortHalfLen_add_L0_le hr hs
      set b := m - shortHalfLen short
      have hsup : max (shortHalfLen short + B_loc short hs) (M_gap short hs) ≤ M₀ := by
        have h1 := Finset.le_sup (f := fun s =>
          if h' : s ∈ boundedShortSet r L₀ then max (shortHalfLen s + B_loc s h') (M_gap s h') else 0) hs
        rw [dif_pos hs] at h1
        exact le_trans h1 (le_max_right _ _)
      have hb_ge : B_loc short hs ≤ b := by have := le_max_left (shortHalfLen short + B_loc short hs) (M_gap short hs); omega
      have hm_ge : M_gap short hs ≤ m := by have := le_max_right (shortHalfLen short + B_loc short hs) (M_gap short hs); omega
      have hloc_b := hB_loc short hs b hb_ge
      have hL_eq : (centralBlock r short).length + 2 * b = N := by
        rw [centralBlock_length hr, ← two_mul_shortHalfLen (fun k => (hsd k).1)]; omega
      have hgap_m := hM_gap short hs m hm_ge
      rw [← hroot_card_R] at hgap_m
      have hcat_pos : (0 : ℝ) < (catalan b : ℝ) := by
        rw [← card_dyckWords_eq_catalan]
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨List.ofFn (fun i : Fin (2 * b) => decide (i.1 % 2 = 0)),
          mem_dyckWords_iff.mpr ⟨by simp, isDyck_alternating b⟩⟩)
      have hloc_N : 1 - δ' / 4 ≤ ((goodFixed short).card : ℝ) / ((catalan b : ℝ) * ((negUpper N).card : ℝ)) := by
        have hcard_cast : ∀ (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂] (_heq : N₁ = N₂),
            ((dyckWords b ×ˢ negUpper N₁).filter (fun p =>
              if hlen : (centralBlock r short ++ p.1).length = N₁ then
                throughPaths (listToCirc (centralBlock r short ++ p.1) hlen) p.2 ≤ h
              else False)).card =
            ((dyckWords b ×ˢ negUpper N₂).filter (fun p =>
              if hlen : (centralBlock r short ++ p.1).length = N₂ then
                throughPaths (listToCirc (centralBlock r short ++ p.1) hlen) p.2 ≤ h
              else False)).card := by
          intro N₁ N₂ _ _ heq; subst heq; rfl
        have : NeZero ((centralBlock r short).length + 2 * b) := ⟨by rw [centralBlock_length hr]; omega⟩
        have hcard_eq : ((dyckWords b ×ˢ negUpper ((centralBlock r short).length + 2 * b)).filter (fun p =>
            if hlen : (centralBlock r short ++ p.1).length = (centralBlock r short).length + 2 * b then
              throughPaths (listToCirc (centralBlock r short ++ p.1) hlen) p.2 ≤ h
            else False)).card = (goodFixed short).card := hcard_cast _ N hL_eq
        have hU_eq : (negUpper ((centralBlock r short).length + 2 * b)).card = (negUpper N).card := by rw [hL_eq]
        dsimp only at hloc_b
        rw [card_dyckWords_eq_catalan, hcard_eq, hU_eq] at hloc_b
        exact hloc_b
      have h1 : (1 - δ' / 4) * ((catalan b : ℝ) * ((negUpper N).card : ℝ)) ≤ ((goodFixed short).card : ℝ) :=
        (le_div_iff₀ (mul_pos hcat_pos hnegU_pos)).mp hloc_N
      have h2 : (1 - δ' / 4) * ((1 / (r : ℝ)) * (2 : ℝ) ^ (1 - (r : ℤ)) * (4 : ℝ)⁻¹ ^ (shortHalfLen short)) *
          ((rootedLower N r).card : ℝ) ≤ (catalan b : ℝ) :=
        (le_div_iff₀ hroot_pos).mp hgap_m
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hnegU_pos.le) (by linarith : (0 : ℝ) ≤ 1 - δ' / 4)
      calc (1 - δ' / 4) * (1 - δ' / 4) *
            ((1 / (r : ℝ)) * (2 : ℝ) ^ (1 - (r : ℤ)) * (4 : ℝ)⁻¹ ^ (shortHalfLen short)) *
            (((rootedLower N r).card : ℝ) * ((negUpper N).card : ℝ))
          = (1 - δ' / 4) * (((1 - δ' / 4) * ((1 / (r : ℝ)) * (2 : ℝ) ^ (1 - (r : ℤ)) * (4 : ℝ)⁻¹ ^ (shortHalfLen short)) *
              ((rootedLower N r).card : ℝ)) * ((negUpper N).card : ℝ)) := by ring
        _ ≤ (1 - δ' / 4) * ((catalan b : ℝ) * ((negUpper N).card : ℝ)) := h3
        _ ≤ ((goodFixed short).card : ℝ) := h1
    have hsum_ge := Finset.sum_le_sum hterm_ge
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul_r := mul_le_mul_of_nonneg_left hsum_ge hr_pos.le
    refine le_trans ?_ hmul_r
    have hpull : (r : ℝ) * ∑ short ∈ boundedShortSet r L₀,
        (1 - δ' / 4) * (1 - δ' / 4) *
          ((1 / (r : ℝ)) * (2 : ℝ) ^ (1 - (r : ℤ)) * (4 : ℝ)⁻¹ ^ (shortHalfLen short)) *
          (((rootedLower N r).card : ℝ) * ((negUpper N).card : ℝ)) =
        (1 - δ' / 4) * (1 - δ' / 4) *
          (∑ short ∈ boundedShortSet r L₀, (2 : ℝ) ^ (1 - (r : ℤ)) * (4 : ℝ)⁻¹ ^ (shortHalfLen short)) *
          (((rootedLower N r).card : ℝ) * ((negUpper N).card : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro short _
      have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
      field_simp
    rw [hpull, boundedShortSet_weighted_sum hr L₀]
    have hfac_nn : 0 ≤ (1 - δ' / 4) * (1 - δ' / 4) * (((rootedLower N r).card : ℝ) * ((negUpper N).card : ℝ)) := by
      have : 0 ≤ 1 - δ' / 4 := by linarith
      positivity
    nlinarith [hL₀]
  have hsq : 1 - δ' / 2 < (1 - δ' / 4) * (1 - δ' / 4) := by nlinarith
  have hcube : 1 - δ' < (1 - δ' / 4) * (1 - δ' / 4) * (1 - δ' / 4) := by nlinarith
  linarith

/-- Deterministic bound `annulusE N r j ≤ C(h, j) + C(r, j) * annulusProbGt N r h`. -/
lemma annulusE_le_choose_add_probGt (N r h j : ℕ) (hr : 1 ≤ r) :
    annulusE N r j ≤ (Nat.choose h j : ℝ) + (Nat.choose r j : ℝ) * annulusProbGt N r h := by
  classical
  unfold annulusE annulusProbGt
  split_ifs with hN hc
  · positivity
  · positivity
  · have : NeZero N := ⟨hN⟩
    have hpos : (0 : ℝ) < ((negPairsWithR N r).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
    have hpt : ∀ p ∈ negPairsWithR N r,
        (Nat.choose (throughPaths p.1 p.2) j : ℝ) ≤
          (Nat.choose h j : ℝ) + if h < throughPaths p.1 p.2 then (Nat.choose r j : ℝ) else 0 := by
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      have hM_le_r : throughPaths p.1 p.2 ≤ r := by
        have hL : circSum p.1 < 0 := by rw [hp'.1]; omega
        have hb := (throughPaths_bounds_and_parity hL hp'.2).1
        simpa [hp'.1] using hb
      by_cases hgt : h < throughPaths p.1 p.2
      · rw [if_pos hgt]
        have hch : Nat.choose (throughPaths p.1 p.2) j ≤ Nat.choose r j := Nat.choose_le_choose j hM_le_r
        have hchR : (Nat.choose (throughPaths p.1 p.2) j : ℝ) ≤ (Nat.choose r j : ℝ) := by exact_mod_cast hch
        linarith [show (0 : ℝ) ≤ (Nat.choose h j : ℝ) by positivity]
      · rw [if_neg hgt, add_zero]
        have hch : Nat.choose (throughPaths p.1 p.2) j ≤ Nat.choose h j := Nat.choose_le_choose j (not_lt.mp hgt)
        exact_mod_cast hch
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero,
        add_zero, Finset.sum_const, nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
    refine le_trans hmul ?_
    have hne : ((negPairsWithR N r).card : ℝ) ≠ 0 := hpos.ne'
    exact le_of_eq (by field_simp)

/-- **`Proposition 4.1` (Upper bound at fixed lower port count `r`):**
If `EInf ε ≤ h` almost surely, then for every fixed `r ≥ 1` with `r % 2 = ε`, every `j : ℕ`,
and every `η > 0`, eventually for `N ≡ r (mod 2)` we have `annulusE N r j ≤ C(h, j) + η`! -/
theorem proposition_4_1 {ε h r j : ℕ} (hε : ε < 2) (hr : 1 ≤ r) (hr_par : r % 2 = ε)
    (hE : ∀ᵐ ω ∂noodleMeasure, EInf ε ω ≤ (h : ℕ∞)) :
    ∀ η > 0, ∀ᶠ N : ℕ in atTop, N % 2 = r % 2 → annulusE N r j ≤ (Nat.choose h j : ℝ) + η := by
  intro η hη
  have ht := annulus_prob_gt_tendsto_zero hε hr hr_par hE
  set C : ℝ := (Nat.choose r j : ℝ) + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp ht (η / C) (div_pos hη hC_pos)
  rw [Filter.eventually_atTop]
  refine ⟨2 * M₀ + r, fun N hN hmod => ?_⟩
  set m := (N - r) / 2
  have hNm : N = 2 * m + r := by omega
  have hm_ge : M₀ ≤ m := by omega
  have hprob := hM₀ m hm_ge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (annulusProbGt_nonneg_le_one (2 * m + r) r h).1, ← hNm] at hprob
  have hle := annulusE_le_choose_add_probGt N r h j hr
  have hbound : (Nat.choose r j : ℝ) * annulusProbGt N r h ≤ η := by
    have h1 : (Nat.choose r j : ℝ) * annulusProbGt N r h ≤ C * (η / C) := by
      have hcr_le : (Nat.choose r j : ℝ) ≤ C := by dsimp only [C]; linarith
      have hnn := (annulusProbGt_nonneg_le_one N r h).1
      nlinarith
    rwa [mul_div_cancel₀ _ hC_pos.ne'] at h1
  linarith

end InfiniteNoodle
