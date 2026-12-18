import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic
import InfiniteNoodle.Asymptotics
import InfiniteNoodle.DihedralPaths

/-!
# Circular Negative-Sum Words, First-Return Matching, and Finite Annulus Laws (§2, §4.1)

This module formalizes the finite circular annulus model of `PARITY_PROOF.md` §1–§4.1 with zero `sorry`:
1. `CircWord N := Fin N → Bool` (`[NeZero N]`), cyclic rotation `rot k w`, `circSum w`,
   `circWalk w i t`.
2. Canonical rotation-equivariant first-return matching `circMatch w : Equiv.Perm (Fin N)`
   (involution whose fixed points are the ports!), proved via global-minimum rotation
   (`exists_endsAtMin_rot`) to satisfy:
   - `circMatch w * circMatch w = 1`,
   - `circMatch (rot k w) i = circMatch w (i + k) - k`,
   - `circMatch w j = j ↔ ∀ t < N, circWalk (rot (j + 1) w) 0 t > circSum w`,
   - exact port count `#{j | circMatch w j = j} = (-circSum w).toNat`.
3. Cycle lemma (`card_port_at_zero`): `N * #{w | circSum w = -r ∧ port at 0} = r * C(N, (N-r)/2)`
   and exact Dyck `r`-tuple decomposition (`dyckSplit_bij`) for `Lemma 4.2`.
4. Annulus pairs `(wL, wU)` with `circSum wL < 0` and `circSum wU < 0`:
   - `annulusAlpha wL wU : Equiv.Perm (Fin N × Bool)` and through-path count `throughPaths wL wU`,
   - `throughPaths_bounds_and_parity` (`M ≤ min r s`, `M % 2 = r % 2 = s % 2 = N % 2`, `Eq. (2.1)`),
   - `throughPaths_rot` (rotation invariance),
   - `annulusF j N y`, `annulusS j ε X y`, `annulusE N r j`, `annulusNu X r P`, `annulusD j r X`,
   - Exact algebraic bridges `(2.2)` and `(6.2)` connecting directly to `Limits.lean`!
-/

namespace InfiniteNoodle

-- ============================================================================
-- 1. Circular words, rotations, walks, and minimum-ending rotations
-- ============================================================================

/-- A circular sign word of length `N` (with `true = +1`, `false = -1`). -/
abbrev CircWord (N : ℕ) := Fin N → Bool

/-- Convert a circular word to a `List Bool` of length `N`. -/
def circToList {N : ℕ} (w : CircWord N) : List Bool := List.ofFn w

lemma circToList_length {N : ℕ} (w : CircWord N) : (circToList w).length = N := by
  simp [circToList]

/-- Convert a `List Bool` of length `N` back to a circular word. -/
def listToCirc {N : ℕ} (w : List Bool) (hw : w.length = N) : CircWord N :=
  fun i => w[i.1]'(by omega)

lemma circToList_listToCirc {N : ℕ} (w : List Bool) (hw : w.length = N) :
    circToList (listToCirc w hw) = w := by
  apply List.ext_getElem (by simp [circToList, hw])
  intro i h1 h2
  simp [circToList, listToCirc]

lemma listToCirc_circToList {N : ℕ} (w : CircWord N) :
    listToCirc (circToList w) (circToList_length w) = w := by
  funext i
  simp [circToList, listToCirc]

/-- Equivalence between `CircWord N` and `{w // w ∈ allWords N}`. -/
def circWordEquivAllWords (N : ℕ) : CircWord N ≃ {w : List Bool // w ∈ allWords N} where
  toFun w := ⟨circToList w, mem_allWords_iff.mpr (circToList_length w)⟩
  invFun x := listToCirc x.1 (mem_allWords_iff.mp x.2)
  left_inv w := listToCirc_circToList w
  right_inv x := Subtype.ext (circToList_listToCirc x.1 (mem_allWords_iff.mp x.2))

/-- Total sum of signs in a circular word. -/
def circSum {N : ℕ} (w : CircWord N) : ℤ :=
  ∑ i : Fin N, signVal (w i)

lemma wordSum_circToList {N : ℕ} (w : CircWord N) :
    wordSum (circToList w) = circSum w := by
  unfold wordSum circToList circSum
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

/-- Cyclic rotation shifting index `i` to `i + k` (i.e. reading starting at site `k`). -/
def rot {N : ℕ} [NeZero N] (k : Fin N) (w : CircWord N) : CircWord N :=
  fun i => w (i + k)

lemma rot_zero {N : ℕ} [NeZero N] (w : CircWord N) : rot 0 w = w := by
  funext i; simp [rot]

lemma rot_add {N : ℕ} [NeZero N] (k₁ k₂ : Fin N) (w : CircWord N) :
    rot k₁ (rot k₂ w) = rot (k₁ + k₂) w := by
  funext i; simp [rot, add_assoc]

lemma circSum_rot {N : ℕ} [NeZero N] (k : Fin N) (w : CircWord N) :
    circSum (rot k w) = circSum w := by
  unfold circSum rot
  exact Fintype.sum_equiv (Equiv.addRight k) _ _ (fun _ => rfl)

/-- Canonical projection `ℕ → Fin N` (`n mod N`). -/
def finOfNat (N : ℕ) [NeZero N] (n : ℕ) : Fin N := Fin.ofNat N n

lemma finOfNat_val {N : ℕ} [NeZero N] (n : ℕ) : (finOfNat N n).1 = n % N := rfl

lemma finOfNat_add {N : ℕ} [NeZero N] (a b : ℕ) :
    finOfNat N (a + b) = finOfNat N a + finOfNat N b := by
  ext
  simp [finOfNat, Fin.val_add, Nat.add_mod]

lemma finOfNat_self {N : ℕ} [NeZero N] : finOfNat N N = 0 := by
  ext; simp [finOfNat]

lemma finOfNat_eq_of_lt {N : ℕ} [NeZero N] (i : Fin N) : finOfNat N i.1 = i := by
  ext; simp [finOfNat]

/-- Prefix walk starting at site `i` of length `t` (wrapping around mod `N`). -/
def circWalk {N : ℕ} [NeZero N] (w : CircWord N) (i : Fin N) (t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range t, signVal (w (i + finOfNat N j))

lemma circWalk_zero {N : ℕ} [NeZero N] (w : CircWord N) (i : Fin N) :
    circWalk w i 0 = 0 := by simp [circWalk]

lemma circWalk_succ {N : ℕ} [NeZero N] (w : CircWord N) (i : Fin N) (t : ℕ) :
    circWalk w i (t + 1) = circWalk w i t + signVal (w (i + finOfNat N t)) := by
  simp [circWalk, Finset.sum_range_succ]

lemma circWalk_rot {N : ℕ} [NeZero N] (k : Fin N) (w : CircWord N) (i : Fin N) (t : ℕ) :
    circWalk (rot k w) i t = circWalk w (i + k) t := by
  unfold circWalk rot
  apply Finset.sum_congr rfl
  intro j _
  congr 2; abel

lemma circWalk_add {N : ℕ} [NeZero N] (w : CircWord N) (i : Fin N) (a b : ℕ) :
    circWalk w i (a + b) = circWalk w i a + circWalk w (i + finOfNat N a) b := by
  unfold circWalk
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  rw [finOfNat_add, add_assoc]

lemma circWalk_eq_wordSum_take {N : ℕ} [NeZero N] (w : CircWord N) {t : ℕ} (ht : t ≤ N) :
    circWalk w 0 t = wordSum ((circToList w).take t) := by
  induction t with
  | zero => simp [circWalk, wordSum]
  | succ t ih =>
    rw [circWalk_succ, ih (by omega)]
    have hlt : t < (circToList w).length := by rw [circToList_length]; omega
    rw [wordSum_take_step (circToList w) hlt]
    congr 2
    simp only [circToList, List.getElem_ofFn, zero_add]
    congr 1
    ext
    simp [finOfNat_val, Nat.mod_eq_of_lt (by omega : t < N)]

lemma circWalk_full {N : ℕ} [NeZero N] (w : CircWord N) (i : Fin N) :
    circWalk w i N = circSum w := by
  have h0 : circWalk (rot i w) 0 N = circSum (rot i w) := by
    rw [circWalk_eq_wordSum_take (rot i w) le_rfl,
      show (circToList (rot i w)).take N = circToList (rot i w) by
        rw [List.take_of_length_le (by rw [circToList_length])],
      wordSum_circToList]
  rw [circWalk_rot, zero_add, circSum_rot] at h0
  exact h0

lemma circWalk_shift_sub {N : ℕ} [NeZero N] (w : CircWord N) (i : Fin N) {a b : ℕ} (hab : a ≤ b) :
    circWalk w i b = circWalk w i a + circWalk w (i + finOfNat N a) (b - a) := by
  have h := circWalk_add w i a (b - a)
  rwa [Nat.add_sub_of_le hab] at h

/-- **Existence of a minimum-ending rotation (`§2`):**
Every circular word `w` of length `N ≥ 1` with `circSum w ≤ 0` has a rotation `rot k₀ w`
satisfying `endsAtMin (circToList (rot k₀ w))`. -/
theorem exists_endsAtMin_rot {N : ℕ} [NeZero N] (w : CircWord N) (hneg : circSum w ≤ 0) :
    ∃ k₀ : Fin N, endsAtMin (circToList (rot k₀ w)) := by
  have hne : (Finset.range (N + 1)).Nonempty :=
    Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N)
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    Finset.exists_min_image (Finset.range (N + 1)) (fun t => circWalk w 0 t) hne
  have ht₀_le : t₀ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₀_mem)
  refine ⟨finOfNat N t₀, ?_⟩
  intro t ht
  rw [circToList_length] at ht
  rw [wordSum_circToList, ← circWalk_eq_wordSum_take (rot (finOfNat N t₀) w) ht,
    circWalk_rot, zero_add, circSum_rot]
  by_cases hsum : t₀ + t ≤ N
  · have hadd := circWalk_add w 0 t₀ t
    rw [zero_add] at hadd
    have hge := ht₀_min (t₀ + t) (Finset.mem_range.mpr (by omega))
    omega
  · -- t₀ + t > N: split at N - t₀
    have h1 := circWalk_add w (finOfNat N t₀) (N - t₀) (t₀ + t - N)
    have hts : N - t₀ + (t₀ + t - N) = t := by omega
    rw [hts] at h1
    have hfin : finOfNat N t₀ + finOfNat N (N - t₀) = 0 := by
      rw [← finOfNat_add, Nat.add_sub_of_le ht₀_le, finOfNat_self]
    rw [hfin] at h1
    have h2 := circWalk_add w 0 t₀ (N - t₀)
    rw [zero_add, Nat.add_sub_of_le ht₀_le, circWalk_full] at h2
    have hge := ht₀_min (t₀ + t - N) (Finset.mem_range.mpr (by omega))
    omega

-- ============================================================================
-- 2. Canonical circular first-return matching `circMatch w : Equiv.Perm (Fin N)`
-- ============================================================================

/-- Discrete IVT for `circWalk`: if `circWalk w i a ≥ target` and `circWalk w i b ≤ target`
with `a ≤ b`, there exists `a ≤ t ≤ b` with `circWalk w i t = target`. -/
lemma circWalk_exists_hit_down {N : ℕ} [NeZero N] (w : CircWord N) (i : Fin N)
    {a b : ℕ} (hab : a ≤ b) {target : ℤ}
    (hhi : target ≤ circWalk w i a) (hlo : circWalk w i b ≤ target) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ circWalk w i t = target := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact ⟨0, le_rfl, le_rfl, by omega⟩
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; exact ⟨b + 1, le_rfl, le_rfl, by omega⟩
    · by_cases hprev : circWalk w i b ≤ target
      · obtain ⟨t, ht1, ht2, ht3⟩ := ih (by omega) hprev
        exact ⟨t, ht1, by omega, ht3⟩
      · have hstep := circWalk_succ w i b
        have hsign : signVal (w (i + finOfNat N b)) = 1 ∨ signVal (w (i + finOfNat N b)) = -1 := by
          cases w (i + finOfNat N b) <;> simp [signVal]
        exact ⟨b + 1, by omega, le_rfl, by omega⟩

/-- Every opening (`w i = true`) in a negative-sum circular word has a first return `1 ≤ d < N`
with `circWalk w i (d + 1) = 0`. -/
lemma exists_firstReturn {N : ℕ} [NeZero N] {w : CircWord N} (hneg : circSum w < 0)
    {i : Fin N} (hi : w i = true) :
    ∃ d : ℕ, 1 ≤ d ∧ d < N ∧ circWalk w i (d + 1) = 0 := by
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 : circWalk w i 1 = 1 := by
    rw [circWalk_succ, circWalk_zero]
    have h0 : finOfNat N 0 = 0 := by ext; simp [finOfNat]
    rw [h0, add_zero, zero_add, hi]; rfl
  have hN : circWalk w i N = circSum w := circWalk_full w i
  obtain ⟨t, ht1, ht2, hteq⟩ := circWalk_exists_hit_down w i hN1 (by omega : (0 : ℤ) ≤ circWalk w i 1)
    (by omega : circWalk w i N ≤ 0)
  have ht_ge2 : 2 ≤ t := by
    by_contra hlt
    have : t = 1 := by omega
    subst this; omega
  exact ⟨t - 1, by omega, by omega, by rwa [show t - 1 + 1 = t by omega]⟩

/-- First-return distance `d ∈ [1, N-1]` for an opening `i` in a negative-sum circular word. -/
noncomputable def firstReturnDist {N : ℕ} [NeZero N] (w : CircWord N) (i : Fin N) : ℕ := by
  classical
  exact if h : ∃ d : ℕ, 1 ≤ d ∧ d < N ∧ circWalk w i (d + 1) = 0 then Nat.find h else 0

lemma firstReturnDist_spec {N : ℕ} [NeZero N] {w : CircWord N} (hneg : circSum w < 0)
    {i : Fin N} (hi : w i = true) :
    1 ≤ firstReturnDist w i ∧
    firstReturnDist w i < N ∧
    circWalk w i (firstReturnDist w i + 1) = 0 ∧
    ∀ t, 1 ≤ t → t ≤ firstReturnDist w i → 0 < circWalk w i t := by
  classical
  have hex := exists_firstReturn hneg hi
  have hval : firstReturnDist w i = Nat.find hex := by
    unfold firstReturnDist; simp only [hex, dite_true]
  rw [hval]
  have hspec := Nat.find_spec hex
  refine ⟨hspec.1, hspec.2.1, hspec.2.2, ?_⟩
  intro t ht1 htle
  by_contra hle0
  push Not at hle0
  have h1 : circWalk w i 1 = 1 := by
    rw [circWalk_succ, circWalk_zero]
    have h0 : finOfNat N 0 = 0 := by ext; simp [finOfNat]
    rw [h0, add_zero, zero_add, hi]; rfl
  obtain ⟨s, hs1, hs2, hseq⟩ :=
    circWalk_exists_hit_down w i ht1 (by omega : (0 : ℤ) ≤ circWalk w i 1) hle0
  have hs_ge2 : 2 ≤ s := by
    by_contra hlt
    have hs1' : s = 1 := by omega
    rw [hs1'] at hseq; omega
  have hmin := Nat.find_min hex (show s - 1 < Nat.find hex by omega)
  exact hmin ⟨by omega, by omega, by rwa [show s - 1 + 1 = s by omega]⟩

lemma firstReturnDist_rot {N : ℕ} [NeZero N] (k : Fin N) (w : CircWord N) (i : Fin N) :
    firstReturnDist (rot k w) i = firstReturnDist w (i + k) := by
  classical
  unfold firstReturnDist
  simp only [circWalk_rot]

/-- Partner of an opening site `i`: `i + finOfNat N (firstReturnDist w i)`. -/
noncomputable def partnerOpen {N : ℕ} [NeZero N] (w : CircWord N) (i : Fin N) : Fin N :=
  i + finOfNat N (firstReturnDist w i)

lemma partnerOpen_rot {N : ℕ} [NeZero N] (k : Fin N) (w : CircWord N) (i : Fin N) :
    partnerOpen (rot k w) i = partnerOpen w (i + k) - k := by
  unfold partnerOpen
  rw [firstReturnDist_rot]
  abel

lemma partnerOpen_is_closing {N : ℕ} [NeZero N] {w : CircWord N} (hneg : circSum w < 0)
    {i : Fin N} (hi : w i = true) :
    w (partnerOpen w i) = false := by
  have hspec := firstReturnDist_spec hneg hi
  have hstep := circWalk_succ w i (firstReturnDist w i)
  have hpos := hspec.2.2.2 (firstReturnDist w i) hspec.1 le_rfl
  rw [hspec.2.2.1] at hstep
  have hneg_sign : signVal (w (partnerOpen w i)) < 0 := by
    unfold partnerOpen; omega
  cases h : w (partnerOpen w i)
  · rfl
  · rw [h] at hneg_sign; simp [signVal] at hneg_sign

/-- In a minimum-ending word `u` with `circSum u < 0`, no opening wraps past `N`:
`i.1 + firstReturnDist u i < N`, and `H(j + 1) = H(i)` with `H(s) > H(i)` on `(i, j]`. -/
lemma endsAtMin_firstReturn_no_wrap {N : ℕ} [NeZero N] {u : CircWord N}
    (hneg : circSum u < 0) (hmin : endsAtMin (circToList u)) {i : Fin N} (hi : u i = true) :
    i.1 + firstReturnDist u i < N ∧
    circWalk u 0 (i.1 + firstReturnDist u i + 1) = circWalk u 0 i.1 ∧
    ∀ s, i.1 < s → s ≤ i.1 + firstReturnDist u i → circWalk u 0 i.1 < circWalk u 0 s := by
  have hH_end : circWalk u 0 N ≤ circWalk u 0 i.1 := by
    have h := hmin i.1 (by rw [circToList_length]; omega)
    rw [wordSum_circToList, ← circWalk_eq_wordSum_take u (by omega : i.1 ≤ N)] at h
    rwa [circWalk_full]
  have hH_succ : circWalk u 0 (i.1 + 1) = circWalk u 0 i.1 + 1 := by
    rw [circWalk_succ, zero_add, finOfNat_eq_of_lt i, hi]; rfl
  obtain ⟨t, ht1, ht2, hteq⟩ :=
    circWalk_exists_hit_down u 0 (by omega : i.1 + 1 ≤ N) (by omega) hH_end
  have ht_ge : i.1 + 2 ≤ t := by
    by_contra hlt
    have ht1' : t = i.1 + 1 := by omega
    rw [ht1'] at hteq; omega
  -- So d' = t - 1 - i.1 satisfies 1 ≤ d' < N - i.1 and circWalk u i (d' + 1) = 0
  have hd'_eq : circWalk u i (t - i.1) = 0 := by
    have hadd := circWalk_add u 0 i.1 (t - i.1)
    rw [zero_add, finOfNat_eq_of_lt i, Nat.add_sub_of_le (by omega)] at hadd
    omega
  have hspec := firstReturnDist_spec hneg hi
  have hle : firstReturnDist u i ≤ t - 1 - i.1 := by
    classical
    have hex := exists_firstReturn hneg hi
    have hval : firstReturnDist u i = Nat.find hex := by
      unfold firstReturnDist; simp only [hex, dite_true]
    rw [hval]
    exact Nat.find_min' hex ⟨by omega, by omega, by rwa [show t - 1 - i.1 + 1 = t - i.1 by omega]⟩
  have hnowrap : i.1 + firstReturnDist u i < N := by omega
  refine ⟨hnowrap, ?_, ?_⟩
  · have hadd := circWalk_add u 0 i.1 (firstReturnDist u i + 1)
    rw [zero_add, finOfNat_eq_of_lt i, hspec.2.2.1, add_zero] at hadd
    rwa [← add_assoc] at hadd
  · intro s hs1 hs2
    have hadd := circWalk_add u 0 i.1 (s - i.1)
    rw [zero_add, finOfNat_eq_of_lt i, Nat.add_sub_of_le (by omega)] at hadd
    have hpos := hspec.2.2.2 (s - i.1) (by omega) (by omega)
    omega

/-- `partnerOpen w` is INJECTIVE on openings `{i | w i = true}` for any negative-sum word `w`. -/
lemma partnerOpen_injOn {N : ℕ} [NeZero N] {w : CircWord N} (hneg : circSum w < 0) :
    ∀ {i₁ i₂ : Fin N}, w i₁ = true → w i₂ = true → partnerOpen w i₁ = partnerOpen w i₂ → i₁ = i₂ := by
  -- Reduce to a minimum-ending rotation `u = rot k₀ w`!
  obtain ⟨k₀, hmin⟩ := exists_endsAtMin_rot w hneg.le
  set u := rot k₀ w
  have hu_neg : circSum u < 0 := by rwa [circSum_rot]
  have hu_inj : ∀ {a b : Fin N}, u a = true → u b = true → partnerOpen u a = partnerOpen u b → a = b := by
    intro a b ha hb heq
    have ha_sp := endsAtMin_firstReturn_no_wrap hu_neg hmin ha
    have hb_sp := endsAtMin_firstReturn_no_wrap hu_neg hmin hb
    have hval_a : (partnerOpen u a).1 = a.1 + firstReturnDist u a := by
      unfold partnerOpen
      simp only [Fin.val_add, finOfNat_val]
      rw [Nat.mod_eq_of_lt (by omega : firstReturnDist u a < N), Nat.mod_eq_of_lt ha_sp.1]
    have hval_b : (partnerOpen u b).1 = b.1 + firstReturnDist u b := by
      unfold partnerOpen
      simp only [Fin.val_add, finOfNat_val]
      rw [Nat.mod_eq_of_lt (by omega : firstReturnDist u b < N), Nat.mod_eq_of_lt hb_sp.1]
    have hval_eq : a.1 + firstReturnDist u a = b.1 + firstReturnDist u b := by
      rw [← hval_a, ← hval_b, heq]
    have hH_eq : circWalk u 0 a.1 = circWalk u 0 b.1 := by
      rw [← ha_sp.2.1, ← hb_sp.2.1, hval_eq]
    by_contra hne
    have hne_val : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have hlt_H := ha_sp.2.2 b.1 hlt (by omega)
      omega
    · have hlt_H := hb_sp.2.2 a.1 hgt (by omega)
      omega
  intro i₁ i₂ h₁ h₂ heq
  have ha : u (i₁ - k₀) = true := by simp [u, rot, h₁]
  have hb : u (i₂ - k₀) = true := by simp [u, rot, h₂]
  have heq' : partnerOpen u (i₁ - k₀) = partnerOpen u (i₂ - k₀) := by
    simp only [u, partnerOpen_rot, sub_add_cancel, heq]
  have := hu_inj ha hb heq'
  exact sub_left_inj.mp this

/-- **Canonical circular first-return matching** `circMatch w : Equiv.Perm (Fin N)`
for a negative-sum circular word `w`:
- sends every opening `i` (`w i = true`) to its first-return closing `partnerOpen w i`,
- sends every matched closing `j` back to its unique opening `i`,
- fixes every unmatched closing (**port**).
(For non-negative-sum words, defaults to `1`.) -/
noncomputable def circMatch {N : ℕ} [NeZero N] (w : CircWord N) : Equiv.Perm (Fin N) := by
  classical
  exact if hneg : circSum w < 0 then
    { toFun := fun x =>
        if w x = true then partnerOpen w x
        else if h : ∃ i : Fin N, w i = true ∧ partnerOpen w i = x then Classical.choose h
        else x
      invFun := fun x =>
        if w x = true then partnerOpen w x
        else if h : ∃ i : Fin N, w i = true ∧ partnerOpen w i = x then Classical.choose h
        else x
      left_inv := by
        intro x
        by_cases hx : w x = true
        · simp only [hx, ite_true]
          have hcl := partnerOpen_is_closing hneg hx
          have hex : ∃ i : Fin N, w i = true ∧ partnerOpen w i = partnerOpen w x := ⟨x, hx, rfl⟩
          simp only [hcl, Bool.false_eq_true, ite_false, hex, dite_true]
          have hspec := Classical.choose_spec hex
          exact partnerOpen_injOn hneg hspec.1 hx hspec.2
        · have hxf : w x = false := Bool.eq_false_iff.mpr hx
          simp only [hxf, Bool.false_eq_true, ite_false]
          by_cases hex : ∃ i : Fin N, w i = true ∧ partnerOpen w i = x
          · simp only [hex, dite_true]
            have hspec := Classical.choose_spec hex
            simp only [hspec.1, ite_true, hspec.2]
          · simp only [hex, dite_false, hxf, Bool.false_eq_true, ite_false]
      right_inv := by
        intro x
        by_cases hx : w x = true
        · simp only [hx, ite_true]
          have hcl := partnerOpen_is_closing hneg hx
          have hex : ∃ i : Fin N, w i = true ∧ partnerOpen w i = partnerOpen w x := ⟨x, hx, rfl⟩
          simp only [hcl, Bool.false_eq_true, ite_false, hex, dite_true]
          have hspec := Classical.choose_spec hex
          exact partnerOpen_injOn hneg hspec.1 hx hspec.2
        · have hxf : w x = false := Bool.eq_false_iff.mpr hx
          simp only [hxf, Bool.false_eq_true, ite_false]
          by_cases hex : ∃ i : Fin N, w i = true ∧ partnerOpen w i = x
          · simp only [hex, dite_true]
            have hspec := Classical.choose_spec hex
            simp only [hspec.1, ite_true, hspec.2]
          · simp only [hex, dite_false, hxf, Bool.false_eq_true, ite_false] }
  else 1

lemma circMatch_symm {N : ℕ} [NeZero N] (w : CircWord N) :
    (circMatch w).symm = circMatch w := by
  classical
  unfold circMatch
  split_ifs <;> rfl

lemma circMatch_sq_one {N : ℕ} [NeZero N] (w : CircWord N) :
    circMatch w * circMatch w = 1 := by
  apply Equiv.Perm.ext
  intro x
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  have h := (circMatch w).symm_apply_apply x
  rwa [circMatch_symm w] at h

lemma circMatch_open {N : ℕ} [NeZero N] {w : CircWord N} (hneg : circSum w < 0)
    {i : Fin N} (hi : w i = true) :
    circMatch w i = partnerOpen w i := by
  classical
  unfold circMatch
  simp [hneg, hi]

lemma circMatch_fixed_iff {N : ℕ} [NeZero N] {w : CircWord N} (hneg : circSum w < 0) (j : Fin N) :
    circMatch w j = j ↔ (w j = false ∧ ∀ i : Fin N, w i = true → partnerOpen w i ≠ j) := by
  classical
  unfold circMatch
  simp only [hneg, dite_true, Equiv.coe_fn_mk]
  by_cases hj : w j = true
  · simp only [hj, ite_true, Bool.true_eq_false, false_and, iff_false]
    intro heq
    have hcl := partnerOpen_is_closing hneg hj
    rw [heq, hj] at hcl; cases hcl
  · have hjf : w j = false := Bool.eq_false_iff.mpr hj
    simp only [hjf, Bool.false_eq_true, ite_false, true_and]
    by_cases hex : ∃ i : Fin N, w i = true ∧ partnerOpen w i = j
    · simp only [hex, dite_true]
      constructor
      · intro hch
        have hspec := Classical.choose_spec hex
        rw [hch] at hspec
        rw [hjf] at hspec; cases hspec.1
      · intro hall
        obtain ⟨i, hi1, hi2⟩ := hex
        exact (hall i hi1 hi2).elim
    · simp only [hex, dite_false, true_iff]
      intro i hi1 hi2
      exact hex ⟨i, hi1, hi2⟩

/-- Rotation equivariance of `circMatch`: `circMatch (rot k w) i = circMatch w (i + k) - k`. -/
lemma circMatch_rot {N : ℕ} [NeZero N] (k : Fin N) (w : CircWord N) (i : Fin N) :
    circMatch (rot k w) i = circMatch w (i + k) - k := by
  classical
  by_cases hneg : circSum w < 0
  · have hneg' : circSum (rot k w) < 0 := by rwa [circSum_rot]
    by_cases hi : w (i + k) = true
    · have hi' : rot k w i = true := hi
      rw [circMatch_open hneg' hi', circMatch_open hneg hi, partnerOpen_rot]
    · by_cases hex : ∃ a : Fin N, w a = true ∧ partnerOpen w a = i + k
      · obtain ⟨a, ha1, ha2⟩ := hex
        have h1 : circMatch w (i + k) = a := by
          have := congrArg (circMatch w) ha2.symm
          rw [← circMatch_open hneg ha1] at this
          have hsq : circMatch w (circMatch w a) = a := by
            change (circMatch w * circMatch w) a = a; rw [circMatch_sq_one]; rfl
          rwa [hsq] at this
        have h2 : circMatch (rot k w) i = a - k := by
          have ha1' : rot k w (a - k) = true := by simp [rot, ha1]
          have ha2' : partnerOpen (rot k w) (a - k) = i := by
            rw [partnerOpen_rot, sub_add_cancel, ha2]; abel
          have := congrArg (circMatch (rot k w)) ha2'.symm
          rw [← circMatch_open hneg' ha1'] at this
          have hsq : circMatch (rot k w) (circMatch (rot k w) (a - k)) = a - k := by
            change (circMatch (rot k w) * circMatch (rot k w)) (a - k) = a - k
            rw [circMatch_sq_one]; rfl
          rwa [hsq] at this
        rw [h1, h2]
      · have hfix : circMatch w (i + k) = i + k :=
          (circMatch_fixed_iff hneg (i + k)).mpr
            ⟨Bool.eq_false_iff.mpr hi, fun a ha1 ha2 => hex ⟨a, ha1, ha2⟩⟩
        have hfix' : circMatch (rot k w) i = i :=
          (circMatch_fixed_iff hneg' i).mpr ⟨Bool.eq_false_iff.mpr hi, fun a ha1 ha2 => by
            apply hex
            refine ⟨a + k, ha1, ?_⟩
            have := partnerOpen_rot k w a
            rw [ha2] at this
            exact eq_add_of_sub_eq this.symm⟩
        rw [hfix, hfix']; abel
  · have hneg' : ¬ circSum (rot k w) < 0 := by rwa [circSum_rot]
    unfold circMatch
    simp only [hneg, hneg', dite_false, Equiv.Perm.one_apply]
    abel

/-- **Exact port count (`§2`):** For any negative-sum circular word `w` of length `N`,
the number of ports (`circMatch w j = j`) is `(-circSum w).toNat`. -/
theorem card_ports_eq {N : ℕ} [NeZero N] {w : CircWord N} (hneg : circSum w < 0) :
    ((Finset.univ : Finset (Fin N)).filter (fun j => circMatch w j = j)).card =
      (-circSum w).toNat := by
  classical
  let Opens := (Finset.univ : Finset (Fin N)).filter (fun i => w i = true)
  let Closes := (Finset.univ : Finset (Fin N)).filter (fun j => w j = false)
  let Matched := Opens.image (partnerOpen w)
  set Ports := (Finset.univ : Finset (Fin N)).filter (fun j => circMatch w j = j)
  have hMatched_sub : Matched ⊆ Closes := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, partnerOpen_is_closing hneg (Finset.mem_filter.mp hi).2⟩
  have hMatched_card : Matched.card = Opens.card := by
    apply Finset.card_image_of_injOn
    intro i₁ hi₁ i₂ hi₂ heq
    exact partnerOpen_injOn hneg (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2 heq
  have hPorts_eq : Ports = Closes \ Matched := by
    ext j
    simp only [Ports, Closes, Matched, Opens, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, Finset.mem_image, not_exists, not_and]
    exact circMatch_fixed_iff hneg j
  have hsum : circSum w = (Opens.card : ℤ) - (Closes.card : ℤ) := by
    unfold circSum
    have hdisj : Disjoint Opens Closes := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Opens, Closes, Finset.mem_filter] at h1 h2
      rw [h1.2] at h2; cases h2.2
    have hun : Opens ∪ Closes = Finset.univ := by
      ext x; simp only [Opens, Closes, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      cases w x <;> simp
    rw [← hun, Finset.sum_union hdisj]
    have hO : ∑ i ∈ Opens, signVal (w i) = (Opens.card : ℤ) := by
      calc ∑ i ∈ Opens, signVal (w i) = ∑ _i ∈ Opens, (1 : ℤ) :=
            Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_filter.mp hi).2, signVal])
        _ = (Opens.card : ℤ) := by simp
    have hC : ∑ j ∈ Closes, signVal (w j) = -(Closes.card : ℤ) := by
      calc ∑ j ∈ Closes, signVal (w j) = ∑ _j ∈ Closes, (-1 : ℤ) :=
            Finset.sum_congr rfl (fun j hj => by simp [(Finset.mem_filter.mp hj).2, signVal])
        _ = -(Closes.card : ℤ) := by simp
    rw [hO, hC]; ring
  rw [hPorts_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hMatched_sub, hMatched_card]
  have hle : Opens.card ≤ Closes.card := by omega
  omega

-- ============================================================================
-- 3. Strict-First-Minimum Characterization of Ports & Cycle Lemma (`Lemma 4.2`)
-- ============================================================================

/-- **Strict first-minimum characterization of ports:**
In a negative-sum circular word `w`, site `j` is a port (`circMatch w j = j`)
**if and only if** `rot (j + 1) w` hits `circSum w` strictly for the first time at step `N`:
`∀ t < N, circSum w < circWalk (rot (j + 1) w) 0 t`. -/
theorem port_iff_strict_first_min {N : ℕ} [NeZero N] {w : CircWord N} (hneg : circSum w < 0)
    (j : Fin N) :
    circMatch w j = j ↔ ∀ t < N, circSum w < circWalk (rot (j + 1) w) 0 t := by
  -- Reduce to j = N - 1 (so j + 1 = 0) by setting v := rot (j + 1) w!
  set v := rot (j + 1) w
  have hv_neg : circSum v < 0 := by rwa [circSum_rot]
  have hfix_iff : circMatch w j = j ↔ circMatch v (-1 : Fin N) = (-1 : Fin N) := by
    have hrot := circMatch_rot (j + 1) w (-1 : Fin N)
    have hadd : (-1 : Fin N) + (j + 1) = j := by abel
    rw [hadd] at hrot
    constructor
    · intro h; rw [hrot, h]; abel
    · intro h; rw [h] at hrot
      have := congrArg (· + (j + 1)) hrot
      simp only [sub_add_cancel] at this
      calc circMatch w j = (-1 : Fin N) + (j + 1) := this.symm
        _ = j := by abel
  rw [hfix_iff, circMatch_fixed_iff hv_neg (-1 : Fin N)]
  have hsum_eq : circSum w = circSum v := (circSum_rot (j + 1) w).symm
  rw [hsum_eq]
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hm1_val : ((-1 : Fin N) : ℕ) = N - 1 := by
    cases N with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m =>
      change ((-1 : Fin (m + 1)) : ℕ) = m
      by_cases hm : m = 0
      · subst hm; have := (-1 : Fin 1).2; omega
      · simp [Fin.val_neg', Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
  constructor
  · -- (→) If -1 is a port of v, then ∀ t < N, circSum v < circWalk v 0 t
    rintro ⟨hv_last, hno_match⟩ t ht
    by_contra hle
    push Not at hle
    -- Take the LARGEST t₀ < N with circWalk v 0 t₀ ≤ circSum v
    have hne : ((Finset.range N).filter (fun s => circWalk v 0 s ≤ circSum v)).Nonempty :=
      ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hle⟩⟩
    set t₀ := ((Finset.range N).filter (fun s => circWalk v 0 s ≤ circSum v)).max' hne
    have ht₀_mem := Finset.mem_filter.mp (Finset.max'_mem _ hne)
    have ht₀_lt : t₀ < N := Finset.mem_range.mp ht₀_mem.1
    have ht₀_le : circWalk v 0 t₀ ≤ circSum v := ht₀_mem.2
    -- Note circWalk v 0 (N - 1) = circSum v + 1 > circSum v (since v (-1) = false)!
    have hNm1 : circWalk v 0 (N - 1) = circSum v + 1 := by
      have hstep := circWalk_succ v 0 (N - 1)
      have hN_eq : N - 1 + 1 = N := by omega
      have h0m : (0 : Fin N) + finOfNat N (N - 1) = (-1 : Fin N) := by
        rw [zero_add]; ext; simp [finOfNat_val, hm1_val, Nat.mod_eq_of_lt (by omega : N - 1 < N)]
      rw [hN_eq, circWalk_full, h0m, hv_last] at hstep
      have hsf : signVal false = -1 := rfl
      rw [hsf] at hstep; omega
    have ht₀_lt' : t₀ < N - 1 := by
      by_contra hge
      have h1 : t₀ = N - 1 := by omega
      rw [h1, hNm1] at ht₀_le; omega
    -- Therefore circWalk v 0 (t₀ + 1) > circSum v (by maximality of t₀)!
    have ht₀_next : circSum v < circWalk v 0 (t₀ + 1) := by
      by_contra hle'
      push Not at hle'
      have hmem' : t₀ + 1 ∈ (Finset.range N).filter (fun s => circWalk v 0 s ≤ circSum v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle'⟩
      have := Finset.le_max' _ _ hmem'
      omega
    -- Since walk changes by ±1, circWalk v 0 t₀ = circSum v and v ⟨t₀, ht₀_lt⟩ = true!
    have hstep := circWalk_succ v 0 t₀
    have h0t₀ : (0 : Fin N) + finOfNat N t₀ = ⟨t₀, ht₀_lt⟩ := by
      rw [zero_add]; ext; simp [finOfNat_val, Nat.mod_eq_of_lt ht₀_lt]
    rw [h0t₀] at hstep
    have hvt₀ : v ⟨t₀, ht₀_lt⟩ = true := by
      cases h : v ⟨t₀, ht₀_lt⟩
      · rw [h] at hstep; simp [signVal] at hstep; omega
      · rfl
    have ht₀_eq : circWalk v 0 t₀ = circSum v := by
      rw [hvt₀] at hstep; simp [signVal] at hstep; omega
    -- And for all s with t₀ < s < N, circWalk v 0 s > circSum v = circWalk v 0 t₀!
    -- Therefore partnerOpen v ⟨t₀, ht₀_lt⟩ = (-1 : Fin N), contradicting hno_match!
    have hfor : ∀ s, t₀ < s → s < N → circSum v < circWalk v 0 s := by
      intro s hs1 hs2
      by_contra hle'
      push Not at hle'
      have hmem' : s ∈ (Finset.range N).filter (fun s => circWalk v 0 s ≤ circSum v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs2, hle'⟩
      have := Finset.le_max' _ _ hmem'
      omega
    have hd_eq : firstReturnDist v ⟨t₀, ht₀_lt⟩ = N - 1 - t₀ := by
      have hsp := firstReturnDist_spec hv_neg hvt₀
      have hret : circWalk v ⟨t₀, ht₀_lt⟩ (N - 1 - t₀ + 1) = 0 := by
        have hadd := circWalk_add v 0 t₀ (N - 1 - t₀ + 1)
        rw [h0t₀, show t₀ + (N - 1 - t₀ + 1) = N by omega, circWalk_full] at hadd
        omega
      have hle_d : firstReturnDist v ⟨t₀, ht₀_lt⟩ ≤ N - 1 - t₀ := by
        classical
        have hex := exists_firstReturn hv_neg hvt₀
        have hval : firstReturnDist v ⟨t₀, ht₀_lt⟩ = Nat.find hex := by
          unfold firstReturnDist; simp only [hex, dite_true]
        rw [hval]
        exact Nat.find_min' hex ⟨by omega, by omega, hret⟩
      by_contra hne_d
      have hlt_d : firstReturnDist v ⟨t₀, ht₀_lt⟩ < N - 1 - t₀ := by omega
      have hadd := circWalk_add v 0 t₀ (firstReturnDist v ⟨t₀, ht₀_lt⟩ + 1)
      rw [h0t₀, hsp.2.2.1, add_zero] at hadd
      have hgt := hfor (t₀ + (firstReturnDist v ⟨t₀, ht₀_lt⟩ + 1)) (by omega) (by omega)
      omega
    have hpart : partnerOpen v ⟨t₀, ht₀_lt⟩ = (-1 : Fin N) := by
      unfold partnerOpen
      rw [hd_eq]
      ext
      simp only [Fin.val_add, finOfNat_val, hm1_val]
      rw [Nat.mod_eq_of_lt (by omega : N - 1 - t₀ < N), Nat.mod_eq_of_lt (by omega : t₀ + (N - 1 - t₀) < N)]
      omega
    exact hno_match ⟨t₀, ht₀_lt⟩ hvt₀ hpart
  · -- (←) If ∀ t < N, circSum v < circWalk v 0 t, then -1 is a port of v!
    intro hstrict
    have hmin : endsAtMin (circToList v) := by
      intro t ht
      rw [circToList_length] at ht
      rw [wordSum_circToList, ← circWalk_eq_wordSum_take v ht]
      rcases lt_or_eq_of_le ht with hlt | rfl
      · exact (hstrict t hlt).le
      · rw [circWalk_full]
    have hv_last : v (-1 : Fin N) = false := by
      have hstep := circWalk_succ v 0 (N - 1)
      have hN_eq : N - 1 + 1 = N := by omega
      have h0m : (0 : Fin N) + finOfNat N (N - 1) = (-1 : Fin N) := by
        rw [zero_add]; ext; simp [finOfNat_val, hm1_val, Nat.mod_eq_of_lt (by omega : N - 1 < N)]
      rw [hN_eq, circWalk_full, h0m] at hstep
      have hgt := hstrict (N - 1) (by omega)
      cases h : v (-1 : Fin N)
      · rfl
      · rw [h] at hstep; simp [signVal] at hstep; omega
    refine ⟨hv_last, fun i hi heq => ?_⟩
    have hsp := endsAtMin_firstReturn_no_wrap hv_neg hmin hi
    have hval_i : (partnerOpen v i).1 = i.1 + firstReturnDist v i := by
      unfold partnerOpen
      simp only [Fin.val_add, finOfNat_val]
      rw [Nat.mod_eq_of_lt (by omega : firstReturnDist v i < N), Nat.mod_eq_of_lt hsp.1]
    have heq_val : i.1 + firstReturnDist v i = N - 1 := by
      rw [← hval_i, heq, hm1_val]
    have hH_eq := hsp.2.1
    rw [heq_val, show N - 1 + 1 = N by omega, circWalk_full] at hH_eq
    have hgt := hstrict i.1 i.2
    omega

/-- **Cycle Lemma (`§4.1` / `§5.3`):**
For `1 ≤ r ≤ N` with `(N + r) % 2 = 0`:
`N * #{w : CircWord N | circSum w = -r ∧ circMatch w 0 = 0} = r * C(N, (N - r) / 2)`. -/
theorem card_port_at_zero {N r : ℕ} [NeZero N] (hr1 : 1 ≤ r) (hrN : r ≤ N)
    (hpar : (N + r) % 2 = 0) :
    N * ((Finset.univ : Finset (CircWord N)).filter
        (fun w => circSum w = -(r : ℤ) ∧ circMatch w 0 = 0)).card =
      r * Nat.choose N ((N - r) / 2) := by
  classical
  let W := (Finset.univ : Finset (CircWord N)).filter (fun w => circSum w = -(r : ℤ))
  have hW_card : W.card = Nat.choose N ((N - r) / 2) := by
    have hbij : W.card = ((allWords N).filter (fun l => wordSum l = -(r : ℤ))).card := by
      refine Finset.card_bij (fun w _ => circToList w) ?_ ?_ ?_
      · intro w hw
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, mem_allWords_iff] at hw ⊢
        exact ⟨circToList_length w, by rw [wordSum_circToList, hw]⟩
      · intro u _ v _ heq
        funext i
        have hu : u i = (circToList u)[i.1]'(by rw [circToList_length]; exact i.2) := by
          simp [circToList]
        have hv : v i = (circToList v)[i.1]'(by rw [circToList_length]; exact i.2) := by
          simp [circToList]
        rw [hu, hv]; simp [heq]
      · intro l hl
        simp only [Finset.mem_filter, mem_allWords_iff] at hl
        refine ⟨listToCirc l hl.1, ?_, circToList_listToCirc l hl.1⟩
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← wordSum_circToList, circToList_listToCirc, hl.2]
    rw [hbij, card_words_with_neg_sum]
    simp [hrN, hpar]
  -- Double count pairs (w, p) with w ∈ W and circMatch w p = p
  have hlhs :
      ∑ p : Fin N, (W.filter (fun w => circMatch w p = p)).card =
      ∑ w ∈ W, ((Finset.univ : Finset (Fin N)).filter (fun p => circMatch w p = p)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  -- RHS = ∑_{w ∈ W} r = W.card * r
  have hrhs :
      (∑ w ∈ W, ((Finset.univ : Finset (Fin N)).filter (fun p => circMatch w p = p)).card) =
      r * Nat.choose N ((N - r) / 2) := by
    calc ∑ w ∈ W, ((Finset.univ : Finset (Fin N)).filter (fun p => circMatch w p = p)).card
        = ∑ _w ∈ W, r := by
          apply Finset.sum_congr rfl
          intro w hw
          have hsum : circSum w = -(r : ℤ) := (Finset.mem_filter.mp hw).2
          have hneg : circSum w < 0 := by omega
          rw [card_ports_eq hneg, hsum]; omega
      _ = W.card * r := by rw [Finset.sum_const, smul_eq_mul]
      _ = r * Nat.choose N ((N - r) / 2) := by rw [hW_card, mul_comm]
  -- LHS = N * #{w ∈ W | circMatch w 0 = 0} by rotation symmetry
  have hrot_eq : ∀ p : Fin N,
      (W.filter (fun w => circMatch w p = p)).card =
      ((Finset.univ : Finset (CircWord N)).filter
        (fun w => circSum w = -(r : ℤ) ∧ circMatch w 0 = 0)).card := by
    intro p
    refine Finset.card_bij (fun w _ => rot p w) ?_ ?_ ?_
    · intro w hw
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      refine ⟨by rw [circSum_rot, hw.1], ?_⟩
      rw [circMatch_rot, zero_add, hw.2, sub_self]
    · intro u _ v _ heq
      have := congrArg (rot (-p)) heq
      rwa [rot_add, rot_add, neg_add_cancel, rot_zero, rot_zero] at this
    · intro u hu
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      refine ⟨rot (-p) u, ?_, by rw [rot_add, add_neg_cancel, rot_zero]⟩
      refine ⟨by rw [circSum_rot, hu.1], ?_⟩
      rw [circMatch_rot, add_neg_cancel, hu.2, sub_neg_eq_add, zero_add]
  have hlhs_eq :
      (∑ p : Fin N, (W.filter (fun w => circMatch w p = p)).card) =
      N * ((Finset.univ : Finset (CircWord N)).filter
        (fun w => circSum w = -(r : ℤ) ∧ circMatch w 0 = 0)).card := by
    calc ∑ p : Fin N, (W.filter (fun w => circMatch w p = p)).card
        = ∑ _p : Fin N, ((Finset.univ : Finset (CircWord N)).filter
            (fun w => circSum w = -(r : ℤ) ∧ circMatch w 0 = 0)).card :=
          Finset.sum_congr rfl (fun p _ => hrot_eq p)
      _ = N * _ := by simp
  omega

-- ============================================================================
-- 4. Annulus Graph, Through Paths `M`, and Finite Annulus Laws (§2)
-- ============================================================================

/-- The arc-matching involution `α` on `Fin N × Bool` for a pair `(wL, wU)` of circular words. -/
noncomputable def annulusAlpha {N : ℕ} [NeZero N] (wL wU : CircWord N) :
    Equiv.Perm (Fin N × Bool) where
  toFun x := if x.2 then (circMatch wU x.1, true) else (circMatch wL x.1, false)
  invFun x := if x.2 then (circMatch wU x.1, true) else (circMatch wL x.1, false)
  left_inv := fun ⟨i, b⟩ => by
    cases b <;> dsimp only
    · change (circMatch wL (circMatch wL i), false) = (i, false)
      have : (circMatch wL * circMatch wL) i = i := by rw [circMatch_sq_one]; rfl
      exact Prod.ext this rfl
    · change (circMatch wU (circMatch wU i), true) = (i, true)
      have : (circMatch wU * circMatch wU) i = i := by rw [circMatch_sq_one]; rfl
      exact Prod.ext this rfl
  right_inv := fun ⟨i, b⟩ => by
    cases b <;> dsimp only
    · change (circMatch wL (circMatch wL i), false) = (i, false)
      have : (circMatch wL * circMatch wL) i = i := by rw [circMatch_sq_one]; rfl
      exact Prod.ext this rfl
    · change (circMatch wU (circMatch wU i), true) = (i, true)
      have : (circMatch wU * circMatch wU) i = i := by rw [circMatch_sq_one]; rfl
      exact Prod.ext this rfl

lemma annulusAlpha_sq_one {N : ℕ} [NeZero N] (wL wU : CircWord N) :
    annulusAlpha wL wU * annulusAlpha wL wU = 1 := by
  apply Equiv.Perm.ext
  rintro ⟨i, b⟩
  apply Prod.ext
  · cases b <;> dsimp [annulusAlpha]
    · exact congrArg (fun p : Equiv.Perm (Fin N) => p i) (circMatch_sq_one wL)
    · exact congrArg (fun p : Equiv.Perm (Fin N) => p i) (circMatch_sq_one wU)
  · cases b <;> rfl

/-- The set of lower ports `(i, false)` that are endpoints of **through paths**
(joining the lower boundary to the upper boundary). -/
noncomputable def throughLowerPorts {N : ℕ} [NeZero N] (wL wU : CircWord N) :
    Finset (Fin N × Bool) := by
  classical
  exact ((Finset.univ : Finset (Fin N × Bool)).filter
    (fun x => x.2 = false ∧ annulusAlpha wL wU x = x)).filter
    (fun x => (portPartner (annulusAlpha wL wU) (siteFlip (Fin N)) x).2 = true)

/-- The number `M(wL, wU)` of **through paths** in the annulus `(wL, wU)`. -/
noncomputable def throughPaths {N : ℕ} [NeZero N] (wL wU : CircWord N) : ℕ :=
  (throughLowerPorts wL wU).card

/-- **Through-path bounds and parity (`Eq. (2.1)`):**
For any two negative-sum circular words `(wL, wU)` of length `N ≥ 1` with `r` lower ports
and `s` upper ports:
`M ≤ r`, `M ≤ s`, and `M % 2 = r % 2 = s % 2 = N % 2`. -/
theorem throughPaths_bounds_and_parity {N : ℕ} [NeZero N] {wL wU : CircWord N}
    (hL : circSum wL < 0) (hU : circSum wU < 0) :
    let r := (-circSum wL).toNat
    let s := (-circSum wU).toNat
    throughPaths wL wU ≤ r ∧
    throughPaths wL wU ≤ s ∧
    throughPaths wL wU % 2 = r % 2 ∧
    throughPaths wL wU % 2 = s % 2 ∧
    r % 2 = N % 2 := by
  classical
  have hmain := through_paths_bounds_and_parity (annulusAlpha wL wU) (annulusAlpha_sq_one wL wU)
  dsimp only at hmain
  have hlower_card :
      ((Finset.univ : Finset (Fin N × Bool)).filter
        (fun x => x.2 = false ∧ annulusAlpha wL wU x = x)).card = (-circSum wL).toNat := by
    rw [← card_ports_eq hL]
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases x with ⟨i, b⟩
      dsimp only at hx
      have hb := hx.1; subst hb
      have := congrArg Prod.fst hx.2
      simpa [annulusAlpha] using this
    · intro x hx y hy heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact Prod.ext heq (hx.1.trans hy.1.symm)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨(i, false), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Prod.ext hi rfl
  have hupper_card :
      ((Finset.univ : Finset (Fin N × Bool)).filter
        (fun x => x.2 = true ∧ annulusAlpha wL wU x = x)).card = (-circSum wU).toNat := by
    rw [← card_ports_eq hU]
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases x with ⟨i, b⟩
      dsimp only at hx
      have hb := hx.1; subst hb
      have := congrArg Prod.fst hx.2
      simpa [annulusAlpha] using this
    · intro x hx y hy heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact Prod.ext heq (hx.1.trans hy.1.symm)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨(i, true), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Prod.ext hi rfl
  have hparN : (-circSum wL).toNat % 2 = N % 2 := by
    have hsum := wordSum_eq_two_mul_countTrue_sub (circToList wL)
    rw [wordSum_circToList, circToList_length] at hsum
    omega
  change throughPaths wL wU ≤ (-circSum wL).toNat ∧
    throughPaths wL wU ≤ (-circSum wU).toNat ∧
    throughPaths wL wU % 2 = (-circSum wL).toNat % 2 ∧
    throughPaths wL wU % 2 = (-circSum wU).toNat % 2 ∧
    (-circSum wL).toNat % 2 = N % 2
  unfold throughPaths throughLowerPorts
  rw [← hlower_card, ← hupper_card]
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2, by rw [hlower_card]; exact hparN⟩

/-- Simultaneous cyclic rotation `(rot k wL, rot k wU)` conjugates `annulusAlpha` and preserves
`throughPaths`. -/
lemma throughPaths_rot {N : ℕ} [NeZero N] (k : Fin N) (wL wU : CircWord N) :
    throughPaths (rot k wL) (rot k wU) = throughPaths wL wU := by
  classical
  -- Conjugation permutation σ (i, b) = (i - k, b)
  let σ : Equiv.Perm (Fin N × Bool) := Equiv.prodCongr (Equiv.subRight k) (Equiv.refl Bool)
  have hconj_α : annulusAlpha (rot k wL) (rot k wU) = σ * annulusAlpha wL wU * σ⁻¹ := by
    ext ⟨i, b⟩ <;> cases b <;> simp [σ, annulusAlpha, circMatch_rot]
  have hconj_β : siteFlip (Fin N) = σ * siteFlip (Fin N) * σ⁻¹ := by
    ext ⟨i, b⟩ <;> cases b <;> simp [σ, siteFlip]
  set g := annulusAlpha wL wU * siteFlip (Fin N)
  set g' := annulusAlpha (rot k wL) (rot k wU) * siteFlip (Fin N)
  have hconj_g : g' = σ * g * σ⁻¹ := by
    simp only [g', g, hconj_α]
    conv_lhs => rw [hconj_β]
    group
  have hconj_pow : ∀ n : ℕ, g' ^ n = σ * g ^ n * σ⁻¹ := by
    intro n; rw [hconj_g, conj_pow]
  have hper_eq : ∀ x, minPeriod g' (σ x) = minPeriod g x := by
    intro x
    have heq_iff : ∀ n : ℕ, (g' ^ n) (σ x) = σ x ↔ (g ^ n) x = x := by
      intro n
      rw [hconj_pow]
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      exact σ.injective.eq_iff
    apply le_antisymm
    · exact minPeriod_minimal g' (σ x) (minPeriod_pos g x) ((heq_iff _).mpr (pow_minPeriod g x))
    · exact minPeriod_minimal g x (minPeriod_pos g' (σ x)) ((heq_iff _).mp (pow_minPeriod g' (σ x)))
  have hpartner : ∀ x, portPartner (annulusAlpha (rot k wL) (rot k wU)) (siteFlip (Fin N)) (σ x) =
      σ (portPartner (annulusAlpha wL wU) (siteFlip (Fin N)) x) := by
    intro x
    unfold portPartner
    change (g' ^ (minPeriod g' (σ x) / 2)) (σ x) = σ ((g ^ (minPeriod g x / 2)) x)
    rw [hper_eq, hconj_pow]
    simp
  unfold throughPaths throughLowerPorts
  refine Finset.card_bij (fun x _ => σ⁻¹ x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hσinv : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
    have hsnd : (σ⁻¹ x).2 = x.2 := rfl
    refine ⟨⟨by rw [hsnd, hx.1.1], ?_⟩, ?_⟩
    · have h1 := hx.1.2
      rw [hconj_α] at h1
      simp only [Equiv.Perm.mul_apply] at h1
      exact σ.injective (h1.trans hσinv.symm)
    · have hp := hpartner (σ⁻¹ x)
      rw [hσinv] at hp
      have h2 := hx.2
      rw [hp] at h2
      exact h2
  · intro x _ y _ heq; exact σ⁻¹.injective heq
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨σ y, ?_, σ.symm_apply_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨hy.1.1, ?_⟩, ?_⟩
    · rw [hconj_α]; simp [hy.1.2]
    · rw [hpartner y]; exact hy.2

-- ============================================================================
-- 5. Unnormalized Counts `F_j`, `S_{j,ε}`, Expectation `E_{N,r}`, Measure `ν_{X,r}`, `D_{j,r}`
-- ============================================================================

/-- Finite set of all negative-sum circular word pairs of length `N`. -/
def negPairs (N : ℕ) : Finset (CircWord N × CircWord N) :=
  (Finset.univ : Finset (CircWord N × CircWord N)).filter
    (fun p => circSum p.1 < 0 ∧ circSum p.2 < 0)

/-- Finite set of negative-sum pairs with lower sum `-r` (`r` lower ports). -/
def negPairsWithR (N r : ℕ) : Finset (CircWord N × CircWord N) :=
  (Finset.univ : Finset (CircWord N × CircWord N)).filter
    (fun p => circSum p.1 = -(r : ℤ) ∧ circSum p.2 < 0)

/-- Exact unnormalized generating count `F_j(N, y)` (`Eq. (2.2)`):
`F_j(N, y) = 4⁻¹^N * ∑_{(wL, wU) neg} y^r * C(M, j)`. -/
noncomputable def annulusF (j N : ℕ) (y : ℝ) : ℝ :=
  if hN : N = 0 then 0
  else
    haveI : NeZero N := ⟨hN⟩
    (4 : ℝ)⁻¹ ^ N *
      ∑ p ∈ negPairs N,
        y ^ (-circSum p.1).toNat * (Nat.choose (throughPaths p.1 p.2) j : ℝ)

/-- Parity-filtered sum `S_{j, ε}(X, y) = ∑_{1 ≤ N ≤ X, N ≡ ε (2)} F_j(N, y)`. -/
noncomputable def annulusS (j ε X : ℕ) (y : ℝ) : ℝ :=
  ∑ N ∈ Finset.Icc 1 X, if N % 2 = ε % 2 then annulusF j N y else 0

/-- Expectation `E_{N, r}[C(M, j)]` under `ℙ_{N, r}` (`0` if `negPairsWithR N r` is empty). -/
noncomputable def annulusE (N r j : ℕ) : ℝ :=
  if hN : N = 0 then 0
  else
    haveI : NeZero N := ⟨hN⟩
    if (negPairsWithR N r).card = 0 then 0
    else
      ((negPairsWithR N r).card : ℝ)⁻¹ *
        ∑ p ∈ negPairsWithR N r, (Nat.choose (throughPaths p.1 p.2) j : ℝ)

/-- Finite measure `ν_{X, r}` of a threshold event `{M < m}` (`Eq. (2.3)` / `(10)`):
`ν_{X, r}(M < m) = (√X)⁻¹ * ∑_{1 ≤ N ≤ X} 4⁻¹^N * #{(wL, wU) ∈ negPairsWithR N r | M < m}`. -/
noncomputable def annulusNuLt (X r m : ℕ) : ℝ :=
  (Real.sqrt (X : ℝ))⁻¹ *
    ∑ N ∈ Finset.Icc 1 X,
      if hN : N = 0 then 0
      else
        haveI : NeZero N := ⟨hN⟩
        (4 : ℝ)⁻¹ ^ N *
          (((negPairsWithR N r).filter (fun p => throughPaths p.1 p.2 < m)).card : ℝ)

/-- Total `j`-tuple mass `D_{j, r}(X) = ∫ C(M, j) dν_{X, r}` (`Eq. (6.1)`). -/
noncomputable def annulusD (j r X : ℕ) : ℝ :=
  (Real.sqrt (X : ℝ))⁻¹ *
    ∑ N ∈ Finset.Icc 1 X,
      if N % 2 = r % 2 then uN N * pN N r * annulusE N r j else 0

lemma card_negPairsWithR_eq (N r : ℕ) (_hr : 1 ≤ r) :
    (4 : ℝ)⁻¹ ^ N * ((negPairsWithR N r).card : ℝ) = uN N * pN N r := by
  have hprod : negPairsWithR N r =
      ((Finset.univ : Finset (CircWord N)).filter (fun w => circSum w = -(r : ℤ))) ×ˢ
      ((Finset.univ : Finset (CircWord N)).filter (fun w => circSum w < 0)) := by
    ext ⟨wL, wU⟩
    simp [negPairsWithR]
  rw [hprod, Finset.card_product, Nat.cast_mul]
  have h4 : (4 : ℝ)⁻¹ ^ N = (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ N := by
    rw [← mul_pow]; norm_num
  rw [h4]
  have hL : (2 : ℝ)⁻¹ ^ N *
      (((Finset.univ : Finset (CircWord N)).filter (fun w => circSum w = -(r : ℤ))).card : ℝ) =
      pN N r := by
    rw [← prob_words_with_neg_sum N r]
    congr 2
    refine Finset.card_bij (fun w _ => circToList w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_allWords_iff] at hw ⊢
      exact ⟨circToList_length w, by rw [wordSum_circToList, hw]⟩
    · intro u _ v _ heq
      funext i
      have hu : u i = (circToList u)[i.1]'(by rw [circToList_length]; exact i.2) := by simp [circToList]
      have hv : v i = (circToList v)[i.1]'(by rw [circToList_length]; exact i.2) := by simp [circToList]
      rw [hu, hv]; simp [heq]
    · intro l hl
      simp only [Finset.mem_filter, mem_allWords_iff] at hl
      refine ⟨listToCirc l hl.1, ?_, circToList_listToCirc l hl.1⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← wordSum_circToList, circToList_listToCirc, hl.2]
  have hU : (2 : ℝ)⁻¹ ^ N *
      (((Finset.univ : Finset (CircWord N)).filter (fun w => circSum w < 0)).card : ℝ) =
      uN N := by
    rw [← prob_words_neg_sum N]
    congr 2
    refine Finset.card_bij (fun w _ => circToList w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_allWords_iff] at hw ⊢
      exact ⟨circToList_length w, by rw [wordSum_circToList]; exact hw⟩
    · intro u _ v _ heq
      funext i
      have hu : u i = (circToList u)[i.1]'(by rw [circToList_length]; exact i.2) := by simp [circToList]
      have hv : v i = (circToList v)[i.1]'(by rw [circToList_length]; exact i.2) := by simp [circToList]
      rw [hu, hv]; simp [heq]
    · intro l hl
      simp only [Finset.mem_filter, mem_allWords_iff] at hl
      refine ⟨listToCirc l hl.1, ?_, circToList_listToCirc l hl.1⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← wordSum_circToList, circToList_listToCirc]; exact hl.2
  calc (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ N *
        ((((Finset.univ : Finset (CircWord N)).filter (fun w => circSum w = -(r : ℤ))).card : ℝ) *
         (((Finset.univ : Finset (CircWord N)).filter (fun w => circSum w < 0)).card : ℝ))
      = ((2 : ℝ)⁻¹ ^ N *
          (((Finset.univ : Finset (CircWord N)).filter (fun w => circSum w < 0)).card : ℝ)) *
        ((2 : ℝ)⁻¹ ^ N *
          (((Finset.univ : Finset (CircWord N)).filter (fun w => circSum w = -(r : ℤ))).card : ℝ)) := by ring
    _ = uN N * pN N r := by rw [hU, hL]

/-- **Exact decomposition of `F_j(N, y)` (`Eq. (2.2)`):**
For every `N ≥ 1`, `annulusF j N y = ∑ r ∈ Finset.Icc 1 N, y^r * (uN N * pN N r * annulusE N r j)`. -/
theorem annulusF_eq_sum_r (j : ℕ) {N : ℕ} (hN : 1 ≤ N) (y : ℝ) :
    annulusF j N y =
      ∑ r ∈ Finset.Icc 1 N, y ^ r * (uN N * pN N r * annulusE N r j) := by
  have hN0 : N ≠ 0 := by omega
  have : NeZero N := ⟨hN0⟩
  unfold annulusF
  simp only [hN0, dite_false]
  -- Partition `negPairs N` by `r = (-circSum p.1).toNat ∈ Finset.Icc 1 N`
  have hmaps : ∀ p ∈ negPairs N, (-circSum p.1).toNat ∈ Finset.Icc 1 N := by
    intro p hp
    simp only [negPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Finset.mem_Icc]
    have hge : -(N : ℤ) ≤ circSum p.1 := by
      have h := wordSum_eq_two_mul_countTrue_sub (circToList p.1)
      rw [wordSum_circToList, circToList_length] at h; omega
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hfib : (negPairs N).filter (fun p => (-circSum p.1).toNat = r) = negPairsWithR N r := by
    ext p
    simp only [negPairs, negPairsWithR, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, hr_eq⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h2⟩, by omega⟩
  rw [hfib]
  have hsum_eq :
      ∑ p ∈ negPairsWithR N r, y ^ (-circSum p.1).toNat * (Nat.choose (throughPaths p.1 p.2) j : ℝ) =
      y ^ r * ∑ p ∈ negPairsWithR N r, (Nat.choose (throughPaths p.1 p.2) j : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have h1 : circSum p.1 = -(r : ℤ) := (Finset.mem_filter.mp hp).2.1
    rw [h1]; congr 2; omega
  rw [hsum_eq]
  have hmass := card_negPairsWithR_eq N r hr1
  unfold annulusE
  simp only [hN0, dite_false]
  by_cases hcard0 : (negPairsWithR N r).card = 0
  · simp only [hcard0, ite_true, mul_zero]
    have hempty : negPairsWithR N r = ∅ := Finset.card_eq_zero.mp hcard0
    simp [hempty]
  · simp only [hcard0, ite_false]
    have hne : ((negPairsWithR N r).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard0
    rw [← hmass]
    field_simp

/-- **Exact generating-function bridge `(6.2)`:**
For `X ≥ 1` and `y ∈ (0, 1)`,
`(√X)⁻¹ * S_{j, ε}(X, y) = ∑' r, if r ≥ 1 ∧ r % 2 = ε % 2 then y^r * D_{j, r}(X) else 0`. -/
theorem annulusS_eq_tsum_D (j ε : ℕ) {X : ℕ} (_hX : 1 ≤ X) {y : ℝ} :
    (Real.sqrt (X : ℝ))⁻¹ * annulusS j ε X y =
      ∑' r : ℕ, if 1 ≤ r ∧ r % 2 = ε % 2 then y ^ r * annulusD j r X else 0 := by
  -- Both sides are finite sums over r ∈ Finset.Icc 1 X since D_{j, r}(X) = 0 for r > X!
  have hD_zero : ∀ r : ℕ, X < r → annulusD j r X = 0 := by
    intro r hr
    unfold annulusD
    have h0 : ∑ N ∈ Finset.Icc 1 X, (if N % 2 = r % 2 then uN N * pN N r * annulusE N r j else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro N hN
      have hNX : N ≤ X := (Finset.mem_Icc.mp hN).2
      have hp0 : pN N r = 0 := by unfold pN; simp [show ¬ r ≤ N by omega]
      simp [hp0]
    rw [h0, mul_zero]
  rw [tsum_eq_sum (s := Finset.Icc 1 X)]
  · unfold annulusS annulusD
    -- Expand annulusF using annulusF_eq_sum_r and swap sums
    have h1 :
        ∑ N ∈ Finset.Icc 1 X, (if N % 2 = ε % 2 then annulusF j N y else 0) =
        ∑ N ∈ Finset.Icc 1 X, ∑ r ∈ Finset.Icc 1 X,
          if N % 2 = ε % 2 ∧ r % 2 = ε % 2 then y ^ r * (uN N * pN N r * annulusE N r j) else 0 := by
      apply Finset.sum_congr rfl
      intro N hN
      have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hN).1
      have hNX : N ≤ X := (Finset.mem_Icc.mp hN).2
      by_cases hp : N % 2 = ε % 2
      · simp only [hp, ite_true, true_and]
        rw [annulusF_eq_sum_r j hN1 y]
        rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hNX)]
        · apply Finset.sum_congr rfl
          intro r hr
          by_cases hpr : r % 2 = ε % 2
          · simp [hpr]
          · simp only [hpr, ite_false]
            have hp0 : pN N r = 0 := by unfold pN; simp [show (N + r) % 2 ≠ 0 by omega]
            simp [hp0]
        · intro r hr hrnot
          simp only [Finset.mem_Icc] at hr hrnot
          have hgt : N < r := by omega
          have hp0 : pN N r = 0 := by unfold pN; simp [show ¬ r ≤ N by omega]
          simp [hp0]
      · simp [hp]
    rw [h1, Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    by_cases hpr : r % 2 = ε % 2
    · simp only [hr1, hpr, and_self, ite_true, and_true]
      rw [← mul_assoc, mul_comm (y ^ r), mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro N _
      by_cases hpN : N % 2 = ε % 2
      · simp [hpN]
      · simp [hpN]
    · simp only [hr1, hpr, and_false, ite_false, Finset.sum_const_zero, mul_zero]
  · intro r hr
    by_cases hr1 : 1 ≤ r
    · have hgt : X < r := by simp only [Finset.mem_Icc] at hr; omega
      simp [hD_zero r hgt]
    · simp [hr1]

/-- Uniform domination bound for `D_{j, r}(X)` (`Eq. (6.3)` / `Limits.lean` `hD_dom`):
`0 ≤ D_{j, r}(X) ≤ r ^ j` for all `X ≥ 1, r ≥ 1`. -/
theorem annulusD_nonneg_and_le_pow (j : ℕ) {r X : ℕ} (hr : 1 ≤ r) (hX : 1 ≤ X) :
    0 ≤ annulusD j r X ∧ annulusD j r X ≤ (r : ℝ) ^ j := by
  have hE_bounds : ∀ N : ℕ, 0 ≤ annulusE N r j ∧ annulusE N r j ≤ (r : ℝ) ^ j := by
    intro N
    unfold annulusE
    split_ifs with hN0 hcard0
    · exact ⟨le_rfl, by positivity⟩
    · exact ⟨le_rfl, by positivity⟩
    · have : NeZero N := ⟨hN0⟩
      constructor
      · exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))
      · have hle : ∀ p ∈ negPairsWithR N r,
            (Nat.choose (throughPaths p.1 p.2) j : ℝ) ≤ (r : ℝ) ^ j := by
          intro p hp
          have hp' := (Finset.mem_filter.mp hp).2
          have hL : circSum p.1 < 0 := by omega
          have hM_le_r : throughPaths p.1 p.2 ≤ r := by
            have h := (throughPaths_bounds_and_parity hL hp'.2).1
            simpa [hp'.1] using h
          have hch_nat : Nat.choose (throughPaths p.1 p.2) j ≤ (throughPaths p.1 p.2) ^ j := by
            rw [Nat.choose_eq_descFactorial_div_factorial]
            exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow _ _)
          have hch : Nat.choose (throughPaths p.1 p.2) j ≤ r ^ j :=
            hch_nat.trans (Nat.pow_le_pow_left hM_le_r j)
          exact_mod_cast hch
        calc ((negPairsWithR N r).card : ℝ)⁻¹ *
              ∑ p ∈ negPairsWithR N r, (Nat.choose (throughPaths p.1 p.2) j : ℝ)
            ≤ ((negPairsWithR N r).card : ℝ)⁻¹ *
              ∑ _p ∈ negPairsWithR N r, (r : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hle) (by positivity)
          _ = ((negPairsWithR N r).card : ℝ)⁻¹ * (((negPairsWithR N r).card : ℝ) * (r : ℝ) ^ j) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (r : ℝ) ^ j := by
              have hne : ((negPairsWithR N r).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard0
              field_simp
  constructor
  · unfold annulusD
    refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun N _ => ?_))
    split_ifs
    · exact mul_nonneg (mul_nonneg (uN_nonneg N) (pN_nonneg N r)) (hE_bounds N).1
    · exact le_rfl
  · calc annulusD j r X
        ≤ (Real.sqrt (X : ℝ))⁻¹ *
            ∑ N ∈ Finset.Icc 1 X, if N % 2 = r % 2 then uN N * pN N r * (r : ℝ) ^ j else 0 := by
          unfold annulusD
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun N _ => ?_)) (by positivity)
          split_ifs
          · exact mul_le_mul_of_nonneg_left (hE_bounds N).2 (mul_nonneg (uN_nonneg N) (pN_nonneg N r))
          · exact le_rfl
      _ = ZN X r * (r : ℝ) ^ j := by
          unfold ZN
          rw [mul_assoc, Finset.sum_mul]
          congr 1; apply Finset.sum_congr rfl; intro N _
          split_ifs <;> ring
      _ ≤ 1 * (r : ℝ) ^ j := mul_le_mul_of_nonneg_right (ZN_le_one hX r) (by positivity)
      _ = (r : ℝ) ^ j := one_mul _

/-- **Lower bound bridge `(6.4)` from `ν_{X, r}(M < m)` to `D_{j, r}(X)`:**
`C(m, j) * (Z_{X, r} - ν_{X, r}(M < m)) ≤ D_{j, r}(X)`. -/
theorem annulusD_ge_choose_mul_sub_nu (j m : ℕ) {r X : ℕ} (hr : 1 ≤ r) (_hX : 1 ≤ X) :
    (Nat.choose m j : ℝ) * (ZN X r - annulusNuLt X r m) ≤ annulusD j r X := by
  unfold ZN annulusNuLt annulusD
  rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc, mul_comm (Nat.choose m j : ℝ),
    mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun N hN => ?_)) (by positivity)
  have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hN).1
  have hN0 : N ≠ 0 := by omega
  have : NeZero N := ⟨hN0⟩
  simp only [hN0, dite_false]
  by_cases hp : N % 2 = r % 2
  · simp only [hp, ite_true]
    rw [← card_negPairsWithR_eq N r hr]
    by_cases hcard0 : (negPairsWithR N r).card = 0
    · have hempty : negPairsWithR N r = ∅ := Finset.card_eq_zero.mp hcard0
      simp [hempty, annulusE, hN0]
    · unfold annulusE
      simp only [hN0, dite_false, hcard0, ite_false]
      have hne : ((negPairsWithR N r).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard0
      -- LHS = C(m, j) * 4^{-N} * (#{negPairsWithR} - #{M < m}) = 4^{-N} * C(m, j) * #{M ≥ m}
      -- RHS = 4^{-N} * ∑_{negPairsWithR} C(M, j)
      have hsub :
          ((negPairsWithR N r).card : ℝ) -
            (((negPairsWithR N r).filter (fun p => throughPaths p.1 p.2 < m)).card : ℝ) =
          (((negPairsWithR N r).filter (fun p => m ≤ throughPaths p.1 p.2)).card : ℝ) := by
        have hdisj : Disjoint ((negPairsWithR N r).filter (fun p => throughPaths p.1 p.2 < m))
            ((negPairsWithR N r).filter (fun p => m ≤ throughPaths p.1 p.2)) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_filter] at h1 h2; omega
        have hun : (negPairsWithR N r).filter (fun p => throughPaths p.1 p.2 < m) ∪
            (negPairsWithR N r).filter (fun p => m ≤ throughPaths p.1 p.2) = negPairsWithR N r := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter]
          by_cases h : throughPaths p.1 p.2 < m
          · simp [h]
          · have hge : m ≤ throughPaths p.1 p.2 := by omega
            simp [h, hge]
        have hnat : ((negPairsWithR N r).filter (fun p => throughPaths p.1 p.2 < m)).card +
            ((negPairsWithR N r).filter (fun p => m ≤ throughPaths p.1 p.2)).card =
            (negPairsWithR N r).card := by
          rw [← Finset.card_union_of_disjoint hdisj, hun]
        have hR : (((negPairsWithR N r).filter (fun p => throughPaths p.1 p.2 < m)).card : ℝ) +
            (((negPairsWithR N r).filter (fun p => m ≤ throughPaths p.1 p.2)).card : ℝ) =
            ((negPairsWithR N r).card : ℝ) := by exact_mod_cast hnat
        linarith
      have hrhs_eq :
          (4 : ℝ)⁻¹ ^ N * ((negPairsWithR N r).card : ℝ) *
            (((negPairsWithR N r).card : ℝ)⁻¹ *
              ∑ p ∈ negPairsWithR N r, (Nat.choose (throughPaths p.1 p.2) j : ℝ)) =
          (4 : ℝ)⁻¹ ^ N * ∑ p ∈ negPairsWithR N r, (Nat.choose (throughPaths p.1 p.2) j : ℝ) := by
        field_simp
      rw [hrhs_eq]
      have hlhs_eq :
          (Nat.choose m j : ℝ) *
            ((4 : ℝ)⁻¹ ^ N * ((negPairsWithR N r).card : ℝ) -
             (4 : ℝ)⁻¹ ^ N * (((negPairsWithR N r).filter (fun p => throughPaths p.1 p.2 < m)).card : ℝ)) =
          (4 : ℝ)⁻¹ ^ N *
            (((negPairsWithR N r).filter (fun p => m ≤ throughPaths p.1 p.2)).card : ℝ) *
            (Nat.choose m j : ℝ) := by
        rw [← hsub]; ring
      rw [hlhs_eq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (((negPairsWithR N r).filter (fun p => m ≤ throughPaths p.1 p.2)).card : ℝ) * (Nat.choose m j : ℝ)
          = ∑ _p ∈ (negPairsWithR N r).filter (fun p => m ≤ throughPaths p.1 p.2), (Nat.choose m j : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ (negPairsWithR N r).filter (fun p => m ≤ throughPaths p.1 p.2),
              (Nat.choose (throughPaths p.1 p.2) j : ℝ) := by
            refine Finset.sum_le_sum (fun p hp => ?_)
            exact Nat.cast_le.mpr (Nat.choose_le_choose j (Finset.mem_filter.mp hp).2)
        _ ≤ ∑ p ∈ negPairsWithR N r, (Nat.choose (throughPaths p.1 p.2) j : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  · -- Wrong parity: negPairsWithR N r is empty!
    simp only [hp, ite_false]
    have hempty : negPairsWithR N r = ∅ := by
      ext ⟨wL, wU⟩
      simp only [negPairsWithR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hsum, _⟩
      have h := wordSum_eq_two_mul_countTrue_sub (circToList wL)
      rw [wordSum_circToList, circToList_length, hsum] at h
      omega
    simp [hempty]

end InfiniteNoodle

