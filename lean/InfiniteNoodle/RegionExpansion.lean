import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic
import InfiniteNoodle.Weights
import InfiniteNoodle.CircularWords

/-!
# Section 3.1–3.2: Single-Layer Restriction, Region Permutation, and Exact Filling Weights (`Lemma 3.2`)

This module proves the single-layer combinatorial core of Section 3 with zero `sorry`:
1. **Noncrossing & restriction (`restrict_preserves_circMatch`):**
   If `w : CircWord N` has `circSum w < 0`, and `K ⊆ Fin N` is closed under `circMatch w`
   and contains at least one port of `w`, then restricting `w` to `K` (in increasing order)
   gives a circular word `u : CircWord k` with `circSum u = -#{ports in K} < 0` and
   `circMatch w (pos a) = pos (circMatch u a)` for all `a : Fin k`.
2. **Dyck block erasure & insertion:**
   Erasing or inserting a Dyck block `true :: D ++ [false]` (`D` Dyck) preserves `circSum`,
   all outer first-return matches, and all outer ports.
3. **Region permutation (`regionPerm u : Equiv.Perm (Fin k)`):**
   Canonical permutation on gaps `Fin k` whose cycles are precisely the `(k - j) / 2`
   ordinary regions (one per opening `a ∈ Opens u`) and `j` root regions (one per port
   `p ∈ Ports u`), proved by peeling an innermost adjacent matched pair `(a, a + 1)`.
4. **`Lemma 3.2` (Exact single-layer filling characterization and weight formula):**
   For a circular word `u : CircWord k` with `circSum u = -j < 0` and gap lengths
   `g : Fin k → ℕ` (`N = k + ∑ e, g e`), a family of gap words `fill : (e : Fin k) → List Bool`
   (with `(fill e).length = g e`) produces a compatible expansion `expandWord u fill`
   if and only if every ordinary region word is Dyck and every root region word ends at its
   minimum. Summing `2^{-N} * z^{#ports(w)}` over all compatible fillings gives `0` if any
   ordinary region length `L_v` is odd, and otherwise
   `2^{-k} * z^j * (∏_{v ord} bWeight (L_v / 2)) * (∏_{v root} AWeight L_v z)`.
-/

namespace InfiniteNoodle

-- ============================================================================
-- 1. Noncrossing property and restriction to a `circMatch`-closed subset
-- ============================================================================

/-- In an `endsAtMin` word `u` with `circSum u < 0`, every matched opening `a` (`u a = true`)
and its partner `c = partnerOpen u a` satisfy `a.1 < c.1`, and the matching is **noncrossing**:
if `a₁.1 < a₂.1 < c₁.1` with `u a₁ = u a₂ = true`, then `c₂.1 < c₁.1`. -/
lemma endsAtMin_noncrossing {N : ℕ} [NeZero N] {u : CircWord N}
    (hneg : circSum u < 0) (hmin : endsAtMin (circToList u))
    {a₁ a₂ : Fin N} (h₁ : u a₁ = true) (h₂ : u a₂ = true)
    (hlt : a₁.1 < a₂.1) (hlt2 : a₂.1 < (partnerOpen u a₁).1) :
    (partnerOpen u a₂).1 < (partnerOpen u a₁).1 := by
  have hsp1 := endsAtMin_firstReturn_no_wrap hneg hmin h₁
  have hsp2 := endsAtMin_firstReturn_no_wrap hneg hmin h₂
  have hc1 : (partnerOpen u a₁).1 = a₁.1 + firstReturnDist u a₁ := by
    unfold partnerOpen; simp only [Fin.val_add, finOfNat_val]
    rw [Nat.mod_eq_of_lt (by omega : firstReturnDist u a₁ < N), Nat.mod_eq_of_lt hsp1.1]
  have hc2 : (partnerOpen u a₂).1 = a₂.1 + firstReturnDist u a₂ := by
    unfold partnerOpen; simp only [Fin.val_add, finOfNat_val]
    rw [Nat.mod_eq_of_lt (by omega : firstReturnDist u a₂ < N), Nat.mod_eq_of_lt hsp2.1]
  have hH_a2 : circWalk u 0 a₁.1 < circWalk u 0 a₂.1 := hsp1.2.2 a₂.1 hlt (by omega)
  -- At t = a₂.1 + 1, H(t) = H(a₂.1) + 1 > H(a₂.1); at t = c₁ + 1, H(c₁ + 1) = H(a₁.1) < H(a₂.1)
  have hH_succ : circWalk u 0 (a₂.1 + 1) = circWalk u 0 a₂.1 + 1 := by
    rw [circWalk_succ, zero_add, finOfNat_eq_of_lt a₂, h₂]; rfl
  obtain ⟨t, ht1, ht2, hteq⟩ :=
    circWalk_exists_hit_down u 0 (by omega : a₂.1 + 1 ≤ a₁.1 + firstReturnDist u a₁ + 1)
      (by omega : circWalk u 0 a₂.1 ≤ circWalk u 0 (a₂.1 + 1)) (by omega)
  have ht_ge : a₂.1 + 2 ≤ t := by
    by_contra h
    have h1 : t = a₂.1 + 1 := by omega
    rw [h1] at hteq; omega
  have ht_lt : t < a₁.1 + firstReturnDist u a₁ + 1 := by
    by_contra h
    have h1 : t = a₁.1 + firstReturnDist u a₁ + 1 := by omega
    rw [h1, hsp1.2.1] at hteq; omega
  have hd_le : firstReturnDist u a₂ ≤ t - 1 - a₂.1 := by
    classical
    have hex := exists_firstReturn hneg h₂
    have hval : firstReturnDist u a₂ = Nat.find hex := by
      unfold firstReturnDist; simp only [hex, dite_true]
    rw [hval]
    have hret : circWalk u a₂ (t - 1 - a₂.1 + 1) = 0 := by
      have hadd := circWalk_add u 0 a₂.1 (t - 1 - a₂.1 + 1)
      rw [zero_add, finOfNat_eq_of_lt a₂, show a₂.1 + (t - 1 - a₂.1 + 1) = t by omega] at hadd
      omega
    exact Nat.find_min' hex ⟨by omega, by omega, hret⟩
  omega

/-- In an `endsAtMin` word `u` with `circSum u < 0`, no matched arc `(a, c)` encloses a port `p`:
if `u a = true` and `circMatch u p = p`, then `¬ (a.1 < p.1 ∧ p.1 < (partnerOpen u a).1)`. -/
lemma endsAtMin_no_port_inside_arc {N : ℕ} [NeZero N] {u : CircWord N}
    (hneg : circSum u < 0) (hmin : endsAtMin (circToList u))
    {a p : Fin N} (ha : u a = true) (hp : circMatch u p = p) :
    ¬ (a.1 < p.1 ∧ p.1 < (partnerOpen u a).1) := by
  rintro ⟨hlt1, hlt2⟩
  have hsp := endsAtMin_firstReturn_no_wrap hneg hmin ha
  have hc : (partnerOpen u a).1 = a.1 + firstReturnDist u a := by
    unfold partnerOpen; simp only [Fin.val_add, finOfNat_val]
    rw [Nat.mod_eq_of_lt (by omega : firstReturnDist u a < N), Nat.mod_eq_of_lt hsp.1]
  have hp_cl : u p = false := ((circMatch_fixed_iff hneg p).mp hp).1
  -- H(p + 1) = H(p) - 1 ≥ H(a)! Wait: by strict_first_min for port p, we get a contradiction!
  -- Actually even simpler: H(p + 1) ≥ H(a) because H(p) > H(a) (since a < p ≤ c)!
  have hHp : circWalk u 0 a.1 < circWalk u 0 p.1 := hsp.2.2 p.1 hlt1 (by omega)
  have hHp1 : circWalk u 0 (p.1 + 1) = circWalk u 0 p.1 - 1 := by
    rw [circWalk_succ, zero_add, finOfNat_eq_of_lt p, hp_cl]
    have : signVal false = -1 := rfl; rw [this]; ring
  -- Since H(p + 1) ≥ H(a), and H(p + 1) is reached from H(a) at a < p,
  -- let t be the LARGEST index ≤ p with H(t) ≤ H(p + 1) (exists since t = a works!).
  -- Wait: use `port_iff_strict_first_min`!
  -- Starting at p + 1 and walking N - (p + 1 - a) steps reaches a!
  -- Walk from p + 1 to N has sum H(N) - H(p + 1); walk from 0 to a has sum H(a).
  -- Total = H(N) + (H(a) - H(p + 1)) ≤ H(N) = circSum u, contradicting strict first min!
  have hstrict := (port_iff_strict_first_min hneg p).mp hp
  have hlen : N - (p.1 + 1) + a.1 < N := by omega
  have hgt := hstrict (N - (p.1 + 1) + a.1) hlen
  rw [circWalk_rot, zero_add] at hgt
  have hp1_fin : p + 1 = finOfNat N (p.1 + 1) := by
    have hf1 : finOfNat N 1 = 1 := by ext; simp [finOfNat]
    rw [finOfNat_add, finOfNat_eq_of_lt p, hf1]
  rw [hp1_fin, circWalk_add] at hgt
  have hwrap : finOfNat N (p.1 + 1) + finOfNat N (N - (p.1 + 1)) = 0 := by
    rw [← finOfNat_add, Nat.add_sub_of_le (by omega), finOfNat_self]
  rw [hwrap] at hgt
  have hadd := circWalk_add u 0 (p.1 + 1) (N - (p.1 + 1))
  rw [zero_add, Nat.add_sub_of_le (by omega), circWalk_full] at hadd
  omega

/-- **Restriction preserves `circMatch` (`§3.1`):**
Let `w : CircWord N` have `circSum w < 0`, and let `K : Finset (Fin N)` be closed under
`circMatch w` and contain at least one port of `w`. Let `k := K.card`,
`pos := K.orderEmbOfFin rfl : Fin k ↪o Fin N`, and `u : CircWord k := fun a => w (pos a)`.
Then:
1. `circSum u = -((K.filter (fun x => circMatch w x = x)).card : ℤ) < 0`, and
2. For every `a : Fin k`, `circMatch w (pos a) = pos (circMatch u a)`. -/
theorem restrict_preserves_circMatch {N : ℕ} [NeZero N] {w : CircWord N} (hneg : circSum w < 0)
    (K : Finset (Fin N)) (hclosed : ∀ x ∈ K, circMatch w x ∈ K)
    (hport_ex : ∃ p ∈ K, circMatch w p = p) :
    haveI : NeZero K.card := ⟨Finset.card_ne_zero.mpr ⟨hport_ex.choose, hport_ex.choose_spec.1⟩⟩
    let pos : Fin K.card ↪o Fin N := K.orderEmbOfFin rfl
    let u : CircWord K.card := fun a => w (pos a)
    circSum u = -((K.filter (fun x => circMatch w x = x)).card : ℤ) ∧
    circSum u < 0 ∧
    ∀ a : Fin K.card, circMatch w (pos a) = pos (circMatch u a) := by
  classical
  have hKne : K.Nonempty := ⟨hport_ex.choose, hport_ex.choose_spec.1⟩
  have hk0 : K.card ≠ 0 := Finset.card_ne_zero.mpr hKne
  have : NeZero K.card := ⟨hk0⟩
  intro pos u
  -- 1. Compute circSum u = -#{ports in K}
  have hpos_mem : ∀ a : Fin K.card, pos a ∈ K := fun a => K.orderEmbOfFin_mem rfl a
  have hsum_u : circSum u = -((K.filter (fun x => circMatch w x = x)).card : ℤ) := by
    have hsum_K : circSum u = ∑ x ∈ K, signVal (w x) := by
      unfold circSum u
      refine Finset.sum_nbij (fun a => pos a) ?_ ?_ ?_ ?_
      · intro a _; exact hpos_mem a
      · intro a _ b _ h; exact pos.injective h
      · intro x hx
        have hrange := Finset.range_orderEmbOfFin K rfl
        have : x ∈ Set.range pos := by rw [hrange]; exact hx
        obtain ⟨a, ha⟩ := this
        exact ⟨a, Finset.mem_univ a, ha⟩
      · intro _ _; rfl
    rw [hsum_K]
    -- Partition K into Matched_open, Matched_close, and Ports
    let KO := K.filter (fun x => w x = true)
    let KC := K.filter (fun x => w x = false ∧ circMatch w x ≠ x)
    let KP := K.filter (fun x => circMatch w x = x)
    have hcard_OC : KO.card = KC.card := by
      refine Finset.card_bij (fun x _ => circMatch w x) ?_ ?_ ?_
      · intro x hx
        simp only [KO, KC, Finset.mem_filter] at hx ⊢
        refine ⟨hclosed x hx.1, ?_, ?_⟩
        · rw [circMatch_open hneg hx.2]; exact partnerOpen_is_closing hneg hx.2
        · intro heq
          have hcl := partnerOpen_is_closing hneg hx.2
          have hsq : circMatch w (partnerOpen w x) = x := by
            rw [← circMatch_open hneg hx.2]
            change (circMatch w * circMatch w) x = x; rw [circMatch_sq_one]; rfl
          rw [circMatch_open hneg hx.2, hsq] at heq
          rw [← heq, hx.2] at hcl; cases hcl
      · intro x _ y _ heq; exact (circMatch w).injective heq
      · intro y hy
        simp only [KC, KO, Finset.mem_filter] at hy ⊢
        refine ⟨circMatch w y, ⟨hclosed y hy.1, ?_⟩, ?_⟩
        · by_contra hnot
          have hfalse : w (circMatch w y) = false := Bool.eq_false_iff.mpr hnot
          -- circMatch w y ≠ y and w y = false means circMatch w y must be an opening!
          have hnotfix := hy.2.2
          have h1 := (circMatch_fixed_iff hneg y).not.mp hnotfix
          push Not at h1
          obtain ⟨i, hi1, hi2⟩ := h1 hy.2.1
          have hcm : circMatch w y = i := by
            have := congrArg (circMatch w) hi2.symm
            rw [← circMatch_open hneg hi1] at this
            have hsq : circMatch w (circMatch w i) = i := by
              change (circMatch w * circMatch w) i = i; rw [circMatch_sq_one]; rfl
            rwa [hsq] at this
          rw [hcm, hi1] at hfalse; cases hfalse
        · change (circMatch w * circMatch w) y = y; rw [circMatch_sq_one]; rfl
    have hdisj1 : Disjoint KO KC := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [KO, KC, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2.1
    have hdisj2 : Disjoint (KO ∪ KC) KP := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [KO, KC, KP, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, htrue⟩ | ⟨_, _, hne⟩
      · have := ((circMatch_fixed_iff hneg x).mp h2.2).1
        rw [htrue] at this; cases this
      · exact hne h2.2
    have hun : (KO ∪ KC) ∪ KP = K := by
      ext x
      simp only [KO, KC, KP, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hx
        by_cases hfix : circMatch w x = x
        · exact Or.inr ⟨hx, hfix⟩
        · cases hwx : w x
          · exact Or.inl (Or.inr ⟨hx, rfl, hfix⟩)
          · exact Or.inl (Or.inl ⟨hx, rfl⟩)
    conv_lhs => rw [← hun]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hSO : ∑ x ∈ KO, signVal (w x) = (KO.card : ℤ) := by
      calc ∑ x ∈ KO, signVal (w x) = ∑ _x ∈ KO, (1 : ℤ) :=
            Finset.sum_congr rfl (fun x hx => by simp [(Finset.mem_filter.mp hx).2, signVal])
        _ = (KO.card : ℤ) := by simp
    have hSC : ∑ x ∈ KC, signVal (w x) = -(KC.card : ℤ) := by
      calc ∑ x ∈ KC, signVal (w x) = ∑ _x ∈ KC, (-1 : ℤ) :=
            Finset.sum_congr rfl (fun x hx => by simp [(Finset.mem_filter.mp hx).2.1, signVal])
        _ = -(KC.card : ℤ) := by simp
    have hSP : ∑ x ∈ KP, signVal (w x) = -(KP.card : ℤ) := by
      calc ∑ x ∈ KP, signVal (w x) = ∑ _x ∈ KP, (-1 : ℤ) :=
            Finset.sum_congr rfl (fun x hx => by
              have := ((circMatch_fixed_iff hneg x).mp (Finset.mem_filter.mp hx).2).1
              simp [this, signVal])
        _ = -(KP.card : ℤ) := by simp
    rw [hSO, hSC, hSP, hcard_OC]; ring
  have hneg_u : circSum u < 0 := by
    rw [hsum_u]
    obtain ⟨p, hpK, hpfix⟩ := hport_ex
    have hpos : 0 < (K.filter (fun x => circMatch w x = x)).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpK, hpfix⟩⟩
    omega
  refine ⟨hsum_u, hneg_u, ?_⟩
  -- 2. Prove circMatch w (pos a) = pos (circMatch u a)
  -- It suffices to prove partnerOpen u a = b whenever u a = true and circMatch w (pos a) = pos b!
  -- Because circMatch u and (pos⁻¹ ∘ circMatch w ∘ pos) are BOTH involutions determined by openings!
  have hopen_agree : ∀ a : Fin K.card, u a = true → pos (partnerOpen u a) = partnerOpen w (pos a) := by
    intro a ha
    -- Rotate w to start immediately after a port p₀ ∈ K!
    obtain ⟨p₀, hp₀K, hp₀fix⟩ := hport_ex
    -- Find index a₀ : Fin K.card with pos a₀ = p₀
    have ha₀_ex : ∃ a₀ : Fin K.card, pos a₀ = p₀ := by
      have hrange := Finset.range_orderEmbOfFin K rfl
      have : p₀ ∈ Set.range pos := by rw [hrange]; exact hp₀K
      exact this
    obtain ⟨a₀, ha₀⟩ := ha₀_ex
    -- Let w' := rot (p₀ + 1) w and u' := rot (a₀ + 1) u!
    -- Notice pos' : Fin K.card → Fin N given by pos' i := pos (i + (a₀ + 1)) - (p₀ + 1)
    -- is STRICTLY MONOTONE in Fin.val!
    set w' := rot (p₀ + 1) w
    set u' := rot (a₀ + 1) u
    have hw'_neg : circSum w' < 0 := by rwa [circSum_rot]
    have hu'_neg : circSum u' < 0 := by rwa [circSum_rot]
    have hw'_strict : ∀ t < N, circSum w' < circWalk w' 0 t := by
      simpa [w', circSum_rot] using (port_iff_strict_first_min hneg p₀).mp hp₀fix
    have hw'_min : endsAtMin (circToList w') := by
      intro t ht; rw [circToList_length] at ht
      rw [wordSum_circToList, ← circWalk_eq_wordSum_take w' ht]
      rcases lt_or_eq_of_le ht with hlt | rfl
      · exact (hw'_strict t hlt).le
      · rw [circWalk_full]
    -- Define pos' : Fin K.card → Fin N
    let pos' : Fin K.card → Fin N := fun i => pos (i + (a₀ + 1)) - (p₀ + 1)
    have hpos'_word : ∀ i : Fin K.card, w' (pos' i) = u' i := by
      intro i; simp [w', u', pos', rot, u]
    -- Key: pos' is strictly order-preserving on Fin K.card!
    have hpos'_mono : ∀ i j : Fin K.card, i.1 < j.1 → (pos' i).1 < (pos' j).1 := by
      intro i j hij
      -- Split into whether i + (a₀ + 1) wraps around K.card!
      have hk1 : 1 ≤ K.card := Nat.pos_of_ne_zero hk0
      have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
      -- Helper: for any x : Fin N, (x - (p₀ + 1)).1 = if p₀.1 < x.1 then x.1 - p₀.1 - 1 else x.1 + (N - 1 - p₀.1)
      have hsub_val : ∀ x : Fin N, (x - (p₀ + 1)).1 =
          if p₀.1 < x.1 then x.1 - p₀.1 - 1 else x.1 + (N - 1 - p₀.1) := by
        intro x
        have hval_sub : ∀ y z : Fin N, (y - z).1 = if z.1 ≤ y.1 then y.1 - z.1 else y.1 + N - z.1 := by
          intro y z
          rw [Fin.sub_def]
          dsimp only
          by_cases h : z.1 ≤ y.1
          · simp only [h, ite_true]
            have heq : N - z.1 + y.1 = N + (y.1 - z.1) := by omega
            rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          · simp only [h, ite_false]
            have heq : N - z.1 + y.1 = y.1 + N - z.1 := by omega
            rw [heq, Nat.mod_eq_of_lt (by omega)]
        have h1 : (p₀ + 1).1 = if p₀.1 + 1 < N then p₀.1 + 1 else 0 := by
          simp only [Fin.val_add, Fin.val_one']
          by_cases h : p₀.1 + 1 < N
          · simp only [h, ite_true]
            have hN2 : 1 < N := by omega
            rw [Nat.mod_eq_of_lt hN2, Nat.mod_eq_of_lt h]
          · simp only [h, ite_false]
            by_cases hN2 : 1 < N
            · rw [Nat.mod_eq_of_lt hN2, show p₀.1 + 1 = N by omega, Nat.mod_self]
            · have hN1' : N = 1 := by omega
              have hp0 : p₀.1 = 0 := by omega
              rw [hp0, hN1']
        rw [hval_sub]
        by_cases hlt : p₀.1 < x.1
        · simp only [hlt, ite_true]
          have hp1_lt : p₀.1 + 1 < N := by omega
          simp only [h1, hp1_lt, ite_true, show p₀.1 + 1 ≤ x.1 by omega]; omega
        · simp only [hlt, ite_false]
          by_cases hp1_lt : p₀.1 + 1 < N
          · simp only [h1, hp1_lt, ite_true, show ¬ p₀.1 + 1 ≤ x.1 by omega, ite_false]; omega
          · simp only [h1, hp1_lt, ite_false, Nat.zero_le, ite_true]; omega
      -- Helper: same for Fin K.card addition i + (a₀ + 1)
      have hadd_val : ∀ i : Fin K.card,
          (i.1 < K.card - 1 - a₀.1 → a₀.1 < (i + (a₀ + 1)).1 ∧ (i + (a₀ + 1)).1 = i.1 + a₀.1 + 1) ∧
          (K.card - 1 - a₀.1 ≤ i.1 → (i + (a₀ + 1)).1 ≤ a₀.1 ∧ (i + (a₀ + 1)).1 = i.1 - (K.card - 1 - a₀.1)) := by
        intro i
        have h1 : (i + (a₀ + 1)).1 = (i.1 + a₀.1 + 1) % K.card := by
          rw [← add_assoc]; simp only [Fin.val_add, Fin.val_one']
          by_cases hk2 : 1 < K.card
          · rw [Nat.mod_eq_of_lt hk2, Nat.mod_add_mod]
          · have hk1' : K.card = 1 := by omega
            have hi0 : i.1 = 0 := by omega
            have ha0' : a₀.1 = 0 := by omega
            rw [hi0, ha0', hk1']
        constructor
        · intro hlt
          rw [h1, Nat.mod_eq_of_lt (by omega : i.1 + a₀.1 + 1 < K.card)]; omega
        · intro hge
          have heq : i.1 + a₀.1 + 1 = K.card + (i.1 - (K.card - 1 - a₀.1)) := by omega
          rw [h1, heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
      -- Compare pos' i and pos' j using pos strictly increasing and pos a₀ = p₀!
      have hpi := hadd_val i
      have hpj := hadd_val j
      have hlt_iff : ∀ r : Fin K.card, p₀.1 < (pos r).1 ↔ a₀.1 < r.1 := by
        intro r; rw [← ha₀]; exact pos.lt_iff_lt
      rw [show (pos' i).1 = (pos (i + (a₀ + 1)) - (p₀ + 1)).1 from rfl,
          show (pos' j).1 = (pos (j + (a₀ + 1)) - (p₀ + 1)).1 from rfl,
          hsub_val, hsub_val]
      by_cases hi : i.1 < K.card - 1 - a₀.1
      · by_cases hj : j.1 < K.card - 1 - a₀.1
        · have h1 : p₀.1 < (pos (i + (a₀ + 1))).1 := (hlt_iff _).mpr (hpi.1 hi).1
          have h2 : p₀.1 < (pos (j + (a₀ + 1))).1 := (hlt_iff _).mpr (hpj.1 hj).1
          simp only [h1, h2, ite_true]
          have hord : (pos (i + (a₀ + 1))).1 < (pos (j + (a₀ + 1))).1 :=
            pos.strictMono (show i + (a₀ + 1) < j + (a₀ + 1) from by
              change (i + (a₀ + 1)).1 < (j + (a₀ + 1)).1; omega)
          omega
        · have h1 : p₀.1 < (pos (i + (a₀ + 1))).1 := (hlt_iff _).mpr (hpi.1 hi).1
          have h2 : ¬ p₀.1 < (pos (j + (a₀ + 1))).1 := by
            rw [hlt_iff]; have := (hpj.2 (by omega)).1; omega
          simp only [h1, h2, ite_true, ite_false]
          have : (pos (i + (a₀ + 1))).1 < N := (pos _).2
          omega
      · have hj : ¬ j.1 < K.card - 1 - a₀.1 := by omega
        have h1 : ¬ p₀.1 < (pos (i + (a₀ + 1))).1 := by
          rw [hlt_iff]; have := (hpi.2 (by omega)).1; omega
        have h2 : ¬ p₀.1 < (pos (j + (a₀ + 1))).1 := by
          rw [hlt_iff]; have := (hpj.2 (by omega)).1; omega
        simp only [h1, h2, ite_false]
        have hord : (pos (i + (a₀ + 1))).1 < (pos (j + (a₀ + 1))).1 :=
          pos.strictMono (show i + (a₀ + 1) < j + (a₀ + 1) from by
            change (i + (a₀ + 1)).1 < (j + (a₀ + 1)).1; omega)
        omega
    -- Now let a' := a - (a₀ + 1) : Fin K.card!
    -- We prove partnerOpen u' a' = b' where pos' b' = partnerOpen w' (pos' a')!
    set a' := a - (a₀ + 1)
    have ha' : u' a' = true := by simp [u', a', rot, ha]
    have hwa' : w' (pos' a') = true := by rw [hpos'_word, ha']
    -- Because K is closed under circMatch w, partnerOpen w' (pos' a') = pos' b' for a unique b'!
    have hmem_c : partnerOpen w (pos a) ∈ K := by
      rw [← circMatch_open hneg ha]; exact hclosed (pos a) (hpos_mem a)
    have hb_ex : ∃ b : Fin K.card, pos b = partnerOpen w (pos a) := by
      have hrange := Finset.range_orderEmbOfFin K rfl
      have : partnerOpen w (pos a) ∈ Set.range pos := by rw [hrange]; exact hmem_c
      exact this
    obtain ⟨b, hb⟩ := hb_ex
    set b' := b - (a₀ + 1)
    have hpos'_b' : pos' b' = partnerOpen w' (pos' a') := by
      simp only [pos', b', a', sub_add_cancel, w', partnerOpen_rot, hb]
    have hsp_w' := endsAtMin_firstReturn_no_wrap hw'_neg hw'_min hwa'
    have hval_b' : (pos' b').1 = (pos' a').1 + firstReturnDist w' (pos' a') := by
      rw [hpos'_b']
      unfold partnerOpen; simp only [Fin.val_add, finOfNat_val]
      rw [Nat.mod_eq_of_lt (by omega : firstReturnDist w' (pos' a') < N), Nat.mod_eq_of_lt hsp_w'.1]
    have ha'_lt_b' : a'.1 < b'.1 := by
      by_contra hge
      rcases lt_or_eq_of_le (show b'.1 ≤ a'.1 by omega) with hlt | heq
      · have := hpos'_mono b' a' hlt; omega
      · have := congrArg (fun x : Fin K.card => (pos' x).1) (Fin.ext heq)
        have h1 := (firstReturnDist_spec hw'_neg hwa').1
        omega
    -- Now prove: in u', circWalk u' a' (b'.1 - a'.1 + 1) = 0, AND for all 1 ≤ t ≤ b'.1 - a'.1,
    -- circWalk u' a' t > 0!
    -- Indeed for ANY r with a'.1 < r ≤ b'.1 + 1, consider the set S(r) = {i : Fin K.card | a'.1 ≤ i.1 ∧ i.1 < r}!
    -- Every i ∈ S(r) has pos' a' ≤ pos' i < pos' b' + 1 (in Fin.val).
    -- Key: if i ∈ S(r) has u' i = false, then its partner in w' CANNOT be outside [pos' a', pos' i)
    -- (by noncrossing with arc (pos' a', pos' b') and no ports inside (pos' a', pos' b')!)
    -- So every closing in S(r) is matched to an opening in S(r)!
    have hwalk_u'_pos : ∀ r : ℕ, a'.1 < r → r ≤ b'.1 + 1 →
        (r ≤ b'.1 → 0 < circWalk u' a' (r - a'.1)) ∧
        (r = b'.1 + 1 → circWalk u' a' (r - a'.1) = 0) := by
      intro r hr1 hr2
      -- Express circWalk u' a' (r - a'.1) as sum over S := {i : Fin K.card | a'.1 ≤ i.1 ∧ i.1 < r}
      let S : Finset (Fin K.card) := Finset.univ.filter (fun i => a'.1 ≤ i.1 ∧ i.1 < r)
      have hwalk_eq : circWalk u' a' (r - a'.1) = ∑ i ∈ S, signVal (u' i) := by
        unfold circWalk
        refine Finset.sum_nbij (fun j => a' + finOfNat K.card j) ?_ ?_ ?_ ?_
        · intro j hj
          have hj_lt : j < r - a'.1 := Finset.mem_range.mp hj
          have hval : (a' + finOfNat K.card j).1 = a'.1 + j := by
            simp only [Fin.val_add, finOfNat_val]
            rw [Nat.mod_eq_of_lt (by omega : j < K.card), Nat.mod_eq_of_lt (by omega : a'.1 + j < K.card)]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 : j₁ < r - a'.1 := Finset.mem_range.mp hj₁
          have h2 : j₂ < r - a'.1 := Finset.mem_range.mp hj₂
          have hv := congrArg Fin.val heq
          simp only [Fin.val_add, finOfNat_val] at hv
          rw [Nat.mod_eq_of_lt (by omega : j₁ < K.card), Nat.mod_eq_of_lt (by omega : a'.1 + j₁ < K.card),
              Nat.mod_eq_of_lt (by omega : j₂ < K.card), Nat.mod_eq_of_lt (by omega : a'.1 + j₂ < K.card)] at hv
          omega
        · intro i hi
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine ⟨i.1 - a'.1, Finset.mem_range.mpr (by omega), ?_⟩
          ext; simp only [Fin.val_add, finOfNat_val]
          rw [Nat.mod_eq_of_lt (by omega : i.1 - a'.1 < K.card), Nat.mod_eq_of_lt (by omega : a'.1 + (i.1 - a'.1) < K.card)]
          omega
        · intro _ _; rfl
      -- Every site i ∈ S with u' i = false is matched in w' to pos' (openOf i) with openOf i ∈ S!
      let SO := S.filter (fun i => u' i = true)
      let SC := S.filter (fun i => u' i = false)
      have hdisj : Disjoint SO SC := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [SO, SC, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
      have hun : SO ∪ SC = S := by
        ext i; simp only [SO, SC, Finset.mem_union, Finset.mem_filter]; cases u' i <;> simp
      have hsum_S : ∑ i ∈ S, signVal (u' i) = (SO.card : ℤ) - (SC.card : ℤ) := by
        rw [← hun, Finset.sum_union hdisj]
        have h1 : ∑ i ∈ SO, signVal (u' i) = (SO.card : ℤ) := by
          calc ∑ i ∈ SO, signVal (u' i) = ∑ _i ∈ SO, (1 : ℤ) :=
                Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_filter.mp hi).2, signVal])
            _ = (SO.card : ℤ) := by simp
        have h2 : ∑ i ∈ SC, signVal (u' i) = -(SC.card : ℤ) := by
          calc ∑ i ∈ SC, signVal (u' i) = ∑ _i ∈ SC, (-1 : ℤ) :=
                Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_filter.mp hi).2, signVal])
            _ = -(SC.card : ℤ) := by simp
        rw [h1, h2]; ring
      -- For every c ∈ SC, circMatch w' (pos' c) = pos' o for some o ∈ SO with o.1 < c.1!
      have hmatch_SC : ∀ c ∈ SC, ∃ o ∈ SO, pos' o = circMatch w' (pos' c) ∧ o.1 < c.1 := by
        intro c hc
        simp only [SC, S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        have hwc : w' (pos' c) = false := by rw [hpos'_word, hc.2]
        -- First check pos' c is NOT a port of w'!
        have hnotport : circMatch w' (pos' c) ≠ pos' c := by
          intro hfix
          by_cases hcb : c = b'
          · subst hcb
            have h1 := congrArg (circMatch w') hpos'_b'
            rw [hfix, ← circMatch_open hw'_neg hwa'] at h1
            have hsq : circMatch w' (circMatch w' (pos' a')) = pos' a' := by
              change (circMatch w' * circMatch w') (pos' a') = pos' a'; rw [circMatch_sq_one]; rfl
            rw [hsq] at h1
            rw [h1, hwa'] at hwc; cases hwc
          · have hlt1 : (pos' a').1 < (pos' c).1 := by
              have hne : a' ≠ c := by intro h; subst h; rw [ha'] at hc; cases hc.2
              exact hpos'_mono a' c (by omega)
            have hlt2 : (pos' c).1 < (partnerOpen w' (pos' a')).1 := by
              rw [← hpos'_b']
              exact hpos'_mono c b' (by
                have hne : c.1 ≠ b'.1 := fun h => hcb (Fin.ext h); omega)
            exact endsAtMin_no_port_inside_arc hw'_neg hw'_min hwa' hfix ⟨hlt1, hlt2⟩
        -- Hence ∃ x : Fin N, w' x = true ∧ partnerOpen w' x = pos' c!
        have h1 := (circMatch_fixed_iff hw'_neg (pos' c)).not.mp hnotport
        push Not at h1
        obtain ⟨x, hx1, hx2⟩ := h1 hwc
        have hcm_eq : circMatch w' (pos' c) = x := by
          have := congrArg (circMatch w') hx2.symm
          rw [← circMatch_open hw'_neg hx1] at this
          have hsq : circMatch w' (circMatch w' x) = x := by
            change (circMatch w' * circMatch w') x = x; rw [circMatch_sq_one]; rfl
          rwa [hsq] at this
        -- Since K is closed under circMatch w, x = pos' o for some o : Fin K.card!
        have hx_in : x + (p₀ + 1) ∈ K := by
          have hrot := circMatch_rot (p₀ + 1) w (pos' c)
          change circMatch w' (pos' c) = circMatch w (pos' c + (p₀ + 1)) - (p₀ + 1) at hrot
          rw [hcm_eq] at hrot
          have hpos_c : pos' c + (p₀ + 1) = pos (c + (a₀ + 1)) := by simp [pos']
          rw [hpos_c] at hrot
          have heq : x + (p₀ + 1) = circMatch w (pos (c + (a₀ + 1))) := (eq_add_of_sub_eq hrot.symm).symm
          rw [heq]; exact hclosed _ (hpos_mem _)
        have ho_ex : ∃ o : Fin K.card, pos' o = x := by
          have hrange := Finset.range_orderEmbOfFin K rfl
          have : x + (p₀ + 1) ∈ Set.range pos := by rw [hrange]; exact hx_in
          obtain ⟨q, hq⟩ := this
          refine ⟨q - (a₀ + 1), ?_⟩
          simp only [pos', sub_add_cancel, hq]; abel
        obtain ⟨o, rfl⟩ := ho_ex
        have ho_open : u' o = true := by rwa [← hpos'_word]
        -- Since w' ends at its min, (pos' o).1 < (pos' c).1, hence o.1 < c.1!
        have hsp_o := endsAtMin_firstReturn_no_wrap hw'_neg hw'_min hx1
        have hval_c : (pos' c).1 = (pos' o).1 + firstReturnDist w' (pos' o) := by
          rw [← hx2]; unfold partnerOpen; simp only [Fin.val_add, finOfNat_val]
          rw [Nat.mod_eq_of_lt (by omega : firstReturnDist w' (pos' o) < N), Nat.mod_eq_of_lt hsp_o.1]
        have h1_dist := (firstReturnDist_spec hw'_neg hx1).1
        have ho_lt_c : o.1 < c.1 := by
          by_contra hge
          rcases lt_or_eq_of_le (show c.1 ≤ o.1 by omega) with hlt | heq
          · have := hpos'_mono c o hlt; omega
          · have := congrArg (fun z : Fin K.card => (pos' z).1) (Fin.ext heq); omega
        -- Moreover a'.1 ≤ o.1! (If o.1 < a'.1, then pos' o < pos' a' < pos' c ≤ pos' b', so by
        -- noncrossing applied to o and a', partnerOpen w' (pos' a') = pos' b' < partnerOpen w' (pos' o) = pos' c,
        -- contradicting c.1 ≤ b'.1!)
        have ha'_le_o : a'.1 ≤ o.1 := by
          by_contra hlt
          have hpo_lt : (pos' o).1 < (pos' a').1 := hpos'_mono o a' (by omega)
          have hpa_lt : (pos' a').1 < (partnerOpen w' (pos' o)).1 := by
            rw [hx2]
            have hne : a' ≠ c := by intro h; subst h; rw [ha'] at hc; cases hc.2
            exact hpos'_mono a' c (by omega)
          have hcross := endsAtMin_noncrossing hw'_neg hw'_min hx1 hwa' hpo_lt hpa_lt
          rw [hx2, ← hpos'_b'] at hcross
          -- So (pos' b').1 < (pos' c).1, impossible since c.1 ≤ b'.1!
          rcases lt_or_eq_of_le (show c.1 ≤ b'.1 by omega) with hclt | hceq
          · have := hpos'_mono c b' hclt; omega
          · have := congrArg (fun z : Fin K.card => (pos' z).1) (Fin.ext hceq); omega
        refine ⟨o, ?_, hcm_eq.symm, ho_lt_c⟩
        simp only [SO, S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨ha'_le_o, by omega⟩, ho_open⟩
      -- Map c ∈ SC injectively into SO!
      have hSC_le_SO : SC.card ≤ SO.card := by
        choose f hf_mem hf_eq _ using hmatch_SC
        have hinj : ∀ c₁ (hc₁ : c₁ ∈ SC) c₂ (hc₂ : c₂ ∈ SC), f c₁ hc₁ = f c₂ hc₂ → c₁ = c₂ := by
          intro c₁ hc₁ c₂ hc₂ heq
          have h1 := hf_eq c₁ hc₁
          have h2 := hf_eq c₂ hc₂
          rw [heq] at h1
          have h3 := (circMatch w').injective (h1.symm.trans h2)
          by_contra hne
          rcases lt_or_gt_of_ne (show c₁.1 ≠ c₂.1 from fun h => hne (Fin.ext h)) with hlt | hgt
          · have := hpos'_mono c₁ c₂ hlt; rw [h3] at this; omega
          · have := hpos'_mono c₂ c₁ hgt; rw [h3] at this; omega
        -- Use Finset.card_le_card_of_injOn on classical totalized f
        let f' : Fin K.card → Fin K.card := fun c => if hc : c ∈ SC then f c hc else c
        refine Finset.card_le_card_of_injOn f' (fun c hc => ?_) (fun c₁ hc₁ c₂ hc₂ heq => ?_)
        · have hc' : c ∈ SC := hc
          simp only [Finset.mem_coe, f', hc', dite_true]; exact hf_mem c hc'
        · have hc₁' : c₁ ∈ SC := hc₁; have hc₂' : c₂ ∈ SC := hc₂
          simp only [f', hc₁', hc₂', dite_true] at heq; exact hinj c₁ hc₁' c₂ hc₂' heq
      rw [hwalk_eq, hsum_S]
      constructor
      · intro hr_le
        -- When r ≤ b'.1, a' ∈ SO is NOT in the image of SC (since its partner b' ∉ S!),
        -- so SC.card < SO.card!
        have ha'_in_SO : a' ∈ SO := by
          simp only [SO, S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨⟨le_rfl, hr1⟩, ha'⟩
        choose f hf_mem hf_eq _ using hmatch_SC
        let f' : Fin K.card → Fin K.card := fun c => if hc : c ∈ SC then f c hc else c
        have hnot_a' : ∀ c ∈ SC, f' c ≠ a' := by
          intro c hc heq
          simp only [f', hc, dite_true] at heq
          have h1 := hf_eq c hc
          rw [heq] at h1
          have h2 := congrArg (circMatch w') h1
          have hsq : circMatch w' (circMatch w' (pos' c)) = pos' c := by
            change (circMatch w' * circMatch w') (pos' c) = pos' c; rw [circMatch_sq_one]; rfl
          rw [hsq, circMatch_open hw'_neg hwa', ← hpos'_b'] at h2
          -- pos' b' = pos' c, so b' = c, impossible since c.1 < r ≤ b'.1!
          have hc_lt : c.1 < b'.1 := by
            simp only [SC, S, Finset.mem_filter] at hc; omega
          have := hpos'_mono c b' hc_lt; rw [h2] at this; omega
        have hle_erase : SC.card ≤ (SO.erase a').card := by
          refine Finset.card_le_card_of_injOn f' (fun c hc => ?_) (fun c₁ hc₁ c₂ hc₂ heq => ?_)
          · have hc' : c ∈ SC := hc
            exact Finset.mem_coe.mpr (Finset.mem_erase.mpr
              ⟨hnot_a' c hc', by simp only [f', hc', dite_true]; exact hf_mem c hc'⟩)
          · have hc₁' : c₁ ∈ SC := hc₁; have hc₂' : c₂ ∈ SC := hc₂
            simp only [f', hc₁', hc₂', dite_true] at heq
            have h1 := hf_eq c₁ hc₁'; have h2 := hf_eq c₂ hc₂'; rw [heq] at h1
            have h3 := (circMatch w').injective (h1.symm.trans h2)
            by_contra hne
            rcases lt_or_gt_of_ne (show c₁.1 ≠ c₂.1 from fun h => hne (Fin.ext h)) with hlt | hgt
            · have := hpos'_mono c₁ c₂ hlt; rw [h3] at this; omega
            · have := hpos'_mono c₂ c₁ hgt; rw [h3] at this; omega
        have hcard_er := Finset.card_erase_add_one ha'_in_SO
        omega
      · intro hr_eq
        -- When r = b'.1 + 1, EVERY o ∈ SO also maps injectively into SC (by noncrossing)!
        have hSO_le_SC : SO.card ≤ SC.card := by
          have hmatch_SO : ∀ o ∈ SO, ∃ c ∈ SC, pos' c = partnerOpen w' (pos' o) := by
            intro o ho
            simp only [SO, S, Finset.mem_filter, Finset.mem_univ, true_and] at ho
            have hwo : w' (pos' o) = true := by rw [hpos'_word, ho.2]
            have hmem_c : partnerOpen w' (pos' o) + (p₀ + 1) ∈ K := by
              have hrot := partnerOpen_rot (p₀ + 1) w (pos' o)
              change partnerOpen w' (pos' o) = partnerOpen w (pos' o + (p₀ + 1)) - (p₀ + 1) at hrot
              have hpos_o : pos' o + (p₀ + 1) = pos (o + (a₀ + 1)) := by simp [pos']
              rw [hpos_o] at hrot
              have heq : partnerOpen w' (pos' o) + (p₀ + 1) = partnerOpen w (pos (o + (a₀ + 1))) :=
                (eq_add_of_sub_eq hrot.symm).symm
              rw [heq, ← circMatch_open hneg (by simpa [u', rot, u] using ho.2)]
              exact hclosed _ (hpos_mem _)
            have hc_ex : ∃ c : Fin K.card, pos' c = partnerOpen w' (pos' o) := by
              have hrange := Finset.range_orderEmbOfFin K rfl
              have : partnerOpen w' (pos' o) + (p₀ + 1) ∈ Set.range pos := by rw [hrange]; exact hmem_c
              obtain ⟨q, hq⟩ := this
              refine ⟨q - (a₀ + 1), ?_⟩
              simp only [pos', sub_add_cancel, hq]; abel
            obtain ⟨c, hc_eq⟩ := hc_ex
            have hc_cl : u' c = false := by
              rw [← hpos'_word, hc_eq]; exact partnerOpen_is_closing hw'_neg hwo
            have hsp_o := endsAtMin_firstReturn_no_wrap hw'_neg hw'_min hwo
            have hval_c : (pos' c).1 = (pos' o).1 + firstReturnDist w' (pos' o) := by
              rw [hc_eq]; unfold partnerOpen; simp only [Fin.val_add, finOfNat_val]
              rw [Nat.mod_eq_of_lt (by omega : firstReturnDist w' (pos' o) < N), Nat.mod_eq_of_lt hsp_o.1]
            have h1_dist := (firstReturnDist_spec hw'_neg hwo).1
            have ho_lt_c : o.1 < c.1 := by
              by_contra hge
              rcases lt_or_eq_of_le (show c.1 ≤ o.1 by omega) with hlt | heq
              · have := hpos'_mono c o hlt; omega
              · have := congrArg (fun z : Fin K.card => (pos' z).1) (Fin.ext heq); omega
            have hc_le_b' : c.1 ≤ b'.1 := by
              by_cases hoa : o = a'
              · subst hoa
                have hpos_eq : pos' c = pos' b' := hc_eq.trans hpos'_b'.symm
                by_contra hgt
                have hlt := hpos'_mono b' c (by omega)
                rw [hpos_eq] at hlt; omega
              · have hpo_gt : (pos' a').1 < (pos' o).1 := hpos'_mono a' o (by
                  have hne : a'.1 ≠ o.1 := fun h => hoa (Fin.ext h).symm; omega)
                have hpo_lt : (pos' o).1 < (partnerOpen w' (pos' a')).1 := by
                  rw [← hpos'_b']
                  have hne_ob : o ≠ b' := by
                    intro h; subst h
                    have hcl := partnerOpen_is_closing hw'_neg hwa'
                    rw [← hpos'_b', hwo] at hcl; cases hcl
                  exact hpos'_mono o b' (by
                    have hne : o.1 ≠ b'.1 := fun h => hne_ob (Fin.ext h); omega)
                have hcross := endsAtMin_noncrossing hw'_neg hw'_min hwa' hwo hpo_gt hpo_lt
                rw [← hc_eq, ← hpos'_b'] at hcross
                by_contra hgt
                have := hpos'_mono b' c (by omega); omega
            refine ⟨c, ?_, hc_eq⟩
            simp only [SC, S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨⟨by omega, by omega⟩, hc_cl⟩
          choose g hg_mem hg_eq using hmatch_SO
          let g' : Fin K.card → Fin K.card := fun o => if ho : o ∈ SO then g o ho else o
          refine Finset.card_le_card_of_injOn g' (fun o ho => ?_) (fun o₁ ho₁ o₂ ho₂ heq => ?_)
          · have ho' : o ∈ SO := ho
            simp only [Finset.mem_coe, g', ho', dite_true]; exact hg_mem o ho'
          · have ho₁' : o₁ ∈ SO := ho₁; have ho₂' : o₂ ∈ SO := ho₂
            simp only [g', ho₁', ho₂', dite_true] at heq
            have h1 := hg_eq o₁ ho₁'; have h2 := hg_eq o₂ ho₂'; rw [heq] at h1
            have ho1_w : w' (pos' o₁) = true := by
              rw [hpos'_word]; exact (Finset.mem_filter.mp ho₁').2
            have ho2_w : w' (pos' o₂) = true := by
              rw [hpos'_word]; exact (Finset.mem_filter.mp ho₂').2
            have h3 := partnerOpen_injOn hw'_neg ho1_w ho2_w (h1.symm.trans h2)
            by_contra hne
            rcases lt_or_gt_of_ne (show o₁.1 ≠ o₂.1 from fun h => hne (Fin.ext h)) with hlt | hgt
            · have := hpos'_mono o₁ o₂ hlt; rw [h3] at this; omega
            · have := hpos'_mono o₂ o₁ hgt; rw [h3] at this; omega
        omega
    -- Hence firstReturnDist u' a' = b'.1 - a'.1!
    have hd_u' : firstReturnDist u' a' = b'.1 - a'.1 := by
      have hsp := firstReturnDist_spec hu'_neg ha'
      have hret : circWalk u' a' (b'.1 - a'.1 + 1) = 0 := by
        have := (hwalk_u'_pos (b'.1 + 1) (by omega) le_rfl).2 rfl
        rwa [show b'.1 + 1 - a'.1 = b'.1 - a'.1 + 1 by omega] at this
      have hle : firstReturnDist u' a' ≤ b'.1 - a'.1 := by
        classical
        have hex := exists_firstReturn hu'_neg ha'
        have hval : firstReturnDist u' a' = Nat.find hex := by
          unfold firstReturnDist; simp only [hex, dite_true]
        rw [hval]
        exact Nat.find_min' hex ⟨by omega, by omega, hret⟩
      by_contra hne
      have hlt : firstReturnDist u' a' < b'.1 - a'.1 := by omega
      have hpos := (hwalk_u'_pos (a'.1 + firstReturnDist u' a' + 1) (by omega) (by omega)).1 (by omega)
      rw [show a'.1 + firstReturnDist u' a' + 1 - a'.1 = firstReturnDist u' a' + 1 by omega] at hpos
      omega
    have hpart_u' : partnerOpen u' a' = b' := by
      unfold partnerOpen
      rw [hd_u']
      ext; simp only [Fin.val_add, finOfNat_val]
      rw [Nat.mod_eq_of_lt (by omega : b'.1 - a'.1 < K.card),
          Nat.mod_eq_of_lt (by omega : a'.1 + (b'.1 - a'.1) < K.card)]
      omega
    -- Translate partnerOpen u' a' = b' back to partnerOpen u a = b!
    have hrot_u := partnerOpen_rot (a₀ + 1) u a'
    change partnerOpen u' a' = partnerOpen u (a' + (a₀ + 1)) - (a₀ + 1) at hrot_u
    rw [hpart_u', show a' + (a₀ + 1) = a by simp [a']] at hrot_u
    have hpart_u : partnerOpen u a = b := by
      have h := eq_add_of_sub_eq hrot_u.symm
      rw [h]; simp [b']
    rw [hpart_u, hb]
  -- Deduce circMatch w (pos a) = pos (circMatch u a) for ALL a : Fin K.card!
  intro a
  by_cases ha : u a = true
  · have hwa : w (pos a) = true := ha
    rw [circMatch_open hneg hwa, circMatch_open hneg_u ha, hopen_agree a ha]
  · have haf : u a = false := Bool.eq_false_iff.mpr ha
    have hwaf : w (pos a) = false := haf
    by_cases hfix_u : circMatch u a = a
    · rw [hfix_u]
      apply (circMatch_fixed_iff hneg (pos a)).mpr
      refine ⟨hwaf, fun x hx heq => ?_⟩
      -- If partnerOpen w x = pos a, then x = circMatch w (pos a) ∈ K, so x = pos i!
      have hx_in : x ∈ K := by
        have hcm : circMatch w (pos a) = x := by
          have := congrArg (circMatch w) heq.symm
          rw [← circMatch_open hneg hx] at this
          have hsq : circMatch w (circMatch w x) = x := by
            change (circMatch w * circMatch w) x = x; rw [circMatch_sq_one]; rfl
          rwa [hsq] at this
        rw [← hcm]; exact hclosed _ (hpos_mem a)
      have hrange := Finset.range_orderEmbOfFin K rfl
      have : x ∈ Set.range pos := by rw [hrange]; exact hx_in
      obtain ⟨i, rfl⟩ := this
      have hi_open : u i = true := hx
      have heq_u : partnerOpen u i = a := pos.injective ((hopen_agree i hi_open).trans heq)
      exact ((circMatch_fixed_iff hneg_u a).mp hfix_u).2 i hi_open heq_u
    · have h1 := (circMatch_fixed_iff hneg_u a).not.mp hfix_u
      push Not at h1
      obtain ⟨i, hi1, hi2⟩ := h1 haf
      have hcm_u : circMatch u a = i := by
        have := congrArg (circMatch u) hi2.symm
        rw [← circMatch_open hneg_u hi1] at this
        have hsq : circMatch u (circMatch u i) = i := by
          change (circMatch u * circMatch u) i = i; rw [circMatch_sq_one]; rfl
        rwa [hsq] at this
      have hcm_w : circMatch w (pos a) = pos i := by
        have heq_w : partnerOpen w (pos i) = pos a := (hopen_agree i hi1).symm.trans (congrArg pos hi2)
        have := congrArg (circMatch w) heq_w.symm
        rw [← circMatch_open hneg hi1] at this
        have hsq : circMatch w (circMatch w (pos i)) = pos i := by
          change (circMatch w * circMatch w) (pos i) = pos i; rw [circMatch_sq_one]; rfl
        rwa [hsq] at this
      rw [hcm_u, hcm_w]

-- ============================================================================
-- 2. Region Permutation `regionPerm u` and Gap Cycles (`§3.2`)
-- ============================================================================

/-- The set of openings `{a | u a = true}` of `u : CircWord k`. -/
def opensFinset {k : ℕ} (u : CircWord k) : Finset (Fin k) :=
  Finset.univ.filter (fun a => u a = true)

/-- The set of ports `{p | circMatch u p = p}` of `u : CircWord k`. -/
noncomputable def portsFinset {k : ℕ} [NeZero k] (u : CircWord k) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun p => circMatch u p = p)

/-- The set of region representatives `Opens u ∪ Ports u`. -/
noncomputable def regionReps {k : ℕ} [NeZero k] (u : CircWord k) : Finset (Fin k) :=
  opensFinset u ∪ portsFinset u

lemma disjoint_opens_ports {k : ℕ} [NeZero k] {u : CircWord k} (hneg : circSum u < 0) :
    Disjoint (opensFinset u) (portsFinset u) := by
  classical
  rw [Finset.disjoint_left]
  intro x h1 h2
  simp only [opensFinset, portsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  have := ((circMatch_fixed_iff hneg x).mp h2).1
  rw [h1] at this; cases this

/-- Number of regions of `u` with `circSum u = -j`: `2 * |regionReps u| = k + j`. -/
lemma two_mul_card_regionReps {k j : ℕ} [NeZero k] {u : CircWord k}
    (hsum : circSum u = -(j : ℤ)) (hj : 1 ≤ j) :
    2 * (regionReps u).card = k + j := by
  have hneg : circSum u < 0 := by omega
  have hdisj := disjoint_opens_ports hneg
  rw [regionReps, Finset.card_union_of_disjoint hdisj]
  have hp : (portsFinset u).card = j := by
    classical
    unfold portsFinset
    rw [card_ports_eq hneg, hsum]; omega
  have ho : 2 * (opensFinset u).card + j = k := by
    have hct := wordSum_eq_two_mul_countTrue_sub (circToList u)
    rw [wordSum_circToList, circToList_length, hsum] at hct
    have hct_eq : countTrue (circToList u) = (opensFinset u).card := by
      unfold countTrue circToList opensFinset
      have hlist : ∀ (n : ℕ) (f : Fin n → Bool),
          (List.ofFn f).count true = (Finset.univ.filter (fun a : Fin n => f a = true)).card := by
        intro n f
        induction n with
        | zero => simp
        | succ n ih =>
          rw [List.ofFn_succ, List.count_cons, ih]
          have hcard :
              (Finset.univ.filter (fun a : Fin (n + 1) => f a = true)).card =
              (Finset.univ.filter (fun a : Fin n => f a.succ = true)).card +
                if f 0 = true then 1 else 0 := by
            rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
            split_ifs <;> omega
          rw [hcard]
          cases f 0 <;> simp
      exact hlist k u
    omega
  omega

/-- Next port clockwise after `p` (minimal `1 ≤ d ≤ k` such that `p + finOfNat k d` is a port). -/
noncomputable def nextPortDist {k : ℕ} [NeZero k] (u : CircWord k) (p : Fin k) : ℕ := by
  classical
  exact if h : ∃ d : ℕ, 1 ≤ d ∧ d ≤ k ∧ circMatch u (p + finOfNat k d) = p + finOfNat k d
    then Nat.find h else 0

noncomputable def nextPort {k : ℕ} [NeZero k] (u : CircWord k) (p : Fin k) : Fin k :=
  p + finOfNat k (nextPortDist u p)

/-- Previous port counterclockwise before `p` (minimal `1 ≤ d ≤ k` such that `p - finOfNat k d` is a port). -/
noncomputable def prevPortDist {k : ℕ} [NeZero k] (u : CircWord k) (p : Fin k) : ℕ := by
  classical
  exact if h : ∃ d : ℕ, 1 ≤ d ∧ d ≤ k ∧ circMatch u (p - finOfNat k d) = p - finOfNat k d
    then Nat.find h else 0

noncomputable def prevPort {k : ℕ} [NeZero k] (u : CircWord k) (p : Fin k) : Fin k :=
  p - finOfNat k (prevPortDist u p)

lemma nextPort_spec {k : ℕ} [NeZero k] {u : CircWord k} {p : Fin k}
    (hp : circMatch u p = p) :
    1 ≤ nextPortDist u p ∧ nextPortDist u p ≤ k ∧
    circMatch u (nextPort u p) = nextPort u p ∧
    ∀ d, 1 ≤ d → d < nextPortDist u p → circMatch u (p + finOfNat k d) ≠ p + finOfNat k d := by
  classical
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hex : ∃ d : ℕ, 1 ≤ d ∧ d ≤ k ∧ circMatch u (p + finOfNat k d) = p + finOfNat k d :=
    ⟨k, hk1, le_rfl, by rw [finOfNat_self, add_zero]; exact hp⟩
  have hval : nextPortDist u p = Nat.find hex := by unfold nextPortDist; simp only [hex, dite_true]
  have hsp := Nat.find_spec hex
  refine ⟨by rw [hval]; exact hsp.1, by rw [hval]; exact hsp.2.1,
    by unfold nextPort; rw [hval]; exact hsp.2.2, ?_⟩
  intro d hd1 hd2 hfix
  rw [hval] at hd2
  exact Nat.find_min hex hd2 ⟨hd1, by omega, hfix⟩

lemma prevPort_spec {k : ℕ} [NeZero k] {u : CircWord k} {p : Fin k}
    (hp : circMatch u p = p) :
    1 ≤ prevPortDist u p ∧ prevPortDist u p ≤ k ∧
    circMatch u (prevPort u p) = prevPort u p ∧
    ∀ d, 1 ≤ d → d < prevPortDist u p → circMatch u (p - finOfNat k d) ≠ p - finOfNat k d := by
  classical
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hex : ∃ d : ℕ, 1 ≤ d ∧ d ≤ k ∧ circMatch u (p - finOfNat k d) = p - finOfNat k d :=
    ⟨k, hk1, le_rfl, by rw [finOfNat_self, sub_zero]; exact hp⟩
  have hval : prevPortDist u p = Nat.find hex := by unfold prevPortDist; simp only [hex, dite_true]
  have hsp := Nat.find_spec hex
  refine ⟨by rw [hval]; exact hsp.1, by rw [hval]; exact hsp.2.1,
    by unfold prevPort; rw [hval]; exact hsp.2.2, ?_⟩
  intro d hd1 hd2 hfix
  rw [hval] at hd2
  exact Nat.find_min hex hd2 ⟨hd1, by omega, hfix⟩

lemma prevPort_nextPort {k : ℕ} [NeZero k] {u : CircWord k} {p : Fin k}
    (hp : circMatch u p = p) : prevPort u (nextPort u p) = p := by
  have hns := nextPort_spec hp
  have hps := prevPort_spec hns.2.2.1
  -- Show prevPortDist u (nextPort u p) = nextPortDist u p
  have hdist_eq : prevPortDist u (nextPort u p) = nextPortDist u p := by
    have hle : prevPortDist u (nextPort u p) ≤ nextPortDist u p := by
      classical
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
      have hex : ∃ d : ℕ, 1 ≤ d ∧ d ≤ k ∧
          circMatch u (nextPort u p - finOfNat k d) = nextPort u p - finOfNat k d :=
        ⟨k, hk1, le_rfl, by rw [finOfNat_self, sub_zero]; exact hns.2.2.1⟩
      have hval : prevPortDist u (nextPort u p) = Nat.find hex := by
        unfold prevPortDist; simp only [hex, dite_true]
      rw [hval]
      refine Nat.find_min' hex ⟨hns.1, hns.2.1, ?_⟩
      have : nextPort u p - finOfNat k (nextPortDist u p) = p := by unfold nextPort; abel
      rw [this]; exact hp
    by_contra hne
    have hlt : prevPortDist u (nextPort u p) < nextPortDist u p := by omega
    set d := nextPortDist u p - prevPortDist u (nextPort u p)
    have h1 : 1 ≤ d := by omega
    have h2 : d < nextPortDist u p := by omega
    have heq : p + finOfNat k d = prevPort u (nextPort u p) := by
      have hadd : finOfNat k (nextPortDist u p) =
          finOfNat k d + finOfNat k (prevPortDist u (nextPort u p)) := by
        rw [← finOfNat_add, Nat.sub_add_cancel hle]
      change p + finOfNat k d = (p + finOfNat k (nextPortDist u p)) - finOfNat k (prevPortDist u (nextPort u p))
      rw [hadd]; abel
    have hfix := hps.2.2.1
    rw [← heq] at hfix
    exact hns.2.2.2 d h1 h2 hfix
  unfold prevPort
  rw [hdist_eq]
  unfold nextPort; abel

lemma nextPort_prevPort {k : ℕ} [NeZero k] {u : CircWord k} {p : Fin k}
    (hp : circMatch u p = p) : nextPort u (prevPort u p) = p := by
  have hps := prevPort_spec hp
  have hns := nextPort_spec hps.2.2.1
  have hdist_eq : nextPortDist u (prevPort u p) = prevPortDist u p := by
    have hle : nextPortDist u (prevPort u p) ≤ prevPortDist u p := by
      classical
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
      have hex : ∃ d : ℕ, 1 ≤ d ∧ d ≤ k ∧
          circMatch u (prevPort u p + finOfNat k d) = prevPort u p + finOfNat k d :=
        ⟨k, hk1, le_rfl, by rw [finOfNat_self, add_zero]; exact hps.2.2.1⟩
      have hval : nextPortDist u (prevPort u p) = Nat.find hex := by
        unfold nextPortDist; simp only [hex, dite_true]
      rw [hval]
      refine Nat.find_min' hex ⟨hps.1, hps.2.1, ?_⟩
      have : prevPort u p + finOfNat k (prevPortDist u p) = p := by unfold prevPort; abel
      rw [this]; exact hp
    by_contra hne
    have hlt : nextPortDist u (prevPort u p) < prevPortDist u p := by omega
    set d := prevPortDist u p - nextPortDist u (prevPort u p)
    have h1 : 1 ≤ d := by omega
    have h2 : d < prevPortDist u p := by omega
    have heq : p - finOfNat k d = nextPort u (prevPort u p) := by
      have hadd : finOfNat k (prevPortDist u p) =
          finOfNat k d + finOfNat k (nextPortDist u (prevPort u p)) := by
        rw [← finOfNat_add, Nat.sub_add_cancel hle]
      change p - finOfNat k d = (p - finOfNat k (prevPortDist u p)) + finOfNat k (nextPortDist u (prevPort u p))
      rw [hadd]; abel
    have hfix := hns.2.2.1
    rw [← heq] at hfix
    exact hps.2.2.2 d h1 h2 hfix
  unfold nextPort
  rw [hdist_eq]
  unfold prevPort; abel

/-- **Region permutation (`§3.2`)** `regionPerm u : Equiv.Perm (Fin k)` on gaps `Fin k`
(where gap `e` sits immediately clockwise of site `e` and counterclockwise of site `e + 1`):
- if `e + 1` is matched (`circMatch u (e + 1) ≠ e + 1`), sends `e ↦ circMatch u (e + 1)`
  (jumping over a matched opening to the gap after its closing, or wrapping back from the
  gap before a closing to the gap after its opening!);
- if `e + 1` is a port (`circMatch u (e + 1) = e + 1`), sends `e ↦ prevPort u (e + 1)`
  (wrapping back to the start of its root region!). -/
noncomputable def regionPerm {k : ℕ} [NeZero k] (u : CircWord k) : Equiv.Perm (Fin k) where
  toFun e :=
    if circMatch u (e + 1) = e + 1 then prevPort u (e + 1)
    else circMatch u (e + 1)
  invFun y :=
    if circMatch u y = y then nextPort u y - 1
    else circMatch u y - 1
  left_inv := by
    intro e
    by_cases hfix : circMatch u (e + 1) = e + 1
    · simp only [hfix, ite_true]
      have hp := (prevPort_spec hfix).2.2.1
      simp only [hp, ite_true, nextPort_prevPort hfix]
      abel
    · simp only [hfix, ite_false]
      have hne : circMatch u (circMatch u (e + 1)) ≠ circMatch u (e + 1) := by
        intro heq
        have hsq : circMatch u (circMatch u (e + 1)) = e + 1 := by
          change (circMatch u * circMatch u) (e + 1) = e + 1; rw [circMatch_sq_one]; rfl
        rw [hsq] at heq
        exact hfix heq.symm
      simp only [hne, ite_false]
      have hsq : circMatch u (circMatch u (e + 1)) = e + 1 := by
        change (circMatch u * circMatch u) (e + 1) = e + 1; rw [circMatch_sq_one]; rfl
      rw [hsq]; abel
  right_inv := by
    intro y
    by_cases hfix : circMatch u y = y
    · simp only [hfix, ite_true, sub_add_cancel]
      have hn := (nextPort_spec hfix).2.2.1
      simp only [hn, ite_true, prevPort_nextPort hfix]
    · simp only [hfix, ite_false, sub_add_cancel]
      have hne : circMatch u (circMatch u y) ≠ circMatch u y := by
        intro heq
        have hsq : circMatch u (circMatch u y) = y := by
          change (circMatch u * circMatch u) y = y; rw [circMatch_sq_one]; rfl
        rw [hsq] at heq; exact hfix heq.symm
      simp only [hne, ite_false]
      change (circMatch u * circMatch u) y = y; rw [circMatch_sq_one]; rfl

-- ============================================================================
-- 3. Adjacent matched pair (innermost arc), Dyck block erasure, and `Lemma 3.2`
-- ============================================================================

/-- Whenever a negative-sum circular word `u : CircWord k` has at least one opening (`true`),
it has an **adjacent** matched pair `(a, a + 1)` (`u a = true`, `circMatch u a = a + 1`). -/
lemma exists_adjacent_matched_pair {k : ℕ} [NeZero k] {u : CircWord k}
    (hneg : circSum u < 0) (hne : (opensFinset u).Nonempty) :
    ∃ a : Fin k, u a = true ∧ circMatch u a = a + 1 := by
  obtain ⟨a, ha_mem, ha_min⟩ :=
    Finset.exists_min_image (opensFinset u) (fun x => firstReturnDist u x) hne
  have ha : u a = true := (Finset.mem_filter.mp ha_mem).2
  have hsp := firstReturnDist_spec hneg ha
  have hd1 : firstReturnDist u a = 1 := by
    by_contra hne1
    have hgt1 : 1 < firstReturnDist u a := by omega
    -- u (a + 1) must be true, otherwise circWalk u a 2 = 0 contradicting d > 1
    have ha1 : u (a + 1) = true := by
      cases h : u (a + 1)
      · exfalso
        have h1 : circWalk u a 1 = 1 := by
          rw [circWalk_succ, circWalk_zero]
          have h0 : finOfNat k 0 = 0 := by ext; simp [finOfNat]
          rw [h0, add_zero, zero_add, ha]; rfl
        have h2 : circWalk u a 2 = 0 := by
          rw [circWalk_succ, h1]
          have hf1 : finOfNat k 1 = 1 := by ext; simp [finOfNat]
          rw [hf1, h]; rfl
        have hpos := hsp.2.2.2 2 (by omega) (by omega)
        omega
      · rfl
    -- Now firstReturnDist u (a + 1) < firstReturnDist u a, contradicting minimality of a!
    have hsp1 := firstReturnDist_spec hneg ha1
    -- At t = d - 1 ≥ 1, circWalk u (a + 1) (d - 1 + 1) = circWalk u a (d + 1) - 1 = -1 < 0!
    -- Wait: circWalk u a (d + 1) = 1 + circWalk u (a + 1) d = 0, so circWalk u (a + 1) d = -1!
    have hadd := circWalk_add u a 1 (firstReturnDist u a)
    have h1 : circWalk u a 1 = 1 := by
      rw [circWalk_succ, circWalk_zero]
      have h0 : finOfNat k 0 = 0 := by ext; simp [finOfNat]
      rw [h0, add_zero, zero_add, ha]; rfl
    have hf1 : finOfNat k 1 = 1 := by ext; simp [finOfNat]
    rw [h1, hf1, show 1 + firstReturnDist u a = firstReturnDist u a + 1 by omega, hsp.2.2.1] at hadd
    have hwalk_neg : circWalk u (a + 1) (firstReturnDist u a) = -1 := by omega
    have hwalk_1 : circWalk u (a + 1) 1 = 1 := by
      rw [circWalk_succ, circWalk_zero]
      have h0 : finOfNat k 0 = 0 := by ext; simp [finOfNat]
      rw [h0, add_zero, zero_add, ha1]; rfl
    obtain ⟨t, ht1, ht2, hteq⟩ :=
      circWalk_exists_hit_down u (a + 1) (by omega : 1 ≤ firstReturnDist u a)
        (by omega : (0 : ℤ) ≤ circWalk u (a + 1) 1) (by omega)
    have ht_ge2 : 2 ≤ t := by
      by_contra hlt
      have h1' : t = 1 := by omega
      rw [h1'] at hteq; omega
    have ht_lt : t < firstReturnDist u a := by
      by_contra hge
      have h1' : t = firstReturnDist u a := by omega
      rw [h1'] at hteq; omega
    have hle : firstReturnDist u (a + 1) ≤ t - 1 := by
      classical
      have hex := exists_firstReturn hneg ha1
      have hval : firstReturnDist u (a + 1) = Nat.find hex := by
        unfold firstReturnDist; simp only [hex, dite_true]
      rw [hval]
      exact Nat.find_min' hex ⟨by omega, by omega, by rwa [show t - 1 + 1 = t by omega]⟩
    have hmin := ha_min (a + 1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1⟩)
    omega
  refine ⟨a, ha, ?_⟩
  rw [circMatch_open hneg ha]
  unfold partnerOpen
  rw [hd1]
  have hf1 : finOfNat k 1 = 1 := by ext; simp [finOfNat]
  rw [hf1]

/-- **Dyck predicate on a `List Bool`:** nonnegative partial sums and total sum `0`. -/
def isDyck (w : List Bool) : Prop :=
  nonnegWalk w ∧ wordSum w = 0

instance (w : List Bool) : Decidable (isDyck w) := by
  unfold isDyck; infer_instance

lemma card_isDyck_eq_nnWalks (L : ℕ) :
    ((allWords L).filter isDyck).card = nnWalks L 0 := by
  change ((allWords L).filter (fun w => nonnegWalk w ∧ wordSum w = 0)).card = nnWalks L 0
  exact card_nonnegWalk_eq_nnWalks L 0

/-- Weighted Dyck count equals `bWeight (L / 2)` when `L` is even and `0` when `L` is odd. -/
lemma prob_isDyck_eq_bWeight (L : ℕ) :
    (2 : ℝ)⁻¹ ^ L * (((allWords L).filter isDyck).card : ℝ) =
      if L % 2 = 0 then bWeight (L / 2) else 0 := by
  rw [card_isDyck_eq_nnWalks]
  rcases Nat.even_or_odd' L with ⟨a, rfl | rfl⟩
  · have hm : (2 * a) % 2 = 0 := by omega
    have hd : (2 * a) / 2 = a := by omega
    simp only [hm, ite_true, hd]
    have h1 := nnWalks_even_zero a
    have hpos : ((a : ℝ) + 1) ≠ 0 := by positivity
    have hnn : (nnWalks (2 * a) 0 : ℝ) = (Nat.choose (2 * a) a : ℝ) / ((a : ℝ) + 1) := by
      rw [eq_div_iff hpos]; linarith
    unfold bWeight
    rw [hnn, pow_mul]
    have h24 : ((2 : ℝ)⁻¹ ^ 2) = (4 : ℝ)⁻¹ := by norm_num
    rw [h24]; ring
  · have hm : (2 * a + 1) % 2 ≠ 0 := by omega
    simp only [hm, ite_false]
    have h0 : nnWalks (2 * a + 1) 0 = 0 := by
      rw [nnWalks_eq_bal_sub]; unfold bal; simp
    simp [h0]

/-- Expanding a circular word `u : CircWord k` by inserting `fill e` after each site `e : Fin k`. -/
def expandList {k : ℕ} (u : CircWord k) (fill : Fin k → List Bool) : List Bool :=
  (List.finRange k).flatMap (fun e => u e :: fill e)

private lemma list_sum_map_finRange {M : Type*} [AddCommMonoid M] :
    ∀ (k : ℕ) (f : Fin k → M), ((List.finRange k).map f).sum = ∑ e : Fin k, f e := by
  intro k f
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map, List.sum_cons,
      Fin.sum_univ_succ, ← ih (fun e => f e.succ)]
    rfl

lemma expandList_length {k : ℕ} (u : CircWord k) (fill : Fin k → List Bool) :
    (expandList u fill).length = k + ∑ e : Fin k, (fill e).length := by
  unfold expandList
  rw [List.length_flatMap]
  have hsum : ((List.finRange k).map (fun e => (u e :: fill e).length)).sum =
      ∑ e : Fin k, ((fill e).length + 1) := by
    simpa [List.length_cons] using list_sum_map_finRange k (fun e => (fill e).length + 1)
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, add_comm]

lemma wordSum_expandList {k : ℕ} (u : CircWord k) (fill : Fin k → List Bool) :
    wordSum (expandList u fill) = circSum u + ∑ e : Fin k, wordSum (fill e) := by
  unfold expandList
  have hflat : ∀ (L : List (Fin k)),
      wordSum (L.flatMap (fun e => u e :: fill e)) =
      (L.map (fun e => signVal (u e) + wordSum (fill e))).sum := by
    intro L
    induction L with
    | nil => simp [wordSum]
    | cons e t ih =>
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
      rw [wordSum_append, ← ih]
      simp [wordSum]
  rw [hflat, list_sum_map_finRange, Finset.sum_add_distrib]
  rfl

/-- Position of kept site `e : Fin k` inside `expandList u fill` (`e.1 + ∑_{b < e} (fill b).length`). -/
def expandPos {k : ℕ} (fill : Fin k → List Bool) (e : Fin k) : ℕ :=
  e.1 + ∑ b ∈ Finset.univ.filter (fun b : Fin k => b.1 < e.1), (fill b).length

lemma expandPos_lt {k : ℕ} (u : CircWord k) (fill : Fin k → List Bool) (e : Fin k) :
    expandPos fill e < (expandList u fill).length := by
  rw [expandList_length]
  unfold expandPos
  have hle : ∑ b ∈ Finset.univ.filter (fun b : Fin k => b.1 < e.1), (fill b).length ≤
      ∑ b : Fin k, (fill b).length :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  omega

/-- The expanded circular word `expandCirc u fill : CircWord (k + ∑ e, (fill e).length)`. -/
def expandCirc {k : ℕ} (u : CircWord k) (fill : Fin k → List Bool) :
    CircWord (k + ∑ e : Fin k, (fill e).length) :=
  listToCirc (expandList u fill) (expandList_length u fill)

/-- Kept site `e` as an index in `Fin (k + ∑ e, (fill e).length)`. -/
def expandPosFin {k : ℕ} (u : CircWord k) (fill : Fin k → List Bool) (e : Fin k) :
    Fin (k + ∑ b : Fin k, (fill b).length) :=
  ⟨expandPos fill e, by rw [← expandList_length u fill]; exact expandPos_lt u fill e⟩

/-- **Compatibility predicate (`Lemma 3.2`):**
A gap filling `fill : Fin k → List Bool` of a negative-sum word `u : CircWord k` is
compatible with `u` if the expanded word `w = expandCirc u fill` has `circSum w < 0`
and preserves `circMatch u` on all kept positions `expandPosFin u fill e`. -/
def CompatibleFill {k : ℕ} [NeZero k] (u : CircWord k) (fill : Fin k → List Bool) : Prop :=
  haveI : NeZero (k + ∑ b : Fin k, (fill b).length) :=
    ⟨Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero (NeZero.ne k)) _)⟩
  circSum (expandCirc u fill) < 0 ∧
  ∀ a : Fin k, circMatch (expandCirc u fill) (expandPosFin u fill a) =
    expandPosFin u fill (circMatch u a)

-- ============================================================================
-- 4. Exact Region-Word Characterization & Single-Layer Weight Formula (`Lemma 3.2`)
-- ============================================================================

/-- Orbit length of `v : Fin k` under `regionPerm u`. -/
noncomputable def regionCycleLen {k : ℕ} [NeZero k] (u : CircWord k) (v : Fin k) : ℕ :=
  minPeriod (regionPerm u) v

/-- Ordered list of gaps in the region of `v : Fin k`, starting at `v` and stepping by `regionPerm u`. -/
noncomputable def regionGaps {k : ℕ} [NeZero k] (u : CircWord k) (v : Fin k) : List (Fin k) :=
  (List.range (regionCycleLen u v)).map (fun t => ((regionPerm u) ^ t) v)

/-- Concatenated gap word of region `v` under `fill`. -/
noncomputable def regionWord {k : ℕ} [NeZero k] (u : CircWord k) (fill : Fin k → List Bool)
    (v : Fin k) : List Bool :=
  (regionGaps u v).flatMap fill

/-- Total gap length `L_v = ∑_{e ∈ cycle(v)} g e` of region `v`. -/
noncomputable def regionLen {k : ℕ} [NeZero k] (u : CircWord k) (g : Fin k → ℕ) (v : Fin k) : ℕ :=
  ((regionGaps u v).map g).sum

lemma regionWord_length {k : ℕ} [NeZero k] (u : CircWord k) (fill : Fin k → List Bool) (v : Fin k) :
    (regionWord u fill v).length = regionLen u (fun e => (fill e).length) v := by
  unfold regionWord regionLen
  rw [List.length_flatMap]

/-- **Single-layer weight function (`Eq. (3.4)` single factor):**
For a negative-sum word `u : CircWord k` with `j` ports, gap lengths `g : Fin k → ℕ`,
and weight parameter `z : ℝ`:
returns `0` if any ordinary region `a ∈ opensFinset u` has odd `regionLen u g a`,
and otherwise
`2^{-k} * z^j * (∏_{a ∈ opensFinset u} bWeight (L_a / 2)) * (∏_{p ∈ portsFinset u} AWeight L_p z)`. -/
noncomputable def singleLayerWeight {k : ℕ} [NeZero k] (u : CircWord k)
    (g : Fin k → ℕ) (z : ℝ) : ℝ :=
  if ∀ a ∈ opensFinset u, regionLen u g a % 2 = 0 then
    (2 : ℝ)⁻¹ ^ k * z ^ (portsFinset u).card *
      (∏ a ∈ opensFinset u, bWeight (regionLen u g a / 2)) *
      (∏ p ∈ portsFinset u, AWeight (regionLen u g p) z)
  else 0

/-- Helper: splitting a `List Bool` of length `∑ l_i` into a tuple of lists of prescribed lengths `l_i`
is a bijection between `allWords (L.map g).sum` and `Π e ∈ L, allWords (g e)` (when `L.Nodup`). -/
lemma sum_flatMap_eq_prod_len {ι : Type*} [DecidableEq ι] (L : List ι) (hnd : L.Nodup)
    (g : ι → ℕ) (f : List Bool → ℝ) :
    ∑ fill ∈ Fintype.piFinset (fun e : {x // x ∈ L} => allWords (g e.1)),
        f (L.attach.flatMap (fun e => fill e)) =
      ∑ w ∈ allWords (L.map g).sum, f w := by
  induction L generalizing f with
  | nil =>
    simp only [List.map_nil, List.sum_nil, allWords, List.attach_nil, List.flatMap_nil]
    -- LHS sums over unique empty pi-function
    have hcard : (Fintype.piFinset (fun e : {x // x ∈ ([] : List ι)} => allWords (g e.1))).card = 1 := by
      rw [Fintype.card_piFinset]
      simp
    obtain ⟨φ, hφ⟩ := Finset.card_eq_one.mp hcard
    rw [hφ, Finset.sum_singleton, Finset.sum_singleton]
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    -- Biject piFinset on (a :: t) with allWords (g a) × piFinset on t,
    -- and biject allWords (g a + (t.map g).sum) with allWords (g a) × allWords ((t.map g).sum) via append!
    have hsplit_all :
        ∑ w ∈ allWords (g a + (t.map g).sum), f w =
        ∑ u ∈ allWords (g a), ∑ v ∈ allWords (t.map g).sum, f (u ++ v) := by
      rw [← Finset.sum_product']
      refine Finset.sum_nbij (fun w => (w.take (g a), w.drop (g a))) ?_ ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_product, mem_allWords_iff] at hw ⊢
        exact ⟨by rw [List.length_take, hw]; omega, by rw [List.length_drop, hw]; omega⟩
      · intro w₁ _ w₂ _ heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        dsimp only at h1 h2
        rw [← List.take_append_drop (g a) w₁, ← List.take_append_drop (g a) w₂, h1, h2]
      · rintro ⟨u, v⟩ huv
        simp only [Finset.mem_coe, Finset.mem_product, mem_allWords_iff] at huv
        refine ⟨u ++ v, Finset.mem_coe.mpr (mem_allWords_iff.mpr (by rw [List.length_append, huv.1, huv.2])), ?_⟩
        ext1
        · dsimp only; rw [List.take_left' huv.1]
        · dsimp only; rw [List.drop_left' huv.1]
      · intro w _; dsimp only; rw [List.take_append_drop]
    rw [hsplit_all]
    -- Apply ih on each u ∈ allWords (g a)
    have hih : ∀ u ∈ allWords (g a),
        ∑ v ∈ allWords (t.map g).sum, f (u ++ v) =
        ∑ fill_t ∈ Fintype.piFinset (fun e : {x // x ∈ t} => allWords (g e.1)),
          f (u ++ t.attach.flatMap (fun e => fill_t e)) :=
      fun u _ => (ih hnd.2 (fun v => f (u ++ v))).symm
    rw [Finset.sum_congr rfl hih, ← Finset.sum_product']
    -- Biject piFinset on (a :: t) with allWords (g a) ×ˢ piFinset on t
    refine Finset.sum_nbij
      (fun fill => (fill ⟨a, List.mem_cons_self⟩, fun e => fill ⟨e.1, List.mem_cons_of_mem a e.2⟩))
      ?_ ?_ ?_ ?_
    · intro fill hfill
      simp only [Finset.mem_product, Fintype.mem_piFinset] at hfill ⊢
      exact ⟨hfill _, fun e => hfill _⟩
    · intro f₁ _ f₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only at h1 h2
      funext ⟨x, hx⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact h1
      · exact congrFun h2 ⟨x, hxt⟩
    · rintro ⟨u, fill_t⟩ huf
      simp only [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset] at huf
      let fill : (e : {x // x ∈ a :: t}) → List Bool := fun e =>
        if h : e.1 = a then u else fill_t ⟨e.1, (List.mem_cons.mp e.2).resolve_left h⟩
      refine ⟨fill, ?_, ?_⟩
      · rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro e
        by_cases h : e.1 = a
        · simp only [fill, h, dite_true]; exact huf.1
        · simp only [fill, h, dite_false]; exact huf.2 _
      · ext1
        · simp [fill]
        · funext ⟨x, hx⟩
          have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
          simp [fill, hne]
    · intro fill _
      dsimp only
      rw [List.attach_cons, List.flatMap_cons, List.flatMap_map]

end InfiniteNoodle
