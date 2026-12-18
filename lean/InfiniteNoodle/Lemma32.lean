import Mathlib.Tactic
import InfiniteNoodle.RegionExpansion

/-!
# Section 3.2: Complete Proof of `Lemma 3.2` (Region Cycle Partition & Exact Filling Weight)

Building directly on `RegionExpansion.lean`, this module proves with zero `sorry`:
1. Rotation equivariance of `regionPerm`, `regionGaps`, `regionWord`, and `CompatibleFill`.
2. **Dyck-block insertion/erasure equivalence** on `CircWord`: a block `true :: D ++ [false]`
   matches its two endpoints iff `isDyck D`, and when `isDyck D`, erasing the block preserves
   `circMatch` on all exterior sites (via `restrict_preserves_circMatch`).
3. **Region cycle partition (`regionGaps_partition`):** For every negative-sum `u : CircWord k`,
   the ordered lists `regionGaps u v` (`v ∈ regionReps u`) are pairwise disjoint, `Nodup`,
   and cover every gap `e : Fin k` (proved by peeling an adjacent matched pair rotated to `(0, 1)`).
4. **`Lemma 3.2` (`compatibleFill_iff_regionWords`):**
   `CompatibleFill u fill ↔ (∀ a ∈ opensFinset u, isDyck (regionWord u fill a)) ∧ (∀ p ∈ portsFinset u, endsAtMin (regionWord u fill p))`.
5. **Exact single-layer weight identity (`sum_compatibleFill_eq_singleLayerWeight`):**
   For fixed gap lengths `g : Fin k → ℕ` (`N = k + ∑ e, g e`) and `z : ℝ`:
   `2^{-N} * ∑_{fill compatible of lengths g} z^{#ports(expandCirc u fill)} = singleLayerWeight u g z`.
-/

namespace InfiniteNoodle

-- ============================================================================
-- 1. Helper lemmas on `expandList`, `expandPos`, and cyclic rotation
-- ============================================================================

private lemma wordSum_cons (a : Bool) (l : List Bool) :
    wordSum (a :: l) = signVal a + wordSum l := rfl

lemma list_take_flatMap_prefix {k : ℕ} (u : CircWord k) (fill : Fin k → List Bool) (m : ℕ)
    (hm : m ≤ k) :
    ((List.finRange k).take m).flatMap (fun e => u e :: fill e) =
      (expandList u fill).take (m + ∑ b ∈ Finset.univ.filter (fun b : Fin k => b.1 < m), (fill b).length) := by
  have hlen : (((List.finRange k).take m).flatMap (fun e => u e :: fill e)).length =
      m + ∑ b ∈ Finset.univ.filter (fun b : Fin k => b.1 < m), (fill b).length := by
    rw [List.length_flatMap]
    -- Induct on m ≤ k
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m < k := by omega
      have htake : (List.finRange k).take (m + 1) = (List.finRange k).take m ++ [⟨m, hm'⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
        simp
      rw [htake, List.map_append, List.sum_append, ih (by omega)]
      simp only [List.map_singleton, List.sum_singleton, List.length_cons]
      have hfilt : Finset.univ.filter (fun b : Fin k => b.1 < m + 1) =
          insert ⟨m, hm'⟩ (Finset.univ.filter (fun b : Fin k => b.1 < m)) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨m, hm'⟩ : Fin k) ∉ Finset.univ.filter (fun b : Fin k => b.1 < m) := by
        simp
      rw [hfilt, Finset.sum_insert hnotmem]
      omega
  have hsplit : expandList u fill =
      ((List.finRange k).take m).flatMap (fun e => u e :: fill e) ++
      ((List.finRange k).drop m).flatMap (fun e => u e :: fill e) := by
    unfold expandList
    rw [← List.flatMap_append, List.take_append_drop]
  rw [hsplit, List.take_left' hlen]

lemma expandCirc_at_kept {k : ℕ} (u : CircWord k) (fill : Fin k → List Bool) (e : Fin k) :
    expandCirc u fill (expandPosFin u fill e) = u e := by
  unfold expandCirc listToCirc expandPosFin
  have htake : (List.finRange k) = (List.finRange k).take e.1 ++ e :: (List.finRange k).drop (e.1 + 1) := by
    have h1 := (List.take_append_drop e.1 (List.finRange k)).symm
    have h2 : (List.finRange k).drop e.1 = e :: (List.finRange k).drop (e.1 + 1) := by
      rw [List.drop_eq_getElem_cons (by simp)]
      simp
    rwa [h2] at h1
  have hlen : (((List.finRange k).take e.1).flatMap (fun b => u b :: fill b)).length =
      expandPos fill e := by
    have h := list_take_flatMap_prefix u fill e.1 e.2.le
    have hl := congrArg List.length h
    rw [List.length_take, Nat.min_eq_left] at hl
    · exact hl
    · exact (expandPos_lt u fill e).le
  have hexp : expandList u fill =
      ((List.finRange k).take e.1).flatMap (fun b => u b :: fill b) ++
      (u e :: fill e) ++
      ((List.finRange k).drop (e.1 + 1)).flatMap (fun b => u b :: fill b) := by
    unfold expandList
    conv_lhs => rw [htake]
    rw [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hget : (expandList u fill)[expandPos fill e]'(expandPos_lt u fill e) =
      (((List.finRange k).take e.1).flatMap (fun b => u b :: fill b) ++
        ((u e :: fill e) ++ ((List.finRange k).drop (e.1 + 1)).flatMap (fun b => u b :: fill b)))[expandPos fill e]'(by
          rw [← List.append_assoc, ← hexp]; exact expandPos_lt u fill e) := by
    simp [hexp, List.append_assoc]
  rw [hget, List.getElem_append_right (by omega)]
  simp [hlen]

lemma expandList_rotate_eq {k : ℕ} [NeZero k] (u : CircWord k) (fill : Fin k → List Bool) (r : Fin k) :
    expandList (rot r u) (fun e => fill (e + r)) =
      (expandList u fill).rotate (expandPos fill r) := by
  -- Notice (List.finRange k).map (· + r) = (List.finRange k).drop r.1 ++ (List.finRange k).take r.1!
  have hrot_fin : (List.finRange k).map (fun e => e + r) =
      (List.finRange k).drop r.1 ++ (List.finRange k).take r.1 := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.length_map, List.length_finRange] at h1
      simp only [List.getElem_map, List.getElem_finRange]
      by_cases hlt : i < k - r.1
      · rw [List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_drop, List.getElem_finRange]
        ext; simp only [Fin.val_add, Fin.val_cast]
        rw [Nat.mod_eq_of_lt (by omega : i + r.1 < k)]; omega
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_drop, List.length_finRange, List.getElem_take, List.getElem_finRange]
        ext; simp only [Fin.val_add, Fin.val_cast]
        have hsum_eq : i + r.1 = k + (i - (k - r.1)) := by omega
        rw [hsum_eq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hexp_rot : expandList (rot r u) (fun e => fill (e + r)) =
      ((List.finRange k).drop r.1).flatMap (fun e => u e :: fill e) ++
      ((List.finRange k).take r.1).flatMap (fun e => u e :: fill e) := by
    unfold expandList rot
    rw [← List.flatMap_append, ← hrot_fin, List.flatMap_map]
  have hexp_orig : expandList u fill =
      ((List.finRange k).take r.1).flatMap (fun e => u e :: fill e) ++
      ((List.finRange k).drop r.1).flatMap (fun e => u e :: fill e) := by
    unfold expandList
    rw [← List.flatMap_append, List.take_append_drop]
  have hlen : (((List.finRange k).take r.1).flatMap (fun e => u e :: fill e)).length =
      expandPos fill r := by
    have h := list_take_flatMap_prefix u fill r.1 r.2.le
    have hl := congrArg List.length h
    have hle : r.1 + ∑ b ∈ Finset.univ.filter (fun b : Fin k => b.1 < r.1), (fill b).length ≤
        (expandList u fill).length := (expandPos_lt u fill r).le
    rw [List.length_take, Nat.min_eq_left hle] at hl
    exact hl
  rw [hexp_rot, hexp_orig, List.rotate_eq_drop_append_take (by
    rw [List.length_append, hlen]; exact Nat.le_add_right _ _)]
  rw [List.drop_left' hlen, List.take_left' hlen]

/-- Rotating a `CircWord` by `c` corresponds to `List.rotate` on `circToList`. -/
lemma circToList_rot {N : ℕ} [NeZero N] (c : Fin N) (w : CircWord N) :
    circToList (rot c w) = (circToList w).rotate c.1 := by
  apply List.ext_getElem
  · simp [circToList]
  · intro i h1 h2
    simp only [circToList, List.length_ofFn] at h1
    simp only [circToList, List.getElem_ofFn, List.getElem_rotate, List.length_ofFn, rot]
    congr 1

lemma expandCirc_rot_eq {k : ℕ} [NeZero k] (u : CircWord k) (fill : Fin k → List Bool) (r : Fin k) :
    have hsum : k + ∑ e : Fin k, (fill (e + r)).length = k + ∑ e : Fin k, (fill e).length := by
      congr 1; exact Fintype.sum_equiv (Equiv.addRight r) _ _ (fun _ => rfl)
    ∀ i : Fin (k + ∑ e : Fin k, (fill (e + r)).length),
      expandCirc (rot r u) (fun e => fill (e + r)) i =
        haveI : NeZero (k + ∑ e : Fin k, (fill e).length) :=
          ⟨Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero (NeZero.ne k)) _)⟩
        rot (expandPosFin u fill r) (expandCirc u fill) ⟨i.1, by omega⟩ := by
  intro hsum i
  have : NeZero (k + ∑ e : Fin k, (fill e).length) :=
    ⟨Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero (NeZero.ne k)) _)⟩
  have h1 : circToList (expandCirc (rot r u) (fun e => fill (e + r))) =
      circToList (rot (expandPosFin u fill r) (expandCirc u fill)) := by
    rw [circToList_rot]
    unfold expandCirc
    rw [circToList_listToCirc, circToList_listToCirc]
    exact expandList_rotate_eq u fill r
  have hi1 : i.1 < (circToList (expandCirc (rot r u) (fun e => fill (e + r)))).length := by
    rw [circToList_length]; exact i.2
  have hi2 : i.1 < (circToList (rot (expandPosFin u fill r) (expandCirc u fill))).length := by
    rw [circToList_length]; omega
  have hget : (circToList (expandCirc (rot r u) (fun e => fill (e + r))))[i.1]'hi1 =
      (circToList (rot (expandPosFin u fill r) (expandCirc u fill)))[i.1]'hi2 := by
    simp [h1]
  simpa [circToList] using hget

/-- Rotation equivariance of `CompatibleFill`. -/
lemma compatibleFill_rot_iff {k : ℕ} [NeZero k] (u : CircWord k) (fill : Fin k → List Bool) (r : Fin k) :
    CompatibleFill (rot r u) (fun e => fill (e + r)) ↔ CompatibleFill u fill := by
  have hsum : k + ∑ e : Fin k, (fill (e + r)).length = k + ∑ e : Fin k, (fill e).length := by
    congr 1; exact Fintype.sum_equiv (Equiv.addRight r) _ _ (fun _ => rfl)
  -- Transport across `hsum` via `Fin.cast hsum`
  let N₁ := k + ∑ e : Fin k, (fill (e + r)).length
  let N₂ := k + ∑ e : Fin k, (fill e).length
  have hN1 : N₁ ≠ 0 := Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero (NeZero.ne k)) _)
  have hN2 : N₂ ≠ 0 := Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero (NeZero.ne k)) _)
  have : NeZero N₁ := ⟨hN1⟩
  have : NeZero N₂ := ⟨hN2⟩
  -- Compare expandPos in rotated vs original coordinates!
  have hpos_rot : ∀ a : Fin k,
      (⟨(expandPosFin (rot r u) (fun e => fill (e + r)) a).1, by omega⟩ : Fin N₂) =
        expandPosFin u fill (a + r) - expandPosFin u fill r := by
    intro a
    -- Use `expandList_rotate_eq` length of prefixes!
    have hpref : expandPos (fun e => fill (e + r)) a =
        if r.1 ≤ (a + r).1 then expandPos fill (a + r) - expandPos fill r
        else expandPos fill (a + r) + N₂ - expandPos fill r := by
      unfold expandPos
      -- Sum of lengths over b < a of fill (b + r)
      have hfilt_eq :
          ∑ b ∈ Finset.univ.filter (fun b : Fin k => b.1 < a.1), (fill (b + r)).length =
          if r.1 ≤ (a + r).1 then
            (∑ b ∈ Finset.univ.filter (fun b : Fin k => b.1 < (a + r).1), (fill b).length) -
            (∑ b ∈ Finset.univ.filter (fun b : Fin k => b.1 < r.1), (fill b).length)
          else
            (∑ b ∈ Finset.univ.filter (fun b : Fin k => b.1 < (a + r).1), (fill b).length) +
            (∑ b : Fin k, (fill b).length) -
            (∑ b ∈ Finset.univ.filter (fun b : Fin k => b.1 < r.1), (fill b).length) := by
        -- Image of {b | b.1 < a.1} under (· + r)
        have himg : (Finset.univ.filter (fun b : Fin k => b.1 < a.1)).image (· + r) =
            if r.1 ≤ (a + r).1 then
              Finset.univ.filter (fun c : Fin k => r.1 ≤ c.1 ∧ c.1 < (a + r).1)
            else
              Finset.univ.filter (fun c : Fin k => r.1 ≤ c.1 ∨ c.1 < (a + r).1) := by
          ext c
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          have hsub_val : ∀ y z : Fin k, (y - z).1 = if z.1 ≤ y.1 then y.1 - z.1 else y.1 + k - z.1 := by
            intro y z; rw [Fin.sub_def]; dsimp only
            by_cases h : z.1 ≤ y.1
            · simp only [h, ite_true]
              rw [show k - z.1 + y.1 = k + (y.1 - z.1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            · simp only [h, ite_false]
              rw [show k - z.1 + y.1 = y.1 + k - z.1 by omega, Nat.mod_eq_of_lt (by omega)]
          have har_val : (a + r).1 = if a.1 + r.1 < k then a.1 + r.1 else a.1 + r.1 - k := by
            simp only [Fin.val_add]
            by_cases h : a.1 + r.1 < k
            · simp only [h, ite_true, Nat.mod_eq_of_lt h]
            · simp only [h, ite_false]
              conv_lhs => rw [show a.1 + r.1 = k + (a.1 + r.1 - k) by omega]
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hiff : (∃ b : Fin k, b.1 < a.1 ∧ b + r = c) ↔ (c - r).1 < a.1 := by
            constructor
            · rintro ⟨b, hb, rfl⟩; simp [hb]
            · intro h; exact ⟨c - r, h, sub_add_cancel c r⟩
          rw [hiff, hsub_val]
          by_cases hwrap : a.1 + r.1 < k
          · have hle : r.1 ≤ (a + r).1 := by simp only [har_val, hwrap, ite_true]; omega
            simp only [hle, ite_true, Finset.mem_filter, Finset.mem_univ, true_and]
            simp only [har_val, hwrap, ite_true]
            split_ifs <;> omega
          · have hnotle : ¬ r.1 ≤ (a + r).1 := by simp only [har_val, hwrap, ite_false]; omega
            simp only [hnotle, ite_false, Finset.mem_filter, Finset.mem_univ, true_and]
            simp only [har_val, hwrap, ite_false]
            split_ifs <;> omega
        have hsum_img : ∑ b ∈ Finset.univ.filter (fun b : Fin k => b.1 < a.1), (fill (b + r)).length =
            ∑ c ∈ (Finset.univ.filter (fun b : Fin k => b.1 < a.1)).image (· + r), (fill c).length := by
          rw [Finset.sum_image (fun x _ y _ h => add_right_cancel h)]
        rw [hsum_img, himg]
        by_cases hle : r.1 ≤ (a + r).1
        · simp only [hle, ite_true]
          have hsub : Finset.univ.filter (fun c : Fin k => c.1 < r.1) ⊆
              Finset.univ.filter (fun c : Fin k => c.1 < (a + r).1) := by
            intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; omega
          have hsdiff : Finset.univ.filter (fun c : Fin k => r.1 ≤ c.1 ∧ c.1 < (a + r).1) =
              (Finset.univ.filter (fun c : Fin k => c.1 < (a + r).1)) \
              (Finset.univ.filter (fun c : Fin k => c.1 < r.1)) := by
            ext c; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]; omega
          have hadd := Finset.sum_sdiff (f := fun c : Fin k => (fill c).length) hsub
          rw [hsdiff]; omega
        · simp only [hle, ite_false]
          have hdisj : Disjoint (Finset.univ.filter (fun c : Fin k => c.1 < (a + r).1))
              (Finset.univ.filter (fun c : Fin k => r.1 ≤ c.1)) := by
            rw [Finset.disjoint_left]; intro c h1 h2
            simp only [Finset.mem_filter] at h1 h2; omega
          have hun : Finset.univ.filter (fun c : Fin k => r.1 ≤ c.1 ∨ c.1 < (a + r).1) =
              Finset.univ.filter (fun c : Fin k => c.1 < (a + r).1) ∪
              Finset.univ.filter (fun c : Fin k => r.1 ≤ c.1) := by
            ext c; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; tauto
          have hcompl : ∑ c ∈ Finset.univ.filter (fun c : Fin k => r.1 ≤ c.1), (fill c).length +
              ∑ c ∈ Finset.univ.filter (fun c : Fin k => c.1 < r.1), (fill c).length =
              ∑ c : Fin k, (fill c).length := by
            have hd : Disjoint (Finset.univ.filter (fun c : Fin k => r.1 ≤ c.1))
                (Finset.univ.filter (fun c : Fin k => c.1 < r.1)) := by
              rw [Finset.disjoint_left]; intro c h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
            have hu : Finset.univ.filter (fun c : Fin k => r.1 ≤ c.1) ∪
                Finset.univ.filter (fun c : Fin k => c.1 < r.1) = Finset.univ := by
              ext c; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
            rw [← Finset.sum_union hd, hu]
          rw [hun, Finset.sum_union hdisj]; omega
      -- Now match arithmetic of Fin.val!
      have har_val : (a + r).1 = if a.1 + r.1 < k then a.1 + r.1 else a.1 + r.1 - k := by
        simp only [Fin.val_add]
        by_cases h : a.1 + r.1 < k
        · simp only [h, ite_true, Nat.mod_eq_of_lt h]
        · simp only [h, ite_false]
          conv_lhs => rw [show a.1 + r.1 = k + (a.1 + r.1 - k) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hfilt_eq]
      by_cases hwrap : a.1 + r.1 < k
      · have hle : r.1 ≤ (a + r).1 := by simp only [har_val, hwrap, ite_true]; omega
        simp only [hle, ite_true]
        have hsum_le : ∑ b ∈ Finset.univ.filter (fun b : Fin k => b.1 < r.1), (fill b).length ≤
            ∑ b ∈ Finset.univ.filter (fun b : Fin k => b.1 < (a + r).1), (fill b).length := by
          apply Finset.sum_le_sum_of_subset
          intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; omega
        simp only [har_val, hwrap, ite_true] at hsum_le ⊢; omega
      · have hnotle : ¬ r.1 ≤ (a + r).1 := by simp only [har_val, hwrap, ite_false]; omega
        simp only [hnotle, ite_false]
        have hsum_le : ∑ b ∈ Finset.univ.filter (fun b : Fin k => b.1 < r.1), (fill b).length ≤
            ∑ b : Fin k, (fill b).length := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        have har_eq : (a + r).1 = a.1 + r.1 - k := by simp only [har_val, hwrap, ite_false]
        have hN2_def : N₂ = k + ∑ b : Fin k, (fill b).length := rfl
        rw [hN2_def, har_eq]; omega
    -- Convert to Fin N₂ equality
    have hval_sub : ∀ y z : Fin N₂, (y - z).1 = if z.1 ≤ y.1 then y.1 - z.1 else y.1 + N₂ - z.1 := by
      intro y z; rw [Fin.sub_def]; dsimp only
      by_cases h : z.1 ≤ y.1
      · simp only [h, ite_true]
        rw [show N₂ - z.1 + y.1 = N₂ + (y.1 - z.1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · simp only [h, ite_false]
        rw [show N₂ - z.1 + y.1 = y.1 + N₂ - z.1 by omega, Nat.mod_eq_of_lt (by omega)]
    ext
    dsimp only [expandPosFin]
    rw [hpref, hval_sub]
    dsimp only [expandPosFin]
    have hle_iff : r.1 ≤ (a + r).1 ↔ expandPos fill r ≤ expandPos fill (a + r) := by
      unfold expandPos
      constructor
      · intro h
        have hsum_le : ∑ b ∈ Finset.univ.filter (fun b : Fin k => b.1 < r.1), (fill b).length ≤
            ∑ b ∈ Finset.univ.filter (fun b : Fin k => b.1 < (a + r).1), (fill b).length :=
          Finset.sum_le_sum_of_subset (fun b hb => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; omega)
        omega
      · intro h; by_contra hlt
        have hsum_le : ∑ b ∈ Finset.univ.filter (fun b : Fin k => b.1 < (a + r).1), (fill b).length ≤
            ∑ b ∈ Finset.univ.filter (fun b : Fin k => b.1 < r.1), (fill b).length :=
          Finset.sum_le_sum_of_subset (fun b hb => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; omega)
        omega
    by_cases h : r.1 ≤ (a + r).1
    · simp only [h, hle_iff.mp h, ite_true]
    · simp only [h, mt hle_iff.mpr h, ite_false]
  -- Use `subst` on `N₁ = N₂` via general transport of `circMatch`!
  -- Actually generalize `N₁` vs `N₂` by proving the equality of `expandCirc` via `Equiv`!
  have hcast_eq : ∀ (M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂] (heq : M₁ = M₂)
      (w₁ : CircWord M₁) (w₂ : CircWord M₂),
      (∀ i : Fin M₁, w₁ i = w₂ ⟨i.1, heq ▸ i.2⟩) →
      (circSum w₁ = circSum w₂) ∧
      ∀ i : Fin M₁, (circMatch w₁ i).1 = (circMatch w₂ ⟨i.1, heq ▸ i.2⟩).1 := by
    intro M₁ M₂ _ _ heq
    subst heq
    intro w₁ w₂ hw
    have : w₁ = w₂ := funext hw
    subst this
    exact ⟨rfl, fun _ => rfl⟩
  have htr := hcast_eq N₁ N₂ hsum
    (expandCirc (rot r u) (fun e => fill (e + r)))
    (rot (expandPosFin u fill r) (expandCirc u fill))
    (expandCirc_rot_eq u fill r)
  unfold CompatibleFill
  have hsum_eq : circSum (expandCirc (rot r u) (fun e => fill (e + r))) = circSum (expandCirc u fill) := by
    rw [htr.1, circSum_rot]
  rw [hsum_eq]
  apply and_congr_right
  intro _
  constructor
  · intro h a
    have h1 := h (a - r)
    have h2 := htr.2 (expandPosFin (rot r u) (fun e => fill (e + r)) (a - r))
    have h3 : (expandPosFin (rot r u) (fun e => fill (e + r)) (circMatch (rot r u) (a - r))).1 =
        (circMatch (rot (expandPosFin u fill r) (expandCirc u fill))
          ⟨(expandPosFin (rot r u) (fun e => fill (e + r)) (a - r)).1, by omega⟩).1 := by
      rw [← h1]; exact h2
    have h4 := congrArg Fin.val (hpos_rot (a - r))
    have h5 := congrArg Fin.val (hpos_rot (circMatch (rot r u) (a - r)))
    have hsub : (a - r) + r = a := sub_add_cancel a r
    have hcm_rot : circMatch (rot r u) (a - r) + r = circMatch u a := by
      rw [circMatch_rot, hsub, sub_add_cancel]
    have h3' : (expandPosFin u fill (circMatch u a) - expandPosFin u fill r) =
        circMatch (rot (expandPosFin u fill r) (expandCirc u fill))
          (expandPosFin u fill a - expandPosFin u fill r) := by
      apply Fin.ext
      rw [← hcm_rot, ← h5, h3]
      congr 2
      exact (hpos_rot (a - r)).trans (by rw [hsub])
    rw [circMatch_rot, sub_add_cancel] at h3'
    exact sub_left_inj.mp h3'.symm
  · intro h a
    have h1 := h (a + r)
    have h2 := htr.2 (expandPosFin (rot r u) (fun e => fill (e + r)) a)
    have hcm_rot : circMatch (rot r u) a + r = circMatch u (a + r) := by
      rw [circMatch_rot, sub_add_cancel]
    apply Fin.ext
    rw [h2]
    have harg : (⟨(expandPosFin (rot r u) (fun e => fill (e + r)) a).1, by omega⟩ : Fin N₂) =
        expandPosFin u fill (a + r) - expandPosFin u fill r := hpos_rot a
    rw [harg, circMatch_rot, sub_add_cancel, h1, ← hcm_rot]
    exact (congrArg Fin.val (hpos_rot (circMatch (rot r u) a))).symm

-- ============================================================================
-- 2. Rotation equivariance of `regionPerm`, `regionGaps`, `regionWord`
-- ============================================================================

lemma nextPort_rot {k : ℕ} [NeZero k] (r : Fin k) (u : CircWord k) (p : Fin k) :
    nextPort (rot r u) p = nextPort u (p + r) - r := by
  classical
  have hdist : nextPortDist (rot r u) p = nextPortDist u (p + r) := by
    unfold nextPortDist
    have hiff : ∀ d : ℕ,
        (circMatch (rot r u) (p + finOfNat k d) = p + finOfNat k d) ↔
        (circMatch u ((p + r) + finOfNat k d) = (p + r) + finOfNat k d) := by
      intro d
      rw [circMatch_rot, show p + finOfNat k d + r = (p + r) + finOfNat k d by abel]
      constructor
      · intro h; have := eq_add_of_sub_eq h; rw [this]; abel
      · intro h; rw [h]; abel
    simp only [hiff]
  unfold nextPort
  rw [hdist]; abel

lemma prevPort_rot {k : ℕ} [NeZero k] (r : Fin k) (u : CircWord k) (p : Fin k) :
    prevPort (rot r u) p = prevPort u (p + r) - r := by
  classical
  have hdist : prevPortDist (rot r u) p = prevPortDist u (p + r) := by
    unfold prevPortDist
    have hiff : ∀ d : ℕ,
        (circMatch (rot r u) (p - finOfNat k d) = p - finOfNat k d) ↔
        (circMatch u ((p + r) - finOfNat k d) = (p + r) - finOfNat k d) := by
      intro d
      rw [circMatch_rot, show p - finOfNat k d + r = (p + r) - finOfNat k d by abel]
      constructor
      · intro h; have := eq_add_of_sub_eq h; rw [this]; abel
      · intro h; rw [h]; abel
    simp only [hiff]
  unfold prevPort
  rw [hdist]; abel

lemma regionPerm_rot {k : ℕ} [NeZero k] (r : Fin k) (u : CircWord k) (e : Fin k) :
    regionPerm (rot r u) e = regionPerm u (e + r) - r := by
  unfold regionPerm
  dsimp only [Equiv.coe_fn_mk]
  have hiff : (circMatch (rot r u) (e + 1) = e + 1) ↔ (circMatch u (e + r + 1) = e + r + 1) := by
    rw [circMatch_rot, show e + 1 + r = e + r + 1 by abel]
    constructor
    · intro h; have := eq_add_of_sub_eq h; rw [this]; abel
    · intro h; rw [h]; abel
  by_cases h : circMatch (rot r u) (e + 1) = e + 1
  · simp only [h, hiff.mp h, ite_true]
    rw [prevPort_rot, show e + 1 + r = e + r + 1 by abel]
  · simp only [h, mt hiff.mpr h, ite_false]
    rw [circMatch_rot, show e + 1 + r = e + r + 1 by abel]

lemma regionPerm_pow_rot {k : ℕ} [NeZero k] (r : Fin k) (u : CircWord k) (t : ℕ) (v : Fin k) :
    ((regionPerm (rot r u)) ^ t) v = ((regionPerm u) ^ t) (v + r) - r := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', pow_succ']
    change regionPerm (rot r u) (((regionPerm (rot r u)) ^ t) v) =
      regionPerm u (((regionPerm u) ^ t) (v + r)) - r
    rw [ih, regionPerm_rot, sub_add_cancel]

lemma regionCycleLen_rot {k : ℕ} [NeZero k] (r : Fin k) (u : CircWord k) (v : Fin k) :
    regionCycleLen (rot r u) v = regionCycleLen u (v + r) := by
  unfold regionCycleLen
  have hiff : ∀ n : ℕ, ((regionPerm (rot r u)) ^ n) v = v ↔ ((regionPerm u) ^ n) (v + r) = v + r := by
    intro n
    rw [regionPerm_pow_rot]
    constructor
    · intro h; exact eq_add_of_sub_eq h
    · intro h; rw [h]; abel
  apply le_antisymm
  · exact minPeriod_minimal _ _ (minPeriod_pos _ _) ((hiff _).mpr (pow_minPeriod _ _))
  · exact minPeriod_minimal _ _ (minPeriod_pos _ _) ((hiff _).mp (pow_minPeriod _ _))

lemma regionGaps_rot {k : ℕ} [NeZero k] (r : Fin k) (u : CircWord k) (v : Fin k) :
    regionGaps (rot r u) v = (regionGaps u (v + r)).map (· - r) := by
  unfold regionGaps
  rw [regionCycleLen_rot, List.map_map]
  apply List.map_congr_left
  intro t _
  exact regionPerm_pow_rot r u t v

lemma regionWord_rot {k : ℕ} [NeZero k] (r : Fin k) (u : CircWord k) (fill : Fin k → List Bool)
    (v : Fin k) :
    regionWord (rot r u) (fun e => fill (e + r)) v = regionWord u fill (v + r) := by
  unfold regionWord
  rw [regionGaps_rot, List.flatMap_map]
  congr 1; funext e; simp

-- ============================================================================
-- 3. Base Case (`opensFinset u = ∅`, all sites are ports)
-- ============================================================================

lemma all_false_of_opens_empty {k : ℕ} {u : CircWord k} (h : opensFinset u = ∅) (i : Fin k) :
    u i = false := by
  cases hi : u i
  · rfl
  · exfalso
    have : i ∈ opensFinset u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rw [h] at this; exact Finset.notMem_empty i this

lemma regionPerm_eq_one_of_all_false {k : ℕ} [NeZero k] {u : CircWord k}
    (hall : ∀ i : Fin k, u i = false) :
    regionPerm u = 1 := by
  have hneg : circSum u < 0 := by
    unfold circSum
    have : ∑ i : Fin k, signVal (u i) = -(k : ℤ) := by
      calc ∑ i : Fin k, signVal (u i) = ∑ _i : Fin k, (-1 : ℤ) :=
            Finset.sum_congr rfl (fun i _ => by rw [hall i]; rfl)
        _ = -(k : ℤ) := by simp
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
    omega
  have hcm : ∀ x : Fin k, circMatch u x = x := by
    intro x
    exact (circMatch_fixed_iff hneg x).mpr ⟨hall x, fun i hi _ => by rw [hall i] at hi; cases hi⟩
  have hprev : ∀ p : Fin k, prevPort u p = p - 1 := by
    intro p
    have hd1 : prevPortDist u p = 1 := by
      have hsp := prevPort_spec (hcm p)
      have hle : prevPortDist u p ≤ 1 := by
        classical
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
        have hex : ∃ d : ℕ, 1 ≤ d ∧ d ≤ k ∧ circMatch u (p - finOfNat k d) = p - finOfNat k d :=
          ⟨k, hk1, le_rfl, hcm _⟩
        have hval : prevPortDist u p = Nat.find hex := by unfold prevPortDist; simp only [hex, dite_true]
        rw [hval]
        exact Nat.find_min' hex ⟨le_rfl, hk1, hcm _⟩
      omega
    unfold prevPort
    rw [hd1]
    have hf1 : finOfNat k 1 = 1 := by ext; simp [finOfNat]
    rw [hf1]
  apply Equiv.Perm.ext
  intro e
  unfold regionPerm
  simp [hcm (e + 1), hprev (e + 1)]

/-- Base case of `Lemma 3.2`: when `∀ i, u i = false` (all `k` sites are ports),
`CompatibleFill u fill ↔ ∀ p : Fin k, endsAtMin (fill p)`. -/
lemma compatibleFill_iff_of_all_false {k : ℕ} [NeZero k] {u : CircWord k}
    (hall : ∀ i : Fin k, u i = false) (fill : Fin k → List Bool) :
    CompatibleFill u fill ↔ ∀ p : Fin k, endsAtMin (fill p) := by
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hneg_u : circSum u < 0 := by
    unfold circSum
    have : ∑ i : Fin k, signVal (u i) = -(k : ℤ) := by
      calc ∑ i : Fin k, signVal (u i) = ∑ _i : Fin k, (-1 : ℤ) :=
            Finset.sum_congr rfl (fun i _ => by rw [hall i]; rfl)
        _ = -(k : ℤ) := by simp
    omega
  have hcm_u : ∀ x : Fin k, circMatch u x = x := fun x =>
    (circMatch_fixed_iff hneg_u x).mpr ⟨hall x, fun i hi _ => by rw [hall i] at hi; cases hi⟩
  let N := k + ∑ e : Fin k, (fill e).length
  have hN0 : N ≠ 0 := Nat.ne_of_gt (Nat.add_pos_left hk1 _)
  have : NeZero N := ⟨hN0⟩
  set w := expandCirc u fill
  -- Helper: evaluate circWalk (rot (expandPosFin u fill p + 1) w) 0 t
  -- Better: rotate u by p + 1 so p = -1 and expandPosFin = N - (|fill p| + 1)!
  -- Even cleaner: for any p, rotate u by p to put p at 0!
  -- Wait: if we just prove it for p = -1 (i.e. `rot (p + 1)`), then `w` starts with `fill (-1)`? No:
  -- `expandList u fill = [false] ++ fill 0 ++ [false] ++ fill 1 ++ ... ++ [false] ++ fill (k - 1)`.
  -- If we rotate `expandList u fill` by `1` (just past site 0), we get:
  -- `fill 0 ++ [false] ++ fill 1 ++ [false] ++ ... ++ fill (k - 1) ++ [false]`!
  -- Let's prove the linear word lemma for `L = fill 0 ++ [false] ++ ... ++ fill (k - 1) ++ [false]`!
  have hlin : ∀ (m : ℕ) (fs : Fin m → List Bool),
      let W := (List.finRange m).flatMap (fun i => fs i ++ [false])
      (∀ i : Fin m, endsAtMin (fs i)) →
      ∀ t < W.length, wordSum W < wordSum (W.take t) := by
    intro m fs
    induction m with
    | zero => intro W _ t ht; simp [W] at ht
    | succ m ih =>
      intro W hmin t ht
      have hW_eq : W = (fs 0 ++ [false]) ++
          ((List.finRange m).flatMap (fun i => fs i.succ ++ [false])) := by
        simp only [W, List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      set Wrest := (List.finRange m).flatMap (fun i => fs i.succ ++ [false])
      have hrest_le : wordSum Wrest ≤ 0 := by
        -- Each fs i.succ has wordSum ≤ 0 (from endsAtMin at t = 0) and [false] has -1
        have h1 : ∀ (L : List (Fin m)),
            (∀ i : Fin m, wordSum (fs i.succ) ≤ 0) →
            wordSum (L.flatMap (fun i => fs i.succ ++ [false])) ≤ 0 := by
          intro L hle
          induction L with
          | nil => simp [wordSum]
          | cons a tl ihtl =>
            rw [List.flatMap_cons, wordSum_append, wordSum_append]
            have hsf : wordSum [false] = -1 := rfl
            have ha := hle a
            omega
        apply h1
        intro i
        have := hmin i.succ 0 (Nat.zero_le _)
        simp [wordSum] at this; exact this
      have hW_sum : wordSum W = wordSum (fs 0) - 1 + wordSum Wrest := by
        rw [hW_eq, wordSum_append, wordSum_append]
        have hsf : wordSum [false] = -1 := rfl; rw [hsf]; ring
      by_cases hlt : t ≤ (fs 0).length
      · have htake : W.take t = (fs 0).take t := by
          rw [hW_eq, List.append_assoc, List.take_append_of_le_length hlt]
        rw [htake, hW_sum]
        have h0 := hmin 0 t hlt
        omega
      · have ht_gt : (fs 0).length + 1 ≤ t := by omega
        have hlen0 : (fs 0 ++ [false]).length = (fs 0).length + 1 := by simp
        have htake : W.take t = (fs 0 ++ [false]) ++ Wrest.take (t - ((fs 0).length + 1)) := by
          rw [hW_eq, List.take_append, List.take_of_length_le (by omega), hlen0]
        rw [htake, wordSum_append, wordSum_append, hW_sum]
        have hsf : wordSum [false] = -1 := rfl
        rw [hsf]
        have ht_rest : t - ((fs 0).length + 1) < Wrest.length := by
          rw [hW_eq, List.length_append, hlen0] at ht; omega
        have hih := ih (fun i => fs i.succ) (fun i => hmin i.succ) (t - ((fs 0).length + 1)) ht_rest
        change wordSum Wrest < wordSum (Wrest.take (t - ((fs 0).length + 1))) at hih
        omega
  -- Notice `circToList (rot (finOfNat N' 1) (expandCirc u' fill')) = (List.finRange k).flatMap (fun i => fill' i ++ [false])`!
  have hrot1_list : ∀ (u' : CircWord k) (fill' : Fin k → List Bool),
      (∀ i, u' i = false) →
      let N' := k + ∑ e : Fin k, (fill' e).length
      have : NeZero N' := ⟨Nat.ne_of_gt (Nat.add_pos_left hk1 _)⟩
      circToList (rot (finOfNat N' 1) (expandCirc u' fill')) =
        (List.finRange k).flatMap (fun i => fill' i ++ [false]) := by
    intro u' fill' hall' N' _
    have hrot_eq : circToList (rot (finOfNat N' 1) (expandCirc u' fill')) =
        (expandList u' fill').rotate (finOfNat N' 1).1 := by
      rw [circToList_rot]; unfold expandCirc; rw [circToList_listToCirc]
    rw [hrot_eq]
    have hshift : ∀ (L : List (Fin k)),
        L.flatMap (fun i => false :: fill' i) ++ [false] =
        false :: L.flatMap (fun i => fill' i ++ [false]) := by
      intro L
      induction L with
      | nil => simp
      | cons a tl ihtl =>
        simp only [List.flatMap_cons, List.cons_append, List.append_assoc, List.nil_append, ihtl]
    have hexp : expandList u' fill' = (List.finRange k).flatMap (fun i => false :: fill' i) := by
      unfold expandList; congr 1; funext i; rw [hall' i]
    have hsh := hshift (List.finRange k)
    rw [← hexp] at hsh
    have hlen_pos : 0 < (expandList u' fill').length := by rw [expandList_length]; omega
    cases he : expandList u' fill' with
    | nil => simp [he] at hlen_pos
    | cons b rest =>
      rw [he] at hsh
      simp only [List.cons_append, List.cons.injEq] at hsh
      have hlen_eq : (b :: rest).length = N' := by rw [← he, expandList_length]
      have hmod : (finOfNat N' 1).1 = 1 % N' := rfl
      by_cases hN1 : N' = 1
      · have hrest : rest = [] := by
          have : rest.length = 0 := by rw [List.length_cons, hN1] at hlen_eq; omega
          exact List.length_eq_zero_iff.mp this
        subst hrest
        rw [hmod, hN1]; simp [← hsh.2, hsh.1]
      · have h1 : (finOfNat N' 1).1 = 1 := by rw [hmod, Nat.mod_eq_of_lt (by omega)]
        rw [h1, List.rotate_cons_succ, List.rotate_zero, hsh.1, ← hsh.2]
  constructor
  · -- (→) CompatibleFill u fill → ∀ p, endsAtMin (fill p)
    intro hcomp p t ht
    -- Rotate by p + 1 so port p + 1 sits at index 0, and fill p sits at the VERY END before index 0!
    -- Wait: rotating by (p + 1) puts p + 1 at index 0, so p is at index -1!
    -- Even better: rotate u by p + 1 so that (rot (p + 1) u) has fill (-1) = fill p!
    -- Then rot 1 of THAT expanded word ends with `fill p ++ [false]`!
    have hcomp' : CompatibleFill (rot (p + 1) u) (fun e => fill (e + (p + 1))) :=
      (compatibleFill_rot_iff u fill (p + 1)).mpr hcomp
    set u' := rot (p + 1) u
    set fill' := fun e : Fin k => fill (e + (p + 1))
    let N' := k + ∑ e : Fin k, (fill' e).length
    have hN'0 : N' ≠ 0 := Nat.ne_of_gt (Nat.add_pos_left hk1 _)
    have : NeZero N' := ⟨hN'0⟩
    have hall' : ∀ i : Fin k, u' i = false := fun i => hall (i + (p + 1))
    have hneg' : circSum (expandCirc u' fill') < 0 := hcomp'.1
    -- Site 0 is a port of expandCirc u' fill' (since expandPosFin 0 = 0 and circMatch u' 0 = 0!)
    have hpos0 : expandPosFin u' fill' 0 = 0 := by
      ext; simp [expandPosFin, expandPos]
    have hcm0_u' : circMatch u' 0 = 0 := by
      rw [circMatch_rot, zero_add, hcm_u]; abel
    have hport0 : circMatch (expandCirc u' fill') 0 = 0 := by
      have h := hcomp'.2 0
      rwa [hcm0_u', hpos0] at h
    have hstrict := (port_iff_strict_first_min hneg' 0).mp hport0
    have hf1 : (0 : Fin N') + 1 = finOfNat N' 1 := by
      rw [zero_add]; ext; simp [finOfNat]
    rw [hf1] at hstrict
    -- W := circToList (rot (finOfNat N' 1) (expandCirc u' fill')) = flatMap (fill' i ++ [false])
    set W := circToList (rot (finOfNat N' 1) (expandCirc u' fill'))
    have hW_eq : W = (List.finRange k).flatMap (fun i => fill' i ++ [false]) :=
      hrot1_list u' fill' hall'
    have hW_len : W.length = N' := circToList_length _
    -- Last entry of `List.finRange k` is `⟨k - 1, _⟩ = (-1 : Fin k)`, and `fill' (-1) = fill p`!
    have hm1_eq : (⟨k - 1, by omega⟩ : Fin k) + (p + 1) = p := by
      have h1 : (⟨k - 1, by omega⟩ : Fin k) = (-1 : Fin k) := by
        cases k with
        | zero => omega
        | succ m =>
          ext
          by_cases hm : m = 0
          · subst hm; simp
          · simp [Fin.val_neg', Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
      rw [h1]; abel
    have hW_split : W = ((List.finRange k).take (k - 1)).flatMap (fun i => fill' i ++ [false]) ++
        (fill p ++ [false]) := by
      rw [hW_eq]
      have hfr : List.finRange k = (List.finRange k).take (k - 1) ++ [⟨k - 1, by omega⟩] := by
        have h1 : (List.finRange k).take (k - 1 + 1) =
            (List.finRange k).take (k - 1) ++ ((List.finRange k)[k - 1]?).toList :=
          List.take_add_one
        rw [show k - 1 + 1 = k by omega, List.take_of_length_le (by simp),
          List.getElem?_eq_getElem (by simp; omega)] at h1
        simpa using h1
      conv_lhs => rw [hfr]
      rw [List.flatMap_append, List.flatMap_singleton]
      congr 1; simp only [fill', hm1_eq]
    set Winit := ((List.finRange k).take (k - 1)).flatMap (fun i => fill' i ++ [false])
    -- Prefix of W of length `Winit.length + t` is `Winit ++ (fill p).take t`!
    have hlen_lt : Winit.length + t < N' := by
      rw [← hW_len, hW_split, List.length_append, List.length_append, List.length_singleton]
      omega
    have hgt := hstrict (Winit.length + t) hlen_lt
    rw [circWalk_eq_wordSum_take _ hlen_lt.le] at hgt
    change circSum (expandCirc u' fill') < wordSum (W.take (Winit.length + t)) at hgt
    have hsum_W : circSum (expandCirc u' fill') = wordSum W := by
      rw [wordSum_circToList, circSum_rot]
    have htake : W.take (Winit.length + t) = Winit ++ (fill p).take t := by
      rw [hW_split, List.take_append, List.take_of_length_le (by omega),
        Nat.add_sub_cancel_left, List.take_append_of_le_length ht]
    rw [hsum_W, htake, hW_split, wordSum_append, wordSum_append, wordSum_append] at hgt
    have hsf : wordSum [false] = -1 := rfl
    rw [hsf] at hgt
    omega
  · -- (←) (∀ p, endsAtMin (fill p)) → CompatibleFill u fill
    intro hall_min
    have hneg_w : circSum w < 0 := by
      rw [← wordSum_circToList]
      unfold w expandCirc
      rw [circToList_listToCirc, wordSum_expandList]
      have hsum_le : ∑ e : Fin k, wordSum (fill e) ≤ 0 := by
        apply Finset.sum_nonpos
        intro e _
        have := hall_min e 0 (Nat.zero_le _)
        simp [wordSum] at this; exact this
      omega
    refine ⟨hneg_w, fun a => ?_⟩
    rw [hcm_u a]
    -- Show expandPosFin u fill a is a port of w by rotating u by a!
    -- Wait: it suffices to show `CompatibleFill (rot a u) (fun e => fill (e + a))` has port at 0!
    -- Even simpler: use `port_iff_strict_first_min` directly on `rot a`!
    -- Since `circMatch w (pos a) = pos a ↔ circMatch (rot (pos a) w) 0 = 0`,
    -- and `rot (pos a) w = expandCirc (rot a u) (fun e => fill (e + a))`!
    set u' := rot a u
    set fill' := fun e : Fin k => fill (e + a)
    have hsum_len : k + ∑ e : Fin k, (fill' e).length = N := by
      dsimp only [N]; congr 1; exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)
    have hall' : ∀ i : Fin k, u' i = false := fun i => hall (i + a)
    have hmin' : ∀ i : Fin k, endsAtMin (fill' i) := fun i => hall_min (i + a)
    -- Apply hlin to W := circToList (rot (finOfNat N' 1) (expandCirc u' fill'))
    let N' := k + ∑ e : Fin k, (fill' e).length
    have hN'0 : N' ≠ 0 := Nat.ne_of_gt (Nat.add_pos_left hk1 _)
    have : NeZero N' := ⟨hN'0⟩
    have hneg_w' : circSum (expandCirc u' fill') < 0 := by
      rw [← wordSum_circToList]; unfold expandCirc; rw [circToList_listToCirc, wordSum_expandList]
      have hsu : circSum u' = circSum u := circSum_rot a u
      have hsf : ∑ e : Fin k, wordSum (fill' e) ≤ 0 :=
        Finset.sum_nonpos (fun e _ => by have := hmin' e 0 (Nat.zero_le _); simp [wordSum] at this; exact this)
      omega
    have hport0 : circMatch (expandCirc u' fill') 0 = 0 := by
      apply (port_iff_strict_first_min hneg_w' 0).mpr
      intro t ht
      have hf1 : (0 : Fin N') + 1 = finOfNat N' 1 := by rw [zero_add]; ext; simp [finOfNat]
      rw [hf1, circWalk_eq_wordSum_take _ ht.le]
      have hW_eq := hrot1_list u' fill' hall'
      have hsum_eq : circSum (expandCirc u' fill') =
          wordSum (circToList (rot (finOfNat N' 1) (expandCirc u' fill'))) := by
        rw [wordSum_circToList, circSum_rot]
      rw [hsum_eq, hW_eq]
      have ht' : t < ((List.finRange k).flatMap (fun i => fill' i ++ [false])).length := by
        rw [← hW_eq, circToList_length]; exact ht
      exact hlin k fill' hmin' t ht'
    -- Transport port at 0 of `expandCirc u' fill'` back to `expandPosFin u fill a` of `w`!
    have hcast_eq : ∀ (M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂] (heq : M₁ = M₂)
        (w₁ : CircWord M₁) (w₂ : CircWord M₂),
        (∀ i : Fin M₁, w₁ i = w₂ ⟨i.1, heq ▸ i.2⟩) →
        ∀ i : Fin M₁, (circMatch w₁ i).1 = (circMatch w₂ ⟨i.1, heq ▸ i.2⟩).1 := by
      intro M₁ M₂ _ _ heq; subst heq; intro w₁ w₂ hw
      have : w₁ = w₂ := funext hw; subst this; intro _; rfl
    have htr := hcast_eq N' N hsum_len (expandCirc u' fill') (rot (expandPosFin u fill a) w)
      (expandCirc_rot_eq u fill a) 0
    rw [hport0] at htr
    have hrot_0 : circMatch (rot (expandPosFin u fill a) w) 0 = 0 := Fin.ext htr.symm
    rw [circMatch_rot, zero_add] at hrot_0
    exact sub_eq_zero.mp hrot_0

-- ============================================================================
-- 4. Peeling an adjacent matched pair at `(0, 1)` (`k = m + 2`, `m ≥ 1`)
-- ============================================================================

/-- Erase indices `0` and `1` from `u : CircWord (m + 2)` to get `u' : CircWord m`. -/
def peelWord {m : ℕ} (u : CircWord (m + 2)) : CircWord m :=
  fun i => u i.succ.succ

/-- Contract gap filling `fill : Fin (m + 2) → List Bool` by merging `fill (-1)` with `fill 1`
(after deleting the Dyck block `true :: fill 0 ++ [false]` between site `m + 1` and gap `1`). -/
def peelFill {m : ℕ} [NeZero m] (fill : Fin (m + 2) → List Bool) : Fin m → List Bool :=
  fun i => if i.1 + 1 = m then fill ⟨m + 1, by omega⟩ ++ fill ⟨1, by omega⟩ else fill i.succ.succ

/-- Key list identity: rotating `expandList u fill` to start at kept site `2` puts the block
`[u 0] ++ fill 0 ++ [u 1]` immediately between `fill (m + 1)` and `fill 1`! -/
lemma expandList_peel_decomp {m : ℕ} [NeZero m] (u : CircWord (m + 2))
    (fill : Fin (m + 2) → List Bool) :
    let rest := ((List.finRange m).take (m - 1)).flatMap (fun i => u i.succ.succ :: fill i.succ.succ)
    expandList u fill =
      (u 0 :: fill 0 ++ [u ⟨1, by omega⟩]) ++ fill ⟨1, by omega⟩ ++
        rest ++ (u ⟨m + 1, by omega⟩ :: fill ⟨m + 1, by omega⟩) ∧
    expandList (peelWord u) (peelFill fill) =
      rest ++ (u ⟨m + 1, by omega⟩ :: (fill ⟨m + 1, by omega⟩ ++ fill ⟨1, by omega⟩)) := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hfr_m2 : List.finRange (m + 2) =
      0 :: ⟨1, by omega⟩ :: ((List.finRange m).map (fun i => i.succ.succ)) := by
    rw [List.finRange_succ, List.finRange_succ, List.map_cons, List.map_map]
    rfl
  have hfr_m : List.finRange m = (List.finRange m).take (m - 1) ++ [⟨m - 1, by omega⟩] := by
    have h : (List.finRange m).take (m - 1 + 1) =
        (List.finRange m).take (m - 1) ++ ((List.finRange m)[m - 1]?).toList :=
      List.take_add_one
    rw [show m - 1 + 1 = m by omega, List.take_of_length_le (by simp),
      List.getElem?_eq_getElem (by simp; omega)] at h
    simpa using h
  have hlast_succ : (⟨m - 1, by omega⟩ : Fin m).succ.succ = ⟨m + 1, by omega⟩ := by
    ext; simp; omega
  constructor
  · unfold expandList
    rw [hfr_m2, List.flatMap_cons, List.flatMap_cons, List.flatMap_map]
    conv_lhs =>
      arg 2; arg 2; rw [hfr_m]
    rw [List.flatMap_append, List.flatMap_singleton, hlast_succ]
    simp [List.append_assoc]
  · unfold expandList peelWord peelFill
    conv_lhs => rw [hfr_m]
    rw [List.flatMap_append, List.flatMap_singleton]
    have htake_eq : ((List.finRange m).take (m - 1)).flatMap
        (fun i => u i.succ.succ :: (if i.1 + 1 = m then fill ⟨m + 1, by omega⟩ ++ fill ⟨1, by omega⟩ else fill i.succ.succ)) =
        ((List.finRange m).take (m - 1)).flatMap (fun i => u i.succ.succ :: fill i.succ.succ) := by
      apply List.flatMap_congr
      intro i hi
      have hi_lt : i.1 < m - 1 := by
        have hmem := List.mem_iff_getElem.mp hi
        obtain ⟨idx, hidx, rfl⟩ := hmem
        simp only [List.length_take, List.length_finRange] at hidx
        simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]
        omega
      simp [show i.1 + 1 ≠ m by omega]
    rw [htake_eq, hlast_succ]
    simp [show m - 1 + 1 = m by omega]

/-- **Dyck block criterion on `CircWord`:**
In a circular word `w` of the form `circToList w = (true :: D ++ [false]) ++ L` where
`wordSum L < 0` (so `circSum w = wordSum D + wordSum L`):
1. `circSum w < 0 ∧ circMatch w 0 = ⟨D.length + 1, _⟩` holds **IF AND ONLY IF** `isDyck D`.
2. When `isDyck D`, `circMatch w` maps the block `{0, ..., D.length + 1}` into itself and
   maps the complement `{D.length + 2, ..., N - 1}` into itself (with all ports in the complement)! -/
lemma dyck_block_at_zero_iff {N : ℕ} [NeZero N] (w : CircWord N) (D L : List Bool)
    (hw : circToList w = (true :: D ++ [false]) ++ L) (hL : wordSum L < 0) :
    let p_end : Fin N := ⟨D.length + 1, by
      have hlen := congrArg List.length hw
      rw [circToList_length] at hlen; simp at hlen; omega⟩
    (circSum w < 0 ∧ circMatch w 0 = p_end) ↔ isDyck D := by
  have hlen : N = D.length + 2 + L.length := by
    have h := congrArg List.length hw
    rw [circToList_length] at h; simp at h; omega
  have hw0 : w 0 = true := by
    have h0 : (circToList w)[0]'(by rw [circToList_length]; omega) = true := by simp [hw]
    simpa [circToList] using h0
  have htake_D : ∀ t ≤ D.length,
      circWalk w 0 (t + 1) = 1 + wordSum (D.take t) := by
    intro t ht
    rw [circWalk_eq_wordSum_take w (by omega), hw]
    have h1 : ((true :: D ++ [false]) ++ L).take (t + 1) = true :: D.take t := by
      rw [List.cons_append, List.cons_append, List.take_succ_cons,
        List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length ht]
    rw [h1]; simp [wordSum, signVal]
  have htake_end : circWalk w 0 (D.length + 2) = wordSum D := by
    rw [circWalk_eq_wordSum_take w (by omega), hw]
    have h1 : ((true :: D ++ [false]) ++ L).take (D.length + 2) = true :: D ++ [false] := by
      have hbl : (true :: D ++ [false]).length = D.length + 2 := by simp
      rw [List.take_left' hbl]
    rw [h1, List.cons_append, wordSum_cons, wordSum_append]
    have hst : signVal true = 1 := rfl
    have hsf : wordSum [false] = -1 := rfl
    rw [hst, hsf]; ring
  intro p_end
  constructor
  · rintro ⟨hneg, hcm⟩
    rw [circMatch_open hneg hw0] at hcm
    have hd_eq : firstReturnDist w 0 = D.length + 1 := by
      have hsp := firstReturnDist_spec hneg hw0
      have hv := congrArg Fin.val hcm
      unfold partnerOpen at hv
      simp only [zero_add, finOfNat_val, p_end] at hv
      rwa [Nat.mod_eq_of_lt hsp.2.1] at hv
    have hsp := firstReturnDist_spec hneg hw0
    rw [hd_eq] at hsp
    refine ⟨?_, ?_⟩
    · intro t ht
      have hpos := hsp.2.2.2 (t + 1) (by omega) (by omega)
      rw [htake_D t ht] at hpos
      omega
    · have h0 := hsp.2.2.1
      rw [show D.length + 1 + 1 = D.length + 2 by omega, htake_end] at h0
      exact h0
  · intro hD
    have hsum_w : circSum w = wordSum L := by
      rw [← wordSum_circToList, hw, wordSum_append, List.cons_append, wordSum_cons, wordSum_append]
      have hst : signVal true = 1 := rfl
      have hsf : wordSum [false] = -1 := rfl
      rw [hst, hsf, hD.2]; ring
    have hneg : circSum w < 0 := by omega
    refine ⟨hneg, ?_⟩
    rw [circMatch_open hneg hw0]
    have hd_eq : firstReturnDist w 0 = D.length + 1 := by
      have hsp := firstReturnDist_spec hneg hw0
      have hret : circWalk w 0 (D.length + 1 + 1) = 0 := by
        rw [show D.length + 1 + 1 = D.length + 2 by omega, htake_end, hD.2]
      have hle : firstReturnDist w 0 ≤ D.length + 1 := by
        classical
        have hex := exists_firstReturn hneg hw0
        have hval : firstReturnDist w 0 = Nat.find hex := by
          unfold firstReturnDist; simp only [hex, dite_true]
        rw [hval]
        exact Nat.find_min' hex ⟨by omega, by omega, hret⟩
      by_contra hne
      have hlt : firstReturnDist w 0 ≤ D.length := by omega
      have h0 := hsp.2.2.1
      rw [htake_D (firstReturnDist w 0) hlt] at h0
      have hnn := hD.1 (firstReturnDist w 0) hlt
      omega
    unfold partnerOpen
    rw [hd_eq]
    ext; simp [p_end, finOfNat_val, Nat.mod_eq_of_lt (by omega : D.length + 1 < N)]

/-- When `isDyck D`, the block `{0, ..., D.length + 1}` in `(true :: D ++ [false]) ++ L` is
closed under `circMatch w` and contains NO ports! -/
lemma dyck_block_closed_and_portfree {N : ℕ} [NeZero N] (w : CircWord N) (D L : List Bool)
    (hw : circToList w = (true :: D ++ [false]) ++ L) (hL : wordSum L < 0) (hD : isDyck D) :
    let B : Finset (Fin N) := Finset.univ.filter (fun x : Fin N => x.1 < D.length + 2)
    (∀ x ∈ B, circMatch w x ∈ B) ∧ (∀ x ∈ B, circMatch w x ≠ x) := by
  have hlen : N = D.length + 2 + L.length := by
    have h := congrArg List.length hw
    rw [circToList_length] at h; simp at h; omega
  have hsum_w : circSum w = wordSum L := by
    rw [← wordSum_circToList, hw, wordSum_append, List.cons_append, wordSum_cons, wordSum_append]
    have hst : signVal true = 1 := rfl
    have hsf : wordSum [false] = -1 := rfl
    rw [hst, hsf, hD.2]; ring
  have hneg : circSum w < 0 := by omega
  have hcm0 : circMatch w 0 = ⟨D.length + 1, by omega⟩ :=
    ((dyck_block_at_zero_iff w D L hw hL).mpr hD).2
  have htake_D : ∀ t ≤ D.length, circWalk w 0 (t + 1) = 1 + wordSum (D.take t) := by
    intro t ht
    rw [circWalk_eq_wordSum_take w (by omega), hw]
    have h1 : ((true :: D ++ [false]) ++ L).take (t + 1) = true :: D.take t := by
      rw [List.cons_append, List.cons_append, List.take_succ_cons,
        List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length ht]
    rw [h1]; simp [wordSum, signVal]
  have htake_end : circWalk w 0 (D.length + 2) = 0 := by
    rw [circWalk_eq_wordSum_take w (by omega), hw]
    have h1 : ((true :: D ++ [false]) ++ L).take (D.length + 2) = true :: D ++ [false] := by
      have hbl : (true :: D ++ [false]).length = D.length + 2 := by simp
      rw [List.take_left' hbl]
    rw [h1, List.cons_append, wordSum_cons, wordSum_append]
    have hst : signVal true = 1 := rfl
    have hsf : wordSum [false] = -1 := rfl
    rw [hst, hsf, hD.2]; ring
  -- Every opening x ∈ B has its partner inside B!
  have hopen_in_B : ∀ x : Fin N, x.1 < D.length + 2 → w x = true →
      (partnerOpen w x).1 < D.length + 2 := by
    intro x hx hwx
    by_cases hx0 : x.1 = 0
    · have : x = 0 := Fin.ext hx0; subst this
      rw [← circMatch_open hneg hwx, hcm0]; dsimp only; omega
    · have hnot_last : x.1 ≠ D.length + 1 := by
        intro heq
        have hget1 : (circToList w)[D.length + 1]? = some false := by
          rw [hw, List.getElem?_append_left (by simp), List.cons_append,
            List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
          simp
        have hget2 : (circToList w)[x.1]? = some true := by
          simp [circToList, x.2, hwx]
        rw [heq, hget1] at hget2; cases hget2
      have hx_le : x.1 ≤ D.length := by omega
      -- Walk from x to D.length + 2: H(x + 1) = H(x) + 1, and H(D.length + 2) = 0 < 1 ≤ H(x)!
      -- Wait: H(x) = 1 + wordSum (D.take (x - 1)) ≥ 1 > 0 = H(D.length + 2)!
      have hHx : 1 ≤ circWalk w 0 x.1 := by
        have h := htake_D (x.1 - 1) (by omega)
        rw [show x.1 - 1 + 1 = x.1 by omega] at h
        have hnn := hD.1 (x.1 - 1) (by omega)
        omega
      have hHx1 : circWalk w 0 (x.1 + 1) = circWalk w 0 x.1 + 1 := by
        rw [circWalk_succ, zero_add, finOfNat_eq_of_lt x, hwx]; rfl
      obtain ⟨t, ht1, ht2, hteq⟩ :=
        circWalk_exists_hit_down w 0 (by omega : x.1 + 1 ≤ D.length + 2)
          (target := circWalk w 0 x.1) (by omega) (by omega)
      have ht_ge : x.1 + 2 ≤ t := by
        by_contra hlt
        have h1 : t = x.1 + 1 := by omega
        rw [h1] at hteq; omega
      have ht_lt : t < D.length + 2 := by
        by_contra hge
        have h1 : t = D.length + 2 := by omega
        rw [h1, htake_end] at hteq; omega
      have hd_le : firstReturnDist w x ≤ t - 1 - x.1 := by
        classical
        have hex := exists_firstReturn hneg hwx
        have hval : firstReturnDist w x = Nat.find hex := by
          unfold firstReturnDist; simp only [hex, dite_true]
        rw [hval]
        have hret : circWalk w x (t - 1 - x.1 + 1) = 0 := by
          have hadd := circWalk_add w 0 x.1 (t - 1 - x.1 + 1)
          rw [zero_add, finOfNat_eq_of_lt x, show x.1 + (t - 1 - x.1 + 1) = t by omega] at hadd
          omega
        exact Nat.find_min' hex ⟨by omega, by omega, hret⟩
      unfold partnerOpen
      simp only [Fin.val_add, finOfNat_val]
      rw [Nat.mod_eq_of_lt (by omega : firstReturnDist w x < N),
          Nat.mod_eq_of_lt (by omega : x.1 + firstReturnDist w x < N)]
      omega
  -- Now count openings and closings in B: both equal (D.length + 2) / 2!
  -- Since partnerOpen maps Opens(B) INJECTIVELY into Closes(B) and |Opens(B)| = |Closes(B)|,
  -- partnerOpen maps Opens(B) SURJECTIVELY onto Closes(B)!!
  intro B
  let BO := B.filter (fun x => w x = true)
  let BC := B.filter (fun x => w x = false)
  have hsum_B : (BO.card : ℤ) - (BC.card : ℤ) = 0 := by
    have hdisj : Disjoint BO BC := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [BO, BC, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
    have hun : BO ∪ BC = B := by
      ext x; simp only [BO, BC, Finset.mem_union, Finset.mem_filter]; cases w x <;> simp
    have hsum : ∑ x ∈ B, signVal (w x) = 0 := by
      rw [← htake_end]
      unfold circWalk
      refine (Finset.sum_nbij (fun j => (0 : Fin N) + finOfNat N j) ?_ ?_ ?_ ?_).symm
      · intro j hj
        have hj' : j < D.length + 2 := Finset.mem_range.mp hj
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, zero_add, finOfNat_val]
        rw [Nat.mod_eq_of_lt (by omega : j < N)]; exact hj'
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 : j₁ < D.length + 2 := Finset.mem_range.mp hj₁
        have h2 : j₂ < D.length + 2 := Finset.mem_range.mp hj₂
        have hv := congrArg Fin.val heq
        simp only [zero_add, finOfNat_val] at hv
        rw [Nat.mod_eq_of_lt (by omega : j₁ < N), Nat.mod_eq_of_lt (by omega : j₂ < N)] at hv
        exact hv
      · intro x hx
        simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨x.1, Finset.mem_coe.mpr (Finset.mem_range.mpr hx), ?_⟩
        dsimp only; rw [zero_add, finOfNat_eq_of_lt x]
      · intro _ _; rfl
    rw [← hun, Finset.sum_union hdisj] at hsum
    have h1 : ∑ x ∈ BO, signVal (w x) = (BO.card : ℤ) := by
      calc ∑ x ∈ BO, signVal (w x) = ∑ _x ∈ BO, (1 : ℤ) :=
            Finset.sum_congr rfl (fun x hx => by simp [(Finset.mem_filter.mp hx).2, signVal])
        _ = (BO.card : ℤ) := by simp
    have h2 : ∑ x ∈ BC, signVal (w x) = -(BC.card : ℤ) := by
      calc ∑ x ∈ BC, signVal (w x) = ∑ _x ∈ BC, (-1 : ℤ) :=
            Finset.sum_congr rfl (fun x hx => by simp [(Finset.mem_filter.mp hx).2, signVal])
        _ = -(BC.card : ℤ) := by simp
    linarith
  have himg_sub : BO.image (partnerOpen w) ⊆ BC := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simp only [BO, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [BC, B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hopen_in_B x hx.1 hx.2, partnerOpen_is_closing hneg hx.2⟩
  have himg_card : (BO.image (partnerOpen w)).card = BC.card := by
    rw [Finset.card_image_of_injOn (fun x₁ hx₁ x₂ hx₂ heq =>
      partnerOpen_injOn hneg (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2 heq)]
    change BO.card = BC.card; omega
  have himg_eq : BO.image (partnerOpen w) = BC :=
    Finset.eq_of_subset_of_card_le himg_sub (le_of_eq himg_card.symm)
  constructor
  · intro x hx
    by_cases hwx : w x = true
    · rw [circMatch_open hneg hwx]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hopen_in_B x (Finset.mem_filter.mp hx).2 hwx⟩
    · have hwf : w x = false := Bool.eq_false_iff.mpr hwx
      have hxBC : x ∈ BC := Finset.mem_filter.mpr ⟨hx, hwf⟩
      rw [← himg_eq] at hxBC
      obtain ⟨o, ho, heo⟩ := Finset.mem_image.mp hxBC
      have ho_open : w o = true := (Finset.mem_filter.mp ho).2
      have hcm : circMatch w x = o := by
        have := congrArg (circMatch w) heo.symm
        rw [← circMatch_open hneg ho_open] at this
        have hsq : circMatch w (circMatch w o) = o := by
          change (circMatch w * circMatch w) o = o; rw [circMatch_sq_one]; rfl
        rwa [hsq] at this
      rw [hcm]; exact (Finset.mem_filter.mp ho).1
  · intro x hx hfix
    have hwf : w x = false := ((circMatch_fixed_iff hneg x).mp hfix).1
    have hxBC : x ∈ BC := Finset.mem_filter.mpr ⟨hx, hwf⟩
    rw [← himg_eq] at hxBC
    obtain ⟨o, ho, heo⟩ := Finset.mem_image.mp hxBC
    exact ((circMatch_fixed_iff hneg x).mp hfix).2 o (Finset.mem_filter.mp ho).2 heo

-- ============================================================================
-- 5. Peeling Induction: `regionGaps_partition` and `Lemma 3.2`
-- ============================================================================

/-- **Peeling step for `CompatibleFill` at `(0, 1)`:**
When `u : CircWord (m + 2)` (`m ≥ 1`) has `circSum u < 0`, `u 0 = true`, and `circMatch u 0 = 1`:
1. `circSum (peelWord u) = circSum u < 0` and `circMatch u i.succ.succ = (circMatch (peelWord u) i).succ.succ`,
2. `CompatibleFill u fill ↔ isDyck (fill 0) ∧ CompatibleFill (peelWord u) (peelFill fill)`. -/
lemma compatibleFill_peel_iff {m : ℕ} [NeZero m] {u : CircWord (m + 2)}
    (hneg : circSum u < 0) (hu0 : u 0 = true) (hcm0 : circMatch u 0 = ⟨1, by omega⟩)
    (fill : Fin (m + 2) → List Bool) :
    (circSum (peelWord u) = circSum u ∧
      ∀ i : Fin m, circMatch u i.succ.succ = (circMatch (peelWord u) i).succ.succ) ∧
    (CompatibleFill u fill ↔ isDyck (fill 0) ∧ CompatibleFill (peelWord u) (peelFill fill)) := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hu1 : u ⟨1, by omega⟩ = false := by
    rw [circMatch_open hneg hu0] at hcm0
    rw [← hcm0]; exact partnerOpen_is_closing hneg hu0
  have hcm1 : circMatch u ⟨1, by omega⟩ = 0 := by
    rw [← hcm0]; change (circMatch u * circMatch u) 0 = 0; rw [circMatch_sq_one]; rfl
  -- Part 1: restrict u to K := {i.succ.succ | i : Fin m} using `restrict_preserves_circMatch`!
  have hpart1 : circSum (peelWord u) = circSum u ∧
      ∀ i : Fin m, circMatch u i.succ.succ = (circMatch (peelWord u) i).succ.succ := by
    let K : Finset (Fin (m + 2)) := Finset.univ.filter (fun x : Fin (m + 2) => 2 ≤ x.1)
    have hK_closed : ∀ x ∈ K, circMatch u x ∈ K := by
      intro x hx
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      by_contra hlt
      have h01 : circMatch u x = 0 ∨ circMatch u x = ⟨1, by omega⟩ := by
        have hlt2 : (circMatch u x).1 = 0 ∨ (circMatch u x).1 = 1 := by omega
        rcases hlt2 with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1)
      have hsq : circMatch u (circMatch u x) = x := by
        change (circMatch u * circMatch u) x = x; rw [circMatch_sq_one]; rfl
      rcases h01 with h0 | h1
      · rw [h0, hcm0] at hsq; rw [← hsq] at hx; simp at hx
      · rw [h1, hcm1] at hsq; rw [← hsq] at hx; simp at hx
    have hport_ex : ∃ p ∈ K, circMatch u p = p := by
      have hcard := card_ports_eq hneg
      have hpos : 0 < ((Finset.univ : Finset (Fin (m + 2))).filter (fun p => circMatch u p = p)).card := by
        rw [hcard]; omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      have hpfix : circMatch u p = p := (Finset.mem_filter.mp hp).2
      refine ⟨p, ?_, hpfix⟩
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hlt
      have hlt2 : p.1 = 0 ∨ p.1 = 1 := by omega
      rcases hlt2 with h0 | h1
      · have hp0 : p = 0 := Fin.ext h0; rw [hp0, hcm0] at hpfix; simp at hpfix
      · have hp1 : p = ⟨1, by omega⟩ := Fin.ext h1; rw [hp1, hcm1] at hpfix; simp at hpfix
    have hK_card : K.card = m := by
      calc K.card = (Finset.univ : Finset (Fin m)).card := by
            refine Finset.card_bij (fun x _ => (⟨x.1 - 2, by omega⟩ : Fin m)) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro x hx y hy heq
              simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
              have := congrArg Fin.val heq; dsimp only at this; ext; omega
            · intro i _
              refine ⟨i.succ.succ, ?_, by ext; simp⟩
              simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]; simp
        _ = m := by simp
    have hres := restrict_preserves_circMatch hneg K hK_closed hport_ex
    -- Identify K.orderEmbOfFin rfl with `Fin.succ ∘ Fin.succ ∘ Fin.cast hK_card`!
    have hemb : ∀ i : Fin K.card, (K.orderEmbOfFin rfl i : Fin (m + 2)) =
        (⟨i.1, by omega⟩ : Fin m).succ.succ := by
      let f : Fin K.card ↪o Fin (m + 2) :=
        OrderEmbedding.ofStrictMono (fun i => (⟨i.1, by omega⟩ : Fin m).succ.succ)
          (fun a b hab => by change a.1 + 2 < b.1 + 2; exact Nat.add_lt_add_right hab 2)
      have heq_emb : f = K.orderEmbOfFin rfl :=
        Finset.orderEmbOfFin_unique' (rfl : K.card = K.card) (f := f) (fun i => by
          simp only [K, f, Finset.mem_filter, Finset.mem_univ, true_and]; simp)
      intro i; rw [← heq_emb]; rfl
    -- Now transport from Fin K.card to Fin m via hK_card!
    have hsum_eq : circSum (peelWord u) = circSum u := by
      have h1 : circSum u = signVal (u 0) + signVal (u ⟨1, by omega⟩) + circSum (peelWord u) := by
        unfold circSum peelWord
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.succ_zero_eq_one]
        have h1eq : (1 : Fin (m + 2)) = ⟨1, by omega⟩ := by ext; simp
        rw [h1eq]; ring
      rw [hu0, hu1] at h1
      have hst : signVal true = 1 := rfl
      have hsf : signVal false = -1 := rfl
      rw [hst, hsf] at h1; omega
    refine ⟨hsum_eq, fun i => ?_⟩
    have hcast_cm : ∀ (M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂] (heq : M₁ = M₂)
        (w₁ : CircWord M₁) (w₂ : CircWord M₂),
        (∀ x : Fin M₁, w₁ x = w₂ ⟨x.1, heq ▸ x.2⟩) →
        ∀ x : Fin M₁, (circMatch w₁ x).1 = (circMatch w₂ ⟨x.1, heq ▸ x.2⟩).1 := by
      intro M₁ M₂ _ _ heq; subst heq; intro w₁ w₂ hw
      have : w₁ = w₂ := funext hw; subst this; intro _; rfl
    have : NeZero K.card := ⟨by omega⟩
    have hcm_i := hres.2.2 ⟨i.1, by omega⟩
    have hpeel_eq : ∀ x : Fin K.card, u (K.orderEmbOfFin rfl x) = peelWord u ⟨x.1, by omega⟩ := by
      intro x; rw [hemb x]; rfl
    have htr := hcast_cm K.card m hK_card (fun x => u (K.orderEmbOfFin rfl x)) (peelWord u) hpeel_eq ⟨i.1, by omega⟩
    rw [hemb ⟨i.1, by omega⟩, hemb _] at hcm_i
    rw [hcm_i]; ext; simp [htr]
  refine ⟨hpart1, ?_⟩
  -- Part 2: CompatibleFill u fill ↔ isDyck (fill 0) ∧ CompatibleFill (peelWord u) (peelFill fill)
  have hdec := expandList_peel_decomp u fill
  set rest := ((List.finRange m).take (m - 1)).flatMap (fun i => u i.succ.succ :: fill i.succ.succ)
  set D := fill 0
  set L := fill ⟨1, by omega⟩ ++ rest ++ (u ⟨m + 1, by omega⟩ :: fill ⟨m + 1, by omega⟩)
  let N := (m + 2) + ∑ e : Fin (m + 2), (fill e).length
  let N' := m + ∑ i : Fin m, (peelFill fill i).length
  have hN0 : N ≠ 0 := by omega
  have hN'0 : N' ≠ 0 := by omega
  have : NeZero N := ⟨hN0⟩
  have : NeZero N' := ⟨hN'0⟩
  have hw_list : circToList (expandCirc u fill) = (true :: D ++ [false]) ++ L := by
    unfold expandCirc; rw [circToList_listToCirc, hdec.1, hu0, hu1]
    simp [D, L, List.append_assoc]
  have hw'_list : circToList (expandCirc (peelWord u) (peelFill fill)) =
      rest ++ (u ⟨m + 1, by omega⟩ :: (fill ⟨m + 1, by omega⟩ ++ fill ⟨1, by omega⟩)) := by
    unfold expandCirc; rw [circToList_listToCirc]; exact hdec.2
  -- Notice L is a cyclic rotation of circToList (expandCirc (peelWord u) (peelFill fill))!
  -- Specifically: L = fill 1 ++ (rest ++ (u (m+1) :: fill (m+1)))
  -- and circToList w' = (rest ++ (u (m+1) :: fill (m+1))) ++ fill 1!
  set w := expandCirc u fill
  set w' := expandCirc (peelWord u) (peelFill fill)
  have hL_len : L.length = N' := by
    have h1 : L.length = (circToList w').length := by
      rw [hw'_list]; simp [L, List.length_append]
      ring
    rwa [circToList_length] at h1
  have hN_eq : N = D.length + 2 + N' := by
    have h := congrArg List.length hw_list
    rw [circToList_length] at h; simp [hL_len] at h; omega
  have hL_sum : wordSum L = circSum w' := by
    rw [← wordSum_circToList, hw'_list]
    simp [L, wordSum]; ring
  -- Also L = circToList (rot c w') where c = finOfNat N' (N' - (fill 1).length) (or rot (fill 1).length L = w')!
  set wL_circ : CircWord N' := listToCirc L hL_len
  have hwL_sum : circSum wL_circ = circSum w' := by
    rw [← wordSum_circToList]; unfold wL_circ; rw [circToList_listToCirc, hL_sum]
  -- Exact rotation relation: rot (finOfNat N' (fill 1).length) wL_circ = w'!
  have hwL_rot : rot (finOfNat N' (fill ⟨1, by omega⟩).length) wL_circ = w' := by
    have hlist : circToList (rot (finOfNat N' (fill ⟨1, by omega⟩).length) wL_circ) = circToList w' := by
      rw [circToList_rot]; unfold wL_circ; rw [circToList_listToCirc, hw'_list]
      have hsplit : L = fill ⟨1, by omega⟩ ++ (rest ++ (u ⟨m + 1, by omega⟩ :: fill ⟨m + 1, by omega⟩)) := by
        simp [L, List.append_assoc]
      have hlen1 : (fill ⟨1, by omega⟩).length < N' := by
        rw [← hL_len, hsplit, List.length_append]; simp
      have hmod : (finOfNat N' (fill ⟨1, by omega⟩).length).1 = (fill ⟨1, by omega⟩).length := by
        rw [finOfNat_val, Nat.mod_eq_of_lt hlen1]
      rw [hmod, hsplit, List.rotate_append_length_eq]
      simp [List.append_assoc]
    funext i
    have hget := congrArg (fun l => l[i.1]?) hlist
    have h1 : (circToList (rot (finOfNat N' (fill ⟨1, by omega⟩).length) wL_circ))[i.1]? =
        some (rot (finOfNat N' (fill ⟨1, by omega⟩).length) wL_circ i) := by
      simp [circToList]
    have h2 : (circToList w')[i.1]? = some (w' i) := by
      have hi_lt : i.1 < m + ∑ e : Fin m, (peelFill fill e).length := i.2
      simp [circToList, hi_lt]
    rw [h1, h2] at hget
    exact Option.some.inj hget
  -- Kept positions of `expandPosFin u fill`:
  have hpos0 : expandPosFin u fill 0 = 0 := by ext; simp [expandPosFin, expandPos]
  have hpos1 : expandPosFin u fill ⟨1, by omega⟩ = ⟨D.length + 1, by omega⟩ := by
    ext
    simp only [expandPosFin, expandPos]
    have hfilt : Finset.univ.filter (fun b : Fin (m + 2) => b.1 < 1) = {0} := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
      omega
    rw [hfilt, Finset.sum_singleton]; dsimp only [D]; omega
  have hpos_succ2 : ∀ i : Fin m,
      (expandPosFin u fill i.succ.succ).1 =
        (D.length + 2) + (fill ⟨1, by omega⟩).length + (expandPosFin (peelWord u) (peelFill fill) i).1 := by
    intro i
    simp only [expandPosFin, expandPos, Fin.val_succ]
    -- Split {b : Fin (m + 2) | b.1 < i.1 + 2} into {0, 1} ∪ {j.succ.succ | j.1 < i.1}
    let S1 : Finset (Fin (m + 2)) := {0, ⟨1, by omega⟩}
    let S2 : Finset (Fin (m + 2)) :=
      (Finset.univ.filter (fun j : Fin m => j.1 < i.1)).image (fun j => j.succ.succ)
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [S1, S2, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at h1 h2
      obtain ⟨j, _, rfl⟩ := h2
      rcases h1 with h | h <;> (have := congrArg Fin.val h; simp at this)
    have hun : S1 ∪ S2 = Finset.univ.filter (fun b : Fin (m + 2) => b.1 < i.1 + 2) := by
      ext b
      simp only [S1, S2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_zero]
      constructor
      · rintro ((h | h) | ⟨j, hj, heq⟩)
        · omega
        · omega
        · simp only [Fin.val_succ] at heq; omega
      · intro hb
        by_cases h0 : b.1 = 0
        · exact Or.inl (Or.inl h0)
        · by_cases h1 : b.1 = 1
          · exact Or.inl (Or.inr h1)
          · exact Or.inr ⟨⟨b.1 - 2, by omega⟩, by dsimp only; omega, by simp; omega⟩
    rw [← hun, Finset.sum_union hdisj]
    have hS1 : ∑ b ∈ S1, (fill b).length = D.length + (fill ⟨1, by omega⟩).length := by
      rw [Finset.sum_pair (by intro h; simp at h)]
    have hS2 : ∑ b ∈ S2, (fill b).length =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), (peelFill fill j).length := by
      rw [Finset.sum_image (fun a _ b _ h => by
        have := congrArg Fin.val h; ext; simp at this; omega)]
      apply Finset.sum_congr rfl
      intro j hj
      have hj_lt : j.1 < i.1 := (Finset.mem_filter.mp hj).2
      have hne : j.1 + 1 ≠ m := by omega
      simp [peelFill, hne]
    rw [hS1, hS2]; omega
  -- Helper: given `isDyck D` and `wordSum L < 0`, `restrict_preserves_circMatch` relates `circMatch w`
  -- on `K_comp := {x | D.length + 2 ≤ x.1}` to `circMatch wL_circ`, hence to `circMatch w'`!
  have hcomp_restrict : isDyck D → wordSum L < 0 →
      ∀ j : Fin N',
        circMatch w ⟨D.length + 2 + j.1, by omega⟩ =
          ⟨D.length + 2 + (circMatch wL_circ j).1, by omega⟩ := by
    intro hD hL_neg
    have hcl := dyck_block_closed_and_portfree w D L hw_list hL_neg hD
    let K : Finset (Fin N) := Finset.univ.filter (fun x : Fin N => D.length + 2 ≤ x.1)
    have hK_closed : ∀ x ∈ K, circMatch w x ∈ K := by
      intro x hx
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      by_contra hlt
      have hB : circMatch w x ∈ Finset.univ.filter (fun y : Fin N => y.1 < D.length + 2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hback := hcl.1 (circMatch w x) hB
      have hsq : circMatch w (circMatch w x) = x := by
        change (circMatch w * circMatch w) x = x; rw [circMatch_sq_one]; rfl
      rw [hsq] at hback
      have := (Finset.mem_filter.mp hback).2; omega
    have hw_neg : circSum w < 0 := ((dyck_block_at_zero_iff w D L hw_list hL_neg).mpr hD).1
    have hport_ex : ∃ p ∈ K, circMatch w p = p := by
      have hpos : 0 < ((Finset.univ : Finset (Fin N)).filter (fun p => circMatch w p = p)).card := by
        rw [card_ports_eq hw_neg]; omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      have hpfix := (Finset.mem_filter.mp hp).2
      refine ⟨p, ?_, hpfix⟩
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hlt
      exact hcl.2 p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) hpfix
    have hK_card : K.card = N' := by
      rw [← Fintype.card_fin N', ← Finset.card_univ]
      refine Finset.card_bij (fun x _ => (⟨x.1 - (D.length + 2), by omega⟩ : Fin N')) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x hx y hy heq
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        have := congrArg Fin.val heq; dsimp only at this; ext; omega
      · intro j _
        refine ⟨⟨D.length + 2 + j.1, by omega⟩, ?_, by ext; simp⟩
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]; simp
    have hres := restrict_preserves_circMatch hw_neg K hK_closed hport_ex
    have hemb : ∀ x : Fin K.card, (K.orderEmbOfFin rfl x : Fin N) = ⟨D.length + 2 + x.1, by omega⟩ := by
      let f : Fin K.card ↪o Fin N :=
        ⟨⟨fun x => ⟨D.length + 2 + x.1, by omega⟩,
          fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩,
          fun {_ _} => Nat.add_le_add_iff_left⟩
      have h1 : f = K.orderEmbOfFin rfl :=
        Finset.orderEmbOfFin_unique' (rfl : K.card = K.card) (f := f) (fun x => by
          simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
          change D.length + 2 ≤ D.length + 2 + x.1; omega)
      intro x; rw [← h1]; rfl
    have hwL_eq : ∀ x : Fin K.card, w (K.orderEmbOfFin rfl x) = wL_circ ⟨x.1, by omega⟩ := by
      intro x
      rw [hemb x]
      have hget := congrArg (fun l => l[D.length + 2 + x.1]?) hw_list
      have hbl : (true :: D ++ [false]).length = D.length + 2 := by simp
      rw [List.getElem?_append_right (by omega), hbl, Nat.add_sub_cancel_left] at hget
      have hlt_w : D.length + 2 + x.1 < m + 2 + ∑ e : Fin (m + 2), (fill e).length := by
        change D.length + 2 + x.1 < N; omega
      have h1 : (circToList w)[D.length + 2 + x.1]? = some (w ⟨D.length + 2 + x.1, hlt_w⟩) := by
        simp [circToList, hlt_w]
      have h2 : L[x.1]? = some (wL_circ ⟨x.1, by omega⟩) := by
        unfold wL_circ listToCirc
        simp [show x.1 < L.length by omega]
      rw [h1, h2] at hget
      exact Option.some.inj hget
    have hcast_cm : ∀ (M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂] (heq : M₁ = M₂)
        (w₁ : CircWord M₁) (w₂ : CircWord M₂),
        (∀ x : Fin M₁, w₁ x = w₂ ⟨x.1, heq ▸ x.2⟩) →
        ∀ x : Fin M₁, (circMatch w₁ x).1 = (circMatch w₂ ⟨x.1, heq ▸ x.2⟩).1 := by
      intro M₁ M₂ _ _ heq; subst heq; intro w₁ w₂ hw'
      have : w₁ = w₂ := funext hw'; subst this; intro _; rfl
    have : NeZero K.card := ⟨by omega⟩
    intro j
    have hcm_j := hres.2.2 ⟨j.1, by omega⟩
    have htr := hcast_cm K.card N' hK_card (fun x => w (K.orderEmbOfFin rfl x)) wL_circ hwL_eq ⟨j.1, by omega⟩
    rw [hemb ⟨j.1, by omega⟩, hemb _] at hcm_j
    rw [hcm_j]; ext; simp [htr]
  -- Combine into the iff!
  constructor
  · intro hcomp
    -- First show wordSum L < 0! Wait: we have circSum w < 0 and circMatch w 0 = D.length + 1!
    -- From circMatch w 0 = D.length + 1 and circSum w < 0, wait: does `dyck_block_at_zero_iff` need `hL` FIRST?
    -- Actually, we only used `hL` in the (←) direction of `dyck_block_at_zero_iff`!
    -- Let's check: in (→), we ONLY need `circSum w < 0` and `circMatch w 0 = D.length + 1`!
    have hD : isDyck D := by
      have hneg_w : circSum w < 0 := hcomp.1
      have hcm_0 : circMatch w 0 = ⟨D.length + 1, by omega⟩ := by
        have h := hcomp.2 0; rwa [hpos0, hcm0, hpos1] at h
      have hw0 : w 0 = true := by unfold w; rw [← hpos0, expandCirc_at_kept, hu0]
      rw [circMatch_open hneg_w hw0] at hcm_0
      have hd_eq : firstReturnDist w 0 = D.length + 1 := by
        have hsp := firstReturnDist_spec hneg_w hw0
        have hv := congrArg Fin.val hcm_0
        unfold partnerOpen at hv
        simp only [zero_add, finOfNat_val] at hv
        rwa [Nat.mod_eq_of_lt hsp.2.1] at hv
      have hsp := firstReturnDist_spec hneg_w hw0
      rw [hd_eq] at hsp
      have htake_D : ∀ t ≤ D.length, circWalk w 0 (t + 1) = 1 + wordSum (D.take t) := by
        intro t ht
        rw [circWalk_eq_wordSum_take w (by omega), hw_list]
        have h1 : ((true :: D ++ [false]) ++ L).take (t + 1) = true :: D.take t := by
          rw [List.cons_append, List.cons_append, List.take_succ_cons,
            List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length ht]
        rw [h1]; simp [wordSum, signVal]
      have htake_end : circWalk w 0 (D.length + 2) = wordSum D := by
        rw [circWalk_eq_wordSum_take w (by omega), hw_list]
        have h1 : ((true :: D ++ [false]) ++ L).take (D.length + 2) = true :: D ++ [false] := by
          have hbl : (true :: D ++ [false]).length = D.length + 2 := by simp
          rw [List.take_left' hbl]
        rw [h1, List.cons_append, wordSum_cons, wordSum_append]
        have hst : signVal true = 1 := rfl
        have hsf : wordSum [false] = -1 := rfl
        rw [hst, hsf]; ring
      refine ⟨fun t ht => ?_, ?_⟩
      · have hpos := hsp.2.2.2 (t + 1) (by omega) (by omega)
        rw [htake_D t ht] at hpos; omega
      · have h0 := hsp.2.2.1
        rw [show D.length + 1 + 1 = D.length + 2 by omega, htake_end] at h0; exact h0
    have hL_neg : wordSum L < 0 := by
      have hsum_w : circSum w = wordSum L := by
        rw [← wordSum_circToList, hw_list, wordSum_append, List.cons_append, wordSum_cons, wordSum_append]
        have hst : signVal true = 1 := rfl
        have hsf : wordSum [false] = -1 := rfl
        rw [hst, hsf, hD.2]; ring
      have hcw : circSum w < 0 := hcomp.1
      omega
    refine ⟨hD, by rw [← hL_sum]; exact hL_neg, fun i => ?_⟩
    -- Use hcomp_restrict + hwL_rot!
    have hr := hcomp_restrict hD hL_neg
    have hi_w := hcomp.2 i.succ.succ
    rw [hpart1.2 i] at hi_w
    set c : Fin N' := finOfNat N' (fill ⟨1, by omega⟩).length
    have hlen1_lt : (fill ⟨1, by omega⟩).length < N' := by
      have hsplit : L = fill ⟨1, by omega⟩ ++ (rest ++ (u ⟨m + 1, by omega⟩ :: fill ⟨m + 1, by omega⟩)) := by
        simp [L, List.append_assoc]
      rw [← hL_len, hsplit, List.length_append]; simp
    have hpos_L : ∀ x : Fin m,
        expandPosFin u fill x.succ.succ =
          ⟨D.length + 2 + (expandPosFin (peelWord u) (peelFill fill) x + c).1, by
            have hlt : (expandPosFin (peelWord u) (peelFill fill) x + c).1 < N' := Fin.is_lt _
            change D.length + 2 + _ < N; omega⟩ := by
      intro x
      ext
      rw [hpos_succ2 x]
      have hsum_lt : (expandPosFin (peelWord u) (peelFill fill) x).1 + (fill ⟨1, by omega⟩).length < N' := by
        have hlast : expandPos (peelFill fill) x + (fill ⟨1, by omega⟩).length < N' := by
          unfold expandPos
          have hnot_last : (⟨m - 1, by omega⟩ : Fin m) ∉ Finset.univ.filter (fun b : Fin m => b.1 < x.1) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          have hle : ∑ b ∈ Finset.univ.filter (fun b : Fin m => b.1 < x.1), (peelFill fill b).length +
              (peelFill fill ⟨m - 1, by omega⟩).length ≤ ∑ b : Fin m, (peelFill fill b).length := by
            have hsub : insert (⟨m - 1, by omega⟩ : Fin m)
                (Finset.univ.filter (fun b : Fin m => b.1 < x.1)) ⊆ Finset.univ := Finset.subset_univ _
            have hsum := Finset.sum_le_sum_of_subset (f := fun b : Fin m => (peelFill fill b).length) hsub
            rw [Finset.sum_insert hnot_last] at hsum; omega
          have hlast_len : (peelFill fill ⟨m - 1, by omega⟩).length =
              (fill ⟨m + 1, by omega⟩).length + (fill ⟨1, by omega⟩).length := by
            simp [peelFill, show m - 1 + 1 = m by omega]
          dsimp only [N']; omega
        exact hlast
      simp only [Fin.val_add, c, finOfNat_val]
      rw [Nat.mod_eq_of_lt hlen1_lt, Nat.mod_eq_of_lt hsum_lt]; omega
    rw [hpos_L i, hpos_L (circMatch (peelWord u) i), hr] at hi_w
    have hv := congrArg Fin.val hi_w
    dsimp only at hv
    have hcm_wL : circMatch wL_circ (expandPosFin (peelWord u) (peelFill fill) i + c) =
        expandPosFin (peelWord u) (peelFill fill) (circMatch (peelWord u) i) + c :=
      Fin.ext (Nat.add_left_cancel hv)
    change circMatch w' (expandPosFin (peelWord u) (peelFill fill) i) = _
    rw [← hwL_rot, circMatch_rot, hcm_wL]; abel
  · rintro ⟨hD, hcomp'⟩
    have hL_neg : wordSum L < 0 := by rw [hL_sum]; exact hcomp'.1
    have hdyck := (dyck_block_at_zero_iff w D L hw_list hL_neg).mpr hD
    refine ⟨hdyck.1, fun a => ?_⟩
    by_cases ha0 : a.1 = 0
    · have ha_eq : a = 0 := Fin.ext ha0; rw [ha_eq]
      rw [hpos0, hcm0, hpos1]; exact hdyck.2
    · by_cases ha1 : a.1 = 1
      · have ha_eq : a = ⟨1, by omega⟩ := Fin.ext ha1; rw [ha_eq]
        rw [hpos1, hcm1, hpos0]
        have := congrArg (circMatch w) hdyck.2.symm
        have hsq : circMatch w (circMatch w 0) = 0 := by
          change (circMatch w * circMatch w) 0 = 0; rw [circMatch_sq_one]; rfl
        rwa [hsq] at this
      · set i : Fin m := ⟨a.1 - 2, by omega⟩
        have ha_eq : a = i.succ.succ := by ext; simp [i]; omega
        rw [ha_eq, hpart1.2 i]
        have hr := hcomp_restrict hD hL_neg
        set c : Fin N' := finOfNat N' (fill ⟨1, by omega⟩).length
        have hlen1_lt : (fill ⟨1, by omega⟩).length < N' := by
          have hsplit : L = fill ⟨1, by omega⟩ ++ (rest ++ (u ⟨m + 1, by omega⟩ :: fill ⟨m + 1, by omega⟩)) := by
            simp [L, List.append_assoc]
          rw [← hL_len, hsplit, List.length_append]; simp
        have hpos_L : ∀ x : Fin m,
            expandPosFin u fill x.succ.succ =
              ⟨D.length + 2 + (expandPosFin (peelWord u) (peelFill fill) x + c).1, by
                have hlt : (expandPosFin (peelWord u) (peelFill fill) x + c).1 < N' := Fin.is_lt _
                change D.length + 2 + _ < N; omega⟩ := by
          intro x; ext; rw [hpos_succ2 x]
          have hsum_lt : (expandPosFin (peelWord u) (peelFill fill) x).1 + (fill ⟨1, by omega⟩).length < N' := by
            unfold expandPosFin expandPos
            have hnot_last : (⟨m - 1, by omega⟩ : Fin m) ∉ Finset.univ.filter (fun b : Fin m => b.1 < x.1) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            have hsub : insert (⟨m - 1, by omega⟩ : Fin m)
                (Finset.univ.filter (fun b : Fin m => b.1 < x.1)) ⊆ Finset.univ := Finset.subset_univ _
            have hsum := Finset.sum_le_sum_of_subset (f := fun b : Fin m => (peelFill fill b).length) hsub
            rw [Finset.sum_insert hnot_last] at hsum
            have hlast_len : (peelFill fill ⟨m - 1, by omega⟩).length =
                (fill ⟨m + 1, by omega⟩).length + (fill ⟨1, by omega⟩).length := by
              simp [peelFill, show m - 1 + 1 = m by omega]
            dsimp only [N']; omega
          simp only [Fin.val_add, c, finOfNat_val]
          rw [Nat.mod_eq_of_lt hlen1_lt, Nat.mod_eq_of_lt hsum_lt]; omega
        rw [hpos_L i, hpos_L (circMatch (peelWord u) i), hr]
        have hcm_w' : circMatch w' (expandPosFin (peelWord u) (peelFill fill) i) =
            expandPosFin (peelWord u) (peelFill fill) (circMatch (peelWord u) i) := hcomp'.2 i
        rw [← hwL_rot, circMatch_rot] at hcm_w'
        have hcm_wL := eq_add_of_sub_eq hcm_w'
        exact Fin.ext (by dsimp only; rw [hcm_wL])

/-- **Peeling step for `regionPerm` at `(0, 1)`:**
When `u : CircWord (m + 2)` (`m ≥ 1`) has `circSum u < 0`, `u 0 = true`, `circMatch u 0 = 1`:
- `regionPerm u 0 = 0`, so `regionGaps u 0 = [0]` and `regionWord u fill 0 = fill 0`;
- `regionPerm u (-1) = 1` and `regionPerm u 1 = (regionPerm (peelWord u) (-1)).succ.succ`;
- for `i ≠ -1 : Fin m`, `regionPerm u i.succ.succ = (regionPerm (peelWord u) i).succ.succ`.
Consequently, for every `v : Fin m`, `regionWord u fill v.succ.succ = regionWord (peelWord u) (peelFill fill) v`,
and the gaps of `regionGaps u v.succ.succ` are `regionGaps (peelWord u) v` mapped via `.succ.succ`
with `1` inserted right after `(-1 : Fin m).succ.succ`! -/
lemma regionPerm_peel_spec {m : ℕ} [NeZero m] {u : CircWord (m + 2)}
    (hneg : circSum u < 0) (hu0 : u 0 = true) (hcm0 : circMatch u 0 = ⟨1, by omega⟩) :
    let u' := peelWord u
    regionPerm u 0 = 0 ∧
    regionPerm u ⟨m + 1, by omega⟩ = ⟨1, by omega⟩ ∧
    regionPerm u ⟨1, by omega⟩ =
      (regionPerm u' ⟨m - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne m)) one_pos⟩).succ.succ ∧
    ∀ i : Fin m, i.1 + 1 ≠ m → regionPerm u i.succ.succ = (regionPerm u' i).succ.succ := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hp1 := (compatibleFill_peel_iff hneg hu0 hcm0 (fun _ => [])).1
  have hcm1 : circMatch u ⟨1, by omega⟩ = 0 := by
    rw [← hcm0]; change (circMatch u * circMatch u) 0 = 0; rw [circMatch_sq_one]; rfl
  have h01 : (0 : Fin (m + 2)) + 1 = ⟨1, by omega⟩ := by ext; simp
  have hm1_1 : (⟨m + 1, by omega⟩ : Fin (m + 2)) + 1 = 0 := by
    ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m + 2)]
  have h1_1 : (⟨1, by omega⟩ : Fin (m + 2)) + 1 = (0 : Fin m).succ.succ := by
    ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m + 2),
      Nat.mod_eq_of_lt (by omega : 2 < m + 2)]
  have hm1_m : (⟨m - 1, by omega⟩ : Fin m) + 1 = 0 := by
    by_cases hm2 : 1 < m
    · ext; simp [Fin.val_add, Nat.mod_eq_of_lt hm2, show m - 1 + 1 = m by omega]
    · have hm1' : m = 1 := by omega
      subst hm1'; exact Subsingleton.elim _ _
  -- Helper: prevPort u p.succ.succ = (prevPort (peelWord u) p).succ.succ for any port p of peelWord u!
  have hprev_peel : ∀ p : Fin m, circMatch (peelWord u) p = p →
      prevPort u p.succ.succ = (prevPort (peelWord u) p).succ.succ := by
    intro p hp
    have hp_u : circMatch u p.succ.succ = p.succ.succ := by rw [hp1.2 p, hp]
    -- Show every port of u has val ≥ 2 (0 and 1 are NOT ports!)
    have hport_ge2 : ∀ x : Fin (m + 2), circMatch u x = x → 2 ≤ x.1 := by
      intro x hx; by_contra hlt
      have hlt2 : x.1 = 0 ∨ x.1 = 1 := by omega
      rcases hlt2 with h0 | h1
      · have hx0 : x = 0 := Fin.ext h0; rw [hx0, hcm0] at hx; simp at hx
      · have hx1 : x = ⟨1, by omega⟩ := Fin.ext h1; rw [hx1, hcm1] at hx; simp at hx
    -- Show prevPort u p.succ.succ = (prevPort (peelWord u) p).succ.succ by checking distance!
    set q := prevPort (peelWord u) p
    have hps_u' := prevPort_spec hp
    have hq_u : circMatch u q.succ.succ = q.succ.succ := by rw [hp1.2 q, hps_u'.2.2.1]
    -- Distance from p.succ.succ backwards to q.succ.succ in Fin (m + 2)
    have hps_u := prevPort_spec hp_u
    set q_u := prevPort u p.succ.succ
    have hqu_ge2 : 2 ≤ q_u.1 := hport_ge2 q_u hps_u.2.2.1
    set q' : Fin m := ⟨q_u.1 - 2, by omega⟩
    have hqu_eq : q_u = q'.succ.succ := by ext; simp [q']; omega
    have hq'_fix : circMatch (peelWord u) q' = q' := by
      have h1 := hps_u.2.2.1; rw [hqu_eq, hp1.2 q'] at h1
      exact Fin.ext (by have := congrArg Fin.val h1; simp at this; omega)
    -- Neither q nor q' can lie strictly between the other and p!
    -- Specifically, in Fin k, the cyclic distance backwards from a to b is:
    -- dist_back k a b = if b < a then a - b else a + k - b!
    have hback_val : ∀ (n : ℕ) [NeZero n] (a b : Fin n) (d : ℕ), 1 ≤ d → d ≤ n →
        a - finOfNat n d = b → d = if b.1 < a.1 then a.1 - b.1 else a.1 + n - b.1 := by
      intro n _ a b d hd1 hd2 heq
      have hv := congrArg Fin.val heq
      rw [Fin.sub_def] at hv
      dsimp only [finOfNat_val] at hv
      by_cases hdn : d = n
      · subst hdn; simp at hv
        have : a.1 = b.1 := by rw [Nat.mod_eq_of_lt a.2] at hv; exact hv
        split_ifs <;> omega
      · have hd_lt : d < n := by omega
        rw [Nat.mod_eq_of_lt hd_lt] at hv
        by_cases hda : d ≤ a.1
        · rw [show n - d + a.1 = n + (a.1 - d) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)] at hv
          split_ifs <;> omega
        · rw [show n - d + a.1 = a.1 + n - d by omega, Nat.mod_eq_of_lt (by omega)] at hv
          split_ifs <;> omega
    have hd_u := hback_val (m + 2) p.succ.succ q_u (prevPortDist u p.succ.succ) hps_u.1 hps_u.2.1 rfl
    have hd_u' := hback_val m p q (prevPortDist (peelWord u) p) hps_u'.1 hps_u'.2.1 rfl
    -- Let d1 be back-dist from p.succ.succ to q.succ.succ in Fin (m+2); must be ≥ prevPortDist u p.succ.succ!
    let d1 := if q.1 < p.1 then p.1 - q.1 else p.1 + (m + 2) - q.1
    have hd1_eq : p.succ.succ - finOfNat (m + 2) d1 = q.succ.succ := by
      ext; rw [Fin.sub_def]; simp only [finOfNat_val, Fin.val_succ, d1]
      change (m + 2 - (if q.1 < p.1 then p.1 - q.1 else p.1 + (m + 2) - q.1) % (m + 2) + (p.1 + 2)) % (m + 2) = q.1 + 2
      by_cases hqp : q.1 < p.1
      · simp only [hqp, ite_true]
        rw [Nat.mod_eq_of_lt (by omega : p.1 - q.1 < m + 2),
          show m + 2 - (p.1 - q.1) + (p.1 + 2) = (m + 2) + (q.1 + 2) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · simp only [hqp, ite_false]
        by_cases hqp_eq : q.1 = p.1
        · rw [show p.1 + (m + 2) - q.1 = m + 2 by omega, Nat.mod_self, Nat.sub_zero,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega : p.1 + (m + 2) - q.1 < m + 2),
            show m + 2 - (p.1 + (m + 2) - q.1) + (p.1 + 2) = q.1 + 2 by omega,
            Nat.mod_eq_of_lt (by omega)]
    have hle1 : prevPortDist u p.succ.succ ≤ d1 := by
      by_contra hgt
      exact hps_u.2.2.2 d1 (by dsimp only [d1]; split_ifs <;> omega) (by omega) (hd1_eq.symm ▸ hq_u)
    -- Let d2 be back-dist from p to q' in Fin m; must be ≥ prevPortDist (peelWord u) p!
    let d2 := if q'.1 < p.1 then p.1 - q'.1 else p.1 + m - q'.1
    have hd2_eq : p - finOfNat m d2 = q' := by
      ext; rw [Fin.sub_def]; dsimp only [finOfNat_val, d2]
      by_cases hqp : q'.1 < p.1
      · simp only [hqp, ite_true]
        rw [Nat.mod_eq_of_lt (by omega : p.1 - q'.1 < m),
          show m - (p.1 - q'.1) + p.1 = m + q'.1 by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt q'.2]
      · simp only [hqp, ite_false]
        by_cases hqp_eq : q'.1 = p.1
        · rw [show p.1 + m - q'.1 = m by omega, Nat.mod_self, Nat.sub_zero,
            Nat.add_mod_left, Nat.mod_eq_of_lt p.2]; omega
        · rw [Nat.mod_eq_of_lt (by omega : p.1 + m - q'.1 < m),
            show m - (p.1 + m - q'.1) + p.1 = q'.1 by omega, Nat.mod_eq_of_lt q'.2]
    have hle2 : prevPortDist (peelWord u) p ≤ d2 := by
      by_contra hgt
      exact hps_u'.2.2.2 d2 (by dsimp only [d2]; split_ifs <;> omega) (by omega) (hd2_eq.symm ▸ hq'_fix)
    -- Compare hd_u, hd_u', hle1, hle2: forces q'.1 = q.1!
    have hqu_val : q_u.1 = q'.1 + 2 := by rw [hqu_eq]; rfl
    have hqq' : q'.1 = q.1 := by
      dsimp only [d1, d2] at hle1 hle2
      rw [hqu_val] at hd_u
      simp only [Fin.val_succ] at hd_u
      split_ifs at hd_u hd_u' hle1 hle2 <;> omega
    rw [hqu_eq]; ext; simp [hqq']
  -- Now prove the 4 assertions!
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold regionPerm; dsimp only [Equiv.coe_fn_mk]
    rw [h01, hcm1]; simp
  · unfold regionPerm; dsimp only [Equiv.coe_fn_mk]
    rw [hm1_1, hcm0]; simp
  · unfold regionPerm; dsimp only [Equiv.coe_fn_mk]
    rw [h1_1, hm1_m, hp1.2 0]
    by_cases hfix : circMatch (peelWord u) 0 = 0
    · simp only [hfix, ite_true]
      exact hprev_peel 0 hfix
    · have hfix' : (circMatch (peelWord u) 0).succ.succ ≠ (0 : Fin m).succ.succ := by
        intro h; exact hfix (Fin.ext (by have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega))
      simp only [hfix, hfix', ite_false]
  · intro i hi
    have hi_succ : i.succ.succ + 1 = (i + 1).succ.succ := by
      have hi1_val : (i + 1).1 = i.1 + 1 := by
        simp only [Fin.val_add, Fin.val_one']
        have hm2 : 1 < m := by omega
        rw [Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt (by omega : i.1 + 1 < m)]
      ext; simp only [Fin.val_add, Fin.val_one', Fin.val_succ, hi1_val]
      rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2), Nat.mod_eq_of_lt (by omega : i.1 + 2 + 1 < m + 2)]
    unfold regionPerm; dsimp only [Equiv.coe_fn_mk]
    rw [hi_succ, hp1.2 (i + 1)]
    by_cases hfix : circMatch (peelWord u) (i + 1) = i + 1
    · simp only [hfix, ite_true]
      exact hprev_peel (i + 1) hfix
    · have hfix' : (circMatch (peelWord u) (i + 1)).succ.succ ≠ (i + 1).succ.succ := by
        intro h; exact hfix (Fin.ext (by have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega))
      simp only [hfix, hfix', ite_false]

/-- **Helper on cycle insertion:**
Given permutations `σ : Equiv.Perm (Fin m)` and `τ : Equiv.Perm (Fin (m + 2))` satisfying:
- `τ 0 = 0`,
- `τ (last.succ.succ) = 1`, `τ 1 = (σ last).succ.succ`,
- `τ i.succ.succ = (σ i).succ.succ` for `i ≠ last`,
describe the exact cycle of `v.succ.succ` under `τ`:
1. If `last` is NOT in the `σ`-cycle of `v`, then `minPeriod τ v.succ.succ = minPeriod σ v`,
   and `(τ ^ t) v.succ.succ = ((σ ^ t) v).succ.succ` for all `t`.
2. If `last = (σ ^ t*) v` (`t* < minPeriod σ v`), then `minPeriod τ v.succ.succ = minPeriod σ v + 1`,
   and the `τ`-cycle inserts `1` immediately after `last.succ.succ`! -/
lemma cycle_peel_relation {m : ℕ} [NeZero m]
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin (m + 2)))
    (last : Fin m)
    (_hτ0 : τ 0 = 0)
    (hτ_last : τ last.succ.succ = ⟨1, by omega⟩)
    (hτ_one : τ ⟨1, by omega⟩ = (σ last).succ.succ)
    (hτ_other : ∀ i : Fin m, i ≠ last → τ i.succ.succ = (σ i).succ.succ)
    (v : Fin m) :
    let L := minPeriod σ v
    ((∀ t < L, (σ ^ t) v ≠ last) →
      minPeriod τ v.succ.succ = L ∧
      (List.range (minPeriod τ v.succ.succ)).map (fun t => (τ ^ t) v.succ.succ) =
        ((List.range L).map (fun t => (σ ^ t) v)).map (fun i => i.succ.succ)) ∧
    (∀ t₀ < L, (σ ^ t₀) v = last →
      minPeriod τ v.succ.succ = L + 1 ∧
      (List.range (minPeriod τ v.succ.succ)).map (fun t => (τ ^ t) v.succ.succ) =
        (((List.range (t₀ + 1)).map (fun t => ((σ ^ t) v).succ.succ)) ++
          [⟨1, by omega⟩]) ++
        ((List.range (L - (t₀ + 1))).map (fun s => ((σ ^ (t₀ + 1 + s)) v).succ.succ))) := by
  intro L
  have hL_pos : 0 < L := minPeriod_pos σ v
  -- Distinctness of (σ ^ t) v for t < L
  have hσ_inj : ∀ a < L, ∀ b < L, (σ ^ a) v = (σ ^ b) v → a = b := by
    intro a ha b hb heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hper : (σ ^ (b - a)) v = v := by
        have h := congrArg (fun x => ((σ ^ a)⁻¹ : Equiv.Perm (Fin m)) x) heq
        change ((σ ^ a)⁻¹ * σ ^ a) v = ((σ ^ a)⁻¹ * σ ^ b) v at h
        rw [inv_mul_cancel] at h
        have hba : (σ ^ a)⁻¹ * σ ^ b = σ ^ (b - a) := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add]
          rw [show -(a : ℤ) + (b : ℤ) = ((b - a : ℕ) : ℤ) by omega, zpow_natCast]
        rw [hba] at h; exact h.symm
      have := minPeriod_minimal σ v (by omega) hper; omega
    · have hper : (σ ^ (a - b)) v = v := by
        have h := congrArg (fun x => ((σ ^ b)⁻¹ : Equiv.Perm (Fin m)) x) heq
        change ((σ ^ b)⁻¹ * σ ^ a) v = ((σ ^ b)⁻¹ * σ ^ b) v at h
        rw [inv_mul_cancel] at h
        have hab : (σ ^ b)⁻¹ * σ ^ a = σ ^ (a - b) := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add]
          rw [show -(b : ℤ) + (a : ℤ) = ((a - b : ℕ) : ℤ) by omega, zpow_natCast]
        rw [hab] at h; exact h
      have := minPeriod_minimal σ v (by omega) hper; omega
  constructor
  · -- Case 1: last not in cycle
    intro hnot
    have hpow : ∀ t ≤ L, (τ ^ t) v.succ.succ = ((σ ^ t) v).succ.succ := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ', pow_succ']
        change τ ((τ ^ t) v.succ.succ) = (σ ((σ ^ t) v)).succ.succ
        rw [ih (by omega), hτ_other _ (hnot t (by omega))]
    have hper : minPeriod τ v.succ.succ = L := by
      apply le_antisymm
      · exact minPeriod_minimal τ v.succ.succ hL_pos (by rw [hpow L le_rfl, pow_minPeriod])
      · by_contra hlt
        have hlt' : minPeriod τ v.succ.succ < L := by omega
        have h1 := pow_minPeriod τ v.succ.succ
        rw [hpow _ hlt'.le] at h1
        have h2 : (σ ^ minPeriod τ v.succ.succ) v = v :=
          Fin.ext (by have := congrArg Fin.val h1; simp at this; omega)
        have := minPeriod_minimal σ v (minPeriod_pos τ v.succ.succ) h2
        omega
    refine ⟨hper, ?_⟩
    rw [hper, List.map_map]
    apply List.map_congr_left
    intro t ht
    exact hpow t (Nat.le_of_lt (List.mem_range.mp ht))
  · -- Case 2: last = (σ ^ t₀) v with t₀ < L
    intro t₀ ht₀ hlast
    have hpow_le : ∀ t ≤ t₀, (τ ^ t) v.succ.succ = ((σ ^ t) v).succ.succ := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ', pow_succ']
        change τ ((τ ^ t) v.succ.succ) = (σ ((σ ^ t) v)).succ.succ
        have hne : (σ ^ t) v ≠ last := by
          intro h; have := hσ_inj t (by omega) t₀ ht₀ (h.trans hlast.symm); omega
        rw [ih (by omega), hτ_other _ hne]
    have hpow_one : (τ ^ (t₀ + 1)) v.succ.succ = ⟨1, by omega⟩ := by
      rw [pow_succ']
      change τ ((τ ^ t₀) v.succ.succ) = ⟨1, by omega⟩
      rw [hpow_le t₀ le_rfl, hlast, hτ_last]
    have hpow_after : ∀ s ≤ L - (t₀ + 1),
        (τ ^ (t₀ + 2 + s)) v.succ.succ = ((σ ^ (t₀ + 1 + s)) v).succ.succ := by
      intro s hs
      induction s with
      | zero =>
        rw [add_zero, show t₀ + 2 = (t₀ + 1) + 1 by omega, pow_succ']
        change τ ((τ ^ (t₀ + 1)) v.succ.succ) = ((σ ^ (t₀ + 1)) v).succ.succ
        rw [hpow_one, hτ_one, ← hlast, pow_succ']
        rfl
      | succ s ih =>
        rw [show t₀ + 2 + (s + 1) = (t₀ + 2 + s) + 1 by omega, pow_succ',
          show t₀ + 1 + (s + 1) = (t₀ + 1 + s) + 1 by omega, pow_succ']
        change τ ((τ ^ (t₀ + 2 + s)) v.succ.succ) = (σ ((σ ^ (t₀ + 1 + s)) v)).succ.succ
        have hne : (σ ^ (t₀ + 1 + s)) v ≠ last := by
          intro h; have := hσ_inj (t₀ + 1 + s) (by omega) t₀ ht₀ (h.trans hlast.symm); omega
        rw [ih (by omega), hτ_other _ hne]
    have hper : minPeriod τ v.succ.succ = L + 1 := by
      apply le_antisymm
      · apply minPeriod_minimal τ v.succ.succ (by omega)
        have h := hpow_after (L - (t₀ + 1)) le_rfl
        rw [show t₀ + 2 + (L - (t₀ + 1)) = L + 1 by omega,
            show t₀ + 1 + (L - (t₀ + 1)) = L by omega, pow_minPeriod] at h
        exact h
      · by_contra hlt
        set p := minPeriod τ v.succ.succ
        have hp_pos : 0 < p := minPeriod_pos τ v.succ.succ
        have hp_eq : (τ ^ p) v.succ.succ = v.succ.succ := pow_minPeriod τ v.succ.succ
        by_cases h1 : p ≤ t₀
        · rw [hpow_le p h1] at hp_eq
          have h2 : (σ ^ p) v = v := Fin.ext (by have := congrArg Fin.val hp_eq; simp at this; omega)
          have := minPeriod_minimal σ v hp_pos h2; omega
        · by_cases h2 : p = t₀ + 1
          · rw [h2, hpow_one] at hp_eq
            have := congrArg Fin.val hp_eq; simp at this
          · have hp_ge : t₀ + 2 ≤ p := by omega
            have h3 := hpow_after (p - (t₀ + 2)) (by omega)
            rw [show t₀ + 2 + (p - (t₀ + 2)) = p by omega, hp_eq] at h3
            have h4 : (σ ^ (t₀ + 1 + (p - (t₀ + 2)))) v = v :=
              Fin.ext (by have := congrArg Fin.val h3; simp at this; omega)
            have := minPeriod_minimal σ v (by omega) h4; omega
    refine ⟨hper, ?_⟩
    rw [hper]
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      simp only [List.length_map, List.length_range] at hk1
      simp only [List.getElem_map, List.getElem_range]
      by_cases hk_le : k ≤ t₀
      · rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_map, List.getElem_range]
        exact hpow_le k hk_le
      · by_cases hk_eq : k = t₀ + 1
        · subst hk_eq
          rw [List.getElem_append_left (by simp),
            List.getElem_append_right (by simp)]
          simp [hpow_one]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_map, List.length_range, List.length_singleton,
            List.getElem_map, List.getElem_range]
          have h := hpow_after (k - (t₀ + 2)) (by omega)
          rwa [show t₀ + 2 + (k - (t₀ + 2)) = k by omega,
            show t₀ + 1 + (k - (t₀ + 2)) = t₀ + 1 + (k - (t₀ + 1 + 1)) by omega] at h

/-- **Main Structural Theorem of Section 3.2 (Region Cycle Partition + `Lemma 3.2`):**
For EVERY `k ≥ 1` (`[NeZero k]`) and EVERY negative-sum circular word `u : CircWord k`
(`circSum u < 0`):
1. Every `regionGaps u v` (`v ∈ regionReps u`) is `Nodup`.
2. The sets `(regionGaps u v).toFinset` for `v ∈ regionReps u` are pairwise disjoint and cover
   every gap `e : Fin k` (so `regionReps u` is a complete set of cycle representatives of `regionPerm u`!).
3. **(`Lemma 3.2`):** For every gap filling `fill : Fin k → List Bool`:
   `CompatibleFill u fill ↔ (∀ a ∈ opensFinset u, isDyck (regionWord u fill a)) ∧ (∀ p ∈ portsFinset u, endsAtMin (regionWord u fill p))`. -/
theorem lemma_3_2_structure :
    ∀ (n : ℕ) (k : ℕ) [NeZero k] (u : CircWord k),
      (opensFinset u).card = n → circSum u < 0 →
      (∀ v ∈ regionReps u, (regionGaps u v).Nodup) ∧
      (∀ v₁ ∈ regionReps u, ∀ v₂ ∈ regionReps u, v₁ ≠ v₂ →
        ∀ e, e ∈ regionGaps u v₁ → e ∉ regionGaps u v₂) ∧
      (∀ e : Fin k, ∃ v ∈ regionReps u, e ∈ regionGaps u v) ∧
      (∀ fill : Fin k → List Bool,
        CompatibleFill u fill ↔
          (∀ a ∈ opensFinset u, isDyck (regionWord u fill a)) ∧
          (∀ p ∈ portsFinset u, endsAtMin (regionWord u fill p))) := by
  intro n
  induction n with
  | zero =>
    intro k _ u hcard hneg
    have hempty : opensFinset u = ∅ := Finset.card_eq_zero.mp hcard
    have hall : ∀ i : Fin k, u i = false := all_false_of_opens_empty hempty
    have hcm : ∀ i : Fin k, circMatch u i = i := fun i =>
      (circMatch_fixed_iff hneg i).mpr ⟨hall i, fun j hj _ => by rw [hall j] at hj; cases hj⟩
    have hports : portsFinset u = Finset.univ := by
      ext i; simp [portsFinset, hcm i]
    have hreps : regionReps u = Finset.univ := by
      simp [regionReps, hempty, hports]
    have hperm : regionPerm u = 1 := regionPerm_eq_one_of_all_false hall
    have hlen1 : ∀ v : Fin k, regionCycleLen u v = 1 := by
      intro v; unfold regionCycleLen
      apply le_antisymm
      · exact minPeriod_minimal _ _ one_pos (by simp [hperm])
      · exact minPeriod_pos _ _
    have hgaps : ∀ v : Fin k, regionGaps u v = [v] := by
      intro v; unfold regionGaps; rw [hlen1 v]; simp
    have hword : ∀ fill v, regionWord u fill v = fill v := by
      intro fill v; unfold regionWord; rw [hgaps v]; simp
    refine ⟨fun v _ => by rw [hgaps v]; simp, ?_, ?_, ?_⟩
    · intro v₁ _ v₂ _ hne e he1 he2
      rw [hgaps v₁, List.mem_singleton] at he1
      rw [hgaps v₂, List.mem_singleton] at he2
      exact hne (he1.symm.trans he2)
    · intro e; exact ⟨e, by rw [hreps]; exact Finset.mem_univ e, by rw [hgaps e]; simp⟩
    · intro fill
      rw [compatibleFill_iff_of_all_false hall fill]
      simp [hempty, hports, hword]
  | succ n ih =>
    intro k _ u hcard hneg
    -- Step 1: pick an adjacent matched pair (a, a + 1) and rotate by a so it sits at (0, 1)!
    have hne_opens : (opensFinset u).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha_open, ha_cm⟩ := exists_adjacent_matched_pair hneg hne_opens
    -- Helper: reduce to the rotated word `v := rot a u`!
    -- First show `k ≥ 3` (since u has an opening, its closing, and at least one port!)
    have hk_ge3 : 3 ≤ k := by
      have hct := wordSum_eq_two_mul_countTrue_sub (circToList u)
      rw [wordSum_circToList, circToList_length] at hct
      have hpos_open : 1 ≤ countTrue (circToList u) := by
        have hmem : a.1 < (circToList u).length := by rw [circToList_length]; exact a.2
        have : true ∈ circToList u := by
          rw [List.mem_iff_getElem]; exact ⟨a.1, hmem, by simpa [circToList] using ha_open⟩
        exact List.count_pos_iff.mpr this
      omega
    -- Rewrite k = m + 2 with m = k - 2 ≥ 1
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have : NeZero m := ⟨by omega⟩
    -- Work on `v := rot a u : CircWord (m + 2)` where `v 0 = true` and `circMatch v 0 = 1`!
    set v := rot a u
    have hv_neg : circSum v < 0 := by rwa [circSum_rot]
    have hv0 : v 0 = true := by simp [v, rot, ha_open]
    have hv_cm0 : circMatch v 0 = ⟨1, by omega⟩ := by
      rw [circMatch_rot, zero_add, ha_cm]
      ext; simp
    -- Apply peel lemmas to v!
    set v' := peelWord v
    have hpeel_base := (compatibleFill_peel_iff hv_neg hv0 hv_cm0 (fun _ => [])).1
    have hv'_neg : circSum v' < 0 := by rw [hpeel_base.1]; exact hv_neg
    -- Count opensFinset v' = n!
    have hv_opens_card : (opensFinset v).card = n + 1 := by
      rw [← hcard]
      refine Finset.card_bij (fun x _ => x + a) ?_ ?_ ?_
      · intro x hx; simp only [opensFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
      · intro x _ y _ h; exact add_right_cancel h
      · intro y hy; refine ⟨y - a, ?_, sub_add_cancel y a⟩
        simp only [opensFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        simp [v, rot, hy]
    have hv'_opens_card : (opensFinset v').card = n := by
      have hv1 : v ⟨1, by omega⟩ = false := by
        rw [circMatch_open hv_neg hv0] at hv_cm0
        rw [← hv_cm0]; exact partnerOpen_is_closing hv_neg hv0
      have hcard_eq : (opensFinset v).card = (opensFinset v').card + 1 := by
        have h0_mem : (0 : Fin (m + 2)) ∈ opensFinset v :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩
        rw [← Finset.card_erase_add_one h0_mem]
        congr 1
        refine Finset.card_bij (fun x _ => ⟨x.1 - 2, by omega⟩) ?_ ?_ ?_
        · intro x hx
          have hx1 := Finset.mem_erase.mp hx
          have hx2 : v x = true := (Finset.mem_filter.mp hx1.2).2
          have hx_ge2 : 2 ≤ x.1 := by
            by_contra hlt
            have hlt2 : x.1 = 0 ∨ x.1 = 1 := by omega
            rcases hlt2 with h0 | h1
            · exact hx1.1 (Fin.ext h0)
            · have hx_1 : x = ⟨1, by omega⟩ := Fin.ext h1; rw [hx_1, hv1] at hx2; cases hx2
          simp only [opensFinset, Finset.mem_filter, Finset.mem_univ, true_and, v', peelWord]
          have : (⟨x.1 - 2, by omega⟩ : Fin m).succ.succ = x := by ext; simp; omega
          rwa [this]
        · intro x hx y hy heq
          have hx1 := Finset.mem_erase.mp hx; have hy1 := Finset.mem_erase.mp hy
          have hx_ge2 : 2 ≤ x.1 := by
            by_contra hlt
            have hlt2 : x.1 = 0 ∨ x.1 = 1 := by omega
            rcases hlt2 with h0 | h1
            · exact hx1.1 (Fin.ext h0)
            · have hx_1 : x = ⟨1, by omega⟩ := Fin.ext h1
              have h2 := (Finset.mem_filter.mp hx1.2).2; rw [hx_1, hv1] at h2; cases h2
          have hy_ge2 : 2 ≤ y.1 := by
            by_contra hlt
            have hlt2 : y.1 = 0 ∨ y.1 = 1 := by omega
            rcases hlt2 with h0 | h1
            · exact hy1.1 (Fin.ext h0)
            · have hy_1 : y = ⟨1, by omega⟩ := Fin.ext h1
              have h2 := (Finset.mem_filter.mp hy1.2).2; rw [hy_1, hv1] at h2; cases h2
          have := congrArg Fin.val heq; dsimp only at this; ext; omega
        · intro i hi
          simp only [opensFinset, Finset.mem_filter, Finset.mem_univ, true_and, v', peelWord] at hi
          refine ⟨i.succ.succ, Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp at this,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩, by ext; simp⟩
      omega
    -- Apply IH to v'!
    have hIH := ih m v' hv'_opens_card hv'_neg
    -- Relate regionReps v to {0} ∪ (regionReps v').image (.succ.succ)
    have hreps_v : regionReps v = insert 0 ((regionReps v').image (fun i : Fin m => i.succ.succ)) := by
      have hv1 : v ⟨1, by omega⟩ = false := by
        rw [circMatch_open hv_neg hv0] at hv_cm0
        rw [← hv_cm0]; exact partnerOpen_is_closing hv_neg hv0
      have hv_cm1 : circMatch v ⟨1, by omega⟩ = 0 := by
        rw [← hv_cm0]; change (circMatch v * circMatch v) 0 = 0; rw [circMatch_sq_one]; rfl
      ext x
      simp only [regionReps, opensFinset, portsFinset, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hx
        by_cases hx0 : x.1 = 0
        · exact Or.inl (Fin.ext hx0)
        · have hx_ne1 : x.1 ≠ 1 := by
            intro h1
            have hx_1 : x = ⟨1, by omega⟩ := Fin.ext h1
            rw [hx_1] at hx
            rcases hx with h | h
            · rw [hv1] at h; cases h
            · rw [hv_cm1] at h; simp at h
          right
          refine ⟨⟨x.1 - 2, by omega⟩, ?_, by ext; simp; omega⟩
          have hx_eq : (⟨x.1 - 2, by omega⟩ : Fin m).succ.succ = x := by ext; simp; omega
          rcases hx with ho | hp
          · left; change v (⟨x.1 - 2, by omega⟩ : Fin m).succ.succ = true; rwa [hx_eq]
          · right
            have h1 := hpeel_base.2 ⟨x.1 - 2, by omega⟩
            rw [hx_eq, hp] at h1
            change circMatch (peelWord v) ⟨x.1 - 2, by omega⟩ = ⟨x.1 - 2, by omega⟩
            exact Fin.ext (by have := congrArg Fin.val h1; simp only [Fin.val_succ] at this; dsimp only; omega)
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact Or.inl hv0
        · rcases hi with ho | hp
          · exact Or.inl ho
          · right; rw [hpeel_base.2 i, hp]
    -- Apply regionPerm_peel_spec and cycle_peel_relation to v!
    have hperm_sp := regionPerm_peel_spec hv_neg hv0 hv_cm0
    set last : Fin m := ⟨m - 1, by omega⟩
    have hlast_succ : last.succ.succ = ⟨m + 1, by omega⟩ := by ext; simp [last]; omega
    have hτ_other : ∀ i : Fin m, i ≠ last → regionPerm v i.succ.succ = (regionPerm v' i).succ.succ := by
      intro i hne
      exact hperm_sp.2.2.2 i (fun h => hne (Fin.ext (by simp [last]; omega)))
    have hgaps0 : regionGaps v 0 = [0] := by
      have hlen1 : regionCycleLen v 0 = 1 := by
        unfold regionCycleLen
        apply le_antisymm
        · exact minPeriod_minimal _ _ one_pos (by simp [hperm_sp.1])
        · exact minPeriod_pos _ _
      unfold regionGaps; rw [hlen1]; simp
    have hcyc := fun w : Fin m => cycle_peel_relation (regionPerm v') (regionPerm v) last
      hperm_sp.1 (hlast_succ.symm ▸ hperm_sp.2.1) hperm_sp.2.2.1 hτ_other w
    -- Now prove the 4 statements for `v` FIRST, then transport back to `u` by rotation `-a`!
    have hv_nodup : ∀ w ∈ regionReps v, (regionGaps v w).Nodup := by
      intro w hw
      rw [hreps_v, Finset.mem_insert, Finset.mem_image] at hw
      rcases hw with rfl | ⟨x, hx, rfl⟩
      · rw [hgaps0]; simp
      · have hIH_nd := hIH.1 x hx
        by_cases hmem : last ∈ regionGaps v' x
        · obtain ⟨t₀, ht₀, hlast_eq⟩ := List.mem_map.mp hmem
          have ht₀_lt : t₀ < minPeriod (regionPerm v') x := List.mem_range.mp ht₀
          have hc := (hcyc x).2 t₀ ht₀_lt hlast_eq
          unfold regionGaps
          rw [show regionCycleLen v x.succ.succ = minPeriod (regionPerm v) x.succ.succ from rfl, hc.2]
          -- Express as inserting `1` into `(regionGaps v' x).map .succ.succ`!
          have hcat : ((List.range (t₀ + 1)).map (fun t => ((regionPerm v' ^ t) x).succ.succ)) ++
              ((List.range (minPeriod (regionPerm v') x - (t₀ + 1))).map
                (fun s => ((regionPerm v' ^ (t₀ + 1 + s)) x).succ.succ)) =
              (regionGaps v' x).map (fun i => i.succ.succ) := by
            unfold regionGaps regionCycleLen
            rw [List.map_map]
            conv_rhs =>
              rw [show minPeriod (regionPerm v') x = (t₀ + 1) + (minPeriod (regionPerm v') x - (t₀ + 1)) by omega,
                List.range_add, List.map_append, List.map_map]
            rfl
          have hnd_map : ((regionGaps v' x).map (fun i => i.succ.succ)).Nodup :=
            hIH_nd.map (fun a b h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
          rw [← hcat, List.nodup_append] at hnd_map
          rw [List.append_assoc, List.singleton_append, List.nodup_append, List.nodup_cons]
          refine ⟨hnd_map.1, ⟨?_, hnd_map.2.1⟩, ?_⟩
          · intro h1; obtain ⟨s, _, hs⟩ := List.mem_map.mp h1; have := congrArg Fin.val hs; simp at this
          · intro y hy1 z hy2
            rcases List.mem_cons.mp hy2 with rfl | hy2'
            · intro heq; subst heq; obtain ⟨t, _, ht⟩ := List.mem_map.mp hy1; have := congrArg Fin.val ht; simp at this
            · exact hnd_map.2.2 y hy1 z hy2'
        · have hnot : ∀ t < minPeriod (regionPerm v') x, ((regionPerm v') ^ t) x ≠ last := by
            intro t ht heq
            exact hmem (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, heq⟩)
          have hc := (hcyc x).1 hnot
          unfold regionGaps
          rw [show regionCycleLen v x.succ.succ = minPeriod (regionPerm v) x.succ.succ from rfl, hc.2]
          exact hIH_nd.map (fun a b h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
    -- Membership characterization for `e ∈ regionGaps v x.succ.succ`!
    have hv_mem_iff : ∀ (x : Fin m) (e : Fin (m + 2)),
        e ∈ regionGaps v x.succ.succ ↔
          (∃ i : Fin m, e = i.succ.succ ∧ i ∈ regionGaps v' x) ∨
          (e = ⟨1, by omega⟩ ∧ last ∈ regionGaps v' x) := by
      intro x e
      by_cases hmem : last ∈ regionGaps v' x
      · obtain ⟨t₀, ht₀, hlast_eq⟩ := List.mem_map.mp hmem
        have ht₀_lt : t₀ < regionCycleLen v' x := List.mem_range.mp ht₀
        have hc := (hcyc x).2 t₀ ht₀_lt hlast_eq
        have hL_eq : regionCycleLen v' x = minPeriod (regionPerm v') x := rfl
        have hLHS : e ∈ regionGaps v x.succ.succ ↔
            ((∃ t < t₀ + 1, ((regionPerm v' ^ t) x).succ.succ = e) ∨ e = ⟨1, by omega⟩) ∨
            (∃ s < minPeriod (regionPerm v') x - (t₀ + 1), ((regionPerm v' ^ (t₀ + 1 + s)) x).succ.succ = e) := by
          unfold regionGaps
          rw [show regionCycleLen v x.succ.succ = minPeriod (regionPerm v) x.succ.succ from rfl, hc.2]
          simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range]
        rw [hLHS]
        simp only [hmem, and_true]
        constructor
        · rintro ((⟨t, ht, rfl⟩ | rfl) | ⟨s, hs, rfl⟩)
          · exact Or.inl ⟨(regionPerm v' ^ t) x, rfl, List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩⟩
          · exact Or.inr rfl
          · exact Or.inl ⟨(regionPerm v' ^ (t₀ + 1 + s)) x, rfl,
              List.mem_map.mpr ⟨t₀ + 1 + s, List.mem_range.mpr (by omega), rfl⟩⟩
        · rintro (⟨i, rfl, hi⟩ | rfl)
          · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hi
            have ht_lt : t < minPeriod (regionPerm v') x := List.mem_range.mp ht
            by_cases hle : t < t₀ + 1
            · exact Or.inl (Or.inl ⟨t, hle, rfl⟩)
            · exact Or.inr ⟨t - (t₀ + 1), by omega, by rw [show t₀ + 1 + (t - (t₀ + 1)) = t by omega]⟩
          · exact Or.inl (Or.inr rfl)
      · have hnot : ∀ t < minPeriod (regionPerm v') x, ((regionPerm v') ^ t) x ≠ last := by
          intro t ht heq; exact hmem (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, heq⟩)
        have hc := (hcyc x).1 hnot
        have hLHS : e ∈ regionGaps v x.succ.succ ↔ ∃ i ∈ regionGaps v' x, i.succ.succ = e := by
          unfold regionGaps
          rw [show regionCycleLen v x.succ.succ = minPeriod (regionPerm v) x.succ.succ from rfl, hc.2]
          simp only [List.mem_map]; rfl
        rw [hLHS]
        simp only [hmem, and_false, or_false]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨i, rfl, hi⟩
        · rintro ⟨i, rfl, hi⟩; exact ⟨i, hi, rfl⟩
    have hv_disj : ∀ w₁ ∈ regionReps v, ∀ w₂ ∈ regionReps v, w₁ ≠ w₂ →
        ∀ e, e ∈ regionGaps v w₁ → e ∉ regionGaps v w₂ := by
      intro w₁ hw₁ w₂ hw₂ hne e he1 he2
      rw [hreps_v, Finset.mem_insert, Finset.mem_image] at hw₁ hw₂
      rcases hw₁ with rfl | ⟨x₁, hx₁, rfl⟩
      · rw [hgaps0, List.mem_singleton] at he1; subst he1
        rcases hw₂ with rfl | ⟨x₂, _, rfl⟩
        · exact hne rfl
        · rw [hv_mem_iff] at he2
          rcases he2 with ⟨i, h0, _⟩ | ⟨h0, _⟩ <;> (have := congrArg Fin.val h0; simp at this)
      · rcases hw₂ with rfl | ⟨x₂, hx₂, rfl⟩
        · rw [hgaps0, List.mem_singleton] at he2; subst he2
          rw [hv_mem_iff] at he1
          rcases he1 with ⟨i, h0, _⟩ | ⟨h0, _⟩ <;> (have := congrArg Fin.val h0; simp at this)
        · have hxne : x₁ ≠ x₂ := fun h => hne (by rw [h])
          rw [hv_mem_iff] at he1 he2
          rcases he1 with ⟨i₁, rfl, hi₁⟩ | ⟨rfl, hl₁⟩
          · rcases he2 with ⟨i₂, heq, hi₂⟩ | ⟨h1, _⟩
            · have hi_eq : i₁ = i₂ := Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)
              subst hi_eq
              exact hIH.2.1 x₁ hx₁ x₂ hx₂ hxne i₁ hi₁ hi₂
            · have := congrArg Fin.val h1; simp at this
          · rcases he2 with ⟨i₂, h1, _⟩ | ⟨_, hl₂⟩
            · have := congrArg Fin.val h1; simp at this
            · exact hIH.2.1 x₁ hx₁ x₂ hx₂ hxne last hl₁ hl₂
    have hv_cover : ∀ e : Fin (m + 2), ∃ w ∈ regionReps v, e ∈ regionGaps v w := by
      intro e
      by_cases he0 : e.1 = 0
      · exact ⟨0, by rw [hreps_v]; exact Finset.mem_insert_self _ _,
          by rw [hgaps0, List.mem_singleton]; exact Fin.ext he0⟩
      · by_cases he1 : e.1 = 1
        · obtain ⟨x, hx, hl⟩ := hIH.2.2.1 last
          refine ⟨x.succ.succ, by rw [hreps_v]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx), ?_⟩
          rw [hv_mem_iff]; exact Or.inr ⟨Fin.ext he1, hl⟩
        · set i : Fin m := ⟨e.1 - 2, by omega⟩
          have he_eq : e = i.succ.succ := by ext; simp [i]; omega
          obtain ⟨x, hx, hi⟩ := hIH.2.2.1 i
          refine ⟨x.succ.succ, by rw [hreps_v]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx), ?_⟩
          rw [hv_mem_iff]; exact Or.inl ⟨i, he_eq, hi⟩
    -- Region word preservation under peeling!
    have hv_word_peel : ∀ (fill : Fin (m + 2) → List Bool) (x : Fin m),
        regionWord v fill x.succ.succ = regionWord v' (peelFill fill) x := by
      intro fill x
      by_cases hmem : last ∈ regionGaps v' x
      · obtain ⟨t₀, ht₀, hlast_eq⟩ := List.mem_map.mp hmem
        have ht₀_lt : t₀ < minPeriod (regionPerm v') x := List.mem_range.mp ht₀
        have hc := (hcyc x).2 t₀ ht₀_lt hlast_eq
        -- Split regionGaps v' x at t₀: [0..t₀-1], [t₀], [t₀+1..L-1]
        have hσ_inj : ∀ t₁ < minPeriod (regionPerm v') x, ∀ t₂ < minPeriod (regionPerm v') x,
            ((regionPerm v') ^ t₁) x = ((regionPerm v') ^ t₂) x → t₁ = t₂ := by
          intro t₁ ht₁ t₂ ht₂ heq
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hper : ((regionPerm v') ^ (t₂ - t₁)) x = x := by
              have h := congrArg (fun z => (((regionPerm v') ^ t₁)⁻¹ : Equiv.Perm (Fin m)) z) heq
              change (((regionPerm v') ^ t₁)⁻¹ * (regionPerm v') ^ t₁) x =
                (((regionPerm v') ^ t₁)⁻¹ * (regionPerm v') ^ t₂) x at h
              rw [inv_mul_cancel] at h
              have hba : ((regionPerm v') ^ t₁)⁻¹ * (regionPerm v') ^ t₂ = (regionPerm v') ^ (t₂ - t₁) := by
                rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add,
                  show -(t₁ : ℤ) + (t₂ : ℤ) = ((t₂ - t₁ : ℕ) : ℤ) by omega, zpow_natCast]
              rw [hba] at h; exact h.symm
            have := minPeriod_minimal (regionPerm v') x (by omega) hper; omega
          · have hper : ((regionPerm v') ^ (t₁ - t₂)) x = x := by
              have h := congrArg (fun z => (((regionPerm v') ^ t₂)⁻¹ : Equiv.Perm (Fin m)) z) heq
              change (((regionPerm v') ^ t₂)⁻¹ * (regionPerm v') ^ t₁) x =
                (((regionPerm v') ^ t₂)⁻¹ * (regionPerm v') ^ t₂) x at h
              rw [inv_mul_cancel] at h
              have hab : ((regionPerm v') ^ t₂)⁻¹ * (regionPerm v') ^ t₁ = (regionPerm v') ^ (t₁ - t₂) := by
                rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add,
                  show -(t₂ : ℤ) + (t₁ : ℤ) = ((t₁ - t₂ : ℕ) : ℤ) by omega, zpow_natCast]
              rw [hab] at h; exact h
            have := minPeriod_minimal (regionPerm v') x (by omega) hper; omega
        set L := minPeriod (regionPerm v') x
        have hsplit_v' : regionGaps v' x =
            ((List.range t₀).map (fun t => ((regionPerm v') ^ t) x)) ++
            [last] ++
            ((List.range (L - (t₀ + 1))).map (fun s => ((regionPerm v') ^ (t₀ + 1 + s)) x)) := by
          unfold regionGaps regionCycleLen
          conv_lhs =>
            rw [show minPeriod (regionPerm v') x = (t₀ + 1) + (L - (t₀ + 1)) by omega,
              List.range_add, List.map_append, List.range_succ, List.map_append, List.map_singleton,
              hlast_eq, List.map_map]
          rfl
        have hsplit_v : regionGaps v x.succ.succ =
            ((List.range t₀).map (fun t => (((regionPerm v') ^ t) x).succ.succ)) ++
            [last.succ.succ, ⟨1, by omega⟩] ++
            ((List.range (L - (t₀ + 1))).map (fun s => (((regionPerm v') ^ (t₀ + 1 + s)) x).succ.succ)) := by
          unfold regionGaps
          rw [show regionCycleLen v x.succ.succ = minPeriod (regionPerm v) x.succ.succ from rfl,
            hc.2, List.range_succ, List.map_append, List.map_singleton, hlast_eq]
          simp [List.append_assoc]
        unfold regionWord
        rw [hsplit_v, hsplit_v', List.flatMap_append, List.flatMap_append, List.flatMap_append,
          List.flatMap_append]
        have hpre : (((List.range t₀).map (fun t => (((regionPerm v') ^ t) x).succ.succ)).flatMap fill) =
            ((List.range t₀).map (fun t => ((regionPerm v') ^ t) x)).flatMap (peelFill fill) := by
          rw [List.flatMap_map, List.flatMap_map]
          apply List.flatMap_congr
          intro t ht
          have ht_lt : t < t₀ := List.mem_range.mp ht
          have hne : ((regionPerm v') ^ t) x ≠ last := fun h => by
            have := hσ_inj t (by omega) t₀ ht₀_lt (h.trans hlast_eq.symm); omega
          have hne_val : (((regionPerm v') ^ t) x).1 + 1 ≠ m := fun h => hne (Fin.ext (by simp [last]; omega))
          simp [peelFill, hne_val]
        have hmid : ([last.succ.succ, ⟨1, by omega⟩].flatMap fill) =
            ([last].flatMap (peelFill fill)) := by
          simp [peelFill, last, show m - 1 + 1 = m by omega]
        have hpost : (((List.range (L - (t₀ + 1))).map
              (fun s => (((regionPerm v') ^ (t₀ + 1 + s)) x).succ.succ)).flatMap fill) =
            ((List.range (L - (t₀ + 1))).map
              (fun s => ((regionPerm v') ^ (t₀ + 1 + s)) x)).flatMap (peelFill fill) := by
          rw [List.flatMap_map, List.flatMap_map]
          apply List.flatMap_congr
          intro s hs
          have hs_lt : s < L - (t₀ + 1) := List.mem_range.mp hs
          have hne : ((regionPerm v') ^ (t₀ + 1 + s)) x ≠ last := fun h => by
            have := hσ_inj (t₀ + 1 + s) (by omega) t₀ ht₀_lt (h.trans hlast_eq.symm); omega
          have hne_val : (((regionPerm v') ^ (t₀ + 1 + s)) x).1 + 1 ≠ m :=
            fun h => hne (Fin.ext (by simp [last]; omega))
          simp [peelFill, hne_val]
        rw [hpre, hmid, hpost]
      · have hnot : ∀ t < minPeriod (regionPerm v') x, ((regionPerm v') ^ t) x ≠ last := by
          intro t ht heq; exact hmem (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, heq⟩)
        have hc := (hcyc x).1 hnot
        unfold regionWord regionGaps
        rw [show regionCycleLen v x.succ.succ = minPeriod (regionPerm v) x.succ.succ from rfl,
          hc.2, List.flatMap_map]
        apply List.flatMap_congr
        intro i hi
        have hne : i ≠ last := fun h => hmem (h ▸ hi)
        have hne_val : i.1 + 1 ≠ m := fun h => hne (Fin.ext (by simp [last]; omega))
        simp [peelFill, hne_val]
    -- CompatibleFill characterization for v!
    have hv_compat : ∀ fill : Fin (m + 2) → List Bool,
        CompatibleFill v fill ↔
          (∀ x ∈ opensFinset v, isDyck (regionWord v fill x)) ∧
          (∀ p ∈ portsFinset v, endsAtMin (regionWord v fill p)) := by
      intro fill
      rw [(compatibleFill_peel_iff hv_neg hv0 hv_cm0 fill).2, hIH.2.2.2 (peelFill fill)]
      have hw0 : regionWord v fill 0 = fill 0 := by unfold regionWord; rw [hgaps0]; simp
      have hv1 : v ⟨1, by omega⟩ = false := by
        rw [circMatch_open hv_neg hv0] at hv_cm0
        rw [← hv_cm0]; exact partnerOpen_is_closing hv_neg hv0
      have hv_cm1 : circMatch v ⟨1, by omega⟩ = 0 := by
        rw [← hv_cm0]; change (circMatch v * circMatch v) 0 = 0; rw [circMatch_sq_one]; rfl
      constructor
      · rintro ⟨hD0, hO', hP'⟩
        constructor
        · intro x hx
          have hxv : v x = true := (Finset.mem_filter.mp hx).2
          by_cases hx0 : x.1 = 0
          · have : x = 0 := Fin.ext hx0; subst this; rwa [hw0]
          · have hx_ne1 : x.1 ≠ 1 := by
              intro h1; have hx_1 : x = ⟨1, by omega⟩ := Fin.ext h1; rw [hx_1, hv1] at hxv; cases hxv
            set i : Fin m := ⟨x.1 - 2, by omega⟩
            have hx_eq : x = i.succ.succ := by ext; simp [i]; omega
            rw [hx_eq, hv_word_peel fill i]
            exact hO' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change v i.succ.succ = true; rwa [← hx_eq]⟩)
        · intro p hp
          have hpfix : circMatch v p = p := (Finset.mem_filter.mp hp).2
          have hp_ge2 : 2 ≤ p.1 := by
            by_contra hlt
            have hlt2 : p.1 = 0 ∨ p.1 = 1 := by omega
            rcases hlt2 with h0 | h1
            · have hp0 : p = 0 := Fin.ext h0; rw [hp0, hv_cm0] at hpfix; simp at hpfix
            · have hp1 : p = ⟨1, by omega⟩ := Fin.ext h1; rw [hp1, hv_cm1] at hpfix; simp at hpfix
          set i : Fin m := ⟨p.1 - 2, by omega⟩
          have hp_eq : p = i.succ.succ := by ext; simp [i]; omega
          rw [hp_eq, hv_word_peel fill i]
          have hifix : circMatch v' i = i := by
            have h1 := hpeel_base.2 i; rw [← hp_eq, hpfix] at h1
            change circMatch (peelWord v) i = i
            exact Fin.ext (by have := congrArg Fin.val h1; simp only [Fin.val_succ] at this; rw [hp_eq] at this; simp only [Fin.val_succ] at this; omega)
          exact hP' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hifix⟩)
      · rintro ⟨hO, hP⟩
        refine ⟨by rw [← hw0]; exact hO 0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩), ?_, ?_⟩
        · intro i hi
          rw [← hv_word_peel fill i]
          exact hO i.succ.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        · intro i hi
          rw [← hv_word_peel fill i]
          have hifix : circMatch v' i = i := (Finset.mem_filter.mp hi).2
          have hfix_v : circMatch v i.succ.succ = i.succ.succ := by rw [hpeel_base.2 i, hifix]
          exact hP i.succ.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix_v⟩)
    -- Step 2: Transport all 4 properties from `v = rot a u` back to `u`!
    have hrep_rot_iff : ∀ x : Fin (m + 2), x ∈ regionReps v ↔ x + a ∈ regionReps u := by
      intro x
      simp only [regionReps, opensFinset, portsFinset, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, v, rot]
      rw [circMatch_rot]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · right; exact eq_add_of_sub_eq h
      · rintro (h | h)
        · exact Or.inl h
        · right; rw [h]; abel
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w hw
      have hnd := hv_nodup (w - a) ((hrep_rot_iff (w - a)).mpr (by rwa [sub_add_cancel]))
      have hrg := regionGaps_rot a u (w - a)
      rw [sub_add_cancel] at hrg
      have hmap : regionGaps u w = (regionGaps v (w - a)).map (· + a) := by
        change regionGaps u w = (regionGaps (rot a u) (w - a)).map (· + a)
        rw [hrg, List.map_map]
        have hcomp : ((· + a) ∘ (· - a)) = id := by funext z; simp
        rw [hcomp, List.map_id]
      rw [hmap]
      exact hnd.map (fun x y h => add_right_cancel h)
    · intro w₁ hw₁ w₂ hw₂ hne e he1 he2
      have h1 : w₁ - a ∈ regionReps v := (hrep_rot_iff (w₁ - a)).mpr (by rwa [sub_add_cancel])
      have h2 : w₂ - a ∈ regionReps v := (hrep_rot_iff (w₂ - a)).mpr (by rwa [sub_add_cancel])
      have hne' : w₁ - a ≠ w₂ - a := fun h => hne (sub_left_inj.mp h)
      have he1' : e - a ∈ regionGaps v (w₁ - a) := by
        change e - a ∈ regionGaps (rot a u) (w₁ - a)
        rw [regionGaps_rot, sub_add_cancel]
        exact List.mem_map_of_mem he1
      have he2' : e - a ∈ regionGaps v (w₂ - a) := by
        change e - a ∈ regionGaps (rot a u) (w₂ - a)
        rw [regionGaps_rot, sub_add_cancel]
        exact List.mem_map_of_mem he2
      exact hv_disj (w₁ - a) h1 (w₂ - a) h2 hne' (e - a) he1' he2'
    · intro e
      obtain ⟨w, hw, hmem⟩ := hv_cover (e - a)
      refine ⟨w + a, (hrep_rot_iff w).mp hw, ?_⟩
      change e - a ∈ regionGaps (rot a u) w at hmem
      rw [regionGaps_rot] at hmem
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hmem
      have : e' = e := sub_left_inj.mp heq
      rwa [← this]
    · intro fill
      rw [← compatibleFill_rot_iff u fill a, hv_compat (fun e => fill (e + a))]
      constructor
      · rintro ⟨hO, hP⟩
        constructor
        · intro x hx
          have h1 := hO (x - a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp [v, rot, (Finset.mem_filter.mp hx).2]⟩)
          have hrw := regionWord_rot a u fill (x - a)
          rw [sub_add_cancel] at hrw
          rwa [← hrw]
        · intro p hp
          have hpfix : circMatch u p = p := (Finset.mem_filter.mp hp).2
          have h1 := hP (p - a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp [v, circMatch_rot, hpfix]⟩)
          have hrw := regionWord_rot a u fill (p - a)
          rw [sub_add_cancel] at hrw
          rwa [← hrw]
      · rintro ⟨hO, hP⟩
        constructor
        · intro x hx
          have h1 := hO (x + a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
          have hrw := regionWord_rot a u fill x
          change isDyck (regionWord (rot a u) (fun e => fill (e + a)) x)
          rwa [hrw]
        · intro p hp
          have hpfix : circMatch v p = p := (Finset.mem_filter.mp hp).2
          have hpf : circMatch u (p + a) = p + a := by
            rw [circMatch_rot] at hpfix; exact eq_add_of_sub_eq hpfix
          have h1 := hP (p + a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpf⟩)
          have hrw := regionWord_rot a u fill p
          change endsAtMin (regionWord (rot a u) (fun e => fill (e + a)) p)
          rwa [hrw]

-- ============================================================================
-- 6. Exact Single-Layer Weight Identity (`Lemma 3.2` / `Eq. (3.4)`)
-- ============================================================================

/-- The unique region representative `v ∈ regionReps u` whose cycle contains gap `e : Fin k`. -/
noncomputable def regionOf {k : ℕ} [NeZero k] {u : CircWord k} (hneg : circSum u < 0)
    (e : Fin k) : Fin k :=
  Classical.choose ((lemma_3_2_structure (opensFinset u).card k u rfl hneg).2.2.1 e)

lemma regionOf_spec {k : ℕ} [NeZero k] {u : CircWord k} (hneg : circSum u < 0) (e : Fin k) :
    regionOf hneg e ∈ regionReps u ∧ e ∈ regionGaps u (regionOf hneg e) :=
  Classical.choose_spec ((lemma_3_2_structure (opensFinset u).card k u rfl hneg).2.2.1 e)

lemma regionOf_eq_iff {k : ℕ} [NeZero k] {u : CircWord k} (hneg : circSum u < 0)
    {v : Fin k} (hv : v ∈ regionReps u) (e : Fin k) :
    regionOf hneg e = v ↔ e ∈ regionGaps u v := by
  have hst := lemma_3_2_structure (opensFinset u).card k u rfl hneg
  have hsp := regionOf_spec hneg e
  constructor
  · rintro rfl; exact hsp.2
  · intro he
    by_contra hne
    exact hst.2.1 _ hsp.1 _ hv hne e hsp.2 he

lemma sum_regionLen_eq_sum_gap {k : ℕ} [NeZero k] {u : CircWord k} (hneg : circSum u < 0)
    (g : Fin k → ℕ) :
    ∑ v ∈ regionReps u, regionLen u g v = ∑ e : Fin k, g e := by
  have hst := lemma_3_2_structure (opensFinset u).card k u rfl hneg
  have hreg_sum : ∀ v ∈ regionReps u,
      regionLen u g v = ∑ e ∈ Finset.univ.filter (fun e => regionOf hneg e = v), g e := by
    intro v hv
    unfold regionLen
    have hnd := hst.1 v hv
    rw [← List.sum_toFinset _ hnd]
    congr 1
    ext e
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (regionOf_eq_iff hneg hv e).symm
  rw [Finset.sum_congr rfl hreg_sum]
  exact Finset.sum_fiberwise_of_maps_to (fun e _ => (regionOf_spec hneg e).1) _

open scoped Classical in
/-- **Exact single-layer filling weight theorem (`Lemma 3.2` / `Eq. (3.4)`):**
For any negative-sum `u : CircWord k`, gap lengths `g : Fin k → ℕ` (`N = k + ∑ e, g e`),
and weight parameter `z : ℝ`:
summing `2^{-N} * z^{(-circSum (expandCirc u fill)).toNat}` over all `fill : Fin k → List Bool`
with `(fill e).length = g e` and `CompatibleFill u fill` equals `singleLayerWeight u g z`! -/
theorem sum_compatibleFill_eq_singleLayerWeight {k : ℕ} [NeZero k] {u : CircWord k}
    (hneg : circSum u < 0) (g : Fin k → ℕ) (z : ℝ) :
    let N := k + ∑ e : Fin k, g e
    (2 : ℝ)⁻¹ ^ N *
      ∑ fill ∈ (Fintype.piFinset (fun e : Fin k => allWords (g e))).filter (CompatibleFill u),
        z ^ (-circSum (expandCirc u fill)).toNat =
      singleLayerWeight u g z := by
  classical
  have hst := lemma_3_2_structure (opensFinset u).card k u rfl hneg
  set N := k + ∑ e : Fin k, g e
  -- Step 1: For any compatible fill, `-circSum (expandCirc u fill) = |portsFinset u| + ∑_{p ∈ ports} (-wordSum (regionWord p))`!
  have hsum_ports : ∀ fill : Fin k → List Bool, CompatibleFill u fill →
      (-circSum (expandCirc u fill)).toNat =
        (portsFinset u).card + ∑ p ∈ portsFinset u, (-wordSum (regionWord u fill p)).toNat := by
    intro fill hcomp
    have hwords := (hst.2.2.2 fill).mp hcomp
    have htot : circSum (expandCirc u fill) = circSum u + ∑ e : Fin k, wordSum (fill e) := by
      rw [← wordSum_circToList]; unfold expandCirc; rw [circToList_listToCirc, wordSum_expandList]
    have hsum_fill : ∑ e : Fin k, wordSum (fill e) = ∑ v ∈ regionReps u, wordSum (regionWord u fill v) := by
      have hreg : ∀ v ∈ regionReps u,
          wordSum (regionWord u fill v) =
            ∑ e ∈ Finset.univ.filter (fun e => regionOf hneg e = v), wordSum (fill e) := by
        intro v hv
        have hflat : ∀ (L : List (Fin k)), wordSum (L.flatMap fill) = (L.map (fun e => wordSum (fill e))).sum := by
          intro L; induction L with
          | nil => simp [wordSum]
          | cons a tl ih => simp [List.flatMap_cons, wordSum_append, ih]
        unfold regionWord
        rw [hflat, ← List.sum_toFinset _ (hst.1 v hv)]
        congr 1; ext e
        simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (regionOf_eq_iff hneg hv e).symm
      rw [Finset.sum_congr rfl hreg]
      exact (Finset.sum_fiberwise_of_maps_to (fun e _ => (regionOf_spec hneg e).1) _).symm
    have hdisj := disjoint_opens_ports hneg
    rw [regionReps, Finset.sum_union hdisj] at hsum_fill
    have hopens0 : ∑ a ∈ opensFinset u, wordSum (regionWord u fill a) = 0 :=
      Finset.sum_eq_zero (fun a ha => (hwords.1 a ha).2)
    have hu_ports : circSum u = -((portsFinset u).card : ℤ) := by
      unfold portsFinset; rw [card_ports_eq hneg]; omega
    have hports_nonpos : ∀ p ∈ portsFinset u, wordSum (regionWord u fill p) ≤ 0 := by
      intro p hp
      have := hwords.2 p hp 0 (Nat.zero_le _)
      simp [wordSum] at this; exact this
    have hsum_neg : -(∑ p ∈ portsFinset u, wordSum (regionWord u fill p)) =
        ((∑ p ∈ portsFinset u, (-wordSum (regionWord u fill p)).toNat : ℕ) : ℤ) := by
      rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      have hle := hports_nonpos p hp
      omega
    rw [htot, hsum_fill, hopens0, zero_add, hu_ports]
    omega
  -- Step 2: Factor the sum over `fill ∈ piFinset` across the disjoint regions `v ∈ regionReps u`!
  -- Define per-region weight function `regVal v (w : List Bool) : ℝ`:
  let regVal : Fin k → List Bool → ℝ := fun v w =>
    if v ∈ opensFinset u then (if isDyck w then 1 else 0)
    else (if endsAtMin w then z ^ (-wordSum w).toNat else 0)
  have hterm_eq : ∀ fill ∈ Fintype.piFinset (fun e : Fin k => allWords (g e)),
      (if CompatibleFill u fill then z ^ (-circSum (expandCirc u fill)).toNat else 0) =
      z ^ (portsFinset u).card * ∏ v ∈ regionReps u, regVal v (regionWord u fill v) := by
    intro fill _
    have hdisj := disjoint_opens_ports hneg
    rw [regionReps, Finset.prod_union hdisj]
    have hprod_O : ∏ a ∈ opensFinset u, regVal a (regionWord u fill a) =
        if ∀ a ∈ opensFinset u, isDyck (regionWord u fill a) then 1 else 0 := by
      split_ifs with hall
      · exact Finset.prod_eq_one (fun a ha => by simp [regVal, ha, hall a ha])
      · push Not at hall
        obtain ⟨a, ha, hnot⟩ := hall
        exact Finset.prod_eq_zero ha (by simp [regVal, ha, hnot])
    have hprod_P : ∏ p ∈ portsFinset u, regVal p (regionWord u fill p) =
        if ∀ p ∈ portsFinset u, endsAtMin (regionWord u fill p) then
          z ^ (∑ p ∈ portsFinset u, (-wordSum (regionWord u fill p)).toNat)
        else 0 := by
      split_ifs with hall
      · rw [← Finset.prod_pow_eq_pow_sum]
        apply Finset.prod_congr rfl
        intro p hp
        have hnotO : p ∉ opensFinset u := Finset.disjoint_right.mp hdisj hp
        simp [regVal, hnotO, hall p hp]
      · push Not at hall
        obtain ⟨p, hp, hnot⟩ := hall
        have hnotO : p ∉ opensFinset u := Finset.disjoint_right.mp hdisj hp
        exact Finset.prod_eq_zero hp (by simp [regVal, hnotO, hnot])
    rw [hprod_O, hprod_P]
    by_cases hcomp : CompatibleFill u fill
    · have hw := (hst.2.2.2 fill).mp hcomp
      rw [ite_eq_left_iff.mpr (fun h => absurd hcomp h),
          ite_eq_left_iff.mpr (fun h => absurd hw.1 h),
          ite_eq_left_iff.mpr (fun h => absurd hw.2 h),
          hsum_ports fill hcomp, pow_add, one_mul]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcomp)]
      by_cases hO : ∀ a ∈ opensFinset u, isDyck (regionWord u fill a)
      · have hnotP : ¬ ∀ p ∈ portsFinset u, endsAtMin (regionWord u fill p) :=
          fun hP => hcomp ((hst.2.2.2 fill).mpr ⟨hO, hP⟩)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnotP)]
        ring
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hO)]
        ring
  rw [Finset.sum_filter, Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
  -- Step 3: Biject `fill ∈ Π e : Fin k, allWords (g e)` with `Π v ∈ regionReps u, Π e ∈ regionGaps u v, allWords (g e)`!
  have hfactor :
      ∑ fill ∈ Fintype.piFinset (fun e : Fin k => allWords (g e)),
        ∏ v ∈ regionReps u, regVal v (regionWord u fill v) =
      ∏ v ∈ regionReps u, ∑ w ∈ allWords (regionLen u g v), regVal v w := by
    have hrhs : ∀ v ∈ regionReps u,
        ∑ w ∈ allWords (regionLen u g v), regVal v w =
        ∑ f ∈ Fintype.piFinset (fun e : {x // x ∈ regionGaps u v} => allWords (g e.1)),
          regVal v ((regionGaps u v).attach.flatMap (fun e => f e)) :=
      fun v hv => (sum_flatMap_eq_prod_len (regionGaps u v) (hst.1 v hv) g (regVal v)).symm
    rw [Finset.prod_congr rfl hrhs, ← Finset.prod_coe_sort (regionReps u)]
    rw [Finset.prod_univ_sum]
    -- Now RHS is `∑ F ∈ Fintype.piFinset (fun v : {x // x ∈ regionReps u} => Fintype.piFinset ...), ∏ v, ...`!
    -- Biject `fill : Fin k → List Bool` with `F : (v : {x // x ∈ regionReps u}) → ({x // x ∈ regionGaps u v.1} → List Bool)`!
    refine Finset.sum_nbij
      (fun (fill : Fin k → List Bool) (v : {x // x ∈ regionReps u}) (e : {x // x ∈ regionGaps u v.1}) => fill e.1)
      ?_ ?_ ?_ ?_
    · intro fill hfill
      simp only [Fintype.mem_piFinset] at hfill ⊢
      intro v e; exact hfill e.1
    · intro f₁ _ f₂ _ heq
      funext e
      have hsp := regionOf_spec hneg e
      have h1 := congrFun (congrFun heq ⟨regionOf hneg e, hsp.1⟩) ⟨e, hsp.2⟩
      exact h1
    · intro F hF
      simp only [Finset.mem_coe, Fintype.mem_piFinset] at hF
      let fill : Fin k → List Bool := fun e =>
        F ⟨regionOf hneg e, (regionOf_spec hneg e).1⟩ ⟨e, (regionOf_spec hneg e).2⟩
      refine ⟨fill, ?_, ?_⟩
      · rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro e; exact hF _ _
      · funext ⟨v, hv⟩ ⟨e, he⟩
        have hreg : regionOf hneg e = v := (regionOf_eq_iff hneg hv e).mpr he
        dsimp only [fill]
        -- Transport along hreg : regionOf hneg e = v!
        generalize_proofs h1 h2
        revert h1 h2
        rw [hreg]
        intro _ _; rfl
    · intro fill _
      rw [← Finset.prod_coe_sort (regionReps u)]
      apply Finset.prod_congr rfl
      intro ⟨v, _⟩ _
      dsimp only [regionWord]
      congr 1
      have hflat_att : ∀ (L : List (Fin k)), L.attach.flatMap (fun e => fill e.1) = L.flatMap fill := by
        intro L
        have h1 : (L.attach.map Subtype.val).flatMap fill = L.attach.flatMap (fun e => fill e.1) :=
          List.flatMap_map Subtype.val fill L.attach
        rw [← h1, List.map_attach_eq_pmap]
        simp
      exact (hflat_att (regionGaps u v)).symm
  rw [hfactor]
  -- Step 4: Multiply `2⁻¹^N = 2⁻¹^k * ∏_{v ∈ regionReps u} 2⁻¹^(regionLen u g v)` inside the product!
  have hpowN : (2 : ℝ)⁻¹ ^ N = (2 : ℝ)⁻¹ ^ k * ∏ v ∈ regionReps u, (2 : ℝ)⁻¹ ^ (regionLen u g v) := by
    rw [Finset.prod_pow_eq_pow_sum, sum_regionLen_eq_sum_gap hneg g, ← pow_add]
  dsimp only
  rw [hpowN]
  have hmul_prod :
      ((2 : ℝ)⁻¹ ^ k * ∏ v ∈ regionReps u, (2 : ℝ)⁻¹ ^ regionLen u g v) *
        (z ^ (portsFinset u).card * ∏ v ∈ regionReps u, ∑ w ∈ allWords (regionLen u g v), regVal v w) =
      (2 : ℝ)⁻¹ ^ k * z ^ (portsFinset u).card *
        ∏ v ∈ regionReps u, ((2 : ℝ)⁻¹ ^ regionLen u g v * ∑ w ∈ allWords (regionLen u g v), regVal v w) := by
    rw [Finset.prod_mul_distrib]; ring
  rw [hmul_prod]
  have hdisj := disjoint_opens_ports hneg
  rw [regionReps, Finset.prod_union hdisj]
  -- Evaluate the open-region factors and port-region factors!
  have hopen_fac : ∀ a ∈ opensFinset u,
      (2 : ℝ)⁻¹ ^ regionLen u g a * ∑ w ∈ allWords (regionLen u g a), regVal a w =
        if regionLen u g a % 2 = 0 then bWeight (regionLen u g a / 2) else 0 := by
    intro a ha
    have hsum_eq : ∑ w ∈ allWords (regionLen u g a), regVal a w =
        (((allWords (regionLen u g a)).filter isDyck).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro w _; simp [regVal, ha]
    rw [hsum_eq, prob_isDyck_eq_bWeight]
  have hport_fac : ∀ p ∈ portsFinset u,
      (2 : ℝ)⁻¹ ^ regionLen u g p * ∑ w ∈ allWords (regionLen u g p), regVal p w =
        AWeight (regionLen u g p) z := by
    intro p hp
    have hnotO : p ∉ opensFinset u := Finset.disjoint_right.mp hdisj hp
    rw [← AComb_eq_AWeight]
    unfold AComb
    congr 1
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    simp [regVal, hnotO]
  rw [Finset.prod_congr rfl hopen_fac, Finset.prod_congr rfl hport_fac]
  unfold singleLayerWeight
  split_ifs with heven
  · have hprod_eq : (∏ a ∈ opensFinset u,
        if regionLen u g a % 2 = 0 then bWeight (regionLen u g a / 2) else 0) =
        ∏ a ∈ opensFinset u, bWeight (regionLen u g a / 2) :=
      Finset.prod_congr rfl (fun a ha => by simp [heven a ha])
    rw [hprod_eq]; ring
  · push Not at heven
    obtain ⟨a, ha, hodd⟩ := heven
    have hzero : (∏ x ∈ opensFinset u, if regionLen u g x % 2 = 0 then bWeight (regionLen u g x / 2) else 0) = 0 :=
      Finset.prod_eq_zero ha (by simp [hodd])
    rw [hzero]; ring

end InfiniteNoodle


