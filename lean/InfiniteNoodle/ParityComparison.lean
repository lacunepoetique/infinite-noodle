import InfiniteNoodle.Lemma32
import InfiniteNoodle.ForestParity

/-!
# Section 3: Exact Finite-Annulus Parity Comparison (`Proposition 3.1`)

This module combines:
- `Lemma32.lean` (region cycle partition + exact single-layer filling weight `Eq. (3.4)`),
- `ForestParity.lean` (`Lemma 3.3`: forest of `j` trees, unique active odd root-to-root path,
  and `≤ j` preimages),
- `Weights.lean` (`Lemma 3.5`: `N * W ≤ (N - d) * W'` along any odd root-to-root path),
to prove the exact finite-annulus parity inequality (`Proposition 3.1`):

For `j ∈ {1, 2}`, `ε = (j + 1) % 2`, `X ≥ 1`, and `y ∈ (0, 1]`:
  `annulusS j ε X y ≤ (j : ℝ) * annulusS j (1 - ε) X y`.
-/

open SimpleGraph

namespace InfiniteNoodle

-- ============================================================================
-- 1. Cyclic Rooting Incidence Identity (`Eq. (3.2)`)
-- ============================================================================

/-- Finite set of rooted `j`-through-path configurations of size `N` (`0` is a chosen lower port). -/
noncomputable def rootedConfigs (j N : ℕ) [NeZero N] :
    Finset ((CircWord N × CircWord N) × Finset (Fin N × Bool)) := by
  classical
  exact ((negPairs N) ×ˢ (Finset.univ : Finset (Finset (Fin N × Bool)))).filter
    (fun c => c.2 ⊆ throughLowerPorts c.1.1 c.1.2 ∧ c.2.card = j ∧ ((0 : Fin N), false) ∈ c.2)

/-- Weighted sum `R_j(N, y)` over rooted `j`-through-path configurations of size `N`. -/
noncomputable def rootedR (j N : ℕ) (y : ℝ) : ℝ :=
  if hN : N = 0 then 0
  else
    have : NeZero N := ⟨hN⟩
    (4 : ℝ)⁻¹ ^ N * ∑ c ∈ rootedConfigs j N, y ^ (-circSum c.1.1).toNat

/-- Rotating `(wL, wU)` by `k : Fin N` shifts `throughLowerPorts` by `(· - k)` on the first coord. -/
lemma throughLowerPorts_rot {N : ℕ} [NeZero N] (k : Fin N) (wL wU : CircWord N) :
    throughLowerPorts (rot k wL) (rot k wU) =
      (throughLowerPorts wL wU).image (fun x => (x.1 - k, x.2)) := by
  classical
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
  have hconj_pow : ∀ n : ℕ, g' ^ n = σ * g ^ n * σ⁻¹ := fun n => by rw [hconj_g, conj_pow]
  have hper_eq : ∀ x, minPeriod g' (σ x) = minPeriod g x := by
    intro x
    have heq_iff : ∀ n : ℕ, (g' ^ n) (σ x) = σ x ↔ (g ^ n) x = x := by
      intro n; rw [hconj_pow]
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      exact σ.injective.eq_iff
    apply le_antisymm
    · exact minPeriod_minimal g' (σ x) (minPeriod_pos g x) ((heq_iff _).mpr (pow_minPeriod g x))
    · exact minPeriod_minimal g x (minPeriod_pos g' (σ x)) ((heq_iff _).mp (pow_minPeriod g' (σ x)))
  have hpartner : ∀ x, portPartner (annulusAlpha (rot k wL) (rot k wU)) (siteFlip (Fin N)) (σ x) =
      σ (portPartner (annulusAlpha wL wU) (siteFlip (Fin N)) x) := by
    intro x; unfold portPartner
    change (g' ^ (minPeriod g' (σ x) / 2)) (σ x) = σ ((g ^ (minPeriod g x / 2)) x)
    rw [hper_eq, hconj_pow]; simp
  ext y
  simp only [throughLowerPorts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hy
    refine ⟨σ⁻¹ y, ?_, by simp [σ]⟩
    have hσinv : σ (σ⁻¹ y) = y := σ.apply_symm_apply y
    have hsnd : (σ⁻¹ y).2 = y.2 := rfl
    refine ⟨⟨by rw [hsnd, hy.1.1], ?_⟩, ?_⟩
    · have h1 := hy.1.2; rw [hconj_α] at h1
      simp only [Equiv.Perm.mul_apply] at h1
      exact σ.injective (h1.trans hσinv.symm)
    · have hp := hpartner (σ⁻¹ y); rw [hσinv] at hp
      have h2 := hy.2; rw [hp] at h2; exact h2
  · rintro ⟨x, hx, rfl⟩
    change ((σ x).2 = false ∧ annulusAlpha (rot k wL) (rot k wU) (σ x) = σ x) ∧
      (portPartner (annulusAlpha (rot k wL) (rot k wU)) (siteFlip (Fin N)) (σ x)).2 = true
    refine ⟨⟨hx.1.1, by rw [hconj_α]; simp [hx.1.2]⟩, ?_⟩
    rw [hpartner x]; exact hx.2

/-- **Cyclic rooting incidence identity (`Eq. (3.2)`):**
For every `N ≥ 1`, `j : ℕ`, and `y : ℝ`: `N * R_j(N, y) = j * F_j(N, y)`. -/
theorem N_mul_rootedR_eq_j_mul_annulusF {j N : ℕ} (hN : 1 ≤ N) (y : ℝ) :
    (N : ℝ) * rootedR j N y = (j : ℝ) * annulusF j N y := by
  classical
  have hN0 : N ≠ 0 := by omega
  have : NeZero N := ⟨hN0⟩
  unfold rootedR annulusF
  simp only [hN0, dite_false]
  suffices hsum :
      (N : ℝ) * ∑ c ∈ rootedConfigs j N, y ^ (-circSum c.1.1).toNat =
      (j : ℝ) * ∑ p ∈ negPairs N, y ^ (-circSum p.1).toNat * (Nat.choose (throughPaths p.1 p.2) j : ℝ) by
    calc (N : ℝ) * ((4 : ℝ)⁻¹ ^ N * ∑ c ∈ rootedConfigs j N, y ^ (-circSum c.1.1).toNat)
        = (4 : ℝ)⁻¹ ^ N * ((N : ℝ) * ∑ c ∈ rootedConfigs j N, y ^ (-circSum c.1.1).toNat) := by ring
      _ = (4 : ℝ)⁻¹ ^ N * ((j : ℝ) * ∑ p ∈ negPairs N, y ^ (-circSum p.1).toNat * (Nat.choose (throughPaths p.1 p.2) j : ℝ)) := by
          rw [hsum]
      _ = (j : ℝ) * ((4 : ℝ)⁻¹ ^ N * ∑ p ∈ negPairs N, y ^ (-circSum p.1).toNat * (Nat.choose (throughPaths p.1 p.2) j : ℝ)) := by
          ring
  -- Slice at root site `i : Fin N`: `slice i` bijects with `rootedConfigs j N` via rotation by `i`!
  let slice : Fin N → Finset ((CircWord N × CircWord N) × Finset (Fin N × Bool)) := fun i =>
    ((negPairs N) ×ˢ (Finset.univ : Finset (Finset (Fin N × Bool)))).filter
      (fun c => c.2 ⊆ throughLowerPorts c.1.1 c.1.2 ∧ c.2.card = j ∧ (i, false) ∈ c.2)
  have hslice_eq : ∀ i : Fin N,
      ∑ c ∈ slice i, y ^ (-circSum c.1.1).toNat =
      ∑ c ∈ rootedConfigs j N, y ^ (-circSum c.1.1).toNat := by
    intro i
    refine Finset.sum_nbij
      (fun c => ((rot i c.1.1, rot i c.1.2), c.2.image (fun x => (x.1 - i, x.2)))) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [slice, rootedConfigs, negPairs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, and_true, true_and] at hc ⊢
      refine ⟨⟨by rw [circSum_rot]; exact hc.1.1, by rw [circSum_rot]; exact hc.1.2⟩, ?_, ?_, ?_⟩
      · rw [throughLowerPorts_rot]; exact Finset.image_subset_image hc.2.1
      · rw [Finset.card_image_of_injective _ (fun a b h => by
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          exact Prod.ext (sub_left_inj.mp h1) h2)]
        exact hc.2.2.1
      · exact Finset.mem_image.mpr ⟨(i, false), hc.2.2.2, by simp⟩
    · intro c₁ _ c₂ _ heq
      have h1 := congrArg (fun x => rot (-i) x.1.1) heq
      have h2 := congrArg (fun x => rot (-i) x.1.2) heq
      have h3 := congrArg (fun x => x.2.image (fun z => (z.1 + i, z.2))) heq
      dsimp only at h1 h2 h3
      rw [rot_add, rot_add, neg_add_cancel, rot_zero, rot_zero] at h1 h2
      rw [Finset.image_image, Finset.image_image] at h3
      have hid : ((fun z : Fin N × Bool => (z.1 + i, z.2)) ∘ fun x => (x.1 - i, x.2)) = id := by
        funext ⟨a, b⟩; simp
      rw [hid, Finset.image_id, Finset.image_id] at h3
      exact Prod.ext (Prod.ext h1 h2) h3
    · intro d hd
      simp only [Finset.mem_coe, rootedConfigs, negPairs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, and_true, true_and] at hd
      let c := ((rot (-i) d.1.1, rot (-i) d.1.2), d.2.image (fun x => (x.1 + i, x.2)))
      refine ⟨c, ?_, ?_⟩
      · rw [Finset.mem_coe]
        simp only [slice, negPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          and_true, true_and, c]
        refine ⟨⟨by rw [circSum_rot]; exact hd.1.1, by rw [circSum_rot]; exact hd.1.2⟩, ?_, ?_, ?_⟩
        · rw [throughLowerPorts_rot]
          have heq : (fun x : Fin N × Bool => (x.1 + i, x.2)) = (fun x => (x.1 - (-i), x.2)) := by
            funext ⟨a, b⟩; simp
          rw [heq]; exact Finset.image_subset_image hd.2.1
        · rw [Finset.card_image_of_injective _ (fun a b h => by
            have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
            exact Prod.ext (add_right_cancel h1) h2)]
          exact hd.2.2.1
        · exact Finset.mem_image.mpr ⟨(0, false), hd.2.2.2, by simp⟩
      · simp only [c, rot_add, add_neg_cancel, rot_zero, Finset.image_image]
        have hid : ((fun x : Fin N × Bool => (x.1 - i, x.2)) ∘ fun x => (x.1 + i, x.2)) = id := by
          funext ⟨a, b⟩; simp
        rw [hid, Finset.image_id]
    · intro c _; simp [circSum_rot]
  -- Now double count ∑_{i : Fin N} ∑_{c ∈ slice i} y^r!
  have hlhs : ∑ i : Fin N, ∑ c ∈ slice i, y ^ (-circSum c.1.1).toNat =
      (N : ℝ) * ∑ c ∈ rootedConfigs j N, y ^ (-circSum c.1.1).toNat := by
    rw [Finset.sum_congr rfl (fun i _ => hslice_eq i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [← hlhs]
  -- Swap sum over i with sum over (p, U)
  let allU : Finset ((CircWord N × CircWord N) × Finset (Fin N × Bool)) :=
    ((negPairs N) ×ˢ (Finset.univ : Finset (Finset (Fin N × Bool)))).filter
      (fun c => c.2 ⊆ throughLowerPorts c.1.1 c.1.2 ∧ c.2.card = j)
  have hswap :
      ∑ i : Fin N, ∑ c ∈ slice i, y ^ (-circSum c.1.1).toNat =
      ∑ c ∈ allU, ∑ i : Fin N, if (i, false) ∈ c.2 then y ^ (-circSum c.1.1).toNat else 0 := by
    trans ∑ i : Fin N, ∑ c ∈ allU, if (i, false) ∈ c.2 then y ^ (-circSum c.1.1).toNat else 0
    · apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_filter]; congr 1
      ext c; simp only [slice, allU, Finset.mem_filter]; tauto
    · exact Finset.sum_comm
  rw [hswap]
  have hinner : ∀ c ∈ allU,
      (∑ i : Fin N, if (i, false) ∈ c.2 then y ^ (-circSum c.1.1).toNat else 0) =
      (j : ℝ) * y ^ (-circSum c.1.1).toNat := by
    intro c hc
    simp only [allU, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hc
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1; norm_cast
    rw [← hc.2.2]
    refine Finset.card_bij (fun i _ => (i, false)) ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro a _ b _ h; exact congrArg Prod.fst h
    · intro x hx
      have hx_th := hc.2.1 hx
      have hsnd : x.2 = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hx_th).1).2.1
      refine ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext rfl hsnd.symm⟩
      rcases x with ⟨a, b⟩; dsimp only at hsnd; subst hsnd; exact hx
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  congr 1
  -- Group allU by c.1 ∈ negPairs N
  have hgroup :
      ∑ c ∈ allU, y ^ (-circSum c.1.1).toNat =
      ∑ p ∈ negPairs N, ∑ U ∈ (throughLowerPorts p.1 p.2).powersetCard j, y ^ (-circSum p.1).toNat := by
    trans ∑ x ∈ (negPairs N).sigma (fun p => (throughLowerPorts p.1 p.2).powersetCard j),
        y ^ (-circSum x.1.1).toNat
    · refine Finset.sum_nbij (fun c => (⟨c.1, c.2⟩ : Σ _ : CircWord N × CircWord N, Finset (Fin N × Bool)))
        ?_ ?_ ?_ ?_
      · intro c hc
        simp only [allU, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hc
        exact Finset.mem_sigma.mpr ⟨hc.1, Finset.mem_powersetCard.mpr hc.2⟩
      · rintro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h; cases h; rfl
      · rintro ⟨p, U⟩ h
        rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard] at h
        refine ⟨(p, U), ?_, rfl⟩
        rw [Finset.mem_coe]
        simp only [allU, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        exact h
      · intro _ _; rfl
    · rw [Finset.sum_sigma]
  rw [hgroup]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
  rfl

-- ============================================================================
-- 2. Dihedral Orbit Structure, `ReducedDiag`, and Extraction Bijection (`Eq. (3.4)`)
-- ============================================================================

/-- Finite `g`-orbit of `x` as a `Finset`. -/
noncomputable def finiteOrbit {X : Type*} [Fintype X] [DecidableEq X]
    (g : Equiv.Perm X) (x : X) : Finset X :=
  (Finset.range (minPeriod g x)).image (fun t => (g ^ t) x)

lemma mem_finiteOrbit_iff {X : Type*} [Fintype X] [DecidableEq X]
    (g : Equiv.Perm X) (x y : X) :
    y ∈ finiteOrbit g x ↔ ∃ k : ℤ, (g ^ k) x = y := by
  classical
  unfold finiteOrbit
  simp only [Finset.mem_image, Finset.mem_range]
  set L := minPeriod g x
  have hL_pos : 0 < L := minPeriod_pos g x
  constructor
  · rintro ⟨t, _, rfl⟩; exact ⟨(t : ℤ), by rw [zpow_natCast]⟩
  · rintro ⟨k, rfl⟩
    let r : ℕ := (k % (L : ℤ)).toNat
    have hr_lt : r < L := by
      have h1 : 0 ≤ k % (L : ℤ) := Int.emod_nonneg k (by omega)
      have h2 : k % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos k (by omega)
      omega
    refine ⟨r, hr_lt, ?_⟩
    have hdiv : k = (L : ℤ) * (k / (L : ℤ)) + (r : ℤ) := by
      have h1 : 0 ≤ k % (L : ℤ) := Int.emod_nonneg k (by omega)
      have h2 := Int.mul_ediv_add_emod k (L : ℤ)
      omega
    have hper_z : ∀ q : ℤ, (g ^ ((L : ℤ) * q)) x = x := by
      intro q
      induction q using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [mul_add, mul_one, add_comm, zpow_add]
        change (g ^ (L : ℤ)) ((g ^ ((L : ℤ) * (n : ℤ))) x) = x
        rw [ih, zpow_natCast, pow_minPeriod]
      | pred n ih =>
        rw [mul_sub, mul_one, sub_eq_add_neg, add_comm, zpow_add]
        change (g ^ (-(L : ℤ))) ((g ^ ((L : ℤ) * -(n : ℤ))) x) = x
        rw [ih]
        have h1 := pow_minPeriod g x
        have h2 := congrArg (fun z => (g ^ (-(L : ℤ))) z) h1.symm
        change (g ^ (-(L : ℤ))) x = (g ^ (-(L : ℤ)) * g ^ (L : ℤ)) x at h2
        rw [← zpow_add, neg_add_cancel, zpow_zero] at h2
        exact h2
    rw [hdiv, add_comm, zpow_add]
    symm
    change (g ^ (r : ℤ)) ((g ^ ((L : ℤ) * (k / (L : ℤ)))) x) = (g ^ r) x
    rw [hper_z, zpow_natCast]

/-- On a finite space, the `g`-orbit of a fixed point `p` of `α` is closed under both `α` and `β`. -/
lemma finiteOrbit_closed_alpha_beta {X : Type*} [Fintype X] [DecidableEq X]
    {α β : Equiv.Perm X} (hα : α * α = 1) (hβ : β * β = 1) {p : X} (hp : α p = p) :
    ∀ x ∈ finiteOrbit (α * β) p,
      α x ∈ finiteOrbit (α * β) p ∧ β x ∈ finiteOrbit (α * β) p := by
  intro x hx
  obtain ⟨k, rfl⟩ := (mem_finiteOrbit_iff _ _ _).mp hx
  constructor
  · rw [mem_finiteOrbit_iff]
    exact ⟨-k, by rw [dihedral_conj_zpow α β hα hβ k p, hp]⟩
  · rw [mem_finiteOrbit_iff]
    refine ⟨-(k + 1), ?_⟩
    have h1 := dihedral_conj_beta_zpow α β hα hβ k p
    -- β (g^k p) = g^(-k) (β p), and β p = α (α (β p)) = α (g p) = g^(-1) (α p) = g^(-1) p!
    have hβp : β p = ((α * β) ^ (-1 : ℤ)) p := by
      have hαg : α ((α * β) p) = β p := by
        change (α * (α * β)) p = β p; rw [← mul_assoc, hα, one_mul]
      rw [← hαg]
      have hconj := dihedral_conj_zpow α β hα hβ 1 p
      simp only [zpow_one] at hconj
      rw [hconj, hp]
    rw [h1, hβp]
    symm
    change ((α * β) ^ (-k) * (α * β) ^ (-1 : ℤ)) p = ((α * β) ^ (-(k + 1))) p
    rw [← zpow_add]; congr 2; ring

/-- The ONLY fixed points of `α` inside `finiteOrbit (α * β) p` are `p` and `portPartner α β p`. -/
lemma finiteOrbit_fixed_iff {X : Type*} [Fintype X] [DecidableEq X]
    {α β : Equiv.Perm X} (hα : α * α = 1) (hβ : β * β = 1) (hβ_fpf : ∀ x, β x ≠ x)
    {p : X} (hp : α p = p) {x : X} (hx : x ∈ finiteOrbit (α * β) p) :
    α x = x ↔ x = p ∨ x = portPartner α β p := by
  set g := α * β
  set L := minPeriod g p
  have hL_pos : 0 < L := minPeriod_pos g p
  have hev : Even L := even_minPeriod_of_fixed α β hα hβ hβ_fpf hp
  constructor
  · intro hαx
    unfold finiteOrbit at hx
    obtain ⟨t, ht_mem, rfl⟩ := Finset.mem_image.mp hx
    have ht_lt : t < L := Finset.mem_range.mp ht_mem
    have hconj := dihedral_conj_pow α β hα hβ t p
    rw [hp, hαx] at hconj
    have h2t : (g ^ (2 * t)) p = p := by
      have h1 := congrArg (fun z => (g ^ (t : ℤ)) z) hconj
      change (g ^ (t : ℤ) * g ^ (t : ℤ)) p = (g ^ (t : ℤ) * g ^ (-(t : ℤ))) p at h1
      rw [← zpow_add, ← zpow_add, add_neg_cancel, zpow_zero] at h1
      rw [show (t : ℤ) + (t : ℤ) = ((2 * t : ℕ) : ℤ) by omega, zpow_natCast] at h1
      exact h1
    by_cases ht0 : t = 0
    · left; subst ht0; simp
    · right
      have hge : L ≤ 2 * t := minPeriod_minimal g p (by omega) h2t
      have ht_eq : t = L / 2 := by
        by_contra hne
        have hgt : L < 2 * t := by obtain ⟨m, hm⟩ := hev; omega
        have hrem : (g ^ (2 * t - L)) p = p := by
          have h1 := h2t
          rw [show 2 * t = (2 * t - L) + L by omega, pow_add] at h1
          change (g ^ (2 * t - L)) ((g ^ L) p) = p at h1
          rwa [pow_minPeriod] at h1
        have := minPeriod_minimal g p (by omega) hrem
        omega
      subst ht_eq; rfl
  · rintro (rfl | rfl)
    · exact hp
    · exact portPartner_fixed α β hα hβ hβ_fpf hp

/-- A **rooted reduced diagram** of length `k ≥ 1` with `j` through paths (`§3.1`):
- `circSum uL = circSum uU = -j` (`j` lower ports and `j` upper ports),
- site `0` is a lower port (`circMatch uL 0 = 0`),
- all `j` lower ports are through-path ports (`throughPaths uL uU = j`),
- every site `x : Fin k` lies on one of the `j` through paths. -/
@[ext]
structure ReducedDiag (j k : ℕ) [NeZero k] where
  uL : CircWord k
  uU : CircWord k
  hsumL : circSum uL = -(j : ℤ)
  hsumU : circSum uU = -(j : ℤ)
  hroot : circMatch uL 0 = 0
  hthrough : throughPaths uL uU = j
  hcover : ∀ x : Fin k, ∃ p ∈ throughLowerPorts uL uU,
    (x, false) ∈ finiteOrbit (annulusAlpha uL uU * siteFlip (Fin k)) p

noncomputable instance instFintypeReducedDiag (j k : ℕ) [NeZero k] : Fintype (ReducedDiag j k) := by
  classical
  let P : CircWord k × CircWord k → Prop := fun p =>
    circSum p.1 = -(j : ℤ) ∧ circSum p.2 = -(j : ℤ) ∧
    circMatch p.1 0 = 0 ∧ throughPaths p.1 p.2 = j ∧
    ∀ x : Fin k, ∃ q ∈ throughLowerPorts p.1 p.2,
      (x, false) ∈ finiteOrbit (annulusAlpha p.1 p.2 * siteFlip (Fin k)) q
  exact Fintype.ofEquiv {p : CircWord k × CircWord k // P p}
    { toFun := fun ⟨⟨uL, uU⟩, h⟩ => ⟨uL, uU, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
      invFun := fun d => ⟨(d.uL, d.uU), d.hsumL, d.hsumU, d.hroot, d.hthrough, d.hcover⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl }

/-- Gap vectors `g : Fin k → ℕ` with `k + ∑ e, g e = N`. -/
def gapVecs (k N : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.range (N + 1))).filter
    (fun g => k + ∑ e : Fin k, g e = N)

lemma mem_gapVecs_iff {k N : ℕ} (g : Fin k → ℕ) :
    g ∈ gapVecs k N ↔ k + ∑ e : Fin k, g e = N := by
  simp only [gapVecs, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact And.right
  · intro h; refine ⟨fun e => ?_, h⟩
    have hle : g e ≤ ∑ b : Fin k, g b := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
    omega

/-- Combined two-layer weight `W(diag, g, y) = singleLayerWeight uL g y * singleLayerWeight uU g 1`. -/
noncomputable def diagWeight {j k : ℕ} [NeZero k] (diag : ReducedDiag j k) (g : Fin k → ℕ) (y : ℝ) : ℝ :=
  singleLayerWeight diag.uL g y * singleLayerWeight diag.uU g 1

lemma diagWeight_nonneg {j k : ℕ} [NeZero k] (diag : ReducedDiag j k) (g : Fin k → ℕ)
    {y : ℝ} (hy0 : 0 ≤ y) : 0 ≤ diagWeight diag g y := by
  have hlayer : ∀ (u : CircWord k) (z : ℝ), 0 ≤ z → 0 ≤ singleLayerWeight u g z := by
    intro u z hz
    unfold singleLayerWeight
    split_ifs
    · apply mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hz _)) _) _
      · exact Finset.prod_nonneg (fun _ _ => (bWeight_pos _).le)
      · exact Finset.prod_nonneg (fun _ _ => by
          unfold AWeight
          exact mul_nonneg (by positivity)
            (Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz _))))
    · exact le_rfl
  exact mul_nonneg (hlayer diag.uL y hy0) (hlayer diag.uU 1 zero_le_one)

/-- Total weight over all reduced diagrams of length `k` and gap vectors summing to `N - k`. -/
noncomputable def diagWeightSum (j N k : ℕ) (y : ℝ) : ℝ :=
  if hk : k = 0 then 0
  else
    have : NeZero k := ⟨hk⟩
    ∑ diag : ReducedDiag j k, ∑ g ∈ gapVecs k N, diagWeight diag g y

/-- Helper: given an order-preserving embedding `pos : Fin k ↪o Fin N` with `pos 0 = 0`,
extract the `k` gap subwords of `w : CircWord N` strictly between consecutive kept sites. -/
def extractFill {k N : ℕ} [NeZero k] [NeZero N] (pos : Fin k ↪o Fin N) (w : CircWord N) :
    Fin k → List Bool := fun a =>
  let start := (pos a).1 + 1
  let stop := if h : a.1 + 1 < k then (pos ⟨a.1 + 1, h⟩).1 else N
  ((circToList w).drop start).take (stop - start)

lemma extractFill_length {k N : ℕ} [NeZero k] [NeZero N] (pos : Fin k ↪o Fin N)
    (w : CircWord N) (a : Fin k) :
    (extractFill pos w a).length =
      (if h : a.1 + 1 < k then (pos ⟨a.1 + 1, h⟩).1 else N) - ((pos a).1 + 1) := by
  unfold extractFill
  rw [List.length_take, List.length_drop, circToList_length]
  split_ifs with h
  · have hlt : (pos a).1 < (pos ⟨a.1 + 1, h⟩).1 := pos.strictMono (by simp [Fin.lt_def])
    have hltN : (pos ⟨a.1 + 1, h⟩).1 < N := Fin.is_lt _
    omega
  · have hltN : (pos a).1 < N := Fin.is_lt _
    omega

lemma extractFill_expandList {k N : ℕ} [NeZero k] [NeZero N] (pos : Fin k ↪o Fin N)
    (h0 : pos 0 = 0) (w : CircWord N) :
    expandList (fun a => w (pos a)) (extractFill pos w) = circToList w := by
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  -- Induct on prefix `m` (`1 ≤ m ≤ k`): flatMap over `take m (finRange k)` equals `take (stop m) (circToList w)`!
  have hpref : ∀ m, 1 ≤ m → m ≤ k →
      ((List.finRange k).take m).flatMap (fun a => w (pos a) :: extractFill pos w a) =
      (circToList w).take (if h : m < k then (pos ⟨m, h⟩).1 else N) := by
    intro m hm1 hmk
    induction m with
    | zero => omega
    | succ m ih =>
      have htake_fr : (List.finRange k).take (m + 1) = (List.finRange k).take m ++ [⟨m, by omega⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]; simp
      rw [htake_fr, List.flatMap_append, List.flatMap_singleton]
      -- Show `w (pos a) :: extractFill pos w a = ((circToList w).drop (pos a).1).take (stop - (pos a).1)`!
      have hseg : ∀ a : Fin k,
          w (pos a) :: extractFill pos w a =
            ((circToList w).drop (pos a).1).take
              ((if h : a.1 + 1 < k then (pos ⟨a.1 + 1, h⟩).1 else N) - (pos a).1) := by
        intro a
        have ha_lt : (pos a).1 < (circToList w).length := by rw [circToList_length]; exact (pos a).2
        have hdrop : (circToList w).drop (pos a).1 =
            w (pos a) :: (circToList w).drop ((pos a).1 + 1) := by
          rw [List.drop_eq_getElem_cons ha_lt]; congr 1; simp [circToList]
        have hstop_gt : (pos a).1 < (if h : a.1 + 1 < k then (pos ⟨a.1 + 1, h⟩).1 else N) := by
          split_ifs with h
          · exact pos.strictMono (by simp [Fin.lt_def])
          · exact (pos a).2
        rw [hdrop, show (if h : a.1 + 1 < k then (pos ⟨a.1 + 1, h⟩).1 else N) - (pos a).1 =
            ((if h : a.1 + 1 < k then (pos ⟨a.1 + 1, h⟩).1 else N) - ((pos a).1 + 1)) + 1 by omega,
          List.take_succ_cons]
        rfl
      by_cases hm0 : m = 0
      · subst hm0
        simp only [List.take_zero, List.flatMap_nil, List.nil_append]
        have h0_eq : (⟨0, by omega⟩ : Fin k) = 0 := rfl
        rw [h0_eq, hseg 0, h0]
        simp
      · have hm1' : 1 ≤ m := by omega
        rw [ih hm1' (by omega), hseg ⟨m, by omega⟩]
        simp only [show m < k by omega, dite_true]
        -- `take a L ++ (drop a L).take (b - a) = take b L` when `a ≤ b`!
        have hab : (pos ⟨m, by omega⟩).1 ≤ (if h : m + 1 < k then (pos ⟨m + 1, h⟩).1 else N) := by
          split_ifs with h
          · exact (pos.strictMono (by simp [Fin.lt_def])).le
          · exact (pos ⟨m, by omega⟩).2.le
        have h1 := (List.take_append_drop (pos ⟨m, by omega⟩).1
          ((circToList w).take (if h : m + 1 < k then (pos ⟨m + 1, h⟩).1 else N))).symm
        rw [List.take_take, Nat.min_eq_left hab, List.drop_take] at h1
        exact h1.symm
  have hfull := hpref k hk1 le_rfl
  simp only [List.take_of_length_le (by simp : (List.finRange k).length ≤ k), lt_irrefl, dite_false] at hfull
  rw [show (circToList w).take N = circToList w from List.take_of_length_le (by rw [circToList_length])] at hfull
  exact hfull

lemma extractFill_expandPos {k N : ℕ} [NeZero k] [NeZero N] (pos : Fin k ↪o Fin N)
    (h0 : pos 0 = 0) (w : CircWord N) (a : Fin k) :
    expandPos (extractFill pos w) a = (pos a).1 := by
  have h1 := list_take_flatMap_prefix (fun b => w (pos b)) (extractFill pos w) a.1 a.2.le
  rw [extractFill_expandList pos h0 w] at h1
  -- Show length of LHS = (pos a).1 by induction on a.1!
  have hlen : ∀ m (hm : m < k),
      m + ∑ b ∈ Finset.univ.filter (fun b : Fin k => b.1 < m), (extractFill pos w b).length =
      (pos ⟨m, hm⟩).1 := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, add_zero]
      change 0 = (pos 0).1; rw [h0]; rfl
    | succ m ih =>
      have hfilt : Finset.univ.filter (fun b : Fin k => b.1 < m + 1) =
          insert ⟨m, by omega⟩ (Finset.univ.filter (fun b : Fin k => b.1 < m)) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      have hnotmem : (⟨m, by omega⟩ : Fin k) ∉ Finset.univ.filter (fun b : Fin k => b.1 < m) := by simp
      rw [hfilt, Finset.sum_insert hnotmem, extractFill_length]
      simp only [hm, dite_true]
      have hlt : (pos ⟨m, by omega⟩).1 < (pos ⟨m + 1, hm⟩).1 := pos.strictMono (by simp [Fin.lt_def])
      have hih := ih (by omega)
      omega
  exact hlen a.1 a.2

/-- **Exact diagram-and-gap expansion of `R_j(N, y)` (`Eq. (3.4)`):**
For every `j ≥ 1`, `N ≥ 1`, and `y : ℝ`:
`rootedR j N y = ∑ k ∈ Finset.Icc 1 N, diagWeightSum j N k y`. -/
theorem rootedR_eq_sum_diagWeightSum {j N : ℕ} (hj : 1 ≤ j) (hN : 1 ≤ N) (y : ℝ) :
    rootedR j N y = ∑ k ∈ Finset.Icc 1 N, diagWeightSum j N k y := by
  classical
  have hN0 : N ≠ 0 := by omega
  have : NeZero N := ⟨hN0⟩
  unfold rootedR
  simp only [hN0, dite_false]
  -- Helper: expand a valid (k, diag, g, fillL, fillU) into a rootedConfig of size N!
  let buildCfg : ∀ (k : ℕ) [NeZero k] (diag : ReducedDiag j k) (g : Fin k → ℕ)
      (_hg : k + ∑ e : Fin k, g e = N)
      (fillL fillU : Fin k → List Bool)
      (_hLlen : ∀ e, (fillL e).length = g e) (_hUlen : ∀ e, (fillU e).length = g e),
      (CircWord N × CircWord N) × Finset (Fin N × Bool) :=
    fun k _ diag g hg fillL fillU hLlen hUlen =>
      have hsumL : k + ∑ e, (fillL e).length = N := by
        rw [Finset.sum_congr rfl (fun e _ => hLlen e)]; exact hg
      have hsumU : k + ∑ e, (fillU e).length = N := by
        rw [Finset.sum_congr rfl (fun e _ => hUlen e)]; exact hg
      let wL : CircWord N := fun i => expandCirc diag.uL fillL ⟨i.1, hsumL.symm ▸ i.2⟩
      let wU : CircWord N := fun i => expandCirc diag.uU fillU ⟨i.1, hsumU.symm ▸ i.2⟩
      let pos : Fin k → Fin N := fun a => ⟨(expandPosFin diag.uL fillL a).1, hsumL ▸ (expandPosFin diag.uL fillL a).2⟩
      let U : Finset (Fin N × Bool) := (throughLowerPorts diag.uL diag.uU).image (fun p => (pos p.1, false))
      ((wL, wU), U)
  -- Instead of giant dependent Sigma types, decompose `rootedConfigs j N` directly by
  -- the kept site set `K(c)` and its cardinality `k = K(c).card ∈ Icc 1 N`!
  let keptSites : ((CircWord N × CircWord N) × Finset (Fin N × Bool)) → Finset (Fin N) := fun c =>
    (c.2.biUnion (fun p => finiteOrbit (annulusAlpha c.1.1 c.1.2 * siteFlip (Fin N)) p)).image Prod.fst
  -- Key properties of `K = keptSites c` for `c ∈ rootedConfigs j N`:
  have hK_props : ∀ c ∈ rootedConfigs j N,
      let K := keptSites c
      0 ∈ K ∧ 1 ≤ K.card ∧ K.card ≤ N ∧
      (∀ x ∈ K, circMatch c.1.1 x ∈ K) ∧
      (∀ x ∈ K, circMatch c.1.2 x ∈ K) ∧
      (∀ x ∈ K, circMatch c.1.1 x = x ↔ (x, false) ∈ c.2) ∧
      (∀ x ∈ K, circMatch c.1.2 x = x ↔ ∃ p ∈ c.2, portPartner (annulusAlpha c.1.1 c.1.2) (siteFlip (Fin N)) p = (x, true)) ∧
      (c.2.biUnion (fun p => finiteOrbit (annulusAlpha c.1.1 c.1.2 * siteFlip (Fin N)) p) =
        K ×ˢ (Finset.univ : Finset Bool)) := by
    intro c hc
    simp only [rootedConfigs, negPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true, true_and] at hc
    rcases c with ⟨⟨wL, wU⟩, U⟩
    dsimp only at hc ⊢
    set α := annulusAlpha wL wU
    set β := siteFlip (Fin N)
    have hα : α * α = 1 := annulusAlpha_sq_one wL wU
    have hβ : β * β = 1 := siteFlip_sq_one (Fin N)
    have hβ_fpf : ∀ x, β x ≠ x := siteFlip_fpf (Fin N)
    set S := U.biUnion (fun p => finiteOrbit (α * β) p)
    set K := S.image Prod.fst
    have hU_fix : ∀ p ∈ U, p.2 = false ∧ α p = p ∧ (portPartner α β p).2 = true := by
      intro p hp
      have hth := hc.2.1 hp
      simp only [throughLowerPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hth
      exact ⟨hth.1.1, hth.1.2, hth.2⟩
    have hS_closed : ∀ x ∈ S, α x ∈ S ∧ β x ∈ S := by
      intro x hx
      obtain ⟨p, hpU, hxp⟩ := Finset.mem_biUnion.mp hx
      have hcl := finiteOrbit_closed_alpha_beta hα hβ (hU_fix p hpU).2.1 x hxp
      exact ⟨Finset.mem_biUnion.mpr ⟨p, hpU, hcl.1⟩, Finset.mem_biUnion.mpr ⟨p, hpU, hcl.2⟩⟩
    have hS_prod : S = K ×ˢ (Finset.univ : Finset Bool) := by
      ext ⟨i, b⟩
      simp only [Finset.mem_product, Finset.mem_univ, and_true, K, Finset.mem_image]
      constructor
      · intro h; exact ⟨(i, b), h, rfl⟩
      · rintro ⟨⟨i', b'⟩, hmem, heq⟩
        dsimp only at heq; subst heq
        by_cases hb : b = b'
        · subst hb; exact hmem
        · have hb' : (!b') = b := by cases b <;> cases b' <;> simp_all
          have hflip := (hS_closed (i', b') hmem).2
          simpa [β, siteFlip, hb'] using hflip
    have h0_mem : (0 : Fin N) ∈ K := by
      apply Finset.mem_image.mpr
      refine ⟨(0, false), Finset.mem_biUnion.mpr ⟨(0, false), hc.2.2.2, ?_⟩, rfl⟩
      rw [mem_finiteOrbit_iff]; exact ⟨0, by simp⟩
    have hK_card1 : 1 ≤ K.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
    have hK_cardN : K.card ≤ N := by
      calc K.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
        _ = N := Fintype.card_fin N
    have hK_clL : ∀ x ∈ K, circMatch wL x ∈ K := by
      intro x hx
      have hxf : (x, false) ∈ S := by rw [hS_prod]; exact Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩
      have hαx := (hS_closed (x, false) hxf).1
      rw [hS_prod] at hαx
      exact (Finset.mem_product.mp hαx).1
    have hK_clU : ∀ x ∈ K, circMatch wU x ∈ K := by
      intro x hx
      have hxt : (x, true) ∈ S := by rw [hS_prod]; exact Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩
      have hαx := (hS_closed (x, true) hxt).1
      rw [hS_prod] at hαx
      exact (Finset.mem_product.mp hαx).1
    have hK_fixL : ∀ x ∈ K, circMatch wL x = x ↔ (x, false) ∈ U := by
      intro x hx
      constructor
      · intro hfix
        have hxf : (x, false) ∈ S := by rw [hS_prod]; exact Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩
        obtain ⟨p, hpU, hxp⟩ := Finset.mem_biUnion.mp hxf
        have hαx : α (x, false) = (x, false) := Prod.ext hfix rfl
        rcases (finiteOrbit_fixed_iff hα hβ hβ_fpf (hU_fix p hpU).2.1 hxp).mp hαx with heq | heq
        · rwa [heq]
        · exfalso
          have hsnd := congrArg Prod.snd heq
          dsimp only at hsnd
          have htr := (hU_fix p hpU).2.2
          rw [← hsnd] at htr; cases htr
      · intro hxU
        exact congrArg Prod.fst (hU_fix (x, false) hxU).2.1
    have hK_fixU : ∀ x ∈ K, circMatch wU x = x ↔ ∃ p ∈ U, portPartner α β p = (x, true) := by
      intro x hx
      constructor
      · intro hfix
        have hxt : (x, true) ∈ S := by rw [hS_prod]; exact Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩
        obtain ⟨p, hpU, hxp⟩ := Finset.mem_biUnion.mp hxt
        have hαx : α (x, true) = (x, true) := Prod.ext hfix rfl
        rcases (finiteOrbit_fixed_iff hα hβ hβ_fpf (hU_fix p hpU).2.1 hxp).mp hαx with heq | heq
        · exfalso
          have hsnd := congrArg Prod.snd heq
          dsimp only at hsnd
          have hfl := (hU_fix p hpU).1
          rw [← hsnd] at hfl; cases hfl
        · exact ⟨p, hpU, heq.symm⟩
      · rintro ⟨p, hpU, hp⟩
        have hfix := portPartner_fixed α β hα hβ hβ_fpf (hU_fix p hpU).2.1
        rw [hp] at hfix
        exact congrArg Prod.fst hfix
    exact ⟨h0_mem, hK_card1, hK_cardN, hK_clL, hK_clU, hK_fixL, hK_fixU, hS_prod⟩
  -- Group `rootedConfigs j N` by `k := (keptSites c).card ∈ Finset.Icc 1 N`!
  have hpart_k :
      (4 : ℝ)⁻¹ ^ N * ∑ c ∈ rootedConfigs j N, y ^ (-circSum c.1.1).toNat =
      ∑ k ∈ Finset.Icc 1 N,
        (4 : ℝ)⁻¹ ^ N * ∑ c ∈ (rootedConfigs j N).filter (fun c => (keptSites c).card = k),
          y ^ (-circSum c.1.1).toNat := by
    rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to]
    intro c hc
    have hp := hK_props c hc
    exact Finset.mem_Icc.mpr ⟨hp.2.1, hp.2.2.1⟩
  rw [hpart_k]
  apply Finset.sum_congr rfl
  intro k hk_mem
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
  have hkN : k ≤ N := (Finset.mem_Icc.mp hk_mem).2
  have hk0 : k ≠ 0 := by omega
  have : NeZero k := ⟨hk0⟩
  unfold diagWeightSum
  simp only [hk0, dite_false]
  -- Expand RHS `∑ diag, ∑ g ∈ gapVecs k N, diagWeight diag g y` via `sum_compatibleFill_eq_singleLayerWeight`!
  have hrhs_expand :
      ∑ diag : ReducedDiag j k, ∑ g ∈ gapVecs k N, diagWeight diag g y =
      (4 : ℝ)⁻¹ ^ N *
        ∑ diag : ReducedDiag j k,
          ∑ g ∈ gapVecs k N,
            ∑ p ∈ ((Fintype.piFinset (fun e : Fin k => allWords (g e))).filter (CompatibleFill diag.uL)) ×ˢ
                  ((Fintype.piFinset (fun e : Fin k => allWords (g e))).filter (CompatibleFill diag.uU)),
              y ^ (-circSum (expandCirc diag.uL p.1)).toNat := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro diag _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro g hg
    have hN_eq : k + ∑ e : Fin k, g e = N := (mem_gapVecs_iff g).mp hg
    have hnegL : circSum diag.uL < 0 := by rw [diag.hsumL]; omega
    have hnegU : circSum diag.uU < 0 := by rw [diag.hsumU]; omega
    have hSL := sum_compatibleFill_eq_singleLayerWeight hnegL g y
    have hSU := sum_compatibleFill_eq_singleLayerWeight hnegU g 1
    dsimp only at hSL hSU
    rw [hN_eq] at hSL hSU
    unfold diagWeight
    rw [← hSL, ← hSU]
    have h4 : (4 : ℝ)⁻¹ ^ N = (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ N := by rw [← mul_pow]; norm_num
    rw [h4, Finset.sum_product]
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← Finset.mul_sum]
    ring
  rw [hrhs_expand]
  congr 1
  -- Now establish the exact bijection between:
  -- LHS: `c ∈ (rootedConfigs j N).filter (fun c => (keptSites c).card = k)`
  -- RHS: `(diag, g, (fillL, fillU))` with `g ∈ gapVecs k N`, `fillL` compat for `diag.uL`, `fillU` compat for `diag.uU`!
  -- Flatten the 3-level RHS sum via `Finset.sum_sigma'`!
  let validFills : (diag : ReducedDiag j k) → (g : Fin k → ℕ) →
      Finset ((Fin k → List Bool) × (Fin k → List Bool)) := fun diag g =>
    ((Fintype.piFinset (fun e : Fin k => allWords (g e))).filter (CompatibleFill diag.uL)) ×ˢ
    ((Fintype.piFinset (fun e : Fin k => allWords (g e))).filter (CompatibleFill diag.uU))
  let RHS_set : Finset (Σ diag : ReducedDiag j k, Σ g : Fin k → ℕ, (Fin k → List Bool) × (Fin k → List Bool)) :=
    (Finset.univ : Finset (ReducedDiag j k)).sigma (fun diag =>
      (gapVecs k N).sigma (fun g => validFills diag g))
  have hrhs_flat :
      (∑ diag : ReducedDiag j k, ∑ g ∈ gapVecs k N, ∑ p ∈ validFills diag g,
        y ^ (-circSum (expandCirc diag.uL p.1)).toNat) =
      ∑ x ∈ RHS_set, y ^ (-circSum (expandCirc x.1.uL x.2.2.1)).toNat := by
    simp only [RHS_set, Finset.sum_sigma]
  rw [hrhs_flat]
  -- Helper: conjugation along an order embedding `pos : Fin k ↪o Fin N` that preserves `circMatch` on both layers!
  have hconj_through : ∀ (wL wU : CircWord N) (uL uU : CircWord k) (pos : Fin k ↪o Fin N),
      (∀ a : Fin k, circMatch wL (pos a) = pos (circMatch uL a)) →
      (∀ a : Fin k, circMatch wU (pos a) = pos (circMatch uU a)) →
      (∀ p : Fin k × Bool,
        let gW := annulusAlpha wL wU * siteFlip (Fin N)
        let gU := annulusAlpha uL uU * siteFlip (Fin k)
        (∀ t : ℕ, (gW ^ t) (pos p.1, p.2) = (pos ((gU ^ t) p).1, ((gU ^ t) p).2)) ∧
        minPeriod gW (pos p.1, p.2) = minPeriod gU p ∧
        portPartner (annulusAlpha wL wU) (siteFlip (Fin N)) (pos p.1, p.2) =
          (pos (portPartner (annulusAlpha uL uU) (siteFlip (Fin k)) p).1,
           (portPartner (annulusAlpha uL uU) (siteFlip (Fin k)) p).2)) := by
    intro wL wU uL uU pos hL hU p
    set gW := annulusAlpha wL wU * siteFlip (Fin N)
    set gU := annulusAlpha uL uU * siteFlip (Fin k)
    have hstep : ∀ q : Fin k × Bool, gW (pos q.1, q.2) = (pos (gU q).1, (gU q).2) := by
      rintro ⟨a, b⟩
      cases b <;> simp [gW, gU, annulusAlpha, siteFlip, hL, hU]
    have hpow : ∀ t : ℕ, (gW ^ t) (pos p.1, p.2) = (pos ((gU ^ t) p).1, ((gU ^ t) p).2) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ', pow_succ']
        change gW ((gW ^ t) (pos p.1, p.2)) = (pos (gU ((gU ^ t) p)).1, (gU ((gU ^ t) p)).2)
        rw [ih, hstep]
    have hper : minPeriod gW (pos p.1, p.2) = minPeriod gU p := by
      have heq_iff : ∀ t : ℕ, (gW ^ t) (pos p.1, p.2) = (pos p.1, p.2) ↔ (gU ^ t) p = p := by
        intro t; rw [hpow t]
        constructor
        · intro h
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          exact Prod.ext (pos.injective h1) h2
        · intro h; rw [h]
      apply le_antisymm
      · exact minPeriod_minimal gW _ (minPeriod_pos gU p) ((heq_iff _).mpr (pow_minPeriod gU p))
      · exact minPeriod_minimal gU p (minPeriod_pos gW _) ((heq_iff _).mp (pow_minPeriod gW _))
    refine ⟨hpow, hper, ?_⟩
    unfold portPartner
    change (gW ^ (minPeriod gW (pos p.1, p.2) / 2)) (pos p.1, p.2) = _
    rw [hper, hpow]
  -- Helper: transport `circMatch` across equal-length `CircWord`s
  have hcast_cm : ∀ (M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂] (heq : M₁ = M₂)
      (w₁ : CircWord M₁) (w₂ : CircWord M₂),
      (∀ i : Fin M₁, w₁ i = w₂ ⟨i.1, heq ▸ i.2⟩) →
      ∀ i : Fin M₁, (circMatch w₁ i).1 = (circMatch w₂ ⟨i.1, heq ▸ i.2⟩).1 := by
    intro M₁ M₂ _ _ heq; subst heq; intro w₁ w₂ hw
    have : w₁ = w₂ := funext hw; subst this; intro _; rfl
  have hcast_sum : ∀ (M₁ M₂ : ℕ) (heq : M₁ = M₂) (w₁ : CircWord M₁) (w₂ : CircWord M₂),
      (∀ i : Fin M₁, w₁ i = w₂ ⟨i.1, heq ▸ i.2⟩) → circSum w₁ = circSum w₂ := by
    intro M₁ M₂ heq; subst heq; intro w₁ w₂ hw
    have : w₁ = w₂ := funext hw; subst this; rfl
  -- Define the bijection RHS_set → (rootedConfigs j N).filter (card = k)!
  let toCfg : (Σ diag : ReducedDiag j k, Σ g : Fin k → ℕ, (Fin k → List Bool) × (Fin k → List Bool)) →
      (CircWord N × CircWord N) × Finset (Fin N × Bool) := fun x =>
    if h : k + ∑ e, (x.2.2.1 e).length = N ∧ k + ∑ e, (x.2.2.2 e).length = N then
      let wL : CircWord N := fun i => expandCirc x.1.uL x.2.2.1 ⟨i.1, h.1.symm ▸ i.2⟩
      let wU : CircWord N := fun i => expandCirc x.1.uU x.2.2.2 ⟨i.1, h.2.symm ▸ i.2⟩
      let pos : Fin k → Fin N := fun a =>
        ⟨(expandPosFin x.1.uL x.2.2.1 a).1, h.1 ▸ (expandPosFin x.1.uL x.2.2.1 a).2⟩
      ((wL, wU), (throughLowerPorts x.1.uL x.1.uU).image (fun p => (pos p.1, false)))
    else ((fun _ => false, fun _ => false), ∅)
  -- Helper: extract length/compat facts from `x ∈ RHS_set`
  have hRHS_mem : ∀ x ∈ RHS_set,
      k + ∑ e, x.2.1 e = N ∧
      (∀ e, (x.2.2.1 e).length = x.2.1 e) ∧ CompatibleFill x.1.uL x.2.2.1 ∧
      (∀ e, (x.2.2.2 e).length = x.2.1 e) ∧ CompatibleFill x.1.uU x.2.2.2 := by
    intro x hx
    simp only [RHS_set, validFills, Finset.mem_sigma, Finset.mem_univ, true_and, mem_gapVecs_iff,
      Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset, mem_allWords_iff] at hx
    exact ⟨hx.1, hx.2.1.1, hx.2.1.2, hx.2.2.1, hx.2.2.2⟩
  -- Helper: `expandPos` is strictly monotone on `Fin k`!
  have hexpandPos_mono : ∀ (fill : Fin k → List Bool) (a b : Fin k),
      a.1 < b.1 → expandPos fill a < expandPos fill b := by
    intro fill a b hab
    unfold expandPos
    have hsub : Finset.univ.filter (fun c : Fin k => c.1 < a.1) ⊆
        Finset.univ.filter (fun c : Fin k => c.1 < b.1) := fun c hc => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; omega
    have hle := Finset.sum_le_sum_of_subset (f := fun c : Fin k => (fill c).length) hsub
    omega
  -- Helper: for `x ∈ RHS_set`, `toCfg x` has `keptSites (toCfg x) = Finset.univ.image pos`!
  have htoCfg_kept : ∀ x ∈ RHS_set,
      ∃ (h : k + ∑ e, (x.2.2.1 e).length = N ∧ k + ∑ e, (x.2.2.2 e).length = N),
        let pos : Fin k ↪o Fin N :=
          OrderEmbedding.ofStrictMono
            (fun a => ⟨(expandPosFin x.1.uL x.2.2.1 a).1, h.1 ▸ (expandPosFin x.1.uL x.2.2.1 a).2⟩)
            (fun a b hab => hexpandPos_mono x.2.2.1 a b hab)
        pos 0 = 0 ∧
        toCfg x ∈ rootedConfigs j N ∧
        keptSites (toCfg x) = Finset.univ.image pos ∧
        (∀ a : Fin k, (toCfg x).1.1 (pos a) = x.1.uL a) ∧
        (∀ a : Fin k, (toCfg x).1.2 (pos a) = x.1.uU a) ∧
        circSum (toCfg x).1.1 = circSum (expandCirc x.1.uL x.2.2.1) ∧
        extractFill pos (toCfg x).1.1 = x.2.2.1 ∧
        extractFill pos (toCfg x).1.2 = x.2.2.2 := by
    intro x hx
    obtain ⟨hg, hLlen, hLcomp, hUlen, hUcomp⟩ := hRHS_mem x hx
    have h1 : k + ∑ e, (x.2.2.1 e).length = N := by
      rw [Finset.sum_congr rfl (fun e _ => hLlen e)]; exact hg
    have h2 : k + ∑ e, (x.2.2.2 e).length = N := by
      rw [Finset.sum_congr rfl (fun e _ => hUlen e)]; exact hg
    refine ⟨⟨h1, h2⟩, ?_⟩
    set diag := x.1
    set fillL := x.2.2.1
    set fillU := x.2.2.2
    let pos : Fin k ↪o Fin N :=
      OrderEmbedding.ofStrictMono
        (fun a => ⟨(expandPosFin diag.uL fillL a).1, h1 ▸ (expandPosFin diag.uL fillL a).2⟩)
        (fun a b hab => hexpandPos_mono fillL a b hab)
    have hpos_eqU : ∀ a : Fin k, (expandPosFin diag.uU fillU a).1 = (pos a).1 := by
      intro a
      dsimp only [pos, OrderEmbedding.ofStrictMono, expandPosFin, expandPos]
      congr 1; apply Finset.sum_congr rfl; intro b _; rw [hUlen b, hLlen b]
    have hpos0 : pos 0 = 0 := by ext; simp [pos, expandPosFin, expandPos]
    have hto_eq : toCfg x =
        ((fun i : Fin N => expandCirc diag.uL fillL ⟨i.1, h1.symm ▸ i.2⟩,
          fun i : Fin N => expandCirc diag.uU fillU ⟨i.1, h2.symm ▸ i.2⟩),
         (throughLowerPorts diag.uL diag.uU).image (fun p => (pos p.1, false))) := by
      dsimp only [toCfg]
      rw [dite_cond_eq_true (eq_true ⟨h1, h2⟩)]; rfl
    set wL : CircWord N := (toCfg x).1.1
    set wU : CircWord N := (toCfg x).1.2
    set U : Finset (Fin N × Bool) := (toCfg x).2
    have hwL_def : ∀ i : Fin N, wL i = expandCirc diag.uL fillL ⟨i.1, h1.symm ▸ i.2⟩ := by
      intro i; change (toCfg x).1.1 i = _; rw [hto_eq]
    have hwU_def : ∀ i : Fin N, wU i = expandCirc diag.uU fillU ⟨i.1, h2.symm ▸ i.2⟩ := by
      intro i; change (toCfg x).1.2 i = _; rw [hto_eq]
    have hU_def : U = (throughLowerPorts diag.uL diag.uU).image (fun p => (pos p.1, false)) := by
      change (toCfg x).2 = _; rw [hto_eq]
    have hwL_kept : ∀ a : Fin k, wL (pos a) = diag.uL a := by
      intro a; rw [hwL_def]; exact expandCirc_at_kept diag.uL fillL a
    have hwU_kept : ∀ a : Fin k, wU (pos a) = diag.uU a := by
      intro a; rw [hwU_def]
      have heq : (⟨(pos a).1, h2.symm ▸ (pos a).2⟩ : Fin (k + ∑ e, (fillU e).length)) =
          expandPosFin diag.uU fillU a := Fin.ext (hpos_eqU a).symm
      rw [heq]; exact expandCirc_at_kept diag.uU fillU a
    have hsumL_eq : circSum wL = circSum (expandCirc diag.uL fillL) :=
      (hcast_sum _ _ h1 (expandCirc diag.uL fillL) wL (fun i => (hwL_def ⟨i.1, h1 ▸ i.2⟩).symm)).symm
    have hsumU_eq : circSum wU = circSum (expandCirc diag.uU fillU) :=
      (hcast_sum _ _ h2 (expandCirc diag.uU fillU) wU (fun i => (hwU_def ⟨i.1, h2 ▸ i.2⟩).symm)).symm
    have hcmL : ∀ a : Fin k, circMatch wL (pos a) = pos (circMatch diag.uL a) := by
      intro a
      have : NeZero (k + ∑ e, (fillL e).length) := ⟨by omega⟩
      have htr := hcast_cm _ _ h1 (expandCirc diag.uL fillL) wL
        (fun i => (hwL_def ⟨i.1, h1 ▸ i.2⟩).symm) (expandPosFin diag.uL fillL a)
      rw [hLcomp.2 a] at htr
      exact Fin.ext htr.symm
    have hcmU : ∀ a : Fin k, circMatch wU (pos a) = pos (circMatch diag.uU a) := by
      intro a
      have : NeZero (k + ∑ e, (fillU e).length) := ⟨by omega⟩
      have htr := hcast_cm _ _ h2 (expandCirc diag.uU fillU) wU
        (fun i => (hwU_def ⟨i.1, h2 ▸ i.2⟩).symm) (expandPosFin diag.uU fillU a)
      rw [hUcomp.2 a] at htr
      have heq1 : (⟨(expandPosFin diag.uU fillU a).1, h2 ▸ (expandPosFin diag.uU fillU a).2⟩ : Fin N) = pos a :=
        Fin.ext (hpos_eqU a)
      rw [heq1] at htr
      exact Fin.ext (by rw [← htr, hpos_eqU])
    have hconj := hconj_through wL wU diag.uL diag.uU pos hcmL hcmU
    -- Verify `toCfg x ∈ rootedConfigs j N`!
    have hmem_rc : toCfg x ∈ rootedConfigs j N := by
      simp only [rootedConfigs, negPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true, true_and]
      change (circSum wL < 0 ∧ circSum wU < 0) ∧
        U ⊆ throughLowerPorts wL wU ∧ U.card = j ∧ ((0 : Fin N), false) ∈ U
      refine ⟨⟨by rw [hsumL_eq]; exact hLcomp.1, by rw [hsumU_eq]; exact hUcomp.1⟩, ?_, ?_, ?_⟩
      · intro q hq
        rw [hU_def] at hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        simp only [throughLowerPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hp_snd : p.2 = false := hp.1.1
        have hp_fix : circMatch diag.uL p.1 = p.1 := by
          have := congrArg Prod.fst hp.1.2
          rcases p with ⟨a, b⟩; dsimp only at hp_snd this; subst hp_snd; simpa [annulusAlpha] using this
        refine ⟨Prod.ext (by simp [annulusAlpha, hcmL p.1, hp_fix]) rfl, ?_⟩
        have hpt := (hconj p).2.2
        rcases p with ⟨a, b⟩; dsimp only at hp_snd hpt hp; subst hp_snd
        rw [hpt]; exact hp.2
      · rw [hU_def, Finset.card_image_of_injOn]
        · exact diag.hthrough
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := pos.injective (congrArg Prod.fst heq)
          have hs1 : p₁.2 = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.1
          have hs2 : p₂.2 = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.1
          exact Prod.ext h1 (hs1.trans hs2.symm)
      · rw [hU_def]
        -- Since `throughPaths diag.uL diag.uU = j` and `(portsFinset diag.uL).card = j`,
        -- EVERY lower port of `diag.uL` (in particular `(0, false)`) is in `throughLowerPorts diag.uL diag.uU`!
        have h0_in_th : ((0 : Fin k), false) ∈ throughLowerPorts diag.uL diag.uU := by
          let LP := (Finset.univ : Finset (Fin k × Bool)).filter
            (fun q => q.2 = false ∧ annulusAlpha diag.uL diag.uU q = q)
          have hsub : throughLowerPorts diag.uL diag.uU ⊆ LP := Finset.filter_subset _ _
          have hLP_card : LP.card = j := by
            have hnegL : circSum diag.uL < 0 := by rw [diag.hsumL]; omega
            have hcp := card_ports_eq hnegL
            rw [diag.hsumL] at hcp
            have hbij : LP.card = ((Finset.univ : Finset (Fin k)).filter (fun a => circMatch diag.uL a = a)).card := by
              refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
              · intro q hq; simp only [LP, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
                rcases q with ⟨a, b⟩; dsimp only at hq; have hb := hq.1; subst hb
                simpa [annulusAlpha] using congrArg Prod.fst hq.2
              · intro q₁ hq₁ q₂ hq₂ heq
                simp only [LP, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
                exact Prod.ext heq (hq₁.1.trans hq₂.1.symm)
              · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
                refine ⟨(a, false), ?_, rfl⟩
                simp only [LP, Finset.mem_filter, Finset.mem_univ, true_and]
                exact Prod.ext ha rfl
            rw [hbij, hcp]; omega
          have heq_LP : throughLowerPorts diag.uL diag.uU = LP :=
            Finset.eq_of_subset_of_card_le hsub (by rw [hLP_card]; exact le_of_eq diag.hthrough.symm)
          rw [heq_LP]
          simp only [LP, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Prod.ext diag.hroot rfl
        exact Finset.mem_image.mpr ⟨(0, false), h0_in_th, by simp [hpos0]⟩
    -- Verify `keptSites (toCfg x) = Finset.univ.image pos`!
    have hkept_eq : keptSites (toCfg x) = Finset.univ.image pos := by
      ext i
      simp only [keptSites, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and]
      change (∃ z, (∃ q ∈ U, z ∈ finiteOrbit (annulusAlpha wL wU * siteFlip (Fin N)) q) ∧ z.1 = i) ↔
        ∃ a : Fin k, pos a = i
      constructor
      · rintro ⟨z, ⟨q, hqU, hz⟩, rfl⟩
        rw [hU_def] at hqU
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hqU
        unfold finiteOrbit at hz
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz
        have hp_snd : p.2 = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
        have hpt := (hconj p).1 t
        rcases p with ⟨a, b⟩; dsimp only at hp_snd hpt; subst hp_snd
        rw [hpt]; exact ⟨_, rfl⟩
      · rintro ⟨a, rfl⟩
        obtain ⟨p, hp, ha_orb⟩ := diag.hcover a
        have hp_snd : p.2 = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
        unfold finiteOrbit at ha_orb
        obtain ⟨t, ht_r, hta⟩ := Finset.mem_image.mp ha_orb
        refine ⟨(pos a, false), ⟨(pos p.1, false), ?_, ?_⟩, rfl⟩
        · rw [hU_def]; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
        · unfold finiteOrbit
          have hpt := (hconj p).1 t
          have hper := (hconj p).2.1
          rcases p with ⟨b, s⟩; dsimp only at hp_snd hpt hper; subst hp_snd
          refine Finset.mem_image.mpr ⟨t, by rwa [hper], ?_⟩
          rw [hpt, hta]
    -- Verify `extractFill pos wL = fillL` and `extractFill pos wU = fillU`!
    have hextract_gen : ∀ (u : CircWord k) (fill : Fin k → List Bool)
        (hN : k + ∑ e, (fill e).length = N) (w : CircWord N)
        (hw : ∀ i : Fin N, w i = expandCirc u fill ⟨i.1, hN.symm ▸ i.2⟩)
        (hpos : ∀ a : Fin k, (pos a).1 = expandPos fill a),
        extractFill pos w = fill := by
      intro u fill hN w hw hpos_f
      have hlist_w : circToList w = expandList u fill := by
        apply List.ext_getElem
        · rw [circToList_length, expandList_length, hN]
        · intro i hi1 hi2
          rw [circToList_length] at hi1
          have h1 : (circToList w)[i]'(by rw [circToList_length]; exact hi1) = w ⟨i, hi1⟩ := by simp [circToList]
          rw [h1, hw ⟨i, hi1⟩]
          rfl
      funext a
      unfold extractFill
      rw [hlist_w, hpos_f a]
      -- Slice `expandList u fill` at `[expandPos fill a + 1, stop)` equals `fill a`!
      have hfr : List.finRange k =
          (List.finRange k).take a.1 ++ a :: (List.finRange k).drop (a.1 + 1) := by
        have h1 := (List.take_append_drop a.1 (List.finRange k)).symm
        have h2 : (List.finRange k).drop a.1 = a :: (List.finRange k).drop (a.1 + 1) := by
          rw [List.drop_eq_getElem_cons (by simp)]; simp
        rwa [h2] at h1
      have hlen_pre : (((List.finRange k).take a.1).flatMap (fun b => u b :: fill b)).length = expandPos fill a := by
        have h := list_take_flatMap_prefix u fill a.1 a.2.le
        have hl := congrArg List.length h
        have hle : a.1 + ∑ b ∈ Finset.univ.filter (fun b : Fin k => b.1 < a.1), (fill b).length ≤
            (expandList u fill).length := (expandPos_lt u fill a).le
        rw [List.length_take, Nat.min_eq_left hle] at hl; exact hl
      have hexp : expandList u fill =
          (((List.finRange k).take a.1).flatMap (fun b => u b :: fill b) ++ [u a]) ++
          (fill a ++ ((List.finRange k).drop (a.1 + 1)).flatMap (fun b => u b :: fill b)) := by
        unfold expandList
        conv_lhs => rw [hfr]
        rw [List.flatMap_append, List.flatMap_cons]
        simp [List.append_assoc]
      have hlen1 : ((((List.finRange k).take a.1).flatMap (fun b => u b :: fill b)) ++ [u a]).length =
          expandPos fill a + 1 := by simp [hlen_pre]
      have hdiff : (if h : a.1 + 1 < k then (pos ⟨a.1 + 1, h⟩).1 else N) - (expandPos fill a + 1) =
          (fill a).length := by
        split_ifs with hlt
        · rw [hpos_f ⟨a.1 + 1, hlt⟩]
          unfold expandPos
          have hfilt : Finset.univ.filter (fun b : Fin k => b.1 < a.1 + 1) =
              insert a (Finset.univ.filter (fun b : Fin k => b.1 < a.1)) := by
            ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
          have hnot : a ∉ Finset.univ.filter (fun b : Fin k => b.1 < a.1) := by simp
          rw [hfilt, Finset.sum_insert hnot]; dsimp only; omega
        · have ha_last : a.1 = k - 1 := by omega
          have hfilt : insert a (Finset.univ.filter (fun b : Fin k => b.1 < a.1)) = Finset.univ := by
            ext b; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.ext_iff, iff_true]; omega
          have hnot : a ∉ Finset.univ.filter (fun b : Fin k => b.1 < a.1) := by simp
          have hsum := congrArg (fun S : Finset (Fin k) => ∑ b ∈ S, (fill b).length) hfilt
          rw [Finset.sum_insert hnot] at hsum
          unfold expandPos; omega
      dsimp only
      rw [hexp, List.drop_left' hlen1, hdiff, List.take_left]
    refine ⟨hpos0, hmem_rc, hkept_eq, hwL_kept, hwU_kept, hsumL_eq,
      hextract_gen diag.uL fillL h1 wL hwL_def (fun a => rfl),
      hextract_gen diag.uU fillU h2 wU hwU_def (fun a => (hpos_eqU a).symm)⟩
  -- Now apply `Finset.sum_nbij toCfg`!
  refine (Finset.sum_nbij toCfg ?_ ?_ ?_ ?_).symm
  · intro x hx
    obtain ⟨_, _, hmem_rc, hkept_eq, _, _, _, _, _⟩ := htoCfg_kept x hx
    refine Finset.mem_filter.mpr ⟨hmem_rc, ?_⟩
    rw [hkept_eq, Finset.card_image_of_injective _ (RelEmbedding.injective _), Finset.card_univ, Fintype.card_fin]
  · intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨⟨h1₁, h2₁⟩, _, _, hkept₁, hwL₁, hwU₁, _, hexL₁, hexU₁⟩ := htoCfg_kept x₁ hx₁
    obtain ⟨⟨h1₂, h2₂⟩, _, _, hkept₂, hwL₂, hwU₂, _, hexL₂, hexU₂⟩ := htoCfg_kept x₂ hx₂
    let pos₁ : Fin k ↪o Fin N :=
      OrderEmbedding.ofStrictMono
        (fun a => ⟨(expandPosFin x₁.1.uL x₁.2.2.1 a).1, h1₁ ▸ (expandPosFin x₁.1.uL x₁.2.2.1 a).2⟩)
        (fun a b hab => hexpandPos_mono x₁.2.2.1 a b hab)
    let pos₂ : Fin k ↪o Fin N :=
      OrderEmbedding.ofStrictMono
        (fun a => ⟨(expandPosFin x₂.1.uL x₂.2.2.1 a).1, h1₂ ▸ (expandPosFin x₂.1.uL x₂.2.2.1 a).2⟩)
        (fun a b hab => hexpandPos_mono x₂.2.2.1 a b hab)
    have hK_eq : Finset.univ.image pos₁ = Finset.univ.image pos₂ := by
      rw [← hkept₁, ← hkept₂, heq]
    have hcard_K : (Finset.univ.image pos₁).card = k := by
      rw [Finset.card_image_of_injective _ pos₁.injective, Finset.card_univ, Fintype.card_fin]
    have hpos_eq : pos₁ = pos₂ := by
      have hp1 : pos₁ = (Finset.univ.image pos₁).orderEmbOfFin hcard_K :=
        Finset.orderEmbOfFin_unique' hcard_K (fun a => Finset.mem_image_of_mem _ (Finset.mem_univ a))
      have hp2 : pos₂ = (Finset.univ.image pos₁).orderEmbOfFin hcard_K :=
        Finset.orderEmbOfFin_unique' hcard_K (fun a => by rw [hK_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a))
      exact hp1.trans hp2.symm
    change extractFill pos₁ (toCfg x₁).1.1 = x₁.2.2.1 at hexL₁
    change extractFill pos₂ (toCfg x₂).1.1 = x₂.2.2.1 at hexL₂
    change extractFill pos₁ (toCfg x₁).1.2 = x₁.2.2.2 at hexU₁
    change extractFill pos₂ (toCfg x₂).1.2 = x₂.2.2.2 at hexU₂
    change ∀ a : Fin k, (toCfg x₁).1.1 (pos₁ a) = x₁.1.uL a at hwL₁
    change ∀ a : Fin k, (toCfg x₂).1.1 (pos₂ a) = x₂.1.uL a at hwL₂
    change ∀ a : Fin k, (toCfg x₁).1.2 (pos₁ a) = x₁.1.uU a at hwU₁
    change ∀ a : Fin k, (toCfg x₂).1.2 (pos₂ a) = x₂.1.uU a at hwU₂
    have hfillL_eq : x₁.2.2.1 = x₂.2.2.1 := by
      rw [← hexL₁, ← hexL₂, heq, hpos_eq]
    have hfillU_eq : x₁.2.2.2 = x₂.2.2.2 := by
      rw [← hexU₁, ← hexU₂, heq, hpos_eq]
    have hg_eq : x₁.2.1 = x₂.2.1 := by
      funext e
      rw [← (hRHS_mem x₁ hx₁).2.1 e, ← (hRHS_mem x₂ hx₂).2.1 e, hfillL_eq]
    have hdiag_eq : x₁.1 = x₂.1 := by
      apply ReducedDiag.ext
      · funext a; rw [← hwL₁ a, ← hwL₂ a, heq, hpos_eq]
      · funext a; rw [← hwU₁ a, ← hwU₂ a, heq, hpos_eq]
    rcases x₁ with ⟨d₁, g₁, fL₁, fU₁⟩
    rcases x₂ with ⟨d₂, g₂, fL₂, fU₂⟩
    dsimp only at hdiag_eq hg_eq hfillL_eq hfillU_eq
    subst hdiag_eq; subst hg_eq; subst hfillL_eq; subst hfillU_eq; rfl
  · -- Surjectivity: extract `(diag, g, fillL, fillU)` from any `c ∈ rootedConfigs j N` with `|keptSites c| = k`!
    intro c hc
    rw [Finset.mem_coe, Finset.mem_filter] at hc
    obtain ⟨hc_rc, hk_eq⟩ := hc
    have hKp := hK_props c hc_rc
    rcases c with ⟨⟨wL, wU⟩, U⟩
    simp only [rootedConfigs, negPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true, true_and] at hc_rc
    dsimp only at hKp hk_eq hc_rc
    set K := keptSites ((wL, wU), U)
    let pos : Fin k ↪o Fin N := K.orderEmbOfFin hk_eq
    have hpos_mem : ∀ a : Fin k, pos a ∈ K := fun a => Finset.orderEmbOfFin_mem K hk_eq a
    have hpos0 : pos 0 = 0 := by
      have h0K : (0 : Fin N) ∈ K := hKp.1
      have hrange := Finset.range_orderEmbOfFin K hk_eq
      have : (0 : Fin N) ∈ Set.range pos := by rw [hrange]; exact h0K
      obtain ⟨a, ha⟩ := this
      by_contra hne
      have hgt : (0 : Fin N) < pos 0 := by
        show (0 : ℕ) < (pos 0).1
        have hne_val : (pos 0).1 ≠ 0 := fun h => hne (Fin.ext h)
        omega
      have hle : pos 0 ≤ pos a := pos.monotone (Fin.zero_le a)
      rw [ha] at hle; exact not_lt_of_ge hle hgt
    let uL : CircWord k := fun a => wL (pos a)
    let uU : CircWord k := fun a => wU (pos a)
    have hportL_ex : ∃ p ∈ K, circMatch wL p = p :=
      ⟨0, hKp.1, (hKp.2.2.2.2.2.1 0 hKp.1).mpr hc_rc.2.2.2⟩
    have hportU_ex : ∃ p ∈ K, circMatch wU p = p := by
      set α := annulusAlpha wL wU
      set β := siteFlip (Fin N)
      have hα := annulusAlpha_sq_one wL wU
      have hβ := siteFlip_sq_one (Fin N)
      have hβ_fpf := siteFlip_fpf (Fin N)
      have h0_th := hc_rc.2.1 hc_rc.2.2.2
      simp only [throughLowerPorts, Finset.mem_filter, Finset.mem_univ, true_and] at h0_th
      set q := portPartner α β (0, false)
      have hq_snd : q.2 = true := h0_th.2
      have hq_mem_S : q ∈ U.biUnion (fun p => finiteOrbit (α * β) p) := by
        refine Finset.mem_biUnion.mpr ⟨(0, false), hc_rc.2.2.2, ?_⟩
        unfold finiteOrbit q portPartner
        have hpos_p := minPeriod_pos (α * β) (0, false)
        exact Finset.mem_image.mpr ⟨minPeriod (α * β) (0, false) / 2,
          Finset.mem_range.mpr (by omega), rfl⟩
      rw [hKp.2.2.2.2.2.2.2] at hq_mem_S
      have hq1_K : q.1 ∈ K := (Finset.mem_product.mp hq_mem_S).1
      refine ⟨q.1, hq1_K, (hKp.2.2.2.2.2.2.1 q.1 hq1_K).mpr ⟨(0, false), hc_rc.2.2.2, ?_⟩⟩
      exact Prod.ext rfl hq_snd
    -- Apply `restrict_preserves_circMatch` on `K` (transported along `hk_eq : K.card = k`)!
    have hresL := restrict_preserves_circMatch hc_rc.1.1 K hKp.2.2.2.1 hportL_ex
    have hresU := restrict_preserves_circMatch hc_rc.1.2 K hKp.2.2.2.2.1 hportU_ex
    have hpos_cast : ∀ i : Fin K.card, K.orderEmbOfFin rfl i = pos ⟨i.1, hk_eq ▸ i.2⟩ := by
      intro i
      let f : Fin K.card ↪o Fin N :=
        ⟨⟨fun a => pos ⟨a.1, hk_eq ▸ a.2⟩, fun a b h => Fin.ext (by
          have := pos.injective h; have := congrArg Fin.val this; dsimp only at this; exact this)⟩,
          fun {a b} => by
            have := pos.map_rel_iff (a := (⟨a.1, hk_eq ▸ a.2⟩ : Fin k)) (b := ⟨b.1, hk_eq ▸ b.2⟩)
            exact this⟩
      have heq_f : f = K.orderEmbOfFin rfl :=
        Finset.orderEmbOfFin_unique' (rfl : K.card = K.card) (f := f) (fun a => hpos_mem _)
      rw [← heq_f]; rfl
    have hcmL_pos : ∀ a : Fin k, circMatch wL (pos a) = pos (circMatch uL a) := by
      intro a
      have : NeZero K.card := ⟨by omega⟩
      let wL_K : CircWord K.card := fun i => wL (K.orderEmbOfFin rfl i)
      let a_K : Fin K.card := ⟨a.1, hk_eq.symm ▸ a.2⟩
      have htr := hcast_cm K.card k hk_eq wL_K uL
        (fun i => by dsimp only [wL_K, uL]; rw [hpos_cast i]) a_K
      have h1 := hresL.2.2 a_K
      rw [hpos_cast a_K, hpos_cast (circMatch wL_K a_K)] at h1
      have h2 : (⟨(circMatch wL_K a_K).1, hk_eq ▸ (circMatch wL_K a_K).2⟩ : Fin k) = circMatch uL a :=
        Fin.ext htr
      have ha_eq : (⟨a_K.1, hk_eq ▸ a_K.2⟩ : Fin k) = a := Fin.ext rfl
      rw [ha_eq, h2] at h1
      exact h1
    have hcmU_pos : ∀ a : Fin k, circMatch wU (pos a) = pos (circMatch uU a) := by
      intro a
      have : NeZero K.card := ⟨by omega⟩
      let wU_K : CircWord K.card := fun i => wU (K.orderEmbOfFin rfl i)
      let a_K : Fin K.card := ⟨a.1, hk_eq.symm ▸ a.2⟩
      have htr := hcast_cm K.card k hk_eq wU_K uU
        (fun i => by dsimp only [wU_K, uU]; rw [hpos_cast i]) a_K
      have h1 := hresU.2.2 a_K
      rw [hpos_cast a_K, hpos_cast (circMatch wU_K a_K)] at h1
      have h2 : (⟨(circMatch wU_K a_K).1, hk_eq ▸ (circMatch wU_K a_K).2⟩ : Fin k) = circMatch uU a :=
        Fin.ext htr
      have ha_eq : (⟨a_K.1, hk_eq ▸ a_K.2⟩ : Fin k) = a := Fin.ext rfl
      rw [ha_eq, h2] at h1
      exact h1
    have hsumL_u : circSum uL = -(j : ℤ) := by
      have h1 := hcast_sum K.card k hk_eq (fun i => wL (K.orderEmbOfFin rfl i)) uL
        (fun i => by rw [hpos_cast i])
      rw [← h1, hresL.1]
      congr 1; norm_cast
      rw [← hc_rc.2.2.1]
      refine Finset.card_bij (fun x _ => (x, false)) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter] at hx
        exact (hKp.2.2.2.2.2.1 x hx.1).mp hx.2
      · intro a _ b _ h; exact congrArg Prod.fst h
      · intro q hq
        have hq_th := hc_rc.2.1 hq
        have hsnd : q.2 = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hq_th).1).2.1
        have hq_S : q ∈ U.biUnion (fun p => finiteOrbit (annulusAlpha wL wU * siteFlip (Fin N)) p) :=
          Finset.mem_biUnion.mpr ⟨q, hq, (mem_finiteOrbit_iff _ _ _).mpr ⟨0, by simp⟩⟩
        rw [hKp.2.2.2.2.2.2.2] at hq_S
        have hq1_K : q.1 ∈ K := (Finset.mem_product.mp hq_S).1
        refine ⟨q.1, Finset.mem_filter.mpr ⟨hq1_K, (hKp.2.2.2.2.2.1 q.1 hq1_K).mpr ?_⟩, Prod.ext rfl hsnd.symm⟩
        rcases q with ⟨a, b⟩; dsimp only at hsnd; subst hsnd; exact hq
    have hsumU_u : circSum uU = -(j : ℤ) := by
      have h1 := hcast_sum K.card k hk_eq (fun i => wU (K.orderEmbOfFin rfl i)) uU
        (fun i => by rw [hpos_cast i])
      rw [← h1, hresU.1]
      congr 1; norm_cast
      rw [← hc_rc.2.2.1]
      set α := annulusAlpha wL wU
      set β := siteFlip (Fin N)
      have hα := annulusAlpha_sq_one wL wU
      have hβ := siteFlip_sq_one (Fin N)
      have hβ_fpf := siteFlip_fpf (Fin N)
      refine (Finset.card_bij (fun p _ => (portPartner α β p).1) ?_ ?_ ?_).symm
      · intro p hp
        have hp_th := hc_rc.2.1 hp
        simp only [throughLowerPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hp_th
        have hpp_S : portPartner α β p ∈ U.biUnion (fun q => finiteOrbit (α * β) q) := by
          refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
          unfold finiteOrbit portPartner
          have := minPeriod_pos (α * β) p
          exact Finset.mem_image.mpr ⟨minPeriod (α * β) p / 2, Finset.mem_range.mpr (by omega), rfl⟩
        rw [hKp.2.2.2.2.2.2.2] at hpp_S
        have hK1 : (portPartner α β p).1 ∈ K := (Finset.mem_product.mp hpp_S).1
        refine Finset.mem_filter.mpr ⟨hK1, (hKp.2.2.2.2.2.2.1 _ hK1).mpr ⟨p, hp, ?_⟩⟩
        exact Prod.ext rfl hp_th.2
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1_th := hc_rc.2.1 hp₁; have h2_th := hc_rc.2.1 hp₂
        simp only [throughLowerPorts, Finset.mem_filter, Finset.mem_univ, true_and] at h1_th h2_th
        have hpp : portPartner α β p₁ = portPartner α β p₂ := Prod.ext heq (h1_th.2.trans h2_th.2.symm)
        have := congrArg (portPartner α β) hpp
        rwa [portPartner_involutive α β hα hβ hβ_fpf h1_th.1.2,
          portPartner_involutive α β hα hβ hβ_fpf h2_th.1.2] at this
      · intro x hx
        simp only [Finset.mem_filter] at hx
        obtain ⟨p, hp, hpp⟩ := (hKp.2.2.2.2.2.2.1 x hx.1).mp hx.2
        exact ⟨p, hp, congrArg Prod.fst hpp⟩
    have hconj := hconj_through wL wU uL uU pos hcmL_pos hcmU_pos
    have hU_pre : U = (throughLowerPorts uL uU).image (fun p => (pos p.1, false)) := by
      ext q
      simp only [Finset.mem_image]
      constructor
      · intro hqU
        have hq_th := hc_rc.2.1 hqU
        simp only [throughLowerPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hq_th
        have hq_S : q ∈ U.biUnion (fun p => finiteOrbit (annulusAlpha wL wU * siteFlip (Fin N)) p) :=
          Finset.mem_biUnion.mpr ⟨q, hqU, (mem_finiteOrbit_iff _ _ _).mpr ⟨0, by simp⟩⟩
        rw [hKp.2.2.2.2.2.2.2] at hq_S
        have hq1_K : q.1 ∈ K := (Finset.mem_product.mp hq_S).1
        have hrange := Finset.range_orderEmbOfFin K hk_eq
        have : q.1 ∈ Set.range pos := by rw [hrange]; exact hq1_K
        obtain ⟨a, ha⟩ := this
        refine ⟨(a, false), ?_, Prod.ext ha hq_th.1.1.symm⟩
        simp only [throughLowerPorts, Finset.mem_filter, Finset.mem_univ, true_and]
        have ha_fix : circMatch uL a = a := pos.injective (by
          rw [← hcmL_pos a, ha]
          exact (hKp.2.2.2.2.2.1 q.1 hq1_K).mpr (by rcases q with ⟨x, b⟩; dsimp only at hq_th ⊢; rw [← hq_th.1.1]; exact hqU))
        refine ⟨Prod.ext (by simp [annulusAlpha, ha_fix]) rfl, ?_⟩
        have hpt := (hconj (a, false)).2.2
        have hq_eq : (pos a, false) = q := Prod.ext ha hq_th.1.1.symm
        rw [hq_eq] at hpt
        have := congrArg Prod.snd hpt
        dsimp only at this; rw [← this]; exact hq_th.2
      · rintro ⟨p, hp, rfl⟩
        simp only [throughLowerPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hp_fix : circMatch uL p.1 = p.1 := by
          have := congrArg Prod.fst hp.1.2
          rcases p with ⟨a, b⟩; dsimp only at hp this; have hb := hp.1.1; subst hb; simpa [annulusAlpha] using this
        have hw_fix : circMatch wL (pos p.1) = pos p.1 := by rw [hcmL_pos p.1, hp_fix]
        exact (hKp.2.2.2.2.2.1 (pos p.1) (hpos_mem p.1)).mp hw_fix
    have hdiag_root : circMatch uL 0 = 0 :=
      pos.injective (by rw [← hcmL_pos 0, hpos0]; exact (hKp.2.2.2.2.2.1 0 hKp.1).mpr hc_rc.2.2.2)
    have hdiag_through : throughPaths uL uU = j := by
      unfold throughPaths
      rw [← hc_rc.2.2.1, hU_pre, Finset.card_image_of_injOn]
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 := pos.injective (congrArg Prod.fst heq)
      have hs1 : p₁.2 = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.1
      have hs2 : p₂.2 = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.1
      exact Prod.ext h1 (hs1.trans hs2.symm)
    have hdiag_cover : ∀ a : Fin k, ∃ p ∈ throughLowerPorts uL uU,
        (a, false) ∈ finiteOrbit (annulusAlpha uL uU * siteFlip (Fin k)) p := by
      intro a
      have ha_S : (pos a, false) ∈ U.biUnion (fun q => finiteOrbit (annulusAlpha wL wU * siteFlip (Fin N)) q) := by
        rw [hKp.2.2.2.2.2.2.2]; exact Finset.mem_product.mpr ⟨hpos_mem a, Finset.mem_univ _⟩
      obtain ⟨q, hqU, ha_orb⟩ := Finset.mem_biUnion.mp ha_S
      rw [hU_pre] at hqU
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hqU
      refine ⟨p, hp, ?_⟩
      have hp_snd : p.2 = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
      unfold finiteOrbit at ha_orb ⊢
      obtain ⟨t, ht, hteq⟩ := Finset.mem_image.mp ha_orb
      have hpt := (hconj p).1 t
      have hper := (hconj p).2.1
      rcases p with ⟨b, s⟩; dsimp only at hp_snd hpt hper; subst hp_snd
      rw [hper] at ht
      refine Finset.mem_image.mpr ⟨t, ht, ?_⟩
      rw [hpt] at hteq
      have hfst := congrArg Prod.fst hteq
      have hsnd := congrArg Prod.snd hteq
      exact Prod.ext (pos.injective hfst) hsnd
    let diag : ReducedDiag j k := ⟨uL, uU, hsumL_u, hsumU_u, hdiag_root, hdiag_through, hdiag_cover⟩
    let fillL := extractFill pos wL
    let fillU := extractFill pos wU
    let g : Fin k → ℕ := fun a => (fillL a).length
    have hlen_eq : ∀ a : Fin k, (fillU a).length = g a := fun a => by
      simp only [g, fillL, fillU, extractFill_length]
    have hg_sum : k + ∑ a : Fin k, g a = N := by
      have h1 := congrArg List.length (extractFill_expandList pos hpos0 wL)
      rw [expandList_length, circToList_length] at h1; exact h1
    have hsumL_N : k + ∑ a : Fin k, (fillL a).length = N := hg_sum
    have hsumU_N : k + ∑ a : Fin k, (fillU a).length = N := by
      rw [Finset.sum_congr rfl (fun a _ => hlen_eq a)]; exact hg_sum
    have hexp_wL : ∀ i : Fin N, wL i = expandCirc uL fillL ⟨i.1, hsumL_N.symm ▸ i.2⟩ := by
      intro i
      have h1 := congrArg (fun l => l[i.1]?) (extractFill_expandList pos hpos0 wL)
      have hi_lt : i.1 < k + ∑ e, (fillL e).length := hsumL_N.symm ▸ i.2
      have hL1 : (expandList uL fillL)[i.1]? = some (expandCirc uL fillL ⟨i.1, hi_lt⟩) := by
        unfold expandCirc listToCirc; simp
      have hL2 : (circToList wL)[i.1]? = some (wL i) := by simp [circToList]
      rw [hL1, hL2] at h1; exact (Option.some.inj h1).symm
    have hexp_wU : ∀ i : Fin N, wU i = expandCirc uU fillU ⟨i.1, hsumU_N.symm ▸ i.2⟩ := by
      intro i
      have h1 := congrArg (fun l => l[i.1]?) (extractFill_expandList pos hpos0 wU)
      have hi_lt : i.1 < k + ∑ e, (fillU e).length := hsumU_N.symm ▸ i.2
      have hU1 : (expandList uU fillU)[i.1]? = some (expandCirc uU fillU ⟨i.1, hi_lt⟩) := by
        unfold expandCirc listToCirc; simp
      have hU2 : (circToList wU)[i.1]? = some (wU i) := by simp [circToList]
      rw [hU1, hU2] at h1; exact (Option.some.inj h1).symm
    have hcompatL : CompatibleFill uL fillL := by
      have : NeZero (k + ∑ e, (fillL e).length) := ⟨by omega⟩
      refine ⟨by rw [hcast_sum _ _ hsumL_N (expandCirc uL fillL) wL (fun i => (hexp_wL ⟨i.1, hsumL_N ▸ i.2⟩).symm)]; exact hc_rc.1.1,
        fun a => ?_⟩
      have htr := hcast_cm _ _ hsumL_N (expandCirc uL fillL) wL
        (fun i => (hexp_wL ⟨i.1, hsumL_N ▸ i.2⟩).symm) (expandPosFin uL fillL a)
      have hpa : (⟨(expandPosFin uL fillL a).1, hsumL_N ▸ (expandPosFin uL fillL a).2⟩ : Fin N) = pos a :=
        Fin.ext (extractFill_expandPos pos hpos0 wL a)
      rw [hpa, hcmL_pos a] at htr
      exact Fin.ext (htr.trans (extractFill_expandPos pos hpos0 wL (circMatch uL a)).symm)
    have hcompatU : CompatibleFill uU fillU := by
      have : NeZero (k + ∑ e, (fillU e).length) := ⟨by omega⟩
      refine ⟨by rw [hcast_sum _ _ hsumU_N (expandCirc uU fillU) wU (fun i => (hexp_wU ⟨i.1, hsumU_N ▸ i.2⟩).symm)]; exact hc_rc.1.2,
        fun a => ?_⟩
      have htr := hcast_cm _ _ hsumU_N (expandCirc uU fillU) wU
        (fun i => (hexp_wU ⟨i.1, hsumU_N ▸ i.2⟩).symm) (expandPosFin uU fillU a)
      have hpa : (⟨(expandPosFin uU fillU a).1, hsumU_N ▸ (expandPosFin uU fillU a).2⟩ : Fin N) = pos a :=
        Fin.ext (extractFill_expandPos pos hpos0 wU a)
      rw [hpa, hcmU_pos a] at htr
      exact Fin.ext (htr.trans (extractFill_expandPos pos hpos0 wU (circMatch uU a)).symm)
    refine ⟨⟨diag, g, (fillL, fillU)⟩, ?_, ?_⟩
    · rw [Finset.mem_coe]
      simp only [RHS_set, validFills, Finset.mem_sigma, Finset.mem_univ, true_and, mem_gapVecs_iff,
        Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset, mem_allWords_iff]
      exact ⟨hg_sum, ⟨fun _ => rfl, hcompatL⟩, ⟨hlen_eq, hcompatU⟩⟩
    · dsimp only [toCfg]
      rw [dite_cond_eq_true (eq_true ⟨hsumL_N, hsumU_N⟩)]
      apply Prod.ext
      · dsimp only
        apply Prod.ext
        · funext i; exact (hexp_wL i).symm
        · funext i; exact (hexp_wU i).symm
      · dsimp only [diag]
        rw [hU_pre]
        congr 1; funext p
        exact Prod.ext (Fin.ext (extractFill_expandPos pos hpos0 wL p.1)) rfl
  · intro x hx
    obtain ⟨_, _, _, _, _, _, hsum_eq, _, _⟩ := htoCfg_kept x hx
    rw [hsum_eq]

-- ============================================================================
-- 3. The Forest of Gaps `gapGraph diag` (`Lemma 3.3(1)`)
-- ============================================================================

lemma regionOf_regionPerm {k : ℕ} [NeZero k] {u : CircWord k} (hneg : circSum u < 0) (e : Fin k) :
    regionOf hneg (regionPerm u e) = regionOf hneg e := by
  have hsp := regionOf_spec hneg e
  rw [regionOf_eq_iff hneg hsp.1]
  have hmem := hsp.2
  unfold regionGaps at hmem ⊢
  obtain ⟨t, ht_r, hteq⟩ := List.mem_map.mp hmem
  have ht_lt : t < regionCycleLen u (regionOf hneg e) := List.mem_range.mp ht_r
  by_cases hlast : t + 1 = regionCycleLen u (regionOf hneg e)
  · refine List.mem_map.mpr ⟨0, List.mem_range.mpr (minPeriod_pos _ _), ?_⟩
    conv_rhs => rw [← hteq]
    change (regionPerm u ^ 0) (regionOf hneg e) = (regionPerm u * regionPerm u ^ t) (regionOf hneg e)
    rw [pow_zero, ← pow_succ', hlast]
    exact (pow_minPeriod (regionPerm u) (regionOf hneg e)).symm
  · refine List.mem_map.mpr ⟨t + 1, List.mem_range.mpr (by omega), ?_⟩
    rw [pow_succ']
    change regionPerm u ((regionPerm u ^ t) (regionOf hneg e)) = regionPerm u e
    rw [hteq]

lemma regionOf_self_of_mem_reps {k : ℕ} [NeZero k] {u : CircWord k} (hneg : circSum u < 0)
    {v : Fin k} (hv : v ∈ regionReps u) : regionOf hneg v = v := by
  rw [regionOf_eq_iff hneg hv]
  unfold regionGaps
  exact List.mem_map.mpr ⟨0, List.mem_range.mpr (minPeriod_pos _ _), by simp⟩

lemma regionOf_port {k : ℕ} [NeZero k] {u : CircWord k} (hneg : circSum u < 0)
    {p : Fin k} (hp : circMatch u p = p) :
    regionOf hneg p = p ∧ regionOf hneg (p - 1) = prevPort u p := by
  have hp_rep : p ∈ regionReps u :=
    Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
  have hprev_fix : circMatch u (prevPort u p) = prevPort u p := (prevPort_spec hp).2.2.1
  have hprev_rep : prevPort u p ∈ regionReps u :=
    Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev_fix⟩)
  refine ⟨regionOf_self_of_mem_reps hneg hp_rep, ?_⟩
  rw [← regionOf_regionPerm hneg (p - 1)]
  have hstep : regionPerm u (p - 1) = prevPort u p := by
    unfold regionPerm; dsimp only [Equiv.coe_fn_mk]
    rw [sub_add_cancel]; simp [hp]
  rw [hstep]
  exact regionOf_self_of_mem_reps hneg hprev_rep

lemma regionOf_matched {k : ℕ} [NeZero k] {u : CircWord k} (hneg : circSum u < 0)
    {x : Fin k} (hne : circMatch u x ≠ x) :
    regionOf hneg (x - 1) = regionOf hneg (circMatch u x) ∧
    regionOf hneg x = regionOf hneg (circMatch u x - 1) := by
  have h1 : regionPerm u (x - 1) = circMatch u x := by
    unfold regionPerm; dsimp only [Equiv.coe_fn_mk]
    rw [sub_add_cancel]; simp [hne]
  have hne' : circMatch u (circMatch u x) ≠ circMatch u x := by
    have hsq : circMatch u (circMatch u x) = x := by
      change (circMatch u * circMatch u) x = x; rw [circMatch_sq_one]; rfl
    rw [hsq]; exact hne.symm
  have h2 : regionPerm u (circMatch u x - 1) = x := by
    unfold regionPerm; dsimp only [Equiv.coe_fn_mk]
    rw [sub_add_cancel]
    have hsq : circMatch u (circMatch u x) = x := by
      change (circMatch u * circMatch u) x = x; rw [circMatch_sq_one]; rfl
    simp only [hsq, hne.symm, ite_false]
  exact ⟨by rw [← regionOf_regionPerm hneg (x - 1), h1],
    by rw [← regionOf_regionPerm hneg (circMatch u x - 1), h2]⟩

/-- Vertex set of the bipartite gap graph `H` for a reduced diagram `diag`:
lower regions (`Sum.inl`) disjoint union upper regions (`Sum.inr`). -/
abbrev GapVert {j k : ℕ} [NeZero k] (diag : ReducedDiag j k) : Type :=
  {v : Fin k // v ∈ regionReps diag.uL} ⊕ {v : Fin k // v ∈ regionReps diag.uU}

lemma diag_hnegL {j k : ℕ} [NeZero k] (hj : 1 ≤ j) (diag : ReducedDiag j k) :
    circSum diag.uL < 0 := by rw [diag.hsumL]; omega

lemma diag_hnegU {j k : ℕ} [NeZero k] (hj : 1 ≤ j) (diag : ReducedDiag j k) :
    circSum diag.uU < 0 := by rw [diag.hsumU]; omega

/-- The undirected edge of `gapGraph` corresponding to gap `e : Fin k`. -/
noncomputable def gapEdge {j k : ℕ} [NeZero k] (hj : 1 ≤ j) (diag : ReducedDiag j k) (e : Fin k) :
    Sym2 (GapVert diag) :=
  s(Sum.inl ⟨regionOf (diag_hnegL hj diag) e, (regionOf_spec (diag_hnegL hj diag) e).1⟩,
    Sum.inr ⟨regionOf (diag_hnegU hj diag) e, (regionOf_spec (diag_hnegU hj diag) e).1⟩)

/-- The bipartite gap graph `H` on `GapVert diag` whose edges are `{gapEdge hj diag e | e : Fin k}`. -/
noncomputable def gapGraph {j k : ℕ} [NeZero k] (hj : 1 ≤ j) (diag : ReducedDiag j k) :
    SimpleGraph (GapVert diag) where
  Adj x y := ∃ e : Fin k, s(x, y) = gapEdge hj diag e
  symm := ⟨fun _ _ ⟨e, h⟩ => ⟨e, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun x ⟨e, h⟩ => by
    have hmem : ∀ a b c : GapVert diag, s(a, a) = s(b, c) → b = c := by
      intro a b c heq
      have h1 : b ∈ s(a, a) := by rw [heq]; exact Sym2.mem_mk_left b c
      have h2 : c ∈ s(a, a) := by rw [heq]; exact Sym2.mem_mk_right b c
      simp only [Sym2.mem_iff, or_self] at h1 h2
      exact h1.trans h2.symm
    have := hmem _ _ _ h
    cases this⟩

/-- Helper: gap adjacent to site `x` on side `s` (`false = x - 1`, `true = x`). -/
def gapAt {k : ℕ} [NeZero k] (x : Fin k) (s : Bool) : Fin k :=
  if s then x else x - 1

/-- **`Lemma 3.3(1)` for `gapGraph hj diag`:**
1. `Nat.card (GapVert diag) = k + j`.
2. Every connected component contains a lower root and an upper root.
3. `gapEdge hj diag` is injective (zero parallel edges, `|E| = k`),
   `Nat.card (gapGraph hj diag).ConnectedComponent = j`, and `(gapGraph hj diag).IsAcyclic`. -/
theorem gapGraph_forest_structure {j k : ℕ} [NeZero k] (hj : 1 ≤ j) (diag : ReducedDiag j k) :
    Function.Injective (gapEdge hj diag) ∧
    Nat.card (gapGraph hj diag).ConnectedComponent = j ∧
    (gapGraph hj diag).IsAcyclic ∧
    Function.Bijective (fun p : {v : Fin k // v ∈ portsFinset diag.uL} =>
      (gapGraph hj diag).connectedComponentMk
        (Sum.inl ⟨p.1, Finset.mem_union_right _ p.2⟩)) ∧
    Function.Bijective (fun q : {v : Fin k // v ∈ portsFinset diag.uU} =>
      (gapGraph hj diag).connectedComponentMk
        (Sum.inr ⟨q.1, Finset.mem_union_right _ q.2⟩)) := by
  classical
  have hnegL := diag_hnegL hj diag
  have hnegU := diag_hnegU hj diag
  set H := gapGraph hj diag
  -- 1. Vertex count = k + j
  have hV_card : Nat.card (GapVert diag) = k + j := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have hL := two_mul_card_regionReps diag.hsumL
    have hU := two_mul_card_regionReps diag.hsumU
    omega
  -- 2. Edge count ≤ k
  have hE_eq_img : H.edgeSet = Set.range (gapEdge hj diag) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_range, H, gapGraph]
      exact ⟨fun ⟨g, hg⟩ => ⟨g, hg.symm⟩, fun ⟨g, hg⟩ => ⟨g, hg.symm⟩⟩
  have hE_le : H.edgeSet.ncard ≤ k := by
    rw [hE_eq_img, ← Set.image_univ]
    calc (gapEdge hj diag '' Set.univ).ncard ≤ (Set.univ : Set (Fin k)).ncard :=
          Set.ncard_image_le (Set.toFinite _)
      _ = k := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  -- 3. Component map `c e := comp (inl (regionOfL e)) = comp (inr (regionOfU e))`
  let c : Fin k → H.ConnectedComponent := fun e =>
    H.connectedComponentMk (Sum.inl ⟨regionOf hnegL e, (regionOf_spec hnegL e).1⟩)
  have hc_inr : ∀ e : Fin k,
      c e = H.connectedComponentMk (Sum.inr ⟨regionOf hnegU e, (regionOf_spec hnegU e).1⟩) := by
    intro e
    apply ConnectedComponent.eq.mpr
    exact SimpleGraph.Adj.reachable ⟨e, rfl⟩
  -- Stepping along `g = annulusAlpha * siteFlip` preserves `c (gapAt · ·)` up to side flip!
  set g := annulusAlpha diag.uL diag.uU * siteFlip (Fin k)
  have hstep_c : ∀ (q : Fin k × Bool) (s : Bool),
      ∃ s' : Bool, c (gapAt (g q).1 s) = c (gapAt q.1 s') := by
    rintro ⟨x, b⟩ s
    cases b
    · -- `q = (x, false)`, `β q = (x, true)`, `g q = (circMatch uU x, true)`
      have hgx : (g (x, false)).1 = circMatch diag.uU x := rfl
      rw [hgx]
      by_cases hfix : circMatch diag.uU x = x
      · exact ⟨s, by rw [hfix]⟩
      · refine ⟨!s, ?_⟩
        rw [hc_inr, hc_inr]
        have hm := regionOf_matched hnegU hfix
        cases s
        · simp only [gapAt, Bool.not_false, ite_true]
          have : regionOf hnegU (circMatch diag.uU x - 1) = regionOf hnegU x := hm.2.symm
          congr 2; exact Subtype.ext this
        · simp only [gapAt, ite_true, Bool.not_true]
          have : regionOf hnegU (circMatch diag.uU x) = regionOf hnegU (x - 1) := hm.1.symm
          congr 2; exact Subtype.ext this
    · -- `q = (x, true)`, `β q = (x, false)`, `g q = (circMatch uL x, false)`
      have hgx : (g (x, true)).1 = circMatch diag.uL x := rfl
      rw [hgx]
      by_cases hfix : circMatch diag.uL x = x
      · exact ⟨s, by rw [hfix]⟩
      · refine ⟨!s, ?_⟩
        have hm := regionOf_matched hnegL hfix
        cases s
        · simp only [gapAt, Bool.not_false, ite_true]
          dsimp only [c]
          have : regionOf hnegL (circMatch diag.uL x - 1) = regionOf hnegL x := hm.2.symm
          congr 2; exact Subtype.ext this
        · simp only [gapAt, ite_true, Bool.not_true]
          dsimp only [c]
          have : regionOf hnegL (circMatch diag.uL x) = regionOf hnegL (x - 1) := hm.1.symm
          congr 2; exact Subtype.ext this
  have hpow_c : ∀ (p : Fin k × Bool) (t : ℕ) (s : Bool),
      ∃ s₀ : Bool, c (gapAt ((g ^ t) p).1 s) = c (gapAt p.1 s₀) := by
    intro p t
    induction t with
    | zero => intro s; exact ⟨s, rfl⟩
    | succ t ih =>
      intro s
      rw [pow_succ']
      obtain ⟨s', hs'⟩ := hstep_c ((g ^ t) p) s
      obtain ⟨s₀, hs₀⟩ := ih s'
      exact ⟨s₀, hs'.trans hs₀⟩
  -- Surjectivity from lower roots AND from upper roots onto `H.ConnectedComponent`!
  let rootL : {v : Fin k // v ∈ portsFinset diag.uL} → H.ConnectedComponent := fun p =>
    H.connectedComponentMk (Sum.inl ⟨p.1, Finset.mem_union_right _ p.2⟩)
  let rootU : {v : Fin k // v ∈ portsFinset diag.uU} → H.ConnectedComponent := fun q =>
    H.connectedComponentMk (Sum.inr ⟨q.1, Finset.mem_union_right _ q.2⟩)
  have hce_rootL : ∀ e : Fin k, ∃ p, rootL p = c e := by
    intro e
    obtain ⟨p, hp_th, he_orb⟩ := diag.hcover e
    have hp_fix : circMatch diag.uL p.1 = p.1 := by
      have hp1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp_th).1).2
      rcases p with ⟨a, b⟩; dsimp only at hp1; have hb := hp1.1; subst hb
      simpa [annulusAlpha] using congrArg Prod.fst hp1.2
    unfold finiteOrbit at he_orb
    obtain ⟨t, _, hteq⟩ := Finset.mem_image.mp he_orb
    obtain ⟨s₀, hs₀⟩ := hpow_c p t true
    have hteq1 : ((g ^ t) p).1 = e := congrArg Prod.fst hteq
    rw [hteq1] at hs₀
    change c e = c (gapAt p.1 s₀) at hs₀
    have hport := regionOf_port hnegL hp_fix
    cases s₀
    · refine ⟨⟨prevPort diag.uL p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (prevPort_spec hp_fix).2.2.1⟩⟩, ?_⟩
      rw [hs₀]; dsimp only [rootL, c, gapAt]
      congr 2; exact Subtype.ext hport.2.symm
    · refine ⟨⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_fix⟩⟩, ?_⟩
      rw [hs₀]; dsimp only [rootL, c, gapAt]
      congr 2; exact Subtype.ext hport.1.symm
  have hce_rootU : ∀ e : Fin k, ∃ q, rootU q = c e := by
    intro e
    obtain ⟨p, hp_th, he_orb⟩ := diag.hcover e
    set α := annulusAlpha diag.uL diag.uU
    set β := siteFlip (Fin k)
    have hα := annulusAlpha_sq_one diag.uL diag.uU
    have hβ := siteFlip_sq_one (Fin k)
    have hβ_fpf := siteFlip_fpf (Fin k)
    have hp_α : α p = p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp_th).1).2.2
    set q := portPartner α β p
    have hq_snd : q.2 = true := (Finset.mem_filter.mp hp_th).2
    have hq_α : α q = q := portPartner_fixed α β hα hβ hβ_fpf hp_α
    have hq_fix : circMatch diag.uU q.1 = q.1 := by
      rcases q with ⟨a, b⟩; dsimp only at hq_snd hq_α; subst hq_snd
      simpa [α, annulusAlpha] using congrArg Prod.fst hq_α
    -- `(e, false) ∈ finiteOrbit g q` (since `q ∈ finiteOrbit g p`)!
    have he_orb_q : (e, false) ∈ finiteOrbit g q := by
      rw [mem_finiteOrbit_iff] at he_orb ⊢
      obtain ⟨m, hm⟩ := he_orb
      refine ⟨m - (minPeriod g p / 2 : ℕ), ?_⟩
      dsimp only [q, portPartner]
      rw [← zpow_natCast]
      change (g ^ (m - ((minPeriod g p / 2 : ℕ) : ℤ)) * g ^ ((minPeriod g p / 2 : ℕ) : ℤ)) p = (e, false)
      rw [← zpow_add, sub_add_cancel]; exact hm
    unfold finiteOrbit at he_orb_q
    obtain ⟨t, _, hteq⟩ := Finset.mem_image.mp he_orb_q
    obtain ⟨s₀, hs₀⟩ := hpow_c q t true
    have hteq1 : ((g ^ t) q).1 = e := congrArg Prod.fst hteq
    rw [hteq1] at hs₀
    change c e = c (gapAt q.1 s₀) at hs₀
    rw [hc_inr (gapAt q.1 s₀)] at hs₀
    have hport := regionOf_port hnegU hq_fix
    cases s₀
    · refine ⟨⟨prevPort diag.uU q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (prevPort_spec hq_fix).2.2.1⟩⟩, ?_⟩
      rw [hs₀]; dsimp only [rootU, gapAt]
      congr 2; exact Subtype.ext hport.2.symm
    · refine ⟨⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_fix⟩⟩, ?_⟩
      rw [hs₀]; dsimp only [rootU, gapAt]
      congr 2; exact Subtype.ext hport.1.symm
  have hrootL_surj : Function.Surjective rootL := by
    intro C
    induction C using ConnectedComponent.ind with
    | _ v =>
      rcases v with ⟨v, hv⟩ | ⟨v, hv⟩
      · have hv_eq : H.connectedComponentMk (Sum.inl ⟨v, hv⟩) = c v := by
          dsimp only [c]; congr 2; exact Subtype.ext (regionOf_self_of_mem_reps hnegL hv).symm
        rw [hv_eq]; exact hce_rootL v
      · have hv_eq : H.connectedComponentMk (Sum.inr ⟨v, hv⟩) = c v := by
          rw [hc_inr v]; congr 2; exact Subtype.ext (regionOf_self_of_mem_reps hnegU hv).symm
        rw [hv_eq]; exact hce_rootL v
  have hrootU_surj : Function.Surjective rootU := by
    intro C
    induction C using ConnectedComponent.ind with
    | _ v =>
      rcases v with ⟨v, hv⟩ | ⟨v, hv⟩
      · have hv_eq : H.connectedComponentMk (Sum.inl ⟨v, hv⟩) = c v := by
          dsimp only [c]; congr 2; exact Subtype.ext (regionOf_self_of_mem_reps hnegL hv).symm
        rw [hv_eq]; exact hce_rootU v
      · have hv_eq : H.connectedComponentMk (Sum.inr ⟨v, hv⟩) = c v := by
          rw [hc_inr v]; congr 2; exact Subtype.ext (regionOf_self_of_mem_reps hnegU hv).symm
        rw [hv_eq]; exact hce_rootU v
  have hcardL : Nat.card {v : Fin k // v ∈ portsFinset diag.uL} = j := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    unfold portsFinset; rw [card_ports_eq hnegL, diag.hsumL]; omega
  have hcardU : Nat.card {v : Fin k // v ∈ portsFinset diag.uU} = j := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    unfold portsFinset; rw [card_ports_eq hnegU, diag.hsumU]; omega
  have hC_le : Nat.card H.ConnectedComponent ≤ j :=
    calc Nat.card H.ConnectedComponent ≤ Nat.card {v : Fin k // v ∈ portsFinset diag.uL} :=
          Nat.card_le_card_of_surjective rootL hrootL_surj
      _ = j := hcardL
  -- 4. Euler inequality forces EQUALITY everywhere!
  have heuler := card_vert_le_ncard_edgeSet_add_card_components H
  have hE_eq : H.edgeSet.ncard = k := by omega
  have hforest := gap_graph_is_forest_of_j_trees H k j hV_card hE_eq hC_le
  -- Injectivity of `gapEdge hj diag`: card of image = k = card of domain `Fin k`!
  have hedge_inj : Function.Injective (gapEdge hj diag) := by
    have hcard_img : (Finset.univ.image (gapEdge hj diag)).card = (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_univ, Fintype.card_fin, ← Set.ncard_coe_finset]
      have hset : ((Finset.univ.image (gapEdge hj diag) : Finset _) : Set _) = H.edgeSet := by
        rw [hE_eq_img]; ext e; simp
      rw [hset, hE_eq]
    have hinjOn := Finset.injOn_of_card_image_eq hcard_img
    intro a b hab; exact hinjOn (Finset.mem_univ a) (Finset.mem_univ b) hab
  -- Bijectivity of `rootL` and `rootU` (surjective between finite types of equal cardinality `j`)!
  have hrootL_bij : Function.Bijective rootL :=
    (Fintype.bijective_iff_surjective_and_card rootL).mpr
      ⟨hrootL_surj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardL, hforest.1]⟩
  have hrootU_bij : Function.Bijective rootU :=
    (Fintype.bijective_iff_surjective_and_card rootU).mpr
      ⟨hrootU_surj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardU, hforest.1]⟩
  exact ⟨hedge_inj, hforest.1, hforest.2, hrootL_bij, hrootU_bij⟩

-- ============================================================================
-- 4. Path Degrees & Weight Shortening Along Unique Odd Path (`Lemma 3.3(2)-(3)` + `3.5(3)`)
-- ============================================================================

/-- Exact vertex degrees of the edge set of a simple path `P : G.Walk a b` with `a ≠ b`:
`1` at endpoints `a, b`, `2` at internal vertices, `0` outside `P.support`. -/
lemma edgeDeg_path {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {a b : V} (P : G.Walk a b) (hP : P.IsPath) (hab : a ≠ b) (v : V) :
    edgeDeg P.edges.toFinset v =
      if v = a ∨ v = b then 1 else if v ∈ P.support then 2 else 0 := by
  induction P with
  | nil => exact absurd rfl hab
  | @cons x y z hxy P' ih =>
    have hP'_path : P'.IsPath := hP.of_cons
    have hx_not_mem : x ∉ P'.support := (List.nodup_cons.mp hP.support_nodup).1
    have hnotmem_edge : s(x, y) ∉ P'.edges := (List.nodup_cons.mp hP.isTrail.edges_nodup).1
    have hto : (Walk.cons hxy P').edges.toFinset = insert s(x, y) P'.edges.toFinset := by
      simp [Walk.edges_cons]
    have hnotfin : s(x, y) ∉ P'.edges.toFinset := by simpa [List.mem_toFinset] using hnotmem_edge
    have hdeg_step : edgeDeg (insert s(x, y) P'.edges.toFinset) v =
        edgeDeg P'.edges.toFinset v + (if v = x ∨ v = y then 1 else 0) := by
      unfold edgeDeg
      rw [Finset.filter_insert]
      have hmem_iff : v ∈ s(x, y) ↔ v = x ∨ v = y := Sym2.mem_iff
      by_cases hv : v ∈ s(x, y)
      · have hv' : v = x ∨ v = y := hmem_iff.mp hv
        have hnf : s(x, y) ∉ P'.edges.toFinset.filter (fun e => v ∈ e) :=
          fun h => hnotfin (Finset.mem_filter.mp h).1
        simp only [hv, hv', ite_true, Finset.card_insert_of_notMem hnf]
      · have hv' : ¬ (v = x ∨ v = y) := fun h => hv (hmem_iff.mpr h)
        simp [hv, hv']
    rw [hto, hdeg_step]
    by_cases hyz : y = z
    · subst hyz
      have hP'_nil : P' = Walk.nil := by
        cases P' with
        | nil => rfl
        | cons h1 P'' =>
          exfalso
          have hnd := hP'_path.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (Walk.end_mem_support P'')
      subst hP'_nil
      simp only [Walk.edges_nil, List.toFinset_nil, Walk.support_cons, Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false]
      have h0 : edgeDeg (∅ : Finset (Sym2 V)) v = 0 := by simp [edgeDeg]
      rw [h0, zero_add]
      split_ifs <;> tauto
    · have hrec := ih hP'_path hyz
      rw [hrec]
      have hxy_ne : x ≠ y := hxy.ne
      have hy_mem : y ∈ P'.support := Walk.start_mem_support P'
      have hz_mem : z ∈ P'.support := Walk.end_mem_support P'
      simp only [Walk.support_cons, List.mem_cons]
      by_cases hvx : v = x
      · subst hvx
        have hvz : v ≠ z := hab
        simp [hxy_ne, hvz, hx_not_mem]
      · by_cases hvy : v = y
        · subst hvy; simp [hxy_ne.symm, hyz, hy_mem]
        · by_cases hvz : v = z
          · subst hvz; simp [hvx, Ne.symm hyz]
          · simp [hvx, hvy, hvz]

/-- **Per-diagram parity reduction inequality (`§3.2–3.3`):**
For a fixed `j ∈ {1, 2}`, `ε = (j + 1) % 2`, `k ≥ 1`, and `diag : ReducedDiag j k`:
summing `N * diagWeight diag g y` over all odd-parity `(N, g)` (`N ≤ X`, `N % 2 = ε % 2`)
is at most `j` times the sum over all even-parity `(N', g')` (`N' ≤ X`, `N' % 2 = (1 - ε) % 2`). -/
theorem diag_parity_ineq {j ε k X : ℕ} [NeZero k]
    (hj : j = 1 ∨ j = 2) (hε : ε < 2) (hε_par : ε = (j + 1) % 2)
    (diag : ReducedDiag j k) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (∑ N ∈ (Finset.Icc 1 X).filter (fun N => N % 2 = ε % 2),
      ∑ g ∈ gapVecs k N, (N : ℝ) * diagWeight diag g y) ≤
    (j : ℝ) *
    (∑ N' ∈ (Finset.Icc 1 X).filter (fun N' => N' % 2 = (1 - ε) % 2),
      ∑ g' ∈ gapVecs k N', (N' : ℝ) * diagWeight diag g' y) := by
  classical
  have hj1 : 1 ≤ j := by omega
  have hnegL := diag_hnegL hj1 diag
  have hnegU := diag_hnegU hj1 diag
  have hk_par : k % 2 = j % 2 := by
    have hsum := wordSum_eq_two_mul_countTrue_sub (circToList diag.uL)
    rw [wordSum_circToList, circToList_length, diag.hsumL] at hsum
    omega
  set H := gapGraph hj1 diag
  obtain ⟨hedge_inj, hC_card, hH_acyc, hrootL_bij, hrootU_bij⟩ := gapGraph_forest_structure hj1 diag
  -- Enumerate the `j` components of `H` via `eComp : Fin j ≃ H.ConnectedComponent`
  have hC_fcard : Fintype.card H.ConnectedComponent = j := by rwa [← Nat.card_eq_fintype_card]
  let eComp : Fin j ≃ H.ConnectedComponent := (Fintype.equivFinOfCardEq hC_fcard).symm
  -- Unique lower root `rL t` and upper root `rU t` in component `eComp t`!
  let rL_port : Fin j → {v : Fin k // v ∈ portsFinset diag.uL} :=
    fun t => (Equiv.ofBijective _ hrootL_bij).symm (eComp t)
  let rU_port : Fin j → {v : Fin k // v ∈ portsFinset diag.uU} :=
    fun t => (Equiv.ofBijective _ hrootU_bij).symm (eComp t)
  let rL : Fin j → GapVert diag := fun t => Sum.inl ⟨(rL_port t).1, Finset.mem_union_right _ (rL_port t).2⟩
  let rU : Fin j → GapVert diag := fun t => Sum.inr ⟨(rU_port t).1, Finset.mem_union_right _ (rU_port t).2⟩
  have hrL_comp : ∀ t, H.connectedComponentMk (rL t) = eComp t :=
    fun t => (Equiv.ofBijective _ hrootL_bij).apply_symm_apply (eComp t)
  have hrU_comp : ∀ t, H.connectedComponentMk (rU t) = eComp t :=
    fun t => (Equiv.ofBijective _ hrootU_bij).apply_symm_apply (eComp t)
  -- Helper: any vertex in component `eComp t` is reachable from `rL t` in `H`, and `H` is acyclic,
  -- so there is a unique simple path `P_tree t : H.Walk (rL t) (rU t)`!
  have hreach_roots : ∀ t : Fin j, H.Reachable (rL t) (rU t) := fun t =>
    ConnectedComponent.exact ((hrL_comp t).trans (hrU_comp t).symm)
  -- For each `t : Fin j`, extract the induced tree on `eComp t` and its unique root-to-root path!
  let P_walk : (t : Fin j) → H.Walk (rL t) (rU t) := fun t => (hreach_roots t).some.toPath.1
  have hP_path : ∀ t : Fin j, (P_walk t).IsPath := fun t => (hreach_roots t).some.toPath.2
  -- Map edges `Fin k` to their tree `treeOf e : Fin j`!
  let treeOf : Fin k → Fin j := fun e =>
    eComp.symm (H.connectedComponentMk (Sum.inl ⟨regionOf hnegL e, (regionOf_spec hnegL e).1⟩))
  have htreeOf_L : ∀ e : Fin k,
      H.connectedComponentMk (Sum.inl ⟨regionOf hnegL e, (regionOf_spec hnegL e).1⟩) = eComp (treeOf e) :=
    fun e => (eComp.apply_symm_apply _).symm
  have htreeOf_U : ∀ e : Fin k,
      H.connectedComponentMk (Sum.inr ⟨regionOf hnegU e, (regionOf_spec hnegU e).1⟩) = eComp (treeOf e) := by
    intro e
    have hadj : H.Adj (Sum.inl ⟨regionOf hnegL e, (regionOf_spec hnegL e).1⟩)
        (Sum.inr ⟨regionOf hnegU e, (regionOf_spec hnegU e).1⟩) := ⟨e, rfl⟩
    rw [← ConnectedComponent.eq.mpr hadj.reachable, htreeOf_L e]
  -- Edge set `E_P t : Finset (Fin k)` of the root-to-root path `P_walk t`!
  let E_P : Fin j → Finset (Fin k) := fun t =>
    Finset.univ.filter (fun e : Fin k => gapEdge hj1 diag e ∈ (P_walk t).edges)
  have hEP_img : ∀ t : Fin j, (E_P t).image (gapEdge hj1 diag) = (P_walk t).edges.toFinset := by
    intro t; ext edge
    simp only [Finset.mem_image, E_P, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨e, he, rfl⟩; exact he
    · intro hmem
      have hedge : edge ∈ H.edgeSet := (P_walk t).edges_subset_edgeSet hmem
      induction edge using Sym2.ind with
      | _ u v =>
        obtain ⟨e, heq⟩ := hedge
        exact ⟨e, heq ▸ hmem, heq.symm⟩
  have hEP_tree : ∀ t e, e ∈ E_P t → treeOf e = t := by
    intro t e he
    have hmem : gapEdge hj1 diag e ∈ (P_walk t).edges := (Finset.mem_filter.mp he).2
    have hsupp := Walk.fst_mem_support_of_mem_edges (P_walk t) hmem
    have hreach := (P_walk t).reachable_of_mem_support hsupp (Walk.start_mem_support (P_walk t))
    have hcomp : H.connectedComponentMk (Sum.inl ⟨regionOf hnegL e, (regionOf_spec hnegL e).1⟩) =
        H.connectedComponentMk (rL t) := ConnectedComponent.eq.mpr hreach
    rw [htreeOf_L e, hrL_comp t] at hcomp
    exact eComp.injective hcomp
  have hEP_odd : ∀ t : Fin j, (E_P t).card % 2 = 1 := by
    intro t
    have hcard : (E_P t).card = (P_walk t).length := by
      rw [← Finset.card_image_of_injective (E_P t) hedge_inj, hEP_img t,
        List.toFinset_card_of_nodup (hP_path t).isTrail.edges_nodup, Walk.length_edges]
    rw [hcard]
    have hbip : ∀ u v : GapVert diag, H.Adj u v → u.isRight ≠ v.isRight := by
      intro u v ⟨e, heq⟩
      have h1 : (Sum.inl ⟨regionOf hnegL e, (regionOf_spec hnegL e).1⟩ : GapVert diag) ∈ s(u, v) := by
        rw [heq]; exact Sym2.mem_mk_left _ _
      have h2 : (Sum.inr ⟨regionOf hnegU e, (regionOf_spec hnegU e).1⟩ : GapVert diag) ∈ s(u, v) := by
        rw [heq]; exact Sym2.mem_mk_right _ _
      simp only [Sym2.mem_iff] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exfalso; have := h1.trans h2.symm; cases this
      · rw [← h1, ← h2]; simp
      · rw [← h1, ← h2]; simp
      · exfalso; have := h1.trans h2.symm; cases this
    exact (walk_length_mod_two_of_bipartite H (fun v => v.isRight) hbip (P_walk t)).mpr (by simp [rL, rU])
  -- Key Lemma: for ANY `g : Fin k → ℕ` with all ordinary region lengths even,
  -- on every tree `t`, `{e | treeOf e = t ∧ g e % 2 = 1}` is either `∅` or `E_P t`!
  have htree_dich : ∀ (g : Fin k → ℕ),
      (∀ a ∈ opensFinset diag.uL, regionLen diag.uL g a % 2 = 0) →
      (∀ a ∈ opensFinset diag.uU, regionLen diag.uU g a % 2 = 0) →
      ∀ t : Fin j,
        Finset.univ.filter (fun e : Fin k => treeOf e = t ∧ g e % 2 = 1) = ∅ ∨
        Finset.univ.filter (fun e : Fin k => treeOf e = t ∧ g e % 2 = 1) = E_P t := by
    intro g hordL hordU t
    let S_edges : Finset (Fin k) := Finset.univ.filter (fun e => treeOf e = t ∧ g e % 2 = 1)
    let S : Finset (Sym2 (GapVert diag)) := S_edges.image (gapEdge hj1 diag)
    -- Every ordinary vertex has even `edgeDeg S v`!
    have hdeg_eq_L : ∀ (v : {x // x ∈ regionReps diag.uL}),
        H.connectedComponentMk (Sum.inl v) = eComp t →
        edgeDeg S (Sum.inl v) = (Finset.univ.filter (fun e => regionOf hnegL e = v.1 ∧ g e % 2 = 1)).card := by
      intro v hv_comp
      unfold edgeDeg
      refine (Finset.card_bij (fun e _ => gapEdge hj1 diag e) ?_ ?_ ?_).symm
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        have ht_e : treeOf e = t := by
          apply eComp.injective; rw [← htreeOf_L e]
          have : (⟨regionOf hnegL e, (regionOf_spec hnegL e).1⟩ : {x // x ∈ regionReps diag.uL}) = v :=
            Subtype.ext he.1
          rw [this, hv_comp]
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_e, he.2⟩, rfl⟩, ?_⟩
        unfold gapEdge; rw [Sym2.mem_iff]; left; exact congrArg Sum.inl (Subtype.ext he.1.symm)
      · intro e₁ _ e₂ _ h; exact hedge_inj h
      · intro edge hedge
        simp only [S, S_edges, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hedge
        obtain ⟨⟨e, ⟨_, hodd⟩, rfl⟩, hmem_v⟩ := hedge
        rw [gapEdge, Sym2.mem_iff] at hmem_v
        rcases hmem_v with h1 | h2
        · injection h1 with hsub
          exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (congrArg Subtype.val hsub).symm, hodd⟩, rfl⟩
        · cases h2
    have hdeg_eq_U : ∀ (v : {x // x ∈ regionReps diag.uU}),
        H.connectedComponentMk (Sum.inr v) = eComp t →
        edgeDeg S (Sum.inr v) = (Finset.univ.filter (fun e => regionOf hnegU e = v.1 ∧ g e % 2 = 1)).card := by
      intro v hv_comp
      unfold edgeDeg
      refine (Finset.card_bij (fun e _ => gapEdge hj1 diag e) ?_ ?_ ?_).symm
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        have ht_e : treeOf e = t := by
          apply eComp.injective; rw [← htreeOf_U e]
          have : (⟨regionOf hnegU e, (regionOf_spec hnegU e).1⟩ : {x // x ∈ regionReps diag.uU}) = v :=
            Subtype.ext he.1
          rw [this, hv_comp]
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_e, he.2⟩, rfl⟩, ?_⟩
        unfold gapEdge; rw [Sym2.mem_iff]; right; exact congrArg Sum.inr (Subtype.ext he.1.symm)
      · intro e₁ _ e₂ _ h; exact hedge_inj h
      · intro edge hedge
        simp only [S, S_edges, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hedge
        obtain ⟨⟨e, ⟨_, hodd⟩, rfl⟩, hmem_v⟩ := hedge
        rw [gapEdge, Sym2.mem_iff] at hmem_v
        rcases hmem_v with h1 | h2
        · cases h1
        · injection h2 with hsub
          exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (congrArg Subtype.val hsub).symm, hodd⟩, rfl⟩
    have hdeg_zero_out : ∀ v : GapVert diag, H.connectedComponentMk v ≠ eComp t → edgeDeg S v = 0 := by
      intro v hne
      unfold edgeDeg
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro edge hedge hmem_v
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hedge
      have ht_e : treeOf e = t := (Finset.mem_filter.mp he).2.1
      rw [gapEdge, Sym2.mem_iff] at hmem_v
      rcases hmem_v with rfl | rfl
      · exact hne (by rw [htreeOf_L e, ht_e])
      · exact hne (by rw [htreeOf_U e, ht_e])
    have hord_deg : ∀ v : GapVert diag, v ≠ rL t → v ≠ rU t → edgeDeg S v % 2 = 0 := by
      intro v hneL hneU
      by_cases hcomp : H.connectedComponentMk v = eComp t
      · rcases v with ⟨v, hv⟩ | ⟨v, hv⟩
        · have hv_open : v ∈ opensFinset diag.uL := by
            rcases Finset.mem_union.mp hv with ho | hp
            · exact ho
            · exfalso
              have heq : rL_port t = ⟨v, hp⟩ :=
                (Equiv.ofBijective _ hrootL_bij).injective (by
                  change H.connectedComponentMk (rL t) = H.connectedComponentMk (Sum.inl ⟨v, Finset.mem_union_right _ hp⟩)
                  rw [hrL_comp t]; exact hcomp.symm)
              exact hneL (by dsimp only [rL]; congr 1; exact Subtype.ext (congrArg Subtype.val heq).symm)
          rw [hdeg_eq_L ⟨v, hv⟩ hcomp]
          have hst := lemma_3_2_structure (opensFinset diag.uL).card k diag.uL rfl hnegL
          have hlen_sum : regionLen diag.uL g v =
              ∑ e ∈ Finset.univ.filter (fun e => regionOf hnegL e = v), g e := by
            unfold regionLen; rw [← List.sum_toFinset _ (hst.1 v hv)]
            congr 1; ext e; simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (regionOf_eq_iff hnegL hv e).symm
          have hmod := hordL v hv_open
          rw [hlen_sum, Finset.sum_nat_mod] at hmod
          have hcnt : (Finset.univ.filter (fun e => regionOf hnegL e = v ∧ g e % 2 = 1)).card =
              ∑ e ∈ Finset.univ.filter (fun e => regionOf hnegL e = v), g e % 2 := by
            rw [← Finset.filter_filter, Finset.card_filter]
            apply Finset.sum_congr rfl; intro e _
            have := Nat.mod_lt (g e) (by decide : 0 < 2)
            by_cases h1 : g e % 2 = 1 <;> simp [h1] <;> omega
          dsimp only; omega
        · have hv_open : v ∈ opensFinset diag.uU := by
            rcases Finset.mem_union.mp hv with ho | hp
            · exact ho
            · exfalso
              have heq : rU_port t = ⟨v, hp⟩ :=
                (Equiv.ofBijective _ hrootU_bij).injective (by
                  change H.connectedComponentMk (rU t) = H.connectedComponentMk (Sum.inr ⟨v, Finset.mem_union_right _ hp⟩)
                  rw [hrU_comp t]; exact hcomp.symm)
              exact hneU (by dsimp only [rU]; congr 1; exact Subtype.ext (congrArg Subtype.val heq).symm)
          rw [hdeg_eq_U ⟨v, hv⟩ hcomp]
          have hst := lemma_3_2_structure (opensFinset diag.uU).card k diag.uU rfl hnegU
          have hlen_sum : regionLen diag.uU g v =
              ∑ e ∈ Finset.univ.filter (fun e => regionOf hnegU e = v), g e := by
            unfold regionLen; rw [← List.sum_toFinset _ (hst.1 v hv)]
            congr 1; ext e; simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (regionOf_eq_iff hnegU hv e).symm
          have hmod := hordU v hv_open
          rw [hlen_sum, Finset.sum_nat_mod] at hmod
          have hcnt : (Finset.univ.filter (fun e => regionOf hnegU e = v ∧ g e % 2 = 1)).card =
              ∑ e ∈ Finset.univ.filter (fun e => regionOf hnegU e = v), g e % 2 := by
            rw [← Finset.filter_filter, Finset.card_filter]
            apply Finset.sum_congr rfl; intro e _
            have := Nat.mod_lt (g e) (by decide : 0 < 2)
            by_cases h1 : g e % 2 = 1 <;> simp [h1] <;> omega
          dsimp only; omega
      · rw [hdeg_zero_out v hcomp]
    -- Handshaking on `H` gives `edgeDeg S (rL t) % 2 = edgeDeg S (rU t) % 2`,
    -- then apply `acyclic_no_nonempty_even_degree_subgraph` directly on `H`!
    have hS_sub : S ⊆ H.edgeFinset := by
      intro edge hedge
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hedge
      exact SimpleGraph.mem_edgeFinset.mpr ⟨e, rfl⟩
    have hnd : ∀ e ∈ S, ¬ e.IsDiag := fun e he =>
      H.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (hS_sub he))
    have hshake := sum_edgeDeg_eq_two_mul_card S hnd
    have hr_ne : rL t ≠ rU t := by intro h; cases h
    have hsum_split : ∑ v : GapVert diag, edgeDeg S v =
        edgeDeg S (rL t) + edgeDeg S (rU t) +
        ∑ v ∈ Finset.univ \ ({rL t, rU t} : Finset (GapVert diag)), edgeDeg S v := by
      have hpair : ({rL t, rU t} : Finset (GapVert diag)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_pair hr_ne, add_comm, Finset.sum_sdiff hpair]
    have hrest_even : (∑ v ∈ Finset.univ \ ({rL t, rU t} : Finset (GapVert diag)), edgeDeg S v) % 2 = 0 := by
      rw [Finset.sum_nat_mod]
      have h0 : ∑ v ∈ Finset.univ \ ({rL t, rU t} : Finset (GapVert diag)), edgeDeg S v % 2 = 0 := by
        apply Finset.sum_eq_zero; intro v hv
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hv
        push Not at hv; exact hord_deg v hv.2.1 hv.2.2
      simp [h0]
    have hr_par : edgeDeg S (rL t) % 2 = edgeDeg S (rU t) % 2 := by omega
    by_cases hpar0 : edgeDeg S (rL t) % 2 = 0
    · left
      have hS0 : S = ∅ := acyclic_no_nonempty_even_degree_subgraph H hH_acyc S hS_sub (fun v => by
        by_cases h1 : v = rL t
        · subst h1; exact hpar0
        · by_cases h2 : v = rU t
          · subst h2; omega
          · exact hord_deg v h1 h2)
      exact Finset.image_eq_empty.mp hS0
    · right
      have hEP_sub : (P_walk t).edges.toFinset ⊆ H.edgeFinset := fun edge he =>
        SimpleGraph.mem_edgeFinset.mpr ((P_walk t).edges_subset_edgeSet (List.mem_toFinset.mp he))
      have hsd_sub : symmDiff S (P_walk t).edges.toFinset ⊆ H.edgeFinset := fun e he => by
        rcases Finset.mem_symmDiff.mp he with ⟨h, _⟩ | ⟨h, _⟩
        · exact hS_sub h
        · exact hEP_sub h
      have hsd0 : symmDiff S (P_walk t).edges.toFinset = ∅ := by
        apply acyclic_no_nonempty_even_degree_subgraph H hH_acyc _ hsd_sub
        intro v
        rw [edgeDeg_symmDiff_mod_two, edgeDeg_path H (P_walk t) (hP_path t) hr_ne v]
        by_cases h1 : v = rL t
        · rw [h1]; simp; omega
        · by_cases h2 : v = rU t
          · rw [h2]; simp; omega
          · have hv_ord := hord_deg v h1 h2
            simp only [h1, h2, or_self, ite_false]
            split_ifs <;> omega
      have hS_eq : S = (P_walk t).edges.toFinset := symmDiff_eq_bot.mp hsd0
      rw [← hEP_img t] at hS_eq
      ext e
      have hiff : gapEdge hj1 diag e ∈ S_edges.image (gapEdge hj1 diag) ↔
          gapEdge hj1 diag e ∈ (E_P t).image (gapEdge hj1 diag) := by
        change gapEdge hj1 diag e ∈ S ↔ _; rw [hS_eq]
      simpa only [Finset.mem_image, hedge_inj.eq_iff, exists_eq_right] using hiff
  -- Now flatten LHS and RHS to sums over `g : Fin k → ℕ`!
  let OddVecs : Finset (Fin k → ℕ) :=
    (Fintype.piFinset (fun _ : Fin k => Finset.range (X + 1))).filter (fun g =>
      1 ≤ k + ∑ e, g e ∧ k + ∑ e, g e ≤ X ∧ (k + ∑ e, g e) % 2 = ε % 2)
  let EvenVecs : Finset (Fin k → ℕ) :=
    (Fintype.piFinset (fun _ : Fin k => Finset.range (X + 1))).filter (fun g =>
      1 ≤ k + ∑ e, g e ∧ k + ∑ e, g e ≤ X ∧ (k + ∑ e, g e) % 2 = (1 - ε) % 2)
  have hlhs_flat :
      (∑ N ∈ (Finset.Icc 1 X).filter (fun N => N % 2 = ε % 2),
        ∑ g ∈ gapVecs k N, (N : ℝ) * diagWeight diag g y) =
      ∑ g ∈ OddVecs, ((k + ∑ e, g e : ℕ) : ℝ) * diagWeight diag g y := by
    trans ∑ p ∈ ((Finset.Icc 1 X).filter (fun N => N % 2 = ε % 2)).sigma (fun N => gapVecs k N),
        (p.1 : ℝ) * diagWeight diag p.2 y
    · rw [Finset.sum_sigma]
    refine Finset.sum_nbij (fun p => p.2) ?_ ?_ ?_ ?_
    · rintro ⟨N, g⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, mem_gapVecs_iff] at hp
      simp only [OddVecs, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨fun e => ?_, by omega, by omega, by omega⟩
      have hle : g e ≤ ∑ b, g b := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
      omega
    · rintro ⟨N₁, g₁⟩ h1 ⟨N₂, g₂⟩ h2 heq
      dsimp only at heq; subst heq
      simp only [Finset.mem_coe, Finset.mem_sigma, mem_gapVecs_iff] at h1 h2
      have : N₁ = N₂ := h1.2.symm.trans h2.2
      subst this; rfl
    · intro g hg
      rw [Finset.mem_coe] at hg
      simp only [OddVecs, Finset.mem_filter] at hg
      refine ⟨⟨k + ∑ e, g e, g⟩, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, mem_gapVecs_iff]
      exact ⟨⟨⟨hg.2.1, hg.2.2.1⟩, hg.2.2.2⟩, rfl⟩
    · rintro ⟨N, g⟩ hp
      simp only [Finset.mem_sigma, mem_gapVecs_iff] at hp
      rw [hp.2]
  have hrhs_flat :
      (∑ N' ∈ (Finset.Icc 1 X).filter (fun N' => N' % 2 = (1 - ε) % 2),
        ∑ g' ∈ gapVecs k N', (N' : ℝ) * diagWeight diag g' y) =
      ∑ g' ∈ EvenVecs, ((k + ∑ e, g' e : ℕ) : ℝ) * diagWeight diag g' y := by
    trans ∑ p ∈ ((Finset.Icc 1 X).filter (fun N' => N' % 2 = (1 - ε) % 2)).sigma (fun N' => gapVecs k N'),
        (p.1 : ℝ) * diagWeight diag p.2 y
    · rw [Finset.sum_sigma]
    refine Finset.sum_nbij (fun p => p.2) ?_ ?_ ?_ ?_
    · rintro ⟨N, g⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, mem_gapVecs_iff] at hp
      simp only [EvenVecs, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨fun e => ?_, by omega, by omega, by omega⟩
      have hle : g e ≤ ∑ b, g b := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
      omega
    · rintro ⟨N₁, g₁⟩ h1 ⟨N₂, g₂⟩ h2 heq
      dsimp only at heq; subst heq
      simp only [Finset.mem_coe, Finset.mem_sigma, mem_gapVecs_iff] at h1 h2
      have : N₁ = N₂ := h1.2.symm.trans h2.2
      subst this; rfl
    · intro g hg
      rw [Finset.mem_coe] at hg
      simp only [EvenVecs, Finset.mem_filter] at hg
      refine ⟨⟨k + ∑ e, g e, g⟩, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, mem_gapVecs_iff]
      exact ⟨⟨⟨hg.2.1, hg.2.2.1⟩, hg.2.2.2⟩, rfl⟩
    · rintro ⟨N, g⟩ hp
      simp only [Finset.mem_sigma, mem_gapVecs_iff] at hp
      rw [hp.2]
  rw [hlhs_flat, hrhs_flat]
  -- Filter `OddVecs` to `GoodOdd` where all ordinary region lengths are even (others have weight 0!)
  let GoodOdd : Finset (Fin k → ℕ) := OddVecs.filter (fun g =>
    (∀ a ∈ opensFinset diag.uL, regionLen diag.uL g a % 2 = 0) ∧
    (∀ a ∈ opensFinset diag.uU, regionLen diag.uU g a % 2 = 0))
  have hgood_eq :
      ∑ g ∈ OddVecs, ((k + ∑ e, g e : ℕ) : ℝ) * diagWeight diag g y =
      ∑ g ∈ GoodOdd, ((k + ∑ e, g e : ℕ) : ℝ) * diagWeight diag g y := by
    conv_rhs => rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro g _
    split_ifs with h
    · rfl
    · apply mul_eq_zero.mpr; right
      unfold diagWeight singleLayerWeight
      by_cases hL : ∀ a ∈ opensFinset diag.uL, regionLen diag.uL g a % 2 = 0
      · have hU : ¬ ∀ a ∈ opensFinset diag.uU, regionLen diag.uU g a % 2 = 0 := fun hu => h ⟨hL, hu⟩
        rw [ite_eq_right_iff.mpr (fun hu => absurd hu hU)]; ring
      · rw [ite_eq_right_iff.mpr (fun hl => absurd hl hL)]; ring
  rw [hgood_eq]
  -- Define the active tree and reduction map on `g ∈ GoodOdd`!
  have hex_active : ∀ g ∈ GoodOdd, ∃! t_star : Fin j,
      Finset.univ.filter (fun e : Fin k => g e % 2 = 1) = E_P t_star := by
    intro g hg
    have hg1 := Finset.mem_filter.mp hg
    have hg_odd := (Finset.mem_filter.mp hg1.1).2.2.2
    have hsum_odd : (∑ e : Fin k, g e) % 2 = 1 := by omega
    exact forest_unique_active_tree hj treeOf E_P hEP_tree hEP_odd g hsum_odd
      (htree_dich g hg1.2.1 hg1.2.2)
  let red : (Fin k → ℕ) → (Fin k → ℕ) := fun g =>
    if h : g ∈ GoodOdd then
      let t_star := (hex_active g h).exists.choose
      fun e => g e - if e ∈ E_P t_star then 1 else 0
    else g
  -- Core weight-shortening + fiber property for every `g ∈ GoodOdd`!
  have hred_props : ∀ g ∈ GoodOdd,
      red g ∈ EvenVecs ∧
      (∃ t : Fin j, g = fun e => red g e + if e ∈ E_P t then 1 else 0) ∧
      ((k + ∑ e, g e : ℕ) : ℝ) * diagWeight diag g y ≤
        ((k + ∑ e, red g e : ℕ) : ℝ) * diagWeight diag (red g) y := by
    intro g hg
    have hg1 := Finset.mem_filter.mp hg
    have hordL := hg1.2.1
    have hordU := hg1.2.2
    have hodd_mem := Finset.mem_filter.mp hg1.1
    set N := k + ∑ e, g e
    have hN1 : 1 ≤ N := hodd_mem.2.1
    have hNX : N ≤ X := hodd_mem.2.2.1
    have hN_par : N % 2 = ε % 2 := hodd_mem.2.2.2
    set t_star := (hex_active g hg).exists.choose
    have hodd_eq : Finset.univ.filter (fun e : Fin k => g e % 2 = 1) = E_P t_star :=
      (hex_active g hg).exists.choose_spec
    have hred_eq : red g = fun e => g e - if e ∈ E_P t_star then 1 else 0 := by
      simp only [red, hg, dite_true]; rfl
    set g' := red g
    set d := (E_P t_star).card
    have hd_odd : d % 2 = 1 := hEP_odd t_star
    have hd1 : 1 ≤ d := by omega
    have hdk : d ≤ k := by
      calc d ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
        _ = k := Fintype.card_fin k
    have hg_ge1 : ∀ e ∈ E_P t_star, 1 ≤ g e := by
      intro e he
      have hmem : e ∈ Finset.univ.filter (fun e : Fin k => g e % 2 = 1) := by rw [hodd_eq]; exact he
      have h1 : g e % 2 = 1 := (Finset.mem_filter.mp hmem).2
      omega
    have hrec_g : g = fun e => g' e + if e ∈ E_P t_star then 1 else 0 := by
      funext e; rw [hred_eq]; dsimp only
      split_ifs with he
      · exact (Nat.sub_add_cancel (hg_ge1 e he)).symm
      · omega
    have hsum_g' : ∑ e, g' e + d = ∑ e, g e := by
      conv_rhs => rw [hrec_g]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [← Finset.card_filter]; simp [d]
    have hkN : k < N := by
      have hsum_odd : (∑ e, g e) % 2 = 1 := by omega
      have : 1 ≤ ∑ e, g e := by omega
      omega
    have hN'_eq : k + ∑ e, g' e = N - d := by omega
    have hEven_mem : g' ∈ EvenVecs := by
      simp only [EvenVecs, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨fun e => ?_, by omega, by omega, by omega⟩
      have hle : g' e ≤ g e := by rw [hred_eq]; dsimp only; omega
      have hlt : g e < X + 1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hodd_mem.1 e)
      omega
    -- Relate region lengths of `g'` and `g` to `edgeDeg (P_walk t_star).edges.toFinset`!
    have hstL := lemma_3_2_structure (opensFinset diag.uL).card k diag.uL rfl hnegL
    have hstU := lemma_3_2_structure (opensFinset diag.uU).card k diag.uU rfl hnegU
    have hdeg_L : ∀ v (hv : v ∈ regionReps diag.uL),
        regionLen diag.uL g' v + edgeDeg (P_walk t_star).edges.toFinset (Sum.inl ⟨v, hv⟩) =
        regionLen diag.uL g v := by
      intro v hv
      have hreg : ∀ f : Fin k → ℕ, regionLen diag.uL f v =
          ∑ e ∈ Finset.univ.filter (fun e => regionOf hnegL e = v), f e := by
        intro f; unfold regionLen; rw [← List.sum_toFinset _ (hstL.1 v hv)]
        congr 1; ext e; simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (regionOf_eq_iff hnegL hv e).symm
      rw [hreg g', hreg g]
      conv_rhs => rw [hrec_g]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      unfold edgeDeg
      rw [← hEP_img t_star]
      refine (Finset.card_bij (fun e _ => gapEdge hj1 diag e) ?_ ?_ ?_).symm
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ he.2, ?_⟩
        rw [gapEdge, Sym2.mem_iff]; left; exact congrArg Sum.inl (Subtype.ext he.1.symm)
      · intro a _ b _ h; exact hedge_inj h
      · intro edge hedge
        simp only [Finset.mem_filter, Finset.mem_image] at hedge
        obtain ⟨⟨e, he, rfl⟩, hmem⟩ := hedge
        rw [gapEdge, Sym2.mem_iff] at hmem
        rcases hmem with h1 | h2
        · injection h1 with hsub
          exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (congrArg Subtype.val hsub).symm⟩, he⟩, rfl⟩
        · cases h2
    have hdeg_U : ∀ v (hv : v ∈ regionReps diag.uU),
        regionLen diag.uU g' v + edgeDeg (P_walk t_star).edges.toFinset (Sum.inr ⟨v, hv⟩) =
        regionLen diag.uU g v := by
      intro v hv
      have hreg : ∀ f : Fin k → ℕ, regionLen diag.uU f v =
          ∑ e ∈ Finset.univ.filter (fun e => regionOf hnegU e = v), f e := by
        intro f; unfold regionLen; rw [← List.sum_toFinset _ (hstU.1 v hv)]
        congr 1; ext e; simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (regionOf_eq_iff hnegU hv e).symm
      rw [hreg g', hreg g]
      conv_rhs => rw [hrec_g]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      unfold edgeDeg
      rw [← hEP_img t_star]
      refine (Finset.card_bij (fun e _ => gapEdge hj1 diag e) ?_ ?_ ?_).symm
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ he.2, ?_⟩
        rw [gapEdge, Sym2.mem_iff]; right; exact congrArg Sum.inr (Subtype.ext he.1.symm)
      · intro a _ b _ h; exact hedge_inj h
      · intro edge hedge
        simp only [Finset.mem_filter, Finset.mem_image] at hedge
        obtain ⟨⟨e, he, rfl⟩, hmem⟩ := hedge
        rw [gapEdge, Sym2.mem_iff] at hmem
        rcases hmem with h1 | h2
        · cases h1
        · injection h2 with hsub
          exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (congrArg Subtype.val hsub).symm⟩, he⟩, rfl⟩
    -- Exact path degrees via `edgeDeg_path`:
    have hr_ne : rL t_star ≠ rU t_star := by intro h; cases h
    have hP_deg := edgeDeg_path H (P_walk t_star) (hP_path t_star) hr_ne
    -- Every ordinary region has even `regionLen` in `g'` as well (loses 0 or 2)!
    have hordL' : ∀ a ∈ opensFinset diag.uL, regionLen diag.uL g' a % 2 = 0 := by
      intro a ha
      have hrep : a ∈ regionReps diag.uL := Finset.mem_union_left _ ha
      have h1 := hdeg_L a hrep
      have hneL : (Sum.inl ⟨a, hrep⟩ : GapVert diag) ≠ rL t_star := by
        intro heq; injection heq with hsub
        have hpa : a = (rL_port t_star).1 := congrArg Subtype.val hsub
        exact Finset.disjoint_left.mp (disjoint_opens_ports hnegL) ha (hpa ▸ (rL_port t_star).2)
      have hneU : (Sum.inl ⟨a, hrep⟩ : GapVert diag) ≠ rU t_star := by intro h; cases h
      have hdeg_v := hP_deg (Sum.inl ⟨a, hrep⟩)
      simp only [hneL, hneU, or_self, ite_false] at hdeg_v
      have h2 := hordL a ha
      split_ifs at hdeg_v <;> omega
    have hordU' : ∀ a ∈ opensFinset diag.uU, regionLen diag.uU g' a % 2 = 0 := by
      intro a ha
      have hrep : a ∈ regionReps diag.uU := Finset.mem_union_left _ ha
      have h1 := hdeg_U a hrep
      have hneL : (Sum.inr ⟨a, hrep⟩ : GapVert diag) ≠ rL t_star := by intro h; cases h
      have hneU : (Sum.inr ⟨a, hrep⟩ : GapVert diag) ≠ rU t_star := by
        intro heq; injection heq with hsub
        have hpa : a = (rU_port t_star).1 := congrArg Subtype.val hsub
        exact Finset.disjoint_left.mp (disjoint_opens_ports hnegU) ha (hpa ▸ (rU_port t_star).2)
      have hdeg_v := hP_deg (Sum.inr ⟨a, hrep⟩)
      simp only [hneL, hneU, or_self, ite_false] at hdeg_v
      have h2 := hordU a ha
      split_ifs at hdeg_v <;> omega
    -- All `g' e` are EVEN (`g' e % 2 = 0`), so EVERY region length of `g'` is EVEN!
    have hg'_even : ∀ e : Fin k, g' e % 2 = 0 := by
      intro e
      rw [hred_eq]; dsimp only
      by_cases he : e ∈ E_P t_star
      · have hmem : e ∈ Finset.univ.filter (fun e : Fin k => g e % 2 = 1) := by rw [hodd_eq]; exact he
        have hodd : g e % 2 = 1 := (Finset.mem_filter.mp hmem).2
        simp only [he, ite_true]; omega
      · have hnot : e ∉ Finset.univ.filter (fun e : Fin k => g e % 2 = 1) := by rwa [hodd_eq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        simp only [he, ite_false]; omega
    have hreg_even' : ∀ (u : CircWord k) (v : Fin k), regionLen u g' v % 2 = 0 := by
      intro u v; unfold regionLen
      have hlist : ∀ (L : List (Fin k)), (L.map g').sum % 2 = 0 := by
        intro L; induction L with
        | nil => simp
        | cons a tl ih => simp only [List.map_cons, List.sum_cons]; have := hg'_even a; omega
      exact hlist _
    -- Active lower root `pL* := (rL_port t_star).1` and active upper root `pU* := (rU_port t_star).1`!
    set pL := (rL_port t_star).1
    set pU := (rU_port t_star).1
    have hpL_mem : pL ∈ portsFinset diag.uL := (rL_port t_star).2
    have hpU_mem : pU ∈ portsFinset diag.uU := (rU_port t_star).2
    have hlen_pL : regionLen diag.uL g pL = 2 * (regionLen diag.uL g' pL / 2) + 1 := by
      have h1 := hdeg_L pL (Finset.mem_union_right _ hpL_mem)
      have hdeg1 := hP_deg (rL t_star)
      simp only [true_or, ite_true] at hdeg1
      change regionLen diag.uL g' pL + edgeDeg (P_walk t_star).edges.toFinset (rL t_star) = regionLen diag.uL g pL at h1
      have hev := hreg_even' diag.uL pL
      omega
    have hlen_pL' : regionLen diag.uL g' pL = 2 * (regionLen diag.uL g' pL / 2) := by
      have hev := hreg_even' diag.uL pL; omega
    have hlen_pU : regionLen diag.uU g pU = 2 * (regionLen diag.uU g' pU / 2) + 1 := by
      have h1 := hdeg_U pU (Finset.mem_union_right _ hpU_mem)
      have hdeg1 := hP_deg (rU t_star)
      simp only [or_true, ite_true] at hdeg1
      change regionLen diag.uU g' pU + edgeDeg (P_walk t_star).edges.toFinset (rU t_star) = regionLen diag.uU g pU at h1
      have hev := hreg_even' diag.uU pU
      omega
    have hlen_pU' : regionLen diag.uU g' pU = 2 * (regionLen diag.uU g' pU / 2) := by
      have hev := hreg_even' diag.uU pU; omega
    -- Other roots (not `pL`, not `pU`) are NOT in `P_walk t_star` (different components!), so unchanged!
    have hother_pL : ∀ p ∈ (portsFinset diag.uL).erase pL,
        regionLen diag.uL g p = regionLen diag.uL g' p := by
      intro p hp
      have hp1 := Finset.mem_erase.mp hp
      have hrep : p ∈ regionReps diag.uL := Finset.mem_union_right _ hp1.2
      have h1 := hdeg_L p hrep
      have hnot_supp : (Sum.inl ⟨p, hrep⟩ : GapVert diag) ∉ (P_walk t_star).support := by
        intro hmem
        have hreach := (P_walk t_star).reachable_of_mem_support hmem (Walk.start_mem_support (P_walk t_star))
        have hcomp : H.connectedComponentMk (Sum.inl ⟨p, hrep⟩) = eComp t_star :=
          (ConnectedComponent.eq.mpr hreach).trans (hrL_comp t_star)
        have heq : rL_port t_star = ⟨p, hp1.2⟩ :=
          (Equiv.ofBijective _ hrootL_bij).injective (by
            change H.connectedComponentMk (rL t_star) = H.connectedComponentMk (Sum.inl ⟨p, Finset.mem_union_right _ hp1.2⟩)
            rw [hrL_comp t_star]; exact hcomp.symm)
        exact hp1.1 (congrArg Subtype.val heq.symm)
      have hneL : (Sum.inl ⟨p, hrep⟩ : GapVert diag) ≠ rL t_star :=
        fun h => hnot_supp (h.symm ▸ Walk.start_mem_support (P_walk t_star))
      have hneU : (Sum.inl ⟨p, hrep⟩ : GapVert diag) ≠ rU t_star := by intro h; cases h
      have hdeg0 := hP_deg (Sum.inl ⟨p, hrep⟩)
      simp only [hneL, hneU, or_self, ite_false, hnot_supp] at hdeg0
      omega
    have hother_pU : ∀ p ∈ (portsFinset diag.uU).erase pU,
        regionLen diag.uU g p = regionLen diag.uU g' p := by
      intro p hp
      have hp1 := Finset.mem_erase.mp hp
      have hrep : p ∈ regionReps diag.uU := Finset.mem_union_right _ hp1.2
      have h1 := hdeg_U p hrep
      have hnot_supp : (Sum.inr ⟨p, hrep⟩ : GapVert diag) ∉ (P_walk t_star).support := by
        intro hmem
        have hreach := (P_walk t_star).reachable_of_mem_support hmem (Walk.start_mem_support (P_walk t_star))
        have hcomp : H.connectedComponentMk (Sum.inr ⟨p, hrep⟩) = eComp t_star :=
          (ConnectedComponent.eq.mpr hreach).trans (hrL_comp t_star)
        have heq : rU_port t_star = ⟨p, hp1.2⟩ :=
          (Equiv.ofBijective _ hrootU_bij).injective (by
            change H.connectedComponentMk (rU t_star) = H.connectedComponentMk (Sum.inr ⟨p, Finset.mem_union_right _ hp1.2⟩)
            rw [hrU_comp t_star]; exact hcomp.symm)
        exact hp1.1 (congrArg Subtype.val heq.symm)
      have hneL : (Sum.inr ⟨p, hrep⟩ : GapVert diag) ≠ rL t_star := by intro h; cases h
      have hneU : (Sum.inr ⟨p, hrep⟩ : GapVert diag) ≠ rU t_star :=
        fun h => hnot_supp (h.symm ▸ Walk.end_mem_support (P_walk t_star))
      have hdeg0 := hP_deg (Sum.inr ⟨p, hrep⟩)
      simp only [hneL, hneU, or_self, ite_false, hnot_supp] at hdeg0
      omega
    -- Internal vertices of `P_walk t_star`: `IntV := (P_walk t_star).support.toFinset \ {rL t_star, rU t_star}`!
    let IntV : Finset (GapVert diag) := (P_walk t_star).support.toFinset \ {rL t_star, rU t_star}
    have hIntV_card : IntV.card = d - 1 := by
      have hlen_P : (P_walk t_star).length = d := by
        have h1 : (E_P t_star).card = (P_walk t_star).length := by
          rw [← Finset.card_image_of_injective (E_P t_star) hedge_inj, hEP_img t_star,
            List.toFinset_card_of_nodup (hP_path t_star).isTrail.edges_nodup, Walk.length_edges]
        exact h1.symm
      have hsupp_card : (P_walk t_star).support.toFinset.card = d + 1 := by
        rw [List.toFinset_card_of_nodup (hP_path t_star).support_nodup, Walk.length_support, hlen_P]
      have hsub : ({rL t_star, rU t_star} : Finset (GapVert diag)) ⊆ (P_walk t_star).support.toFinset := by
        intro v hv
        rw [Finset.mem_insert, Finset.mem_singleton] at hv
        rw [List.mem_toFinset]
        rcases hv with rfl | rfl
        · exact Walk.start_mem_support _
        · exact Walk.end_mem_support _
      have h2 := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_pair hr_ne, hsupp_card] at h2
      change IntV.card + 2 = d + 1 at h2
      omega
    -- Partition `IntV` into lower internal ordinary vertices `IntL` and upper internal ordinary vertices `IntU`!
    let IntL : Finset (Fin k) := (opensFinset diag.uL).filter (fun a =>
      ∃ h : a ∈ regionReps diag.uL, (Sum.inl ⟨a, h⟩ : GapVert diag) ∈ IntV)
    let IntU : Finset (Fin k) := (opensFinset diag.uU).filter (fun a =>
      ∃ h : a ∈ regionReps diag.uU, (Sum.inr ⟨a, h⟩ : GapVert diag) ∈ IntV)
    -- Every `v ∈ IntV` is ordinary (not a port)!
    have hIntV_ord : ∀ v ∈ IntV,
        (∃ (a : Fin k) (ha : a ∈ IntL) (hrep : a ∈ regionReps diag.uL), v = Sum.inl ⟨a, hrep⟩) ∨
        (∃ (a : Fin k) (ha : a ∈ IntU) (hrep : a ∈ regionReps diag.uU), v = Sum.inr ⟨a, hrep⟩) := by
      intro v hv
      have hv_sd := Finset.mem_sdiff.mp hv
      have hv_supp : v ∈ (P_walk t_star).support := List.mem_toFinset.mp hv_sd.1
      have hv_ne : v ≠ rL t_star ∧ v ≠ rU t_star := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hv_sd.2
      have hv_comp : H.connectedComponentMk v = eComp t_star :=
        (ConnectedComponent.eq.mpr ((P_walk t_star).reachable_of_mem_support hv_supp (Walk.start_mem_support (P_walk t_star)))).trans (hrL_comp t_star)
      rcases v with ⟨a, hrep⟩ | ⟨a, hrep⟩
      · left
        have ha_open : a ∈ opensFinset diag.uL := by
          rcases Finset.mem_union.mp hrep with ho | hp
          · exact ho
          · exfalso
            have heq : rL_port t_star = ⟨a, hp⟩ :=
              (Equiv.ofBijective _ hrootL_bij).injective (by
                change H.connectedComponentMk (rL t_star) = H.connectedComponentMk (Sum.inl ⟨a, Finset.mem_union_right _ hp⟩)
                rw [hrL_comp t_star]; exact hv_comp.symm)
            exact hv_ne.1 (by dsimp only [rL]; congr 1; exact Subtype.ext (congrArg Subtype.val heq).symm)
        exact ⟨a, Finset.mem_filter.mpr ⟨ha_open, hrep, hv⟩, hrep, rfl⟩
      · right
        have ha_open : a ∈ opensFinset diag.uU := by
          rcases Finset.mem_union.mp hrep with ho | hp
          · exact ho
          · exfalso
            have heq : rU_port t_star = ⟨a, hp⟩ :=
              (Equiv.ofBijective _ hrootU_bij).injective (by
                change H.connectedComponentMk (rU t_star) = H.connectedComponentMk (Sum.inr ⟨a, Finset.mem_union_right _ hp⟩)
                rw [hrU_comp t_star]; exact hv_comp.symm)
            exact hv_ne.2 (by dsimp only [rU]; congr 1; exact Subtype.ext (congrArg Subtype.val heq).symm)
        exact ⟨a, Finset.mem_filter.mpr ⟨ha_open, hrep, hv⟩, hrep, rfl⟩
    -- Degrees and half-lengths on `IntL`, `IntU`, and unchanged outside!
    have hIntL_len : ∀ a ∈ IntL,
        regionLen diag.uL g' a + 2 = regionLen diag.uL g a ∧
        1 ≤ regionLen diag.uL g a / 2 ∧
        2 * (regionLen diag.uL g a / 2) ≤ N - k ∧
        regionLen diag.uL g' a / 2 = regionLen diag.uL g a / 2 - 1 := by
      intro a ha
      obtain ⟨ha_open, hrep, hv_int⟩ := Finset.mem_filter.mp ha
      have hv_sd := Finset.mem_sdiff.mp hv_int
      have hv_supp : (Sum.inl ⟨a, hrep⟩ : GapVert diag) ∈ (P_walk t_star).support := List.mem_toFinset.mp hv_sd.1
      have hv_ne : (Sum.inl ⟨a, hrep⟩ : GapVert diag) ≠ rL t_star ∧ (Sum.inl ⟨a, hrep⟩ : GapVert diag) ≠ rU t_star := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hv_sd.2
      have hdeg2 := hP_deg (Sum.inl ⟨a, hrep⟩)
      simp only [hv_ne.1, hv_ne.2, or_self, ite_false, hv_supp, ite_true] at hdeg2
      have hsub := hdeg_L a hrep
      rw [hdeg2] at hsub
      have hev := hordL a ha_open
      have hle_tot : regionLen diag.uL g a ≤ ∑ e : Fin k, g e := by
        rw [← sum_regionLen_eq_sum_gap hnegL g]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hrep
      omega
    have hIntU_len : ∀ a ∈ IntU,
        regionLen diag.uU g' a + 2 = regionLen diag.uU g a ∧
        1 ≤ regionLen diag.uU g a / 2 ∧
        2 * (regionLen diag.uU g a / 2) ≤ N - k ∧
        regionLen diag.uU g' a / 2 = regionLen diag.uU g a / 2 - 1 := by
      intro a ha
      obtain ⟨ha_open, hrep, hv_int⟩ := Finset.mem_filter.mp ha
      have hv_sd := Finset.mem_sdiff.mp hv_int
      have hv_supp : (Sum.inr ⟨a, hrep⟩ : GapVert diag) ∈ (P_walk t_star).support := List.mem_toFinset.mp hv_sd.1
      have hv_ne : (Sum.inr ⟨a, hrep⟩ : GapVert diag) ≠ rL t_star ∧ (Sum.inr ⟨a, hrep⟩ : GapVert diag) ≠ rU t_star := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hv_sd.2
      have hdeg2 := hP_deg (Sum.inr ⟨a, hrep⟩)
      simp only [hv_ne.1, hv_ne.2, or_self, ite_false, hv_supp, ite_true] at hdeg2
      have hsub := hdeg_U a hrep
      rw [hdeg2] at hsub
      have hev := hordU a ha_open
      have hle_tot : regionLen diag.uU g a ≤ ∑ e : Fin k, g e := by
        rw [← sum_regionLen_eq_sum_gap hnegU g]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hrep
      omega
    have hOutL_eq : ∀ a ∈ opensFinset diag.uL \ IntL, regionLen diag.uL g a = regionLen diag.uL g' a := by
      intro a ha
      have ha1 := Finset.mem_sdiff.mp ha
      have hrep : a ∈ regionReps diag.uL := Finset.mem_union_left _ ha1.1
      have hnot_int : (Sum.inl ⟨a, hrep⟩ : GapVert diag) ∉ IntV :=
        fun h => ha1.2 (Finset.mem_filter.mpr ⟨ha1.1, hrep, h⟩)
      have hneL : (Sum.inl ⟨a, hrep⟩ : GapVert diag) ≠ rL t_star := by
        intro heq; injection heq with hsub
        have hval : a = (rL_port t_star).1 := congrArg Subtype.val hsub
        exact Finset.disjoint_left.mp (disjoint_opens_ports hnegL) ha1.1 (hval ▸ (rL_port t_star).2)
      have hneU : (Sum.inl ⟨a, hrep⟩ : GapVert diag) ≠ rU t_star := by intro h; cases h
      have hnot_supp : (Sum.inl ⟨a, hrep⟩ : GapVert diag) ∉ (P_walk t_star).support := by
        intro hs; apply hnot_int
        rw [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨hs, by tauto⟩
      have hdeg0 := hP_deg (Sum.inl ⟨a, hrep⟩)
      simp only [hneL, hneU, or_self, ite_false, hnot_supp] at hdeg0
      have h1 := hdeg_L a hrep; rw [hdeg0] at h1; omega
    have hOutU_eq : ∀ a ∈ opensFinset diag.uU \ IntU, regionLen diag.uU g a = regionLen diag.uU g' a := by
      intro a ha
      have ha1 := Finset.mem_sdiff.mp ha
      have hrep : a ∈ regionReps diag.uU := Finset.mem_union_left _ ha1.1
      have hnot_int : (Sum.inr ⟨a, hrep⟩ : GapVert diag) ∉ IntV :=
        fun h => ha1.2 (Finset.mem_filter.mpr ⟨ha1.1, hrep, h⟩)
      have hneL : (Sum.inr ⟨a, hrep⟩ : GapVert diag) ≠ rL t_star := by intro h; cases h
      have hneU : (Sum.inr ⟨a, hrep⟩ : GapVert diag) ≠ rU t_star := by
        intro heq; injection heq with hsub
        have hval : a = (rU_port t_star).1 := congrArg Subtype.val hsub
        exact Finset.disjoint_left.mp (disjoint_opens_ports hnegU) ha1.1 (hval ▸ (rU_port t_star).2)
      have hnot_supp : (Sum.inr ⟨a, hrep⟩ : GapVert diag) ∉ (P_walk t_star).support := by
        intro hs; apply hnot_int
        rw [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨hs, by tauto⟩
      have hdeg0 := hP_deg (Sum.inr ⟨a, hrep⟩)
      simp only [hneL, hneU, or_self, ite_false, hnot_supp] at hdeg0
      have h1 := hdeg_U a hrep; rw [hdeg0] at h1; omega
    -- Biject `IntV` with `Fin (d - 1)` to apply `Weights.weight_path_shortening_ineq`!
    have hIntV_fcard : Fintype.card {v : GapVert diag // v ∈ IntV} = d - 1 := by
      rw [Fintype.card_coe]; exact hIntV_card
    let eInt : Fin (d - 1) ≃ {v : GapVert diag // v ∈ IntV} := (Fintype.equivFinOfCardEq hIntV_fcard).symm
    let aFn : Fin (d - 1) → ℕ := fun i =>
      match (eInt i).1 with
      | Sum.inl v => regionLen diag.uL g v.1 / 2
      | Sum.inr v => regionLen diag.uU g v.1 / 2
    have haFn_props : ∀ i : Fin (d - 1), 1 ≤ aFn i ∧ 2 * aFn i ≤ N - k := by
      intro i
      rcases hIntV_ord (eInt i).1 (eInt i).2 with ⟨a, ha, hrep, heq⟩ | ⟨a, ha, hrep, heq⟩
      · have h := hIntL_len a ha
        simp only [aFn, heq]; exact ⟨h.2.1, h.2.2.1⟩
      · have h := hIntU_len a ha
        simp only [aFn, heq]; exact ⟨h.2.1, h.2.2.1⟩
    -- Identify the two products of `bWeight` over `Fin (d - 1)` with `(∏ IntL) * (∏ IntU)`!
    -- Helper: `∏ v ∈ IntV, (match v with | inl x => fL x.1 | inr x => fU x.1) = (∏ a ∈ IntL, fL a) * (∏ a ∈ IntU, fU a)`!
    have hprod_int_split : ∀ (fL fU : Fin k → ℝ),
        (∏ v ∈ IntV, match v with | Sum.inl x => fL x.1 | Sum.inr x => fU x.1) =
        (∏ a ∈ IntL, fL a) * (∏ a ∈ IntU, fU a) := by
      intro fL fU
      let VL := IntV.filter (fun v => v.isLeft)
      let VR := IntV.filter (fun v => v.isRight)
      have hdisj : Disjoint VL VR := by
        rw [Finset.disjoint_left]; intro v h1 h2
        simp only [VL, VR, Finset.mem_filter] at h1 h2
        cases v <;> simp at h1 h2
      have hun : VL ∪ VR = IntV := by
        ext v; simp only [VL, VR, Finset.mem_union, Finset.mem_filter]; cases v <;> simp
      rw [← hun, Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_nbij (fun v => match v with | Sum.inl x => x.1 | Sum.inr x => x.1) ?_ ?_ ?_ ?_
        · intro v hv
          have hv1 := Finset.mem_filter.mp hv
          rcases hIntV_ord v hv1.1 with ⟨a, ha, hrep, rfl⟩ | ⟨a, ha, hrep, rfl⟩
          · exact ha
          · simp at hv1
        · intro v₁ hv₁ v₂ hv₂ heq
          have h1 := Finset.mem_filter.mp hv₁; have h2 := Finset.mem_filter.mp hv₂
          rcases v₁ with ⟨a₁, ha₁⟩ | ⟨a₁, ha₁⟩
          · rcases v₂ with ⟨a₂, ha₂⟩ | ⟨a₂, ha₂⟩
            · dsimp only at heq; subst heq; rfl
            · simp at h2
          · simp at h1
        · intro a ha
          rw [Finset.mem_coe] at ha
          obtain ⟨_, hrep, hv_int⟩ := Finset.mem_filter.mp ha
          exact ⟨Sum.inl ⟨a, hrep⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hv_int, rfl⟩), rfl⟩
        · intro v hv
          have h1 := Finset.mem_filter.mp hv
          rcases v with ⟨a, ha⟩ | ⟨a, ha⟩
          · rfl
          · simp at h1
      · refine Finset.prod_nbij (fun v => match v with | Sum.inl x => x.1 | Sum.inr x => x.1) ?_ ?_ ?_ ?_
        · intro v hv
          have hv1 := Finset.mem_filter.mp hv
          rcases hIntV_ord v hv1.1 with ⟨a, ha, hrep, rfl⟩ | ⟨a, ha, hrep, rfl⟩
          · simp at hv1
          · exact ha
        · intro v₁ hv₁ v₂ hv₂ heq
          have h1 := Finset.mem_filter.mp hv₁; have h2 := Finset.mem_filter.mp hv₂
          rcases v₁ with ⟨a₁, ha₁⟩ | ⟨a₁, ha₁⟩
          · simp at h1
          · rcases v₂ with ⟨a₂, ha₂⟩ | ⟨a₂, ha₂⟩
            · simp at h2
            · dsimp only at heq; subst heq; rfl
        · intro a ha
          rw [Finset.mem_coe] at ha
          obtain ⟨_, hrep, hv_int⟩ := Finset.mem_filter.mp ha
          exact ⟨Sum.inr ⟨a, hrep⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hv_int, rfl⟩), rfl⟩
        · intro v hv
          have h1 := Finset.mem_filter.mp hv
          rcases v with ⟨a, ha⟩ | ⟨a, ha⟩
          · simp at h1
          · rfl
    have hprod_int_g :
        (∏ i : Fin (d - 1), bWeight (aFn i)) =
        (∏ a ∈ IntL, bWeight (regionLen diag.uL g a / 2)) *
        (∏ a ∈ IntU, bWeight (regionLen diag.uU g a / 2)) := by
      let f : GapVert diag → ℝ := fun v =>
        match v with
        | Sum.inl x => bWeight (regionLen diag.uL g x.1 / 2)
        | Sum.inr x => bWeight (regionLen diag.uU g x.1 / 2)
      have h1 : (∏ i : Fin (d - 1), bWeight (aFn i)) = ∏ i : Fin (d - 1), f (eInt i).1 := by
        apply Finset.prod_congr rfl; intro i _; dsimp only [f, aFn]; cases (eInt i).1 <;> rfl
      rw [h1, Equiv.prod_comp eInt (fun v : {v : GapVert diag // v ∈ IntV} => f v.1), Finset.prod_coe_sort IntV f]
      dsimp only [f]
      exact hprod_int_split (fun a => bWeight (regionLen diag.uL g a / 2))
        (fun a => bWeight (regionLen diag.uU g a / 2))
    have hprod_int_g' :
        (∏ i : Fin (d - 1), bWeight (aFn i - 1)) =
        (∏ a ∈ IntL, bWeight (regionLen diag.uL g' a / 2)) *
        (∏ a ∈ IntU, bWeight (regionLen diag.uU g' a / 2)) := by
      let f' : GapVert diag → ℝ := fun v =>
        match v with
        | Sum.inl x => bWeight (regionLen diag.uL g' x.1 / 2)
        | Sum.inr x => bWeight (regionLen diag.uU g' x.1 / 2)
      have hcongr : ∀ i : Fin (d - 1), bWeight (aFn i - 1) = f' (eInt i).1 := by
        intro i
        rcases hIntV_ord (eInt i).1 (eInt i).2 with ⟨a, ha, hrep, heq⟩ | ⟨a, ha, hrep, heq⟩
        · simp only [f', aFn, heq, (hIntL_len a ha).2.2.2]
        · simp only [f', aFn, heq, (hIntU_len a ha).2.2.2]
      rw [Finset.prod_congr rfl (fun i _ => hcongr i),
          Equiv.prod_comp eInt (fun v : {v : GapVert diag // v ∈ IntV} => f' v.1), Finset.prod_coe_sort IntV f']
      dsimp only [f']
      exact hprod_int_split (fun a => bWeight (regionLen diag.uL g' a / 2))
        (fun a => bWeight (regionLen diag.uU g' a / 2))
    -- Apply `Weights.weight_path_shortening_ineq`!
    set a₀ := regionLen diag.uL g' pL / 2
    set c₀ := regionLen diag.uU g' pU / 2
    have hc₀_le : 2 * c₀ + 1 ≤ N - k := by
      rw [← hlen_pU]
      have hle_tot : regionLen diag.uU g pU ≤ ∑ e : Fin k, g e := by
        rw [← sum_regionLen_eq_sum_gap hnegU g]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_union_right _ hpU_mem)
      omega
    have hineq_core := weight_path_shortening_ineq (a₀ := a₀) hd1 hdk hkN hy0 hy1 hc₀_le aFn
      (fun i => (haFn_props i).1) (fun i => (haFn_props i).2)
    -- Factor `diagWeight diag g y` and `diagWeight diag g' y` into common outside factor * path factor!
    let C_out : ℝ :=
      ((2 : ℝ)⁻¹ ^ k * y ^ (portsFinset diag.uL).card) *
      ((2 : ℝ)⁻¹ ^ k * (1 : ℝ) ^ (portsFinset diag.uU).card) *
      (∏ a ∈ opensFinset diag.uL \ IntL, bWeight (regionLen diag.uL g' a / 2)) *
      (∏ a ∈ opensFinset diag.uU \ IntU, bWeight (regionLen diag.uU g' a / 2)) *
      (∏ p ∈ (portsFinset diag.uL).erase pL, AWeight (regionLen diag.uL g' p) y) *
      (∏ p ∈ (portsFinset diag.uU).erase pU, AWeight (regionLen diag.uU g' p) 1)
    have hC_nn : 0 ≤ C_out := by
      apply mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg _ _) _) _) _) _
      · exact mul_nonneg (by positivity) (pow_nonneg hy0.le _)
      · exact mul_nonneg (by positivity) (by positivity)
      · exact Finset.prod_nonneg (fun _ _ => (bWeight_pos _).le)
      · exact Finset.prod_nonneg (fun _ _ => (bWeight_pos _).le)
      · exact Finset.prod_nonneg (fun _ _ => by
          unfold AWeight; exact mul_nonneg (by positivity)
            (Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy0.le _))))
      · exact Finset.prod_nonneg (fun _ _ => by
          unfold AWeight; exact mul_nonneg (by positivity)
            (Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (by positivity))))
    have hIntL_sub : IntL ⊆ opensFinset diag.uL := Finset.filter_subset _ _
    have hIntU_sub : IntU ⊆ opensFinset diag.uU := Finset.filter_subset _ _
    have hW_g : diagWeight diag g y =
        C_out * (AWeight (2 * a₀ + 1) y * AWeight (2 * c₀ + 1) 1 * ∏ i : Fin (d - 1), bWeight (aFn i)) := by
      unfold diagWeight singleLayerWeight
      rw [ite_eq_left_iff.mpr (fun h => absurd hordL h),
          ite_eq_left_iff.mpr (fun h => absurd hordU h)]
      rw [← Finset.prod_sdiff hIntL_sub, ← Finset.prod_sdiff hIntU_sub,
          ← Finset.mul_prod_erase (portsFinset diag.uL) _ hpL_mem,
          ← Finset.mul_prod_erase (portsFinset diag.uU) _ hpU_mem]
      have hP1 : (∏ a ∈ opensFinset diag.uL \ IntL, bWeight (regionLen diag.uL g a / 2)) =
          ∏ a ∈ opensFinset diag.uL \ IntL, bWeight (regionLen diag.uL g' a / 2) :=
        Finset.prod_congr rfl (fun a ha => by rw [hOutL_eq a ha])
      have hP2 : (∏ a ∈ opensFinset diag.uU \ IntU, bWeight (regionLen diag.uU g a / 2)) =
          ∏ a ∈ opensFinset diag.uU \ IntU, bWeight (regionLen diag.uU g' a / 2) :=
        Finset.prod_congr rfl (fun a ha => by rw [hOutU_eq a ha])
      have hP3 : (∏ p ∈ (portsFinset diag.uL).erase pL, AWeight (regionLen diag.uL g p) y) =
          ∏ p ∈ (portsFinset diag.uL).erase pL, AWeight (regionLen diag.uL g' p) y :=
        Finset.prod_congr rfl (fun p hp => by rw [hother_pL p hp])
      have hP4 : (∏ p ∈ (portsFinset diag.uU).erase pU, AWeight (regionLen diag.uU g p) 1) =
          ∏ p ∈ (portsFinset diag.uU).erase pU, AWeight (regionLen diag.uU g' p) 1 :=
        Finset.prod_congr rfl (fun p hp => by rw [hother_pU p hp])
      rw [hP1, hP2, hP3, hP4, hlen_pL, hlen_pU, hprod_int_g]
      dsimp only [C_out, a₀, c₀]; ring
    have hW_g' : diagWeight diag g' y =
        C_out * (AWeight (2 * a₀) y * AWeight (2 * c₀) 1 * ∏ i : Fin (d - 1), bWeight (aFn i - 1)) := by
      unfold diagWeight singleLayerWeight
      rw [ite_eq_left_iff.mpr (fun h => absurd hordL' h),
          ite_eq_left_iff.mpr (fun h => absurd hordU' h)]
      rw [← Finset.prod_sdiff hIntL_sub, ← Finset.prod_sdiff hIntU_sub,
          ← Finset.mul_prod_erase (portsFinset diag.uL) _ hpL_mem,
          ← Finset.mul_prod_erase (portsFinset diag.uU) _ hpU_mem]
      rw [hlen_pL', hlen_pU', hprod_int_g']
      dsimp only [C_out, a₀, c₀]; ring
    refine ⟨hEven_mem, ⟨t_star, hrec_g⟩, ?_⟩
    change (N : ℝ) * diagWeight diag g y ≤ ((k + ∑ e, g' e : ℕ) : ℝ) * diagWeight diag g' y
    rw [hN'_eq, hW_g, hW_g']
    calc (N : ℝ) * (C_out * (AWeight (2 * a₀ + 1) y * AWeight (2 * c₀ + 1) 1 * ∏ i : Fin (d - 1), bWeight (aFn i)))
        = C_out * ((N : ℝ) * (AWeight (2 * a₀ + 1) y * AWeight (2 * c₀ + 1) 1 * ∏ i : Fin (d - 1), bWeight (aFn i))) := by ring
      _ ≤ C_out * (((N - d : ℕ) : ℝ) * (AWeight (2 * a₀) y * AWeight (2 * c₀) 1 * ∏ i : Fin (d - 1), bWeight (aFn i - 1))) :=
          mul_le_mul_of_nonneg_left hineq_core hC_nn
      _ = ((N - d : ℕ) : ℝ) * (C_out * (AWeight (2 * a₀) y * AWeight (2 * c₀) 1 * ∏ i : Fin (d - 1), bWeight (aFn i - 1))) := by ring
  -- Final fiberwise aggregation over `g' ∈ EvenVecs` with `≤ j` preimages!
  calc ∑ g ∈ GoodOdd, ((k + ∑ e, g e : ℕ) : ℝ) * diagWeight diag g y
      ≤ ∑ g ∈ GoodOdd, ((k + ∑ e, red g e : ℕ) : ℝ) * diagWeight diag (red g) y :=
        Finset.sum_le_sum (fun g hg => (hred_props g hg).2.2)
    _ = ∑ g' ∈ EvenVecs, ∑ g ∈ GoodOdd.filter (fun g => red g = g'),
          ((k + ∑ e, red g e : ℕ) : ℝ) * diagWeight diag (red g) y :=
        (Finset.sum_fiberwise_of_maps_to (fun g hg => (hred_props g hg).1) _).symm
    _ = ∑ g' ∈ EvenVecs,
          ((GoodOdd.filter (fun g => red g = g')).card : ℝ) *
            (((k + ∑ e, g' e : ℕ) : ℝ) * diagWeight diag g' y) := by
        apply Finset.sum_congr rfl; intro g' _
        rw [Finset.sum_congr rfl (fun g hg => by rw [(Finset.mem_filter.mp hg).2]),
            Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ g' ∈ EvenVecs, (j : ℝ) * (((k + ∑ e, g' e : ℕ) : ℝ) * diagWeight diag g' y) := by
        apply Finset.sum_le_sum; intro g' _
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) (diagWeight_nonneg diag g' hy0.le))
        have hpre : (GoodOdd.filter (fun g => red g = g')).card ≤ j :=
          odd_path_reduction_card_preimage_le E_P g' (GoodOdd.filter (fun g => red g = g')) (fun g hg => by
            have hg1 := Finset.mem_filter.mp hg
            obtain ⟨t, ht⟩ := (hred_props g hg1.1).2.1
            exact ⟨t, by rw [← hg1.2]; exact ht⟩)
        exact_mod_cast hpre
    _ = (j : ℝ) * ∑ g' ∈ EvenVecs, ((k + ∑ e, g' e : ℕ) : ℝ) * diagWeight diag g' y := by
        rw [← Finset.mul_sum]

-- ============================================================================
-- 5. Main Theorem of Section 3: Exact Finite-Annulus Parity Inequality (`Proposition 3.1`)
-- ============================================================================

/-- **`Proposition 3.1` (Exact Finite-Annulus Parity Inequality):**
For `j ∈ {1, 2}`, `ε = (j + 1) % 2`, `X ≥ 1`, and `y ∈ (0, 1]`:
  `annulusS j ε X y ≤ (j : ℝ) * annulusS j (1 - ε) X y`. -/
theorem proposition_3_1 {j ε X : ℕ}
    (hj : j = 1 ∨ j = 2) (hε : ε < 2) (hε_par : ε = (j + 1) % 2)
    (_hX : 1 ≤ X) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    annulusS j ε X y ≤ (j : ℝ) * annulusS j (1 - ε) X y := by
  classical
  have hj1 : 1 ≤ j := by omega
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Express `j * annulusS j p X y` as `∑_{k ∈ Icc 1 X} ∑_{diag} ∑_{N ≡ p} ∑_{g ∈ gapVecs k N} N * diagWeight`!
  have hS_expand : ∀ p : ℕ,
      (j : ℝ) * annulusS j p X y =
      ∑ k ∈ Finset.Icc 1 X,
        if hk : k = 0 then 0
        else
          have : NeZero k := ⟨hk⟩
          ∑ diag : ReducedDiag j k,
            ∑ N ∈ (Finset.Icc 1 X).filter (fun N => N % 2 = p % 2),
              ∑ g ∈ gapVecs k N, (N : ℝ) * diagWeight diag g y := by
    intro p
    unfold annulusS
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hstep1 :
        ∑ N ∈ (Finset.Icc 1 X).filter (fun N => N % 2 = p % 2), (j : ℝ) * annulusF j N y =
        ∑ N ∈ (Finset.Icc 1 X).filter (fun N => N % 2 = p % 2),
          ∑ k ∈ Finset.Icc 1 X,
            if hk : k = 0 then 0
            else
              have : NeZero k := ⟨hk⟩
              ∑ diag : ReducedDiag j k, ∑ g ∈ gapVecs k N, (N : ℝ) * diagWeight diag g y := by
      apply Finset.sum_congr rfl; intro N hN
      have hN_icc := (Finset.mem_filter.mp hN).1
      have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hN_icc).1
      have hNX : N ≤ X := (Finset.mem_Icc.mp hN_icc).2
      rw [← N_mul_rootedR_eq_j_mul_annulusF hN1 y, rootedR_eq_sum_diagWeightSum hj1 hN1 y, Finset.mul_sum]
      -- Extend `∑ k ∈ Icc 1 N` to `∑ k ∈ Icc 1 X` (for `k > N`, `gapVecs k N = ∅`!)
      have hsub : Finset.Icc 1 N ⊆ Finset.Icc 1 X := Finset.Icc_subset_Icc_right hNX
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl; intro k hk
        have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        unfold diagWeightSum
        simp only [hk0, dite_false, Finset.mul_sum]
      · intro k hk hnot
        have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        have hkgt : N < k := by
          simp only [Finset.mem_Icc] at hk hnot; omega
        simp only [hk0, dite_false]
        have hemp : gapVecs k N = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro g hg; rw [mem_gapVecs_iff] at hg; omega
        simp [hemp]
    rw [hstep1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k hk
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    simp only [hk0, dite_false]
    rw [Finset.sum_comm]
  have hineq_mul : (j : ℝ) * annulusS j ε X y ≤ (j : ℝ) * ((j : ℝ) * annulusS j (1 - ε) X y) := by
    rw [hS_expand ε, hS_expand (1 - ε), Finset.mul_sum]
    apply Finset.sum_le_sum; intro k hk
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    have : NeZero k := ⟨hk0⟩
    simp only [hk0, dite_false]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro diag _
    exact diag_parity_ineq hj hε hε_par diag hy0 hy1
  exact le_of_mul_le_mul_left hineq_mul hj_pos

end InfiniteNoodle



