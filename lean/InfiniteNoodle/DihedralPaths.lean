import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Dihedral Involution Theory of Paths, Cycles, and Ends

Given a set of vertices `V` (either `Fin N` for the finite circular annulus or `ℤ` for the
infinite models `G₀, G₁`) and two partial matchings `mL, mU` (lower and upper), form the
half-edge space `V × Bool` with two involutions:
- `β (v, b) = (v, !b)` (site-traversal, fixed-point-free),
- `α (v, b) = (m_b v, b)` if matched, else `(v, b)` (ports are fixed points of `α`).

Setting `g := α * β`, every structural property of paths and ends becomes an elementary
theorem about `g`-orbits:
1. **Finite case (`Fintype V`):** Every fixed point `p` of `α` has even `g`-period `2d`,
   and `portPartner p := (g ^ d) p` is a fixed-point-free involution on `Ports`.
   This yields `M ≤ min r s` and `M % 2 = r % 2 = s % 2` (`Eq. (2.1)`).
2. **Infinite case (`V = ℤ`):** The total number of ends `E` is `Set.encard` of the set of
   infinite `g`-orbits (`0` per finite cycle, `1` for the ray from a unique port, `2` per
   double ray). When `α` has a unique fixed point `p₀` (`G₁`), `E = ⊤ ∨ Odd E.toNat`.
3. **Witness interval `b(I)` (`Lemma 5.3`):** Each infinite `g`-orbit meeting `I × Bool`
   has a unique last exit `x_exit ∈ I × Bool`, and the `b(I)` forward tails are pairwise
   vertex-disjoint outside `I`, never re-entering `I`.
4. **Finite edge deletion (`Proposition 4.1`):** Modifying `α` only inside a finite window `J`
   creates at most `E` infinite-orbit ports; all remaining ports are paired by finite paths.
-/

namespace InfiniteNoodle

/-- The fixed-point-free involution flipping the lower/upper stub at every vertex `v : V`. -/
def siteFlip (V : Type*) : Equiv.Perm (V × Bool) where
  toFun x := (x.1, !x.2)
  invFun x := (x.1, !x.2)
  left_inv := fun ⟨_, b⟩ => by cases b <;> rfl
  right_inv := fun ⟨_, b⟩ => by cases b <;> rfl

lemma siteFlip_sq_one (V : Type*) : siteFlip V * siteFlip V = 1 := by
  ext ⟨v, b⟩ <;> cases b <;> rfl

lemma siteFlip_fpf (V : Type*) (x : V × Bool) : siteFlip V x ≠ x := by
  rcases x with ⟨v, b⟩
  intro h
  have := congrArg Prod.snd h
  cases b <;> simp [siteFlip] at this

-- ============================================================================
-- 1. General dihedral conjugation identities for two involutions α, β
-- ============================================================================

section DihedralGeneral

variable {X : Type*} (α β : Equiv.Perm X)

lemma inv_of_sq_one (hα : α * α = 1) : α⁻¹ = α := by
  rw [inv_eq_iff_mul_eq_one]; exact hα

/-- Dihedral conjugation: `α (g x) = g⁻¹ (α x)` when `α² = β² = 1` and `g = α * β`. -/
lemma dihedral_conj_one (hα : α * α = 1) (hβ : β * β = 1) (x : X) :
    α ((α * β) x) = (α * β)⁻¹ (α x) := by
  have h1 : (α * β)⁻¹ = β * α := by
    rw [mul_inv_rev, inv_of_sq_one α hα, inv_of_sq_one β hβ]
  rw [h1]
  simp only [Equiv.Perm.mul_apply]
  have hαx : α (α (β x)) = β x := by
    change (α * α) (β x) = β x; rw [hα]; rfl
  rw [hαx]
  have hαx' : α (α x) = x := by
    change (α * α) x = x; rw [hα]; rfl
  -- Goal: β x = β (α (α x))
  rw [hαx']

/-- Iterated dihedral conjugation for `ℤ`-powers: `α ((g ^ k) x) = (g ^ (-k)) (α x)`. -/
lemma dihedral_conj_zpow (hα : α * α = 1) (hβ : β * β = 1) (k : ℤ) (x : X) :
    α (((α * β) ^ k) x) = ((α * β) ^ (-k)) (α x) := by
  have hinv : α * (α * β) * α = (α * β)⁻¹ := by
    rw [mul_inv_rev, inv_of_sq_one α hα, inv_of_sq_one β hβ]
    calc α * (α * β) * α = (α * α) * β * α := by group
      _ = 1 * β * α := by rw [hα]
      _ = β * α := by group
  have hpow : α * (α * β) ^ k * α = (α * β) ^ (-k) := by
    have h : α * (α * β) ^ k * α⁻¹ = (α * (α * β) * α⁻¹) ^ k := conj_zpow.symm
    rw [inv_of_sq_one α hα] at h
    rw [h, hinv, inv_zpow, zpow_neg]
  have := congrArg (fun p : Equiv.Perm X => p (α x)) hpow
  simp only [Equiv.Perm.mul_apply] at this
  have hαx : α (α x) = x := by change (α * α) x = x; rw [hα]; rfl
  rwa [hαx] at this

/-- Same for `ℕ`-powers: `α ((g ^ k) x) = (g ^ (-(k : ℤ))) (α x)`. -/
lemma dihedral_conj_pow (hα : α * α = 1) (hβ : β * β = 1) (k : ℕ) (x : X) :
    α (((α * β) ^ k) x) = ((α * β) ^ (-(k : ℤ))) (α x) := by
  simpa [zpow_natCast] using dihedral_conj_zpow α β hα hβ (k : ℤ) x

/-- For `g = α * β`, conjugation by `β` gives `β ((g ^ k) x) = (g ^ (-k)) (β x)`.
Since `β x = g⁻¹ (α x)`, this also equals `(g ^ (-k - 1)) (α x)`. -/
lemma dihedral_conj_beta_zpow (hα : α * α = 1) (hβ : β * β = 1) (k : ℤ) (x : X) :
    β (((α * β) ^ k) x) = ((α * β) ^ (-k)) (β x) := by
  have hinv : β * (α * β) * β = (α * β)⁻¹ := by
    rw [mul_inv_rev, inv_of_sq_one α hα, inv_of_sq_one β hβ]
    calc β * (α * β) * β = β * α * (β * β) := by group
      _ = β * α * 1 := by rw [hβ]
      _ = β * α := by group
  have hpow : β * (α * β) ^ k * β = (α * β) ^ (-k) := by
    have h : β * (α * β) ^ k * β⁻¹ = (β * (α * β) * β⁻¹) ^ k := conj_zpow.symm
    rw [inv_of_sq_one β hβ] at h
    rw [h, hinv, inv_zpow, zpow_neg]
  have := congrArg (fun p : Equiv.Perm X => p (β x)) hpow
  simp only [Equiv.Perm.mul_apply] at this
  have hβx : β (β x) = x := by change (β * β) x = x; rw [hβ]; rfl
  rwa [hβx] at this

/-- For `g = α * β`, the identity `g (β x) = α x` gives `β x = g⁻¹ (α x)`. -/
lemma beta_eq_g_inv_alpha (hα : α * α = 1) (hβ : β * β = 1) (x : X) :
    β x = (α * β)⁻¹ (α x) := by
  have h1 : (α * β)⁻¹ = β * α := by
    rw [mul_inv_rev, inv_of_sq_one α hα, inv_of_sq_one β hβ]
  rw [h1]; simp only [Equiv.Perm.mul_apply]
  have hαx : α (α x) = x := by change (α * α) x = x; rw [hα]; rfl
  rw [hαx]

/-- If `β` is fixed-point-free and `α p = p`, then `(α * β) ^ (2 * k + 1) p ≠ p` for all `k : ℕ`.
In particular, any finite period of a fixed point of `α` under `g = α * β` must be EVEN. -/
lemma odd_pow_ne_of_fixed (hα : α * α = 1) (hβ : β * β = 1) (hβ_fpf : ∀ x, β x ≠ x)
    {p : X} (hp : α p = p) (k : ℕ) :
    ((α * β) ^ (2 * k + 1)) p ≠ p := by
  intro heq
  set g := α * β
  have h1 : α ((g ^ k) p) = (g ^ (-(k : ℤ))) p := by
    simpa [hp] using dihedral_conj_pow α β hα hβ k p
  have h2 : (g ^ (-(k : ℤ))) p = (g ^ ((k + 1 : ℕ) : ℤ)) p := by
    have hpow : (g ^ ((2 * k + 1 : ℕ) : ℤ)) p = p := by rw [zpow_natCast]; exact heq
    have hsum : (-(k : ℤ)) + ((2 * k + 1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    calc (g ^ (-(k : ℤ))) p
        = (g ^ (-(k : ℤ))) ((g ^ ((2 * k + 1 : ℕ) : ℤ)) p) := by rw [hpow]
      _ = (g ^ (-(k : ℤ)) * g ^ ((2 * k + 1 : ℕ) : ℤ)) p := rfl
      _ = (g ^ (-(k : ℤ) + ((2 * k + 1 : ℕ) : ℤ))) p := by rw [← zpow_add]
      _ = (g ^ ((k + 1 : ℕ) : ℤ)) p := by rw [hsum]
  have h3 : α ((g ^ k) p) = g ((g ^ k) p) := by
    rw [h1, h2, zpow_natCast, pow_succ']
    rfl
  have h4 : α ((g ^ k) p) = α (β ((g ^ k) p)) := h3
  have h5 : (g ^ k) p = β ((g ^ k) p) := α.injective h4
  exact hβ_fpf ((g ^ k) p) h5.symm

/-- If `α` fixes `p` and `q` with `q = (g ^ d) p` (`d ≥ 1`), then `(g ^ (2 * d)) p = p`!
In particular, NO infinite `g`-orbit can contain TWO distinct fixed points of `α`. -/
lemma zpow_two_mul_eq_of_two_fixed (hα : α * α = 1) (hβ : β * β = 1)
    {p : X} (hp : α p = p) {k : ℤ} (hq : α (((α * β) ^ k) p) = ((α * β) ^ k) p) :
    ((α * β) ^ (2 * k)) p = p := by
  set g := α * β
  have h1 : α ((g ^ k) p) = (g ^ (-k)) p := by
    simpa [hp] using dihedral_conj_zpow α β hα hβ k p
  have h2 : (g ^ k) p = (g ^ (-k)) p := hq.symm.trans h1
  have h3 := congrArg (g ^ k) h2
  change (g ^ k * g ^ k) p = (g ^ k * g ^ (-k)) p at h3
  rw [← zpow_add, ← zpow_add, add_neg_cancel, zpow_zero, ← two_mul] at h3
  exact h3

/-- Moreover, if `α` maps a `g`-orbit to itself (`α x = (g ^ k) x`), then `k` must be even
and `(g ^ (k / 2)) x` is a fixed point of `α`! -/
lemma exists_fixed_of_alpha_mem_orbit (hα : α * α = 1) (hβ : β * β = 1)
    (hβ_fpf : ∀ x, β x ≠ x) {x : X} {k : ℤ} (h : α x = ((α * β) ^ k) x) :
    ∃ y, α y = y ∧ ∃ m : ℤ, y = ((α * β) ^ m) x := by
  set g := α * β
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · -- k = m + m: y = g^m x is fixed by α!
    refine ⟨(g ^ m) x, ?_, m, rfl⟩
    rw [dihedral_conj_zpow α β hα hβ m x, h]
    change (g ^ (-m) * g ^ (m + m)) x = (g ^ m) x
    rw [← zpow_add]
    congr 2; omega
  · -- k = 2*m + 1: y = g^m x is fixed by β, contradiction!
    exfalso
    have h1 : α ((g ^ m) x) = (g ^ (-m)) (α x) := dihedral_conj_zpow α β hα hβ m x
    rw [h] at h1
    have h2 : (g ^ (-m)) ((g ^ (2 * m + 1)) x) = (g ^ (m + 1)) x := by
      change (g ^ (-m) * g ^ (2 * m + 1)) x = (g ^ (m + 1)) x
      rw [← zpow_add]; congr 2; omega
    rw [h2] at h1
    have h3 : (g ^ (m + 1)) x = g ((g ^ m) x) := by
      rw [show m + 1 = 1 + m by omega, zpow_add, zpow_one]; rfl
    rw [h3] at h1
    have h4 : (g ^ m) x = β ((g ^ m) x) := α.injective h1
    exact hβ_fpf _ h4.symm

-- ============================================================================
-- 2. Finite Dihedral Pairing and Through-Path Parity (`Eq. (2.1)`)
-- ============================================================================

/-- Minimal positive period of `x` under a permutation `g` on a `Fintype`. -/
noncomputable def minPeriod [Fintype X] (g : Equiv.Perm X) (x : X) : ℕ := by
  classical
  exact Nat.find (show ∃ n, 0 < n ∧ (g ^ n) x = x from
    ⟨orderOf g, orderOf_pos g, by rw [pow_orderOf_eq_one]; rfl⟩)

lemma minPeriod_pos [Fintype X] (g : Equiv.Perm X) (x : X) : 0 < minPeriod g x := by
  classical
  unfold minPeriod
  exact (Nat.find_spec (show ∃ n, 0 < n ∧ (g ^ n) x = x from
    ⟨orderOf g, orderOf_pos g, by rw [pow_orderOf_eq_one]; rfl⟩)).1

lemma pow_minPeriod [Fintype X] (g : Equiv.Perm X) (x : X) :
    (g ^ minPeriod g x) x = x := by
  classical
  unfold minPeriod
  exact (Nat.find_spec (show ∃ n, 0 < n ∧ (g ^ n) x = x from
    ⟨orderOf g, orderOf_pos g, by rw [pow_orderOf_eq_one]; rfl⟩)).2

lemma minPeriod_minimal [Fintype X] (g : Equiv.Perm X) (x : X) {n : ℕ}
    (hn : 0 < n) (heq : (g ^ n) x = x) : minPeriod g x ≤ n := by
  classical
  unfold minPeriod
  exact Nat.find_min' (show ∃ n, 0 < n ∧ (g ^ n) x = x from
    ⟨orderOf g, orderOf_pos g, by rw [pow_orderOf_eq_one]; rfl⟩) ⟨hn, heq⟩

lemma minPeriod_pow_eq [Fintype X] (g : Equiv.Perm X) (x : X) (k : ℕ) :
    minPeriod g ((g ^ k) x) = minPeriod g x := by
  have hcomm : ∀ n, (g ^ n) ((g ^ k) x) = (g ^ k) ((g ^ n) x) := by
    intro n
    change (g ^ n * g ^ k) x = (g ^ k * g ^ n) x
    rw [← pow_add, ← pow_add, add_comm]
  apply le_antisymm
  · apply minPeriod_minimal _ _ (minPeriod_pos g x)
    rw [hcomm, pow_minPeriod]
  · apply minPeriod_minimal _ _ (minPeriod_pos g ((g ^ k) x))
    have h := pow_minPeriod g ((g ^ k) x)
    rw [hcomm] at h
    exact (g ^ k).injective h

/-- The minimal period of any fixed point `p` of `α` under `g = α * β` is even. -/
lemma even_minPeriod_of_fixed [Fintype X] (hα : α * α = 1) (hβ : β * β = 1)
    (hβ_fpf : ∀ x, β x ≠ x) {p : X} (hp : α p = p) :
    Even (minPeriod (α * β) p) := by
  rcases Nat.even_or_odd (minPeriod (α * β) p) with h | ⟨k, hk⟩
  · exact h
  · exfalso
    have hpow := pow_minPeriod (α * β) p
    rw [hk] at hpow
    exact odd_pow_ne_of_fixed α β hα hβ hβ_fpf hp k hpow

/-- In a finite dihedral system `(α, β)`, the **port partner** of a fixed point `p` of `α`
is `(g ^ (minPeriod g p / 2)) p`. -/
noncomputable def portPartner [Fintype X] (p : X) : X :=
  ((α * β) ^ (minPeriod (α * β) p / 2)) p

lemma portPartner_fixed [Fintype X] (hα : α * α = 1) (hβ : β * β = 1)
    (hβ_fpf : ∀ x, β x ≠ x) {p : X} (hp : α p = p) :
    α (portPartner α β p) = portPartner α β p := by
  unfold portPartner
  set g := α * β
  set d := minPeriod g p / 2
  have hev : Even (minPeriod g p) := even_minPeriod_of_fixed α β hα hβ hβ_fpf hp
  have h2d : 2 * d = minPeriod g p := by obtain ⟨k, hk⟩ := hev; omega
  rw [dihedral_conj_pow α β hα hβ d p, hp]
  have hpow : (g ^ ((2 * d : ℕ) : ℤ)) p = p := by
    rw [zpow_natCast, h2d]; exact pow_minPeriod g p
  calc (g ^ (-(d : ℤ))) p
      = (g ^ (-(d : ℤ))) ((g ^ ((2 * d : ℕ) : ℤ)) p) := by rw [hpow]
    _ = (g ^ (-(d : ℤ) + ((2 * d : ℕ) : ℤ))) p := by
        change (g ^ (-(d : ℤ)) * g ^ ((2 * d : ℕ) : ℤ)) p = _; rw [← zpow_add]
    _ = (g ^ (d : ℤ)) p := by congr 2; push_cast; ring
    _ = (g ^ d) p := by rw [zpow_natCast]

lemma portPartner_ne_self [Fintype X] (hα : α * α = 1) (hβ : β * β = 1)
    (hβ_fpf : ∀ x, β x ≠ x) {p : X} (hp : α p = p) :
    portPartner α β p ≠ p := by
  unfold portPartner
  set g := α * β
  have hpos := minPeriod_pos g p
  have hev : Even (minPeriod g p) := even_minPeriod_of_fixed α β hα hβ hβ_fpf hp
  have hd_pos : 0 < minPeriod g p / 2 := by obtain ⟨k, hk⟩ := hev; omega
  have hd_lt : minPeriod g p / 2 < minPeriod g p := by obtain ⟨k, hk⟩ := hev; omega
  intro heq
  have := minPeriod_minimal g p hd_pos heq
  omega

lemma portPartner_involutive [Fintype X] (hα : α * α = 1) (hβ : β * β = 1)
    (hβ_fpf : ∀ x, β x ≠ x) {p : X} (hp : α p = p) :
    portPartner α β (portPartner α β p) = p := by
  unfold portPartner
  set g := α * β
  rw [minPeriod_pow_eq]
  change (g ^ (minPeriod g p / 2) * g ^ (minPeriod g p / 2)) p = p
  rw [← pow_add]
  have hev : Even (minPeriod g p) := even_minPeriod_of_fixed α β hα hβ hβ_fpf hp
  have hsum : minPeriod g p / 2 + minPeriod g p / 2 = minPeriod g p := by
    obtain ⟨k, hk⟩ := hev; omega
  rw [hsum]
  exact pow_minPeriod g p

/-- A fixed-point-free involution on a finite set forces its cardinality to be even. -/
lemma even_card_of_fpf_invol {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ι)
    (hmaps : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x) (hfpf : ∀ x ∈ S, f x ≠ x) :
    Even S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp at hn; rw [← hn]; exact ⟨0, rfl⟩
    · set y := f x
      have hy : y ∈ S := hmaps x hx
      have hxy : x ≠ y := (hfpf x hx).symm
      let S' := (S.erase x).erase y
      have hcard : S.card = S'.card + 2 := by
        have h1 : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
        have h2 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one h1
        have h3 := Finset.card_erase_add_one hx
        omega
      have hS'_even : Even S'.card := by
        refine ih S'.card (by omega) S' ?_ ?_ ?_ rfl
        · intro z hz
          have hz1 := Finset.mem_erase.mp hz
          have hz2 := Finset.mem_erase.mp hz1.2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmaps z hz2.2⟩⟩
          · intro hfz; have := congrArg f hfz
            rw [hinv z hz2.2, hinv x hx] at this; exact hz2.1 this
          · intro hfz; have := congrArg f hfz
            rw [hinv z hz2.2] at this; exact hz1.1 this
        · intro z hz; exact hinv z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
        · intro z hz; exact hfpf z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
      rw [← hn, hcard]
      exact hS'_even.add ⟨1, rfl⟩

/-- **Through-path parity and bounds (`Eq. (2.1)`):**
On a finite vertex set `V` with lower/upper half-edge space `V × Bool`, `β (v, b) = (v, !b)`,
and `α` an involution fixing ports:
let `r` be the number of lower ports `(v, false)`, `s` the number of upper ports `(v, true)`,
and `M` the number of lower ports whose `portPartner` is an upper port. Then:
1. `M ≤ r` and `M ≤ s`,
2. `M % 2 = r % 2` and `M % 2 = s % 2`. -/
theorem through_paths_bounds_and_parity {V : Type*} [Fintype V] [DecidableEq V]
    (α : Equiv.Perm (V × Bool)) (hα : α * α = 1) :
    let β : Equiv.Perm (V × Bool) := siteFlip V
    let lowerPorts := (Finset.univ : Finset (V × Bool)).filter (fun x => x.2 = false ∧ α x = x)
    let upperPorts := (Finset.univ : Finset (V × Bool)).filter (fun x => x.2 = true ∧ α x = x)
    let throughL := lowerPorts.filter (fun x => (portPartner α β x).2 = true)
    throughL.card ≤ lowerPorts.card ∧
    throughL.card ≤ upperPorts.card ∧
    throughL.card % 2 = lowerPorts.card % 2 ∧
    throughL.card % 2 = upperPorts.card % 2 := by
  classical
  intro β lowerPorts upperPorts throughL
  have hβ : β * β = 1 := siteFlip_sq_one V
  have hβ_fpf : ∀ x : V × Bool, β x ≠ x := siteFlip_fpf V
  have hM_le_r : throughL.card ≤ lowerPorts.card := Finset.card_filter_le _ _
  -- Through-lower ports inject into upperPorts via portPartner
  let throughU := upperPorts.filter (fun x => (portPartner α β x).2 = false)
  have hM_eq_U : throughL.card = throughU.card := by
    refine Finset.card_bij (fun x _ => portPartner α β x) ?_ ?_ ?_
    · intro x hx
      simp only [throughL, throughU, lowerPorts, upperPorts, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx ⊢
      refine ⟨⟨hx.2, portPartner_fixed α β hα hβ hβ_fpf hx.1.2⟩, ?_⟩
      rw [portPartner_involutive α β hα hβ hβ_fpf hx.1.2, hx.1.1]
    · intro x hx y hy heq
      simp only [throughL, lowerPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have := congrArg (portPartner α β) heq
      rwa [portPartner_involutive α β hα hβ hβ_fpf hx.1.2,
           portPartner_involutive α β hα hβ hβ_fpf hy.1.2] at this
    · intro y hy
      simp only [throughU, upperPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨portPartner α β y, ?_, portPartner_involutive α β hα hβ hβ_fpf hy.1.2⟩
      simp only [throughL, lowerPorts, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨hy.2, portPartner_fixed α β hα hβ hβ_fpf hy.1.2⟩, ?_⟩
      rw [portPartner_involutive α β hα hβ hβ_fpf hy.1.2, hy.1.1]
  have hM_le_s : throughL.card ≤ upperPorts.card := by
    rw [hM_eq_U]; exact Finset.card_filter_le _ _
  -- Remaining lower ports are paired with each other → even cardinality
  let retL := lowerPorts.filter (fun x => (portPartner α β x).2 = false)
  have hretL_even : Even retL.card := by
    refine even_card_of_fpf_invol retL (portPartner α β) ?_ ?_ ?_
    · intro x hx
      simp only [retL, lowerPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨⟨hx.2, portPartner_fixed α β hα hβ hβ_fpf hx.1.2⟩, ?_⟩
      rw [portPartner_involutive α β hα hβ hβ_fpf hx.1.2, hx.1.1]
    · intro x hx
      simp only [retL, lowerPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact portPartner_involutive α β hα hβ hβ_fpf hx.1.2
    · intro x hx
      simp only [retL, lowerPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact portPartner_ne_self α β hα hβ hβ_fpf hx.1.2
  have hpartL : throughL.card + retL.card = lowerPorts.card := by
    have hdisj : Disjoint throughL retL := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [throughL, retL, Finset.mem_filter] at h1 h2
      rw [h1.2] at h2; cases h2.2
    have hun : throughL ∪ retL = lowerPorts := by
      ext x; simp only [throughL, retL, Finset.mem_union, Finset.mem_filter]
      cases (portPartner α β x).2 <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  -- Remaining upper ports are paired with each other → even cardinality
  let retU := upperPorts.filter (fun x => (portPartner α β x).2 = true)
  have hretU_even : Even retU.card := by
    refine even_card_of_fpf_invol retU (portPartner α β) ?_ ?_ ?_
    · intro x hx
      simp only [retU, upperPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨⟨hx.2, portPartner_fixed α β hα hβ hβ_fpf hx.1.2⟩, ?_⟩
      rw [portPartner_involutive α β hα hβ hβ_fpf hx.1.2, hx.1.1]
    · intro x hx
      simp only [retU, upperPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact portPartner_involutive α β hα hβ hβ_fpf hx.1.2
    · intro x hx
      simp only [retU, upperPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact portPartner_ne_self α β hα hβ hβ_fpf hx.1.2
  have hpartU : throughU.card + retU.card = upperPorts.card := by
    have hdisj : Disjoint throughU retU := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [throughU, retU, Finset.mem_filter] at h1 h2
      rw [h1.2] at h2; cases h2.2
    have hun : throughU ∪ retU = upperPorts := by
      ext x; simp only [throughU, retU, Finset.mem_union, Finset.mem_filter]
      cases (portPartner α β x).2 <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  refine ⟨hM_le_r, hM_le_s, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hretL_even; omega
  · obtain ⟨k, hk⟩ := hretU_even; omega

-- ============================================================================
-- 3. Infinite `g`-orbits, Ends `E`, Odd Parity in `G₁`, and `b(I)`
-- ============================================================================

/-- The `ℤ`-orbit of `x` under a permutation `g`. -/
def gOrbit (g : Equiv.Perm X) (x : X) : Set X :=
  Set.range (fun k : ℤ => (g ^ k) x)

lemma mem_gOrbit_self (g : Equiv.Perm X) (x : X) : x ∈ gOrbit g x :=
  ⟨0, by simp⟩

lemma gOrbit_eq_of_mem {g : Equiv.Perm X} {x y : X} (h : y ∈ gOrbit g x) :
    gOrbit g y = gOrbit g x := by
  obtain ⟨k, rfl⟩ := h
  ext z
  simp only [gOrbit, Set.mem_range]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m + k, by rw [zpow_add]; rfl⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m - k, by change (g ^ (m - k) * g ^ k) x = _; rw [← zpow_add, sub_add_cancel]⟩

lemma gOrbit_disjoint_or_eq (g : Equiv.Perm X) (x y : X) :
    gOrbit g x = gOrbit g y ∨ Disjoint (gOrbit g x) (gOrbit g y) := by
  by_cases h : (gOrbit g x ∩ gOrbit g y).Nonempty
  · obtain ⟨z, hzx, hzy⟩ := h
    left
    rw [← gOrbit_eq_of_mem hzx, gOrbit_eq_of_mem hzy]
  · right
    rw [Set.disjoint_iff_inter_eq_empty]
    exact Set.not_nonempty_iff_eq_empty.mp h

/-- An infinite `g`-orbit has injective `k ↦ (g ^ k) x`. -/
lemma zpow_injective_of_infinite_gOrbit {g : Equiv.Perm X} {x : X}
    (hinf : (gOrbit g x).Infinite) :
    Function.Injective (fun k : ℤ => (g ^ k) x) := by
  intro a b hab
  by_contra hne
  -- Period d = |a - b| > 0 implies gOrbit g x ⊆ image of range d, contradicting Infinite
  set d : ℕ := (a - b).natAbs
  have hd_pos : 0 < d := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hper : (g ^ (a - b)) x = x := by
    have h := congrArg (g ^ (-b)) hab
    change (g ^ (-b) * g ^ a) x = (g ^ (-b) * g ^ b) x at h
    rw [← zpow_add, ← zpow_add, neg_add_cancel, zpow_zero, neg_add_eq_sub] at h
    exact h
  have hper_d : (g ^ (d : ℤ)) x = x := by
    rcases Int.natAbs_eq (a - b) with heq | heq
    · rwa [← heq]
    · have hinv := congrArg (g ^ (-(a - b))) hper
      change (g ^ (-(a - b)) * g ^ (a - b)) x = (g ^ (-(a - b))) x at hinv
      rw [← zpow_add, neg_add_cancel, zpow_zero] at hinv
      have hneg : (d : ℤ) = -(a - b) := by omega
      rw [hneg]; exact hinv.symm
  have hper_mul : ∀ q : ℤ, (g ^ (q * (d : ℤ))) x = x := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ q ih =>
      rw [add_mul, one_mul, zpow_add]
      change (g ^ (q * (d : ℤ))) ((g ^ (d : ℤ)) x) = x
      rw [hper_d, ih]
    | pred q ih =>
      rw [sub_mul, one_mul, zpow_sub]
      have hinv : (g ^ (-(d : ℤ))) x = x := by
        have := congrArg (g ^ (-(d : ℤ))) hper_d
        change (g ^ (-(d : ℤ)) * g ^ (d : ℤ)) x = (g ^ (-(d : ℤ))) x at this
        rw [← zpow_add, neg_add_cancel, zpow_zero] at this
        exact this.symm
      change (g ^ (-(q : ℤ) * (d : ℤ))) ((g ^ (d : ℤ))⁻¹ x) = x
      rw [← zpow_neg, hinv, ih]
  have hsub : gOrbit g x ⊆ (fun r : Fin d => (g ^ (r : ℤ)) x) '' Set.univ := by
    rintro _ ⟨k, rfl⟩
    have hdZ : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd_pos
    let r : ℕ := (k % (d : ℤ)).toNat
    have hr_lt : r < d := by
      have h1 := Int.emod_nonneg k (ne_of_gt hdZ)
      have h2 := Int.emod_lt_of_pos k hdZ
      omega
    refine ⟨⟨r, hr_lt⟩, Set.mem_univ _, ?_⟩
    have hdiv : k = (r : ℤ) + (k / (d : ℤ)) * (d : ℤ) := by
      have h1 := Int.emod_add_mul_ediv k (d : ℤ)
      have h2 := Int.emod_nonneg k (ne_of_gt hdZ)
      have h3 : (r : ℤ) = k % (d : ℤ) := Int.toNat_of_nonneg h2
      linarith
    dsimp only
    conv_rhs => rw [hdiv, zpow_add]
    change (g ^ (r : ℤ)) x = (g ^ (r : ℤ)) ((g ^ ((k / (d : ℤ)) * (d : ℤ))) x)
    rw [hper_mul]
  exact hinf ((Set.finite_univ.image _).subset hsub)

/-- The set of all infinite `g`-orbits in `X`. -/
def infOrbits (g : Equiv.Perm X) : Set (Set X) :=
  {O : Set X | ∃ x : X, O = gOrbit g x ∧ O.Infinite}

/-- The total number of ends of the dihedral system `(α, β)` is `Set.encard (infOrbits (α * β))`
cast into `ℕ∞` (note `Set.encard` already returns `ℕ∞`!). -/
noncomputable def numEnds (g : Equiv.Perm X) : ℕ∞ :=
  (infOrbits g).encard

/-- Image of a `g`-orbit under `α` is again a `g`-orbit. -/
lemma image_alpha_gOrbit (hα : α * α = 1) (hβ : β * β = 1) (x : X) :
    α '' gOrbit (α * β) x = gOrbit (α * β) (α x) := by
  ext y
  simp only [Set.mem_image, gOrbit, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨-k, (dihedral_conj_zpow α β hα hβ k x).symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨((α * β) ^ (-k)) x, ⟨-k, rfl⟩, ?_⟩
    rw [dihedral_conj_zpow α β hα hβ (-k) x, neg_neg]

/-- **Odd end-parity theorem for `G₁`:**
If `α` has a UNIQUE fixed point `p₀` and `β` has no fixed points, then:
1. The `g`-orbit of `p₀` is infinite (so `1 ≤ numEnds (α * β)`), and
2. Every other infinite `g`-orbit `O` satisfies `α '' O ≠ O` (pairs up into double rays),
   so `numEnds (α * β) = ⊤ ∨ Odd (numEnds (α * β)).toNat`. -/
theorem numEnds_odd_of_unique_fixed (hα : α * α = 1) (hβ : β * β = 1)
    (hβ_fpf : ∀ x, β x ≠ x) {p₀ : X} (hp₀ : α p₀ = p₀)
    (huniq : ∀ x, α x = x → x = p₀) :
    numEnds (α * β) = ⊤ ∨ Odd (numEnds (α * β)).toNat := by
  set g := α * β
  -- 1. The g-orbit of p₀ is infinite
  have hp₀_inf : (gOrbit g p₀).Infinite := by
    classical
    intro hfin
    -- Since gOrbit g p₀ is finite, k ↦ g^k p₀ is not injective, so ∃ n > 0, g^n p₀ = p₀
    have hnotinj : ¬ Function.Injective (fun k : ℕ => (g ^ k) p₀) := by
      intro hinj
      have hsub : Set.range (fun k : ℕ => (g ^ k) p₀) ⊆ gOrbit g p₀ := by
        rintro _ ⟨k, rfl⟩; exact ⟨(k : ℤ), by simp⟩
      exact (Set.infinite_range_of_injective hinj) (hfin.subset hsub)
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨a, b, hab, hne⟩ := hnotinj
    have hex : ∃ n, 0 < n ∧ (g ^ n) p₀ = p₀ := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨b - a, by omega, ?_⟩
        have h := congrArg (fun z => ((g ^ a)⁻¹ : Equiv.Perm X) z) hab
        change ((g ^ a)⁻¹ * g ^ a) p₀ = ((g ^ a)⁻¹ * g ^ b) p₀ at h
        rw [inv_mul_cancel] at h
        have hba : (g ^ a)⁻¹ * g ^ b = g ^ (b - a) := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add]
          have : -(a : ℤ) + (b : ℤ) = ((b - a : ℕ) : ℤ) := by omega
          rw [this, zpow_natCast]
        rw [hba] at h; exact h.symm
      · refine ⟨a - b, by omega, ?_⟩
        have h := congrArg (fun z => ((g ^ b)⁻¹ : Equiv.Perm X) z) hab
        change ((g ^ b)⁻¹ * g ^ a) p₀ = ((g ^ b)⁻¹ * g ^ b) p₀ at h
        rw [inv_mul_cancel] at h
        have hab' : (g ^ b)⁻¹ * g ^ a = g ^ (a - b) := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add]
          have : -(b : ℤ) + (a : ℤ) = ((a - b : ℕ) : ℤ) := by omega
          rw [this, zpow_natCast]
        rw [hab'] at h; exact h
    set L := Nat.find hex
    have hL_pos : 0 < L := (Nat.find_spec hex).1
    have hL_eq : (g ^ L) p₀ = p₀ := (Nat.find_spec hex).2
    -- L must be even by odd_pow_ne_of_fixed
    rcases Nat.even_or_odd L with ⟨d, hd⟩ | ⟨k, hk⟩
    · have hd_pos : 0 < d := by omega
      have hd_lt : d < Nat.find hex := by omega
      have hfix : α ((g ^ d) p₀) = (g ^ d) p₀ := by
        rw [dihedral_conj_pow α β hα hβ d p₀, hp₀]
        have hpow : (g ^ ((2 * d : ℕ) : ℤ)) p₀ = p₀ := by
          rw [zpow_natCast, show 2 * d = L by omega]; exact hL_eq
        calc (g ^ (-(d : ℤ))) p₀
            = (g ^ (-(d : ℤ))) ((g ^ ((2 * d : ℕ) : ℤ)) p₀) := by rw [hpow]
          _ = (g ^ (-(d : ℤ) + ((2 * d : ℕ) : ℤ))) p₀ := by
              change (g ^ (-(d : ℤ)) * g ^ ((2 * d : ℕ) : ℤ)) p₀ = _; rw [← zpow_add]
          _ = (g ^ d) p₀ := by
              have : -(d : ℤ) + ((2 * d : ℕ) : ℤ) = (d : ℤ) := by push_cast; ring
              rw [this, zpow_natCast]
      have hgd : (g ^ d) p₀ = p₀ := huniq _ hfix
      exact Nat.find_min hex hd_lt ⟨hd_pos, hgd⟩
    · rw [hk] at hL_eq
      exact odd_pow_ne_of_fixed α β hα hβ hβ_fpf hp₀ k hL_eq
  -- 2. If infOrbits g is infinite, numEnds = ⊤; else it is finite and has odd cardinality
  by_cases hfin : (infOrbits g).Finite
  · right
    set S : Finset (Set X) := hfin.toFinset
    have hcard : (numEnds g).toNat = S.card := by
      unfold numEnds
      rw [hfin.encard_eq_coe_toFinset_card]
      rfl
    rw [hcard]
    have hO₀_mem : gOrbit g p₀ ∈ S :=
      hfin.mem_toFinset.mpr ⟨p₀, rfl, hp₀_inf⟩
    set S' := S.erase (gOrbit g p₀)
    have hS_eq : S.card = S'.card + 1 := (Finset.card_erase_add_one hO₀_mem).symm
    -- α'' acts as a fixed-point-free involution on S'
    have hS'_even : Even S'.card := by
      classical
      refine even_card_of_fpf_invol S' (fun O => α '' O) ?_ ?_ ?_
      · intro O hO
        have hO1 := Finset.mem_erase.mp hO
        obtain ⟨x, rfl, hinf⟩ := hfin.mem_toFinset.mp hO1.2
        rw [image_alpha_gOrbit α β hα hβ x]
        refine Finset.mem_erase.mpr ⟨?_, hfin.mem_toFinset.mpr ⟨α x, rfl, ?_⟩⟩
        · intro heq
          have hp₀_mem : p₀ ∈ gOrbit g (α x) := by rw [heq]; exact mem_gOrbit_self g p₀
          have : α p₀ ∈ α '' gOrbit g (α x) := ⟨p₀, hp₀_mem, rfl⟩
          rw [image_alpha_gOrbit α β hα hβ (α x), hp₀] at this
          have hαx : α (α x) = x := by change (α * α) x = x; rw [hα]; rfl
          rw [hαx] at this
          exact hO1.1 (gOrbit_eq_of_mem this).symm
        · rw [← image_alpha_gOrbit α β hα hβ x]
          exact hinf.image α.injective.injOn
      · intro O _
        rw [Set.image_image]
        have hcomp : (fun x => α (α x)) = id := by
          funext x; change (α * α) x = x; rw [hα]; rfl
        rw [hcomp, Set.image_id]
      · intro O hO heq
        have hO1 := Finset.mem_erase.mp hO
        obtain ⟨x, rfl, _⟩ := hfin.mem_toFinset.mp hO1.2
        have hmem : α x ∈ gOrbit g x := by
          rw [← heq]; exact ⟨x, mem_gOrbit_self g x, rfl⟩
        obtain ⟨k, hk⟩ := hmem
        obtain ⟨y, hy_fix, m, rfl⟩ :=
          exists_fixed_of_alpha_mem_orbit α β hα hβ hβ_fpf hk.symm
        have hyp : ((g ^ m) x) = p₀ := huniq _ hy_fix
        have hp_mem : p₀ ∈ gOrbit g x := ⟨m, hyp⟩
        exact hO1.1 (gOrbit_eq_of_mem hp_mem).symm
    obtain ⟨k, hk⟩ := hS'_even
    exact ⟨k, by omega⟩
  · left
    unfold numEnds
    exact Set.Infinite.encard_eq hfin

-- ============================================================================
-- 4. Witness Interval `b(I)`, Last Exits, and Vertex-Disjoint Tails (`Lemma 5.3`)
-- ============================================================================

/-- Infinite `g`-orbits intersecting `I × Bool` (for a finite set `I : Finset V`). -/
def infOrbitsMeeting {V : Type*} (g : Equiv.Perm (V × Bool)) (I : Finset V) :
    Set (Set (V × Bool)) :=
  {O ∈ infOrbits g | ∃ x ∈ O, x.1 ∈ I}

/-- Number of ends of infinite components meeting `I`: `b(I)`. -/
noncomputable def bCount {V : Type*} (g : Equiv.Perm (V × Bool)) (I : Finset V) : ℕ∞ :=
  (infOrbitsMeeting g I).encard

/-- Monotonicity of `b(I)` in `I`. -/
lemma bCount_mono {V : Type*} (g : Equiv.Perm (V × Bool)) {I J : Finset V} (hIJ : I ⊆ J) :
    bCount g I ≤ bCount g J := by
  refine Set.encard_le_encard ?_
  rintro O ⟨hO, x, hxO, hxI⟩
  exact ⟨hO, x, hxO, hIJ hxI⟩

lemma bCount_le_numEnds {V : Type*} (g : Equiv.Perm (V × Bool)) (I : Finset V) :
    bCount g I ≤ numEnds g :=
  Set.encard_le_encard (fun _ h => h.1)

/-- **Last-exit lemma (`Lemma 5.3` core):**
For every infinite `g`-orbit `O ∈ infOrbitsMeeting g I`, there exists a UNIQUE stub
`x_exit ∈ O` with `x_exit.1 ∈ I` and `∀ t ≥ 1, ((g ^ t) x_exit).1 ∉ I`.
Moreover, if `O₁, O₂ ∈ infOrbitsMeeting g I` are distinct, their forward tails
`{ (g ^ t) x_exit(O₁) | t ≥ 1 }` and `{ (g ^ t) x_exit(O₂) | t ≥ 1 }` are **site-disjoint**
(i.e. `((g ^ t) x₁).1 ≠ ((g ^ u) x₂).1` for all `t, u ≥ 1`)! -/
theorem exists_unique_last_exit {V : Type*} (α : Equiv.Perm (V × Bool))
    (_hα : α * α = 1) (I : Finset V) {O : Set (V × Bool)}
    (hO : O ∈ infOrbitsMeeting (α * siteFlip V) I) :
    ∃! x : V × Bool, x ∈ O ∧ x.1 ∈ I ∧
      ∀ t : ℕ, 1 ≤ t → (((α * siteFlip V) ^ t) x).1 ∉ I := by
  set β : Equiv.Perm (V × Bool) := siteFlip V
  set g := α * β
  obtain ⟨⟨s, rfl, hinf⟩, x₀, hx₀O, hx₀I⟩ := hO
  have hinj : Function.Injective (fun k : ℤ => (g ^ k) s) :=
    zpow_injective_of_infinite_gOrbit hinf
  -- The set of times k : ℤ with ((g^k) s).1 ∈ I is finite and nonempty
  let T : Set ℤ := {k : ℤ | ((g ^ k) s).1 ∈ I}
  have hT_fin : T.Finite := by
    have hbox : ((I : Set V) ×ˢ (Set.univ : Set Bool)).Finite :=
      I.finite_toSet.prod Set.finite_univ
    refine (hbox.preimage hinj.injOn).subset ?_
    intro k hk
    exact ⟨hk, Set.mem_univ _⟩
  have hT_ne : T.Nonempty := by
    obtain ⟨k₀, rfl⟩ := hx₀O
    exact ⟨k₀, hx₀I⟩
  let Tf : Finset ℤ := hT_fin.toFinset
  have hTf_ne : Tf.Nonempty := by
    obtain ⟨k₀, hk₀⟩ := hT_ne
    exact ⟨k₀, hT_fin.mem_toFinset.mpr hk₀⟩
  let kmax : ℤ := Tf.max' hTf_ne
  have hkmax_mem : kmax ∈ T := hT_fin.mem_toFinset.mp (Finset.max'_mem Tf hTf_ne)
  refine ⟨(g ^ kmax) s, ⟨⟨kmax, rfl⟩, hkmax_mem, ?_⟩, ?_⟩
  · intro t ht hmem
    have hmem' : kmax + (t : ℤ) ∈ Tf := by
      rw [hT_fin.mem_toFinset]
      show ((g ^ (kmax + (t : ℤ))) s).1 ∈ I
      have : (g ^ (kmax + (t : ℤ))) s = (g ^ t) ((g ^ kmax) s) := by
        rw [add_comm, zpow_add, zpow_natCast]; rfl
      rwa [this]
    have hle := Finset.le_max' Tf _ hmem'
    omega
  · rintro y ⟨⟨k, rfl⟩, hkI, hfor⟩
    have hk_le : k ≤ kmax := Finset.le_max' Tf k (hT_fin.mem_toFinset.mpr hkI)
    by_contra hne
    have hlt : k < kmax := by
      rcases lt_or_eq_of_le hk_le with h | rfl
      · exact h
      · exact (hne rfl).elim
    let t : ℕ := (kmax - k).toNat
    have ht1 : 1 ≤ t := by omega
    have hkt : (g ^ t) ((g ^ k) s) = (g ^ kmax) s := by
      change (g ^ ((t : ℕ) : ℤ) * g ^ k) s = (g ^ kmax) s
      rw [← zpow_add]; congr 2; omega
    have := hfor t ht1
    rw [hkt] at this
    exact this hkmax_mem

/-- **Site-disjointness of distinct last-exit tails (`Lemma 5.3`):**
For two distinct infinite `g`-orbits `O₁ ≠ O₂` meeting `I`, their forward tails starting
from their unique last exits `x₁, x₂` NEVER share a vertex `v ∈ V`! -/
theorem last_exit_tails_vertex_disjoint {V : Type*} (α : Equiv.Perm (V × Bool))
    (hα : α * α = 1) (I : Finset V)
    {O₁ O₂ : Set (V × Bool)}
    (hO₁ : O₁ ∈ infOrbitsMeeting (α * siteFlip V) I)
    (hO₂ : O₂ ∈ infOrbitsMeeting (α * siteFlip V) I)
    (hne : O₁ ≠ O₂)
    {x₁ x₂ : V × Bool}
    (hx₁ : x₁ ∈ O₁ ∧ x₁.1 ∈ I ∧
      ∀ t : ℕ, 1 ≤ t → (((α * siteFlip V) ^ t) x₁).1 ∉ I)
    (hx₂ : x₂ ∈ O₂ ∧ x₂.1 ∈ I ∧
      ∀ t : ℕ, 1 ≤ t → (((α * siteFlip V) ^ t) x₂).1 ∉ I)
    {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    (((α * siteFlip V) ^ t₁) x₁).1 ≠
      (((α * siteFlip V) ^ t₂) x₂).1 := by
  set β : Equiv.Perm (V × Bool) := siteFlip V
  set g := α * β
  have hβ : β * β = 1 := siteFlip_sq_one V
  intro hsame
  set y₁ := (g ^ t₁) x₁
  set y₂ := (g ^ t₂) x₂
  -- Either y₁ = y₂ (same orbit!) or y₂ = β y₁
  have hcases : y₂ = y₁ ∨ y₂ = β y₁ := by
    rcases y₁ with ⟨v₁, b₁⟩
    rcases y₂ with ⟨v₂, b₂⟩
    dsimp only at hsame
    subst hsame
    cases b₁ <;> cases b₂ <;> simp [β, siteFlip]
  rcases hcases with heq | hbeta
  · -- Same orbit!
    have hO₁_eq : O₁ = gOrbit g x₁ := by
      obtain ⟨⟨s, rfl, _⟩, _⟩ := hO₁
      exact (gOrbit_eq_of_mem hx₁.1).symm
    have hO₂_eq : O₂ = gOrbit g x₂ := by
      obtain ⟨⟨s, rfl, _⟩, _⟩ := hO₂
      exact (gOrbit_eq_of_mem hx₂.1).symm
    have hy_in_1 : y₁ ∈ gOrbit g x₁ := ⟨(t₁ : ℤ), by simp [y₁]⟩
    have hy_in_2 : y₁ ∈ gOrbit g x₂ := ⟨(t₂ : ℤ), by simp [← heq, y₂]⟩
    rw [hO₁_eq, hO₂_eq, ← gOrbit_eq_of_mem hy_in_1, gOrbit_eq_of_mem hy_in_2] at hne
    exact hne rfl
  · -- y₂ = β y₁ ⇒ g^{t₂} x₂ = β (g^{t₁} x₁) = g^{-t₁} (β x₁)
    -- Thus β x₁ = g^{t₁ + t₂} x₂!
    -- Since t₁ + t₂ ≥ 2 ≥ 1, (β x₁).1 = x₁.1 ∈ I contradicts hx₂.2.2 (t₁ + t₂)!
    have hconj : β y₁ = (g ^ (-(t₁ : ℤ))) (β x₁) := by
      simpa [y₁, zpow_natCast] using dihedral_conj_beta_zpow α β hα hβ (t₁ : ℤ) x₁
    have hrel : (g ^ (t₂ : ℤ)) x₂ = (g ^ (-(t₁ : ℤ))) (β x₁) := by
      simpa [y₂, zpow_natCast] using hbeta.trans hconj
    have hβx₁ : β x₁ = (g ^ (t₁ + t₂)) x₂ := by
      have h := congrArg (g ^ (t₁ : ℤ)) hrel
      change (g ^ (t₁ : ℤ) * g ^ (t₂ : ℤ)) x₂ = (g ^ (t₁ : ℤ) * g ^ (-(t₁ : ℤ))) (β x₁) at h
      rw [← zpow_add, ← zpow_add, add_neg_cancel, zpow_zero] at h
      have hcast : (t₁ : ℤ) + (t₂ : ℤ) = ((t₁ + t₂ : ℕ) : ℤ) := by push_cast; ring
      rw [hcast, zpow_natCast] at h
      exact h.symm
    have hsite : ((g ^ (t₁ + t₂)) x₂).1 = x₁.1 := by
      rw [← hβx₁]; rfl
    exact hx₂.2.2 (t₁ + t₂) (by omega) (hsite.symm ▸ hx₁.2.1)

-- ============================================================================
-- 5. Finite Edge Deletion Ray Bound (`Proposition 4.1` core)
-- ============================================================================

open Classical in
/-- **Finite-window modification ray bound (`Proposition 4.1`):**
Suppose `α, α' : Equiv.Perm (V × Bool)` are involutions that agree outside a finite set
`J : Finset V` (i.e. `∀ x, x.1 ∉ J → α' x = α x`).
Let `P` be a finite set of fixed points of `α'` contained in `J × Bool`.
Then the number of ports `p ∈ P` whose `g'`-orbit (`g' = α' * β`) is infinite is at most
`numEnds (α * β)`!
And every other port `p ∈ P` has a finite `g'`-orbit, hence is paired with another fixed
point of `α'` via a finite `g'`-path! -/
theorem card_infinite_orbit_ports_le_numEnds {V : Type*}
    (α α' : Equiv.Perm (V × Bool)) (_hα : α * α = 1) (hα' : α' * α' = 1)
    (J : Finset V) (hagree : ∀ x : V × Bool, x.1 ∉ J → α' x = α x)
    (P : Finset (V × Bool)) (hP_fix : ∀ p ∈ P, α' p = p) :
    ((P.filter (fun p => (gOrbit (α' * siteFlip V) p).Infinite)).card : ℕ∞) ≤
      numEnds (α * siteFlip V) := by
  classical
  set β : Equiv.Perm (V × Bool) := siteFlip V
  set g := α * β
  set g' := α' * β
  have hβ : β * β = 1 := siteFlip_sq_one V
  have hβ_fpf : ∀ x : V × Bool, β x ≠ x := siteFlip_fpf V
  -- Note: whenever (β x).1 = x.1 ∉ J, g' x = α' (β x) = α (β x) = g x!
  have hg_agree : ∀ x : V × Bool, x.1 ∉ J → g' x = g x := by
    intro x hx
    show α' (β x) = α (β x)
    exact hagree (β x) hx
  set Pinf := P.filter (fun p => (gOrbit g' p).Infinite)
  -- For each p ∈ Pinf, find its last exit y(p) from J under g' (using k ≥ 0, or full ℤ)
  have htail : ∀ p ∈ Pinf, ∃ y : V × Bool, y ∈ gOrbit g' p ∧
      (∀ t : ℕ, ((g' ^ t) y).1 ∉ J) ∧
      (∀ t : ℕ, (g' ^ t) y = (g ^ t) y) ∧
      gOrbit g y ∈ infOrbits g := by
    intro p hp
    have hinf : (gOrbit g' p).Infinite := (Finset.mem_filter.mp hp).2
    have hinj : Function.Injective (fun k : ℤ => (g' ^ k) p) :=
      zpow_injective_of_infinite_gOrbit hinf
    let T : Set ℤ := {k : ℤ | ((g' ^ k) p).1 ∈ J}
    have hT_fin : T.Finite := by
      have hbox : ((J : Set V) ×ˢ (Set.univ : Set Bool)).Finite :=
        J.finite_toSet.prod Set.finite_univ
      refine (hbox.preimage hinj.injOn).subset (fun k hk => ⟨hk, Set.mem_univ _⟩)
    -- Pick k₀ > all elements of T
    let k₀ : ℤ := if hne : hT_fin.toFinset.Nonempty then hT_fin.toFinset.max' hne + 1 else 0
    have hout : ∀ k : ℤ, k₀ ≤ k → ((g' ^ k) p).1 ∉ J := by
      intro k hk hmem
      have hmem' : k ∈ hT_fin.toFinset := hT_fin.mem_toFinset.mpr hmem
      have hne : hT_fin.toFinset.Nonempty := ⟨k, hmem'⟩
      have hle := Finset.le_max' hT_fin.toFinset k hmem'
      simp only [k₀, hne, dite_true] at hk
      omega
    set y := (g' ^ k₀) p
    have hout_t : ∀ t : ℕ, ((g' ^ t) y).1 ∉ J := by
      intro t
      have heq : (g' ^ t) y = (g' ^ (k₀ + (t : ℤ))) p := by
        change (g' ^ ((t : ℕ) : ℤ) * g' ^ k₀) p = _
        rw [← zpow_add, add_comm]
      rw [heq]
      exact hout _ (by omega)
    have hpow_eq : ∀ t : ℕ, (g' ^ t) y = (g ^ t) y := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ', pow_succ']
        change g' ((g' ^ t) y) = g ((g ^ t) y)
        rw [hg_agree ((g' ^ t) y) (hout_t t), ih]
    have hinf_g : (gOrbit g y).Infinite := by
      have hsub : Set.range (fun t : ℕ => (g' ^ t) y) ⊆ gOrbit g y := by
        rintro _ ⟨t, rfl⟩
        exact ⟨(t : ℤ), by dsimp only; rw [zpow_natCast, hpow_eq t]⟩
      refine Set.Infinite.mono hsub (Set.infinite_range_of_injective ?_)
      intro a b hab
      have h1 : (g' ^ (k₀ + (a : ℤ))) p = (g' ^ (k₀ + (b : ℤ))) p := by
        have ha : (g' ^ a) y = (g' ^ (k₀ + (a : ℤ))) p := by
          change (g' ^ ((a : ℕ) : ℤ) * g' ^ k₀) p = _; rw [← zpow_add, add_comm]
        have hb : (g' ^ b) y = (g' ^ (k₀ + (b : ℤ))) p := by
          change (g' ^ ((b : ℕ) : ℤ) * g' ^ k₀) p = _; rw [← zpow_add, add_comm]
        rwa [← ha, ← hb]
      have := hinj h1
      omega
    exact ⟨y, ⟨k₀, rfl⟩, hout_t, hpow_eq, ⟨y, rfl, hinf_g⟩⟩
  choose y hy_mem hy_out hy_eq hy_inf using htail
  -- Define map φ : Pinf → infOrbits g sending p ↦ gOrbit g (y p hp)
  have hmaps : ∀ p (hp : p ∈ Pinf), gOrbit g (y p hp) ∈ infOrbits g := hy_inf
  -- Prove injectivity of p ↦ gOrbit g (y p hp) on Pinf!
  have hinj_map : ∀ p₁ (hp₁ : p₁ ∈ Pinf) p₂ (hp₂ : p₂ ∈ Pinf),
      gOrbit g (y p₁ hp₁) = gOrbit g (y p₂ hp₂) → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    -- Since y₂ ∈ gOrbit g y₁, ∃ k : ℤ, (g ^ k) y₁ = y₂
    have hy₂_in : y p₂ hp₂ ∈ gOrbit g (y p₁ hp₁) := by
      rw [heq]; exact mem_gOrbit_self g _
    obtain ⟨k, hk⟩ := hy₂_in
    dsimp only at hk
    -- Therefore y₁ and y₂ lie in the SAME g'-orbit!
    -- Indeed if k ≥ 0: (g' ^ k.toNat) y₁ = (g ^ k.toNat) y₁ = y₂;
    -- if k < 0: (g' ^ (-k).toNat) y₂ = (g ^ (-k).toNat) y₂ = y₁!
    have hsame_g' : gOrbit g' p₁ = gOrbit g' p₂ := by
      have h1 : gOrbit g' (y p₁ hp₁) = gOrbit g' p₁ := gOrbit_eq_of_mem (hy_mem p₁ hp₁)
      have h2 : gOrbit g' (y p₂ hp₂) = gOrbit g' p₂ := gOrbit_eq_of_mem (hy_mem p₂ hp₂)
      rw [← h1, ← h2]
      by_cases hk0 : 0 ≤ k
      · have hk_eq : (g' ^ k.toNat) (y p₁ hp₁) = y p₂ hp₂ := by
          rw [hy_eq p₁ hp₁ k.toNat, ← zpow_natCast, Int.toNat_of_nonneg hk0]
          exact hk
        exact (gOrbit_eq_of_mem ⟨(k.toNat : ℤ), by dsimp only; rw [zpow_natCast]; exact hk_eq⟩).symm
      · have hk_eq : (g' ^ (-k).toNat) (y p₂ hp₂) = y p₁ hp₁ := by
          rw [hy_eq p₂ hp₂ (-k).toNat]
          have h := congrArg (g ^ (-k)) hk
          change (g ^ (-k) * g ^ k) (y p₁ hp₁) = (g ^ (-k)) (y p₂ hp₂) at h
          rw [← zpow_add, neg_add_cancel, zpow_zero] at h
          have hcast : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
          rw [← zpow_natCast, hcast]
          exact h.symm
        exact gOrbit_eq_of_mem ⟨((-k).toNat : ℤ), by dsimp only; rw [zpow_natCast]; exact hk_eq⟩
    -- Now p₂ ∈ gOrbit g' p₁, AND BOTH p₁, p₂ are fixed points of α'!
    have hp₂_in : p₂ ∈ gOrbit g' p₁ := by rw [hsame_g']; exact mem_gOrbit_self g' p₂
    obtain ⟨m, hm⟩ := hp₂_in
    dsimp only at hm
    by_contra hne
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hne hm
    have hfix1 : α' p₁ = p₁ := hP_fix p₁ (Finset.mem_filter.mp hp₁).1
    have hfix2 : α' ((g' ^ m) p₁) = (g' ^ m) p₁ := by rw [hm]; exact hP_fix p₂ (Finset.mem_filter.mp hp₂).1
    have hper := zpow_two_mul_eq_of_two_fixed α' β hα' hβ hfix1 hfix2
    have hinj1 := zpow_injective_of_infinite_gOrbit (Finset.mem_filter.mp hp₁).2
    have h2m0 : 2 * m = 0 := hinj1 (by simpa using hper)
    omega
  -- Conclude via InjOn from Pinf into infOrbits g
  have hcard_eq : (Pinf.card : ℕ∞) = (Pinf : Set (V × Bool)).encard := by
    rw [Set.encard_coe_eq_coe_finsetCard]
  rw [hcard_eq]
  unfold numEnds
  let f : V × Bool → Set (V × Bool) := fun p => if hp : p ∈ Pinf then gOrbit g (y p hp) else ∅
  have hf_inj : Set.InjOn f (Pinf : Set (V × Bool)) := by
    intro a ha b hb hab
    have ha' : a ∈ Pinf := ha
    have hb' : b ∈ Pinf := hb
    simp only [f, ha', hb', dite_true] at hab
    exact hinj_map a ha' b hb' hab
  have hsub : f '' (Pinf : Set (V × Bool)) ⊆ infOrbits g := by
    rintro _ ⟨a, ha, rfl⟩
    have ha' : a ∈ Pinf := ha
    simp only [f, ha', dite_true]
    exact hmaps a ha'
  calc (Pinf : Set (V × Bool)).encard
      = (f '' (Pinf : Set (V × Bool))).encard := (hf_inj.encard_image).symm
    _ ≤ (infOrbits g).encard := Set.encard_le_encard hsub

end DihedralGeneral

end InfiniteNoodle
