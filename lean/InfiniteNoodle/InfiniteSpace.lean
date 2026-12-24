import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.ENat.Basic
import Mathlib.Tactic
import InfiniteNoodle.Asymptotics
import InfiniteNoodle.DihedralPaths
import InfiniteNoodle.RegionExpansion

/-!
# Infinite Noodle Probability Space, 1D SRW Recurrence, Geometric Excursions, and `Lemma 5.2`

This module formalizes the following results with zero `sorry`.
1. The infinite fair-coin product probability space `NoodleSpace := (ℤ × Bool) → Bool`
   with `noodleMeasure := fairProd (ℤ × Bool)` via Mathlib's `Measure.infinitePi`,
   together with coordinate-splitting independence, injective reindexing invariance,
   and sign-flip invariance.
2. Elementary 1D simple random walk recurrence on `ℕ → Bool` (`fairProd ℕ hitAll = 1`)
   from `prob_isDyck_eq_bWeight` and `Asymptotics.hasSum_catalan_inv_four`, a discrete
   Strong Markov shift invariance theorem for prefix-free stopping times, the exact
   geometric excursion law `ℙ(d_k = a) = 2^{-(a+1)}`, and the exact second moment
   `∫⁻ s, (1 + d_k s)^2 = 6` (`Lemma 5.5` ingredient).
3. The infinite first-return matchings `lineMatch` on `ℤ` and `skipZeroMatch` on `ℤ \ {0}`,
   noncrossing, local Dyck characterization, Dyck-interval invariance, the infinite noodle
   graphs `alphaInf ε ω`, `gInf ε ω`, end counts `EInf ε ω`, finite-window end counts
   `bInf ε I ω`, last-exit characterization, measurability and `E1_odd_ae`.
   The proof of uniqueness for the even model is in `InfiniteNoodle.CKST`.
4. Carathéodory finite-cylinder approximation for `fairProd ι` and the full proof of
   **`Lemma 5.2`** (`lemma_5_2`): existence of a finite witness interval `I = [a, b] ∋ 0`
   with Dyck upper word such that `ℙ(b(I) < m | pattern on I) < η`.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace InfiniteNoodle

-- ============================================================================
-- 1. Fair-Coin Infinite Product Measure `fairProd ι` & Symmetries
-- ============================================================================

/-- Fair `±1` coin measure on `Bool`: `1/2` on `true` (`+1`), `1/2` on `false` (`-1`). -/
noncomputable def fairCoin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

lemma fairCoin_singleton (b : Bool) : fairCoin {b} = (2⁻¹ : ℝ≥0∞) := by
  unfold fairCoin
  cases b <;> simp

instance instIsProbabilityMeasure_fairCoin : IsProbabilityMeasure fairCoin where
  measure_univ := by
    have hun : (Set.univ : Set Bool) = {true} ∪ {false} := by ext b; cases b <;> simp
    rw [hun, measure_union (by simp) (by trivial), fairCoin_singleton, fairCoin_singleton]
    have : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 2 * 2⁻¹ := by ring
    rw [this, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

lemma fairCoin_map_not : fairCoin.map (fun b : Bool => !b) = fairCoin := by
  classical
  ext s _
  rw [Measure.map_apply (measurable_of_countable _) (by trivial)]
  have hpart : ∀ t : Set Bool, fairCoin t =
      (if true ∈ t then (2⁻¹ : ℝ≥0∞) else 0) + (if false ∈ t then (2⁻¹ : ℝ≥0∞) else 0) := by
    intro t
    have hdec : t = (t ∩ {true}) ∪ (t ∩ {false}) := by ext b; cases b <;> simp
    conv_lhs => rw [hdec]
    rw [measure_union (by rw [Set.disjoint_left]; intro x h1 h2; simp at h1 h2; rw [h1.2] at h2; cases h2.2) (by trivial)]
    congr 1
    · by_cases h : true ∈ t
      · have h1 : t ∩ {true} = {true} := by
          ext b; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
          exact ⟨fun hb => hb.2, fun hb => ⟨hb.symm ▸ h, hb⟩⟩
        rw [h1, fairCoin_singleton, ite_eq_left h]
      · have h1 : t ∩ {true} = ∅ := by
          ext b; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hb, rfl⟩; exact h hb
        rw [h1, measure_empty, ite_eq_right h]
    · by_cases h : false ∈ t
      · have h1 : t ∩ {false} = {false} := by
          ext b; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
          exact ⟨fun hb => hb.2, fun hb => ⟨hb.symm ▸ h, hb⟩⟩
        rw [h1, fairCoin_singleton, ite_eq_left h]
      · have h1 : t ∩ {false} = ∅ := by
          ext b; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hb, rfl⟩; exact h hb
        rw [h1, measure_empty, ite_eq_right h]
  rw [hpart, hpart]
  simp only [Set.mem_preimage, Bool.not_true, Bool.not_false]
  ring

/-- Helper: intersecting with a full-measure set preserves measure. -/
lemma measure_inter_eq_of_compl_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : Set α} (h0 : μ Bᶜ = 0) : μ (A ∩ B) = μ A := by
  classical
  have hsub : A ⊆ (A ∩ B) ∪ Bᶜ := fun x hx =>
    if hxB : x ∈ B then Or.inl ⟨hx, hxB⟩ else Or.inr hxB
  refine le_antisymm (measure_mono Set.inter_subset_left) ?_
  calc μ A ≤ μ ((A ∩ B) ∪ Bᶜ) := measure_mono hsub
    _ ≤ μ (A ∩ B) + μ Bᶜ := measure_union_le _ _
    _ = μ (A ∩ B) := by rw [h0, add_zero]

/-- Infinite i.i.d. fair-coin product measure on `ι → Bool`. -/
noncomputable def fairProd (ι : Type*) : Measure (ι → Bool) :=
  Measure.infinitePi (fun _ : ι => fairCoin)

instance instIsProbabilityMeasure_fairProd (ι : Type*) : IsProbabilityMeasure (fairProd ι) := by
  unfold fairProd; infer_instance

/-- Finite cylinder event fixing coordinates `x ∈ S` to `pat x`. -/
def cyl {ι : Type*} (S : Finset ι) (pat : ι → Bool) : Set (ι → Bool) :=
  Set.pi (S : Set ι) (fun x => {pat x})

lemma mem_cyl_iff {ι : Type*} {S : Finset ι} {pat f : ι → Bool} :
    f ∈ cyl S pat ↔ ∀ x ∈ S, f x = pat x := by
  simp [cyl, Set.mem_pi]

lemma measurableSet_cyl {ι : Type*} (S : Finset ι) (pat : ι → Bool) :
    MeasurableSet (cyl S pat) :=
  MeasurableSet.pi S.countable_toSet (fun _ _ => by trivial)

lemma fairProd_cyl {ι : Type*} (S : Finset ι) (pat : ι → Bool) :
    fairProd ι (cyl S pat) = (2⁻¹ : ℝ≥0∞) ^ S.card := by
  unfold fairProd cyl
  rw [Measure.infinitePi_pi _ (fun _ _ => by trivial)]
  simp [fairCoin_singleton]

lemma fairProd_cyl_pos {ι : Type*} (S : Finset ι) (pat : ι → Bool) :
    0 < fairProd ι (cyl S pat) := by
  rw [fairProd_cyl]
  exact ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) S.card

/-- Pulling back along ANY injective map `g : α → ι` preserves `fairProd`. -/
theorem fairProd_map_comp_inj {α ι : Type*} {g : α → ι} (hg : Function.Injective g) :
    (fairProd ι).map (fun f a => f (g a)) = fairProd α := by
  classical
  refine Measure.eq_infinitePi (fun _ => fairCoin) (fun s t ht => ?_)
  have hmeas : Measurable (fun f : ι → Bool => fun a : α => f (g a)) :=
    Measurable.of_eval (fun a => measurable_pi_apply (g a))
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet (fun a _ => ht a))]
  let t' : ι → Set Bool := fun x =>
    if h : ∃ a ∈ s, g a = x then t (Classical.choose h) else Set.univ
  have ht'_eq : ∀ a ∈ s, t' (g a) = t a := by
    intro a has
    have hex : ∃ b ∈ s, g b = g a := ⟨a, has, rfl⟩
    dsimp only [t']
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hch : Classical.choose hex = a := hg (Classical.choose_spec hex).2
    rw [hch]
  have hpre : (fun f : ι → Bool => fun a => f (g a)) ⁻¹' Set.pi (s : Set α) t =
      Set.pi ((s.image g : Finset ι) : Set ι) t' := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image]
    constructor
    · intro hf x ⟨a, has, hga⟩
      subst hga; rw [ht'_eq a has]; exact hf a has
    · intro hf a has
      have h1 := hf (g a) ⟨a, has, rfl⟩
      rwa [ht'_eq a has] at h1
  rw [hpre]
  unfold fairProd
  rw [Measure.infinitePi_pi _ (fun _ _ => by trivial)]
  rw [Finset.prod_image (fun a _ b _ hab => hg hab)]
  exact Finset.prod_congr rfl (fun a ha => by rw [ht'_eq a ha])

/-- Coordinatewise sign flipping along any mask `mask : ι → Bool` preserves `fairProd`. -/
theorem fairProd_map_xor {ι : Type*} (mask : ι → Bool) :
    (fairProd ι).map (fun f i => xor (mask i) (f i)) = fairProd ι := by
  unfold fairProd
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_of_countable _)]
  congr 1; funext i
  cases h : mask i
  · have hid : (fun b : Bool => xor false b) = id := funext (fun b => by cases b <;> rfl)
    change fairCoin.map (fun b => xor false b) = fairCoin
    rw [hid, Measure.map_id]
  · have hnot : (fun b : Bool => xor true b) = fun b => !b := funext (fun b => by cases b <;> rfl)
    change fairCoin.map (fun b => xor true b) = fairCoin
    rw [hnot, fairCoin_map_not]

/-- Split `f : ι → Bool` across a predicate `P : ι → Prop`. -/
def splitProd {ι : Type*} (P : ι → Prop) (f : ι → Bool) :
    ({x // P x} → Bool) × ({x // ¬ P x} → Bool) :=
  (fun x => f x.1, fun x => f x.1)

/-- Combine two complementary configurations into `ι → Bool`. -/
def combineProd {ι : Type*} (P : ι → Prop) [DecidablePred P]
    (p : ({x // P x} → Bool) × ({x // ¬ P x} → Bool)) : ι → Bool :=
  fun x => if h : P x then p.1 ⟨x, h⟩ else p.2 ⟨x, h⟩

lemma measurable_splitProd {ι : Type*} (P : ι → Prop) : Measurable (splitProd P) :=
  Measurable.prodMk
    (Measurable.of_eval (fun x => measurable_pi_apply x.1))
    (Measurable.of_eval (fun x => measurable_pi_apply x.1))

lemma measurable_combineProd {ι : Type*} (P : ι → Prop) [DecidablePred P] :
    Measurable (combineProd P) := by
  refine Measurable.of_eval (fun x => ?_)
  dsimp only [combineProd]
  split_ifs with hx
  · exact (measurable_pi_apply (⟨x, hx⟩ : {y // P y})).comp measurable_fst
  · exact (measurable_pi_apply (⟨x, hx⟩ : {y // ¬ P y})).comp measurable_snd

lemma combineProd_splitProd {ι : Type*} (P : ι → Prop) [DecidablePred P] (f : ι → Bool) :
    combineProd P (splitProd P f) = f := by
  funext x; dsimp only [combineProd, splitProd]; split_ifs <;> rfl

lemma splitProd_combineProd {ι : Type*} (P : ι → Prop) [DecidablePred P]
    (p : ({x // P x} → Bool) × ({x // ¬ P x} → Bool)) :
    splitProd P (combineProd P p) = p := by
  apply Prod.ext
  · funext ⟨x, hx⟩; simp [splitProd, combineProd, hx]
  · funext ⟨x, hx⟩; simp [splitProd, combineProd, hx]

/-- **Product-splitting independence:** pushing `(fairProd {P}).prod (fairProd {¬P})`
forward by `combineProd P` yields `fairProd ι`. -/
theorem fairProd_map_combineProd {ι : Type*} (P : ι → Prop) [DecidablePred P] :
    ((fairProd {x // P x}).prod (fairProd {x // ¬ P x})).map (combineProd P) = fairProd ι := by
  classical
  refine Measure.eq_infinitePi (fun _ => fairCoin) (fun s t ht => ?_)
  rw [Measure.map_apply (measurable_combineProd P) (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
  let s₁ : Finset {x // P x} := s.subtype P
  let s₂ : Finset {x // ¬ P x} := s.subtype (fun x => ¬ P x)
  have hpre : combineProd P ⁻¹' Set.pi (s : Set ι) t =
      Set.pi (s₁ : Set {x // P x}) (fun x => t x.1) ×ˢ
      Set.pi (s₂ : Set {x // ¬ P x}) (fun x => t x.1) := by
    ext ⟨f₁, f₂⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, s₁, s₂,
      Finset.mem_subtype, combineProd]
    constructor
    · intro h
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have h1 := h x.1 hx; rwa [dite_eq_left_of_eq_true (eq_true x.2)] at h1
      · have h1 := h x.1 hx; rwa [dite_eq_right_of_eq_false (eq_false x.2)] at h1
    · rintro ⟨h1, h2⟩ x hx
      by_cases hxP : P x
      · rw [dite_eq_left_of_eq_true (eq_true hxP)]; exact h1 ⟨x, hxP⟩ hx
      · rw [dite_eq_right_of_eq_false (eq_false hxP)]; exact h2 ⟨x, hxP⟩ hx
  rw [hpre, Measure.prod_prod]
  unfold fairProd
  rw [Measure.infinitePi_pi _ (fun _ _ => by trivial),
      Measure.infinitePi_pi _ (fun _ _ => by trivial)]
  have h1 : (∏ x ∈ s₁, fairCoin (t x.1)) = ∏ x ∈ s.filter P, fairCoin (t x) := by
    refine Finset.prod_nbij (fun x => x.1) ?_ ?_ ?_ ?_
    · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hx, x.2⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      exact ⟨⟨x, hx.2⟩, Finset.mem_coe.mpr (Finset.mem_subtype.mpr hx.1), rfl⟩
    · intro _ _; rfl
  have h2 : (∏ x ∈ s₂, fairCoin (t x.1)) = ∏ x ∈ s.filter (fun x => ¬ P x), fairCoin (t x) := by
    refine Finset.prod_nbij (fun x => x.1) ?_ ?_ ?_ ?_
    · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hx, x.2⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      exact ⟨⟨x, hx.2⟩, Finset.mem_coe.mpr (Finset.mem_subtype.mpr hx.1), rfl⟩
    · intro _ _; rfl
  rw [h1, h2, Finset.prod_filter_mul_prod_filter_not]

/-- Pushing `fairProd ι` forward by `splitProd P` yields the product measure. -/
theorem fairProd_map_splitProd {ι : Type*} (P : ι → Prop) [DecidablePred P] :
    (fairProd ι).map (splitProd P) = (fairProd {x // P x}).prod (fairProd {x // ¬ P x}) := by
  rw [← fairProd_map_combineProd P, Measure.map_map (measurable_splitProd P) (measurable_combineProd P)]
  have hid : splitProd P ∘ combineProd P = id := funext (splitProd_combineProd P)
  rw [hid, Measure.map_id]

/-- Independence of events living on complementary coordinate sets `{P}` and `{¬ P}`. -/
theorem fairProd_inter_indep {ι : Type*} (P : ι → Prop) [DecidablePred P]
    {A : Set ({x // P x} → Bool)} {B : Set ({x // ¬ P x} → Bool)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    fairProd ι ({f | (fun x : {x // P x} => f x.1) ∈ A} ∩
                {f | (fun x : {x // ¬ P x} => f x.1) ∈ B}) =
      fairProd {x // P x} A * fairProd {x // ¬ P x} B := by
  have heq : {f : ι → Bool | (fun x : {x // P x} => f x.1) ∈ A} ∩
      {f : ι → Bool | (fun x : {x // ¬ P x} => f x.1) ∈ B} =
      splitProd P ⁻¹' (A ×ˢ B) := by ext f; rfl
  rw [heq, ← Measure.map_apply (measurable_splitProd P) (hA.prod hB),
      fairProd_map_splitProd P, Measure.prod_prod]

/-- Factorization of `lintegral` for products of functions on complementary coordinates. -/
theorem lintegral_mul_indep {ι : Type*} (P : ι → Prop) [DecidablePred P]
    {g₁ : ({x // P x} → Bool) → ℝ≥0∞} {g₂ : ({x // ¬ P x} → Bool) → ℝ≥0∞}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    (∫⁻ f, g₁ (fun x => f x.1) * g₂ (fun x => f x.1) ∂fairProd ι) =
      (∫⁻ x, g₁ x ∂fairProd {x // P x}) * (∫⁻ y, g₂ y ∂fairProd {x // ¬ P x}) := by
  have hm1 : Measurable (fun f : ι → Bool => g₁ (fun x => f x.1)) :=
    hg₁.comp (Measurable.of_eval (fun x => measurable_pi_apply x.1))
  have hm2 : Measurable (fun f : ι → Bool => g₂ (fun x => f x.1)) :=
    hg₂.comp (Measurable.of_eval (fun x => measurable_pi_apply x.1))
  have hm : Measurable (fun f : ι → Bool => g₁ (fun x => f x.1) * g₂ (fun x => f x.1)) := hm1.mul hm2
  conv_lhs => rw [← fairProd_map_combineProd P]
  rw [lintegral_map hm (measurable_combineProd P)]
  have hcongr : (fun p : ({x // P x} → Bool) × ({x // ¬ P x} → Bool) =>
      g₁ (fun x => combineProd P p x.1) * g₂ (fun x => combineProd P p x.1)) =
      fun p => g₁ p.1 * g₂ p.2 := by
    funext ⟨p₁, p₂⟩
    have h1 : (fun x : {x // P x} => combineProd P (p₁, p₂) x.1) = p₁ := by
      funext ⟨x, hx⟩; simp [combineProd, hx]
    have h2 : (fun x : {x // ¬ P x} => combineProd P (p₁, p₂) x.1) = p₂ := by
      funext ⟨x, hx⟩; simp [combineProd, hx]
    rw [h1, h2]
  rw [hcongr, lintegral_prod_mul hg₁.aemeasurable hg₂.aemeasurable]

-- ============================================================================
-- 2. 1D Simple Random Walk on `ℕ → Bool`: Recurrence, Strong Markov & Excursions
-- ============================================================================

/-- Prefix word of length `n` of an infinite sequence `s : ℕ → Bool`. -/
def prefWord (s : ℕ → Bool) (n : ℕ) : List Bool :=
  List.ofFn (fun i : Fin n => s i.1)

lemma prefWord_length (s : ℕ → Bool) (n : ℕ) : (prefWord s n).length = n := by
  simp [prefWord]

lemma prefWord_take (s : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    (prefWord s n).take m = prefWord s m := by
  apply List.ext_getElem
  · simp [prefWord, Nat.min_eq_left hmn]
  · intro i hi1 hi2
    simp [prefWord]

/-- Partial sum walk on `ℕ → Bool`: `walkNat s n = ∑_{i < n} signVal (s i)`. -/
def walkNat (s : ℕ → Bool) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, signVal (s i)

lemma walkNat_zero (s : ℕ → Bool) : walkNat s 0 = 0 := rfl

lemma walkNat_succ (s : ℕ → Bool) (n : ℕ) :
    walkNat s (n + 1) = walkNat s n + signVal (s n) := by
  unfold walkNat; rw [Finset.sum_range_succ]

lemma walkNat_add (s : ℕ → Bool) (m n : ℕ) :
    walkNat s (m + n) = walkNat s m + walkNat (fun i => s (m + i)) n := by
  induction n with
  | zero => simp [walkNat]
  | succ n ih =>
    rw [← add_assoc, walkNat_succ, walkNat_succ, ih]; ring

lemma wordSum_prefWord (s : ℕ → Bool) (n : ℕ) :
    wordSum (prefWord s n) = walkNat s n := by
  induction n with
  | zero => simp [prefWord, walkNat, wordSum]
  | succ n ih =>
    have hsplit : prefWord s (n + 1) = prefWord s n ++ [s n] := by
      apply List.ext_getElem
      · simp [prefWord]
      · intro i hi1 hi2
        rw [List.getElem_append]
        by_cases hlt : i < n
        · simp only [prefWord, List.length_ofFn, List.getElem_ofFn, hlt, dite_true]
        · have heq : i = n := by simp only [prefWord, List.length_ofFn] at hi1; omega
          subst heq
          simp only [prefWord, List.length_ofFn, lt_irrefl, dite_false, Nat.sub_self, List.getElem_ofFn,
            List.getElem_singleton]
    rw [hsplit, wordSum_append, ih, walkNat_succ]
    simp [wordSum]

lemma measurable_walkNat (n : ℕ) : Measurable (fun s : ℕ → Bool => walkNat s n) := by
  unfold walkNat
  refine Finset.measurable_sum _ (fun i _ => ?_)
  exact (measurable_of_countable (fun b : Bool => signVal b)).comp (measurable_pi_apply i)

/-- Discrete intermediate-value lemma for `walkNat`: if `walkNat s a ≥ target ≥ walkNat s b`
with `a ≤ b`, there is `t ∈ [a, b]` with `walkNat s t = target`. -/
lemma walkNat_exists_hit_down (s : ℕ → Bool) {a b : ℕ} (hab : a ≤ b) {target : ℤ}
    (ha : target ≤ walkNat s a) (hb : walkNat s b ≤ target) :
    ∃ t : ℕ, a ≤ t ∧ t ≤ b ∧ walkNat s t = target := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact ⟨0, le_rfl, le_rfl, by omega⟩
  | succ k ih =>
    by_cases hak : a ≤ k
    · by_cases hk : walkNat s k ≤ target
      · obtain ⟨t, ht1, ht2, hteq⟩ := ih hak hk
        exact ⟨t, ht1, by omega, hteq⟩
      · have hstep := walkNat_succ s k
        have hsign : signVal (s k) = 1 ∨ signVal (s k) = -1 := by cases s k <;> simp [signVal]
        refine ⟨k + 1, by omega, le_rfl, by omega⟩
    · have haeq : a = k + 1 := by omega
      subst haeq; exact ⟨k + 1, le_rfl, le_rfl, by omega⟩

/-- Set of walks `s : ℕ → Bool` that hit level `-k`. -/
def hitSet (k : ℕ) : Set (ℕ → Bool) :=
  {s | ∃ n : ℕ, walkNat s n = -(k : ℤ)}

/-- Set of walks `s : ℕ → Bool` that hit every negative integer `-k`. -/
def hitAll : Set (ℕ → Bool) :=
  ⋂ k : ℕ, hitSet k

lemma measurableSet_hitSet (k : ℕ) : MeasurableSet (hitSet k) := by
  have heq : hitSet k = ⋃ n : ℕ, (fun s : ℕ → Bool => walkNat s n) ⁻¹' {-(k : ℤ)} := by
    ext s; simp [hitSet]
  rw [heq]
  exact MeasurableSet.iUnion (fun n => (measurable_walkNat n) (measurableSet_singleton _))

lemma measurableSet_hitAll : MeasurableSet hitAll :=
  MeasurableSet.iInter measurableSet_hitSet

/-- Prefix-cylinder event `{s | prefWord s n = w}` for a finite word `w` of length `n`. -/
def prefCyl (w : List Bool) : Set (ℕ → Bool) :=
  {s | prefWord s w.length = w}

lemma prefCyl_eq_cyl (w : List Bool) :
    prefCyl w = cyl (Finset.range w.length) (fun i => w.getD i false) := by
  ext s
  simp only [prefCyl, Set.mem_ofPred_eq, mem_cyl_iff, Finset.mem_range]
  constructor
  · intro hw i hi
    have := congrArg (fun l => l[i]?) hw
    simp only [prefWord, List.getElem?_ofFn, hi, dite_true, List.getElem?_eq_getElem] at this
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact Option.some.inj this
  · intro hs
    apply List.ext_getElem
    · simp only [prefWord, List.length_ofFn]
    · intro i hi1 hi2
      simp only [prefWord, List.getElem_ofFn]
      rw [hs i hi2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]

lemma measurableSet_prefCyl (w : List Bool) : MeasurableSet (prefCyl w) := by
  rw [prefCyl_eq_cyl]; exact measurableSet_cyl _ _

lemma fairProd_prefCyl (w : List Bool) :
    fairProd ℕ (prefCyl w) = (2⁻¹ : ℝ≥0∞) ^ w.length := by
  rw [prefCyl_eq_cyl, fairProd_cyl, Finset.card_range]

/-- **Elementary 1D SRW hitting of `-1`:** `fairProd ℕ (hitSet 1) = 1`, proved directly from
`prob_isDyck_eq_bWeight` (`RegionExpansion.lean`) and `hasSum_catalan_inv_four` (`Asymptotics.lean`). -/
theorem fairProd_hitSet_one : fairProd ℕ (hitSet 1) = 1 := by
  classical
  -- Decompose `hitSet 1` into pairwise disjoint sets `H m` where first hit of `-1` occurs at `2m + 1`!
  let H : ℕ → Set (ℕ → Bool) := fun m =>
    {s | walkNat s (2 * m + 1) = -1 ∧ ∀ t ≤ 2 * m, 0 ≤ walkNat s t}
  have hdisj : Pairwise (fun m₁ m₂ => Disjoint (H m₁) (H m₂)) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    intro s h1 h2
    dsimp only [H, Set.mem_ofPred_eq] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := h2.2 (2 * m₁ + 1) (by omega); omega
    · have := h1.2 (2 * m₂ + 1) (by omega); omega
  have hunion : hitSet 1 = ⋃ m : ℕ, H m := by
    ext s
    simp only [hitSet, Set.mem_ofPred_eq, Set.mem_iUnion, H, Nat.cast_one]
    constructor
    · intro hex
      let n := Nat.find hex
      have hn_eq : walkNat s n = -1 := Nat.find_spec hex
      have hn_min : ∀ t < n, 0 ≤ walkNat s t := by
        intro t hlt
        by_contra hneg
        push Not at hneg
        obtain ⟨u, _, hu2, hueq⟩ := walkNat_exists_hit_down s (Nat.zero_le t)
          (by rw [walkNat_zero]; omega : (-1 : ℤ) ≤ walkNat s 0) (by omega)
        exact Nat.find_min hex (by omega : u < n) hueq
      have hn_odd : n % 2 = 1 := by
        have hsum := wordSum_eq_two_mul_countTrue_sub (prefWord s n)
        rw [wordSum_prefWord, prefWord_length, hn_eq] at hsum
        omega
      refine ⟨n / 2, ?_, ?_⟩
      · rwa [show 2 * (n / 2) + 1 = n by omega]
      · intro t ht; exact hn_min t (by omega)
    · rintro ⟨m, hm, _⟩; exact ⟨2 * m + 1, hm⟩
  -- For each m, `H m` is the disjoint union of `prefCyl (w ++ [false])` over Dyck words `w` of length `2m`!
  let D : ℕ → Finset (List Bool) := fun m => (allWords (2 * m)).filter isDyck
  have hHm_eq : ∀ m : ℕ, H m = ⋃ w ∈ D m, prefCyl (w ++ [false]) := by
    intro m
    ext s
    simp only [H, Set.mem_ofPred_eq, Set.mem_iUnion, D, Finset.mem_filter,
      mem_allWords_iff, prefCyl, List.length_append, List.length_singleton]
    constructor
    · rintro ⟨h2m1, hge⟩
      have h2m0 : walkNat s (2 * m) = 0 := by
        have hstep := walkNat_succ s (2 * m)
        have hge2m := hge (2 * m) le_rfl
        have hsign : signVal (s (2 * m)) = 1 ∨ signVal (s (2 * m)) = -1 := by
          cases s (2 * m) <;> simp [signVal]
        omega
      have hs_false : s (2 * m) = false := by
        have hstep := walkNat_succ s (2 * m)
        cases h : s (2 * m)
        · rfl
        · rw [h] at hstep; simp [signVal] at hstep; omega
      refine ⟨prefWord s (2 * m), ⟨prefWord_length s (2 * m), ?_, ?_⟩, ?_⟩
      · intro t ht
        rw [prefWord_length] at ht
        rw [prefWord_take s ht, wordSum_prefWord]
        exact hge t ht
      · rw [wordSum_prefWord, h2m0]
      · rw [prefWord_length]
        apply List.ext_getElem
        · simp only [prefWord, List.length_ofFn, List.length_append, List.length_singleton]
        · intro i hi1 hi2
          rw [List.getElem_append]
          by_cases hlt : i < 2 * m
          · simp only [prefWord, List.length_ofFn, List.getElem_ofFn, hlt, dite_true]
          · have heq : i = 2 * m := by simp only [prefWord, List.length_ofFn] at hi1; omega
            subst heq
            simp only [prefWord, List.length_ofFn, lt_irrefl, dite_false, Nat.sub_self, List.getElem_ofFn,
              List.getElem_singleton, hs_false]
    · rintro ⟨w, ⟨hlen, hpref, hsum⟩, hpc⟩
      have hpref2m : prefWord s (2 * m) = w := by
        have h1 := congrArg (List.take (2 * m)) hpc
        rw [hlen] at h1
        rw [prefWord_take s (by omega : 2 * m ≤ 2 * m + 1)] at h1
        conv_rhs at h1 => rw [← hlen]; rw [List.take_left]
        exact h1
      have hs2m : s (2 * m) = false := by
        have h1 := congrArg (fun l => l[2 * m]?) hpc
        have hL : (prefWord s (w.length + 1))[2 * m]? = some (s (2 * m)) := by
          simp only [prefWord, List.getElem?_ofFn, show 2 * m < w.length + 1 by omega, dite_true]
        have hR : (w ++ [false])[2 * m]? = some false := by
          rw [List.getElem?_append_right (by omega), hlen]; simp
        rw [hL, hR] at h1; exact Option.some.inj h1
      refine ⟨?_, ?_⟩
      · rw [walkNat_succ, ← wordSum_prefWord, hpref2m, hsum, hs2m]; rfl
      · intro t ht
        rw [← wordSum_prefWord, ← prefWord_take s ht, hpref2m]
        exact hpref t (by omega)
  have hHm_meas : ∀ m : ℕ, MeasurableSet (H m) := by
    intro m; rw [hHm_eq m]
    exact Finset.measurableSet_biUnion (D m) (fun w _ => measurableSet_prefCyl _)
  have hHm_val : ∀ m : ℕ, fairProd ℕ (H m) =
      ENNReal.ofReal ((1 / 2 : ℝ) * ((catalan m : ℝ) * (4 : ℝ)⁻¹ ^ m)) := by
    intro m
    rw [hHm_eq m, measure_biUnion_finset]
    · have hterm : ∀ w ∈ D m, fairProd ℕ (prefCyl (w ++ [false])) = (2⁻¹ : ℝ≥0∞) ^ (2 * m + 1) := by
        intro w hw
        have hlen : w.length = 2 * m := mem_allWords_iff.mp (Finset.mem_filter.mp hw).1
        rw [fairProd_prefCyl, List.length_append, List.length_singleton, hlen]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      -- Use `prob_isDyck_eq_bWeight` to evaluate `(D m).card`!
      have hcard_R : ((D m).card : ℝ) * (2 : ℝ)⁻¹ ^ (2 * m) = bWeight m := by
        have h := prob_isDyck_eq_bWeight (2 * m)
        simp only [Nat.mul_mod_right, ite_true, Nat.mul_div_right _ (by decide : 0 < 2)] at h
        have hpow : (2 : ℝ)⁻¹ ^ (2 * m) = ((2 : ℝ) ^ (2 * m))⁻¹ := inv_pow 2 (2 * m)
        unfold D
        rw [← h, hpow, mul_comm]
      have hb_eq : bWeight m = (catalan m : ℝ) * (4 : ℝ)⁻¹ ^ m := by
        unfold bWeight
        have hcat_nat := succ_mul_catalan_eq_centralBinom m
        have hcat : ((m : ℝ) + 1) * (catalan m : ℝ) = (Nat.choose (2 * m) m : ℝ) := by
          have : (m + 1) * catalan m = Nat.choose (2 * m) m := by
            simpa [Nat.centralBinom] using hcat_nat
          exact_mod_cast this
        have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
        field_simp
        linarith
      have hR : ((D m).card : ℝ) * (2 : ℝ)⁻¹ ^ (2 * m + 1) =
          (1 / 2 : ℝ) * ((catalan m : ℝ) * (4 : ℝ)⁻¹ ^ m) := by
        rw [pow_succ, ← mul_assoc, hcard_R, hb_eq]; ring
      rw [← hR, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow (by positivity)]
      congr 2
      rw [show (2 : ℝ)⁻¹ = (1 : ℝ) / 2 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
      simp [one_div]
    · intro w₁ hw₁ w₂ hw₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro s h1 h2
      have hlen1 : w₁.length = 2 * m := mem_allWords_iff.mp (Finset.mem_filter.mp hw₁).1
      have hlen2 : w₂.length = 2 * m := mem_allWords_iff.mp (Finset.mem_filter.mp hw₂).1
      simp only [prefCyl, Set.mem_ofPred_eq, List.length_append, List.length_singleton, hlen1, hlen2] at h1 h2
      have heq := h1.symm.trans h2
      have := congrArg (List.take (2 * m)) heq
      rw [← hlen1, List.take_left] at this
      rw [hlen1, ← hlen2, List.take_left] at this
      exact hne this
    · intro w _; exact measurableSet_prefCyl _
  rw [hunion, measure_iUnion hdisj hHm_meas]
  simp_rw [hHm_val]
  -- Evaluate `∑' m, ENNReal.ofReal ((1/2) * (catalan m * 4⁻¹^m)) = ENNReal.ofReal 1 = 1`!
  have hsum_R : HasSum (fun m : ℕ => (1 / 2 : ℝ) * ((catalan m : ℝ) * (4 : ℝ)⁻¹ ^ m)) 1 := by
    have h := hasSum_catalan_inv_four.mul_left (1 / 2 : ℝ)
    simpa using h
  have ht1 : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N,
      ENNReal.ofReal ((1 / 2 : ℝ) * ((catalan m : ℝ) * (4 : ℝ)⁻¹ ^ m)))
      atTop (𝓝 (∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) * ((catalan m : ℝ) * (4 : ℝ)⁻¹ ^ m)))) :=
    ENNReal.tendsto_nat_tsum _
  have ht2 : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N,
      ENNReal.ofReal ((1 / 2 : ℝ) * ((catalan m : ℝ) * (4 : ℝ)⁻¹ ^ m)))
      atTop (𝓝 (ENNReal.ofReal 1)) := by
    have h := (ENNReal.continuous_ofReal.tendsto 1).comp hsum_R.tendsto_sum_nat
    refine h.congr (fun N => ?_)
    dsimp only [Function.comp_def]
    rw [ENNReal.ofReal_sum_of_nonneg (fun m _ => by positivity)]
  have heq := tendsto_nhds_unique ht1 ht2
  simpa using heq

open Classical in
/-- **Discrete Strong Markov Shift Invariance for Prefix-Free Stopping Times:**
If `P : List Bool → Prop` is prefix-free (no proper prefix of a word satisfying `P` satisfies `P`),
and `τ` is the unique stopping time where `P (prefWord s n)` holds, with total stopping
probability `fairProd ℕ {s | ∃ n, P (prefWord s n)} = 1`, then the post-stopping shift
`fun s i => s (τ s + i)` preserves `fairProd ℕ` and is independent of the stopping prefix! -/
theorem strong_markov_prefixFree (P : List Bool → Prop)
    (hpf : ∀ (w : List Bool) (k : ℕ), k < w.length → P w → ¬ P (w.take k))
    (hprob : fairProd ℕ {s | ∃ n : ℕ, P (prefWord s n)} = 1)
    (E : Set (ℕ → Bool)) (hE : MeasurableSet E) :
    let stopSet := {s : ℕ → Bool | ∃ n : ℕ, P (prefWord s n)}
    let τ : (ℕ → Bool) → ℕ := fun s =>
      if h : ∃ n : ℕ, P (prefWord s n) then Classical.choose h else 0
    fairProd ℕ {s ∈ stopSet | (fun i => s (τ s + i)) ∈ E} = fairProd ℕ E := by
  classical
  intro stopSet τ
  -- Partition `stopSet ∩ {shift_τ ∈ E}` by the unique `n = τ s`!
  let A : ℕ → Set (ℕ → Bool) := fun n =>
    {s | P (prefWord s n) ∧ (fun i => s (n + i)) ∈ E}
  have huniq : ∀ s n₁ n₂, P (prefWord s n₁) → P (prefWord s n₂) → n₁ = n₂ := by
    intro s n₁ n₂ h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hbad := hpf (prefWord s n₂) n₁ (by rw [prefWord_length]; exact hlt) h2
      rw [prefWord_take s hlt.le] at hbad; exact hbad h1
    · have hbad := hpf (prefWord s n₁) n₂ (by rw [prefWord_length]; exact hgt) h1
      rw [prefWord_take s hgt.le] at hbad; exact hbad h2
  have hdisj : Pairwise (fun n₁ n₂ => Disjoint (A n₁) (A n₂)) := by
    intro n₁ n₂ hne
    rw [Set.disjoint_left]; intro s h1 h2; exact hne (huniq s n₁ n₂ h1.1 h2.1)
  have hunion : {s ∈ stopSet | (fun i => s (τ s + i)) ∈ E} = ⋃ n : ℕ, A n := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
    constructor
    · rintro ⟨hs, hsh⟩
      have hs' : ∃ n, P (prefWord s n) := hs
      have hτ_P : P (prefWord s (τ s)) := by
        dsimp only [τ]; rw [dite_eq_left_of_eq_true (eq_true hs')]; exact Classical.choose_spec hs'
      exact ⟨τ s, hτ_P, hsh⟩
    · rintro ⟨n, hnP, hsh⟩
      have hs : ∃ m, P (prefWord s m) := ⟨n, hnP⟩
      have hτ_eq : τ s = n := by
        dsimp only [τ]; rw [dite_eq_left_of_eq_true (eq_true hs)]
        exact huniq s _ n (Classical.choose_spec hs) hnP
      exact ⟨hs, by rwa [hτ_eq]⟩
  -- For each `n`, `{s | P (prefWord s n)}` lives on `{i | i < n}` and `{shift n ∈ E}` lives on `{i | ¬(i < n)}`!
  have hAn_meas : ∀ n : ℕ, MeasurableSet (A n) := by
    intro n
    have h1 : MeasurableSet {s : ℕ → Bool | P (prefWord s n)} := by
      have heq : {s : ℕ → Bool | P (prefWord s n)} =
          ⋃ w ∈ (allWords n).filter P, prefCyl w := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
          mem_allWords_iff, prefCyl]
        constructor
        · intro hP; exact ⟨prefWord s n, ⟨prefWord_length s n, hP⟩, by rw [prefWord_length]⟩
        · rintro ⟨w, ⟨hlen, hP⟩, hpc⟩; rw [hlen] at hpc; rw [hpc]; exact hP
      rw [heq]
      exact Finset.measurableSet_biUnion ((allWords n).filter P) (fun _ _ => measurableSet_prefCyl _)
    have h2 : MeasurableSet {s : ℕ → Bool | (fun i => s (n + i)) ∈ E} :=
      (Measurable.of_eval (fun i => measurable_pi_apply (n + i))) hE
    exact h1.inter h2
  have hAn_val : ∀ n : ℕ, fairProd ℕ (A n) = fairProd ℕ {s | P (prefWord s n)} * fairProd ℕ E := by
    intro n
    let B₁ : Set ({i : ℕ // i < n} → Bool) := {f | P (List.ofFn (fun i : Fin n => f ⟨i.1, i.2⟩))}
    let B₂ : Set ({i : ℕ // ¬ i < n} → Bool) := {g | (fun i : ℕ => g ⟨n + i, by omega⟩) ∈ E}
    have hB₁_meas : MeasurableSet B₁ := by
      have hfin : Finite ({i : ℕ // i < n} → Bool) := inferInstance
      exact MeasurableSet.of_discrete
    have hB₂_meas : MeasurableSet B₂ :=
      (Measurable.of_eval (fun i : ℕ => measurable_pi_apply (⟨n + i, by omega⟩ : {j : ℕ // ¬ j < n}))) hE
    have hAn_eq : A n = {s | (fun x : {i : ℕ // i < n} => s x.1) ∈ B₁} ∩
        {s | (fun x : {i : ℕ // ¬ i < n} => s x.1) ∈ B₂} := by
      ext s; rfl
    rw [hAn_eq, fairProd_inter_indep (· < n) hB₁_meas hB₂_meas]
    congr 1
    · have hinj : Function.Injective (Subtype.val : {i : ℕ // i < n} → ℕ) := Subtype.val_injective
      rw [← fairProd_map_comp_inj hinj,
          Measure.map_apply (Measurable.of_eval (fun x : {i : ℕ // i < n} => measurable_pi_apply x.1)) hB₁_meas]
      rfl
    · have hinj : Function.Injective (fun i : ℕ => (⟨n + i, by omega⟩ : {j : ℕ // ¬ j < n})) := by
        intro a b h; have := congrArg Subtype.val h; dsimp only at this; omega
      have heqB₂ : B₂ = (fun g : {j : ℕ // ¬ j < n} → Bool => fun i : ℕ => g ⟨n + i, by omega⟩) ⁻¹' E := rfl
      rw [heqB₂, ← Measure.map_apply (Measurable.of_eval (fun i : ℕ => measurable_pi_apply (⟨n + i, by omega⟩ : {j : ℕ // ¬ j < n}))) hE,
          fairProd_map_comp_inj hinj]
  -- Same decomposition of `stopSet` gives `∑' n, fairProd ℕ {P (prefWord s n)} = 1`!
  have hsum_one : (∑' n : ℕ, fairProd ℕ {s | P (prefWord s n)}) = 1 := by
    have hdisjP : Pairwise (fun n₁ n₂ => Disjoint {s : ℕ → Bool | P (prefWord s n₁)} {s | P (prefWord s n₂)}) := by
      intro n₁ n₂ hne; rw [Set.disjoint_left]; intro s h1 h2; exact hne (huniq s n₁ n₂ h1 h2)
    have hmeasP : ∀ n, MeasurableSet {s : ℕ → Bool | P (prefWord s n)} := by
      intro n
      have h1 := hAn_meas n
      have heq : {s : ℕ → Bool | P (prefWord s n)} =
          ⋃ w ∈ (allWords n).filter P, prefCyl w := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
          mem_allWords_iff, prefCyl]
        constructor
        · intro hP; exact ⟨prefWord s n, ⟨prefWord_length s n, hP⟩, by rw [prefWord_length]⟩
        · rintro ⟨w, ⟨hlen, hP⟩, hpc⟩; rw [hlen] at hpc; rw [hpc]; exact hP
      rw [heq]
      exact Finset.measurableSet_biUnion ((allWords n).filter P) (fun _ _ => measurableSet_prefCyl _)
    have hunP : {s : ℕ → Bool | ∃ n, P (prefWord s n)} = ⋃ n : ℕ, {s | P (prefWord s n)} := by ext s; simp
    rw [← hprob, hunP, measure_iUnion hdisjP hmeasP]
  rw [hunion, measure_iUnion hdisj hAn_meas]
  simp_rw [hAn_val]
  rw [ENNReal.tsum_mul_right, hsum_one, one_mul]

/-- Prefix-free first-hit predicate for level `-k`: `wordSum w = -k` and all proper prefixes
have sum `> -k`. -/
def isFirstHitNeg (k : ℕ) (w : List Bool) : Prop :=
  wordSum w = -(k : ℤ) ∧ ∀ t < w.length, -(k : ℤ) < wordSum (w.take t)

lemma isFirstHitNeg_prefixFree (k : ℕ) :
    ∀ (w : List Bool) (t : ℕ), t < w.length → isFirstHitNeg k w → ¬ isFirstHitNeg k (w.take t) := by
  intro w t hlt hw htake
  have h1 := htake.1
  have h2 := hw.2 t hlt
  omega

/-- First hitting time `T_hit k s` of level `-k` by `walkNat s` (defaults to `0` if unreached). -/
noncomputable def hitTime (k : ℕ) (s : ℕ → Bool) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, walkNat s n = -(k : ℤ) then Nat.find h else 0

lemma hitTime_spec {k : ℕ} {s : ℕ → Bool} (hs : s ∈ hitSet k) :
    walkNat s (hitTime k s) = -(k : ℤ) ∧
    ∀ t < hitTime k s, -(k : ℤ) < walkNat s t := by
  classical
  have hs' : ∃ n : ℕ, walkNat s n = -(k : ℤ) := hs
  have hval : hitTime k s = Nat.find hs' := by
    unfold hitTime; rw [dite_eq_left_of_eq_true (eq_true hs')]
  rw [hval]
  refine ⟨Nat.find_spec hs', fun t hlt => ?_⟩
  by_contra hle
  push Not at hle
  obtain ⟨u, _, hu2, hueq⟩ := walkNat_exists_hit_down s (Nat.zero_le t)
    (by rw [walkNat_zero]; omega) hle
  exact Nat.find_min hs' (by omega : u < Nat.find hs') hueq

lemma hitSet_iff_exists_firstHitNeg (k : ℕ) (s : ℕ → Bool) :
    s ∈ hitSet k ↔ ∃ n : ℕ, isFirstHitNeg k (prefWord s n) := by
  constructor
  · intro hs
    refine ⟨hitTime k s, ?_, ?_⟩
    · rw [wordSum_prefWord]; exact (hitTime_spec hs).1
    · intro t ht
      rw [prefWord_length] at ht
      rw [prefWord_take s ht.le, wordSum_prefWord]
      exact (hitTime_spec hs).2 t ht
  · rintro ⟨n, h1, _⟩
    exact ⟨n, by rwa [wordSum_prefWord] at h1⟩

/-- Every negative level `-k` is hit almost surely under `fairProd ℕ`, and the post-`T_k`
shift preserves `fairProd ℕ`! -/
theorem fairProd_hitSet (k : ℕ) : fairProd ℕ (hitSet k) = 1 := by
  classical
  induction k with
  | zero =>
    have huniv : hitSet 0 = Set.univ := by ext s; simp [hitSet]; exact ⟨0, rfl⟩
    rw [huniv, measure_univ]
  | succ k ih =>
    have hE := strong_markov_prefixFree (isFirstHitNeg 1) (isFirstHitNeg_prefixFree 1) (by
      have heq : {s : ℕ → Bool | ∃ n, isFirstHitNeg 1 (prefWord s n)} = hitSet 1 := by
        ext s; exact (hitSet_iff_exists_firstHitNeg 1 s).symm
      rw [heq]; exact fairProd_hitSet_one) (hitSet k) (measurableSet_hitSet k)
    rw [ih] at hE
    have hsub : {s ∈ {s | ∃ n, isFirstHitNeg 1 (prefWord s n)} |
        (fun i => s ((if h : ∃ n, isFirstHitNeg 1 (prefWord s n) then Classical.choose h else 0) + i)) ∈ hitSet k} ⊆
        hitSet (k + 1) := by
      rintro s ⟨hs, ⟨m, hm⟩⟩
      have hs' : ∃ n, isFirstHitNeg 1 (prefWord s n) := hs
      let n := if h : ∃ n, isFirstHitNeg 1 (prefWord s n) then Classical.choose h else 0
      have hn : isFirstHitNeg 1 (prefWord s n) := by
        dsimp only [n]; rw [dite_eq_left_of_eq_true (eq_true hs')]; exact Classical.choose_spec hs'
      refine ⟨n + m, ?_⟩
      rw [walkNat_add, ← wordSum_prefWord, hn.1, hm]
      push_cast; ring
    have hle1 : fairProd ℕ (hitSet (k + 1)) ≤ 1 := prob_le_one
    have hge1 : 1 ≤ fairProd ℕ (hitSet (k + 1)) := by
      rw [← hE]; exact measure_mono hsub
    exact le_antisymm hle1 hge1

theorem fairProd_hitAll : fairProd ℕ hitAll = 1 := by
  have hcompl : fairProd ℕ hitAllᶜ = 0 := by
    unfold hitAll
    rw [Set.compl_iInter]
    refine le_antisymm ?_ (bot_le)
    calc fairProd ℕ (⋃ k, (hitSet k)ᶜ)
        ≤ ∑' k : ℕ, fairProd ℕ (hitSet k)ᶜ := measure_iUnion_le _
      _ = ∑' _k : ℕ, 0 := by
          congr 1; funext k
          rw [prob_compl_eq_one_sub (measurableSet_hitSet k), fairProd_hitSet k, tsub_self]
      _ = 0 := by simp
  have h1 := prob_compl_eq_one_sub (μ := fairProd ℕ) measurableSet_hitAll
  rw [hcompl] at h1
  exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp h1.symm)

/-- Strong Markov shift at `hitTime k`: for any measurable `E : Set (ℕ → Bool)`,
`fairProd ℕ {s ∈ hitSet k | (fun i => s (hitTime k s + i)) ∈ E} = fairProd ℕ E`. -/
theorem fairProd_shift_hitTime (k : ℕ) {E : Set (ℕ → Bool)} (hE : MeasurableSet E) :
    fairProd ℕ {s ∈ hitSet k | (fun i => s (hitTime k s + i)) ∈ E} = fairProd ℕ E := by
  classical
  have h := strong_markov_prefixFree (isFirstHitNeg k) (isFirstHitNeg_prefixFree k) (by
    have heq : {s : ℕ → Bool | ∃ n, isFirstHitNeg k (prefWord s n)} = hitSet k := by
      ext s; exact (hitSet_iff_exists_firstHitNeg k s).symm
    rw [heq]; exact fairProd_hitSet k) E hE
  convert h using 2
  ext s
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hs, hsh⟩
    have hs' : ∃ n, isFirstHitNeg k (prefWord s n) := (hitSet_iff_exists_firstHitNeg k s).mp hs
    refine ⟨hs', ?_⟩
    have hτ_eq : (if h : ∃ n, isFirstHitNeg k (prefWord s n) then Classical.choose h else 0) = hitTime k s := by
      rw [dite_eq_left_of_eq_true (eq_true hs')]
      have hch := Classical.choose_spec hs'
      have hht := hitTime_spec hs
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hht.2 _ hlt; have hch1 := hch.1; rw [wordSum_prefWord] at hch1; omega
      · have := hch.2 (hitTime k s) (by rw [prefWord_length]; exact hgt)
        rw [prefWord_take s hgt.le, wordSum_prefWord] at this; omega
    rwa [hτ_eq]
  · rintro ⟨hs', hsh⟩
    have hs : s ∈ hitSet k := (hitSet_iff_exists_firstHitNeg k s).mpr hs'
    refine ⟨hs, ?_⟩
    have hτ_eq : (if h : ∃ n, isFirstHitNeg k (prefWord s n) then Classical.choose h else 0) = hitTime k s := by
      rw [dite_eq_left_of_eq_true (eq_true hs')]
      have hch := Classical.choose_spec hs'
      have hht := hitTime_spec hs
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hht.2 _ hlt; have hch1 := hch.1; rw [wordSum_prefWord] at hch1; omega
      · have := hch.2 (hitTime k s) (by rw [prefWord_length]; exact hgt)
        rw [prefWord_take s hgt.le, wordSum_prefWord] at this; omega
    rwa [← hτ_eq]

/-- **Number of minimum-ending prefixes of depth `k` (`1 + d_k`):**
For `s : ℕ → Bool` and `k : ℕ`, `minVisitCount k s` counts all `n ∈ [T_k, T_{k+1})`
with `walkNat s n = -k` (equivalently, all `n : ℕ` with `walkNat s n = -k` and
`∀ t ≤ n, -k ≤ walkNat s t`). Equals `1 + d_k` from Lemma 5.5! -/
noncomputable def minVisitCount (k : ℕ) (s : ℕ → Bool) : ℕ := by
  classical
  exact ((Finset.range (hitTime (k + 1) s)).filter (fun n => walkNat s n = -(k : ℤ))).card

/-- Exact characterization of the counted times: for `s ∈ hitAll`,
`n < hitTime (k + 1) s ∧ walkNat s n = -k` iff `walkNat s n = -k ∧ ∀ t ≤ n, -k ≤ walkNat s t`! -/
lemma mem_minVisits_iff {k : ℕ} {s : ℕ → Bool} (hs : s ∈ hitAll) (n : ℕ) :
    (n < hitTime (k + 1) s ∧ walkNat s n = -(k : ℤ)) ↔
    (walkNat s n = -(k : ℤ) ∧ ∀ t ≤ n, -(k : ℤ) ≤ walkNat s t) := by
  have hk1 : s ∈ hitSet (k + 1) := Set.mem_iInter.mp hs (k + 1)
  have hsp := hitTime_spec hk1
  constructor
  · rintro ⟨hlt, hwn⟩
    refine ⟨hwn, fun t ht => ?_⟩
    have hgt := hsp.2 t (lt_of_le_of_lt ht hlt)
    omega
  · rintro ⟨hwn, hge⟩
    refine ⟨?_, hwn⟩
    by_contra hle
    push Not at hle
    have := hge (hitTime (k + 1) s) hle
    rw [hsp.1] at this
    omega

/-- `minVisitCount k s = minVisitCount 0 (fun i => s (hitTime k s + i))` for `s ∈ hitAll`! -/
lemma minVisitCount_eq_shift (k : ℕ) {s : ℕ → Bool} (hs : s ∈ hitAll) :
    minVisitCount k s = minVisitCount 0 (fun i => s (hitTime k s + i)) := by
  classical
  have hk : s ∈ hitSet k := Set.mem_iInter.mp hs k
  have hk1 : s ∈ hitSet (k + 1) := Set.mem_iInter.mp hs (k + 1)
  have hsp_k := hitTime_spec hk
  have hsp_k1 := hitTime_spec hk1
  set s' : ℕ → Bool := fun i => s (hitTime k s + i)
  have hTk_lt : hitTime k s < hitTime (k + 1) s := by
    by_contra hge
    push Not at hge
    have hgt := hsp_k.2 (hitTime (k + 1) s) (by
      rcases lt_or_eq_of_le hge with hlt | heq
      · exact hlt
      · rw [heq] at hsp_k1; omega)
    omega
  have hs'_hit1 : s' ∈ hitSet 1 := by
    refine ⟨hitTime (k + 1) s - hitTime k s, ?_⟩
    have hadd := walkNat_add s (hitTime k s) (hitTime (k + 1) s - hitTime k s)
    rw [Nat.add_sub_of_le hTk_lt.le, hsp_k.1, hsp_k1.1] at hadd
    dsimp only [s']; push_cast at hadd ⊢; omega
  have hT_rel : hitTime (k + 1) s = hitTime k s + hitTime 1 s' := by
    have hsp' := hitTime_spec hs'_hit1
    have hle1 : hitTime (k + 1) s ≤ hitTime k s + hitTime 1 s' := by
      by_contra hgt
      have hgt' := hsp_k1.2 (hitTime k s + hitTime 1 s') (by omega)
      rw [walkNat_add, hsp_k.1] at hgt'
      change -(k + 1 : ℕ) < -(k : ℤ) + walkNat s' (hitTime 1 s') at hgt'
      rw [hsp'.1] at hgt'; push_cast at hgt'; omega
    have hle2 : hitTime k s + hitTime 1 s' ≤ hitTime (k + 1) s := by
      by_contra hgt
      have hgt' := hsp'.2 (hitTime (k + 1) s - hitTime k s) (by omega)
      have hadd := walkNat_add s (hitTime k s) (hitTime (k + 1) s - hitTime k s)
      rw [Nat.add_sub_of_le hTk_lt.le, hsp_k.1, hsp_k1.1] at hadd
      change -(k + 1 : ℕ) = -(k : ℤ) + walkNat s' (hitTime (k + 1) s - hitTime k s) at hadd
      change -(1 : ℤ) < walkNat s' (hitTime (k + 1) s - hitTime k s) at hgt'
      push_cast at hadd; omega
    omega
  unfold minVisitCount
  simp only [zero_add]
  refine Finset.card_bij (fun n _ => n - hitTime k s) ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    have hge : hitTime k s ≤ n := by
      by_contra hlt; have := hsp_k.2 n (by omega); omega
    refine ⟨by omega, ?_⟩
    have hadd := walkNat_add s (hitTime k s) (n - hitTime k s)
    rw [Nat.add_sub_of_le hge, hsp_k.1, hn.2] at hadd
    change -(k : ℤ) = -(k : ℤ) + walkNat s' (n - hitTime k s) at hadd; omega
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hn₁ hn₂
    have h1 : hitTime k s ≤ n₁ := by by_contra hlt; have := hsp_k.2 n₁ (by omega); omega
    have h2 : hitTime k s ≤ n₂ := by by_contra hlt; have := hsp_k.2 n₂ (by omega); omega
    omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    refine ⟨hitTime k s + m, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [walkNat_add, hsp_k.1]
    change -(k : ℤ) + walkNat s' m = -(k : ℤ)
    rw [hm.2]; ring

lemma measurable_hitTime (k : ℕ) : Measurable (hitTime k) := by
  classical
  refine measurable_to_countable' (fun n => ?_)
  by_cases hn0 : n = 0
  · subst hn0
    have heq : hitTime k ⁻¹' {0} = (hitSet k)ᶜ ∪ ((fun s => walkNat s 0) ⁻¹' {-(k : ℤ)}) := by
      ext s
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_compl_iff]
      by_cases hs : s ∈ hitSet k
      · simp only [hs, not_true_eq_false, false_or]
        constructor
        · intro h; rw [← h]; exact (hitTime_spec hs).1
        · intro h0
          by_contra hne
          have := (hitTime_spec hs).2 0 (Nat.pos_of_ne_zero hne)
          omega
      · simp only [hs, not_false_eq_true, true_or, iff_true]
        have hns : ¬ ∃ n : ℕ, walkNat s n = -(k : ℤ) := hs
        unfold hitTime; rw [dite_eq_right_of_eq_false (eq_false hns)]
    rw [heq]
    exact (measurableSet_hitSet k).compl.union ((measurable_walkNat 0) (measurableSet_singleton _))
  · have heq : hitTime k ⁻¹' {n} =
        ((fun s => walkNat s n) ⁻¹' {-(k : ℤ)}) ∩
        ⋂ t ∈ Finset.range n, ((fun s => walkNat s t) ⁻¹' Set.Ioi (-(k : ℤ))) := by
      ext s
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_range, Set.mem_Ioi]
      constructor
      · intro h
        have hs : s ∈ hitSet k := by
          by_contra hns
          have hns' : ¬ ∃ m : ℕ, walkNat s m = -(k : ℤ) := hns
          unfold hitTime at h; rw [dite_eq_right_of_eq_false (eq_false hns')] at h
          exact hn0 h.symm
        have hsp := hitTime_spec hs
        rw [h] at hsp; exact hsp
      · rintro ⟨hwn, hmin⟩
        have hs : s ∈ hitSet k := ⟨n, hwn⟩
        have hsp := hitTime_spec hs
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hmin (hitTime k s) hlt; omega
        · have := hsp.2 n hgt; omega
    rw [heq]
    exact ((measurable_walkNat n) (measurableSet_singleton _)).inter
      (Finset.measurableSet_biInter (Finset.range n) (fun t _ => (measurable_walkNat t) measurableSet_Ioi))

lemma measurable_minVisitCount (k : ℕ) : Measurable (minVisitCount k) := by
  classical
  refine measurable_to_countable' (fun c => ?_)
  have heq : minVisitCount k ⁻¹' {c} =
      ⋃ M : ℕ, ((hitTime (k + 1) ⁻¹' {M}) ∩
        ((fun s => ((Finset.range M).filter (fun n => walkNat s n = -(k : ℤ))).card) ⁻¹' {c})) := by
    ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff, minVisitCount]
    constructor
    · intro h; exact ⟨hitTime (k + 1) s, rfl, h⟩
    · rintro ⟨M, rfl, h⟩; exact h
  rw [heq]
  refine MeasurableSet.iUnion (fun M => ((measurable_hitTime (k + 1)) (measurableSet_singleton _)).inter ?_)
  have hmeas_card : Measurable (fun s : ℕ → Bool =>
      ((Finset.range M).filter (fun n => walkNat s n = -(k : ℤ))).card) := by
    have hrew : (fun s : ℕ → Bool => ((Finset.range M).filter (fun n => walkNat s n = -(k : ℤ))).card) =
        fun s => ∑ n ∈ Finset.range M, if walkNat s n = -(k : ℤ) then 1 else 0 := by
      funext s; rw [Finset.card_filter]
    rw [hrew]
    refine Finset.measurable_sum _ (fun n _ => ?_)
    exact Measurable.ite ((measurable_walkNat n) (measurableSet_singleton _)) measurable_const measurable_const
  exact hmeas_card (measurableSet_singleton _)

/-- **Exact geometric law of `minVisitCount 0` (`1 + d_0 ~ Geom₁(1/2)`):**
For every `a : ℕ`, `fairProd ℕ {s | minVisitCount 0 s = a + 1} = (2⁻¹) ^ (a + 1)`
and `fairProd ℕ {s | minVisitCount 0 s = 0} = 0`! -/
theorem fairProd_minVisitCount_zero (a : ℕ) :
    fairProd ℕ {s | minVisitCount 0 s = a + 1} = (2⁻¹ : ℝ≥0∞) ^ (a + 1) := by
  classical
  -- Step 1: On `hitSet 1`, if `s 0 = false`, then `hitTime 1 s = 1` and `minVisitCount 0 s = 1`!
  -- If `s 0 = true`, let `τ_ret` be the first positive return to `0` (`s[0] = true` followed by
  -- `isFirstHitNeg 1` on `s[1..]`). Then `minVisitCount 0 s = 1 + minVisitCount 0 (shift_{τ_ret} s)`!
  let Pret : List Bool → Prop := fun w =>
    ∃ (u : List Bool), w = true :: u ∧ isFirstHitNeg 1 u
  have hPret_pf : ∀ (w : List Bool) (k : ℕ), k < w.length → Pret w → ¬ Pret (w.take k) := by
    rintro w k hlt ⟨u, rfl, hu⟩ ⟨u', htake, hu'⟩
    cases k with
    | zero => simp at htake
    | succ k' =>
      simp only [List.take_succ_cons, List.cons.injEq] at htake
      have hk'_lt : k' < u.length := by simp at hlt; omega
      have hbad := isFirstHitNeg_prefixFree 1 u k' hk'_lt hu
      rw [htake.2] at hbad; exact hbad hu'
  -- `Pret` is satisfied with probability `1/2` (exactly on `{s | s 0 = true} ∩ {shift 1 ∈ hitSet 1}`)!
  -- To apply `strong_markov_prefixFree` directly, extend `Pret` to a total probability-1
  -- prefix-free stopping time `Pstep`: either `[false]` (length 1) or `true :: u` with `isFirstHitNeg 1 u`!
  let Pstep : List Bool → Prop := fun w => w = [false] ∨ Pret w
  have hPstep_pf : ∀ (w : List Bool) (k : ℕ), k < w.length → Pstep w → ¬ Pstep (w.take k) := by
    intro w k hlt hw htk
    rcases hw with rfl | hpr
    · have hk0 : k = 0 := by simp at hlt; omega
      subst hk0
      rcases htk with h1 | ⟨u, h1, _⟩ <;> simp at h1
    · rcases htk with hf | hpr'
      · rcases hpr with ⟨u, rfl, _⟩
        cases k with
        | zero => simp at hf
        | succ k' => simp at hf
      · exact hPret_pf w k hlt hpr hpr'
  have hPstep_prob : fairProd ℕ {s | ∃ n, Pstep (prefWord s n)} = 1 := by
    have hsub : {s : ℕ → Bool | s 0 = false} ∪
        ({s | s 0 = true} ∩ {s | (fun i => s (1 + i)) ∈ hitSet 1}) ⊆
        {s | ∃ n, Pstep (prefWord s n)} := by
      intro s hs
      rcases hs with hf | ⟨ht, hh⟩
      · change s 0 = false at hf
        refine ⟨1, Or.inl ?_⟩
        simp only [prefWord, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, hf]
      · change s 0 = true at ht
        obtain ⟨n, hn⟩ := (hitSet_iff_exists_firstHitNeg 1 _).mp hh
        refine ⟨n + 1, Or.inr ⟨prefWord (fun i => s (1 + i)) n, ?_, hn⟩⟩
        apply List.ext_getElem
        · simp only [prefWord, List.length_ofFn, List.length_cons]
        · intro i hi1 hi2
          cases i with
          | zero => simp only [prefWord, List.getElem_ofFn, List.getElem_cons_zero, ht]
          | succ j => simp only [prefWord, List.getElem_ofFn, List.getElem_cons_succ, Nat.add_comm 1 j]
    have hdisj : Disjoint {s : ℕ → Bool | s 0 = false}
        ({s | s 0 = true} ∩ {s | (fun i => s (1 + i)) ∈ hitSet 1}) := by
      rw [Set.disjoint_left]; intro s h1 h2; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff] at h1 h2
      rw [h1] at h2; cases h2.1
    have hmeas1 : MeasurableSet {s : ℕ → Bool | s 0 = false} := by
      change MeasurableSet ((fun s : ℕ → Bool => s 0) ⁻¹' {false})
      exact (measurable_pi_apply 0) (measurableSet_singleton false)
    have hmeas2 : MeasurableSet ({s : ℕ → Bool | s 0 = true} ∩ {s | (fun i => s (1 + i)) ∈ hitSet 1}) := by
      have hm1 : MeasurableSet {s : ℕ → Bool | s 0 = true} := by
        change MeasurableSet ((fun s : ℕ → Bool => s 0) ⁻¹' {true})
        exact (measurable_pi_apply 0) (measurableSet_singleton true)
      have hm2 : MeasurableSet {s : ℕ → Bool | (fun i => s (1 + i)) ∈ hitSet 1} := by
        change MeasurableSet ((fun s : ℕ → Bool => fun i => s (1 + i)) ⁻¹' hitSet 1)
        exact (Measurable.of_eval (fun i : ℕ => measurable_pi_apply (1 + i))) (measurableSet_hitSet 1)
      exact hm1.inter hm2
    have hval1 : fairProd ℕ {s | s 0 = false} = 2⁻¹ := by
      have heq : {s : ℕ → Bool | s 0 = false} = cyl {0} (fun _ => false) := by ext s; simp [cyl]
      rw [heq, fairProd_cyl]; simp
    have hval2 : fairProd ℕ ({s | s 0 = true} ∩ {s | (fun i => s (1 + i)) ∈ hitSet 1}) = 2⁻¹ := by
      let B₁ : Set ({i : ℕ // i < 1} → Bool) := {f | f ⟨0, by omega⟩ = true}
      let B₂ : Set ({i : ℕ // ¬ i < 1} → Bool) := {g | (fun i => g ⟨1 + i, by omega⟩) ∈ hitSet 1}
      have hB₁ : MeasurableSet B₁ := MeasurableSet.of_discrete
      have hB₂ : MeasurableSet B₂ :=
        (Measurable.of_eval (fun i : ℕ => measurable_pi_apply (⟨1 + i, by omega⟩ : {j : ℕ // ¬ j < 1}))) (measurableSet_hitSet 1)
      have heq : ({s : ℕ → Bool | s 0 = true} ∩ {s | (fun i => s (1 + i)) ∈ hitSet 1}) =
          {s | (fun x : {i : ℕ // i < 1} => s x.1) ∈ B₁} ∩
          {s | (fun x : {i : ℕ // ¬ i < 1} => s x.1) ∈ B₂} := by ext s; rfl
      rw [heq, fairProd_inter_indep (· < 1) hB₁ hB₂]
      have hv1 : fairProd {i : ℕ // i < 1} B₁ = 2⁻¹ := by
        have h : B₁ = cyl {⟨0, by omega⟩} (fun _ => true) := by ext f; simp [B₁, cyl]
        rw [h, fairProd_cyl]; simp
      have hv2 : fairProd {i : ℕ // ¬ i < 1} B₂ = 1 := by
        have hinj : Function.Injective (fun i : ℕ => (⟨1 + i, by omega⟩ : {j : ℕ // ¬ j < 1})) := by
          intro x y h; have := congrArg Subtype.val h; dsimp only at this; omega
        rw [show B₂ = (fun g : {j : ℕ // ¬ j < 1} → Bool => fun i => g ⟨1 + i, by omega⟩) ⁻¹' hitSet 1 from rfl,
            ← Measure.map_apply (Measurable.of_eval (fun i : ℕ => measurable_pi_apply (⟨1 + i, by omega⟩ : {j : ℕ // ¬ j < 1}))) (measurableSet_hitSet 1),
            fairProd_map_comp_inj hinj, fairProd_hitSet_one]
      rw [hv1, hv2, mul_one]
    have hsum : fairProd ℕ ({s | s 0 = false} ∪ ({s | s 0 = true} ∩ {s | (fun i => s (1 + i)) ∈ hitSet 1})) = 1 := by
      rw [measure_union hdisj hmeas2, hval1, hval2]
      have : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 2 * 2⁻¹ := by ring
      rw [this, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    exact le_antisymm prob_le_one (hsum ▸ measure_mono hsub)
  -- Induction on `a : ℕ`!
  induction a with
  | zero =>
    -- `{minVisitCount 0 s = 1}` equals `{s 0 = false}` up to null set `(hitSet 1)ᶜ`!
    have hiff : ∀ s ∈ hitSet 1, minVisitCount 0 s = 1 ↔ s 0 = false := by
      intro s hs
      have hsp := hitTime_spec hs
      constructor
      · intro hcard
        by_contra hne
        have ht : s 0 = true := by cases h : s 0 <;> simp_all
        have h0_lt : 0 < hitTime 1 s := by
          by_contra h0; have : hitTime 1 s = 0 := by omega
          rw [this, walkNat_zero] at hsp; omega
        have h1_lt : 1 < hitTime 1 s := by
          by_contra h1
          have : hitTime 1 s = 1 := by omega
          rw [this, walkNat_succ, walkNat_zero, ht] at hsp; simp [signVal] at hsp
        -- Between `1` (height `+1`) and `hitTime 1 s` (height `-1`), walk MUST hit `0` at some `t ∈ [1, hitTime 1 s)`!
        obtain ⟨t, ht1, ht2, hteq⟩ := walkNat_exists_hit_down s (target := 0) (show 1 ≤ hitTime 1 s by omega)
          (by rw [walkNat_succ, walkNat_zero, ht]; simp [signVal]) (by omega)
        have ht_lt : t < hitTime 1 s := by
          by_contra hge; have heq : t = hitTime 1 s := by omega
          rw [heq] at hteq; have h1 := hsp.1; omega
        have hsub : ({0, t} : Finset ℕ) ⊆ (Finset.range (hitTime 1 s)).filter (fun n => walkNat s n = 0) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h0_lt, walkNat_zero s⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_lt, hteq⟩
        have h2 : 2 ≤ minVisitCount 0 s := by
          unfold minVisitCount
          calc 2 = ({0, t} : Finset ℕ).card := (Finset.card_pair (by omega)).symm
            _ ≤ ((Finset.range (hitTime 1 s)).filter (fun n => walkNat s n = 0)).card := Finset.card_le_card hsub
        omega
      · intro hf
        have hT1 : hitTime 1 s = 1 := by
          have hle : hitTime 1 s ≤ 1 := by
            by_contra hgt
            have := hsp.2 1 (by omega)
            rw [walkNat_succ, walkNat_zero, hf] at this; simp [signVal] at this
          have hge : 1 ≤ hitTime 1 s := by
            by_contra hlt; have : hitTime 1 s = 0 := by omega
            rw [this, walkNat_zero] at hsp; omega
          omega
        unfold minVisitCount; rw [show 0 + 1 = 1 from rfl, hT1]
        have hfilt : (Finset.range 1).filter (fun n => walkNat s n = -(0 : ℕ)) = {0} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Nat.cast_zero, neg_zero]
          exact ⟨fun h => by omega, fun h => by subst h; exact ⟨by omega, walkNat_zero s⟩⟩
        rw [hfilt, Finset.card_singleton]
    have hcompl1 : fairProd ℕ (hitSet 1)ᶜ = 0 := by
      rw [prob_compl_eq_one_sub (measurableSet_hitSet 1), fairProd_hitSet_one, tsub_self]
    have hmeas_eq : fairProd ℕ {s | minVisitCount 0 s = 1} = fairProd ℕ {s | s 0 = false} := by
      have hdiff1 : fairProd ℕ ({s | minVisitCount 0 s = 1} ∩ hitSet 1) =
          fairProd ℕ {s | minVisitCount 0 s = 1} := measure_inter_eq_of_compl_zero hcompl1
      have hdiff2 : fairProd ℕ ({s | s 0 = false} ∩ hitSet 1) =
          fairProd ℕ {s | s 0 = false} := measure_inter_eq_of_compl_zero hcompl1
      rw [← hdiff1, ← hdiff2]
      congr 1; ext s; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨(hiff s h2).mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(hiff s h2).mpr h1, h2⟩⟩
    rw [hmeas_eq]
    have heq : {s : ℕ → Bool | s 0 = false} = cyl {0} (fun _ => false) := by ext s; simp [cyl]
    rw [heq, fairProd_cyl]; simp
  | succ a iha =>
    let R : ℕ → Set (ℕ → Bool) := fun n => {s | Pret (prefWord s n)}
    let E : Set (ℕ → Bool) := (minVisitCount 0 ⁻¹' {a + 1}) ∩ hitSet 1
    have hcompl1 : fairProd ℕ (hitSet 1)ᶜ = 0 := by
      rw [prob_compl_eq_one_sub (measurableSet_hitSet 1), fairProd_hitSet_one, tsub_self]
    have hE_meas : MeasurableSet E :=
      ((measurable_minVisitCount 0) (measurableSet_singleton _)).inter (measurableSet_hitSet 1)
    have hE_val : fairProd ℕ E = (2⁻¹ : ℝ≥0∞) ^ (a + 1) := by
      rw [measure_inter_eq_of_compl_zero hcompl1]; exact iha
    have hRn_spec : ∀ n s, s ∈ R n →
        s 0 = true ∧ 2 ≤ n ∧ walkNat s n = 0 ∧ ∀ t, 1 ≤ t → t < n → 0 < walkNat s t := by
      rintro n s ⟨u, hwu, hu1, hu2⟩
      have hlen : n = u.length + 1 := by
        have := congrArg List.length hwu; simp only [prefWord, List.length_ofFn, List.length_cons] at this; exact this
      have hs0 : s 0 = true := by
        have := congrArg (fun l => l[0]?) hwu
        simp only [prefWord, List.getElem?_ofFn, show 0 < n by omega, dite_true, List.getElem?_cons_zero] at this
        exact Option.some.inj this
      have hpref_sh : prefWord (fun i => s (1 + i)) u.length = u := by
        apply List.ext_getElem
        · simp only [prefWord, List.length_ofFn]
        · intro i hi1 hi2
          have := congrArg (fun l => l[i + 1]?) hwu
          have hL : (prefWord s n)[i + 1]? = some (s (i + 1)) := by
            simp only [prefWord, List.getElem?_ofFn, show i + 1 < n by omega, dite_true]
          have hR : (true :: u)[i + 1]? = some u[i] := by simp [hi2]
          rw [hL, hR] at this
          simp only [prefWord, List.getElem_ofFn, Nat.add_comm 1 i]
          exact Option.some.inj this
      have hu_ge1 : 1 ≤ u.length := by
        by_contra h0; have : u = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst this; simp [wordSum] at hu1
      refine ⟨hs0, by omega, ?_, ?_⟩
      · rw [show n = 1 + u.length by omega, walkNat_add, walkNat_succ, walkNat_zero, hs0,
            ← wordSum_prefWord, hpref_sh, hu1]; simp [signVal]
      · intro t ht1 htn
        rw [show t = 1 + (t - 1) by omega, walkNat_add, walkNat_succ, walkNat_zero, hs0,
            ← wordSum_prefWord, ← prefWord_take (fun i => s (1 + i)) (show t - 1 ≤ u.length by omega), hpref_sh]
        have h := hu2 (t - 1) (by omega)
        simp only [signVal, ite_true, zero_add, Nat.cast_one] at h ⊢
        omega
    have hRn_count : ∀ n s, s ∈ R n → (fun i => s (n + i)) ∈ hitSet 1 →
        s ∈ hitSet 1 ∧ minVisitCount 0 s = 1 + minVisitCount 0 (fun i => s (n + i)) := by
      intro n s hRn hsh
      obtain ⟨_, hn2, hwn, hpos⟩ := hRn_spec n s hRn
      set s' := fun i => s (n + i)
      have hsp' := hitTime_spec hsh
      have hs1 : s ∈ hitSet 1 := ⟨n + hitTime 1 s', by
        rw [walkNat_add, hwn]; exact (zero_add _).trans hsp'.1⟩
      have hsp := hitTime_spec hs1
      have hT_eq : hitTime 1 s = n + hitTime 1 s' := by
        have hle1 : hitTime 1 s ≤ n + hitTime 1 s' := by
          by_contra hgt
          have := hsp.2 (n + hitTime 1 s') (by omega)
          rw [walkNat_add, hwn] at this; change -(1 : ℤ) < 0 + walkNat s' (hitTime 1 s') at this
          rw [hsp'.1] at this; omega
        have hle2 : n + hitTime 1 s' ≤ hitTime 1 s := by
          by_contra hgt
          by_cases hlt_n : hitTime 1 s < n
          · by_cases h0 : hitTime 1 s = 0
            · rw [h0, walkNat_zero] at hsp; omega
            · have := hpos (hitTime 1 s) (by omega) hlt_n; omega
          · have := hsp'.2 (hitTime 1 s - n) (by omega)
            have hadd := walkNat_add s n (hitTime 1 s - n)
            rw [Nat.add_sub_of_le (by omega), hwn, hsp.1] at hadd
            change -(1 : ℤ) = 0 + walkNat s' (hitTime 1 s - n) at hadd
            change -(1 : ℤ) < walkNat s' (hitTime 1 s - n) at this; omega
        omega
      refine ⟨hs1, ?_⟩
      unfold minVisitCount
      simp only [zero_add]
      rw [hT_eq]
      have hset : (Finset.range (n + hitTime 1 s')).filter (fun t => walkNat s t = -(0 : ℕ)) =
          insert 0 (((Finset.range (hitTime 1 s')).filter (fun m => walkNat s' m = -(0 : ℕ))).image (fun m => n + m)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image, Nat.cast_zero, neg_zero]
        constructor
        · rintro ⟨hlt, hwt⟩
          by_cases ht0 : t = 0
          · left; exact ht0
          · right
            have hge : n ≤ t := by
              by_contra hlt_n; have := hpos t (by omega) (by omega); omega
            refine ⟨t - n, ⟨by omega, ?_⟩, by omega⟩
            have hadd := walkNat_add s n (t - n)
            rw [Nat.add_sub_of_le hge, hwn, hwt] at hadd
            change (0 : ℤ) = 0 + walkNat s' (t - n) at hadd; omega
        · rintro (rfl | ⟨m, ⟨hm1, hm2⟩, rfl⟩)
          · exact ⟨by omega, walkNat_zero s⟩
          · refine ⟨by omega, ?_⟩
            rw [walkNat_add, hwn]; exact (zero_add _).trans hm2
      rw [hset, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (fun x y h => by omega)]
      · change ((Finset.range (hitTime 1 s')).filter (fun m => walkNat s' m = -(0 : ℕ))).card + 1 =
          1 + ((Finset.range (hitTime 1 s')).filter (fun m => walkNat s' m = -(0 : ℕ))).card
        omega
      · simp only [Finset.mem_image, not_exists, not_and]; intro m _ hm; omega
    have hunion_eq : {s | minVisitCount 0 s = a + 2} ∩ hitSet 1 =
        ⋃ n : ℕ, (R n ∩ {s | (fun i => s (n + i)) ∈ E}) := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, E]
      constructor
      · rintro ⟨hcnt, hs1⟩
        have hsp := hitTime_spec hs1
        have hs0 : s 0 = true := by
          cases h : s 0
          · exfalso
            have hT1 : hitTime 1 s = 1 := by
              have hle : hitTime 1 s ≤ 1 := by
                by_contra hgt; have := hsp.2 1 (by omega)
                rw [walkNat_succ, walkNat_zero, h] at this; simp [signVal] at this
              have hge : 1 ≤ hitTime 1 s := by
                by_contra hlt; have : hitTime 1 s = 0 := by omega
                rw [this, walkNat_zero] at hsp; omega
              omega
            unfold minVisitCount at hcnt; rw [show 0 + 1 = 1 from rfl, hT1] at hcnt
            have hf : (Finset.range 1).filter (fun n => walkNat s n = -(0 : ℕ)) = {0} := by
              ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Nat.cast_zero, neg_zero]
              exact ⟨fun h => by omega, fun h => by subst h; exact ⟨by omega, walkNat_zero s⟩⟩
            rw [hf, Finset.card_singleton] at hcnt; omega
          · rfl
        have h1_lt : 1 < hitTime 1 s := by
          by_contra hle
          have h0 : hitTime 1 s ≠ 0 := by intro h0; rw [h0, walkNat_zero] at hsp; omega
          have : hitTime 1 s = 1 := by omega
          rw [this, walkNat_succ, walkNat_zero, hs0] at hsp; simp [signVal] at hsp
        have hsh1_hit : (fun i => s (1 + i)) ∈ hitSet 1 := by
          obtain ⟨t, ht1, ht2, hteq⟩ := walkNat_exists_hit_down s (target := 0) (show 1 ≤ hitTime 1 s by omega)
            (by rw [walkNat_succ, walkNat_zero, hs0]; simp [signVal]) (by omega)
          refine ⟨t - 1, ?_⟩
          have hadd := walkNat_add s 1 (t - 1)
          rw [Nat.add_sub_of_le ht1, walkNat_succ, walkNat_zero, hs0, hteq] at hadd
          simp only [signVal, ite_true, zero_add] at hadd
          simp only [Nat.cast_one]; omega
        obtain ⟨m, hm⟩ := (hitSet_iff_exists_firstHitNeg 1 _).mp hsh1_hit
        have hR : s ∈ R (m + 1) := by
          refine ⟨prefWord (fun i => s (1 + i)) m, ?_, hm⟩
          apply List.ext_getElem
          · simp only [prefWord, List.length_ofFn, List.length_cons]
          · intro i hi1 hi2
            cases i with
            | zero => simp only [prefWord, List.getElem_ofFn, List.getElem_cons_zero, hs0]
            | succ j => simp only [prefWord, List.getElem_ofFn, List.getElem_cons_succ, Nat.add_comm 1 j]
        obtain ⟨_, hn2, hwn, hpos⟩ := hRn_spec (m + 1) s hR
        have hsh_hit : (fun i => s (m + 1 + i)) ∈ hitSet 1 := by
          have hle : m + 1 ≤ hitTime 1 s := by
            by_contra hgt
            have h0 : hitTime 1 s ≠ 0 := by intro h0; rw [h0, walkNat_zero] at hsp; omega
            have := hpos (hitTime 1 s) (by omega) (by omega); omega
          refine ⟨hitTime 1 s - (m + 1), ?_⟩
          have hadd := walkNat_add s (m + 1) (hitTime 1 s - (m + 1))
          rw [Nat.add_sub_of_le hle, hwn, hsp.1] at hadd
          omega
        have hcnt_rel := (hRn_count (m + 1) s hR hsh_hit).2
        refine ⟨m + 1, hR, by omega, hsh_hit⟩
      · rintro ⟨n, hRn, hcnt', hsh⟩
        have h := hRn_count n s hRn hsh
        exact ⟨by omega, h.1⟩
    have hR_uniq : ∀ s n₁ n₂, s ∈ R n₁ → s ∈ R n₂ → n₁ = n₂ := by
      intro s n₁ n₂ h1 h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hbad := hPret_pf (prefWord s n₂) n₁ (by rw [prefWord_length]; exact hlt) h2
        rw [prefWord_take s hlt.le] at hbad; exact hbad h1
      · have hbad := hPret_pf (prefWord s n₁) n₂ (by rw [prefWord_length]; exact hgt) h1
        rw [prefWord_take s hgt.le] at hbad; exact hbad h2
    have hdisjR : Pairwise (fun n₁ n₂ => Disjoint (R n₁ ∩ {s | (fun i => s (n₁ + i)) ∈ E})
        (R n₂ ∩ {s | (fun i => s (n₂ + i)) ∈ E})) := by
      intro n₁ n₂ hne; rw [Set.disjoint_left]; intro s h1 h2; exact hne (hR_uniq s n₁ n₂ h1.1 h2.1)
    have hR_meas : ∀ n, MeasurableSet (R n) := by
      intro n
      have heq : R n = ⋃ w ∈ (allWords n).filter Pret, prefCyl w := by
        ext s; simp only [R, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
          mem_allWords_iff, prefCyl]
        constructor
        · intro hP; exact ⟨prefWord s n, ⟨prefWord_length s n, hP⟩, by rw [prefWord_length]⟩
        · rintro ⟨w, ⟨hlen, hP⟩, hpc⟩; rw [hlen] at hpc; rw [hpc]; exact hP
      rw [heq]
      exact Finset.measurableSet_biUnion ((allWords n).filter Pret) (fun _ _ => measurableSet_prefCyl _)
    have hterm_val : ∀ n, fairProd ℕ (R n ∩ {s | (fun i => s (n + i)) ∈ E}) =
        fairProd ℕ (R n) * fairProd ℕ E := by
      intro n
      let B₁ : Set ({i : ℕ // i < n} → Bool) := {f | Pret (List.ofFn (fun i : Fin n => f ⟨i.1, i.2⟩))}
      let B₂ : Set ({i : ℕ // ¬ i < n} → Bool) := {g | (fun i => g ⟨n + i, by omega⟩) ∈ E}
      have hB₁ : MeasurableSet B₁ := MeasurableSet.of_discrete
      have hB₂ : MeasurableSet B₂ :=
        (Measurable.of_eval (fun i : ℕ => measurable_pi_apply (⟨n + i, by omega⟩ : {j : ℕ // ¬ j < n}))) hE_meas
      have heq : R n ∩ {s | (fun i => s (n + i)) ∈ E} =
          {s | (fun x : {i : ℕ // i < n} => s x.1) ∈ B₁} ∩
          {s | (fun x : {i : ℕ // ¬ i < n} => s x.1) ∈ B₂} := by ext s; rfl
      rw [heq, fairProd_inter_indep (· < n) hB₁ hB₂]
      congr 1
      · rw [← fairProd_map_comp_inj (Subtype.val_injective : Function.Injective (Subtype.val : {i : ℕ // i < n} → ℕ)),
            Measure.map_apply (Measurable.of_eval (fun x : {i : ℕ // i < n} => measurable_pi_apply x.1)) hB₁]
        rfl
      · have hinj : Function.Injective (fun i : ℕ => (⟨n + i, by omega⟩ : {j : ℕ // ¬ j < n})) := by
          intro x y h; have := congrArg Subtype.val h; dsimp only at this; omega
        rw [show B₂ = (fun g : {j : ℕ // ¬ j < n} → Bool => fun i => g ⟨n + i, by omega⟩) ⁻¹' E from rfl,
            ← Measure.map_apply (Measurable.of_eval (fun i : ℕ => measurable_pi_apply (⟨n + i, by omega⟩ : {j : ℕ // ¬ j < n}))) hE_meas,
            fairProd_map_comp_inj hinj]
    have hsum_R : (∑' n : ℕ, fairProd ℕ (R n)) = 2⁻¹ := by
      have hdisjR0 : Pairwise (fun n₁ n₂ => Disjoint (R n₁) (R n₂)) := by
        intro n₁ n₂ hne; rw [Set.disjoint_left]; intro s h1 h2; exact hne (hR_uniq s n₁ n₂ h1 h2)
      rw [← measure_iUnion hdisjR0 hR_meas]
      have hunR : (⋃ n : ℕ, R n) = {s | s 0 = true} ∩ {s | (fun i => s (1 + i)) ∈ hitSet 1} := by
        ext s
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, R]
        constructor
        · rintro ⟨n, u, hwu, hu1, hu2⟩
          have hlen : n = u.length + 1 := by
            have := congrArg List.length hwu; simp [prefWord] at this; exact this
          have hs0 : s 0 = true := by
            have := congrArg (fun l => l[0]?) hwu; simp [prefWord, hlen] at this; exact this
          refine ⟨hs0, u.length, ?_⟩
          have hpref_sh : prefWord (fun i => s (1 + i)) u.length = u := by
            apply List.ext_getElem
            · simp only [prefWord, List.length_ofFn]
            · intro i hi1 hi2
              have := congrArg (fun l => l[i + 1]?) hwu
              have hL : (prefWord s n)[i + 1]? = some (s (i + 1)) := by
                simp only [prefWord, List.getElem?_ofFn, show i + 1 < n by omega, dite_true]
              have hR' : (true :: u)[i + 1]? = some u[i] := by simp [hi2]
              rw [hL, hR'] at this
              simp only [prefWord, List.getElem_ofFn, Nat.add_comm 1 i]
              exact Option.some.inj this
          rw [← wordSum_prefWord, hpref_sh]; exact hu1
        · rintro ⟨hs0, hh⟩
          obtain ⟨m, hm⟩ := (hitSet_iff_exists_firstHitNeg 1 _).mp hh
          refine ⟨m + 1, prefWord (fun i => s (1 + i)) m, ?_, hm⟩
          apply List.ext_getElem
          · simp only [prefWord, List.length_ofFn, List.length_cons]
          · intro i hi1 hi2
            cases i with
            | zero => simp only [prefWord, List.getElem_ofFn, List.getElem_cons_zero, hs0]
            | succ j => simp only [prefWord, List.getElem_ofFn, List.getElem_cons_succ, Nat.add_comm 1 j]
      rw [hunR]
      let B₁ : Set ({i : ℕ // i < 1} → Bool) := {f | f ⟨0, by omega⟩ = true}
      let B₂ : Set ({i : ℕ // ¬ i < 1} → Bool) := {g | (fun i => g ⟨1 + i, by omega⟩) ∈ hitSet 1}
      have hB₁ : MeasurableSet B₁ := MeasurableSet.of_discrete
      have hB₂ : MeasurableSet B₂ :=
        (Measurable.of_eval (fun i : ℕ => measurable_pi_apply (⟨1 + i, by omega⟩ : {j : ℕ // ¬ j < 1}))) (measurableSet_hitSet 1)
      have heq : ({s : ℕ → Bool | s 0 = true} ∩ {s | (fun i => s (1 + i)) ∈ hitSet 1}) =
          {s | (fun x : {i : ℕ // i < 1} => s x.1) ∈ B₁} ∩
          {s | (fun x : {i : ℕ // ¬ i < 1} => s x.1) ∈ B₂} := by ext s; rfl
      rw [heq, fairProd_inter_indep (· < 1) hB₁ hB₂]
      have hv1 : fairProd {i : ℕ // i < 1} B₁ = 2⁻¹ := by
        have h : B₁ = cyl {⟨0, by omega⟩} (fun _ => true) := by ext f; simp [B₁, cyl]
        rw [h, fairProd_cyl]; simp
      have hv2 : fairProd {i : ℕ // ¬ i < 1} B₂ = 1 := by
        have hinj : Function.Injective (fun i : ℕ => (⟨1 + i, by omega⟩ : {j : ℕ // ¬ j < 1})) := by
          intro x y h; have := congrArg Subtype.val h; dsimp only at this; omega
        rw [show B₂ = (fun g : {j : ℕ // ¬ j < 1} → Bool => fun i => g ⟨1 + i, by omega⟩) ⁻¹' hitSet 1 from rfl,
            ← Measure.map_apply (Measurable.of_eval (fun i : ℕ => measurable_pi_apply (⟨1 + i, by omega⟩ : {j : ℕ // ¬ j < 1}))) (measurableSet_hitSet 1),
            fairProd_map_comp_inj hinj, fairProd_hitSet_one]
      rw [hv1, hv2, mul_one]
    have hlhs : fairProd ℕ {s | minVisitCount 0 s = a + 2} =
        fairProd ℕ ({s | minVisitCount 0 s = a + 2} ∩ hitSet 1) :=
      (measure_inter_eq_of_compl_zero hcompl1).symm
    rw [hlhs, hunion_eq, measure_iUnion hdisjR (fun n => (hR_meas n).inter
      ((Measurable.of_eval (fun i : ℕ => measurable_pi_apply (n + i))) hE_meas))]
    simp_rw [hterm_val]
    rw [ENNReal.tsum_mul_right, hsum_R, hE_val]
    exact (pow_succ' (2⁻¹ : ℝ≥0∞) (a + 1)).symm

/-- For EVERY level `k : ℕ`, `minVisitCount k` has the exact same `Geom₁(1/2)` law! -/
theorem fairProd_minVisitCount (k a : ℕ) :
    fairProd ℕ {s | minVisitCount k s = a + 1} = (2⁻¹ : ℝ≥0∞) ^ (a + 1) := by
  have hae : fairProd ℕ hitAllᶜ = 0 := by
    rw [prob_compl_eq_one_sub measurableSet_hitAll, fairProd_hitAll, tsub_self]
  have h1 : fairProd ℕ {s | minVisitCount k s = a + 1} =
      fairProd ℕ ({s | minVisitCount k s = a + 1} ∩ hitAll) :=
    (measure_inter_eq_of_compl_zero hae).symm
  have h2 : fairProd ℕ ({s ∈ hitSet k | minVisitCount 0 (fun i => s (hitTime k s + i)) = a + 1} ∩ hitAll) =
      fairProd ℕ {s ∈ hitSet k | minVisitCount 0 (fun i => s (hitTime k s + i)) = a + 1} :=
    measure_inter_eq_of_compl_zero hae
  have hset : ({s | minVisitCount k s = a + 1} ∩ hitAll) =
      ({s ∈ hitSet k | minVisitCount 0 (fun i => s (hitTime k s + i)) = a + 1} ∩ hitAll) := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hm, ha⟩
      exact ⟨⟨Set.mem_iInter.mp ha k, by rwa [← minVisitCount_eq_shift k ha]⟩, ha⟩
    · rintro ⟨⟨_, hm⟩, ha⟩
      exact ⟨by rwa [minVisitCount_eq_shift k ha], ha⟩
  rw [h1, hset, h2]
  change fairProd ℕ {s ∈ hitSet k | (fun i => s (hitTime k s + i)) ∈ (minVisitCount 0 ⁻¹' {a + 1})} = _
  rw [fairProd_shift_hitTime k ((measurable_minVisitCount 0) (measurableSet_singleton (a + 1)))]
  exact fairProd_minVisitCount_zero a

theorem fairProd_minVisitCount_eq_zero (k : ℕ) :
    fairProd ℕ {s | minVisitCount k s = 0} = 0 := by
  have hsub : {s | minVisitCount k s = 0} ⊆ hitAllᶜ := by
    intro s hs hall
    have hk : s ∈ hitSet k := Set.mem_iInter.mp hall k
    have hsp := hitTime_spec hk
    have hmem : hitTime k s ∈ (Finset.range (hitTime (k + 1) s)).filter (fun n => walkNat s n = -(k : ℤ)) := by
      have hge := (mem_minVisits_iff hall (hitTime k s)).mpr ⟨hsp.1, fun t ht => by
        rcases lt_or_eq_of_le ht with hlt | rfl
        · exact (hsp.2 t hlt).le
        · rw [hsp.1]⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hge.1, hge.2⟩
    have hpos : 0 < minVisitCount k s := Finset.card_pos.mpr ⟨hitTime k s, hmem⟩
    simp only [Set.mem_ofPred_eq] at hs; omega
  have h0 : fairProd ℕ hitAllᶜ = 0 := by
    rw [prob_compl_eq_one_sub measurableSet_hitAll, fairProd_hitAll, tsub_self]
  exact le_antisymm ((measure_mono hsub).trans h0.le) (bot_le)

/-- **Exact second moment `∫⁻ s, (minVisitCount k s)^2 = 6` (`Lemma 5.5`):** -/
theorem lintegral_minVisitCount_sq (k : ℕ) :
    (∫⁻ s, ((minVisitCount k s : ℝ≥0∞) ^ 2) ∂fairProd ℕ) = 6 := by
  -- Partition `ℕ → Bool` by `c = minVisitCount k s : ℕ`!
  have hpart : ∀ s : ℕ → Bool, ((minVisitCount k s : ℝ≥0∞) ^ 2) =
      ∑' c : ℕ, Set.indicator (minVisitCount k ⁻¹' {c}) (fun _ => (c : ℝ≥0∞) ^ 2) s := by
    intro s
    rw [tsum_eq_single (minVisitCount k s)]
    · simp
    · intro c hc; simp [Set.indicator_of_notMem, hc.symm]
  simp_rw [hpart]
  rw [lintegral_tsum (fun c => (measurable_const.indicator ((measurable_minVisitCount k) (measurableSet_singleton c))).aemeasurable)]
  have hterm : ∀ c : ℕ, (∫⁻ s, Set.indicator (minVisitCount k ⁻¹' {c}) (fun _ => (c : ℝ≥0∞) ^ 2) s ∂fairProd ℕ) =
      (c : ℝ≥0∞) ^ 2 * fairProd ℕ {s' | minVisitCount k s' = c} := by
    intro c
    rw [lintegral_indicator ((measurable_minVisitCount k) (measurableSet_singleton c)), lintegral_const,
        Measure.restrict_apply_univ]
    rfl
  simp_rw [hterm]
  have hshift : (∑' c : ℕ, (c : ℝ≥0∞) ^ 2 * fairProd ℕ {s' | minVisitCount k s' = c}) =
      ∑' a : ℕ, ENNReal.ofReal (((a : ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) ^ (a + 1))) := by
    have hinj := Function.Injective.tsum_eq Nat.succ_injective
      (f := fun c : ℕ => (c : ℝ≥0∞) ^ 2 * fairProd ℕ {s' | minVisitCount k s' = c})
      (fun c hc => by
        rcases c with _ | a
        · simp at hc
        · exact ⟨a, rfl⟩)
    rw [← hinj]
    congr 1; funext a
    rw [fairProd_minVisitCount k a, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity)]
    congr 1
    · congr 1; rw [ENNReal.ofReal_add (Nat.cast_nonneg a) (by norm_num), ENNReal.ofReal_natCast,
        ENNReal.ofReal_one, Nat.cast_succ]
    · congr 1; rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp [one_div]
  rw [hshift]
  -- Convert `geom_second_moment` from `ℝ` to `ℝ≥0∞`!
  have hsum_R : HasSum (fun a : ℕ => ((a : ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) ^ (a + 1))) 6 := by
    have hsumm : Summable (fun a : ℕ => ((a : ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) ^ (a + 1))) := by
      have h0 : Summable (fun a : ℕ => ((1 / 2 : ℝ) ^ a)) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have h1 : Summable (fun a : ℕ => (a : ℝ) ^ 1 * (1 / 2 : ℝ) ^ a) :=
        summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num)
      have h2 : Summable (fun a : ℕ => (a : ℝ) ^ 2 * (1 / 2 : ℝ) ^ a) :=
        summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num)
      have heq : (fun a : ℕ => ((a : ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) ^ (a + 1))) =
          (fun a : ℕ => (1 / 2) * ((a : ℝ) ^ 2 * (1 / 2 : ℝ) ^ a) +
            (a : ℝ) ^ 1 * (1 / 2 : ℝ) ^ a + (1 / 2) * (1 / 2 : ℝ) ^ a) := by
        ext a; rw [pow_succ]; ring
      rw [heq]
      exact ((h2.mul_left (1 / 2)).add h1).add (h0.mul_left (1 / 2))
    rw [← geom_second_moment]
    exact hsumm.hasSum
  have ht1 := ENNReal.tendsto_nat_tsum (fun a : ℕ => ENNReal.ofReal (((a : ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) ^ (a + 1))))
  have ht2 : Tendsto (fun N : ℕ => ∑ a ∈ Finset.range N,
      ENNReal.ofReal (((a : ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) ^ (a + 1)))) atTop (𝓝 (ENNReal.ofReal 6)) := by
    have h := (ENNReal.continuous_ofReal.tendsto 6).comp hsum_R.tendsto_sum_nat
    refine h.congr (fun N => ?_)
    dsimp only [Function.comp_def]
    rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => by positivity)]
  have heq := tendsto_nhds_unique ht1 ht2
  simpa using heq

-- ============================================================================
-- 3. Infinite First-Return Matching on `ℤ`, `G₀`, `G₁`, `E₀`, `E₁`, `b(I)`
-- ============================================================================

/-- Bi-infinite forward walk from `z : ℤ` of length `t : ℕ`. -/
def walkFwd (s : ℤ → Bool) (z : ℤ) (t : ℕ) : ℤ :=
  walkNat (fun i => s (z + (i : ℤ))) t

/-- Bi-infinite backward negated walk from `z : ℤ` of length `t : ℕ`. -/
def walkBwd (s : ℤ → Bool) (z : ℤ) (t : ℕ) : ℤ :=
  walkNat (fun i => !(s (z - (i : ℤ)))) t

/-- Subword of `s : ℤ → Bool` on the half-open integer interval `[a, b)` (empty if `b ≤ a`). -/
def subword (s : ℤ → Bool) (a b : ℤ) : List Bool :=
  List.ofFn (fun i : Fin (b - a).toNat => s (a + (i.1 : ℤ)))

lemma subword_length (s : ℤ → Bool) (a b : ℤ) :
    (subword s a b).length = (b - a).toNat := by
  simp [subword]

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
    exact isDyck_append ih (isDyck_wrap isDyck_nil)

/-- Include the two matched endpoints around a Dyck subword. -/
lemma isDyck_subword_wrap {s : ℤ → Bool} {a b : ℤ} (hab : a < b)
    (hpa : s a = true) (hpb : s b = false) (hi : isDyck (subword s (a + 1) b)) :
    isDyck (subword s a (b + 1)) := by
  have hsplit : subword s a (b + 1) = true :: (subword s (a + 1) b ++ [false]) := by
    apply List.ext_getElem
    · simp [subword]; omega
    · intro i hi1 hi2
      rw [subword_length] at hi1
      cases i with
      | zero =>
        simp only [subword, List.getElem_ofFn, Nat.cast_zero, add_zero, List.getElem_cons_zero]
        exact hpa
      | succ j =>
        simp only [subword, List.getElem_ofFn, List.getElem_cons_succ]
        rw [List.getElem_append]
        by_cases hlt : j < (b - (a + 1)).toNat
        · simp only [List.length_ofFn, hlt, dite_true, List.getElem_ofFn]
          congr 1; omega
        · have hjeq : j = (b - (a + 1)).toNat := by omega
          subst hjeq
          have hidx : a + (((b - (a + 1)).toNat + 1 : ℕ) : ℤ) = b := by omega
          simp only [List.length_ofFn, Nat.lt_irrefl, dite_false, Nat.sub_self, List.getElem_singleton]
          rw [hidx]; exact hpb
  rw [hsplit]
  exact isDyck_wrap hi

lemma subword_take (s : ℤ → Bool) (a b : ℤ) {t : ℕ} (ht : t ≤ (b - a).toNat) :
    (subword s a b).take t = prefWord (fun i => s (a + (i : ℤ))) t := by
  apply List.ext_getElem
  · simp [subword, prefWord, Nat.min_eq_left ht]
  · intro i hi1 hi2; simp [subword, prefWord]

lemma wordSum_subword (s : ℤ → Bool) {a b : ℤ} (_hab : a ≤ b) :
    wordSum (subword s a b) = walkFwd s a (b - a).toNat := by
  have h := subword_take s a b (le_refl (b - a).toNat)
  rw [← subword_length s a b, List.take_length, subword_length] at h
  rw [h, wordSum_prefWord]; rfl

lemma walkFwd_add (s : ℤ → Bool) (z : ℤ) (m n : ℕ) :
    walkFwd s z (m + n) = walkFwd s z m + walkFwd s (z + (m : ℤ)) n := by
  unfold walkFwd
  rw [walkNat_add]
  congr 1; unfold walkNat; apply Finset.sum_congr rfl; intro i _
  congr 2; push_cast; ring

/-- Exact reversal duality between `walkFwd` and `walkBwd` across `[a, b]`:
`walkBwd s b t = walkFwd s a (b - a + 1 - t) - walkFwd s a (b - a + 1)` when `a ≤ b` and `t ≤ b - a + 1`! -/
lemma walkBwd_eq_walkFwd_sub (s : ℤ → Bool) {a b : ℤ} (hab : a ≤ b) {t : ℕ}
    (ht : t ≤ (b - a).toNat + 1) :
    walkBwd s b t = walkFwd s a ((b - a).toNat + 1 - t) - walkFwd s a ((b - a).toNat + 1) := by
  have hneg : ∀ x : Bool, signVal (!x) = -signVal x := by intro x; cases x <;> rfl
  induction t with
  | zero => simp [walkBwd, walkNat]
  | succ t ih =>
    have hlt : t < (b - a).toNat + 1 := by omega
    have h1 := ih (by omega)
    have hstep_bwd : walkBwd s b (t + 1) = walkBwd s b t - signVal (s (b - (t : ℤ))) := by
      unfold walkBwd; rw [walkNat_succ, hneg]; ring
    have hstep_fwd : walkFwd s a ((b - a).toNat + 1 - t) =
        walkFwd s a ((b - a).toNat + 1 - (t + 1)) + signVal (s (b - (t : ℤ))) := by
      have hidx : (b - a).toNat + 1 - t = ((b - a).toNat + 1 - (t + 1)) + 1 := by omega
      rw [hidx]; unfold walkFwd; rw [walkNat_succ]
      have harg : a + (((b - a).toNat + 1 - (t + 1) : ℕ) : ℤ) = b - (t : ℤ) := by omega
      rw [harg]
    linarith

/-- Full-measure recurrent set of bi-infinite sign sequences `s : ℤ → Bool`. -/
def goodLine : Set (ℤ → Bool) :=
  {s | ∀ z : ℤ, (fun i : ℕ => s (z + (i : ℤ))) ∈ hitAll ∧
                (fun i : ℕ => !(s (z - (i : ℤ)))) ∈ hitAll}

lemma measurableSet_goodLine : MeasurableSet goodLine := by
  have heq : goodLine = ⋂ z : ℤ,
      ((fun s : ℤ → Bool => fun i : ℕ => s (z + (i : ℤ))) ⁻¹' hitAll) ∩
      ((fun s : ℤ → Bool => fun i : ℕ => !(s (z - (i : ℤ)))) ⁻¹' hitAll) := by
    ext s; simp [goodLine]
  rw [heq]
  refine MeasurableSet.iInter (fun z => MeasurableSet.inter ?_ ?_)
  · exact (Measurable.of_eval (fun i : ℕ => measurable_pi_apply (z + (i : ℤ)))) measurableSet_hitAll
  · exact (Measurable.of_eval (fun i : ℕ => (measurable_of_countable _).comp (measurable_pi_apply (z - (i : ℤ)))))
      measurableSet_hitAll

theorem fairProd_goodLine : fairProd ℤ goodLine = 1 := by
  have hfwd : ∀ z : ℤ, fairProd ℤ ((fun s : ℤ → Bool => fun i : ℕ => s (z + (i : ℤ))) ⁻¹' hitAll) = 1 := by
    intro z
    have hinj : Function.Injective (fun i : ℕ => z + (i : ℤ)) := fun a b h => by dsimp only at h; omega
    rw [← Measure.map_apply (Measurable.of_eval (fun i : ℕ => measurable_pi_apply (z + (i : ℤ)))) measurableSet_hitAll,
        fairProd_map_comp_inj hinj, fairProd_hitAll]
  have hbwd : ∀ z : ℤ, fairProd ℤ ((fun s : ℤ → Bool => fun i : ℕ => !(s (z - (i : ℤ)))) ⁻¹' hitAll) = 1 := by
    intro z
    have hinj : Function.Injective (fun i : ℕ => z - (i : ℤ)) := fun a b h => by dsimp only at h; omega
    have hcomp : (fun s : ℤ → Bool => fun i : ℕ => !(s (z - (i : ℤ)))) =
        (fun f : ℕ → Bool => fun i => xor true (f i)) ∘ (fun s : ℤ → Bool => fun i : ℕ => s (z - (i : ℤ))) := by
      funext s i; simp
    have hmeas_x : Measurable (fun f : ℕ → Bool => fun i => xor true (f i)) :=
      Measurable.of_eval (fun i : ℕ => (measurable_of_countable (xor true)).comp (measurable_pi_apply i))
    have hmeas_s : Measurable (fun s : ℤ → Bool => fun i : ℕ => s (z - (i : ℤ))) :=
      Measurable.of_eval (fun i : ℕ => measurable_pi_apply (z - (i : ℤ)))
    have hmeas_c : Measurable (fun s : ℤ → Bool => fun i : ℕ => !(s (z - (i : ℤ)))) := by
      rw [hcomp]; exact hmeas_x.comp hmeas_s
    rw [← Measure.map_apply hmeas_c measurableSet_hitAll, hcomp,
        ← Measure.map_map hmeas_x hmeas_s,
        fairProd_map_comp_inj hinj, fairProd_map_xor, fairProd_hitAll]
  have hcompl : fairProd ℤ goodLineᶜ = 0 := by
    have heq : goodLineᶜ = ⋃ z : ℤ,
        (((fun s : ℤ → Bool => fun i : ℕ => s (z + (i : ℤ))) ⁻¹' hitAll)ᶜ ∪
         ((fun s : ℤ → Bool => fun i : ℕ => !(s (z - (i : ℤ)))) ⁻¹' hitAll)ᶜ) := by
      ext s; simp only [goodLine, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_union,
        Set.mem_preimage, not_forall, not_and_or]
    rw [heq]
    refine le_antisymm ?_ bot_le
    calc fairProd ℤ _
        ≤ ∑' z : ℤ, fairProd ℤ (((fun s : ℤ → Bool => fun i : ℕ => s (z + (i : ℤ))) ⁻¹' hitAll)ᶜ ∪
            ((fun s : ℤ → Bool => fun i : ℕ => !(s (z - (i : ℤ)))) ⁻¹' hitAll)ᶜ) := measure_iUnion_le _
      _ ≤ ∑' z : ℤ, (fairProd ℤ ((fun s : ℤ → Bool => fun i : ℕ => s (z + (i : ℤ))) ⁻¹' hitAll)ᶜ +
            fairProd ℤ ((fun s : ℤ → Bool => fun i : ℕ => !(s (z - (i : ℤ)))) ⁻¹' hitAll)ᶜ) :=
          tsum_le_tsum (fun z => measure_union_le _ _)
      _ = ∑' _z : ℤ, (0 + 0) := by
          congr 1; funext z; congr 1
          · rw [prob_compl_eq_one_sub ((Measurable.of_eval (fun i : ℕ => measurable_pi_apply (z + (i : ℤ)))) measurableSet_hitAll),
                hfwd z, tsub_self]
          · have hmb : Measurable (fun s : ℤ → Bool => fun i : ℕ => !(s (z - (i : ℤ)))) :=
              Measurable.of_eval (fun i : ℕ => (measurable_of_countable (fun b : Bool => !b)).comp (measurable_pi_apply (z - (i : ℤ))))
            rw [prob_compl_eq_one_sub (hmb measurableSet_hitAll), hbwd z, tsub_self]
      _ = 0 := by simp
  have h1 := prob_compl_eq_one_sub (μ := fairProd ℤ) measurableSet_goodLine
  rw [hcompl] at h1
  exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp h1.symm)

/-- First-return forward partner of an opening `x` (`s x = true`) on `ℤ`. -/
noncomputable def partnerFwd (s : ℤ → Bool) (x : ℤ) : ℤ :=
  x + (hitTime 1 (fun i => s (x + 1 + (i : ℤ))) : ℤ)

/-- First-return backward partner of a closing `y` (`s y = false`) on `ℤ`. -/
noncomputable def partnerBwd (s : ℤ → Bool) (y : ℤ) : ℤ :=
  y - (hitTime 1 (fun i => !(s (y - 1 - (i : ℤ)))) : ℤ)

/-- Exact Dyck characterization of `partnerFwd` for `s ∈ goodLine` and `s x = true`:
`partnerFwd s x = y` iff `x < y ∧ s y = false ∧ isDyck (subword s (x + 1) y)`! -/
lemma partnerFwd_eq_iff {s : ℤ → Bool} (hs : s ∈ goodLine) {x y : ℤ} (_hx : s x = true) :
    partnerFwd s x = y ↔ x < y ∧ s y = false ∧ isDyck (subword s (x + 1) y) := by
  have hhit : (fun i : ℕ => s (x + 1 + (i : ℤ))) ∈ hitSet 1 := Set.mem_iInter.mp (hs (x + 1)).1 1
  have hsp := hitTime_spec hhit
  set d := hitTime 1 (fun i => s (x + 1 + (i : ℤ)))
  have hd_ge1 : 1 ≤ d := by
    by_contra h0; have : d = 0 := by omega
    rw [this, walkNat_zero] at hsp; omega
  have hd_step := walkNat_succ (fun i => s (x + 1 + (i : ℤ))) (d - 1)
  rw [Nat.sub_add_cancel hd_ge1, hsp.1] at hd_step
  have hprev0 : walkNat (fun i => s (x + 1 + (i : ℤ))) (d - 1) = 0 := by
    have hgt := hsp.2 (d - 1) (by omega)
    have hsign : signVal (s (x + 1 + ((d - 1 : ℕ) : ℤ))) = 1 ∨
        signVal (s (x + 1 + ((d - 1 : ℕ) : ℤ))) = -1 := by
      cases s (x + 1 + ((d - 1 : ℕ) : ℤ)) <;> simp [signVal]
    omega
  have hs_end : s (x + (d : ℤ)) = false := by
    have hidx : x + 1 + ((d - 1 : ℕ) : ℤ) = x + (d : ℤ) := by omega
    rw [hidx] at hd_step
    cases h : s (x + (d : ℤ))
    · rfl
    · rw [h] at hd_step; simp [signVal] at hd_step; omega
  constructor
  · intro heq
    have hy_eq : y = x + (d : ℤ) := heq.symm
    subst hy_eq
    have hto : (x + (d : ℤ) - (x + 1)).toNat = d - 1 := by omega
    refine ⟨by omega, hs_end, ?_, ?_⟩
    · intro t ht
      rw [subword_length, hto] at ht
      rw [subword_take s (x + 1) (x + (d : ℤ)) (by omega), wordSum_prefWord]
      have hgt := hsp.2 t (by omega)
      omega
    · rw [wordSum_subword s (by omega), hto]; exact hprev0
  · rintro ⟨hlt, hy_cl, hdyck_pref, hdyck_sum⟩
    set k := (y - x).toNat
    have hk1 : 1 ≤ k := by omega
    have hy_eq : y = x + (k : ℤ) := by omega
    have hto : (y - (x + 1)).toNat = k - 1 := by omega
    have hwk1 : walkNat (fun i => s (x + 1 + (i : ℤ))) (k - 1) = 0 := by
      have := hdyck_sum; rw [wordSum_subword s (by omega), hto] at this; exact this
    have hwk : walkNat (fun i => s (x + 1 + (i : ℤ))) k = -1 := by
      rw [← Nat.sub_add_cancel hk1, walkNat_succ, hwk1]
      have hidx : x + 1 + ((k - 1 : ℕ) : ℤ) = y := by omega
      rw [hidx, hy_cl]; rfl
    have hge : ∀ t < k, 0 ≤ walkNat (fun i => s (x + 1 + (i : ℤ))) t := by
      intro t ht
      have h1 := hdyck_pref t (by rw [subword_length, hto]; omega)
      rwa [subword_take s (x + 1) y (by omega), wordSum_prefWord] at h1
    have hdk : d = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · have := hge d hlt'; omega
      · have := hsp.2 k hgt'; omega
    change x + (d : ℤ) = y
    omega

/-- Exact reversal equivalence: `isDyck (subword s (x + 1) y)` iff the backward negated walk
from `y - 1` of length `y - x - 1` is also Dyck! -/
lemma isDyck_subword_iff_bwd (s : ℤ → Bool) {x y : ℤ} (hxy : x < y) :
    isDyck (subword s (x + 1) y) ↔
    walkBwd s (y - 1) (y - x - 1).toNat = 0 ∧
    ∀ t ≤ (y - x - 1).toNat, 0 ≤ walkBwd s (y - 1) t := by
  by_cases h1 : y = x + 1
  · subst h1
    have h0 : (x + 1 - x - 1).toNat = 0 := by omega
    rw [h0]
    have hemp : subword s (x + 1) (x + 1) = [] := by simp [subword]
    simp [hemp, isDyck, nonnegWalk, wordSum, walkBwd, walkNat]
  · have hle : x + 1 ≤ y - 1 := by omega
    have hto1 : (y - (x + 1)).toNat = (y - 1 - (x + 1)).toNat + 1 := by omega
    have hto2 : (y - x - 1).toNat = (y - 1 - (x + 1)).toNat + 1 := by omega
    have hrev := fun t (ht : t ≤ (y - 1 - (x + 1)).toNat + 1) =>
      walkBwd_eq_walkFwd_sub s hle ht
    constructor
    · rintro ⟨hpref, hsum⟩
      rw [wordSum_subword s (by omega), hto1] at hsum
      refine ⟨?_, ?_⟩
      · rw [hto2, hrev _ le_rfl, Nat.sub_self, hsum]; rfl
      · intro t ht
        rw [hto2] at ht
        rw [hrev t ht, hsum, sub_zero]
        have h1' := hpref ((y - 1 - (x + 1)).toNat + 1 - t) (by rw [subword_length, hto1]; omega)
        rwa [subword_take s (x + 1) y (by omega), wordSum_prefWord] at h1'
    · rintro ⟨hb0, hbpref⟩
      rw [hto2, hrev _ le_rfl, Nat.sub_self] at hb0
      have hf0 : walkFwd s (x + 1) ((y - 1 - (x + 1)).toNat + 1) = 0 := by
        change 0 - walkFwd s (x + 1) ((y - 1 - (x + 1)).toNat + 1) = 0 at hb0; omega
      refine ⟨?_, ?_⟩
      · intro t ht
        rw [subword_length, hto1] at ht
        rw [subword_take s (x + 1) y (by omega), wordSum_prefWord]
        have h1' := hbpref ((y - 1 - (x + 1)).toNat + 1 - t) (by omega)
        rw [hrev _ (by omega), hf0, sub_zero] at h1'
        have heq : (y - 1 - (x + 1)).toNat + 1 - ((y - 1 - (x + 1)).toNat + 1 - t) = t := by omega
        rwa [heq] at h1'
      · rw [wordSum_subword s (by omega), hto1]; exact hf0

/-- Exact Dyck characterization of `partnerBwd` for `s ∈ goodLine` and `s y = false`:
`partnerBwd s y = x` iff `x < y ∧ s x = true ∧ isDyck (subword s (x + 1) y)`! -/
lemma partnerBwd_eq_iff {s : ℤ → Bool} (hs : s ∈ goodLine) {x y : ℤ} (_hy : s y = false) :
    partnerBwd s y = x ↔ x < y ∧ s x = true ∧ isDyck (subword s (x + 1) y) := by
  have hhit : (fun i : ℕ => !(s (y - 1 - (i : ℤ)))) ∈ hitSet 1 := Set.mem_iInter.mp (hs (y - 1)).2 1
  have hsp := hitTime_spec hhit
  set d := hitTime 1 (fun i => !(s (y - 1 - (i : ℤ))))
  have hd_ge1 : 1 ≤ d := by
    by_contra h0; have : d = 0 := by omega
    rw [this, walkNat_zero] at hsp; omega
  have hd_step := walkNat_succ (fun i => !(s (y - 1 - (i : ℤ)))) (d - 1)
  rw [Nat.sub_add_cancel hd_ge1, hsp.1] at hd_step
  have hprev0 : walkNat (fun i => !(s (y - 1 - (i : ℤ)))) (d - 1) = 0 := by
    have hgt := hsp.2 (d - 1) (by omega)
    have hsign : signVal (!(s (y - 1 - ((d - 1 : ℕ) : ℤ)))) = 1 ∨
        signVal (!(s (y - 1 - ((d - 1 : ℕ) : ℤ)))) = -1 := by
      cases !(s (y - 1 - ((d - 1 : ℕ) : ℤ))) <;> simp [signVal]
    omega
  have hs_start : s (y - (d : ℤ)) = true := by
    have hidx : y - 1 - ((d - 1 : ℕ) : ℤ) = y - (d : ℤ) := by omega
    rw [hidx] at hd_step
    cases h : s (y - (d : ℤ))
    · rw [h] at hd_step; simp [signVal] at hd_step; omega
    · rfl
  constructor
  · intro heq
    have hx_eq : x = y - (d : ℤ) := heq.symm
    subst hx_eq
    have hlt : y - (d : ℤ) < y := by omega
    refine ⟨hlt, hs_start, (isDyck_subword_iff_bwd s hlt).mpr ⟨?_, ?_⟩⟩
    · have hto : (y - (y - (d : ℤ)) - 1).toNat = d - 1 := by omega
      rw [hto]; exact hprev0
    · intro t ht
      have hto : (y - (y - (d : ℤ)) - 1).toNat = d - 1 := by omega
      have hgt := hsp.2 t (by omega)
      change 0 ≤ walkNat (fun i => !(s (y - 1 - (i : ℤ)))) t; omega
  · rintro ⟨hlt, hx_op, hdyck⟩
    obtain ⟨hb0, hbpref⟩ := (isDyck_subword_iff_bwd s hlt).mp hdyck
    set k := (y - x).toNat
    have hk1 : 1 ≤ k := by omega
    have hto : (y - x - 1).toNat = k - 1 := by omega
    rw [hto] at hb0 hbpref
    have hwk : walkNat (fun i => !(s (y - 1 - (i : ℤ)))) k = -1 := by
      rw [← Nat.sub_add_cancel hk1, walkNat_succ]
      have hidx : y - 1 - ((k - 1 : ℕ) : ℤ) = x := by omega
      rw [hidx, hx_op]
      change walkBwd s (y - 1) (k - 1) + signVal false = -1
      rw [hb0]; rfl
    have hdk : d = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · have := hbpref d (by omega); change 0 ≤ walkNat _ d at this; omega
      · have := hsp.2 k hgt'; omega
    change y - (d : ℤ) = x
    omega

/-- **Infinite first-return perfect matching on `ℤ`:**
for `s ∈ goodLine`, pairs every opening `x` with `partnerFwd s x` and every closing `y`
with `partnerBwd s y`; defaults to `1` outside `goodLine`. -/
noncomputable def lineMatch (s : ℤ → Bool) : Equiv.Perm ℤ := by
  classical
  exact if hs : s ∈ goodLine then
    { toFun := fun x => if s x = true then partnerFwd s x else partnerBwd s x
      invFun := fun x => if s x = true then partnerFwd s x else partnerBwd s x
      left_inv := by
        intro x
        by_cases hx : s x = true
        · simp only [hx, ite_true]
          have hfwd := (partnerFwd_eq_iff hs hx).mp rfl
          simp only [hfwd.2.1, Bool.false_eq_true, ite_false]
          exact (partnerBwd_eq_iff hs hfwd.2.1).mpr ⟨hfwd.1, hx, hfwd.2.2⟩
        · have hxf : s x = false := Bool.eq_false_iff.mpr hx
          simp only [hxf, Bool.false_eq_true, ite_false]
          have hbwd := (partnerBwd_eq_iff hs hxf).mp rfl
          simp only [hbwd.2.1, ite_true]
          exact (partnerFwd_eq_iff hs hbwd.2.1).mpr ⟨hbwd.1, hxf, hbwd.2.2⟩
      right_inv := by
        intro x
        by_cases hx : s x = true
        · simp only [hx, ite_true]
          have hfwd := (partnerFwd_eq_iff hs hx).mp rfl
          simp only [hfwd.2.1, Bool.false_eq_true, ite_false]
          exact (partnerBwd_eq_iff hs hfwd.2.1).mpr ⟨hfwd.1, hx, hfwd.2.2⟩
        · have hxf : s x = false := Bool.eq_false_iff.mpr hx
          simp only [hxf, Bool.false_eq_true, ite_false]
          have hbwd := (partnerBwd_eq_iff hs hxf).mp rfl
          simp only [hbwd.2.1, ite_true]
          exact (partnerFwd_eq_iff hs hbwd.2.1).mpr ⟨hbwd.1, hxf, hbwd.2.2⟩ }
  else 1

lemma lineMatch_symm (s : ℤ → Bool) : (lineMatch s).symm = lineMatch s := by
  classical
  unfold lineMatch; split_ifs <;> rfl

lemma lineMatch_sq_one (s : ℤ → Bool) : lineMatch s * lineMatch s = 1 := by
  apply Equiv.Perm.ext; intro x
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  have h := (lineMatch s).symm_apply_apply x
  rwa [lineMatch_symm s] at h

lemma lineMatch_eq_iff_of_lt {s : ℤ → Bool} (hs : s ∈ goodLine) {x y : ℤ} (hxy : x < y) :
    lineMatch s x = y ↔ s x = true ∧ s y = false ∧ isDyck (subword s (x + 1) y) := by
  classical
  unfold lineMatch
  simp only [hs, dite_true, Equiv.coe_fn_mk]
  by_cases hx : s x = true
  · simp only [hx, ite_true, true_and]
    rw [partnerFwd_eq_iff hs hx]; simp [hxy]
  · have hxf : s x = false := Bool.eq_false_iff.mpr hx
    simp only [hxf, Bool.false_eq_true, ite_false, false_and, iff_false]
    intro heq
    have hbwd := (partnerBwd_eq_iff hs hxf).mp heq
    omega

lemma lineMatch_ne_self {s : ℤ → Bool} (hs : s ∈ goodLine) (x : ℤ) : lineMatch s x ≠ x := by
  classical
  unfold lineMatch
  simp only [hs, dite_true, Equiv.coe_fn_mk]
  by_cases hx : s x = true
  · simp only [hx, ite_true]
    have := ((partnerFwd_eq_iff hs hx).mp rfl).1; omega
  · have hxf : s x = false := Bool.eq_false_iff.mpr hx
    simp only [hxf, Bool.false_eq_true, ite_false]
    have := ((partnerBwd_eq_iff hs hxf).mp rfl).1; omega

/-- **Noncrossing property of `lineMatch`:** if `x₁ < x₂ < y₁` and `lineMatch s x₁ = y₁`,
then `lineMatch s x₂` lies strictly inside `(x₁, y₁)` (so `x₁ < lineMatch s x₂ < y₁`). -/
lemma lineMatch_noncrossing {s : ℤ → Bool} (hs : s ∈ goodLine) {x₁ y₁ x₂ : ℤ}
    (hm : lineMatch s x₁ = y₁) (hx1 : x₁ < x₂) (hx2 : x₂ < y₁) :
    x₁ < lineMatch s x₂ ∧ lineMatch s x₂ < y₁ := by
  have hlt : x₁ < y₁ := by omega
  obtain ⟨hx1_t, hy1_f, hdyck_pref, hdyck_sum⟩ := (lineMatch_eq_iff_of_lt hs hlt).mp hm
  -- Walk height `H(z) := walkFwd s (x₁ + 1) (z - (x₁ + 1)).toNat` has `H(x₁ + 1) = 0`, `H(y₁) = 0`, `H(z) ≥ 0` on `[x₁ + 1, y₁]`.
  have hH_ge : ∀ z : ℤ, x₁ + 1 ≤ z → z ≤ y₁ → 0 ≤ walkFwd s (x₁ + 1) (z - (x₁ + 1)).toNat := by
    intro z hz1 hz2
    have h1 := hdyck_pref (z - (x₁ + 1)).toNat (by rw [subword_length]; omega)
    rwa [subword_take s (x₁ + 1) y₁ (by omega), wordSum_prefWord] at h1
  have hH_end : walkFwd s (x₁ + 1) (y₁ - (x₁ + 1)).toNat = 0 := by
    rwa [wordSum_subword s (by omega)] at hdyck_sum
  set y₂ := lineMatch s x₂
  have hy2_ne : y₂ ≠ x₂ := lineMatch_ne_self hs x₂
  have hcases : x₂ < y₂ ∨ y₂ < x₂ := lt_or_gt_of_ne hy2_ne.symm
  rcases hcases with hfwd | hbwd
  · -- `x₂ < y₂`, so `s x₂ = true`, `s y₂ = false`, `isDyck (subword s (x₂ + 1) y₂)`
    obtain ⟨hx2_t, hy2_f, h2_pref, h2_sum⟩ := (lineMatch_eq_iff_of_lt hs hfwd).mp rfl
    refine ⟨by omega, ?_⟩
    by_contra hge
    have hy1_le : y₁ ≤ y₂ := by omega
    have hy1_lt : y₁ < y₂ := by
      rcases lt_or_eq_of_le hy1_le with h | rfl
      · exact h
      · have := (lineMatch s).injective hm; omega
    -- At `z = y₁`, `H(y₁) = 0`, while `H(x₂ + 1) = H(x₂) + 1 ≥ 1`, so walk from `x₂ + 1` to `y₁` has sum `-H(x₂) - 1 ≤ -1`, contradicting `h2_pref`!
    have hsplit := walkFwd_add s (x₁ + 1) (x₂ + 1 - (x₁ + 1)).toNat (y₁ - (x₂ + 1)).toNat
    have hlen : (x₂ + 1 - (x₁ + 1)).toNat + (y₁ - (x₂ + 1)).toNat = (y₁ - (x₁ + 1)).toNat := by omega
    have hidx : x₁ + 1 + ((x₂ + 1 - (x₁ + 1)).toNat : ℤ) = x₂ + 1 := by omega
    rw [hlen, hidx, hH_end] at hsplit
    have hstep : walkFwd s (x₁ + 1) (x₂ + 1 - (x₁ + 1)).toNat =
        walkFwd s (x₁ + 1) (x₂ - (x₁ + 1)).toNat + 1 := by
      have hlen2 : (x₂ + 1 - (x₁ + 1)).toNat = (x₂ - (x₁ + 1)).toNat + 1 := by omega
      rw [hlen2]; unfold walkFwd; rw [walkNat_succ]
      have hidx2 : x₁ + 1 + ((x₂ - (x₁ + 1)).toNat : ℤ) = x₂ := by omega
      rw [hidx2, hx2_t]; rfl
    have hge_x2 := hH_ge x₂ (by omega) (by omega)
    have hpref_y1 := h2_pref (y₁ - (x₂ + 1)).toNat (by rw [subword_length]; omega)
    rw [subword_take s (x₂ + 1) y₂ (by omega), wordSum_prefWord] at hpref_y1
    change 0 ≤ walkFwd s (x₂ + 1) (y₁ - (x₂ + 1)).toNat at hpref_y1
    omega
  · -- `y₂ < x₂`, so `lineMatch s y₂ = x₂`, `s y₂ = true`, `s x₂ = false`, `isDyck (subword s (y₂ + 1) x₂)`
    have hsym : lineMatch s y₂ = x₂ := by
      change (lineMatch s * lineMatch s) x₂ = x₂; rw [lineMatch_sq_one]; rfl
    obtain ⟨hy2_t, hx2_f, h2_pref, h2_sum⟩ := (lineMatch_eq_iff_of_lt hs hbwd).mp hsym
    refine ⟨?_, by omega⟩
    by_contra hle
    have hy2_le : y₂ ≤ x₁ := by omega
    have hy2_lt : y₂ < x₁ := by
      rcases lt_or_eq_of_le hy2_le with h | rfl
      · exact h
      · rw [hm] at hsym; omega
    -- Walk from `y₂ + 1` to `x₂` is Dyck (`sum = 0`, all prefixes `≥ 0`), so its sum from `x₁ + 1` to `x₂` is `-walkFwd s (y₂ + 1) (x₁ + 1 - (y₂ + 1))`!
    -- Wait: at `x₁`, `s x₁ = true`, so `H2(x₁ + 1) = H2(x₁) + 1 ≥ 1`, while `H(x₂) ≥ 0` and `H2(x₂) = H2(x₁ + 1) + H(x₂) ≥ 1`, contradicting `H2(x₂) = 0`!
    have hsplit := walkFwd_add s (y₂ + 1) (x₁ + 1 - (y₂ + 1)).toNat (x₂ - (x₁ + 1)).toNat
    have hlen : (x₁ + 1 - (y₂ + 1)).toNat + (x₂ - (x₁ + 1)).toNat = (x₂ - (y₂ + 1)).toNat := by omega
    have hidx : y₂ + 1 + ((x₁ + 1 - (y₂ + 1)).toNat : ℤ) = x₁ + 1 := by omega
    rw [hlen, hidx] at hsplit
    rw [wordSum_subword s (by omega)] at h2_sum
    have hstep : walkFwd s (y₂ + 1) (x₁ + 1 - (y₂ + 1)).toNat =
        walkFwd s (y₂ + 1) (x₁ - (y₂ + 1)).toNat + 1 := by
      have hlen2 : (x₁ + 1 - (y₂ + 1)).toNat = (x₁ - (y₂ + 1)).toNat + 1 := by omega
      rw [hlen2]; unfold walkFwd; rw [walkNat_succ]
      have hidx2 : y₂ + 1 + ((x₁ - (y₂ + 1)).toNat : ℤ) = x₁ := by omega
      rw [hidx2, hx1_t]; rfl
    have hge1 := h2_pref (x₁ - (y₂ + 1)).toNat (by rw [subword_length]; omega)
    rw [subword_take s (y₂ + 1) x₂ (by omega), wordSum_prefWord] at hge1
    change 0 ≤ walkFwd s (y₂ + 1) (x₁ - (y₂ + 1)).toNat at hge1
    have hge2 := hH_ge x₂ (by omega) (by omega)
    omega

/-- **Dyck interval invariance for `lineMatch`:**
If `s ∈ goodLine` has a Dyck word on `[a, b]` (`a ≤ b + 1`), then:
1. No edge of `lineMatch s` leaves `[a, b]` (i.e., `x ∈ [a, b] → lineMatch s x ∈ [a, b]`).
2. Replacing `s` on `[a, b]` by any other Dyck word (giving `s' ∈ goodLine`) leaves
   `lineMatch` completely UNCHANGED on `ℤ \ [a, b]`! -/
lemma lineMatch_dyck_closed {s : ℤ → Bool} (hs : s ∈ goodLine) {a b : ℤ}
    (hab : a ≤ b + 1) (hdyck : isDyck (subword s a (b + 1))) :
    ∀ x : ℤ, a ≤ x → x ≤ b → a ≤ lineMatch s x ∧ lineMatch s x ≤ b := by
  intro x hax hxb
  have hH_end : walkFwd s a (b + 1 - a).toNat = 0 := by
    have := hdyck.2; rwa [wordSum_subword s hab] at this
  have hH_ge : ∀ z : ℤ, a ≤ z → z ≤ b + 1 → 0 ≤ walkFwd s a (z - a).toNat := by
    intro z hz1 hz2
    have h1 := hdyck.1 (z - a).toNat (by rw [subword_length]; omega)
    rwa [subword_take s a (b + 1) (by omega), wordSum_prefWord] at h1
  set y := lineMatch s x
  rcases lt_or_gt_of_ne (lineMatch_ne_self hs x).symm with hfwd | hbwd
  · obtain ⟨hx_t, _, h2_pref, _⟩ := (lineMatch_eq_iff_of_lt hs hfwd).mp rfl
    refine ⟨by omega, ?_⟩
    by_contra hgt
    have hb1_le : b + 1 ≤ y := by omega
    have hsplit := walkFwd_add s a (x + 1 - a).toNat (b + 1 - (x + 1)).toNat
    have hlen : (x + 1 - a).toNat + (b + 1 - (x + 1)).toNat = (b + 1 - a).toNat := by omega
    have hidx : a + ((x + 1 - a).toNat : ℤ) = x + 1 := by omega
    rw [hlen, hidx, hH_end] at hsplit
    have hstep : walkFwd s a (x + 1 - a).toNat = walkFwd s a (x - a).toNat + 1 := by
      have hlen2 : (x + 1 - a).toNat = (x - a).toNat + 1 := by omega
      rw [hlen2]; unfold walkFwd; rw [walkNat_succ]
      have hidx2 : a + ((x - a).toNat : ℤ) = x := by omega
      rw [hidx2, hx_t]; rfl
    have hge_x := hH_ge x hax (by omega)
    have hpref_b : 0 ≤ walkFwd s (x + 1) (b + 1 - (x + 1)).toNat := by
      by_cases hlt : b + 1 < y
      · have h1 := h2_pref (b + 1 - (x + 1)).toNat (by rw [subword_length]; omega)
        rwa [subword_take s (x + 1) y (by omega), wordSum_prefWord] at h1
      · have heq : lineMatch s x = b + 1 := by omega
        have := ((lineMatch_eq_iff_of_lt hs hfwd).mp rfl).2.2.2
        rw [heq, wordSum_subword s (by omega)] at this; omega
    omega
  · have hsym : lineMatch s y = x := by
      change (lineMatch s * lineMatch s) x = x; rw [lineMatch_sq_one]; rfl
    obtain ⟨_, _, h2_pref, h2_sum⟩ := (lineMatch_eq_iff_of_lt hs hbwd).mp hsym
    refine ⟨?_, by omega⟩
    by_contra hlt
    have hy_lt : y < a := by omega
    -- Walk from `y + 1` to `x` is Dyck (`sum = 0`, all prefixes `≥ 0`), and `H(x) ≥ 0`, while `s x = false` so `H(x + 1) = H(x) - 1 ≥ 0` ⇒ `H(x) ≥ 1`!
    have hx_f : s x = false := ((lineMatch_eq_iff_of_lt hs hbwd).mp hsym).2.1
    have hstep_x : walkFwd s a (x + 1 - a).toNat = walkFwd s a (x - a).toNat - 1 := by
      have hlen2 : (x + 1 - a).toNat = (x - a).toNat + 1 := by omega
      rw [hlen2]; unfold walkFwd; rw [walkNat_succ]
      have hidx2 : a + ((x - a).toNat : ℤ) = x := by omega
      rw [hidx2, hx_f]; simp [signVal]; ring
    have hHx1_ge := hH_ge (x + 1) (by omega) (by omega)
    have hHx_ge : 1 ≤ walkFwd s a (x - a).toNat := by omega
    have hsplit := walkFwd_add s (y + 1) (a - (y + 1)).toNat (x - a).toNat
    have hlen : (a - (y + 1)).toNat + (x - a).toNat = (x - (y + 1)).toNat := by omega
    have hidx : y + 1 + ((a - (y + 1)).toNat : ℤ) = a := by omega
    rw [hlen, hidx] at hsplit
    rw [wordSum_subword s (by omega)] at h2_sum
    have hpref_a := h2_pref (a - (y + 1)).toNat (by rw [subword_length]; omega)
    rw [subword_take s (y + 1) x (by omega), wordSum_prefWord] at hpref_a
    change 0 ≤ walkFwd s (y + 1) (a - (y + 1)).toNat at hpref_a
    rw [h2_sum] at hsplit
    omega

/-- Deleting a Dyck interval `[a, b]` (`a ≤ b + 1`, length `L = (b + 1 - a).toNat`) from `s`:
map `n : ℤ` to `insertGap a L n := if n < a then n else n + L`. -/
def skipInterval (a : ℤ) (L : ℕ) (n : ℤ) : ℤ :=
  if n < a then n else n + (L : ℤ)

lemma skipInterval_injective (a : ℤ) (L : ℕ) : Function.Injective (skipInterval a L) := by
  intro x y h
  unfold skipInterval at h
  split_ifs at h <;> omega

lemma skipInterval_strictMono (a : ℤ) (L : ℕ) : StrictMono (skipInterval a L) := by
  intro x y hxy
  unfold skipInterval
  split_ifs <;> omega

/-- **Exact Dyck-interval compression theorem for `lineMatch`:**
If `s ∈ goodLine` has a Dyck word on `[a, a + L)`, let `s_c n := s (skipInterval a L n)`.
Then `s_c ∈ goodLine` AND for every `n : ℤ`,
`lineMatch s (skipInterval a L n) = skipInterval a L (lineMatch s_c n)`! -/
theorem lineMatch_skipInterval {s : ℤ → Bool} (hs : s ∈ goodLine) (a : ℤ) (L : ℕ)
    (hdyck : isDyck (subword s a (a + (L : ℤ)))) :
    let s_c : ℤ → Bool := fun n => s (skipInterval a L n)
    s_c ∈ goodLine ∧ ∀ n : ℤ, lineMatch s (skipInterval a L n) = skipInterval a L (lineMatch s_c n) := by
  intro s_c
  have hD_sum : walkFwd s a L = 0 := by
    have := hdyck.2; rw [wordSum_subword s (by omega)] at this
    simpa [show (a + (L : ℤ) - a).toNat = L by omega] using this
  have hD_pref : ∀ t ≤ L, 0 ≤ walkFwd s a t := by
    intro t ht
    have h1 := hdyck.1 t (by rw [subword_length]; omega)
    rwa [subword_take s a (a + (L : ℤ)) (by omega), wordSum_prefWord] at h1
  -- Key walk identity: for any `u ≤ v` in compressed coordinates,
  -- `walkFwd s_c u (v - u).toNat = walkFwd s (skipInterval a L u) (skipInterval a L v - skipInterval a L u).toNat`!
  have hwalk_eq : ∀ u v : ℤ, u ≤ v →
      walkFwd s_c u (v - u).toNat =
      walkFwd s (skipInterval a L u) (skipInterval a L v - skipInterval a L u).toNat := by
    intro u v huv
    by_cases h1 : v ≤ a
    · by_cases hva : v < a
      · have hsu : skipInterval a L u = u := by unfold skipInterval; rw [ite_eq_left (by omega)]
        have hsv' : skipInterval a L v = v := by unfold skipInterval; simp [hva]
        rw [hsu, hsv']
        unfold walkFwd walkNat; apply Finset.sum_congr rfl; intro i hi
        have hi_lt : i < (v - u).toNat := Finset.mem_range.mp hi
        dsimp only [s_c, skipInterval]; rw [ite_eq_left (by omega)]
      · have hveq : v = a := by omega
        rw [hveq]
        by_cases hua : u = a
        · rw [hua]; simp [walkFwd, walkNat]
        · have hu_lt : u < a := by omega
          have hsu' : skipInterval a L u = u := by unfold skipInterval; simp [hu_lt]
          have hsv' : skipInterval a L a = a + (L : ℤ) := by unfold skipInterval; simp
          rw [hsu', hsv']
          have hsplit := walkFwd_add s u (a - u).toNat L
          have hlen : (a - u).toNat + L = (a + (L : ℤ) - u).toNat := by omega
          have hidx : u + ((a - u).toNat : ℤ) = a := by omega
          rw [hlen, hidx, hD_sum, add_zero] at hsplit
          rw [hsplit]
          unfold walkFwd walkNat; apply Finset.sum_congr rfl; intro i hi
          have hi_lt : i < (a - u).toNat := Finset.mem_range.mp hi
          dsimp only [s_c, skipInterval]; rw [ite_eq_left (by omega)]
    · by_cases h2 : a ≤ u
      · -- Entirely right of `a`
        have hsu : skipInterval a L u = u + (L : ℤ) := by unfold skipInterval; rw [ite_eq_right (by omega)]
        have hsv : skipInterval a L v = v + (L : ℤ) := by unfold skipInterval; rw [ite_eq_right (by omega)]
        rw [hsu, hsv, show v + (L : ℤ) - (u + (L : ℤ)) = v - u by ring]
        unfold walkFwd walkNat; apply Finset.sum_congr rfl; intro i _
        dsimp only [s_c, skipInterval]; rw [ite_eq_right (by omega)]; congr 2; ring
      · -- Straddles `a`: `u < a < v`!
        have hu_lt : u < a := by omega
        have ha_lt : a < v := by omega
        have hsu : skipInterval a L u = u := by unfold skipInterval; simp [hu_lt]
        have hsv : skipInterval a L v = v + (L : ℤ) := by unfold skipInterval; rw [ite_eq_right (by omega)]
        rw [hsu, hsv]
        have hsc_split := walkFwd_add s_c u (a - u).toNat (v - a).toNat
        have hlen1 : (a - u).toNat + (v - a).toNat = (v - u).toNat := by omega
        have hidx1 : u + ((a - u).toNat : ℤ) = a := by omega
        rw [hlen1, hidx1] at hsc_split
        have hs_split1 := walkFwd_add s u (a - u).toNat (L + (v - a).toNat)
        have hlen2 : (a - u).toNat + (L + (v - a).toNat) = (v + (L : ℤ) - u).toNat := by omega
        rw [hlen2, hidx1, walkFwd_add s a L (v - a).toNat, hD_sum, zero_add] at hs_split1
        rw [hsc_split, hs_split1]
        congr 1
        · unfold walkFwd walkNat; apply Finset.sum_congr rfl; intro i hi
          have := Finset.mem_range.mp hi; dsimp only [s_c, skipInterval]; rw [ite_eq_left (by omega)]
        · unfold walkFwd walkNat; apply Finset.sum_congr rfl; intro i _
          dsimp only [s_c, skipInterval]; rw [ite_eq_right (by omega)]; congr 2; ring
  -- Part 1: `s_c ∈ goodLine` (since `walkFwd s_c z t` and `walkBwd s_c z t` track `s` outside `[a, a+L)`!)
  have hsc_good : s_c ∈ goodLine := by
    intro z
    constructor
    · rw [hitAll, Set.mem_iInter]; intro k
      -- For `z`, look at `s` starting at `skipInterval a L z` hitting `-(k + L)` (or just `-k` past `a + L`)!
      -- Even simpler: pick `t₀` large enough so `skipInterval a L z + t₀ ≥ a + L`, then after `t₀` the walk `s` hits `-k - walkFwd s (skipInterval a L z) t₀`!
      set z' := skipInterval a L z
      set t₀ : ℕ := (max (a + (L : ℤ)) z' - z').toNat
      set w₀ := walkFwd s z' t₀
      have hhit := Set.mem_iInter.mp (hs (z' + (t₀ : ℤ))).1 (k + w₀.natAbs)
      obtain ⟨t₁, ht₁⟩ := hhit
      -- Walk from `z'` hits `w₀ - (k + |w₀|) ≤ -k` at time `t₀ + t₁` (which is `≥ a + L`!)
      have hsum_end : walkFwd s z' (t₀ + t₁) ≤ -(k : ℤ) := by
        rw [walkFwd_add]; change w₀ + walkNat (fun i => s (z' + (t₀ : ℤ) + (i : ℤ))) t₁ ≤ -(k : ℤ)
        rw [ht₁]; omega
      have ht0_ge : a + (L : ℤ) ≤ z' + (t₀ : ℤ) := by omega
      have hz'_ge : z ≤ z' := by unfold z' skipInterval; split_ifs <;> omega
      set v : ℤ := z' + ((t₀ + t₁ : ℕ) : ℤ) - (L : ℤ)
      have hv_ge : z ≤ v := by
        have h1 : z ≤ z' - (L : ℤ) ∨ z < a := by
          unfold z' skipInterval; split_ifs <;> omega
        omega
      have hsv : skipInterval a L v = z' + ((t₀ + t₁ : ℕ) : ℤ) := by
        unfold skipInterval; rw [ite_eq_right (by omega)]; ring
      have hsc_le : walkFwd s_c z (v - z).toNat ≤ -(k : ℤ) := by
        rw [hwalk_eq z v hv_ge, hsv]
        have hto : (z' + ((t₀ + t₁ : ℕ) : ℤ) - z').toNat = t₀ + t₁ := by omega
        rwa [hto]
      obtain ⟨t, _, _, hteq⟩ := walkNat_exists_hit_down (fun i => s_c (z + (i : ℤ)))
        (Nat.zero_le (v - z).toNat) (by rw [walkNat_zero]; omega) hsc_le
      exact ⟨t, hteq⟩
    · rw [hitAll, Set.mem_iInter]; intro k
      set z' := skipInterval a L z
      set t₀ : ℕ := (z' - min (a - 1) z').toNat
      have hmin_le : z' - (t₀ : ℤ) ≤ a - 1 := by omega
      have hz'_le_or : z' = z ∨ a ≤ z := by unfold z' skipInterval; split_ifs <;> omega
      set w₀ := walkBwd s z' t₀
      have hhit := Set.mem_iInter.mp (hs (z' - (t₀ : ℤ))).2 (k + w₀.natAbs)
      obtain ⟨t₁, ht₁⟩ := hhit
      have hbwd_add : walkBwd s z' (t₀ + t₁) = w₀ + walkBwd s (z' - (t₀ : ℤ)) t₁ := by
        unfold walkBwd; rw [walkNat_add]
        congr 1; unfold walkNat; apply Finset.sum_congr rfl; intro i _; congr 3; push_cast; ring
      have hbwd_le : walkBwd s z' (t₀ + t₁) ≤ -(k : ℤ) := by
        rw [hbwd_add]; change w₀ + walkNat (fun i => !(s (z' - (t₀ : ℤ) - (i : ℤ)))) t₁ ≤ -(k : ℤ)
        rw [ht₁]; omega
      set u' : ℤ := z' - ((t₀ + t₁ : ℕ) : ℤ)
      have hu'_lt_a : u' < a := by omega
      have hsu' : skipInterval a L u' = u' := by unfold skipInterval; simp [hu'_lt_a]
      have hu'_le_z : u' ≤ z := by omega
      have hsc_bwd : walkBwd s_c z ((z - u').toNat + 1) = -walkFwd s_c u' ((z - u').toNat + 1) := by
        have := walkBwd_eq_walkFwd_sub s_c hu'_le_z (le_refl ((z - u').toNat + 1))
        rw [Nat.sub_self, show walkFwd s_c u' 0 = 0 from rfl, zero_sub] at this; exact this
      have hs_bwd : walkBwd s z' ((z' - u').toNat + 1) = -walkFwd s u' ((z' - u').toNat + 1) := by
        have := walkBwd_eq_walkFwd_sub s (show u' ≤ z' by omega) (le_refl ((z' - u').toNat + 1))
        rw [Nat.sub_self, show walkFwd s u' 0 = 0 from rfl, zero_sub] at this; exact this
      have hfwd_rel : walkFwd s_c u' ((z - u').toNat + 1) = walkFwd s u' ((z' - u').toNat + 1) := by
        have h1 := hwalk_eq u' (z + 1) (by omega)
        rw [hsu'] at h1
        have hto1 : (z + 1 - u').toNat = (z - u').toNat + 1 := by omega
        rw [hto1] at h1
        by_cases hza : z + 1 < a
        · have hsz1 : skipInterval a L (z + 1) = z' + 1 := by
            unfold z' skipInterval; simp [hza, show z < a by omega]
          rw [hsz1] at h1
          have hto2 : (z' + 1 - u').toNat = (z' - u').toNat + 1 := by omega
          rwa [hto2] at h1
        · by_cases hzeq : z + 1 = a
          · have hsz1 : skipInterval a L (z + 1) = a + (L : ℤ) := by unfold skipInterval; rw [hzeq]; simp
            have hz'_eq : z' = a - 1 := by unfold z' skipInterval; rw [ite_eq_left (by omega)]; omega
            rw [hsz1] at h1
            have hsplit := walkFwd_add s u' ((z' - u').toNat + 1) L
            have hlen : ((z' - u').toNat + 1) + L = (a + (L : ℤ) - u').toNat := by omega
            have hidx : u' + (((z' - u').toNat + 1 : ℕ) : ℤ) = a := by omega
            rw [hlen, hidx, hD_sum, add_zero] at hsplit
            rwa [hsplit] at h1
          · have hsz1 : skipInterval a L (z + 1) = z' + 1 := by
              unfold z' skipInterval; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring
            rw [hsz1] at h1
            have hto2 : (z' + 1 - u').toNat = (z' - u').toNat + 1 := by omega
            rwa [hto2] at h1
      have hstep_exact : walkBwd s_c z (z - u').toNat = walkBwd s z' (t₀ + t₁) := by
        have h1 : walkBwd s_c z ((z - u').toNat + 1) = walkBwd s_c z (z - u').toNat + signVal (!(s_c u')) := by
          unfold walkBwd; rw [walkNat_succ]
          have hidx : z - ((z - u').toNat : ℤ) = u' := by omega
          rw [hidx]
        have h2 : walkBwd s z' ((z' - u').toNat + 1) = walkBwd s z' (z' - u').toNat + signVal (!(s u')) := by
          unfold walkBwd; rw [walkNat_succ]
          have hidx : z' - ((z' - u').toNat : ℤ) = u' := by omega
          rw [hidx]
        have hsc_u' : s_c u' = s u' := by dsimp only [s_c]; rw [hsu']
        have hlen : (z' - u').toNat = t₀ + t₁ := by omega
        rw [hsc_u'] at h1; rw [hlen] at h2 hs_bwd hfwd_rel
        linarith
      have hsc_le : walkBwd s_c z (z - u').toNat ≤ -(k : ℤ) := by rw [hstep_exact]; exact hbwd_le
      obtain ⟨t, _, _, hteq⟩ := walkNat_exists_hit_down (fun i => !(s_c (z - (i : ℤ))))
        (Nat.zero_le (z - u').toNat) (by rw [walkNat_zero]; omega) hsc_le
      exact ⟨t, hteq⟩
  -- Part 2: Prove `lineMatch s (skipInterval a L n) = skipInterval a L (lineMatch s_c n)`!
  refine ⟨hsc_good, fun n => ?_⟩
  have hdyck_iff : ∀ u v : ℤ, u < v →
      (isDyck (subword s_c (u + 1) v) ↔
      isDyck (subword s (skipInterval a L u + 1) (skipInterval a L v))) := by
    intro u v huv
    -- Note `walkFwd s_c (u + 1) (v - (u + 1)).toNat = walkFwd s (skipInterval a L u + 1) (skipInterval a L v - (skipInterval a L u + 1)).toNat`!
    have hsum_eq : walkFwd s_c (u + 1) (v - (u + 1)).toNat =
        walkFwd s (skipInterval a L u + 1) (skipInterval a L v - (skipInterval a L u + 1)).toNat := by
      have h1 := hwalk_eq (u + 1) v (by omega)
      by_cases hua : u + 1 = a
      · have hsu : skipInterval a L u = a - 1 := by unfold skipInterval; rw [ite_eq_left (by omega)]; omega
        have hsu1 : skipInterval a L (u + 1) = a + (L : ℤ) := by unfold skipInterval; rw [hua]; simp
        rw [hsu1] at h1; rw [hsu, show a - 1 + 1 = a by ring]
        have hsplit := walkFwd_add s a L (skipInterval a L v - (a + (L : ℤ))).toNat
        have hlen : L + (skipInterval a L v - (a + (L : ℤ))).toNat = (skipInterval a L v - a).toNat := by
          have : a + (L : ℤ) ≤ skipInterval a L v := by
            unfold skipInterval; rw [ite_eq_right (by omega)]; omega
          omega
        rw [hlen, hD_sum, zero_add] at hsplit
        exact h1.trans hsplit.symm
      · have hsu1 : skipInterval a L (u + 1) = skipInterval a L u + 1 := by
          unfold skipInterval; split_ifs <;> omega
        rwa [hsu1] at h1
    constructor
    · rintro ⟨hpref, hsum⟩
      rw [wordSum_subword s_c (by omega)] at hsum
      refine ⟨?_, ?_⟩
      · intro t ht
        rw [subword_length] at ht
        rw [subword_take s _ _ ht, wordSum_prefWord]
        -- Case split on whether endpoint `z := skipInterval a L u + 1 + t` lies inside `[a, a + L)` or outside!
        set z : ℤ := skipInterval a L u + 1 + (t : ℤ)
        by_cases hz_in : a ≤ z ∧ z < a + (L : ℤ)
        · -- `z ∈ [a, a + L)` ⇒ `skipInterval a L u + 1 ≤ a` (so `u < a`)!
          have hu_lt : u < a := by
            by_contra hge
            have hsu' : skipInterval a L u = u + (L : ℤ) := by unfold skipInterval; simp [show ¬ u < a by omega]
            dsimp only [z] at hz_in
            rw [hsu'] at hz_in; omega
          have hsu : skipInterval a L u = u := by unfold skipInterval; simp [hu_lt]
          have hsplit := walkFwd_add s (u + 1) (a - (u + 1)).toNat (z - a).toNat
          have hlen : (a - (u + 1)).toNat + (z - a).toNat = t := by omega
          have hidx : u + 1 + ((a - (u + 1)).toNat : ℤ) = a := by omega
          rw [hsu]
          change 0 ≤ walkFwd s (u + 1) t
          rw [← hlen, hsplit, hidx]
          have h1 : 0 ≤ walkFwd s (u + 1) (a - (u + 1)).toNat := by
            have h1' := hpref (a - (u + 1)).toNat (by
              rw [subword_length]
              have hv_ge : a ≤ v := by
                by_contra hlt; have : skipInterval a L v = v := by unfold skipInterval; simp [hlt]
                omega
              omega)
            rw [subword_take s_c (u + 1) v (by
              have hv_ge : a ≤ v := by
                by_contra hlt; have : skipInterval a L v = v := by unfold skipInterval; simp [hlt]
                omega
              omega), wordSum_prefWord] at h1'
            have heq_pre : walkFwd s_c (u + 1) (a - (u + 1)).toNat = walkFwd s (u + 1) (a - (u + 1)).toNat := by
              unfold walkFwd walkNat; apply Finset.sum_congr rfl; intro i hi
              have := Finset.mem_range.mp hi; dsimp only [s_c, skipInterval]; rw [ite_eq_left (by omega)]
            rwa [← heq_pre]
          have h2 := hD_pref (z - a).toNat (by omega)
          omega
        · -- `z ∉ [a, a + L)`, so `z = skipInterval a L w` for some `w ∈ [u + 1, v]` (or `z = a + L` with `w = a`)!
          set w : ℤ := if z < a then z else z - (L : ℤ)
          have hw_lo : u + 1 ≤ w := by
            have hz_def : z = skipInterval a L u + 1 + (t : ℤ) := rfl
            by_cases hu : u < a
            · have hsu : skipInterval a L u = u := by unfold skipInterval; simp [hu]
              dsimp only [w]; split_ifs <;> omega
            · have hsu : skipInterval a L u = u + (L : ℤ) := by unfold skipInterval; simp [hu]
              dsimp only [w]; split_ifs <;> omega
          have hw_hi : w ≤ v := by
            have hz_def : z = skipInterval a L u + 1 + (t : ℤ) := rfl
            by_cases hv : v < a
            · have hsv : skipInterval a L v = v := by unfold skipInterval; simp [hv]
              have hsu : skipInterval a L u = u := by unfold skipInterval; simp [show u < a by omega]
              dsimp only [w]; split_ifs <;> omega
            · have hsv : skipInterval a L v = v + (L : ℤ) := by unfold skipInterval; simp [hv]
              by_cases hu : u < a
              · have hsu : skipInterval a L u = u := by unfold skipInterval; simp [hu]
                dsimp only [w]; split_ifs <;> omega
              · have hsu : skipInterval a L u = u + (L : ℤ) := by unfold skipInterval; simp [hu]
                dsimp only [w]; split_ifs <;> omega
          have h1 := hpref (w - (u + 1)).toNat (by rw [subword_length]; omega)
          rw [subword_take s_c (u + 1) v (by omega), wordSum_prefWord] at h1
          have heq_w : walkFwd s_c (u + 1) (w - (u + 1)).toNat = walkFwd s (skipInterval a L u + 1) t := by
            have h := hwalk_eq (u + 1) w hw_lo
            have hsw : skipInterval a L w = z := by
              unfold skipInterval; dsimp only [w]; split_ifs <;> omega
            rw [hsw] at h
            by_cases hua : u + 1 = a
            · have hsu : skipInterval a L u = a - 1 := by unfold skipInterval; rw [ite_eq_left_iff.mpr (by omega)]; omega
              have hsu1 : skipInterval a L (u + 1) = a + (L : ℤ) := by unfold skipInterval; rw [hua]; simp
              rw [hsu1] at h; rw [hsu, show a - 1 + 1 = a by ring]
              have hsplit := walkFwd_add s a L (z - (a + (L : ℤ))).toNat
              have hlen : L + (z - (a + (L : ℤ))).toNat = t := by omega
              rw [hlen, hD_sum, zero_add] at hsplit
              exact h.trans hsplit.symm
            · have hsu1 : skipInterval a L (u + 1) = skipInterval a L u + 1 := by
                unfold skipInterval; split_ifs <;> omega
              rw [hsu1] at h
              have hto : (z - (skipInterval a L u + 1)).toNat = t := by omega
              rwa [hto] at h
          change 0 ≤ walkFwd s (skipInterval a L u + 1) t
          rw [← heq_w]; exact h1
      · rw [wordSum_subword s (by have := skipInterval_strictMono a L huv; omega), ← hsum_eq]; exact hsum
    · rintro ⟨hpref, hsum⟩
      rw [wordSum_subword s (by have := skipInterval_strictMono a L huv; omega)] at hsum
      refine ⟨?_, ?_⟩
      · intro t ht
        rw [subword_length] at ht
        rw [subword_take s_c (u + 1) v ht, wordSum_prefWord]
        set w : ℤ := u + 1 + (t : ℤ)
        have h := hwalk_eq (u + 1) w (by omega)
        have hto : (w - (u + 1)).toNat = t := by omega
        rw [hto] at h
        have h1 := hpref (skipInterval a L w - (skipInterval a L u + 1)).toNat (by
          rw [subword_length]
          have : skipInterval a L w ≤ skipInterval a L v := (skipInterval_strictMono a L).monotone (by omega)
          omega)
        rw [subword_take s _ _ (by
          have : skipInterval a L w ≤ skipInterval a L v := (skipInterval_strictMono a L).monotone (by omega)
          omega), wordSum_prefWord] at h1
        change 0 ≤ walkFwd s (skipInterval a L u + 1) (skipInterval a L w - (skipInterval a L u + 1)).toNat at h1
        by_cases hua : u + 1 = a
        · have hsu : skipInterval a L u = a - 1 := by unfold skipInterval; rw [ite_eq_left (by omega)]; omega
          have hsu1 : skipInterval a L (u + 1) = a + (L : ℤ) := by unfold skipInterval; rw [hua]; simp
          rw [hsu1] at h; rw [hsu, show a - 1 + 1 = a by ring] at h1
          have hsplit := walkFwd_add s a L (skipInterval a L w - (a + (L : ℤ))).toNat
          have hlen : L + (skipInterval a L w - (a + (L : ℤ))).toNat = (skipInterval a L w - a).toNat := by
            have : a + (L : ℤ) ≤ skipInterval a L w := by unfold skipInterval; rw [ite_eq_right (by omega)]; omega
            omega
          rw [hlen, hD_sum, zero_add] at hsplit
          change 0 ≤ walkFwd s_c (u + 1) t; rw [h, ← hsplit]; exact h1
        · have hsu1 : skipInterval a L (u + 1) = skipInterval a L u + 1 := by
            unfold skipInterval; split_ifs <;> omega
          rw [hsu1] at h
          change 0 ≤ walkFwd s_c (u + 1) t; rwa [h]
      · rw [wordSum_subword s_c (by omega), hsum_eq]; exact hsum
  -- Deduce `lineMatch s (skipInterval a L n) = skipInterval a L (lineMatch s_c n)`!
  set m := lineMatch s_c n
  rcases lt_or_gt_of_ne (lineMatch_ne_self hsc_good n).symm with hfwd | hbwd
  · have hsc := (lineMatch_eq_iff_of_lt hsc_good hfwd).mp rfl
    exact (lineMatch_eq_iff_of_lt hs (skipInterval_strictMono a L hfwd)).mpr
      ⟨hsc.1, hsc.2.1, (hdyck_iff n m hfwd).mp hsc.2.2⟩
  · have hsym_sc : lineMatch s_c m = n := by
      change (lineMatch s_c * lineMatch s_c) n = n; rw [lineMatch_sq_one]; rfl
    have hsc := (lineMatch_eq_iff_of_lt hsc_good hbwd).mp hsym_sc
    have hs_m : lineMatch s (skipInterval a L m) = skipInterval a L n :=
      (lineMatch_eq_iff_of_lt hs (skipInterval_strictMono a L hbwd)).mpr
        ⟨hsc.1, hsc.2.1, (hdyck_iff m n hbwd).mp hsc.2.2⟩
    have := congrArg (lineMatch s) hs_m
    have hsq : lineMatch s (lineMatch s (skipInterval a L m)) = skipInterval a L m := by
      change (lineMatch s * lineMatch s) _ = _; rw [lineMatch_sq_one]; rfl
    rw [hsq] at this
    exact this.symm

/-- Measurability of `fun s => lineMatch s x` for every `x : ℤ`. -/
lemma measurable_lineMatch_apply (x : ℤ) : Measurable (fun s : ℤ → Bool => lineMatch s x) := by
  classical
  refine measurable_to_countable' (fun y => ?_)
  by_cases hxy : x = y
  · subst hxy
    have heq : (fun s : ℤ → Bool => lineMatch s x) ⁻¹' {x} = goodLineᶜ := by
      ext s; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff]
      constructor
      · intro h hs; exact lineMatch_ne_self hs x h
      · intro hns; unfold lineMatch; simp [hns]
    rw [heq]; exact measurableSet_goodLine.compl
  · have heq : (fun s : ℤ → Bool => lineMatch s x) ⁻¹' {y} =
        goodLine ∩
        if x < y then {s | s x = true ∧ s y = false ∧ isDyck (subword s (x + 1) y)}
        else {s | s y = true ∧ s x = false ∧ isDyck (subword s (y + 1) x)} := by
      ext s
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff]
      constructor
      · intro h
        have hs : s ∈ goodLine := by
          by_contra hns; unfold lineMatch at h; simp [hns] at h; exact hxy h
        refine ⟨hs, ?_⟩
        split_ifs with hlt
        · exact (lineMatch_eq_iff_of_lt hs hlt).mp h
        · have hgt : y < x := by omega
          have hsym : lineMatch s y = x := by
            have := congrArg (lineMatch s) h
            have hsq : lineMatch s (lineMatch s x) = x := by
              change (lineMatch s * lineMatch s) x = x; rw [lineMatch_sq_one]; rfl
            rw [hsq] at this; exact this.symm
          exact (lineMatch_eq_iff_of_lt hs hgt).mp hsym
      · rintro ⟨hs, hcond⟩
        split_ifs at hcond with hlt
        · exact (lineMatch_eq_iff_of_lt hs hlt).mpr hcond
        · have hgt : y < x := by omega
          have hsym := (lineMatch_eq_iff_of_lt hs hgt).mpr hcond
          have := congrArg (lineMatch s) hsym
          have hsq : lineMatch s (lineMatch s y) = y := by
            change (lineMatch s * lineMatch s) y = y; rw [lineMatch_sq_one]; rfl
          rw [hsq] at this; exact this.symm
    rw [heq]
    refine measurableSet_goodLine.inter ?_
    have hmeas_cond : ∀ u v : ℤ, MeasurableSet {s : ℤ → Bool | s u = true ∧ s v = false ∧ isDyck (subword s (u + 1) v)} := by
      intro u v
      have h1 : MeasurableSet {s : ℤ → Bool | s u = true} := by
        change MeasurableSet ((fun s : ℤ → Bool => s u) ⁻¹' {true})
        exact (measurable_pi_apply u) (measurableSet_singleton true)
      have h2 : MeasurableSet {s : ℤ → Bool | s v = false} := by
        change MeasurableSet ((fun s : ℤ → Bool => s v) ⁻¹' {false})
        exact (measurable_pi_apply v) (measurableSet_singleton false)
      have h3 : MeasurableSet {s : ℤ → Bool | isDyck (subword s (u + 1) v)} := by
        let L := (v - (u + 1)).toNat
        have heval : Measurable (fun s : ℤ → Bool => fun i : Fin L => s (u + 1 + (i.1 : ℤ))) :=
          Measurable.of_eval (fun i : Fin L => measurable_pi_apply (u + 1 + (i.1 : ℤ)))
        exact heval (MeasurableSet.of_discrete : MeasurableSet {g : Fin L → Bool | isDyck (List.ofFn g)})
      exact h1.inter (h2.inter h3)
    split_ifs
    · exact hmeas_cond x y
    · exact hmeas_cond y x

-- ----------------------------------------------------------------------------
-- Skip-zero matching (`G₁` lower layer): compresses `ℤ \ {0}` onto `ℤ`!
-- ----------------------------------------------------------------------------

/-- Order-preserving bijection `ℤ ≃ {z : ℤ // z ≠ 0}` via `skipInterval 0 1`. -/
def skipZeroMap (n : ℤ) : ℤ := skipInterval 0 1 n

lemma skipZeroMap_ne_zero (n : ℤ) : skipZeroMap n ≠ 0 := by
  unfold skipZeroMap skipInterval; split_ifs <;> omega

lemma skipZeroMap_injective : Function.Injective skipZeroMap :=
  skipInterval_injective 0 1

def unskipZero (z : ℤ) : ℤ := if z < 0 then z else z - 1

lemma unskipZero_skipZeroMap (n : ℤ) : unskipZero (skipZeroMap n) = n := by
  unfold unskipZero skipZeroMap skipInterval; split_ifs <;> omega

lemma skipZeroMap_unskipZero {z : ℤ} (hz : z ≠ 0) : skipZeroMap (unskipZero z) = z := by
  unfold unskipZero skipZeroMap skipInterval; split_ifs <;> omega

/-- Compress `s : ℤ → Bool` by omitting site `0`. -/
def compressZero (s : ℤ → Bool) : ℤ → Bool := fun n => s (skipZeroMap n)

lemma measurable_compressZero : Measurable compressZero :=
  Measurable.of_eval (fun n => measurable_pi_apply (skipZeroMap n))

theorem fairProd_map_compressZero : (fairProd ℤ).map compressZero = fairProd ℤ :=
  fairProd_map_comp_inj skipZeroMap_injective

/-- First-return matching on `ℤ \ {0}` leaving `0` as a unique fixed point (lower layer of `G₁`). -/
noncomputable def skipZeroMatch (s : ℤ → Bool) : Equiv.Perm ℤ :=
  { toFun := fun z => if z = 0 then 0 else skipZeroMap (lineMatch (compressZero s) (unskipZero z))
    invFun := fun z => if z = 0 then 0 else skipZeroMap (lineMatch (compressZero s) (unskipZero z))
    left_inv := by
      intro z
      by_cases hz : z = 0
      · simp [hz]
      · simp only [hz, ite_false, skipZeroMap_ne_zero, unskipZero_skipZeroMap]
        have hsq : lineMatch (compressZero s) (lineMatch (compressZero s) (unskipZero z)) = unskipZero z := by
          change (lineMatch (compressZero s) * lineMatch (compressZero s)) _ = _
          rw [lineMatch_sq_one]; rfl
        rw [hsq, skipZeroMap_unskipZero hz]
    right_inv := by
      intro z
      by_cases hz : z = 0
      · simp [hz]
      · simp only [hz, ite_false, skipZeroMap_ne_zero, unskipZero_skipZeroMap]
        have hsq : lineMatch (compressZero s) (lineMatch (compressZero s) (unskipZero z)) = unskipZero z := by
          change (lineMatch (compressZero s) * lineMatch (compressZero s)) _ = _
          rw [lineMatch_sq_one]; rfl
        rw [hsq, skipZeroMap_unskipZero hz] }

lemma skipZeroMatch_sq_one (s : ℤ → Bool) : skipZeroMatch s * skipZeroMatch s = 1 := by
  apply Equiv.Perm.ext; intro z
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  exact (skipZeroMatch s).left_inv z

lemma skipZeroMatch_fixed_iff {s : ℤ → Bool} (hs : compressZero s ∈ goodLine) (z : ℤ) :
    skipZeroMatch s z = z ↔ z = 0 := by
  unfold skipZeroMatch; dsimp only [Equiv.coe_fn_mk]
  by_cases hz : z = 0
  · simp [hz]
  · simp only [hz, ite_false, iff_false]
    intro heq
    have := congrArg unskipZero heq
    rw [unskipZero_skipZeroMap] at this
    exact lineMatch_ne_self hs (unskipZero z) this

lemma measurable_skipZeroMatch_apply (z : ℤ) : Measurable (fun s : ℤ → Bool => skipZeroMatch s z) := by
  unfold skipZeroMatch; dsimp only [Equiv.coe_fn_mk]
  by_cases hz : z = 0
  · simp only [hz, ite_true]; exact measurable_const
  · simp only [hz, ite_false]
    exact (measurable_of_countable _).comp ((measurable_lineMatch_apply (unskipZero z)).comp measurable_compressZero)

-- ----------------------------------------------------------------------------
-- Infinite Noodle Space `NoodleSpace`, `G₀`, `G₁`, `E₀`, `E₁`, and `b(I)`
-- ----------------------------------------------------------------------------

/-- Full two-layer infinite noodle probability space `Ω := (ℤ × Bool) → Bool`
(`false` = lower layer, `true` = upper layer). -/
abbrev NoodleSpace := (ℤ × Bool) → Bool

/-- Canonical i.i.d. fair-coin probability measure on `NoodleSpace`. -/
noncomputable abbrev noodleMeasure : Measure NoodleSpace := fairProd (ℤ × Bool)

def lowerWord (ω : NoodleSpace) : ℤ → Bool := fun z => ω (z, false)
def upperWord (ω : NoodleSpace) : ℤ → Bool := fun z => ω (z, true)

lemma measurable_lowerWord : Measurable lowerWord :=
  Measurable.of_eval (fun z => measurable_pi_apply (z, false))

lemma measurable_upperWord : Measurable upperWord :=
  Measurable.of_eval (fun z => measurable_pi_apply (z, true))

theorem noodleMeasure_map_lowerWord : noodleMeasure.map lowerWord = fairProd ℤ :=
  fairProd_map_comp_inj (fun _ _ h => (Prod.mk.inj h).1)

theorem noodleMeasure_map_upperWord : noodleMeasure.map upperWord = fairProd ℤ :=
  fairProd_map_comp_inj (fun _ _ h => (Prod.mk.inj h).1)

/-- Full-measure recurrent set of infinite noodle configurations. -/
def goodNoodle : Set NoodleSpace :=
  {ω | upperWord ω ∈ goodLine ∧ lowerWord ω ∈ goodLine ∧ compressZero (lowerWord ω) ∈ goodLine}

lemma measurableSet_goodNoodle : MeasurableSet goodNoodle :=
  (measurable_upperWord measurableSet_goodLine).inter
    ((measurable_lowerWord measurableSet_goodLine).inter
      ((measurable_compressZero.comp measurable_lowerWord) measurableSet_goodLine))

theorem noodleMeasure_goodNoodle : noodleMeasure goodNoodle = 1 := by
  have h1 : noodleMeasure (upperWord ⁻¹' goodLine) = 1 := by
    rw [← Measure.map_apply measurable_upperWord measurableSet_goodLine,
        noodleMeasure_map_upperWord, fairProd_goodLine]
  have h2 : noodleMeasure (lowerWord ⁻¹' goodLine) = 1 := by
    rw [← Measure.map_apply measurable_lowerWord measurableSet_goodLine,
        noodleMeasure_map_lowerWord, fairProd_goodLine]
  have h3 : noodleMeasure ((compressZero ∘ lowerWord) ⁻¹' goodLine) = 1 := by
    rw [← Measure.map_apply (measurable_compressZero.comp measurable_lowerWord) measurableSet_goodLine,
        ← Measure.map_map measurable_compressZero measurable_lowerWord,
        noodleMeasure_map_lowerWord, fairProd_map_compressZero, fairProd_goodLine]
  have hcompl : noodleMeasure goodNoodleᶜ = 0 := by
    have heq : goodNoodleᶜ = (upperWord ⁻¹' goodLine)ᶜ ∪
        ((lowerWord ⁻¹' goodLine)ᶜ ∪ ((compressZero ∘ lowerWord) ⁻¹' goodLine)ᶜ) := by
      ext ω
      simp only [goodNoodle, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union,
        Set.mem_preimage, Function.comp_apply]
      tauto
    rw [heq]
    have hc1 : noodleMeasure (upperWord ⁻¹' goodLine)ᶜ = 0 := by
      rw [prob_compl_eq_one_sub (measurable_upperWord measurableSet_goodLine), h1, tsub_self]
    have hc2 : noodleMeasure (lowerWord ⁻¹' goodLine)ᶜ = 0 := by
      rw [prob_compl_eq_one_sub (measurable_lowerWord measurableSet_goodLine), h2, tsub_self]
    have hc3 : noodleMeasure ((compressZero ∘ lowerWord) ⁻¹' goodLine)ᶜ = 0 := by
      rw [prob_compl_eq_one_sub ((measurable_compressZero.comp measurable_lowerWord) measurableSet_goodLine), h3, tsub_self]
    refine le_antisymm ?_ bot_le
    calc noodleMeasure _ ≤ noodleMeasure (upperWord ⁻¹' goodLine)ᶜ +
            (noodleMeasure (lowerWord ⁻¹' goodLine)ᶜ + noodleMeasure ((compressZero ∘ lowerWord) ⁻¹' goodLine)ᶜ) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ = 0 := by rw [hc1, hc2, hc3]; simp
  have h := prob_compl_eq_one_sub (μ := noodleMeasure) measurableSet_goodNoodle
  rw [hcompl] at h
  exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp h.symm)

/-- Layer matching involution `α_ε ω` on `ℤ × Bool` (`ε % 2 = 0` for `G₀`, `ε % 2 = 1` for `G₁`). -/
noncomputable def alphaInf (ε : ℕ) (ω : NoodleSpace) : Equiv.Perm (ℤ × Bool) :=
  { toFun := fun p =>
      if p.2 then (lineMatch (upperWord ω) p.1, true)
      else (if ε % 2 = 0 then lineMatch (lowerWord ω) p.1 else skipZeroMatch (lowerWord ω) p.1, false)
    invFun := fun p =>
      if p.2 then (lineMatch (upperWord ω) p.1, true)
      else (if ε % 2 = 0 then lineMatch (lowerWord ω) p.1 else skipZeroMatch (lowerWord ω) p.1, false)
    left_inv := by
      rintro ⟨z, b⟩
      cases b with
      | true =>
        simp only [ite_true]
        have hsq : lineMatch (upperWord ω) (lineMatch (upperWord ω) z) = z := by
          change (lineMatch (upperWord ω) * lineMatch (upperWord ω)) z = z
          rw [lineMatch_sq_one]; rfl
        rw [hsq]
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        split_ifs
        · have hsq : lineMatch (lowerWord ω) (lineMatch (lowerWord ω) z) = z := by
            change (lineMatch (lowerWord ω) * lineMatch (lowerWord ω)) z = z
            rw [lineMatch_sq_one]; rfl
          rw [hsq]
        · have hsq : skipZeroMatch (lowerWord ω) (skipZeroMatch (lowerWord ω) z) = z := by
            change (skipZeroMatch (lowerWord ω) * skipZeroMatch (lowerWord ω)) z = z
            rw [skipZeroMatch_sq_one]; rfl
          rw [hsq]
    right_inv := by
      rintro ⟨z, b⟩
      cases b with
      | true =>
        simp only [ite_true]
        have hsq : lineMatch (upperWord ω) (lineMatch (upperWord ω) z) = z := by
          change (lineMatch (upperWord ω) * lineMatch (upperWord ω)) z = z
          rw [lineMatch_sq_one]; rfl
        rw [hsq]
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        split_ifs
        · have hsq : lineMatch (lowerWord ω) (lineMatch (lowerWord ω) z) = z := by
            change (lineMatch (lowerWord ω) * lineMatch (lowerWord ω)) z = z
            rw [lineMatch_sq_one]; rfl
          rw [hsq]
        · have hsq : skipZeroMatch (lowerWord ω) (skipZeroMatch (lowerWord ω) z) = z := by
            change (skipZeroMatch (lowerWord ω) * skipZeroMatch (lowerWord ω)) z = z
            rw [skipZeroMatch_sq_one]; rfl
          rw [hsq] }

lemma alphaInf_sq_one (ε : ℕ) (ω : NoodleSpace) : alphaInf ε ω * alphaInf ε ω = 1 := by
  apply Equiv.Perm.ext; intro p
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  exact (alphaInf ε ω).left_inv p

/-- Dihedral walk permutation `g_ε ω = α_ε ω * β` on `ℤ × Bool`. -/
noncomputable def gInf (ε : ℕ) (ω : NoodleSpace) : Equiv.Perm (ℤ × Bool) :=
  alphaInf ε ω * siteFlip ℤ

/-- Number of ends `E_ε(ω)` of the infinite noodle `G_ε(ω)`. -/
noncomputable def EInf (ε : ℕ) (ω : NoodleSpace) : ℕ∞ :=
  numEnds (gInf ε ω)

/-- Number of ends of infinite components meeting a finite set `I : Finset ℤ`: `b_ε(I, ω)`. -/
noncomputable def bInf (ε : ℕ) (I : Finset ℤ) (ω : NoodleSpace) : ℕ∞ :=
  bCount (gInf ε ω) I

/-- **`E₁` is almost surely odd (or `∞`):** from `DihedralPaths.numEnds_odd_of_unique_fixed`. -/
theorem E1_odd_ae : ∀ᵐ ω ∂noodleMeasure,
    EInf 1 ω = ⊤ ∨ ∃ k : ℕ, EInf 1 ω = ((2 * k + 1 : ℕ) : ℕ∞) := by
  have hae : ∀ᵐ ω ∂noodleMeasure, ω ∈ goodNoodle := by
    rw [ae_iff]
    change noodleMeasure goodNoodleᶜ = 0
    rw [prob_compl_eq_one_sub (μ := noodleMeasure) measurableSet_goodNoodle, noodleMeasure_goodNoodle, tsub_self]
  filter_upwards [hae] with ω hω
  have hodd := numEnds_odd_of_unique_fixed (alphaInf 1 ω) (siteFlip ℤ) (alphaInf_sq_one 1 ω) (siteFlip_sq_one ℤ) (siteFlip_fpf ℤ)
    (p₀ := (0, false)) (by
      unfold alphaInf; dsimp only [Equiv.coe_fn_mk]
      simp [skipZeroMatch])
    (fun p hp => by
      rcases p with ⟨z, b⟩
      unfold alphaInf at hp; dsimp only [Equiv.coe_fn_mk] at hp
      cases b with
      | true =>
        simp only [ite_true, Prod.mk.injEq, and_true] at hp
        exact absurd hp (lineMatch_ne_self hω.1 z)
      | false =>
        simp only [Bool.false_eq_true, ite_false, show (1 : ℕ) % 2 ≠ 0 by decide, Prod.mk.injEq, and_true] at hp
        exact Prod.ext ((skipZeroMatch_fixed_iff hω.2.2 z).mp hp) rfl)
  rcases hodd with htop | ⟨k, hk⟩
  · exact Or.inl htop
  · right; refine ⟨k, ?_⟩
    unfold EInf gInf
    have hne : numEnds (alphaInf 1 ω * siteFlip ℤ) ≠ ⊤ := by
      intro htop
      rw [htop] at hk; simp at hk
    rw [← ENat.natCast_toNat hne, hk]

open Classical in
/-- **Last-exit cardinality formula for `bCount`:**
For ANY involution `α` on `V × Bool` and any finite `I : Finset V`,
`bCount (α * siteFlip V) I` equals the finite cardinality of last-exit stubs in `I × Bool`! -/
theorem bCount_eq_lastExit_card {V : Type*} [DecidableEq V] (α : Equiv.Perm (V × Bool))
    (hα : α * α = 1) (I : Finset V) :
    let g := α * siteFlip V
    bCount g I = (((I ×ˢ (Finset.univ : Finset Bool)).filter
      (fun x => ∀ t : ℕ, 1 ≤ t → ((g ^ t) x).1 ∉ I)).card : ℕ∞) := by
  intro g
  set L : Finset (V × Bool) := (I ×ˢ (Finset.univ : Finset Bool)).filter
    (fun x => ∀ t : ℕ, 1 ≤ t → ((g ^ t) x).1 ∉ I)
  have hinf_of_mem : ∀ x ∈ L, (gOrbit g x).Infinite := by
    intro x hx hfin
    rw [Finset.mem_filter, Finset.mem_product] at hx
    have hmaps : Set.MapsTo (fun n : ℕ => (g ^ n) x) Set.univ (gOrbit g x) := fun n _ =>
      ⟨(n : ℤ), by simp [zpow_natCast]⟩
    obtain ⟨m, _, n, _, hne, heq⟩ :=
      Set.Infinite.exists_ne_map_eq_of_mapsTo Set.infinite_univ hmaps hfin
    have hret_of_lt : ∀ a b : ℕ, a < b → (g ^ a) x = (g ^ b) x → False := by
      intro a b hlt hab
      have h1 := congrArg (g ^ (-(a : ℤ))) hab
      change (g ^ (-(a : ℤ)) * g ^ (a : ℕ)) x = (g ^ (-(a : ℤ)) * g ^ (b : ℕ)) x at h1
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add, ← zpow_add, neg_add_cancel, zpow_zero] at h1
      have hcast : -(a : ℤ) + (b : ℤ) = ((b - a : ℕ) : ℤ) := by omega
      rw [hcast, zpow_natCast] at h1
      exact hx.2 (b - a) (by omega) (h1.symm ▸ hx.1.1)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hret_of_lt m n hlt heq
    · exact hret_of_lt n m hgt heq.symm
  have hbij : Set.BijOn (fun x : V × Bool => gOrbit g x) (L : Set (V × Bool)) (infOrbitsMeeting g I) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hx' : x ∈ L := Finset.mem_coe.mp hx
      have hxI : x.1 ∈ I := (Finset.mem_product.mp (Finset.mem_filter.mp hx').1).1
      exact ⟨⟨x, rfl, hinf_of_mem x hx'⟩, x, ⟨0, by simp⟩, hxI⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁' : x₁ ∈ L := Finset.mem_coe.mp hx₁
      have hx₂' : x₂ ∈ L := Finset.mem_coe.mp hx₂
      have hx₁p := Finset.mem_filter.mp hx₁'
      have hx₂p := Finset.mem_filter.mp hx₂'
      have hO : gOrbit g x₁ ∈ infOrbitsMeeting g I :=
        ⟨⟨x₁, rfl, hinf_of_mem x₁ hx₁'⟩, x₁, ⟨0, by simp⟩, (Finset.mem_product.mp hx₁p.1).1⟩
      obtain ⟨y, hy, huniq⟩ := exists_unique_last_exit α hα I hO
      have h1 := huniq x₁ ⟨⟨0, by simp⟩, (Finset.mem_product.mp hx₁p.1).1, hx₁p.2⟩
      have hx₂_mem : x₂ ∈ gOrbit g x₁ := by
        dsimp only at heq; rw [heq]; exact ⟨0, by simp⟩
      have h2 := huniq x₂ ⟨hx₂_mem, (Finset.mem_product.mp hx₂p.1).1, hx₂p.2⟩
      exact h1.trans h2.symm
    · intro O hO
      obtain ⟨x, ⟨hxO, hxI, hfor⟩, _⟩ := exists_unique_last_exit α hα I hO
      refine ⟨x, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxI, Finset.mem_univ _⟩, hfor⟩), ?_⟩
      obtain ⟨⟨s, rfl, _⟩, _⟩ := hO
      exact gOrbit_eq_of_mem hxO
  unfold bCount
  rw [← hbij.image_eq, hbij.2.1.encard_image, Set.encard_coe_eq_coe_finsetCard]

/-- Measurability of `fun ω => (gInf ε ω ^ t) x` for every `t : ℕ` and `x : ℤ × Bool`. -/
lemma measurable_gInf_pow (ε : ℕ) (t : ℕ) (x : ℤ × Bool) :
    Measurable (fun ω : NoodleSpace => (gInf ε ω ^ t) x) := by
  have hstep : ∀ y : ℤ × Bool, Measurable (fun ω : NoodleSpace => gInf ε ω y) := by
    intro ⟨z, b⟩
    unfold gInf alphaInf siteFlip
    dsimp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
    cases b with
    | false =>
      simp only [Bool.not_false, ite_true]
      exact Measurable.prodMk ((measurable_lineMatch_apply z).comp measurable_upperWord) measurable_const
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      refine Measurable.prodMk ?_ measurable_const
      split_ifs
      · exact (measurable_lineMatch_apply z).comp measurable_lowerWord
      · exact (measurable_skipZeroMatch_apply z).comp measurable_lowerWord
  induction t generalizing x with
  | zero => simp [measurable_const]
  | succ t ih =>
    have heq : (fun ω : NoodleSpace => (gInf ε ω ^ (t + 1)) x) =
        fun ω => (gInf ε ω ^ t) (gInf ε ω x) := by
      funext ω; rw [pow_succ]; rfl
    rw [heq]
    refine measurable_to_countable' (fun z => ?_)
    have hpre : (fun ω : NoodleSpace => (gInf ε ω ^ t) (gInf ε ω x)) ⁻¹' {z} =
        ⋃ y : ℤ × Bool, (((fun ω => gInf ε ω x) ⁻¹' {y}) ∩ ((fun ω => (gInf ε ω ^ t) y) ⁻¹' {z})) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h => ⟨gInf ε ω x, rfl, h⟩, fun ⟨y, hy, hz⟩ => hy.symm ▸ hz⟩
    rw [hpre]
    exact MeasurableSet.iUnion (fun y => ((hstep x) (measurableSet_singleton y)).inter
      ((ih y) (measurableSet_singleton z)))

open Classical in
lemma measurable_bInf (ε : ℕ) (I : Finset ℤ) : Measurable (bInf ε I) := by
  have heq : bInf ε I = fun ω =>
      (((I ×ˢ (Finset.univ : Finset Bool)).filter
        (fun x => ∀ t : ℕ, 1 ≤ t → ((gInf ε ω ^ t) x).1 ∉ I)).card : ℕ∞) := by
    funext ω; exact bCount_eq_lastExit_card (alphaInf ε ω) (alphaInf_sq_one ε ω) I
  rw [heq]
  have hcard : Measurable (fun ω : NoodleSpace =>
      ((I ×ˢ (Finset.univ : Finset Bool)).filter
        (fun x => ∀ t : ℕ, 1 ≤ t → ((gInf ε ω ^ t) x).1 ∉ I)).card) := by
    have hsum : (fun ω : NoodleSpace =>
        ((I ×ˢ (Finset.univ : Finset Bool)).filter
          (fun x => ∀ t : ℕ, 1 ≤ t → ((gInf ε ω ^ t) x).1 ∉ I)).card) =
        fun ω => ∑ x ∈ I ×ˢ (Finset.univ : Finset Bool),
          if (∀ t : ℕ, 1 ≤ t → ((gInf ε ω ^ t) x).1 ∉ I) then 1 else 0 := by
      funext ω; rw [Finset.card_filter]
    rw [hsum]
    refine Finset.measurable_sum _ (fun x _ => ?_)
    have hset : MeasurableSet {ω : NoodleSpace | ∀ t : ℕ, 1 ≤ t → ((gInf ε ω ^ t) x).1 ∉ I} := by
      have hrew : {ω : NoodleSpace | ∀ t : ℕ, 1 ≤ t → ((gInf ε ω ^ t) x).1 ∉ I} =
          ⋂ t : ℕ, {ω | 1 ≤ t → ((gInf ε ω ^ t) x).1 ∉ I} := by ext ω; simp
      rw [hrew]
      refine MeasurableSet.iInter (fun t => ?_)
      by_cases ht : 1 ≤ t
      · simp only [ht, true_implies]
        exact (measurable_fst.comp (measurable_gInf_pow ε t x))
          (MeasurableSet.of_discrete : MeasurableSet {z : ℤ | z ∉ I})
      · simp [ht]
    exact Measurable.ite hset measurable_const measurable_const
  exact (measurable_of_countable _).comp hcard

/-- Monotone exhaustion: `{ω | m ≤ EInf ε ω} = ⋃ a : ℕ, {ω | m ≤ bInf ε (Finset.Icc (-(a : ℤ)) a) ω}`! -/
theorem EInf_ge_eq_iUnion_bInf (ε m : ℕ) :
    {ω : NoodleSpace | (m : ℕ∞) ≤ EInf ε ω} =
      ⋃ a : ℕ, {ω : NoodleSpace | (m : ℕ∞) ≤ bInf ε (Finset.Icc (-(a : ℤ)) (a : ℤ)) ω} := by
  classical
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro hm
    unfold EInf numEnds at hm
    obtain ⟨S, hS_sub, hS_card⟩ := Set.exists_subset_encard_eq hm
    have hS_fin : S.Finite := Set.finite_of_encard_eq_coe hS_card
    set Sf : Finset (Set (ℤ × Bool)) := hS_fin.toFinset
    have hSf_sub : (Sf : Set (Set (ℤ × Bool))) ⊆ infOrbits (gInf ε ω) := by
      intro O hO; exact hS_sub (hS_fin.mem_toFinset.mp hO)
    have hSf_card : Sf.card = m := by
      have h1 : (Sf.card : ℕ∞) = S.encard := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
      rw [hS_card] at h1; exact Nat.cast_injective h1
    have hS_ne : ∀ O ∈ Sf, ∃ x : ℤ × Bool, x ∈ O := by
      intro O hO
      obtain ⟨s, rfl, _⟩ := hSf_sub hO
      exact ⟨s, ⟨0, by simp⟩⟩
    choose f hf using hS_ne
    let a : ℕ := Sf.attach.sup (fun O => (f O.1 O.2).1.natAbs)
    refine ⟨a, ?_⟩
    unfold bInf bCount
    have hsub : (Sf : Set (Set (ℤ × Bool))) ⊆ infOrbitsMeeting (gInf ε ω) (Finset.Icc (-(a : ℤ)) (a : ℤ)) := by
      intro O hO
      have hO' : O ∈ Sf := hO
      refine ⟨hSf_sub hO', f O hO', hf O hO', Finset.mem_Icc.mpr ?_⟩
      have hle : (f O hO').1.natAbs ≤ a :=
        Finset.le_sup (f := fun O : {x // x ∈ Sf} => (f O.1 O.2).1.natAbs) (Finset.mem_attach Sf ⟨O, hO'⟩)
      omega
    calc (m : ℕ∞) = (Sf.card : ℕ∞) := by rw [hSf_card]
      _ = (Sf : Set (Set (ℤ × Bool))).encard := (Set.encard_coe_eq_coe_finsetCard Sf).symm
      _ ≤ (infOrbitsMeeting (gInf ε ω) (Finset.Icc (-(a : ℤ)) (a : ℤ))).encard := Set.encard_le_encard hsub
  · rintro ⟨a, ha⟩
    exact le_trans ha (bCount_le_numEnds _ _)

lemma measurableSet_EInf_ge (ε m : ℕ) : MeasurableSet {ω : NoodleSpace | (m : ℕ∞) ≤ EInf ε ω} := by
  rw [EInf_ge_eq_iUnion_bInf]
  exact MeasurableSet.iUnion (fun a => (measurable_bInf ε _) (MeasurableSet.of_discrete : MeasurableSet (Set.Ici (m : ℕ∞))))

-- ============================================================================
-- 4. Carathéodory Finite-Cylinder Approximation & `Lemma 5.2` (Witness Interval)
-- ============================================================================

/-- Algebra of finite unions of finite cylinders on `ι → Bool`. -/
def isCylUnion {ι : Type*} (U : Set (ι → Bool)) : Prop :=
  ∃ (S : Finset ι) (B : Finset (S → Bool)),
    U = {f | (fun x : S => f x.1) ∈ B}

lemma isCylUnion_empty {ι : Type*} : isCylUnion (∅ : Set (ι → Bool)) :=
  ⟨∅, ∅, by ext f; simp⟩

lemma isCylUnion_cyl {ι : Type*} (S : Finset ι) (pat : ι → Bool) : isCylUnion (cyl S pat) := by
  classical
  refine ⟨S, {fun x : S => pat x.1}, ?_⟩
  ext f
  simp only [mem_cyl_iff, Set.mem_ofPred_eq, Finset.mem_singleton]
  exact ⟨fun h => funext (fun x => h x.1 x.2), fun h x hx => congrFun h ⟨x, hx⟩⟩

lemma isCylUnion_compl {ι : Type*} {U : Set (ι → Bool)} (hU : isCylUnion U) : isCylUnion Uᶜ := by
  classical
  obtain ⟨S, B, rfl⟩ := hU
  refine ⟨S, Finset.univ \ B, ?_⟩
  ext f; simp

lemma isCylUnion_union {ι : Type*} {U₁ U₂ : Set (ι → Bool)}
    (h₁ : isCylUnion U₁) (h₂ : isCylUnion U₂) : isCylUnion (U₁ ∪ U₂) := by
  classical
  obtain ⟨S₁, B₁, rfl⟩ := h₁
  obtain ⟨S₂, B₂, rfl⟩ := h₂
  let S := S₁ ∪ S₂
  let B : Finset (S → Bool) := Finset.univ.filter (fun g =>
    (fun x : S₁ => g ⟨x.1, Finset.mem_union_left S₂ x.2⟩) ∈ B₁ ∨
    (fun x : S₂ => g ⟨x.1, Finset.mem_union_right S₁ x.2⟩) ∈ B₂)
  refine ⟨S, B, ?_⟩
  ext f; simp [B]

lemma isCylUnion_biUnion_finset {ι α : Type*} (I : Finset α) (U : α → Set (ι → Bool))
    (hU : ∀ i ∈ I, isCylUnion (U i)) : isCylUnion (⋃ i ∈ I, U i) := by
  classical
  induction I using Finset.induction with
  | empty => simp [isCylUnion_empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact isCylUnion_union (hU a (Finset.mem_insert_self a s))
      (ih (fun i hi => hU i (Finset.mem_insert_of_mem hi)))

lemma isCylUnion_measurable {ι : Type*} {U : Set (ι → Bool)} (hU : isCylUnion U) : MeasurableSet U := by
  obtain ⟨S, B, rfl⟩ := hU
  exact (Measurable.of_eval (fun x : S => measurable_pi_apply x.1)) MeasurableSet.of_discrete

/-- **Carathéodory finite-cylinder approximation on `fairProd ι`:**
Every measurable set `A : Set (ι → Bool)` can be approximated arbitrarily closely in
symmetric difference by a finite cylinder union `U`. -/
theorem caratheodory_cyl_approx {ι : Type*} {A : Set (ι → Bool)} (hA : MeasurableSet A) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ U : Set (ι → Bool), isCylUnion U ∧ fairProd ι (symmDiff A U) < ε := by
  -- Show the collection `𝒜` of measurable sets approximable by `isCylUnion` is a σ-algebra
  -- containing all coordinate preimages, hence `MeasurableSpace.pi ≤ 𝒜`!
  let 𝒜 : MeasurableSpace (ι → Bool) :=
    { MeasurableSet' := fun E => MeasurableSet E ∧
        ∀ ε : ℝ≥0∞, 0 < ε → ∃ U, isCylUnion U ∧ fairProd ι (symmDiff E U) < ε
      measurableSet_empty := ⟨MeasurableSet.empty, fun ε hε => ⟨∅, isCylUnion_empty, by simpa⟩⟩
      measurableSet_compl := fun E ⟨hEm, hE⟩ => ⟨hEm.compl, fun ε hε => by
        obtain ⟨U, hU, hlt⟩ := hE ε hε
        refine ⟨Uᶜ, isCylUnion_compl hU, ?_⟩
        have hsd : symmDiff Eᶜ Uᶜ = symmDiff E U := by ext x; simp [symmDiff]; tauto
        rwa [hsd]⟩
      measurableSet_iUnion := fun f hf => ⟨MeasurableSet.iUnion (fun k => (hf k).1), fun ε hε => by
        let part : ℕ → Set (ι → Bool) := fun N => ⋃ k ∈ Finset.range N, f k
        have hpart_meas : ∀ N, MeasurableSet (part N) := fun N =>
          Finset.measurableSet_biUnion (Finset.range N) (fun k _ => (hf k).1)
        have hpart_sub : ∀ N, part N ⊆ ⋃ k, f k := fun N => by
          intro x hx; simp only [part, Set.mem_iUnion, Finset.mem_range] at hx ⊢
          obtain ⟨k, _, hk⟩ := hx; exact ⟨k, hk⟩
        have hmono : Monotone part := fun m n hmn =>
          Set.biUnion_subset_biUnion_left (Finset.range_mono hmn)
        have hun : (⋃ N : ℕ, part N) = ⋃ k : ℕ, f k := by
          ext x; simp only [Set.mem_iUnion, part, Finset.mem_range]
          exact ⟨fun ⟨_, k, _, hk⟩ => ⟨k, hk⟩, fun ⟨k, hk⟩ => ⟨k + 1, k, by omega, hk⟩⟩
        have hdiff_tend : Tendsto (fun N => fairProd ι ((⋃ k, f k) \ part N)) atTop (𝓝 0) := by
          have h1 : ∀ N, fairProd ι ((⋃ k, f k) \ part N) = fairProd ι (⋃ k, f k) - fairProd ι (part N) :=
            fun N => measure_sdiff (hpart_sub N) (hpart_meas N).nullMeasurableSet (measure_ne_top (fairProd ι) _)
          simp_rw [h1]
          have ht : Tendsto (fun N => fairProd ι (part N)) atTop (𝓝 (fairProd ι (⋃ k, f k))) := by
            rw [← hun]; exact tendsto_measure_iUnion_atTop hmono
          simpa only [tsub_self] using ENNReal.Tendsto.sub (tendsto_const_nhds (x := fairProd ι (⋃ k, f k))) ht
            (Or.inl (measure_ne_top (fairProd ι) (⋃ k, f k)))
        -- Cap `ε` at `1` to work cleanly with finite `ℝ≥0∞` arithmetic!
        set ε' : ℝ≥0∞ := min ε 1
        have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
        have hε'_le : ε' ≤ ε := min_le_left _ _
        have hε'_ne_top : ε' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
        have hε2_pos : 0 < ε' / 2 := ENNReal.div_pos hε'_pos.ne' (by norm_num)
        obtain ⟨N, hN⟩ := (hdiff_tend.eventually (gt_mem_nhds hε2_pos)).exists
        by_cases hN0 : N = 0
        · subst hN0
          refine ⟨∅, isCylUnion_empty, ?_⟩
          have hsd : symmDiff (⋃ k, f k) ∅ = (⋃ k, f k) \ part 0 := by ext x; simp [symmDiff, part]
          rw [hsd]
          calc fairProd ι ((⋃ k, f k) \ part 0) < ε' / 2 := hN
            _ ≤ ε' := ENNReal.half_le_self
            _ ≤ ε := hε'_le
        · have hN_pos : (0 : ℝ≥0∞) < (N : ℝ≥0∞) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
          have hN_ne_top : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
          set δ : ℝ≥0∞ := (ε' / 2) / (N : ℝ≥0∞)
          have hδ_pos : 0 < δ := ENNReal.div_pos hε2_pos.ne' hN_ne_top
          have hex : ∀ k : ℕ, ∃ U, isCylUnion U ∧ fairProd ι (symmDiff (f k) U) < δ :=
            fun k => (hf k).2 δ hδ_pos
          choose U hU_cyl hU_lt using hex
          refine ⟨⋃ k ∈ Finset.range N, U k,
            isCylUnion_biUnion_finset (Finset.range N) U (fun k _ => hU_cyl k), ?_⟩
          have hsub_sd : symmDiff (⋃ k, f k) (⋃ k ∈ Finset.range N, U k) ⊆
              ((⋃ k, f k) \ part N) ∪ (⋃ k ∈ Finset.range N, symmDiff (f k) (U k)) := by
            intro x hx
            simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_union, Set.mem_iUnion,
              Finset.mem_range, part, exists_prop] at hx ⊢
            rcases hx with ⟨⟨k, hfk⟩, hnotU⟩ | ⟨⟨k, hkN, hUk⟩, hnotf⟩
            · by_cases hkN : k < N
              · right; refine ⟨k, hkN, Or.inl ⟨hfk, fun hUk => hnotU ⟨k, hkN, hUk⟩⟩⟩
              · by_cases hmem_p : ∃ j < N, x ∈ f j
                · obtain ⟨j, hjN, hfj⟩ := hmem_p
                  right; refine ⟨j, hjN, Or.inl ⟨hfj, fun hUj => hnotU ⟨j, hjN, hUj⟩⟩⟩
                · left; exact ⟨⟨k, hfk⟩, hmem_p⟩
            · right; exact ⟨k, hkN, Or.inr ⟨hUk, fun hfk => hnotf ⟨k, hfk⟩⟩⟩
          have hsum_lt : (∑ k ∈ Finset.range N, fairProd ι (symmDiff (f k) (U k))) < ε' / 2 := by
            have hε2_ne_top : ε' / 2 ≠ ⊤ := ENNReal.div_ne_top hε'_ne_top (by norm_num)
            have hδ_ne_top : δ ≠ ⊤ := ENNReal.div_ne_top hε2_ne_top hN_pos.ne'
            have hlt_R : (∑ k ∈ Finset.range N, (fairProd ι (symmDiff (f k) (U k))).toReal) <
                ∑ _k ∈ Finset.range N, δ.toReal :=
              Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hN0)
                (fun k _ => ENNReal.toReal_strict_mono hδ_ne_top (hU_lt k))
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt_R
            have hsum_ne_top : (∑ k ∈ Finset.range N, fairProd ι (symmDiff (f k) (U k))) ≠ ⊤ :=
              ENNReal.sum_ne_top.mpr (fun k _ => measure_ne_top _ _)
            have hsum_toReal : (∑ k ∈ Finset.range N, fairProd ι (symmDiff (f k) (U k))).toReal =
                ∑ k ∈ Finset.range N, (fairProd ι (symmDiff (f k) (U k))).toReal :=
              ENNReal.toReal_sum (fun k _ => measure_ne_top _ _)
            have hmul : (N : ℝ≥0∞) * δ = ε' / 2 := ENNReal.mul_div_cancel hN_pos.ne' hN_ne_top
            have hmul_R : (N : ℝ) * δ.toReal = (ε' / 2).toReal := by
              rw [← hmul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
            rw [← hsum_toReal, hmul_R] at hlt_R
            exact (ENNReal.toReal_lt_toReal hsum_ne_top hε2_ne_top).mp hlt_R
          have hbound : fairProd ι (symmDiff (⋃ k, f k) (⋃ k ∈ Finset.range N, U k)) < ε' := by
            calc fairProd ι (symmDiff (⋃ k, f k) (⋃ k ∈ Finset.range N, U k))
                ≤ fairProd ι (((⋃ k, f k) \ part N) ∪ (⋃ k ∈ Finset.range N, symmDiff (f k) (U k))) :=
                  measure_mono hsub_sd
              _ ≤ fairProd ι ((⋃ k, f k) \ part N) +
                  fairProd ι (⋃ k ∈ Finset.range N, symmDiff (f k) (U k)) := measure_union_le _ _
              _ ≤ fairProd ι ((⋃ k, f k) \ part N) +
                  ∑ k ∈ Finset.range N, fairProd ι (symmDiff (f k) (U k)) :=
                  add_le_add le_rfl (measure_biUnion_finset_le _ _)
              _ < ε' / 2 + ε' / 2 := ENNReal.add_lt_add hN hsum_lt
              _ = ε' := ENNReal.add_halves ε'
          exact lt_of_lt_of_le hbound hε'_le⟩ }
  -- Prove `MeasurableSpace.pi ≤ 𝒜`!
  have hle : (MeasurableSpace.pi : MeasurableSpace (ι → Bool)) ≤ 𝒜 := by
    refine iSup_le (fun i => ?_)
    intro s hs
    obtain ⟨t, _, rfl⟩ := hs
    refine ⟨(measurable_pi_apply i) (by trivial), fun ε hε => ?_⟩
    have hcyl : isCylUnion ((fun f : ι → Bool => f i) ⁻¹' t) := by
      classical
      refine ⟨{i}, Finset.univ.filter (fun g : ({i} : Finset ι) → Bool => g ⟨i, Finset.mem_singleton_self i⟩ ∈ t), ?_⟩
      ext f; simp
    exact ⟨_, hcyl, by simpa⟩
  exact (hle A hA).2

/-- **Single-cylinder density extraction:**
If `A : Set (ι → Bool)` is measurable with `0 < fairProd ι A` and `0 < η`,
there exists a finite cylinder `cyl S pat` such that
`fairProd ι (cyl S pat \ A) < η * fairProd ι (cyl S pat)`. -/
theorem exists_cyl_density {ι : Type*} {A : Set (ι → Bool)} (hA : MeasurableSet A)
    (hpos : 0 < fairProd ι A) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ (S : Finset ι) (pat : ι → Bool),
      fairProd ι (cyl S pat \ A) < η * fairProd ι (cyl S pat) := by
  classical
  -- Choose `η' := min η 1` and `ε := (η' / (1 + η')) * fairProd ι A` so `ε < η' * (μ A - ε)`!
  set η' : ℝ≥0∞ := min η 1
  have hη'_pos : 0 < η' := lt_min hη zero_lt_one
  have hη'_le1 : η' ≤ 1 := min_le_right _ _
  have hη'_le : η' ≤ η := min_le_left _ _
  have hA_ne_top : fairProd ι A ≠ ⊤ := measure_ne_top _ _
  set ε : ℝ≥0∞ := (η' / 3) * fairProd ι A
  have hε_pos : 0 < ε := ENNReal.mul_pos (ENNReal.div_pos hη'_pos.ne' (by norm_num)).ne' hpos.ne'
  obtain ⟨U, ⟨S, B, rfl⟩, hsd_lt⟩ := caratheodory_cyl_approx hA ε hε_pos
  set Uset : Set (ι → Bool) := {f | (fun x : S => f x.1) ∈ B}
  have hU_meas : MeasurableSet Uset := isCylUnion_measurable ⟨S, B, rfl⟩
  -- Show `fairProd ι (Uset \ A) < η' * fairProd ι Uset`!
  have hA_le : fairProd ι A ≤ fairProd ι Uset + fairProd ι (symmDiff A Uset) := by
    have hsub : A ⊆ Uset ∪ symmDiff A Uset := by
      intro x hx; by_cases hxU : x ∈ Uset
      · exact Or.inl hxU
      · exact Or.inr (Or.inl ⟨hx, hxU⟩)
    exact (measure_mono hsub).trans (measure_union_le _ _)
  have hUA_le : fairProd ι (Uset \ A) ≤ fairProd ι (symmDiff A Uset) :=
    measure_mono (fun x hx => Or.inr hx)
  have hηU : fairProd ι (Uset \ A) < η' * fairProd ι Uset := by
    -- We have `μ(U \ A) ≤ μ(A Δ U) < (η'/3) * μ(A)`, and `μ(A) ≤ μ(U) + μ(A Δ U) ≤ μ(U) + (1/3) μ(A)`,
    -- so `(2/3) μ(A) ≤ μ(U)`, hence `(η'/3) μ(A) ≤ (η'/2) μ(U) < η' * μ(U)`!
    -- Even cleaner in `ℝ`: convert to `toReal`!
    have h1 : (fairProd ι (symmDiff A Uset)).toReal < (η'.toReal / 3) * (fairProd ι A).toReal := by
      have hε_eq : ε.toReal = (η'.toReal / 3) * (fairProd ι A).toReal := by
        dsimp only [ε]
        rw [ENNReal.toReal_mul, ENNReal.toReal_div]; simp
      rw [← hε_eq]
      exact ENNReal.toReal_strict_mono (ENNReal.mul_ne_top (ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hη'_le1) (by norm_num)) hA_ne_top) hsd_lt
    have h2 : (fairProd ι A).toReal ≤ (fairProd ι Uset).toReal + (fairProd ι (symmDiff A Uset)).toReal := by
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hA_le
      rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
    have h3 : (fairProd ι (Uset \ A)).toReal ≤ (fairProd ι (symmDiff A Uset)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) hUA_le
    have hηR_pos : 0 < η'.toReal := ENNReal.toReal_pos hη'_pos.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hη'_le1)
    have hηR_le1 : η'.toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hη'_le1; simpa using this
    have hAR_pos : 0 < (fairProd ι A).toReal := ENNReal.toReal_pos hpos.ne' hA_ne_top
    have hstrict_R : (fairProd ι (Uset \ A)).toReal < (η' * fairProd ι Uset).toReal := by
      rw [ENNReal.toReal_mul]
      have h4 : η'.toReal * (fairProd ι A).toReal ≤
          η'.toReal * (fairProd ι Uset).toReal + η'.toReal * (fairProd ι (symmDiff A Uset)).toReal := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left h2 hηR_pos.le
      have h5 : η'.toReal * (fairProd ι (symmDiff A Uset)).toReal ≤ (fairProd ι (symmDiff A Uset)).toReal :=
        mul_le_of_le_one_left ENNReal.toReal_nonneg hηR_le1
      have hnn : 0 ≤ (fairProd ι (symmDiff A Uset)).toReal := ENNReal.toReal_nonneg
      linarith
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hη'_le1) (measure_ne_top _ _))).mp hstrict_R
  -- Decompose `Uset` into the disjoint cylinders `cyl S (extend g)` over `g ∈ B`!
  let extPat : (S → Bool) → (ι → Bool) := fun g x => if hx : x ∈ S then g ⟨x, hx⟩ else false
  have hU_eq : Uset = ⋃ g ∈ B, cyl S (extPat g) := by
    ext f
    simp only [Uset, Set.mem_ofPred_eq, Set.mem_iUnion, mem_cyl_iff, extPat]
    constructor
    · intro hf; refine ⟨fun x => f x.1, hf, fun x hx => by rw [dite_eq_left_of_eq_true (eq_true hx)]⟩
    · rintro ⟨g, hgB, hfg⟩
      have heq : (fun x : S => f x.1) = g := funext (fun ⟨x, hx⟩ => by
        have := hfg x hx; rwa [dite_eq_left_of_eq_true (eq_true hx)] at this)
      rwa [heq]
  have hdisj : Set.PairwiseDisjoint (B : Set (S → Bool)) (fun g => cyl S (extPat g)) := by
    intro g₁ _ g₂ _ hne
    rw [Function.onFun, Set.disjoint_left]; intro f h1 h2
    apply hne; funext ⟨x, hx⟩
    have := (mem_cyl_iff.mp h1 x hx).symm.trans (mem_cyl_iff.mp h2 x hx)
    simpa [extPat, hx] using this
  have hsum_U : fairProd ι Uset = ∑ g ∈ B, fairProd ι (cyl S (extPat g)) := by
    rw [hU_eq, measure_biUnion_finset hdisj (fun g _ => measurableSet_cyl _ _)]
  have hsum_diff : fairProd ι (Uset \ A) = ∑ g ∈ B, fairProd ι (cyl S (extPat g) \ A) := by
    have hdiff_eq : Uset \ A = ⋃ g ∈ B, (cyl S (extPat g) \ A) := by
      ext f; simp only [Set.mem_sdiff, hU_eq, Set.mem_iUnion]; tauto
    rw [hdiff_eq, measure_biUnion_finset]
    · intro g₁ hg₁ g₂ hg₂ hne
      exact (hdisj hg₁ hg₂ hne).mono Set.sdiff_subset Set.sdiff_subset
    · intro g _; exact (measurableSet_cyl _ _).diff hA
  rw [hsum_diff, hsum_U, Finset.mul_sum] at hηU
  -- Pigeonhole on the finite sum over `g ∈ B`!
  by_contra hall
  push Not at hall
  have hge : ∑ g ∈ B, η' * fairProd ι (cyl S (extPat g)) ≤ ∑ g ∈ B, fairProd ι (cyl S (extPat g) \ A) := by
    refine Finset.sum_le_sum (fun g _ => ?_)
    exact (mul_le_mul_of_nonneg_right hη'_le bot_le).trans (hall S (extPat g))
  exact not_lt_of_ge hge hηU

/-- Minimal enclosing upper Dyck arc covering `[-n, n]` for any `s ∈ goodLine`:
there exist `u ≤ -n` and `v ≥ n` with `lineMatch s u = v`! -/
lemma exists_enclosing_arc {s : ℤ → Bool} (hs : s ∈ goodLine) (n : ℕ) :
    ∃ u v : ℤ, u < -(n : ℤ) ∧ (n : ℤ) < v ∧ lineMatch s u = v := by
  -- Define height `H(z)` relative to `-n`: for `z ≥ -n`, `walkFwd s (-n) (z - (-n)).toNat`;
  -- for `z < -n`, `walkBwd s (-n - 1) ((-n) - z).toNat`!
  -- Wait: check the sign of `walkBwd s (-n - 1) t`!
  -- `walkBwd s (-n - 1) t = ∑_{j < t} (-signVal (s (-n - 1 - j))) = -walkFwd s (-n - t) t`!
  -- So `walkFwd s (-n - t) t = -walkBwd s (-n - 1) t`!
  -- Let `K := 2 * n + 2`. Every `z ∈ [-n, n + 1]` satisfies `walkFwd s (-n) (z - (-n)).toNat ≥ -(2 * n + 1)` (actually `≥ -2n - 1`)!
  -- Since `s ∈ goodLine`, `walkBwd s (-n - 1)` hits `-(2 * n + 2)` at some `t₀`!
  -- That means `walkFwd s (-n - t₀) t₀ = 2 * n + 2`!
  -- Let `t_star := hitTime (2 * n + 2) (fun i => !(s (-n - 1 - (i : ℤ))))`!
  set K : ℕ := 2 * n + 2
  have hhit : (fun i : ℕ => !(s (-(n : ℤ) - 1 - (i : ℤ)))) ∈ hitSet K :=
    Set.mem_iInter.mp (hs (-(n : ℤ) - 1)).2 K
  have hsp := hitTime_spec hhit
  set t₀ := hitTime K (fun i => !(s (-(n : ℤ) - 1 - (i : ℤ))))
  have ht0_ge1 : 1 ≤ t₀ := by
    by_contra h0; have : t₀ = 0 := by omega
    rw [this, walkNat_zero] at hsp; omega
  set u : ℤ := -(n : ℤ) - (t₀ : ℤ)
  have hu_lt : u < -(n : ℤ) := by omega
  -- Check: `s u = true` (since `walkBwd` dropped from `-(K - 1)` to `-K` at step `t₀ - 1`, i.e., `!(s u) = false`, so `s u = true`!)
  have hstep := walkNat_succ (fun i => !(s (-(n : ℤ) - 1 - (i : ℤ)))) (t₀ - 1)
  rw [Nat.sub_add_cancel ht0_ge1, hsp.1] at hstep
  have hprev := hsp.2 (t₀ - 1) (by omega)
  have hu_op : s u = true := by
    have hidx : -(n : ℤ) - 1 - ((t₀ - 1 : ℕ) : ℤ) = u := by omega
    rw [hidx] at hstep
    cases h : s u
    · rw [h] at hstep; simp [signVal] at hstep; omega
    · rfl
  -- Now prove `walkFwd s (u + 1) t ≥ 0` for ALL `t ≤ (n + 1 - (u + 1)).toNat`, AND in fact `≥ 0` at every `z ∈ [u + 1, n + 1]`!
  -- Therefore `v := lineMatch s u = partnerFwd s u` CANNOT lie in `[u + 1, n]` (since `s v = false` drops the walk to `-1` at `v + 1`)!
  set v := lineMatch s u
  have hv_fwd : v = partnerFwd s u := by
    classical
    unfold v lineMatch; simp [hs, hu_op]
  have hv_spec := (partnerFwd_eq_iff hs hu_op).mp hv_fwd.symm
  -- Wait: for every `z ∈ [u + 1, -n]`:
  -- `walkFwd s (u + 1) (z - (u + 1)).toNat = walkFwd s u (z - u).toNat - 1`
  -- And by `walkBwd_eq_walkFwd_sub s (show u ≤ -n - 1 by omega)`:
  -- `walkBwd s (-n - 1) (t₀ - (z - u).toNat) = walkFwd s u (z - u).toNat - walkFwd s u t₀`!
  -- Wait: at `t = t₀`, `walkBwd s (-n - 1) t₀ = -walkFwd s u t₀ = -K`, so `walkFwd s u t₀ = K`!
  -- And for ANY `0 ≤ r < t₀`, `walkBwd s (-n - 1) r > -K`, so `walkFwd s u (t₀ - r) = K + walkBwd s (-n - 1) r ≥ 1`!
  -- Thus `walkFwd s (u + 1) (t₀ - r - 1) = walkFwd s u (t₀ - r) - 1 ≥ 0`!
  -- AND at `z = -n` (`r = 0`), `walkFwd s (u + 1) (t₀ - 1) = K - 1 = 2n + 1`!
  -- So for ANY `z ∈ [-n, n + 1]`, `walkFwd s (u + 1) (z - (u + 1)).toNat = (2n + 1) + walkFwd s (-n) (z - (-n)).toNat ≥ (2n + 1) - (2n + 1) = 0`!
  have hwalk_u_t0 : walkFwd s u t₀ = (K : ℤ) := by
    have hrev := walkBwd_eq_walkFwd_sub s (show u ≤ -(n : ℤ) - 1 by omega)
      (show t₀ ≤ ((-(n : ℤ) - 1 - u).toNat + 1) by omega)
    have hto : (-(n : ℤ) - 1 - u).toNat + 1 = t₀ := by omega
    rw [hto, Nat.sub_self, show walkFwd s u 0 = 0 from rfl, zero_sub] at hrev
    have hb : walkBwd s (-(n : ℤ) - 1) t₀ = -(K : ℤ) := hsp.1
    omega
  have hge_all : ∀ z : ℤ, u + 1 ≤ z → z ≤ (n : ℤ) + 1 → 0 ≤ walkFwd s (u + 1) (z - (u + 1)).toNat := by
    intro z hz1 hz2
    by_cases hz_le : z ≤ -(n : ℤ)
    · set r : ℕ := (-(n : ℤ) - z).toNat
      have hr_lt : r < t₀ := by omega
      have hrev := walkBwd_eq_walkFwd_sub s (show u ≤ -(n : ℤ) - 1 by omega)
        (show r ≤ (-(n : ℤ) - 1 - u).toNat + 1 by omega)
      have hto : (-(n : ℤ) - 1 - u).toNat + 1 = t₀ := by omega
      rw [hto, hwalk_u_t0] at hrev
      have hgt : -(K : ℤ) < walkBwd s (-(n : ℤ) - 1) r := hsp.2 r hr_lt
      have hstep1 := walkFwd_add s u 1 (z - (u + 1)).toNat
      have hlen : 1 + (z - (u + 1)).toNat = t₀ - r := by omega
      rw [hlen, Nat.cast_one, show walkFwd s u 1 = 1 by simp [walkFwd, walkNat, hu_op, signVal]] at hstep1
      omega
    · have hz_gt : -(n : ℤ) < z := by omega
      have hsplit := walkFwd_add s (u + 1) (t₀ - 1) (z - (-(n : ℤ))).toNat
      have hlen : (t₀ - 1) + (z - (-(n : ℤ))).toNat = (z - (u + 1)).toNat := by omega
      have hidx : u + 1 + ((t₀ - 1 : ℕ) : ℤ) = -(n : ℤ) := by omega
      rw [hlen, hidx] at hsplit
      have hpre : walkFwd s (u + 1) (t₀ - 1) = (K : ℤ) - 1 := by
        have hstep1 := walkFwd_add s u 1 (t₀ - 1)
        rw [show 1 + (t₀ - 1) = t₀ by omega, Nat.cast_one, hwalk_u_t0,
            show walkFwd s u 1 = 1 by simp [walkFwd, walkNat, hu_op, signVal]] at hstep1
        omega
      have hlow : -((z - (-(n : ℤ))).toNat : ℤ) ≤ walkFwd s (-(n : ℤ)) (z - (-(n : ℤ))).toNat := by
        unfold walkFwd walkNat
        calc -((z - (-(n : ℤ))).toNat : ℤ)
            = ∑ _i ∈ Finset.range (z - (-(n : ℤ))).toNat, (-1 : ℤ) := by simp
          _ ≤ ∑ i ∈ Finset.range (z - (-(n : ℤ))).toNat, signVal (s (-(n : ℤ) + (i : ℤ))) :=
              Finset.sum_le_sum (fun i _ => by cases s (-(n : ℤ) + (i : ℤ)) <;> simp [signVal])
      omega
  have hv_gt : (n : ℤ) < v := by
    by_contra hle
    have hv1 : v + 1 ≤ (n : ℤ) + 1 := by omega
    have hge := hge_all (v + 1) (by omega) hv1
    have hstep_v : walkFwd s (u + 1) (v + 1 - (u + 1)).toNat = walkFwd s (u + 1) (v - (u + 1)).toNat - 1 := by
      have hlen : (v + 1 - (u + 1)).toNat = (v - (u + 1)).toNat + 1 := by omega
      rw [hlen]; unfold walkFwd; rw [walkNat_succ]
      have hidx : u + 1 + ((v - (u + 1)).toNat : ℤ) = v := by omega
      rw [hidx, hv_spec.2.1]; simp [signVal]; ring
    have hdyck0 : walkFwd s (u + 1) (v - (u + 1)).toNat = 0 := by
      have := hv_spec.2.2.2; rwa [wordSum_subword s (by omega)] at this
    omega
  exact ⟨u, v, hu_lt, hv_gt, rfl⟩

/-- **`Lemma 5.2` (High-probability witness interval with Dyck upper word):**
Assume `ε < 2`, `1 ≤ m`, `0 < noodleMeasure {ω | (m : ℕ∞) ≤ EInf ε ω}`, and `0 < η`.
Then there exist integers `a ≤ 0 ≤ b` (with `(b - a + 1).toNat` even) and sign patterns
`patL, patU : ℤ → Bool` such that:
1. `isDyck (subword patU a (b + 1))`, and
2. setting `I := Finset.Icc a b` and `C := cyl (I ×ˢ Finset.univ) (fun p => if p.2 then patU p.1 else patL p.1)`,
   we have `noodleMeasure ({ω | bInf ε I ω < (m : ℕ∞)} ∩ C) < ENNReal.ofReal η * noodleMeasure C`. -/
theorem lemma_5_2 {ε m : ℕ} (_hε : ε < 2) (_hm : 1 ≤ m)
    (hpos : 0 < noodleMeasure {ω | (m : ℕ∞) ≤ EInf ε ω}) {η : ℝ} (hη : 0 < η) :
    ∃ (a b : ℤ) (patL patU : ℤ → Bool),
      a ≤ 0 ∧ 0 ≤ b ∧ (b - a + 1).toNat % 2 = 0 ∧
      isDyck (subword patU a (b + 1)) ∧
      let I := Finset.Icc a b
      let C := cyl (I ×ˢ (Finset.univ : Finset Bool)) (fun p => if p.2 then patU p.1 else patL p.1)
      noodleMeasure ({ω | bInf ε I ω < (m : ℕ∞)} ∩ C) < ENNReal.ofReal η * noodleMeasure C := by
  classical
  -- Step 1: Exhaustion `EInf_ge_eq_iUnion_bInf` gives some `a₀ : ℕ` with `0 < noodleMeasure {m ≤ bInf ε [-a₀, a₀]}`!
  have hex_a0 : ∃ a₀ : ℕ, 0 < noodleMeasure {ω | (m : ℕ∞) ≤ bInf ε (Finset.Icc (-(a₀ : ℤ)) (a₀ : ℤ)) ω} := by
    by_contra hall
    push Not at hall
    have hzero : noodleMeasure {ω | (m : ℕ∞) ≤ EInf ε ω} = 0 := by
      rw [EInf_ge_eq_iUnion_bInf]
      refine le_antisymm ?_ (bot_le)
      calc noodleMeasure (⋃ a : ℕ, {ω | (m : ℕ∞) ≤ bInf ε (Finset.Icc (-(a : ℤ)) (a : ℤ)) ω})
          ≤ ∑' a : ℕ, noodleMeasure {ω | (m : ℕ∞) ≤ bInf ε (Finset.Icc (-(a : ℤ)) (a : ℤ)) ω} :=
            measure_iUnion_le _
        _ = ∑' _a : ℕ, 0 := by congr 1; funext a; exact le_antisymm (hall a) (bot_le)
        _ = 0 := by simp
    exact hpos.ne' hzero
  obtain ⟨a₀, ha₀_pos⟩ := hex_a0
  set A : Set NoodleSpace := {ω | (m : ℕ∞) ≤ bInf ε (Finset.Icc (-(a₀ : ℤ)) (a₀ : ℤ)) ω}
  have hA_meas : MeasurableSet A :=
    (measurable_bInf ε _) (MeasurableSet.of_discrete : MeasurableSet (Set.Ici _))
  -- Step 2: Apply `exists_cyl_density` to get a finite cylinder `C₀ = cyl S pat` with `μ(C₀ \ A) < η * μ(C₀)`!
  obtain ⟨S, pat0, hC0_lt⟩ := exists_cyl_density hA_meas ha₀_pos (ENNReal.ofReal_pos.mpr hη)
  -- Choose `n ≥ a₀` large enough that `S ⊆ [-n, n] × Bool`!
  let n : ℕ := max a₀ (S.sup (fun p => p.1.natAbs))
  have ha0_le_n : a₀ ≤ n := le_max_left _ _
  have hS_sub : S ⊆ Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ (Finset.univ : Finset Bool) := by
    intro p hp
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_univ _⟩
    have hle : p.1.natAbs ≤ n := le_trans (Finset.le_sup (f := fun q : ℤ × Bool => q.1.natAbs) hp) (le_max_right _ _)
    omega
  -- Step 3: Partition `C₀ ∩ goodNoodle` by the minimal enclosing upper Dyck arc `(u, v)` covering `[-n, n]`
  -- (strictly: `u < -n` and `n < v` with `lineMatch (upperWord ω) u = v` and minimal `v - u`)
  -- together with the full sign pattern on `[u, v] × Bool`!
  -- A finite pattern `w : ℤ × Bool → Bool` on `[u, v]` is an "enclosing primitive box" if:
  -- (a) `w (z, b) = pat0 (z, b)` for all `(z, b) ∈ S`,
  -- (b) `w (u, true) = true`, `w (v, true) = false`, `isDyck (subword (fun z => w (z, true)) (u + 1) v)`,
  -- (c) NO strictly smaller `(u', v')` with `u < u' < -n`, `n < v' < v` has `w (u', true) = true`, `w (v', true) = false`, and `isDyck (subword (fun z => w (z, true)) (u' + 1) v')`!
  -- Notice: condition (b)+(c) depends ONLY on `w` inside `[u, v]` AND for every `ω ∈ goodNoodle ∩ C₀`,
  -- there is a UNIQUE `(u, v)` and pattern `w` on `[u, v]` whose cylinder contains `ω`!
  let boxSet : ℤ → ℤ → Finset (ℤ × Bool) := fun u v => Finset.Icc u v ×ˢ (Finset.univ : Finset Bool)
  -- Index countable partition by `Idx := Σ (u : ℤ), Σ (v : ℤ), (boxSet u v → Bool)`!
  let isValidBox : (u v : ℤ) → (boxSet u v → Bool) → Prop := fun u v f =>
    let patU : ℤ → Bool := fun z => if h : (z, true) ∈ boxSet u v then f ⟨(z, true), h⟩ else false
    let patL : ℤ → Bool := fun z => if h : (z, false) ∈ boxSet u v then f ⟨(z, false), h⟩ else false
    u < -(n : ℤ) ∧ (n : ℤ) < v ∧
    (∀ p ∈ S, (if p.2 then patU p.1 else patL p.1) = pat0 p) ∧
    patU u = true ∧ patU v = false ∧ isDyck (subword patU (u + 1) v) ∧
    ∀ u' v' : ℤ, u < u' → u' < -(n : ℤ) → (n : ℤ) < v' → v' < v →
      ¬ (patU u' = true ∧ patU v' = false ∧ isDyck (subword patU (u' + 1) v'))
  let boxCyl : (Σ u : ℤ, Σ v : ℤ, (boxSet u v → Bool)) → Set NoodleSpace := fun ⟨u, v, f⟩ =>
    if isValidBox u v f then
      cyl (boxSet u v) (fun p => if h : p ∈ boxSet u v then f ⟨p, h⟩ else false)
    else ∅
  have hbox_meas : ∀ idx, MeasurableSet (boxCyl idx) := by
    rintro ⟨u, v, f⟩; dsimp only [boxCyl]; split_ifs
    · exact measurableSet_cyl _ _
    · exact MeasurableSet.empty
  -- Helper: if `ω ∈ boxCyl ⟨u, v, f⟩` and `ω ∈ goodNoodle`, then `lineMatch (upperWord ω) u = v` and `(u, v)` is minimal!
  have hbox_char : ∀ (ω : NoodleSpace) (u v : ℤ) (f : boxSet u v → Bool),
      ω ∈ goodNoodle → ω ∈ boxCyl ⟨u, v, f⟩ →
      isValidBox u v f ∧ ω ∈ cyl S pat0 ∧
      lineMatch (upperWord ω) u = v ∧
      (∀ u' v' : ℤ, u < u' → u' < -(n : ℤ) → (n : ℤ) < v' → v' < v → lineMatch (upperWord ω) u' ≠ v') := by
    intro ω u v f hω hmem
    dsimp only [boxCyl] at hmem
    by_cases hv : isValidBox u v f
    · rw [ite_eq_left hv] at hmem
      have hagree : ∀ z : ℤ, u ≤ z → z ≤ v →
          upperWord ω z = (if h : (z, true) ∈ boxSet u v then f ⟨(z, true), h⟩ else false) ∧
          lowerWord ω z = (if h : (z, false) ∈ boxSet u v then f ⟨(z, false), h⟩ else false) := by
        intro z hz1 hz2
        have h1 : (z, true) ∈ boxSet u v := Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hz1, hz2⟩, Finset.mem_univ _⟩
        have h2 : (z, false) ∈ boxSet u v := Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hz1, hz2⟩, Finset.mem_univ _⟩
        exact ⟨mem_cyl_iff.mp hmem (z, true) h1, mem_cyl_iff.mp hmem (z, false) h2⟩
      have hsub_eq : ∀ u' v' : ℤ, u ≤ u' → v' ≤ v →
          subword (upperWord ω) (u' + 1) v' =
          subword (fun z => if h : (z, true) ∈ boxSet u v then f ⟨(z, true), h⟩ else false) (u' + 1) v' := by
        intro u' v' hu' hv'
        apply List.ext_getElem
        · simp [subword]
        · intro i hi1 hi2
          simp only [subword, List.getElem_ofFn]
          rw [subword_length] at hi1
          exact (hagree (u' + 1 + (i : ℤ)) (by omega) (by omega)).1
      obtain ⟨hu_n, hv_n, hpatS, hpu, hpv, hdyck, hmin⟩ := hv
      refine ⟨⟨hu_n, hv_n, hpatS, hpu, hpv, hdyck, hmin⟩, ?_, ?_, ?_⟩
      · rw [mem_cyl_iff]; intro p hp
        have hp_box : p ∈ boxSet u v := by
          have hp_n := Finset.mem_Icc.mp (Finset.mem_product.mp (hS_sub hp)).1
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_univ _⟩
        have h1 := mem_cyl_iff.mp hmem p hp_box
        have h2 := hpatS p hp
        rcases p with ⟨z, b⟩; cases b <;> simpa [hp_box] using h1.trans h2
      · rw [lineMatch_eq_iff_of_lt hω.1 (by omega)]
        refine ⟨(hagree u le_rfl (by omega)).1.trans hpu,
          (hagree v (by omega) le_rfl).1.trans hpv, ?_⟩
        rw [hsub_eq u v le_rfl le_rfl]; exact hdyck
      · intro u' v' h1 h2 h3 h4 hlm
        rw [lineMatch_eq_iff_of_lt hω.1 (by omega)] at hlm
        apply hmin u' v' h1 h2 h3 h4
        refine ⟨(hagree u' (by omega) (by omega)).1.symm.trans hlm.1,
          (hagree v' (by omega) (by omega)).1.symm.trans hlm.2.1, ?_⟩
        rw [← hsub_eq u' v' (by omega) (by omega)]; exact hlm.2.2
    · rw [ite_eq_right hv] at hmem; cases hmem
  -- Prove pairwise disjointness of `boxCyl` on `goodNoodle` (and in fact EVERYWHERE since `boxCyl` is nonempty ⇒ contains a `goodNoodle` point, OR directly from `isValidBox`!)
  -- Even simpler: prove pairwise disjointness of `boxCyl idx ∩ goodNoodle`!
  have hdisj : Pairwise (fun i₁ i₂ => Disjoint (boxCyl i₁ ∩ goodNoodle) (boxCyl i₂ ∩ goodNoodle)) := by
    rintro ⟨u₁, v₁, f₁⟩ ⟨u₂, v₂, f₂⟩ hne
    rw [Set.disjoint_left]
    intro ω ⟨h1, hω⟩ ⟨h2, _⟩
    have hc1 := hbox_char ω u₁ v₁ f₁ hω h1
    have hc2 := hbox_char ω u₂ v₂ f₂ hω h2
    -- By noncrossing of `lineMatch (upperWord ω)` and minimality of BOTH `(u₁, v₁)` and `(u₂, v₂)`, we MUST have `u₁ = u₂` and `v₁ = v₂`!
    have huv_eq : u₁ = u₂ ∧ v₁ = v₂ := by
      by_cases hu : u₁ = u₂
      · subst hu; exact ⟨rfl, hc1.2.2.1.symm.trans hc2.2.2.1⟩
      · exfalso
        rcases lt_or_gt_of_ne hu with hlt | hgt
        · -- `u₁ < u₂ < -n < v₁`, so by noncrossing `v₂ = lineMatch u₂ < v₁`, contradicting minimality of `(u₁, v₁)`!
          have hnc := lineMatch_noncrossing hω.1 hc1.2.2.1 hlt (by omega)
          rw [hc2.2.2.1] at hnc
          exact hc1.2.2.2 u₂ v₂ hlt hc2.1.1 hc2.1.2.1 hnc.2 hc2.2.2.1
        · have hnc := lineMatch_noncrossing hω.1 hc2.2.2.1 hgt (by omega)
          rw [hc1.2.2.1] at hnc
          exact hc2.2.2.2 u₁ v₁ hgt hc1.1.1 hc1.1.2.1 hnc.2 hc1.2.2.1
    rcases huv_eq with ⟨rfl, rfl⟩
    apply hne
    congr 1; congr 1
    funext ⟨p, hp⟩
    dsimp only [boxCyl] at h1 h2
    rw [ite_eq_left hc1.1] at h1; rw [ite_eq_left hc2.1] at h2
    have e1 := mem_cyl_iff.mp h1 p hp
    have e2 := mem_cyl_iff.mp h2 p hp
    have heq := e1.symm.trans e2
    simpa [hp] using heq
  -- Prove `cyl S pat0 ∩ goodNoodle = ⋃ idx, (boxCyl idx ∩ goodNoodle)`!
  have hunion : cyl S pat0 ∩ goodNoodle = ⋃ idx, (boxCyl idx ∩ goodNoodle) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨hC0, hω⟩
      -- By `exists_enclosing_arc`, the set of lengths `(v - u).toNat` for enclosing arcs `(u, v)` is nonempty; pick the MINIMUM!
      have hex_len : ∃ L : ℕ, ∃ u v : ℤ, u < -(n : ℤ) ∧ (n : ℤ) < v ∧ lineMatch (upperWord ω) u = v ∧ (v - u).toNat = L := by
        obtain ⟨u, v, hu, hv, hlm⟩ := exists_enclosing_arc hω.1 n
        exact ⟨(v - u).toNat, u, v, hu, hv, hlm, rfl⟩
      let Lmin := Nat.find hex_len
      obtain ⟨u, v, hu, hv, hlm, hlen⟩ := Nat.find_spec hex_len
      let f : boxSet u v → Bool := fun p => ω p.1
      have hvalid : isValidBox u v f := by
        have hf_eq : ∀ z : ℤ, u ≤ z → z ≤ v →
            (if h : (z, true) ∈ boxSet u v then f ⟨(z, true), h⟩ else false) = upperWord ω z ∧
            (if h : (z, false) ∈ boxSet u v then f ⟨(z, false), h⟩ else false) = lowerWord ω z := by
          intro z hz1 hz2
          have h1 : (z, true) ∈ boxSet u v := Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hz1, hz2⟩, Finset.mem_univ _⟩
          have h2 : (z, false) ∈ boxSet u v := Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hz1, hz2⟩, Finset.mem_univ _⟩
          simp [f, h1, h2, upperWord, lowerWord]
        have hsub_eq : ∀ u' v' : ℤ, u ≤ u' → v' ≤ v →
            subword (fun z => if h : (z, true) ∈ boxSet u v then f ⟨(z, true), h⟩ else false) (u' + 1) v' =
            subword (upperWord ω) (u' + 1) v' := by
          intro u' v' hu' hv'
          apply List.ext_getElem
          · simp [subword]
          · intro i hi1 hi2
            simp only [subword, List.getElem_ofFn]
            rw [subword_length] at hi1
            exact (hf_eq (u' + 1 + (i : ℤ)) (by omega) (by omega)).1
        have hlm_sp := (lineMatch_eq_iff_of_lt hω.1 (by omega)).mp hlm
        refine ⟨hu, hv, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp
          have hp_n := Finset.mem_Icc.mp (Finset.mem_product.mp (hS_sub hp)).1
          have h1 := mem_cyl_iff.mp hC0 p hp
          rcases p with ⟨z, b⟩; cases b
          · simpa [lowerWord] using (hf_eq z (by omega) (by omega)).2.trans h1
          · simpa [upperWord] using (hf_eq z (by omega) (by omega)).1.trans h1
        · exact (hf_eq u le_rfl (by omega)).1.trans hlm_sp.1
        · exact (hf_eq v (by omega) le_rfl).1.trans hlm_sp.2.1
        · rw [hsub_eq u v le_rfl le_rfl]; exact hlm_sp.2.2
        · rintro u' v' h1 h2 h3 h4 ⟨hu', hv', hd'⟩
          have hlm' : lineMatch (upperWord ω) u' = v' := by
            rw [lineMatch_eq_iff_of_lt hω.1 (by omega)]
            refine ⟨(hf_eq u' (by omega) (by omega)).1.symm.trans hu',
              (hf_eq v' (by omega) (by omega)).1.symm.trans hv', ?_⟩
            rwa [hsub_eq u' v' (by omega) (by omega)] at hd'
          exact Nat.find_min hex_len (show (v' - u').toNat < Lmin by omega)
            ⟨u', v', h2, h3, hlm', rfl⟩
      refine ⟨⟨u, v, f⟩, ?_, hω⟩
      dsimp only [boxCyl]; rw [ite_eq_left hvalid, mem_cyl_iff]
      intro p hp; simp [f, hp]
    · rintro ⟨⟨u, v, f⟩, hbox, hω⟩
      exact ⟨(hbox_char ω u v f hω hbox).2.1, hω⟩
  -- Step 4: Countable additivity + pigeonhole picks one valid box `⟨u, v, f⟩` with `μ(box \ A) < η * μ(box)`!
  have hae_good : noodleMeasure goodNoodleᶜ = 0 := by
    rw [prob_compl_eq_one_sub measurableSet_goodNoodle, noodleMeasure_goodNoodle, tsub_self]
  have hC0_good : noodleMeasure (cyl S pat0 ∩ goodNoodle) = noodleMeasure (cyl S pat0) :=
    measure_inter_eq_of_compl_zero hae_good
  have hC0A_good : noodleMeasure ((cyl S pat0 ∩ goodNoodle) \ A) = noodleMeasure (cyl S pat0 \ A) := by
    rw [show (cyl S pat0 ∩ goodNoodle) \ A = (cyl S pat0 \ A) ∩ goodNoodle by ext ω; simp; tauto]
    exact measure_inter_eq_of_compl_zero hae_good
  have hsum_box : noodleMeasure (cyl S pat0) = ∑' idx, noodleMeasure (boxCyl idx) := by
    rw [← hC0_good, hunion, measure_iUnion hdisj (fun idx => (hbox_meas idx).inter measurableSet_goodNoodle)]
    congr 1; funext idx; exact measure_inter_eq_of_compl_zero hae_good
  have hsum_diff : noodleMeasure (cyl S pat0 \ A) = ∑' idx, noodleMeasure (boxCyl idx \ A) := by
    have hdiff_un : (cyl S pat0 ∩ goodNoodle) \ A = ⋃ idx, ((boxCyl idx \ A) ∩ goodNoodle) := by
      rw [hunion, Set.iUnion_sdiff]
      congr 1; funext idx; ext ω; simp; tauto
    rw [← hC0A_good, hdiff_un, measure_iUnion]
    · congr 1; funext idx; exact measure_inter_eq_of_compl_zero hae_good
    · intro i₁ i₂ hne
      exact (hdisj hne).mono (show (boxCyl i₁ \ A) ∩ goodNoodle ⊆ boxCyl i₁ ∩ goodNoodle from
          fun ω hω => ⟨hω.1.1, hω.2⟩)
        (show (boxCyl i₂ \ A) ∩ goodNoodle ⊆ boxCyl i₂ ∩ goodNoodle from
          fun ω hω => ⟨hω.1.1, hω.2⟩)
    · intro idx; exact ((hbox_meas idx).diff hA_meas).inter measurableSet_goodNoodle
  rw [hsum_diff, hsum_box, ← ENNReal.tsum_mul_left] at hC0_lt
  have hex_idx : ∃ idx, noodleMeasure (boxCyl idx \ A) < ENNReal.ofReal η * noodleMeasure (boxCyl idx) := by
    by_contra hall
    push Not at hall
    exact not_lt_of_ge (tsum_le_tsum hall) hC0_lt
  obtain ⟨⟨a, b, f⟩, hbox_lt⟩ := hex_idx
  -- Must be a valid box (otherwise `boxCyl = ∅` and `0 < 0` is absurd)!
  have hvalid : isValidBox a b f := by
    by_contra hnv
    dsimp only [boxCyl] at hbox_lt
    rw [ite_eq_right hnv] at hbox_lt
    simp at hbox_lt
  dsimp only [boxCyl] at hbox_lt
  rw [ite_eq_left hvalid] at hbox_lt
  let patU : ℤ → Bool := fun z => if h : (z, true) ∈ boxSet a b then f ⟨(z, true), h⟩ else false
  let patL : ℤ → Bool := fun z => if h : (z, false) ∈ boxSet a b then f ⟨(z, false), h⟩ else false
  obtain ⟨ha_n, hb_n, _, hpa, hpb, hdyck_inner, _⟩ := hvalid
  have hdyck_full : isDyck (subword patU a (b + 1)) :=
    isDyck_subword_wrap (by omega) hpa hpb hdyck_inner
  have heven : (b - a + 1).toNat % 2 = 0 := by
    have h := isDyck_even_length hdyck_full
    rwa [subword_length, show b + 1 - a = b - a + 1 by omega] at h
  refine ⟨a, b, patL, patU, by omega, by omega, heven, hdyck_full, ?_⟩
  -- Monotonicity `[-a₀, a₀] ⊆ [a, b]` implies `{bInf ε [a, b] < m} ∩ C ⊆ C \ A`!
  dsimp only
  have hC_eq : cyl (Finset.Icc a b ×ˢ (Finset.univ : Finset Bool)) (fun p => if p.2 then patU p.1 else patL p.1) =
      cyl (boxSet a b) (fun p => if h : p ∈ boxSet a b then f ⟨p, h⟩ else false) := by
    ext ω; simp only [mem_cyl_iff, boxSet, patU, patL]
    constructor
    · intro h p hp
      have h1 := h p hp
      rcases p with ⟨z, b'⟩; cases b' <;> simpa [hp] using h1
    · intro h p hp
      have h1 := h p hp
      rcases p with ⟨z, b'⟩; cases b' <;> simpa [hp] using h1
  rw [hC_eq]
  have hsub_A : {ω | bInf ε (Finset.Icc a b) ω < (m : ℕ∞)} ∩
      cyl (boxSet a b) (fun p => if h : p ∈ boxSet a b then f ⟨p, h⟩ else false) ⊆
      cyl (boxSet a b) (fun p => if h : p ∈ boxSet a b then f ⟨p, h⟩ else false) \ A := by
    rintro ω ⟨hlt, hcyl⟩
    refine ⟨hcyl, fun hmemA => ?_⟩
    have hI_sub : Finset.Icc (-(a₀ : ℤ)) (a₀ : ℤ) ⊆ Finset.Icc a b := by
      intro z hz; rw [Finset.mem_Icc] at hz ⊢; omega
    have hmono : bInf ε (Finset.Icc (-(a₀ : ℤ)) (a₀ : ℤ)) ω ≤ bInf ε (Finset.Icc a b) ω :=
      bCount_mono _ hI_sub
    exact not_lt_of_ge (le_trans hmemA hmono) hlt
  exact lt_of_le_of_lt (measure_mono hsub_A) hbox_lt

end InfiniteNoodle

