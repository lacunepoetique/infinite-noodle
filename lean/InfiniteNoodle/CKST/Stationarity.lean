import InfiniteNoodle.InfiniteSpace

/-!
# Stationarity, finite changes and ergodicity of the sign process

Even translations suffice, since we will distinguish the two parities of
gaps. The finite-energy statement is in null-set form. A typical sample
and *all* its finite modifications belong to any given conull event.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace InfiniteNoodle.CKST

abbrev Coord := ℤ × Bool

def shift (k : ℤ) (ω : NoodleSpace) : NoodleSpace :=
  fun i => ω (i.1 + k, i.2)

lemma shift_mp (k : ℤ) : MeasurePreserving (shift k) noodleMeasure noodleMeasure := by
  refine ⟨Measurable.of_eval (fun i => measurable_pi_apply (i.1 + k, i.2)), ?_⟩
  apply fairProd_map_comp_inj (g := fun i : Coord => (i.1 + k, i.2))
  rintro ⟨x, d⟩ ⟨y, e⟩
  simp

lemma good_ae : ∀ᵐ ω ∂noodleMeasure, ω ∈ goodNoodle := by
  rw [ae_iff]
  change noodleMeasure goodNoodleᶜ = 0
  rw [prob_compl_eq_one_sub measurableSet_goodNoodle, noodleMeasure_goodNoodle, tsub_self]

theorem finite_changes {P : NoodleSpace → Prop} (hp : ∀ᵐ ω ∂noodleMeasure, P ω) :
    ∀ᵐ ω ∂noodleMeasure, ∀ (η : NoodleSpace) (S : Finset Coord),
      (∀ i ∉ S, η i = ω i) → P η := by
  classical
  let flip := fun (F : Finset Coord) (ω : NoodleSpace) i => xor (decide (i ∈ F)) (ω i)
  have hall : ∀ᵐ ω ∂noodleMeasure, ∀ F, P (flip F ω) := by
    refine ae_all_iff.mpr fun F => ?_
    have hf : MeasurePreserving (flip F) noodleMeasure noodleMeasure :=
      ⟨Measurable.of_eval fun i =>
        (measurable_of_countable (xor (decide (i ∈ F)))).comp (measurable_pi_apply i),
        fairProd_map_xor _⟩
    exact hf.quasiMeasurePreserving.ae hp
  filter_upwards [hall] with ω h η S hs
  let F := S.filter fun i => η i ≠ ω i
  have he : flip F ω = η := by
    funext i
    by_cases hi : i ∈ S
    · simp only [flip, F, Finset.mem_filter, hi, true_and]
      cases η i <;> cases ω i <;> decide
    · simp [flip, F, hi, hs i hi]
  exact he ▸ h F

/-- Two copies of a cylinder event with widely separated supports are independent. -/
private lemma separate {U : Set NoodleSpace} (hu : isCylUnion U) :
    ∃ k : ℤ, k % 2 = 0 ∧ noodleMeasure.real (U ∩ shift k ⁻¹' Uᶜ) =
      noodleMeasure.real U * noodleMeasure.real Uᶜ := by
  classical
  obtain ⟨S, B, rfl⟩ := hu
  let U : Set NoodleSpace := {ω | (fun i : S => ω i.1) ∈ B}
  let n := S.sup fun i => i.1.natAbs
  let k : ℤ := 2 * (n + 1 : ℤ)
  have hb (i : Coord) (hi : i ∈ S) : i.1.natAbs ≤ n :=
    Finset.le_sup (f := fun i : Coord => i.1.natAbs) hi
  have hout (i : S) : (i.val.1 + k, i.val.2) ∉ S := by
    intro hi
    have := hb _ hi
    have := hb _ i.property
    dsimp [k] at *
    omega
  let f : S → {i : Coord // i ∉ S} := fun i => ⟨_, hout i⟩
  let C : Set ({i : Coord // i ∉ S} → Bool) := {ω | (fun i => ω (f i)) ∉ B}
  have hm : MeasurableSet (B : Set (S → Bool)) := B.countable_toSet.measurableSet
  have hc : MeasurableSet C := by
    have h : Measurable (fun ω : {i : Coord // i ∉ S} → Bool => fun i => ω (f i)) :=
      Measurable.of_eval fun i => measurable_pi_apply (f i)
    exact h hm.compl
  refine ⟨k, by unfold k; omega, ?_⟩
  have key := fairProd_inter_indep (fun i : Coord => i ∈ S) hm hc
  change noodleMeasure (U ∩ shift k ⁻¹' Uᶜ) =
    fairProd S B * fairProd {i : Coord // i ∉ S} C at key
  have h₁ : noodleMeasure U = fairProd S B := by
    rw [← fairProd_map_comp_inj (g := fun i : S => i.val) Subtype.val_injective,
      Measure.map_apply (Measurable.of_eval (fun i : S => measurable_pi_apply i.val)) hm]
    rfl
  have h₂ : noodleMeasure (shift k ⁻¹' Uᶜ) = fairProd {i : Coord // i ∉ S} C := by
    rw [← fairProd_map_comp_inj (g := fun i : {i : Coord // i ∉ S} => i.val)
      Subtype.val_injective,
      Measure.map_apply (Measurable.of_eval (fun i => measurable_pi_apply i.val)) hc]
    rfl
  have hu : MeasurableSet U := isCylUnion_measurable ⟨S, B, rfl⟩
  rw [(shift_mp k).measure_preimage hu.compl.nullMeasurableSet] at h₂
  rw [← h₁, ← h₂] at key
  exact (congrArg ENNReal.toReal key).trans ENNReal.toReal_mul

/-- Every measurable event invariant modulo null sets under even shifts is trivial. -/
theorem zero_one {P : NoodleSpace → Prop} (hm : MeasurableSet {ω | P ω})
    (hinv : ∀ k : ℤ, k % 2 = 0 → ∀ᵐ ω ∂noodleMeasure, P ω ↔ P (shift k ω)) :
    (∀ᵐ ω ∂noodleMeasure, ¬ P ω) ∨ ∀ᵐ ω ∂noodleMeasure, P ω := by
  let A := {ω | P ω}
  let μ := noodleMeasure
  by_cases ha : μ A = 0
  · left; rw [ae_iff]; simpa only [not_not] using ha
  right
  change μ A ≠ 0 at ha
  rw [ae_iff]
  change μ Aᶜ = 0
  by_contra hb
  have hpos : 0 < μ.real A * μ.real Aᶜ :=
    mul_pos (ENNReal.toReal_pos ha (measure_ne_top _ _))
      (ENNReal.toReal_pos hb (measure_ne_top _ _))
  let ε := μ.real A * μ.real Aᶜ / 5
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨U, hu, heU⟩ := caratheodory_cyl_approx hm _ (ENNReal.ofReal_pos.mpr he)
  obtain ⟨k, hk, hind⟩ := separate hu
  let D := symmDiff A U
  have hd : μ.real D < ε := by
    have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top heU
    rwa [ENNReal.toReal_ofReal he.le] at h
  have hdm : MeasurableSet D := hm.symmDiff (isCylUnion_measurable hu)
  have hsub : U ∩ shift k ⁻¹' Uᶜ ≤ᵐ[μ] D ∪ shift k ⁻¹' D := by
    filter_upwards [hinv k hk] with ω hw
    change ω ∈ U ∩ shift k ⁻¹' Uᶜ → ω ∈ D ∪ shift k ⁻¹' D
    simp only [D, A, Set.mem_symmDiff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq]
    tauto
  have hi : μ.real U * μ.real Uᶜ ≤ μ.real D + μ.real D := by
    rw [show μ.real U * μ.real Uᶜ = μ.real (U ∩ shift k ⁻¹' Uᶜ) from hind.symm]
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans ?_
    exact (measureReal_union_le _ _).trans (le_of_eq (congrArg (μ.real D + ·)
      ((shift_mp k).measureReal_preimage hdm.nullMeasurableSet)))
  have ha' : μ.real A ≤ μ.real U + μ.real D := by
    refine (measureReal_mono (show A ⊆ U ∪ D from ?_)).trans (measureReal_union_le _ _)
    intro ω h; exact or_iff_not_imp_left.mpr fun hu => .inl ⟨h, hu⟩
  have hb' : μ.real Aᶜ ≤ μ.real Uᶜ + μ.real D := by
    refine (measureReal_mono (show Aᶜ ⊆ Uᶜ ∪ D from ?_)).trans (measureReal_union_le _ _)
    intro ω h
    by_cases h' : ω ∈ U
    · exact .inr (.inr ⟨h', h⟩)
    · exact .inl h'
  have small : μ.real A * μ.real Aᶜ ≤ μ.real D * 4 := by
    have h₁ := mul_le_mul_of_nonneg_right ha' (measureReal_nonneg (μ := μ) (s := Aᶜ))
    have h₂ := mul_le_mul_of_nonneg_left hb' (measureReal_nonneg (μ := μ) (s := U))
    have h₃ : μ.real D * μ.real Aᶜ ≤ μ.real D :=
      mul_le_of_le_one_right measureReal_nonneg measureReal_le_one
    have h₄ : μ.real U * μ.real D ≤ μ.real D :=
      mul_le_of_le_one_left measureReal_nonneg measureReal_le_one
    linarith
  unfold ε at hd
  linarith

end InfiniteNoodle.CKST
