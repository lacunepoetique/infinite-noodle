import InfiniteNoodle.CKST.Faces

/-!
# Counting infinite components and oriented orbits

To count components, select one site per component. This gives a countable
test for each lower bound on the number of paths. In particular `npaths`
is measurable, translation invariant and almost surely constant.

At a fixed site there are two layer choices. Both the layer and the
parity of the site change at each step of the alternating walk. Their
combination therefore labels the two orientations consistently, without
having to choose a base point in each component.
-/

open MeasureTheory

namespace InfiniteNoodle
namespace CKST

def component (ω : NoodleSpace) (x : ℤ) : Set ℤ := {y | Reach (site ω) x y}

def infiniteComponents (ω : NoodleSpace) : Set (Set ℤ) :=
  {C | ∃ x, C = component ω x ∧ C.Infinite}

lemma component_eq_iff {ω : NoodleSpace} {x y : ℤ} :
    component ω x = component ω y ↔ Reach (site ω) x y := by
  constructor
  · intro h
    change y ∈ component ω x
    rw [h]
    exact .refl
  · intro h
    ext z
    exact ⟨fun g => (rev h).trans g, fun g => h.trans g⟩

end CKST

open CKST

/-- Number of distinct infinite connected components in the two-layer matching graph. -/
noncomputable def npaths (ω : NoodleSpace) : ℕ∞ := (CKST.infiniteComponents ω).encard

/-- Count components by choosing one vertex in each. The witnesses come from a
countable set even though the components themselves are subsets of the integers. -/
private lemma le_npaths_iff (ω : NoodleSpace) (n : ℕ) :
    (n : ℕ∞) ≤ npaths ω ↔ ∃ x : Fin n → ℤ, (∀ i, InfiniteAt (site ω) (x i)) ∧
      ∀ i j, Reach (site ω) (x i) (x j) → i = j := by
  rw [npaths, Set.le_encard_iff_exists_fin_injective]
  constructor
  · rintro ⟨C, hC, hi⟩
    choose x he h using (show ∀ i, ∃ x, C i = component ω x ∧ (C i).Infinite from hC)
    refine ⟨x, fun i => infiniteAt_iff.mpr ?_, fun i j hij => ?_⟩
    · change (component ω (x i)).Infinite
      rw [← he i]
      exact h i
    · exact hi ((he i).trans ((component_eq_iff.mpr hij).trans (he j).symm))
  · rintro ⟨x, h, hi⟩
    exact ⟨fun i => component ω (x i), fun i => ⟨_, rfl, infiniteAt_iff.mp (h i)⟩,
      fun i j he => hi i j (component_eq_iff.mp he)⟩

theorem measurable_npaths : Measurable npaths := by
  have hm (n : ℕ) : Measurable fun ω => (n : ℕ∞) ≤ npaths ω := by
    simp only [le_npaths_iff]
    refine Measurable.exists fun x => Measurable.and ?_ ?_
    · exact Measurable.forall fun i => site_measurable.infiniteAt (x i)
    · exact Measurable.forall fun i => Measurable.forall fun j =>
        (site_measurable.reach (x i) (x j)).imp measurable_const
  refine measurable_to_countable' fun k => ?_
  have he (ω) : npaths ω = k ↔ ∀ n : ℕ, n ≤ npaths ω ↔ n ≤ k :=
    ⟨fun h _ => by rw [h], ENat.eq_of_forall_natCast_le_iff⟩
  simp only [Set.preimage, Set.mem_singleton_iff, he]
  exact measurableSet_setOfPred.mpr (Measurable.forall fun n => (hm n).iff measurable_const)

theorem npaths_shift (ω : NoodleSpace) (k : ℤ) : npaths (shift k ω) = npaths ω := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rw [le_npaths_iff, le_npaths_iff]
  refine ((Equiv.refl (Fin n)).arrowCongr (Equiv.addRight k)).exists_congr fun x => ?_
  have h := site_stationary ω k
  change _ ↔ (∀ i, InfiniteAt (site ω) (x i + k)) ∧
    ∀ i j, Reach (site ω) (x i + k) (x j + k) → i = j
  simp only [h.infiniteAt, h.reach, Equiv.coe_addRight]

/-- Ergodicity makes the number of infinite paths deterministic, before any
restriction on its possible values. -/
theorem npaths_ae_constant : ∃ k : ℕ∞, ∀ᵐ ω ∂noodleMeasure, npaths ω = k := by
  by_contra h
  have hall : ∀ᵐ ω ∂noodleMeasure, ∀ k : ℕ∞, ¬ npaths ω = k := by
    refine ae_all_iff.mpr fun k => ?_
    refine (zero_one (P := fun ω => npaths ω = k)
      (measurable_npaths (measurableSet_singleton k)) ?_).resolve_right (fun hk => h ⟨k, hk⟩)
    exact fun d _ => ae_of_all _ fun ω => by rw [npaths_shift]
  obtain ⟨ω, hω⟩ := hall.exists
  exact hω (npaths ω) rfl

namespace CKST

variable {ω : NoodleSpace}

/-- Lift sites to the alternating walk with a specified layer at even sites. -/
private def liftSite (b : Bool) (x : ℤ) : ℤ × Bool :=
  (x, if x % 2 = 0 then b else !b)

private lemma lift_inj (b : Bool) : Function.Injective (liftSite b) :=
  fun _ _ h => congrArg Prod.fst h

private lemma lift_step (hw : ω ∈ goodNoodle) (b d : Bool) (x : ℤ) :
    liftSite b (mate ω d x) = (mate ω d x, !(liftSite b x).2) := by
  have := mate_parity hw d x
  unfold liftSite
  split_ifs <;> simp <;> omega

private lemma forward (hw : ω ∈ goodNoodle) (b : Bool) (x : ℤ) :
    gInf 0 ω (liftSite b x) = liftSite b (mate ω (!(liftSite b x).2) x) := by
  rw [lift_step hw]
  change alphaInf 0 ω (x, !(liftSite b x).2) = _
  cases (liftSite b x).2 <;> rfl

private lemma backward (hw : ω ∈ goodNoodle) (b : Bool) (x : ℤ) :
    (gInf 0 ω)⁻¹ (liftSite b x) = liftSite b (mate ω (liftSite b x).2 x) := by
  rw [gInf, mul_inv_rev, inv_of_sq_one _ (alphaInf_sq_one 0 ω),
    inv_of_sq_one _ (siteFlip_sq_one ℤ), lift_step hw, Equiv.Perm.mul_apply]
  change siteFlip ℤ (alphaInf 0 ω (x, (liftSite b x).2)) = _
  cases (liftSite b x).2 <;> rfl

private lemma orbit_eq_lift (hw : ω ∈ goodNoodle) (b : Bool) (x : ℤ) :
    gOrbit (gInf 0 ω) (liftSite b x) = liftSite b '' component ω x := by
  let g := gInf 0 ω
  ext p
  constructor
  · rintro ⟨k, rfl⟩
    change (g ^ k) (liftSite b x) ∈ _
    induction k using Int.induction_on with
    | zero =>
      rw [zpow_zero]
      exact ⟨x, Relation.ReflTransGen.refl, rfl⟩
    | succ n ih =>
      obtain ⟨y, hy, he⟩ := ih
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ← he, forward hw]
      exact ⟨_, Relation.ReflTransGen.tail hy ⟨_, rfl⟩, rfl⟩
    | pred n ih =>
      obtain ⟨y, hy, he⟩ := ih
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg, zpow_one,
        Equiv.Perm.mul_apply, ← he, backward hw]
      exact ⟨_, Relation.ReflTransGen.tail hy ⟨_, rfl⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    change Reach (site ω) x y at hy
    induction hy with
    | refl => exact mem_gOrbit_self _ _
    | @tail a c _ e ih =>
      obtain ⟨d, rfl⟩ := e
      rw [← gOrbit_eq_of_mem ih]
      by_cases hd : d = (liftSite b a).2
      · rw [hd, ← backward hw]
        exact ⟨-1, by simp⟩
      · have hd' : d = !(liftSite b a).2 := by
          cases d <;> cases h : (liftSite b a).2 <;> simp_all
        rw [hd', ← forward hw]
        exact ⟨1, by simp⟩

private lemma lifts_bijective (hw : ω ∈ goodNoodle) :
    Set.BijOn (fun z : Set ℤ × Bool => liftSite z.2 '' z.1)
      (infiniteComponents ω ×ˢ Set.univ) (infOrbits (gInf 0 ω)) := by
  constructor
  · rintro ⟨C, b⟩ ⟨⟨x, rfl, hi⟩, _⟩
    exact ⟨liftSite b x, (orbit_eq_lift hw b x).symm, hi.image (lift_inj b).injOn⟩
  constructor
  · rintro ⟨C, b⟩ ⟨⟨x, rfl, _⟩, _⟩ ⟨D, d⟩ ⟨_, _⟩ h
    change liftSite b '' component ω x = liftSite d '' D at h
    have hx : liftSite b x ∈ liftSite d '' D :=
      h ▸ Set.mem_image_of_mem _ (show x ∈ component ω x from Relation.ReflTransGen.refl)
    obtain ⟨y, _, he⟩ := hx
    have hxy : y = x := congrArg Prod.fst he
    subst y
    have hdb : d = b := by
      unfold liftSite at he
      split at he <;> simpa using he
    subst d
    exact Prod.ext (Set.image_injective.mpr (lift_inj b) h) rfl
  · rintro O ⟨⟨x, d⟩, rfl, hi⟩
    let b := if x % 2 = 0 then d else !d
    have he : (x, d) = liftSite b x := by simp [liftSite, b]; split <;> simp_all
    rw [he, orbit_eq_lift hw] at hi ⊢
    exact ⟨(component ω x, b), ⟨⟨x, rfl, fun hf => hi (hf.image _)⟩, Set.mem_univ _⟩, rfl⟩

end CKST

/-- The project counts oriented infinite orbits. CKST count unoriented paths. -/
theorem EInf_zero_eq_twice_npaths {ω : NoodleSpace} (hw : ω ∈ goodNoodle) :
    EInf 0 ω = npaths ω * 2 := by
  have hb : (Set.univ : Set Bool).encard = 2 := by
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]; simp
  have h := CKST.lifts_bijective hw
  change (infOrbits (gInf 0 ω)).encard = _
  rw [← h.image_eq, h.2.1.encard_image, Set.encard_prod, hb]
  rfl

end InfiniteNoodle
