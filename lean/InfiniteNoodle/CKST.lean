import InfiniteNoodle.CKST.Paths
import InfiniteNoodle.CKST.Separation

/-!
# Uniqueness of the infinite noodle

Theorem 1 of Curien, Kozma, Sidoravicius and Tournier,
[Uniqueness of the infinite noodle](https://doi.org/10.4171/AIHPD/70) (2019).

This proof uses a discrete variant of the authors' Burton–Keane argument.
It applies the counting and local modification steps to connected sets of
gaps of one parity. On that graph, a finite modification can actually merge
components. This handles the two-path case as well as larger multiplicities.

* `npaths_ae_constant` proves constancy by ergodicity.
* `CKST.unique_faces` proves that at most one infinite face of each parity exists.
* `CKST.connected_infinite_sites` uses noncrossing and parity to separate paths.
* `ckst_theorem_1` proves the almost-sure dichotomy in terms of infinite components.
* `ckst_at_most_one` gives the consequence used by the parity bootstrap.
-/

open MeasureTheory

namespace InfiniteNoodle
open CKST

/-- Almost surely the site graph has at most one infinite component. -/
theorem CKST.infiniteComponents_subsingleton :
    ∀ᵐ ω ∂noodleMeasure, (infiniteComponents ω).Subsingleton := by
  filter_upwards [good_ae, unique_faces] with ω hw hu
  rintro _ ⟨x, rfl, hx⟩ _ ⟨y, rfl, hy⟩
  exact component_eq_iff.mpr (connected_infinite_sites hw hu
    (infiniteAt_iff.mpr hx) (infiniteAt_iff.mpr hy))

/-- **CKST, Theorem 1.** Either there are almost surely no infinite paths,
or there is almost surely exactly one. -/
theorem ckst_theorem_1 :
    (∀ᵐ ω ∂noodleMeasure, npaths ω = 0) ∨ (∀ᵐ ω ∂noodleMeasure, npaths ω = 1) := by
  obtain ⟨k, hk⟩ := npaths_ae_constant
  obtain ⟨ω, hω, hu⟩ := (hk.and infiniteComponents_subsingleton).exists
  have h : k = 0 ∨ k = 1 := by
    rw [← hω, npaths, Set.encard_eq_zero, Set.encard_eq_one]
    exact hu.eq_empty_or_singleton
  rcases h with rfl | rfl
  · exact .inl hk
  · exact .inr hk

/-- Almost surely the number of oriented infinite orbits is zero or two. -/
theorem ckst_at_most_one : ∀ᵐ ω ∂noodleMeasure, EInf 0 ω = 0 ∨ EInf 0 ω = 2 := by
  rcases ckst_theorem_1 with h | h
  · filter_upwards [good_ae, h] with ω hw hn
    exact .inl (by rw [EInf_zero_eq_twice_npaths hw, hn, zero_mul])
  · filter_upwards [good_ae, h] with ω hw hn
    exact .inr (by rw [EInf_zero_eq_twice_npaths hw, hn, one_mul])

end InfiniteNoodle
