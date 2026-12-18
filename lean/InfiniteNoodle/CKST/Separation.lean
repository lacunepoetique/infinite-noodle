import InfiniteNoodle.CKST.Modification

/-!
# Separating components by parity

Count crossings of a fixed site component from gap 0 to gap x modulo two.
The count is constant on every face, since a matching pairs all the sites
of the component between the endpoints of a face edge. At a site of the
component the two adjacent gaps have different counts. At any other site
they have equal counts. Thus two distinct infinite site components cannot
share both their infinite faces.
-/

open MeasureTheory
open scoped Classical

namespace InfiniteNoodle.CKST

variable {ω : NoodleSpace} {r x y : ℤ}

private noncomputable def crossings (ω : NoodleSpace) (r a b : ℤ) : ℕ :=
  ((Finset.Ico a b).filter (Reach (site ω) r)).card

private noncomputable def color (ω : NoodleSpace) (r x : ℤ) : ℕ :=
  (crossings ω r 0 x + crossings ω r x 0) % 2

private lemma crossings_add (ω : NoodleSpace) (r : ℤ) {a b c : ℤ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    crossings ω r a c = crossings ω r a b + crossings ω r b c := by
  unfold crossings
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union]
  exact Finset.card_union_of_disjoint
    ((Finset.Ico_disjoint_Ico_consecutive a b c).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))

private lemma crossings_zero (ω : NoodleSpace) (r : ℤ) {a b : ℤ} (h : b ≤ a) :
    crossings ω r a b = 0 := by
  simp [crossings, Finset.Ico_eq_empty_of_le h]

private lemma color_eq_iff (ω : NoodleSpace) (r : ℤ) (h : x ≤ y) :
    color ω r x = color ω r y ↔ crossings ω r x y % 2 = 0 := by
  unfold color
  rcases le_total 0 x with hx | hx
  · rw [crossings_zero ω r hx, crossings_zero ω r (hx.trans h), crossings_add ω r hx h]
    omega
  rcases le_total 0 y with hy | hy
  · rw [crossings_zero ω r hx, crossings_zero ω r hy, crossings_add ω r hx hy]
    omega
  · rw [crossings_zero ω r (h.trans hy), crossings_zero ω r hy, crossings_add ω r h hy]
    omega

private lemma color_step (ω : NoodleSpace) (r x : ℤ) :
    color ω r x = color ω r (x + 1) ↔ ¬ Reach (site ω) r x := by
  have he : Finset.Ico x (x + 1) = {x} := by
    ext z; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [color_eq_iff ω r (by omega), crossings, he]
  rw [Finset.card_filter, Finset.sum_singleton]
  by_cases h : Reach (site ω) r x <;> simp [h]

/-- Crossing a finite interval closed under a layer matching does not change color. -/
private lemma color_closed (hw : ω ∈ goodNoodle) (r : ℤ) (d : Bool) (h : x ≤ y)
    (hc : ∀ z, x ≤ z → z < y → x ≤ mate ω d z ∧ mate ω d z < y) :
    color ω r x = color ω r y := by
  have he : Even (crossings ω r x y) := by
    refine even_card_of_fpf_invol _ (mate ω d) ?_ (fun z _ => mate_mate ω d z)
      (fun z _ => mate_ne hw d z)
    intro z hz
    obtain ⟨hz, hr⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ((Finset.mem_Ico.mp hz).elim (hc z)),
      hr.tail ⟨d, rfl⟩⟩
  rw [color_eq_iff ω r h]
  obtain ⟨k, hk⟩ := he
  omega

private lemma color_arc (hw : ω ∈ goodNoodle) (r : ℤ) (d : Bool) (x : ℤ) :
    color ω r x = color ω r (mate ω d x + 1) := by
  rcases lt_or_gt_of_ne (mate_ne hw d x) with h | h
  · symm
    refine color_closed hw r d (by omega) fun z h₁ h₂ => ?_
    have := lineMatch_noncrossing (layer_good hw d) (mate_mate ω d x)
      (show mate ω d x < z by omega) h₂
    exact ⟨this.1, this.2⟩
  · refine color_closed hw r d (by omega) fun z h₁ h₂ => ?_
    by_cases hz : z = x
    · subst z; omega
    by_cases hz' : z = mate ω d x
    · subst z; rw [mate_mate]; omega
    have hc : x < mate ω d z ∧ mate ω d z < mate ω d x :=
      lineMatch_noncrossing (layer_good hw d) (show lineMatch (layer ω d) x = mate ω d x from rfl)
        (by omega) (by omega)
    omega

private lemma color_face (hw : ω ∈ goodNoodle) (r : ℤ) (h : Reach (face ω) x y) :
    color ω r x = color ω r y := by
  induction h with
  | refl => rfl
  | @tail a b _ e ih =>
    refine ih.trans ?_
    rcases e with ⟨d, h | h⟩ <;> subst b
    · exact color_arc hw r d a
    · simpa only [mate_mate, sub_add_cancel] using (color_arc hw r d (mate ω d (a - 1))).symm

/-- Which adjacent gap has parity p? -/
private def side (p x : ℤ) : ℤ := if x % 2 = p then x else x + 1

private lemma side_parity (p x : ℤ) : side (p % 2) x % 2 = p % 2 := by
  unfold side; split <;> omega

private lemma side_path (hw : ω ∈ goodNoodle) (p : ℤ) (h : Reach (site ω) x y) :
    Reach (face ω) (side (p % 2) x) (side (p % 2) y) := by
  induction h with
  | refl => exact .refl
  | @tail a b _ e ih =>
    obtain ⟨d, rfl⟩ := e
    refine ih.tail ⟨d, ?_⟩
    have := mate_parity hw d a
    by_cases ha : a % 2 = p % 2
    · left; simp [side, ha, show mate ω d a % 2 ≠ p % 2 by omega]
    · right; simp [side, ha, show mate ω d a % 2 = p % 2 by omega]

/-- Each of the two faces along an infinite path contains infinitely many gaps.
A gap can be selected by at most its two neighboring sites. -/
private lemma infinite_side (hw : ω ∈ goodNoodle) (p : ℤ) (h : InfiniteAt (site ω) x) :
    InfiniteAt (face ω) (side (p % 2) x) := by
  intro W
  obtain ⟨y, hy, hr⟩ := h (W ∪ W.image (· - 1))
  refine ⟨_, ?_, side_path hw p hr⟩
  intro he
  apply hy
  unfold side at he
  split at he
  · exact Finset.mem_union_left _ he
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y + 1, he, by omega⟩)

theorem connected_infinite_sites (hw : ω ∈ goodNoodle)
    (hu : ∀ p, ¬ Two (face ω) p) (hr : InfiniteAt (site ω) r) (hy : InfiniteAt (site ω) y) :
    Reach (site ω) r y := by
  by_contra hn
  have same (p : ℤ) :
      color ω r (side (p % 2) r) = color ω r (side (p % 2) y) := by
    apply color_face hw
    by_contra h
    exact hu (p % 2) ⟨_, _, side_parity p r, side_parity p y,
      infinite_side hw p hr, infinite_side hw p hy, h⟩
  have other (p : ℤ) : color ω r (side (p % 2) y) = color ω r y := by
    unfold side; split
    · rfl
    · exact ((color_step ω r y).mpr hn).symm
  have h₁ : color ω r r = color ω r y := by
    simpa [side] using (same r).trans (other r)
  have h₂ : color ω r (r + 1) = color ω r y := by
    simpa [side, show r % 2 ≠ (r + 1) % 2 by omega] using (same (r + 1)).trans (other (r + 1))
  exact (color_step ω r r).mp (h₁.trans h₂.symm) .refl

end InfiniteNoodle.CKST
