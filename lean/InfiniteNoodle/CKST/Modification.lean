import InfiniteNoodle.CKST.Faces

/-!
# A finite modification joining gaps of one parity

Choose an enclosing upper arc. Either its whole word or its interior starts
on the required parity. Replacing that Dyck block by ()()…() makes a chain
of all the selected gaps. The two compressed words coincide, so every upper
match outside the block stays fixed. The lower layer is untouched.
-/

open MeasureTheory

namespace InfiniteNoodle.CKST

private lemma enclosing_block {s : ℤ → Bool} (hs : s ∈ goodLine)
    (n : ℕ) {p : ℤ} (hp : p = 0 ∨ p = 1) :
    ∃ a b : ℤ, a ≤ -(n : ℤ) ∧ (n : ℤ) ≤ b ∧ a % 2 = p ∧ isDyck (subword s a b) := by
  obtain ⟨u, v, hu, hv, h⟩ := exists_enclosing_arc hs n
  have huv : u < v := by omega
  obtain ⟨ho, hc, hi⟩ := (lineMatch_eq_iff_of_lt hs huv).mp h
  by_cases hpar : u % 2 = p
  · exact ⟨u, v + 1, by omega, by omega, hpar, isDyck_subword_wrap huv ho hc hi⟩
  · exact ⟨u + 1, v, by omega, by omega, by omega, hi⟩

private lemma same_outside {s t : ℤ → Bool} (hs : s ∈ goodLine) (ht : t ∈ goodLine)
    {a b : ℤ} (hab : a ≤ b) (hds : isDyck (subword s a b)) (hdt : isDyck (subword t a b))
    (he : ∀ x, x < a ∨ b ≤ x → s x = t x) (x : ℤ) (hx : x < a ∨ b ≤ x) :
    lineMatch s x = lineMatch t x := by
  let L := (b - a).toNat
  have hb : a + (L : ℤ) = b := by unfold L; omega
  have h₁ := (lineMatch_skipInterval hs a L (by rwa [hb])).2
  have h₂ := (lineMatch_skipInterval ht a L (by rwa [hb])).2
  have hc : (fun i => s (skipInterval a L i)) = fun i => t (skipInterval a L i) := by
    funext i; apply he; unfold skipInterval; split <;> omega
  obtain ⟨i, rfl⟩ : ∃ i, skipInterval a L i = x := by
    rcases hx with hx | hx
    · exact ⟨x, by simp [skipInterval, hx]⟩
    · exact ⟨x - L, by unfold skipInterval; split <;> omega⟩
  rw [h₁, h₂, hc]

private def flatten (ω : NoodleSpace) (a b : ℤ) : NoodleSpace :=
  fun i => if i.2 = true ∧ a ≤ i.1 ∧ i.1 < b then decide (i.1 % 2 = a % 2) else ω i

private def patch (a b : ℤ) := (Finset.Icc a b).filter fun x => x % 2 = a % 2

private lemma flatten_dyck (ω : NoodleSpace) {a b : ℤ} (he : (b - a).toNat % 2 = 0) :
    isDyck (subword (upperWord (flatten ω a b)) a b) := by
  let m := (b - a).toNat / 2
  have hl : (b - a).toNat = 2 * m := by unfold m; omega
  have eq : subword (upperWord (flatten ω a b)) a b =
      List.ofFn (fun i : Fin (2 * m) => decide (i.val % 2 = 0)) := by
    apply List.ext_getElem
    · rw [subword_length, List.length_ofFn, hl]
    · intro i hi _
      rw [subword_length] at hi
      simp only [subword, List.getElem_ofFn, upperWord, flatten, true_and,
        show a ≤ a + (i : ℤ) by omega, show a + (i : ℤ) < b by omega, ite_true]
      simp only [show (a + (i : ℤ)) % 2 = a % 2 ↔ i % 2 = 0 by omega]
  rw [eq]
  exact isDyck_alternating m

private lemma chain (ω : NoodleSpace) {a b : ℤ} (hg : flatten ω a b ∈ goodNoodle)
    (x : ℤ) (hx : x ∈ patch a b) :
    Reach (inside (face (flatten ω a b)) (patch a b)) a x := by
  have h := Finset.mem_filter.mp hx
  obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp h.1
  have hp := h.2
  by_cases he : x = a
  · subst x; exact .refl
  have hprev : x - 2 ∈ patch a b :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hm : mate (flatten ω a b) true (x - 2) = x - 1 := by
    apply (lineMatch_eq_iff_of_lt (layer_good hg true) (by omega : x - 2 < x - 1)).mpr
    refine ⟨?_, ?_, ?_⟩
    · simp [layer, flatten, show a ≤ x - 2 by omega, show x - 2 < b by omega,
        show (x - 2) % 2 = a % 2 by omega]
    · simp [layer, flatten, show a ≤ x - 1 by omega, show x - 1 < b by omega,
        show (x - 1) % 2 ≠ a % 2 by omega]
    · have hnil : subword (layer (flatten ω a b) true) (x - 2 + 1) (x - 1) = [] :=
        List.eq_nil_of_length_eq_zero (by rw [subword_length]; omega)
      rw [hnil]; exact isDyck_nil
  exact (chain ω hg (x - 2) hprev).tail ⟨⟨true, .inl (by rw [hm]; omega)⟩, hprev, hx⟩
termination_by (x - a).toNat
decreasing_by omega

private lemma flatten_wiring {ω : NoodleSpace} (hw : ω ∈ goodNoodle) {a b : ℤ}
    (hab : a ≤ b) (hd : isDyck (subword (upperWord ω) a b))
    (hg : flatten ω a b ∈ goodNoodle) :
    Wiring (face ω) (face (flatten ω a b)) (a % 2) (patch a b) := by
  have hev := isDyck_even_length hd
  rw [subword_length] at hev
  have same (d : Bool) (x : ℤ) (hx : x < a ∨ b ≤ x) :
      mate ω d x = mate (flatten ω a b) d x := by
    cases d with
    | false =>
      have he : layer (flatten ω a b) false = layer ω false := by
        funext z; simp [layer, flatten]
      rw [mate, mate, he]
    | true =>
      refine same_outside hw.1 hg.1 hab hd (flatten_dyck ω hev) ?_ x hx
      intro z hz
      simp only [upperWord, flatten]
      split <;> first | rfl | omega
  constructor
  · intro x hx y hy
    have : Std.Symm (inside (face (flatten ω a b)) (patch a b)) :=
      ⟨fun _ _ h => ⟨Std.Symm.symm _ _ h.1, h.2.2, h.2.1⟩⟩
    exact (rev (chain ω hg x hx)).trans (chain ω hg y hy)
  · intro x y hp hx
    have hout : x < a ∨ b < x := by
      simp only [patch, Finset.mem_filter, Finset.mem_Icc] at hx
      omega
    refine exists_congr fun d => ?_
    rw [same d x (by omega), same d (x - 1) (by omega)]

theorem can_wire_faces : ∀ᵐ ω ∂noodleMeasure, CanWire face ω := by
  filter_upwards [good_ae, finite_changes good_ae] with ω hw hgood p I hI
  rcases I.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · subst I
    exact ⟨ω, ∅, ∅, fun _ _ => rfl, Finset.empty_subset _,
      ⟨by simp [Linked], fun _ _ _ _ => Iff.rfl⟩⟩
  let n := I.sup Int.natAbs
  have := hI x hx
  obtain ⟨a, b, ha, hb, hp, hd⟩ := enclosing_block hw.1 n (p := p) (by omega)
  rw [← hp] at hI ⊢
  let F : Finset Coord := (Finset.Ico a b) ×ˢ {true}
  have same (i : Coord) (hi : i ∉ F) : flatten ω a b i = ω i := by
    simp only [F, Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton] at hi
    unfold flatten
    split
    · rename_i h; exact (hi ⟨h.2, h.1⟩).elim
    · rfl
  refine ⟨flatten ω a b, F, patch a b, same, ?_,
    flatten_wiring hw (by omega) hd (hgood _ F same)⟩
  intro y hy
  have : y.natAbs ≤ n := Finset.le_sup (f := Int.natAbs) hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hI y hy⟩

theorem unique_faces : ∀ᵐ ω ∂noodleMeasure, ∀ p, ¬ Two (face ω) p :=
  unique_per_parity face_measurable face_stationary (fun _ => inferInstance) face_degree
    (good_ae.mono fun _ hw => face_parity hw) can_wire_faces

end InfiniteNoodle.CKST
