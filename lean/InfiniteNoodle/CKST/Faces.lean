import InfiniteNoodle.CKST.Wiring

/-!
# The graph on gaps

Gap x is immediately before site x. An arc pairing sites x and y joins
gap x to gap y+1, and gap x+1 to gap y. We use both layers. This gives
a combinatorial description of the faces needed in the uniqueness proof,
without any choice of a planar embedding.
-/

open MeasureTheory

namespace InfiniteNoodle.CKST

def layer (ω : NoodleSpace) (d : Bool) : ℤ → Bool := fun x => ω (x, d)

noncomputable def mate (ω : NoodleSpace) (d : Bool) : ℤ → ℤ :=
  lineMatch (layer ω d)

def site (ω : NoodleSpace) : Graph :=
  fun x y => ∃ d, mate ω d x = y

def face (ω : NoodleSpace) : Graph :=
  fun x y => ∃ d, mate ω d x + 1 = y ∨ mate ω d (x - 1) = y

variable {ω : NoodleSpace}

lemma layer_good (hw : ω ∈ goodNoodle) (d : Bool) : layer ω d ∈ goodLine := by
  cases d
  · exact hw.2.1
  · exact hw.1

lemma mate_mate (ω : NoodleSpace) (d : Bool) (x : ℤ) :
    mate ω d (mate ω d x) = x := by
  unfold mate
  simpa only [lineMatch_symm] using (lineMatch (layer ω d)).symm_apply_apply x

lemma mate_ne (hw : ω ∈ goodNoodle) (d : Bool) (x : ℤ) : mate ω d x ≠ x :=
  lineMatch_ne_self (layer_good hw d) x

instance (ω : NoodleSpace) : Std.Symm (site ω) where
  symm x y := by
    rintro ⟨d, rfl⟩
    exact ⟨d, mate_mate ω d x⟩

instance (ω : NoodleSpace) : Std.Symm (face ω) where
  symm x y := by
    rintro ⟨d, h | h⟩ <;> subst y
    · exact ⟨d, .inr (by rw [add_sub_cancel_right, mate_mate])⟩
    · exact ⟨d, .inl (by rw [mate_mate, sub_add_cancel])⟩

lemma face_degree (ω : NoodleSpace) : DegreeBound (face ω) := by
  intro x
  let f : Bool × Bool → ℤ := fun i =>
    if i.2 then mate ω i.1 x + 1 else mate ω i.1 (x - 1)
  refine ⟨Finset.univ.image f, Finset.card_image_le.trans (by simp), ?_⟩
  rintro y ⟨d, h | h⟩
  · exact Finset.mem_image.mpr ⟨(d, true), Finset.mem_univ _, h⟩
  · exact Finset.mem_image.mpr ⟨(d, false), Finset.mem_univ _, h⟩

lemma mate_parity (hw : ω ∈ goodNoodle) (d : Bool) (x : ℤ) :
    mate ω d x % 2 ≠ x % 2 := by
  have aux {a b} (hab : a < b) (h : mate ω d a = b) : b % 2 ≠ a % 2 := by
    have hdyck := ((lineMatch_eq_iff_of_lt (layer_good hw d) hab).mp h).2.2
    have he := isDyck_even_length hdyck
    rw [subword_length] at he
    omega
  rcases lt_or_gt_of_ne (mate_ne hw d x) with h | h
  · exact (aux h (mate_mate ω d x)).symm
  · exact aux h rfl

lemma face_parity (hw : ω ∈ goodNoodle) : RespectsParity (face ω) := by
  rintro x y ⟨d, h | h⟩
  · have := mate_parity hw d x; omega
  · have := mate_parity hw d (x - 1); omega

lemma measurable_mate (d : Bool) (x : ℤ) : Measurable fun ω => mate ω d x :=
  (measurable_lineMatch_apply x).comp
    (show Measurable (fun ω : NoodleSpace => layer ω d) from
      Measurable.of_eval fun z => measurable_pi_apply (z, d))

lemma site_measurable : MeasurableEdges site := by
  intro x y
  exact Measurable.exists fun d => measurableSet_setOfPred.mp
    ((measurable_mate d x) (measurableSet_singleton y))

lemma face_measurable : MeasurableEdges face := by
  intro x y
  refine Measurable.exists fun d => Measurable.or ?_ ?_
  · exact measurableSet_setOfPred.mp
      ((measurable_mate d x) (MeasurableSet.of_discrete (s := {z : ℤ | z + 1 = y})))
  · exact measurableSet_setOfPred.mp
      ((measurable_mate d (x - 1)) (measurableSet_singleton y))

private lemma good_shift (s : ℤ → Bool) (k : ℤ) :
    (fun z => s (z + k)) ∈ goodLine ↔ s ∈ goodLine := by
  refine (Equiv.addRight k).forall_congr fun z => ?_
  change ((fun i : ℕ => s (z + i + k)) ∈ hitAll ∧
          (fun i : ℕ => !s (z - i + k)) ∈ hitAll) ↔
         ((fun i : ℕ => s (z + k + i)) ∈ hitAll ∧
          (fun i : ℕ => !s (z + k - i)) ∈ hitAll)
  simp only [show ∀ i : ℤ, z + i + k = z + k + i by intros; omega,
    show ∀ i : ℤ, z - i + k = z + k - i by intros; omega]

lemma mate_shift (ω : NoodleSpace) (d : Bool) (k x : ℤ) :
    mate (shift k ω) d x + k = mate ω d (x + k) := by
  classical
  let s := layer ω d
  change lineMatch (fun z => s (z + k)) x + k = lineMatch s (x + k)
  by_cases hs : s ∈ goodLine
  · have hk := (good_shift s k).mpr hs
    simp only [lineMatch, hk, hs, dite_true, Equiv.coe_fn_mk]
    split
    · unfold partnerFwd
      have he : (fun i : ℕ => s (x + 1 + i + k)) = fun i : ℕ => s (x + k + 1 + i) :=
        funext fun _ => congrArg s (by omega)
      rw [he]; omega
    · unfold partnerBwd
      have he : (fun i : ℕ => !s (x - 1 - i + k)) = fun i : ℕ => !s (x + k - 1 - i) := by
        funext i; rw [show x - 1 - (i : ℤ) + k = x + k - 1 - i by omega]
      rw [he]; omega
  · have hk := mt (good_shift s k).mp hs
    simp [lineMatch, hk, hs]

lemma site_stationary : Stationary site := by
  intro ω k x y
  change site (shift k ω) x y ↔ site ω (x + k) (y + k)
  exact exists_congr fun d => by rw [← mate_shift]; omega

lemma face_stationary : Stationary face := by
  intro ω k x y
  change face (shift k ω) x y ↔ face ω (x + k) (y + k)
  refine exists_congr fun d => ?_
  rw [← mate_shift, show x + k - 1 = x - 1 + k by omega, ← mate_shift]
  omega

end InfiniteNoodle.CKST
