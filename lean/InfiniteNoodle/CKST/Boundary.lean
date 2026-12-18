import InfiniteNoodle.CKST.GraphEvents
import InfiniteNoodle.CKST.Stationarity

/-!
# Stationary graphs on the integers have almost surely no encounter sets

For a fixed patch, pack n disjoint translates into an interval of length dn.
Exits at distance at most r from their starting point land in two strips of
total length 2r. The other exits are charged to vertices with a long edge.
We first take r large, then n large. No moment assumption on edge lengths
or almost-sure limit theorem is needed.
-/

open Filter MeasureTheory
open scoped ENNReal Topology
open scoped Classical

namespace InfiniteNoodle.CKST

def DegreeBound (R : Graph) : Prop :=
  ∀ x, ∃ N : Finset ℤ, N.card ≤ 4 ∧ ∀ y, R x y → y ∈ N

def Stationary (G : NoodleSpace → Graph) : Prop :=
  ∀ ω k, Relabel (G (shift k ω)) (G ω) (Equiv.addRight k)

private def LongEdge (R : Graph) (r : ℕ) (x : ℤ) : Prop :=
  ∃ y, R x y ∧ r < (y - x).natAbs

private lemma exit_bound {R : Graph} (hd : DegreeBound R) (a b : ℤ) (r : ℕ) :
    ∃ B : Finset ℤ, exits R (Finset.Ico a b) ⊆ B ∧
      B.card ≤ 2 * r + 4 * ((Finset.Ico a b).filter (LongEdge R r)).card := by
  choose N hn hN using hd
  let L := Finset.Ico (a - r) a
  let H := Finset.Ico b (b + r)
  let F := (Finset.Ico a b).filter (LongEdge R r)
  refine ⟨L ∪ H ∪ F.biUnion N, ?_, ?_⟩
  · rintro y ⟨hy, x, hx, hxy⟩
    apply Finset.mem_union.mpr
    by_cases h : r < (y - x).natAbs
    · exact .inr (Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr
        ⟨hx, y, hxy, h⟩, hN x y hxy⟩)
    · left
      simp only [Finset.mem_Ico, Finset.mem_union, L, H] at hx hy ⊢
      omega
  · have hl : L.card = r := by unfold L; rw [Int.card_Ico]; omega
    have hh : H.card = r := by unfold H; rw [Int.card_Ico]; omega
    have hf : (F.biUnion N).card ≤ 4 * F.card := by
      calc
        _ ≤ ∑ x ∈ F, (N x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ F, 4 := Finset.sum_le_sum fun x _ => hn x
        _ = _ := by simp [Nat.mul_comm]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ hf)
    exact (Finset.card_union_le _ _).trans (by omega)

private def move (S : Finset ℤ) (d i : ℕ) : Finset ℤ :=
  (Equiv.addRight ((d * i : ℕ) : ℤ)).finsetCongr S

private lemma move_bounds {a : ℤ} {S : Finset ℤ} {d : ℕ}
    (hs : S ⊆ Finset.Ico a (a + d)) {x : ℤ} {i : ℕ} (hx : x ∈ move S d i) :
    a + ((d * i : ℕ) : ℤ) ≤ x ∧ x < a + ((d * (i + 1) : ℕ) : ℤ) := by
  rw [move, Equiv.finsetCongr_apply, Finset.mem_map_equiv] at hx
  have hb := Finset.mem_Ico.mp (hs hx)
  change a ≤ x - ((d * i : ℕ) : ℤ) ∧ x - ((d * i : ℕ) : ℤ) < a + d at hb
  rw [Nat.mul_succ]
  omega

private lemma pack {G : NoodleSpace → Graph} (ht : Stationary G)
    {a : ℤ} {S : Finset ℤ} {d : ℕ} (hs : S ⊆ Finset.Ico a (a + d))
    (ω : NoodleSpace) [Std.Symm (G ω)] (hd : DegreeBound (G ω)) (n r : ℕ) :
    ((Finset.range n).filter fun i => Encounter (G (shift (↑(d * i : ℕ)) ω)) S).card ≤
      2 * r + 4 * ((Finset.Ico a (a + (↑(d * n : ℕ) : ℤ))).filter
        fun x => LongEdge (G (shift x ω)) r 0).card := by
  let W := Finset.Ico a (a + (↑(d * n : ℕ) : ℤ))
  let I := (Finset.range n).filter fun i => Encounter (G (shift (↑(d * i : ℕ)) ω)) S
  have hi (i) (h : i ∈ I) : Encounter (G ω) (move S d i) :=
    ((ht ω _).encounter S).mp (Finset.mem_filter.mp h).2
  obtain ⟨B, hB, hc⟩ := exit_bound hd a (a + (↑(d * n : ℕ) : ℤ)) r
  have hl : W.filter (LongEdge (G ω) r) ⊆ W.filter (fun x => LongEdge (G (shift x ω)) r 0) := by
    intro x hx
    obtain ⟨hx, y, hy, hlen⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hx, y - x, (ht ω x 0 (y - x)).mpr ?_, by simpa⟩
    change G ω (0 + x) (y - x + x)
    simpa
  refine le_trans (b := B.card) ?_ (hc.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left 4 (Finset.card_le_card hl)) _))
  refine count_splits (move S d) I B ?_ (fun i h => (hi i h).1) ?_
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun x hxi hxj => ?_
    have h₁ := move_bounds hs hxi
    have h₂ := move_bounds hs hxj
    rcases lt_or_gt_of_ne hij with h | h
    · have := Nat.mul_le_mul_left d (show i + 1 ≤ j from h); omega
    · have := Nat.mul_le_mul_left d (show j + 1 ≤ i from h); omega
  · intro i h
    have sub : move S d i ⊆ W := by
      intro x hx
      have := move_bounds hs hx
      have lt : i + 1 ≤ n := Finset.mem_range.mp (Finset.mem_filter.mp h).1
      have := Nat.mul_le_mul_left d lt
      apply Finset.mem_Ico.mpr
      omega
    obtain ⟨u, hu, v, hv, w, hw, h₃⟩ := (hi i h).2 W sub
    exact ⟨u, hB hu, v, hB hv, w, hB hw, h₃⟩

private lemma expected_count {ι : Type*} (I : Finset ι) (k : ι → ℤ)
    {P : NoodleSpace → Prop} (hp : Measurable P) :
    let f := fun ω => ((I.filter fun i => P (shift (k i) ω)).card : ℝ)
    Integrable f noodleMeasure ∧
      (∫ ω, f ω ∂noodleMeasure) = I.card * noodleMeasure.real {ω | P ω} := by
  intro f
  let A := {ω | P ω}
  let U := fun i => shift (k i) ⁻¹' A
  have hm : MeasurableSet A := measurableSet_setOfPred.mpr hp
  have hu (i) : MeasurableSet (U i) := (shift_mp (k i)).measurable hm
  let g := fun i => (U i).indicator (1 : NoodleSpace → ℝ)
  have he : f = fun ω => ∑ i ∈ I, g i ω := by
    funext ω
    simp only [f, g, U, A, Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq,
      Pi.one_apply, Finset.sum_boole]
  have hg (i) (_ : i ∈ I) : Integrable (g i) noodleMeasure :=
    (integrable_const (1 : ℝ)).indicator (hu i)
  rw [he, integral_finsetSum I hg]
  refine ⟨integrable_finsetSum I hg, ?_⟩
  have hint (i) : ∫ ω, g i ω ∂noodleMeasure = noodleMeasure.real A :=
    (integral_indicator_one (hu i)).trans ((shift_mp (k i)).measureReal_preimage
      hm.nullMeasurableSet)
  simp only [hint, Finset.sum_const, nsmul_eq_mul, A]

variable {G : NoodleSpace → Graph}

private lemma long_measurable (hm : MeasurableEdges G) (r : ℕ) :
    Measurable fun ω => LongEdge (G ω) r 0 :=
  Measurable.exists fun y => (hm 0 y).and measurable_const

private lemma long_tendsto (hm : MeasurableEdges G) (hd : ∀ ω, DegreeBound (G ω)) :
    Tendsto (fun r : ℕ => noodleMeasure.real {ω | LongEdge (G ω) r 0}) atTop (𝓝 0) := by
  let U := fun r => {ω | LongEdge (G ω) r 0}
  have anti : Antitone U := by
    rintro r s hrs ω ⟨y, hy, hlen⟩
    exact ⟨y, hy, lt_of_le_of_lt hrs hlen⟩
  have hempty : (⋂ r, U r) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro ω hω
    obtain ⟨N, _, hn⟩ := hd ω 0
    obtain ⟨y, hy, hlt⟩ := Set.mem_iInter.mp hω (N.sup Int.natAbs)
    have := Finset.le_sup (f := Int.natAbs) (hn y hy)
    omega
  have ht := tendsto_measure_iInter_atTop (μ := noodleMeasure) (s := U)
    (fun r => (measurableSet_setOfPred.mpr (long_measurable hm r)).nullMeasurableSet)
    anti ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at ht
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

private lemma expectation_bound (hm : MeasurableEdges G) (ht : Stationary G)
    (hsym : ∀ ω, Std.Symm (G ω)) (hd : ∀ ω, DegreeBound (G ω))
    {a : ℤ} {S : Finset ℤ} {d : ℕ} (hs : S ⊆ Finset.Ico a (a + d)) (n r : ℕ) :
    n * noodleMeasure.real {ω | Encounter (G ω) S} ≤
      2 * r + 4 * (d * (n : ℝ) * noodleMeasure.real {ω | LongEdge (G ω) r 0}) := by
  let W := Finset.Ico a (a + (↑(d * n : ℕ) : ℤ))
  let f := fun ω => (((Finset.range n).filter
    fun i => Encounter (G (shift (↑(d * i : ℕ)) ω)) S).card : ℝ)
  let g := fun ω => ((W.filter fun x => LongEdge (G (shift x ω)) r 0).card : ℝ)
  obtain ⟨hf, ef⟩ := expected_count (Finset.range n) (fun i => (↑(d * i : ℕ))) (hm.encounter S)
  obtain ⟨hg, eg⟩ := expected_count W id (long_measurable hm r)
  change Integrable g noodleMeasure at hg
  have key : (∫ ω, f ω ∂noodleMeasure) ≤
      ∫ ω, 2 * (r : ℝ) + 4 * g ω ∂noodleMeasure := by
    refine integral_mono hf ((integrable_const _).add (hg.const_mul _)) ?_
    intro ω
    have := hsym ω
    change f ω ≤ 2 * (r : ℝ) + 4 * g ω
    unfold f g W
    exact_mod_cast pack ht hs ω (hd ω) n r
  change (∫ ω, f ω ∂noodleMeasure) = _ at ef
  change (∫ ω, g ω ∂noodleMeasure) = _ at eg
  have hw : W.card = d * n := by unfold W; rw [Int.card_Ico]; omega
  rw [ef, integral_add (integrable_const _) (hg.const_mul _), integral_const,
    integral_const_mul, eg, hw, Finset.card_range] at key
  simpa using key

/-- A stationary random graph on ℤ of degree at most four almost surely
has no finite encounter set. -/
theorem no_encounters (hm : MeasurableEdges G) (ht : Stationary G)
    (hsym : ∀ ω, Std.Symm (G ω)) (hd : ∀ ω, DegreeBound (G ω)) :
    ∀ᵐ ω ∂noodleMeasure, ∀ S, ¬ Encounter (G ω) S := by
  refine ae_all_iff.mpr fun S => ?_
  rw [ae_iff]
  simp only [not_not]
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  let p := noodleMeasure.real {ω | Encounter (G ω) S}
  by_contra hp
  have hpos : 0 < p := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp)
  let m := S.sup Int.natAbs
  let d := 2 * m + 1
  have hs : S ⊆ Finset.Ico (-(m : ℤ)) (- (m : ℤ) + d) := by
    intro x hx
    have : x.natAbs ≤ m := Finset.le_sup (f := Int.natAbs) hx
    apply Finset.mem_Ico.mpr
    dsimp [d]; omega
  let q := fun r => noodleMeasure.real {ω | LongEdge (G ω) r 0}
  have htend : Tendsto (fun r => 4 * (d : ℝ) * q r) atTop (𝓝 0) := by
    simpa using (long_tendsto hm hd).const_mul (4 * (d : ℝ))
  obtain ⟨r, hr⟩ := (htend.eventually (gt_mem_nhds hpos)).exists
  have hgap : 0 < p - 4 * (d : ℝ) * q r := sub_pos.mpr hr
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (r : ℝ) / (p - 4 * (d : ℝ) * q r))
  have hl := (div_lt_iff₀ hgap).mp hn
  have hu : n * p ≤ 2 * r + 4 * (d * (n : ℝ) * q r) :=
    expectation_bound hm ht hsym hd hs n r
  linarith

end InfiniteNoodle.CKST
