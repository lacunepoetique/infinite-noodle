module

public import InfiniteNoodle.CKST.Encounter
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Image

/-!
# Measurable graph events and transport by relabelling

All paths in the connectivity tests are finite. The test for an infinite
component quantifies over finite windows, a countable family.
-/

@[expose] public section
namespace InfiniteNoodle.CKST

def InfiniteAt (R : Graph) (x : ℤ) : Prop :=
  ∀ W : Finset ℤ, ∃ y ∉ W, Reach R x y

def Two (R : Graph) (p : ℤ) : Prop :=
  ∃ x y, x % 2 = p ∧ y % 2 = p ∧ InfiniteAt R x ∧ InfiniteAt R y ∧ ¬ Reach R x y

lemma infiniteAt_iff {R : Graph} {x : ℤ} :
    InfiniteAt R x ↔ {y | Reach R x y}.Infinite := by
  constructor
  · intro h hf
    obtain ⟨y, hy, hr⟩ := h hf.toFinset
    exact hy (hf.mem_toFinset.mpr hr)
  · intro h W
    obtain ⟨y, hr, hy⟩ := h.exists_notMem_finset W
    exact ⟨y, hy, hr⟩

section Events
variable {Ω : Type*} [MeasurableSpace Ω] {G : Ω → Graph}

def MeasurableEdges (G : Ω → Graph) : Prop :=
  ∀ x y, Measurable fun ω => G ω x y

private def steps (R : Graph) : ℕ → Graph
  | 0 => Eq
  | n + 1 => fun x y => ∃ z, steps R n x z ∧ R z y

private lemma reach_iff_steps (R : Graph) (x y : ℤ) :
    Reach R x y ↔ ∃ n, steps R n x y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ e ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, _, hn, e⟩
  · rintro ⟨n, hn⟩
    induction n generalizing y with
    | zero => change x = y at hn; subst y; exact .refl
    | succ n ih =>
      obtain ⟨z, hz, e⟩ := hn
      exact (ih z hz).tail e

lemma MeasurableEdges.reach (h : MeasurableEdges G) (x y : ℤ) :
    Measurable fun ω => Reach (G ω) x y := by
  simp only [reach_iff_steps]
  apply Measurable.exists
  intro n
  induction n generalizing y with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [steps]
    exact Measurable.exists fun z => (ih z).and (h z y)

lemma MeasurableEdges.infiniteAt (h : MeasurableEdges G) (x : ℤ) :
    Measurable fun ω => InfiniteAt (G ω) x :=
  Measurable.forall fun _ => Measurable.exists fun y => measurable_const.and (h.reach x y)

lemma MeasurableEdges.two (h : MeasurableEdges G) (p : ℤ) :
    Measurable fun ω => Two (G ω) p :=
  Measurable.exists fun x => Measurable.exists fun y =>
    measurable_const.and (measurable_const.and ((h.infiniteAt x).and
      ((h.infiniteAt y).and (h.reach x y).not)))

lemma MeasurableEdges.encounter (h : MeasurableEdges G) (S : Finset ℤ) :
    Measurable fun ω => Encounter (G ω) S := by
  have hi : MeasurableEdges (fun ω => inside (G ω) S) :=
    fun x y => (h x y).and measurable_const
  have ha : MeasurableEdges (fun ω => avoid (G ω) S) :=
    fun x y => (h x y).and measurable_const
  have ht (x) : Measurable fun ω => Touch (G ω) S x :=
    Measurable.exists fun y => measurable_const.and (h.reach x y)
  have he (W : Finset ℤ) (y) : Measurable fun ω => y ∈ exits (G ω) W :=
    measurable_const.and (Measurable.exists fun x => measurable_const.and (h x y))
  refine Measurable.and ?_ ?_
  · exact Measurable.forall fun x => measurable_const.imp (Measurable.forall fun y =>
      measurable_const.imp (hi.reach x y))
  · exact Measurable.forall fun W => measurable_const.imp (Measurable.exists fun x =>
      (he W x).and (Measurable.exists fun y => (he W y).and (Measurable.exists fun z =>
        (he W z).and ((ht x).and ((ht y).and ((ht z).and ((ha.reach x y).not.and
          ((ha.reach x z).not.and (ha.reach y z).not))))))))

end Events

/-- An equivalence on vertices preserving adjacency in both directions. -/
def Relabel (R T : Graph) (e : ℤ ≃ ℤ) : Prop :=
  ∀ x y, R x y ↔ T (e x) (e y)

namespace Relabel
variable {R T : Graph} {e : ℤ ≃ ℤ}

lemma reach (h : Relabel R T e) (x y : ℤ) :
    Reach R x y ↔ Reach T (e x) (e y) := by
  constructor
  · exact Relation.ReflTransGen.lift e (p := T) (fun u v => (h u v).mp) x y
  · intro hr
    have hs (u v : ℤ) : T u v → R (e.symm u) (e.symm v) := by
      rw [h]; simp
    simpa [Function.onFun] using Relation.ReflTransGen.lift e.symm (p := R) (r := T) hs _ _ hr

private lemma mem (e : ℤ ≃ ℤ) (S : Finset ℤ) (x : ℤ) :
    e x ∈ e.finsetCongr S ↔ x ∈ S := by
  rw [Equiv.finsetCongr_apply, Finset.mem_map_equiv, Equiv.symm_apply_apply]

lemma infiniteAt (h : Relabel R T e) (x : ℤ) :
    InfiniteAt R x ↔ InfiniteAt T (e x) := by
  refine e.finsetCongr.forall_congr fun W => e.exists_congr fun y => ?_
  rw [mem, h.reach]

lemma two (h : Relabel R T e) (he : ∀ x, e x % 2 = x % 2) (p : ℤ) :
    Two R p ↔ Two T p := by
  refine e.exists_congr fun x => e.exists_congr fun y => ?_
  rw [he, he, h.reach, h.infiniteAt, h.infiniteAt]

lemma encounter (h : Relabel R T e) (S : Finset ℤ) :
    Encounter R S ↔ Encounter T (e.finsetCongr S) := by
  have hi : Relabel (inside R S) (inside T (e.finsetCongr S)) e := by
    intro x y; simp only [inside, mem, h x y]
  have ha : Relabel (avoid R S) (avoid T (e.finsetCongr S)) e := by
    intro x y; simp only [avoid, mem, h x y]
  have ht (x) : Touch R S x ↔ Touch T (e.finsetCongr S) (e x) := by
    refine e.exists_congr fun y => ?_
    rw [mem, h.reach]
  have he (W : Finset ℤ) (y) : y ∈ exits R W ↔ e y ∈ exits T (e.finsetCongr W) := by
    simp only [exits, Set.mem_ofPred_eq, mem]
    refine and_congr_right fun _ => e.exists_congr fun x => ?_
    rw [mem, h]
  refine and_congr ?_ (e.finsetCongr.forall_congr fun W => ?_)
  · refine e.forall_congr fun x => ?_
    rw [mem]
    refine imp_congr_right fun _ => e.forall_congr fun y => ?_
    rw [mem, hi.reach]
  · have sub : e.finsetCongr S ⊆ e.finsetCongr W ↔ S ⊆ W := by
      simp only [Equiv.finsetCongr_apply, Finset.map_subset_map]
    rw [sub]
    refine imp_congr_right fun _ => e.exists_congr fun x => ?_
    rw [he]
    refine and_congr_right fun _ => e.exists_congr fun y => ?_
    rw [he]
    refine and_congr_right fun _ => e.exists_congr fun z => ?_
    simp only [Triple, he, ht, ha.reach]

end Relabel
end InfiniteNoodle.CKST
