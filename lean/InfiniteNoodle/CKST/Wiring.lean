import InfiniteNoodle.CKST.Boundary

/-!
# Joining components of one parity

Suppose a finite change can connect all the gaps of a prescribed parity
in a sufficiently large box, changing only edges internal to that patch
on that parity. Three distinct infinite components then give an encounter
set. If there are exactly two, joining them leaves just one. Ergodicity
and finite energy rule out both possibilities.
-/

open MeasureTheory

namespace InfiniteNoodle.CKST

def RespectsParity (R : Graph) : Prop :=
  ∀ x y, R x y → y % 2 = x % 2

lemma RespectsParity.reach {R : Graph} (h : RespectsParity R) {x y : ℤ}
    (hr : Reach R x y) : y % 2 = x % 2 := by
  induction hr with
  | refl => rfl
  | tail _ e ih => exact (h _ _ e).trans ih

/-- Only edges between vertices of S may change on the chosen parity. -/
structure Wiring (R T : Graph) (p : ℤ) (S : Finset ℤ) : Prop where
  linked : Linked T S
  outside : ∀ x y, x % 2 = p → x ∉ S → (R x y ↔ T x y)

namespace Wiring

variable {R T : Graph} {p x y : ℤ} {S : Finset ℤ}
  (h : Wiring R T p S) (hp : RespectsParity R)

include h hp

/-- A new path avoiding the patch was already present. -/
lemma old_path (hx : x % 2 = p) (hr : Reach (avoid T S) x y) : Reach R x y := by
  induction hr with
  | refl => exact .refl
  | @tail a b _ e ih =>
    exact ih.tail ((h.outside a b ((hp.reach ih).trans hx) e.2.1).mpr e.1)

/-- If two infinite components remain, at least one of them misses the
connected patch entirely, so it is a third component of the old graph. -/
lemma surviving_component [Std.Symm T] (ht : Two T p) :
    ∃ z, z % 2 = p ∧ InfiniteAt R z ∧ ∀ u ∈ S, ¬ Reach R z u := by
  obtain ⟨a, b, ha, hb, hia, hib, hab⟩ := ht
  have hex : ∃ z, z % 2 = p ∧ InfiniteAt T z ∧ ¬ Touch T S z := by
    by_cases hta : Touch T S a
    · exact ⟨b, hb, hib, fun htb => hab (h.linked.join hta htb)⟩
    · exact ⟨a, ha, hia, hta⟩
  obtain ⟨z, hz, hiz, hn⟩ := hex
  refine ⟨z, hz, ?_, ?_⟩
  · intro W
    obtain ⟨y, hy, hr⟩ := hiz W
    refine ⟨y, hy, ?_⟩
    clear hy
    induction hr with
    | refl => exact .refl
    | @tail a b hza e ih =>
      have hr : Reach R z a := ih
      exact hr.tail ((h.outside a b ((hp.reach hr).trans hz)
        (fun ha => hn ⟨a, ha, hza⟩)).mpr e)
  · intro u hu hr
    apply hn
    refine ⟨u, hu, ?_⟩
    clear hu
    induction hr with
    | refl => exact .refl
    | @tail a b hza e ih =>
      exact ih.tail ((h.outside a b ((hp.reach hza).trans hz)
        (fun ha => hn ⟨a, ha, ih⟩)).mp e)

variable [Std.Symm R] [Std.Symm T]

private lemma new_path (hx : x % 2 = p) (hr : Reach R x y) : Reach T x y := by
  induction hr with
  | refl => exact .refl
  | @tail a b hxa e ih =>
    have ha := (hp.reach hxa).trans hx
    by_cases has : a ∈ S
    · by_cases hbs : b ∈ S
      · exact ih.trans (h.linked.join ⟨a, has, .refl⟩ ⟨b, hbs, .refl⟩)
      · have hb := (hp _ _ e).trans ha
        exact ih.tail (Std.Symm.symm _ _ ((h.outside b a hb hbs).mp (Std.Symm.symm _ _ e)))
    · exact ih.tail ((h.outside a b ha has).mp e)

private lemma terminal {W : Finset ℤ} (hs : S ⊆ W)
    (hx : x ∈ S) (hx' : x % 2 = p) (hi : InfiniteAt R x) :
    ∃ y ∈ exits T W, Touch T S y ∧ Reach R x y := by
  obtain ⟨v, hv, hr⟩ := hi W
  have hex : ∃ y ∈ exits R W, Reach R x y := by
    induction hr with
    | refl => exact (hv (hs hx)).elim
    | @tail a b hxa e ih =>
      by_cases ha : a ∈ W
      · exact ⟨b, ⟨hv, a, ha, e⟩, hxa.tail e⟩
      · exact ih ha
  obtain ⟨y, ⟨hy, u, hu, e⟩, hxy⟩ := hex
  have hy' := (hp.reach hxy).trans hx'
  refine ⟨y, ⟨hy, u, hu, ?_⟩, ⟨x, hx, rev (h.new_path hp hx' hxy)⟩, hxy⟩
  exact Std.Symm.symm _ _ ((h.outside y u hy' (fun h => hy (hs h))).mp (Std.Symm.symm _ _ e))

/-- The three original components provide separated exits for every window. -/
lemma encounter {a b c : ℤ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hpa : a % 2 = p) (hpb : b % 2 = p) (hpc : c % 2 = p)
    (hia : InfiniteAt R a) (hib : InfiniteAt R b) (hic : InfiniteAt R c)
    (hab : ¬ Reach R a b) (hac : ¬ Reach R a c) (hbc : ¬ Reach R b c) :
    Encounter T S := by
  refine ⟨h.linked, fun W hs => ?_⟩
  obtain ⟨u, hu, htu, hau⟩ := h.terminal hp hs ha hpa hia
  obtain ⟨v, hv, htv, hbv⟩ := h.terminal hp hs hb hpb hib
  obtain ⟨w, hw, htw, hcw⟩ := h.terminal hp hs hc hpc hic
  have pu := (hp.reach hau).trans hpa
  have pv := (hp.reach hbv).trans hpb
  exact ⟨u, hu, v, hv, w, hw, htu, htv, htw,
    fun e => hab ((hau.trans (h.old_path hp pu e)).trans (rev hbv)),
    fun e => hac ((hau.trans (h.old_path hp pu e)).trans (rev hcw)),
    fun e => hbc ((hbv.trans (h.old_path hp pv e)).trans (rev hcw))⟩

end Wiring

/-- A typical sample admits the required rewiring for any finite list of
vertices of a single parity, with a patch containing that list. -/
def CanWire (G : NoodleSpace → Graph) (ω : NoodleSpace) : Prop :=
  ∀ p : ℤ, ∀ I : Finset ℤ, (∀ x ∈ I, x % 2 = p) →
    ∃ (η : NoodleSpace) (F : Finset Coord) (S : Finset ℤ),
      (∀ i ∉ F, η i = ω i) ∧ I ⊆ S ∧ Wiring (G ω) (G η) p S

/-- Uniqueness for the two parity classes, considered separately. -/
theorem unique_per_parity {G : NoodleSpace → Graph} (hm : MeasurableEdges G)
    (ht : Stationary G) (hsym : ∀ ω, Std.Symm (G ω)) (hd : ∀ ω, DegreeBound (G ω))
    (hpar : ∀ᵐ ω ∂noodleMeasure, RespectsParity (G ω))
    (hw : ∀ᵐ ω ∂noodleMeasure, CanWire G ω) :
    ∀ᵐ ω ∂noodleMeasure, ∀ p, ¬ Two (G ω) p := by
  refine ae_all_iff.mpr fun p => ?_
  have hi (k : ℤ) (hk : k % 2 = 0) :
      ∀ᵐ ω ∂noodleMeasure, Two (G ω) p ↔ Two (G (shift k ω)) p := by
    refine ae_of_all _ fun ω => ((ht ω k).two ?_ p).symm
    intro x; change (x + k) % 2 = x % 2; omega
  rcases zero_one (measurableSet_setOfPred.mpr (hm.two p)) hi with h | h
  · exact h
  filter_upwards [h, finite_changes h, hpar, hw, finite_changes (no_encounters hm ht hsym hd)]
    with ω hω htwo hp wire hne
  obtain ⟨a, b, ha, hb, hia, hib, hab⟩ := hω
  obtain ⟨η, F, S, hf, hs, join⟩ := wire p {a, b} (by simp [ha, hb])
  have := hsym η
  obtain ⟨c, hc, hic, hout⟩ := join.surviving_component hp (htwo η F hf)
  have := hsym ω
  have hac : ¬ Reach (G ω) a c := fun h => hout a (hs (by simp)) (rev h)
  have hbc : ¬ Reach (G ω) b c := fun h => hout b (hs (by simp)) (rev h)
  obtain ⟨ξ, F', S', hf', hs', join'⟩ := wire p {a, b, c} (by simp [ha, hb, hc])
  have := hsym ξ
  exact (hne ξ F' hf' S' (join'.encounter hp (hs' (by simp)) (hs' (by simp)) (hs' (by simp))
    ha hb hc hia hib hic hab hac hbc)).elim

end InfiniteNoodle.CKST
