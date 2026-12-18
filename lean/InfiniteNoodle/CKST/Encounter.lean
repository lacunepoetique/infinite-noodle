module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation

/-!
# Counting disjoint encounter sets

A connected patch of a graph is an encounter set if, in every finite window
containing it, three exits from its component are cut apart by deleting the
patch. This is the finite counting step of the Burton–Keane argument.

We count directly on the set of exits. Removing one exit can destroy the
three-way separation for at most one of a family of disjoint connected
patches. This avoids constructing an auxiliary planar tree.
-/

@[expose] public section
namespace InfiniteNoodle.CKST

abbrev Graph := ℤ → ℤ → Prop
abbrev Reach := @Relation.ReflTransGen ℤ

variable {R : Graph} {x y z : ℤ} {S T : Finset ℤ}

def inside (R : Graph) (S : Finset ℤ) : Graph :=
  fun x y => R x y ∧ x ∈ S ∧ y ∈ S

def avoid (R : Graph) (S : Finset ℤ) : Graph :=
  fun x y => R x y ∧ x ∉ S ∧ y ∉ S

def Linked (R : Graph) (S : Finset ℤ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Reach (inside R S) x y

def Touch (R : Graph) (S : Finset ℤ) (x : ℤ) : Prop :=
  ∃ y ∈ S, Reach R x y

def Triple (R : Graph) (S : Finset ℤ) (x y z : ℤ) : Prop :=
  Touch R S x ∧ Touch R S y ∧ Touch R S z ∧
  ¬ Reach (avoid R S) x y ∧ ¬ Reach (avoid R S) x z ∧ ¬ Reach (avoid R S) y z

def Splits (R : Graph) (S : Finset ℤ) (B : Set ℤ) : Prop :=
  ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, Triple R S x y z

def exits (R : Graph) (W : Finset ℤ) : Set ℤ :=
  {y | y ∉ W ∧ ∃ x ∈ W, R x y}

def Encounter (R : Graph) (S : Finset ℤ) : Prop :=
  Linked R S ∧ ∀ W : Finset ℤ, S ⊆ W → Splits R S (exits R W)

lemma rev [Std.Symm R] (h : Reach R x y) : Reach R y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head (Std.Symm.symm _ _ h) ih

instance [Std.Symm R] : Std.Symm (avoid R S) :=
  ⟨fun _ _ h => ⟨Std.Symm.symm _ _ h.1, h.2.2, h.2.1⟩⟩

lemma Linked.join [Std.Symm R] (hl : Linked R S)
    (hx : Touch R S x) (hy : Touch R S y) : Reach R x y := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  have hab : Reach R a b :=
    Relation.ReflTransGen.mono (r := inside R S) (fun _ _ h => h.1) _ _ (hl a ha b hb)
  exact (hxa.trans hab).trans (rev hyb)

lemma Linked.avoid_of_disjoint (hl : Linked R S) (hd : Disjoint S T) :
    Linked (avoid R T) S := by
  intro a ha b hb
  refine Relation.ReflTransGen.mono (r := inside R S) ?_ _ _ (hl a ha b hb)
  exact fun _ _ h => ⟨⟨h.1, Finset.disjoint_left.mp hd h.2.1,
    Finset.disjoint_left.mp hd h.2.2⟩, h.2⟩

/-- Stop a path the first time it enters either of two disjoint patches. -/
private lemma first_hit (hd : Disjoint S T) (h : Touch R S x) :
    Touch (avoid R T) S x ∨ Touch (avoid R S) T x := by
  obtain ⟨y, hy, hxy⟩ := h
  suffices Touch (avoid R T) S x ∨ Touch (avoid R S) T x ∨
      (Reach (avoid R (S ∪ T)) x y ∧ y ∉ S ∧ y ∉ T) by
    exact this.elim Or.inl (fun h => h.elim Or.inr (fun q => (q.2.1 hy).elim))
  clear hy
  induction hxy with
  | refl =>
    by_cases hs : x ∈ S
    · exact .inl ⟨x, hs, .refl⟩
    by_cases ht : x ∈ T
    · exact .inr (.inl ⟨x, ht, .refl⟩)
    exact .inr (.inr ⟨.refl, hs, ht⟩)
  | @tail a b _ hab ih =>
    rcases ih with h | h | ⟨ha, haS, haT⟩
    · exact .inl h
    · exact .inr (.inl h)
    have sub (U : Finset ℤ) (hu : U ⊆ S ∪ T) : Reach (avoid R U) x a :=
      Relation.ReflTransGen.mono (r := avoid R (S ∪ T))
        (fun _ _ e => ⟨e.1, fun h => e.2.1 (hu h), fun h => e.2.2 (hu h)⟩) _ _ ha
    by_cases hs : b ∈ S
    · exact .inl ⟨b, hs, (sub T Finset.subset_union_right).tail
        ⟨hab, haT, Finset.disjoint_left.mp hd hs⟩⟩
    by_cases ht : b ∈ T
    · exact .inr (.inl ⟨b, ht, (sub S Finset.subset_union_left).tail
        ⟨hab, haS, hs⟩⟩)
    exact .inr (.inr ⟨ha.tail ⟨hab, by simp [haS, haT], by simp [hs, ht]⟩, hs, ht⟩)

variable [Std.Symm R] {B : Finset ℤ} {b : ℤ}

private lemma Triple.rotate (h : Triple R S x y z) : Triple R S y z x := by
  obtain ⟨hx, hy, hz, hxy, hxz, hyz⟩ := h
  exact ⟨hy, hz, hx, hyz, fun h => hxy (rev h), fun h => hxz (rev h)⟩

private def Critical (R : Graph) (S B : Finset ℤ) (b : ℤ) : Prop :=
  Splits R S B ∧ ¬ Splits R S (B.erase b : Finset ℤ)

private lemma Critical.witness (h : Critical R S B b) :
    ∃ x ∈ B, ∃ y ∈ B, Triple R S b x y := by
  obtain ⟨⟨u, hu, v, hv, w, hw, huv⟩, he⟩ := h
  by_cases hub : u = b
  · subst u; exact ⟨v, hv, w, hw, huv⟩
  by_cases hvb : v = b
  · subst v; exact ⟨w, hw, u, hu, huv.rotate⟩
  by_cases hwb : w = b
  · subst w; exact ⟨u, hu, v, hv, huv.rotate.rotate⟩
  exact (he ⟨u, Finset.mem_erase.mpr ⟨hub, hu⟩, v, Finset.mem_erase.mpr ⟨hvb, hv⟩,
    w, Finset.mem_erase.mpr ⟨hwb, hw⟩, huv⟩).elim

/-- If removing b destroys a split, no other exit can replace b. -/
private lemma Critical.isolated (h : Critical R S B b) (hx : x ∈ B) (hne : x ≠ b) :
    ¬ Reach (avoid R S) b x := by
  intro hbx
  obtain ⟨u, hu, v, hv, hb, htu, htv, hbu, hbv, huv⟩ := h.witness
  have htu' : u ≠ b := by rintro rfl; exact hbu .refl
  have htv' : v ≠ b := by rintro rfl; exact hbv .refl
  obtain ⟨a, ha, hba⟩ := hb
  have hxb : Reach R x b :=
    Relation.ReflTransGen.mono (r := avoid R S) (fun _ _ e => e.1) _ _ (rev hbx)
  exact h.2 ⟨x, Finset.mem_erase.mpr ⟨hne, hx⟩, u, Finset.mem_erase.mpr ⟨htu', hu⟩,
    v, Finset.mem_erase.mpr ⟨htv', hv⟩, ⟨a, ha, hxb.trans hba⟩, htu, htv,
    fun h => hbu (hbx.trans h), fun h => hbv (hbx.trans h), huv⟩

private lemma not_both_critical (hd : Disjoint S T) (hs : Linked R S) (ht : Linked R T)
    (cs : Critical R S B b) (ct : Critical R T B b) (h : Touch (avoid R T) S b) :
    False := by
  have aux {x} (hx : x ∈ B) (htx : Touch R S x) (hbx : ¬ Reach (avoid R S) b x) :
      Touch (avoid R S) T x := by
    refine (first_hit hd htx).resolve_left fun h' => ?_
    exact ct.isolated hx (by rintro rfl; exact hbx .refl) ((hs.avoid_of_disjoint hd).join h h')
  obtain ⟨u, hu, v, hv, _, htu, htv, hbu, hbv, huv⟩ := cs.witness
  exact huv ((ht.avoid_of_disjoint hd.symm).join (aux hu htu hbu) (aux hv htv hbv))

/-- The number of disjoint connected patches separating triples of terminals
is bounded by the number of terminals. -/
theorem count_splits {ι : Type*} (P : ι → Finset ℤ) (I : Finset ι) (B : Finset ℤ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (P i) (P j))
    (hl : ∀ i ∈ I, Linked R (P i)) (hs : ∀ i ∈ I, Splits R (P i) B) :
    I.card ≤ B.card := by
  classical
  induction B using Finset.induction_on generalizing I with
  | empty =>
    have he : I = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨x, hx, _⟩ := hs i hi
      exact Finset.notMem_empty x hx
    simp [he]
  | @insert b B hb ih =>
    let survives := fun i => Splits R (P i) B
    have hsurv : (I.filter survives).card ≤ B.card := by
      apply ih
      · exact fun i hi j hj => hd i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
      · exact fun i hi => hl i (Finset.mem_filter.mp hi).1
      · exact fun _ hi => (Finset.mem_filter.mp hi).2
    have hcrit (i) (hi : i ∈ I.filter (fun i => ¬ survives i)) :
        i ∈ I ∧ Critical R (P i) (insert b B) b := by
      obtain ⟨hi, hno⟩ := Finset.mem_filter.mp hi
      exact ⟨hi, hs i hi, by rw [Finset.erase_insert hb]; exact hno⟩
    have hlost : (I.filter (fun i => ¬ survives i)).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro i hi j hj
      obtain ⟨hi, ci⟩ := hcrit i hi
      obtain ⟨hj, cj⟩ := hcrit j hj
      by_contra hij
      have d := hd i hi j hj hij
      obtain ⟨_, _, _, _, hbi, _⟩ := ci.witness
      rcases first_hit d hbi with h | h
      · exact not_both_critical d (hl i hi) (hl j hj) ci cj h
      · exact not_both_critical d.symm (hl j hj) (hl i hi) cj ci h
    rw [Finset.card_insert_of_notMem hb, ← Finset.card_filter_add_card_filter_not
      (s := I) survives]
    exact Nat.add_le_add hsurv hlost

end InfiniteNoodle.CKST
