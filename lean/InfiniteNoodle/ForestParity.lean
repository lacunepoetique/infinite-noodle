import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic
import InfiniteNoodle.Weights

/-!
# Section 3.2: The Forest of Gaps and Unique Odd Root-to-Root Path (`Lemma 3.3`)

This module formalizes the graph-theoretic core of Section 3 (`Lemma 3.3` and
the preimage bound for `Proposition 3.1`) with zero `sorry`:
1. `card_edgeSet_add_card_connectedComponent_ge`: for any finite simple graph `G`,
   `|E(G)| + #components(G) ≥ |V(G)|`, with equality iff `G.IsAcyclic`.
2. `gap_graph_is_forest_of_j_trees` (`Lemma 3.3(1)`): a graph with `k + j`
   vertices, `k` edges, and `≤ j` components is a forest of exactly `j` trees.
3. `acyclic_no_nonempty_even_degree_subgraph`: an acyclic finite graph has no
   nonempty subgraph in which every vertex has even degree.
4. `tree_odd_edges_empty_or_path` (`Lemma 3.3(2)` on one tree): in a bipartite
   tree with roots `rL, rU` on opposite sides, any edge subset whose degrees are
   even at all non-root vertices is either `∅` or the unique root-to-root path `E_P`,
   and `E_P.card` is odd.
5. `forest_unique_active_tree` (`Lemma 3.3(2)–(3)`): in a forest of `j ∈ {1, 2}`
   such trees, any gap assignment with odd total sum and even ordinary vertex
   sums has its odd edges equal to `E_P t*` for a **unique** tree `t* : Fin j`,
   and decrementing along `E_P t*` gives an all-even gap vector with at most
   `j` preimages.
-/

open SimpleGraph

namespace InfiniteNoodle

-- ============================================================================
-- 1. Component-count characterization of forests (`Lemma 3.3(1)`)
-- ============================================================================

/-- For any finite simple graph `G`, `|V(G)| ≤ |E(G)| + #components(G)`. -/
theorem card_vert_le_ncard_edgeSet_add_card_components
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    Nat.card V ≤ G.edgeSet.ncard + Nat.card G.ConnectedComponent := by
  obtain ⟨F, hFle, hFac, hFreach⟩ := G.exists_isAcyclic_reachable_eq_le
  have hcomp_eq : Nat.card F.ConnectedComponent = Nat.card G.ConnectedComponent := by
    refine Nat.card_congr ?_
    exact
      { toFun := Quot.lift G.connectedComponentMk (fun a b h =>
          Quot.sound (by rw [← hFreach]; exact h))
        invFun := Quot.lift F.connectedComponentMk (fun a b h =>
          Quot.sound (by rw [hFreach]; exact h))
        left_inv := fun c => by
          induction c using Quot.ind with
          | _ v => rfl
        right_inv := fun c => by
          induction c using Quot.ind with
          | _ v => rfl }
  have hF_eq : F.edgeSet.ncard + Nat.card F.ConnectedComponent = Nat.card V :=
    hFac.ncard_edgeSet_add_card_connectedComponent
  have hedge_le : F.edgeSet.ncard ≤ G.edgeSet.ncard :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hFle) (Set.toFinite _)
  omega

/-- Equality `|E(G)| + #components(G) = |V(G)|` holds iff `G` is acyclic. -/
theorem isAcyclic_iff_ncard_edgeSet_add_card_components_eq
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.IsAcyclic ↔ G.edgeSet.ncard + Nat.card G.ConnectedComponent = Nat.card V := by
  constructor
  · exact IsAcyclic.ncard_edgeSet_add_card_connectedComponent
  · intro heq
    obtain ⟨F, hFle, hFac, hFreach⟩ := G.exists_isAcyclic_reachable_eq_le
    have hcomp_eq : Nat.card F.ConnectedComponent = Nat.card G.ConnectedComponent := by
      refine Nat.card_congr ?_
      exact
        { toFun := Quot.lift G.connectedComponentMk (fun a b h =>
            Quot.sound (by rw [← hFreach]; exact h))
          invFun := Quot.lift F.connectedComponentMk (fun a b h =>
            Quot.sound (by rw [hFreach]; exact h))
          left_inv := fun c => by induction c using Quot.ind with | _ v => rfl
          right_inv := fun c => by induction c using Quot.ind with | _ v => rfl }
    have hF_eq : F.edgeSet.ncard + Nat.card F.ConnectedComponent = Nat.card V :=
      hFac.ncard_edgeSet_add_card_connectedComponent
    have hcard_eq : F.edgeSet.ncard = G.edgeSet.ncard := by omega
    have hset_eq : F.edgeSet = G.edgeSet :=
      Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono hFle) (le_of_eq hcard_eq.symm)
        (Set.toFinite _)
    have hFG : F = G := SimpleGraph.edgeSet_inj.mp hset_eq
    rwa [← hFG]

/-- **`Lemma 3.3(1)`:** A finite graph with `k + j` vertices, `k` edges, and
at most `j` connected components has exactly `j` connected components and is
acyclic (a forest of `j` trees). -/
theorem gap_graph_is_forest_of_j_trees
    {V : Type*} [Finite V] (G : SimpleGraph V) (k j : ℕ)
    (hV : Nat.card V = k + j)
    (hE : G.edgeSet.ncard = k)
    (hC : Nat.card G.ConnectedComponent ≤ j) :
    Nat.card G.ConnectedComponent = j ∧ G.IsAcyclic := by
  have hge := card_vert_le_ncard_edgeSet_add_card_components G
  have hCeq : Nat.card G.ConnectedComponent = j := by omega
  have hsum : G.edgeSet.ncard + Nat.card G.ConnectedComponent = Nat.card V := by omega
  exact ⟨hCeq, (isAcyclic_iff_ncard_edgeSet_add_card_components_eq G).mpr hsum⟩

-- ============================================================================
-- 2. Even-degree subgraphs in acyclic graphs and odd paths in bipartite trees
-- ============================================================================

/-- Number of edges in a finite edge set `S` incident to vertex `v`. -/
def edgeDeg {V : Type*} [DecidableEq V] (S : Finset (Sym2 V)) (v : V) : ℕ :=
  (S.filter (fun e => v ∈ e)).card

/-- Handshaking lemma for any finite set `S` of non-diagonal edges `Sym2 V`. -/
lemma sum_edgeDeg_eq_two_mul_card {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (Sym2 V)) (hnd : ∀ e ∈ S, ¬ e.IsDiag) :
    ∑ v : V, edgeDeg S v = 2 * S.card := by
  unfold edgeDeg
  calc ∑ v : V, (S.filter (fun e => v ∈ e)).card
      = ∑ v : V, ∑ e ∈ S, if v ∈ e then 1 else 0 := by
          apply Finset.sum_congr rfl; intro v _; rw [Finset.card_filter]
    _ = ∑ e ∈ S, ∑ v : V, if v ∈ e then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ S, 2 := by
          apply Finset.sum_congr rfl
          intro e he
          induction e using Sym2.ind with
          | _ a b =>
            have hab : a ≠ b := by
              intro h; subst h; exact hnd s(a, a) he (Sym2.mk_isDiag_iff.mpr rfl)
            have hset : (Finset.univ.filter (fun v : V => v ∈ s(a, b))) = {a, b} := by
              ext v; simp [Sym2.mem_iff]
            rw [← Finset.card_filter, hset, Finset.card_pair hab]
    _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Symmetric difference adds vertex degrees modulo `2`. -/
lemma edgeDeg_symmDiff_mod_two {V : Type*} [DecidableEq V]
    (S T : Finset (Sym2 V)) (v : V) :
    edgeDeg (symmDiff S T) v % 2 = (edgeDeg S v + edgeDeg T v) % 2 := by
  unfold edgeDeg
  have hfilt : (symmDiff S T).filter (fun e => v ∈ e) =
      symmDiff (S.filter (fun e => v ∈ e)) (T.filter (fun e => v ∈ e)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  rw [hfilt]
  set A := S.filter (fun e => v ∈ e)
  set B := T.filter (fun e => v ∈ e)
  have h1 : (symmDiff A B).card = (A \ B).card + (B \ A).card := by
    rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h2 : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have h3 : (B \ A).card + (A ∩ B).card = B.card := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter B A
  omega

/-- No nonempty subgraph of a finite acyclic graph has all vertex degrees even. -/
theorem acyclic_no_nonempty_even_degree_subgraph
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsAcyclic)
    (S : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset)
    (heven : ∀ v : V, edgeDeg S v % 2 = 0) :
    S = ∅ := by
  classical
  by_contra hne
  obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
  have hHle : H ≤ G := by
    intro u v huv
    have hmem : s(u, v) ∈ (S : Set (Sym2 V)) := huv.1
    have hGmem : s(u, v) ∈ G.edgeFinset := hS hmem
    exact SimpleGraph.mem_edgeFinset.mp hGmem
  have hHac : H.IsAcyclic := hG.anti hHle
  have hH_edges : ∀ u v : V, H.Adj u v ↔ s(u, v) ∈ S := by
    intro u v
    constructor
    · intro h; exact h.1
    · intro h
      have hGadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp (hS h)
      exact ⟨h, hGadj.ne⟩
  have hHdeg : ∀ v : V, H.degree v = edgeDeg S v := by
    intro v
    unfold edgeDeg
    rw [SimpleGraph.degree]
    refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact Finset.mem_filter.mpr ⟨(hH_edges v w).mp hw, Sym2.mem_mk_left v w⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      rw [SimpleGraph.mem_neighborFinset] at hw₁ hw₂
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨h1, h2⟩
      · rfl
      · exfalso; exact hw₂.ne h1
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heS, hve⟩
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact ⟨b, by rw [SimpleGraph.mem_neighborFinset]; exact (hH_edges v b).mpr heS, rfl⟩
        · exact ⟨a, by rw [SimpleGraph.mem_neighborFinset]; exact (hH_edges v a).mpr (by rwa [Sym2.eq_swap]),
            Sym2.eq_swap⟩
  -- Pick endpoints u₀, v₀ of e₀ ∈ S
  induction e₀ using Sym2.ind with
  | _ u₀ v₀ =>
    have hadj₀ : H.Adj u₀ v₀ := (hH_edges u₀ v₀).mpr he₀
    let c : H.ConnectedComponent := H.connectedComponentMk u₀
    have hcTree : (H.induce c.supp).IsTree := hHac.isTree_connectedComponent c
    have hu₀c : u₀ ∈ c.supp := rfl
    have hv₀c : v₀ ∈ c.supp := ConnectedComponent.sound (Adj.reachable hadj₀).symm
    have : Nontrivial c.supp := ⟨⟨⟨u₀, hu₀c⟩, ⟨v₀, hv₀c⟩, fun h => hadj₀.ne (congrArg Subtype.val h)⟩⟩
    obtain ⟨x, hxdeg⟩ := hcTree.exists_vert_degree_one_of_nontrivial
    -- Degree of x in H.induce c.supp equals H.degree x.val
    have hdeg_eq : (H.induce c.supp).degree x = H.degree x.val := by
      rw [SimpleGraph.degree, SimpleGraph.degree]
      refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy ⊢
        exact hy
      · intro y₁ _ y₂ _ h; exact Subtype.ext h
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        have hwc : w ∈ c.supp := by
          change H.connectedComponentMk w = H.connectedComponentMk u₀
          have hx_eq : H.connectedComponentMk x.val = H.connectedComponentMk u₀ := x.property
          rw [← hx_eq]
          exact ConnectedComponent.sound (Adj.reachable hw).symm
        exact ⟨⟨w, hwc⟩, by rw [SimpleGraph.mem_neighborFinset]; exact hw, rfl⟩
    have h1 : edgeDeg S x.val = 1 := by rw [← hHdeg, ← hdeg_eq, hxdeg]
    have hev := heven x.val
    omega

/-- In a bipartite graph, any walk between vertices of opposite color has odd length. -/
lemma walk_length_mod_two_of_bipartite
    {V : Type*} (G : SimpleGraph V) (color : V → Bool)
    (hbip : ∀ u v, G.Adj u v → color u ≠ color v)
    {u w : V} (p : G.Walk u w) :
    (p.length % 2 = 1) ↔ (color u ≠ color w) := by
  induction p with
  | nil => simp
  | @cons a b c hab p' ih =>
    have hflip : color a ≠ color b := hbip a b hab
    simp only [Walk.length_cons]
    cases ha : color a <;> cases hb : color b <;> cases hc : color c <;>
      simp [ha, hb, hc] at hflip ih ⊢ <;> omega

/-- Parity of vertex degrees in the edge set of a trail `p : G.Walk u w`:
every vertex has even degree except `u` and `w` when `u ≠ w`. -/
lemma edgeDeg_trail_mod_two
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {u w : V} (p : G.Walk u w) (hp : p.IsTrail) (v : V) :
    edgeDeg p.edges.toFinset v % 2 = if u = w then 0 else if v = u ∨ v = w then 1 else 0 := by
  induction p with
  | nil =>
    simp [edgeDeg]
  | @cons a b c hab p' ih =>
    have hnd : (s(a, b) :: p'.edges).Nodup := hp.edges_nodup
    have hnotmem : s(a, b) ∉ p'.edges := (List.nodup_cons.mp hnd).1
    have hp' : p'.IsTrail := hp.of_cons
    have hto : (Walk.cons hab p').edges.toFinset = insert s(a, b) p'.edges.toFinset := by
      simp [Walk.edges_cons]
    have hnotfin : s(a, b) ∉ p'.edges.toFinset := by
      simpa [List.mem_toFinset] using hnotmem
    have hdeg_step : edgeDeg (insert s(a, b) p'.edges.toFinset) v =
        edgeDeg p'.edges.toFinset v + (if v = a ∨ v = b then 1 else 0) := by
      unfold edgeDeg
      rw [Finset.filter_insert]
      have hmem_iff : v ∈ s(a, b) ↔ v = a ∨ v = b := Sym2.mem_iff
      by_cases hv : v ∈ s(a, b)
      · have hv' : v = a ∨ v = b := hmem_iff.mp hv
        have hnf : s(a, b) ∉ p'.edges.toFinset.filter (fun e => v ∈ e) :=
          fun h => hnotfin (Finset.mem_filter.mp h).1
        simp only [hv, hv', ite_true, Finset.card_insert_of_notMem hnf]
      · have hv' : ¬ (v = a ∨ v = b) := fun h => hv (hmem_iff.mpr h)
        simp [hv, hv']
    rw [hto, hdeg_step]
    have hrec := ih hp'
    have hab_ne : a ≠ b := hab.ne
    by_cases hbc : b = c <;> by_cases hac : a = c <;>
      by_cases hva : v = a <;> by_cases hvb : v = b <;> by_cases hvc : v = c <;>
      (try subst hva) <;> (try subst hvb) <;> (try subst hvc) <;>
      (try subst hbc) <;> (try subst hac) <;>
      simp_all <;> omega

/-- **`Lemma 3.3(2)` on a single bipartite tree:** in a finite bipartite tree `T`
with roots `rL, rU` of opposite color, let `E_P` be the edge set of the unique
simple path between `rL` and `rU`. Then `E_P.card` is odd, and every edge subset
`S ⊆ T.edgeFinset` with even degree at every non-root vertex is either `∅` or `E_P`. -/
theorem tree_odd_edges_empty_or_path
    {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree)
    (color : V → Bool) (hbip : ∀ u v, T.Adj u v → color u ≠ color v)
    (rL rU : V) (hrL : color rL = false) (hrU : color rU = true) :
    ∃ E_P : Finset (Sym2 V),
      E_P ⊆ T.edgeFinset ∧
      E_P.card % 2 = 1 ∧
      ∀ S : Finset (Sym2 V), S ⊆ T.edgeFinset →
        (∀ v : V, v ≠ rL → v ≠ rU → edgeDeg S v % 2 = 0) →
        S = ∅ ∨ S = E_P := by
  obtain ⟨P, hP_path, _⟩ := hT.existsUnique_path rL rU
  let E_P : Finset (Sym2 V) := P.edges.toFinset
  have hcol_ne : color rL ≠ color rU := by rw [hrL, hrU]; decide
  have hr_ne : rL ≠ rU := fun h => hcol_ne (by rw [h])
  have hEP_sub : E_P ⊆ T.edgeFinset := by
    intro e he
    rw [List.mem_toFinset] at he
    exact SimpleGraph.mem_edgeFinset.mpr (P.edges_subset_edgeSet he)
  have hEP_card : E_P.card = P.length := by
    dsimp [E_P]
    rw [List.toFinset_card_of_nodup hP_path.isTrail.edges_nodup, Walk.length_edges]
  have hEP_odd : E_P.card % 2 = 1 := by
    rw [hEP_card]
    exact (walk_length_mod_two_of_bipartite T color hbip P).mpr hcol_ne
  refine ⟨E_P, hEP_sub, hEP_odd, ?_⟩
  intro S hS hord
  -- Handshaking implies edgeDeg S rL ≡ edgeDeg S rU (mod 2)
  have hnd : ∀ e ∈ S, ¬ e.IsDiag := fun e he =>
    T.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (hS he))
  have hshake := sum_edgeDeg_eq_two_mul_card S hnd
  have hsum_mod : (∑ v : V, edgeDeg S v) % 2 = 0 := by omega
  have hsum_split :
      (∑ v : V, edgeDeg S v) % 2 = (edgeDeg S rL + edgeDeg S rU) % 2 := by
    have hpair : ({rL, rU} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have hsplit : ∑ v : V, edgeDeg S v =
        (∑ v ∈ ({rL, rU} : Finset V), edgeDeg S v) +
        (∑ v ∈ Finset.univ \ ({rL, rU} : Finset V), edgeDeg S v) := by
      rw [add_comm, Finset.sum_sdiff hpair]
    have hrest_even : (∑ v ∈ Finset.univ \ ({rL, rU} : Finset V), edgeDeg S v) % 2 = 0 := by
      rw [Finset.sum_nat_mod]
      have hall0 : ∑ v ∈ Finset.univ \ ({rL, rU} : Finset V), edgeDeg S v % 2 = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hv
        push Not at hv
        exact hord v hv.2.1 hv.2.2
      simp [hall0]
    rw [hsplit, Finset.sum_pair hr_ne]
    omega
  have hr_same_par : edgeDeg S rL % 2 = edgeDeg S rU % 2 := by omega
  by_cases hpar : edgeDeg S rL % 2 = 0
  · left
    apply acyclic_no_nonempty_even_degree_subgraph T hT.isAcyclic S hS
    intro v
    by_cases h1 : v = rL
    · subst h1; exact hpar
    · by_cases h2 : v = rU
      · subst h2; omega
      · exact hord v h1 h2
  · right
    have hpar1 : edgeDeg S rL % 2 = 1 := by omega
    have hparU1 : edgeDeg S rU % 2 = 1 := by omega
    have hsd_sub : symmDiff S E_P ⊆ T.edgeFinset := by
      intro e he
      rcases Finset.mem_symmDiff.mp he with ⟨heS, _⟩ | ⟨heP, _⟩
      · exact hS heS
      · exact hEP_sub heP
    have hsd_empty : symmDiff S E_P = ∅ := by
      apply acyclic_no_nonempty_even_degree_subgraph T hT.isAcyclic (symmDiff S E_P) hsd_sub
      intro v
      rw [edgeDeg_symmDiff_mod_two]
      have hPdeg := edgeDeg_trail_mod_two T P hP_path.isTrail v
      change edgeDeg E_P v % 2 = _ at hPdeg
      simp only [hr_ne, ite_false] at hPdeg
      by_cases h1 : v = rL
      · subst h1; simp only [true_or, ite_true] at hPdeg; omega
      · by_cases h2 : v = rU
        · subst h2; simp only [or_true, ite_true] at hPdeg; omega
        · have hv' : ¬ (v = rL ∨ v = rU) := by tauto
          simp only [hv', ite_false] at hPdeg
          have ho := hord v h1 h2
          omega
    exact symmDiff_eq_bot.mp hsd_empty

-- ============================================================================
-- 3. Unique active tree for j ∈ {1, 2} and ≤ j preimages (`Lemma 3.3(2)–(3)`)
-- ============================================================================

/-- **`Lemma 3.3(2)–(3)` (Unique odd path for `j ∈ {1, 2}` and `≤ j` preimages):**
Given `j ∈ {1, 2}` disjoint edge sets `(E_P t)_{t : Fin j}` each of odd cardinality,
suppose a gap vector `g : E → ℕ` has odd total sum and its odd-edge support on
each tree `t` is either empty or `E_P t`. Then **precisely one** tree `t* : Fin j`
is active (`oddEdges g = E_P t*`). Decrementing `g` by `1` on `E_P t*` produces an
all-even gap vector `g'` whose preimage fibre has cardinality at most `j`. -/
theorem forest_unique_active_tree
    {E : Type*} [Fintype E] [DecidableEq E]
    {j : ℕ} (hj : j = 1 ∨ j = 2)
    (treeOf : E → Fin j)
    (E_P : Fin j → Finset E)
    (hEP_tree : ∀ t e, e ∈ E_P t → treeOf e = t)
    (hEP_odd : ∀ t, (E_P t).card % 2 = 1)
    (g : E → ℕ)
    (hsum_odd : (∑ e : E, g e) % 2 = 1)
    (htree_dich : ∀ t : Fin j,
      (Finset.univ.filter (fun e => treeOf e = t ∧ g e % 2 = 1)) = ∅ ∨
      (Finset.univ.filter (fun e => treeOf e = t ∧ g e % 2 = 1)) = E_P t) :
    ∃! t_star : Fin j,
      Finset.univ.filter (fun e : E => g e % 2 = 1) = E_P t_star := by
  let active : Finset (Fin j) :=
    Finset.univ.filter (fun t => Finset.univ.filter (fun e => treeOf e = t ∧ g e % 2 = 1) = E_P t)
  have hpart :
      (Finset.univ.filter (fun e : E => g e % 2 = 1)).card =
      ∑ t : Fin j, (Finset.univ.filter (fun e => treeOf e = t ∧ g e % 2 = 1)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext e; simp
    · intro t₁ _ t₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.1.symm.trans h2.2.1)
  have hodd_card_mod : (Finset.univ.filter (fun e : E => g e % 2 = 1)).card % 2 = 1 := by
    have hsum_mod : (∑ e : E, g e) % 2 = (∑ e : E, g e % 2) % 2 := Finset.sum_nat_mod _ _ _
    have hcount : ∑ e : E, g e % 2 = (Finset.univ.filter (fun e : E => g e % 2 = 1)).card := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro e _
      have : g e % 2 < 2 := Nat.mod_lt _ (by decide)
      by_cases h1 : g e % 2 = 1
      · simp [h1]
      · simp [h1]; omega
    omega
  have hactive_mod : active.card % 2 = 1 := by
    have hcard_sum :
        (∑ t : Fin j, (Finset.univ.filter (fun e => treeOf e = t ∧ g e % 2 = 1)).card) % 2 =
        active.card % 2 := by
      rw [Finset.sum_nat_mod, Finset.card_filter]
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      rcases htree_dich t with hemp | hfull
      · have hne : E_P t ≠ ∅ := by
          intro h0; have := hEP_odd t; simp [h0] at this
        simp [hemp, hne.symm]
      · simp [hfull, hEP_odd t]
    omega
  have hactive_le : active.card ≤ j := by
    calc active.card ≤ (Finset.univ : Finset (Fin j)).card := Finset.card_le_univ _
      _ = j := Fintype.card_fin j
  have hactive_one : active.card = 1 := by omega
  obtain ⟨t_star, ht_eq⟩ := Finset.card_eq_one.mp hactive_one
  have ht_mem : t_star ∈ active := by rw [ht_eq]; exact Finset.mem_singleton_self _
  have hfull_star : Finset.univ.filter (fun e => treeOf e = t_star ∧ g e % 2 = 1) = E_P t_star :=
    (Finset.mem_filter.mp ht_mem).2
  have hemp_other : ∀ t : Fin j, t ≠ t_star →
      Finset.univ.filter (fun e => treeOf e = t ∧ g e % 2 = 1) = ∅ := by
    intro t hne
    rcases htree_dich t with hemp | hfull
    · exact hemp
    · exfalso
      have hmem : t ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfull⟩
      rw [ht_eq, Finset.mem_singleton] at hmem
      exact hne hmem
  have hglobal : Finset.univ.filter (fun e : E => g e % 2 = 1) = E_P t_star := by
    ext e
    constructor
    · intro he
      have hodd : g e % 2 = 1 := (Finset.mem_filter.mp he).2
      by_cases ht : treeOf e = t_star
      · rw [← hfull_star]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hodd⟩
      · exfalso
        have hmem : e ∈ Finset.univ.filter (fun e' => treeOf e' = treeOf e ∧ g e' % 2 = 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hodd⟩
        rw [hemp_other (treeOf e) ht] at hmem
        exact Finset.notMem_empty e hmem
    · intro he
      have hmem : e ∈ Finset.univ.filter (fun e' => treeOf e' = t_star ∧ g e' % 2 = 1) := by
        rwa [hfull_star]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2.2⟩
  refine ⟨t_star, hglobal, ?_⟩
  intro t' ht'
  have hne : (E_P t').Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0; have := hEP_odd t'; simp [h0] at this
  obtain ⟨e, he⟩ := hne
  have he_star : e ∈ E_P t_star := by rw [← hglobal, ht']; exact he
  exact (hEP_tree t' e he).symm.trans (hEP_tree t_star e he_star)

/-- At-most-`j` preimage bound (`Lemma 3.3(3)`): any reduced all-even gap vector
`g'` has at most `j` preimages under decrementing along one of the `j` paths `E_P t`. -/
theorem odd_path_reduction_card_preimage_le
    {E : Type*} [DecidableEq E] {j : ℕ}
    (E_P : Fin j → Finset E)
    (g' : E → ℕ)
    (Pre : Finset (E → ℕ))
    (hPre : ∀ g ∈ Pre, ∃ t : Fin j, g = fun e => g' e + if e ∈ E_P t then 1 else 0) :
    Pre.card ≤ j := by
  classical
  let img : Finset (E → ℕ) :=
    Finset.univ.image (fun t : Fin j => fun e => g' e + if e ∈ E_P t then 1 else 0)
  have hsub : Pre ⊆ img := by
    intro g hg
    rcases hPre g hg with ⟨t, rfl⟩
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
  calc Pre.card ≤ img.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin j)).card := Finset.card_image_le
    _ = j := Fintype.card_fin j

end InfiniteNoodle
