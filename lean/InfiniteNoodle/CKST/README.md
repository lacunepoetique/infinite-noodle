# Uniqueness via the graph on gaps

[`ckst_theorem_1`](../CKST.lean) proves the dichotomy in [Curien, Kozma,
Sidoravicius and Tournier, Theorem 1](https://www.numdam.org/item/10.4171/aihpd/70.pdf#page=2).
The paper studies the regions between paths in §3 and reconnects path
tails in §4. This variant of the Burton–Keane argument uses a finite edit
that merges **faces**. It works even when exactly two infinite paths are
present. The proof is independent of the later parity comparison between
the even and odd noodle models.

## Counting infinite paths

The sample in [InfiniteSpace.lean](../InfiniteSpace.lean) assigns an
independent fair sign to each site and layer. The two recurrent walks
give the upper and lower noncrossing matchings by pairing parentheses.
In [Faces.lean](Faces.lean) the site graph joins each integer to both
of its matching partners. Parallel edges give the same adjacency relation
as a single edge, which preserves the connected components.

[Paths.lean](Paths.lean) defines `npaths` as the number of distinct
infinite site components, allowing infinity. At least $n$ such components
exist exactly when there are $n$ sites in infinite components with no two
connected. This is a countable union of measurable events, and translating
the witnesses preserves the count. By ergodicity each possible value of
`npaths` has probability zero or one. There are only countably many values,
so one of them has probability one (`npaths_ae_constant`).

## From paths to faces

In the second graph, $x$ denotes the gap just before site $x$. Each matched
pair $x,y$ in either layer gives two undirected gap edges

$$
\{x,y+1\},\qquad \{x+1,y\}.
$$

A face means a connected component of the gap graph. Each gap has at most
four neighbors. Matched sites have opposite parity, since all the sites
strictly between them are paired with each other. Thus every face has a
single parity.

[Separation.lean](Separation.lean) proves that an infinite site component
borders an infinite face of each parity. For a fixed parity, send every
site $x$ to the one gap of that parity among $x,x+1$. Adjacent sites map
to adjacent gaps, and each gap has at most two preimages.

Now fix a site component $C$. Color gap $x$ by the parity of the number of
sites of $C$ between gaps $0$ and $x$. Each gap edge spans either the
interior of a matching arc or the same interval including both endpoints.
Noncrossing makes either set closed under that layer's matching. The sites
of $C$ in it therefore come in pairs. Color is constant along every face.
It changes across a site precisely when that site belongs to $C$.

If $C$ is infinite, its two incident infinite faces have different colors.
At a site of any other infinite component the two incident infinite faces
have equal colors. Consequently **uniqueness of the infinite face in each
parity suffices**.

## A finite bound on branching

[Encounter.lean](Encounter.lean) calls a finite connected set $S$ an
encounter set if the following holds for every finite window $W$ containing
$S$. There are three vertices outside $W$ adjacent to $W$, all connected
to $S$, which become pairwise disconnected on deleting $S$. Call the
outside neighbors of $W$ its exits.

For a fixed finite set $B$ of terminals, at most $|B|$ disjoint connected
sets can each separate a triple of terminals in this sense. To see this,
remove one terminal $b$. If a set $S$ loses its last separated triple,
then $b$ was in such a triple and is isolated from every other terminal
after deletion of $S$. Otherwise a terminal reachable from $b$ could
replace it in the triple.

Suppose two disjoint connected sets $S,T$ both lose their last triple.
Following a path from $b$ to either set, suppose we first meet $S$.
No other terminal can reach $S$ while avoiding $T$, since then it could
reach $b$ through $S$ while avoiding $T$. In particular the other two
terminals of the triple for $S$ must each meet $T$ before reaching $S$.
They can then reach each other through $T$ while avoiding $S$, a
contradiction. Removing each terminal therefore costs at most one set.
Induction proves the bound.

[Boundary.lean](Boundary.lean) applies the bound with $B$ the exits.
Pack $n$ disjoint translates of a fixed patch into an interval of length
$dn$, with $d$ fixed. Let $p$ be the probability that the patch is an
encounter set and $q_r$ the probability that gap $0$ has an edge longer
than $r$. Short exits land within $r$ places of either end of the interval.
Each vertex with a long edge accounts for at most four further exits.
Taking expectations using stationarity gives

$$
np \le 2r + 4dn q_r.
$$

For fixed $r$, let $n$ grow. Then let $r$ grow. Finite degree implies
$q_r \to 0$, so $p=0$. There are only countably many finite patches.
Almost surely none is an encounter set.

## Joining faces by changing finitely many signs

[Stationarity.lean](Stationarity.lean) supplies two facts. First, events
invariant under even translations have probability zero or one, by
approximating them by finite cylinder events and translating the supports
apart. Second, for any given probability-one event, almost surely every
finite change of the signs stays in that event. This follows by intersecting
over the countably many finite sign flips, each of which preserves the law.
[GraphEvents.lean](GraphEvents.lean) verifies measurability using finite
walks and finite windows.

Fix a parity and finitely many gaps of that parity. In the upper matching
take an arc enclosing them with room to spare. Both the entire arc and its
interior are Dyck blocks. Choose the one whose left endpoint has the chosen
parity. [Modification.lean](Modification.lean) replaces it by adjacent
pairs `()()…()`. The upper matches outside the block stay fixed because
deleting the old or the new block gives the same compressed word. The
lower layer stays fixed. All gaps of the chosen parity from the left to the
right boundary of the block now form a connected patch $S$. On this parity
only edges internal to $S$ can have changed.

For example, consider the even gaps around sites $0$ through $5$. The
upper block `(()())` pairs sites $0$ and $5$, $1$ and $2$, and $3$ and $4$.
It gives the even gap edge $0$–$6$ and loops at $2$ and $4$. Replacing it
by `()()()` gives the chain $0$–$2$–$4$–$6$.

[Wiring.lean](Wiring.lean) now rules out two or more infinite faces of that
parity. If this event has positive probability, it holds almost surely by
ergodicity. Choose a sample for which it persists under every finite edit,
as does the absence of encounter sets.

1. Join representatives of two infinite faces. At least two infinite faces
   remain, so one misses the connected patch. All its edges to and from
   the exterior are unchanged. It was a third infinite face in the original
   sample.
2. Starting again from the original sample, join representatives of all
   three faces. In every finite window containing the new patch, take an
   exit along each original face. Each exit remains connected to the patch.
   A connection between two exits avoiding the patch would already have
   existed before the edit. The patch is therefore an encounter set, a
   contradiction.

Thus each parity has at most one infinite face almost surely. By the
separation argument the site graph has at most one infinite component.
The almost sure constant from the first step is therefore zero or one.

Finally [Paths.lean](Paths.lean) labels the two orientations by the layer
chosen at even sites. Layer and parity both switch at each step. Each
orientation projects onto the whole site component, so the oriented orbit
count $E_0$ equals $2\,\mathrm{npaths}$ on the recurrent set. This yields
[`ckst_at_most_one`](../CKST.lean) in exactly the form used by the bootstrap.

## Replaying the two CKST results

The [library audit](../../CheckAxioms.lean) checks axiom dependencies.
To check the proof terms separately, run the following from `lean/` with
the pinned Lean 4.36.0 tools and the Mathlib cache in place. The export
includes both CKST statements and their dependencies. Nanoda checks that
export with only the three standard axioms allowed, then Lean's kernel
replays it. The temporary export takes about 180 MB.

```sh
(
  set -e
  dir=$(mktemp -d)
  trap 'rm -f "$dir/ckst.ndjson" "$dir/config.json" && rmdir "$dir"' EXIT
  lake build InfiniteNoodle.CKST
  lake env leanexport InfiniteNoodle.CKST -- \
    InfiniteNoodle.ckst_theorem_1 InfiniteNoodle.ckst_at_most_one > "$dir/ckst.ndjson"
  cat > "$dir/config.json" <<'EOF'
{
  "use_stdin": true,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_to_stdout": true,
  "print_success_message": true
}
EOF
  lake env nanoda_bin "$dir/config.json" < "$dir/ckst.ndjson"
  lake env leanchecker-paranoid --from-export "$dir/ckst.ndjson"
)
```
