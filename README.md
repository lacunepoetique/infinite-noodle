# Absence of Infinite Paths in the Infinite Noodle

Companion formalization and verification code for *Absence of infinite paths in the infinite noodle* by Oussama Ouanane and Andry Rafaralahy.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25391139.svg)](https://doi.org/10.5281/zenodo.25391139)

## Contents

- `paper/`: The manuscript ([`preprint.pdf`](paper/preprint.pdf), LaTeX source [`preprint.tex`](paper/preprint.tex)).
- `lean/` contains the Lean 4 + Mathlib proofs of Theorem 1, Proposition 1, Corollary 1 and the CKST uniqueness theorem. They use no `sorry` or project axioms.
- `python/`: Exact finite verification scripts (Python 3.11+, standard library only).

## Lean 4 Formalization

Toolchain: `leanprover/lean4:v4.36.0` (pinned in `lean/lean-toolchain` and `lean/lake-manifest.json`).

```sh
cd lean
lake exe cache get
lake build InfiniteNoodle
```

Run the [axiom audit](lean/CheckAxioms.lean) from `lean/` after the build.
It prints the dependencies of the main results and fails if any library
declaration uses an axiom outside `propext`, `Classical.choice` and `Quot.sound`.

```sh
lake env lean CheckAxioms.lean
```

### Uniqueness of the infinite noodle

[`InfiniteNoodle.ckst_theorem_1`](lean/InfiniteNoodle/CKST.lean) proves
[Theorem 1 of Curien, Kozma, Sidoravicius and Tournier (2019)](https://www.numdam.org/item/10.4171/aihpd/70.pdf#page=2).
Either there are almost surely no infinite components or there is almost
surely exactly one. [`EInf_zero_eq_twice_npaths`](lean/InfiniteNoodle/CKST/Paths.lean)
proves that each infinite component contributes two oriented orbits.
This gives `InfiniteNoodle.ckst_at_most_one`, the statement used in the parity
bootstrap. Import `InfiniteNoodle.CKST` to use these results independently of
the bootstrap. After the bootstrap, [`npaths_zero_ae`](lean/InfiniteNoodle/Main.lean)
gives the absence theorem in the same component-count notation.

The [proof walkthrough](lean/InfiniteNoodle/CKST/README.md) explains the
discrete variant of the paper's Burton–Keane argument used in Lean. A finite
edit can merge components of a graph on the gaps between sites. This handles
the two-path case without the paper's separate tail reconnection argument.

### Main modules (`lean/InfiniteNoodle/`)

- `InfiniteSpace.lean` defines the product space, $G_0$ and $G_1$, the ends $E_0$ and $E_1$, and witness intervals (§1, §5).
- `CKST.lean` and `CKST/` prove the uniqueness theorem and its consequence for $E_0$.
- `CircularWords.lean`, `Weights.lean`, `DihedralPaths.lean`, `ForestParity.lean`, `RegionExpansion.lean`, `Lemma32.lean`, `ParityComparison.lean`: Finite annuli, gap forest, and the parity inequality (Proposition 2, §2–§3).
- `Asymptotics.lean`, `UpperBound.lean`: Fixed-$r$ upper bound via giant Dyck word condensation (Proposition 3, §4).
- `TailBounds.lean`, `LowerBound.lean`: Uniform lower bound via insertion and $L^2$ control (Proposition 4, §5).
- `Limits.lean`, `Bootstrap.lean`, `Main.lean`: Iterated limits ($X \to \infty$, $y \uparrow 1$) and parity bootstrap yielding Proposition 1 (`proposition_1_3`), $E_1 = 1$ a.s. (`ends_one_ae`), Theorem 1 (`theorem_1_1`), and Corollary 1 (`corollary_1_4`).

## Finite Python Checks

Run with assertions enabled (do not pass `-O`):

```sh
cd python
python3 verify_annulus.py
python3 verify_parity.py 14
python3 verify_disproof.py
```

- `verify_annulus.py`: Checks the insertion, inverse reconstruction, and through-path bound (Section 5) on small annuli (uses the helper `mates` from `verify_marked_cut.py`).
- `verify_parity.py`: Checks the exact weight factorization and parity inequality (Section 3) through size $N = 14$.
- `verify_disproof.py`: Exact arithmetic check in $\mathbb{Q}(\varphi)$ of the Sturmian counterexample to the two-matching conjecture (Appendix A).
