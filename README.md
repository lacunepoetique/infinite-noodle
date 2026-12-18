# Absence of Infinite Paths in the Infinite Noodle

Companion formalization and verification code for *Absence of infinite paths in the infinite noodle* by Oussama Ouanane and Andry Rafaralahy.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25391140.svg)](https://doi.org/10.5281/zenodo.25391140)

## Contents

- `lean/`: Complete Lean 4 + Mathlib formalization of the main results (Theorem 1, Proposition 1, and Corollary 1), with zero `sorry` and a single external axiom, `InfiniteNoodle.ckst_at_most_one` (Theorem 1 of Curien, Kozma, Sidoravicius, and Tournier, 2019).
- `python/`: Exact finite verification scripts (Python 3.11+, standard library only).

## Lean 4 Formalization

Toolchain: `leanprover/lean4:v4.36.0` (pinned in `lean/lean-toolchain` and `lean/lake-manifest.json`).

```sh
cd lean
lake exe cache get
lake build InfiniteNoodle
```

To verify that the main theorems depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and `InfiniteNoodle.ckst_at_most_one`:

```sh
lake env lean --stdin <<'EOF'
import InfiniteNoodle.Main
#print axioms InfiniteNoodle.theorem_1_1
#print axioms InfiniteNoodle.ends_one_ae
#print axioms InfiniteNoodle.corollary_1_4
EOF
```

### Main modules (`lean/InfiniteNoodle/`)

- `InfiniteSpace.lean`: Product space, $G_0$ and $G_1$, ends $E_0$ and $E_1$, `ckst_at_most_one`, witness intervals (§1, §5).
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
