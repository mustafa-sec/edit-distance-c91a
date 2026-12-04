# A certified upper bound on the average edit distance of random binary strings

**Mustafa Ahmed, Independent Researcher.** [ORCID 0009-0006-7874-8328](https://orcid.org/0009-0006-7874-8328) · [Canonical repository](https://github.com/mustafa-sec/edit-distance-c91a) · [Zenodo preprint](https://doi.org/10.5281/zenodo.24844293)

For two independent uniform random binary strings $X, Y \in \{0,1\}^n$ under unit-cost Levenshtein edit distance (insertions, deletions, and substitutions), the asymptotic constant $C_{91} := \lim_{n \to \infty} \mathbb{E}[\operatorname{ed}(X, Y)] / n$ satisfies

$$C_{91} \le \frac{30{,}833{,}172}{100{,}000{,}000} = \frac{7{,}708{,}293}{25{,}000{,}000} = 0.30833172 < 0.308332.$$

This lowers Rosenfeld's 2024 upper bound of **0.315514** by exactly **0.00718228** (**-2.276%** relative), closing about **17.7%** of the gap above Bilardi and Schimd's Monte Carlo estimate (~0.27496) and **14.5%** of the certified interval `[0.265988*, 0.315514]`. [Preprint (PDF)](paper/main.pdf) · [Integer certificate](data/c91_int_R60854.bin)

| Comparison on December 4, 2026 | Value | Margin vs this work | Source |
| --- | ---: | ---: | --- |
| Exact finite-length value $e_{24}/24$ | 0.36932 | 0.060988 lower | Bilardi and Schimd (2026) |
| Previous registry upper bound ($h = 17$) | 0.315514 | 0.00718228 lower | Rosenfeld (2024, arXiv:2407.18113) |
| **This work (exact rational)** | **0.30833172** | baseline | `data/c91_int_R60854.bin` (60,854 states) |
| Monte Carlo estimate | ~0.27496 | about 0.03337 above | Bilardi and Schimd (2026) |
| Registry lower bound | 0.265988* | about 0.04234 above | `[Pin2026]` (`constants/91a.md`) |

Checked against `teorth/optimizationproblems` (`constants/91a.md`) on December 4, 2026 with zero competing open pull requests. [Registry entry](https://github.com/teorth/optimizationproblems/blob/main/constants/91a.md)

## Method summary

Instead of fixed-window block alignment or a fixed-diagonal band, the proof maintains an **active-arm floating L-frontier** at a moving corner $(i, j)$ of the Wagner-Fischer table:

1. **Floating L-frontier state ($D = 5$):** Each state stores two active arms of lengths $\ell_X, \ell_Y \le 5$ holding recent input bits and relative step differences $\Delta_X, \Delta_Y \in \{-1, 0, +1\}$, modulo the exact 4-fold symmetry group $G = \mathbb{Z}_2 \times \mathbb{Z}_2$ (bit-flip $b \mapsto 1 - b$ and stream swap $X \leftrightarrow Y$). At each step the policy reads either both next bits (`BOTH`, 4 outcomes), one bit from $X$ (`X`, 2 outcomes), or one bit from $Y$ (`Y`, 2 outcomes).
2. **Bottom-up mass-propagating downward-closed leaf peeling:** Starting from the $D = 5$ quotient Markov decision process ($922{,}176$ states, $425{,}312$ policy-reachable), iterative peeling removes lowest-stationary-mass leaves in the dominance poset and reroutes transitions to dominating ancestors while keeping exact dominance (`dom_bad = 0`). This compresses the automaton to **60,854 states** (`37,639` `BOTH`, `11,986` `X`, `11,229` `Y`).
3. **Exact integer Bellman potential and 2-sheeted drift martingale corrector:** Lifting the quotient automaton to its 2-sheeted cover $(s, \sigma)$ with swap-sign $\sigma \in \{+1, -1\}$ yields an antisymmetric drift corrector $H$ satisfying an exact integer Poisson residual of $\varepsilon_H = 1$ per bit at scale $Q = 10^8$, alongside Bellman potential $V \in [-434{,}657{,}142, 0]$ with $P_V = 30{,}833{,}170$. Decomposing the terminal skew $Q(i - j)$ into a deterministic bias bounded by $2\varepsilon_H n$ and a zero-mean martingale bounded in $L^1$ by finite Cauchy-Schwarz gives an unconditional finite-$n$ bound for every $n \in \mathbb{N}$:

$$Q \sum_{X, Y \in \{0,1\}^n} \operatorname{ed}(X, Y) \le (P_V + 2\varepsilon_H)\, n \cdot 4^n + \operatorname{errConst}\,(\lfloor \sqrt{2n} \rfloor + 1) \cdot 4^n.$$

Dividing by $Q \cdot n \cdot 4^n$ gives $C_{91} \le (P_V + 2\varepsilon_H)/Q = 30{,}833{,}172 / 100{,}000{,}000 = 0.30833172 < 0.308332$.

## Verification architecture

The complete proof is verified end-to-end in standalone **Pure Lean 4.36.0 (`Init`-only)** with zero external packages (`"packages": []` in `lean/lake-manifest.json`), zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `partial`, and zero `unsafe`, and independently cross-checked by zero-float Python and C++17 implementations.

| Component | Role |
| --- | --- |
| `lean/C91a/EditDist.lean` | Exact Wagner-Fischer `ed`, inductive edit scripts `ValidEdit`, equivalence `exists_validEdit_ed`, symmetry and Lipschitz lemmas, finite Cauchy-Schwarz, and `sumEd n`. |
| `lean/C91a/LFrontier.lean` | Active-arm L-frontier state ($\ell \le 5$), 4-fold symmetry `applySym`, `Sound` invariant, unrolled pure-`Nat` step and dominance checkers, and full soundness proofs. |
| `lean/C91a/Bellman.lean` | Abstract `CertAuto`, 2-sheeted execution `exec`, Bellman telescoping, martingale variance bound, unconditional finite-$n$ theorem `master_finite_n_bound`, and `strict_asymptotic_bound`. |
| `lean/C91a/Table.lean`, `Spec.lean`, `Data00` to `Data14.lean`, `Data.lean` | 2-constructor 16-ary lookup tree `B16`, pre-unpacked `ArmV`, unboxed-scalar `RowV`, and 15 sharded 4,096-state data blocks covering all 60,854 states. |
| `lean/C91a/Checker.lean`, `Check00` to `Check14.lean`, `Cert.lean`, `C91a.lean` | Pure-`Nat` row checker `checkRow`, 15 sharded kernel `Eq.refl true` proofs, and headline theorems `c91a_finite_n_record`, `c91a_strict_upper_bound`, and `beats_r2024_record` (zero axioms). |
| `scripts/verify_c91a_python.py` | Zero-float pure-Python stdlib verifier (compatible with Python 3.9.6+), exact execution soundness test, 3/3 tamper negative controls, and `Spec.lean` constant cross-check. |
| `src/verify_int_cert.cpp` | Zero-float C++17 verifier (`-O3 -Wall -Wextra -Werror`) with exact 128-bit integer arithmetic and 150-trial exact Wagner-Fischer execution check at $n = 400$. |
| `scripts/emit_c91a_lean.py`, `src/iter_peel.cpp`, `src/integerize_cert.cpp` | Reproducible Lean module emitter, leaf-peeling MDP solver, and exact integerizer. |

## Reproducing the audit

Run all 7 verification gates from the repository root:

```sh
./verify_all.sh
```

Requirements: Python 3.9.6 or later (stdlib only), a C++17 compiler (`c++`), and Lean 4.36.0 (`leanprover/lean4:v4.36.0` via `elan`). The script executes:

1. Comment-stripped static Lean hygiene audit (`scripts/check_lean_static.py`).
2. Zero-float Python verification, `Spec.lean` cross-check, deterministic execution check, and 3/3 tamper rejections (`scripts/verify_c91a_python.py`, verified under system `/usr/bin/python3` 3.9.6).
3. Strict zero-float C++17 verification (`src/verify_int_cert.cpp` compiled with `-O3 -Wall -Wextra -Werror -std=c++17`) plus 150-trial exact Wagner-Fischer execution check at $n = 400$.
4. Full Lean 4.36.0 build (`lake build`, 80 jobs, zero errors and zero warnings).
5. Standalone kernel replay of all 39 modules (`lake env leanchecker -v C91a`).
6. Axiom audit (`#print axioms`) confirming only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero axioms for `C91a.beats_r2024_record`.
7. SHA-256 integrity verification (`shasum -a 256 -c SHA256SUMS.txt`).

To rebuild the preprint from LaTeX sources:

```sh
cd paper
pdflatex -halt-on-error main.tex
bibtex main
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

## Sources

- George S. Lueker, *Improved bounds on the average length of longest common subsequences*, *Journal of the ACM* 56(3), Article 17 (2009). [Journal](https://doi.org/10.1145/1516512.1516519)
- Matthieu Rosenfeld, *Upper bounds on the average edit distance between two random strings*, arXiv:2407.18113 (2024). [Preprint](https://arxiv.org/abs/2407.18113)
- Gianfranco Bilardi and Michele Schimd, *Computable Bounds and Monte Carlo Estimates of the Expected Edit Distance*, *Information* 17(7), 685 (2026). [Journal](https://doi.org/10.3390/info17070685)
- Ricardo Pinho (`[Pin2026]`) and `teorth/optimizationproblems` (`constants/91a.md`, checked December 4, 2026). [Registry](https://github.com/teorth/optimizationproblems/blob/main/constants/91a.md)

The MIT license covers all original files distributed here. [Notice and provenance](NOTICE.md) · [License](LICENSE) · [Citation metadata](CITATION.cff)
