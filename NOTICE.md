# Notice and provenance

Copyright (c) 2026 Mustafa Ahmed, Independent Researcher. The original mathematical argument, standalone Lean 4.36.0 formalization, exact integer certificate, independent Python and C++17 verifiers, leaf-peeling solver, preprint, and accompanying text are distributed under the MIT license. [License](LICENSE) · [ORCID](https://orcid.org/0009-0006-7874-8328) · [Repository](https://github.com/mustafa-sec/edit-distance-c91a)

All proofs and verification scripts in this repository are self-contained and require no external Lean libraries. Cited works retain their respective copyrights and licenses and are referenced solely for mathematical comparison and provenance.

## Cited works

- George S. Lueker, *Improved bounds on the average length of longest common subsequences*, *Journal of the ACM* 56(3), Article 17 (2009). Introduces the finite-state expected-cost upper-bound framework for random string alignment constants. [Journal](https://doi.org/10.1145/1516512.1516519)
- Matthieu Rosenfeld, *Upper bounds on the average edit distance between two random strings*, arXiv:2407.18113 (2024). Adapts Lueker's technique at window height $h = 17$ to establish the prior best upper bound $C_{91} \le 0.315514$. [Preprint](https://arxiv.org/abs/2407.18113)
- Gianfranco Bilardi and Michele Schimd, *Computable Bounds and Monte Carlo Estimates of the Expected Edit Distance*, *Information* 17(7), 685 (2026). Reports the exact finite-length value $e_{24}/24 = 0.36932$ and the Monte Carlo estimate $\approx 0.27496$. [Journal](https://doi.org/10.3390/info17070685)
- Ricardo Pinho (`[Pin2026]`), lower bound $C_{91} \ge 0.265988^*$, and Terence Tao's crowdsourced registry `teorth/optimizationproblems` (`constants/91a.md`, checked December 4, 2026 with zero competing open pull requests). [Registry](https://github.com/teorth/optimizationproblems/blob/main/constants/91a.md)
