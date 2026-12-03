# Moving-Scale Obstructions and the Critical Step-Ratio Threshold for Signed Subset-Sum Balance (MathOverflow 515847)

This repository contains a self-contained Lean 4 negative resolution of [MathOverflow question 515847](https://mathoverflow.net/questions/515847) (posed by John C on October 8, 2026), together with the sharp $\sqrt{2} - 1$ hypercube-slab and periodic phase-transition theorems, the boundedness dichotomy at step-ratio limit superior $1$, unconditional positive signed-balance theorems (including the prime sequence), and a 16-page AMS paper in [`paper/mathoverflow_515847.pdf`](paper/mathoverflow_515847.pdf) ([LaTeX source](paper/mathoverflow_515847.tex)).

## Mathematical summary

For a sequence $a = (a_n)_{n \ge 0}$ of positive integers, set $S_n = \sum_{i=0}^{n-1} a_i$ and $M_a(n) = \min_{\varepsilon \in \{-1, 1\}^n} \bigl|\sum_{i=0}^{n-1} \varepsilon_i a_i\bigr|$. John C (MathOverflow 515847) conjectured that if $\sum_{n=0}^{\infty} \min_{k \in \mathbb{Z}} |a_n - \mu k| = \infty$ for all real $\mu > 1$ and $\limsup_{n \to \infty} a_n / S_n < 1$, then $M_a(n) \le 1$ for all sufficiently large $n$.

We disprove this conjecture across $[\sqrt{2} - 1, 1]$ and formalize eight theorems in namespace `Mathoverflow515847` using the single Mathlib import `Mathlib.NumberTheory.Bertrand`:

1. **Moving-scale density-$1$ counterexamples** (`exists_strictMono_counterexample`, `mathoverflow_515847`): For every $c \in [\sqrt{2} - 1, 1]$ and every integer $B \ge 2$, there exists a strictly increasing positive-integer sequence $a$ satisfying both $L^1$ and Cassels $L^2$ lattice divergence for every real $\mu > 1$, with exact extended-real step-ratio limit superior $c$ and $M_a(n) = B$ on a set of prefix lengths of asymptotic density $1$. Specializing to $c = \sqrt{2} - 1 < 1$ and $B = 2$ disproves the conjecture.
2. **Algebraic sharpness of $c^* = \sqrt{2} - 1$** (`hypercube_slab_unimodular_threshold`, `periodic_gap_phase_transition`): Pairwise differences in the shifted hypercube slab $F_k(u, t) = \{\varepsilon \in \{-1, 1\}^k : |\sum_{i < k} \varepsilon_i u_i - t| \le 1\}$ generate $(2\mathbb{Z})^k$ for every $c^*$-admissible $u$ and $|t| \le c^*(1 + \sum_{i < k} u_i)$ (failing at $k = 2$ for every $c > c^*$), ruling out single-class mod-$2d$ periodic escapes for $r_a(n) \le c^*$ and collapsing wide even subset-sum cores strictly below $c^*$.
3. **Boundedness dichotomy and compact-scale uniformity** (`minSignedSum_bdd_dichotomy`, `diophantine_equivalence_and_compactness`): Eventual hole-run monotonicity and uniform boundedness of $M_a(n)$ when $\limsup a_n / S_n < 1$, unboundedness when $\limsup a_n / S_n > 1$, unbounded strictly increasing $L^2$-divergent examples at $\limsup a_n / S_n = 1$, equivalence with $\theta \in (0, 1)$ nearest-integer divergence, and uniform partial-sum divergence on every compact $[\mu_1, \mu_2] \subset (1, \infty)$.
4. **Positive balance criteria and the primes** (`positive_signed_balance_criteria`, `prime_sequence_signed_balance`): Eventual parity-minimal balance $M_a(n) = S_n \bmod 2 \le 1$ via Brauer-Schur and frozen-gap absorption for sequences with coprime bounded terms and $\limsup a_n / S_n < 1$, via a quantitative discrete Fourier minor-arc $L^2$ bound, and unconditionally for the prime sequence $p_n$ for every $n \ge 2$ (with $M_p(1) = 2$ and $[7, S_n - 7] \subseteq P_p(n)$).

## Repository layout

- `Mathoverflow515847.lean` (6,413 lines): Self-contained Lean 4 formalization (namespace `Mathoverflow515847`, sole import `Mathlib.NumberTheory.Bertrand`) with zero `sorry`, zero `decide` or `native_decide`, zero heartbeat overrides, and standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `Challenge.lean` (295 lines), `Solution.lean` (3 lines), `comparator.json`: Challenge/solution specification verifying all eight exported theorems with [`leanprover/comparator`](https://github.com/leanprover/comparator).
- `paper/mathoverflow_515847.tex`, `paper/mathoverflow_515847.pdf`: 16-page AMS paper aligned with the public declarations in `Mathoverflow515847.lean`.
- `formalization.yaml`: Palomar `v0.4` formalization manifest.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: Lean `v4.35.0-rc2` and Mathlib build configuration.

## Building and verifying

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## Authors and license

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the [Apache License 2.0](LICENSE).
