module

public import Mathlib.NumberTheory.Bertrand

@[expose] public section

namespace Mathoverflow515847

/-- A vector `ε : Fin n → ℤ` is a sign vector if every coordinate lies in `{-1, 1}`. -/
def IsSignVec {n : ℕ} (ε : Fin n → ℤ) : Prop :=
  ∀ i : Fin n, ε i = -1 ∨ ε i = 1

/-- The set of signed prefix sums `∑_{i < n} ε_i a_i` with `ε ∈ {-1, 1}^n`. -/
def signedSums (a : ℕ → ℕ) (n : ℕ) : Set ℤ :=
  {z : ℤ | ∃ ε : Fin n → ℤ, IsSignVec ε ∧ ∑ i : Fin n, ε i * (a i : ℤ) = z}

/-- The finite set of unsigned subset sums `∑_{i ∈ I} a_i` for `I ⊆ {0, ..., n - 1}`. -/
def subsetSums (a : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range n).powerset.image (fun I : Finset ℕ => ∑ i ∈ I, a i)

/-- The minimum absolute signed prefix sum `M(n) = min_{ε ∈ {-1, 1}^n} |∑_{i < n} ε_i a_i|`. -/
noncomputable def minSignedSum (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ ε : Fin n → ℤ, IsSignVec ε ∧ (∑ i : Fin n, ε i * (a i : ℤ)).natAbs = m}

/-- Distance from `x : ℝ` to the scaled integer lattice `μ ℤ`, `inf_{k ∈ ℤ} |x - μ k|`. -/
noncomputable def latticeDist (x μ : ℝ) : ℝ :=
  ⨅ k : ℤ, |x - μ * (k : ℝ)|

/-- Distance from `x : ℝ` to the nearest integer, `inf_{k ∈ ℤ} |x - k|`. -/
noncomputable def nearestIntDist (x : ℝ) : ℝ :=
  ⨅ k : ℤ, |x - (k : ℝ)|

/-- The `L¹` Diophantine divergence hypothesis: `∑_n min_{k ∈ ℤ} |a_n - μ k| = ∞` for all `μ > 1`.
-/
def HasDiophantineDivergence (a : ℕ → ℕ) : Prop :=
  ∀ μ : ℝ, 1 < μ → ¬ Summable (fun n : ℕ => latticeDist (a n : ℝ) μ)

/-- Cassels's stronger `L²` Diophantine divergence condition:
`∑_n (min_{k ∈ ℤ} |a_n - μ k|)² = ∞` for all real `μ > 1`. -/
def HasL2DiophantineDivergence (a : ℕ → ℕ) : Prop :=
  ∀ μ : ℝ, 1 < μ → ¬ Summable (fun n : ℕ => latticeDist (a n : ℝ) μ ^ 2)

/-- The ratio `a_n / ∑_{i < n} a_i` comparing the `n`-th term to the sum of all earlier terms. -/
noncomputable def stepRatio (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  (a n : ℝ) / (∑ i ∈ Finset.range n, (a i : ℝ))

/-- The `EReal`-valued limit superior `limsup_{n → ∞} a_n / ∑_{i < n} a_i` (free of conditional
completeness junk values for unbounded ratios). -/
noncomputable def stepRatioLimsup (a : ℕ → ℕ) : EReal :=
  Filter.limsup (fun n : ℕ => (stepRatio a n : EReal)) Filter.atTop

/-- A subset `P ⊆ {0, ..., S}` containing `0` and `S` has internal gap slack at most `G` if every
`u ≤ S` lies within `G` above some element of `P` (so consecutive elements differ by at most
`G + 1`, and `G = 0` means `P = {0, ..., S}`). -/
def HasGapSlackAtMost (P : Finset ℕ) (S G : ℕ) : Prop :=
  0 ∈ P ∧ S ∈ P ∧ (∀ p ∈ P, p ≤ S) ∧ ∀ u : ℕ, u ≤ S → ∃ p ∈ P, p ≤ u ∧ u ≤ p + G

/-- The minimum gap slack of `subsetSums a n` in `{0, ..., ∑_{i < n} a_i}` (equal to the maximum
run length of consecutive missing subset sums). -/
noncomputable def maxHoleRun (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  sInf {G : ℕ | HasGapSlackAtMost (subsetSums a n) (∑ i ∈ Finset.range n, a i) G}

/-- A weight tuple `u : Fin k → ℝ` is `c`-admissible if `0 ≤ u_i ≤ c (1 + ∑_{j < i} u_j)` for all
`i`. -/
def IsAdmissibleWeights {k : ℕ} (c : ℝ) (u : Fin k → ℝ) : Prop :=
  ∀ i : Fin k, 0 ≤ u i ∧ u i ≤ c * (1 + ∑ j : Fin k with j < i, u j)

/-- The shifted hypercube slab `{ε ∈ {-1, 1}^k | |∑_i ε_i u_i - t| ≤ 1}`. -/
def shiftedSlab {k : ℕ} (u : Fin k → ℝ) (t : ℝ) : Set (Fin k → ℤ) :=
  {ε : Fin k → ℤ | IsSignVec ε ∧ |∑ i : Fin k, (ε i : ℝ) * u i - t| ≤ 1}

/-- The critical step-ratio threshold `c* = √2 - 1`, the unique positive root of `c² + 2c = 1`. -/
noncomputable def criticalRatio : ℝ :=
  Real.sqrt 2 - 1

/-- Complete quantitative counterexample family across the entire interval `[√2 - 1, 1]`:
for every real `c ∈ [√2 - 1, 1]` (including the critical value `c* = √2 - 1`) and every integer
`B ≥ 2`, there exists a strictly increasing sequence of positive integers satisfying both the `L¹`
and Cassels's stronger `L²` Diophantine divergence conditions for all real `μ > 1`, attaining exact
`EReal` step-ratio limit superior `c`, and satisfying `minSignedSum a n = B` on a set of prefix
lengths `n` of asymptotic density `1` (hence infinitely often). -/
theorem exists_strictMono_counterexample {c : ℝ} (hc : c ∈ Set.Icc criticalRatio 1)
    {B : ℕ} (hB : 2 ≤ B) :
    ∃ a : ℕ → ℕ,
      (∀ n : ℕ, 0 < a n) ∧
      StrictMono a ∧
      HasDiophantineDivergence a ∧
      HasL2DiophantineDivergence a ∧
      stepRatioLimsup a = (c : EReal) ∧
      Filter.Tendsto
        (fun N : ℕ =>
          (((Finset.Icc 1 N).filter (fun n => minSignedSum a n = B)).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds 1) ∧
      (∃ᶠ n : ℕ in Filter.atTop, minSignedSum a n = B) := by
  sorry

/-- Negative resolution of MathOverflow question 515847 (John C, October 2026): there exists a
sequence of positive integers satisfying `∑_n min_{k ∈ ℤ} |a_n - μ k| = ∞` for all real `μ > 1` and
`limsup_{n → ∞} a_n / ∑_{i < n} a_i < 1` whose minimum absolute signed prefix sum fails to be at
most `1` for all sufficiently large `n`. -/
theorem mathoverflow_515847 :
    ¬ (∀ a : ℕ → ℕ,
        (∀ n : ℕ, 0 < a n) →
        (∀ μ : ℝ, 1 < μ → ¬ Summable (fun n : ℕ => ⨅ k : ℤ, |(a n : ℝ) - μ * (k : ℝ)|)) →
        Filter.limsup
            (fun n : ℕ =>
              (((a n : ℝ) / (∑ i ∈ Finset.range n, (a i : ℝ)) : ℝ) : EReal))
            Filter.atTop < (1 : EReal) →
        ∀ᶠ n : ℕ in Filter.atTop,
          ∃ ε : Fin n → ℤ,
            (∀ i : Fin n, ε i = -1 ∨ ε i = 1) ∧
            |∑ i : Fin n, ε i * (a i : ℤ)| ≤ 1) := by
  sorry

/-- Exact `√2 - 1` unimodular hypercube-slab threshold:
1. For every `k : ℕ`, every `(√2 - 1)`-admissible weight vector `u : Fin k → ℝ`, and every shift
   `t` with `|t| ≤ (√2 - 1)(1 + ∑_i u_i)`, the shifted slab `shiftedSlab u t` is nonempty and the
   additive subgroup generated by its pairwise differences is the entire even lattice `(2ℤ)^k`;
   moreover `shiftedSlab u 0` generates the full parity lattice `AddSubgroup.closure {-1, 1}^k`,
   and every constant additive homomorphism on `shiftedSlab u 0` into an abelian group `G` has
   2-torsion generators `2 • g_i = 0`.
2. For every real `c > √2 - 1`, there exists a strictly positive `c`-admissible pair
   `u : Fin 2 → ℝ` whose centered slab collapses to `{![1, -1], ![-1, 1]}`, lying in the proper
   sublattice `{x | x_0 + x_1 = 0}` and missing `![2, 0]`. -/
theorem hypercube_slab_unimodular_threshold :
    (∀ (k : ℕ) (u : Fin k → ℝ),
      IsAdmissibleWeights criticalRatio u →
      (∀ t : ℝ, |t| ≤ criticalRatio * (1 + ∑ i : Fin k, u i) →
        (shiftedSlab u t).Nonempty ∧
          ∀ δ : Fin k → ℤ,
            δ ∈ AddSubgroup.closure
              {x : Fin k → ℤ | ∃ ε₁ ∈ shiftedSlab u t, ∃ ε₂ ∈ shiftedSlab u t, x = ε₁ - ε₂} ↔
            ∀ i : Fin k, Even (δ i)) ∧
      AddSubgroup.closure (shiftedSlab u 0) =
        AddSubgroup.closure {ε : Fin k → ℤ | IsSignVec ε} ∧
      ∀ (G : Type*) [AddCommGroup G] (g : Fin k → G) (g₀ : G),
        (∀ ε ∈ shiftedSlab u 0, ∑ i : Fin k, ε i • g i = g₀) →
        ∀ i : Fin k, (2 : ℤ) • g i = 0) ∧
    (∀ c : ℝ, criticalRatio < c →
      ∃ u : Fin 2 → ℝ,
        (∀ i : Fin 2, 0 < u i) ∧
        IsAdmissibleWeights c u ∧
        shiftedSlab u 0 = {![1, -1], ![-1, 1]} ∧
        (∀ ε ∈ shiftedSlab u 0, ε 0 + ε 1 = 0) ∧
        ![(2 : ℤ), 0] ∉ AddSubgroup.closure (shiftedSlab u 0)) := by
  sorry

/-- Exact `√2 - 1` phase transition for single-class periodic locking and even subset-sum cores:
1. If a positive-integer sequence has prefix `N ≥ 1` whose signed sums contain all parity-compatible
   integers in `[-S_N, S_N]` not divisible by `2d` (`d ≥ 2`), and `stepRatio a n ≤ √2 - 1` for all
   `n ≥ N`, then `2 ≤ minSignedSum a m` (`m ≥ N`) forces `d ∣ a i` for all `i ∈ [N, m)`, so
   divergence modulo `d` yields `minSignedSum a n = S_n mod 2` for all sufficiently large `n`.
2. If `stepRatio a n ≤ c < √2 - 1` for all `n ≥ N` (`N ≥ 1`), `subsetSums a N` contains all even
   integers in `[g, S_N - g]` with `2g + 2 ≤ (1 - c² - 2c) S_N`, and `∑_n dist(a_n, 2ℤ) = ∞`, then
   `subsetSums a n` eventually covers `[g', S_n - g']` and `minSignedSum a n = S_n mod 2`.
3. At `c = √2 - 1` itself (and across `[√2 - 1, 1]`), a strictly increasing `L²`-divergent sequence
   satisfies `minSignedSum a n = 2` on a set of asymptotic density `1` and has an explicit prefix
   `N ≥ 1` where `subsetSums a N` consists of all even integers in `[0, S_N]` (with `d = 2`
   single-class missing multiples of `4`). -/
theorem periodic_gap_phase_transition :
    (∀ (a : ℕ → ℕ), (∀ n, 0 < a n) →
      ∀ (N d : ℕ), 1 ≤ N → 2 ≤ d →
        (∀ z : ℤ, |z| ≤ ∑ i ∈ Finset.range N, (a i : ℤ) →
          Even ((∑ i ∈ Finset.range N, (a i : ℤ)) - z) →
          ¬ ((2 * (d : ℤ)) ∣ z) → z ∈ signedSums a N) →
        (∀ n ≥ N, stepRatio a n ≤ criticalRatio) →
        (∀ m ≥ N, 2 ≤ minSignedSum a m → ∀ i ∈ Finset.Ico N m, d ∣ a i) ∧
          (¬ Summable (fun n : ℕ => latticeDist (a n : ℝ) (d : ℝ)) →
            ∀ᶠ n in Filter.atTop, minSignedSum a n = (∑ i ∈ Finset.range n, a i) % 2)) ∧
    (∀ (a : ℕ → ℕ), (∀ n, 0 < a n) →
      ∀ (c : ℝ), 0 ≤ c → c < criticalRatio →
        ∀ (N g : ℕ), 1 ≤ N →
          (∀ u ∈ Finset.Icc g ((∑ i ∈ Finset.range N, a i) - g),
            Even u → u ∈ subsetSums a N) →
          (∀ n ≥ N, stepRatio a n ≤ c) →
          2 * (g : ℝ) + 2 ≤ (1 - c ^ 2 - 2 * c) * (∑ i ∈ Finset.range N, (a i : ℝ)) →
          ¬ Summable (fun n : ℕ => latticeDist (a n : ℝ) 2) →
          ∃ g' : ℕ, ∀ᶠ n in Filter.atTop,
            (∀ u ∈ Finset.Icc g' ((∑ i ∈ Finset.range n, a i) - g'), u ∈ subsetSums a n) ∧
              minSignedSum a n = (∑ i ∈ Finset.range n, a i) % 2) ∧
    (∃ (a : ℕ → ℕ) (N : ℕ),
      1 ≤ N ∧ (∀ n, 0 < a n) ∧ StrictMono a ∧ HasL2DiophantineDivergence a ∧
      (∀ z : ℤ, |z| ≤ ∑ i ∈ Finset.range N, (a i : ℤ) →
        Even ((∑ i ∈ Finset.range N, (a i : ℤ)) - z) →
        ¬ ((4 : ℤ) ∣ z) → z ∈ signedSums a N) ∧
      (∀ u ≤ ∑ i ∈ Finset.range N, a i, Even u → u ∈ subsetSums a N) ∧
      stepRatioLimsup a = (criticalRatio : EReal) ∧
      (∃ᶠ n in Filter.atTop, minSignedSum a n = 2)) := by
  sorry

/-- Sharp boundedness dichotomy for `minSignedSum` at step-ratio limit superior `1`:
1. Whenever `a_n ≤ S_{n-1} + 1` eventually (and in particular whenever `stepRatioLimsup a < 1`,
   with no Diophantine assumption), `maxHoleRun a n` is eventually non-increasing and
   `minSignedSum a n` is uniformly bounded across all `n : ℕ`.
2. Whenever `stepRatioLimsup a > 1` for positive integers `a`, `minSignedSum a n` is unbounded.
3. At the critical boundary `stepRatioLimsup a = 1`, there exists a strictly increasing sequence
   of positive integers satisfying both `L¹` and `L²` Diophantine divergence whose
   `minSignedSum a n` is unbounded. -/
theorem minSignedSum_bdd_dichotomy :
    (∀ a : ℕ → ℕ,
      (∀ᶠ n in Filter.atTop, a n ≤ (∑ i ∈ Finset.range n, a i) + 1) →
      (∀ᶠ n in Filter.atTop, maxHoleRun a (n + 1) ≤ maxHoleRun a n) ∧
        ∃ M : ℕ, ∀ n : ℕ, minSignedSum a n ≤ M) ∧
    (∀ a : ℕ → ℕ,
      stepRatioLimsup a < (1 : EReal) →
      ∃ M : ℕ, ∀ n : ℕ, minSignedSum a n ≤ M) ∧
    (∀ a : ℕ → ℕ, (∀ n, 0 < a n) →
      (1 : EReal) < stepRatioLimsup a →
      ∀ B : ℕ, ∃ᶠ n in Filter.atTop, B ≤ minSignedSum a n) ∧
    (∃ a : ℕ → ℕ,
      (∀ n, 0 < a n) ∧ StrictMono a ∧ HasDiophantineDivergence a ∧
      HasL2DiophantineDivergence a ∧ stepRatioLimsup a = (1 : EReal) ∧
      ∀ B : ℕ, ∃ᶠ n in Filter.atTop, B ≤ minSignedSum a n) := by
  sorry

/-- Diophantine equivalence, single-scale obstruction, and compact-scale uniform divergence:
1. For every `x : ℝ` and `μ > 0`, `latticeDist x μ` is attained at `k = round (x / μ)` and satisfies
   `latticeDist x μ = μ * nearestIntDist (x / μ)`.
2. `HasDiophantineDivergence a` is equivalent to `∑_n nearestIntDist (θ * a_n) = ∞` for all
   `θ ∈ (0, 1)`, and is implied by `HasL2DiophantineDivergence a`.
3. If `∑_n latticeDist a_n μ < μ - 1` for some `μ > 1` with infinitely many odd nearest-integer
   quotients `round (a_n / μ)`, then `2 ≤ minSignedSum a n` infinitely often.
4. Conversely, under `HasDiophantineDivergence a`, the partial sums `∑_{i < n} latticeDist a_i μ`
   diverge uniformly to `+∞` on every compact interval `[μ₁, μ₂] ⊂ (1, ∞)`. -/
theorem diophantine_equivalence_and_compactness :
    (∀ (x μ : ℝ), 0 < μ →
      latticeDist x μ = |x - μ * (round (x / μ) : ℝ)| ∧
        latticeDist x μ = μ * nearestIntDist (x / μ)) ∧
    (∀ a : ℕ → ℕ,
      (HasDiophantineDivergence a ↔
        ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
          ¬ Summable (fun n : ℕ => nearestIntDist (θ * (a n : ℝ)))) ∧
      (HasL2DiophantineDivergence a → HasDiophantineDivergence a)) ∧
    (∀ (a : ℕ → ℕ) (μ : ℝ), 1 < μ →
      Summable (fun n : ℕ => latticeDist (a n : ℝ) μ) →
      (∑' n : ℕ, latticeDist (a n : ℝ) μ) < μ - 1 →
      (∃ᶠ n in Filter.atTop, Odd (round ((a n : ℝ) / μ))) →
      ∃ᶠ n in Filter.atTop, 2 ≤ minSignedSum a n) ∧
    (∀ a : ℕ → ℕ, HasDiophantineDivergence a →
      ∀ (μ₁ μ₂ : ℝ), 1 < μ₁ → μ₁ ≤ μ₂ → ∀ C : ℝ,
        ∀ᶠ n in Filter.atTop, ∀ μ ∈ Set.Icc μ₁ μ₂,
          C < ∑ i ∈ Finset.range n, latticeDist (a i : ℝ) μ) := by
  sorry

/-- Unconditional positive resolutions of the signed subset-sum balance problem:
1. (Frobenius-Schur and frozen-gap absorption) Every positive-integer sequence with
   `stepRatioLimsup a < 1` admitting a bound `K` such that for each `d ≥ 2` infinitely many terms
   satisfy `a_n ≤ K` and `¬ (d ∣ a_n)` (and in particular every bounded sequence of positive
   integers satisfying `HasDiophantineDivergence a`) eventually has full central subset-sum
   intervals `[g, S_n - g]` and exact parity-minimal signed sums `minSignedSum a n = S_n mod 2 ≤ 1`.
2. (Discrete Fourier minor-arc criterion) For any positive-integer sequence and prefix `n ≥ 1` with
   `2π σ_n ≤ S_n + 2` (where `σ_n = √(∑_{j < n} a_j²)` and `A_n = sup_{j < n} a_j`), if every minor
   arc frequency `θ ∈ (1 / (2 A_n), 1 / 2]` satisfies
   `(1 / 4) log(20 σ_n) < ∑_{j < n} nearestIntDist (θ a_j)²`, then
   `minSignedSum a n = S_n mod 2 ≤ 1`. -/
theorem positive_signed_balance_criteria :
    (∀ (a : ℕ → ℕ), (∀ n, 0 < a n) →
      stepRatioLimsup a < (1 : EReal) →
      (∃ K : ℕ, ∀ d : ℕ, 2 ≤ d → ∃ᶠ n in Filter.atTop, a n ≤ K ∧ ¬ (d ∣ a n)) →
      ∃ g : ℕ, ∀ᶠ n in Filter.atTop,
        (∀ u ∈ Finset.Icc g ((∑ i ∈ Finset.range n, a i) - g), u ∈ subsetSums a n) ∧
          minSignedSum a n = (∑ i ∈ Finset.range n, a i) % 2) ∧
    (∀ (a : ℕ → ℕ), (∀ n, 0 < a n) →
      (∃ K : ℕ, ∀ n, a n ≤ K) →
      HasDiophantineDivergence a →
      stepRatioLimsup a = (0 : EReal) ∧
        ∀ᶠ n in Filter.atTop, minSignedSum a n = (∑ i ∈ Finset.range n, a i) % 2) ∧
    (∀ (a : ℕ → ℕ), (∀ n, 0 < a n) →
      ∀ n : ℕ, 1 ≤ n →
        2 * Real.pi * Real.sqrt (∑ j ∈ Finset.range n, (a j : ℝ) ^ 2) ≤
          (∑ j ∈ Finset.range n, (a j : ℝ)) + 2 →
        (∀ θ ∈ Set.Ioc (1 / (2 * (((Finset.range n).sup a : ℕ) : ℝ))) (1 / 2),
          (1 / 4 : ℝ) * Real.log (20 * Real.sqrt (∑ j ∈ Finset.range n, (a j : ℝ) ^ 2)) <
            ∑ j ∈ Finset.range n, nearestIntDist (θ * (a j : ℝ)) ^ 2) →
        minSignedSum a n = (∑ j ∈ Finset.range n, a j) % 2) := by
  sorry

/-- Unconditional resolution of the prime sequence `p_n = Nat.nth Nat.Prime n` highlighted in
MathOverflow question 515847: `stepRatio p n → 0` (so `stepRatioLimsup p = 0 < 1`), the `L¹`
Diophantine series diverges at every rational `q > 1`, the subset sums cover `[7, S_n - 7]` for
every `n`, and `minSignedSum p n = S_n mod 2 ≤ 1` for every `n ≥ 2` (sharply, as `minSignedSum p 1
= 2`). -/
theorem prime_sequence_signed_balance :
    let p : ℕ → ℕ := Nat.nth Nat.Prime
    Filter.Tendsto (stepRatio p) Filter.atTop (nhds 0) ∧
      stepRatioLimsup p = (0 : EReal) ∧
      (∀ q : ℚ, 1 < q → ¬ Summable (fun n : ℕ => latticeDist (p n : ℝ) (q : ℝ))) ∧
      minSignedSum p 1 = 2 ∧
      (∀ n : ℕ, ∀ u ∈ Finset.Icc 7 ((∑ i ∈ Finset.range n, p i) - 7), u ∈ subsetSums p n) ∧
      (∀ n : ℕ, 2 ≤ n → minSignedSum p n = (∑ i ∈ Finset.range n, p i) % 2) := by
  sorry

end Mathoverflow515847

end
