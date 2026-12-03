module

public import Mathlib.NumberTheory.Bertrand

/-!
# Signed Subset-Sum Balance, Moving-Scale Obstructions, and the `√2 - 1` Threshold

We resolve MathOverflow question 515847 (John C, October 2026), which conjectures that if a
sequence of positive integers `(a_n)` satisfies the Diophantine divergence condition
`∑_n min_{k ∈ ℤ} |a_n - μ k| = ∞` for every real `μ > 1` together with the step-ratio condition
`limsup_{n → ∞} a_n / ∑_{i < n} a_i < 1`, then its minimum signed prefix sum
`M(n) = min_{ε ∈ {-1, 1}^n} |∑_{i < n} ε_i a_i|` satisfies `M(n) ≤ 1` for all sufficiently large
`n`.

Main results:
1. (`exists_strictMono_counterexample`, `mathoverflow_515847`)
   Complete negative resolution across the entire interval `[√2 - 1, 1]`: for every real
   `c ∈ [√2 - 1, 1]` (including `c* = √2 - 1 ≈ 0.41421 < 1`) and every integer `B ≥ 2`, there
   exists a strictly increasing sequence of positive integers satisfying both the `L¹` Diophantine
   divergence condition and Cassels's stronger `L²` divergence condition
   `∑_n (min_{k ∈ ℤ} |a_n - μ k|)² = ∞` for all real `μ > 1`, with exact `EReal` step-ratio limit
   superior equal to `c`, such that `M(n) = B` on a set of prefix lengths `n` of asymptotic
   density `1`.
2. (`hypercube_slab_unimodular_threshold`) Exact algebraic sharpness of `c* = √2 - 1`: whenever
   `0 ≤ u_i ≤ (√2 - 1)(1 + ∑_{j < i} u_j)` for `i < k` and `|t| ≤ (√2 - 1)(1 + ∑_{i < k} u_i)`,
   the shifted hypercube slab `{ε ∈ {-1, 1}^k | |∑_i ε_i u_i - t| ≤ 1}` is nonempty and its
   pairwise differences generate the full even lattice `(2ℤ)^k`, while at `t = 0` the slab itself
   generates the full parity lattice `AddSubgroup.closure {-1, 1}^k` (forcing every constant
   abelian-group homomorphism on the slab to satisfy `2 • g_i = 0`); conversely, this fails at
   `k = 2` for every real `c > √2 - 1`.
3. (`periodic_gap_phase_transition`) Exact `√2 - 1` phase transition for single-class periodic
   signed-sum locking and even subset-sum cores: at step ratios bounded by `√2 - 1`, any prefix
   missing only multiples of `2d` (`d ≥ 2`) cannot have `M(m) ≥ 2` once a single term is not
   divisible by `d`, and at step-ratio limit superior strictly below `√2 - 1`, any sufficiently
   wide even subset-sum core `[g, S_N - g]` absorbs into a full interval `[g', S_n - g']` and
   forces `M(n) = S_n mod 2` for all large `n`; both fail at `c = √2 - 1`.
4. (`minSignedSum_bdd_dichotomy`) Sharp boundedness dichotomy at step-ratio limit superior `1`:
   whenever `a_n ≤ S_{n-1} + 1` eventually (hence whenever `stepRatioLimsup a < 1`, with no
   Diophantine assumption), the maximum subset-sum gap is eventually non-increasing and `M(n)` is
   uniformly bounded (showing the arbitrary constant `B` above is optimal); for
   `stepRatioLimsup a > 1`, `M(n)` is always unbounded; and at `stepRatioLimsup a = 1`, `M(n)` can
   be unbounded even for strictly increasing `L²`-divergent sequences.
5. (`diophantine_equivalence_and_compactness`) Attainment of `min_{k ∈ ℤ} |x - μ k|`, equivalence
   of `μ > 1` lattice-distance divergence with `θ ∈ (0, 1)` nearest-integer divergence, the
   single-scale obstruction, and uniform partial-sum divergence on every compact `[μ₁, μ₂] ⊂
   (1, ∞)` showing that any counterexample must escape along moving scales `μ_j → ∞`.
6. (`positive_signed_balance_criteria`) Unconditional positive resolutions of the conjecture via
   (a) Frobenius-Schur and frozen-gap absorption whenever `stepRatioLimsup a < 1` and `(a_n)` has
   coprime bounded terms (covering all bounded Diophantine-divergent sequences), and (b) a discrete
   Fourier major/minor-arc criterion establishing `M(n) = S_n mod 2 ≤ 1` whenever minor-arc `L²`
   sums exceed `(1 / 4) log(20 σ_n)`.
7. (`prime_sequence_signed_balance`) Unconditional resolution of the prime sequence
   `a_n = Nat.nth Nat.Prime n`: vanishing step ratio (`stepRatioLimsup = 0`), rational Diophantine
   divergence for all `μ ∈ ℚ` with `μ > 1`, Richert central subset-sum coverage `[7, S_n - 7]`, and
   sharp exact balance `M(n) = S_n mod 2 ≤ 1` for all `n ≥ 2` (with `M(1) = 2`).
-/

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

section Helpers

private lemma finset_prod_le_real (s : Finset ℕ) (f g : ℕ → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hfx : 0 ≤ f x := h0 x (Finset.mem_insert_self x t)
    have hgx : 0 ≤ g x := hfx.trans (h1 x (Finset.mem_insert_self x t))
    have hpt : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (h1 x (Finset.mem_insert_self x t))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))) hpt hgx

private lemma finset_prod_le_nat (s : Finset ℕ) (f g : ℕ → ℕ)
    (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact Nat.mul_le_mul (h x (Finset.mem_insert_self x t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_subset_nat (s t : Finset ℕ)
    (f : ℕ → ℕ) (hst : s ⊆ t) (hf : ∀ i ∈ t, i ∉ s → 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  have h1 : 1 ≤ ∏ i ∈ t \ s, f i :=
    Nat.one_le_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun i hi => by
      rcases Finset.mem_sdiff.mp hi with ⟨hit, his⟩
      exact Nat.pos_iff_ne_zero.mp (hf i hit his)
  calc
    ∏ i ∈ s, f i = (∏ i ∈ s, f i) * 1 := (mul_one _).symm
    _ ≤ (∏ i ∈ s, f i) * (∏ i ∈ t \ s, f i) := Nat.mul_le_mul_left _ h1
    _ = ∏ i ∈ t, f i := by rw [← Finset.prod_sdiff hst, mul_comm]

/-! ### Basic properties of sign vectors, signed sums, subset sums, and `minSignedSum` -/

private lemma isSignVec_ones (n : ℕ) : IsSignVec (fun _ : Fin n => (1 : ℤ)) :=
  fun _ => Or.inr rfl

private lemma isSignVec_neg {n : ℕ} {ε : Fin n → ℤ} (hε : IsSignVec ε) :
    IsSignVec (fun i => -ε i) := by
  intro i
  rcases hε i with h | h
  · exact Or.inr (by simp [h])
  · exact Or.inl (by simp [h])

private lemma abs_of_isSignVec {n : ℕ} {ε : Fin n → ℤ} (hε : IsSignVec ε) (i : Fin n) :
    |ε i| = 1 := by
  rcases hε i with h | h <;> simp [h]

private lemma signedSums_neg (a : ℕ → ℕ) (n : ℕ) {z : ℤ} (hz : z ∈ signedSums a n) :
    -z ∈ signedSums a n := by
  rcases hz with ⟨ε, hε, rfl⟩
  refine ⟨fun i => -ε i, isSignVec_neg hε, ?_⟩
  simp [neg_mul, Finset.sum_neg_distrib]

private lemma abs_le_sum_of_mem_signedSums (a : ℕ → ℕ) (n : ℕ) {z : ℤ}
    (hz : z ∈ signedSums a n) :
    |z| ≤ ∑ i ∈ Finset.range n, (a i : ℤ) := by
  rcases hz with ⟨ε, hε, rfl⟩
  calc
    |∑ i : Fin n, ε i * (a i : ℤ)|
        ≤ ∑ i : Fin n, |ε i * (a i : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, (a i : ℤ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_isSignVec hε i, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    _ = ∑ i ∈ Finset.range n, (a i : ℤ) := Fin.sum_univ_eq_sum_range (fun i => (a i : ℤ)) n

private lemma mem_signedSums_iff_mem_subsetSums (a : ℕ → ℕ) (n : ℕ) (z : ℤ) :
    z ∈ signedSums a n ↔
      ∃ u ∈ subsetSums a n, z = (∑ i ∈ Finset.range n, (a i : ℤ)) - 2 * (u : ℤ) := by
  constructor
  · rintro ⟨ε, hε, rfl⟩
    let I : Finset ℕ := (Finset.range n).filter (fun i =>
      if h : i < n then ε ⟨i, h⟩ = -1 else False)
    have hI : I ∈ (Finset.range n).powerset :=
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    refine ⟨∑ i ∈ I, a i, Finset.mem_image.mpr ⟨I, hI, rfl⟩, ?_⟩
    have hterm : ∀ i : Fin n,
        ε i * (a i : ℤ) = (a i : ℤ) - 2 * (if (i : ℕ) ∈ I then (a i : ℤ) else 0) := by
      intro i
      have hi : (i : ℕ) ∈ I ↔ ε i = -1 := by
        simp [I, i.isLt]
      rcases hε i with h | h
      · have hm : (i : ℕ) ∈ I := hi.mpr h
        simp [hm, h]
        ring
      · have hm : (i : ℕ) ∉ I := by
          rw [hi, h]
          omega
        simp [hm, h]
    calc
      ∑ i : Fin n, ε i * (a i : ℤ)
          = ∑ i : Fin n, ((a i : ℤ) - 2 * (if (i : ℕ) ∈ I then (a i : ℤ) else 0)) :=
          Finset.sum_congr rfl fun i _ => hterm i
      _ = (∑ i : Fin n, (a i : ℤ)) -
            2 * ∑ i : Fin n, (if (i : ℕ) ∈ I then (a i : ℤ) else 0) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ i ∈ Finset.range n, (a i : ℤ)) - 2 * ((∑ i ∈ I, a i : ℕ) : ℤ) := by
          rw [Fin.sum_univ_eq_sum_range (fun i => (a i : ℤ)) n,
            Fin.sum_univ_eq_sum_range (fun i => if i ∈ I then (a i : ℤ) else 0) n]
          have hsub : I ⊆ Finset.range n := Finset.mem_powerset.mp hI
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr hsub, Nat.cast_sum]
  · rintro ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hu with ⟨I, hI, rfl⟩
    have hsub : I ⊆ Finset.range n := Finset.mem_powerset.mp hI
    let ε : Fin n → ℤ := fun i => if (i : ℕ) ∈ I then -1 else 1
    have hε : IsSignVec ε := by
      intro i
      by_cases h : (i : ℕ) ∈ I <;> simp [ε, h]
    refine ⟨ε, hε, ?_⟩
    have hterm : ∀ i : Fin n,
        ε i * (a i : ℤ) = (a i : ℤ) - 2 * (if (i : ℕ) ∈ I then (a i : ℤ) else 0) := by
      intro i
      by_cases h : (i : ℕ) ∈ I
      · simp [ε, h]; ring
      · simp [ε, h]
    calc
      ∑ i : Fin n, ε i * (a i : ℤ)
          = (∑ i : Fin n, (a i : ℤ)) -
              2 * ∑ i : Fin n, (if (i : ℕ) ∈ I then (a i : ℤ) else 0) := by
          rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ i ∈ Finset.range n, (a i : ℤ)) - 2 * ((∑ i ∈ I, a i : ℕ) : ℤ) := by
          rw [Fin.sum_univ_eq_sum_range (fun i => (a i : ℤ)) n,
            Fin.sum_univ_eq_sum_range (fun i => if i ∈ I then (a i : ℤ) else 0) n,
            ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr hsub, Nat.cast_sum]

private lemma mem_signedSums_even_sub (a : ℕ → ℕ) (n : ℕ) {z : ℤ} (hz : z ∈ signedSums a n) :
    Even ((∑ i ∈ Finset.range n, (a i : ℤ)) - z) := by
  rcases (mem_signedSums_iff_mem_subsetSums a n z).mp hz with ⟨u, _, rfl⟩
  exact ⟨(u : ℤ), by ring⟩

private lemma minSignedSum_mem (a : ℕ → ℕ) (n : ℕ) :
    ∃ z ∈ signedSums a n, z.natAbs = minSignedSum a n := by
  let S : Set ℕ :=
    {m : ℕ | ∃ ε : Fin n → ℤ, IsSignVec ε ∧ (∑ i : Fin n, ε i * (a i : ℤ)).natAbs = m}
  have hne : S.Nonempty := ⟨_, fun _ => 1, isSignVec_ones n, rfl⟩
  rcases Nat.sInf_mem hne with ⟨ε, hε, hm⟩
  exact ⟨∑ i : Fin n, ε i * (a i : ℤ), ⟨ε, hε, rfl⟩, hm⟩

private lemma minSignedSum_le_of_mem (a : ℕ → ℕ) (n : ℕ) {z : ℤ} (hz : z ∈ signedSums a n) :
    minSignedSum a n ≤ z.natAbs := by
  rcases hz with ⟨ε, hε, rfl⟩
  exact Nat.sInf_le ⟨ε, hε, rfl⟩

private lemma le_minSignedSum_iff (a : ℕ → ℕ) (n B : ℕ) :
    B ≤ minSignedSum a n ↔ ∀ z ∈ signedSums a n, (B : ℤ) ≤ |z| := by
  constructor
  · intro hB z hz
    have h1 : B ≤ z.natAbs := hB.trans (minSignedSum_le_of_mem a n hz)
    have h2 : (B : ℤ) ≤ (z.natAbs : ℤ) := Nat.cast_le.mpr h1
    rwa [Int.natCast_natAbs] at h2
  · intro h
    rcases minSignedSum_mem a n with ⟨z, hz, hmz⟩
    have h1 : (B : ℤ) ≤ (z.natAbs : ℤ) := by
      rw [Int.natCast_natAbs]
      exact h z hz
    rw [← hmz]
    exact Nat.cast_le.mp h1

private lemma minSignedSum_le_iff (a : ℕ → ℕ) (n B : ℕ) :
    minSignedSum a n ≤ B ↔
      ∃ ε : Fin n → ℤ, IsSignVec ε ∧ |∑ i : Fin n, ε i * (a i : ℤ)| ≤ (B : ℤ) := by
  constructor
  · intro hB
    rcases minSignedSum_mem a n with ⟨z, ⟨ε, hε, rfl⟩, hmz⟩
    refine ⟨ε, hε, ?_⟩
    rw [← Int.natCast_natAbs, hmz]
    exact Nat.cast_le.mpr hB
  · rintro ⟨ε, hε, hle⟩
    have h1 : minSignedSum a n ≤ (∑ i : Fin n, ε i * (a i : ℤ)).natAbs :=
      minSignedSum_le_of_mem a n ⟨ε, hε, rfl⟩
    refine h1.trans (Nat.cast_le (α := ℤ).mp ?_)
    rwa [Int.natCast_natAbs]

private lemma mod_two_le_minSignedSum (a : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range n, a i) % 2 ≤ minSignedSum a n := by
  rw [le_minSignedSum_iff]
  intro z hz
  rcases mem_signedSums_even_sub a n hz with ⟨k, hk⟩
  have hcast : ∑ i ∈ Finset.range n, (a i : ℤ) = ((∑ i ∈ Finset.range n, a i : ℕ) : ℤ) :=
    (Nat.cast_sum _ _).symm
  rw [hcast] at hk
  set S : ℕ := ∑ i ∈ Finset.range n, a i
  by_cases hpar : S % 2 = 0
  · simp [hpar]
  · have h1 : S % 2 = 1 := by omega
    have hnz : z ≠ 0 := by
      intro h0
      have : (S : ℤ) = 2 * k := by linarith
      have : (S : ℤ) % 2 = 0 := by omega
      omega
    rw [h1]; exact Int.one_le_abs hnz

private lemma minSignedSum_eq_mod_two_of_mem_signedSums (a : ℕ → ℕ) (n : ℕ)
    (h : (((∑ i ∈ Finset.range n, a i) % 2 : ℕ) : ℤ) ∈ signedSums a n) :
    minSignedSum a n = (∑ i ∈ Finset.range n, a i) % 2 := by
  refine le_antisymm ?_ (mod_two_le_minSignedSum a n)
  simpa only [Int.natAbs_natCast] using minSignedSum_le_of_mem a n h

private lemma minSignedSum_eq_mod_two_of_half_mem (a : ℕ → ℕ) (n : ℕ)
    (h : (∑ i ∈ Finset.range n, a i) / 2 ∈ subsetSums a n) :
    minSignedSum a n = (∑ i ∈ Finset.range n, a i) % 2 := by
  apply minSignedSum_eq_mod_two_of_mem_signedSums
  rw [mem_signedSums_iff_mem_subsetSums]
  refine ⟨(∑ i ∈ Finset.range n, a i) / 2, h, ?_⟩
  have hcast : (∑ i ∈ Finset.range n, (a i : ℤ)) = ((∑ i ∈ Finset.range n, a i : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
  rw [hcast]
  omega

private lemma zero_mem_subsetSums (a : ℕ → ℕ) (n : ℕ) : 0 ∈ subsetSums a n :=
  Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), Finset.sum_empty⟩

private lemma sum_mem_subsetSums (a : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range n, a i) ∈ subsetSums a n :=
  Finset.mem_image.mpr ⟨Finset.range n, Finset.mem_powerset.mpr fun _ hx => hx, rfl⟩

private lemma le_sum_of_mem_subsetSums (a : ℕ → ℕ) (n : ℕ) {u : ℕ} (hu : u ∈ subsetSums a n) :
    u ≤ ∑ i ∈ Finset.range n, a i := by
  rcases Finset.mem_image.mp hu with ⟨I, hI, rfl⟩
  exact Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hI)

private lemma subsetSums_symm (a : ℕ → ℕ) (n : ℕ) {u : ℕ} (hu : u ∈ subsetSums a n) :
    (∑ i ∈ Finset.range n, a i) - u ∈ subsetSums a n := by
  rcases Finset.mem_image.mp hu with ⟨I, hI, rfl⟩
  have hsub : I ⊆ Finset.range n := Finset.mem_powerset.mp hI
  refine Finset.mem_image.mpr ⟨Finset.range n \ I,
    Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
  have hsplit : (∑ i ∈ Finset.range n \ I, a i) + (∑ i ∈ I, a i) = ∑ i ∈ Finset.range n, a i :=
    Finset.sum_sdiff hsub
  omega

private lemma subsetSums_succ (a : ℕ → ℕ) (n : ℕ) :
    subsetSums a (n + 1) = subsetSums a n ∪ (subsetSums a n).image (· + a n) := by
  ext u
  simp only [subsetSums, Finset.mem_union, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨I, hI, rfl⟩
    by_cases hn : n ∈ I
    · right
      refine ⟨∑ i ∈ I.erase n, a i, ⟨I.erase n, ?_, rfl⟩, ?_⟩
      · intro x hx
        have hxI : x ∈ I := Finset.mem_of_mem_erase hx
        have hxn : x ≠ n := Finset.ne_of_mem_erase hx
        have hxr : x < n + 1 := Finset.mem_range.mp (hI hxI)
        exact Finset.mem_range.mpr (by omega)
      · exact Finset.sum_erase_add I a hn
    · left
      refine ⟨I, fun x hx => ?_, rfl⟩
      have hxr : x < n + 1 := Finset.mem_range.mp (hI hx)
      have hxn : x ≠ n := fun heq => hn (heq ▸ hx)
      exact Finset.mem_range.mpr (by omega)
  · rintro (⟨I, hI, rfl⟩ | ⟨_, ⟨I, hI, rfl⟩, rfl⟩)
    · exact ⟨I, fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp (hI hx))),
        rfl⟩
    · have hn : n ∉ I := fun h => (Nat.lt_irrefl n) (Finset.mem_range.mp (hI h))
      refine ⟨insert n I, fun x hx => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hxI
        · exact Finset.mem_range.mpr (Nat.lt_succ_self _)
        · exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp (hI hxI)))
      · rw [Finset.sum_insert hn, add_comm]

private lemma signedSums_add (a : ℕ → ℕ) (m k : ℕ) (z : ℤ) :
    z ∈ signedSums a (m + k) ↔
      ∃ z₁ ∈ signedSums a m, ∃ z₂ ∈ signedSums (fun i => a (m + i)) k, z = z₁ + z₂ := by
  constructor
  · rintro ⟨ε, hε, rfl⟩
    let ε₁ : Fin m → ℤ := fun i => ε (Fin.castAdd k i)
    let ε₂ : Fin k → ℤ := fun j => ε (Fin.natAdd m j)
    refine ⟨∑ i : Fin m, ε₁ i * (a i : ℤ), ⟨ε₁, fun i => hε _, rfl⟩,
      ∑ j : Fin k, ε₂ j * (a (m + j) : ℤ), ⟨ε₂, fun j => hε _, rfl⟩, ?_⟩
    exact Fin.sum_univ_add (fun i : Fin (m + k) => ε i * (a i : ℤ))
  · rintro ⟨_, ⟨ε₁, hε₁, rfl⟩, _, ⟨ε₂, hε₂, rfl⟩, rfl⟩
    let ε : Fin (m + k) → ℤ := Fin.addCases ε₁ ε₂
    have hε : IsSignVec ε := fun i => by
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · simpa [ε] using hε₁ i₁
      · simpa [ε] using hε₂ i₂
    refine ⟨ε, hε, ?_⟩
    rw [Fin.sum_univ_add]
    simp [ε]

private lemma prefixSum_tendsto_atTop {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) :
    Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, a i) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun n => ?_) Filter.tendsto_id
  calc
    n = ∑ _i ∈ Finset.range n, 1 := by simp
    _ ≤ ∑ i ∈ Finset.range n, a i := Finset.sum_le_sum fun i _ => ha i

private lemma prefixSum_pos {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) {n : ℕ} (hn : 1 ≤ n) :
    0 < ∑ i ∈ Finset.range n, (a i : ℝ) := by
  have h0 : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hpos : (0 : ℝ) < (a 0 : ℝ) := Nat.cast_pos.mpr (ha 0)
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (fun i _ => Nat.cast_nonneg (a i)) h0)

/-! ### `stepRatioLimsup` characterizations -/

private lemma stepRatio_nonneg (a : ℕ → ℕ) (n : ℕ) : 0 ≤ stepRatio a n :=
  div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

private lemma stepRatioLimsup_lt_iff (a : ℕ → ℕ) (r : ℝ) :
    stepRatioLimsup a < (r : EReal) ↔ ∃ c : ℝ, c < r ∧ ∀ᶠ n in Filter.atTop, stepRatio a n ≤ c := by
  constructor
  · intro h
    rcases exists_between h with ⟨y, hly, hyr⟩
    have h0le : ((0 : ℝ) : EReal) ≤ stepRatioLimsup a := by
      refine Filter.le_limsup_of_frequently_le (Filter.Eventually.frequently ?_)
      exact Filter.Eventually.of_forall fun n => EReal.coe_le_coe_iff.mpr (stepRatio_nonneg a n)
    have hy_ne_bot : y ≠ ⊥ := by
      intro hb
      rw [hb] at hly
      exact not_lt_bot (lt_of_le_of_lt h0le hly)
    have hy_ne_top : y ≠ ⊤ := ne_top_of_lt hyr
    lift y to ℝ using ⟨hy_ne_top, hy_ne_bot⟩
    refine ⟨y, EReal.coe_lt_coe_iff.mp hyr, ?_⟩
    have hev := Filter.eventually_lt_of_limsup_lt hly
    exact hev.mono fun n hn => (EReal.coe_lt_coe_iff.mp hn).le
  · rintro ⟨c, hcr, hev⟩
    have hle : stepRatioLimsup a ≤ (c : EReal) :=
      Filter.limsup_le_of_le (by isBoundedDefault)
        (hev.mono fun n hn => EReal.coe_le_coe_iff.mpr hn)
    exact lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr hcr)

private lemma stepRatioLimsup_le_of_eventually (a : ℕ → ℕ) (c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, stepRatio a n ≤ c + ε) :
    stepRatioLimsup a ≤ (c : EReal) := by
  refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
  by_cases htop : y = ⊤
  · simp [htop]
  · have hbot : y ≠ ⊥ := ne_bot_of_gt (lt_of_le_of_lt (EReal.bot_lt_coe c).le hy)
    lift y to ℝ using ⟨htop, hbot⟩
    have hcy : c < y := EReal.coe_lt_coe_iff.mp hy
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    refine (h (y - c) (sub_pos.mpr hcy)).mono fun n hn => ?_
    exact EReal.coe_le_coe_iff.mpr (by linarith)

private lemma le_stepRatioLimsup_of_subseq (a : ℕ → ℕ) (c : ℝ) (φ : ℕ → ℕ)
    (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop)
    (hlim : Filter.Tendsto (fun j => stepRatio a (φ j)) Filter.atTop (nhds c)) :
    (c : EReal) ≤ stepRatioLimsup a := by
  refine le_of_forall_lt fun y hy => ?_
  by_cases hbot : y = ⊥
  · rw [hbot]
    refine lt_of_lt_of_le (EReal.bot_lt_coe 0) ?_
    exact Filter.le_limsup_of_frequently_le
      (Filter.Eventually.frequently (Filter.Eventually.of_forall fun n =>
        EReal.coe_le_coe_iff.mpr (stepRatio_nonneg a n)))
  · have htop : y ≠ ⊤ := ne_top_of_lt hy
    lift y to ℝ using ⟨htop, hbot⟩
    have hyc : y < c := EReal.coe_lt_coe_iff.mp hy
    let mid : ℝ := (y + c) / 2
    have hym : y < mid := by dsimp [mid]; linarith
    have hmc : mid < c := by dsimp [mid]; linarith
    have hev : ∀ᶠ j in Filter.atTop, mid ≤ stepRatio a (φ j) :=
      (hlim.eventually (Ioi_mem_nhds hmc)).mono fun j hj => le_of_lt hj
    have hfreq : ∃ᶠ n in Filter.atTop, (mid : EReal) ≤ (stepRatio a n : EReal) := by
      rw [Filter.frequently_atTop]
      intro N
      rcases (hev.and (hφ.eventually_ge_atTop N)).exists with ⟨j, hj1, hj2⟩
      exact ⟨φ j, hj2, EReal.coe_le_coe_iff.mpr hj1⟩
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hym)
      (Filter.le_limsup_of_frequently_le hfreq)

/-! ### Properties of `nearestIntDist` and `latticeDist` -/

private lemma nearestIntDist_eq_abs_sub_round (x : ℝ) :
    nearestIntDist x = |x - (round x : ℝ)| := by
  apply le_antisymm
  · exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun k => abs_nonneg _⟩ (round x)
  · refine le_ciInf fun k => ?_
    have hr : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    by_cases hk : k = round x
    · rw [hk]
    · have hdiff : (1 : ℝ) ≤ |(round x : ℝ) - (k : ℝ)| := by
        have hne : (1 : ℤ) ≤ |round x - k| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hk))
        have hc : ((1 : ℤ) : ℝ) ≤ (|round x - k| : ℤ) := Int.cast_le.mpr hne
        simpa [Int.cast_abs] using hc
      have htri : |(round x : ℝ) - (k : ℝ)| ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := by
        calc
          |(round x : ℝ) - (k : ℝ)| = |((round x : ℝ) - x) + (x - (k : ℝ))| := by ring_nf
          _ ≤ |(round x : ℝ) - x| + |x - (k : ℝ)| := abs_add_le _ _
          _ = |x - (round x : ℝ)| + |x - (k : ℝ)| := by rw [abs_sub_comm]
      linarith

private lemma nearestIntDist_attained (x : ℝ) :
    ∃ k : ℤ, nearestIntDist x = |x - (k : ℝ)| :=
  ⟨round x, nearestIntDist_eq_abs_sub_round x⟩

private lemma nearestIntDist_nonneg (x : ℝ) : 0 ≤ nearestIntDist x := by
  rw [nearestIntDist_eq_abs_sub_round]
  exact abs_nonneg _

private lemma nearestIntDist_le_half (x : ℝ) : nearestIntDist x ≤ 1 / 2 := by
  rw [nearestIntDist_eq_abs_sub_round]
  exact abs_sub_round x

private lemma nearestIntDist_le_abs_sub (x : ℝ) (k : ℤ) :
    nearestIntDist x ≤ |x - (k : ℝ)| :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => abs_nonneg _⟩ k

private lemma nearestIntDist_neg (x : ℝ) : nearestIntDist (-x) = nearestIntDist x := by
  apply le_antisymm
  · rcases nearestIntDist_attained x with ⟨k, hk⟩
    calc
      nearestIntDist (-x) ≤ |-x - ((-k : ℤ) : ℝ)| := nearestIntDist_le_abs_sub (-x) (-k)
      _ = |x - (k : ℝ)| := by
          push_cast
          rw [← abs_neg]
          ring_nf
      _ = nearestIntDist x := hk.symm
  · rcases nearestIntDist_attained (-x) with ⟨k, hk⟩
    calc
      nearestIntDist x ≤ |x - ((-k : ℤ) : ℝ)| := nearestIntDist_le_abs_sub x (-k)
      _ = |-x - (k : ℝ)| := by
          push_cast
          rw [← abs_neg]
          ring_nf
      _ = nearestIntDist (-x) := hk.symm

private lemma nearestIntDist_add_int (x : ℝ) (m : ℤ) :
    nearestIntDist (x + (m : ℝ)) = nearestIntDist x := by
  apply le_antisymm
  · rcases nearestIntDist_attained x with ⟨k, hk⟩
    calc
      nearestIntDist (x + (m : ℝ)) ≤ |x + (m : ℝ) - ((k + m : ℤ) : ℝ)| :=
          nearestIntDist_le_abs_sub _ (k + m)
      _ = |x - (k : ℝ)| := by push_cast; ring_nf
      _ = nearestIntDist x := hk.symm
  · rcases nearestIntDist_attained (x + (m : ℝ)) with ⟨k, hk⟩
    calc
      nearestIntDist x ≤ |x - ((k - m : ℤ) : ℝ)| := nearestIntDist_le_abs_sub _ (k - m)
      _ = |x + (m : ℝ) - (k : ℝ)| := by push_cast; ring_nf
      _ = nearestIntDist (x + (m : ℝ)) := hk.symm

private lemma nearestIntDist_add_le (x y : ℝ) :
    nearestIntDist (x + y) ≤ nearestIntDist x + nearestIntDist y := by
  rcases nearestIntDist_attained x with ⟨k₁, hk₁⟩
  rcases nearestIntDist_attained y with ⟨k₂, hk₂⟩
  calc
    nearestIntDist (x + y) ≤ |x + y - ((k₁ + k₂ : ℤ) : ℝ)| :=
        nearestIntDist_le_abs_sub _ (k₁ + k₂)
    _ = |(x - (k₁ : ℝ)) + (y - (k₂ : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (k₁ : ℝ)| + |y - (k₂ : ℝ)| := abs_add_le _ _
    _ = nearestIntDist x + nearestIntDist y := by rw [hk₁, hk₂]

private lemma nearestIntDist_sub_le (x y : ℝ) :
    nearestIntDist (x - y) ≤ nearestIntDist x + nearestIntDist y := by
  rw [sub_eq_add_neg, ← nearestIntDist_neg y]
  exact nearestIntDist_add_le x (-y)

private lemma nearestIntDist_natMul_le (m : ℕ) (x : ℝ) :
    nearestIntDist ((m : ℝ) * x) ≤ (m : ℝ) * nearestIntDist x := by
  induction m with
  | zero =>
      simp only [Nat.cast_zero, zero_mul]
      simpa using nearestIntDist_le_abs_sub 0 0
  | succ m ih =>
      have h1 : ((m + 1 : ℕ) : ℝ) * x = (m : ℝ) * x + x := by push_cast; ring
      rw [h1]
      calc
        nearestIntDist ((m : ℝ) * x + x)
            ≤ nearestIntDist ((m : ℝ) * x) + nearestIntDist x := nearestIntDist_add_le _ _
        _ ≤ (m : ℝ) * nearestIntDist x + nearestIntDist x := by linarith
        _ = ((m + 1 : ℕ) : ℝ) * nearestIntDist x := by push_cast; ring

private lemma nearestIntDist_eq_of_abs_le_half {x : ℝ} {k : ℤ} (h : |x - (k : ℝ)| ≤ 1 / 2) :
    nearestIntDist x = |x - (k : ℝ)| := by
  apply le_antisymm (nearestIntDist_le_abs_sub x k)
  rcases nearestIntDist_attained x with ⟨m, hm⟩
  rw [hm]
  by_cases hmk : m = k
  · rw [hmk]
  · have h1 : (1 : ℝ) ≤ |(k : ℝ) - (m : ℝ)| := by
      have hne : (1 : ℤ) ≤ |k - m| := Int.one_le_abs (by omega)
      have hc : ((1 : ℤ) : ℝ) ≤ (|k - m| : ℤ) := Int.cast_le.mpr hne
      simpa [Int.cast_abs] using hc
    have htri : |(k : ℝ) - (m : ℝ)| ≤ |x - (k : ℝ)| + |x - (m : ℝ)| := by
      calc
        |(k : ℝ) - (m : ℝ)| = |((k : ℝ) - x) + (x - (m : ℝ))| := by ring_nf
        _ ≤ |(k : ℝ) - x| + |x - (m : ℝ)| := abs_add_le _ _
        _ = |x - (k : ℝ)| + |x - (m : ℝ)| := by rw [abs_sub_comm]
    linarith

private lemma nearestIntDist_natMul_eq (t : ℕ) (x : ℝ)
    (ht : (t : ℝ) * nearestIntDist x ≤ 1 / 2) :
    nearestIntDist ((t : ℝ) * x) = (t : ℝ) * nearestIntDist x := by
  rcases nearestIntDist_attained x with ⟨k, hk⟩
  have h1 : |(t : ℝ) * x - (((t : ℤ) * k : ℤ) : ℝ)| = (t : ℝ) * nearestIntDist x := by
    rw [hk]
    have hsub : (t : ℝ) * x - (((t : ℤ) * k : ℤ) : ℝ) = (t : ℝ) * (x - (k : ℝ)) := by
      push_cast; ring
    rw [hsub, abs_mul, abs_of_nonneg (Nat.cast_nonneg t)]
  rw [← h1]
  exact nearestIntDist_eq_of_abs_le_half (h1.symm ▸ ht)

private lemma nearestIntDist_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < nearestIntDist θ := by
  rcases nearestIntDist_attained θ with ⟨k, hk⟩
  rw [hk]
  refine abs_pos.mpr ?_
  intro hsub
  have heq : θ = (k : ℝ) := sub_eq_zero.mp hsub
  rcases hθ with ⟨h0, h1⟩
  rw [heq] at h0 h1
  have hk0 : (0 : ℤ) < k := by exact_mod_cast h0
  have hk1 : k < (1 : ℤ) := by exact_mod_cast h1
  omega

private lemma nearestIntDist_eq_min_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    nearestIntDist θ = min θ (1 - θ) := by
  rcases hθ with ⟨h0, h1⟩
  by_cases h : θ ≤ 1 / 2
  · have hmin : min θ (1 - θ) = θ := min_eq_left (by linarith)
    rw [hmin]
    have heq := nearestIntDist_eq_of_abs_le_half (x := θ) (k := 0)
      (by rwa [Int.cast_zero, sub_zero, abs_of_nonneg h0])
    simpa [abs_of_nonneg h0] using heq
  · push Not at h
    have hmin : min θ (1 - θ) = 1 - θ := min_eq_right (by linarith)
    rw [hmin]
    have habs : |θ - ((1 : ℤ) : ℝ)| = 1 - θ := by
      rw [Int.cast_one, abs_sub_comm, abs_of_nonneg (by linarith)]
    have heq := nearestIntDist_eq_of_abs_le_half (x := θ) (k := 1) (by rw [habs]; linarith)
    rw [heq, habs]

private lemma latticeDist_eq_mul_nearestIntDist (x : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    latticeDist x μ = μ * nearestIntDist (x / μ) := by
  have hcongr : ∀ k : ℤ, |x - μ * (k : ℝ)| = μ * |x / μ - (k : ℝ)| := by
    intro k
    have h1 : x - μ * (k : ℝ) = μ * (x / μ - (k : ℝ)) := by
      field_simp [hμ.ne']
    rw [h1, abs_mul, abs_of_pos hμ]
  unfold latticeDist nearestIntDist
  simp_rw [hcongr]
  exact (Real.mul_iInf_of_nonneg hμ.le _).symm

private lemma latticeDist_attained (x : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ k : ℤ, latticeDist x μ = |x - μ * (k : ℝ)| ∧ k = round (x / μ) := by
  refine ⟨round (x / μ), ?_, rfl⟩
  rw [latticeDist_eq_mul_nearestIntDist x hμ, nearestIntDist_eq_abs_sub_round]
  have h1 : x - μ * (round (x / μ) : ℝ) = μ * (x / μ - (round (x / μ) : ℝ)) := by
    field_simp [hμ.ne']
  rw [h1, abs_mul, abs_of_pos hμ]

private lemma latticeDist_nonneg (x : ℝ) {μ : ℝ} (hμ : 0 < μ) : 0 ≤ latticeDist x μ := by
  rw [latticeDist_eq_mul_nearestIntDist x hμ]
  exact mul_nonneg hμ.le (nearestIntDist_nonneg _)

private lemma latticeDist_le_half_mul (x : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    latticeDist x μ ≤ μ / 2 := by
  rw [latticeDist_eq_mul_nearestIntDist x hμ]
  have h := nearestIntDist_le_half (x / μ)
  nlinarith

private lemma latticeDist_lipschitz (x : ℝ) {μ₁ μ₂ : ℝ} (h₁ : 0 < μ₁) (h₂ : 0 < μ₂)
    (hx : 0 ≤ x) :
    |latticeDist x μ₁ - latticeDist x μ₂| ≤ (x / min μ₁ μ₂ + 1) * |μ₁ - μ₂| := by
  have hwlog : ∀ a b : ℝ, 0 < a → 0 < b →
      latticeDist x b - latticeDist x a ≤ (x / min a b + 1) * |a - b| := by
    intro a b ha hb
    rcases latticeDist_attained x ha with ⟨k, hk, _⟩
    have hlb : latticeDist x b ≤ |x - b * (k : ℝ)| :=
      ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => abs_nonneg _⟩ k
    have htri : |x - b * (k : ℝ)| ≤ |x - a * (k : ℝ)| + |(k : ℝ)| * |a - b| := by
      calc
        |x - b * (k : ℝ)| = |(x - a * (k : ℝ)) + (k : ℝ) * (a - b)| := by ring_nf
        _ ≤ |x - a * (k : ℝ)| + |(k : ℝ) * (a - b)| := abs_add_le _ _
        _ = |x - a * (k : ℝ)| + |(k : ℝ)| * |a - b| := by rw [abs_mul]
    have hkle : latticeDist x a ≤ a / 2 := latticeDist_le_half_mul x ha
    have hak : a * |(k : ℝ)| ≤ x + a / 2 := by
      have h2 : |a * (k : ℝ)| ≤ |x| + |x - a * (k : ℝ)| := by
        calc
          |a * (k : ℝ)| = |x - (x - a * (k : ℝ))| := by ring_nf
          _ ≤ |x| + |x - a * (k : ℝ)| := abs_sub _ _
      rw [abs_mul, abs_of_pos ha, abs_of_nonneg hx, ← hk] at h2
      linarith
    have hkbound : |(k : ℝ)| ≤ x / min a b + 1 := by
      have hk1 : |(k : ℝ)| ≤ x / a + 1 / 2 := by
        have hdiv : a * |(k : ℝ)| / a ≤ (x + a / 2) / a :=
          div_le_div_of_nonneg_right hak ha.le
        rw [mul_div_cancel_left₀ _ ha.ne', add_div, div_div_cancel_left' ha.ne'] at hdiv
        linarith
      have hxmin : x / a ≤ x / min a b :=
        div_le_div_of_nonneg_left hx (lt_min ha hb) (min_le_left a b)
      linarith
    have hmul : |(k : ℝ)| * |a - b| ≤ (x / min a b + 1) * |a - b| :=
      mul_le_mul_of_nonneg_right hkbound (abs_nonneg _)
    linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h := hwlog μ₁ μ₂ h₁ h₂
    linarith
  · have h := hwlog μ₂ μ₁ h₂ h₁
    rw [min_comm μ₂ μ₁, abs_sub_comm μ₂ μ₁] at h
    linarith

private lemma continuousOn_latticeDist_sum (a : ℕ → ℕ) (N : ℕ) :
    ContinuousOn (fun μ : ℝ => ∑ i ∈ Finset.range N, latticeDist (a i : ℝ) μ) (Set.Ioi 0) := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  intro μ₀ hμ₀
  have hpos : 0 < μ₀ := hμ₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let C : ℝ := (a i : ℝ) / (μ₀ / 2) + 1
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨min (μ₀ / 2) (ε / (2 * C)), lt_min (half_pos hpos) (div_pos hε (by positivity)), ?_⟩
  intro μ hμ hdist
  rw [Real.dist_eq] at hdist ⊢
  have h1 : |μ - μ₀| < μ₀ / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
  have h2 : |μ - μ₀| < ε / (2 * C) := lt_of_lt_of_le hdist (min_le_right _ _)
  have hμ_ge : μ₀ / 2 ≤ min μ μ₀ := by
    refine le_min ?_ (by linarith)
    rw [abs_lt] at h1
    linarith
  have hlip := latticeDist_lipschitz (a i : ℝ) (show 0 < μ from hμ) hpos (Nat.cast_nonneg _)
  have hcoef : (a i : ℝ) / min μ μ₀ + 1 ≤ C := by
    dsimp [C]
    have hdiv : (a i : ℝ) / min μ μ₀ ≤ (a i : ℝ) / (μ₀ / 2) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (half_pos hpos) hμ_ge
    linarith
  calc
    |latticeDist (a i : ℝ) μ - latticeDist (a i : ℝ) μ₀|
        ≤ C * |μ - μ₀| := hlip.trans (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _))
    _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left h2.le hC.le
    _ = ε / 2 := by field_simp [hC.ne']
    _ < ε := half_lt_self hε

private lemma hasDiophantineDivergence_iff_nearestInt (a : ℕ → ℕ) :
    HasDiophantineDivergence a ↔
      ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ¬ Summable (fun n : ℕ => nearestIntDist (θ * (a n : ℝ))) := by
  constructor
  · intro h θ hθ hsum
    rcases hθ with ⟨h0, h1⟩
    let μ : ℝ := 1 / θ
    have hμ : 1 < μ := one_lt_one_div h0 h1
    apply h μ hμ
    have heq : (fun n : ℕ => latticeDist (a n : ℝ) μ) =
        fun n : ℕ => μ * nearestIntDist (θ * (a n : ℝ)) := by
      ext n
      rw [latticeDist_eq_mul_nearestIntDist _ (by linarith)]
      have hdiv : (a n : ℝ) / μ = θ * (a n : ℝ) := by
        dsimp [μ]
        field_simp [h0.ne']
      rw [hdiv]
    rw [heq]
    exact hsum.mul_left μ
  · intro h μ hμ hsum
    have hpos : 0 < μ := by linarith
    let θ : ℝ := 1 / μ
    have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨one_div_pos.mpr hpos, div_lt_one hpos |>.mpr hμ⟩
    apply h θ hθ
    have heq : (fun n : ℕ => nearestIntDist (θ * (a n : ℝ))) =
        fun n : ℕ => (1 / μ) * latticeDist (a n : ℝ) μ := by
      ext n
      rw [latticeDist_eq_mul_nearestIntDist _ hpos]
      have hdiv : (a n : ℝ) / μ = θ * (a n : ℝ) := by
        dsimp [θ]
        ring
      rw [hdiv]
      field_simp [hpos.ne']
    rw [heq]
    exact hsum.mul_left (1 / μ)

private lemma hasL2_imp_hasL1 {a : ℕ → ℕ} (h : HasL2DiophantineDivergence a) :
    HasDiophantineDivergence a := by
  intro μ hμ hsum
  apply h μ hμ
  have hpos : 0 < μ := by linarith
  have hle : ∀ n : ℕ, latticeDist (a n : ℝ) μ ^ 2 ≤ (μ / 2) * latticeDist (a n : ℝ) μ := by
    intro n
    have h1 := latticeDist_le_half_mul (a n : ℝ) hpos
    have h2 := latticeDist_nonneg (a n : ℝ) hpos
    nlinarith
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle (hsum.mul_left (μ / 2))

private lemma hasL2_of_nearestInt_sq {a : ℕ → ℕ}
    (h : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ¬ Summable (fun n : ℕ => nearestIntDist (θ * (a n : ℝ)) ^ 2)) :
    HasL2DiophantineDivergence a := by
  intro μ hμ hsum
  have hpos : 0 < μ := by linarith
  let θ : ℝ := 1 / μ
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨one_div_pos.mpr hpos, (div_lt_one hpos).mpr hμ⟩
  apply h θ hθ
  have heq : (fun n : ℕ => nearestIntDist (θ * (a n : ℝ)) ^ 2) =
      fun n : ℕ => (1 / μ ^ 2) * latticeDist (a n : ℝ) μ ^ 2 := by
    ext n
    rw [latticeDist_eq_mul_nearestIntDist _ hpos]
    have hdiv : (a n : ℝ) / μ = θ * (a n : ℝ) := by dsimp [θ]; ring
    rw [hdiv, mul_pow]
    field_simp [hpos.ne']
  rw [heq]
  exact hsum.mul_left (1 / μ ^ 2)

private lemma single_scale_obstruction_aux (a : ℕ → ℕ) {μ : ℝ} (hμ : 1 < μ)
    (hsum : Summable (fun n : ℕ => latticeDist (a n : ℝ) μ))
    (hlt : (∑' n : ℕ, latticeDist (a n : ℝ) μ) < μ - 1)
    (hodd : ∃ᶠ n in Filter.atTop, Odd (round ((a n : ℝ) / μ))) :
    ∃ᶠ n in Filter.atTop, 2 ≤ minSignedSum a n := by
  have hpos : 0 < μ := by linarith
  rw [Filter.frequently_atTop] at hodd ⊢
  intro N
  rcases hodd (N + 1) with ⟨m, hmN, hmodd⟩
  let q : ℕ → ℤ := fun i => round ((a i : ℝ) / μ)
  have hchoose : ∃ n : ℕ, N ≤ n ∧ Odd (∑ i ∈ Finset.range n, q i) := by
    by_cases hpar : Odd (∑ i ∈ Finset.range m, q i)
    · exact ⟨m, by omega, hpar⟩
    · refine ⟨m + 1, by omega, ?_⟩
      rw [Finset.sum_range_succ]
      have hev : Even (∑ i ∈ Finset.range m, q i) := Int.not_odd_iff_even.mp hpar
      exact hev.add_odd hmodd
  rcases hchoose with ⟨n, hnN, hnodd⟩
  refine ⟨n, hnN, (le_minSignedSum_iff a n 2).mpr ?_⟩
  rintro _ ⟨ε, hε, rfl⟩
  have hqodd : Odd (∑ i : Fin n, ε i * q i) := by
    have hdiff : Even ((∑ i : Fin n, ε i * q i) - (∑ i : Fin n, q i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.even_sum _ fun i _ => ?_
      rcases hε i with h | h
      · rw [h]
        exact ⟨-q i, by ring⟩
      · rw [h, one_mul, sub_self]
        exact ⟨0, rfl⟩
    rw [Fin.sum_univ_eq_sum_range q n] at hdiff
    rcases hdiff with ⟨r, hr⟩
    rcases hnodd with ⟨s, hs⟩
    exact ⟨r + s, by omega⟩
  have hqabs : (1 : ℝ) ≤ |(∑ i : Fin n, ε i * q i : ℤ)| := by
    have hne : (∑ i : Fin n, ε i * q i) ≠ 0 := by
      rintro h0
      rw [h0] at hqodd
      exact Int.not_even_iff_odd.mpr hqodd ⟨0, rfl⟩
    have h1 : (1 : ℤ) ≤ |∑ i : Fin n, ε i * q i| := Int.one_le_abs hne
    exact_mod_cast h1
  have herr : |∑ i : Fin n, (ε i : ℝ) * ((a i : ℝ) - μ * (q i : ℝ))| ≤
      ∑' k : ℕ, latticeDist (a k : ℝ) μ := by
    calc
      |∑ i : Fin n, (ε i : ℝ) * ((a i : ℝ) - μ * (q i : ℝ))|
          ≤ ∑ i : Fin n, |(ε i : ℝ) * ((a i : ℝ) - μ * (q i : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, latticeDist (a i : ℝ) μ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have habs : |(ε i : ℝ)| = 1 := by exact_mod_cast abs_of_isSignVec hε i
          rw [abs_mul, habs, one_mul]
          rcases latticeDist_attained (a i : ℝ) hpos with ⟨k, hk, hkr⟩
          rw [hk, hkr]
      _ = ∑ i ∈ Finset.range n, latticeDist (a i : ℝ) μ :=
          Fin.sum_univ_eq_sum_range (fun i => latticeDist (a i : ℝ) μ) n
      _ ≤ ∑' k : ℕ, latticeDist (a k : ℝ) μ :=
          hsum.sum_le_tsum (Finset.range n) fun k _ => latticeDist_nonneg _ hpos
  have hdecomp : ((∑ i : Fin n, ε i * (a i : ℤ) : ℤ) : ℝ) =
      μ * ((∑ i : Fin n, ε i * q i : ℤ) : ℝ) +
        ∑ i : Fin n, (ε i : ℝ) * ((a i : ℝ) - μ * (q i : ℝ)) := by
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hgt : (1 : ℝ) < |((∑ i : Fin n, ε i * (a i : ℤ) : ℤ) : ℝ)| := by
    have hmain : μ ≤ |μ * ((∑ i : Fin n, ε i * q i : ℤ) : ℝ)| := by
      rw [abs_mul, abs_of_pos hpos, ← Int.cast_abs]
      exact le_mul_of_one_le_right hpos.le hqabs
    have htri : |μ * ((∑ i : Fin n, ε i * q i : ℤ) : ℝ)| ≤
        |((∑ i : Fin n, ε i * (a i : ℤ) : ℤ) : ℝ)| +
          |∑ i : Fin n, (ε i : ℝ) * ((a i : ℝ) - μ * (q i : ℝ))| := by
      have hsub : μ * ((∑ i : Fin n, ε i * q i : ℤ) : ℝ) =
          ((∑ i : Fin n, ε i * (a i : ℤ) : ℤ) : ℝ) -
            ∑ i : Fin n, (ε i : ℝ) * ((a i : ℝ) - μ * (q i : ℝ)) := by linarith
      exact hsub ▸ abs_sub _ _
    linarith
  have hgtZ : (1 : ℤ) < |∑ i : Fin n, ε i * (a i : ℤ)| := by
    rw [← Int.cast_abs] at hgt
    exact_mod_cast hgt
  omega

private lemma uniform_compact_divergence {a : ℕ → ℕ} (hd : HasDiophantineDivergence a)
    {μ₁ μ₂ : ℝ} (h₁ : 1 < μ₁) (_ : μ₁ ≤ μ₂) (C : ℝ) :
    ∀ᶠ n in Filter.atTop, ∀ μ ∈ Set.Icc μ₁ μ₂,
      C < ∑ i ∈ Finset.range n, latticeDist (a i : ℝ) μ := by
  let F : ℕ → ℝ → ℝ := fun n μ => ∑ i ∈ Finset.range n, latticeDist (a i : ℝ) μ
  let U : ℕ → Set ℝ := fun n => {μ : ℝ | C < F n μ}
  have hpt : ∀ μ ∈ Set.Icc μ₁ μ₂, ∃ n : ℕ, C < F n μ := by
    intro μ hμ
    have h1μ : 1 < μ := lt_of_lt_of_le h₁ hμ.1
    have hnot : ¬ Summable (fun n => latticeDist (a n : ℝ) μ) := hd μ h1μ
    by_contra hall
    push Not at hall
    exact hnot (summable_of_sum_range_le
      (fun n => latticeDist_nonneg _ (by linarith)) hall)
  have hmono : ∀ {m n : ℕ}, m ≤ n → ∀ μ ∈ Set.Icc μ₁ μ₂, F m μ ≤ F n μ := by
    intro m n hmn μ hμ
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
      fun i _ _ => latticeDist_nonneg _ (by linarith [hμ.1])
  have hcover : Set.Icc μ₁ μ₂ ⊆ ⋃ n : ℕ, interior (Set.Ioi (0 : ℝ) ∩ U n) := by
    intro μ hμ
    rcases hpt μ hμ with ⟨n, hn⟩
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    have hpos : (0 : ℝ) < μ := by linarith [hμ.1]
    have hcont : ContinuousWithinAt (F n) (Set.Ioi 0) μ :=
      (continuousOn_latticeDist_sum a n) μ hpos
    have hev : ∀ᶠ y in nhdsWithin μ (Set.Ioi 0), C < F n y :=
      hcont.eventually (Ioi_mem_nhds hn)
    rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds hpos)] at hev
    have hmem : Set.Ioi (0 : ℝ) ∩ U n ∈ nhds μ :=
      Filter.inter_mem (isOpen_Ioi.mem_nhds hpos) hev
    exact mem_interior_iff_mem_nhds.mpr hmem
  rcases isCompact_Icc.elim_finite_subcover (fun n => interior (Set.Ioi 0 ∩ U n))
      (fun _ => isOpen_interior) hcover with ⟨T, hT⟩
  let N : ℕ := T.sup id
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn μ hμ => ?_⟩
  have hmem := hT hμ
  simp only [Set.mem_iUnion] at hmem
  rcases hmem with ⟨m, hmT, hmU⟩
  have hlt : C < F m μ := (interior_subset hmU).2
  have hmn : m ≤ n := (Finset.le_sup (f := id) hmT).trans hn
  exact lt_of_lt_of_le hlt (hmono hmn μ hμ)

/-! ### Section 2: Monotone gap-slack contraction and boundedness dichotomy at `limsup = 1` -/

private lemma hasGapSlackAtMost_self (a : ℕ → ℕ) (n : ℕ) :
    HasGapSlackAtMost (subsetSums a n) (∑ i ∈ Finset.range n, a i)
      (∑ i ∈ Finset.range n, a i) :=
  ⟨zero_mem_subsetSums a n, sum_mem_subsetSums a n,
    fun _ hp => le_sum_of_mem_subsetSums a n hp,
    fun u hu => ⟨0, zero_mem_subsetSums a n, Nat.zero_le u, by omega⟩⟩

private lemma hasGapSlackAtMost_step {P : Finset ℕ} {S G x : ℕ}
    (hP : HasGapSlackAtMost P S G) (hx : x ≤ S + G + 1) :
    HasGapSlackAtMost (P ∪ P.image (· + x)) (S + x) G := by
  rcases hP with ⟨h0, hS, hle, hgap⟩
  refine ⟨Finset.mem_union_left _ h0,
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨S, hS, rfl⟩), ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · exact (hle p hp1).trans (Nat.le_add_right S x)
    · rcases Finset.mem_image.mp hp2 with ⟨q, hq, rfl⟩
      exact Nat.add_le_add_right (hle q hq) x
  · intro u hu
    by_cases huS : u ≤ S
    · rcases hgap u huS with ⟨p, hp, h1, h2⟩
      exact ⟨p, Finset.mem_union_left _ hp, h1, h2⟩
    · by_cases hux : x ≤ u
      · rcases hgap (u - x) (by omega) with ⟨p, hp, h1, h2⟩
        exact ⟨p + x, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩),
          by omega, by omega⟩
      · exact ⟨S, Finset.mem_union_left _ hS, by omega, by omega⟩

private lemma maxHoleRun_spec (a : ℕ → ℕ) (n : ℕ) :
    HasGapSlackAtMost (subsetSums a n) (∑ i ∈ Finset.range n, a i) (maxHoleRun a n) := by
  exact Nat.sInf_mem (s := {G : ℕ | HasGapSlackAtMost (subsetSums a n)
    (∑ i ∈ Finset.range n, a i) G}) ⟨_, hasGapSlackAtMost_self a n⟩

private lemma maxHoleRun_succ_le (a : ℕ → ℕ) (n : ℕ)
    (h : a n ≤ (∑ i ∈ Finset.range n, a i) + 1) :
    maxHoleRun a (n + 1) ≤ maxHoleRun a n := by
  refine Nat.sInf_le ?_
  rw [subsetSums_succ, Finset.sum_range_succ]
  exact hasGapSlackAtMost_step (maxHoleRun_spec a n) (by omega)

private lemma minSignedSum_le_maxHoleRun_succ (a : ℕ → ℕ) (n : ℕ) :
    minSignedSum a n ≤ maxHoleRun a n + 1 := by
  let S : ℕ := ∑ i ∈ Finset.range n, a i
  let G : ℕ := maxHoleRun a n
  have hG : HasGapSlackAtMost (subsetSums a n) S G := maxHoleRun_spec a n
  let P_lo : Finset ℕ := (subsetSums a n).filter (fun p => p ≤ S / 2)
  have hne : P_lo.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨hG.1, Nat.zero_le _⟩⟩
  let p : ℕ := P_lo.max' hne
  have hp_mem : p ∈ subsetSums a n := (Finset.mem_filter.mp (Finset.max'_mem P_lo hne)).1
  have hp_le : p ≤ S / 2 := (Finset.mem_filter.mp (Finset.max'_mem P_lo hne)).2
  have hp_max : ∀ r ∈ subsetSums a n, r ≤ S / 2 → r ≤ p :=
    fun r hr1 hr2 => Finset.le_max' P_lo r (Finset.mem_filter.mpr ⟨hr1, hr2⟩)
  have hdist : S / 2 ≤ p + G := by
    rcases hG.2.2.2 (S / 2) (Nat.div_le_self S 2) with ⟨r, hr, hr1, hr2⟩
    have hrp : r ≤ p := hp_max r hr hr1
    omega
  by_cases h1 : S - 2 * p ≤ G + 1
  · have hmem : (S : ℤ) - 2 * (p : ℤ) ∈ signedSums a n :=
      (mem_signedSums_iff_mem_subsetSums a n _).mpr ⟨p, hp_mem, by simp [S, Nat.cast_sum]⟩
    exact (minSignedSum_le_of_mem a n hmem).trans (by omega)
  · have hltS : p + G + 1 ≤ S := by omega
    rcases hG.2.2.2 (p + G + 1) hltS with ⟨q, hq, hq1, hq2⟩
    have hqgt : S / 2 < q := by
      by_contra hqle
      have hqp : q ≤ p := hp_max q hq (by omega)
      omega
    have hmem : (S : ℤ) - 2 * (q : ℤ) ∈ signedSums a n :=
      (mem_signedSums_iff_mem_subsetSums a n _).mpr ⟨q, hq, by simp [S, Nat.cast_sum]⟩
    exact (minSignedSum_le_of_mem a n hmem).trans (by omega)

private lemma core_interval_step {a : ℕ → ℕ} {n g : ℕ}
    (hcore : ∀ u ∈ Finset.Icc g ((∑ i ∈ Finset.range n, a i) - g), u ∈ subsetSums a n)
    (ha : a n + 2 * g ≤ (∑ i ∈ Finset.range n, a i) + 1) :
    ∀ u ∈ Finset.Icc g ((∑ i ∈ Finset.range (n + 1), a i) - g), u ∈ subsetSums a (n + 1) := by
  let S : ℕ := ∑ i ∈ Finset.range n, a i
  intro u hu
  rw [Finset.sum_range_succ] at hu
  rcases Finset.mem_Icc.mp hu with ⟨hug, huS⟩
  rw [subsetSums_succ]
  by_cases hle : u ≤ S - g
  · exact Finset.mem_union_left _ (hcore u (Finset.mem_Icc.mpr ⟨hug, hle⟩))
  · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u - a n, ?_, by omega⟩)
    exact hcore (u - a n) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

private lemma unbounded_of_stepRatioLimsup_gt_one {a : ℕ → ℕ} (ha : ∀ n, 0 < a n)
    (hgt : (1 : EReal) < stepRatioLimsup a) :
    ∀ B : ℕ, ∃ᶠ n in Filter.atTop, B ≤ minSignedSum a n := by
  rcases exists_between hgt with ⟨y, h1y, hyl⟩
  have hbot : y ≠ ⊥ := ne_bot_of_gt h1y
  by_cases htop : y = ⊤
  · intro B
    have htop_ls : ((2 : ℝ) : EReal) < stepRatioLimsup a :=
      lt_of_lt_of_le (by rw [htop]; exact EReal.coe_lt_top 2) hyl.le
    have hfreq : ∃ᶠ n in Filter.atTop, ((2 : ℝ) : EReal) < (stepRatio a n : EReal) :=
      Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) htop_ls
    have hS := (prefixSum_tendsto_atTop ha).eventually_ge_atTop (B + 1)
    have hfreq2 := hfreq.and_eventually (hS.and (Filter.eventually_ge_atTop 1))
    rw [Filter.frequently_atTop] at hfreq2 ⊢
    intro M
    rcases hfreq2 M with ⟨n, hnM, hr, hSB, hn1⟩
    refine ⟨n + 1, by omega, ?_⟩
    have hr' : (2 : ℝ) < stepRatio a n := EReal.coe_lt_coe_iff.mp hr
    have hpos := prefixSum_pos ha hn1
    have han : 2 * (∑ i ∈ Finset.range n, (a i : ℝ)) < (a n : ℝ) := (lt_div_iff₀ hpos).mp hr'
    have hanN : 2 * (∑ i ∈ Finset.range n, a i) < a n := by
      exact_mod_cast (by simpa [Nat.cast_sum] using han :
        ((2 * ∑ i ∈ Finset.range n, a i : ℕ) : ℝ) < (a n : ℝ))
    refine (Nat.le_succ B).trans (hSB.trans ?_)
    rw [le_minSignedSum_iff]
    intro z hz
    rcases (signedSums_add a n 1 z).mp hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    have hz₁_le := abs_le_sum_of_mem_signedSums a n hz₁
    rcases hz₂ with ⟨ε₂, hε₂, rfl⟩
    have hz₂_abs : |∑ i : Fin 1, ε₂ i * (a (n + i) : ℤ)| = (a n : ℤ) := by
      simp only [Fin.sum_univ_one, Fin.val_zero, add_zero, abs_mul, abs_of_isSignVec hε₂ 0,
        one_mul, Nat.abs_cast]
    have htri : (a n : ℤ) ≤ |z₁ + ∑ i : Fin 1, ε₂ i * (a (n + i) : ℤ)| + |z₁| := by
      have h := abs_sub (z₁ + ∑ i : Fin 1, ε₂ i * (a (n + i) : ℤ)) z₁
      rw [add_sub_cancel_left, hz₂_abs] at h
      exact h
    have hScast : (∑ i ∈ Finset.range n, (a i : ℤ)) = ((∑ i ∈ Finset.range n, a i : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
    rw [hScast] at hz₁_le
    have hsub : ((∑ i ∈ Finset.range n, a i : ℕ) : ℤ) ≤
        |z₁ + ∑ i : Fin 1, ε₂ i * (a (n + i) : ℤ)| := by omega
    exact hsub
  · lift y to ℝ using ⟨htop, hbot⟩
    have h1y' : (1 : ℝ) < y := EReal.coe_lt_coe_iff.mp h1y
    intro B
    have hfreq : ∃ᶠ n in Filter.atTop, (y : EReal) < (stepRatio a n : EReal) :=
      Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hyl
    let N₀ : ℕ := ⌈((B : ℝ) + 1) / (y - 1)⌉₊ + 1
    have hS := (prefixSum_tendsto_atTop ha).eventually_ge_atTop N₀
    have hfreq2 := hfreq.and_eventually (hS.and (Filter.eventually_ge_atTop 1))
    rw [Filter.frequently_atTop] at hfreq2 ⊢
    intro M
    rcases hfreq2 M with ⟨n, hnM, hr, hSN, hn1⟩
    refine ⟨n + 1, by omega, (le_minSignedSum_iff a (n + 1) B).mpr ?_⟩
    have hr' : y < stepRatio a n := EReal.coe_lt_coe_iff.mp hr
    have hpos := prefixSum_pos ha hn1
    have han : y * (∑ i ∈ Finset.range n, (a i : ℝ)) < (a n : ℝ) := (lt_div_iff₀ hpos).mp hr'
    have hgap : (B : ℝ) ≤ (a n : ℝ) - (∑ i ∈ Finset.range n, (a i : ℝ)) := by
      have h1 : ((B : ℝ) + 1) / (y - 1) ≤ (N₀ : ℝ) := by
        dsimp [N₀]
        exact (Nat.le_ceil _).trans (by norm_num)
      have h2 : (N₀ : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by
        rw [← Nat.cast_sum]
        exact Nat.cast_le.mpr hSN
      have h3 : (B : ℝ) + 1 ≤ (y - 1) * (∑ i ∈ Finset.range n, (a i : ℝ)) :=
        (by have h3 := (div_le_iff₀ (sub_pos.mpr h1y')).mp (h1.trans h2); linarith)
      linarith
    have hgapZ : (B : ℤ) ≤ (a n : ℤ) - (∑ i ∈ Finset.range n, (a i : ℤ)) := by
      have hcast : ((B : ℤ) : ℝ) ≤ (((a n : ℤ) - ∑ i ∈ Finset.range n, (a i : ℤ) : ℤ) : ℝ) := by
        push_cast
        exact hgap
      exact Int.cast_le.mp hcast
    intro z hz
    rcases (signedSums_add a n 1 z).mp hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    have hz₁_le := abs_le_sum_of_mem_signedSums a n hz₁
    rcases hz₂ with ⟨ε₂, hε₂, rfl⟩
    have hz₂_abs : |∑ i : Fin 1, ε₂ i * (a (n + i) : ℤ)| = (a n : ℤ) := by
      simp only [Fin.sum_univ_one, Fin.val_zero, add_zero, abs_mul, abs_of_isSignVec hε₂ 0,
        one_mul, Nat.abs_cast]
    have htri : (a n : ℤ) ≤ |z₁ + ∑ i : Fin 1, ε₂ i * (a (n + i) : ℤ)| + |z₁| := by
      have h := abs_sub (z₁ + ∑ i : Fin 1, ε₂ i * (a (n + i) : ℤ)) z₁
      rw [add_sub_cancel_left, hz₂_abs] at h
      exact h
    linarith

/- Critical `limsup = 1` unbounded strictly-increasing `L²`-divergent sequence:
   triples `(m_j, m_j + 1, S + j + 2)` where `m_j = S_prev + 1`. -/
private def critState : ℕ → ℕ × ℕ
  | 0 => (1, 2)
  | j + 1 =>
      let prev := critState j
      let m := prev.1 + 1
      let s2 := prev.1 + m + (m + 1)
      let jump := s2 + (j + 2)
      (s2 + jump, jump)

private def critSeq (n : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | k + 1 =>
      let j := k / 3
      let r := k % 3
      let prev := (critState j).1
      let m := prev + 1
      if r = 0 then m
      else if r = 1 then m + 1
      else prev + m + (m + 1) + (j + 2)

private lemma critState_fst (j : ℕ) :
    (critState j).1 = ∑ i ∈ Finset.range (3 * j + 1), critSeq i := by
  induction j with
  | zero => simp [critState, critSeq]
  | succ j ih =>
      have hr0 : (3 * j) / 3 = j ∧ (3 * j) % 3 = 0 := ⟨by omega, by omega⟩
      have hr1 : (3 * j + 1) / 3 = j ∧ (3 * j + 1) % 3 = 1 := ⟨by omega, by omega⟩
      have hr2 : (3 * j + 2) / 3 = j ∧ (3 * j + 2) % 3 = 2 := ⟨by omega, by omega⟩
      have hsum : ∑ i ∈ Finset.range (3 * (j + 1) + 1), critSeq i =
          (∑ i ∈ Finset.range (3 * j + 1), critSeq i) +
            critSeq (3 * j + 1) + critSeq (3 * j + 2) + critSeq (3 * j + 3) := by
        have h3 : 3 * (j + 1) + 1 = (3 * j + 1) + 1 + 1 + 1 := by omega
        rw [h3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      rw [hsum, ← ih]
      have ha1 : critSeq (3 * j + 1) = (critState j).1 + 1 := by
        simp [critSeq, hr0.1, hr0.2]
      have ha2 : critSeq (3 * j + 2) = (critState j).1 + 2 := by
        simp [critSeq, hr1.1, hr1.2]
      have ha3 : critSeq (3 * j + 3) = 3 * (critState j).1 + 3 + (j + 2) := by
        have h33 : 3 * j + 3 = (3 * j + 2) + 1 := by omega
        rw [h33]; simp [critSeq, hr2.1, hr2.2]; ring
      rw [ha1, ha2, ha3]
      simp only [critState]
      ring

private lemma critState_pos (j : ℕ) : j + 1 ≤ (critState j).1 := by
  induction j with
  | zero => simp [critState]
  | succ j ih =>
      simp only [critState]
      omega

private lemma critState_exp (j : ℕ) : 3 ^ j ≤ (critState j).1 := by
  induction j with
  | zero => simp [critState]
  | succ j ih =>
      simp only [critState]
      omega

private lemma critSeq_properties :
    (∀ n, 0 < critSeq n) ∧ StrictMono critSeq ∧
      HasDiophantineDivergence critSeq ∧ HasL2DiophantineDivergence critSeq ∧
      stepRatioLimsup critSeq = (1 : EReal) ∧
      (∀ B : ℕ, ∃ᶠ n in Filter.atTop, B ≤ minSignedSum critSeq n) := by
  have hstep : ∀ n, critSeq n < critSeq (n + 1) := by
    intro n
    match n with
    | 0 => simp [critSeq, critState]
    | k + 1 =>
        let j := k / 3
        have hpos : 1 ≤ (critState j).1 := (Nat.le_add_left 1 j).trans (critState_pos j)
        by_cases h0 : k % 3 = 0
        · have hk1 : (k + 1) / 3 = j ∧ (k + 1) % 3 = 1 := ⟨by omega, by omega⟩
          simp only [critSeq, h0, hk1.1, hk1.2, ↓reduceIte]
          change (critState j).1 + 1 < (critState j).1 + 1 + 1
          omega
        · by_cases h1 : k % 3 = 1
          · have hk1 : (k + 1) / 3 = j ∧ (k + 1) % 3 = 2 := ⟨by omega, by omega⟩
            simp only [critSeq, h1, hk1.1, hk1.2, ↓reduceIte]
            change (critState j).1 + 1 + 1 <
              (critState j).1 + ((critState j).1 + 1) + ((critState j).1 + 1 + 1) + (j + 2)
            omega
          · have h2 : k % 3 = 2 := by omega
            have hk1 : (k + 1) / 3 = j + 1 ∧ (k + 1) % 3 = 0 := ⟨by omega, by omega⟩
            simp only [critSeq, h2, hk1.1, hk1.2, ↓reduceIte, critState]
            change (critState j).1 + ((critState j).1 + 1) + ((critState j).1 + 1 + 1) + (j + 2) <
              _
            omega
  have hstrict : StrictMono critSeq := strictMono_nat_of_lt_succ hstep
  have hpos : ∀ n, 0 < critSeq n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [critSeq]
    · exact lt_trans (by simp [critSeq]) (hstrict hn)
  have hL2 : HasL2DiophantineDivergence critSeq := by
    refine hasL2_of_nearestInt_sq fun θ hθ hsum => ?_
    have hδ : 0 < nearestIntDist θ := nearestIntDist_pos_of_mem_Ioo hθ
    have h1 : Summable (fun j : ℕ => nearestIntDist (θ * (critSeq (3 * j + 1) : ℝ)) ^ 2) :=
      hsum.comp_injective fun a b hab => by omega
    have h2 : Summable (fun j : ℕ => nearestIntDist (θ * (critSeq (3 * j + 2) : ℝ)) ^ 2) :=
      hsum.comp_injective fun a b hab => by omega
    have h12 := (h1.add h2).tendsto_atTop_zero
    have hlb : ∀ j : ℕ, nearestIntDist θ ^ 2 / 2 ≤
        nearestIntDist (θ * (critSeq (3 * j + 1) : ℝ)) ^ 2 +
          nearestIntDist (θ * (critSeq (3 * j + 2) : ℝ)) ^ 2 := by
      intro j
      have hsucc : critSeq (3 * j + 2) = critSeq (3 * j + 1) + 1 := by
        have ha : (3 * j) / 3 = j ∧ (3 * j) % 3 = 0 := ⟨by omega, by omega⟩
        have hb : (3 * j + 1) / 3 = j ∧ (3 * j + 1) % 3 = 1 := ⟨by omega, by omega⟩
        have h1 : critSeq (3 * j + 1) = (critState j).1 + 1 := by simp [critSeq, ha.1, ha.2]
        have h2 : critSeq (3 * j + 2) = (critState j).1 + 2 := by simp [critSeq, hb.1, hb.2]
        omega
      have hsub : θ = θ * (critSeq (3 * j + 2) : ℝ) - θ * (critSeq (3 * j + 1) : ℝ) := by
        rw [hsucc]; push_cast; ring
      have htri : nearestIntDist θ ≤
          nearestIntDist (θ * (critSeq (3 * j + 2) : ℝ)) +
            nearestIntDist (θ * (critSeq (3 * j + 1) : ℝ)) := by
        conv_lhs => rw [hsub]
        exact nearestIntDist_sub_le _ _
      nlinarith [sq_nonneg (nearestIntDist (θ * (critSeq (3 * j + 2) : ℝ)) -
        nearestIntDist (θ * (critSeq (3 * j + 1) : ℝ)))]
    have hev := h12.eventually (gt_mem_nhds (show (0 : ℝ) < nearestIntDist θ ^ 2 / 2 by positivity))
    rcases hev.exists with ⟨j, hj⟩
    linarith [hlb j]
  have hlim_sub : Filter.Tendsto (fun j : ℕ => stepRatio critSeq (3 * j + 3))
      Filter.atTop (nhds 1) := by
    have heq : ∀ j : ℕ, stepRatio critSeq (3 * j + 3) =
        1 + ((j : ℝ) + 2) / (3 * ((critState j).1 : ℝ) + 3) := by
      intro j
      unfold stepRatio
      have hsum : ∑ i ∈ Finset.range (3 * j + 3), (critSeq i : ℝ) =
          ((critState j).1 : ℝ) + (critSeq (3 * j + 1) : ℝ) + (critSeq (3 * j + 2) : ℝ) := by
        have h3 : 3 * j + 3 = (3 * j + 1) + 1 + 1 := by omega
        rw [h3, Finset.sum_range_succ, Finset.sum_range_succ, ← Nat.cast_sum, ← critState_fst j]
      have ha : (3 * j) / 3 = j ∧ (3 * j) % 3 = 0 := ⟨by omega, by omega⟩
      have hb : (3 * j + 1) / 3 = j ∧ (3 * j + 1) % 3 = 1 := ⟨by omega, by omega⟩
      have hc : (3 * j + 2) / 3 = j ∧ (3 * j + 2) % 3 = 2 := ⟨by omega, by omega⟩
      have hv1 : critSeq (3 * j + 1) = (critState j).1 + 1 := by
        simp [critSeq, ha.1, ha.2]
      have hv2 : critSeq (3 * j + 2) = (critState j).1 + 2 := by
        simp [critSeq, hb.1, hb.2]
      have hv3 : critSeq (3 * j + 3) = 3 * (critState j).1 + 3 + (j + 2) := by
        simp [critSeq, hc.1, hc.2]; omega
      rw [hsum, hv1, hv2, hv3]
      push_cast
      have hden : (3 * ((critState j).1 : ℝ) + 3) ≠ 0 := by positivity
      field_simp [hden]
      ring
    simp_rw [heq]
    suffices h0 : Filter.Tendsto
        (fun j : ℕ => ((j : ℝ) + 2) / (3 * ((critState j).1 : ℝ) + 3))
        Filter.atTop (nhds 0) by
      simpa using h0.const_add (1 : ℝ)
    refine squeeze_zero (g := fun j : ℕ => (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ j)
      (fun j => by positivity) (fun j => ?_) ?_
    · have hexp : ((3 : ℝ) ^ j) ≤ ((critState j).1 : ℝ) := by exact_mod_cast critState_exp j
      have h2j : ∀ m : ℕ, (m : ℝ) + 2 ≤ 2 * (2 : ℝ) ^ m := fun m => by
        induction m with
        | zero => norm_num
        | succ k ihk =>
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            have h2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
            rw [Nat.cast_succ, h2]; linarith [ihk, h1]
      have h2j := h2j j
      calc
        ((j : ℝ) + 2) / (3 * ((critState j).1 : ℝ) + 3)
            ≤ (2 * (2 : ℝ) ^ j) / (3 * (3 : ℝ) ^ j) := by
            refine div_le_div₀ (by positivity) h2j (by positivity) (by linarith)
        _ = (2 / 3) * (2 / 3 : ℝ) ^ j := by
            rw [div_pow]
            ring
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (show (2 / 3 : ℝ) < 1 by norm_num)).const_mul (2 / 3 : ℝ)
  have hlimsup : stepRatioLimsup critSeq = (1 : EReal) := by
    apply le_antisymm
    · refine stepRatioLimsup_le_of_eventually critSeq 1 fun ε hε => ?_
      have htail : ∀ᶠ j : ℕ in Filter.atTop,
          ((j : ℝ) + 2) / ((critState j).1 : ℝ) ≤ ε := by
        have h0 : Filter.Tendsto (fun j : ℕ => ((j : ℝ) + 2) / ((critState j).1 : ℝ))
            Filter.atTop (nhds 0) := by
          refine squeeze_zero (fun j => by positivity) (fun j => ?_)
            (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
              (show (2 / 3 : ℝ) < 1 by norm_num)).const_mul (2 : ℝ))
          have hexp : (3 : ℝ) ^ j ≤ ((critState j).1 : ℝ) := by exact_mod_cast critState_exp j
          have h2j : ∀ m : ℕ, (m : ℝ) + 2 ≤ 2 * (2 : ℝ) ^ m := fun m => by
            induction m with
            | zero => norm_num
            | succ k ihk =>
                have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
                have h2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
                rw [Nat.cast_succ, h2]; linarith [ihk, h1]
          have h2j := h2j j
          calc
            ((j : ℝ) + 2) / ((critState j).1 : ℝ) ≤ (2 * (2 : ℝ) ^ j) / (3 : ℝ) ^ j :=
                div_le_div₀ (by positivity) h2j (by positivity) hexp
            _ = 2 * (2 / 3 : ℝ) ^ j := by rw [div_pow]; ring
        exact (h0.eventually (gt_mem_nhds hε)).mono fun j hj => hj.le
      rcases Filter.eventually_atTop.mp htail with ⟨J, hJ⟩
      refine Filter.eventually_atTop.mpr ⟨3 * J + 1, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      let j := k / 3
      have hjJ : J ≤ j := by omega
      have hsmall : ((j : ℝ) + 2) ≤ ε * ((critState j).1 : ℝ) := by
        have hcpos : (0 : ℝ) < ((critState j).1 : ℝ) := by
          exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one
            ((Nat.le_add_left 1 j).trans (critState_pos j))
        exact (div_le_iff₀ hcpos).mp (hJ j hjJ)
      have hcpos : (0 : ℝ) < ((critState j).1 : ℝ) := by
        exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one
          ((Nat.le_add_left 1 j).trans (critState_pos j))
      by_cases hr0 : k % 3 = 0
      · have hkn : k + 1 = 3 * j + 1 := by omega
        rw [hkn]
        unfold stepRatio
        rw [← Nat.cast_sum, ← critState_fst j]
        have hv : critSeq (3 * j + 1) = (critState j).1 + 1 := by
          have ha : (3 * j) / 3 = j ∧ (3 * j) % 3 = 0 := ⟨by omega, by omega⟩
          simp [critSeq, ha.1, ha.2]
        rw [hv, Nat.cast_add, Nat.cast_one, div_le_iff₀ hcpos]
        linarith
      · by_cases hr1 : k % 3 = 1
        · have hkn : k + 1 = 3 * j + 2 := by omega
          rw [hkn]
          unfold stepRatio
          have hsum : ∑ i ∈ Finset.range (3 * j + 2), (critSeq i : ℝ) =
              2 * ((critState j).1 : ℝ) + 1 := by
            rw [Finset.sum_range_succ, ← Nat.cast_sum, ← critState_fst j]
            have ha : (3 * j) / 3 = j ∧ (3 * j) % 3 = 0 := ⟨by omega, by omega⟩
            have hv : critSeq (3 * j + 1) = (critState j).1 + 1 := by simp [critSeq, ha.1, ha.2]
            rw [hv]; push_cast; ring
          have hv2 : critSeq (3 * j + 2) = (critState j).1 + 2 := by
            have hb : (3 * j + 1) / 3 = j ∧ (3 * j + 1) % 3 = 1 := ⟨by omega, by omega⟩
            simp [critSeq, hb.1, hb.2]
          rw [hsum, hv2, div_le_iff₀ (by positivity)]
          push_cast
          nlinarith
        · have hkn : k + 1 = 3 * j + 3 := by omega
          rw [hkn]
          unfold stepRatio
          have hsum : ∑ i ∈ Finset.range (3 * j + 3), (critSeq i : ℝ) =
              3 * ((critState j).1 : ℝ) + 3 := by
            have h3 : 3 * j + 3 = (3 * j + 1) + 1 + 1 := by omega
            rw [h3, Finset.sum_range_succ, Finset.sum_range_succ, ← Nat.cast_sum,
              ← critState_fst j]
            have ha : (3 * j) / 3 = j ∧ (3 * j) % 3 = 0 := ⟨by omega, by omega⟩
            have hb : (3 * j + 1) / 3 = j ∧ (3 * j + 1) % 3 = 1 := ⟨by omega, by omega⟩
            have hv1 : critSeq (3 * j + 1) = (critState j).1 + 1 := by simp [critSeq, ha.1, ha.2]
            have hv2 : critSeq (3 * j + 2) = (critState j).1 + 2 := by
              simp [critSeq, hb.1, hb.2]
            rw [hv1, hv2]; push_cast; ring
          have hv3 : critSeq (3 * j + 3) = 3 * (critState j).1 + 3 + (j + 2) := by
            have hc : (3 * j + 2) / 3 = j ∧ (3 * j + 2) % 3 = 2 := ⟨by omega, by omega⟩
            simp [critSeq, hc.1, hc.2]; omega
          rw [hsum, hv3, div_le_iff₀ (by positivity)]
          push_cast
          linarith
    · exact le_stepRatioLimsup_of_subseq critSeq 1 (fun j => 3 * j + 3)
        (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun j hj => by omega⟩) hlim_sub
  have hunb : ∀ B : ℕ, ∃ᶠ n in Filter.atTop, B ≤ minSignedSum critSeq n := by
    intro B
    rw [Filter.frequently_atTop]
    intro N
    let j := max B N
    refine ⟨3 * j + 4, by omega, (le_minSignedSum_iff critSeq (3 * j + 4) B).mpr ?_⟩
    have hdiff : (∑ i ∈ Finset.range (3 * j + 3), critSeq i) + (j + 2) = critSeq (3 * j + 3) := by
      have h3 : 3 * j + 3 = (3 * j + 1) + 1 + 1 := by omega
      rw [h3, Finset.sum_range_succ, Finset.sum_range_succ, ← critState_fst j]
      have ha : (3 * j) / 3 = j ∧ (3 * j) % 3 = 0 := ⟨by omega, by omega⟩
      have hb : (3 * j + 1) / 3 = j ∧ (3 * j + 1) % 3 = 1 := ⟨by omega, by omega⟩
      have hc : (3 * j + 2) / 3 = j ∧ (3 * j + 2) % 3 = 2 := ⟨by omega, by omega⟩
      have h1 : critSeq (3 * j + 1) = (critState j).1 + 1 := by simp [critSeq, ha.1, ha.2]
      have h2 : critSeq (3 * j + 2) = (critState j).1 + 2 := by simp [critSeq, hb.1, hb.2]
      have h3' : critSeq (3 * j + 3) = 3 * (critState j).1 + 3 + (j + 2) := by
        have h33 : 3 * j + 3 = (3 * j + 2) + 1 := by omega
        rw [h33]; simp [critSeq, hc.1, hc.2]; ring
      rw [h1, h2, h3']
      ring
    intro z hz
    rcases (signedSums_add critSeq (3 * j + 3) 1 z).mp hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    have hz₁_le := abs_le_sum_of_mem_signedSums critSeq (3 * j + 3) hz₁
    rcases hz₂ with ⟨ε₂, hε₂, rfl⟩
    have hz₂_abs : |∑ i : Fin 1, ε₂ i * (critSeq (3 * j + 3 + i) : ℤ)| =
        (critSeq (3 * j + 3) : ℤ) := by
      simp only [Fin.sum_univ_one, Fin.val_zero, add_zero, abs_mul, abs_of_isSignVec hε₂ 0,
        one_mul, Nat.abs_cast]
    have htri : (critSeq (3 * j + 3) : ℤ) ≤
        |z₁ + ∑ i : Fin 1, ε₂ i * (critSeq (3 * j + 3 + i) : ℤ)| + |z₁| := by
      have h := abs_sub (z₁ + ∑ i : Fin 1, ε₂ i * (critSeq (3 * j + 3 + i) : ℤ)) z₁
      rw [add_sub_cancel_left, hz₂_abs] at h
      exact h
    have hScast : (∑ i ∈ Finset.range (3 * j + 3), (critSeq i : ℤ)) =
        ((∑ i ∈ Finset.range (3 * j + 3), critSeq i : ℕ) : ℤ) := by rw [Nat.cast_sum]
    rw [hScast] at hz₁_le
    have hBj : B ≤ j := le_max_left B N
    have hgapN : (∑ i ∈ Finset.range (3 * j + 3), critSeq i) + B ≤ critSeq (3 * j + 3) := by omega
    have hgapZ : ((∑ i ∈ Finset.range (3 * j + 3), critSeq i : ℕ) : ℤ) + (B : ℤ) ≤
        (critSeq (3 * j + 3) : ℤ) := by exact_mod_cast hgapN
    linarith
  exact ⟨hpos, hstrict, hasL2_imp_hasL1 hL2, hL2, hlimsup, hunb⟩

/-! ### Section 3: Strictly increasing `L²`-divergent density-`1` counterexamples on `[√2 - 1, 1]`
-/

private lemma criticalRatio_sq_add_two_mul :
    criticalRatio ^ 2 + 2 * criticalRatio = 1 := by
  unfold criticalRatio
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma criticalRatio_bounds :
    (414 : ℝ) / 1000 < criticalRatio ∧ criticalRatio < (415 : ℝ) / 1000 := by
  unfold criticalRatio
  have hlo : (1414 : ℝ) / 1000 < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1414 / 1000 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 2 < (1415 : ℝ) / 1000 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1415 / 1000 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- Unified branch-free stage ratio `c_j ∈ (√2 - 1, 1)` converging to `c ∈ [√2 - 1, 1]`. -/
private noncomputable def cStage (c : ℝ) (j : ℕ) : ℝ :=
  min (max c (criticalRatio + 1 / (20 * ((j : ℝ) + 1)))) (1 - 1 / ((j : ℝ) + 4))

private lemma cStage_props {c : ℝ} (_hc : c ∈ Set.Icc criticalRatio 1) (j : ℕ) :
    criticalRatio < cStage c j ∧
      (414 : ℝ) / 1000 < cStage c j ∧
      cStage c j < 1 ∧
      1 / (10 * ((j : ℝ) + 1)) ≤ cStage c j ^ 2 + 2 * cStage c j - 1 ∧
      1 / ((j : ℝ) + 4) ≤ 1 - cStage c j ^ 2 := by
  have hb := criticalRatio_bounds
  have hlo_val : criticalRatio + 1 / (20 * ((j : ℝ) + 1)) ≤ 1 - 1 / ((j : ℝ) + 4) := by
    have h1 : 1 / (20 * ((j : ℝ) + 1)) ≤ 1 / 20 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have h2 : 1 / ((j : ℝ) + 4) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    linarith
  have hge : criticalRatio + 1 / (20 * ((j : ℝ) + 1)) ≤ cStage c j :=
    le_min (le_max_right _ _) hlo_val
  have hle : cStage c j ≤ 1 - 1 / ((j : ℝ) + 4) := min_le_right _ _
  have hδ : 0 < 1 / (20 * ((j : ℝ) + 1)) := by positivity
  have h1 : criticalRatio < cStage c j := by linarith
  have h2 : (414 : ℝ) / 1000 < cStage c j := by linarith
  have h3 : cStage c j < 1 := by
    have hpos : 0 < 1 / ((j : ℝ) + 4) := by positivity
    linarith
  have h4 : 1 / (10 * ((j : ℝ) + 1)) ≤ cStage c j ^ 2 + 2 * cStage c j - 1 := by
    let δ : ℝ := 1 / (20 * ((j : ℝ) + 1))
    have hsq := criticalRatio_sq_add_two_mul
    have hstep : (criticalRatio + δ) ^ 2 + 2 * (criticalRatio + δ) - 1 ≤
        cStage c j ^ 2 + 2 * cStage c j - 1 := by
      have hcr : 0 < criticalRatio := by linarith
      nlinarith
    have hexp : (criticalRatio + δ) ^ 2 + 2 * (criticalRatio + δ) - 1 =
        (2 * criticalRatio + 2) * δ + δ ^ 2 := by linarith
    have htwo : 2 * δ = 1 / (10 * ((j : ℝ) + 1)) := by
      dsimp [δ]
      field_simp
      ring
    have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
    nlinarith [hb.1]
  have h5 : 1 / ((j : ℝ) + 4) ≤ 1 - cStage c j ^ 2 := by
    have hnn : 0 ≤ cStage c j := by linarith
    have hle1 : cStage c j ^ 2 ≤ cStage c j := by nlinarith
    linarith
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma cStage_tendsto {c : ℝ} (hc : c ∈ Set.Icc criticalRatio 1) :
    Filter.Tendsto (cStage c) Filter.atTop (nhds c) := by
  have hinv1 : Filter.Tendsto (fun j : ℕ => 1 / (20 * ((j : ℝ) + 1))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun j : ℕ => ((j : ℝ) + 1)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun j : ℕ => 20 * ((j : ℝ) + 1)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) h1
    exact tendsto_const_nhds.div_atTop h2
  have hinv2 : Filter.Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 4)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 4 tendsto_natCast_atTop_atTop)
  have hlo : Filter.Tendsto (fun j : ℕ => criticalRatio + 1 / (20 * ((j : ℝ) + 1)))
      Filter.atTop (nhds criticalRatio) := by
    simpa using hinv1.const_add criticalRatio
  have hhi : Filter.Tendsto (fun j : ℕ => 1 - 1 / ((j : ℝ) + 4)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hinv2
  have hmax : Filter.Tendsto
      (fun j : ℕ => max c (criticalRatio + 1 / (20 * ((j : ℝ) + 1))))
      Filter.atTop (nhds (max c criticalRatio)) := tendsto_const_nhds.max hlo
  rw [max_eq_left hc.1] at hmax
  have hmin : Filter.Tendsto (cStage c) Filter.atTop (nhds (min c 1)) := hmax.min hhi
  rwa [min_eq_left hc.2] at hmin

/-- Plateau length `L_j = (B + 70) * (j + 2)` of stage `j`. -/
private def plateauLen (B j : ℕ) : ℕ :=
  (B + 70) * (j + 2)

/-- Transition data `(k, v', m, u)` from `(S, v)` at stage ratio `c₁`. -/
private noncomputable def transParams (c₁ : ℝ) (S v : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let k : ℕ := ⌊(c₁ * ((1 + c₁) * (S : ℝ) - 2 * (v : ℝ)) - 1) / (2 * (v : ℝ))⌋₊
  let v' : ℕ := 2 * k * v + 1
  let m : ℕ := ⌈((v' : ℝ) - c₁ * (S : ℝ)) / (2 * (v : ℝ))⌉₊
  let u : ℕ := v' - 2 * m * v
  (k, v', m, u)

/-- The finite list of positive integers appended during stage `j` (`j = 0` or `j + 1`). -/
private noncomputable def stageBlock (c : ℝ) (B : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ =>
      B :: (List.range (plateauLen B 0)).map (fun i => 2 * (i + 1) * B)
  | j + 1, S, v =>
      let p := transParams (cStage c j) S v
      let v' := p.2.1
      let u := p.2.2.2
      let trans : List ℕ := u :: (List.range 7).map (fun r => v' + 2 * r * v)
      let plat : List ℕ := (List.range (plateauLen B (j + 1))).map (fun i => 2 * (i + 1) * v')
      trans ++ plat

/-- Cumulative `(prefixList, S_j, v_j)` at the end of stage `j`. -/
private noncomputable def stageState (c : ℝ) (B : ℕ) : ℕ → List ℕ × ℕ × ℕ
  | 0 =>
      let blk := stageBlock c B 0 0 B
      (blk, blk.sum, B)
  | j + 1 =>
      let prev := stageState c B j
      let S := prev.2.1
      let v := prev.2.2
      let p := transParams (cStage c j) S v
      let v' := p.2.1
      let blk := stageBlock c B (j + 1) S v
      (prev.1 ++ blk, S + blk.sum, v')

private lemma sum_range_two_mul_succ (L : ℕ) :
    ((List.range L).map (fun i => 2 * (i + 1))).sum = L * (L + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp
      ring

private lemma sum_range_two_mul_succ_mul (L v : ℕ) :
    ((List.range L).map (fun i => 2 * (i + 1) * v)).sum = L * (L + 1) * v := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp
      ring

private lemma sum_seven_trans (v' v : ℕ) :
    ((List.range 7).map (fun r => v' + 2 * r * v)).sum = 7 * v' + 42 * v := by
  simp [List.range_succ]
  ring

private lemma stageState_sum (c : ℝ) (B j : ℕ) :
    (stageState c B j).2.1 = (stageState c B j).1.sum := by
  induction j with
  | zero => rfl
  | succ j ih =>
      simp only [stageState, List.sum_append]
      rw [ih]

private lemma stageState_prefix (c : ℝ) (B : ℕ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    (stageState c B j₁).1 <+: (stageState c B j₂).1 := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (List.prefix_append _ _)

private lemma stageBlock_length_zero (c : ℝ) (B : ℕ) :
    (stageBlock c B 0 0 B).length = 1 + plateauLen B 0 := by
  simp [stageBlock]
  omega

private lemma stageBlock_length_succ (c : ℝ) (B j S v : ℕ) :
    (stageBlock c B (j + 1) S v).length = 8 + plateauLen B (j + 1) := by
  simp [stageBlock]
  omega

private lemma stageState_length_strictMono (c : ℝ) (B : ℕ) :
    StrictMono (fun j => (stageState c B j).1.length) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  simp only [stageState, List.length_append, stageBlock_length_succ]
  omega

private lemma stageState_length_gt (c : ℝ) (B n : ℕ) :
    n < (stageState c B n).1.length := by
  induction n with
  | zero =>
      simp [stageState, stageBlock, plateauLen]
  | succ n ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.succ_le_of_lt ih)
        (stageState_length_strictMono c B (Nat.lt_succ_self n)))

/-- The counterexample sequence `counterSeq c B : ℕ → ℕ`, reading off the growing prefix lists. -/
private noncomputable def counterSeq (c : ℝ) (B n : ℕ) : ℕ :=
  ((stageState c B n).1)[n]'(stageState_length_gt c B n)

private lemma counterSeq_eq_getElem (c : ℝ) (B j n : ℕ)
    (hn : n < (stageState c B j).1.length) :
    counterSeq c B n = ((stageState c B j).1)[n]'hn := by
  unfold counterSeq
  by_cases hnj : n ≤ j
  · exact List.IsPrefix.getElem (stageState_prefix c B hnj) (stageState_length_gt c B n)
  · have hjn : j ≤ n := by omega
    exact (List.IsPrefix.getElem (stageState_prefix c B hjn) hn).symm

private lemma sum_range_counterSeq (c : ℝ) (B j m : ℕ)
    (hm : m ≤ (stageState c B j).1.length) :
    ∑ i ∈ Finset.range m, counterSeq c B i = ((stageState c B j).1.take m).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hm' : m < (stageState c B j).1.length := by omega
      rw [Finset.sum_range_succ, ih (by omega), List.take_succ_eq_append_getElem hm',
        List.sum_append, List.sum_singleton, counterSeq_eq_getElem c B j m hm']

private lemma transParams_m_half_aux {B j m : ℕ} {c₁ : ℝ}
    (hB : 2 ≤ B) (hc1 : c₁ ∈ Set.Ioo (0 : ℝ) 1)
    (h1mc2 : 1 / ((j : ℝ) + 4) ≤ 1 - c₁ ^ 2)
    (h2mR : 2 * (m : ℝ) < c₁ ^ 2 *
      ((plateauLen B j : ℝ) * ((plateauLen B j : ℝ) + 1) + 12) + 2) :
    m + 6 ≤ plateauLen B j * (plateauLen B j + 1) / 2 := by
  set L : ℕ := plateauLen B j
  have hLdef : (L : ℝ) = ((B : ℝ) + 70) * ((j : ℝ) + 2) := by
    dsimp [L, plateauLen]; push_cast; ring
  have hgap1 : (28 : ℝ) ≤ (1 - c₁ ^ 2) * (L : ℝ) ^ 2 := by
    have h72 : (72 : ℝ) ≤ (B : ℝ) + 70 := by
      have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      linarith
    have hj4 : (0 : ℝ) < (j : ℝ) + 4 := by positivity
    have hmul1 : (4 / 5 : ℝ) ≤ ((j : ℝ) + 2) ^ 2 / ((j : ℝ) + 4) := by
      rw [div_le_div_iff₀ (by norm_num) hj4]
      linarith [sq_nonneg (j : ℝ), Nat.cast_nonneg (α := ℝ) j]
    have hLsq : (72 : ℝ) ^ 2 * ((j : ℝ) + 2) ^ 2 ≤ (L : ℝ) ^ 2 := by
      rw [hLdef, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h72 2) (sq_nonneg _)
    have h1mc2_nn : 0 ≤ 1 - c₁ ^ 2 := le_trans (by positivity) h1mc2
    have hprod : (1 / ((j : ℝ) + 4)) * ((72 : ℝ) ^ 2 * ((j : ℝ) + 2) ^ 2) ≤
        (1 - c₁ ^ 2) * (L : ℝ) ^ 2 :=
      mul_le_mul h1mc2 hLsq (by positivity) h1mc2_nn
    have heq : (1 / ((j : ℝ) + 4)) * ((72 : ℝ) ^ 2 * ((j : ℝ) + 2) ^ 2) =
        (72 : ℝ) ^ 2 * (((j : ℝ) + 2) ^ 2 / ((j : ℝ) + 4)) := by ring
    linarith [hprod, heq, hmul1]
  have hc1sq_le : c₁ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hc1.1.le hc1.2.le 2
  have hLlin : c₁ ^ 2 * ((L : ℝ) + 12) ≤ 1 * ((L : ℝ) + 12) :=
    mul_le_mul_of_nonneg_right hc1sq_le (by positivity)
  have h2m_le : 2 * (m : ℝ) + 12 < (L : ℝ) * ((L : ℝ) + 1) := by
    linarith [h2mR, hgap1, hLlin]
  have h2mN : 2 * (m + 6) ≤ L * (L + 1) := by
    have hc : ((2 * (m + 6) : ℕ) : ℝ) < ((L * (L + 1) : ℕ) : ℝ) := by
      push_cast; linarith [h2m_le]
    exact (Nat.cast_lt.mp hc).le
  rcases (Nat.even_mul_succ_self L).two_dvd with ⟨q, hq⟩
  rw [hq, Nat.mul_div_right _ zero_lt_two]
  omega

private lemma transParams_eta_aux {B j : ℕ} (hB : 2 ≤ B) :
    60 + (B : ℝ) ≤ (1 / (10 * ((j : ℝ) + 1))) * (plateauLen B j : ℝ) ^ 2 := by
  have hLdef : (plateauLen B j : ℝ) = ((B : ℝ) + 70) * ((j : ℝ) + 2) := by
    dsimp [plateauLen]; push_cast; ring
  have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hj1 : (0 : ℝ) < 10 * ((j : ℝ) + 1) := by positivity
  rw [one_div_mul_eq_div, le_div_iff₀ hj1, hLdef]
  have hjnn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hsub1 : (60 + (B : ℝ)) * (10 * ((j : ℝ) + 1)) ≤
      (70 + (B : ℝ)) * (20 * ((j : ℝ) + 2)) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hsub2 : 20 * ((j : ℝ) + 2) ≤ ((B : ℝ) + 70) * ((j : ℝ) + 2) ^ 2 := by
    have h20 : (20 : ℝ) ≤ ((B : ℝ) + 70) * ((j : ℝ) + 2) := by
      nlinarith [hB2, hjnn]
    have hmul := mul_le_mul_of_nonneg_right h20 (show 0 ≤ (j : ℝ) + 2 by linarith)
    linarith [show ((B : ℝ) + 70) * ((j : ℝ) + 2) * ((j : ℝ) + 2) =
      ((B : ℝ) + 70) * ((j : ℝ) + 2) ^ 2 by ring]
  have hsub3 := mul_le_mul_of_nonneg_left hsub2 (show 0 ≤ 70 + (B : ℝ) by linarith)
  linarith [hsub1, hsub3, show (70 + (B : ℝ)) * (((B : ℝ) + 70) * ((j : ℝ) + 2) ^ 2) =
    (((B : ℝ) + 70) * ((j : ℝ) + 2)) ^ 2 by ring]

private lemma transParams_spec {c : ℝ} (hc : c ∈ Set.Icc criticalRatio 1)
    {B j S v : ℕ} (hB : 2 ≤ B) (hv : B ≤ v)
    (hSlo : plateauLen B j * (plateauLen B j + 1) * v ≤ S)
    (hShi : S ≤ (plateauLen B j * (plateauLen B j + 1) + 12) * v) :
    let c₁ := cStage c j
    let p := transParams c₁ S v
    let k := p.1
    let v' := p.2.1
    let m := p.2.2.1
    let u := p.2.2.2
    v' = 2 * k * v + 1 ∧
      100 ≤ k ∧
      k ≤ 2 * plateauLen B j ^ 2 ∧
      200 * v ≤ v' ∧
      1 ≤ m ∧
      m + 6 ≤ plateauLen B j * (plateauLen B j + 1) / 2 ∧
      u + 2 * m * v = v' ∧
      2 * plateauLen B j * v < u ∧
      u < v' ∧
      (u : ℝ) ≤ c₁ * (S : ℝ) ∧
      c₁ * (S : ℝ) - 2 * (v : ℝ) < (u : ℝ) ∧
      (v' : ℝ) ≤ c₁ * ((S : ℝ) + (u : ℝ)) ∧
      S + 42 * v + B ≤ u + v' ∧
      (S : ℝ) + (u : ℝ) ≤ 4 * (v' : ℝ) := by
  rcases cStage_props hc j with ⟨hcr, h414, hlt1, heta, h1mc2⟩
  dsimp only [transParams]
  generalize hc₁_def : cStage c j = c₁ at hcr h414 hlt1 heta h1mc2 ⊢
  generalize hL_def : plateauLen B j = L at hSlo hShi ⊢
  generalize hnum_def : c₁ * ((1 + c₁) * (S : ℝ) - 2 * (v : ℝ)) - 1 = num
  generalize hk_def : ⌊num / (2 * (v : ℝ))⌋₊ = k
  generalize hv'_def : 2 * k * v + 1 = v'
  generalize hm_def : ⌈((v' : ℝ) - c₁ * (S : ℝ)) / (2 * (v : ℝ))⌉₊ = m
  generalize hu_def : v' - 2 * m * v = u
  have hLge : 144 ≤ L := by
    rw [← hL_def]; dsimp only [plateauLen]
    exact Nat.mul_le_mul (show 72 ≤ B + 70 by omega) (show 2 ≤ j + 2 by omega)
  have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
  have h2vpos : (0 : ℝ) < 2 * (v : ℝ) := by positivity
  have hSloR : (L : ℝ) * ((L : ℝ) + 1) * (v : ℝ) ≤ (S : ℝ) := by exact_mod_cast hSlo
  have hShiR : (S : ℝ) ≤ ((L : ℝ) * ((L : ℝ) + 1) + 12) * (v : ℝ) := by exact_mod_cast hShi
  have hSL2 : (L : ℝ) ^ 2 * (v : ℝ) ≤ (S : ℝ) :=
    (mul_le_mul_of_nonneg_right (by ring_nf; linarith [Nat.cast_nonneg (α := ℝ) L]) hvpos.le).trans
      hSloR
  have h144 : (144 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLge
  have hSge400 : (20000 : ℝ) * (v : ℝ) ≤ (S : ℝ) := by
    have hL2 : (20000 : ℝ) ≤ (L : ℝ) ^ 2 := by
      calc (20000 : ℝ) ≤ 144 ^ 2 := by norm_num
        _ ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) h144 2
    exact (mul_le_mul_of_nonneg_right hL2 hvpos.le).trans hSL2
  have hc₁_nn : 0 ≤ c₁ := by linarith [h414]
  have hS_nn : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  have hnum_ge : 400 * (v : ℝ) ≤ num := by
    rw [← hnum_def]
    have hv1 : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (show 2 ≤ v by omega)
    have hsub : 10000 * (v : ℝ) ≤ (1 + c₁) * (S : ℝ) - 2 * (v : ℝ) := by
      have : (S : ℝ) ≤ (1 + c₁) * (S : ℝ) := le_mul_of_one_le_left hS_nn (by linarith [hc₁_nn])
      linarith [hSge400, hvpos]
    have hmul : (414 / 1000 : ℝ) * (10000 * (v : ℝ)) ≤
        c₁ * ((1 + c₁) * (S : ℝ) - 2 * (v : ℝ)) :=
      mul_le_mul h414.le hsub (by positivity) hc₁_nn
    linarith [hmul, hv1]
  have hk_le : (k : ℝ) * (2 * (v : ℝ)) ≤ num := by
    rw [← hk_def]
    have hnn : (0 : ℝ) ≤ num / (2 * (v : ℝ)) := div_nonneg (by linarith) h2vpos.le
    exact (mul_le_mul_of_nonneg_right (Nat.floor_le hnn) h2vpos.le).trans_eq
      (div_mul_cancel₀ num h2vpos.ne')
  have hk_gt : num - 2 * (v : ℝ) < (k : ℝ) * (2 * (v : ℝ)) := by
    have hlt : num / (2 * (v : ℝ)) < (k : ℝ) + 1 := by
      rw [← hk_def]; exact Nat.lt_floor_add_one _
    have hmul := mul_lt_mul_of_pos_right hlt h2vpos
    rw [div_mul_cancel₀ num h2vpos.ne'] at hmul
    linarith
  have hv'_eq : v' = 2 * k * v + 1 := hv'_def.symm
  have hv'_le : (v' : ℝ) ≤ c₁ * ((1 + c₁) * (S : ℝ) - 2 * (v : ℝ)) := by
    have hc : (v' : ℝ) = (k : ℝ) * (2 * (v : ℝ)) + 1 := by
      rw [hv'_eq]; push_cast; ring
    linarith
  have hv'_gt : c₁ * ((1 + c₁) * (S : ℝ) - 2 * (v : ℝ)) - 2 * (v : ℝ) < (v' : ℝ) := by
    have hc : (v' : ℝ) = (k : ℝ) * (2 * (v : ℝ)) + 1 := by
      rw [hv'_eq]; push_cast; ring
    linarith
  have hk100 : 100 ≤ k := by
    have h : (100 : ℝ) * (2 * (v : ℝ)) ≤ (k : ℝ) * (2 * (v : ℝ)) := by linarith
    have hkr : (100 : ℝ) ≤ (k : ℝ) := le_of_mul_le_mul_right h h2vpos
    exact_mod_cast hkr
  have hk_hi : k ≤ 2 * L ^ 2 := by
    have hLcoef : (L : ℝ) * ((L : ℝ) + 1) + 12 ≤ 2 * (L : ℝ) ^ 2 := by
      have : (144 : ℝ) * (L : ℝ) ≤ (L : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right h144 (by positivity)
      linarith [h144]
    have hSR : (S : ℝ) ≤ 2 * (L : ℝ) ^ 2 * (v : ℝ) :=
      hShiR.trans (mul_le_mul_of_nonneg_right hLcoef hvpos.le)
    have hnum_hi : num < 2 * (S : ℝ) := by
      rw [← hnum_def]
      have h1 : (1 + c₁) * (S : ℝ) - 2 * (v : ℝ) ≤ 2 * (S : ℝ) := by
        have : (1 + c₁) * (S : ℝ) ≤ 2 * (S : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith [hlt1]) hS_nn
        linarith [hvpos]
      have hsub_nn : 0 ≤ (1 + c₁) * (S : ℝ) - 2 * (v : ℝ) := by
        have : (S : ℝ) ≤ (1 + c₁) * (S : ℝ) := le_mul_of_one_le_left hS_nn (by linarith [hc₁_nn])
        linarith [hSge400, hvpos]
      have h2 : c₁ * ((1 + c₁) * (S : ℝ) - 2 * (v : ℝ)) ≤ 1 * (2 * (S : ℝ)) :=
        mul_le_mul hlt1.le h1 hsub_nn zero_le_one
      linarith [h2]
    have h1 : (k : ℝ) * (2 * (v : ℝ)) < (2 * (L : ℝ) ^ 2) * (2 * (v : ℝ)) := by
      linarith [hk_le, hnum_hi, hSR]
    have h2 : (k : ℝ) < ((2 * L ^ 2 : ℕ) : ℝ) := by
      push_cast; exact lt_of_mul_lt_mul_right h1 h2vpos.le
    exact (Nat.cast_lt.mp h2).le
  have hv'200 : 200 * v ≤ v' := by
    rw [hv'_eq]
    have : 200 * v ≤ 2 * k * v := by
      have : 200 ≤ 2 * k := by omega
      exact Nat.mul_le_mul_right v this
    omega
  have hc1_mul_2v : c₁ * (2 * (v : ℝ)) ≤ 2 * (v : ℝ) :=
    mul_le_of_le_one_left h2vpos.le hlt1.le
  have hv'sub_pos : 2 * (v : ℝ) < (v' : ℝ) - c₁ * (S : ℝ) := by
    have hc1sq : (17 : ℝ) / 100 ≤ c₁ ^ 2 := by
      calc (17 : ℝ) / 100 ≤ (414 / 1000) ^ 2 := by norm_num
        _ ≤ c₁ ^ 2 := pow_le_pow_left₀ (by norm_num) h414.le 2
    have hexp : c₁ * ((1 + c₁) * (S : ℝ) - 2 * (v : ℝ)) =
        c₁ * (S : ℝ) + c₁ ^ 2 * (S : ℝ) - c₁ * (2 * (v : ℝ)) := by ring
    have h2 : (17 : ℝ) / 100 * (S : ℝ) ≤ c₁ ^ 2 * (S : ℝ) :=
      mul_le_mul_of_nonneg_right hc1sq hS_nn
    linarith [hv'_gt, hexp, hc1_mul_2v, h2, hSge400, hvpos]
  have hm_ge : (v' : ℝ) - c₁ * (S : ℝ) ≤ (m : ℝ) * (2 * (v : ℝ)) := by
    rw [← hm_def]
    have h := Nat.le_ceil (((v' : ℝ) - c₁ * (S : ℝ)) / (2 * (v : ℝ)))
    have hmul := mul_le_mul_of_nonneg_right h h2vpos.le
    rwa [div_mul_cancel₀ _ h2vpos.ne'] at hmul
  have hm_lt : (m : ℝ) * (2 * (v : ℝ)) < (v' : ℝ) - c₁ * (S : ℝ) + 2 * (v : ℝ) := by
    have h : ((m : ℝ)) < ((v' : ℝ) - c₁ * (S : ℝ)) / (2 * (v : ℝ)) + 1 := by
      rw [← hm_def]
      exact Nat.ceil_lt_add_one (div_nonneg (by linarith [hv'sub_pos, hvpos]) h2vpos.le)
    have hmul := mul_lt_mul_of_pos_right h h2vpos
    rw [add_mul, div_mul_cancel₀ _ h2vpos.ne', one_mul] at hmul
    exact hmul
  have hm1 : 1 ≤ m := by
    have h : (0 : ℝ) < (m : ℝ) * (2 * (v : ℝ)) := by linarith [hm_ge, hv'sub_pos, hvpos]
    have hmr : (0 : ℝ) < (m : ℝ) := pos_of_mul_pos_left h h2vpos.le
    have hmn : 0 < m := Nat.cast_pos.mp hmr
    omega
  have hm_half : m + 6 ≤ L * (L + 1) / 2 := by
    have h2mR : 2 * (m : ℝ) < c₁ ^ 2 * ((L : ℝ) * ((L : ℝ) + 1) + 12) + 2 := by
      have h1 : (v' : ℝ) - c₁ * (S : ℝ) ≤ c₁ ^ 2 * (S : ℝ) := by
        have hexp : c₁ * ((1 + c₁) * (S : ℝ) - 2 * (v : ℝ)) =
            c₁ * (S : ℝ) + c₁ ^ 2 * (S : ℝ) - c₁ * (2 * (v : ℝ)) := by ring
        have hnn : 0 ≤ c₁ * (2 * (v : ℝ)) := mul_nonneg hc₁_nn h2vpos.le
        linarith [hv'_le, hexp, hnn]
      have h1' : c₁ ^ 2 * (S : ℝ) ≤ c₁ ^ 2 * (((L : ℝ) * ((L : ℝ) + 1) + 12) * (v : ℝ)) :=
        mul_le_mul_of_nonneg_left hShiR (sq_nonneg c₁)
      have h2 : (2 * (m : ℝ)) * (v : ℝ) <
          (c₁ ^ 2 * ((L : ℝ) * ((L : ℝ) + 1) + 12) + 2) * (v : ℝ) := by
        linarith [hm_lt, h1, h1']
      exact lt_of_mul_lt_mul_right h2 hvpos.le
    rw [← hL_def] at h2mR ⊢
    exact transParams_m_half_aux hB ⟨by linarith [h414], hlt1⟩ h1mc2 h2mR
  have h2mv_lt : 2 * m * v < v' := by
    have hcS : 2 * (v : ℝ) < c₁ * (S : ℝ) := by
      have := mul_le_mul h414.le hSge400 (by positivity) hc₁_nn
      linarith [this, hvpos]
    have h : (m : ℝ) * (2 * (v : ℝ)) < (v' : ℝ) := by linarith [hm_lt, hcS]
    have hc : ((2 * m * v : ℕ) : ℝ) < (v' : ℝ) := by push_cast; linarith
    exact Nat.cast_lt.mp hc
  have hu_add : u + 2 * m * v = v' := by rw [← hu_def]; exact Nat.sub_add_cancel h2mv_lt.le
  have huR : (u : ℝ) = (v' : ℝ) - (m : ℝ) * (2 * (v : ℝ)) := by
    have hc : (u : ℝ) + (m : ℝ) * (2 * (v : ℝ)) = (v' : ℝ) := by
      have := congrArg (fun x : ℕ => (x : ℝ)) hu_add
      push_cast at this
      linarith
    linarith
  have hu_le : (u : ℝ) ≤ c₁ * (S : ℝ) := by linarith [huR, hm_ge]
  have hu_gt : c₁ * (S : ℝ) - 2 * (v : ℝ) < (u : ℝ) := by linarith [huR, hm_lt]
  have hu_gt_last : 2 * L * v < u := by
    have hcoef : 2 * (L : ℝ) + 10 ≤ (414 / 1000 : ℝ) * (L : ℝ) ^ 2 := by
      have : (144 : ℝ) * (L : ℝ) ≤ (L : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right h144 (by positivity)
      linarith [this, h144]
    have hcoef2 : 2 * (L : ℝ) + 10 ≤ c₁ * (L : ℝ) ^ 2 :=
      hcoef.trans (mul_le_mul_of_nonneg_right h414.le (sq_nonneg _))
    have h1 : (2 * (L : ℝ) + 10) * (v : ℝ) ≤ c₁ * (S : ℝ) := by
      have hm1 := mul_le_mul_of_nonneg_right hcoef2 hvpos.le
      have hm2 := mul_le_mul_of_nonneg_left hSL2 hc₁_nn
      linarith [hm1, hm2]
    have h : ((2 * L * v : ℕ) : ℝ) < (u : ℝ) := by push_cast; linarith [hu_gt, h1, hvpos]
    exact Nat.cast_lt.mp h
  have hu_lt_v' : u < v' := by
    have : 0 < 2 * m * v := Nat.mul_pos (Nat.mul_pos zero_lt_two (by omega)) (by omega)
    omega
  have hv'_ratio : (v' : ℝ) ≤ c₁ * ((S : ℝ) + (u : ℝ)) :=
    hv'_le.trans (mul_le_mul_of_nonneg_left (by linarith [hu_gt]) (by linarith [h414]))
  have hetaS : 60 * (v : ℝ) + (B : ℝ) ≤ (c₁ ^ 2 + 2 * c₁ - 1) * (S : ℝ) := by
    have h1 : 60 + (B : ℝ) ≤ (1 / (10 * ((j : ℝ) + 1))) * (L : ℝ) ^ 2 := by
      rw [← hL_def]; exact transParams_eta_aux hB
    have h2 : 60 + (B : ℝ) ≤ (c₁ ^ 2 + 2 * c₁ - 1) * (L : ℝ) ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_right heta (sq_nonneg _))
    have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (show 1 ≤ v by omega)
    have hBv : (B : ℝ) ≤ (B : ℝ) * (v : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg B) hv1
    have h3 : (60 + (B : ℝ)) * (v : ℝ) ≤ (c₁ ^ 2 + 2 * c₁ - 1) * ((L : ℝ) ^ 2 * (v : ℝ)) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right h2 hvpos.le
    have h4 : (c₁ ^ 2 + 2 * c₁ - 1) * ((L : ℝ) ^ 2 * (v : ℝ)) ≤
        (c₁ ^ 2 + 2 * c₁ - 1) * (S : ℝ) :=
      mul_le_mul_of_nonneg_left hSL2 (le_trans (by positivity) heta)
    linarith [hBv, h3, h4]
  have hgap : S + 42 * v + B ≤ u + v' := by
    have hR : (S : ℝ) + 42 * (v : ℝ) + (B : ℝ) < (u : ℝ) + (v' : ℝ) := by
      have hexp : c₁ * ((1 + c₁) * (S : ℝ) - 2 * (v : ℝ)) =
          c₁ * (S : ℝ) + c₁ ^ 2 * (S : ℝ) - c₁ * (2 * (v : ℝ)) := by ring
      have h1 : (c₁ ^ 2 + 2 * c₁) * (S : ℝ) - 6 * (v : ℝ) < (u : ℝ) + (v' : ℝ) := by
        linarith [hu_gt, hv'_gt, hexp, hc1_mul_2v]
      linarith [h1, hetaS, hvpos]
    have hRc : ((S + 42 * v + B : ℕ) : ℝ) < ((u + v' : ℕ) : ℝ) := by push_cast; exact hR
    exact (Nat.cast_lt.mp hRc).le
  have hSu_le : (S : ℝ) + (u : ℝ) ≤ 4 * (v' : ℝ) := by
    have hv'_half : (1 / 2 : ℝ) * (S : ℝ) ≤ (v' : ℝ) := by
      have hc58 : (58 : ℝ) / 100 ≤ c₁ * (1 + c₁) := by
        calc (58 : ℝ) / 100 ≤ (414 / 1000) * (1 + 414 / 1000) := by norm_num
          _ ≤ c₁ * (1 + c₁) := mul_le_mul h414.le (by linarith [h414]) (by norm_num) hc₁_nn
      have h58S := mul_le_mul_of_nonneg_right hc58 hS_nn
      have hexp : c₁ * ((1 + c₁) * (S : ℝ) - 2 * (v : ℝ)) =
          c₁ * (1 + c₁) * (S : ℝ) - c₁ * (2 * (v : ℝ)) := by ring
      linarith [hv'_gt, hexp, hc1_mul_2v, h58S, hSge400, hvpos]
    have hu_S : (u : ℝ) ≤ (S : ℝ) :=
      hu_le.trans (mul_le_of_le_one_left (Nat.cast_nonneg S) hlt1.le)
    linarith [hv'_half, hu_S]
  exact ⟨rfl, hk100, hk_hi, hv'200, hm1, hm_half, hu_add, hu_gt_last, hu_lt_v',
    hu_le, hu_gt, hv'_ratio, hgap, hSu_le⟩

private lemma stageState_bounds {c : ℝ} (hc : c ∈ Set.Icc criticalRatio 1)
    {B : ℕ} (hB : 2 ≤ B) (j : ℕ) :
    let st := stageState c B j
    let S := st.2.1
    let v := st.2.2
    let L := plateauLen B j
    B ≤ v ∧
      L * (L + 1) * v ≤ S ∧
      S ≤ (L * (L + 1) + 12) * v := by
  induction j with
  | zero =>
      simp only [stageState, stageBlock, List.sum_cons, sum_range_two_mul_succ_mul]
      exact ⟨le_rfl, by nlinarith, by nlinarith⟩
  | succ j ih =>
      rcases ih with ⟨hv, hSlo, hShi⟩
      have hsp := transParams_spec hc hB hv hSlo hShi
      rcases hsp with ⟨_, _, _, hv'200, _, _, _, _, _, _, _, _, _, hSu_le⟩
      have hblk_sum :
          (stageBlock c B (j + 1) (stageState c B j).2.1 (stageState c B j).2.2).sum =
            (transParams (cStage c j) (stageState c B j).2.1 (stageState c B j).2.2).2.2.2 +
              7 * (transParams (cStage c j) (stageState c B j).2.1 (stageState c B j).2.2).2.1 +
              42 * (stageState c B j).2.2 +
              plateauLen B (j + 1) * (plateauLen B (j + 1) + 1) *
                (transParams (cStage c j) (stageState c B j).2.1 (stageState c B j).2.2).2.1 := by
        simp only [stageBlock, List.sum_append, List.sum_cons, sum_seven_trans,
          sum_range_two_mul_succ_mul]
        ring
      dsimp only [stageState]
      generalize (stageBlock c B (j + 1) (stageState c B j).2.1 (stageState c B j).2.2).sum =
        bsum at hblk_sum ⊢
      generalize (transParams (cStage c j) (stageState c B j).2.1 (stageState c B j).2.2).2.1 =
        v' at hv'200 hSu_le hblk_sum ⊢
      generalize (transParams (cStage c j) (stageState c B j).2.1 (stageState c B j).2.2).2.2.2 =
        u at hSu_le hblk_sum ⊢
      generalize (stageState c B j).2.1 = S at hSu_le hblk_sum ⊢
      generalize (stageState c B j).2.2 = v at hv hv'200 hblk_sum ⊢
      generalize plateauLen B (j + 1) = L' at hblk_sum ⊢
      have hSuN : S + u ≤ 4 * v' := by
        exact_mod_cast (by push_cast; exact hSu_le : ((S + u : ℕ) : ℝ) ≤ ((4 * v' : ℕ) : ℝ))
      refine ⟨by nlinarith [hv, hv'200], ?_, ?_⟩
      · rw [hblk_sum]; linarith
      · rw [hblk_sum]; linarith [hSuN, hv'200]

private lemma subsetSums_range_succ (L : ℕ) :
    ∀ u ≤ L * (L + 1) / 2,
      ∃ I ⊆ Finset.range L, ∑ i ∈ I, (i + 1) = u := by
  induction L with
  | zero =>
      intro u hu
      have hu0 : u = 0 := by omega
      exact ⟨∅, Finset.empty_subset _, by simp [hu0]⟩
  | succ L ih =>
      intro u hu
      have hsum : (L + 1) * (L + 2) / 2 = L * (L + 1) / 2 + (L + 1) := by
        have he1 : 2 ∣ L * (L + 1) := (Nat.even_mul_succ_self L).two_dvd
        have he2 : 2 ∣ (L + 1) * (L + 2) := (Nat.even_mul_succ_self (L + 1)).two_dvd
        rcases he1 with ⟨q₁, hq₁⟩
        rcases he2 with ⟨q₂, hq₂⟩
        have hrel : q₂ = q₁ + (L + 1) := by nlinarith
        omega
      by_cases hle : u ≤ L * (L + 1) / 2
      · rcases ih u hle with ⟨I, hI, hIsum⟩
        exact ⟨I, hI.trans (Finset.range_mono (Nat.le_succ L)), hIsum⟩
      · have htri : (L + 1) * (L + 2) / 2 = L * (L + 1) / 2 + (L + 1) := by
          rcases (Nat.even_mul_succ_self L).two_dvd with ⟨q, hq⟩
          have hq2 : (L + 1) * (L + 2) = 2 * (q + (L + 1)) := by linarith
          rw [hq, hq2, Nat.mul_div_right _ zero_lt_two, Nat.mul_div_right _ zero_lt_two]
        have hu_sub : u - (L + 1) ≤ L * (L + 1) / 2 := by
          rw [show L + 1 + 1 = L + 2 by ring, htri] at hu; omega
        have hu_ge : L + 1 ≤ u := by
          have : L + 1 ≤ L * (L + 1) / 2 + 1 := by
            rcases L with _ | L'
            · simp
            · have hmul : (L' + 1) * 2 ≤ (L' + 1) * (L' + 2) :=
                Nat.mul_le_mul_left (L' + 1) (show 2 ≤ L' + 2 by omega)
              have hdiv : L' + 1 ≤ (L' + 1) * (L' + 1 + 1) / 2 :=
                (Nat.le_div_iff_mul_le zero_lt_two).mpr hmul
              exact Nat.add_le_add_right hdiv 1
          omega
        rcases ih (u - (L + 1)) hu_sub with ⟨I, hI, hIsum⟩
        have hLnot : L ∉ I := fun h => (Nat.lt_irrefl L) (Finset.mem_range.mp (hI h))
        refine ⟨insert L I, fun x hx => ?_, ?_⟩
        · rcases Finset.mem_insert.mp hx with rfl | hxI
          · exact Finset.mem_range.mpr (Nat.lt_succ_self _)
          · exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp (hI hxI)))
        · rw [Finset.sum_insert hLnot, hIsum, Nat.add_sub_of_le hu_ge]

private lemma signed_range_two_mul_all (t : ℕ) (r : ℤ)
    (hr_abs : |r| ≤ ((t * (t + 1) / 2 : ℕ) : ℤ))
    (hr_par : Even (((t * (t + 1) / 2 : ℕ) : ℤ) - r)) :
    ∃ ε : Fin t → ℤ, IsSignVec ε ∧
      ∑ i : Fin t, ε i * (2 * ((i : ℕ) + 1) : ℤ) = 2 * r := by
  let T : ℕ := t * (t + 1) / 2
  have hT2 : 2 * T = t * (t + 1) := by
    rcases (Nat.even_mul_succ_self t).two_dvd with ⟨q, hq⟩
    dsimp [T]
    omega
  rcases hr_par with ⟨uZ, huZ⟩
  change (T : ℤ) - r = uZ + uZ at huZ
  have hr_b := abs_le.mp (show |r| ≤ (T : ℤ) from hr_abs)
  have hu_nn : 0 ≤ uZ := by linarith [hr_b.2, huZ]
  have hu_le : uZ ≤ (T : ℤ) := by linarith [hr_b.1, huZ]
  lift uZ to ℕ using hu_nn
  have huN : uZ ≤ T := Int.ofNat_le.mp hu_le
  rcases subsetSums_range_succ t uZ huN with ⟨I, hI, hIsum⟩
  let ε : Fin t → ℤ := fun i => if (i : ℕ) ∈ I then -1 else 1
  have hε : IsSignVec ε := fun i => by by_cases h : (i : ℕ) ∈ I <;> simp [ε, h]
  refine ⟨ε, hε, ?_⟩
  have hsum_all : ∑ i ∈ Finset.range t, ((i : ℤ) + 1) = (T : ℤ) := by
    have hnat : ∀ m : ℕ, 2 * (∑ i ∈ Finset.range m, (i + 1)) = m * (m + 1) := fun m => by
      induction m with
      | zero => simp
      | succ s ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    have hnat := hnat t
    have hT : ∑ i ∈ Finset.range t, (i + 1) = T := by omega
    have hcast := congrArg (fun x : ℕ => (x : ℤ)) hT
    simpa [Nat.cast_sum] using hcast
  have hterm : ∀ i : Fin t,
      ε i * (2 * ((i : ℕ) + 1) : ℤ) =
        2 * (((i : ℕ) : ℤ) + 1) - 4 * (if (i : ℕ) ∈ I then (((i : ℕ) : ℤ) + 1) else 0) := by
    intro i
    by_cases h : (i : ℕ) ∈ I
    · simp [ε, h]; ring
    · simp [ε, h]
  calc
    ∑ i : Fin t, ε i * (2 * ((i : ℕ) + 1) : ℤ)
        = 2 * (∑ i : Fin t, (((i : ℕ) : ℤ) + 1)) -
            4 * ∑ i : Fin t, (if (i : ℕ) ∈ I then (((i : ℕ) : ℤ) + 1) else 0) := by
        rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 2 * (T : ℤ) - 4 * (uZ : ℤ) := by
        rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i : ℤ) + 1)) t, hsum_all,
          Fin.sum_univ_eq_sum_range (fun i : ℕ => if i ∈ I then ((i : ℤ) + 1) else 0) t,
          ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hI]
        have hIc : ∑ i ∈ I, ((i : ℤ) + 1) = (uZ : ℤ) := by
          have := congrArg (fun x : ℕ => (x : ℤ)) hIsum
          simpa [Nat.cast_sum] using this
        rw [hIc]
    _ = 2 * r := by omega

private lemma signed_range_zero_or_neg_one (t : ℕ) :
    (Even (t * (t + 1) / 2) ∧
      ∃ ε : Fin t → ℤ, IsSignVec ε ∧ ∑ i : Fin t, ε i * (2 * ((i : ℕ) + 1) : ℤ) = 0) ∨
    (Odd (t * (t + 1) / 2) ∧
      ∃ ε : Fin t → ℤ, IsSignVec ε ∧ ∑ i : Fin t, ε i * (2 * ((i : ℕ) + 1) : ℤ) = -2) := by
  let T : ℕ := t * (t + 1) / 2
  rcases Nat.even_or_odd T with he | ho
  · left
    refine ⟨he, ?_⟩
    rcases signed_range_two_mul_all t 0 (by positivity)
      (by rcases he with ⟨k, hk⟩; exact ⟨(k : ℤ), by omega⟩) with ⟨ε, hε, hsum⟩
    exact ⟨ε, hε, by simpa using hsum⟩
  · right
    refine ⟨ho, ?_⟩
    have hT1 : 1 ≤ T := by rcases ho with ⟨k, hk⟩; omega
    rcases signed_range_two_mul_all t (-1) (by simp only [abs_neg, abs_one]; exact_mod_cast hT1)
      (by rcases ho with ⟨k, hk⟩; exact ⟨(k : ℤ) + 1, by omega⟩) with ⟨ε, hε, hsum⟩
    exact ⟨ε, hε, by simpa using hsum⟩

private lemma counterSeq_zero_val (c : ℝ) (B : ℕ) : counterSeq c B 0 = B := by
  have hlt : 0 < (stageState c B 0).1.length := by
    simp only [stageState, stageBlock_length_zero]; omega
  rw [counterSeq_eq_getElem c B 0 0 hlt]
  simp [stageState, stageBlock]

private lemma counterSeq_zero_plat (c : ℝ) (B i : ℕ) (hi : i < plateauLen B 0) :
    counterSeq c B (1 + i) = 2 * (i + 1) * B := by
  have hlt : 1 + i < (stageState c B 0).1.length := by
    simp only [stageState, stageBlock_length_zero]; omega
  rw [counterSeq_eq_getElem c B 0 (1 + i) hlt]
  have hidx : 1 + i = i + 1 := add_comm 1 i
  simp [stageState, stageBlock, hidx]

private lemma stageState_length_succ (c : ℝ) (B j : ℕ) :
    (stageState c B (j + 1)).1.length =
      (stageState c B j).1.length + 8 + plateauLen B (j + 1) := by
  simp only [stageState, List.length_append, stageBlock_length_succ]
  omega

private lemma counterSeq_succ_u (c : ℝ) (B j : ℕ) :
    counterSeq c B (stageState c B j).1.length =
      (transParams (cStage c j) (stageState c B j).2.1 (stageState c B j).2.2).2.2.2 := by
  have hlt : (stageState c B j).1.length < (stageState c B (j + 1)).1.length := by
    rw [stageState_length_succ]; omega
  rw [counterSeq_eq_getElem c B (j + 1) _ hlt]
  simp [stageState, stageBlock]

private lemma counterSeq_succ_tr (c : ℝ) (B j r : ℕ) (hr : r < 7) :
    counterSeq c B ((stageState c B j).1.length + 1 + r) =
      (stageState c B (j + 1)).2.2 + 2 * r * (stageState c B j).2.2 := by
  have hlt : (stageState c B j).1.length + 1 + r < (stageState c B (j + 1)).1.length := by
    rw [stageState_length_succ]; omega
  rw [counterSeq_eq_getElem c B (j + 1) _ hlt]
  simp only [stageState]
  rw [List.getElem_append_right (by omega)]
  have hsub : (stageState c B j).1.length + 1 + r - (stageState c B j).1.length = r + 1 := by omega
  simp only [hsub, stageBlock, List.cons_append, List.getElem_cons_succ]
  rw [List.getElem_append_left (by simp [hr])]
  simp

private lemma counterSeq_succ_plat (c : ℝ) (B j i : ℕ) (hi : i < plateauLen B (j + 1)) :
    counterSeq c B ((stageState c B j).1.length + 8 + i) =
      2 * (i + 1) * (stageState c B (j + 1)).2.2 := by
  have hlt : (stageState c B j).1.length + 8 + i < (stageState c B (j + 1)).1.length := by
    rw [stageState_length_succ]; omega
  rw [counterSeq_eq_getElem c B (j + 1) _ hlt]
  simp only [stageState]
  rw [List.getElem_append_right (by omega)]
  have hsub : (stageState c B j).1.length + 8 + i - (stageState c B j).1.length = 8 + i := by omega
  simp only [hsub, stageBlock]
  rw [List.getElem_append_right (by simp)]
  simp

/-- Exact stage invariant at the end of stage `j`:
1. Every element of `signedSums a len_j` lies at distance at least `B` from `2 q v_j` for all
   `q : ℤ`.
2. For every integer `q` with `|q| ≤ L_j (L_j + 1) / 2`, either `2 q v_j + B` or `2 q v_j - B`
   belongs to `signedSums a len_j` (in fact for a fixed parity of `q` we get `2 q v_j + B`, and
   for the opposite parity `2 (q + 1) v_j - B`, yielding exact attainment `minSignedSum a n = B`
   at every plateau prefix of every stage). -/
private lemma stage_signed_invariant {c : ℝ} (hc : c ∈ Set.Icc criticalRatio 1)
    {B : ℕ} (hB : 2 ≤ B) (j : ℕ) :
    let a := counterSeq c B
    let st := stageState c B j
    let len := st.1.length
    let v := st.2.2
    let L := plateauLen B j
    let T : ℕ := L * (L + 1) / 2
    (∀ q : ℤ, ∀ z ∈ signedSums a len, (B : ℤ) ≤ |z - 2 * q * (v : ℤ)|) ∧
      (∀ d : ℕ, d + 1 ≤ T →
        ∃ z ∈ signedSums a len, |z + 2 * (d : ℤ) * (v : ℤ)| = (B : ℤ)) ∧
      (j = 0 → ∀ t ≤ L, minSignedSum a (1 + t) = B) ∧
      (∀ j' : ℕ, j = j' + 1 →
        let prevLen := (stageState c B j').1.length
        ∀ t ≤ L, minSignedSum a (prevLen + 8 + t) = B) := by
  induction j with
  | zero =>
      intro a st len v L T
      have hlen : len = 1 + L := stageBlock_length_zero c B
      have ha0 : a 0 = B := counterSeq_zero_val c B
      have hat : ∀ i : ℕ, i < L → a (1 + i) = 2 * (i + 1) * B :=
        fun i hi => counterSeq_zero_plat c B i hi
      have hform : ∀ t ≤ L, ∀ z ∈ signedSums a (1 + t),
          ∃ r : ℤ, z = (2 * r + 1) * (B : ℤ) := by
        intro t ht z hz
        rcases (signedSums_add a 1 t z).mp hz with ⟨z₁, ⟨ε₁, hε₁, rfl⟩, z₂, ⟨ε₂, hε₂, rfl⟩, rfl⟩
        have hz₁ : ∑ i : Fin 1, ε₁ i * (a i : ℤ) = ε₁ 0 * (B : ℤ) := by
          simp [ha0]
        have hz₂ : ∑ i : Fin t, ε₂ i * (a (1 + i) : ℤ) =
            2 * (∑ i : Fin t, ε₂ i * (((i : ℕ) : ℤ) + 1)) * (B : ℤ) := by
          calc
            ∑ i : Fin t, ε₂ i * (a (1 + i) : ℤ)
                = ∑ i : Fin t, (ε₂ i * (((i : ℕ) : ℤ) + 1)) * (2 * (B : ℤ)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [hat i (by omega)]
                push_cast; ring
            _ = (∑ i : Fin t, ε₂ i * (((i : ℕ) : ℤ) + 1)) * (2 * (B : ℤ)) :=
                (Finset.sum_mul _ _ _).symm
            _ = 2 * (∑ i : Fin t, ε₂ i * (((i : ℕ) : ℤ) + 1)) * (B : ℤ) := by ring
        rw [hz₁, hz₂]
        let R : ℤ := ∑ i : Fin t, ε₂ i * (((i : ℕ) : ℤ) + 1)
        rcases hε₁ 0 with h | h
        · exact ⟨R - 1, by rw [h]; ring⟩
        · exact ⟨R, by rw [h]; ring⟩
      have hdist : ∀ q : ℤ, ∀ z ∈ signedSums a len, (B : ℤ) ≤ |z - 2 * q * (B : ℤ)| := by
        intro q z hz
        rw [hlen] at hz
        rcases hform L le_rfl z hz with ⟨r, rfl⟩
        have heq : (2 * r + 1) * (B : ℤ) - 2 * q * (B : ℤ) = (2 * (r - q) + 1) * (B : ℤ) := by
          ring
        rw [heq, abs_mul, abs_of_nonneg (Int.natCast_nonneg B)]
        have hodd : (1 : ℤ) ≤ |2 * (r - q) + 1| := Int.one_le_abs (by omega)
        simpa using mul_le_mul_of_nonneg_right hodd (Int.natCast_nonneg B)
      have hatt : ∀ d : ℕ, d + 1 ≤ T →
          ∃ z ∈ signedSums a len, |z + 2 * (d : ℤ) * (B : ℤ)| = (B : ℤ) := by
        intro d hd
        rw [hlen]
        by_cases hpar : Even ((T : ℤ) - (-(d : ℤ)))
        · rcases signed_range_two_mul_all L (-(d : ℤ))
            (by rw [abs_neg, Nat.abs_cast]; exact_mod_cast (by omega : d ≤ T)) hpar with
            ⟨ε₂, hε₂, hsum₂⟩
          let z₂ : ℤ := ∑ i : Fin L, ε₂ i * (a (1 + i) : ℤ)
          have hz₂_eq : z₂ = -2 * (d : ℤ) * (B : ℤ) := by
            calc
              z₂ = (∑ i : Fin L, ε₂ i * (2 * ((i : ℕ) + 1) : ℤ)) * (B : ℤ) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [hat i i.isLt]; push_cast; ring
              _ = -2 * (d : ℤ) * (B : ℤ) := by rw [hsum₂]; ring
          have hzmem : (B : ℤ) + z₂ ∈ signedSums a (1 + L) := by
            rw [signedSums_add]
            refine ⟨(B : ℤ), ⟨fun _ => 1, isSignVec_ones 1, by simp [ha0]⟩,
              z₂, ⟨ε₂, hε₂, rfl⟩, rfl⟩
          refine ⟨(B : ℤ) + z₂, hzmem, ?_⟩
          rw [hz₂_eq]
          have hsimp : (B : ℤ) + -2 * (d : ℤ) * (B : ℤ) + 2 * (d : ℤ) * (B : ℤ) = (B : ℤ) := by
            ring
          rw [hsimp, Nat.abs_cast]
        · have hpar2 : Even ((T : ℤ) - (-((d : ℤ) + 1))) := by
            have hodd : Odd ((T : ℤ) - (-(d : ℤ))) := Int.not_even_iff_odd.mp hpar
            rcases hodd with ⟨k, hk⟩
            exact ⟨k + 1, by omega⟩
          rcases signed_range_two_mul_all L (-((d : ℤ) + 1))
            (by
              have habs : |-((d : ℤ) + 1)| = ((d + 1 : ℕ) : ℤ) := by
                rw [abs_neg]; push_cast; exact abs_of_nonneg (by positivity)
              rw [habs]; exact_mod_cast hd) hpar2 with ⟨ε₂, hε₂, hsum₂⟩
          let z₂ : ℤ := ∑ i : Fin L, ε₂ i * (a (1 + i) : ℤ)
          have hz₂_eq : z₂ = -2 * ((d : ℤ) + 1) * (B : ℤ) := by
            calc
              z₂ = (∑ i : Fin L, ε₂ i * (2 * ((i : ℕ) + 1) : ℤ)) * (B : ℤ) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [hat i i.isLt]; push_cast; ring
              _ = -2 * ((d : ℤ) + 1) * (B : ℤ) := by rw [hsum₂]; ring
          have hzmem : (B : ℤ) + z₂ ∈ signedSums a (1 + L) := by
            rw [signedSums_add]
            refine ⟨(B : ℤ), ⟨fun _ => 1, isSignVec_ones 1, by simp [ha0]⟩,
              z₂, ⟨ε₂, hε₂, rfl⟩, rfl⟩
          refine ⟨(B : ℤ) + z₂, hzmem, ?_⟩
          rw [hz₂_eq]
          have hsimp : (B : ℤ) + -2 * ((d : ℤ) + 1) * (B : ℤ) + 2 * (d : ℤ) * (B : ℤ) =
              -(B : ℤ) := by ring
          rw [hsimp, abs_neg, Nat.abs_cast]
      have hM0 : ∀ t ≤ L, minSignedSum a (1 + t) = B := by
        intro t ht
        apply le_antisymm
        · rcases signed_range_zero_or_neg_one t with ⟨_, ε₂, hε₂, hs₂⟩ | ⟨_, ε₂, hε₂, hs₂⟩
          · let z₂ : ℤ := ∑ i : Fin t, ε₂ i * (a (1 + i) : ℤ)
            have hz₂ : z₂ = 0 := by
              calc
                z₂ = (∑ i : Fin t, ε₂ i * (2 * ((i : ℕ) + 1) : ℤ)) * (B : ℤ) := by
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [hat i (by omega)]; push_cast; ring
                _ = 0 := by rw [hs₂, zero_mul]
            have hmem : (B : ℤ) ∈ signedSums a (1 + t) := by
              rw [signedSums_add]
              exact ⟨(B : ℤ), ⟨fun _ => 1, isSignVec_ones 1, by simp [ha0]⟩,
                z₂, ⟨ε₂, hε₂, rfl⟩, by rw [hz₂, add_zero]⟩
            simpa using minSignedSum_le_of_mem a (1 + t) hmem
          · let z₂ : ℤ := ∑ i : Fin t, ε₂ i * (a (1 + i) : ℤ)
            have hz₂ : z₂ = -2 * (B : ℤ) := by
              calc
                z₂ = (∑ i : Fin t, ε₂ i * (2 * ((i : ℕ) + 1) : ℤ)) * (B : ℤ) := by
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [hat i (by omega)]; push_cast; ring
                _ = -2 * (B : ℤ) := by rw [hs₂]
            have hmem : -(B : ℤ) ∈ signedSums a (1 + t) := by
              rw [signedSums_add]
              exact ⟨(B : ℤ), ⟨fun _ => 1, isSignVec_ones 1, by simp [ha0]⟩,
                z₂, ⟨ε₂, hε₂, rfl⟩, by rw [hz₂]; ring⟩
            simpa using minSignedSum_le_of_mem a (1 + t) hmem
        · rw [le_minSignedSum_iff]
          intro z hz
          rcases hform t ht z hz with ⟨r, rfl⟩
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg B)]
          have h1 : (1 : ℤ) ≤ |2 * r + 1| := Int.one_le_abs (by omega)
          simpa using mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg B)
      exact ⟨hdist, hatt, fun _ => hM0, fun j' h => by cases h⟩
  | succ j ih =>
      rcases ih with ⟨ih_dist, ih_att, _, _⟩
      intro a st len v' L' T'
      let prev := stageState c B j
      let N := prev.1.length
      let S := prev.2.1
      let v := prev.2.2
      let L := plateauLen B j
      rcases stageState_bounds hc hB j with ⟨hv, hSlo, hShi⟩
      rcases transParams_spec hc hB hv hSlo hShi with
        ⟨_, _, _, _, _, hm_half, hu_add, _, _, _, _, _, hgap, _⟩
      let p := transParams (cStage c j) S v
      let m := p.2.2.1
      let u := p.2.2.2
      have hm_half' : m + 6 ≤ plateauLen B j * (plateauLen B j + 1) / 2 := hm_half
      have hlen : len = N + 8 + L' := by
        change (prev.1 ++ stageBlock c B (j + 1) S v).length = N + 8 + L'
        rw [List.length_append, stageBlock_length_succ]
        omega
      have hS_eq : ∑ i ∈ Finset.range N, (a i : ℤ) = (S : ℤ) := by
        rw [← Nat.cast_sum, sum_range_counterSeq c B j N le_rfl, List.take_length,
          ← stageState_sum c B j]
      have ha_u : a N = u := counterSeq_succ_u c B j
      have ha_tr : ∀ r : ℕ, r < 7 → a (N + 1 + r) = v' + 2 * r * v :=
        fun r hr => counterSeq_succ_tr c B j r hr
      have ha_pl : ∀ i : ℕ, i < L' → a (N + 8 + i) = 2 * (i + 1) * v' :=
        fun i hi => counterSeq_succ_plat c B j i hi
      -- Offset vector d : Fin 8 → ℤ giving a (N + r) = v' + 2 * d r * v.
      let dVec : Fin 8 → ℤ := fun r => if r.val = 0 then -(m : ℤ) else ((r.val : ℤ) - 1)
      have ha_8 : ∀ r : Fin 8, (a (N + r.val) : ℤ) = (v' : ℤ) + 2 * dVec r * (v : ℤ) := by
        intro r
        by_cases h0 : r.val = 0
        · simp only [h0, add_zero, ha_u, dVec, ↓reduceIte]
          have hc : (u : ℤ) + 2 * (m : ℤ) * (v : ℤ) = (v' : ℤ) := by exact_mod_cast hu_add
          linarith [hc]
        · have hr7 : r.val - 1 < 7 := by omega
          have heq : N + r.val = N + 1 + (r.val - 1) := by omega
          rw [heq, ha_tr (r.val - 1) hr7]
          simp only [dVec, h0, ↓reduceIte]
          have hr1 : ((r.val - 1 : ℕ) : ℤ) = (r.val : ℤ) - 1 := by omega
          push_cast
          rw [hr1]
      have hsum_dVec : ∑ r : Fin 8, |dVec r| = (m : ℤ) + 21 := by
        simp [Fin.sum_univ_eight, dVec]
        omega
      -- General lower bound for any t ≤ L' and any shift 2 * q * v'.
      have hlb_all : ∀ t ≤ L', ∀ q : ℤ, ∀ z ∈ signedSums a (N + 8 + t),
          (B : ℤ) ≤ |z - 2 * q * (v' : ℤ)| := by
        intro t ht q z hz
        have hassoc : N + 8 + t = N + (8 + t) := by omega
        rw [hassoc, signedSums_add] at hz
        rcases hz with ⟨z₀, hz₀, z₁₂, hz₁₂, rfl⟩
        rcases (signedSums_add (fun i => a (N + i)) 8 t z₁₂).mp hz₁₂ with
          ⟨z₁, ⟨ε₁, hε₁, rfl⟩, z₂, ⟨ε₂, hε₂, rfl⟩, rfl⟩
        let e : ℤ := ∑ r : Fin 8, ε₁ r
        let D : ℤ := ∑ r : Fin 8, ε₁ r * dVec r
        let R : ℤ := ∑ i : Fin t, ε₂ i * (((i : ℕ) : ℤ) + 1)
        have hz₁_eq : ∑ r : Fin 8, ε₁ r * (a (N + r.val) : ℤ) =
            e * (v' : ℤ) + 2 * D * (v : ℤ) := by
          simp_rw [ha_8]
          dsimp [e, D]
          calc
            ∑ r : Fin 8, ε₁ r * ((v' : ℤ) + 2 * dVec r * (v : ℤ))
                = (∑ r : Fin 8, ε₁ r * (v' : ℤ)) +
                    ∑ r : Fin 8, (ε₁ r * dVec r) * (2 * (v : ℤ)) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun r _ => by ring
            _ = (∑ r : Fin 8, ε₁ r) * (v' : ℤ) +
                  2 * (∑ r : Fin 8, ε₁ r * dVec r) * (v : ℤ) := by
                rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
        have hz₂_eq : ∑ i : Fin t, ε₂ i * (a (N + (8 + i.val)) : ℤ) = 2 * R * (v' : ℤ) := by
          dsimp [R]
          calc
            ∑ i : Fin t, ε₂ i * (a (N + (8 + i.val)) : ℤ)
                = ∑ i : Fin t, (ε₂ i * (((i : ℕ) : ℤ) + 1)) * (2 * (v' : ℤ)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                have hidx : N + (8 + i.val) = N + 8 + i.val := by omega
                rw [hidx, ha_pl i.val (by omega)]
                push_cast; ring
            _ = 2 * (∑ i : Fin t, ε₂ i * (((i : ℕ) : ℤ) + 1)) * (v' : ℤ) := by
                rw [← Finset.sum_mul]; ring
        have he_even : Even e := by
          have hdiff : Even (e - 8) := by
            have h8 : (8 : ℤ) = ∑ _r : Fin 8, (1 : ℤ) := by simp
            rw [h8, ← Finset.sum_sub_distrib]
            refine Finset.even_sum _ fun r _ => ?_
            rcases hε₁ r with h | h <;> simp [h]
          rcases hdiff with ⟨s, hs⟩
          exact ⟨s + 4, by omega⟩
        let s : ℤ := e + 2 * R - 2 * q
        have hs_even : Even s := by
          rcases he_even with ⟨e₀, he₀⟩
          exact ⟨e₀ + R - q, by dsimp [s]; omega⟩
        have htot : z₀ + (∑ r : Fin 8, ε₁ r * (a (N + r.val) : ℤ) +
              ∑ i : Fin t, ε₂ i * (a (N + (8 + i.val)) : ℤ)) - 2 * q * (v' : ℤ) =
            z₀ + s * (v' : ℤ) + 2 * D * (v : ℤ) := by
          rw [hz₁_eq, hz₂_eq]; dsimp [s]; ring
        rw [htot]
        by_cases hs0 : s = 0
        · rw [hs0, zero_mul, add_zero]
          have hrew : z₀ + 2 * D * (v : ℤ) = z₀ - 2 * (-D) * (v : ℤ) := by ring
          rw [hrew]
          exact ih_dist (-D) z₀ hz₀
        · have hs2 : (2 : ℤ) ≤ |s| := by
            rcases hs_even with ⟨s₀, hs₀⟩
            have h1 : (1 : ℤ) ≤ |s₀| := Int.one_le_abs (fun h0 => hs0 (by omega))
            have : s = 2 * s₀ := by omega
            rw [this, abs_mul, show |(2 : ℤ)| = 2 from rfl]; linarith [h1]
          have hD_le : |D| ≤ (m : ℤ) + 21 := by
            calc
              |D| ≤ ∑ r : Fin 8, |ε₁ r * dVec r| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ r : Fin 8, |dVec r| := by
                  refine Finset.sum_congr rfl fun r _ => by
                    rw [abs_mul, abs_of_isSignVec hε₁ r, one_mul]
              _ = (m : ℤ) + 21 := hsum_dVec
          have hz₀_le : |z₀| ≤ (S : ℤ) := by
            have h := abs_le_sum_of_mem_signedSums a N hz₀
            rwa [hS_eq] at h
          have hmain : 2 * (v' : ℤ) ≤ |s * (v' : ℤ)| := by
            rw [abs_mul, Nat.abs_cast]
            exact mul_le_mul_of_nonneg_right hs2 (Int.natCast_nonneg v')
          have hDmul : |2 * D * (v : ℤ)| ≤ (2 * (m : ℤ) + 42) * (v : ℤ) := by
            rw [abs_mul, abs_mul, show |(2 : ℤ)| = 2 from rfl, Nat.abs_cast]
            exact mul_le_mul_of_nonneg_right (by linarith [hD_le]) (Int.natCast_nonneg v)
          have hgapZ : (S : ℤ) + 42 * (v : ℤ) + (B : ℤ) ≤
              2 * (v' : ℤ) - 2 * (m : ℤ) * (v : ℤ) := by
            have h1 : (u : ℤ) + 2 * (m : ℤ) * (v : ℤ) = (v' : ℤ) := by exact_mod_cast hu_add
            have h2 : (S : ℤ) + 42 * (v : ℤ) + (B : ℤ) ≤ (u : ℤ) + (v' : ℤ) := by
              exact_mod_cast hgap
            linarith [h1, h2]
          have htri : |s * (v' : ℤ)| ≤
              |z₀ + s * (v' : ℤ) + 2 * D * (v : ℤ)| + |z₀| + |2 * D * (v : ℤ)| := by
            have h1 := abs_sub (z₀ + s * (v' : ℤ) + 2 * D * (v : ℤ)) (z₀ + 2 * D * (v : ℤ))
            have hsub : z₀ + s * (v' : ℤ) + 2 * D * (v : ℤ) - (z₀ + 2 * D * (v : ℤ)) =
                s * (v' : ℤ) := by ring
            rw [hsub] at h1
            have h2 := abs_add_le z₀ (2 * D * (v : ℤ))
            linarith
          linarith
      -- Explicit 8-sign vectors with sum 0 (giving D = m + 1) and sum +2 (giving D = m + 5).
      let εZero : Fin 8 → ℤ := ![-1, 1, 1, -1, -1, 1, -1, 1]
      let εTwo : Fin 8 → ℤ := ![-1, 1, 1, 1, -1, 1, -1, 1]
      have hεZero : IsSignVec εZero := by
        intro r; fin_cases r <;> simp [εZero]
      have hεTwo : IsSignVec εTwo := by
        intro r; fin_cases r <;> simp [εTwo]
      have hsumZero : ∑ r : Fin 8, εZero r * (a (N + r.val) : ℤ) =
          2 * ((m : ℤ) + 1) * (v : ℤ) := by
        simp_rw [ha_8]
        simp [Fin.sum_univ_eight, εZero, dVec]
        ring
      have hsumTwo : ∑ r : Fin 8, εTwo r * (a (N + r.val) : ℤ) =
          2 * (v' : ℤ) + 2 * ((m : ℤ) + 5) * (v : ℤ) := by
        simp_rw [ha_8]
        simp [Fin.sum_univ_eight, εTwo, dVec]
        ring
      have hatt' : ∀ d : ℕ, d + 1 ≤ T' →
          ∃ z ∈ signedSums a len, |z + 2 * (d : ℤ) * (v' : ℤ)| = (B : ℤ) := by
        intro d hd
        rw [hlen]
        by_cases hpar : Even ((T' : ℤ) - (-(d : ℤ)))
        · rcases signed_range_two_mul_all L' (-(d : ℤ))
            (by rw [abs_neg, Nat.abs_cast]; exact_mod_cast (by omega : d ≤ T')) hpar with
            ⟨ε₂, hε₂, hs₂⟩
          rcases ih_att (m + 1) (by omega) with ⟨z₀, hz₀, hz₀_abs⟩
          let z₂ : ℤ := ∑ i : Fin L', ε₂ i * (a (N + (8 + i.val)) : ℤ)
          have hz₂ : z₂ = -2 * (d : ℤ) * (v' : ℤ) := by
            calc
              z₂ = (∑ i : Fin L', ε₂ i * (2 * ((i : ℕ) + 1) : ℤ)) * (v' : ℤ) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  have hidx : N + (8 + i.val) = N + 8 + i.val := by omega
                  rw [hidx, ha_pl i.val i.isLt]; push_cast; ring
              _ = -2 * (d : ℤ) * (v' : ℤ) := by rw [hs₂]; ring
          let z₁ : ℤ := ∑ r : Fin 8, εZero r * (a (N + r.val) : ℤ)
          have hmem : z₀ + (z₁ + z₂) ∈ signedSums a (N + 8 + L') := by
            have hassoc : N + 8 + L' = N + (8 + L') := by omega
            rw [hassoc, signedSums_add]
            refine ⟨z₀, hz₀, z₁ + z₂, ?_, rfl⟩
            rw [signedSums_add]
            exact ⟨z₁, ⟨εZero, hεZero, rfl⟩, z₂, ⟨ε₂, hε₂, rfl⟩, rfl⟩
          refine ⟨z₀ + (z₁ + z₂), hmem, ?_⟩
          dsimp only [z₁]; rw [hsumZero, hz₂]
          have hrew : z₀ + (2 * ((m : ℤ) + 1) * (v : ℤ) + -2 * (d : ℤ) * (v' : ℤ)) +
              2 * (d : ℤ) * (v' : ℤ) = z₀ + 2 * ((m + 1 : ℕ) : ℤ) * (v : ℤ) := by
            push_cast; ring
          rw [hrew, hz₀_abs]
        · have hpar2 : Even ((T' : ℤ) - (-((d : ℤ) + 1))) := by
            rcases Int.not_even_iff_odd.mp hpar with ⟨k, hk⟩
            exact ⟨k + 1, by omega⟩
          rcases signed_range_two_mul_all L' (-((d : ℤ) + 1))
            (by
              have habs : |-((d : ℤ) + 1)| = ((d + 1 : ℕ) : ℤ) := by
                rw [abs_neg]; push_cast; exact abs_of_nonneg (by positivity)
              rw [habs]; exact_mod_cast hd) hpar2 with ⟨ε₂, hε₂, hs₂⟩
          rcases ih_att (m + 5) (by omega) with ⟨z₀, hz₀, hz₀_abs⟩
          let z₂ : ℤ := ∑ i : Fin L', ε₂ i * (a (N + (8 + i.val)) : ℤ)
          have hz₂ : z₂ = -2 * ((d : ℤ) + 1) * (v' : ℤ) := by
            calc
              z₂ = (∑ i : Fin L', ε₂ i * (2 * ((i : ℕ) + 1) : ℤ)) * (v' : ℤ) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  have hidx : N + (8 + i.val) = N + 8 + i.val := by omega
                  rw [hidx, ha_pl i.val i.isLt]; push_cast; ring
              _ = -2 * ((d : ℤ) + 1) * (v' : ℤ) := by rw [hs₂]; ring
          let z₁ : ℤ := ∑ r : Fin 8, εTwo r * (a (N + r.val) : ℤ)
          have hmem : z₀ + (z₁ + z₂) ∈ signedSums a (N + 8 + L') := by
            have hassoc : N + 8 + L' = N + (8 + L') := by omega
            rw [hassoc, signedSums_add]
            refine ⟨z₀, hz₀, z₁ + z₂, ?_, rfl⟩
            rw [signedSums_add]
            exact ⟨z₁, ⟨εTwo, hεTwo, rfl⟩, z₂, ⟨ε₂, hε₂, rfl⟩, rfl⟩
          refine ⟨z₀ + (z₁ + z₂), hmem, ?_⟩
          dsimp only [z₁]; rw [hsumTwo, hz₂]
          have hrew : z₀ + (2 * (v' : ℤ) + 2 * ((m : ℤ) + 5) * (v : ℤ) +
              -2 * ((d : ℤ) + 1) * (v' : ℤ)) + 2 * (d : ℤ) * (v' : ℤ) =
              z₀ + 2 * ((m + 5 : ℕ) : ℤ) * (v : ℤ) := by
            push_cast; ring
          rw [hrew, hz₀_abs]
      have hMj : ∀ t ≤ L', minSignedSum a (N + 8 + t) = B := by
        intro t ht
        apply le_antisymm
        · rcases signed_range_zero_or_neg_one t with ⟨_, ε₂, hε₂, hs₂⟩ | ⟨_, ε₂, hε₂, hs₂⟩
          · rcases ih_att (m + 1) (by omega) with ⟨z₀, hz₀, hz₀_abs⟩
            let z₁ : ℤ := ∑ r : Fin 8, εZero r * (a (N + r.val) : ℤ)
            let z₂ : ℤ := ∑ i : Fin t, ε₂ i * (a (N + (8 + i.val)) : ℤ)
            have hz₂ : z₂ = 0 := by
              calc
                z₂ = (∑ i : Fin t, ε₂ i * (2 * ((i : ℕ) + 1) : ℤ)) * (v' : ℤ) := by
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    have hidx : N + (8 + i.val) = N + 8 + i.val := by omega
                    rw [hidx, ha_pl i.val (by omega)]; push_cast; ring
                _ = 0 := by rw [hs₂, zero_mul]
            have hmem : z₀ + (z₁ + z₂) ∈ signedSums a (N + 8 + t) := by
              have hassoc : N + 8 + t = N + (8 + t) := by omega
              rw [hassoc, signedSums_add]
              refine ⟨z₀, hz₀, z₁ + z₂, ?_, rfl⟩
              rw [signedSums_add]
              exact ⟨z₁, ⟨εZero, hεZero, rfl⟩, z₂, ⟨ε₂, hε₂, rfl⟩, rfl⟩
            have hle := minSignedSum_le_of_mem a (N + 8 + t) hmem
            have habs : (z₀ + (z₁ + z₂)).natAbs = B := by
              have h1 : |(z₀ + (z₁ + z₂) : ℤ)| = (B : ℤ) := by
                dsimp only [z₁]; rw [hsumZero, hz₂, add_zero]
                simpa [Nat.cast_add] using hz₀_abs
              exact Int.natAbs_eq_iff.mpr
                (by cases abs_cases (z₀ + (z₁ + z₂)) <;> [left; right] <;> omega)
            exact habs ▸ hle
          · rcases ih_att (m + 5) (by omega) with ⟨z₀, hz₀, hz₀_abs⟩
            let z₁ : ℤ := ∑ r : Fin 8, εTwo r * (a (N + r.val) : ℤ)
            let z₂ : ℤ := ∑ i : Fin t, ε₂ i * (a (N + (8 + i.val)) : ℤ)
            have hz₂ : z₂ = -2 * (v' : ℤ) := by
              calc
                z₂ = (∑ i : Fin t, ε₂ i * (2 * ((i : ℕ) + 1) : ℤ)) * (v' : ℤ) := by
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    have hidx : N + (8 + i.val) = N + 8 + i.val := by omega
                    rw [hidx, ha_pl i.val (by omega)]; push_cast; ring
                _ = -2 * (v' : ℤ) := by rw [hs₂]
            have hmem : z₀ + (z₁ + z₂) ∈ signedSums a (N + 8 + t) := by
              have hassoc : N + 8 + t = N + (8 + t) := by omega
              rw [hassoc, signedSums_add]
              refine ⟨z₀, hz₀, z₁ + z₂, ?_, rfl⟩
              rw [signedSums_add]
              exact ⟨z₁, ⟨εTwo, hεTwo, rfl⟩, z₂, ⟨ε₂, hε₂, rfl⟩, rfl⟩
            have hle := minSignedSum_le_of_mem a (N + 8 + t) hmem
            have habs : (z₀ + (z₁ + z₂)).natAbs = B := by
              have h1 : |(z₀ + (z₁ + z₂) : ℤ)| = (B : ℤ) := by
                dsimp only [z₁]; rw [hsumTwo, hz₂]
                have hrew : z₀ + (2 * (v' : ℤ) + 2 * ((m : ℤ) + 5) * (v : ℤ) + -2 * (v' : ℤ)) =
                    z₀ + 2 * ((m + 5 : ℕ) : ℤ) * (v : ℤ) := by push_cast; ring
                rw [hrew, hz₀_abs]
              exact Int.natAbs_eq_iff.mpr
                (by cases abs_cases (z₀ + (z₁ + z₂)) <;> [left; right] <;> omega)
            exact habs ▸ hle
        · rw [le_minSignedSum_iff]
          intro z hz
          simpa using hlb_all t ht 0 z hz
      refine ⟨fun q z hz => hlb_all L' le_rfl q z (hlen ▸ hz), hatt',
        fun h => (Nat.succ_ne_zero j h).elim, fun j' hj' => ?_⟩
      have hjj : j = j' := Nat.succ.inj hj'
      subst hjj
      exact hMj

private lemma sum_sq_Icc_ge (L : ℕ) :
    (L : ℝ) ^ 3 ≤ 3 * ∑ t ∈ Finset.Icc 1 L, ((t : ℝ) ^ 2) := by
  induction L with
  | zero => simp
  | succ L ih =>
      have hsplit : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : (L + 1) ∉ Finset.Icc 1 L := by simp
      rw [hsplit, Finset.sum_insert hnot]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) L, sq_nonneg (L : ℝ)]

private lemma stage_L2_lower_bound {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {L v v' k : ℕ} (hL : 1 ≤ L) (hk : k ≤ 2 * L ^ 2) (hv' : v' = 2 * k * v + 1) :
    nearestIntDist θ ^ 2 / (48 * (L : ℝ)) ≤
      nearestIntDist (θ * (v' : ℝ)) ^ 2 +
        ∑ t ∈ Finset.Icc 1 L, nearestIntDist (θ * ((2 * t * v : ℕ) : ℝ)) ^ 2 := by
  let δ : ℝ := nearestIntDist θ
  let α : ℝ := nearestIntDist (θ * (2 * (v : ℝ)))
  let β : ℝ := nearestIntDist (θ * (v' : ℝ))
  have hδ_pos : 0 < δ := nearestIntDist_pos_of_mem_Ioo hθ
  have hδ_half : δ ≤ 1 / 2 := nearestIntDist_le_half θ
  have hα_nn : 0 ≤ α := nearestIntDist_nonneg _
  have hβ_nn : 0 ≤ β := nearestIntDist_nonneg _
  have hLr : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 L, nearestIntDist (θ * ((2 * t * v : ℕ) : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htri : δ ≤ β + 2 * (L : ℝ) ^ 2 * α := by
    have hθ_eq : θ = θ * (v' : ℝ) - (k : ℝ) * (θ * (2 * (v : ℝ))) := by
      rw [hv']; push_cast; ring
    have h1 : δ ≤ β + nearestIntDist ((k : ℝ) * (θ * (2 * (v : ℝ)))) := by
      dsimp [δ, β]
      conv_lhs => rw [hθ_eq]
      exact nearestIntDist_sub_le _ _
    have h2 : nearestIntDist ((k : ℝ) * (θ * (2 * (v : ℝ)))) ≤ (k : ℝ) * α :=
      nearestIntDist_natMul_le k _
    have hkR : (k : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by exact_mod_cast hk
    nlinarith
  by_cases hβ : δ / 2 ≤ β
  · have h1 : δ ^ 2 / (48 * (L : ℝ)) ≤ δ ^ 2 / 4 :=
      div_le_div_of_nonneg_left (sq_nonneg δ) (by norm_num) (by linarith)
    have h2 : δ ^ 2 / 4 ≤ β ^ 2 := by nlinarith
    linarith
  · push Not at hβ
    have hα_lb : δ / (4 * (L : ℝ) ^ 2) ≤ α := by
      have h1 : δ / 2 ≤ 2 * (L : ℝ) ^ 2 * α := by linarith
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_lb
    by_cases hLα : (L : ℝ) * α ≤ 1 / 2
    · have hterm : ∀ t ∈ Finset.Icc 1 L,
          nearestIntDist (θ * ((2 * t * v : ℕ) : ℝ)) ^ 2 = (t : ℝ) ^ 2 * α ^ 2 := by
        intro t ht
        have htL : (t : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).2
        have hrew : θ * ((2 * t * v : ℕ) : ℝ) = (t : ℝ) * (θ * (2 * (v : ℝ))) := by
          push_cast; ring
        rw [hrew, nearestIntDist_natMul_eq t _ (by nlinarith)]
        ring
      have hseq : ∑ t ∈ Finset.Icc 1 L, nearestIntDist (θ * ((2 * t * v : ℕ) : ℝ)) ^ 2 =
          (∑ t ∈ Finset.Icc 1 L, (t : ℝ) ^ 2) * α ^ 2 := by
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hsq := sum_sq_Icc_ge L
      have hα2 : (δ / (4 * (L : ℝ) ^ 2)) ^ 2 ≤ α ^ 2 :=
        pow_le_pow_left₀ (by positivity) hα_lb 2
      have hprod : ((L : ℝ) ^ 3 / 3) * (δ / (4 * (L : ℝ) ^ 2)) ^ 2 ≤
          (∑ t ∈ Finset.Icc 1 L, (t : ℝ) ^ 2) * α ^ 2 :=
        mul_le_mul (by linarith) hα2 (by positivity) (by positivity)
      have hsimp : ((L : ℝ) ^ 3 / 3) * (δ / (4 * (L : ℝ) ^ 2)) ^ 2 =
          δ ^ 2 / (48 * (L : ℝ)) := by
        field_simp; ring
      have hβnn : 0 ≤ nearestIntDist (θ * (v' : ℝ)) ^ 2 := sq_nonneg _
      have hle_sum : (∑ t ∈ Finset.Icc 1 L, (t : ℝ) ^ 2) * α ^ 2 ≤
          ∑ t ∈ Finset.Icc 1 L, nearestIntDist (θ * ((2 * t * v : ℕ) : ℝ)) ^ 2 := by linarith
      linarith [hprod, hsimp, hβnn, hle_sum]
    · push Not at hLα
      by_cases hα4 : (1 / 4 : ℝ) ≤ α
      · have h1mem : (1 : ℕ) ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨le_rfl, hL⟩
        have h1val : (1 / 16 : ℝ) ≤ nearestIntDist (θ * ((2 * 1 * v : ℕ) : ℝ)) ^ 2 := by
          have hrew : θ * ((2 * 1 * v : ℕ) : ℝ) = θ * (2 * (v : ℝ)) := by push_cast; ring
          rw [hrew]
          change (1 / 16 : ℝ) ≤ α ^ 2
          nlinarith
        have hsingle := Finset.single_le_sum (fun t _ => sq_nonneg
          (nearestIntDist (θ * ((2 * t * v : ℕ) : ℝ)))) h1mem
        have hδ16 : δ ^ 2 / (48 * (L : ℝ)) ≤ 1 / 16 := by
          have hδ4 : δ ^ 2 ≤ 1 / 4 := by nlinarith
          calc
            δ ^ 2 / (48 * (L : ℝ)) ≤ (1 / 4) / 48 :=
                div_le_div₀ (by norm_num) hδ4 (by norm_num) (by linarith)
            _ ≤ 1 / 16 := by norm_num
        have hβnn : 0 ≤ nearestIntDist (θ * (v' : ℝ)) ^ 2 := sq_nonneg _
        linarith [hδ16, h1val, hsingle, hβnn]
      · push Not at hα4
        let t₀ : ℕ := ⌊1 / (4 * α)⌋₊ + 1
        have ht₀_lo : (1 / 4 : ℝ) < (t₀ : ℝ) * α := by
          have hlt := Nat.lt_floor_add_one (1 / (4 * α))
          have hmul := mul_lt_mul_of_pos_right hlt (show 0 < 4 * α by positivity)
          rw [div_mul_cancel₀ 1 (by positivity)] at hmul
          have htc : (t₀ : ℝ) = (⌊1 / (4 * α)⌋₊ : ℝ) + 1 := by dsimp [t₀]; push_cast; ring
          rw [htc]; linarith [hmul]
        have ht₀_hi : (t₀ : ℝ) * α < 1 / 2 := by
          have hle := Nat.floor_le (show 0 ≤ 1 / (4 * α) by positivity)
          have hmul := mul_le_mul_of_nonneg_right hle (show 0 ≤ 4 * α by positivity)
          rw [div_mul_cancel₀ 1 (by positivity)] at hmul
          have htc : (t₀ : ℝ) = (⌊1 / (4 * α)⌋₊ : ℝ) + 1 := by dsimp [t₀]; push_cast; ring
          rw [htc]; linarith [hmul, hα4]
        have ht₀_mem : t₀ ∈ Finset.Icc 1 L := by
          refine Finset.mem_Icc.mpr ⟨by dsimp [t₀]; omega, ?_⟩
          have hlt : (t₀ : ℝ) * α < (L : ℝ) * α := by linarith
          exact (Nat.cast_lt.mp (lt_of_mul_lt_mul_right hlt hα_nn)).le
        have ht₀_val : (1 / 16 : ℝ) ≤ nearestIntDist (θ * ((2 * t₀ * v : ℕ) : ℝ)) ^ 2 := by
          have hrew : θ * ((2 * t₀ * v : ℕ) : ℝ) = (t₀ : ℝ) * (θ * (2 * (v : ℝ))) := by
            push_cast; ring
          rw [hrew, nearestIntDist_natMul_eq t₀ _ ht₀_hi.le]
          nlinarith
        have hsingle := Finset.single_le_sum (fun t _ => sq_nonneg
          (nearestIntDist (θ * ((2 * t * v : ℕ) : ℝ)))) ht₀_mem
        have hδ16 : δ ^ 2 / (48 * (L : ℝ)) ≤ 1 / 16 := by
          have hδ4 : δ ^ 2 ≤ 1 / 4 := by nlinarith
          calc
            δ ^ 2 / (48 * (L : ℝ)) ≤ (1 / 4) / 48 :=
                div_le_div₀ (by norm_num) hδ4 (by norm_num) (by linarith)
            _ ≤ 1 / 16 := by norm_num
        have hβnn : 0 ≤ nearestIntDist (θ * (v' : ℝ)) ^ 2 := sq_nonneg _
        linarith [hδ16, ht₀_val, hsingle, hβnn]

private lemma counterSeq_stepRatio_stage {c : ℝ} (hc : c ∈ Set.Icc criticalRatio 1)
    {B : ℕ} (hB : 2 ≤ B) (j n : ℕ)
    (hlo : (stageState c B j).1.length ≤ n)
    (hhi : n < (stageState c B (j + 1)).1.length) :
    stepRatio (counterSeq c B) n ≤ cStage c j := by
  let a := counterSeq c B
  let len : ℕ → ℕ := fun k => (stageState c B k).1.length
  rcases stageState_bounds hc hB j with ⟨hv, hSlo, hShi⟩
  rcases transParams_spec hc hB hv hSlo hShi with
    ⟨_, _, _, hv'200, _, _, _, _, _, hu_le, _, hv'_rat, _, _⟩
  rcases cStage_props hc j with ⟨_, h414, _, _, _⟩
  have hc₁_nn : 0 ≤ cStage c j := by linarith [h414]
  let c₁ := cStage c j
  let S := (stageState c B j).2.1
  let v := (stageState c B j).2.2
  let p := transParams c₁ S v
  let v' := p.2.1
  let u := p.2.2.2
  have hsum_len : ∑ i ∈ Finset.range (len j), a i = S := by
    rw [sum_range_counterSeq c B j (len j) le_rfl, List.take_length, ← stageState_sum c B j]
  have h1n : 1 ≤ n := by
    have h0len : 1 ≤ len 0 := by simp [len, stageState, stageBlock]
    have hmono : len 0 ≤ len j := (stageState_length_strictMono c B).monotone (Nat.zero_le j)
    exact h0len.trans (hmono.trans hlo)
  have ha0_pos : 0 < a 0 := by change 0 < counterSeq c B 0; rw [counterSeq_zero_val]; omega
  have hpos_den : (0 : ℝ) < ∑ i ∈ Finset.range n, (a i : ℝ) := by
    have h1 : a 0 ≤ ∑ i ∈ Finset.range n, a i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    rw [← Nat.cast_sum]; exact_mod_cast lt_of_lt_of_le ha0_pos h1
  unfold stepRatio
  rw [div_le_iff₀ hpos_den]
  rw [stageState_length_succ] at hhi
  change len j ≤ n at hlo
  change n < len j + 8 + plateauLen B (j + 1) at hhi
  have hrec_tr : ∀ s : ℕ, s ≤ 7 →
      S + u + s * v' ≤ ∑ i ∈ Finset.range (len j + 1 + s), a i := by
    intro s hs
    induction s with
    | zero =>
        simp only [zero_mul, add_zero]
        rw [Finset.sum_range_succ, hsum_len]
        exact le_of_eq (congrArg (S + ·) (counterSeq_succ_u c B j).symm)
    | succ s ihs =>
        rw [show len j + 1 + (s + 1) = (len j + 1 + s) + 1 by omega, Finset.sum_range_succ]
        have htr : a (len j + 1 + s) = v' + 2 * s * v := counterSeq_succ_tr c B j s (by omega)
        rw [htr, show S + u + (s + 1) * v' = (S + u + s * v') + v' by ring]
        exact Nat.add_le_add (ihs (by omega)) (Nat.le_add_right v' _)
  by_cases hc1 : n = len j
  · rw [hc1, show counterSeq c B (len j) = u from counterSeq_succ_u c B j, ← Nat.cast_sum, hsum_len]
    exact hu_le
  · by_cases hc2 : n < len j + 8
    · let r := n - (len j + 1)
      have hr7 : r < 7 := by omega
      rw [show n = len j + 1 + r by omega,
        show counterSeq c B (len j + 1 + r) = v' + 2 * r * v from counterSeq_succ_tr c B j r hr7]
      have hdenR : (S : ℝ) + (u : ℝ) + (r : ℝ) * (v' : ℝ) ≤
          ∑ i ∈ Finset.range (len j + 1 + r), (a i : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hrec_tr r hr7.le
      have hv'200R : 200 * (v : ℝ) ≤ (v' : ℝ) := by exact_mod_cast hv'200
      have h2v : 2 * (v : ℝ) ≤ c₁ * (v' : ℝ) := by
        have := mul_le_mul (show (4 / 10 : ℝ) ≤ c₁ by linarith [h414]) hv'200R
          (by positivity) hc₁_nn
        linarith [this, Nat.cast_nonneg (α := ℝ) v]
      have hr_step : 2 * (r : ℝ) * (v : ℝ) ≤ c₁ * ((r : ℝ) * (v' : ℝ)) := by
        have := mul_le_mul_of_nonneg_left h2v (Nat.cast_nonneg (α := ℝ) r)
        linarith [this, show (r : ℝ) * (c₁ * (v' : ℝ)) = c₁ * ((r : ℝ) * (v' : ℝ)) by ring,
          show (r : ℝ) * (2 * (v : ℝ)) = 2 * (r : ℝ) * (v : ℝ) by ring]
      have hden_mul := mul_le_mul_of_nonneg_left hdenR hc₁_nn
      push_cast; linarith [hv'_rat, hr_step, hden_mul]
    · let i := n - (len j + 8)
      have hiL : i < plateauLen B (j + 1) := by omega
      rw [show n = len j + 8 + i by omega,
        show counterSeq c B (len j + 8 + i) = 2 * (i + 1) * v' from
          counterSeq_succ_plat c B j i hiL]
      have hplat : ∀ s : ℕ, s ≤ plateauLen B (j + 1) →
          S + u + (7 + s * (s + 1)) * v' ≤ ∑ m ∈ Finset.range (len j + 8 + s), a m := by
        intro s hs
        induction s with
        | zero => simpa [show len j + 1 + 7 = len j + 8 by omega] using hrec_tr 7 le_rfl
        | succ s ihs =>
            rw [show len j + 8 + (s + 1) = (len j + 8 + s) + 1 by omega, Finset.sum_range_succ,
              show a (len j + 8 + s) = 2 * (s + 1) * v' from
              counterSeq_succ_plat c B j s (by omega),
              show S + u + (7 + (s + 1) * (s + 1 + 1)) * v' =
                (S + u + (7 + s * (s + 1)) * v') + 2 * (s + 1) * v' by ring]
            exact Nat.add_le_add (ihs (by omega)) le_rfl
      have hdenR : (S : ℝ) + (u : ℝ) + (7 + (i : ℝ) * ((i : ℝ) + 1)) * (v' : ℝ) ≤
          ∑ m ∈ Finset.range (len j + 8 + i), (a m : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hplat i hiL.le
      have hquad : 2 * ((i : ℝ) + 1) ≤ 1 + c₁ * (7 + (i : ℝ) * ((i : ℝ) + 1)) := by
        have h1 : (4 / 10 : ℝ) * (7 + (i : ℝ) * ((i : ℝ) + 1)) ≤
            c₁ * (7 + (i : ℝ) * ((i : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith [h414]) (by positivity)
        have hsq : 0 ≤ (4 / 10 : ℝ) * ((i : ℝ) - 2) ^ 2 := by positivity
        linarith [h1, hsq]
      have hqmul := mul_le_mul_of_nonneg_right hquad (Nat.cast_nonneg (α := ℝ) v')
      have hden_mul := mul_le_mul_of_nonneg_left hdenR hc₁_nn
      have hdist : (1 + c₁ * (7 + (i : ℝ) * ((i : ℝ) + 1))) * (v' : ℝ) =
          (v' : ℝ) + c₁ * ((7 + (i : ℝ) * ((i : ℝ) + 1)) * (v' : ℝ)) := by ring
      push_cast; linarith [hqmul, hdist, hv'_rat, hden_mul]

private lemma not_summable_one_div_add_one :
    ¬ Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) := by
  intro hs
  have hblock : ∀ m : ℕ,
      (1 / 2 : ℝ) ≤
        ∑ k ∈ Finset.Ico ((2 : ℕ) ^ m) ((2 : ℕ) ^ (m + 1)), (1 : ℝ) / ((k : ℝ) + 1) := by
    intro m
    have hterm : ∀ k ∈ Finset.Ico ((2 : ℕ) ^ m) ((2 : ℕ) ^ (m + 1)),
        (1 : ℝ) / ((2 : ℝ) ^ (m + 1)) ≤ (1 : ℝ) / ((k : ℝ) + 1) := by
      intro k hk
      have hkle : k + 1 ≤ (2 : ℕ) ^ (m + 1) := Nat.succ_le_of_lt (Finset.mem_Ico.mp hk).2
      have hkleR : (k : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hkle
      exact one_div_le_one_div_of_le (by positivity) hkleR
    have hcard : (Finset.Ico ((2 : ℕ) ^ m) ((2 : ℕ) ^ (m + 1))).card = (2 : ℕ) ^ m := by
      rw [Nat.card_Ico, pow_succ]; omega
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum
    have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ m * ((1 : ℝ) / (2 : ℝ) ^ (m + 1)) := by
      rw [pow_succ]; field_simp
    linarith [hsum, hhalf]
  have hpart : ∀ M : ℕ,
      (M : ℝ) * (1 / 2) ≤ ∑ k ∈ Finset.range (2 ^ M), (1 : ℝ) / ((k : ℝ) + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
        have hunion : Finset.range (2 ^ (M + 1)) =
            Finset.range (2 ^ M) ∪ Finset.Ico (2 ^ M) (2 ^ (M + 1)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range (2 ^ M)) (Finset.Ico (2 ^ M) (2 ^ (M + 1))) :=
          Finset.disjoint_left.mpr fun _ h1 h2 =>
            (Nat.not_le_of_lt (Finset.mem_range.mp h1)) (Finset.mem_Ico.mp h2).1
        rw [hunion, Finset.sum_union hdisj, Nat.cast_succ]
        linarith [ih, hblock M]
  let T : ℝ := ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1)
  let M : ℕ := ⌊2 * |T|⌋₊ + 2
  have hle : ∑ k ∈ Finset.range (2 ^ M), (1 : ℝ) / ((k : ℝ) + 1) ≤ T :=
    hs.sum_le_tsum _ fun _ _ => by positivity
  have hMgt : 2 * T < (M : ℝ) := by
    have h1 : 2 * |T| < (M : ℝ) := by
      dsimp [M]; push_cast; linarith [Nat.lt_floor_add_one (2 * |T|)]
    linarith [le_abs_self T, h1]
  linarith [hpart M, hle, hMgt]

private lemma counterSeq_L2 {c : ℝ} (hc : c ∈ Set.Icc criticalRatio 1)
    {B : ℕ} (hB : 2 ≤ B) :
    HasL2DiophantineDivergence (counterSeq c B) := by
  refine hasL2_of_nearestInt_sq fun θ hθ hs => ?_
  let a := counterSeq c B
  let len : ℕ → ℕ := fun j => (stageState c B j).1.length
  let f : ℕ → ℝ := fun n => nearestIntDist (θ * (a n : ℝ)) ^ 2
  have hf_nn : ∀ n, 0 ≤ f n := fun _ => sq_nonneg _
  let blkSum : ℕ → ℝ := fun j =>
    ∑ n ∈ Finset.Ico (if j = 0 then 1 else len (j - 1) + 8) (len j), f n
  have hblk_summable : Summable blkSum := by
    refine summable_of_sum_range_le (c := ∑' n : ℕ, f n)
      (fun _ => Finset.sum_nonneg fun _ _ => hf_nn _) fun J => ?_
    have hlt_disj : ∀ a₁ a₂ : ℕ, a₁ < a₂ →
        Disjoint (Finset.Ico (if a₁ = 0 then 1 else len (a₁ - 1) + 8) (len a₁))
          (Finset.Ico (if a₂ = 0 then 1 else len (a₂ - 1) + 8) (len a₂)) := by
      intro a₁ a₂ hlt
      refine Finset.disjoint_left.mpr fun n hn₁ hn₂ => ?_
      have h1 : n < len a₁ := (Finset.mem_Ico.mp hn₁).2
      have hne0 : a₂ ≠ 0 := by omega
      have h2 : len (a₂ - 1) + 8 ≤ n := by simpa [hne0] using (Finset.mem_Ico.mp hn₂).1
      have h3 : len a₁ ≤ len (a₂ - 1) :=
        (stageState_length_strictMono c B).monotone (by omega)
      omega
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range J) : Set ℕ)
        (fun j => Finset.Ico (if j = 0 then 1 else len (j - 1) + 8) (len j)) := by
      intro j₁ _ j₂ _ hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hlt_disj j₁ j₂ h
      · exact (hlt_disj j₂ j₁ h).symm
    have hsub : (Finset.range J).biUnion
        (fun j => Finset.Ico (if j = 0 then 1 else len (j - 1) + 8) (len j)) ⊆
          Finset.range (len J) := by
      intro n hn
      rcases Finset.mem_biUnion.mp hn with ⟨j, hj, hnj⟩
      exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hnj).2.trans
        (stageState_length_strictMono c B (Finset.mem_range.mp hj)))
    change ∑ j ∈ Finset.range J,
      ∑ n ∈ Finset.Ico (if j = 0 then 1 else len (j - 1) + 8) (len j), f n ≤ _
    rw [← Finset.sum_biUnion hdisj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf_nn _).trans
      (hs.sum_le_tsum _ fun _ _ => hf_nn _)
  have hpl_sum : Summable (fun j : ℕ =>
      ∑ t ∈ Finset.Icc 1 (plateauLen B j),
        nearestIntDist (θ * ((2 * t * (stageState c B j).2.2 : ℕ) : ℝ)) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (fun j => ?_) hblk_summable
    dsimp only [blkSum]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte]
      have hlen0 : len 0 = 1 + plateauLen B 0 := stageBlock_length_zero c B
      refine le_of_eq (Finset.sum_bij (fun t _ => t)
        (fun t ht => by
          rcases Finset.mem_Icc.mp ht with ⟨h1, h2⟩
          exact Finset.mem_Ico.mpr ⟨h1, by rw [hlen0]; omega⟩)
        (fun _ _ _ _ h => h)
        (fun n hn => ⟨n, by
          rcases Finset.mem_Ico.mp hn with ⟨h1, h2⟩
          exact Finset.mem_Icc.mpr ⟨h1, by rw [hlen0] at h2; omega⟩, rfl⟩)
        (fun t ht => by
          rcases Finset.mem_Icc.mp ht with ⟨h1, h2⟩
          have hat : a t = 2 * t * B := by
            have := counterSeq_zero_plat c B (t - 1) (by omega)
            rw [show 1 + (t - 1) = t by omega, show t - 1 + 1 = t by omega] at this
            exact this
          have hv0 : (stageState c B 0).2.2 = B := rfl
          simp [f, hat, hv0]))
    · simp only [hj0, ↓reduceIte]
      rcases Nat.exists_eq_succ_of_ne_zero hj0 with ⟨j', rfl⟩
      change ∑ t ∈ Finset.Icc 1 (plateauLen B (j' + 1)), _ ≤
        ∑ n ∈ Finset.Ico (len j' + 8) (len (j' + 1)), f n
      have hlens : len (j' + 1) = len j' + 8 + plateauLen B (j' + 1) :=
        stageState_length_succ c B j'
      refine le_of_eq (Finset.sum_bij (fun t _ => len j' + 7 + t)
        (fun t ht => by
          rcases Finset.mem_Icc.mp ht with ⟨h1, h2⟩
          exact Finset.mem_Ico.mpr ⟨by omega, by rw [hlens]; omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun n hn =>
          have h12 := Finset.mem_Ico.mp hn
          ⟨n - (len j' + 7), Finset.mem_Icc.mpr ⟨by omega, by rw [hlens] at h12; omega⟩, by omega⟩)
        (fun t ht => by
          rcases Finset.mem_Icc.mp ht with ⟨h1, h2⟩
          have hat : a (len j' + 7 + t) = 2 * t * (stageState c B (j' + 1)).2.2 := by
            have := counterSeq_succ_plat c B j' (t - 1) (by omega)
            rw [show len j' + 8 + (t - 1) = len j' + 7 + t by omega,
              show t - 1 + 1 = t by omega] at this
            exact this
          simp [f, hat]))
  have hodd_sum : Summable (fun j : ℕ => f (len j + 1)) :=
    hs.comp_injective fun j₁ j₂ h =>
      (stageState_length_strictMono c B).injective (Nat.add_right_cancel h)
  have hcomb : Summable (fun j : ℕ =>
      nearestIntDist θ ^ 2 / (48 * (plateauLen B j : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
      (hodd_sum.add hpl_sum)
    rcases stageState_bounds hc hB j with ⟨hv, hSlo, hShi⟩
    rcases transParams_spec hc hB hv hSlo hShi with
      ⟨hv'_eq, _, hk_hi, _, _, _, _, _, _, _, _, _, _, _⟩
    have hfl : f (len j + 1) = nearestIntDist (θ * ((stageState c B (j + 1)).2.2 : ℝ)) ^ 2 := by
      have ha_v' : a (len j + 1) = (stageState c B (j + 1)).2.2 := by
        simpa using counterSeq_succ_tr c B j 0 (by omega)
      simp [f, ha_v']
    have hL1 : 1 ≤ plateauLen B j := by
      dsimp [plateauLen]
      exact le_trans (by omega : 1 ≤ 2 * 2)
        (Nat.mul_le_mul (show 2 ≤ B + 70 by omega) (show 2 ≤ j + 2 by omega))
    rw [hfl]
    exact stage_L2_lower_bound hθ hL1 hk_hi hv'_eq
  have hδpos : 0 < nearestIntDist θ ^ 2 / (48 * ((B : ℝ) + 70)) := by
    have := nearestIntDist_pos_of_mem_Ioo hθ; positivity
  have heq : (fun j : ℕ => nearestIntDist θ ^ 2 / (48 * (plateauLen B j : ℝ))) =
      fun j : ℕ => (nearestIntDist θ ^ 2 / (48 * ((B : ℝ) + 70))) *
        ((1 : ℝ) / ((j : ℝ) + 2)) := by
    ext j; dsimp [plateauLen]; push_cast; field_simp
  rw [heq] at hcomb
  have hharm : Summable (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 2)) :=
    (summable_mul_left_iff hδpos.ne').mp hcomb
  have hshift : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) := by
    have hfun : (fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) =
        fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 2) := by
      ext j; push_cast; ring
    exact (summable_nat_add_iff 1).mp (hfun.symm ▸ hharm)
  exact not_summable_one_div_add_one hshift

private lemma counterSeq_strictMono {c : ℝ} (hc : c ∈ Set.Icc criticalRatio 1)
    {B : ℕ} (hB : 2 ≤ B) :
    StrictMono (counterSeq c B) := by
  let a := counterSeq c B
  let len : ℕ → ℕ := fun j => (stageState c B j).1.length
  have hlen0 : len 0 = 1 + plateauLen B 0 := stageBlock_length_zero c B
  have hlen_succ : ∀ j, len (j + 1) = len j + 8 + plateauLen B (j + 1) :=
    fun j => stageState_length_succ c B j
  have ha0_0 : a 0 = B := counterSeq_zero_val c B
  have ha0_pl : ∀ i < plateauLen B 0, a (1 + i) = 2 * (i + 1) * B :=
    fun i hi => counterSeq_zero_plat c B i hi
  have has_u : ∀ j, a (len j) =
      (transParams (cStage c j) (stageState c B j).2.1 (stageState c B j).2.2).2.2.2 :=
    fun j => counterSeq_succ_u c B j
  have has_tr : ∀ j r, r < 7 → a (len j + 1 + r) =
      (stageState c B (j + 1)).2.2 + 2 * r * (stageState c B j).2.2 :=
    fun j r hr => counterSeq_succ_tr c B j r hr
  have has_pl : ∀ j i, i < plateauLen B (j + 1) →
      a (len j + 8 + i) = 2 * (i + 1) * (stageState c B (j + 1)).2.2 :=
    fun j i hi => counterSeq_succ_plat c B j i hi
  have hlocate : ∀ n : ℕ, n < len 0 ∨ ∃ j : ℕ, len j ≤ n ∧ n < len (j + 1) := by
    intro n; induction n with
    | zero => left; rw [hlen0]; omega
    | succ n ih =>
        rcases ih with h0 | ⟨j, hlo, hhi⟩
        · by_cases h : n + 1 < len 0
          · left; exact h
          · right; exact ⟨0, by omega, by rw [hlen_succ]; omega⟩
        · by_cases h : n + 1 < len (j + 1)
          · right; exact ⟨j, by omega, h⟩
          · right; exact ⟨j + 1, by omega, by rw [hlen_succ]; omega⟩
  have hstrict : StrictMono a := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    rcases hlocate n with h0 | ⟨j, hlo, hhi⟩
    · rw [hlen0] at h0
      by_cases hn0 : n = 0
      · subst hn0
        have hL0 : 0 < plateauLen B 0 := by simp [plateauLen]
        rw [ha0_0, show (1 : ℕ) = 1 + 0 by rfl, ha0_pl 0 hL0]
        omega
      · by_cases hlast : n < plateauLen B 0
        · have heq1 : n = 1 + (n - 1) := by omega
          have heq2 : n + 1 = 1 + n := by omega
          rw [heq2, ha0_pl n hlast, heq1, ha0_pl (n - 1) (by omega)]
          nlinarith
        · have hne : n = plateauLen B 0 := by omega
          have hn1 : n + 1 = len 0 := by rw [hlen0]; omega
          rcases stageState_bounds hc hB 0 with ⟨hv, hSlo, hShi⟩
          rcases transParams_spec hc hB hv hSlo hShi with
            ⟨_, _, _, _, _, _, _, hu_gt_last, _, _, _, _, _, _⟩
          have han : a n = 2 * plateauLen B 0 * B := by
            have heq : n = 1 + (plateauLen B 0 - 1) := by omega
            have hsub : plateauLen B 0 - 1 + 1 = plateauLen B 0 := by
              have : 1 ≤ plateauLen B 0 := by simp [plateauLen]; omega
              omega
            rw [heq, ha0_pl (plateauLen B 0 - 1) (by omega), hsub]
          rw [han, hn1, has_u 0]
          exact hu_gt_last
    · rcases stageState_bounds hc hB j with ⟨hv, hSlo, hShi⟩
      rcases transParams_spec hc hB hv hSlo hShi with
        ⟨_, _, _, hv'200, _, _, _, _, hu_lt_v', _, _, _, _, _⟩
      rw [hlen_succ] at hhi
      by_cases hc1 : n = len j
      · rw [hc1, has_u j, show len j + 1 = len j + 1 + 0 by omega, has_tr j 0 (by omega)]
        simpa [stageState] using hu_lt_v'
      · by_cases hc2 : n < len j + 7
        · let r := n - (len j + 1)
          have hn_eq : n = len j + 1 + r := by omega
          have hn1_eq : n + 1 = len j + 1 + (r + 1) := by omega
          rw [hn1_eq, has_tr j (r + 1) (by omega), hn_eq, has_tr j r (by omega)]
          have hvpos : 0 < (stageState c B j).2.2 := by omega
          nlinarith
        · by_cases hc3 : n = len j + 7
          · have hL' : 0 < plateauLen B (j + 1) := by simp [plateauLen]
            rw [hc3, show len j + 7 = len j + 1 + 6 by omega, has_tr j 6 (by omega),
              show len j + 1 + 6 + 1 = len j + 8 + 0 by omega, has_pl j 0 hL']
            change (transParams (cStage c j) _ _).2.1 + 2 * 6 * (stageState c B j).2.2 <
              2 * (0 + 1) * (transParams (cStage c j) _ _).2.1
            omega
          · by_cases hc4 : n + 1 < len j + 8 + plateauLen B (j + 1)
            · let i := n - (len j + 8)
              have hn_eq : n = len j + 8 + i := by omega
              have hn1_eq : n + 1 = len j + 8 + (i + 1) := by omega
              rw [hn1_eq, has_pl j (i + 1) (by omega), hn_eq, has_pl j i (by omega)]
              have hv'pos : 0 < (stageState c B (j + 1)).2.2 := by
                rcases stageState_bounds hc hB (j + 1) with ⟨hv1, _, _⟩
                omega
              nlinarith
            · have hn_eq : n = len j + 8 + (plateauLen B (j + 1) - 1) := by omega
              have hn1_eq : n + 1 = len (j + 1) := by rw [hlen_succ]; omega
              have hL1 : 1 ≤ plateauLen B (j + 1) := by dsimp [plateauLen]; nlinarith
              rcases stageState_bounds hc hB (j + 1) with ⟨hv1, hSlo1, hShi1⟩
              rcases transParams_spec hc hB hv1 hSlo1 hShi1 with
                ⟨_, _, _, _, _, _, _, hu1_gt, _, _, _, _, _, _⟩
              rw [hn1_eq, has_u (j + 1), hn_eq, has_pl j (plateauLen B (j + 1) - 1) (by omega),
                Nat.sub_add_cancel hL1]
              exact hu1_gt
  exact hstrict

private lemma counterSeq_main {c : ℝ} (hc : c ∈ Set.Icc criticalRatio 1)
    {B : ℕ} (hB : 2 ≤ B) :
    let a := counterSeq c B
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
  let a := counterSeq c B
  let len : ℕ → ℕ := fun j => (stageState c B j).1.length
  have hlen0 : len 0 = 1 + plateauLen B 0 := stageBlock_length_zero c B
  have hlen_succ : ∀ j : ℕ, len (j + 1) = len j + 8 + plateauLen B (j + 1) := fun j => by
    dsimp [len, stageState]
    rw [List.length_append, stageBlock_length_succ]
    omega
  -- Element access formulas for stage 0 and stage j + 1.
  have ha0_0 : a 0 = B := counterSeq_zero_val c B
  have ha0_pl : ∀ i < plateauLen B 0, a (1 + i) = 2 * (i + 1) * B :=
    fun i hi => counterSeq_zero_plat c B i hi
  have has_u : ∀ j, a (len j) =
      (transParams (cStage c j) (stageState c B j).2.1 (stageState c B j).2.2).2.2.2 :=
    fun j => counterSeq_succ_u c B j
  have has_tr : ∀ j r, r < 7 → a (len j + 1 + r) =
      (stageState c B (j + 1)).2.2 + 2 * r * (stageState c B j).2.2 :=
    fun j r hr => counterSeq_succ_tr c B j r hr
  have has_pl : ∀ j i, i < plateauLen B (j + 1) →
      a (len j + 8 + i) = 2 * (i + 1) * (stageState c B (j + 1)).2.2 :=
    fun j i hi => counterSeq_succ_plat c B j i hi
  -- Locate any index n in stage 0 or some stage j + 1.
  have hlocate : ∀ n : ℕ, n < len 0 ∨ ∃ j : ℕ, len j ≤ n ∧ n < len (j + 1) := by
    intro n
    induction n with
    | zero => left; rw [hlen0]; omega
    | succ n ihn =>
        rcases ihn with h0 | ⟨j, hlo, hhi⟩
        · by_cases h0' : n + 1 < len 0
          · exact Or.inl h0'
          · right
            refine ⟨0, by omega, ?_⟩
            rw [hlen_succ]
            omega
        · by_cases hhi' : n + 1 < len (j + 1)
          · exact Or.inr ⟨j, by omega, hhi'⟩
          · right
            refine ⟨j + 1, by omega, ?_⟩
            rw [hlen_succ]
            omega
  -- Strict monotonicity of a.
  have hstrict : StrictMono a := counterSeq_strictMono hc hB
  have hpos : ∀ n, 0 < a n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [ha0_0]; omega
    · exact lt_trans (by rw [ha0_0]; omega) (hstrict hn)
  -- Step ratio bound on stage j + 1: for all n ∈ [len j, len (j + 1)), stepRatio a n ≤ cStage c j.
  have hratio_stage : ∀ j n, len j ≤ n → n < len (j + 1) → stepRatio a n ≤ cStage c j :=
    fun j n hlo hhi => counterSeq_stepRatio_stage hc hB j n hlo hhi
  -- Exact stepRatioLimsup a = (c : EReal).
  have hlimsup : stepRatioLimsup a = (c : EReal) := by
    apply le_antisymm
    · refine stepRatioLimsup_le_of_eventually a c fun ε hε => ?_
      have hev := (cStage_tendsto hc).eventually (gt_mem_nhds (show c < c + ε by linarith))
      rcases Filter.eventually_atTop.mp hev with ⟨J, hJ⟩
      refine Filter.eventually_atTop.mpr ⟨len J, fun n hn => ?_⟩
      rcases hlocate n with h0 | ⟨j, hlo, hhi⟩
      · exfalso
        have hle : len 0 ≤ len J := by
          rcases Nat.eq_zero_or_pos J with rfl | hJp
          · exact le_rfl
          · exact (stageState_length_strictMono c B hJp).le
        omega
      · have hJj : J ≤ j := by
          by_contra hlt
          have h1 : j + 1 ≤ J := by omega
          have h2 : len (j + 1) ≤ len J := by
            rcases eq_or_lt_of_le h1 with rfl | hlt2
            · exact le_rfl
            · exact (stageState_length_strictMono c B hlt2).le
          omega
        exact (hratio_stage j n hlo hhi).trans (hJ j hJj).le
    · refine le_stepRatioLimsup_of_subseq a c len
        (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun j hj =>
          (lt_of_lt_of_le (stageState_length_gt c B b)
            ((stageState_length_strictMono c B).monotone hj)).le⟩) ?_
      have hdiff_zero : Filter.Tendsto
          (fun j : ℕ => cStage c j - stepRatio a (len j)) Filter.atTop (nhds 0) := by
        refine squeeze_zero (g := fun j : ℕ => 2 / ((j : ℝ) + 2))
          (fun j => ?_) (fun j => ?_) ?_
        · linarith [hratio_stage j (len j) le_rfl (by rw [hlen_succ]; omega)]
        · rcases stageState_bounds hc hB j with ⟨hv, hSlo, hShi⟩
          rcases transParams_spec hc hB hv hSlo hShi with
            ⟨_, _, _, _, _, _, _, _, _, _, hu_gt, _, _, _⟩
          have hsum_len : ∑ i ∈ Finset.range (len j), (a i : ℝ) =
              ((stageState c B j).2.1 : ℝ) := by
            rw [← Nat.cast_sum, sum_range_counterSeq c B j (len j) le_rfl, List.take_length,
              ← stageState_sum c B j]
          have hSpos : (0 : ℝ) < ((stageState c B j).2.1 : ℝ) := by
            have hL1 : 1 ≤ plateauLen B j := Nat.mul_pos (by omega) (by omega)
            have : 0 < (stageState c B j).2.1 := by nlinarith
            exact_mod_cast this
          have h1 : cStage c j - stepRatio a (len j) ≤
              2 * ((stageState c B j).2.2 : ℝ) / ((stageState c B j).2.1 : ℝ) := by
            unfold stepRatio
            rw [has_u j, hsum_len, le_div_iff₀ hSpos]
            have hsub : (cStage c j - ((transParams (cStage c j) (stageState c B j).2.1
                (stageState c B j).2.2).2.2.2 : ℝ) / ((stageState c B j).2.1 : ℝ)) *
                ((stageState c B j).2.1 : ℝ) =
                cStage c j * ((stageState c B j).2.1 : ℝ) -
                  ((transParams (cStage c j) (stageState c B j).2.1
                    (stageState c B j).2.2).2.2.2 : ℝ) := by
              field_simp [hSpos.ne']
            linarith
          have h2 : 2 * ((stageState c B j).2.2 : ℝ) / ((stageState c B j).2.1 : ℝ) ≤
              2 / ((j : ℝ) + 2) := by
            rw [div_le_div_iff₀ hSpos (by positivity)]
            have hSloR : (plateauLen B j : ℝ) * ((plateauLen B j : ℝ) + 1) *
                ((stageState c B j).2.2 : ℝ) ≤ ((stageState c B j).2.1 : ℝ) := by
              exact_mod_cast hSlo
            have hLj : (j : ℝ) + 2 ≤ (plateauLen B j : ℝ) * ((plateauLen B j : ℝ) + 1) := by
              have hge : (j : ℝ) + 2 ≤ (plateauLen B j : ℝ) := by
                dsimp [plateauLen]; push_cast
                nlinarith [Nat.cast_nonneg (α := ℝ) B, Nat.cast_nonneg (α := ℝ) j]
              nlinarith [Nat.cast_nonneg (α := ℝ) j]
            have hvnn : (0 : ℝ) ≤ ((stageState c B j).2.2 : ℝ) := Nat.cast_nonneg _
            nlinarith [mul_le_mul_of_nonneg_right hLj hvnn]
          exact h1.trans h2
        · exact tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      have heq : (fun j => stepRatio a (len j)) =
          fun j => cStage c j - (cStage c j - stepRatio a (len j)) := by
        ext j; ring
      rw [heq]
      simpa using (cStage_tendsto hc).sub hdiff_zero
  -- L² Diophantine divergence (and hence L¹).
  have hL2 : HasL2DiophantineDivergence a := counterSeq_L2 hc hB
  -- Asymptotic density 1 via O(√N) bad indices in [1, N].
  have hgood0 : ∀ t ≤ plateauLen B 0, minSignedSum a (1 + t) = B :=
    (stage_signed_invariant hc hB 0).2.2.1 rfl
  have hgood_succ : ∀ j t : ℕ, t ≤ plateauLen B (j + 1) →
      minSignedSum a (len j + 8 + t) = B :=
    fun j => (stage_signed_invariant hc hB (j + 1)).2.2.2 j rfl
  have hbad_card : ∀ j N : ℕ, N ≤ len j →
      ((Finset.Icc 1 N).filter (fun n => minSignedSum a n ≠ B)).card ≤ 7 * j := by
    intro j
    induction j with
    | zero =>
        intro N hN
        rw [hlen0] at hN
        have hempty : (Finset.Icc 1 N).filter (fun n => minSignedSum a n ≠ B) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro n hn
          rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
          push Not
          have heq : n = 1 + (n - 1) := by omega
          rw [heq]
          exact hgood0 (n - 1) (by omega)
        simp [hempty]
    | succ j ihj =>
        intro N hN
        by_cases hle : N ≤ len j
        · exact (ihj N hle).trans (by omega)
        · have hsub : (Finset.Icc 1 N).filter (fun n => minSignedSum a n ≠ B) ⊆
              ((Finset.Icc 1 (len j)).filter (fun n => minSignedSum a n ≠ B)) ∪
                Finset.Icc (len j + 1) (len j + 7) := by
            intro n hn
            rcases Finset.mem_filter.mp hn with ⟨hnI, hnne⟩
            rcases Finset.mem_Icc.mp hnI with ⟨h1, h2⟩
            by_cases hnj : n ≤ len j
            · exact Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hnj⟩, hnne⟩)
            · by_cases hn7 : n ≤ len j + 7
              · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hn7⟩)
              · exfalso
                rw [hlen_succ] at hN
                have heq : n = len j + 8 + (n - (len j + 8)) := by omega
                exact hnne (heq ▸ hgood_succ j (n - (len j + 8)) (by omega))
          calc
            ((Finset.Icc 1 N).filter (fun n => minSignedSum a n ≠ B)).card
                ≤ (((Finset.Icc 1 (len j)).filter (fun n => minSignedSum a n ≠ B)) ∪
                    Finset.Icc (len j + 1) (len j + 7)).card := Finset.card_le_card hsub
            _ ≤ ((Finset.Icc 1 (len j)).filter (fun n => minSignedSum a n ≠ B)).card +
                  (Finset.Icc (len j + 1) (len j + 7)).card := Finset.card_union_le _ _
            _ ≤ 7 * j + 7 := by
                have h1 := ihj (len j) le_rfl
                have h2 : (Finset.Icc (len j + 1) (len j + 7)).card = 7 := by simp
                omega
            _ = 7 * (j + 1) := by ring
  have hlen_quad : ∀ j : ℕ, (j + 1) ^ 2 ≤ len j := by
    intro j
    induction j with
    | zero => rw [hlen0]; simp [plateauLen]
    | succ j ihj =>
        rw [hlen_succ]
        dsimp [plateauLen]
        nlinarith
  have hdens : Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n => minSignedSum a n = B)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
    have hbad_zero : Filter.Tendsto
        (fun N : ℕ =>
          (((Finset.Icc 1 N).filter (fun n => minSignedSum a n ≠ B)).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun N => by positivity)
        ((Filter.eventually_ge_atTop (len 0)).mono fun N hN => ?_)
        (show Filter.Tendsto (fun N : ℕ => (14 : ℝ) / Real.sqrt (N : ℝ)) Filter.atTop (nhds 0) from
          tendsto_const_nhds.div_atTop
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
      rcases hlocate N with h0 | ⟨j, hlo, hhi⟩
      · omega
      · have hbad : ((Finset.Icc 1 N).filter (fun n => minSignedSum a n ≠ B)).card ≤
            7 * (j + 1) := hbad_card (j + 1) N hhi.le
        have hNge : (j + 1) ^ 2 ≤ N := (hlen_quad j).trans hlo
        have hNpos : (0 : ℝ) < (N : ℝ) := by
          have : 0 < N := lt_of_lt_of_le (Nat.pow_pos (Nat.succ_pos j)) hNge
          exact_mod_cast this
        have hj_le : ((j : ℝ) + 1) ≤ Real.sqrt (N : ℝ) := by
          rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (j : ℝ) + 1 by positivity)]
          exact Real.sqrt_le_sqrt (by exact_mod_cast hNge)
        have hbadR : (((Finset.Icc 1 N).filter (fun n => minSignedSum a n ≠ B)).card : ℝ) ≤
            14 * Real.sqrt (N : ℝ) := by
          have h1 : (((Finset.Icc 1 N).filter (fun n => minSignedSum a n ≠ B)).card : ℝ) ≤
              7 * ((j : ℝ) + 1) := by exact_mod_cast hbad
          linarith
        calc
          (((Finset.Icc 1 N).filter (fun n => minSignedSum a n ≠ B)).card : ℝ) / (N : ℝ)
              ≤ (14 * Real.sqrt (N : ℝ)) / (N : ℝ) :=
              div_le_div_of_nonneg_right hbadR hNpos.le
          _ = 14 / Real.sqrt (N : ℝ) := by
              have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
                Real.mul_self_sqrt hNpos.le
              have hspos : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
              field_simp [hNpos.ne', hspos]
              linarith
    have hcomp : ∀ᶠ N : ℕ in Filter.atTop,
        (((Finset.Icc 1 N).filter (fun n => minSignedSum a n = B)).card : ℝ) / (N : ℝ) =
          1 - (((Finset.Icc 1 N).filter (fun n => minSignedSum a n ≠ B)).card : ℝ) / (N : ℝ) := by
      refine (Filter.eventually_ge_atTop 1).mono fun N hN => ?_
      have hcard := Finset.card_filter_add_card_filter_not
        (s := Finset.Icc 1 N) (fun n => minSignedSum a n = B)
      have hIcc : (Finset.Icc 1 N).card = N := by simp
      rw [hIcc] at hcard
      have hcardR : (((Finset.Icc 1 N).filter (fun n => minSignedSum a n = B)).card : ℝ) +
          (((Finset.Icc 1 N).filter (fun n => minSignedSum a n ≠ B)).card : ℝ) = (N : ℝ) := by
        exact_mod_cast hcard
      have hNne : (N : ℝ) ≠ 0 := by positivity
      field_simp [hNne]
      linarith
    exact (by simpa using tendsto_const_nhds.sub hbad_zero :
      Filter.Tendsto (fun N : ℕ => 1 -
        (((Finset.Icc 1 N).filter (fun n => minSignedSum a n ≠ B)).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds 1)).congr' (hcomp.mono fun _ h => h.symm)
  have hfreq : ∃ᶠ n : ℕ in Filter.atTop, minSignedSum a n = B := by
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨len N + 8, ?_, hgood_succ N 0 (Nat.zero_le _)⟩
    have hgt : N < len N := stageState_length_gt c B N
    omega
  exact ⟨hpos, hstrict, hasL2_imp_hasL1 hL2, hL2, hlimsup, hdens, hfreq⟩

/-! ### Section 4: Sharp `√2 - 1` unimodular hypercube-slab theorem and periodic phase transition
-/

private lemma greedy_shiftedSlab_nonempty :
    ∀ (k : ℕ) (u : Fin k → ℝ),
      IsAdmissibleWeights 1 u →
      ∀ t : ℝ, |t| ≤ 1 + ∑ i : Fin k, u i → (shiftedSlab u t).Nonempty
  | 0, u, _, t, ht => by
      refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
      simpa using ht
  | k + 1, u, hu, t, ht => by
      let u' : Fin k → ℝ := fun i => u (Fin.castSucc i)
      have hu' : IsAdmissibleWeights 1 u' := by
        intro i
        rcases hu (Fin.castSucc i) with ⟨h0, h1⟩
        refine ⟨h0, h1.trans_eq ?_⟩
        congr 2
        have hset : Finset.univ.filter (fun y : Fin (k + 1) => y < Fin.castSucc i) =
            (Finset.univ.filter (fun x : Fin k => x < i)).image Fin.castSucc := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          refine ⟨fun hy => ⟨⟨y.val, lt_trans (Fin.lt_def.mp hy) i.isLt⟩,
            Fin.lt_def.mp hy, Fin.ext rfl⟩, ?_⟩
          rintro ⟨x, hx, rfl⟩
          exact Fin.castSucc_lt_castSucc_iff.mpr hx
        rw [hset, Finset.sum_image fun _ _ _ _ h => Fin.castSucc_inj.mp h]
      let T' : ℝ := 1 + ∑ i : Fin k, u' i
      let uk : ℝ := u (Fin.last k)
      have huk_rec : 0 ≤ uk ∧ uk ≤ T' := by
        rcases hu (Fin.last k) with ⟨h0, h1⟩
        refine ⟨h0, ?_⟩
        rw [one_mul] at h1
        refine h1.trans_eq ?_
        dsimp [T', u']
        congr 1
        refine (Finset.sum_bij (fun (j : Fin k) (_ : j ∈ Finset.univ) => Fin.castSucc j)
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last j⟩)
          (fun _ _ _ _ h => Fin.castSucc_inj.mp h)
          (fun j hj => ⟨⟨j.val, Fin.val_lt_last (ne_of_lt (Finset.mem_filter.mp hj).2)⟩,
            Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)).symm
      have hsum_all : 1 + ∑ i : Fin (k + 1), u i = T' + uk := by
        rw [Fin.sum_univ_castSucc]; dsimp [T', u', uk]; ring
      rw [hsum_all] at ht
      let σ : ℤ := if 0 ≤ t then 1 else -1
      have hσ : σ = -1 ∨ σ = 1 := by
        by_cases h : 0 ≤ t <;> simp [σ, h]
      have ht' : |t - (σ : ℝ) * uk| ≤ T' := by
        by_cases h : 0 ≤ t
        · simp only [σ, h, ↓reduceIte, Int.cast_one, one_mul]
          rw [abs_le] at ht ⊢
          exact ⟨by linarith [huk_rec.2], by linarith [huk_rec.1]⟩
        · simp only [σ, h, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
            sub_neg_eq_add]
          rw [abs_le] at ht ⊢
          exact ⟨by linarith [huk_rec.1], by linarith [huk_rec.2]⟩
      rcases greedy_shiftedSlab_nonempty k u' hu' (t - (σ : ℝ) * uk) ht' with ⟨ε', hε', hslab⟩
      let ε : Fin (k + 1) → ℤ := Fin.snoc ε' σ
      refine ⟨ε, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [ε] using hσ
        · simpa [ε] using hε' j
      · rw [Fin.sum_univ_castSucc]
        simp only [ε, Fin.snoc_castSucc, Fin.snoc_last]
        have hrew : (∑ i : Fin k, (ε' i : ℝ) * u' i) + (σ : ℝ) * uk - t =
            (∑ i : Fin k, (ε' i : ℝ) * u' i) - (t - (σ : ℝ) * uk) := by ring
        simpa [u', uk, hrew] using hslab

private lemma isAdmissibleWeights_mono {k : ℕ} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) {u : Fin k → ℝ}
    (hu : IsAdmissibleWeights c₁ u) : IsAdmissibleWeights c₂ u := by
  intro i
  refine ⟨(hu i).1, (hu i).2.trans ?_⟩
  refine mul_le_mul_of_nonneg_right hc ?_
  have hsum : 0 ≤ ∑ j : Fin k with j < i, u j := Finset.sum_nonneg fun j _ => (hu j).1
  linarith

private lemma shiftedSlab_diff_closure_eq_even :
    ∀ (k : ℕ) (u : Fin k → ℝ),
      IsAdmissibleWeights criticalRatio u →
      ∀ t : ℝ, |t| ≤ criticalRatio * (1 + ∑ i : Fin k, u i) →
        (shiftedSlab u t).Nonempty ∧
          AddSubgroup.closure
              {δ : Fin k → ℤ | ∃ ε₁ ∈ shiftedSlab u t, ∃ ε₂ ∈ shiftedSlab u t, δ = ε₁ - ε₂} =
            { carrier := {δ : Fin k → ℤ | ∀ i : Fin k, Even (δ i)}
              add_mem' := fun ha hb i => (ha i).add (hb i)
              zero_mem' := fun _ => ⟨0, rfl⟩
              neg_mem' := fun ha i => (ha i).neg }
  | 0, u, _, t, ht => by
      have hc := criticalRatio_bounds
      have ht1 : |t| ≤ 1 := by
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, mul_one] at ht
        linarith
      have h0 : (fun i : Fin 0 => Fin.elim0 i) ∈ shiftedSlab u t :=
        ⟨fun i => Fin.elim0 i, by simpa using ht1⟩
      refine ⟨⟨_, h0⟩, ?_⟩
      ext δ
      have hδ : δ = 0 := funext fun i => Fin.elim0 i
      subst hδ
      exact ⟨fun _ => AddSubgroup.zero_mem _, fun _ => AddSubgroup.zero_mem _⟩
  | k + 1, u, hu, t, ht => by
      have hcb := criticalRatio_bounds
      have hcsq := criticalRatio_sq_add_two_mul
      let c := criticalRatio
      let u' : Fin k → ℝ := fun i => u (Fin.castSucc i)
      let uk : ℝ := u (Fin.last k)
      let T' : ℝ := 1 + ∑ i : Fin k, u' i
      have hu' : IsAdmissibleWeights c u' := by
        intro i
        rcases hu (Fin.castSucc i) with ⟨h0, h1⟩
        refine ⟨h0, h1.trans_eq ?_⟩
        congr 2
        have hset : Finset.univ.filter (fun y : Fin (k + 1) => y < Fin.castSucc i) =
            (Finset.univ.filter (fun x : Fin k => x < i)).image Fin.castSucc := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          refine ⟨fun hy => ⟨⟨y.val, lt_trans (Fin.lt_def.mp hy) i.isLt⟩,
            Fin.lt_def.mp hy, Fin.ext rfl⟩, ?_⟩
          rintro ⟨x, hx, rfl⟩
          exact Fin.castSucc_lt_castSucc_iff.mpr hx
        rw [hset, Finset.sum_image fun _ _ _ _ h => Fin.castSucc_inj.mp h]
      have huk : 0 ≤ uk ∧ uk ≤ c * T' := by
        rcases hu (Fin.last k) with ⟨h0, h1⟩
        refine ⟨h0, h1.trans_eq ?_⟩
        dsimp [T', u']
        congr 2
        refine (Finset.sum_bij (fun (j : Fin k) (_ : j ∈ Finset.univ) => Fin.castSucc j)
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last j⟩)
          (fun _ _ _ _ h => Fin.castSucc_inj.mp h)
          (fun j hj => ⟨⟨j.val, Fin.val_lt_last (ne_of_lt (Finset.mem_filter.mp hj).2)⟩,
            Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)).symm
      have hsum_all : 1 + ∑ i : Fin (k + 1), u i = T' + uk := by
        rw [Fin.sum_univ_castSucc]; dsimp [T', u', uk]; ring
      change |t| ≤ c * (1 + ∑ i : Fin (k + 1), u i) at ht
      rw [hsum_all] at ht
      let σ : ℤ := if 0 ≤ t then 1 else -1
      have hσ : σ = -1 ∨ σ = 1 := by by_cases h : 0 ≤ t <;> simp [σ, h]
      have hnegσ : -σ = -1 ∨ -σ = 1 := by rcases hσ with h | h <;> [right; left] <;> omega
      -- Safe slice ε_k = σ preserves |t - σ * uk| ≤ c * T'.
      have hsafe : |t - (σ : ℝ) * uk| ≤ c * T' := by
        by_cases h : 0 ≤ t
        · simp only [σ, h, ↓reduceIte, Int.cast_one, one_mul]
          rw [abs_le] at ht ⊢
          exact ⟨by linarith [huk.2], by nlinarith [huk.1, hcb.2]⟩
        · simp only [σ, h, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
            sub_neg_eq_add]
          rw [abs_le] at ht ⊢
          exact ⟨by nlinarith [huk.1, hcb.2], by linarith [huk.2]⟩
      -- Opposite slice ε_k = -σ satisfies |t + σ * uk| ≤ (c² + 2c) * T' = T'!
      have hopp : |t + (σ : ℝ) * uk| ≤ T' := by
        have hT'nn : 0 ≤ T' := by
          have : 0 ≤ ∑ i : Fin k, u' i := Finset.sum_nonneg fun i _ => (hu' i).1
          dsimp [T']; linarith
        have hkey : c * (T' + uk) + uk ≤ T' := by
          calc
            c * (T' + uk) + uk = c * T' + (1 + c) * uk := by ring
            _ ≤ c * T' + (1 + c) * (c * T') := by
                have h1c : 0 ≤ 1 + c := by dsimp [c]; linarith [hcb.1]
                exact add_le_add_right (mul_le_mul_of_nonneg_left huk.2 h1c) _
            _ = (c ^ 2 + 2 * c) * T' := by ring
            _ = T' := by dsimp [c]; rw [hcsq, one_mul]
        by_cases h : 0 ≤ t
        · simp only [σ, h, ↓reduceIte, Int.cast_one, one_mul]
          rw [abs_le] at ht ⊢
          exact ⟨by linarith [huk.1, hT'nn], by linarith⟩
        · simp only [σ, h, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
            ← sub_eq_add_neg]
          rw [abs_le] at ht ⊢
          exact ⟨by linarith, by linarith [huk.1, hT'nn]⟩
      rcases shiftedSlab_diff_closure_eq_even k u' hu' (t - (σ : ℝ) * uk) hsafe with
        ⟨⟨ε₀', hε₀'⟩, ih_cl⟩
      rcases greedy_shiftedSlab_nonempty k u'
        (isAdmissibleWeights_mono (by dsimp [c]; linarith [hcb.2]) hu')
        (t + (σ : ℝ) * uk) hopp with ⟨ε₁', hε₁'⟩
      have hsnoc_safe : ∀ {η' : Fin k → ℤ}, η' ∈ shiftedSlab u' (t - (σ : ℝ) * uk) →
          Fin.snoc η' σ ∈ shiftedSlab u t := by
        intro η' ⟨hηs, hηb⟩
        refine ⟨fun i => Fin.lastCases (by simpa using hσ) (fun j => by simpa using hηs j) i, ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hrew : (∑ i : Fin k, (η' i : ℝ) * u' i) + (σ : ℝ) * uk - t =
            (∑ i : Fin k, (η' i : ℝ) * u' i) - (t - (σ : ℝ) * uk) := by ring
        simpa [u', uk, hrew] using hηb
      have hsnoc_opp : Fin.snoc ε₁' (-σ) ∈ shiftedSlab u t := by
        rcases hε₁' with ⟨hηs, hηb⟩
        refine ⟨fun i => Fin.lastCases (by simpa using hnegσ)
          (fun j => by simpa using hηs j) i, ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Int.cast_neg, neg_mul]
        have hrew : (∑ i : Fin k, (ε₁' i : ℝ) * u' i) + -((σ : ℝ) * uk) - t =
            (∑ i : Fin k, (ε₁' i : ℝ) * u' i) - (t + (σ : ℝ) * uk) := by ring
        simpa [u', uk, hrew] using hηb
      let Dset : Set (Fin (k + 1) → ℤ) :=
        {δ | ∃ ε₁ ∈ shiftedSlab u t, ∃ ε₂ ∈ shiftedSlab u t, δ = ε₁ - ε₂}
      let H := AddSubgroup.closure Dset
      refine ⟨⟨Fin.snoc ε₀' σ, hsnoc_safe hε₀'⟩, ?_⟩
      apply le_antisymm
      · rw [AddSubgroup.closure_le]
        rintro _ ⟨ε₁, ⟨h₁, _⟩, ε₂, ⟨h₂, _⟩, rfl⟩ i
        change Even (ε₁ i - ε₂ i)
        rcases h₁ i with ha | ha <;> rcases h₂ i with hb | hb <;> simp [ha, hb]
      · -- First embed every even vector `(δ', 0)` via the safe slice.
        have hlift0 : ∀ δ' : Fin k → ℤ, (∀ j, Even (δ' j)) → Fin.snoc δ' (0 : ℤ) ∈ H := by
          intro δ' hδ'
          let snocHom : (Fin k → ℤ) →+ (Fin (k + 1) → ℤ) :=
            { toFun := fun x => Fin.snoc x 0
              map_zero' := by ext i; refine Fin.lastCases (by simp) (fun _ => by simp) i
              map_add' := fun x y => by
                ext i; refine Fin.lastCases (by simp) (fun _ => by simp) i }
          have hmem : δ' ∈ AddSubgroup.closure
              {δ | ∃ a ∈ shiftedSlab u' (t - (σ : ℝ) * uk),
                   ∃ b ∈ shiftedSlab u' (t - (σ : ℝ) * uk), δ = a - b} := by
            rw [ih_cl]; exact hδ'
          refine AddSubgroup.closure_induction (p := fun x _ => snocHom x ∈ H)
            (fun x hx => ?_)
            (by rw [map_zero]; exact H.zero_mem)
            (fun x y _ _ hx hy => by rw [map_add]; exact H.add_mem hx hy)
            (fun x _ hx => by rw [map_neg]; exact H.neg_mem hx) hmem
          rcases hx with ⟨a, ha, b, hb, rfl⟩
          refine AddSubgroup.subset_closure ⟨Fin.snoc a σ, hsnoc_safe ha,
            Fin.snoc b σ, hsnoc_safe hb, ?_⟩
          ext i
          refine Fin.lastCases (by simp [snocHom]) (fun j => by simp [snocHom]) i
        -- Next, obtain `(0, ..., 0, 2)` via the cross-slice difference.
        have hcross : Fin.snoc ε₀' σ - Fin.snoc ε₁' (-σ) ∈ H :=
          AddSubgroup.subset_closure ⟨_, hsnoc_safe hε₀', _, hsnoc_opp, rfl⟩
        have hdiff_even : ∀ j : Fin k, Even (ε₀' j - ε₁' j) := by
          intro j
          rcases hε₀'.1 j with ha | ha <;> rcases hε₁'.1 j with hb | hb <;> simp [ha, hb]
        have hlast_2σ : Fin.snoc (0 : Fin k → ℤ) (2 * σ) ∈ H := by
          have heq : Fin.snoc (0 : Fin k → ℤ) (2 * σ) =
              (Fin.snoc ε₀' σ - Fin.snoc ε₁' (-σ)) -
                @Fin.snoc k (fun _ => ℤ) (ε₀' - ε₁') (0 : ℤ) := by
            ext i
            refine Fin.lastCases (by simp; ring) (fun j => by simp) i
          rw [heq]
          exact H.sub_mem hcross (hlift0 _ hdiff_even)
        have hlast_2 : Fin.snoc (0 : Fin k → ℤ) 2 ∈ H := by
          rcases hσ with hs | hs
          · rw [hs] at hlast_2σ
            have hneg := H.neg_mem hlast_2σ
            convert hneg using 1
            ext i
            refine Fin.lastCases (by simp) (fun _ => by simp) i
          · simpa [hs] using hlast_2σ
        intro δ hδ
        rcases hδ (Fin.last k) with ⟨m, hm⟩
        have hlast_m : Fin.snoc (0 : Fin k → ℤ) (δ (Fin.last k)) ∈ H := by
          have heq : Fin.snoc (0 : Fin k → ℤ) (δ (Fin.last k)) =
              m • @Fin.snoc k (fun _ => ℤ) 0 (2 : ℤ) := by
            ext i
            refine Fin.lastCases (by simp [hm]; ring) (fun _ => by simp) i
          rw [heq]
          exact zsmul_mem hlast_2 m
        have hsplit : δ = Fin.snoc (fun j : Fin k => δ (Fin.castSucc j)) 0 +
            Fin.snoc (0 : Fin k → ℤ) (δ (Fin.last k)) := by
          ext i
          refine Fin.lastCases (by simp) (fun j => by simp) i
        rw [hsplit]
        exact H.add_mem (hlift0 _ fun j => hδ (Fin.castSucc j)) hlast_m

private lemma shiftedSlab_zero_closure_eq_parity {k : ℕ} {u : Fin k → ℝ}
    (hu : IsAdmissibleWeights criticalRatio u) :
    AddSubgroup.closure (shiftedSlab u 0) =
      AddSubgroup.closure {ε : Fin k → ℤ | IsSignVec ε} := by
  apply le_antisymm
  · exact AddSubgroup.closure_mono fun ε hε => hε.1
  · have ht0 : |(0 : ℝ)| ≤ criticalRatio * (1 + ∑ i : Fin k, u i) := by
      rw [abs_zero]
      have hcb := criticalRatio_bounds
      have hsum : 0 ≤ ∑ i : Fin k, u i := Finset.sum_nonneg fun i _ => (hu i).1
      have hc0 : 0 ≤ criticalRatio := by linarith
      exact mul_nonneg hc0 (by linarith)
    rcases shiftedSlab_diff_closure_eq_even k u hu 0 ht0 with ⟨⟨ε₀, hε₀⟩, hcl⟩
    rw [AddSubgroup.closure_le]
    intro ε hε
    have hdiff_even : ∀ i : Fin k, Even (ε i - ε₀ i) := by
      intro i
      rcases hε i with ha | ha <;> rcases hε₀.1 i with hb | hb <;> simp [ha, hb]
    have hdiff_sub : AddSubgroup.closure
        {δ : Fin k → ℤ | ∃ ε₁ ∈ shiftedSlab u 0, ∃ ε₂ ∈ shiftedSlab u 0, δ = ε₁ - ε₂} ≤
        AddSubgroup.closure (shiftedSlab u 0) := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨ε₁, h₁, ε₂, h₂, rfl⟩
      exact (AddSubgroup.closure (shiftedSlab u 0)).sub_mem
        (AddSubgroup.subset_closure h₁) (AddSubgroup.subset_closure h₂)
    have hmem : ε - ε₀ ∈ AddSubgroup.closure (shiftedSlab u 0) := by
      apply hdiff_sub
      rw [hcl]
      exact hdiff_even
    have heq : ε = (ε - ε₀) + ε₀ := by abel
    rw [heq]
    exact (AddSubgroup.closure (shiftedSlab u 0)).add_mem hmem
      (AddSubgroup.subset_closure hε₀)

private lemma two_zsmul_eq_zero_of_const_on_slab {k : ℕ} {u : Fin k → ℝ}
    (hu : IsAdmissibleWeights criticalRatio u)
    {G : Type*} [AddCommGroup G] (g : Fin k → G) (g₀ : G)
    (hconst : ∀ ε ∈ shiftedSlab u 0, ∑ i : Fin k, ε i • g i = g₀) :
    ∀ i : Fin k, (2 : ℤ) • g i = 0 := by
  let φ : (Fin k → ℤ) →+ G :=
    { toFun := fun x => ∑ i : Fin k, x i • g i
      map_zero' := by simp
      map_add' := fun x y => by
        simp [add_zsmul, Finset.sum_add_distrib] }
  have ht0 : |(0 : ℝ)| ≤ criticalRatio * (1 + ∑ i : Fin k, u i) := by
    rw [abs_zero]
    have hcb := criticalRatio_bounds
    have hsum : 0 ≤ ∑ i : Fin k, u i := Finset.sum_nonneg fun i _ => (hu i).1
    exact mul_nonneg (by linarith) (by linarith)
  rcases shiftedSlab_diff_closure_eq_even k u hu 0 ht0 with ⟨_, hcl⟩
  have hker : ∀ δ : Fin k → ℤ, (∀ j, Even (δ j)) → φ δ = 0 := by
    intro δ hδ
    have hmem : δ ∈ AddSubgroup.closure
        {δ | ∃ ε₁ ∈ shiftedSlab u 0, ∃ ε₂ ∈ shiftedSlab u 0, δ = ε₁ - ε₂} := by
      rw [hcl]; exact hδ
    refine AddSubgroup.closure_induction (fun x hx => ?_) (map_zero φ)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun x _ hx => by rw [map_neg, hx, neg_zero]) hmem
    rcases hx with ⟨ε₁, h₁, ε₂, h₂, rfl⟩
    rw [map_sub]; dsimp [φ]; rw [hconst ε₁ h₁, hconst ε₂ h₂, sub_self]
  intro i
  let δ : Fin k → ℤ := Pi.single i 2
  have hev : ∀ j : Fin k, Even (δ j) := by
    intro j
    by_cases h : j = i
    · subst h; simp [δ]
    · simp [δ, h]
  simpa [φ, δ, Pi.single_apply] using hker δ hev

private lemma shiftedSlab_counterexample_above {c : ℝ} (hc : criticalRatio < c) :
    ∃ u : Fin 2 → ℝ,
      (∀ i, 0 < u i) ∧
      IsAdmissibleWeights c u ∧
      shiftedSlab u 0 = {![1, -1], ![-1, 1]} ∧
      (∀ ε ∈ shiftedSlab u 0, ε 0 + ε 1 = 0) ∧
      ![(2 : ℤ), 0] ∉ AddSubgroup.closure (shiftedSlab u 0) := by
  have hcb := criticalRatio_bounds
  have hcsq := criticalRatio_sq_add_two_mul
  have hcpos : 0 < c := by linarith
  -- Choose c₀ ∈ (criticalRatio, min c 1) so c₀² < 1 and c₀² + 2 c₀ > 1.
  let c₀ : ℝ := min c (1 / 2)
  have hc₀_gt : criticalRatio < c₀ := lt_min hc (by linarith [hcb.2])
  have hc₀_le : c₀ ≤ c := min_le_left _ _
  have hc₀_half : c₀ ≤ 1 / 2 := min_le_right _ _
  have hc₀_pos : 0 < c₀ := by linarith
  have hc₀_big : 1 < c₀ ^ 2 + 2 * c₀ := by nlinarith
  let u : Fin 2 → ℝ := ![c₀, c₀ * (1 + c₀)]
  have hupos : ∀ i : Fin 2, 0 < u i := by
    intro i; fin_cases i <;> dsimp [u] <;> positivity
  have huadm : IsAdmissibleWeights c u := by
    refine isAdmissibleWeights_mono hc₀_le ?_
    intro i
    fin_cases i
    · refine ⟨hc₀_pos.le, ?_⟩
      have hempty : ({j : Fin 2 | j < 0} : Finset (Fin 2)) = ∅ := by
        ext j; fin_cases j <;> simp
      simp [u]
    · refine ⟨by dsimp [u]; positivity, ?_⟩
      have hsingle : Finset.filter (fun j : Fin 2 => j < 1) Finset.univ = {0} := by
        ext j; fin_cases j <;> simp
      change u 1 ≤ c₀ * (1 + ∑ j ∈ Finset.filter (fun j : Fin 2 => j < 1) Finset.univ, u j)
      rw [hsingle, Finset.sum_singleton]
      dsimp [u]; exact le_rfl
  have hslab : shiftedSlab u 0 = {![1, -1], ![-1, 1]} := by
    ext ε
    simp only [shiftedSlab, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hε, habs⟩
      rw [Fin.sum_univ_two, sub_zero] at habs
      rcases hε 0 with h0 | h0 <;> rcases hε 1 with h1 | h1
      · exfalso
        simp only [h0, h1, u, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg,
          Int.cast_one, neg_mul, one_mul] at habs
        rw [abs_le] at habs
        nlinarith
      · right
        ext i; fin_cases i <;> simp [h0, h1]
      · left
        ext i; fin_cases i <;> simp [h0, h1]
      · exfalso
        simp only [h0, h1, u, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one,
          one_mul] at habs
        rw [abs_le] at habs
        nlinarith
    · rintro (rfl | rfl)
      · refine ⟨fun i => by fin_cases i <;> simp, ?_⟩
        rw [Fin.sum_univ_two, sub_zero]
        simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_neg,
          one_mul, neg_mul, abs_le]
        exact ⟨by nlinarith, by nlinarith⟩
      · refine ⟨fun i => by fin_cases i <;> simp, ?_⟩
        rw [Fin.sum_univ_two, sub_zero]
        simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_neg,
          one_mul, neg_mul, abs_le]
        exact ⟨by nlinarith, by nlinarith⟩
  have hsum0 : ∀ ε ∈ shiftedSlab u 0, ε 0 + ε 1 = 0 := by
    intro ε hε
    rw [hslab] at hε
    rcases hε with rfl | rfl <;> simp
  have hnotmem : ![(2 : ℤ), 0] ∉ AddSubgroup.closure (shiftedSlab u 0) := by
    intro hmem
    have hzero : ∀ x ∈ AddSubgroup.closure (shiftedSlab u 0), x 0 + x 1 = 0 := by
      intro x hx
      refine AddSubgroup.closure_induction hsum0 (by simp)
        (fun a b _ _ ha hb => by simp; omega)
        (fun a _ ha => by simp; omega) hx
    have h2 := hzero ![2, 0] hmem
    simp at h2
  exact ⟨u, hupos, huadm, hslab, hsum0, hnotmem⟩

/-- Single-class periodic gap collapse at `c ≤ √2 - 1`. -/
private lemma single_class_periodic_collapse {a : ℕ → ℕ} (ha : ∀ n, 0 < a n)
    {N d : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d)
    (hfull : ∀ z : ℤ, |z| ≤ ∑ i ∈ Finset.range N, (a i : ℤ) →
      Even ((∑ i ∈ Finset.range N, (a i : ℤ)) - z) →
      ¬ ((2 * (d : ℤ)) ∣ z) → z ∈ signedSums a N)
    (hrat : ∀ n ≥ N, stepRatio a n ≤ criticalRatio) :
    (∀ m ≥ N, 2 ≤ minSignedSum a m → ∀ i ∈ Finset.Ico N m, d ∣ a i) ∧
      (¬ Summable (fun n : ℕ => latticeDist (a n : ℝ) (d : ℝ)) →
        ∀ᶠ n in Filter.atTop, minSignedSum a n = (∑ i ∈ Finset.range n, a i) % 2) := by
  let S : ℕ := ∑ i ∈ Finset.range N, a i
  have hSpos : (0 : ℝ) < (S : ℝ) := by
    simpa [S] using prefixSum_pos ha hN
  have hdiv : ∀ m ≥ N, 2 ≤ minSignedSum a m → ∀ i ∈ Finset.Ico N m, d ∣ a i := by
    intro m hm hM
    let k : ℕ := m - N
    have hmk : m = N + k := by omega
    let u : Fin k → ℝ := fun i => (a (N + i.val) : ℝ) / (S : ℝ)
    have hu : IsAdmissibleWeights criticalRatio u := by
      intro i
      refine ⟨by dsimp [u]; positivity, ?_⟩
      have hri := hrat (N + i.val) (Nat.le_add_right N i.val)
      unfold stepRatio at hri
      have hden_pos := prefixSum_pos ha (by omega : 1 ≤ N + i.val)
      have hle := (div_le_iff₀ hden_pos).mp hri
      have hsplit : ∑ r ∈ Finset.range (N + i.val), (a r : ℝ) =
          (S : ℝ) + ∑ j : Fin k with j < i, (a (N + j.val) : ℝ) := by
        rw [Finset.sum_range_add]
        congr 1
        · simp [S]
        · refine Finset.sum_bij (fun r hr => ⟨r, by have := Finset.mem_range.mp hr; omega⟩)
            (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Fin.lt_def.mpr (Finset.mem_range.mp hr)⟩)
            (fun _ _ _ _ h => congrArg Fin.val h)
            (fun j hj => ⟨j.val, Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, rfl⟩)
            (fun _ _ => rfl)
      rw [hsplit] at hle
      dsimp [u]
      rw [div_le_iff₀ hSpos]
      have hrew : (1 + ∑ j : Fin k with j < i, (a (N + j.val) : ℝ) / (S : ℝ)) * (S : ℝ) =
          (S : ℝ) + ∑ j : Fin k with j < i, (a (N + j.val) : ℝ) := by
        rw [add_mul, one_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ => div_mul_cancel₀ _ hSpos.ne'
      have hcr_nn : 0 ≤ criticalRatio := by linarith [criticalRatio_bounds.1]
      rw [mul_assoc, hrew]
      exact hle
    -- Every ε ∈ shiftedSlab u 0 gives W(ε) with |W(ε)| ≤ S, and M(m) ≥ 2 forces 2d ∣ (W(ε) - r₀).
    let r₀ : ℤ := ((∑ i ∈ Finset.range m, a i) % 2 : ℕ)
    have hr₀ : r₀ = 0 ∨ r₀ = 1 := by
      have : (∑ i ∈ Finset.range m, a i) % 2 = 0 ∨ (∑ i ∈ Finset.range m, a i) % 2 = 1 := by omega
      rcases this with h | h
      · left; change (((∑ i ∈ Finset.range m, a i) % 2 : ℕ) : ℤ) = 0; rw [h]; rfl
      · right; change (((∑ i ∈ Finset.range m, a i) % 2 : ℕ) : ℤ) = 1; rw [h]; rfl
    have hconst : ∀ ε ∈ shiftedSlab u 0,
        ∑ i : Fin k, ε i • ((a (N + i.val) : ℤ) : ZMod (2 * d)) = (r₀ : ZMod (2 * d)) := by
      intro ε ⟨hε, habs⟩
      let W : ℤ := ∑ i : Fin k, ε i * (a (N + i.val) : ℤ)
      have hWabs : |W| ≤ (S : ℤ) := by
        have hWR : |(W : ℝ)| ≤ (S : ℝ) := by
          rw [sub_zero] at habs
          have hmul := mul_le_mul_of_nonneg_right habs hSpos.le
          rw [one_mul, ← abs_of_pos hSpos, ← abs_mul, Finset.sum_mul] at hmul
          have hsum_eq : ∑ i : Fin k, (ε i : ℝ) * u i * (S : ℝ) = (W : ℝ) := by
            dsimp [W, u]
            push_cast
            refine Finset.sum_congr rfl fun i _ => by field_simp [hSpos.ne']
          have hsum_eq' : ∑ i : Fin k, (ε i : ℝ) * u i * (S : ℝ) =
              ∑ x : Fin k, (ε x : ℝ) * u x * (S : ℝ) := rfl
          rw [hsum_eq, abs_of_pos hSpos] at hmul
          exact hmul
        exact_mod_cast hWR
      have hpar : Even ((S : ℤ) - (r₀ - W)) := by
        have hWmem : W ∈ signedSums (fun i => a (N + i)) k := ⟨ε, hε, rfl⟩
        rcases mem_signedSums_even_sub (fun i => a (N + i)) k hWmem with ⟨q₁, hq₁⟩
        have htot : (∑ i ∈ Finset.range m, (a i : ℤ)) =
            (S : ℤ) + ∑ i ∈ Finset.range k, (a (N + i) : ℤ) := by
          rw [hmk, Finset.sum_range_add]; simp [S]
        have hr₀_par : Even ((∑ i ∈ Finset.range m, (a i : ℤ)) - r₀) := by
          have hc : (∑ i ∈ Finset.range m, (a i : ℤ)) =
              ((∑ i ∈ Finset.range m, a i : ℕ) : ℤ) := by rw [Nat.cast_sum]
          rw [hc]; dsimp [r₀]
          exact ⟨((∑ i ∈ Finset.range m, a i) / 2 : ℤ), by omega⟩
        rcases hr₀_par with ⟨q₂, hq₂⟩
        exact ⟨q₂ - q₁, by omega⟩
      have hdvd : (2 * (d : ℤ)) ∣ (r₀ - W) := by
        by_contra hndvd
        by_cases hle : |r₀ - W| ≤ (S : ℤ)
        · have hSc : ∑ i ∈ Finset.range N, (a i : ℤ) = (S : ℤ) := by simp [S]
          have hz₀ : r₀ - W ∈ signedSums a N :=
            hfull (r₀ - W) (by rwa [hSc]) (by rwa [hSc]) hndvd
          have hrmem : r₀ ∈ signedSums a m := by
            rw [hmk, signedSums_add]
            exact ⟨r₀ - W, hz₀, W, ⟨ε, hε, rfl⟩, by ring⟩
          have hMle := (le_minSignedSum_iff a m 2).mp hM r₀ hrmem
          rcases hr₀ with h0 | h1
          · simp [h0] at hMle
          · simp [h1] at hMle
        · rcases hr₀ with h0 | h1
          · rw [h0, zero_sub, abs_neg] at hle; exact hle hWabs
          · rw [h1] at hle hpar
            have h1W : (S : ℤ) < |1 - W| := not_le.mp hle
            rcases le_total 0 (1 - W) with hnn | hnp
            · rw [abs_of_nonneg hnn] at h1W
              have hWS : W = -(S : ℤ) := by linarith [(abs_le.mp hWabs).1, h1W]
              rcases hpar with ⟨q, hq⟩; omega
            · rw [abs_of_nonpos hnp] at h1W
              linarith [(abs_le.mp hWabs).2, h1W]
      have hdvd' : (2 * (d : ℤ)) ∣ (W - r₀) := by
        rcases hdvd with ⟨q, hq⟩
        exact ⟨-q, by linarith⟩
      have hzero : ((W - r₀ : ℤ) : ZMod (2 * d)) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact_mod_cast hdvd'
      have hsum_cast : ∑ i : Fin k, ε i • ((a (N + i.val) : ℤ) : ZMod (2 * d)) =
          (W : ZMod (2 * d)) := by
        dsimp [W]
        push_cast
        refine Finset.sum_congr rfl fun i _ => by simp [zsmul_eq_mul]
      have hWr : (W : ZMod (2 * d)) = (r₀ : ZMod (2 * d)) :=
        sub_eq_zero.mp (by simpa [Int.cast_sub] using hzero)
      rw [hsum_cast, hWr]
    have h2tor := two_zsmul_eq_zero_of_const_on_slab hu
      (fun i : Fin k => ((a (N + i.val) : ℤ) : ZMod (2 * d))) (r₀ : ZMod (2 * d)) hconst
    intro idx hidx
    rcases Finset.mem_Ico.mp hidx with ⟨hlo, hhi⟩
    let i : Fin k := ⟨idx - N, by omega⟩
    have hi := h2tor i
    have hidx_eq : N + i.val = idx := by dsimp [i]; omega
    rw [hidx_eq] at hi
    have hcast : (((2 * a idx : ℕ) : ZMod (2 * d))) = 0 := by
      simpa [two_zsmul, ← two_mul] using hi
    have hdvd2 : 2 * d ∣ 2 * a idx := (ZMod.natCast_eq_zero_iff (2 * a idx) (2 * d)).mp hcast
    exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hdvd2
  refine ⟨hdiv, fun hnsum => ?_⟩
  have hex : ∃ n₀ ≥ N, ¬ (d ∣ a n₀) := by
    by_contra hall
    push Not at hall
    apply hnsum
    refine (summable_nat_add_iff N).mp ?_
    have hzero : (fun k : ℕ => latticeDist (a (k + N) : ℝ) (d : ℝ)) = fun _ => 0 := by
      ext k
      rcases hall (k + N) (Nat.le_add_left N k) with ⟨q, hq⟩
      apply le_antisymm _ (latticeDist_nonneg _ (by exact_mod_cast (show 0 < d by omega)))
      have hle : latticeDist (a (k + N) : ℝ) (d : ℝ) ≤
          |(a (k + N) : ℝ) - (d : ℝ) * ((q : ℤ) : ℝ)| :=
        ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => abs_nonneg _⟩ (q : ℤ)
      have hsub : (a (k + N) : ℝ) - (d : ℝ) * ((q : ℤ) : ℝ) = 0 := by
        rw [hq]; push_cast; ring
      rw [hsub, abs_zero] at hle; exact hle
    rw [hzero]
    exact summable_zero
  rcases hex with ⟨n₀, hn₀N, hndvd⟩
  refine Filter.eventually_atTop.mpr ⟨n₀ + 1, fun m hm => ?_⟩
  have hle1 : minSignedSum a m ≤ 1 := by
    by_contra hgt
    have hnm : n₀ < m := by omega
    exact hndvd (hdiv m (by omega) (by omega) n₀ (Finset.mem_Ico.mpr ⟨hn₀N, hnm⟩))
  have hmod := mod_two_le_minSignedSum a m
  by_cases hpar : (∑ i ∈ Finset.range m, a i) % 2 = 1
  · omega
  · have hpar0 : (∑ i ∈ Finset.range m, a i) % 2 = 0 := by omega
    rw [hpar0]
    rcases minSignedSum_mem a m with ⟨z, hz, hmz⟩
    rcases mem_signedSums_even_sub a m hz with ⟨q, hq⟩
    have hc : (∑ i ∈ Finset.range m, (a i : ℤ)) = ((∑ i ∈ Finset.range m, a i : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
    rw [hc] at hq
    omega

/-- Even subset-sum core collapse strictly below `√2 - 1`. -/
private lemma even_core_collapse_below {a : ℕ → ℕ} (ha : ∀ n, 0 < a n)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c < criticalRatio)
    {N g : ℕ} (hN : 1 ≤ N)
    (hcore : ∀ u ∈ Finset.Icc g ((∑ i ∈ Finset.range N, a i) - g),
      Even u → u ∈ subsetSums a N)
    (hrat : ∀ n ≥ N, stepRatio a n ≤ c)
    (hmargin : 2 * (g : ℝ) + 2 ≤ (1 - c ^ 2 - 2 * c) * (∑ i ∈ Finset.range N, (a i : ℝ)))
    (hdiv2 : ¬ Summable (fun n : ℕ => latticeDist (a n : ℝ) 2)) :
    ∃ g' : ℕ, ∀ᶠ n in Filter.atTop,
      (∀ u ∈ Finset.Icc g' ((∑ i ∈ Finset.range n, a i) - g'), u ∈ subsetSums a n) ∧
        minSignedSum a n = (∑ i ∈ Finset.range n, a i) % 2 := by
  have hcb := criticalRatio_bounds
  have hcsq := criticalRatio_sq_add_two_mul
  have heta : 0 < 1 - c ^ 2 - 2 * c := by nlinarith
  have hc1 : c < 1 := by linarith
  have han_le : ∀ n ≥ N, (a n : ℝ) ≤ c * (∑ i ∈ Finset.range n, (a i : ℝ)) := by
    intro n hn
    exact (div_le_iff₀ (prefixSum_pos ha (hN.trans hn))).mp (hrat n hn)
  -- Existence of a first odd term m ≥ N.
  have hex_odd : ∃ k : ℕ, Odd (a (N + k)) := by
    by_contra hall
    push Not at hall
    apply hdiv2
    refine (summable_nat_add_iff N).mp ?_
    have hzero : (fun k : ℕ => latticeDist (a (k + N) : ℝ) 2) = fun _ => 0 := by
      ext k
      have hev : Even (a (N + k)) := Nat.not_odd_iff_even.mp (hall k)
      rcases hev with ⟨q, hq⟩
      apply le_antisymm _ (latticeDist_nonneg _ (by norm_num))
      have hle : latticeDist (a (k + N) : ℝ) 2 ≤
          |(a (k + N) : ℝ) - 2 * ((q : ℤ) : ℝ)| :=
        ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => abs_nonneg _⟩ (q : ℤ)
      have hsub : (a (k + N) : ℝ) - 2 * ((q : ℤ) : ℝ) = 0 := by
        rw [add_comm k N, hq]; push_cast; ring
      rw [hsub, abs_zero] at hle; exact hle
    rw [hzero]
    exact summable_zero
  let k₀ : ℕ := Nat.find hex_odd
  have hk₀_odd : Odd (a (N + k₀)) := Nat.find_spec hex_odd
  have hk₀_prev : ∀ j < k₀, Even (a (N + j)) :=
    fun j hj => Nat.not_odd_iff_even.mp (Nat.find_min hex_odd hj)
  -- Preserve the even core across all j ≤ k₀.
  have heven_pres : ∀ j ≤ k₀,
      ∀ u ∈ Finset.Icc g ((∑ i ∈ Finset.range (N + j), a i) - g),
        Even u → u ∈ subsetSums a (N + j) := by
    intro j hj
    induction j with
    | zero => simpa using hcore
    | succ j ihj =>
        intro u hu huev
        let Sj : ℕ := ∑ i ∈ Finset.range (N + j), a i
        have hSN_le : (∑ i ∈ Finset.range N, (a i : ℝ)) ≤ (Sj : ℝ) := by
          dsimp [Sj]; rw [Nat.cast_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.le_add_right N j)) fun _ _ _ => Nat.cast_nonneg _
        have hstep_le : (a (N + j) : ℝ) + 2 * (g : ℝ) ≤ (Sj : ℝ) := by
          have ha_j := han_le (N + j) (Nat.le_add_right N j)
          have h1 : (a (N + j) : ℝ) ≤ c * (Sj : ℝ) := by simpa [Sj] using ha_j
          have h2 : (1 - c ^ 2 - 2 * c) ≤ 1 - c := by nlinarith
          have h3 : 2 * (g : ℝ) + 2 ≤ (1 - c) * (Sj : ℝ) := by
            calc
              2 * (g : ℝ) + 2 ≤ (1 - c ^ 2 - 2 * c) * (∑ i ∈ Finset.range N, (a i : ℝ)) := hmargin
              _ ≤ (1 - c ^ 2 - 2 * c) * (Sj : ℝ) :=
                  mul_le_mul_of_nonneg_left hSN_le heta.le
              _ ≤ (1 - c) * (Sj : ℝ) :=
                  mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg Sj)
          linarith
        have hstepN : a (N + j) + 2 * g ≤ Sj := by
          exact_mod_cast (by push_cast; exact hstep_le :
            ((a (N + j) + 2 * g : ℕ) : ℝ) ≤ (Sj : ℝ))
        have hss : N + (j + 1) = (N + j) + 1 := by omega
        rw [hss, Finset.sum_range_succ] at hu
        rcases Finset.mem_Icc.mp hu with ⟨hug, huS⟩
        rw [hss, subsetSums_succ]
        by_cases hle : u ≤ Sj - g
        · exact Finset.mem_union_left _
            (ihj (by omega) u (Finset.mem_Icc.mpr ⟨hug, hle⟩) huev)
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u - a (N + j), ?_, by omega⟩)
          have hsub_ev : Even (u - a (N + j)) := by
            rcases huev with ⟨r₁, hr₁⟩
            rcases hk₀_prev j (by omega) with ⟨r₂, hr₂⟩
            exact ⟨r₁ - r₂, by omega⟩
          exact ihj (by omega) (u - a (N + j))
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hsub_ev
  -- At m = N + k₀, the odd element a m combines even + odd into ALL integers in [g', S_{m+1} - g'].
  let m : ℕ := N + k₀
  let Sm : ℕ := ∑ i ∈ Finset.range m, a i
  let g' : ℕ := g + a m
  have hSN_le_Sm : (∑ i ∈ Finset.range N, (a i : ℝ)) ≤ (Sm : ℝ) := by
    dsimp [Sm]; rw [Nat.cast_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_add_right N k₀)) fun _ _ _ => Nat.cast_nonneg _
  have hmargin_m : 2 * (g : ℝ) + 2 ≤ (1 - c ^ 2 - 2 * c) * (Sm : ℝ) :=
    hmargin.trans (mul_le_mul_of_nonneg_left hSN_le_Sm heta.le)
  have hfull_m1 : ∀ u ∈ Finset.Icc g' ((∑ i ∈ Finset.range (m + 1), a i) - g'),
      u ∈ subsetSums a (m + 1) := by
    intro u hu
    rw [Finset.sum_range_succ] at hu
    rcases Finset.mem_Icc.mp hu with ⟨hug', huS⟩
    have huSm : u ≤ Sm - g := by dsimp [Sm, g'] at huS ⊢; omega
    rw [subsetSums_succ]
    rcases Nat.even_or_odd u with huev | huodd
    · exact Finset.mem_union_left _
        (heven_pres k₀ le_rfl u (Finset.mem_Icc.mpr ⟨by dsimp [g'] at hug'; omega, huSm⟩) huev)
    · refine Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨u - a m, ?_, by dsimp [g'] at hug'; omega⟩)
      have hsub_ev : Even (u - a m) := by
        rcases huodd with ⟨r₁, hr₁⟩
        rcases hk₀_odd with ⟨r₂, hr₂⟩
        have hge : a m ≤ u := by dsimp [g'] at hug'; omega
        exact ⟨r₁ - r₂, by dsimp [m] at hge ⊢; omega⟩
      exact heven_pres k₀ le_rfl (u - a m)
        (Finset.mem_Icc.mpr ⟨by dsimp [g'] at hug'; omega,
          by have hSm : Sm = ∑ i ∈ Finset.range (N + k₀), a i := rfl; omega⟩)
        hsub_ev
  -- Check that 2 * g' ≤ (1 - c) * S_{m+1}, so core_interval_step applies for ALL n ≥ m + 1!
  have htrap : 2 * (g' : ℝ) ≤ (1 - c) * (∑ i ∈ Finset.range (m + 1), (a i : ℝ)) := by
    rw [Finset.sum_range_succ]
    have ham : (a m : ℝ) ≤ c * (Sm : ℝ) := by simpa [Sm] using han_le m (Nat.le_add_right N k₀)
    have hSm_eq : ∑ i ∈ Finset.range m, (a i : ℝ) = (Sm : ℝ) := by simp [Sm]
    rw [hSm_eq]
    have hg'_eq : (g' : ℝ) = (g : ℝ) + (a m : ℝ) := by dsimp [g']; push_cast; ring
    rw [hg'_eq]
    -- Need 2g + 2 a_m ≤ (1 - c)(Sm + a_m), i.e., 2g + (1 + c) a_m ≤ (1 - c) Sm.
    -- Since a_m ≤ c Sm, (1 + c) a_m ≤ (c + c²) Sm, so LHS ≤ 2g + (c + c²) Sm ≤ (1 - c) Sm!
    have h1c : (1 + c) * (a m : ℝ) ≤ (c + c ^ 2) * (Sm : ℝ) := by nlinarith
    linarith
  have hfull_all : ∀ n ≥ m + 1,
      ∀ u ∈ Finset.Icc g' ((∑ i ∈ Finset.range n, a i) - g'), u ∈ subsetSums a n := by
    intro n hn
    induction hn with
    | refl => exact hfull_m1
    | @step n hmn ihn =>
        refine core_interval_step ihn ?_
        have hSmono : (∑ i ∈ Finset.range (m + 1), (a i : ℝ)) ≤
            ∑ i ∈ Finset.range n, (a i : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
            fun _ _ _ => Nat.cast_nonneg _
        have han : (a n : ℝ) ≤ c * (∑ i ∈ Finset.range n, (a i : ℝ)) :=
          han_le n ((Nat.le_add_right N k₀).trans (le_trans (Nat.le_succ m) hmn))
        have h2g' : 2 * (g' : ℝ) ≤ (1 - c) * (∑ i ∈ Finset.range n, (a i : ℝ)) :=
          htrap.trans (mul_le_mul_of_nonneg_left hSmono (by linarith))
        have hsumR : (a n : ℝ) + 2 * (g' : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by linarith
        have hsumN : a n + 2 * g' ≤ ∑ i ∈ Finset.range n, a i := by
          exact_mod_cast (by simpa [Nat.cast_sum] using hsumR :
            ((a n + 2 * g' : ℕ) : ℝ) ≤ ((∑ i ∈ Finset.range n, a i : ℕ) : ℝ))
        omega
  refine ⟨g', ?_⟩
  have hSev := (prefixSum_tendsto_atTop ha).eventually_ge_atTop (2 * g' + 2)
  refine ((Filter.eventually_ge_atTop (m + 1)).and hSev).mono fun n ⟨hn, hSn⟩ => ?_
  refine ⟨hfull_all n hn, minSignedSum_eq_mod_two_of_half_mem a n ?_⟩
  have hSn' : 2 * g' + 2 ≤ ∑ i ∈ Finset.range n, a i := hSn
  exact hfull_all n hn ((∑ i ∈ Finset.range n, a i) / 2)
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-! ### Section 5: Positive signed-balance theorems (Frobenius-Schur absorption & discrete Fourier)
-/

/-- Schur's Frobenius coin lemma: if a nonempty finite set `I ⊆ ℕ` of positive integers has
`I.gcd id = 1`, every sufficiently large natural number is a nonnegative integer combination of
elements of `I`. -/
private lemma schur_frobenius {I : Finset ℕ} (hne : I.Nonempty) (hpos : ∀ v ∈ I, 0 < v)
    (hgcd : I.gcd id = 1) :
    ∃ F : ℕ, ∀ m ≥ F, ∃ coeff : ℕ → ℕ, ∑ v ∈ I, coeff v * v = m := by
  -- Express 1 as an integer combination ∑ v ∈ I, z v * v = 1 via induction on Finset.
  have hbez : ∀ J : Finset ℕ, ∃ z : ℕ → ℤ, ∑ v ∈ J, z v * (v : ℤ) = ((J.gcd id : ℕ) : ℤ) := by
    intro J
    refine Finset.induction_on J ?_ ?_
    · exact ⟨fun _ => 0, by simp⟩
    · intro x S hxS ⟨zS, hzS⟩
      let g : ℕ := S.gcd id
      have hgcd_ins : (insert x S).gcd id = Nat.gcd x g := by
        rw [Finset.gcd_insert]
        rfl
      refine ⟨fun v => if v = x then Nat.gcdA x g else Nat.gcdB x g * zS v, ?_⟩
      rw [Finset.sum_insert hxS, hgcd_ins]
      simp only [↓reduceIte]
      have hrest : ∑ v ∈ S, (if v = x then Nat.gcdA x g else Nat.gcdB x g * zS v) * (v : ℤ) =
          Nat.gcdB x g * ∑ v ∈ S, zS v * (v : ℤ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hne_vx : v ≠ x := fun h => hxS (h ▸ hv)
        simp [hne_vx, mul_assoc]
      rw [hrest, hzS]
      have hbez2 := Nat.gcd_eq_gcd_ab x g
      linarith
  rcases hbez I with ⟨z, hz⟩
  rw [hgcd, Nat.cast_one] at hz
  let v₀ : ℕ := I.max' hne
  have hv₀ : v₀ ∈ I := Finset.max'_mem I hne
  have hv₀_pos : 0 < v₀ := hpos v₀ hv₀
  have hv₀Z : (0 : ℤ) < (v₀ : ℤ) := by exact_mod_cast hv₀_pos
  let F : ℕ := v₀ * ∑ w ∈ I.erase v₀, w
  refine ⟨F, fun m hm => ?_⟩
  let cw : ℕ → ℕ := fun w => (((m : ℤ) * z w) % (v₀ : ℤ)).toNat
  have hcw_cast : ∀ w : ℕ, (cw w : ℤ) = ((m : ℤ) * z w) % (v₀ : ℤ) := fun w =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hv₀Z.ne')
  have hcw_le : ∀ w : ℕ, cw w ≤ v₀ := fun w => by
    have hlt : (cw w : ℤ) < (v₀ : ℤ) := by rw [hcw_cast]; exact Int.emod_lt_of_pos _ hv₀Z
    exact (Int.ofNat_lt.mp hlt).le
  have hrem_le : ∑ w ∈ I.erase v₀, cw w * w ≤ m := by
    calc
      ∑ w ∈ I.erase v₀, cw w * w ≤ ∑ w ∈ I.erase v₀, v₀ * w :=
          Finset.sum_le_sum fun w _ => Nat.mul_le_mul_right w (hcw_le w)
      _ = F := (Finset.mul_sum _ _ _).symm
      _ ≤ m := hm
  have hdvd : (v₀ : ℤ) ∣ ((m : ℤ) - ∑ w ∈ I.erase v₀, (cw w : ℤ) * (w : ℤ)) := by
    have hm_eq : (m : ℤ) = (m : ℤ) * z v₀ * (v₀ : ℤ) +
        ∑ w ∈ I.erase v₀, ((m : ℤ) * z w) * (w : ℤ) := by
      have h1 : (m : ℤ) * (∑ v ∈ I, z v * (v : ℤ)) = (m : ℤ) := by rw [hz, mul_one]
      rw [← Finset.insert_erase hv₀, Finset.sum_insert (Finset.notMem_erase v₀ I),
        mul_add, Finset.mul_sum] at h1
      linarith [show ∑ x ∈ I.erase v₀, (m : ℤ) * (z x * (x : ℤ)) =
        ∑ w ∈ I.erase v₀, (m : ℤ) * z w * (w : ℤ) from
        Finset.sum_congr rfl fun _ _ => by ring]
    have hdiff : (m : ℤ) - ∑ w ∈ I.erase v₀, (cw w : ℤ) * (w : ℤ) =
        (m : ℤ) * z v₀ * (v₀ : ℤ) +
          ∑ w ∈ I.erase v₀, ((m : ℤ) * z w - (cw w : ℤ)) * (w : ℤ) := by
      conv_lhs => rw [hm_eq]
      rw [add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hdiff]
    refine dvd_add ⟨(m : ℤ) * z v₀, by ring⟩ (Finset.dvd_sum fun w _ => ?_)
    refine dvd_mul_of_dvd_left ?_ (w : ℤ)
    rw [hcw_cast]
    exact ⟨((m : ℤ) * z w) / (v₀ : ℤ),
      by linarith [Int.mul_ediv_add_emod ((m : ℤ) * z w) (v₀ : ℤ)]⟩
  have hdvdN : v₀ ∣ (m - ∑ w ∈ I.erase v₀, cw w * w) := by
    refine Int.natCast_dvd_natCast.mp ?_
    simpa [Nat.cast_sub hrem_le, Nat.cast_sum] using hdvd
  let q₀ : ℕ := (m - ∑ w ∈ I.erase v₀, cw w * w) / v₀
  refine ⟨fun v => if v = v₀ then q₀ else cw v, ?_⟩
  rw [← Finset.insert_erase hv₀, Finset.sum_insert (Finset.notMem_erase v₀ I)]
  simp only [↓reduceIte]
  have hrest : ∑ v ∈ I.erase v₀, (if v = v₀ then q₀ else cw v) * v =
      ∑ v ∈ I.erase v₀, cw v * v :=
    Finset.sum_congr rfl fun v hv => by simp [Finset.ne_of_mem_erase hv]
  rw [hrest, Nat.div_mul_cancel hdvdN]
  omega

/-- Subset sums restricted to an arbitrary index finset `A : Finset ℕ`. -/
private def subsetSumsOn (a : ℕ → ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.powerset.image (fun I : Finset ℕ => ∑ i ∈ I, a i)

private lemma subsetSumsOn_range (a : ℕ → ℕ) (n : ℕ) :
    subsetSumsOn a (Finset.range n) = subsetSums a n := rfl

private lemma subsetSumsOn_insert (a : ℕ → ℕ) {A : Finset ℕ} {x : ℕ} (hx : x ∉ A) :
    subsetSumsOn a (insert x A) = subsetSumsOn a A ∪ (subsetSumsOn a A).image (· + a x) := by
  ext u
  simp only [subsetSumsOn, Finset.mem_union, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨I, hI, rfl⟩
    by_cases hxI : x ∈ I
    · right
      refine ⟨∑ i ∈ I.erase x, a i, ⟨I.erase x, fun y hy => ?_, rfl⟩,
        Finset.sum_erase_add I a hxI⟩
      rcases Finset.mem_insert.mp (hI (Finset.mem_of_mem_erase hy)) with rfl | hyA
      · exact False.elim (Finset.ne_of_mem_erase hy rfl)
      · exact hyA
    · left
      refine ⟨I, fun y hy => ?_, rfl⟩
      rcases Finset.mem_insert.mp (hI hy) with rfl | hyA
      · exact False.elim (hxI hy)
      · exact hyA
  · rintro (⟨I, hI, rfl⟩ | ⟨_, ⟨I, hI, rfl⟩, rfl⟩)
    · exact ⟨I, hI.trans (Finset.subset_insert x A), rfl⟩
    · have hxI : x ∉ I := fun h => hx (hI h)
      exact ⟨insert x I, Finset.insert_subset_insert x hI,
        by rw [Finset.sum_insert hxI, add_comm]⟩

private lemma add_mem_subsetSumsOn_union (a : ℕ → ℕ) {A B : Finset ℕ} (hdisj : Disjoint A B)
    {u₁ u₂ : ℕ} (h₁ : u₁ ∈ subsetSumsOn a A) (h₂ : u₂ ∈ subsetSumsOn a B) :
    u₁ + u₂ ∈ subsetSumsOn a (A ∪ B) := by
  rcases Finset.mem_image.mp h₁ with ⟨I₁, hI₁, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨I₂, hI₂, rfl⟩
  have hs₁ : I₁ ⊆ A := Finset.mem_powerset.mp hI₁
  have hs₂ : I₂ ⊆ B := Finset.mem_powerset.mp hI₂
  refine Finset.mem_image.mpr ⟨I₁ ∪ I₂,
    Finset.mem_powerset.mpr (Finset.union_subset_union hs₁ hs₂), ?_⟩
  exact Finset.sum_union (Finset.disjoint_of_subset_left hs₁
    (Finset.disjoint_of_subset_right hs₂ hdisj))

/-- Bounded-subsequence Frobenius-Schur + frozen-gap absorption theorem. -/
private lemma positive_of_bounded_coprime {a : ℕ → ℕ} (ha : ∀ n, 0 < a n)
    (hlim : stepRatioLimsup a < (1 : EReal))
    {K : ℕ} (hcop : ∀ d : ℕ, 2 ≤ d → ∃ᶠ n in Filter.atTop, a n ≤ K ∧ ¬ (d ∣ a n)) :
    ∃ g : ℕ, ∀ᶠ n in Filter.atTop,
      (∀ u ∈ Finset.Icc g ((∑ i ∈ Finset.range n, a i) - g), u ∈ subsetSums a n) ∧
        minSignedSum a n = (∑ i ∈ Finset.range n, a i) % 2 := by
  rcases (stepRatioLimsup_lt_iff a 1).mp hlim with ⟨c₀, hc₀1, hev_c⟩
  let c : ℝ := max c₀ (1 / 2)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_lt1 : c < 1 := max_lt hc₀1 (by norm_num)
  rcases Filter.eventually_atTop.mp hev_c with ⟨N₀', hN₀'⟩
  let N₀ : ℕ := max N₀' 1
  have han_le : ∀ n ≥ N₀, (a n : ℝ) ≤ c * (∑ i ∈ Finset.range n, (a i : ℝ)) := by
    intro n hn
    have hpos := prefixSum_pos ha ((le_max_right N₀' 1).trans hn)
    have hr : stepRatio a n ≤ c := (hN₀' n (by omega)).trans (le_max_left _ _)
    exact (div_le_iff₀ hpos).mp hr
  -- Finite set of values v ∈ [1, K] taken infinitely often.
  let decFreq : DecidablePred (fun v : ℕ => ∃ᶠ n in Filter.atTop, a n = v) :=
    fun v => Classical.propDecidable _
  let I : Finset ℕ := @Finset.filter ℕ _ decFreq (Finset.Icc 1 K)
  have hmem_I : ∀ v : ℕ, v ∈ I ↔ v ∈ Finset.Icc 1 K ∧ ∃ᶠ n in Filter.atTop, a n = v :=
    fun v => @Finset.mem_filter ℕ _ decFreq (Finset.Icc 1 K) v
  have hI_ndvd : ∀ d : ℕ, 2 ≤ d → ∃ v ∈ I, ¬ (d ∣ v) := by
    intro d hd
    by_contra hno
    push Not at hno
    have hfin : ∀ v ∈ (Finset.Icc 1 K).filter (fun v => ¬ (d ∣ v)),
        ∀ᶠ n in Filter.atTop, a n ≠ v := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvI, hvnd⟩
      have hnotI : v ∉ I := fun h => hvnd (hno v h)
      have hnf : ¬ ∃ᶠ n in Filter.atTop, a n = v :=
        fun hf => hnotI ((hmem_I v).mpr ⟨hvI, hf⟩)
      rwa [Filter.not_frequently] at hnf
    have hall : ∀ᶠ n in Filter.atTop,
        ∀ v ∈ (Finset.Icc 1 K).filter (fun v => ¬ (d ∣ v)), a n ≠ v := by
      rw [Filter.eventually_all_finset]
      exact hfin
    have hbad : ∀ᶠ n in Filter.atTop, ¬ (a n ≤ K ∧ ¬ (d ∣ a n)) := by
      refine hall.mono fun n hn ⟨hle, hnd⟩ => ?_
      have hmem : a n ∈ (Finset.Icc 1 K).filter (fun v => ¬ (d ∣ v)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha n, hle⟩, hnd⟩
      exact hn (a n) hmem rfl
    exact (hcop d hd) hbad
  have hI_ne : I.Nonempty := by
    rcases hI_ndvd 2 le_rfl with ⟨v, hv, _⟩
    exact ⟨v, hv⟩
  have hI_pos : ∀ v ∈ I, 0 < v := by
    intro v hv
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp ((hmem_I v).mp hv).1).1
    omega
  have hI_gcd : I.gcd id = 1 := by
    let d : ℕ := I.gcd id
    have hd_pos : 0 < d := by
      rcases hI_ne with ⟨v, hv⟩
      exact Nat.pos_of_ne_zero fun h0 =>
        (hI_pos v hv).ne' (Nat.eq_zero_of_zero_dvd (h0 ▸ Finset.gcd_dvd hv))
    by_contra hne1
    have hd2 : 2 ≤ d := by omega
    rcases hI_ndvd d hd2 with ⟨v, hv, hnd⟩
    exact hnd (Finset.gcd_dvd hv)
  rcases schur_frobenius hI_ne hI_pos hI_gcd with ⟨F, hF⟩
  let G : ℕ := maxHoleRun a N₀
  -- Cap of multiplicity needed to realize every m ∈ [F, F + G] using distinct indices.
  let M : ℕ := F + G + 1
  -- Total sum of M copies of each v ∈ I.
  let SJ_max : ℕ := ∑ v ∈ I, M * v
  -- Choose N₁ ≥ N₀ with (1 - c) * S_{N₁} > 2 * (SJ_max + F + G + 2).
  let thresh : ℕ := ⌈(2 * ((SJ_max : ℝ) + (F : ℝ) + (G : ℝ) + 2)) / (1 - c)⌉₊ + 1
  rcases Filter.eventually_atTop.mp ((prefixSum_tendsto_atTop ha).eventually_ge_atTop thresh) with
    ⟨N₁', hN₁'⟩
  let N₁ : ℕ := max N₀ N₁'
  have hSN₁ : 2 * ((SJ_max : ℝ) + (F : ℝ) + (G : ℝ) + 2) ≤
      (1 - c) * (∑ i ∈ Finset.range N₁, (a i : ℝ)) := by
    have h1 : (thresh : ℝ) ≤ ∑ i ∈ Finset.range N₁, (a i : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hN₁' N₁ (le_max_right _ _)
    have h2 : (2 * ((SJ_max : ℝ) + (F : ℝ) + (G : ℝ) + 2)) / (1 - c) ≤ (thresh : ℝ) := by
      dsimp [thresh]
      exact (Nat.le_ceil _).trans (by norm_num)
    have h3 := (div_le_iff₀ (sub_pos.mpr hc_lt1)).mp (h2.trans h1); linarith [h3]
  have hG_N₁ : HasGapSlackAtMost (subsetSums a N₁) (∑ i ∈ Finset.range N₁, a i) G := by
    have hle : maxHoleRun a N₁ ≤ G := by
      have hN₀N₁ : N₀ ≤ N₁ := le_max_left _ _
      have hstep_all : ∀ d : ℕ, maxHoleRun a (N₀ + d) ≤ G := fun d => by
        induction d with
        | zero => exact le_rfl
        | succ d ih =>
            have hk : N₀ ≤ N₀ + d := Nat.le_add_right N₀ d
            have hpos := prefixSum_pos ha ((le_max_right N₀' 1).trans hk)
            have hakR : (a (N₀ + d) : ℝ) ≤ ∑ i ∈ Finset.range (N₀ + d), (a i : ℝ) :=
              (han_le (N₀ + d) hk).trans (mul_le_of_le_one_left hpos.le hc_lt1.le)
            have hakN : a (N₀ + d) ≤ ∑ i ∈ Finset.range (N₀ + d), a i := by
              exact_mod_cast (by simpa [Nat.cast_sum] using hakR :
                (a (N₀ + d) : ℝ) ≤ ((∑ i ∈ Finset.range (N₀ + d), a i : ℕ) : ℝ))
            exact (maxHoleRun_succ_le a (N₀ + d) (by omega)).trans ih
      simpa [Nat.add_sub_of_le hN₀N₁] using hstep_all (N₁ - N₀)
    rcases maxHoleRun_spec a N₁ with ⟨h0, hS, hsub, hgap⟩
    exact ⟨h0, hS, hsub, fun u hu => by
      rcases hgap u hu with ⟨p, hp, h1, h2⟩
      exact ⟨p, hp, h1, by omega⟩⟩
  -- Pick pairwise disjoint sets J_v ⊆ [N₁, ∞) of cardinality M with a n = v on J_v.
  have hpick_single : ∀ v ∈ I, ∀ L m : ℕ,
      ∃ J : Finset ℕ, J.card = m ∧ (∀ n ∈ J, L ≤ n ∧ a n = v) := by
    intro v hv L m
    have hfreq : ∃ᶠ n in Filter.atTop, a n = v := ((hmem_I v).mp hv).2
    rw [Filter.frequently_atTop] at hfreq
    induction m with
    | zero => exact ⟨∅, by simp, fun _ h => by simp at h⟩
    | succ m ihm =>
        rcases ihm with ⟨J, hcard, hJ⟩
        let top : ℕ := max L (J.sup id + 1)
        rcases hfreq top with ⟨n, hntop, han⟩
        have hnJ : n ∉ J := fun h => by
          have := Finset.le_sup (f := id) h
          dsimp [id] at this
          omega
        refine ⟨insert n J, by rw [Finset.card_insert_of_notMem hnJ, hcard], fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxJ
        · exact ⟨(le_max_left _ _).trans hntop, han⟩
        · exact hJ x hxJ
  have hpick_all : ∀ S : Finset ℕ, S ⊆ I →
      ∃ fam : ℕ → Finset ℕ,
        (∀ v ∈ S, (fam v).card = M ∧ ∀ n ∈ fam v, N₁ ≤ n ∧ a n = v) ∧
        Set.PairwiseDisjoint (↑S : Set ℕ) fam := by
    intro S
    refine Finset.induction_on S (fun _ => ⟨fun _ => ∅, by simp, by simp⟩) ?_
    intro v₀ S₀ hv₀S₀ ih hsub
    rcases ih ((Finset.subset_insert v₀ S₀).trans hsub) with ⟨fam₀, hfam₀, hdisj₀⟩
    let U : Finset ℕ := S₀.biUnion fam₀
    rcases hpick_single v₀ (hsub (Finset.mem_insert_self v₀ S₀)) (max N₁ (U.sup id + 1)) M with
      ⟨J₀, hcard₀, hJ₀⟩
    let fam : ℕ → Finset ℕ := fun v => if v = v₀ then J₀ else fam₀ v
    refine ⟨fam, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvS₀
      · simp only [fam, ↓reduceIte]
        exact ⟨hcard₀, fun n hn => ⟨(le_max_left _ _).trans (hJ₀ n hn).1, (hJ₀ n hn).2⟩⟩
      · have hne : v ≠ v₀ := fun h => hv₀S₀ (h ▸ hvS₀)
        simp only [fam, hne, ↓reduceIte]
        exact hfam₀ v hvS₀
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
      have hsep : ∀ w ∈ S₀, Disjoint J₀ (fam₀ w) := by
        intro w hw
        rw [Finset.disjoint_left]
        intro n hn₁ hn₂
        have h1 : U.sup id + 1 ≤ n := (le_max_right _ _).trans (hJ₀ n hn₁).1
        have h2 : n ≤ U.sup id :=
          Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨w, hw, hn₂⟩)
        omega
      rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
      · exact False.elim (hxy rfl)
      · change Disjoint (fam x) (fam y); simpa [fam, hxy.symm] using hsep y hyS
      · change Disjoint (fam x) (fam y); simpa [fam, hxy] using (hsep x hxS).symm
      · have hx0 : x ≠ v₀ := fun h => hv₀S₀ (h ▸ hxS)
        have hy0 : y ≠ v₀ := fun h => hv₀S₀ (h ▸ hyS)
        change Disjoint (fam x) (fam y)
        simpa [fam, hx0, hy0] using (hdisj₀ hxS hyS hxy : Disjoint _ _)
  rcases hpick_all I fun _ hx => hx with ⟨fam, hfam, hdisj⟩
  let J : Finset ℕ := I.biUnion fam
  let N₂ : ℕ := max N₁ (J.sup id + 1)
  have hJ_sub : J ⊆ Finset.Ico N₁ N₂ := by
    intro n hn
    rcases Finset.mem_biUnion.mp hn with ⟨v, hv, hnv⟩
    have h1 : N₁ ≤ n := (hfam v hv).2 n hnv |>.1
    have h2 : n ≤ J.sup id := Finset.le_sup (f := id) hn
    exact Finset.mem_Ico.mpr ⟨h1, by omega⟩
  have hSJ_eq : ∑ n ∈ J, a n = SJ_max := by
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun v hv => ?_
    calc
      ∑ n ∈ fam v, a n = ∑ _n ∈ fam v, v :=
          Finset.sum_congr rfl fun n hn => (hfam v hv).2 n hn |>.2
      _ = (fam v).card * v := by simp
      _ = M * v := by rw [(hfam v hv).1]
  -- Every m ∈ [F, F + G] lies in subsetSumsOn a J.
  have hJ_interval : ∀ m ∈ Finset.Icc F (F + G), m ∈ subsetSumsOn a J := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hmF, hmFG⟩
    rcases hF m hmF with ⟨coeff, hcoeff⟩
    have hchoose_sub : ∀ v ∈ I, ∃ Tv ⊆ fam v, Tv.card = coeff v := by
      intro v hv
      have hcv_le : coeff v ≤ M := by
        have hpos_v : 1 ≤ v := hI_pos v hv
        have h1 : coeff v ≤ coeff v * v := Nat.le_mul_of_pos_right _ hpos_v
        have h2 : coeff v * v ≤ m := by
          rw [← hcoeff]
          exact Finset.single_le_sum (f := fun w => coeff w * w) (fun _ _ => Nat.zero_le _) hv
        dsimp [M]; omega
      rw [← (hfam v hv).1] at hcv_le
      exact Finset.exists_subset_card_eq hcv_le
    choose Tsub hTsub using hchoose_sub
    let T : Finset ℕ := I.biUnion (fun v => if hv : v ∈ I then Tsub v hv else ∅)
    have hT_sub : T ⊆ J := by
      intro n hn
      rcases Finset.mem_biUnion.mp hn with ⟨v, hv, hnv⟩
      simp only [hv, ↓reduceDIte] at hnv
      exact Finset.mem_biUnion.mpr ⟨v, hv, (hTsub v hv).1 hnv⟩
    have hT_disj : Set.PairwiseDisjoint (↑I : Set ℕ)
        (fun v => if hv : v ∈ I then Tsub v hv else ∅) := by
      intro x hx y hy hxy
      have hx' : x ∈ I := hx
      have hy' : y ∈ I := hy
      change Disjoint (if hv : x ∈ I then Tsub x hv else ∅)
        (if hv : y ∈ I then Tsub y hv else ∅)
      rw [dif_pos hx', dif_pos hy']
      exact Finset.disjoint_of_subset_left (hTsub x hx').1
        (Finset.disjoint_of_subset_right (hTsub y hy').1 (hdisj hx hy hxy))
    refine Finset.mem_image.mpr ⟨T, Finset.mem_powerset.mpr hT_sub, ?_⟩
    rw [Finset.sum_biUnion hT_disj, ← hcoeff]
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [hv, ↓reduceDIte]
    calc
      ∑ n ∈ Tsub v hv, a n = ∑ _n ∈ Tsub v hv, v :=
          Finset.sum_congr rfl fun n hn => (hfam v hv).2 n ((hTsub v hv).1 hn) |>.2
      _ = (Tsub v hv).card * v := by simp
      _ = coeff v * v := by rw [(hTsub v hv).2]
  -- Complement A_k = range k \ J preserves gap slack ≤ G for all k ∈ [N₁, N₂].
  have hcomp_gap : ∀ k : ℕ, N₁ ≤ k → k ≤ N₂ →
      HasGapSlackAtMost (subsetSumsOn a (Finset.range k \ J))
        (∑ i ∈ Finset.range k \ J, a i) G := by
    intro k hk₁ hk₂
    induction hk₁ with
    | refl =>
        have hno : Finset.range N₁ \ J = Finset.range N₁ := by
          rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
          intro n hn₁ hnJ
          have := (Finset.mem_Ico.mp (hJ_sub hnJ)).1
          have := Finset.mem_range.mp hn₁
          omega
        simpa [hno, subsetSumsOn_range] using hG_N₁
    | @step k hk₁ ih =>
        have ih' := ih (by omega)
        by_cases hkJ : k ∈ J
        · have heq : Finset.range (k + 1) \ J = Finset.range k \ J := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_range]
            constructor
            · rintro ⟨hx1, hxJ⟩
              refine ⟨?_, hxJ⟩
              by_contra h
              have hxk : x = k := by omega
              exact hxJ (hxk ▸ hkJ)
            · rintro ⟨hx1, hxJ⟩
              exact ⟨by omega, hxJ⟩
          rwa [heq]
        · have heq : Finset.range (k + 1) \ J = insert k (Finset.range k \ J) := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert]
            constructor
            · rintro ⟨hx1, hxJ⟩
              by_cases hxk : x = k
              · exact Or.inl hxk
              · exact Or.inr ⟨by omega, hxJ⟩
            · rintro (rfl | ⟨hx1, hxJ⟩)
              · exact ⟨by omega, hkJ⟩
              · exact ⟨by omega, hxJ⟩
          have hknot : k ∉ Finset.range k \ J := by simp
          rw [heq, subsetSumsOn_insert a hknot, Finset.sum_insert hknot,
            add_comm (a k) (∑ i ∈ Finset.range k \ J, a i)]
          refine hasGapSlackAtMost_step ih' ?_
          -- Show a k ≤ ∑ i ∈ range k \ J, a i.
          let S' : ℕ := ∑ i ∈ Finset.range k \ J, a i
          have hSN₁_le : (∑ i ∈ Finset.range N₁, (a i : ℝ)) ≤ (S' : ℝ) := by
            dsimp [S']; rw [Nat.cast_sum]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
              fun _ _ _ => Nat.cast_nonneg _
            refine Finset.mem_sdiff.mpr ⟨Finset.range_mono hk₁ hx, fun hxJ => ?_⟩
            have := (Finset.mem_Ico.mp (hJ_sub hxJ)).1
            have := Finset.mem_range.mp hx
            omega
          have hSk_le : (∑ i ∈ Finset.range k, (a i : ℝ)) ≤ (S' : ℝ) + (SJ_max : ℝ) := by
            have hpart : Finset.range k ⊆ (Finset.range k \ J) ∪ J := fun x hx => by
              by_cases h : x ∈ J
              · exact Finset.mem_union_right _ h
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
            calc
              ∑ i ∈ Finset.range k, (a i : ℝ)
                  ≤ ∑ i ∈ (Finset.range k \ J) ∪ J, (a i : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hpart fun _ _ _ => Nat.cast_nonneg _
              _ = (S' : ℝ) + ∑ i ∈ J, (a i : ℝ) := by
                  rw [Finset.sum_union Finset.sdiff_disjoint]; simp [S']
              _ = (S' : ℝ) + (SJ_max : ℝ) := by rw [← Nat.cast_sum, hSJ_eq]
          have hak : (a k : ℝ) ≤ c * ((S' : ℝ) + (SJ_max : ℝ)) :=
            (han_le k (le_trans (le_max_left N₀ N₁') (by omega))).trans
              (mul_le_mul_of_nonneg_left hSk_le hc_pos.le)
          have hmargin : (SJ_max : ℝ) ≤ (1 - c) * (S' : ℝ) := by
            have h1 : 2 * ((SJ_max : ℝ) + (F : ℝ) + (G : ℝ) + 2) ≤ (1 - c) * (S' : ℝ) :=
              hSN₁.trans (mul_le_mul_of_nonneg_left hSN₁_le (sub_pos.mpr hc_lt1).le)
            linarith [Nat.cast_nonneg (α := ℝ) SJ_max, Nat.cast_nonneg (α := ℝ) F,
              Nat.cast_nonneg (α := ℝ) G]
          have hak_le : (a k : ℝ) ≤ (S' : ℝ) := by nlinarith
          have hakN : a k ≤ S' := by exact_mod_cast hak_le
          omega
  -- Combine range N₂ = (range N₂ \ J) ∪ J to fill all of [g, S_{N₂} - g].
  let A : Finset ℕ := Finset.range N₂ \ J
  let S' : ℕ := ∑ i ∈ A, a i
  have hJ_range : J ⊆ Finset.range N₂ :=
    fun x hx => Finset.mem_range.mpr (Finset.mem_Ico.mp (hJ_sub hx)).2
  have hunion : A ∪ J = Finset.range N₂ := Finset.sdiff_union_of_subset hJ_range
  have hSN₂_eq : ∑ i ∈ Finset.range N₂, a i = S' + SJ_max := by
    rw [← hunion, Finset.sum_union Finset.sdiff_disjoint, hSJ_eq]
  have hAgap : HasGapSlackAtMost (subsetSumsOn a A) S' G :=
    hcomp_gap N₂ (le_max_left _ _) le_rfl
  let g : ℕ := SJ_max + F + G
  have hcore_N₂ : ∀ u ∈ Finset.Icc g ((∑ i ∈ Finset.range N₂, a i) - g),
      u ∈ subsetSums a N₂ := by
    intro u hu
    rcases Finset.mem_Icc.mp hu with ⟨hug, huS⟩
    rw [hSN₂_eq] at huS
    have huF : u - F ≤ S' := by dsimp [g] at hug huS; omega
    rcases hAgap.2.2.2 (u - F) huF with ⟨p, hp, hp1, hp2⟩
    have hdiff_mem : u - p ∈ Finset.Icc F (F + G) := by
      have hge_F : F ≤ u := by dsimp [g] at hug; omega
      have h1 := Nat.add_le_of_le_sub hge_F hp1
      have h2 := Nat.le_add_of_sub_le hp2
      exact Finset.mem_Icc.mpr
        ⟨Nat.le_sub_of_add_le (by linarith), Nat.sub_le_of_le_add (by linarith)⟩
    have hsum_mem := add_mem_subsetSumsOn_union a Finset.sdiff_disjoint hp
      (hJ_interval (u - p) hdiff_mem)
    rw [hunion, subsetSumsOn_range, show p + (u - p) = u by omega] at hsum_mem
    exact hsum_mem
  have h2g_trap : 2 * (g : ℝ) ≤ (1 - c) * (∑ i ∈ Finset.range N₂, (a i : ℝ)) := by
    have hSmono : (∑ i ∈ Finset.range N₁, (a i : ℝ)) ≤ ∑ i ∈ Finset.range N₂, (a i : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
        fun _ _ _ => Nat.cast_nonneg _
    have h1 := hSN₁.trans (mul_le_mul_of_nonneg_left hSmono (sub_pos.mpr hc_lt1).le)
    have hgc : (g : ℝ) = (SJ_max : ℝ) + (F : ℝ) + (G : ℝ) := by dsimp [g]; push_cast; ring
    linarith
  have hcore_all : ∀ n ≥ N₂,
      ∀ u ∈ Finset.Icc g ((∑ i ∈ Finset.range n, a i) - g), u ∈ subsetSums a n := by
    intro n hn
    induction hn with
    | refl => exact hcore_N₂
    | @step n hmn ihn =>
        refine core_interval_step ihn ?_
        have hSmono : (∑ i ∈ Finset.range N₂, (a i : ℝ)) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
            fun _ _ _ => Nat.cast_nonneg _
        have h2g : 2 * (g : ℝ) ≤ (1 - c) * (∑ i ∈ Finset.range n, (a i : ℝ)) :=
          h2g_trap.trans (mul_le_mul_of_nonneg_left hSmono (sub_pos.mpr hc_lt1).le)
        have han : (a n : ℝ) ≤ c * (∑ i ∈ Finset.range n, (a i : ℝ)) :=
          han_le n (le_trans (le_max_left N₀ N₁') (le_trans (le_max_left N₁ _) hmn))
        have hR : (a n : ℝ) + 2 * (g : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by linarith
        have hN : a n + 2 * g ≤ ∑ i ∈ Finset.range n, a i := by
          exact_mod_cast (by simpa [Nat.cast_sum] using hR :
            ((a n + 2 * g : ℕ) : ℝ) ≤ ((∑ i ∈ Finset.range n, a i : ℕ) : ℝ))
        omega
  refine ⟨g, ?_⟩
  have hSev := (prefixSum_tendsto_atTop ha).eventually_ge_atTop (2 * g + 2)
  refine ((Filter.eventually_ge_atTop N₂).and hSev).mono fun n ⟨hn, hSn⟩ => ?_
  refine ⟨hcore_all n hn, minSignedSum_eq_mod_two_of_half_mem a n ?_⟩
  have hSn' : 2 * g + 2 ≤ ∑ i ∈ Finset.range n, a i := hSn
  exact hcore_all n hn ((∑ i ∈ Finset.range n, a i) / 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-! #### Discrete Fourier / Cassels circle-method criterion -/

private lemma abs_cos_pi_mul_le_exp (x : ℝ) :
    |Real.cos (Real.pi * x)| ≤ Real.exp (-4 * nearestIntDist x ^ 2) := by
  let k : ℤ := round x
  let d : ℝ := nearestIntDist x
  have hd_eq : d = |x - (k : ℝ)| := nearestIntDist_eq_abs_sub_round x
  have hd_nn : 0 ≤ d := nearestIntDist_nonneg x
  have hd_half : d ≤ 1 / 2 := nearestIntDist_le_half x
  have hcos_eq : |Real.cos (Real.pi * x)| = Real.cos (Real.pi * d) := by
    have h1 : Real.pi * x = Real.pi * (x - (k : ℝ)) + (k : ℝ) * Real.pi := by ring
    rw [h1, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have h2 : Real.cos (Real.pi * d) = Real.cos (Real.pi * (x - (k : ℝ))) := by
      rw [hd_eq]
      rcases le_or_gt 0 (x - (k : ℝ)) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, mul_neg, Real.cos_neg]
    have hnn : 0 ≤ Real.cos (Real.pi * d) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hd_nn],
        by linarith [mul_le_mul_of_nonneg_left hd_half Real.pi_pos.le]⟩
    rw [← h2, abs_of_nonneg hnn]
  rw [hcos_eq]
  -- Concavity of sin on [0, π/2] evaluated on the chord from 0 to π/4 gives sin(π d / 2) ≥ √2 d.
  have hsin_lb : Real.sqrt 2 * d ≤ Real.sin (Real.pi * d / 2) := by
    have hconc : ConcaveOn ℝ (Set.Icc 0 Real.pi) Real.sin := strictConcaveOn_sin_Icc.concaveOn
    have h0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
    have hp4 : Real.pi / 4 ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have ha : 0 ≤ 1 - 2 * d := by linarith
    have hb : 0 ≤ 2 * d := by linarith
    have hab : (1 - 2 * d) + 2 * d = 1 := by ring
    have hsec := hconc.2 h0 hp4 ha hb hab
    simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero, Real.sin_pi_div_four] at hsec
    have harg : 2 * d * (Real.pi / 4) = Real.pi * d / 2 := by ring
    have hval : 2 * d * (Real.sqrt 2 / 2) = Real.sqrt 2 * d := by ring
    rwa [harg, hval] at hsec
  have hsin_sq : 2 * d ^ 2 ≤ Real.sin (Real.pi * d / 2) ^ 2 := by
    have h1 : (Real.sqrt 2 * d) ^ 2 ≤ Real.sin (Real.pi * d / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin_lb 2
    have h2 : (Real.sqrt 2 * d) ^ 2 = 2 * d ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hdouble : Real.cos (Real.pi * d) = 1 - 2 * Real.sin (Real.pi * d / 2) ^ 2 := by
    have harg : Real.pi * d = 2 * (Real.pi * d / 2) := by ring
    conv_lhs => rw [harg]
    rw [Real.cos_two_mul']
    have hpyth := Real.sin_sq_add_cos_sq (Real.pi * d / 2)
    linarith
  have hexp : 1 - 4 * d ^ 2 ≤ Real.exp (-4 * d ^ 2) := by
    have := Real.add_one_le_exp (-4 * d ^ 2)
    linarith
  linarith

private lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  rcases eq_or_lt_of_le hx with rfl | h
  · simp
  · rcases exists_hasDerivAt_eq_slope Real.sin Real.cos h
      Real.continuous_sin.continuousOn (fun t _ => Real.hasDerivAt_sin t) with ⟨c, _, hc⟩
    rw [Real.sin_zero, sub_zero, sub_zero, eq_div_iff h.ne'] at hc
    have hle := mul_le_mul_of_nonneg_right (Real.cos_le_one c) h.le
    linarith [hc, hle]

private lemma three_lt_pi : (3 : ℝ) < Real.pi := by
  have hpos : (0 : ℝ) < Real.pi / 6 := by linarith [Real.pi_pos]
  rcases exists_hasDerivAt_eq_slope Real.sin Real.cos hpos
    Real.continuous_sin.continuousOn (fun t _ => Real.hasDerivAt_sin t) with ⟨c, ⟨hc0, hc1⟩, hc⟩
  rw [Real.sin_zero, Real.sin_pi_div_six, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hc
  have hcos_lt : Real.cos c < 1 := by
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hc0
    rwa [Real.cos_zero] at hlt
  have hlt := mul_lt_mul_of_pos_right hcos_lt hpos
  linarith [hc, hlt]

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h1 := Real.add_one_le_exp (-(1 / 6 : ℝ))
  have h2 : Real.exp (-(1 / 6 : ℝ)) * Real.exp (1 / 6 : ℝ) = 1 := by
    rw [← Real.exp_add]; norm_num
  have h3 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    nlinarith [h1, h2, Real.exp_pos (1 / 6 : ℝ)]
  calc
    Real.exp 1 = Real.exp (1 / 6 : ℝ) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (6 / 5 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le h3 6
    _ ≤ 3 := by norm_num

private lemma exp_neg_sq_le_cos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (-(t ^ 2)) ≤ Real.cos t := by
  have hcos_lb : 1 - t ^ 2 / 2 ≤ Real.cos t := by
    have harg : t = 2 * (t / 2) := by ring
    conv_rhs => rw [harg]
    rw [Real.cos_two_mul']
    have hpyth := Real.sin_sq_add_cos_sq (t / 2)
    have hsin : Real.sin (t / 2) ≤ t / 2 := sin_le_self_of_nonneg (by positivity)
    have hsin_nn : 0 ≤ Real.sin (t / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [three_lt_pi])
    have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := pow_le_pow_left₀ hsin_nn hsin 2
    linarith
  have hexp_lb : 1 + t ^ 2 + (t ^ 2) ^ 2 / 2 ≤ Real.exp (t ^ 2) := by
    have h := Real.sum_le_exp_of_nonneg (sq_nonneg t) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  have hprod : 1 ≤ (1 - t ^ 2 / 2) * Real.exp (t ^ 2) := by
    have h1 : 0 ≤ 1 - t ^ 2 / 2 := by nlinarith
    have h2 : (1 - t ^ 2 / 2) * (1 + t ^ 2 + (t ^ 2) ^ 2 / 2) ≤
        (1 - t ^ 2 / 2) * Real.exp (t ^ 2) := mul_le_mul_of_nonneg_left hexp_lb h1
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have ht4 : t ^ 4 ≤ 1 := by
      have : t ^ 4 = (t ^ 2) ^ 2 := by ring
      rw [this]; exact (pow_le_pow_left₀ (sq_nonneg t) ht2 2).trans_eq (by norm_num)
    have hpoly : (1 - t ^ 2 / 2) * (1 + t ^ 2 + (t ^ 2) ^ 2 / 2) =
        1 + t ^ 2 * (2 - t ^ 4) / 4 := by ring
    have hnn : 0 ≤ t ^ 2 * (2 - t ^ 4) / 4 :=
      div_nonneg (mul_nonneg (sq_nonneg t) (by linarith)) (by positivity)
    linarith
  have hexp_le : Real.exp (-(t ^ 2)) ≤ 1 - t ^ 2 / 2 := by
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp (t ^ 2) := Real.exp_pos _
    rw [inv_le_comm₀ hpos (by nlinarith)]
    exact (one_div (1 - t ^ 2 / 2)) ▸ (div_le_iff₀ (by nlinarith)).mpr (by linarith)
  exact hexp_le.trans hcos_lb

/-- Discrete Fourier identity for the number of sign vectors realizing an integer `z` with
`|z| ≤ 1` and `Even (S_n - z)`. -/
private lemma discrete_fourier_signed_count (a : ℕ → ℕ) (n : ℕ) (z : ℤ)
    (hz_abs : |z| ≤ 1) (hz_par : Even ((∑ i ∈ Finset.range n, (a i : ℤ)) - z)) :
    let M : ℕ := (∑ i ∈ Finset.range n, a i) + 2
    let signFinset : Finset (Fin n → ℤ) :=
      (Fintype.piFinset fun _ : Fin n => ({-1, 1} : Finset ℤ))
    let r : ℕ := (signFinset.filter (fun ε => ∑ i : Fin n, ε i * (a i : ℤ) = z)).card
    (M : ℝ) * (r : ℝ) =
      (2 : ℝ) ^ n *
        (1 + ∑ m ∈ Finset.Icc 1 (M - 1),
          Real.cos (Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ)) *
            ∏ j ∈ Finset.range n, Real.cos (Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ))) := by
  intro M signFinset r
  have hMpos : 0 < M := by dsimp [M]; omega
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  have hmem_sf : ∀ ε : Fin n → ℤ, ε ∈ signFinset ↔ IsSignVec ε := by
    intro ε
    simp [signFinset, Fintype.mem_piFinset, IsSignVec]
  -- Orthogonality of `2 M`-th roots of unity for `|w| < 2 M`.
  have horth : ∀ w : ℤ, |w| < 2 * (M : ℤ) →
      ∑ m ∈ Finset.range (2 * M),
        Complex.exp (↑(Real.pi * (m : ℝ) * (w : ℝ) / (M : ℝ)) * Complex.I) =
      if w = 0 then (2 * (M : ℂ)) else 0 := by
    intro w hw
    by_cases hw0 : w = 0
    · simp [hw0, mul_comm (2 : ℂ)]
    · simp only [hw0, ↓reduceIte]
      let ζ : ℂ := Complex.exp (↑(Real.pi * (w : ℝ) / (M : ℝ)) * Complex.I)
      have hpow : ∀ m : ℕ,
          Complex.exp (↑(Real.pi * (m : ℝ) * (w : ℝ) / (M : ℝ)) * Complex.I) = ζ ^ m := by
        intro m
        dsimp [ζ]
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      simp_rw [hpow]
      have hζ1 : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨k, hk⟩
        have hmul : (↑(Real.pi * (w : ℝ) / (M : ℝ)) : ℂ) = ↑((k : ℝ) * (2 * Real.pi)) := by
          have := mul_right_cancel₀ Complex.I_ne_zero
            (by simpa [mul_assoc, mul_comm, mul_left_comm] using hk :
              (↑(Real.pi * (w : ℝ) / (M : ℝ)) : ℂ) * Complex.I =
                (↑((k : ℝ) * (2 * Real.pi)) : ℂ) * Complex.I)
          exact this
        have hreal : Real.pi * (w : ℝ) / (M : ℝ) = (k : ℝ) * (2 * Real.pi) :=
          Complex.ofReal_injective hmul
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hw_eq : (w : ℝ) = (2 * (M : ℤ) * k : ℤ) := by
          push_cast
          have h2 : (w : ℝ) / (M : ℝ) = 2 * (k : ℝ) := by
            apply mul_left_cancel₀ hpi
            linarith [show Real.pi * ((w : ℝ) / (M : ℝ)) = Real.pi * (w : ℝ) / (M : ℝ) by ring]
          rw [div_eq_iff hMR.ne'] at h2
          linarith
        have hwZ : w = 2 * (M : ℤ) * k := Int.cast_injective hw_eq
        have hk0 : k ≠ 0 := fun h => hw0 (by rw [hwZ, h, mul_zero])
        have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
        have habs : 2 * (M : ℤ) ≤ |w| := by
          rw [hwZ, abs_mul, abs_of_pos (by omega : 0 < 2 * (M : ℤ))]
          nlinarith
        omega
      have hζ2M : ζ ^ (2 * M) = 1 := by
        rw [← hpow (2 * M), Complex.exp_eq_one_iff]
        refine ⟨w, ?_⟩
        push_cast
        field_simp [hMC]
      rw [geom_sum_eq hζ1, hζ2M, sub_self, zero_div]
  -- Product expansion over sign vectors.
  have hprod_sum : ∀ m : ℕ,
      ∑ ε ∈ signFinset,
        Complex.exp (↑(Real.pi * (m : ℝ) *
          ((∑ i : Fin n, ε i * (a i : ℤ) - z : ℤ) : ℝ) / (M : ℝ)) * Complex.I) =
      (2 : ℂ) ^ n * Complex.exp (↑(-(Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ))) * Complex.I) *
        ∏ j ∈ Finset.range n,
          (Real.cos (Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ)) : ℂ) := by
    intro m
    have hsplit : ∀ ε ∈ signFinset,
        Complex.exp (↑(Real.pi * (m : ℝ) *
          ((∑ i : Fin n, ε i * (a i : ℤ) - z : ℤ) : ℝ) / (M : ℝ)) * Complex.I) =
        Complex.exp (↑(-(Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ))) * Complex.I) *
          ∏ i : Fin n,
            Complex.exp (↑(Real.pi * (m : ℝ) * (ε i : ℝ) * (a i : ℝ) / (M : ℝ)) * Complex.I) := by
      intro ε _
      rw [← Complex.exp_sum, ← Complex.exp_add]
      congr 1
      push_cast
      rw [← Finset.sum_mul]
      have harg : -(Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ)) +
          ∑ x : Fin n, Real.pi * (m : ℝ) * (ε x : ℝ) * (a x : ℝ) / (M : ℝ) =
          Real.pi * (m : ℝ) * ((∑ x : Fin n, (ε x : ℝ) * (a x : ℝ)) - (z : ℝ)) / (M : ℝ) := by
        simp_rw [mul_sub, sub_div, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
        ring_nf
      have hc := congrArg (fun t : ℝ => (t : ℂ) * Complex.I) harg
      push_cast at hc
      simpa [add_mul, Finset.sum_mul] using hc.symm
    rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum]
    have hpi_prod : ∑ ε ∈ signFinset,
        ∏ i : Fin n,
          Complex.exp (↑(Real.pi * (m : ℝ) * (ε i : ℝ) * (a i : ℝ) / (M : ℝ)) * Complex.I) =
        ∏ i : Fin n,
          ∑ s ∈ ({-1, 1} : Finset ℤ),
            Complex.exp (↑(Real.pi * (m : ℝ) * (s : ℝ) * (a i : ℝ) / (M : ℝ)) * Complex.I) :=
      (Finset.prod_univ_sum (t := fun _ : Fin n => ({-1, 1} : Finset ℤ))
        (f := fun (i : Fin n) (s : ℤ) =>
          Complex.exp (((Real.pi * (m : ℝ) * (s : ℝ) * (a i : ℝ) / (M : ℝ) : ℝ) : ℂ) *
            Complex.I))).symm
    rw [hpi_prod]
    have htwo_cos : ∀ i : Fin n,
        ∑ s ∈ ({-1, 1} : Finset ℤ),
          Complex.exp (↑(Real.pi * (m : ℝ) * (s : ℝ) * (a i : ℝ) / (M : ℝ)) * Complex.I) =
        2 * (Real.cos (Real.pi * (m : ℝ) * (a i : ℝ) / (M : ℝ)) : ℂ) := by
      intro i
      have hne : (-1 : ℤ) ≠ 1 := by omega
      rw [Finset.sum_pair hne, Complex.ofReal_cos, Complex.cos]
      push_cast
      have heq1 : (Real.pi * (m : ℂ) * (-1) * (a i : ℂ) / (M : ℂ)) * Complex.I =
          -(↑(Real.pi * (m : ℝ) * (a i : ℝ) / (M : ℝ)) * Complex.I) := by push_cast; ring
      have heq2 : (Real.pi * (m : ℂ) * 1 * (a i : ℂ) / (M : ℂ)) * Complex.I =
          ↑(Real.pi * (m : ℝ) * (a i : ℝ) / (M : ℝ)) * Complex.I := by push_cast; ring
      have heq3 : -(↑(Real.pi * (m : ℝ) * (a i : ℝ) / (M : ℝ)) * Complex.I) =
          -(Real.pi * (m : ℂ) * (a i : ℂ) / (M : ℂ) * Complex.I) := by push_cast; ring
      have heq4 : ↑(Real.pi * (m : ℝ) * (a i : ℝ) / (M : ℝ)) * Complex.I =
          Real.pi * (m : ℂ) * (a i : ℂ) / (M : ℂ) * Complex.I := by push_cast; ring
      rw [heq1, heq2, heq3, heq4, neg_mul]; ring
    simp_rw [htwo_cos, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin,
      Fin.prod_univ_eq_prod_range
        (fun j => (Real.cos (Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ)) : ℂ)) n]
    ring
  -- Equate both evaluations of the double sum and extract real parts.
  have hdouble : (2 * (M : ℂ)) * (r : ℂ) =
      ∑ m ∈ Finset.range (2 * M),
        (2 : ℂ) ^ n * Complex.exp (↑(-(Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ))) * Complex.I) *
          ∏ j ∈ Finset.range n,
            (Real.cos (Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ)) : ℂ) := by
    simp_rw [← hprod_sum]
    rw [Finset.sum_comm]
    have hlhs : ∀ ε ∈ signFinset,
        ∑ m ∈ Finset.range (2 * M),
          Complex.exp (↑(Real.pi * (m : ℝ) *
            ((∑ i : Fin n, ε i * (a i : ℤ) - z : ℤ) : ℝ) / (M : ℝ)) * Complex.I) =
        if ∑ i : Fin n, ε i * (a i : ℤ) = z then (2 * (M : ℂ)) else 0 := by
      intro ε hε
      have hε' := (hmem_sf ε).mp hε
      have hw : |(∑ i : Fin n, ε i * (a i : ℤ)) - z| < 2 * (M : ℤ) := by
        have h1 := abs_le_sum_of_mem_signedSums a n ⟨ε, hε', rfl⟩
        have h2 := abs_sub (∑ i : Fin n, ε i * (a i : ℤ)) z
        have hSc : ∑ i ∈ Finset.range n, (a i : ℤ) = ((∑ i ∈ Finset.range n, a i : ℕ) : ℤ) := by
          rw [Nat.cast_sum]
        rw [hSc] at h1
        dsimp [M]
        omega
      rw [horth _ hw]; simp only [sub_eq_zero]
    rw [Finset.sum_congr rfl hlhs, ← Finset.sum_filter]
    simp [r, mul_comm]
  have hre : 2 * (M : ℝ) * (r : ℝ) =
      (2 : ℝ) ^ n * ∑ m ∈ Finset.range (2 * M),
        Real.cos (Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ)) *
          ∏ j ∈ Finset.range n, Real.cos (Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ)) := by
    have h := congrArg Complex.re hdouble
    have hl : ((2 * (M : ℂ)) * (r : ℂ)).re = 2 * (M : ℝ) * (r : ℝ) := by
      have hc : (2 * (M : ℂ)) * (r : ℂ) = ((2 * (M : ℝ) * (r : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.ofReal_re]
    rw [hl, Complex.re_sum] at h
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    let P : ℝ := ∏ j ∈ Finset.range n, Real.cos (Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ))
    have hP : (∏ j ∈ Finset.range n,
        (Real.cos (Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ)) : ℂ)) = (P : ℂ) := by
      dsimp [P]; push_cast; rfl
    rw [hP]
    have hre_exp : (Complex.exp (↑(-(Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ))) * Complex.I)).re =
        Real.cos (Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ)) := by
      rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hre_mul : ((2 : ℂ) ^ n *
        Complex.exp (↑(-(Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ))) * Complex.I) * (P : ℂ)).re =
        (2 : ℝ) ^ n * (Real.cos (Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ)) * P) := by
      have hcomm : (2 : ℂ) ^ n *
          Complex.exp (↑(-(Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ))) * Complex.I) * (P : ℂ) =
          (((2 : ℝ) ^ n * P : ℝ) : ℂ) *
            Complex.exp (↑(-(Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ))) * Complex.I) := by
        push_cast; ring
      rw [hcomm, Complex.re_ofReal_mul, hre_exp]
      ring
    exact hre_mul
  -- Fold range (2 * M) into {0} ∪ Icc 1 (M - 1) ∪ {M} ∪ Icc (M + 1) (2 * M - 1).
  let g : ℕ → ℝ := fun m =>
    Real.cos (Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ)) *
      ∏ j ∈ Finset.range n, Real.cos (Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ))
  have hg0 : g 0 = 1 := by simp [g]
  have hgM : g M = 1 := by
    dsimp [g]
    have hzM : Real.cos (Real.pi * (M : ℝ) * (z : ℝ) / (M : ℝ)) = (-1 : ℝ) ^ z := by
      have h1 : Real.pi * (M : ℝ) * (z : ℝ) / (M : ℝ) = (z : ℝ) * Real.pi := by
        field_simp [hMR.ne']
      rw [h1, Real.cos_int_mul_pi]
    have haM : ∀ j : ℕ, Real.cos (Real.pi * (M : ℝ) * (a j : ℝ) / (M : ℝ)) = (-1 : ℝ) ^ (a j) := by
      intro j
      have h1 : Real.pi * (M : ℝ) * (a j : ℝ) / (M : ℝ) = (a j : ℝ) * Real.pi := by
        field_simp [hMR.ne']
      rw [h1, Real.cos_nat_mul_pi]
    simp_rw [hzM, haM, ← zpow_natCast]
    have hprod2 : ∀ s : Finset ℕ,
        ∏ j ∈ s, (-1 : ℝ) ^ (a j : ℤ) = (-1 : ℝ) ^ (∑ j ∈ s, (a j : ℤ)) := fun s =>
      Finset.induction_on s (by simp) fun x s hx hs => by
        rw [Finset.prod_insert hx, Finset.sum_insert hx, zpow_add₀ (by norm_num), hs]
    rw [hprod2, ← zpow_add₀ (by norm_num)]
    rcases hz_par with ⟨q, hq⟩
    have hexp : z + ∑ j ∈ Finset.range n, (a j : ℤ) = 2 * (z + q) := by omega
    rw [hexp, zpow_mul]
    norm_num
  have hgsym : ∀ m ∈ Finset.Icc 1 (M - 1), g (2 * M - m) = g m := by
    intro m hm
    have hmle : m ≤ 2 * M := by have := (Finset.mem_Icc.mp hm).2; omega
    have hcos_k : ∀ k : ℤ,
        Real.cos (Real.pi * ((2 * M - m : ℕ) : ℝ) * (k : ℝ) / (M : ℝ)) =
          Real.cos (Real.pi * (m : ℝ) * (k : ℝ) / (M : ℝ)) := by
      intro k
      rw [Nat.cast_sub hmle]
      have h1 : Real.pi * (((2 * M : ℕ) : ℝ) - (m : ℝ)) * (k : ℝ) / (M : ℝ) =
          -(Real.pi * (m : ℝ) * (k : ℝ) / (M : ℝ)) + ((2 * k : ℤ) : ℝ) * Real.pi := by
        push_cast
        field_simp [hMR.ne']
        ring
      rw [h1, Real.cos_add_int_mul_pi, zpow_mul]
      norm_num
    dsimp [g]
    rw [hcos_k z]
    congr 1
    refine Finset.prod_congr rfl fun j _ => by simpa using hcos_k (a j : ℤ)
  have hsum_fold : ∑ m ∈ Finset.range (2 * M), g m =
      2 * (1 + ∑ m ∈ Finset.Icc 1 (M - 1), g m) := by
    have hM2 : 2 ≤ M := by dsimp [M]; omega
    have hsplit1 : ∑ m ∈ Finset.range (2 * M), g m =
        ∑ m ∈ Finset.range M, g m + ∑ m ∈ Finset.Ico M (2 * M), g m := by
      rw [Finset.sum_range_add_sum_Ico _ (by omega : M ≤ 2 * M)]
    have hpart1 : ∑ m ∈ Finset.range M, g m = g 0 + ∑ m ∈ Finset.Icc 1 (M - 1), g m := by
      have heq : Finset.range M = insert 0 (Finset.Icc 1 (M - 1)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [heq, Finset.sum_insert (by simp)]
    have hpart2 : ∑ m ∈ Finset.Ico M (2 * M), g m =
        g M + ∑ m ∈ Finset.Icc (M + 1) (2 * M - 1), g m := by
      have heq : Finset.Ico M (2 * M) = insert M (Finset.Icc (M + 1) (2 * M - 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [heq, Finset.sum_insert (by simp)]
    have hrefl : ∑ m ∈ Finset.Icc (M + 1) (2 * M - 1), g m =
        ∑ m ∈ Finset.Icc 1 (M - 1), g m := by
      refine Finset.sum_bij (fun m _ => 2 * M - m)
        (fun m hm => by have := Finset.mem_Icc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun m₁ hm₁ m₂ hm₂ h => by
          have := Finset.mem_Icc.mp hm₁; have := Finset.mem_Icc.mp hm₂; omega)
        (fun m hm => ⟨2 * M - m,
          by have := Finset.mem_Icc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          by have := Finset.mem_Icc.mp hm; omega⟩)
        (fun m hm => by
          have hm' : 2 * M - m ∈ Finset.Icc 1 (M - 1) := by
            have := Finset.mem_Icc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hback : 2 * M - (2 * M - m) = m := by have := Finset.mem_Icc.mp hm; omega
          have := hgsym (2 * M - m) hm'
          rwa [hback] at this)
    rw [hsplit1, hpart1, hpart2, hrefl, hg0, hgM]
    ring
  change 2 * (M : ℝ) * (r : ℝ) = (2 : ℝ) ^ n * ∑ m ∈ Finset.range (2 * M), g m at hre
  rw [hsum_fold] at hre
  change (M : ℝ) * (r : ℝ) = (2 : ℝ) ^ n * (1 + ∑ m ∈ Finset.Icc 1 (M - 1), g m)
  linarith

/-- Quantitative discrete Fourier criterion for `minSignedSum a n = S_n % 2`.
-/
private lemma fourier_minor_arc_criterion {a : ℕ → ℕ} (ha : ∀ k, 0 < a k) {n : ℕ} (hn : 1 ≤ n) :
    let S : ℕ := ∑ j ∈ Finset.range n, a j
    let A : ℕ := (Finset.range n).sup a
    let σ : ℝ := Real.sqrt (∑ j ∈ Finset.range n, (a j : ℝ) ^ 2)
    2 * Real.pi * σ ≤ (S : ℝ) + 2 →
      (∀ θ ∈ Set.Ioc (1 / (2 * (A : ℝ))) (1 / 2),
        (1 / 4 : ℝ) * Real.log (20 * σ) <
          ∑ j ∈ Finset.range n, nearestIntDist (θ * (a j : ℝ)) ^ 2) →
      minSignedSum a n = S % 2 := by
  intro S A σ hSσ hminor
  let M : ℕ := S + 2
  let z : ℤ := ((S % 2 : ℕ) : ℤ)
  have hz_abs : |z| ≤ 1 := by
    have h1 : z ≤ 1 := Int.ofNat_le.mpr (by omega : S % 2 ≤ 1)
    have h0 : (0 : ℤ) ≤ z := Int.natCast_nonneg _
    exact abs_le.mpr ⟨by omega, h1⟩
  have hz_par : Even ((∑ j ∈ Finset.range n, (a j : ℤ)) - z) := by
    have hc : ∑ j ∈ Finset.range n, (a j : ℤ) = (S : ℤ) := by simp [S]
    rw [hc]; dsimp [z]; exact ⟨((S / 2 : ℕ) : ℤ), by omega⟩
  have hfour := discrete_fourier_signed_count a n z hz_abs hz_par
  have hA_pos : 0 < A :=
    lt_of_lt_of_le (ha 0) (Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega)))
  have hAR_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA_pos
  have hσ_ge_one : (1 : ℝ) ≤ σ := by
    rw [← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ?_
    have h0 : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have ha0 : (1 : ℝ) ≤ (a 0 : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (a 0 : ℝ) := by exact_mod_cast ha 0
      nlinarith
    exact ha0.trans (Finset.single_le_sum (fun j _ => sq_nonneg (a j : ℝ)) h0)
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ_ge_one
  have haj_le_A : ∀ j ∈ Finset.range n, a j ≤ A := fun j hj => Finset.le_sup (f := a) hj
  have hA_le_σ : (A : ℝ) ≤ σ := by
    have hne : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    rcases Finset.exists_mem_eq_sup' hne a with ⟨j₀, hj₀, hAj₀⟩
    have hAeq : A = a j₀ := le_antisymm
      (Finset.sup_le fun j hj => hAj₀ ▸ Finset.le_sup' a hj) (Finset.le_sup (f := a) hj₀)
    rw [hAeq, ← Real.sqrt_sq (Nat.cast_nonneg (a j₀))]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (a j : ℝ)) hj₀)
  have hMR : (M : ℝ) = (S : ℝ) + 2 := by dsimp [M]; push_cast; ring
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by rw [hMR]; positivity
  let g : ℕ → ℝ := fun m =>
    Real.cos (Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ)) *
      ∏ j ∈ Finset.range n, Real.cos (Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ))
  -- Reflection symmetry g (M - m) = g m for m ∈ [1, M - 1].
  have hg_refl : ∀ m ∈ Finset.Icc 1 (M - 1), g (M - m) = g m := by
    intro m hm
    have hmle : m ≤ M := by have := (Finset.mem_Icc.mp hm).2; omega
    have hcos_k : ∀ k : ℤ,
        Real.cos (Real.pi * ((M - m : ℕ) : ℝ) * (k : ℝ) / (M : ℝ)) =
          (-1 : ℝ) ^ k * Real.cos (Real.pi * (m : ℝ) * (k : ℝ) / (M : ℝ)) := by
      intro k
      rw [Nat.cast_sub hmle]
      have h1 : Real.pi * ((M : ℝ) - (m : ℝ)) * (k : ℝ) / (M : ℝ) =
          -(Real.pi * (m : ℝ) * (k : ℝ) / (M : ℝ)) + (k : ℝ) * Real.pi := by
        field_simp [hMR_pos.ne']; ring
      rw [h1, Real.cos_add_int_mul_pi, Real.cos_neg, mul_comm]
    dsimp [g]
    rw [hcos_k z]
    have hprod_eq : ∏ j ∈ Finset.range n,
        Real.cos (Real.pi * ((M - m : ℕ) : ℝ) * (a j : ℝ) / (M : ℝ)) =
        (∏ j ∈ Finset.range n, (-1 : ℝ) ^ (a j : ℤ)) *
          ∏ j ∈ Finset.range n, Real.cos (Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => by simpa using hcos_k (a j : ℤ)
    rw [hprod_eq]
    have hsign : (-1 : ℝ) ^ z * ∏ j ∈ Finset.range n, (-1 : ℝ) ^ (a j : ℤ) = 1 := by
      have hp : ∀ s : Finset ℕ,
          ∏ j ∈ s, (-1 : ℝ) ^ (a j : ℤ) = (-1 : ℝ) ^ (∑ j ∈ s, (a j : ℤ)) := fun s =>
        Finset.induction_on s (by simp) fun x s hx hs => by
          rw [Finset.prod_insert hx, Finset.sum_insert hx, zpow_add₀ (by norm_num), hs]
      rw [hp, ← zpow_add₀ (by norm_num)]
      rcases hz_par with ⟨q, hq⟩
      have hexp : z + ∑ j ∈ Finset.range n, (a j : ℤ) = 2 * (z + q) := by omega
      have h1' : ((-1 : ℝ) ^ (2 : ℤ)) = 1 := by norm_num
      rw [hexp, zpow_mul, h1', one_zpow]
    have hmul := congrArg (fun t : ℝ => t *
      (Real.cos (Real.pi * ↑m * ↑z / ↑M) *
        ∏ j ∈ Finset.range n, Real.cos (Real.pi * ↑m * ↑(a j) / ↑M))) hsign
    linarith [hmul]
  -- Major arc core K = ⌊M / (π σ)⌋₊ and positive collar P = ⌊M / (2 A)⌋₊.
  let K : ℕ := ⌊(M : ℝ) / (Real.pi * σ)⌋₊
  let P : ℕ := ⌊(M : ℝ) / (2 * (A : ℝ))⌋₊
  have hK_le_P : K ≤ P := by
    refine Nat.floor_mono ?_
    refine div_le_div_of_nonneg_left hMR_pos.le (by positivity) ?_
    have hpi : (2 : ℝ) ≤ Real.pi := by linarith [three_lt_pi]
    nlinarith
  have h2P_lt_M : 2 * P ≤ M := by
    have hP_le : (P : ℝ) * (2 * (A : ℝ)) ≤ (M : ℝ) :=
      (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_pos
    have h2PR : (2 * (P : ℝ)) ≤ (M : ℝ) := by nlinarith
    exact_mod_cast h2PR
  have hK_ge2 : 2 ≤ K := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith [hMR, hSσ]
  have h2K_lt_M : 2 * K < M := by
    have hK_le : (K : ℝ) * (Real.pi * σ) ≤ (M : ℝ) :=
      (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    have hpi3 : (3 : ℝ) < Real.pi := three_lt_pi
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have h1 : 2 * (K : ℝ) < (K : ℝ) * (Real.pi * σ) := by
      have : (2 : ℝ) < Real.pi * σ := by
        have := mul_le_mul_of_nonneg_left hσ_ge_one Real.pi_pos.le
        linarith [three_lt_pi, this]
      have := mul_lt_mul_of_pos_left this hKpos
      linarith
    have hlt : 2 * (K : ℝ) < (M : ℝ) := h1.trans_le hK_le
    exact_mod_cast hlt
  -- On [1, K], g m ≥ 1 / 6.
  have hg_core : ∀ m ∈ Finset.Icc 1 K, (1 / 6 : ℝ) ≤ g m := by
    intro m hm
    have hmK : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
    have hm_bound : Real.pi * (m : ℝ) / (M : ℝ) ≤ 1 / σ := by
      have hK_le : (K : ℝ) ≤ (M : ℝ) / (Real.pi * σ) := Nat.floor_le (by positivity)
      have hm_le : (m : ℝ) ≤ (M : ℝ) / (Real.pi * σ) := hmK.trans hK_le
      rw [div_le_iff₀ hMR_pos]
      have h1 := (le_div_iff₀ (show 0 < Real.pi * σ by positivity)).mp hm_le
      rw [one_div_mul_eq_div, le_div_iff₀ hσ_pos]
      linarith
    have hfactor : ∀ j ∈ Finset.range n,
        Real.exp (-((Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ)) ^ 2)) ≤
          Real.cos (Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ)) := by
      intro j hj
      refine exp_neg_sq_le_cos (by positivity) ?_
      have haj_σ : (a j : ℝ) ≤ σ :=
        (Nat.cast_le.mpr (haj_le_A j hj)).trans hA_le_σ
      calc
        Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ)
            = (Real.pi * (m : ℝ) / (M : ℝ)) * (a j : ℝ) := by ring
        _ ≤ (1 / σ) * σ := mul_le_mul hm_bound haj_σ (Nat.cast_nonneg _) (by positivity)
        _ = 1 := one_div_mul_cancel hσ_pos.ne'
    have hprod_lb : Real.exp (-1) ≤
        ∏ j ∈ Finset.range n, Real.cos (Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ)) := by
      have h1 : ∏ j ∈ Finset.range n,
          Real.exp (-((Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ)) ^ 2)) ≤
          ∏ j ∈ Finset.range n, Real.cos (Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ)) :=
        finset_prod_le_real _ _ _ (fun _ _ => (Real.exp_pos _).le) hfactor
      rw [← Real.exp_sum] at h1
      refine le_trans (Real.exp_le_exp.mpr ?_) h1
      have hsum_eq : ∑ j ∈ Finset.range n, -((Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ)) ^ 2) =
          -((Real.pi * (m : ℝ) / (M : ℝ)) ^ 2 * σ ^ 2) := by
        dsimp [σ]
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum_eq]
      have hsq : (Real.pi * (m : ℝ) / (M : ℝ)) ^ 2 ≤ (1 / σ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hm_bound 2
      have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg σ)
      have hone : (1 / σ) ^ 2 * σ ^ 2 = 1 := by field_simp [hσ_pos.ne']
      linarith
    have hcos_z : (1 / 2 : ℝ) ≤ Real.cos (Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ)) := by
      have hz_nn : (0 : ℝ) ≤ (z : ℝ) := by dsimp [z]; exact_mod_cast Nat.zero_le (S % 2)
      have hz_le1 : (z : ℝ) ≤ 1 := by
        dsimp [z]; exact_mod_cast (show S % 2 ≤ 1 by omega)
      have harg_le : Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ) ≤ 1 := by
        calc
          Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ)
              = (Real.pi * (m : ℝ) / (M : ℝ)) * (z : ℝ) := by ring
          _ ≤ (1 / σ) * 1 := mul_le_mul hm_bound hz_le1 hz_nn (by positivity)
          _ ≤ 1 := by
              rw [mul_one]; simpa using one_div_le_one_div_of_le zero_lt_one hσ_ge_one
      have h1 : 1 - (Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ)) ^ 2 / 2 ≤
          Real.cos (Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ)) := by
        let t : ℝ := Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ)
        have ht_nn : 0 ≤ t := by dsimp [t]; positivity
        have harg : t = 2 * (t / 2) := by ring
        change 1 - t ^ 2 / 2 ≤ Real.cos t
        conv_rhs => rw [harg]
        rw [Real.cos_two_mul']
        have hp := Real.sin_sq_add_cos_sq (t / 2)
        have hs : Real.sin (t / 2) ≤ t / 2 := sin_le_self_of_nonneg (by positivity)
        have hsnn : 0 ≤ Real.sin (t / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [three_lt_pi])
        have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := pow_le_pow_left₀ hsnn hs 2
        linarith
      have harg_nn : 0 ≤ Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ) := by positivity
      nlinarith
    have he3 : Real.exp 1 ≤ 3 := exp_one_le_three
    have heinv : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) he3
    dsimp [g]
    calc
      (1 / 6 : ℝ) = (1 / 2) * (1 / 3) := by norm_num
      _ ≤ Real.cos (Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ)) *
            ∏ j ∈ Finset.range n, Real.cos (Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ)) :=
          mul_le_mul hcos_z (heinv.trans hprod_lb) (by norm_num) (by linarith)
  -- On [1, P], g m ≥ 0.
  have hg_pos_collar : ∀ m ∈ Finset.Icc 1 P, 0 ≤ g m := by
    intro m hm
    have hmP : (m : ℝ) ≤ (M : ℝ) / (2 * (A : ℝ)) :=
      (show (m : ℝ) ≤ (P : ℝ) by exact_mod_cast (Finset.mem_Icc.mp hm).2).trans
        (Nat.floor_le (by positivity))
    have hmM : (m : ℝ) / (M : ℝ) ≤ 1 / (2 * (A : ℝ)) := by
      rw [div_le_iff₀ hMR_pos]
      have := (le_div_iff₀ (show 0 < 2 * (A : ℝ) by positivity)).mp hmP
      rw [one_div_mul_eq_div, le_div_iff₀ (show 0 < 2 * (A : ℝ) by positivity)]
      linarith
    have hcz : 0 ≤ Real.cos (Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ)) := by
      refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
      · have hz_nn : (0 : ℝ) ≤ (z : ℝ) := by dsimp [z]; exact_mod_cast Nat.zero_le (S % 2)
        have : 0 ≤ Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ) := by positivity
        linarith [Real.pi_pos]
      · have hz1 : (z : ℝ) ≤ 1 := by dsimp [z]; exact_mod_cast (show S % 2 ≤ 1 by omega)
        have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_pos
        have h1 : (m : ℝ) / (M : ℝ) ≤ 1 / 2 :=
          hmM.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
        have h2 : Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ) =
            Real.pi * ((m : ℝ) / (M : ℝ)) * (z : ℝ) := by ring
        rw [h2]
        have h3 : Real.pi * ((m : ℝ) / (M : ℝ)) * (z : ℝ) ≤ Real.pi * (1 / 2) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le) hz1
            ((by dsimp [z]; exact_mod_cast Nat.zero_le (S % 2))) (by positivity)
        linarith
    refine mul_nonneg hcz (Finset.prod_nonneg fun j hj => ?_)
    have hnn_arg : 0 ≤ Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ) := by positivity
    refine Real.cos_nonneg_of_mem_Icc ⟨by linarith [hnn_arg, Real.pi_pos], ?_⟩
    have hajA : (a j : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr (haj_le_A j hj)
    calc
      Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ)
          = Real.pi * (((m : ℝ) / (M : ℝ)) * (a j : ℝ)) := by ring
      _ ≤ Real.pi * ((1 / (2 * (A : ℝ))) * (A : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hmM hajA (Nat.cast_nonneg _) (by positivity)) Real.pi_pos.le
      _ = Real.pi / 2 := by field_simp [hAR_pos.ne']
  -- On the minor arc (P, M - P), |g m| < 1 / (20 * σ).
  have hg_minor : ∀ m ∈ Finset.Ioo P (M - P), g m > -(1 / (20 * σ)) := by
    intro m hm
    rcases Finset.mem_Ioo.mp hm with ⟨hm1, hm2⟩
    have hm_gt : 1 / (2 * (A : ℝ)) < (m : ℝ) / (M : ℝ) := by
      have hPm : (P : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show P + 1 ≤ m by omega)
      have hlt : (M : ℝ) / (2 * (A : ℝ)) < (m : ℝ) := (Nat.lt_floor_add_one _).trans_le hPm
      rw [div_lt_div_iff₀ (by positivity) hMR_pos]
      have := (div_lt_iff₀ (show 0 < 2 * (A : ℝ) by positivity)).mp hlt
      linarith
    have hm_lt : (m : ℝ) / (M : ℝ) < 1 - 1 / (2 * (A : ℝ)) := by
      have hPm : (P : ℝ) + 1 ≤ ((M - m : ℕ) : ℝ) := by
        exact_mod_cast (show P + 1 ≤ M - m by omega)
      have hlt : (M : ℝ) / (2 * (A : ℝ)) < ((M - m : ℕ) : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le hPm
      rw [Nat.cast_sub (by omega : m ≤ M)] at hlt
      have hdiv := div_lt_div_of_pos_right hlt hMR_pos
      rw [div_right_comm, sub_div, div_self hMR_pos.ne'] at hdiv
      linarith
    let θ : ℝ := min ((m : ℝ) / (M : ℝ)) (1 - (m : ℝ) / (M : ℝ))
    have hθ_mem : θ ∈ Set.Ioc (1 / (2 * (A : ℝ))) (1 / 2) := by
      refine ⟨lt_min hm_gt (by linarith), ?_⟩
      rcases le_or_gt ((m : ℝ) / (M : ℝ)) (1 / 2) with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    have hdist_eq : ∀ j : ℕ,
        nearestIntDist ((m : ℝ) / (M : ℝ) * (a j : ℝ)) = nearestIntDist (θ * (a j : ℝ)) := by
      intro j
      dsimp [θ]
      by_cases h : (m : ℝ) / (M : ℝ) ≤ 1 - (m : ℝ) / (M : ℝ)
      · rw [min_eq_left h]
      · rw [min_eq_right (le_of_not_ge h)]
        have hrew : (1 - (m : ℝ) / (M : ℝ)) * (a j : ℝ) =
            -((m : ℝ) / (M : ℝ) * (a j : ℝ)) + ((a j : ℤ) : ℝ) := by push_cast; ring
        rw [hrew, nearestIntDist_add_int, nearestIntDist_neg]
    have habs : |g m| < 1 / (20 * σ) := by
      dsimp [g]
      rw [abs_mul, Finset.abs_prod]
      have hcz : |Real.cos (Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ))| ≤ 1 := Real.abs_cos_le_one _
      have hprod : ∏ j ∈ Finset.range n,
          |Real.cos (Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ))| ≤
          Real.exp (-4 * ∑ j ∈ Finset.range n, nearestIntDist (θ * (a j : ℝ)) ^ 2) := by
        calc
          ∏ j ∈ Finset.range n, |Real.cos (Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ))|
              ≤ ∏ j ∈ Finset.range n,
                  Real.exp (-4 * nearestIntDist (θ * (a j : ℝ)) ^ 2) := by
              refine finset_prod_le_real _ _ _ (fun _ _ => abs_nonneg _) fun j _ => ?_
              have harg : Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ) =
                  Real.pi * ((m : ℝ) / (M : ℝ) * (a j : ℝ)) := by ring
              rw [harg, ← hdist_eq j]
              exact abs_cos_pi_mul_le_exp _
          _ = Real.exp (-4 * ∑ j ∈ Finset.range n, nearestIntDist (θ * (a j : ℝ)) ^ 2) := by
              rw [← Real.exp_sum, Finset.mul_sum]
      have hexp_lt : Real.exp (-4 * ∑ j ∈ Finset.range n, nearestIntDist (θ * (a j : ℝ)) ^ 2) <
          1 / (20 * σ) := by
        have hlog := hminor θ hθ_mem
        have h1 : -4 * ∑ j ∈ Finset.range n, nearestIntDist (θ * (a j : ℝ)) ^ 2 <
            Real.log (1 / (20 * σ)) := by
          rw [one_div, Real.log_inv]
          linarith
        calc
          Real.exp (-4 * ∑ j ∈ Finset.range n, nearestIntDist (θ * (a j : ℝ)) ^ 2)
              < Real.exp (Real.log (1 / (20 * σ))) := Real.exp_lt_exp.mpr h1
          _ = 1 / (20 * σ) := Real.exp_log (by positivity)
      have hprod_nn : 0 ≤ ∏ j ∈ Finset.range n,
          |Real.cos (Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ))| :=
        Finset.prod_nonneg fun _ _ => abs_nonneg _
      calc
        |Real.cos (Real.pi * (m : ℝ) * (z : ℝ) / (M : ℝ))| *
            ∏ j ∈ Finset.range n, |Real.cos (Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ))|
            ≤ 1 * ∏ j ∈ Finset.range n,
                |Real.cos (Real.pi * (m : ℝ) * (a j : ℝ) / (M : ℝ))| :=
            mul_le_mul_of_nonneg_right hcz hprod_nn
        _ ≤ Real.exp (-4 * ∑ j ∈ Finset.range n, nearestIntDist (θ * (a j : ℝ)) ^ 2) := by
            simpa using hprod
        _ < 1 / (20 * σ) := hexp_lt
    linarith [(abs_lt.mp habs).1]
  -- Combine: 1 + ∑_{m ∈ Icc 1 (M - 1)} g m > 0.
  have hsum_pos : 0 < 1 + ∑ m ∈ Finset.Icc 1 (M - 1), g m := by
    let maj : Finset ℕ := Finset.Icc 1 K ∪ Finset.Icc (M - K) (M - 1)
    let minArc : Finset ℕ := Finset.Ioo P (M - P)
    let col : Finset ℕ := (Finset.Icc 1 (M - 1) \ maj) \ minArc
    have hmaj_sub : maj ⊆ Finset.Icc 1 (M - 1) := by
      intro m hm
      rcases Finset.mem_union.mp hm with h1 | h2
      · have := Finset.mem_Icc.mp h1; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have := Finset.mem_Icc.mp h2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hmaj_disj : Disjoint (Finset.Icc 1 K) (Finset.Icc (M - K) (M - 1)) := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
    have hmaj_lb : (2 * (K : ℝ)) / 6 ≤ ∑ m ∈ maj, g m := by
      rw [Finset.sum_union hmaj_disj]
      have h1 : (K : ℝ) / 6 ≤ ∑ m ∈ Finset.Icc 1 K, g m := by
        calc
          (K : ℝ) / 6 = ∑ _m ∈ Finset.Icc 1 K, (1 / 6 : ℝ) := by simp; ring
          _ ≤ ∑ m ∈ Finset.Icc 1 K, g m := Finset.sum_le_sum fun m hm => hg_core m hm
      have h2 : (K : ℝ) / 6 ≤ ∑ m ∈ Finset.Icc (M - K) (M - 1), g m := by
        calc
          (K : ℝ) / 6 = ∑ _m ∈ Finset.Icc (M - K) (M - 1), (1 / 6 : ℝ) := by
              have hcard : (Finset.Icc (M - K) (M - 1)).card = K := by simp; omega
              simp [hcard]; ring
          _ ≤ ∑ m ∈ Finset.Icc (M - K) (M - 1), g m := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hm_all : m ∈ Finset.Icc 1 (M - 1) := by
                have := Finset.mem_Icc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              have href : M - m ∈ Finset.Icc 1 K := by
                have := Finset.mem_Icc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              have heq := hg_refl m hm_all
              linarith [hg_core (M - m) href]
      linarith
    have hcol_nn : 0 ≤ ∑ m ∈ col, g m := by
      refine Finset.sum_nonneg fun m hm => ?_
      have hm1 := Finset.mem_sdiff.mp hm
      have hm2 := Finset.mem_sdiff.mp hm1.1
      have hI := Finset.mem_Icc.mp hm2.1
      have hnotmin : ¬ (P < m ∧ m < M - P) := by simpa [minArc, Finset.mem_Ioo] using hm1.2
      by_cases hmP : m ≤ P
      · exact hg_pos_collar m (Finset.mem_Icc.mpr ⟨hI.1, hmP⟩)
      · have hmMP : M - P ≤ m := by omega
        rw [← hg_refl m hm2.1]
        exact hg_pos_collar (M - m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hmin_sub : minArc ⊆ Finset.Icc 1 (M - 1) \ maj := by
      intro m hm
      have hI := Finset.mem_Ioo.mp hm
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun hmaj => ?_⟩
      rcases Finset.mem_union.mp hmaj with h1 | h2
      · have := Finset.mem_Icc.mp h1; omega
      · have := Finset.mem_Icc.mp h2; omega
    have hmin_lb : -((M : ℝ) / (20 * σ)) ≤ ∑ m ∈ minArc, g m := by
      have hcard : (minArc.card : ℝ) ≤ (M : ℝ) := by
        have hsub : minArc ⊆ Finset.range M := fun m hm =>
          Finset.mem_range.mpr (by have := Finset.mem_Ioo.mp hm; omega)
        exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range M)
      calc
        -((M : ℝ) / (20 * σ)) = -((M : ℝ) * (1 / (20 * σ))) := by ring
        _ ≤ -((minArc.card : ℝ) * (1 / (20 * σ))) :=
            neg_le_neg (mul_le_mul_of_nonneg_right hcard (by positivity))
        _ = ∑ _m ∈ minArc, -(1 / (20 * σ)) := by simp
        _ ≤ ∑ m ∈ minArc, g m := Finset.sum_le_sum fun m hm => (hg_minor m hm).le
    have hdecomp : ∑ m ∈ Finset.Icc 1 (M - 1), g m =
        (∑ m ∈ maj, g m) + (∑ m ∈ minArc, g m) + (∑ m ∈ col, g m) := by
      have h1 : ∑ m ∈ Finset.Icc 1 (M - 1), g m =
          ∑ m ∈ Finset.Icc 1 (M - 1) \ maj, g m + ∑ m ∈ maj, g m :=
        (Finset.sum_sdiff hmaj_sub).symm
      have h2 : ∑ m ∈ Finset.Icc 1 (M - 1) \ maj, g m =
          ∑ m ∈ col, g m + ∑ m ∈ minArc, g m :=
        (Finset.sum_sdiff hmin_sub).symm
      linarith
    have hmaj1 : (M : ℝ) / (20 * σ) < 1 + (2 * (K : ℝ)) / 6 := by
      have hK_gt : (M : ℝ) / (Real.pi * σ) - 1 < (K : ℝ) := by
        have := Nat.lt_floor_add_one ((M : ℝ) / (Real.pi * σ))
        linarith
      have h1 : (M : ℝ) / (3 * Real.pi * σ) + 2 / 3 < 1 + (2 * (K : ℝ)) / 6 := by
        have hdiv : (M : ℝ) / (3 * Real.pi * σ) = ((M : ℝ) / (Real.pi * σ)) / 3 := by ring
        linarith
      have hpi_lt : 3 * Real.pi < 20 := by linarith [Real.pi_le_four]
      have h2 : (M : ℝ) / (20 * σ) ≤ (M : ℝ) / (3 * Real.pi * σ) :=
        div_le_div_of_nonneg_left hMR_pos.le (by positivity) (by nlinarith)
      linarith
    linarith
  -- Deduce r > 0, so z ∈ signedSums a n, hence minSignedSum a n = S % 2.
  let signFinset : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun _ : Fin n => ({-1, 1} : Finset ℤ)
  let r : ℕ := (signFinset.filter (fun ε => ∑ i : Fin n, ε i * (a i : ℤ) = z)).card
  have hr_pos : 0 < (r : ℝ) := by
    have hprod_pos : 0 < (M : ℝ) * (r : ℝ) := by
      change (M : ℝ) * (r : ℝ) = (2 : ℝ) ^ n * (1 + ∑ m ∈ Finset.Icc 1 (M - 1), g m) at hfour
      rw [hfour]
      exact mul_pos (by positivity) hsum_pos
    exact pos_of_mul_pos_right hprod_pos hMR_pos.le
  have hne : (signFinset.filter (fun ε => ∑ i : Fin n, ε i * (a i : ℤ) = z)).Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp hr_pos)
  rcases hne with ⟨ε, hε⟩
  rcases Finset.mem_filter.mp hε with ⟨hεs, hεsum⟩
  have hεsv : IsSignVec ε := by simpa [signFinset, Fintype.mem_piFinset, IsSignVec] using hεs
  exact minSignedSum_eq_mod_two_of_mem_signedSums a n ⟨ε, hεsv, hεsum⟩

/-! ### Section 6: Unconditional resolution of the prime sequence `Nat.nth Nat.Prime` -/

private lemma nth_prime_small :
    Nat.nth Nat.Prime 0 = 2 ∧
      Nat.nth Nat.Prime 1 = 3 ∧
      Nat.nth Nat.Prime 2 = 5 ∧
      Nat.nth Nat.Prime 3 = 7 ∧
      Nat.nth Nat.Prime 4 = 11 ∧
      Nat.nth Nat.Prime 5 = 13 := by
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hp : ∀ k v : ℕ, Nat.Prime v →
      (∀ m < v, Nat.Prime m → m ∈ (Finset.range k).image (Nat.nth Nat.Prime)) →
      (∀ i < k, Nat.nth Nat.Prime i < v) →
      Nat.nth Nat.Prime k = v := by
    intro k v hv hcov hlt
    apply le_antisymm
    · -- Count primes < v + 1 is at least k + 1, or use nth_le_of_lt_count / strictMono.
      by_contra hgt
      push Not at hgt
      let j : ℕ := Nat.count Nat.Prime v
      have hjv : Nat.nth Nat.Prime j = v := Nat.nth_count hv
      have hlt_nth : Nat.nth Nat.Prime j < Nat.nth Nat.Prime k := by rwa [hjv]
      have hjk : j < k := (Nat.nth_strictMono hinf).lt_iff_lt.mp hlt_nth
      have hvlt : Nat.nth Nat.Prime j < v := hlt j hjk
      rw [hjv] at hvlt
      exact (lt_irrefl v) hvlt
    · by_contra hlt_v
      push Not at hlt_v
      have hpk : Nat.Prime (Nat.nth Nat.Prime k) := Nat.nth_mem_of_infinite hinf k
      rcases Finset.mem_image.mp (hcov _ hlt_v hpk) with ⟨i, hi, heq⟩
      have hik : i = k := (Nat.nth_strictMono hinf).injective heq
      exact (Nat.ne_of_lt (Finset.mem_range.mp hi)) hik
  have h0 : Nat.nth Nat.Prime 0 = 2 := by
    refine hp 0 2 Nat.prime_two (fun m hm hpm => absurd hpm.two_le (by omega)) (by simp)
  have h1 : Nat.nth Nat.Prime 1 = 3 := by
    refine hp 1 3 Nat.prime_three (fun m hm hpm => ?_) (fun i hi => by
      have : i = 0 := by omega
      subst this; omega)
    have : m = 2 := by have := hpm.two_le; omega
    subst this
    exact Finset.mem_image.mpr ⟨0, by simp, h0⟩
  have h2 : Nat.nth Nat.Prime 2 = 5 := by
    refine hp 2 5 (by norm_num) (fun m hm hpm => ?_) (fun i hi => by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> omega)
    have hne4 : m ≠ 4 := fun h => by subst h; norm_num at hpm
    rcases (show m = 2 ∨ m = 3 by have := hpm.two_le; omega) with rfl | rfl
    · exact Finset.mem_image.mpr ⟨0, by simp, h0⟩
    · exact Finset.mem_image.mpr ⟨1, by simp, h1⟩
  have h3 : Nat.nth Nat.Prime 3 = 7 := by
    refine hp 3 7 (by norm_num) (fun m hm hpm => ?_) (fun i hi => by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> omega)
    have hne4 : m ≠ 4 := fun h => by subst h; norm_num at hpm
    have hne6 : m ≠ 6 := fun h => by subst h; norm_num at hpm
    rcases (show m = 2 ∨ m = 3 ∨ m = 5 by have := hpm.two_le; omega) with rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨0, by simp, h0⟩
    · exact Finset.mem_image.mpr ⟨1, by simp, h1⟩
    · exact Finset.mem_image.mpr ⟨2, by simp, h2⟩
  have h4 : Nat.nth Nat.Prime 4 = 11 := by
    refine hp 4 11 (by norm_num) (fun m hm hpm => ?_) (fun i hi => by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> omega)
    have hne4 : m ≠ 4 := fun h => by subst h; norm_num at hpm
    have hne6 : m ≠ 6 := fun h => by subst h; norm_num at hpm
    have hne8 : m ≠ 8 := fun h => by subst h; norm_num at hpm
    have hne9 : m ≠ 9 := fun h => by subst h; norm_num at hpm
    have hne10 : m ≠ 10 := fun h => by subst h; norm_num at hpm
    rcases (show m = 2 ∨ m = 3 ∨ m = 5 ∨ m = 7 by have := hpm.two_le; omega) with
      rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨0, by simp, h0⟩
    · exact Finset.mem_image.mpr ⟨1, by simp, h1⟩
    · exact Finset.mem_image.mpr ⟨2, by simp, h2⟩
    · exact Finset.mem_image.mpr ⟨3, by simp, h3⟩
  have h5 : Nat.nth Nat.Prime 5 = 13 := by
    refine hp 5 13 (by norm_num) (fun m hm hpm => ?_) (fun i hi => by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> omega)
    have hne4 : m ≠ 4 := fun h => by subst h; norm_num at hpm
    have hne6 : m ≠ 6 := fun h => by subst h; norm_num at hpm
    have hne8 : m ≠ 8 := fun h => by subst h; norm_num at hpm
    have hne9 : m ≠ 9 := fun h => by subst h; norm_num at hpm
    have hne10 : m ≠ 10 := fun h => by subst h; norm_num at hpm
    have hne12 : m ≠ 12 := fun h => by subst h; norm_num at hpm
    rcases (show m = 2 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 11 by have := hpm.two_le; omega) with
      rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨0, by simp, h0⟩
    · exact Finset.mem_image.mpr ⟨1, by simp, h1⟩
    · exact Finset.mem_image.mpr ⟨2, by simp, h2⟩
    · exact Finset.mem_image.mpr ⟨3, by simp, h3⟩
    · exact Finset.mem_image.mpr ⟨4, by simp, h4⟩
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private lemma nth_prime_succ_le_two_mul (k : ℕ) :
    Nat.nth Nat.Prime (k + 1) ≤ 2 * Nat.nth Nat.Prime k := by
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hpk : Nat.Prime (Nat.nth Nat.Prime k) := Nat.nth_mem_of_infinite hinf k
  rcases Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime k) hpk.ne_zero with
    ⟨q, hq, hgt, hle⟩
  let j : ℕ := Nat.count Nat.Prime q
  have hjq : Nat.nth Nat.Prime j = q := Nat.nth_count hq
  have hkj : k < j := (Nat.nth_strictMono hinf).lt_iff_lt.mp (hjq.symm ▸ hgt)
  have hle_nth : Nat.nth Nat.Prime (k + 1) ≤ Nat.nth Nat.Prime j :=
    (Nat.nth_strictMono hinf).monotone (by omega)
  omega

/-- Richert central subset-sum interval `[7, S_n - 7]` and sharp `minSignedSum` for primes. -/
private lemma prime_richert_and_balance :
    let p : ℕ → ℕ := Nat.nth Nat.Prime
    minSignedSum p 1 = 2 ∧
      (∀ n : ℕ, ∀ u ∈ Finset.Icc 7 ((∑ i ∈ Finset.range n, p i) - 7), u ∈ subsetSums p n) ∧
      (∀ n : ℕ, 2 ≤ n → minSignedSum p n = (∑ i ∈ Finset.range n, p i) % 2) := by
  rcases nth_prime_small with ⟨h0, h1, h2, h3, h4, h5⟩
  let p : ℕ → ℕ := Nat.nth Nat.Prime
  have hM1 : minSignedSum p 1 = 2 := by
    apply le_antisymm
    · have hmem : (2 : ℤ) ∈ signedSums p 1 :=
        ⟨fun _ => 1, isSignVec_ones 1, by simp [p, h0]⟩
      simpa using minSignedSum_le_of_mem p 1 hmem
    · rw [le_minSignedSum_iff]
      rintro _ ⟨ε, hε, rfl⟩
      simp only [Fin.sum_univ_one, Fin.val_zero, p, h0]
      rcases hε 0 with h | h <;> simp [h]
  have hmem_sub : ∀ (n : ℕ) (I : Finset ℕ), (∀ i ∈ I, i < n) →
      (∑ i ∈ I, p i) ∈ subsetSums p n := fun n I hI =>
    Finset.mem_image.mpr ⟨I, Finset.mem_powerset.mpr fun i hi => Finset.mem_range.mpr (hI i hi),
      rfl⟩
  have hS4 : ∑ i ∈ Finset.range 4, p i = 17 := by
    simp [Finset.sum_range_succ, p, h0, h1, h2, h3]
  have hS5 : ∑ i ∈ Finset.range 5, p i = 28 := by
    rw [Finset.sum_range_succ, hS4]; simp [p, h4]
  have hcore4 : ∀ u ∈ Finset.Icc 7 10, u ∈ subsetSums p 4 := by
    intro u hu
    rcases Finset.mem_Icc.mp hu with ⟨hlo, hhi⟩
    rcases (show u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 by omega) with rfl | rfl | rfl | rfl
    · simpa [p, h3] using hmem_sub 4 {3} (by simp)
    · simpa [p, h1, h2] using hmem_sub 4 {1, 2} (by simp)
    · simpa [p, h0, h3] using hmem_sub 4 {0, 3} (by simp)
    · simpa [p, h1, h3] using hmem_sub 4 {1, 3} (by simp)
  have hcore5 : ∀ u ∈ Finset.Icc 7 21, u ∈ subsetSums p 5 := by
    have hlow : ∀ u ∈ Finset.Icc 7 14, u ∈ subsetSums p 5 := by
      intro u hu
      rcases Finset.mem_Icc.mp hu with ⟨hlo, hhi⟩
      by_cases h10 : u ≤ 10
      · rw [subsetSums_succ]
        exact Finset.mem_union_left _ (hcore4 u (Finset.mem_Icc.mpr ⟨hlo, h10⟩))
      · rcases (show u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 by omega) with rfl | rfl | rfl | rfl
        · simpa [p, h4] using hmem_sub 5 {4} (by simp)
        · simpa [p, h2, h3] using hmem_sub 5 {2, 3} (by simp)
        · simpa [p, h0, h4] using hmem_sub 5 {0, 4} (by simp)
        · simpa [p, h1, h4] using hmem_sub 5 {1, 4} (by simp)
    intro u hu
    rcases Finset.mem_Icc.mp hu with ⟨hlo, hhi⟩
    by_cases h14 : u ≤ 14
    · exact hlow u (Finset.mem_Icc.mpr ⟨hlo, h14⟩)
    · have hsym := subsetSums_symm p 5 (hlow (28 - u) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      rw [hS5, show 28 - (28 - u) = u by omega] at hsym
      exact hsym
  have hgap_pn : ∀ n ≥ 5, p n + 14 ≤ (∑ i ∈ Finset.range n, p i) + 1 := by
    intro n hn
    induction hn with
    | refl => rw [hS5]; simp [p, h5]
    | @step k hk ih =>
        rw [Finset.sum_range_succ]
        have hbert : p (k + 1) ≤ 2 * p k := nth_prime_succ_le_two_mul k
        have hk5 : 11 ≤ p k := by
          have hmono : p 5 ≤ p k := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hk
          rw [show p 5 = 13 from h5] at hmono; omega
        linarith
  have hcore_ge5 : ∀ n ≥ 5,
      ∀ u ∈ Finset.Icc 7 ((∑ i ∈ Finset.range n, p i) - 7), u ∈ subsetSums p n := by
    intro n hn
    induction hn with
    | refl => rw [hS5]; exact hcore5
    | @step k hk ih => exact core_interval_step ih (hgap_pn k hk)
  have hcore_all : ∀ n : ℕ,
      ∀ u ∈ Finset.Icc 7 ((∑ i ∈ Finset.range n, p i) - 7), u ∈ subsetSums p n := by
    intro n
    by_cases h5n : 5 ≤ n
    · exact hcore_ge5 n h5n
    · rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl
      · simp
      · simp [p, h0]
      · simp [Finset.sum_range_succ, p, h0, h1]
      · simp [Finset.sum_range_succ, p, h0, h1, h2]
      · rw [hS4]; exact hcore4
  have hbal : ∀ n : ℕ, 2 ≤ n → minSignedSum p n = (∑ i ∈ Finset.range n, p i) % 2 := by
    intro n hn
    by_cases h4n : 4 ≤ n
    · apply minSignedSum_eq_mod_two_of_half_mem
      have hSge : 17 ≤ ∑ i ∈ Finset.range n, p i := by
        rw [← hS4]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono h4n)
      exact hcore_all n _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
      · apply minSignedSum_eq_mod_two_of_half_mem
        have hsum : (∑ i ∈ Finset.range 2, p i) / 2 = 2 := by
          simp [Finset.sum_range_succ, p, h0, h1]
        rw [hsum]
        simpa [p, h0] using hmem_sub 2 {0} (by simp)
      · apply minSignedSum_eq_mod_two_of_half_mem
        have hsum : (∑ i ∈ Finset.range 3, p i) / 2 = 5 := by
          simp [Finset.sum_range_succ, p, h0, h1, h2]
        rw [hsum]
        simpa [p, h2] using hmem_sub 3 {2} (by simp)
  exact ⟨hM1, hcore_all, hbal⟩

/-- Chebyshev-Erdos divergence of the number of primes in `(m, 2m]` as `m → ∞`. -/
private lemma bertrand_prime_count_tendsto :
    Filter.Tendsto
      (fun m : ℕ => ((Finset.Ioc m (2 * m)).filter Nat.Prime).card)
      Filter.atTop Filter.atTop := by
  -- Factor `m.centralBinom = ∏_{q ≤ 2m prime} q^{v_q}` and bound `q ≤ m` as in Bertrand's proof.
  have hcb_bound : ∀ m : ℕ, 4 ≤ m →
      4 ^ m ≤ m * (2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) *
        (2 * m) ^ ((Finset.Ioc m (2 * m)).filter Nat.Prime).card := by
    intro m hm
    have h4 : 4 ^ m ≤ m * m.centralBinom := (Nat.four_pow_lt_mul_centralBinom m hm).le
    have hcb_pos : m.centralBinom ≠ 0 := (Nat.centralBinom_pos m).ne'
    -- Use `Nat.ordProj_mul_ordCompl_eq_self` via `Nat.prod_factorization_pow_eq_self`.
    have hfac_eq : ∏ q ∈ (Finset.Icc 1 (2 * m)).filter Nat.Prime,
        q ^ (m.centralBinom.factorization q) = m.centralBinom := by
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hcb_pos]
      symm
      refine Finset.prod_subset (fun q hq => ?_) (fun q _ hq => ?_)
      · have hqpf : q ∈ m.centralBinom.primeFactors := by
          rwa [← Nat.support_factorization]
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqpf
        have hdvd_cb : q ∣ m.centralBinom := Nat.dvd_of_mem_primeFactors hqpf
        have hcb_dvd : m.centralBinom ∣ (2 * m).factorial := by
          unfold Nat.centralBinom
          refine ⟨m.factorial * (2 * m - m).factorial, ?_⟩
          rw [← mul_assoc]
          exact (Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)).symm
        have hdvd_fac : ∀ t : ℕ, q ∣ t.factorial → q ≤ t := fun t => by
          induction t with
          | zero => intro hd; exact absurd (Nat.eq_one_of_dvd_one hd) hqp.ne_one
          | succ t iht =>
              rw [Nat.factorial_succ]
              intro hd
              rcases hqp.dvd_mul.mp hd with h1 | h2
              · exact Nat.le_of_dvd (Nat.succ_pos t) h1
              · exact (iht h2).trans (Nat.le_succ t)
        have hle : q ≤ 2 * m := hdvd_fac (2 * m) (dvd_trans hdvd_cb hcb_dvd)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.pos, hle⟩, hqp⟩
      · have h0 : m.centralBinom.factorization q = 0 := by
          by_contra hne
          exact hq (Finsupp.mem_support_iff.mpr hne)
        simp [h0]
    have hpow_le : ∀ q : ℕ, q.Prime → q ^ (m.centralBinom.factorization q) ≤ 2 * m :=
      fun q hq => by
        unfold Nat.centralBinom
        exact Nat.pow_le_of_le_log (by omega : 2 * m ≠ 0) Nat.factorization_choose_le_log
    have hvanish : ∀ q : ℕ, q.Prime → 2 * m / 3 < q → q ≤ m →
        m.centralBinom.factorization q = 0 := by
      intro q hq hlo hhi
      exact Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) hhi
        (by omega)
    have hbig_one : ∀ q : ℕ, q.Prime → Nat.sqrt (2 * m) < q →
        m.centralBinom.factorization q ≤ 1 := by
      intro q hq hgt
      have hsq : 2 * m < q ^ 2 := by
        have h1 := Nat.lt_succ_sqrt (2 * m)
        nlinarith
      exact Nat.factorization_choose_le_one hsq
    let s1 : Finset ℕ := (Finset.Icc 1 (Nat.sqrt (2 * m))).filter Nat.Prime
    let s2 : Finset ℕ := (Finset.Ioc (Nat.sqrt (2 * m)) (2 * m / 3)).filter Nat.Prime
    let s3 : Finset ℕ := (Finset.Ioc m (2 * m)).filter Nat.Prime
    have hcb_le : m.centralBinom ≤
        (∏ q ∈ s1, q ^ m.centralBinom.factorization q) *
          (∏ q ∈ s2, q ^ m.centralBinom.factorization q) *
          (∏ q ∈ s3, q ^ m.centralBinom.factorization q) := by
      conv_lhs => rw [← hfac_eq]
      have hd12 : Disjoint s1 s2 := by
        rw [Finset.disjoint_left]; intro q h1 h2
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
      have hd123 : Disjoint (s1 ∪ s2) s3 := by
        rw [Finset.disjoint_left]; intro q h12 h3
        have h3' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h3).1).1
        rcases Finset.mem_union.mp h12 with h1 | h2
        · have h1' := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
          have hsq : Nat.sqrt (2 * m) ≤ m :=
            le_of_not_gt fun hgt => by have := Nat.sqrt_le (2 * m); nlinarith
          omega
        · have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).2; omega
      rw [← Finset.prod_union hd12, ← Finset.prod_union hd123]
      have heq_prod :
          (∏ q ∈ (s1 ∪ s2) ∪ s3, q ^ (m.centralBinom.factorization q)) =
            ∏ q ∈ (Finset.Icc 1 (2 * m)).filter Nat.Prime,
              q ^ (m.centralBinom.factorization q) :=
        Finset.prod_subset (fun q hq => ?_) (fun q hall hnot => ?_)
      · exact le_of_eq heq_prod.symm
      · rcases Finset.mem_union.mp hq with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · rcases Finset.mem_filter.mp h1 with ⟨hI, hp⟩
            have h1' := Finset.mem_Icc.mp hI
            have hle : Nat.sqrt (2 * m) ≤ 2 * m := Nat.sqrt_le_self (2 * m)
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1'.1, by omega⟩, hp⟩
          · rcases Finset.mem_filter.mp h2 with ⟨hI, hp⟩
            have h2' := Finset.mem_Ioc.mp hI
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hp⟩
        · rcases Finset.mem_filter.mp h3 with ⟨hI, hp⟩
          have h3' := Finset.mem_Ioc.mp hI
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h3'.2⟩, hp⟩
      · rcases Finset.mem_filter.mp hall with ⟨hI, hp⟩
        rcases Finset.mem_Icc.mp hI with ⟨hlo, hhi⟩
        have hn1 : Nat.sqrt (2 * m) < q := by
          by_contra hle
          exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, by omega⟩, hp⟩)))
        have hn2 : 2 * m / 3 < q := by
          by_contra hle
          exact hnot (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hn1, by omega⟩, hp⟩)))
        have hn3 : q ≤ m := by
          by_contra hgt
          exact hnot (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hhi⟩, hp⟩))
        rw [hvanish q hp hn2 hn3, pow_zero]
    have hp1 : ∏ q ∈ s1, q ^ m.centralBinom.factorization q ≤ (2 * m) ^ Nat.sqrt (2 * m) := by
      calc
        ∏ q ∈ s1, q ^ m.centralBinom.factorization q
            ≤ ∏ _q ∈ s1, (2 * m) :=
            finset_prod_le_nat _ _ _ fun q hq => hpow_le q (Finset.mem_filter.mp hq).2
        _ = (2 * m) ^ s1.card := by simp
        _ ≤ (2 * m) ^ Nat.sqrt (2 * m) := by
            refine Nat.pow_le_pow_right (by omega) ?_
            exact (Finset.card_filter_le _ _).trans (by simp)
    have hp2 : ∏ q ∈ s2, q ^ m.centralBinom.factorization q ≤ 4 ^ (2 * m / 3) := by
      calc
        ∏ q ∈ s2, q ^ m.centralBinom.factorization q
            ≤ ∏ q ∈ s2, q := by
            refine finset_prod_le_nat _ _ _ fun q hq => ?_
            rcases Finset.mem_filter.mp hq with ⟨hI, hp⟩
            have hle1 := hbig_one q hp (Finset.mem_Ioc.mp hI).1
            calc
              q ^ m.centralBinom.factorization q ≤ q ^ 1 := Nat.pow_le_pow_right hp.pos hle1
              _ = q := pow_one q
        _ ≤ primorial (2 * m / 3) := by
            unfold primorial
            refine finset_prod_subset_nat _ _ _ (fun q hq => ?_)
              (fun q hq _ => (Finset.mem_filter.mp hq).2.one_lt.le)
            rcases Finset.mem_filter.mp hq with ⟨hI, hp⟩
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by have := (Finset.mem_Ioc.mp hI).2; omega), hp⟩
        _ ≤ 4 ^ (2 * m / 3) := primorial_le_four_pow (2 * m / 3)
    have hp3 : ∏ q ∈ s3, q ^ m.centralBinom.factorization q ≤ (2 * m) ^ s3.card := by
      calc
        ∏ q ∈ s3, q ^ m.centralBinom.factorization q
            ≤ ∏ _q ∈ s3, (2 * m) :=
            finset_prod_le_nat _ _ _ fun q hq => hpow_le q (Finset.mem_filter.mp hq).2
        _ = (2 * m) ^ s3.card := by simp
    calc
      4 ^ m ≤ m * m.centralBinom := h4
      _ ≤ m * ((2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) * (2 * m) ^ s3.card) :=
          Nat.mul_le_mul_left m (hcb_le.trans
            (Nat.mul_le_mul (Nat.mul_le_mul hp1 hp2) hp3))
      _ = m * (2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) * (2 * m) ^ s3.card := by ring
  -- Take real logs to force `s3.card → ∞`.
  rw [Filter.tendsto_atTop_atTop]
  intro K
  -- Use `Bertrand.real_main_inequality` style: for large `m`, `(2m)^(sqrt(2m) + K + 1) < 4^(m/3)`.
  -- Sublinear bound `(√(2m) + K + 1) log(2m) ≤ (m / 6) log 4` via `log x ≤ 4 x^(1/4)`.
  have hlim : Filter.Tendsto
      (fun m : ℕ => ((m : ℝ) / 3) * Real.log 4 -
        (Real.sqrt (2 * (m : ℝ)) + (K : ℝ) + 1) * Real.log (2 * (m : ℝ)))
      Filter.atTop Filter.atTop := by
    have hsub : ∀ᶠ m : ℕ in Filter.atTop,
        (Real.sqrt (2 * (m : ℝ)) + (K : ℝ) + 1) * Real.log (2 * (m : ℝ)) ≤
          ((m : ℝ) / 6) * Real.log 4 := by
      have h1 : Filter.Tendsto (fun m : ℕ => 32 * (m : ℝ) ^ (-(1 / 4 : ℝ)))
          Filter.atTop (nhds 0) := by
        have hpos_rpow : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ (1 / 4 : ℝ))
            Filter.atTop Filter.atTop := by
          rw [Filter.tendsto_atTop_atTop]
          intro b
          let B : ℝ := max b 0
          refine ⟨⌈B ^ 4⌉₊ + 1, fun m hm => ?_⟩
          have hBm : B ^ 4 ≤ (m : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_succ _) hm))
          have hBnn : 0 ≤ B := le_max_right b 0
          have heq : (B ^ 4) ^ (1 / 4 : ℝ) = B := by
            rw [← Real.rpow_natCast B 4, ← Real.rpow_mul hBnn]; norm_num
          have hrp : B ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← heq]; exact Real.rpow_le_rpow (by positivity) hBm (by norm_num)
          exact (le_max_left b 0).trans hrp
        have hneg : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ (-(1 / 4 : ℝ)))
            Filter.atTop (nhds 0) :=
          hpos_rpow.inv_tendsto_atTop.congr fun m => (Real.rpow_neg (Nat.cast_nonneg m) _).symm
        simpa using hneg.const_mul (32 : ℝ)
      have hlog4_pos : (0 : ℝ) < Real.log 4 / 6 := by
        have : 0 < Real.log 4 := Real.log_pos (by norm_num)
        positivity
      refine ((h1.eventually (gt_mem_nhds hlog4_pos)).and
        (Filter.eventually_ge_atTop ((K + 2) ^ 2))).mono fun m ⟨hsmall, hmK⟩ => ?_
      have hm1N : 4 ≤ m := by
        have : 4 ≤ (K + 2) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul (show 2 ≤ K + 2 by omega) (show 2 ≤ K + 2 by omega)
        exact this.trans hmK
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hK_sqrt : (K : ℝ) + 1 ≤ Real.sqrt (2 * (m : ℝ)) := by
        rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (K : ℝ) + 1 by positivity)]
        refine Real.sqrt_le_sqrt ?_
        have hmr : (((K + 2) ^ 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmK
        push_cast at hmr
        have hsq : ((K : ℝ) + 1) ^ 2 ≤ ((K : ℝ) + 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        linarith [hmr, hsq, hm_pos]
      have hlog_ub : Real.log (2 * (m : ℝ)) ≤ 4 * (2 * (m : ℝ)) ^ (1 / 4 : ℝ) := by
        have h := Real.log_le_rpow_div (show (0 : ℝ) ≤ 2 * (m : ℝ) by positivity)
          (show (0 : ℝ) < 1 / 4 by norm_num)
        linarith
      have h2r1 : Real.sqrt (2 * (m : ℝ)) ≤ 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) hm_pos.le]
        have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 2)
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
      have h2r2 : (2 * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ 2 * (m : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hm_pos.le]
        have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 2)
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
      have hprod : (Real.sqrt (2 * (m : ℝ)) + (K : ℝ) + 1) * Real.log (2 * (m : ℝ)) ≤
          32 * (m : ℝ) ^ (3 / 4 : ℝ) := by
        have hf1 : Real.sqrt (2 * (m : ℝ)) + (K : ℝ) + 1 ≤ 4 * (m : ℝ) ^ (1 / 2 : ℝ) := by
          linarith
        have hf2 : Real.log (2 * (m : ℝ)) ≤ 8 * (m : ℝ) ^ (1 / 4 : ℝ) := by linarith
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        have hlog_nn : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg (by linarith [hm1])
        calc
          (Real.sqrt (2 * (m : ℝ)) + (K : ℝ) + 1) * Real.log (2 * (m : ℝ))
              ≤ (4 * (m : ℝ) ^ (1 / 2 : ℝ)) * (8 * (m : ℝ) ^ (1 / 4 : ℝ)) :=
              mul_le_mul hf1 hf2 hlog_nn (by positivity)
          _ = 32 * ((m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) := by ring
          _ = 32 * (m : ℝ) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_add hm_pos]; norm_num
      have hrhs : 32 * (m : ℝ) ^ (3 / 4 : ℝ) ≤ ((m : ℝ) / 6) * Real.log 4 := by
        have hmul := mul_le_mul_of_nonneg_right hsmall.le hm_pos.le
        have hpow : 32 * (m : ℝ) ^ (-(1 / 4 : ℝ)) * (m : ℝ) = 32 * (m : ℝ) ^ (3 / 4 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add_one hm_pos.ne']; norm_num
        linarith
      exact hprod.trans hrhs
    have hlin : Filter.Tendsto (fun m : ℕ => ((m : ℝ) / 6) * Real.log 4)
        Filter.atTop Filter.atTop := by
      have hc : 0 < Real.log 4 / 6 := by
        have := Real.log_pos (show (1 : ℝ) < 4 by norm_num); positivity
      have heq : (fun m : ℕ => ((m : ℝ) / 6) * Real.log 4) =
          fun m : ℕ => (Real.log 4 / 6) * (m : ℝ) := by ext m; ring
      rw [heq]
      exact Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
    exact Filter.tendsto_atTop_mono' Filter.atTop
      (hsub.mono fun m hm => by linarith) hlin
  rcases Filter.eventually_atTop.mp ((hlim.eventually_gt_atTop 0).and
    (Filter.eventually_ge_atTop 4)) with ⟨M₀, hM₀⟩
  refine ⟨M₀, fun m hm => ?_⟩
  rcases hM₀ m hm with ⟨hlog_pos, hm4⟩
  have hnat := hcb_bound m hm4
  have hreal : (4 : ℝ) ^ m ≤
      (m : ℝ) * (2 * (m : ℝ)) ^ (Nat.sqrt (2 * m)) * (4 : ℝ) ^ (2 * m / 3) *
        (2 * (m : ℝ)) ^ ((Finset.Ioc m (2 * m)).filter Nat.Prime).card := by
    exact_mod_cast hnat
  by_contra hltK
  push Not at hltK
  let c : ℕ := ((Finset.Ioc m (2 * m)).filter Nat.Prime).card
  have hc_le : c ≤ K := by dsimp [c]; omega
  have hlog_ineq : (m : ℝ) * Real.log 4 ≤
      (Real.sqrt (2 * (m : ℝ)) + (K : ℝ) + 1) * Real.log (2 * (m : ℝ)) +
        ((2 * (m : ℝ)) / 3) * Real.log 4 := by
    have h2m1 : (1 : ℝ) < 2 * (m : ℝ) := by
      have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
      linarith
    have hlog := Real.log_le_log (by positivity) hreal
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    have hlm : Real.log (m : ℝ) ≤ Real.log (2 * (m : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    have hsq : (Nat.sqrt (2 * m) : ℝ) ≤ Real.sqrt (2 * (m : ℝ)) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [sq]; exact_mod_cast Nat.sqrt_le (2 * m)
    have hdiv : ((2 * m / 3 : ℕ) : ℝ) ≤ 2 * (m : ℝ) / 3 := by
      have h : 3 * (2 * m / 3) ≤ 2 * m := Nat.mul_div_le (2 * m) 3
      have hr : (3 : ℝ) * ((2 * m / 3 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h
      linarith
    have hcR : (c : ℝ) ≤ (K : ℝ) := by exact_mod_cast hc_le
    have hl2m_pos : 0 < Real.log (2 * (m : ℝ)) := Real.log_pos h2m1
    have hl4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    nlinarith
  linarith

private lemma prime_stepRatio_tendsto_zero :
    Filter.Tendsto (stepRatio (Nat.nth Nat.Prime)) Filter.atTop (nhds 0) ∧
      stepRatioLimsup (Nat.nth Nat.Prime) = (0 : EReal) := by
  let p : ℕ → ℕ := Nat.nth Nat.Prime
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have htend : Filter.Tendsto (stepRatio p) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let K : ℕ := ⌈(4 : ℝ) / ε⌉₊ + 1
    rcases Filter.eventually_atTop.mp
      (bertrand_prime_count_tendsto.eventually_ge_atTop (K + 2)) with ⟨M₀, hM₀⟩
    let N : ℕ := max (2 * M₀ + 4) 4
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (stepRatio_nonneg p n)]
    have hpn_ge : 2 * M₀ + 4 ≤ p n := by
      have h1 : n ≤ p n := (Nat.nth_strictMono hinf).id_le n
      omega
    let m : ℕ := p n / 2
    have hmM₀ : M₀ ≤ m := by dsimp [m]; omega
    have hm2 : 2 ≤ m := by dsimp [m]; omega
    have hcard : K + 2 ≤ ((Finset.Ioc m (2 * m)).filter Nat.Prime).card := hM₀ m hmM₀
    -- Remove `2 * m` (and `p n` if present): every prime `q ∈ Ioo m (p n)` has `q = p i` (`i < n`).
    let Q : Finset ℕ := (Finset.Ioo m (p n)).filter Nat.Prime
    have hQ_card : K ≤ Q.card := by
      have hsub : (Finset.Ioc m (2 * m)).filter Nat.Prime ⊆ insert (p n) Q := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hI, hqp⟩
        rcases Finset.mem_Ioc.mp hI with ⟨h1, h2⟩
        have hle_pn : q ≤ p n := by dsimp [m] at h2; omega
        rcases eq_or_lt_of_le hle_pn with rfl | hlt
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨h1, hlt⟩, hqp⟩)
      have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le (p n) Q)
      omega
    have hsum_lb : K * m ≤ ∑ i ∈ Finset.range n, p i := by
      let idx : ℕ → ℕ := Nat.count Nat.Prime
      have hmap : Q.image idx ⊆ Finset.range n := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨q, hq, rfl⟩
        rcases Finset.mem_filter.mp hq with ⟨hI, hqp⟩
        have hlt : q < p n := (Finset.mem_Ioo.mp hI).2
        have hnth : p (idx q) = q := Nat.nth_count hqp
        have hlt' : p (idx q) < p n := by rwa [hnth]
        exact Finset.mem_range.mpr ((Nat.nth_strictMono hinf).lt_iff_lt.mp hlt')
      have hinj : Set.InjOn idx (↑Q : Set ℕ) := by
        intro q₁ hq₁ q₂ hq₂ heq
        have hp₁ : q₁.Prime := (Finset.mem_filter.mp hq₁).2
        have hp₂ : q₂.Prime := (Finset.mem_filter.mp hq₂).2
        have h1 : p (idx q₁) = q₁ := Nat.nth_count hp₁
        have h2 : p (idx q₂) = q₂ := Nat.nth_count hp₂
        rw [← h1, ← h2, heq]
      calc
        K * m ≤ Q.card * m := Nat.mul_le_mul_right m hQ_card
        _ = ∑ _q ∈ Q, m := by simp
        _ ≤ ∑ q ∈ Q, q := Finset.sum_le_sum fun q hq =>
            (Finset.mem_Ioo.mp (Finset.mem_filter.mp hq).1).1.le
        _ = ∑ i ∈ Q.image idx, p i := by
            rw [Finset.sum_image hinj]
            exact Finset.sum_congr rfl fun q hq => (Nat.nth_count (Finset.mem_filter.mp hq).2).symm
        _ ≤ ∑ i ∈ Finset.range n, p i := Finset.sum_le_sum_of_subset hmap
    have hpn_le : p n ≤ 3 * m := by dsimp [m]; omega
    have hK_pos : 0 < K := by dsimp [K]; omega
    have hden_pos : (0 : ℝ) < ∑ i ∈ Finset.range n, (p i : ℝ) := by
      have : 0 < ∑ i ∈ Finset.range n, p i := lt_of_lt_of_le (Nat.mul_pos hK_pos (by omega)) hsum_lb
      rw [← Nat.cast_sum]; exact_mod_cast this
    have hrat_le : stepRatio p n ≤ 3 / (K : ℝ) := by
      unfold stepRatio
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      have h1 : (p n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hpn_le
      have h2 : (K : ℝ) * (m : ℝ) ≤ ∑ i ∈ Finset.range n, (p i : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hsum_lb
      nlinarith [show (0 : ℝ) ≤ (K : ℝ) by positivity]
    have hK_gt : 4 / ε < (K : ℝ) := by
      dsimp [K]
      exact (Nat.le_ceil (4 / ε)).trans_lt (by push_cast; linarith)
    have h3K : 3 / (K : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hε).mp hK_gt
      linarith
    exact lt_of_le_of_lt hrat_le h3K
  refine ⟨htend, le_antisymm ?_ ?_⟩
  · refine stepRatioLimsup_le_of_eventually p 0 fun ε hε => ?_
    rw [zero_add]
    exact (htend.eventually (gt_mem_nhds hε)).mono fun _ h => h.le
  · exact le_stepRatioLimsup_of_subseq p 0 id Filter.tendsto_id htend

private lemma prime_rational_diophantine_divergence (q : ℚ) (hq : 1 < q) :
    ¬ Summable (fun n : ℕ => latticeDist (Nat.nth Nat.Prime n : ℝ) (q : ℝ)) := by
  intro hsum
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr (by linarith)
  let a : ℕ := q.num.natAbs
  let b : ℕ := q.den
  have ha_eq : (q.num : ℝ) = (a : ℝ) := by
    have : (a : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
    exact_mod_cast this.symm
  have ha_gt_b : b < a := by
    have h1 : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
      rw [Rat.cast_def, ha_eq]
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast q.den_pos
    have : (b : ℝ) < (a : ℝ) := by
      have := (lt_div_iff₀ hb_pos).mp (h1 ▸ hqR)
      linarith
    exact_mod_cast this
  have ha_ge2 : 2 ≤ a := by have := q.den_pos; omega
  have hlb : ∀ᶠ n : ℕ in Filter.atTop,
      (1 : ℝ) / (b : ℝ) ≤ latticeDist (Nat.nth Nat.Prime n : ℝ) (q : ℝ) := by
    refine (Filter.eventually_ge_atTop (a + 1)).mono fun n hn => ?_
    have hpn_prime : (Nat.nth Nat.Prime n).Prime := Nat.nth_mem_of_infinite hinf n
    have hpn_gt : a < Nat.nth Nat.Prime n :=
      lt_of_lt_of_le (show a < n by omega) ((Nat.nth_strictMono hinf).id_le n)
    have hq_pos : (0 : ℝ) < (q : ℝ) := lt_trans zero_lt_one hqR
    rcases latticeDist_attained (Nat.nth Nat.Prime n : ℝ) hq_pos with ⟨k, hk, _⟩
    rw [hk]
    have hrew : (Nat.nth Nat.Prime n : ℝ) - (q : ℝ) * (k : ℝ) =
        (((Nat.nth Nat.Prime n : ℤ) * (b : ℤ) - (a : ℤ) * k : ℤ) : ℝ) / (b : ℝ) := by
      have hqdef : (q : ℝ) = (a : ℝ) / (b : ℝ) := by rw [Rat.cast_def, ha_eq]
      have hbne : (b : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
      rw [hqdef]
      push_cast
      field_simp [hbne]
    rw [hrew, abs_div, abs_of_pos (by exact_mod_cast q.den_pos : (0 : ℝ) < (b : ℝ))]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg b)
    have hne0 : (Nat.nth Nat.Prime n : ℤ) * (b : ℤ) - (a : ℤ) * k ≠ 0 := by
      intro h0
      have hdvdZ : (a : ℤ) ∣ (Nat.nth Nat.Prime n : ℤ) * (b : ℤ) := ⟨k, by linarith⟩
      have hdvdN : a ∣ Nat.nth Nat.Prime n * b := Int.natCast_dvd_natCast.mp (by simpa using hdvdZ)
      have hcop : Nat.Coprime a b := q.reduced
      have hdvd_p : a ∣ Nat.nth Nat.Prime n := hcop.dvd_of_dvd_mul_right hdvdN
      rcases hpn_prime.eq_one_or_self_of_dvd a hdvd_p with h1 | hself <;> omega
    have h1 : (1 : ℤ) ≤ |(Nat.nth Nat.Prime n : ℤ) * (b : ℤ) - (a : ℤ) * k| :=
      Int.one_le_abs hne0
    exact_mod_cast h1
  have ht0 := hsum.tendsto_atTop_zero
  have hlt := ht0.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (b : ℝ) by
    have : (0 : ℝ) < (b : ℝ) := by exact_mod_cast q.den_pos
    positivity))
  rcases (hlb.and hlt).exists with ⟨n, h1, h2⟩
  linarith

end Helpers

/-! ### Exported theorems -/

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
      (∃ᶠ n : ℕ in Filter.atTop, minSignedSum a n = B) :=
  ⟨counterSeq c B, counterSeq_main hc hB⟩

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
  intro hconj
  have hcb := criticalRatio_bounds
  have hc_mem : criticalRatio ∈ Set.Icc criticalRatio 1 := ⟨le_rfl, by linarith⟩
  rcases exists_strictMono_counterexample hc_mem (show 2 ≤ 2 from le_rfl) with
    ⟨a, hpos, _, hd1, _, hlim, _, hfreq⟩
  have hlt1 : stepRatioLimsup a < (1 : EReal) := by
    rw [hlim]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  have hev := hconj a hpos hd1 hlt1
  rcases (hfreq.and_eventually hev).exists with ⟨n, hMn, ε, hε, hle1⟩
  have hle : minSignedSum a n ≤ 1 := (minSignedSum_le_iff a n 1).mpr ⟨ε, hε, by simpa using hle1⟩
  omega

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
  refine ⟨fun k u hu => ⟨fun t ht => ?_, shiftedSlab_zero_closure_eq_parity hu,
    fun G _ g g₀ hconst => two_zsmul_eq_zero_of_const_on_slab hu g g₀ hconst⟩,
    fun c hc => shiftedSlab_counterexample_above hc⟩
  rcases shiftedSlab_diff_closure_eq_even k u hu t ht with ⟨hne, hcl⟩
  refine ⟨hne, fun δ => ?_⟩
  rw [hcl]
  rfl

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
  refine ⟨fun a ha N d hN hd hfull hrat =>
      single_class_periodic_collapse ha hN hd hfull hrat,
    fun a ha c hc0 hc N g hN hcore hrat hmargin hdiv2 =>
      even_core_collapse_below ha hc0 hc hN hcore hrat hmargin hdiv2, ?_⟩
  have hcb := criticalRatio_bounds
  have hc_mem : criticalRatio ∈ Set.Icc criticalRatio 1 := ⟨le_rfl, by linarith⟩
  let a := counterSeq criticalRatio 2
  rcases counterSeq_main hc_mem (show 2 ≤ 2 from le_rfl) with
    ⟨hpos, hstrict, _, hL2, hlim, _, hfreq⟩
  let L₀ : ℕ := plateauLen 2 0
  let N : ℕ := 1 + L₀
  have hlen0 : (stageState criticalRatio 2 0).1.length = N := stageBlock_length_zero criticalRatio 2
  have ha0 : a 0 = 2 := counterSeq_zero_val criticalRatio 2
  have hapl : ∀ i < L₀, a (1 + i) = 4 * (i + 1) := fun i hi => by
    have := counterSeq_zero_plat criticalRatio 2 i hi; dsimp only [a]; omega
  have hSN : ∑ i ∈ Finset.range N, a i = 2 + 2 * (L₀ * (L₀ + 1)) := by
    rw [sum_range_counterSeq criticalRatio 2 0 N (by rw [hlen0]),
      ← hlen0, List.take_length]
    simp only [stageState, stageBlock, List.sum_cons, sum_range_two_mul_succ_mul]
    dsimp [L₀]; ring
  have heven_sub : ∀ u ≤ ∑ i ∈ Finset.range N, a i, Even u → u ∈ subsetSums a N := by
    intro u hu huev
    rw [hSN] at hu
    rcases huev with ⟨q, rfl⟩
    have hq_le : q ≤ 1 + L₀ * (L₀ + 1) := by omega
    let T₀ : ℕ := L₀ * (L₀ + 1) / 2
    have h2T₀ : 2 * T₀ = L₀ * (L₀ + 1) := by
      rcases (Nat.even_mul_succ_self L₀).two_dvd with ⟨r, hr⟩
      dsimp [T₀]; omega
    rcases Nat.even_or_odd q with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rcases subsetSums_range_succ L₀ s (by omega) with ⟨I, hI, hIsum⟩
      refine Finset.mem_image.mpr ⟨I.image (· + 1), Finset.mem_powerset.mpr fun x hx => ?_, ?_⟩
      · rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        have := Finset.mem_range.mp (hI hi)
        exact Finset.mem_range.mpr (by dsimp [N]; omega)
      · rw [Finset.sum_image fun _ _ _ _ h => by omega]
        calc
          ∑ i ∈ I, a (i + 1) = ∑ i ∈ I, 4 * (i + 1) :=
              Finset.sum_congr rfl fun i hi => by
                rw [add_comm i 1, hapl i (Finset.mem_range.mp (hI hi))]; ring
          _ = 4 * ∑ i ∈ I, (i + 1) := (Finset.mul_sum _ _ _).symm
          _ = s + s + (s + s) := by rw [hIsum]; omega
    · rcases subsetSums_range_succ L₀ s (by omega) with ⟨I, hI, hIsum⟩
      have h0not : (0 : ℕ) ∉ I.image (· + 1) := by simp
      refine Finset.mem_image.mpr ⟨insert 0 (I.image (· + 1)),
        Finset.mem_powerset.mpr fun x hx => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_range.mpr (by dsimp [N]; omega)
        · rcases Finset.mem_image.mp hx' with ⟨i, hi, rfl⟩
          have := Finset.mem_range.mp (hI hi)
          exact Finset.mem_range.mpr (by dsimp [N]; omega)
      · rw [Finset.sum_insert h0not, ha0, Finset.sum_image fun _ _ _ _ h => by omega]
        have h1 : ∑ i ∈ I, a (i + 1) = 4 * s := by
          calc
            ∑ i ∈ I, a (i + 1) = ∑ i ∈ I, 4 * (i + 1) :=
                Finset.sum_congr rfl fun i hi => by
                  rw [add_comm i 1, hapl i (Finset.mem_range.mp (hI hi))]; ring
            _ = 4 * ∑ i ∈ I, (i + 1) := (Finset.mul_sum _ _ _).symm
            _ = 4 * s := by rw [hIsum]
        omega
  have hfull_signed : ∀ z : ℤ, |z| ≤ ∑ i ∈ Finset.range N, (a i : ℤ) →
      Even ((∑ i ∈ Finset.range N, (a i : ℤ)) - z) →
      ¬ ((4 : ℤ) ∣ z) → z ∈ signedSums a N := by
    intro z hz hpar hndvd
    have hSNZ : ∑ i ∈ Finset.range N, (a i : ℤ) = ((∑ i ∈ Finset.range N, a i : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
    rw [hSNZ] at hz hpar
    rcases hpar with ⟨u, hu⟩
    have hz_b := abs_le.mp hz
    have hu_nn : 0 ≤ u := by omega
    have hu_le : u ≤ ((∑ i ∈ Finset.range N, a i : ℕ) : ℤ) := by omega
    lift u to ℕ using hu_nn
    have hu_ev : Even u := by
      have hS2 : (∑ i ∈ Finset.range N, a i) % 4 = 2 := by
        rw [hSN]
        rcases (Nat.even_mul_succ_self L₀).two_dvd with ⟨r, hr⟩
        omega
      by_contra hodd
      rcases Nat.not_even_iff_odd.mp hodd with ⟨r, rfl⟩
      apply hndvd
      exact ⟨(((∑ i ∈ Finset.range N, a i : ℕ) : ℤ) - 2) / 4 - (r : ℤ), by omega⟩
    rw [mem_signedSums_iff_mem_subsetSums]
    exact ⟨u, heven_sub u (Int.ofNat_le.mp hu_le) hu_ev, by rw [hSNZ]; omega⟩
  exact ⟨a, N, by dsimp [N]; omega, hpos, hstrict, hL2, hfull_signed, heven_sub, hlim, hfreq⟩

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
  have h1 : ∀ a : ℕ → ℕ,
      (∀ᶠ n in Filter.atTop, a n ≤ (∑ i ∈ Finset.range n, a i) + 1) →
      (∀ᶠ n in Filter.atTop, maxHoleRun a (n + 1) ≤ maxHoleRun a n) ∧
        ∃ M : ℕ, ∀ n : ℕ, minSignedSum a n ≤ M := by
    intro a hev
    rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
    have hmono : ∀ n ≥ N, maxHoleRun a n ≤ maxHoleRun a N := by
      intro n hn
      induction hn with
      | refl => exact le_rfl
      | @step k hk ih => exact (maxHoleRun_succ_le a k (hN k hk)).trans ih
    let M : ℕ := max (maxHoleRun a N + 1) ((Finset.range N).sup (minSignedSum a))
    refine ⟨Filter.eventually_atTop.mpr ⟨N, fun n hn => maxHoleRun_succ_le a n (hN n hn)⟩,
      M, fun n => ?_⟩
    by_cases hn : N ≤ n
    · exact ((minSignedSum_le_maxHoleRun_succ a n).trans
        (Nat.add_le_add_right (hmono n hn) 1)).trans (le_max_left _ _)
    · exact (Finset.le_sup (f := minSignedSum a) (Finset.mem_range.mpr (by omega))).trans
        (le_max_right _ _)
  refine ⟨h1, fun a hlt => ?_, fun a ha hgt => unbounded_of_stepRatioLimsup_gt_one ha hgt,
    ⟨critSeq, critSeq_properties⟩⟩
  by_cases hex : ∃ k : ℕ, 0 < a k
  · rcases hex with ⟨k₀, hk₀⟩
    rcases (stepRatioLimsup_lt_iff a 1).mp hlt with ⟨c, hc1, hev⟩
    refine (h1 a ((hev.and (Filter.eventually_ge_atTop (k₀ + 1))).mono fun n ⟨hn, hnk⟩ => ?_)).2
    have hsum_pos : 0 < ∑ i ∈ Finset.range n, a i :=
      lt_of_lt_of_le hk₀ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega)))
    have hpos : (0 : ℝ) < ∑ i ∈ Finset.range n, (a i : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hsum_pos
    have hle := (div_le_iff₀ hpos).mp hn
    have hle1 : (a n : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by nlinarith
    have hleN : a n ≤ ∑ i ∈ Finset.range n, a i := by
      exact_mod_cast (by simpa [Nat.cast_sum] using hle1 :
        (a n : ℝ) ≤ ((∑ i ∈ Finset.range n, a i : ℕ) : ℝ))
    omega
  · push Not at hex
    exact (h1 a (Filter.Eventually.of_forall fun n => by have := hex n; omega)).2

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
          C < ∑ i ∈ Finset.range n, latticeDist (a i : ℝ) μ) :=
  ⟨fun x μ hμ => ⟨by rcases latticeDist_attained x hμ with ⟨k, hk, rfl⟩; exact hk,
      latticeDist_eq_mul_nearestIntDist x hμ⟩,
    fun a => ⟨hasDiophantineDivergence_iff_nearestInt a, hasL2_imp_hasL1⟩,
    fun a _ hμ hs hlt ho => single_scale_obstruction_aux a hμ hs hlt ho,
    fun _ hd _ _ h₁ h₁₂ C => uniform_compact_divergence hd h₁ h₁₂ C⟩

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
  refine ⟨fun a ha hlim ⟨K, hcop⟩ => positive_of_bounded_coprime ha hlim hcop,
    fun a ha ⟨K, hK⟩ hd => ?_,
    fun a ha n hn hSσ hminor => ?_⟩
  · have htend0 : Filter.Tendsto (stepRatio a) Filter.atTop (nhds 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun n => stepRatio_nonneg a n)
        ((Filter.eventually_ge_atTop 1).mono fun n hn => ?_)
        (show Filter.Tendsto (fun n : ℕ => (K : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) from
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      unfold stepRatio
      have hden : (n : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by
        calc
          (n : ℝ) = ∑ _i ∈ Finset.range n, (1 : ℝ) := by simp
          _ ≤ ∑ i ∈ Finset.range n, (a i : ℝ) :=
              Finset.sum_le_sum fun i _ => by exact_mod_cast ha i
      exact div_le_div₀ (Nat.cast_nonneg K) (by exact_mod_cast hK n) (by positivity) hden
    have hlim0 : stepRatioLimsup a = (0 : EReal) := le_antisymm
      (stepRatioLimsup_le_of_eventually a 0 fun ε hε => by
        rw [zero_add]; exact (htend0.eventually (gt_mem_nhds hε)).mono fun _ h => h.le)
      (le_stepRatioLimsup_of_subseq a 0 id Filter.tendsto_id htend0)
    have hcop : ∀ d : ℕ, 2 ≤ d → ∃ᶠ n in Filter.atTop, a n ≤ K ∧ ¬ (d ∣ a n) := by
      intro d hd2
      by_contra hno
      rw [Filter.not_frequently] at hno
      have hdvd_ev : ∀ᶠ n in Filter.atTop, d ∣ a n := hno.mono fun n hn => by
        by_contra hnd; exact hn ⟨hK n, hnd⟩
      rcases Filter.eventually_atTop.mp hdvd_ev with ⟨N, hN⟩
      apply hd (d : ℝ) (by exact_mod_cast (show 1 < d by omega))
      refine (summable_nat_add_iff N).mp ?_
      have hzero : (fun k : ℕ => latticeDist (a (k + N) : ℝ) (d : ℝ)) = fun _ => 0 := by
        ext k
        rcases hN (k + N) (Nat.le_add_left N k) with ⟨q, hq⟩
        apply le_antisymm _ (latticeDist_nonneg _ (by exact_mod_cast (show 0 < d by omega)))
        have hle : latticeDist (a (k + N) : ℝ) (d : ℝ) ≤
            |(a (k + N) : ℝ) - (d : ℝ) * ((q : ℤ) : ℝ)| :=
          ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => abs_nonneg _⟩ (q : ℤ)
        have hsub : (a (k + N) : ℝ) - (d : ℝ) * ((q : ℤ) : ℝ) = 0 := by
          rw [hq]; push_cast; ring
        rw [hsub, abs_zero] at hle; exact hle
      rw [hzero]; exact summable_zero
    have hlt1 : stepRatioLimsup a < (1 : EReal) := by
      rw [hlim0]; exact EReal.coe_lt_coe_iff.mpr zero_lt_one
    rcases positive_of_bounded_coprime ha hlt1
      hcop with ⟨_, hev⟩
    exact ⟨hlim0, hev.mono fun _ h => h.2⟩
  · refine fourier_minor_arc_criterion ha hn ?_ hminor
    simpa [Nat.cast_sum] using hSσ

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
  rcases prime_stepRatio_tendsto_zero with ⟨ht, hl⟩
  rcases prime_richert_and_balance with ⟨hm1, hcore, hbal⟩
  exact ⟨ht, hl, prime_rational_diophantine_divergence, hm1, hcore, hbal⟩

end Mathoverflow515847

end
