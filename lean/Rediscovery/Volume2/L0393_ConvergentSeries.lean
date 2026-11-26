import Mathlib

/-!
# Volume 2, lines 511–573: "Convergent Series"

Notebook: `diary/volume_2/raw_research_notebook.md` lines 511–573.

The paragraph "Conversely, …" is **struck out on the page**: the notebook withdrew it, so `converse_false`
below refutes a statement the notebook does not make. "if and only if" stands in both "exact" conditions
(`only_if_false`). On the page the series is `S` and its sum `Σ`, each with ∞ written above.

The notebook looks for a condition for a series of positive terms `a₁ + a₂ + a₃ + …` to have a finite sum.
It gives:

1. a "generalised condition" with a proof (lines 514–528): if the ratios `a_{n+j}/a_j` never increase
   and the first of them is below 1, the series is finite;
2. its converse, asserted (lines 530–532), which is false;
3. the "exact" and "more exact (final)" condition (lines 534–544): the series is finite "if and only if"
   the limit of `a_q/a_{q−1}` is below 1. This is d'Alembert's ratio test (1768). The notebook proves the
   "if" by comparing the series with a binomial series `(1 − k/a₁)^{−a₂/k}` (lines 548–566), a route
   different from the usual comparison with a geometric series; the "only if" is false, and the notebook
   itself ends by saying that at limit 1 "the test fails" (lines 568–573).

| Notebook | Meaning | Lean |
|---|---|---|
| `Σ`, `Σ⁻¹` | the series, and the sum of its elements | `a : ℕ → ℝ`, `∑' i, a i` |
| "Σ is finite", "convergent" | the sum exists | `Summable a` |
| `a₁, a₂, a₃, …` | the terms (positive) | `a 0, a 1, a 2, …` |
| `r₁, r₂, …` | the ratios `a₂/a₁, a₃/a₂, …` | `a (i + 1) / a i` |
| `f(q) = a_q/a_{q−1}` | ratio of consecutive terms | `a (q + 1) / a q` |
| `Lt` | limit | `Tendsto … atTop (𝓝 _)` |
-/

namespace Rediscovery.V2.ConvergentSeries

open Filter Topology Finset

/-! ## The "generalised condition" (lines 514–528) -/

/-- **Notebook lines 520–522 and 527.** "a_{n+1}/a₁ ≥ a_{n+2}/a₂ ⇒ a₂/a₁ ≥ a_{n+2}/a_{n+1} and so on.
∴ r₁ ≥ r_{n+1}, r₂ ≥ r_{n+2}, etc." In the form used below: every term is at most `ρ = a_{n+1}/a₁` times the
term `n` places before it.

*Faithfulness: FAITHFUL, DETAIL ADDED ("and so on" is an induction).* -/
theorem term_bound {a : ℕ → ℝ} (hpos : ∀ i, 0 < a i) {n : ℕ}
    (hchain : ∀ j, a (j + 1 + n) / a (j + 1) ≤ a (j + n) / a j) (j : ℕ) :
    a (j + n) ≤ a n / a 0 * a j := by
  have h : ∀ j, a (j + n) / a j ≤ a n / a 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => exact (hchain j).trans ih
  have hj := h j
  rwa [div_le_iff₀ (hpos j)] at hj

/-- **Notebook lines 523–524.** "∴ Σ ≤ a + ar₁ + … + ar₁…r_n + ar₁…r_n·r₁ + ar₁…r_n·r₁r₂ + …
⇒ Σ ≤ a(1 + r₁ + r₂r₁ + … + r₁r₂r₃…r_{n−1})/(1 − r₁r₂…r_n)": every partial sum is at most
`(a₁ + … + a_n)/(1 − ρ)`, with `ρ = r₁r₂…r_n = a_{n+1}/a₁`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook dominates the series by one whose blocks of `n` terms
are the first block times `1, ρ, ρ², …` and sums the geometric series. Here the same domination is done
block by block: a partial sum is at most the first block plus `ρ` times an earlier partial sum.* -/
theorem partial_sum_bound {a : ℕ → ℝ} (hpos : ∀ i, 0 < a i) {n : ℕ} (hρ : a n / a 0 < 1)
    (hchain : ∀ j, a (j + 1 + n) / a (j + 1) ≤ a (j + n) / a j) (N : ℕ) :
    ∑ i ∈ range N, a i ≤ (∑ i ∈ range n, a i) / (1 - a n / a 0) := by
  have hρ0 : 0 < a n / a 0 := div_pos (hpos n) (hpos 0)
  have hT : 0 ≤ ∑ i ∈ range n, a i := sum_nonneg fun i _ => (hpos i).le
  have h1 : 0 < 1 - a n / a 0 := by linarith
  have hTle : ∑ i ∈ range n, a i ≤ (∑ i ∈ range n, a i) / (1 - a n / a 0) := by
    rw [le_div_iff₀ h1]
    nlinarith
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.lt_or_ge N n with hlt | hge
    · -- fewer than n terms: less than the first block
      have h2 : ∑ i ∈ range N, a i ≤ ∑ i ∈ range n, a i :=
        sum_le_sum_of_subset_of_nonneg (range_mono hlt.le) fun i _ _ => (hpos i).le
      linarith
    · -- the first block, and then terms each at most ρ times the term n places earlier
      obtain ⟨M, rfl⟩ : ∃ M, N = n + M := ⟨N - n, by omega⟩
      rcases Nat.eq_zero_or_pos n with hn0 | hn0
      · -- n = 0 cannot happen: then ρ = a₁/a₁ = 1
        subst hn0
        rw [div_self (hpos 0).ne'] at hρ
        exact absurd hρ (lt_irrefl 1)
      · rw [sum_range_add]
        have hM := ih M (by omega)
        have htail : ∑ i ∈ range M, a (n + i) ≤ a n / a 0 * ∑ i ∈ range M, a i := by
          rw [mul_sum]
          exact sum_le_sum fun i _ => by
            rw [add_comm]
            exact term_bound hpos hchain i
        have hgeo : (∑ i ∈ range n, a i) + a n / a 0 * ((∑ i ∈ range n, a i) / (1 - a n / a 0))
            = (∑ i ∈ range n, a i) / (1 - a n / a 0) := by
          field_simp
          ring
        have h3 := mul_le_mul_of_nonneg_left hM hρ0.le
        linarith

/-- **Notebook lines 514–528, the "generalised condition for Σ to be finite".** "If Σ = a₁ + a₂ + a₃ + … and
there is a no. 'n' present, however large (but not ∞), such that 1 > a_{n+1}/a₁ ≥ a_{n+2}/a₂ ≥ a_{n+3}/a₃ ≥ …
then Σ is finite", with the notebook's bound for the sum. (The statement on line 515 has the indices
`a_n/a₁ ≥ a_{n+1}/a₂ ≥ …`; the proof uses `a_{n+1}/a₁ ≥ a_{n+2}/a₂ ≥ …`, which is followed here. The two
differ only in the name of `n`.) The terms are positive, as the proof assumes.

For `n = 1` this is the comparison with a geometric series; for larger `n` it is a test on the ratios of
terms `n` apart. I do not know it under a name.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's proof, with "bounded partial sums of positive terms
give a finite sum" taken from the library.* -/
theorem generalised_condition {a : ℕ → ℝ} (hpos : ∀ i, 0 < a i) {n : ℕ} (hρ : a n / a 0 < 1)
    (hchain : ∀ j, a (j + 1 + n) / a (j + 1) ≤ a (j + n) / a j) :
    Summable a ∧ ∑' i, a i ≤ (∑ i ∈ range n, a i) / (1 - a n / a 0) :=
  ⟨summable_of_sum_range_le (fun i => (hpos i).le) (partial_sum_bound hpos hρ hchain),
    Real.tsum_le_of_sum_range_le (fun i => (hpos i).le) (partial_sum_bound hpos hρ hchain)⟩

/-- The series `1 + 1/4 + 1/9 + …` used for the two counterexamples below. -/
noncomputable def invSq (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1) ^ 2

theorem invSq_pos (i : ℕ) : 0 < invSq i := by
  rw [invSq]
  positivity

theorem invSq_summable : Summable invSq := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  refine h.congr fun i => ?_
  rw [invSq]
  push_cast
  ring

/-- **Notebook lines 530–532, "Conversely".** "If Σ = a₁ + a₂ + a₃ + … and Σ⁻¹ is finite, there must be a
number 'k' for which 1 > a_{k+1}/a₁ ≥ a_{k+2}/a₂ ≥ a_{k+3}/a₃ …". No proof is given, and the statement is
false: `1 + 1/4 + 1/9 + …` is finite, but for every `k ≥ 1` the chain already fails at its first step,
`a_{k+1}/a₁ < a_{k+2}/a₂`.

*Faithfulness: CORRECTED (the converse does not hold; a counterexample).* -/
theorem converse_false :
    Summable invSq ∧ ∀ k : ℕ, 1 ≤ k → invSq (0 + k) / invSq 0 < invSq (0 + 1 + k) / invSq (0 + 1) := by
  refine ⟨invSq_summable, fun k hk => ?_⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [invSq, zero_add]
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h1 : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
  have h2 : (0 : ℝ) < ((1 : ℝ) + k + 1) ^ 2 := by positivity
  field_simp
  nlinarith

/-! ## The ratio test, by comparison with a binomial series (lines 534–573) -/

/-- **Notebook lines 561–562.** "∴ if Σ ≤ a₁ + a₂ + a₂(a₂+k)/(2a₁) + … ⇒ a₃/a₂ ≤ (a₂+k)/(2a₁),
a₄/a₃ ≤ (a₂+2k)/(3a₁), and so on": comparing two series of positive terms through the ratios of consecutive
terms. If from some place on the ratios of `a` are at most those of `b`, and `b` has a finite sum, so
has `a`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's comparison (it reads the implication the other way
round, but uses it in this direction); "and so on" is an induction, and the comparison may start at any
place `Q`.* -/
theorem ratio_comparison {a b : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (Q : ℕ)
    (h : ∀ q, Q ≤ q → a (q + 1) / a q ≤ b (q + 1) / b q) (hsum : Summable b) : Summable a := by
  have key : ∀ q, Q ≤ q → a q ≤ a Q / b Q * b q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base =>
      have hbQ := (hb Q).ne'
      have : a Q / b Q * b Q = a Q := by field_simp
      rw [this]
    | succ q hq ih =>
      have h1 := h q hq
      rw [div_le_div_iff₀ (ha q) (hb q)] at h1
      have h2 : a (q + 1) * b q ≤ a Q / b Q * b (q + 1) * b q := by
        have h3 := mul_le_mul_of_nonneg_left ih (hb (q + 1)).le
        nlinarith
      exact le_of_mul_le_mul_right h2 (hb q)
  rw [← summable_nat_add_iff Q]
  refine Summable.of_nonneg_of_le (fun q => (ha _).le) (fun q => key (q + Q) (by omega)) ?_
  exact ((summable_nat_add_iff Q).mpr hsum).mul_left _

/-- **Notebook lines 550–552: the comparison series.** "1 + a₂/a₁ + a₂(a₂+k)/(2a₁²) + a₂(a₂+k)(a₂+2k)/(6a₁³) + …",
times `a₁`: its terms are `a₁`, `a₂`, `a₂(a₂+k)/(2a₁)`, …, each obtained from the one before by the factor
`(a₂ + k q)/(a₁ (q + 1))`. The notebook recognises it as the binomial series of `(1 − k/a₁)^{−a₂/k}`. -/
noncomputable def binom (a₁ a₂ k : ℝ) : ℕ → ℝ
  | 0 => a₁
  | q + 1 => binom a₁ a₂ k q * ((a₂ + k * q) / (a₁ * (q + 1)))

theorem binom_one (a₁ a₂ k : ℝ) (h : a₁ ≠ 0) : binom a₁ a₂ k 1 = a₂ := by
  simp [binom]
  field_simp

theorem binom_pos {a₁ a₂ k : ℝ} (h1 : 0 < a₁) (h2 : 0 < a₂) (hk : 0 ≤ k) (q : ℕ) :
    0 < binom a₁ a₂ k q := by
  induction q with
  | zero => exact h1
  | succ q ih =>
    rw [binom]
    have : 0 < (a₂ + k * q) / (a₁ * (q + 1)) := by positivity
    positivity

theorem binom_ratio {a₁ a₂ k : ℝ} (h1 : 0 < a₁) (h2 : 0 < a₂) (hk : 0 ≤ k) (q : ℕ) :
    binom a₁ a₂ k (q + 1) / binom a₁ a₂ k q = (a₂ + k * q) / (a₁ * (q + 1)) := by
  rw [binom, mul_div_cancel_left₀ _ (binom_pos h1 h2 hk q).ne']

/-- The ratio of consecutive terms of the comparison series tends to `k/a₁` (line 570:
"Lt (a₂ + k(q−1))/(a₁q) = k/a₁"). -/
theorem binom_ratio_tendsto {a₁ a₂ k : ℝ} (h1 : 0 < a₁) :
    Tendsto (fun q : ℕ => (a₂ + k * q) / (a₁ * (q + 1))) atTop (𝓝 (k / a₁)) := by
  have h0 : Tendsto (fun q : ℕ => k / a₁ + (a₂ - k) / a₁ * (1 / ((q : ℝ) + 1))) atTop
      (𝓝 (k / a₁ + (a₂ - k) / a₁ * 0)) :=
    tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _)
  rw [mul_zero, add_zero] at h0
  refine h0.congr fun q => ?_
  have hq : ((q : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- **Notebook line 552.** The comparison series has a finite sum "when k < a₁". The notebook takes this
from the binomial theorem, which gives the sum `(a₁/(a₁ − k))^{a₂/k}`. Here only the convergence is used,
and it is taken from the library (its ratio test); the value of the sum is not formalized. -/
theorem binom_summable {a₁ a₂ k : ℝ} (h1 : 0 < a₁) (h2 : 0 < a₂) (hk : 0 ≤ k) (hk1 : k < a₁) :
    Summable (binom a₁ a₂ k) := by
  refine summable_of_ratio_test_tendsto_lt_one ((div_lt_one h1).mpr hk1)
    (Eventually.of_forall fun q => (binom_pos h1 h2 hk q).ne') ?_
  refine (binom_ratio_tendsto (a₂ := a₂) (k := k) h1).congr fun q => ?_
  rw [Real.norm_of_nonneg (binom_pos h1 h2 hk _).le, Real.norm_of_nonneg (binom_pos h1 h2 hk _).le,
    binom_ratio h1 h2 hk]

/-- **Notebook lines 548–563: the test by the binomial series.** If, from some place on,
`a_{q+1}/a_q ≤ (a₂ + k(q−1))/(a₁ q)` for a number `k` with `0 ≤ k < a₁`, then the series is finite.
(In Lean's numbering from 0 the bound reads `(a 1 + k q)/(a 0 (q + 1))`.)

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's comparison with the binomial series; that this
series converges for `k < a₁` comes from the library (see `binom_summable`).* -/
theorem binomial_test {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) {k : ℝ} (hk0 : 0 ≤ k) (hk : k < a 0) (Q : ℕ)
    (h : ∀ q, Q ≤ q → a (q + 1) / a q ≤ (a 1 + k * q) / (a 0 * (q + 1))) : Summable a :=
  ratio_comparison ha (binom_pos (ha 0) (ha 1) hk0) Q
    (fun q hq => by rw [binom_ratio (ha 0) (ha 1) hk0]; exact h q hq)
    (binom_summable (ha 0) (ha 1) hk0 hk)

/-- **Notebook lines 536–544 and 563–566, the "more exact condition (final)", the "if" half.**
"If Σ = a₁ + a₂ + a₃ + … such that a_q/a_{q−1} = f(q), then Σ is finite if … Lt_{q→∞} f(q) < 1."
Known as d'Alembert's ratio test (1768). The notebook's route: "k > Lt [a₁ q (a_{q+1}/a_q) − a₂]/(q−1). But
k < a₁ … on further simplifications, we get Lt a_{q+1}/a_q < 1"; that is, when the limit is below 1 a number
`k < a₁` can be chosen for the test by the binomial series.

*Faithfulness: FAITHFUL, DETAIL ADDED. The choice of `k` (between `a₁` times the limit and `a₁`) and the
passage from the limit to "from some place on" are made explicit; the notebook writes "when q → ∞".* -/
theorem ratio_test {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) {L : ℝ} (hL : L < 1)
    (hlim : Tendsto (fun q => a (q + 1) / a q) atTop (𝓝 L)) : Summable a := by
  have hL0 : 0 ≤ L := ge_of_tendsto' hlim fun q => (div_pos (ha _) (ha _)).le
  have ha0 := ha 0
  -- choose k with a₁ L < k < a₁
  have hk0 : 0 ≤ (L + 1) / 2 * a 0 := by positivity
  have hk1 : (L + 1) / 2 * a 0 < a 0 := by nlinarith
  have hkL : L < (L + 1) / 2 * a 0 / a 0 := by
    rw [mul_div_cancel_right₀ _ ha0.ne']
    linarith
  -- the bound of the binomial test tends to k/a₁ > L, so from some place on it is above the ratio
  have hR := binom_ratio_tendsto (a₂ := a 1) (k := (L + 1) / 2 * a 0) ha0
  have e1 := hlim.eventually_lt_const (show L < (L + (L + 1) / 2 * a 0 / a 0) / 2 by linarith)
  have e2 := hR.eventually_const_lt
    (show (L + (L + 1) / 2 * a 0 / a 0) / 2 < (L + 1) / 2 * a 0 / a 0 by linarith)
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp (e1.and e2)
  exact binomial_test ha hk0 hk1 Q fun q hq => (hQ q hq).1.le.trans (hQ q hq).2.le

/-- **Notebook lines 534–538, "the exact condition", and line 566 "on further simplifications".**
"Σ is finite if and only if Lt_{q→∞} [a₁(q−1)f(q) − a₂]/(q−2) < a₁." When `f(q)` has a limit `L`, the
expression has the limit `a₁ L`; so (for `a₁ > 0`) this condition is the same as `L < 1`, the "more exact
condition (final)".

*Faithfulness: FAITHFUL, DETAIL ADDED (the simplification is not written out in the notebook).* -/
theorem exact_condition_limit (a₁ a₂ : ℝ) {f : ℕ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun q : ℕ => (a₁ * ((q : ℝ) - 1) * f q - a₂) / ((q : ℝ) - 2)) atTop (𝓝 (a₁ * L)) := by
  have hinv : Tendsto (fun q : ℕ => 1 / ((q : ℝ) - 2)) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (-2 : ℝ) tendsto_natCast_atTop_atTop)
    refine h.congr fun q => ?_
    simp [sub_eq_add_neg]
  have h0 : Tendsto (fun q : ℕ => a₁ * f q * (1 + 1 / ((q : ℝ) - 2)) - a₂ * (1 / ((q : ℝ) - 2))) atTop
      (𝓝 (a₁ * L * (1 + 0) - a₂ * 0)) :=
    ((hf.const_mul a₁).mul (tendsto_const_nhds.add hinv)).sub (hinv.const_mul a₂)
  rw [add_zero, mul_one, mul_zero, sub_zero] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop 2] with q hq
  have hq' : ((q : ℝ) - 2) ≠ 0 := by
    have : (2 : ℝ) < q := by exact_mod_cast hq
    linarith
  field_simp
  ring

/-- **Notebook line 568.** "If Lt_{q→∞} a_{q+1}/a_q > 1, it is non-convergent or divergent."

*Faithfulness: STATEMENT ONLY. No argument in the notebook; taken from the library.* -/
theorem divergent_of_limit_gt_one {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) {L : ℝ} (hL : 1 < L)
    (hlim : Tendsto (fun q => a (q + 1) / a q) atTop (𝓝 L)) : ¬ Summable a := by
  refine not_summable_of_ratio_test_tendsto_gt_one hL (hlim.congr fun q => ?_)
  rw [Real.norm_of_nonneg (ha _).le, Real.norm_of_nonneg (ha _).le]

/-- The ratio of consecutive terms of `1 + 1/4 + 1/9 + …` tends to 1. -/
theorem invSq_ratio_tendsto : Tendsto (fun q => invSq (q + 1) / invSq q) atTop (𝓝 1) := by
  have h := (tendsto_natCast_div_add_atTop (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  have h2 := h.pow 2
  rw [one_pow] at h2
  refine h2.congr fun q => ?_
  simp only [Function.comp, invSq]
  push_cast
  have h1 : ((q : ℝ) + 1 + 1) ≠ 0 := by positivity
  have h3 : ((q : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- The ratio of consecutive terms of `1 + 1/2 + 1/3 + …` tends to 1, and that series is not finite. -/
theorem harmonic_ratio_and_divergence :
    Tendsto (fun q : ℕ => (1 / ((q : ℝ) + 1 + 1)) / (1 / ((q : ℝ) + 1))) atTop (𝓝 1) ∧
      ¬ Summable (fun q : ℕ => 1 / ((q : ℝ) + 1)) := by
  constructor
  · have h := (tendsto_natCast_div_add_atTop (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun q => ?_
    simp only [Function.comp]
    push_cast
    have h1 : ((q : ℝ) + 1 + 1) ≠ 0 := by positivity
    have h3 : ((q : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  · intro hs
    have h := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).mp (by
      refine hs.congr fun q => ?_
      push_cast
      rfl)
    exact Real.not_summable_one_div_natCast h

/-- **Notebook lines 569–573.** "But, when Lt_{q→∞} a_{q+1}/a_q = 1 … ∴ the test fails." With limit 1 both
things happen: `1 + 1/2 + 1/3 + …` is not finite and `1 + 1/4 + 1/9 + …` is.

*Faithfulness: STATEMENT ONLY. The notebook shows only that its method gives nothing when `k = a₁`; the two
examples are supplied here.* -/
theorem test_fails_at_one :
    (Tendsto (fun q : ℕ => (1 / ((q : ℝ) + 1 + 1)) / (1 / ((q : ℝ) + 1))) atTop (𝓝 1) ∧
        ¬ Summable (fun q : ℕ => 1 / ((q : ℝ) + 1))) ∧
      (Tendsto (fun q => invSq (q + 1) / invSq q) atTop (𝓝 1) ∧ Summable invSq) :=
  ⟨harmonic_ratio_and_divergence, invSq_ratio_tendsto, invSq_summable⟩

/-- **Notebook lines 537 and 543: "if and only if".** The "only if" is false: `1 + 1/4 + 1/9 + …` is
finite and the limit of its ratio is 1, not below 1. (The notebook's own last lines say as much.)

*Faithfulness: CORRECTED ("if and only if" should be "if"; the "if" is `ratio_test`).* -/
theorem only_if_false :
    Summable invSq ∧ ¬ ∃ L : ℝ, L < 1 ∧ Tendsto (fun q => invSq (q + 1) / invSq q) atTop (𝓝 L) := by
  refine ⟨invSq_summable, ?_⟩
  rintro ⟨L, hL, hlim⟩
  have := tendsto_nhds_unique hlim invSq_ratio_tendsto
  linarith

end Rediscovery.V2.ConvergentSeries
