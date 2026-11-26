import Mathlib

/-!
# Volume 3, lines 3302–3377: "Chapter-9. Coprime Numbers": the deviation `d(x)` of the estimate for the number of primes

Notebook: `diary/volume_3/advanced_mathematics.md` lines 3302–3377. Scans `diary3/page74.jpg` (Monday 21 /
Tuesday 22 June 1999; read) and `page75.jpg`.

The chapter goes back to Volume 1, §4.8 ("From my previous diary, we know that"), where the number of primes up
to `a` is estimated by `a·∏(1 − 1/Pᵢ) + P(√a)`, the product over the primes up to `√a` (Legendre's sieve with the
rounding left out). It defines the deviation `f(a)` of that estimate, the relative deviation `d(a) = f(a)/a`, and
studies `d(x)` as a function of a real variable: its derivative, and its limit as `x → ∞`.

| Notebook | Meaning | Lean |
|---|---|---|
| `P(x)` | the number of primes up to `x` (now written `π(x)`) | `primeCount x` |
| `∏_{i=1}^{P(√x)} (1 − 1/Pᵢ)` | the product over the primes up to `√x` | `primeProd ⌊√x⌋₊` |
| `d(x)` | the relative deviation | `d x` |
| `lt_{x→∞}` | limit | `Tendsto … atTop (𝓝 …)` |

What is found:

* The derivative `d′(x) = (P(x) − P(√x))/x²` (Case I) is right wherever `P(x)` and `P(√x)` are locally constant.
  The notebook's condition for that, "`x ≠ P²`", is not enough: `P(x)` also jumps when `x` itself is a prime. So
  "differentiable if `x ≠ P²`" and "monotonically increasing for `x > 4` and `x ≠ P²`" are false
  (`not_continuousAt_five`, `not_monotone_after_four`). The sentence "That `d(x)` is continuous everywhere in its
  domain is clear" is struck out on the page, and a footnote says `d` is discontinuous at `x = P²`
  (`not_continuousAt_four`).
* The limit: `lt_{x→∞} d(x) = 0` is **true** (`d_tendsto_zero`). The notebook's proof that the limit exists
  (property 2) is circular, and its evaluation "`= 1/ζ(1) = 1/∞ = 0`" is Euler's heuristic. The two facts needed
  are classical and are taken from the library: the product over the primes of `1 − 1/p` tends to 0 (Euler
  1737), and `P(x)/x → 0` (Legendre 1808; here from Chebyshev's bound).
-/

namespace Rediscovery.V3.CoprimeDeviation2928

open Filter Topology Real

/-! ## The definitions (lines 3304–3320; `page74.jpg`) -/

/-- **The footnote on `page74.jpg`.** "`P(a)` denotes no. of primes before `a` (included)", for a real `a`. -/
noncomputable def primeCount (x : ℝ) : ℕ := Nat.primeCounting ⌊x⌋₊

/-- `∏_{i=1}^{P(N)} (1 − 1/Pᵢ)`: the product of `1 − 1/p` over the primes `p ≤ N`. -/
noncomputable def primeProd (N : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))

/-- **Notebook line 3320** (as on `page74.jpg`). "`d(x) = ∏_{i=1}^{P(√x)} (1 − 1/Pᵢ) − (P(x) − P(√x))/x`", "a
function of `x` from `R⁺ → Q⁺`". -/
noncomputable def d (x : ℝ) : ℝ :=
  primeProd ⌊√x⌋₊ - ((primeCount x : ℝ) - (primeCount (√x) : ℝ)) / x

/-- **Notebook lines 3306–3309.** "we can add a no. `f(a)` so that `f(a) + P(a) = a·∏(1 − 1/Pᵢ) + P(√a)` …
`f(a)/a` is denoted by `d(a)` and is given by `d(a) = ∏(1 − 1/Pᵢ) − (P(a) − P(√a))/a`."

*Faithfulness: FAITHFUL (the definition solved for `f(a)/a`).* -/
theorem d_from_deviation {a f pa psa prod : ℝ} (ha : a ≠ 0) (h : f + pa = a * prod + psa) :
    f / a = prod - (pa - psa) / a := by
  field_simp
  linarith

/-! ## Property 1: the derivative (lines 3322–3344; `page74.jpg` right) -/

/-- **Notebook lines 3332–3333.** "∴ `d(x+h) − d(x) = (P(x) − P(√x))/x − (P(x+h) − P(√(x+h)))/(x+h) =
(P(x) − P(√x))·h/(x(x+h))`", when `P(x)` and `P(√x)` do not change between `x` and `x + h`; `K` is their
difference.

*Faithfulness: FAITHFUL.* -/
theorem difference_quotient (K x h : ℝ) (hx : x ≠ 0) (hxh : x + h ≠ 0) :
    K / x - K / (x + h) = K * h / (x * (x + h)) := by
  field_simp
  ring

/-- **Notebook line 3334.** "∴ `lt_{h→0} (d(x+h) − d(x))/h = (P(x) − P(√x))/x²`": a function that equals
`C − K/y` near `x` has derivative `K/x²` at `x`.

*Faithfulness: FAITHFUL (stated with the library's derivative).* -/
theorem deriv_case_I {C K x : ℝ} (hx : x ≠ 0) {f : ℝ → ℝ} (h : ∀ᶠ y in 𝓝 x, f y = C - K / y) :
    HasDerivAt f (K / x ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ => C - K / y) (K / x ^ 2) x := by
    have h2 : HasDerivAt (fun y : ℝ => C - K * y⁻¹) (-(K * -(x ^ 2)⁻¹)) x :=
      ((hasDerivAt_inv hx).const_mul K).const_sub C
    have e : (fun y : ℝ => C - K / y) = fun y => C - K * y⁻¹ := by
      funext y
      rw [div_eq_mul_inv]
    rw [e]
    convert h2 using 1
    rw [mul_neg, neg_neg, div_eq_mul_inv]
  exact h1.congr_of_eventuallyEq h

theorem floor_eventually_eq {x : ℝ} (hx : 0 ≤ x) (hn : ∀ n : ℕ, (n : ℝ) ≠ x) :
    ∀ᶠ y in 𝓝 x, ⌊y⌋₊ = ⌊x⌋₊ := by
  have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have h2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have h3 : (⌊x⌋₊ : ℝ) < x := lt_of_le_of_ne h1 (hn _)
  filter_upwards [Ioo_mem_nhds h3 h2] with y hy
  exact Nat.floor_eq_on_Ico ⌊x⌋₊ y ⟨hy.1.le, hy.2⟩

/-- **Notebook lines 3322–3335, property 1, Case I, corrected.** "`d(x)` is … differentiable if `x ≠ P²`, `P`
is a prime no. … Case I: `x ≠ P²`. Since `x ≠ P²`, `√x ≠ P`. Now, in the vicinity of `x` and `√x` both left
and right of them, `P(x)` and `P(√x)` remains constant and so `∏(1 − 1/Pᵢ)` is constant …
`= (P(x) − P(√x))/x² ≥ 0`."

True when neither `x` nor `√x` is a whole number (it is enough that neither is a prime). The notebook's
condition "`x ≠ P²`" keeps `P(√x)` constant but not `P(x)`, which also changes when `x` is a prime.

*Faithfulness: CORRECTED. With "`x ≠ P²`" alone the statement is false: `not_continuousAt_five`. The notebook
makes this correction itself later ("Chapter 9 Contd.", line 4154: "If `x ≠ P` and `x ≠ P²`, then `d(x)` is
continuous and differentiable"). Under the condition given here the notebook's computation is followed.* -/
theorem hasDerivAt_d {x : ℝ} (hx : 0 < x) (h1 : ∀ n : ℕ, (n : ℝ) ≠ x) (h2 : ∀ n : ℕ, (n : ℝ) ≠ √x) :
    HasDerivAt d (((primeCount x : ℝ) - (primeCount (√x) : ℝ)) / x ^ 2) x := by
  apply deriv_case_I hx.ne' (C := primeProd ⌊√x⌋₊)
  have e1 := floor_eventually_eq hx.le h1
  have e2 : ∀ᶠ y in 𝓝 x, ⌊√y⌋₊ = ⌊√x⌋₊ :=
    (Real.continuous_sqrt.continuousAt (x := x)).tendsto.eventually
      (floor_eventually_eq (Real.sqrt_nonneg x) h2)
  filter_upwards [e1, e2] with y hy1 hy2
  unfold d primeCount
  rw [hy1, hy2]

/-- **Notebook line 3334, "`≥ 0`".** The derivative is not negative: there are at least as many primes up to
`x` as up to `√x`.

*Faithfulness: FAITHFUL, DETAIL ADDED (for `x ≥ 1`, where `√x ≤ x`).* -/
theorem derivative_nonneg {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ ((primeCount x : ℝ) - (primeCount (√x) : ℝ)) / x ^ 2 := by
  have h1 : √x ≤ x := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h2 : primeCount (√x) ≤ primeCount x := Nat.monotone_primeCounting (Nat.floor_mono h1)
  have h3 : (primeCount (√x) : ℝ) ≤ primeCount x := by exact_mod_cast h2
  exact div_nonneg (by linarith) (by positivity)

/-! ## Where property 1 fails: the primes, and the squares of primes -/

theorem primeProd_one : primeProd 1 = 1 := by
  unfold primeProd
  rw [show (Finset.range (1 + 1)).filter Nat.Prime = ∅ from by decide]
  simp

theorem primeProd_two : primeProd 2 = 1 / 2 := by
  unfold primeProd
  rw [show (Finset.range (2 + 1)).filter Nat.Prime = {2} from by decide]
  norm_num

theorem floor_sqrt_eq_two {y : ℝ} (h4 : 4 ≤ y) (h9 : y < 9) : ⌊√y⌋₊ = 2 := by
  rw [Nat.floor_eq_iff (Real.sqrt_nonneg y)]
  constructor
  · rw [Real.le_sqrt' (by norm_num)]
    norm_num
    linarith
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num
    linarith

theorem floor_sqrt_eq_one {y : ℝ} (h1 : 1 ≤ y) (h4 : y < 4) : ⌊√y⌋₊ = 1 := by
  rw [Nat.floor_eq_iff (Real.sqrt_nonneg y)]
  constructor
  · rw [Real.le_sqrt' (by norm_num)]
    norm_num
    linarith
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num
    linarith

/-- Between 4 and 5, `d(y) = 1/2 − 1/y`: two primes up to `y`, one up to `√y`, and the product is `1 − 1/2`. -/
theorem d_between_four_and_five {y : ℝ} (h4 : 4 < y) (h5 : y < 5) : d y = 1 / 2 - 1 / y := by
  have f1 : ⌊y⌋₊ = 4 := by
    rw [Nat.floor_eq_iff (by linarith)]
    constructor <;> norm_num <;> linarith
  have f2 : ⌊√y⌋₊ = 2 := floor_sqrt_eq_two h4.le (by linarith)
  have c4 : Nat.primeCounting 4 = 2 := by decide
  have c2 : Nat.primeCounting 2 = 1 := by decide
  unfold d primeCount
  rw [f1, f2, primeProd_two, c4, c2]
  norm_num

/-- `d(5) = 1/2 − 2/5 = 1/10`: at the prime 5 the count `P(x)` goes up by one. -/
theorem d_five : d 5 = 1 / 10 := by
  have f1 : ⌊(5 : ℝ)⌋₊ = 5 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    constructor <;> norm_num
  have f2 : ⌊√(5 : ℝ)⌋₊ = 2 := floor_sqrt_eq_two (by norm_num) (by norm_num)
  have c5 : Nat.primeCounting 5 = 3 := by decide
  have c2 : Nat.primeCounting 2 = 1 := by decide
  unfold d primeCount
  rw [f1, f2, primeProd_two, c5, c2]
  norm_num

/-- **"`d(x)` is … differentiable if `x ≠ P²`" (line 3322) is false**: `d` is not even continuous at `x = 5`,
which is not the square of a prime. From the left `d(y) = 1/2 − 1/y → 3/10`; but `d(5) = 1/10`. -/
theorem not_continuousAt_five : ¬ ContinuousAt d 5 := by
  intro hc
  have h1 : Tendsto d (𝓝[<] 5) (𝓝 (d 5)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun y : ℝ => 1 / 2 - 1 / y) (𝓝[<] 5) (𝓝 (1 / 2 - 1 / 5)) := by
    have hcont : ContinuousAt (fun y : ℝ => 1 / 2 - 1 / y) 5 :=
      continuousAt_const.sub (continuousAt_const.div continuousAt_id (by norm_num))
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h3 : d =ᶠ[𝓝[<] 5] fun y => 1 / 2 - 1 / y := by
    filter_upwards [Ioo_mem_nhdsLT (show (4 : ℝ) < 5 by norm_num)] with y hy
    exact d_between_four_and_five hy.1 hy.2
  have h4 := tendsto_nhds_unique (h2.congr' h3.symm) h1
  rw [d_five] at h4
  norm_num at h4

/-- **"Hence `d(x)` is … monotonically increasing for `x > 4` and `x ≠ P²`" (line 3335) is false**:
`4 < 9/2 < 5`, neither is the square of a prime, and `d(9/2) = 5/18 > 1/10 = d(5)`. Between two consecutive
jumps `d` does increase (`hasDerivAt_d`, `derivative_nonneg`); at each prime it drops. -/
theorem not_monotone_after_four : (4 : ℝ) < 9 / 2 ∧ (9 / 2 : ℝ) < 5 ∧ d 5 < d (9 / 2) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [d_five, d_between_four_and_five (by norm_num) (by norm_num)]
  norm_num

/-- Between 3 and 4, `d(y) = 1 − 2/y`: two primes up to `y`, none up to `√y`. -/
theorem d_between_three_and_four {y : ℝ} (h3 : 3 < y) (h4 : y < 4) : d y = 1 - 2 / y := by
  have f1 : ⌊y⌋₊ = 3 := by
    rw [Nat.floor_eq_iff (by linarith)]
    constructor <;> norm_num <;> linarith
  have f2 : ⌊√y⌋₊ = 1 := floor_sqrt_eq_one (by linarith) h4
  have c3 : Nat.primeCounting 3 = 2 := by decide
  have c1 : Nat.primeCounting 1 = 0 := by decide
  unfold d primeCount
  rw [f1, f2, primeProd_one, c3, c1]
  norm_num

/-- `d(4) = 1/2 − 1/4 = 1/4`. -/
theorem d_four : d 4 = 1 / 4 := by
  have f1 : ⌊(4 : ℝ)⌋₊ = 4 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    constructor <;> norm_num
  have f2 : ⌊√(4 : ℝ)⌋₊ = 2 := floor_sqrt_eq_two (by norm_num) (by norm_num)
  have c4 : Nat.primeCounting 4 = 2 := by decide
  have c2 : Nat.primeCounting 2 = 1 := by decide
  unfold d primeCount
  rw [f1, f2, primeProd_two, c4, c2]
  norm_num

/-- **Notebook lines 3337–3344 and the footnote at line 3342, Case II, at `x = 2²`.** "Hence `d(x)` is not
differentiable at `x = P²`"; "\* Similarly discontinuity can be proved at `x = P²` as L.H.L ≠ R.H.L." At `x = 4`:
from the left `d(y) = 1 − 2/y → 1/2`, and `d(4) = 1/4`.

*Faithfulness: STATEMENT ONLY (the notebook describes the argument; shown here for `P = 2`).* -/
theorem not_continuousAt_four : ¬ ContinuousAt d 4 := by
  intro hc
  have h1 : Tendsto d (𝓝[<] 4) (𝓝 (d 4)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun y : ℝ => 1 - 2 / y) (𝓝[<] 4) (𝓝 (1 - 2 / 4)) := by
    have hcont : ContinuousAt (fun y : ℝ => 1 - 2 / y) 4 :=
      continuousAt_const.sub (continuousAt_const.div continuousAt_id (by norm_num))
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h3 : d =ᶠ[𝓝[<] 4] fun y => 1 - 2 / y := by
    filter_upwards [Ioo_mem_nhdsLT (show (3 : ℝ) < 4 by norm_num)] with y hy
    exact d_between_three_and_four hy.1 hy.2
  have h4 := tendsto_nhds_unique (h2.congr' h3.symm) h1
  rw [d_four] at h4
  norm_num at h4

/-- **Notebook line 3311: "`d(x)` is a function of `x` from `R⁺ → Q⁺`".** The values are rational, but not always
positive: `d(61) = 8/35 − 14/61 = −2/2135`. (Up to `√61` the primes are 2, 3, 5, 7 and the product is `8/35`;
there are 18 primes up to 61 and 4 up to 7.) So the estimate of Volume 1 can fall short of the true count as
well as exceed it. -/
theorem d_sixty_one : d 61 = -2 / 2135 := by
  have f1 : ⌊(61 : ℝ)⌋₊ = 61 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    constructor <;> norm_num
  have f2 : ⌊√(61 : ℝ)⌋₊ = 7 := by
    rw [Nat.floor_eq_iff (Real.sqrt_nonneg _)]
    constructor
    · rw [Real.le_sqrt' (by norm_num)]
      norm_num
    · rw [Real.sqrt_lt' (by norm_num)]
      norm_num
  have c61 : Nat.primeCounting 61 = 18 := by decide
  have c7 : Nat.primeCounting 7 = 4 := by decide
  have hp : primeProd 7 = 8 / 35 := by
    unfold primeProd
    rw [show (Finset.range (7 + 1)).filter Nat.Prime = {2, 3, 5, 7} from by decide]
    norm_num
  unfold d primeCount
  rw [f1, f2, hp, c61, c7]
  norm_num

/-! ## Property 2 and the Remark: the limit (lines 3342–3376; `page75.jpg`) -/

/-- **Notebook lines 3371–3376.** "`lt_{x→∞} ∏_{i=1}^{P(√x)} (1 − 1/Pᵢ) = k` (constant). By the formula of
`ζ(x)`, we can say that `k = 1/ζ(1)` … `= 1/(1 + 1/2 + 1/3 + … ∞) = 1/∞ = 0`": the product of `1 − 1/p` over
the primes up to `N` tends to 0.

Known as: Euler 1737 (the divergence of the sum of the reciprocals of the primes); Mertens 1874 gives the rate
`e^(−γ)/ln N`.

*Faithfulness: STATEMENT ONLY. The notebook's reason is Euler's own heuristic: the product formula for `ζ`
(lines 2230–2949, another file) put at `s = 1`, where the series diverges. Proved here from the library's
theorem that `Σ 1/p` diverges, with `1 − t ≤ e^(−t)`.* -/
theorem tendsto_primeProd : Tendsto primeProd atTop (𝓝 0) := by
  set g : ℕ → ℝ := Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) with hg
  have hg0 : ∀ i, 0 ≤ g i := fun i => Set.indicator_nonneg (fun n _ => by positivity) i
  have hgv : ∀ i, g i = if i.Prime then (1 : ℝ) / i else 0 := by
    intro i
    by_cases hp : i.Prime
    · simp [hg, hp]
    · simp [hg, hp]
  have hg1 : ∀ i, g i ≤ 1 := by
    intro i
    rw [hgv]
    by_cases hp : i.Prime
    · simp only [hp, ↓reduceIte]
      have : (1 : ℝ) ≤ i := by exact_mod_cast hp.one_lt.le
      exact (div_le_one (by linarith)).mpr this
    · simp only [hp, ↓reduceIte]
      norm_num
  have hS : Tendsto (fun n => ∑ i ∈ Finset.range n, g i) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hg0).mp not_summable_one_div_on_primes
  have hrepr : ∀ N, primeProd N = ∏ i ∈ Finset.range (N + 1), (1 - g i) := by
    intro N
    unfold primeProd
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    rw [hgv]
    by_cases hp : i.Prime
    · simp [hp]
    · simp [hp]
  have hle : ∀ N, primeProd N ≤ Real.exp (-∑ i ∈ Finset.range (N + 1), g i) := by
    intro N
    rw [hrepr, ← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro i _
      linarith [hg1 i]
    · intro i _
      have := Real.add_one_le_exp (-g i)
      linarith
  have hnn : ∀ N, 0 ≤ primeProd N := by
    intro N
    rw [hrepr]
    exact Finset.prod_nonneg fun i _ => by linarith [hg1 i]
  have hlim : Tendsto (fun N : ℕ => Real.exp (-∑ i ∈ Finset.range (N + 1), g i)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hS.comp (tendsto_add_atTop_nat 1))
  exact squeeze_zero hnn hle hlim

/-- `P(x)/x → 0`: the primes have density 0 (Legendre 1808). From the library's form of Chebyshev's bound
`P(x) ≤ (log 4 + ε)·x/log x`. -/
theorem tendsto_primeCount_div : Tendsto (fun x : ℝ => (primeCount x : ℝ) / x) atTop (𝓝 0) := by
  have h := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  have hlim : Tendsto (fun x : ℝ => (Real.log 4 + 1) / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact div_nonneg (Nat.cast_nonneg _) hx.le
  · filter_upwards [h, eventually_gt_atTop 1] with x hx hx1
    have hx0 : 0 < x := by linarith
    rw [div_le_iff₀ hx0]
    have e : (Real.log 4 + 1) / Real.log x * x = (Real.log 4 + 1) * x / Real.log x := by ring
    rw [e]
    exact hx

/-- **Notebook lines 3369–3370, the Remark.** "Similarly we can prove `lt_{x→∞} (P(x) − P(√x))/x = 0`."

*Faithfulness: STATEMENT ONLY. "Similarly" refers to the argument of property 2, which is not valid (see
`d_tendsto_zero`). True; proved from `P(x)/x → 0`.* -/
theorem remark_limit :
    Tendsto (fun x : ℝ => ((primeCount x : ℝ) - (primeCount (√x) : ℝ)) / x) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_primeCount_div
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have h1 : √x ≤ x := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have h2 : primeCount (√x) ≤ primeCount x := Nat.monotone_primeCounting (Nat.floor_mono h1)
    have h3 : (primeCount (√x) : ℝ) ≤ primeCount x := by exact_mod_cast h2
    exact div_nonneg (by linarith) (by linarith)
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have h3 : (0 : ℝ) ≤ primeCount (√x) := Nat.cast_nonneg _
    exact div_le_div_of_nonneg_right (by linarith) hx.le

/-- **Notebook lines 3346–3362 (property 2) and lines 3371–3376.** "2) `d(x)` approaches a constant quantity as `x`
approaches infinity, i.e. `lt_{x→∞} d(x) = k` where `k` is constant"; "Thus `lt_{x→∞} d(x) = 1/ζ(1) = … = 0`."

The statement is true. The notebook's proof of property 2 is not a proof: it starts "Now if `lt d(x) = k`
(constant), `d/dx{lt d(x)} = 0`", moves the derivative inside the limit, and finds `lt d′(x) = 0` by L'Hôpital's
rule applied to the step function `P(x)`. That assumes the limit exists, and `d′(x) → 0` would not give a limit
in any case (the derivative of `log x` tends to 0).

*Faithfulness: GAP FILLED. The existence of the limit is not proved in the notebook. Filled from the
library: `tendsto_primeProd` and `remark_limit`.* -/
theorem d_tendsto_zero : Tendsto d atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => primeProd ⌊√x⌋₊) atTop (𝓝 0) :=
    tendsto_primeProd.comp (tendsto_nat_floor_atTop.comp Real.tendsto_sqrt_atTop)
  have h2 := h1.sub remark_limit
  rw [sub_zero] at h2
  exact h2

end Rediscovery.V3.CoprimeDeviation2928
