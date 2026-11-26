import Mathlib

/-!
# Volume 3, lines 4264–4318: "Part 2 Continuous Series" of "Chapter 12 Series revisited", and the
"Continuous equation"

Notebook: `diary/volume_3/advanced_mathematics.md` lines 4264–4318. Scans: `diary3/page95.jpg`, `page96.jpg`
(Wednesday 11 / Thursday 12 August; read), `page97.jpg` (left-hand page, Friday 13 August, first two lines;
read).

**What Part 1 set up** (lines 4197–4257, `L3732_SeriesRevisited.lean`, another file). A *series* is a
sequence given by a rule `T_n = Σ_{i=1}^{r} a_i T_{n−i}` (`n > r`) and its first `r` terms; its closed form is
`T_n = Σ b_i k_iⁿ` with the `k_i` the roots of `a_r + a_{r−1}x + … + a_1 x^{r−1} − x^r = 0`.

**What a "continuous series" is.** Part 2 replaces the sum over the `r` earlier terms by an integral over an
interval of length `r` of earlier values:

> `T(n) = ∫₀^r f(x) T(n − x) dx` for `n > r`, and `T(n) = φ(n)` for `0 ≤ n ≤ r`,

with `n, r` real ("Here n, r ∈ R whereas in earlier cases n, r ∈ N in case of discrete series"). The weights
`a_i` have become a weight function `f`, and the `r` starting terms a starting function `φ` on `[0, r]`. In
modern terms this is a linear **Volterra integral equation of convolution type with a finite delay**
(`T(n) = ∫_{n−r}^{n} f(n − x) T(x) dx`, the notebook's own second form), with an initial function on an
interval, as in the "method of steps" for delay equations. For `f = 1` the rule differentiates to the delay
differential equation `T′(n) = T(n) − T(n − r)`; the notebook does not take that step.

It is **not** an extension of a sum formula to non-integer limits, and no Gamma function appears.

What is formalized:

* the change of variable to the second form, and the splitting of the integral at `dr` (identities of
  integrals, exact);
* the special case `f = 1` on `r < n ≤ 2r` and the step formula;
* the continuity claims. The notebook obtains "`φ(r) = ∫₀^r f(x) φ(r − x) dx` in case of continuous function
  `T(n)`" by putting `n = r` in the rule, that is, by taking a limit under the integral sign. That step is
  justified when `f` is continuous and `T` is integrable on every bounded interval (dominated convergence),
  and under those hypotheses the whole claim "`T` is continuous iff `φ` is continuous and
  `Lt_{n→r⁺} T(n) = φ(r)`; otherwise continuous everywhere except at `n = r`" is proved here.

Not in the notebook, added as a check that the definition is not empty: `exponential_solution` (the
function `kⁿ` is a continuous series when `∫₀^r f(x) k^{−x} dx = 1`, the continuous form of the
characteristic equation).

| Notebook | Meaning | Lean |
|---|---|---|
| `T(n)`, `n ∈ R` | the continuous series | `T : ℝ → ℝ` |
| `f(x)` | the weight (kernel) | `f : ℝ → ℝ` |
| `φ(n)`, `0 ≤ n ≤ r` | the starting function | `φ : ℝ → ℝ`, used on `Set.Icc 0 r` |
| `∫₀^r … dx` | integral | `∫ x in (0:ℝ)..r, …` (`intervalIntegral`) |
| `Lt_{n→r⁺}` | limit from the right | `Tendsto T (𝓝[>] r) …` |
| `dr` | a positive number, not an infinitesimal | `dr : ℝ` |
-/

namespace Rediscovery.V3.ContinuousSeries

open MeasureTheory intervalIntegral Set Filter Topology

/-! ## The definition (lines 4265–4269, 4274) -/

/-- **Notebook lines 4265–4269.** "If instead of T_n = Σ_{i=1}^{r} a_i T_{n−i}, n > r, we have
T(n) = ∫₀^r f(x) T(n − x) dx, n > r; = φ(n), 0 ≤ n ≤ r, where φ(n) is a function of n": `T` is the
continuous series with weight `f`, starting function `φ` and span `r`. -/
def IsContinuousSeries (f φ : ℝ → ℝ) (r : ℝ) (T : ℝ → ℝ) : Prop :=
  (∀ n ∈ Icc 0 r, T n = φ n) ∧ ∀ n, r < n → T n = ∫ x in (0 : ℝ)..r, f x * T (n - x)

/-! ## The second form, and the splitting at `dr` (lines 4281–4283, 4307–4309; `page96.jpg`) -/

/-- **Notebook lines 4307–4309 (scan).** "Note: We can write ∫₀^r f(x) T(n − x) dx or
T(n) = ∫_{n−r}^{n} f(n − x) T(x) dx. This form is more useful in finding the soln of T(n)."

True for every pair of functions (when the integrand is not integrable both sides are 0 in Lean).

*Faithfulness: FAITHFUL (the change of variable `x → n − x`).* -/
theorem other_form (f T : ℝ → ℝ) (r n : ℝ) :
    ∫ x in (0 : ℝ)..r, f x * T (n - x) = ∫ x in (n - r)..n, f (n - x) * T x := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := r)
    (fun y => f (n - y) * T y) n
  simp only [sub_sub_cancel, sub_zero] at h
  exact h

/-- **Notebook lines 4281–4283.** "In general, T(r + dr) = ∫₀^{dr} f(x) T(r + dr − x) dx + ∫_{dr}^{r} f(x) T(r
+ dr − x) dx = ∫₀^{dr} f(dr − x) T(r + x) dx + ∫_{dr}^{r} f(r + dr − x) T(x) dx."

The two pieces must each be integrable; the notebook takes that for granted.

*Faithfulness: FAITHFUL (split at `dr`, then the two changes of variable of the page).* -/
theorem split_at_dr (f T : ℝ → ℝ) {r dr : ℝ}
    (h1 : IntervalIntegrable (fun x => f x * T (r + dr - x)) volume 0 dr)
    (h2 : IntervalIntegrable (fun x => f x * T (r + dr - x)) volume dr r) :
    ∫ x in (0 : ℝ)..r, f x * T (r + dr - x)
      = (∫ x in (0 : ℝ)..dr, f (dr - x) * T (r + x))
        + ∫ x in dr..r, f (r + dr - x) * T x := by
  -- "∫₀^{dr} + ∫_{dr}^{r}"
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  congr 1
  · -- first piece: `x → dr − x`
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := dr)
      (fun y => f (dr - y) * T (r + y)) dr
    simp only [sub_sub_cancel, sub_zero, sub_self] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun x _ => ?_
    show f x * T (r + dr - x) = f x * T (r + (dr - x))
    rw [add_sub_assoc]
  · -- second piece: `x → r + dr − x`
    have h := intervalIntegral.integral_comp_sub_left (a := dr) (b := r)
      (fun y => f (r + dr - y) * T y) (r + dr)
    simp only [sub_sub_cancel, add_sub_cancel_left, add_sub_cancel_right] at h
    exact h

/-! ## The special case `f = 1` (lines 4286–4303; `page96.jpg`) -/

/-- **Notebook lines 4286–4294.** "Special case: f(x) = 1 ∴ T(r + dr) = ∫₀^{dr} T(r + x) dx + ∫_{dr}^{r} T(x)
dx = ∫₀^{dr} T(r + x) dx + ∫_{dr}^{r} φ(x) dx if dr > 0 = ∫_r^{r+dr} T(x) dx + ∫_{dr}^{r} φ(x) dx. Taking n =
r + dr, we have T(n) = ∫_r^n T(x) dx + ∫_{n−r}^{r} φ(x) dx if n − r ≤ r ⟹ n ≤ 2r."

In modern terms: on `(r, 2r]` the series solves a Volterra equation of the second kind whose known term is
`∫_{n−r}^{r} φ`.

*Faithfulness: FAITHFUL, DETAIL ADDED (`T` must be integrable on bounded intervals for the integral to be
split; the notebook does not say so).* -/
theorem special_case {φ T : ℝ → ℝ} {r n : ℝ} (hT : IsContinuousSeries (fun _ => 1) φ r T)
    (hint : ∀ a b, IntervalIntegrable T volume a b) (hrn : r < n) (hn : n ≤ 2 * r) :
    T n = (∫ x in r..n, T x) + ∫ x in (n - r)..r, φ x := by
  rw [hT.2 n hrn, other_form]
  simp only [one_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (n - r) r) (hint r n), add_comm]
  congr 1
  -- on `[n − r, r]` the series is `φ`
  refine intervalIntegral.integral_congr fun x hx => hT.1 x ?_
  rw [uIcc_of_le (by linarith)] at hx
  exact ⟨by linarith [hx.1], hx.2⟩

/-- **Notebook lines 4299–4301 (scan).** "In general, if dr < r, then
T(n + dr) = ∫₀^{dr} T(n + x) dx + ∫_{dr}^{r} T(n − r + x) dx = ∫_n^{n+dr} T(x) dx + ∫_{dr}^{r} T(n − r + x) dx."
(Still `f = 1`.) Both forms are given. The condition `dr < r` is not needed.

*Faithfulness: FAITHFUL, DETAIL ADDED (integrability, as above).* -/
theorem step_formula {φ T : ℝ → ℝ} {r n dr : ℝ} (hT : IsContinuousSeries (fun _ => 1) φ r T)
    (hint : ∀ a b, IntervalIntegrable T volume a b) (hrn : r < n + dr) :
    T (n + dr) = (∫ x in (0 : ℝ)..dr, T (n + x)) + ∫ x in dr..r, T (n - r + x) ∧
    T (n + dr) = (∫ x in n..(n + dr), T x) + ∫ x in dr..r, T (n - r + x) := by
  have e1 : ∫ x in (0 : ℝ)..dr, T (n + x) = ∫ x in n..(n + dr), T x := by
    rw [intervalIntegral.integral_comp_add_left (fun x => T x) n, add_zero]
  have e2 : ∫ x in dr..r, T (n - r + x) = ∫ x in (n + dr - r)..n, T x := by
    rw [intervalIntegral.integral_comp_add_left (fun x => T x) (n - r)]
    congr 1 <;> ring
  have key : T (n + dr) = (∫ x in n..(n + dr), T x) + ∫ x in (n + dr - r)..n, T x := by
    rw [hT.2 _ hrn, other_form]
    simp only [one_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (n + dr - r) n) (hint n (n + dr)),
      add_comm]
  exact ⟨by rw [e1, e2]; exact key, by rw [e2]; exact key⟩

/-- **Notebook lines 4302–4303 as written are false.** "s.t if mr < n ≤ (m+1)r then
mr < n − r + x ≤ (m+1)r" (for the `x` of the second integral, `dr ≤ x ≤ r`). With `m = 1`, `r = 1`,
`n = 3/2`, `x = 1/4`: `n − r + x = 3/4`, which is not above `mr = 1`. -/
theorem range_claim_false :
    ¬ ∀ (m : ℕ) (r n x : ℝ), 0 < r → 0 < x → x ≤ r → m * r < n → n ≤ (m + 1) * r →
      m * r < n - r + x ∧ n - r + x ≤ (m + 1) * r := by
  intro h
  have := (h 1 1 (3 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1
  norm_num at this

/-- **Notebook lines 4302–4303, corrected.** For `0 < x ≤ r` the point `n − r + x` lies in the interval
of `n` or in the one before it: `(m − 1)r < n − r + x ≤ (m + 1)r`. (So the second integral uses values of
`T` already known from the earlier interval, and values up to `n`.)

*Faithfulness: CORRECTED (see `range_claim_false`).* -/
theorem range_claim_corrected {m : ℕ} {r n x : ℝ} (hx : 0 < x) (hxr : x ≤ r) (h1 : m * r < n)
    (h2 : n ≤ (m + 1) * r) : (m - 1) * r < n - r + x ∧ n - r + x ≤ (m + 1) * r := by
  constructor <;> nlinarith

/-! ## Continuity (lines 4270–4277; `page95.jpg`, right-hand page)

"then T(n) is a continuous function iff 1) φ is continuous in [0, r] and 2) Lt_{n→r⁺} T(n) = φ(r) =
Lt_{n→r⁻} φ(n). Otherwise, T(n) is continuous everywhere except at n = r (if (2) is not valid). …
2) We have Lt_{n→r⁺} T(n) = φ(r) = T(r) = ∫₀^r f(x) T(r − x) dx ∴ φ(r) = ∫₀^r f(x) φ(r − x) dx in case of
continuous function T(n)."

No proof is given. The hypotheses under which it is proved here: the weight `f` is continuous, and `T` is
integrable on every bounded interval. -/

/-- The right-hand side of the rule, `n ↦ ∫₀^r f(x) T(n − x) dx`, is a continuous function of `n` when `f`
is continuous and `T` is integrable on bounded intervals. This is the fact behind every continuity claim
of the notebook; it is the "limit under the integral sign" that the notebook takes without comment
(dominated convergence, in the second form `∫_{n−r}^{n} f(n − x) T(x) dx`). -/
theorem rule_continuous {f T : ℝ → ℝ} (r : ℝ) (hf : Continuous f)
    (hint : ∀ a b, IntervalIntegrable T volume a b) :
    Continuous fun n : ℝ => ∫ x in (0 : ℝ)..r, f x * T (n - x) := by
  have hform : (fun n : ℝ => ∫ x in (0 : ℝ)..r, f x * T (n - x))
      = fun n : ℝ =>
        (∫ x in (0 : ℝ)..n, f (n - x) * T x) - ∫ x in (0 : ℝ)..(n - r), f (n - x) * T x := by
    funext n
    rw [other_form]
    have hi : ∀ a b : ℝ, IntervalIntegrable (fun x => f (n - x) * T x) volume a b := fun a b =>
      (hint a b).continuousOn_mul (hf.comp (continuous_const.sub continuous_id)).continuousOn
    rw [intervalIntegral.integral_interval_sub_left (hi 0 n) (hi 0 (n - r))]
  rw [hform]
  -- the primitive `(n, b) ↦ ∫₀^b f(n − x) T(x) dx` is continuous at every point
  have key : ∀ n₀ b₀ : ℝ, ContinuousAt
      (fun p : ℝ × ℝ => ∫ x in (0 : ℝ)..p.2, f (p.1 - x) * T x) (n₀, b₀) := by
    intro n₀ b₀
    have h1 : min 0 b₀ ≤ 0 := min_le_left _ _
    have h2 : (0 : ℝ) ≤ max 0 b₀ := le_max_left _ _
    have h3 : min 0 b₀ ≤ b₀ := min_le_right _ _
    have h4 : b₀ ≤ max 0 b₀ := le_max_right _ _
    have hab : min 0 b₀ - 1 < max 0 b₀ + 1 := by linarith
    -- `f` is bounded on the bounded interval where `n − x` can lie
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := n₀ - 1 - (max 0 b₀ + 1))
      (b := n₀ + 1 - (min 0 b₀ - 1))).exists_bound_of_continuousOn hf.continuousOn
    exact intervalIntegral.continuousAt_parametric_primitive_of_dominated
      (F := fun n x => f (n - x) * T x) (μ := volume) (x₀ := n₀) (a₀ := 0) (b₀ := b₀)
      (fun t => M * ‖T t‖) (min 0 b₀ - 1) (max 0 b₀ + 1)
      (fun n => (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        (intervalIntegrable_iff.mp (hint _ _)).aestronglyMeasurable)
      (by
        filter_upwards [Metric.ball_mem_nhds n₀ one_pos] with n hn
        rw [ae_restrict_iff' measurableSet_uIoc]
        refine Eventually.of_forall fun t ht => ?_
        rw [uIoc_of_le hab.le] at ht
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hn
        have hmem : n - t ∈ Icc (n₀ - 1 - (max 0 b₀ + 1)) (n₀ + 1 - (min 0 b₀ - 1)) :=
          ⟨by linarith [ht.2, hn.1], by linarith [ht.1, hn.2]⟩
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hM _ hmem) (norm_nonneg _))
      (((hint _ _).norm).const_mul M)
      (Eventually.of_forall fun t =>
        ((hf.comp (continuous_id.sub continuous_const)).mul continuous_const).continuousAt)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ Real.volume_singleton
  rw [continuous_iff_continuousAt]
  intro n₀
  have c1 : ContinuousAt (fun n : ℝ => ∫ x in (0 : ℝ)..n, f (n - x) * T x) n₀ :=
    ContinuousAt.comp (f := fun n : ℝ => (n, n)) (key n₀ n₀)
      (continuous_id.prodMk continuous_id).continuousAt
  have c2 : ContinuousAt (fun n : ℝ => ∫ x in (0 : ℝ)..(n - r), f (n - x) * T x) n₀ :=
    ContinuousAt.comp (f := fun n : ℝ => (n, n - r)) (key n₀ (n₀ - r))
      (continuous_id.prodMk (continuous_id.sub continuous_const)).continuousAt
  exact c1.sub c2

/-- **Notebook line 4273.** "Otherwise, T(n) is continuous everywhere except at n = r": to the right of
`r` a continuous series is always continuous (whatever `φ` is), because there it equals the right-hand
side of its rule.

*Faithfulness: STATEMENT ONLY (no proof in the notebook; hypotheses added: `f` continuous, `T` integrable
on bounded intervals).* -/
theorem continuousOn_Ioi {f φ T : ℝ → ℝ} {r : ℝ} (hT : IsContinuousSeries f φ r T)
    (hf : Continuous f) (hint : ∀ a b, IntervalIntegrable T volume a b) :
    ContinuousOn T (Ioi r) :=
  (rule_continuous r hf hint).continuousOn.congr fun n hn => hT.2 n hn

/-- **Notebook lines 4272–4273, 4275–4276.** The value of "Lt_{n→r⁺} T(n)": it is
`∫₀^r f(x) φ(r − x) dx`, whether or not `T` is continuous at `r`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook writes "Lt_{n→r⁺} T(n) = … = ∫₀^r f(x) T(r − x) dx",
putting `n = r` in the rule; the passage to the limit under the integral is `rule_continuous`.* -/
theorem tendsto_right {f φ T : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) (hT : IsContinuousSeries f φ r T)
    (hf : Continuous f) (hint : ∀ a b, IntervalIntegrable T volume a b) :
    Tendsto T (𝓝[>] r) (𝓝 (∫ x in (0 : ℝ)..r, f x * φ (r - x))) := by
  have h3 : Tendsto (fun n : ℝ => ∫ x in (0 : ℝ)..r, f x * T (n - x)) (𝓝[>] r)
      (𝓝 (∫ x in (0 : ℝ)..r, f x * T (r - x))) :=
    (rule_continuous r hf hint).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  -- under the integral at `n = r` only values of `T` on `[0, r]` occur, where `T = φ`
  have e : ∫ x in (0 : ℝ)..r, f x * T (r - x) = ∫ x in (0 : ℝ)..r, f x * φ (r - x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hr] at hx
    show f x * T (r - x) = f x * φ (r - x)
    rw [hT.1 (r - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with n hn
  exact (hT.2 n hn).symm

/-- **Notebook lines 4275–4277, Note 2.** "We have Lt_{n→r⁺} T(n) = φ(r) = T(r) = ∫₀^r f(x) T(r − x) dx
∴ φ(r) = ∫₀^r f(x) φ(r − x) dx in case of continuous function T(n)."

*Faithfulness: FAITHFUL, DETAIL ADDED (the limit under the integral, as in `tendsto_right`).* -/
theorem continuity_condition {f φ T : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hT : IsContinuousSeries f φ r T) (hf : Continuous f)
    (hint : ∀ a b, IntervalIntegrable T volume a b) (hTc : ContinuousWithinAt T (Ici r) r) :
    φ r = ∫ x in (0 : ℝ)..r, f x * φ (r - x) := by
  have h1 : Tendsto T (𝓝[>] r) (𝓝 (T r)) :=
    hTc.tendsto.mono_left (nhdsWithin_mono r Ioi_subset_Ici_self)
  rw [← hT.1 r ⟨hr, le_rfl⟩]
  exact tendsto_nhds_unique h1 (tendsto_right hr hT hf hint)

/-- **Notebook lines 4270–4273.** "T(n) is a continuous function iff i) φ is continuous in [0, r] and
ii) Lt_{n→r⁺} T(n) = φ(r) = Lt_{n→r⁻} φ(n)", with ii) in the form of Note 2: `φ(r) = ∫₀^r f(x) φ(r − x) dx`.
So continuity of the whole series is a condition on the starting function alone.

*Faithfulness: STATEMENT ONLY (stated without proof in the notebook; proved here for a continuous weight `f`
and `T` integrable on bounded intervals).* -/
theorem continuous_iff {f φ T : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hT : IsContinuousSeries f φ r T)
    (hf : Continuous f) (hint : ∀ a b, IntervalIntegrable T volume a b) :
    ContinuousOn T (Ici 0) ↔
      ContinuousOn φ (Icc 0 r) ∧ φ r = ∫ x in (0 : ℝ)..r, f x * φ (r - x) := by
  have hlim := tendsto_right hr.le hT hf hint
  have hTr : T r = φ r := hT.1 r ⟨hr.le, le_rfl⟩
  constructor
  · intro hc
    refine ⟨(hc.mono Icc_subset_Ici_self).congr fun n hn => (hT.1 n hn).symm, ?_⟩
    have h1 : Tendsto T (𝓝[>] r) (𝓝 (T r)) :=
      (hc r hr.le).tendsto.mono_left (nhdsWithin_mono r fun x hx => le_trans hr.le (le_of_lt hx))
    rw [← hTr]
    exact tendsto_nhds_unique h1 hlim
  · rintro ⟨hφ, hval⟩ n hn
    rcases lt_trichotomy n r with h | h | h
    · -- to the left of `r`: `T` is `φ`
      have h1 : ContinuousWithinAt T (Icc 0 r) n :=
        (hφ n ⟨hn, h.le⟩).congr (fun y hy => hT.1 y hy) (hT.1 n ⟨hn, h.le⟩)
      refine h1.mono_of_mem_nhdsWithin ?_
      have : Ici (0 : ℝ) ∩ Iio r ∈ 𝓝[Ici 0] n := inter_mem_nhdsWithin _ (Iio_mem_nhds h)
      exact mem_of_superset this fun y hy => ⟨hy.1, le_of_lt hy.2⟩
    · -- at `r`: from the left through `φ`, from the right through the limit
      subst h
      have hl : ContinuousWithinAt T (Icc 0 n) n :=
        (hφ n ⟨hn, le_rfl⟩).congr (fun y hy => hT.1 y hy) hTr
      have hr' : ContinuousWithinAt T (Ioi n) n := by
        show Tendsto T (𝓝[>] n) (𝓝 (T n))
        rw [hTr, hval]
        exact hlim
      have hu : Ici (0 : ℝ) = Icc 0 n ∪ Ioi n := by
        ext y
        simp only [mem_Ici, mem_union, mem_Icc, mem_Ioi]
        constructor
        · intro hy
          rcases le_or_gt y n with h' | h'
          · exact Or.inl ⟨hy, h'⟩
          · exact Or.inr h'
        · rintro (h' | h')
          · exact h'.1
          · exact le_trans hn (le_of_lt h')
      rw [hu]
      exact hl.union hr'
    · -- to the right of `r`
      exact ((continuousOn_Ioi hT hf hint).continuousAt (Ioi_mem_nhds h)).continuousWithinAt

/-! ## A check that the definition is not empty (not in the notebook) -/

/-- **Not in the notebook.** The continuous form of "`T_n = kⁿ` when `k` is a root of the characteristic
equation": if `∫₀^r f(x) k^{−x} dx = 1` then `T(n) = kⁿ` satisfies the rule `T(n) = ∫₀^r f(x) T(n − x) dx`
for every `n`. (In the discrete case the condition reads `Σ a_i k^{−i} = 1`, which is the equation of line
4212 divided by `k^r`.) -/
theorem exponential_solution {f : ℝ → ℝ} {r k : ℝ} (hk : 0 < k)
    (h : ∫ x in (0 : ℝ)..r, f x * k ^ (-x) = 1) (n : ℝ) :
    k ^ n = ∫ x in (0 : ℝ)..r, f x * k ^ (n - x) := by
  have e : ∀ x : ℝ, f x * k ^ (n - x) = k ^ n * (f x * k ^ (-x)) := by
    intro x
    rw [sub_eq_add_neg, Real.rpow_add hk]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, h, mul_one]

/-- **Not in the notebook.** A constant is a continuous series with weight 1 and span 1. -/
theorem constant_example (c : ℝ) : IsContinuousSeries (fun _ => 1) (fun _ => c) 1 (fun _ => c) := by
  refine ⟨fun n _ => rfl, fun n _ => ?_⟩
  simp

/-! ## "Related Topic: Continuous equation" (lines 4310–4318; `page96.jpg`, `page97.jpg`) -/

/-- **Notebook lines 4310–4318 (scan).** "We know a polynomial eqⁿ is of the form a₀xⁿ + a₁x^{n−1} + … + a_n =
0. In continuous form, we can write ∫₀ⁿ a(r) x^r dr = 0 where a(x) is a continuous fⁿ in [0, n]." The
coefficients `a_i` become a coefficient function `a(r)` and the powers `xⁱ` the real powers `x^r`, `x > 0`.

A definition only: the notebook says nothing more about it. In modern terms, with `x = e^s`, the left-hand
side is a finite Laplace transform of `a`. -/
def IsRootOfContinuousEquation (a : ℝ → ℝ) (n x : ℝ) : Prop :=
  0 < x ∧ ∫ r in (0 : ℝ)..n, a r * x ^ r = 0

end Rediscovery.V3.ContinuousSeries
