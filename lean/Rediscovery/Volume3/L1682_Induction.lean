import Mathlib

/-!
# Volume 3, lines 1917–2153: "Chapter 6. Principle of Mathematical Induction in proving Theorems (An useful technique in Proving inequalities)"

Notebook: `diary/volume_3/advanced_mathematics.md` lines 1917–2153. The quotations are as on the page.

This file follows the pages. On the left of `page44.jpg` nine lines that put the technique in general terms
are crossed out; they are not formalized.

## The chapter

The chapter proposes a way of doing the induction step of an inequality `P(n) : f(a₁, …, a_n) ≥ g(a₁, …, a_n)`:

1. write the hypothesis `P(r)` as `k₁ ≥ k₂` (left side `k₁`, right side `k₂`);
2. write `P(r+1)` in terms of `k₁`, `k₂` and the new number `a = a_{r+1}`;
3. replace `k₁` by `k₂` (allowed when the left side increases with `k₁`), so that only `k₂` and `a` remain;
4. choose `c` (the right side) and `y` (the left side), hold `c` constant, so that `a` becomes a function of
   `k₂`, and find the least value of `y` as `k₂` varies by `dy/dk₂ = 0`, `d²y/dk₂² > 0`;
5. check that this least value is at least the right side.

It is the method of Volume 2, lines 805–826 (GM ≥ HM), now stated as a general technique with three samples.
Step 4 is where care is needed: a stationary point with positive second derivative is a least value *on the
whole range* when the second derivative is positive on the whole range (convexity). That is what
`min_of_deriv2_nonneg` says, and what the Lean proofs of the samples use.

| Sample | Statement | Notebook's minimisation | Here |
|---|---|---|---|
| 1 | AM ≥ GM | `y = r k₂ + c/k₂^r`: both derivatives written out, `d²y/dk₂² > 0` for all `k₂ > 0` | followed (`amgm_step`, `am_ge_gm`) |
| 2 | GM ≥ HM | `y = k₂^r/(c − r/k₂)`: "dy/dk₂ = 0 gives c = (r+1)/k₂ … and d²y/dk₂² > 0", not computed | stationary point followed; the minimum is a gap, filled from Sample 1 (`gmhm_step`) |
| 3 | `(2n/(n−1)) Σ_{i<j} a_i a_j ≤ (Σ a_m)²` | "New method": `y = 2cr√k₂ − (r+1)k₂`, a maximum; and an "Orthodox method" (completing a square) | both followed (`sample3_new_method`, `sample3_orthodox`, `sample3`) |

The chapter ends with the principle of induction for statements with two parameters, for all integers, and
"for all n ∈ R". The last is not valid as stated (`real_induction_as_stated_fails`); what its worked example
actually uses is valid (`real_induction_additive`), but the example assumes the rule it is proving for small
exponents.

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `P(n)` | the statement for `n` numbers | the statement of the theorem, by `Nat.le_induction` |
| `k₁`, `k₂` | left and right side of `P(r)` | `k₁`, `k₂` |
| `a = a_{r+1}` | the new number | `a r` (the numbers are `a 0, a 1, …`) |
| `(…)^{1/n}` | `n`th root | real power `x ^ ((n : ℝ)⁻¹)` |
| `Σ_{i≠j} a_i a_j` | the sum over the pairs `i < j` (so that `P(2)` reads `4a₁a₂ ≤ (a₁+a₂)²`) | `pairSum a n` |
| `√k₂` in Sample 3 | `a₁ + … + a_r` | `s`, with `k₂ = s²` |
-/

namespace Rediscovery.V3.Induction

open Finset Filter Topology

/-! ## Step 6 of the technique: "d²y/dk₂² > 0 implies minimum" (line 1994) -/

/-- **Notebook lines 1993–1996.** "We find dy/dk₂ and d²y/dk₂² and equate dy/dk₂ = 0 … for extreme value
of y. Now d²y/dk₂² > 0 implies y is minimum and otherwise maximum … ∴ y ≥ t₅(c)".

As the technique uses it, the stationary value has to be the least value of `y` over the whole range of
`k₂`, not only near the stationary point. That holds when the second derivative is `≥ 0` on the whole
range (here: all `x > 0`), and this is the form proved: if `f' = df/dx`, `f'' = df'/dx ≥ 0` for all
`x > 0` and `f'(x₀) = 0`, then `f(x₀) ≤ f(x)` for all `x > 0`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook states the second-derivative test; the condition "on
the whole range" is added (it holds in Samples 1 and 3, where the second derivative is written out). Proved
through convexity (library).* -/
theorem min_of_deriv2_nonneg {f f' f'' : ℝ → ℝ}
    (hf' : ∀ x, 0 < x → HasDerivAt f (f' x) x) (hf'' : ∀ x, 0 < x → HasDerivAt f' (f'' x) x)
    (hpos : ∀ x, 0 < x → 0 ≤ f'' x) {x₀ : ℝ} (hx₀ : 0 < x₀) (h0 : f' x₀ = 0) :
    ∀ x, 0 < x → f x₀ ≤ f x := by
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0) (f' := f') (f'' := f'')
    · intro x hx
      exact (hf' x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx ⊢
      exact (hf' x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioi] at hx ⊢
      exact (hf'' x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      exact hpos x hx
  intro x hx
  rcases lt_trichotomy x x₀ with h | h | h
  · have h1 := hconv.slope_le_of_hasDerivAt (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr hx₀) h (hf' x₀ hx₀)
    rw [h0, slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at h1
    linarith
  · rw [h]
  · have h1 := hconv.le_slope_of_hasDerivAt (Set.mem_Ioi.mpr hx₀) (Set.mem_Ioi.mpr hx) h (hf' x₀ hx₀)
    rw [h0, slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at h1
    linarith

/-- **Notebook line 1994, "and otherwise maximum".** The same for a second derivative `≤ 0` on the whole
range: the stationary value is the greatest value. -/
theorem max_of_deriv2_nonpos {f f' f'' : ℝ → ℝ}
    (hf' : ∀ x, 0 < x → HasDerivAt f (f' x) x) (hf'' : ∀ x, 0 < x → HasDerivAt f' (f'' x) x)
    (hneg : ∀ x, 0 < x → f'' x ≤ 0) {x₀ : ℝ} (hx₀ : 0 < x₀) (h0 : f' x₀ = 0) :
    ∀ x, 0 < x → f x ≤ f x₀ := by
  intro x hx
  have h := min_of_deriv2_nonneg (f := fun x => -f x) (f' := fun x => -f' x) (f'' := fun x => -f'' x)
    (fun x hx => (hf' x hx).neg) (fun x hx => (hf'' x hx).neg)
    (fun x hx => neg_nonneg.mpr (hneg x hx)) hx₀ (by simp [h0]) x hx
  linarith

/-! ## Sample 1: AM ≥ GM (lines 1937–1975; `page44.jpg` right, `page45.jpg`) -/

/-- **Notebook lines 1948–1955.** "For this let c = k₂^r a and y = r k₂ + a … Now we assume that c remains
same as y varies. ∴ c = k₂^r a ⇒ a = c/k₂^r ∴ y = r k₂ + c/k₂^r": the left side as a function of `k₂` with `c`
held constant. -/
noncomputable def y1 (r : ℕ) (c x : ℝ) : ℝ := r * x + c / x ^ r

/-- **Notebook line 1957.** "Now dy/dk₂ = r − rc/k₂^{r+1} = r(1 − c/k₂^{r+1})".

*Faithfulness: FAITHFUL.* -/
theorem y1_deriv (r : ℕ) (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (y1 r c) (r * (1 - c / x ^ (r + 1))) x := by
  have h1 : HasDerivAt (fun x : ℝ => (r : ℝ) * x) r x := by
    simpa using (hasDerivAt_id x).const_mul (r : ℝ)
  have h2 := (hasDerivAt_const x c).div (hasDerivAt_pow r x) (pow_ne_zero r hx)
  have h3 : HasDerivAt (fun x : ℝ => (r : ℝ) * x + c / x ^ r)
      (r + (0 * x ^ r - c * (r * x ^ (r - 1))) / (x ^ r) ^ 2) x := h1.add h2
  show HasDerivAt (fun x : ℝ => (r : ℝ) * x + c / x ^ r) _ x
  convert h3 using 1
  rcases r with _ | n
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- **Notebook lines 1958–1959.** "and d²y/dk₂² = r(r+1) c/k₂^{r+2} > 0 as (r, c, k₂) > 0".

*Faithfulness: FAITHFUL.* -/
theorem y1_deriv2 (r : ℕ) (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x : ℝ => (r : ℝ) * (1 - c / x ^ (r + 1))) (r * (r + 1) * c / x ^ (r + 2)) x := by
  have h2 := (hasDerivAt_const x c).div (hasDerivAt_pow (r + 1) x) (pow_ne_zero (r + 1) hx)
  have h3 : HasDerivAt (fun x : ℝ => (r : ℝ) * (1 - c / x ^ (r + 1)))
      (r * (0 - (0 * x ^ (r + 1) - c * ((r + 1 : ℕ) * x ^ (r + 1 - 1))) / (x ^ (r + 1)) ^ 2)) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub h2).const_mul (r : ℝ)
  convert h3 using 1
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

/-- **Notebook lines 1947–1968, the reduced form of (2).** "If we can prove (r k₂ + a)/(r+1) ≥
(k₂^r a)^{1/(r+1)}, (2) is proved … ∴ If dy/dk₂ = 0, c = k₂^{r+1} i.e. y is minimum at c = k₂^{r+1} and
minimum value of y is k₂ r + k₂^{r+1}/k₂^r = k₂(r+1) = c^{1/(r+1)}(r+1) ∴ y ≥ (r+1)c^{1/(r+1)} ⇒ y/(r+1) ≥
c^{1/(r+1)} ⇒ (k₂ r + a)/(r+1) ≥ (k₂^r a)^{1/(r+1)}. Thus for every value of k₂^r a, (2) is satisfied."

Stated without the root: `k^r a ≤ ((r k + a)/(r+1))^{r+1}` for `k, a > 0`. This is the weighted AM–GM
inequality for two numbers.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's steps: hold `c = k^r a` fixed, `y = r k + c/k^r`,
stationary at `k₀^{r+1} = c`, least value `(r+1)k₀`. The detail added is why the stationary value is the
least one (`min_of_deriv2_nonneg`: the second derivative is positive for every `k > 0`, as the notebook's
formula shows).* -/
theorem amgm_step (r : ℕ) {k a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    k ^ r * a ≤ ((r * k + a) / (r + 1)) ^ (r + 1) := by
  set c := k ^ r * a with hc
  have hcpos : 0 < c := by positivity
  set k₀ := c ^ (((r + 1 : ℕ) : ℝ)⁻¹) with hk₀
  have hk₀pos : 0 < k₀ := Real.rpow_pos_of_pos hcpos _
  have hk₀pow : k₀ ^ (r + 1) = c := Real.rpow_inv_natCast_pow hcpos.le (Nat.succ_ne_zero r)
  have hmin := min_of_deriv2_nonneg (f := y1 r c) (f' := fun x => r * (1 - c / x ^ (r + 1)))
    (f'' := fun x => r * (r + 1) * c / x ^ (r + 2)) (fun x hx => y1_deriv r c hx.ne')
    (fun x hx => y1_deriv2 r c hx.ne') (fun x hx => by positivity) hk₀pos
    (by simp [hk₀pow, div_self hcpos.ne']) k hk
  have e1 : y1 r c k = r * k + a := by
    unfold y1
    rw [hc, mul_div_cancel_left₀ _ (pow_ne_zero r hk.ne')]
  have e2 : y1 r c k₀ = (r + 1) * k₀ := by
    unfold y1
    rw [← hk₀pow, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero r hk₀pos.ne')]
    ring
  rw [e1, e2] at hmin
  have h3 : k₀ ≤ (r * k + a) / (r + 1) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  calc c = k₀ ^ (r + 1) := hk₀pow.symm
    _ ≤ ((r * k + a) / (r + 1)) ^ (r + 1) := pow_le_pow_left₀ hk₀pos.le h3 _

/-- **Notebook lines 1937–1975, Sample 1.** "To prove P(n) : (Σ_{m=1}^n a_m)/n ≥ (Π_{m=1}^n a_m)^{1/n}
where a_m > 0 i.e. AM ≥ GM. P(1) is obviously true. Let P(r) be true … Let LHS be k₁, RHS be k₂ ∴ k₁ ≥ k₂.
Now P(r+1) in terms of k₁, k₂ and a = a_{r+1} is (k₁r + a)/(r+1) ≥ (k₂^r a)^{1/(r+1)} … (2) … Here k₁ ≥ k₂ ∴
If we can prove (k₂r + a)/(r+1) ≥ (k₂^r a)^{1/(r+1)}, (2) is proved … ∴ P(r+1) is true if P(r) is true. Thus
P(n) is true for all n ∈ N."

**The inequality of the arithmetic and geometric means** (Cauchy, 1821). On the page the statement is of
the two means, so `k₁` is the arithmetic and `k₂` the geometric mean of the first `r` numbers.

*Faithfulness: FAITHFUL, DETAIL ADDED. The induction is the notebook's: `P(r)` as `k₁ ≥ k₂`, `P(r+1)` in
terms of `k₁`, `k₂`, `a`, the replacement of `k₁` by `k₂`, then `amgm_step`.* -/
theorem am_ge_gm (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (n : ℕ) (hn : 1 ≤ n) :
    (∏ i ∈ range n, a i) ^ ((n : ℝ)⁻¹) ≤ (∑ i ∈ range n, a i) / n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have hprod : 0 < ∏ i ∈ range r, a i := Finset.prod_pos fun i _ => ha i
    set k₁ := (∑ i ∈ range r, a i) / r with hk₁
    set k₂ := (∏ i ∈ range r, a i) ^ ((r : ℝ)⁻¹) with hk₂
    have hk₂pos : 0 < k₂ := Real.rpow_pos_of_pos hprod _
    have hk₂pow : k₂ ^ r = ∏ i ∈ range r, a i := Real.rpow_inv_natCast_pow hprod.le (by omega)
    have hstep := amgm_step r hk₂pos (ha r)
    have hle : (r * k₂ + a r) / (r + 1) ≤ (r * k₁ + a r) / (r + 1) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg r)
      linarith
    have hpos2 : 0 ≤ (r * k₂ + a r) / (r + 1) := by
      have := ha r
      positivity
    calc (∏ i ∈ range (r + 1), a i) ^ (((r + 1 : ℕ) : ℝ)⁻¹)
        = (k₂ ^ r * a r) ^ (((r + 1 : ℕ) : ℝ)⁻¹) := by rw [Finset.prod_range_succ, hk₂pow]
      _ ≤ (((r * k₂ + a r) / (r + 1)) ^ (r + 1)) ^ (((r + 1 : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by have := ha r; positivity) hstep (by positivity)
      _ = (r * k₂ + a r) / (r + 1) := Real.pow_rpow_inv_natCast hpos2 (Nat.succ_ne_zero r)
      _ ≤ (r * k₁ + a r) / (r + 1) := hle
      _ = (∑ i ∈ range (r + 1), a i) / ((r + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_range_succ, hk₁, mul_div_cancel₀ _ hr0]
          push_cast
          ring


/-! ## Sample 2: GM ≥ HM (page 46 right; lines 2007–2026)

On the page: "2. To prove P(n) : (Π_{m=1}^n a_m)^{1/n} ≥ n/Σ_{m=1}^n (1/a_m) i.e. GM ≥ HM for n ∈ N … Let y =
k₂^r a and c = r/k₂ + 1/a ⇒ a = 1/(c − r/k₂) ∴ y = k₂^r/(c − r/k₂). dy/dk₂ = 0 gives c = (r+1)/k₂ at y =
k₂^{r+1} (minimum) and d²y/dk₂² > 0 ∴ y^{1/(r+1)} ≥ (r+1)/c or (r+1)/(r/k₂ + 1/a) ≤ (k₂^r a)^{1/(r+1)} ≤ (k₁^r
a)^{1/(r+1)} (∵ k₁ ≥ k₂). Hence P(r+1) is true." This is the proof of Volume 2, lines 805–826, again. -/

/-- **Page 46 right.** "∴ y = k₂^r/(c − r/k₂). dy/dk₂ = 0 gives …": the derivative, which the page does not
write out. `dy/dk₂ = r k₂^r (c k₂ − (r+1))/(c k₂ − r)²`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the derivative is computed here; the page gives only where it
vanishes).* -/
theorem sample2_deriv (r : ℕ) (c : ℝ) {k : ℝ} (hk : k ≠ 0) (hck : c * k - r ≠ 0) :
    HasDerivAt (fun k : ℝ => k ^ r / (c - r / k)) (r * k ^ r * (c * k - (r + 1)) / (c * k - r) ^ 2) k := by
  have hden : c - r / k ≠ 0 := by
    intro h
    apply hck
    field_simp at h
    linarith
  have h1 := (hasDerivAt_const k (r : ℝ)).div (hasDerivAt_id k) hk
  have h2 := (hasDerivAt_const k c).sub h1
  have h3 : HasDerivAt (fun k : ℝ => k ^ r / (c - r / k))
      ((r * k ^ (r - 1) * (c - r / k) - k ^ r * (0 - (0 * k - r * 1) / k ^ 2)) / (c - r / k) ^ 2) k :=
    (hasDerivAt_pow r k).div h2 hden
  convert h3 using 1
  rcases r with _ | n
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    push_cast at hck hden
    field_simp
    ring

/-- **Page 46 right.** "dy/dk₂ = 0 gives c = (r+1)/k₂".

*Faithfulness: FAITHFUL.* -/
theorem sample2_stationary_iff {r : ℕ} (hr : 1 ≤ r) {c k : ℝ} (hk : 0 < k) (hck : c * k - r ≠ 0) :
    r * k ^ r * (c * k - (r + 1)) / (c * k - r) ^ 2 = 0 ↔ c = (r + 1) / k := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  rw [div_eq_zero_iff, eq_div_iff hk.ne']
  constructor
  · rintro (h | h)
    · rcases mul_eq_zero.mp h with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · exact absurd h2 hr'
        · exact absurd h2 (pow_ne_zero r hk.ne')
      · linarith
    · exact absurd ((pow_eq_zero_iff two_ne_zero).mp h) hck
  · intro h
    left
    rw [h]
    ring

/-- **Page 46 right.** "at y = k₂^{r+1} (minimum) … ∴ y^{1/(r+1)} ≥ (r+1)/c": at the stationary point
`a = k₂`, `y = k₂^{r+1}`, and `(r+1)/c = k₂`, so that `y^{1/(r+1)} = (r+1)/c` there.

*Faithfulness: FAITHFUL.* -/
theorem sample2_at_stationary {r : ℕ} {c k : ℝ} (hk : 0 < k) (hc : c = (r + 1) / k) :
    1 / (c - r / k) = k ∧ k ^ r * (1 / (c - r / k)) = k ^ (r + 1) ∧ (r + 1) / c = k := by
  have e1 : 1 / (c - r / k) = k := by
    rw [hc]
    field_simp
    ring
  refine ⟨e1, by rw [e1, pow_succ], ?_⟩
  rw [hc]
  field_simp

/-- **Page 46 right: "and d²y/dk₂² > 0 ∴ y^{1/(r+1)} ≥ (r+1)/c or (r+1)/(r/k₂ + 1/a) ≤ (k₂^r a)^{1/(r+1)}".**
Stated without the root: `((r+1)/(r/k + 1/a))^{r+1} ≤ k^r a` for `k, a > 0`.

**GAP IN THE NOTEBOOK.** The second derivative is asserted to be positive, not computed, and a positive
second derivative at the stationary point gives a least value only nearby. (The same gap as Volume 2, lines
816–822.) The inequality is true.

*Faithfulness: GAP FILLED, from the notebook's own Sample 1: `amgm_step` for the numbers `1/k` and `1/a`,
turned upside down.* -/
theorem gmhm_step (r : ℕ) {k a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    ((r + 1) / (r / k + 1 / a)) ^ (r + 1) ≤ k ^ r * a := by
  have h := amgm_step r (one_div_pos.mpr hk) (one_div_pos.mpr ha)
  have hX : 0 < (r * (1 / k) + 1 / a) / (r + 1) := by positivity
  have h1 : 0 < (1 / k) ^ r * (1 / a) := by positivity
  have h2 := one_div_le_one_div_of_le h1 h
  have e1 : 1 / ((1 / k) ^ r * (1 / a)) = k ^ r * a := by
    rw [one_div_pow]
    field_simp
  have e2 : 1 / ((r * (1 / k) + 1 / a) / (r + 1)) ^ (r + 1) = ((r + 1) / (r / k + 1 / a)) ^ (r + 1) := by
    rw [← one_div_pow]
    congr 1
    field_simp
  rw [e1, e2] at h2
  exact h2

/-- **Page 46 right, Sample 2.** "To prove P(n) : (Π_{m=1}^n a_m)^{1/n} ≥ n/Σ_{m=1}^n (1/a_m) i.e. GM ≥ HM
for n ∈ N. Proof: P(1) is true for obvious reasons. Let P(r) be true … or, k₁ ≥ k₂ (LHS = k₁, RHS = k₂) … To
prove, P(r+1) is true. i.e. (k₁^r a)^{1/(r+1)} ≥ (r+1)/(r/k₂ + 1/a) … Hence P(r+1) is true. ∴ P(n) is true
for all value of n ∈ N."

**The inequality of the geometric and harmonic means.** Volume 2, lines 805–826, proves the same statement
the same way.

*Faithfulness: GAP FILLED. The induction is the notebook's; the one step that is a gap is `gmhm_step`.* -/
theorem gm_ge_hm (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (n : ℕ) (hn : 1 ≤ n) :
    n / (∑ i ∈ range n, 1 / a i) ≤ (∏ i ∈ range n, a i) ^ ((n : ℝ)⁻¹) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hprod : 0 < ∏ i ∈ range r, a i := Finset.prod_pos fun i _ => ha i
    have hsum : 0 < ∑ i ∈ range r, 1 / a i :=
      Finset.sum_pos (fun i _ => one_div_pos.mpr (ha i)) (Finset.nonempty_range_iff.mpr (by omega))
    set k₁ := (∏ i ∈ range r, a i) ^ ((r : ℝ)⁻¹) with hk₁
    set k₂ := r / (∑ i ∈ range r, 1 / a i) with hk₂
    have hk₂pos : 0 < k₂ := by positivity
    have hk₁pow : k₁ ^ r = ∏ i ∈ range r, a i := Real.rpow_inv_natCast_pow hprod.le (by omega)
    have hstep := gmhm_step r hk₂pos (ha r)
    have hrk : r / k₂ = ∑ i ∈ range r, 1 / a i := by
      rw [hk₂]
      field_simp
    have hmono : k₂ ^ r * a r ≤ k₁ ^ r * a r :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk₂pos.le ih r) (ha r).le
    have hX : 0 ≤ (r + 1) / (r / k₂ + 1 / a r) := by
      have := ha r
      positivity
    calc ((r + 1 : ℕ) : ℝ) / (∑ i ∈ range (r + 1), 1 / a i)
        = (r + 1) / (r / k₂ + 1 / a r) := by rw [Finset.sum_range_succ, hrk]; push_cast; ring
      _ = (((r + 1) / (r / k₂ + 1 / a r)) ^ (r + 1)) ^ (((r + 1 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast hX (Nat.succ_ne_zero r)).symm
      _ ≤ (k₁ ^ r * a r) ^ (((r + 1 : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) (hstep.trans hmono) (by positivity)
      _ = (∏ i ∈ range (r + 1), a i) ^ (((r + 1 : ℕ) : ℝ)⁻¹) := by
          rw [Finset.prod_range_succ, hk₁pow]


/-! ## Sample 3 (page 47; lines 2030–2097) -/

/-- **Page 47 left.** "Σ_{i=1, j=1, i≠j}^n a_i a_j": the sum of the products of the numbers two at a time,
each pair once (so that `P(2)` has "LHS = 4(a₁a₂)"). Defined by adding one number at a time: the new
number times the sum of the earlier ones. -/
noncomputable def pairSum (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => pairSum a n + a n * ∑ i ∈ range n, a i

/-- What `pairSum` is: `(Σ a_i)² = Σ a_i² + 2 Σ_{i<j} a_i a_j`. Not in the notebook; it fixes the meaning. -/
theorem sq_sum_eq (a : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, a i) ^ 2 = ∑ i ∈ range n, a i ^ 2 + 2 * pairSum a n := by
  induction n with
  | zero => simp [pairSum]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, pairSum, add_sq, ih]
    ring

/-- **Page 47 left.** "Now LHS of P(r+1) = (2(r+1)/r)[((r−1)/2r) k₁ + a(a₁ + a₂ + … + a_r)] where
a = a_{r+1}", with `k₁ = (2r/(r−1)) Σ_{i<j≤r} a_i a_j`.

*Faithfulness: FAITHFUL.* -/
theorem sample3_lhs (a : ℕ → ℝ) {r : ℕ} (hr : 2 ≤ r) :
    2 * ((r + 1 : ℕ) : ℝ) / (((r + 1 : ℕ) : ℝ) - 1) * pairSum a (r + 1)
      = 2 * (r + 1) / r * ((r - 1) / (2 * r) * (2 * r / (r - 1) * pairSum a r)
          + a r * ∑ i ∈ range r, a i) := by
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  have h0 : (r : ℝ) ≠ 0 := by linarith
  have h1 : (r : ℝ) - 1 ≠ 0 := by linarith
  have e1 : ((r + 1 : ℕ) : ℝ) - 1 = r := by push_cast; ring
  have e2 : ((r : ℝ) - 1) / (2 * r) * (2 * r / (r - 1) * pairSum a r) = pairSum a r := by
    field_simp
  rw [pairSum, e1, e2]
  push_cast
  ring

/-- **Page 47 right, "New method".** "Let y = (r−1)k₂ + 2a√k₂ r, c = √k₂ + a and let c is constant while y
varies. ∴ a = c − √k₂ … ∴ y = (r−1)k₂ + 2r√k₂(c − √k₂) = 2cr√k₂ − k₂(r+1)". -/
noncomputable def y3 (r c k : ℝ) : ℝ := 2 * c * r * √k - k * (r + 1)

/-- **Page 47 right.** "∴ dy/dk₂ = cr/√k₂ − r − 1".

*Faithfulness: FAITHFUL.* -/
theorem y3_deriv (r c : ℝ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (y3 r c) (c * r / √k - (r + 1)) k := by
  have hs : √k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  have h1 := (Real.hasDerivAt_sqrt hk.ne').const_mul (2 * c * r)
  have h2 := (hasDerivAt_id k).mul_const (r + 1)
  have h3 : HasDerivAt (fun k : ℝ => 2 * c * r * √k - k * (r + 1))
      (2 * c * r * (1 / (2 * √k)) - 1 * (r + 1)) k := h1.sub h2
  show HasDerivAt (fun k : ℝ => 2 * c * r * √k - k * (r + 1)) _ k
  convert h3 using 1
  field_simp

/-- **Page 47 right.** "and d²y/dk₂² = −cr/(2(k₂)^{3/2}) < 0".

*Faithfulness: FAITHFUL (`k^{3/2}` written `k√k`).* -/
theorem y3_deriv2 (r c : ℝ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun k : ℝ => c * r / √k - (r + 1)) (-(c * r) / (2 * k * √k)) k := by
  have hs : √k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  have h1 := (hasDerivAt_const k (c * r)).div (Real.hasDerivAt_sqrt hk.ne') hs
  have h3 : HasDerivAt (fun k : ℝ => c * r / √k - (r + 1))
      ((0 * √k - c * r * (1 / (2 * √k))) / √k ^ 2 - 0) k := h1.sub (hasDerivAt_const k (r + 1))
  convert h3 using 1
  rw [Real.sq_sqrt hk.le]
  field_simp
  ring

/-- **Page 47 right.** "∴ dy/dk₂ = 0 corresponds to maximum value of y. ∴ cr/√k₂ = r+1 or c =
((r+1)/r)√k₂ or y_max = (r−1)k₂ + 2r(√k₂)²·(1/r) = (r+1)k₂ = (r+1)(rc/(r+1))² ∴ y ≤ r²c²/(r+1)".

The page's `d²y/dk₂² < 0` needs `c > 0` (true when the numbers are positive; the page says only
"(a₁, a₂) ∈ R"). For `c ≤ 0` there is no stationary point, though the inequality still holds.

*Faithfulness: FAITHFUL, DETAIL ADDED (the hypothesis `c > 0`, and `max_of_deriv2_nonpos` for "corresponds
to maximum").* -/
theorem y3_le {r c : ℝ} (hr : 0 < r) (hc : 0 < c) {k : ℝ} (hk : 0 < k) :
    y3 r c k ≤ r ^ 2 * c ^ 2 / (r + 1) := by
  have hpos : 0 < c * r / (r + 1) := by positivity
  set x₀ := (c * r / (r + 1)) ^ 2 with hx₀
  have hx₀pos : 0 < x₀ := by positivity
  have hsqrt : √x₀ = c * r / (r + 1) := Real.sqrt_sq hpos.le
  have hf0 : c * r / √x₀ - (r + 1) = 0 := by
    rw [hsqrt]
    field_simp
    ring
  have hmax := max_of_deriv2_nonpos (f := y3 r c) (f' := fun k => c * r / √k - (r + 1))
    (f'' := fun k => -(c * r) / (2 * k * √k)) (fun x hx => y3_deriv r c hx)
    (fun x hx => y3_deriv2 r c hx)
    (fun x hx => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_pos hc hr).le)
      (by have := Real.sqrt_nonneg x; positivity))
    hx₀pos hf0 k hk
  have e : y3 r c x₀ = r ^ 2 * c ^ 2 / (r + 1) := by
    unfold y3
    rw [hsqrt, hx₀]
    field_simp
    ring
  rw [e] at hmax
  exact hmax

/-- **Page 47 right and line 2071.** "or ((r+1)/r²) y ≤ c² or ((r+1)/r²)((r−1)k₂ + 2ar√k₂) ≤ (√k₂ + a)²":
inequality (ii) with `k₂` in the place of `k₁`. Here `s = √k₂`.

*Faithfulness: FAITHFUL (from `y3_le`).* -/
theorem sample3_new_method {r s a : ℝ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < s + a) :
    (r + 1) / r ^ 2 * ((r - 1) * s ^ 2 + 2 * a * r * s) ≤ (s + a) ^ 2 := by
  have h := y3_le hr hc (k := s ^ 2) (by positivity)
  unfold y3 at h
  rw [Real.sqrt_sq hs.le, le_div_iff₀ (by positivity)] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [h]

/-- **Notebook lines 2077–2096, "Orthodox method"** (`page48.jpg`). "Let ((r+1)/r²)((r−1)k₁ + 2ar√k₂) ≷
(√k₂ + a)² where (≷ = ≥ or ≤) ∴ (r+1)((r−1)k₁ + 2ar√k₂) ≷ r²k₂ + a²r² + 2ar²√k₂ ⇒ … ⇒ (r²−1)k₁ ≷ (r²−1)k₂ +
(ar − √k₂)² ⇒ (r²−1)(k₁ − k₂) ≷ (ar − k₂)². Now k₁ − k₂ ≤ 0 and (r²−1) > 0 and (ar − k₂)² ≥ 0 ∴
(r²−1)(k₁ − k₂) ≤ (ar − k₂)² ∴ (≷ = ≤). ∴ P(r+1) is true."
Inequality (ii) itself, by completing a square. `s` is `√k₂` (any real number here), `k₂ = s²`.

The sign `≷` is the notebook's: the comparison is carried along undecided and settled in the last line. In the
last three lines the page has `(ar − k₂)²`, a slip of the pen for `(ar − √k₂)²`.

*Faithfulness: FAITHFUL.* -/
theorem sample3_orthodox {r k₁ s a : ℝ} (hr : 1 < r) (h : k₁ ≤ s ^ 2) :
    (r + 1) / r ^ 2 * ((r - 1) * k₁ + 2 * a * r * s) ≤ (s + a) ^ 2 := by
  have hr0 : 0 < r := by linarith
  have h1 : (r ^ 2 - 1) * (k₁ - s ^ 2) ≤ (a * r - s) ^ 2 := by
    have h2 : (r ^ 2 - 1) * (k₁ - s ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (by linarith)
    linarith [sq_nonneg (a * r - s)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [h1]

/-- **Page 47 left and lines 2071–2097, Sample 3.** "To prove (2n/(n−1))(Σ_{i≠j}^n a_i a_j) ≤
(Σ_{m=1}^n a_m)² for n ∈ N, n > 1. P(2): LHS = 4(a₁a₂), RHS = (a₁+a₂)², obviously LHS ≤ RHS if (a₁, a₂) ∈ R.
Lets assume P(r) is true … Let LHS = k₁, RHS = k₂ ∴ k₁ ≤ k₂ … (i). To prove P(r+1) is true … We shall prove
it by two ways, one by the new method and other by orthodox way … Hence P(n) is true for all n ∈ N, n > 1."

For any real numbers: `Σ_{i<j} a_i a_j ≤ ((n−1)/2n)(Σ a_i)²`. It is the case of two of Maclaurin's
inequalities (1729), and the same as `(Σ a_i)² ≤ n Σ a_i²`.

*Faithfulness: FAITHFUL. Induction as on the page, with the step by the orthodox method (which covers all
real numbers; the new method needs positive sums).* -/
theorem sample3 (a : ℕ → ℝ) (n : ℕ) (hn : 2 ≤ n) :
    2 * n / (n - 1) * pairSum a n ≤ (∑ i ∈ range n, a i) ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [pairSum, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    nlinarith [sq_nonneg (a 0 - a 1)]
  | succ r hr ih =>
    have hr1 : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
    have h0 : (r : ℝ) ≠ 0 := by linarith
    have h1 : (r : ℝ) - 1 ≠ 0 := by linarith
    have horth := sample3_orthodox (a := a r) hr1 ih
    rw [sample3_lhs a hr, Finset.sum_range_succ]
    have e : 2 * ((r : ℝ) + 1) / r * ((r - 1) / (2 * r) * (2 * r / (r - 1) * pairSum a r)
        + a r * ∑ i ∈ range r, a i)
        = (r + 1) / (r : ℝ) ^ 2 * ((r - 1) * (2 * r / (r - 1) * pairSum a r)
          + 2 * a r * r * ∑ i ∈ range r, a i) := by
      field_simp
    rw [e]
    exact horth

/-! ## The principle for several parameters, for the integers, and "for n ∈ R" (lines 2099–2153) -/

/-- **Notebook lines 2099–2106, "Principle of MI on P(m, n), m, n ∈ N".** "keeping m constant say = k, if
i) P(k, c) is true, ii) P(k, r+1) is true when P(k, r) is true, then P(k, n) is true for all n > c, n ∈ N.
Then if iii) P(d, n) is true (m > d), iv) P(r+1, n) is true if P(r, n) is true then P(m, n) is true for
m > d, n > c, (m, n) ∈ N."

Read as: first the row `m = d` by induction on `n` (i, ii), then every row by induction on `m` (iv).

*Faithfulness: STATEMENT ONLY (a principle, stated without proof; it is two ordinary inductions).* -/
theorem double_induction {P : ℕ → ℕ → Prop} {c d : ℕ} (h1 : P d c)
    (h2 : ∀ r, c ≤ r → P d r → P d (r + 1))
    (h4 : ∀ r n, d ≤ r → c ≤ n → P r n → P (r + 1) n) : ∀ m n, d ≤ m → c ≤ n → P m n := by
  intro m n hm hn
  have hd : P d n := by
    induction n, hn using Nat.le_induction with
    | base => exact h1
    | succ r hr ih => exact h2 r hr ih
  induction m, hm using Nat.le_induction with
  | base => exact hd
  | succ r hr ih => exact h4 r n hr hn ih

/-- **Notebook lines 2110–2115, "Principle of MI on P(n), n ∈ Z".** "if i) P(1) is true ii) P(r) is assumed
to be true iii) P(r+1) and P(r−1) both are true on basis of assumption that P(r) is true then P(n) is true
for all n ∈ Z."

*Faithfulness: STATEMENT ONLY (stated without proof; from the library's induction on the integers).* -/
theorem int_induction {P : ℤ → Prop} (h1 : P 1) (hup : ∀ r, P r → P (r + 1))
    (hdown : ∀ r, P r → P (r - 1)) : ∀ n, P n := fun n =>
  Int.inductionOn' n 1 h1 (fun k _ hk => hup k hk) (fun k _ hk => hdown k hk)

/-- **Notebook lines 2119–2127, "Principle of MI on P(n), n ∈ R", as stated: FALSE.** "It states that if
1) P(0) is true, 2) lt_{Δr→0} P(r + Δr) is true when P(r) is true 3) lt_{Δr→0} P(r − Δr) is true when P(n)
is true [then P(n) is true for all n ∈ R]", with the footnote "P(n) must involve functions which are
continuous in the given interval, R in this case". (The letters are those of the page; "lt" is its limit
sign.)

Read as "whenever `P(x)` holds, `P(x ± Δx)` holds for all small enough `Δx`", the three conditions say that
the set where `P` holds contains 0 and is open. That does not make it everything: `P(x) : x < 1` satisfies
all three (and involves only continuous functions) and fails at 1.

*Faithfulness: CORRECTED. The counterexample; the valid principle the notebook's example uses is
`real_induction_additive`. (Another valid form: a set of real numbers that contains 0 and is both open and
closed is everything.)* -/
theorem real_induction_as_stated_fails :
    ∃ P : ℝ → Prop, P 0 ∧ (∀ x, P x → ∀ᶠ δ in 𝓝 (0 : ℝ), P (x + δ))
      ∧ (∀ x, P x → ∀ᶠ δ in 𝓝 (0 : ℝ), P (x - δ)) ∧ ¬ ∀ x, P x := by
  refine ⟨fun x => x < 1, by norm_num, ?_, ?_, fun h => absurd (h 1) (lt_irrefl 1)⟩
  · intro x hx
    filter_upwards [Iio_mem_nhds (sub_pos.mpr hx)] with δ hδ
    simp only [Set.mem_Iio] at hδ
    linarith
  · intro x hx
    filter_upwards [Ioi_mem_nhds (show x - 1 < 0 by linarith)] with δ hδ
    simp only [Set.mem_Ioi] at hδ
    linarith

/-- **What the notebook's example uses, and is valid.** If `P` holds for all sufficiently small numbers
("lt P(Δx) is also assumed to be true", line 2127) and `P(x)`, `P(Δx)` together give `P(x + Δx)` (the step
of the example, lines 2141–2149), then `P` holds for every real number: every `x` is a whole number of
small steps.

*Faithfulness: CORRECTED (the corrected form of the principle; the argument by steps is the Archimedean
property, not in the notebook).* -/
theorem real_induction_additive {P : ℝ → Prop} {ε : ℝ} (hε : 0 < ε) (hsmall : ∀ δ, |δ| < ε → P δ)
    (hadd : ∀ x δ, P x → P δ → P (x + δ)) : ∀ x, P x := by
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt (|x| / ε)
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hδsmall : |x / n| < ε := by
    rw [abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
    rw [div_lt_iff₀ hε] at hn
    linarith
  have hPδ := hsmall (x / n) hδsmall
  have key : ∀ k : ℕ, P ((k + 1) * (x / n)) := by
    intro k
    induction k with
    | zero => simpa using hPδ
    | succ k ih =>
      have := hadd _ _ ih hPδ
      convert this using 1
      push_cast
      ring
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, by have : 0 < n := by exact_mod_cast hnpos
               omega⟩
  have := key m
  rwa [show ((m : ℝ) + 1) * (x / ((m + 1 : ℕ) : ℝ)) = x by push_cast; field_simp] at this

/-- **Notebook lines 2135–2151, the step of the example.** "Let's assume P(r) is true ∴ d/dx(xʳ) =
r x^{r−1} … Now d/dx(x^{r+Δr}) = d/dx(xʳ·x^{Δr}) = xʳ d/dx(x^{Δr}) + x^{Δr} d/dx(xʳ). P(r) is assumed to be
true and P(Δr) is true in the limiting case ∴ d/dx(x^{r+Δr}) = Δr xʳ·x^{Δr−1} + r·x^{Δr}·x^{r−1} =
(r+Δr)(x^{r+Δr−1}) = RHS ∴ P(r+Δr) is also true as Δr → 0".

If the rule holds for the exponents `n` and `d`, it holds for `n + d` (for `x > 0`): the product rule.

*Faithfulness: FAITHFUL.* -/
theorem power_rule_step {x n d : ℝ} (hx : 0 < x)
    (hn : HasDerivAt (fun x : ℝ => x ^ n) (n * x ^ (n - 1)) x)
    (hd : HasDerivAt (fun x : ℝ => x ^ d) (d * x ^ (d - 1)) x) :
    HasDerivAt (fun x : ℝ => x ^ (n + d)) ((n + d) * x ^ (n + d - 1)) x := by
  have hmul := hn.mul hd
  have heq : (fun x : ℝ => x ^ (n + d)) =ᶠ[𝓝 x] fun x => x ^ n * x ^ d := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact Real.rpow_add hy n d
  refine (hmul.congr_of_eventuallyEq heq).congr_deriv ?_
  have e1 : x ^ (n - 1) * x ^ d = x ^ (n + d - 1) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have e2 : x ^ n * x ^ (d - 1) = x ^ (n + d - 1) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  calc n * x ^ (n - 1) * x ^ d + x ^ n * (d * x ^ (d - 1))
      = n * (x ^ (n - 1) * x ^ d) + d * (x ^ n * x ^ (d - 1)) := by ring
    _ = (n + d) * x ^ (n + d - 1) := by rw [e1, e2]; ring

/-- **Notebook lines 2132–2134.** "P(0) : d/dx(x⁰) = d/dx(1) = 0, RHS = 0·x^{0−1} = 0 ∴ P(0) is true."

*Faithfulness: FAITHFUL.* -/
theorem power_rule_zero (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ (0 : ℝ)) (0 * x ^ ((0 : ℝ) - 1)) x := by
  simp only [Real.rpow_zero, zero_mul]
  exact hasDerivAt_const x 1

/-- **Notebook lines 2131–2153, the example, with its assumption made explicit.** "e.g. Let P(n) :
d/dx(xⁿ) = n x^{n−1} for all n ∈ R … Thus by principle of MI, P(n) is true for all n ∈ R."

The argument is valid *given* the rule for all sufficiently small exponents `δ` ("P(Δr) is true in the
limiting case"). The notebook justifies that by "P(0) is true and P(n) involves functions which are
continuous at n = 0"; but that the rule holds for `x^δ` with `δ` small is part of what is to be proved, so
the example is circular at this point.

*Faithfulness: the notebook's argument, with its unproved assumption as the hypothesis `hsmall`.* -/
theorem power_rule_of_small {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε)
    (hsmall : ∀ δ : ℝ, |δ| < ε → HasDerivAt (fun x : ℝ => x ^ δ) (δ * x ^ (δ - 1)) x) :
    ∀ n : ℝ, HasDerivAt (fun x : ℝ => x ^ n) (n * x ^ (n - 1)) x :=
  real_induction_additive (P := fun n => HasDerivAt (fun x : ℝ => x ^ n) (n * x ^ (n - 1)) x) hε hsmall
    fun _ _ hn hd => power_rule_step hx hn hd

/-- **The statement of the example**, `d/dx(xⁿ) = n x^{n−1}` for every real `n` (and `x > 0`), from the
library.

*Faithfulness: GAP FILLED. The notebook's proof assumes the rule for small exponents (see
`power_rule_of_small`); the library's proof goes through `xⁿ = e^{n log x}`.* -/
theorem power_rule {x : ℝ} (hx : 0 < x) (n : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ n) (n * x ^ (n - 1)) x :=
  Real.hasDerivAt_rpow_const (Or.inl hx.ne')

end Rediscovery.V3.Induction
