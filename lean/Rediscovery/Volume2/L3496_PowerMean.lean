import Mathlib

/-!
# Volume 2, lines 3973–3991 and 3999–4008: the mean of the `m`-th powers is at least the `m`-th power of the mean

Notebook: `diary/volume_2/raw_research_notebook.md`.

**Order of writing** (this part of the notebook runs from the back of the book to the front):
lines 3999–4008 first (statement, induction hypothesis, the function `y`, `dy/dk`), then lines 3973–3991
(the minimum, the induction step, the note on the second derivative, the base case).

## The statement

"To prove P(n): (Σ_{k=1}^{n} a_k^m)/n ≥ ((Σ_{k=1}^{n} a_k)/n)^m if m ∉ (0, 1)."

In modern terms: the power-mean inequality (Jensen's inequality for the convex function `x ↦ x^m`), for
positive numbers and a real exponent `m ≤ 0` or `m ≥ 1`. The notebook's proof is an induction on the number
of terms; the step is a two-variable inequality proved by calculus. It is the same plan as the notebook's
earlier proof of `GM ≥ HM` (line 805), with the second derivative now worked out.

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `a_k`, `m` | positive numbers; a real exponent outside `(0, 1)` | `a : ℕ → ℝ`, `m : ℝ` |
| `x^m` | real power | `x ^ m` (`Real.rpow`) |
| `k₁`, `k₂` | the two sides of `P(r)` | — |
| `k = k₂^{1/m}` | the mean of the first `r` numbers | `k` |
| `a = a_{r+1}` | the new number | `a` |
| `c = rk + a` | held constant while `k` varies | `c` |
| `y = (r+1)^{m−1}(r k^m + a^m)` with `a = c − rk` | the function minimised | `y m r c k` |
-/

open Finset

namespace Rediscovery.V2.PowerMean

/-! ## The function `y` and its derivatives (lines 4005–4008, 3973–3988) -/

/-- **Notebook lines 4005–4006.** "let y = (r+1)^{m−1}(r k^m + a^m) and c = rk + a is constant as k varies ∴ a
= c − rk". -/
noncomputable def y (m : ℝ) (r : ℕ) (c k : ℝ) : ℝ :=
  ((r : ℝ) + 1) ^ (m - 1) * (r * k ^ m + (c - r * k) ^ m)

/-- **Notebook lines 4007–4008.** "∴ dy/dk = (r+1)^{m−1}(m r k^{m−1} − r m a^{m−1}) = r m (r+1)^{m−1} (k^{m−1}
− a^{m−1})".

*Faithfulness: FAITHFUL.* -/
theorem dy_dk (m : ℝ) (r : ℕ) {c k : ℝ} (hk : 0 < k) (ha : 0 < c - r * k) :
    HasDerivAt (y m r c)
      (r * m * ((r : ℝ) + 1) ^ (m - 1) * (k ^ (m - 1) - (c - r * k) ^ (m - 1))) k := by
  have h1 : HasDerivAt (fun k : ℝ => k ^ m) (m * k ^ (m - 1)) k :=
    Real.hasDerivAt_rpow_const (Or.inl hk.ne')
  have h2 : HasDerivAt (fun k : ℝ => c - r * k) (-(r : ℝ)) k := by
    simpa using ((hasDerivAt_id k).const_mul (r : ℝ)).const_sub c
  have h3 : HasDerivAt (fun k : ℝ => (c - r * k) ^ m) (-(r : ℝ) * m * (c - r * k) ^ (m - 1)) k :=
    h2.rpow_const (Or.inl ha.ne')
  have h4 := ((h1.const_mul (r : ℝ)).add h3).const_mul (((r : ℝ) + 1) ^ (m - 1))
  change HasDerivAt (fun k : ℝ => ((r : ℝ) + 1) ^ (m - 1) * (r * k ^ m + (c - r * k) ^ m)) _ k
  convert h4 using 1
  ring

/-- **Notebook lines 3973–3974 (page 98 right).** "If y is maxima or minima dy/dk = 0 ∴ k^{m−1} = a^{m−1} or
k = a ∴ c = (r+1)k": the derivative vanishes only at `k = a`. (`r ≥ 1`, `m` neither `0` nor `1`.)

*Faithfulness: FAITHFUL, DETAIL ADDED (`k^{m−1} = a^{m−1}` gives `k = a` because both are positive and
`m ≠ 1`).* -/
theorem stationary_iff {m : ℝ} (hm0 : m ≠ 0) (hm1 : m ≠ 1) {r : ℕ} (hr : 0 < r) {k a : ℝ}
    (hk : 0 < k) (ha : 0 < a) :
    r * m * ((r : ℝ) + 1) ^ (m - 1) * (k ^ (m - 1) - a ^ (m - 1)) = 0 ↔ k = a := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hpow : (0 : ℝ) < ((r : ℝ) + 1) ^ (m - 1) := Real.rpow_pos_of_pos (by positivity) _
  have hz : m - 1 ≠ 0 := sub_ne_zero.mpr hm1
  constructor
  · intro h
    have h1 : k ^ (m - 1) - a ^ (m - 1) = 0 := by
      have hne : r * m * ((r : ℝ) + 1) ^ (m - 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hr'.ne' hm0) hpow.ne'
      exact (mul_eq_zero.mp h).resolve_left hne
    have h2 : k ^ (m - 1) = a ^ (m - 1) := by linarith
    calc k = (k ^ (m - 1)) ^ (m - 1)⁻¹ := (Real.rpow_rpow_inv hk.le hz).symm
      _ = (a ^ (m - 1)) ^ (m - 1)⁻¹ := by rw [h2]
      _ = a := Real.rpow_rpow_inv ha.le hz
  · rintro rfl
    simp

/-- **Notebook line 3977 (page 98 right).** "Again d²y/dk² = (rm)(r+1)^{m−1}(m−1)(k^{m−2} + r a^{m−2})": the
derivative of `dy/dk`.

*Faithfulness: FAITHFUL.* -/
theorem d2y_dk2 (m : ℝ) (r : ℕ) {c k : ℝ} (hk : 0 < k) (ha : 0 < c - r * k) :
    HasDerivAt (fun k : ℝ => r * m * ((r : ℝ) + 1) ^ (m - 1) * (k ^ (m - 1) - (c - r * k) ^ (m - 1)))
      (r * m * ((r : ℝ) + 1) ^ (m - 1) * (m - 1) * (k ^ (m - 1 - 1) + r * (c - r * k) ^ (m - 1 - 1)))
      k := by
  have h1 : HasDerivAt (fun k : ℝ => k ^ (m - 1)) ((m - 1) * k ^ (m - 1 - 1)) k :=
    Real.hasDerivAt_rpow_const (Or.inl hk.ne')
  have h2 : HasDerivAt (fun k : ℝ => c - r * k) (-(r : ℝ)) k := by
    simpa using ((hasDerivAt_id k).const_mul (r : ℝ)).const_sub c
  have h3 : HasDerivAt (fun k : ℝ => (c - r * k) ^ (m - 1))
      (-(r : ℝ) * (m - 1) * (c - r * k) ^ (m - 1 - 1)) k :=
    h2.rpow_const (Or.inl ha.ne')
  have h4 := (h1.sub h3).const_mul (r * m * ((r : ℝ) + 1) ^ (m - 1))
  convert h4 using 1
  ring

/-- **Notebook lines 3985–3988 (page 98 right, the boxed note).** "* or d²y/dk² = r(r+1)^{m−1}(k^{m−2} +
r a^{m−2}) m(m−1). R.H.S > 0 if m(m−1) > 0 i.e. m < 0 or m > 1 i.e. m ∉ (0, 1)". (Strictly: `m ∉ [0, 1]`;
at `m = 0` and `m = 1` the second derivative is `0` and the inequality is an equality.)

*Faithfulness: FAITHFUL.* -/
theorem d2y_pos_iff (m : ℝ) {r : ℕ} (hr : 0 < r) {k a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    0 < r * m * ((r : ℝ) + 1) ^ (m - 1) * (m - 1) * (k ^ (m - 1 - 1) + r * a ^ (m - 1 - 1))
      ↔ (m < 0 ∨ 1 < m) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hpow : (0 : ℝ) < ((r : ℝ) + 1) ^ (m - 1) := Real.rpow_pos_of_pos (by positivity) _
  have hsum : (0 : ℝ) < k ^ (m - 1 - 1) + r * a ^ (m - 1 - 1) := by
    have h1 := Real.rpow_pos_of_pos hk (m - 1 - 1)
    have h2 := Real.rpow_pos_of_pos ha (m - 1 - 1)
    positivity
  have hfac : (0 : ℝ) < r * ((r : ℝ) + 1) ^ (m - 1) * (k ^ (m - 1 - 1) + r * a ^ (m - 1 - 1)) := by
    positivity
  have heq : r * m * ((r : ℝ) + 1) ^ (m - 1) * (m - 1) * (k ^ (m - 1 - 1) + r * a ^ (m - 1 - 1))
      = (m * (m - 1)) * (r * ((r : ℝ) + 1) ^ (m - 1) * (k ^ (m - 1 - 1) + r * a ^ (m - 1 - 1))) := by
    ring
  rw [heq, mul_pos_iff_of_pos_right hfac]
  constructor
  · intro h
    by_contra hcon
    have h0 : 0 ≤ m := by
      by_contra h0
      exact hcon (Or.inl (not_le.mp h0))
    have h1 : m ≤ 1 := by
      by_contra h1
      exact hcon (Or.inr (not_le.mp h1))
    nlinarith
  · rintro (h | h) <;> nlinarith

/-! ## The least value of `y` (lines 3978–3981) -/

/-- `x ↦ x^m` is convex on the positive numbers when `m(m − 1) ≥ 0`, that is, for `m ≤ 0` or `m ≥ 1`:
its second derivative is `m(m−1)x^{m−2} ≥ 0`. This is the notebook's sign condition (the boxed note) for
the single power; the library has it only for `m ≥ 1`. -/
theorem convexOn_rpow_of_mul_nonneg {m : ℝ} (hm : 0 ≤ m * (m - 1)) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) fun x : ℝ => x ^ m := by
  have hderiv : deriv (fun x : ℝ => x ^ m) = fun x => m * x ^ (m - 1) :=
    funext fun x => Real.deriv_rpow_const x m
  apply convexOn_of_deriv2_nonneg' (convex_Ioi 0)
  · intro x hx
    exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [hderiv]
    exact ((Real.hasDerivAt_rpow_const
      (Or.inl (ne_of_gt hx))).differentiableAt.const_mul m).differentiableWithinAt
  · intro x hx
    change 0 ≤ deriv (deriv fun x : ℝ => x ^ m) x
    rw [hderiv, deriv_const_mul_field, Real.deriv_rpow_const]
    have h1 : 0 ≤ x ^ (m - 1 - 1) := Real.rpow_nonneg (le_of_lt hx) _
    nlinarith [mul_nonneg hm h1]

/-- `m ≤ 0` or `m ≥ 1` is the condition `m(m − 1) ≥ 0`. -/
theorem mul_sub_one_nonneg {m : ℝ} (hm : m ≤ 0 ∨ 1 ≤ m) : 0 ≤ m * (m - 1) := by
  rcases hm with h | h <;> nlinarith

/-- The step in the form of two means: `((rk + a)/(r+1))^m ≤ (r k^m + a^m)/(r+1)`. -/
theorem step_mean {m : ℝ} (hm : m ≤ 0 ∨ 1 ≤ m) (r : ℕ) {k a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    ((r * k + a) / ((r : ℝ) + 1)) ^ m ≤ (r * k ^ m + a ^ m) / ((r : ℝ) + 1) := by
  have hconv := convexOn_rpow_of_mul_nonneg (mul_sub_one_nonneg hm)
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have h := hconv.2 (Set.mem_Ioi.mpr hk) (Set.mem_Ioi.mpr ha)
    (show (0 : ℝ) ≤ r / ((r : ℝ) + 1) by positivity) (show (0 : ℝ) ≤ 1 / ((r : ℝ) + 1) by positivity)
    (by field_simp)
  simp only [smul_eq_mul] at h
  have e1 : (r : ℝ) / ((r : ℝ) + 1) * k + 1 / ((r : ℝ) + 1) * a = (r * k + a) / ((r : ℝ) + 1) := by
    field_simp
  have e2 : (r : ℝ) / ((r : ℝ) + 1) * k ^ m + 1 / ((r : ℝ) + 1) * a ^ m
      = (r * k ^ m + a ^ m) / ((r : ℝ) + 1) := by
    field_simp
  rw [e1, e2] at h
  exact h

/-- **Notebook lines 3978–3981 (page 98 right).** "∴ y is minimum at a = k. Now, Minimum value of
y = (kr + a)^m (or c = k(r+1) = kr + a) ∴ y ≥ (kr + a)^m or, (r+1)^{m−1}(r k^m + a^m) ≥ (kr + a)^m".

**Verdict on the notebook's step.** The first and second derivatives are right, and the second derivative is
positive on the whole range (`d2y_pos_iff`). The notebook then says "∴ y is minimum at a = k" and takes the
stationary value as the least value. That last step is not argued: a positive second derivative at the
stationary point gives a local minimum; it is the least value because the second derivative is positive
*everywhere* on the range (the function is convex). The conclusion is right.

*Faithfulness: GAP FILLED. The inequality is proved from the convexity of `x ↦ x^m`, which is obtained from
its second derivative `m(m−1)x^{m−2} ≥ 0` (the notebook's own sign condition), not by minimising `y`.* -/
theorem step_min {m : ℝ} (hm : m ≤ 0 ∨ 1 ≤ m) (r : ℕ) {k a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    (r * k + a) ^ m ≤ ((r : ℝ) + 1) ^ (m - 1) * (r * k ^ m + a ^ m) := by
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hnum : (0 : ℝ) < r * k + a := by positivity
  have h := step_mean hm r hk ha
  rw [Real.div_rpow hnum.le hr1.le] at h
  have hpow : (0 : ℝ) < ((r : ℝ) + 1) ^ m := Real.rpow_pos_of_pos hr1 m
  rw [div_le_iff₀ hpow] at h
  rw [Real.rpow_sub_one hr1.ne']
  calc (r * k + a) ^ m ≤ (r * k ^ m + a ^ m) / ((r : ℝ) + 1) * ((r : ℝ) + 1) ^ m := h
    _ = ((r : ℝ) + 1) ^ m / ((r : ℝ) + 1) * (r * k ^ m + a ^ m) := by ring

/-- The least value is attained: at `k = a`, `y = (kr + a)^m` ("Minimum value of y = (kr + a)^m"). -/
theorem y_at_stationary (m : ℝ) (r : ℕ) {k : ℝ} (hk : 0 < k) :
    ((r : ℝ) + 1) ^ (m - 1) * (r * k ^ m + k ^ m) = (r * k + k) ^ m := by
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  rw [show (r : ℝ) * k + k = ((r : ℝ) + 1) * k by ring, Real.mul_rpow hr1.le hk.le,
    Real.rpow_sub_one hr1.ne']
  field_simp

/-! ## The induction (lines 3999–4004, 3982–3984, 3989–3991) -/

/-- **Notebook lines 3999–4004 and 3982–3984, the theorem.** "To prove P(n): (Σ_{k=1}^{n} a_k^m)/n ≥
((Σ_{k=1}^{n} a_k)/n)^m if m ∉ (0, 1). Let P(r) be true … Let LHS = k₁, RHS = k₂, ∴ k₁ ≥ k₂ ∴ P(r+1):
(r k₁ + a^m)/(r+1) ≥ ((r k₂^{1/m} + a)/(r+1))^m where a = a_{r+1} … Let k₂^{1/m} = k ∴ k^m ≤ k₁ … Now, ∵
k^m ≤ k₁ … ∴ (rk + a)^m ≤ (r+1)^{m−1}(r k^m + a^m) ≤ (r+1)^{m−1}(r k₁ + a^m). Hence P(r+1) is true."

For positive numbers `a_0, …, a_{n−1}` and a real `m ≤ 0` or `m ≥ 1`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's induction on the number of terms, with its step
(`step_mean`, which is `step_min` divided by `(r+1)^m`) and its last line (`k^m ≤ k₁`). The detail added is
the base case `n = 1`; see `exponent_zero` for what the notebook checks instead.* -/
theorem power_mean {m : ℝ} (hm : m ≤ 0 ∨ 1 ≤ m) (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (n : ℕ) (hn : 0 < n) :
    ((∑ i ∈ range n, a i) / n) ^ m ≤ (∑ i ∈ range n, a i ^ m) / n := by
  induction n with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with h0 | hr
    · -- one number: both sides are a₀^m
      subst h0
      simp
    · have hr' : (0 : ℝ) < r := by exact_mod_cast hr
      -- k: the mean of the first r numbers; P(r) says k^m ≤ k₁
      have hsum : 0 < ∑ i ∈ range r, a i :=
        Finset.sum_pos (fun i _ => ha i) (Finset.nonempty_range_iff.mpr hr.ne')
      have hk : 0 < (∑ i ∈ range r, a i) / r := by positivity
      have hP := ih hr
      have hstep := step_mean hm r hk (ha r)
      have e1 : (∑ i ∈ range (r + 1), a i) / ((r + 1 : ℕ) : ℝ)
          = (r * ((∑ i ∈ range r, a i) / r) + a r) / ((r : ℝ) + 1) := by
        rw [Finset.sum_range_succ]
        push_cast
        field_simp
      have e2 : (∑ i ∈ range (r + 1), a i ^ m) / ((r + 1 : ℕ) : ℝ)
          = (r * ((∑ i ∈ range r, a i ^ m) / r) + a r ^ m) / ((r : ℝ) + 1) := by
        rw [Finset.sum_range_succ]
        push_cast
        field_simp
      rw [e1, e2]
      refine hstep.trans ?_
      have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      apply div_le_div_of_nonneg_right _ hr1.le
      have := mul_le_mul_of_nonneg_left hP hr'.le
      linarith

/-- **Notebook lines 3989–3991 (page 98 right), what the notebook gives as the base.** "Now, P(0):
LHS = Σ a_k⁰/n = n/n = 1; RHS = (Σ a_k/n)⁰ = 1 ∴ LHS ≥ RHS ∴ P(0) is true. Hence P(n) is true for all
n ∈ N."

This is the case of the *exponent* `m = 0`, not the case of the *number of terms* `n = 0` or `1` on which
the induction runs. The base the induction needs is `P(1)` (one number), where both sides are `a₁^m`; it is
trivial and is in `power_mean`. So the conclusion stands, but the page checks the wrong thing.

*Faithfulness: FAITHFUL (the computation on the page).* -/
theorem exponent_zero (a : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ range n, a i ^ (0 : ℝ)) / n = 1 ∧ ((∑ i ∈ range n, a i) / n) ^ (0 : ℝ) = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor
  · simp [hn']
  · exact Real.rpow_zero _

end Rediscovery.V2.PowerMean
