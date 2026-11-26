import Mathlib

/-!
# Volume 3, lines 4319–4351: the identity ★, "An important note: Theorem" (the `n`-th derivative as a limit of
`n`-th differences), and the derivative of real order

Notebook: `diary/volume_3/advanced_mathematics.md` lines 4319–4351. Scans: `diary3/page97.jpg` (Friday 13 /
Saturday 14 August 1999; read) and `page98.jpg` (left-hand page, Monday 16 August; read).

The theorem on the page:

> `Dⁿ f(x) = Lt_{dx→0} [Σ_{r=0}^{n} (−1)^r ⁿC_r f(x + (n − r) dx)] / (dx)ⁿ`, `n ∈ N`.

The numerator is the `n`-th forward difference of `f` with step `dx` (`num_eq_fwdDiff`). The notebook proves
the theorem by induction, writing `D^{m+1} f(x) = Lt (D^m f(x + dx) − D^m f(x))/dx` and then putting the
difference quotients of order `m` in place of `D^m f(x + dx)` and `D^m f(x)` **with the same `dx`**. That
merges two limits into one and is not justified as it stands. It is correct for a function with `n`
continuous derivatives; the missing uniformity is supplied here by the mean value theorem (`num_approx`).
The algebra of the induction step (Pascal's rule) is the notebook's (`num_succ`).

Then: "In view of the above theorem, we can similarly define" the same limit with a real `m` in place of
`n`, the binomial coefficient becoming `m(m−1)…(m−r+1)/r!` and the sum an infinite series. This is the
**Grünwald–Letnikov derivative of fractional order** (Grünwald 1867, Letnikov 1868), in a forward-shifted
form. The notebook gives the definition and nothing else; here it is defined, and shown to agree with
the theorem when `m` is a natural number.

| Notebook | Meaning | Lean |
|---|---|---|
| `Dⁿ f(x)` | the `n`-th derivative | `iteratedDeriv n f x` |
| `dx` | the step, a real number tending to 0 | `h` |
| the numerator `Σ (−1)^r ⁿC_r f(x + (n−r)dx)` | `n`-th forward difference | `num n f x h` |
| `m(m−1)…(m−r+1)/r!` | generalized binomial coefficient | `gbinom m r` |
| the numerator for real `m` | | `fracNum m f x h` |
-/

namespace Rediscovery.V3.DifferenceDerivative

open Finset Filter Topology
open scoped ContDiff

/-! ## The numerator and the identity ★ -/

/-- The notebook's numerator: `Σ_{r=0}^{n} (−1)^r ⁿC_r f(x + (n − r) h)`. -/
noncomputable def num (n : ℕ) (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  ∑ r ∈ range (n + 1), (-1 : ℝ) ^ r * (n.choose r) * f (x + ((n : ℝ) - r) * h)

/-- The numerator is the library's `n`-th forward difference with step `h`. A bridge; in modern terms. -/
theorem num_eq_fwdDiff (n : ℕ) (f : ℝ → ℝ) (x h : ℝ) : num n f x h = (fwdDiff h)^[n] f x := by
  rw [fwdDiff_iter_eq_sum_shift, ← Finset.sum_range_reflect]
  unfold num
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
  have e1 : n + 1 - 1 - r = n - r := by omega
  have e2 : n - (n - r) = r := by omega
  rw [e1, e2, Nat.choose_symm hr', zsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hr']
  push_cast
  ring

/-- **Notebook line 4319 (scan; in a box, marked ★).**
"nⁿ − ⁿC₁ (n−1)ⁿ + ⁿC₂ (n−2)ⁿ − … + (−1)^{n+1} ⁿC_{n−1} (1)ⁿ = n!"

Classical (Euler): the `n`-th difference of `xⁿ` is `n!`; also the number of maps of an `n`-set onto
itself counted by inclusion and exclusion. It is the theorem below for `f(x) = xⁿ`, `x = 0`, where the
quotient does not depend on `dx`; the notebook states it alone, without proof here (a proof of a more general
form is attempted later, at line 5317, in another file).

The sum is written to `r = n`; that last term is `0ⁿ`, zero for `n ≥ 1`, and `1 = 0!` for `n = 0`.

*Faithfulness: STATEMENT ONLY (no proof on the page; proved from the library's `fwdDiff_iter_eq_factorial`).* -/
theorem star (n : ℕ) :
    ∑ r ∈ range (n + 1), (-1 : ℝ) ^ r * (n.choose r) * ((n : ℝ) - r) ^ n = n.factorial := by
  have h := num_eq_fwdDiff n (fun y : ℝ => y ^ n) 0 1
  rw [fwdDiff_iter_eq_factorial] at h
  simp only [num, zero_add, mul_one, Pi.natCast_apply] at h
  exact h

/-- ★ for `n = 3`: `27 − 3·8 + 3·1 = 6`. -/
example : (3 : ℤ) ^ 3 - 3 * 2 ^ 3 + 3 * 1 ^ 3 = 6 := by norm_num

/-! ## The theorem (lines 4321–4344; `page97.jpg`) -/

/-- **Notebook lines 4333–4341 (scan).** "∴ D^{m+1} f(x) = Lt (D^m f(x + dx) − D^m f(x))/dx
= Lt [Σ₀^m (−1)^r ᵐC_r f(x + (m+1−r)dx) − Σ (−1)^r ᵐC_r f(x + (m−r)dx)]/(dx)^{m+1}. After simplification, we'll
obtain = Lt Σ_{r=0}^{m+1} (−1)^r ^{m+1}C_r f(x + (m+1−r)dx)/(dx)^{m+1} (By applying ᵐC_r + ᵐC_{r−1} = ^{m+1}C_r)."

The algebra of that step: the numerator of order `m + 1` at `x` is the numerator of order `m` at `x + dx`
less the one at `x`.

*Faithfulness: FAITHFUL (shift the index in the second sum and use Pascal's rule, as the page says).* -/
theorem num_succ (m : ℕ) (f : ℝ → ℝ) (x h : ℝ) :
    num (m + 1) f x h = num m f (x + h) h - num m f x h := by
  unfold num
  -- left: take out `r = 0`, and use `^{m+1}C_{r+1} = ᵐC_r + ᵐC_{r+1}` in the rest
  rw [Finset.sum_range_succ' _ (m + 1)]
  have hA : ∑ r ∈ range (m + 1), (-1 : ℝ) ^ (r + 1) * ((m + 1).choose (r + 1))
        * f (x + (((m + 1 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ)) * h)
      = (∑ r ∈ range (m + 1), (-1 : ℝ) ^ (r + 1) * (m.choose r) * f (x + ((m : ℝ) - r) * h))
        + ∑ r ∈ range (m + 1), (-1 : ℝ) ^ (r + 1) * (m.choose (r + 1)) * f (x + ((m : ℝ) - r) * h) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have e : (((m + 1 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ)) = (m : ℝ) - r := by push_cast; ring
    rw [e, Nat.choose_succ_succ]
    push_cast
    ring
  -- right, first sum: take out `r = 0` too; its last term has `ᵐC_{m+1} = 0`
  have hB : ∑ r ∈ range (m + 1), (-1 : ℝ) ^ r * (m.choose r) * f (x + h + ((m : ℝ) - r) * h)
      = (∑ r ∈ range (m + 1), (-1 : ℝ) ^ (r + 1) * (m.choose (r + 1)) * f (x + ((m : ℝ) - r) * h))
        + f (x + ((m + 1 : ℕ) : ℝ) * h) := by
    rw [Finset.sum_range_succ' _ m, Finset.sum_range_succ _ m, Nat.choose_succ_self]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.cast_zero,
      mul_zero, zero_mul, add_zero, sub_zero]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      congr 2
      push_cast
      ring
    · congr 1
      push_cast
      ring
  have hC : ∑ r ∈ range (m + 1), (-1 : ℝ) ^ (r + 1) * (m.choose r) * f (x + ((m : ℝ) - r) * h)
      = - ∑ r ∈ range (m + 1), (-1 : ℝ) ^ r * (m.choose r) * f (x + ((m : ℝ) - r) * h) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pow_succ]
    ring
  rw [hA, hB, hC]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.cast_zero,
    sub_zero]
  ring

/-- The numerator, as a function of the point, has for derivative the numerator of `f′`. -/
theorem hasDerivAt_num (n : ℕ) {f : ℝ → ℝ} (hf : Differentiable ℝ f) (h z : ℝ) :
    HasDerivAt (fun y => num n f y h) (num n (deriv f) z h) z := by
  unfold num
  refine HasDerivAt.fun_sum fun r _ => ?_
  have h1 : HasDerivAt (fun y => f (y + ((n : ℝ) - r) * h)) (deriv f (z + ((n : ℝ) - r) * h)) z :=
    HasDerivAt.comp_add_const z _ (hf _).hasDerivAt
  exact h1.const_mul _

/-- **The uniform form of the theorem**, which makes the notebook's induction valid: for a function with
`n` continuous derivatives, the numerator at a point `y` near `x` with a small step `h` differs from
`hⁿ Dⁿf(x)` by at most `ε |h|ⁿ`.

The induction is the notebook's (`P(m) ⟹ P(m+1)` through `num_succ`). The notebook replaces `D^m f(x + dx)`
and `D^m f(x)` by their difference quotients with the same `dx`; the step is made good here by the mean
value theorem applied to `y ↦ num m f y h`, whose derivative is the numerator of `f′`.

*Faithfulness: GAP FILLED (the merging of the two limits; filled from the library's mean value
inequality).* -/
theorem num_approx : ∀ (n : ℕ) (f : ℝ → ℝ), ContDiff ℝ n f → ∀ x : ℝ, ∀ ε > 0, ∃ δ > 0,
    ∀ y h : ℝ, |y - x| < δ → |h| < δ → |num n f y h - h ^ n * iteratedDeriv n f x| ≤ ε * |h| ^ n := by
  intro n
  induction n with
  | zero =>
    intro f hf x ε hε
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hf.continuous.continuousAt ε hε
    refine ⟨δ, hδ, fun y h hy _ => ?_⟩
    have := hcont (x := y) (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at this
    simp only [num, zero_add, range_one, sum_singleton, pow_zero, Nat.choose_self, Nat.cast_one,
      mul_one, one_mul, Nat.cast_zero, sub_self, zero_mul, add_zero, iteratedDeriv_zero]
    exact this.le
  | succ n ih =>
    intro f hf x ε hε
    -- `f` is differentiable and `f′` has `n` continuous derivatives
    have hf' : ContDiff ℝ ((n : ℕ∞ω) + 1) f := by exact_mod_cast hf
    obtain ⟨hdiff, -, hderiv⟩ := contDiff_succ_iff_deriv.mp hf'
    obtain ⟨δ', hδ', hIH⟩ := ih (deriv f) hderiv x ε hε
    refine ⟨δ' / 2, by positivity, fun y h hy hh => ?_⟩
    set L : ℝ := iteratedDeriv n (deriv f) x with hL
    have hLL : iteratedDeriv (n + 1) f x = L := by rw [iteratedDeriv_succ']
    -- `G(z) = num n f z h − z hⁿ L` has a small derivative on the segment from `y` to `y + h`
    have hG : ∀ z ∈ Set.uIcc y (y + h), HasDerivWithinAt (fun z => num n f z h - z * (h ^ n * L))
        (num n (deriv f) z h - 1 * (h ^ n * L)) (Set.uIcc y (y + h)) z := fun z _ =>
      ((hasDerivAt_num n hdiff h z).sub ((hasDerivAt_id z).mul_const _)).hasDerivWithinAt
    have hbound : ∀ z ∈ Set.uIcc y (y + h), ‖num n (deriv f) z h - 1 * (h ^ n * L)‖ ≤ ε * |h| ^ n := by
      intro z hz
      rw [Real.norm_eq_abs, one_mul]
      refine hIH z h ?_ (by linarith [abs_nonneg h])
      -- `z` is between `y` and `y + h`, so within `|y − x| + |h|` of `x`
      have hz' : |z - y| ≤ |h| := by
        have := Set.abs_sub_left_of_mem_uIcc hz
        simpa using this
      calc |z - x| = |(z - y) + (y - x)| := by ring_nf
        _ ≤ |z - y| + |y - x| := abs_add_le _ _
        _ < δ' := by linarith
    have hmv := (convex_uIcc y (y + h)).norm_image_sub_le_of_norm_hasDerivWithin_le hG hbound
      Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have e : num (n + 1) f y h - h ^ (n + 1) * iteratedDeriv (n + 1) f x
        = (num n f (y + h) h - (y + h) * (h ^ n * L)) - (num n f y h - y * (h ^ n * L)) := by
      rw [num_succ, hLL]
      ring
    rw [e]
    calc _ ≤ ε * |h| ^ n * |y + h - y| := hmv
      _ = ε * |h| ^ (n + 1) := by rw [add_sub_cancel_left, pow_succ]; ring

/-- **Notebook lines 4321–4344, "An important note: Theorem" (scan).**
"Dⁿ f(x) = Lt_{dx→0} [Σ_{r=0}^{n} (−1)^r ⁿC_r f(x + (n − r) dx)] / (dx)ⁿ where n ∈ N. Proof: We know
D′f(x) = Lt (f(x + dx) − f(x))/dx. So P(1) holds. Let P(m) holds … Hence P(m+1) holds if P(m) holds. Hence
by MI, P(n) is true ∀ n ∈ N. Hence proved."

Classical: the `n`-th derivative as the limit of `n`-th difference quotients (Newton's differences; in
this form in Cauchy's and later texts). Stated here for a function with `n` continuous derivatives. The
notebook states no condition on `f`; some condition is needed for its proof (see `num_approx`), and the
limit can exist when the derivative does not (`limit_without_derivative`).

*Faithfulness: GAP FILLED (the notebook's induction; the gap is in `num_approx`).* -/
theorem theorem_Dn {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ n f) (x : ℝ) :
    Tendsto (fun h => num n f x h / h ^ n) (𝓝[≠] 0) (𝓝 (iteratedDeriv n f x)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hap⟩ := num_approx n f hf x (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun {h} hh0 hh => ?_⟩
  have hne : h ≠ 0 := hh0
  rw [Real.dist_eq, sub_zero] at hh
  have h1 := hap x h (by simpa using hδ) hh
  have hpos : 0 < |h| ^ n := pow_pos (abs_pos.mpr hne) n
  rw [Real.dist_eq]
  have e : num n f x h / h ^ n - iteratedDeriv n f x
      = (num n f x h - h ^ n * iteratedDeriv n f x) / h ^ n := by
    field_simp
  rw [e, abs_div, abs_pow, div_lt_iff₀ hpos]
  calc _ ≤ ε / 2 * |h| ^ n := h1
    _ < ε * |h| ^ n := by
      apply mul_lt_mul_of_pos_right _ hpos
      linarith

/-- **A remark on the theorem; not in the notebook.** The limit on the right can exist where the derivative
on the left does not: for `f(x) = |x|`, `n = 2`, `x = 0` the numerator `|2h| − 2|h| + |0|` is 0 for every
`h`, so the limit is 0, but `|x|` has no derivative at 0. So the formula read as a definition is wider than
the derivative, which matters for the definition with real `m` that follows. -/
theorem limit_without_derivative :
    (∀ h : ℝ, num 2 (fun y => |y|) 0 h = 0) ∧ ¬ DifferentiableAt ℝ (fun y : ℝ => |y|) 0 := by
  refine ⟨fun h => ?_, not_differentiableAt_abs_zero⟩
  simp only [num, Finset.sum_range_succ, Finset.sum_range_zero]
  have h2 : |2 * h| = 2 * |h| := by rw [abs_mul, abs_two]
  norm_num [Nat.choose, h2]

/-! ## The derivative of real order (lines 4348–4351; `page98.jpg`) -/

/-- **Notebook line 4350.** "m(m−1)…(m−r+1)/r!", `m ∈ R`: the generalized binomial coefficient. -/
noncomputable def gbinom (m : ℝ) (r : ℕ) : ℝ := (∏ i ∈ range r, (m - i)) / r.factorial

/-- For a natural number `m` it is the ordinary `ᵐC_r` (zero for `r > m`). -/
theorem gbinom_nat (m r : ℕ) : gbinom (m : ℝ) r = (m.choose r : ℝ) := by
  induction r with
  | zero => simp [gbinom]
  | succ r ih =>
    have hfac : ((r + 1).factorial : ℝ) = (r + 1) * r.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hr : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
    have hstep : gbinom (m : ℝ) (r + 1) = gbinom (m : ℝ) r * ((m : ℝ) - r) / (r + 1) := by
      unfold gbinom
      rw [Finset.prod_range_succ, hfac]
      field_simp
    -- `ᵐC_{r+1} (r + 1) = ᵐC_r (m − r)`
    have hch : (m.choose (r + 1) : ℝ) * (r + 1) = (m.choose r : ℝ) * ((m : ℝ) - r) := by
      rcases le_or_gt r m with hle | hgt
      · have := Nat.choose_succ_right_eq m r
        have h2 : ((m.choose (r + 1) * (r + 1) : ℕ) : ℝ) = ((m.choose r * (m - r) : ℕ) : ℝ) := by
          rw [this]
        push_cast [Nat.cast_sub hle] at h2
        exact h2
      · rw [Nat.choose_eq_zero_of_lt hgt, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hgt)]
        simp
    rw [hstep, ih, ← hch]
    field_simp

/-- **Notebook lines 4348–4351 (scan).** The numerator of the definition with real `m`:
`Σ_{r=0}^{∞} (−1)^r [m(m−1)…(m−r+1)/r!] f(x + (m − r) dx)`. -/
noncomputable def fracNum (m : ℝ) (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  ∑' r : ℕ, (-1 : ℝ) ^ r * gbinom m r * f (x + (m - r) * h)

/-- **Notebook lines 4348–4351 (scan).** "In view of the above theorem, we can similarly define
D^m(x) = Lt_{dx→0} [Σ_{r=0}^{∞} (−1)^r (m(m−1)…(m−r+1)/r!) f(x + (m − r)dx)] / (dx)^m where m ∈ R."

`L` is the derivative of order `m` of `f` at `x`. The step tends to 0 through positive values, because
`(dx)^m` for a real `m` needs `dx > 0` (the notebook writes `dx → 0`). In modern terms: the
Grünwald–Letnikov fractional derivative (1867–68), with the argument shifted forward by `m·dx`.

A definition. The notebook does not say for which `f` the series converges or the limit exists, and
derives nothing from it. -/
def HasDerivOfRealOrder (m : ℝ) (f : ℝ → ℝ) (x L : ℝ) : Prop :=
  Tendsto (fun h => fracNum m f x h / h ^ m) (𝓝[>] 0) (𝓝 L)

/-- For a natural number `m` the infinite series stops at `r = m` and is the numerator of the theorem. -/
theorem fracNum_nat (m : ℕ) (f : ℝ → ℝ) (x h : ℝ) : fracNum (m : ℝ) f x h = num m f x h := by
  unfold fracNum num
  rw [tsum_eq_sum (s := range (m + 1))]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [gbinom_nat]
  · intro r hr
    have hr' : m < r := by
      rw [mem_range, not_lt] at hr
      omega
    rw [gbinom_nat, Nat.choose_eq_zero_of_lt hr']
    simp

/-- **"In view of the above theorem".** The definition with real `m` agrees with the theorem when `m` is a
natural number: a function with `n` continuous derivatives has `Dⁿf(x)` for its derivative of real order
`n`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the notebook says only "similarly"; this is the check that the new
definition contains the old one).* -/
theorem derivOfRealOrder_nat {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ n f) (x : ℝ) :
    HasDerivOfRealOrder (n : ℝ) f x (iteratedDeriv n f x) := by
  unfold HasDerivOfRealOrder
  have h1 : Tendsto (fun h => num n f x h / h ^ n) (𝓝[>] 0) (𝓝 (iteratedDeriv n f x)) :=
    (theorem_Dn hf x).mono_left (nhdsWithin_mono 0 fun y hy => ne_of_gt hy)
  refine h1.congr fun h => ?_
  rw [fracNum_nat, Real.rpow_natCast]

end Rediscovery.V3.DifferenceDerivative
