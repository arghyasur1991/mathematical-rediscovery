import Mathlib

/-!
# Volume 2, lines 5159–5343: "A very important theorem: e^(xi) = cos x + i sin x" and its corollaries

Notebook: `diary/volume_2/raw_research_notebook.md`. In the notebook's own order (the pages run backwards
after the first two):

| Notebook order | Transcript lines | Photograph |
|---|---|---|
| The two series for `f(x)` and `f(x+h)`; the theorem; Corollary 1 | 5286–5317 | `page127.jpg`, left |
| Corollaries 2–5 | 5321–5343 | `page127.jpg`, right |
| "6) To find sin iθ", first attempt (crossed out on the page) | 5258–5282 | `page126.jpg`, right |
| The first attempt continued (crossed out); the second derivation | 5235–5252 | `page126.jpg`, left |
| 7) `cos iθ`, 8) `tan iθ`, 9) `sin(a+ib)`, 10) `cos(a+ib)` | 5212–5220 | `page125.jpg`, right |
| "11) If |c| > 1, to find cos⁻¹c, sin⁻¹c" | 4655–4668 | `page125.jpg`, left |
| "Summary" 1)–8); the note on `ln(−c)` | 5159–5183 | `page124.jpg`, right |

On the page item 6 ends with a slip of sign, which items 8, 9, 10 and Summary 4), 5) carry. The docstrings
below quote the page.

The next page of the notebook, `page128.jpg` left, already held the proof about sums of two squares
(`L4788_TwoSquares.lean`), which is why the corollaries turn back.

| Notebook | Lean |
|---|---|
| `e^z`, `cos z`, `sin z` for complex `z` | `Complex.exp z`, `Complex.cos z`, `Complex.sin z` |
| `i` | `Complex.I` |
| `ln`, `arg` | `Real.log` (of a positive number), `Complex.log`, `Complex.arg` (principal values) |
| `z₁^z₂` | `z₁ ^ z₂` (Mathlib's principal value, `exp (log z₁ * z₂)`) |

All the statements hold for complex `x`, `θ`; the notebook has real ones in mind.
-/

namespace Rediscovery.V2.ComplexExp

open Complex
open scoped Nat Real

/-! ## The theorem (lines 5286–5317) -/

/-- **Notebook line 5300.** "Now, i² = −1, i⁴ = 1, i³ = −i": the even terms of the series. -/
theorem even_term (x : ℂ) (k : ℕ) : (x * I) ^ (2 * k) = (-1) ^ k * x ^ (2 * k) := by
  rw [mul_pow, pow_mul I, I_sq]
  ring

/-- The odd terms: `(xi)^(2k+1) = i · (−1)ᵏ x^(2k+1)`. -/
theorem odd_term (x : ℂ) (k : ℕ) : (x * I) ^ (2 * k + 1) = I * ((-1) ^ k * x ^ (2 * k + 1)) := by
  rw [mul_pow, pow_succ I, pow_mul I, I_sq]
  ring

/-- **Notebook lines 5294–5310, "A very important theorem. To prove e^(xi) = cos x + i sin x."**
"e^(xi) = 1 + xi + x²i²/⌊2 + x³i³/⌊3 + … Now, i² = −1, i⁴ = 1, i³ = −i ∴ e^(xi) = 1 + xi − x²/⌊2 − i x³/⌊3 +
x⁴/⌊4 + … = (1 − x²/⌊2 + x⁴/⌊4 − …) + i(x − x³/⌊3 + x⁵/⌊5 − …) = cos x + i sin x. Hence proved."

**Euler's formula** (Euler 1748, by this argument; Cotes 1714 in logarithmic form).

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's proof: expand `e^(xi)`, separate the terms without
`i` from those with `i`, recognize the series of `cos x` and `sin x`. The three series are taken from the
library as the notebook takes them as known; the regrouping of an infinite series into its even and odd
terms, which the notebook does without comment, is justified by convergence (`HasSum.even_add_odd`).
(In Mathlib `cos` and `sin` are themselves defined through `exp`, so the library's proof of the two
series is not independent of the formula; the notebook's logic is the one written here.)* -/
theorem euler_formula (x : ℂ) : exp (x * I) = cos x + I * sin x := by
  -- e^(xi) = 1 + xi + (xi)²/2! + (xi)³/3! + …
  have hexp : HasSum (fun n : ℕ => (x * I) ^ n / (n ! : ℂ)) (exp (x * I)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (x * I)
  -- the terms without i: 1 − x²/2! + x⁴/4! − … = cos x
  have heven : HasSum (fun k : ℕ => (x * I) ^ (2 * k) / ((2 * k)! : ℂ)) (cos x) := by
    simpa only [even_term] using Complex.hasSum_cos x
  -- the terms with i: i(x − x³/3! + x⁵/5! − …) = i sin x
  have hodd : HasSum (fun k : ℕ => (x * I) ^ (2 * k + 1) / ((2 * k + 1)! : ℂ)) (I * sin x) := by
    have h := (Complex.hasSum_sin x).mul_left I
    convert h using 2 with k
    rw [odd_term]
    ring
  exact hexp.unique (heven.even_add_odd hodd)

/-- **Notebook lines 5312–5317, Corollary 1.** "e^(πi) + 1 = 0. Proof: Putting x = π, we get
e^(πi) = cos π + i sin π = −1 + 0·i ⇒ e^(πi) + 1 = 0. Hence proved."

**Euler's identity.**

*Faithfulness: FAITHFUL.* -/
theorem corollary_1 : exp (π * I) + 1 = 0 := by
  rw [euler_formula, Complex.cos_pi, Complex.sin_pi]
  ring

/-! ## Corollaries 2–5 (lines 5321–5343) -/

/-- **Notebook lines 5321–5323, Corollary 2.** "aⁱ = e^(i ln a) = cos(ln a) + i sin(ln a)", for `a > 0`.

*Faithfulness: FAITHFUL.* -/
theorem corollary_2 {a : ℝ} (ha : 0 < a) :
    (a : ℂ) ^ I = cos (Real.log a : ℂ) + I * sin (Real.log a : ℂ) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr ha.ne'), ← ofReal_log ha.le, euler_formula]

/-- **Notebook lines 5325–5329, Corollary 3.** "m^(a+ib) = e^((a+ib) ln m) = e^(a ln m)·e^(ib ln m) = e^(a ln
m)(cos(b ln m) + i sin(b ln m))", for `m > 0`.

*Faithfulness: FAITHFUL.* -/
theorem corollary_3 {m : ℝ} (hm : 0 < m) (a b : ℝ) :
    (m : ℂ) ^ ((a : ℂ) + b * I)
      = (Real.exp (a * Real.log m) : ℂ)
        * (cos ((b * Real.log m : ℝ) : ℂ) + I * sin ((b * Real.log m : ℝ) : ℂ)) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hm.ne'), ← ofReal_log hm.le,
    show (Real.log m : ℂ) * ((a : ℂ) + b * I)
      = ((a * Real.log m : ℝ) : ℂ) + ((b * Real.log m : ℝ) : ℂ) * I by push_cast; ring,
    exp_add, euler_formula, ← ofReal_exp]

/-- **Summary 1) (line 5168).** "e^(a+ib) = eᵃ cos b + i·eᵃ sin b".

*Faithfulness: FAITHFUL.* -/
theorem exp_add_mul_I' (a b : ℂ) : exp (a + b * I) = exp a * cos b + I * (exp a * sin b) := by
  rw [exp_add, euler_formula]
  ring

/-- **Notebook lines 5328–5330, the last step of Corollary 3.** "If n = ln m, we get m^(a+ib) = (e^(an)·cos
bn) + i·(e^(an)·sin bn) = [eᵃ(cos b + i sin b)]^(ln m)."

With principal values the last step needs `−π < b ≤ π`. For `b = 2π` the bracket is `eᵃ` and its `n`-th
power is `e^(an)`, while the left side is `e^(an)(cos 2πn + i sin 2πn)`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the range of `b`).* -/
theorem corollary_3_power_form {a b : ℝ} (hb1 : -π < b) (hb2 : b ≤ π) (n : ℝ) :
    (exp ((a : ℂ) + b * I)) ^ (n : ℂ)
      = exp ((a * n : ℝ) : ℂ) * (cos ((b * n : ℝ) : ℂ) + I * sin ((b * n : ℝ) : ℂ)) := by
  have him : ((a : ℂ) + b * I).im = b := by simp
  rw [cpow_def_of_ne_zero (exp_ne_zero _), log_exp (by rw [him]; exact hb1) (by rw [him]; exact hb2),
    show ((a : ℂ) + b * I) * (n : ℂ) = ((a * n : ℝ) : ℂ) + ((b * n : ℝ) : ℂ) * I by push_cast; ring,
    exp_add, euler_formula]

/-- **Notebook line 5332, Corollary 4.** "r(cos θ + i sin θ) = e^(ln r + iθ)", for `r > 0` (the letter is
`r` on the page; `x` here).

*Faithfulness: FAITHFUL.* -/
theorem corollary_4 {x : ℝ} (hx : 0 < x) (θ : ℂ) :
    (x : ℂ) * (cos θ + I * sin θ) = exp ((Real.log x : ℂ) + θ * I) := by
  rw [exp_add, euler_formula, ← ofReal_exp, Real.exp_log hx]

/-- **Notebook lines 5336–5337 and Summary 3) (line 5171).** "Now ln(r(cos θ + i sin θ)) = ln r + iθ =
ln|z₁| + i arg(z₁)."

*Faithfulness: restatement (this is the definition of the principal logarithm in the library).* -/
theorem log_eq (z : ℂ) : Complex.log z = (Real.log ‖z‖ : ℂ) + (arg z : ℂ) * I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im]

/-- **Notebook lines 5334–5343, Corollary 5, and Summary 2) (lines 5169–5170).** "(a+ib)^(c+id). Let
a+ib = z₁, c+id = z₂ ∴ z₁^z₂ = e^(ln(z₁)·z₂) … let ln|z₁| = a₁, arg(z₁) = b₁ ∴ z₁^z₂ = e^((a₁+ib₁)(c+id)) =
e^(a₁c − b₁d)·e^(i(a₁d + b₁c)); (a+ib)^(c+id) = e^(a₁c − b₁d)(cos(a₁d + b₁c) + i sin(a₁d + b₁c)), where
a₁ = ln|a+ib|, b₁ = arg(a+ib)."

A complex power in the form `c + id` (the principal value).

*Faithfulness: FAITHFUL.* -/
theorem corollary_5 {z₁ : ℂ} (hz : z₁ ≠ 0) (c d : ℝ) :
    z₁ ^ ((c : ℂ) + d * I)
      = (Real.exp (Real.log ‖z₁‖ * c - arg z₁ * d) : ℂ)
        * (cos ((Real.log ‖z₁‖ * d + arg z₁ * c : ℝ) : ℂ)
          + I * sin ((Real.log ‖z₁‖ * d + arg z₁ * c : ℝ) : ℂ)) := by
  rw [cpow_def_of_ne_zero hz, log_eq,
    show ((Real.log ‖z₁‖ : ℂ) + (arg z₁ : ℂ) * I) * ((c : ℂ) + d * I)
      = ((Real.log ‖z₁‖ * c - arg z₁ * d : ℝ) : ℂ)
        + ((Real.log ‖z₁‖ * d + arg z₁ * c : ℝ) : ℂ) * I by
      push_cast
      linear_combination (arg z₁ : ℂ) * d * I_sq,
    exp_add, euler_formula, ← ofReal_exp]

/-! ## 6) `sin iθ` (lines 5258–5282 and 5235–5252) -/

/-- **Notebook lines 5259–5266 and 5247–5252, the derivation that stands.** "We know, cos x + i sin x =
e^(xi). Let x = iθ. ∴ cos iθ + i sin iθ = e^(i²θ) = e^(−θ). Let sin iθ = a, ⇒ cos iθ = √(1 − a²), let
e^(−θ) = b. ∴ √(1 − a²) + ia = b ⇒ √(1 − a²) = b − ia ⇒ 1 − a² = b² − a² − 2bia" and then "b² − 1 − 2bia = 0.
Now, let a = c + id. ∴ b² − 1 − 2bci + 2bd = 0 ⇒ b² − 1 + 2bd − 2bci = 0 + i0. Comparing, real and complex
part we get c = 0, d = (b² − 1)/2b".

**The last value has the wrong sign on the page.** From `b² − 1 + 2bd = 0`, `d = (1 − b²)/(2b)`, that is
`a = i(1 − b²)/(2b)`, which is what is proved here (see `d_on_page_off`).

Here `cc` stands for `cos iθ`, with `cc² + a² = 1` in place of the square root.

*Faithfulness: CORRECTED (a sign in the last step). The computation is the notebook's; it splits
`a = c + id` into real and imaginary parts, which is the same division by `2bi`.* -/
theorem solve_sin {a b cc : ℂ} (hb : b ≠ 0) (h1 : cc + I * a = b) (h2 : cc ^ 2 + a ^ 2 = 1) :
    a = I * (1 - b ^ 2) / (2 * b) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero hb)]
  linear_combination I * h2 - I * (cc + b - I * a) * h1 - I * a ^ 2 * I_sq + 2 * a * b * I_sq

/-- The page's value of `d` does not satisfy the equation it is taken from: with `d = (b² − 1)/(2b)`,
`b² − 1 + 2bd` is `2(b² − 1)`, which is `0` only when `b² = 1`. -/
theorem d_on_page_off {b d : ℂ} (hb : b ≠ 0) (hd : d = (b ^ 2 - 1) / (2 * b)) :
    b ^ 2 - 1 + 2 * b * d = 2 * (b ^ 2 - 1) := by
  rw [hd]
  field_simp
  ring

/-- **Notebook lines 5268–5282 and 5235–5244, the first attempt (crossed out on the page).** After
"1 − a² = b² − a² − 2bia" the notebook writes "⇒ 2a² − 2bia + b² − 1 = 0", which does not follow (the `a²`
cancel), and works out its consequences for half a page: `c = 0`, `d = (b ± √(3b² − 2))/2`; or `d = b/2`,
`c = ±½√(2 − 3b²)`. The equation is wrong by exactly `2a²`: for the true value of `a` its left side is
`2a²`, which is `0` only when `sin iθ = 0`.

On the page the whole attempt is crossed out, with loops and slanting strokes, on both pages, and the working
starts again from `b² − 1 − 2bia = 0`. So this is not a result of the diary; the theorem only locates the
error. -/
theorem first_attempt_off_by {a b : ℂ} (hb : b ≠ 0) (ha : a = I * (1 - b ^ 2) / (2 * b)) :
    2 * a ^ 2 - 2 * b * I * a + b ^ 2 - 1 = 2 * a ^ 2 := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero hb)] at ha
  linear_combination (-I) * ha - (1 - b ^ 2) * I_sq

/-- **Notebook line 5252.** `sin iθ = i(e^θ − e^(−θ))/2`.

The page has "∴ sin iθ = ((1 − e^(2θ))/2e^θ) i". That follows from the page's `d = (b² − 1)/2b` with
`b = e^(−θ)`, and has the wrong sign: the right `d = (1 − b²)/(2b)` gives `(e^(2θ) − 1)/(2e^θ)`
(`sin_I'`, `sin_I_page_sign`).

*Faithfulness: CORRECTED (the sign). `solve_sin` with `b = e^(−θ)`, simplified.* -/
theorem sin_I (θ : ℂ) : sin (θ * I) = I * (exp θ - exp (-θ)) / 2 := by
  have h1 : cos (θ * I) + I * sin (θ * I) = exp (-θ) := by
    rw [← euler_formula, show θ * I * I = -θ by linear_combination θ * I_sq]
  have h := solve_sin (exp_ne_zero (-θ)) h1 (cos_sq_add_sin_sq (θ * I))
  rw [h, exp_neg]
  have he : exp θ ≠ 0 := exp_ne_zero θ
  field_simp

/-- The same in the notebook's form with `e^(2θ)`: `sin iθ = i(e^(2θ) − 1)/(2e^θ)`. -/
theorem sin_I' (θ : ℂ) : sin (θ * I) = I * (exp (2 * θ) - 1) / (2 * exp θ) := by
  rw [sin_I, exp_neg, two_mul, exp_add]
  have he : exp θ ≠ 0 := exp_ne_zero θ
  field_simp

/-- The value written on the page, `((1 − e^(2θ))/2e^θ)·i`, is the true value with the opposite sign. -/
theorem sin_I_page_sign (θ : ℂ) : sin (θ * I) = -(I * (1 - exp (2 * θ)) / (2 * exp θ)) := by
  rw [sin_I']
  ring

/-! ## 7)–10) (lines 5212–5220) -/

/-- **Notebook line 5212, item 7.** On the page: "7) Similarly cos iθ = √(1 − sin² iθ) =
√(1 − i²((b² − 1)/2b)²) = (b² + 1)/2b = (e^(2θ) + 1)/2e^θ" (the item number is written over another). The
algebra under the square root, in the page's letters. The slip of sign in `d` does not matter here,
because the term is squared.

*Faithfulness: FAITHFUL.* -/
theorem one_sub_sin_sq_b {b : ℂ} (hb : b ≠ 0) :
    1 - I ^ 2 * ((b ^ 2 - 1) / (2 * b)) ^ 2 = ((b ^ 2 + 1) / (2 * b)) ^ 2 := by
  rw [I_sq]
  field_simp
  ring

/-- The same algebra in exponentials.

*Faithfulness: FAITHFUL.* -/
theorem one_sub_sin_sq (θ : ℂ) :
    1 - (I * (exp θ - exp (-θ)) / 2) ^ 2 = ((exp θ + exp (-θ)) / 2) ^ 2 := by
  have h : exp θ * exp (-θ) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  linear_combination (-(exp θ - exp (-θ)) ^ 2 / 4) * I_sq - h

/-- **Notebook line 5212, the value.** `cos iθ = (e^θ + e^(−θ))/2`.

*Faithfulness: FAITHFUL, DETAIL ADDED. Which square root to take is not said in the notebook; it is fixed
here by the first equation of item 6, `cos iθ = e^(−θ) − i sin iθ`.* -/
theorem cos_I (θ : ℂ) : cos (θ * I) = (exp θ + exp (-θ)) / 2 := by
  have h1 : cos (θ * I) + I * sin (θ * I) = exp (-θ) := by
    rw [← euler_formula, show θ * I * I = -θ by linear_combination θ * I_sq]
  have h2 := sin_I θ
  linear_combination h1 - I * h2 - ((exp θ - exp (-θ)) / 2) * I_sq

/-- The value of item 7 in the page's last form: `cos iθ = (e^(2θ) + 1)/(2e^θ)`. -/
theorem cos_I' (θ : ℂ) : cos (θ * I) = (exp (2 * θ) + 1) / (2 * exp θ) := by
  rw [cos_I, exp_neg, two_mul, exp_add]
  have he : exp θ ≠ 0 := exp_ne_zero θ
  field_simp

/-- **Notebook line 5212, item 8.** On the page: "8) tan iθ = sin iθ / cos iθ = i((b² − 1)/(b² + 1)) =
i(1 − e^(2θ))/(1 + e^(2θ))". The method is the quotient of items 6 and 7; the sign is the wrong one,
carried from item 6. The right value is `i(e^(2θ) − 1)/(e^(2θ) + 1)` (`tan_I'`).

*Faithfulness: CORRECTED (the sign carried from item 6).* -/
theorem tan_I (θ : ℂ) : tan (θ * I) = I * ((exp θ - exp (-θ)) / (exp θ + exp (-θ))) := by
  rw [tan_eq_sin_div_cos, sin_I, cos_I, mul_div_assoc, mul_div_assoc,
    div_div_div_cancel_right₀ two_ne_zero]

/-- Item 8 in the page's form, with the sign put right. -/
theorem tan_I' (θ : ℂ) : tan (θ * I) = I * ((exp (2 * θ) - 1) / (exp (2 * θ) + 1)) := by
  rw [tan_eq_sin_div_cos, sin_I', cos_I', mul_div_assoc, mul_div_assoc,
    div_div_div_cancel_right₀ (mul_ne_zero two_ne_zero (exp_ne_zero θ))]

/-- The same in the library's hyperbolic form, `i tanh θ`. -/
theorem tan_I_tanh (θ : ℂ) : tan (θ * I) = I * tanh θ := by
  rw [Complex.tan_mul_I]
  ring

/-- **Notebook lines 5217–5220, item 9.** On the page: "9) sin(a+ib) = sin a cos ib + cos a sin ib =
sin a (e^(2b) + 1)/2e^b + i cos a (1 − e^(2b))/2e^b". The first step is the addition formula, and the
second puts in items 6 and 7; the sign of the second term is the wrong one, carried from item 6. Stated
here with the right sign, in exponentials; in the page's form with `e^(2b)` it is `summary_4`.

*Faithfulness: CORRECTED (the sign carried from item 6). The proof is the page's: the addition formula
with items 6 and 7.* -/
theorem sin_add_I (a b : ℂ) :
    sin (a + b * I) = sin a * ((exp b + exp (-b)) / 2) + I * (cos a * ((exp b - exp (-b)) / 2)) := by
  rw [sin_add, cos_I, sin_I]
  ring

/-- **Notebook line 5220, item 10.** On the page: "10) cos(a+ib) = cos a cos ib − sin a sin ib =
cos a (e^(2b) + 1)/2e^b + i sin a (e^(2b) − 1)/2e^b". As item 9: the addition formula, then items 6 and 7,
with the wrong sign carried. In the page's form with `e^(2b)` and the right sign it is `summary_5`.

*Faithfulness: CORRECTED (the sign carried from item 6). The proof is the page's.* -/
theorem cos_add_I (a b : ℂ) :
    cos (a + b * I) = cos a * ((exp b + exp (-b)) / 2) - I * (sin a * ((exp b - exp (-b)) / 2)) := by
  rw [cos_add, cos_I, sin_I]
  ring

/-- The hyperbolic forms of items 9 and 10. -/
theorem sin_add_I_hyperbolic (a b : ℂ) :
    sin (a + b * I) = sin a * cosh b + I * (cos a * sinh b) := by
  rw [Complex.sin_add_mul_I]
  ring

theorem cos_add_I_hyperbolic (a b : ℂ) :
    cos (a + b * I) = cos a * cosh b - I * (sin a * sinh b) := by
  rw [Complex.cos_add_mul_I]
  ring

/-! ## 11) `cos⁻¹ c` and `sin⁻¹ c` for `c > 1` (lines 5193–5208) -/

/-- **Notebook lines 5194–5195.** "cos iθ = (b² + 1)/(2b), b = e^(−θ). Now, (b² + 1)/(2b) is always ≥ 1 if
b is real."

True for positive `b` (and `b = e^(−θ)` is positive); for negative `b` the quotient is `≤ −1`.

*Faithfulness: STATEMENT ONLY. No reason is given; it is `(b − 1)² ≥ 0`.* -/
theorem ge_one {b : ℝ} (hb : 0 < b) : 1 ≤ (b ^ 2 + 1) / (2 * b) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (b - 1)]

/-- **Notebook lines 5199–5201.** "Let c = (b² + 1)/(2b) ⇒ b² − 2bc + 1 = 0, or,
b = c ± √(c² − 1)."

*Faithfulness: FAITHFUL (both values are checked to be roots).* -/
theorem quadratic_roots {c : ℝ} (hc : 1 ≤ c) :
    (c + Real.sqrt (c ^ 2 - 1)) ^ 2 - 2 * (c + Real.sqrt (c ^ 2 - 1)) * c + 1 = 0
      ∧ (c - Real.sqrt (c ^ 2 - 1)) ^ 2 - 2 * (c - Real.sqrt (c ^ 2 - 1)) * c + 1 = 0 := by
  have hs : Real.sqrt (c ^ 2 - 1) ^ 2 = c ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  constructor <;> nlinarith [hs]

/-- **Notebook lines 5202–5203.** "⇒ θ = ln(1/(c ± √(c² − 1))) = ln(c ± √(c² − 1))": the two roots are
reciprocals, so with the `±` the two expressions name the same pair.

*Faithfulness: FAITHFUL.* -/
theorem roots_reciprocal {c : ℝ} (hc : 1 ≤ c) :
    (c + Real.sqrt (c ^ 2 - 1)) * (c - Real.sqrt (c ^ 2 - 1)) = 1 := by
  have hs : Real.sqrt (c ^ 2 - 1) ^ 2 = c ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  nlinarith [hs]

/-- **Notebook lines 5193–5204, item 11, and Summary 6) (line 5177).** "∴ cos⁻¹ c = i ln(c ± √(c² − 1)),
if c > 1."

Stated as: the cosine of `i ln(c ± √(c² − 1))` is `c`. (The inverse cosine of a number greater than 1 is
not real; these are two of its complex values.)

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook solves `cos iθ = c` for `θ`; here its solution is put
back into `cos iθ = (e^θ + e^(−θ))/2`.* -/
theorem cos_arccos_gt_one {c : ℝ} (hc : 1 ≤ c) :
    cos (I * (Real.log (c + Real.sqrt (c ^ 2 - 1)) : ℂ)) = c
      ∧ cos (I * (Real.log (c - Real.sqrt (c ^ 2 - 1)) : ℂ)) = c := by
  have hs0 : 0 ≤ Real.sqrt (c ^ 2 - 1) := Real.sqrt_nonneg _
  have hrec := roots_reciprocal hc
  have hp : 0 < c + Real.sqrt (c ^ 2 - 1) := by linarith
  have hm : 0 < c - Real.sqrt (c ^ 2 - 1) := by
    by_contra hneg
    have : (c + Real.sqrt (c ^ 2 - 1)) * (c - Real.sqrt (c ^ 2 - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hp.le (not_lt.mp hneg)
    linarith
  -- e^(ln u) + e^(−ln u) = u + 1/u
  have key : ∀ u v : ℝ, 0 < u → u * v = 1 →
      cos (I * (Real.log u : ℂ)) = ((u + v : ℝ) : ℂ) / 2 := by
    intro u v hu huv
    rw [mul_comm, cos_I, ← ofReal_neg, ← ofReal_exp, ← ofReal_exp, Real.exp_log hu, Real.exp_neg,
      Real.exp_log hu]
    have hv : u⁻¹ = v := by
      field_simp
      linarith
    rw [hv]
    push_cast
    ring
  constructor
  · rw [key (c + Real.sqrt (c ^ 2 - 1)) (c - Real.sqrt (c ^ 2 - 1)) hp hrec]
    push_cast
    ring
  · rw [key (c - Real.sqrt (c ^ 2 - 1)) (c + Real.sqrt (c ^ 2 - 1)) hm (by rw [mul_comm]; exact hrec)]
    push_cast
    ring

/-- **Notebook lines 5206–5208 and Summary 7) (line 5178).** "Similarly, sin⁻¹ c = π/2 − cos⁻¹ c =
π/2 − i ln(c ± √(c² − 1))." (The summary has `π/2 + i ln(…)`; with the `±` the two say the same.)

*Faithfulness: FAITHFUL.* -/
theorem sin_arcsin_gt_one {c : ℝ} (hc : 1 ≤ c) :
    sin ((π : ℂ) / 2 - I * (Real.log (c + Real.sqrt (c ^ 2 - 1)) : ℂ)) = c
      ∧ sin ((π : ℂ) / 2 - I * (Real.log (c - Real.sqrt (c ^ 2 - 1)) : ℂ)) = c := by
  obtain ⟨h1, h2⟩ := cos_arccos_gt_one hc
  exact ⟨by rw [Complex.sin_pi_div_two_sub, h1], by rw [Complex.sin_pi_div_two_sub, h2]⟩

/-! ## The summary (lines 5159–5183) -/

/-- **Notebook lines 5172–5173, Summary 4) and 5), and items 9 and 10 in the page's form, with the signs
corrected.**
`sin(a+ib) = sin a (e^(2b) + 1)/(2e^b) + i cos a (e^(2b) − 1)/(2e^b)` and
`cos(a+ib) = cos a (e^(2b) + 1)/(2e^b) + i sin a (1 − e^(2b))/(2e^b)`.

On the page the two imaginary parts have the opposite signs, "+ i cos a (1 − e^(2b))/(2e^b)" and "+ i sin a
(e^(2b) − 1)/(2e^b)", in the Summary and in items 9 and 10 alike. They are built on the page's value of
`sin iθ`, which has the wrong sign (item 6).

*Faithfulness: CORRECTED.* -/
theorem summary_4 (a b : ℂ) :
    sin (a + b * I)
      = sin a * (exp (2 * b) + 1) / (2 * exp b) + I * (cos a * (exp (2 * b) - 1) / (2 * exp b)) := by
  rw [sin_add_I, exp_neg, two_mul, exp_add]
  have he : exp b ≠ 0 := exp_ne_zero b
  field_simp

theorem summary_5 (a b : ℂ) :
    cos (a + b * I)
      = cos a * (exp (2 * b) + 1) / (2 * exp b) + I * (sin a * (1 - exp (2 * b)) / (2 * exp b)) := by
  rw [cos_add_I, exp_neg, two_mul, exp_add]
  have he : exp b ≠ 0 := exp_ne_zero b
  field_simp
  ring

/-- Summary 4) as it stands on the page fails at `a = 0`,
`b = 1`: it would give `sin i = i(1 − e²)/(2e)`, and the true value is `i(e² − 1)/(2e)`. -/
theorem summary_4_as_written_false :
    sin ((0 : ℂ) + 1 * I)
      ≠ sin 0 * (exp (2 * 1) + 1) / (2 * exp 1) + I * (cos 0 * (1 - exp (2 * 1)) / (2 * exp 1)) := by
  intro h
  rw [summary_4] at h
  have he : exp (1 : ℂ) ≠ 0 := exp_ne_zero 1
  have h2 : exp (2 * (1 : ℂ)) = 1 := by
    have h3 : I * ((exp (2 * 1) - 1) / (2 * exp 1)) = I * ((1 - exp (2 * 1)) / (2 * exp 1)) := by
      simpa using h
    have h4 := mul_left_cancel₀ I_ne_zero h3
    rw [div_left_inj₀ (mul_ne_zero two_ne_zero he)] at h4
    linear_combination h4 / 2
  -- but e² ≠ 1
  have h5 : Real.exp 2 = 1 := by
    have h6 : ((Real.exp 2 : ℝ) : ℂ) = 1 := by
      rw [ofReal_exp]
      simpa using h2
    exact_mod_cast h6
  have h7 : (2 : ℝ) + 1 < Real.exp 2 := Real.add_one_lt_exp (by norm_num)
  linarith

/-- **Notebook lines 5179–5183, Summary 8).** "log₁ m, m > 1, [is] a + ib, a ∈ Z, where b = −(1/2π)(logₑ m)."

The "logarithms of `m` to the base 1": the numbers `z` with `1^z = m`, where `1` is written as
`e^(2πi)`. Stated as: `e^(2πi·(a + ib)) = m` for every whole number `a` and `b = −ln m/(2π)`.

With the principal value used in the library, `1^z = 1` for every `z` (`Complex.one_cpow`); the notebook is
using another value of the logarithm of 1, and says so. On the page the check reads "Since 1^((−i/2π) ln m) =
e^(2πi·((−i/2π) logₑ m)) (∵ e^(2πi) = 1) = e^(logₑ m) = m", which is right.

*Faithfulness: FAITHFUL, DETAIL ADDED. The value of the logarithm of 1 that is meant, `2πi`, is made
explicit.* -/
theorem log_base_one {m : ℝ} (hm : 0 < m) (a : ℤ) :
    exp (2 * π * I * ((a : ℂ) + ((-(Real.log m) / (2 * π) : ℝ) : ℂ) * I)) = m := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have e : 2 * π * I * ((a : ℂ) + ((-(Real.log m) / (2 * π) : ℝ) : ℂ) * I)
      = (Real.log m : ℂ) + a * (2 * π * I) := by
    have hb : (2 * π : ℂ) * ((-(Real.log m) / (2 * π) : ℝ) : ℂ) = -(Real.log m : ℂ) := by
      push_cast
      field_simp
    linear_combination I ^ 2 * hb - (Real.log m : ℂ) * I_sq
  rw [e, exp_add, exp_int_mul_two_pi_mul_I, mul_one, ← ofReal_exp, Real.exp_log hm]

/-- With principal values there is no logarithm to the base 1: `1^z = 1`. -/
theorem one_cpow_principal (z : ℂ) : (1 : ℂ) ^ z = 1 := one_cpow z

/-- **Notebook lines 5159–5164, the note to Summary 3).** "* If a + ib = −c, c ∈ R⁺ then ln(−c) = ln a + iπ
∵ arg(−c) = π." (The page has `ln a`, where `ln c` is meant.)

*Faithfulness: FAITHFUL.* -/
theorem log_neg_real {c : ℝ} (hc : 0 < c) : Complex.log (-(c : ℂ)) = (Real.log c : ℂ) + π * I := by
  rw [log_eq, ← ofReal_neg, arg_ofReal_of_neg (by linarith), norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_pos hc]

end Rediscovery.V2.ComplexExp
