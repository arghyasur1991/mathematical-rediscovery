import Mathlib

/-!
# Volume 2, lines 134–146: `sin(x + y)` and `cos(x + y)` from a figure

Notebook: `diary/volume_2/raw_research_notebook.md` lines 134–146 (`sin(x + y)`; by position on the right-hand
page of `diary2/page5.jpg`), and the left-hand page of `diary2/page6.jpg` (`cos(x + y)`).

The figure can be recovered from the ratios the notebook reads off it. A triangle has base `m + n` and base
angles `y` (left) and `x` (right). The foot of the height `r` divides the base into `m` (next to `y`) and `n`
(next to `x`). The side next to `y` is `s`, the side next to `x` is `q`. From the right-hand end of the base a
perpendicular `p` is dropped on the side `s` produced; it meets that line at a distance `l` beyond the top
vertex. The exterior angle at the top vertex is `x + y`, and in the small right-angled triangle with
hypotenuse `q` its sine is `p/q` and its cosine is `l/q`. So:

> sin x = r/q, cos x = n/q, sin y = r/s = p/(m+n), cos y = m/s = (l+s)/(m+n),
> sin(x+y) = p/q, cos(x+y) = l/q.

**What is formalized.** The notebook's two chains of equalities, as statements about the lengths: given the
ratios read off the figure, `sin(x+y) = sin x cos y + cos x sin y` and
`cos(x+y) = cos x cos y − sin x sin y` follow. The reading of the ratios from the figure (which needs the
exterior-angle theorem) is taken as the hypotheses. The argument covers the configuration drawn
(`x`, `y` and `x + y` acute); the identities for all real `x`, `y` are `Real.sin_add` and `Real.cos_add` in
the library.

| Notebook | Lean |
|---|---|
| `sin x`, `cos x`, `sin y`, `cos y` | `sx`, `cx`, `sy`, `cy` |
| `sin(x+y)`, `cos(x+y)` | `sxy`, `cxy` |
| the lengths `p, q, r, s, m, n, l` | reals of the same names |
-/

namespace Rediscovery.V2.SinAddition

/-- **Notebook lines 138–146.** "1) To find: sin(x+y) = p/q. Solution: r/s = p/(m+n) (Given)
⇒ p = (r/s)(m+n) ⇒ p/q = (r/q)((m+n)/s) ∴ sin(x+y) = sin x ((m+n)/s) = sin x · m/s + sin x · n/s
= sin x cos y + sin x (n/q)(r/s)(q/r) = sin x cos y + sin x cos x (sin y / sin x)
= sin x cos y + cos x sin y." Known as the addition formula for the sine (Ptolemy; in this form
Abū'l-Wafā', 10th century).

*Faithfulness: FAITHFUL. Each `have` is one step of the notebook's chain. The ratios read off the figure
are the hypotheses.* -/
theorem sin_add_figure (p q r s m n sx cx sy cy sxy : ℝ) (hq : q ≠ 0) (hs : s ≠ 0) (hr : r ≠ 0)
    (hmn : m + n ≠ 0) (h1 : sx = r / q) (h2 : cx = n / q) (h3 : sy = r / s)
    (h4 : sy = p / (m + n)) (h5 : cy = m / s) (h6 : sxy = p / q) :
    sxy = sx * cy + cx * sy := by
  -- "r/s = p/(m+n) (Given) ⇒ p = (r/s)(m+n)"
  have hp : p = r / s * (m + n) := by
    have h : r / s = p / (m + n) := by rw [← h3, h4]
    rw [h]
    field_simp
  -- "⇒ p/q = (r/q)((m+n)/s)"
  have h7 : p / q = r / q * ((m + n) / s) := by
    rw [hp]
    field_simp
  -- "∴ sin(x+y) = sin x ((m+n)/s) = sin x · m/s + sin x · n/s"
  have h8 : sxy = sx * (m / s) + sx * (n / s) := by
    rw [h6, h7, h1]
    ring
  -- "= sin x cos y + sin x (n/q)(r/s)(q/r)"
  have h9 : sxy = sx * cy + sx * (n / q * (r / s) * (q / r)) := by
    rw [h8, h5]
    field_simp
  -- "= sin x cos y + sin x cos x (sin y / sin x)"
  have hsx : sx ≠ 0 := by
    rw [h1]
    exact div_ne_zero hr hq
  have h10 : sxy = sx * cy + sx * (cx * (sy / sx)) := by
    rw [h9]
    congr 2
    rw [h2, h3, h1]
    field_simp
  -- "= sin x cos y + cos x sin y"
  rw [h10]
  field_simp

/-- **The left-hand page of `diary2/page6.jpg`.** "ii) To find: cos(x+y) = l/q. Solution: m/s = (l+s)/(m+n)
(Given) ⇒ l = m(m+n)/s − s ⇒ l/q = (m/s)((m+n)/q) − s/q ∴ cos(x+y) = cos y · m/q + cos y · n/q − (s/r)(r/q) =
cos y (m/s)(s/r)(r/q) + cos x cos y − sin x/sin y = cos² y (sin x/sin y) + cos x cos y − sin x/sin y = cos x
cos y + (sin x/sin y)(cos² y − 1) = cos x cos y − (sin x/sin y)(sin² y) = cos x cos y − sin x sin y. Ans."
Known as the addition formula for the cosine.

*Faithfulness: FAITHFUL. Each `have` is one step of the notebook's chain. Besides the ratios read off the
figure it uses `cos² y − 1 = −sin² y`, as the notebook does.* -/
theorem cos_add_figure (l m n q r s sx cx sy cy cxy : ℝ) (hq : q ≠ 0) (hs : s ≠ 0) (hr : r ≠ 0)
    (hmn : m + n ≠ 0) (h1 : sx = r / q) (h2 : cx = n / q) (h3 : sy = r / s) (h5 : cy = m / s)
    (h5' : cy = (l + s) / (m + n)) (h6 : cxy = l / q) (hpyth : sy ^ 2 + cy ^ 2 = 1) :
    cxy = cx * cy - sx * sy := by
  -- "m/s = (l+s)/(m+n) (Given) ⇒ l = m(m+n)/s − s"
  have hl : l = m * (m + n) / s - s := by
    have h : m / s = (l + s) / (m + n) := by rw [← h5, h5']
    have h' : m * (m + n) / s = l + s := by
      rw [mul_div_right_comm, h]
      field_simp
    linarith
  -- "⇒ l/q = (m/s)((m+n)/q) − s/q"
  have h7 : l / q = m / s * ((m + n) / q) - s / q := by
    rw [hl]
    field_simp
  -- "∴ cos(x+y) = cos y · m/q + cos y · n/q − (s/r)(r/q)"
  have h8 : cxy = cy * (m / q) + cy * (n / q) - s / r * (r / q) := by
    rw [h6, h7, h5]
    field_simp
  -- "= cos y (m/s)(s/r)(r/q) + cos x cos y − sin x / sin y"
  have hsy : sy ≠ 0 := by
    rw [h3]
    exact div_ne_zero hr hs
  have h9 : cxy = cy * (m / s * (s / r) * (r / q)) + cx * cy - sx / sy := by
    rw [h8, h2, h1, h3]
    field_simp
  -- "= cos² y (sin x / sin y) + cos x cos y − sin x / sin y"
  have h10 : cxy = cy ^ 2 * (sx / sy) + cx * cy - sx / sy := by
    have hk : m / s * (s / r) * (r / q) = cy * (sx / sy) := by
      rw [h5, h1, h3]
      field_simp
    rw [h9, hk]
    ring
  -- "= cos x cos y + (sin x / sin y)(cos² y − 1) = cos x cos y − (sin x / sin y)(sin² y)
  --  = cos x cos y − sin x sin y"
  have h11 : cy ^ 2 - 1 = -sy ^ 2 := by linarith
  calc cxy = cx * cy + sx / sy * (cy ^ 2 - 1) := by rw [h10]; ring
    _ = cx * cy - sx / sy * sy ^ 2 := by rw [h11]; ring
    _ = cx * cy - sx * sy := by field_simp

/-- **A check, not in the notebook.** The figure exists for every pair of acute angles: with height `r = 1`
the lengths below satisfy all the ratios the notebook reads off for the sines and cosines of `x` and `y`,
and then `p/q` and `l/q` are `sin(x+y)` and `cos(x+y)` (by the library's addition formulas). So the
hypotheses of the two theorems above are consistent with the library's sine and cosine. -/
theorem figure_exists (x y : ℝ) (hx : Real.sin x ≠ 0) (hy : Real.sin y ≠ 0) :
    let q := 1 / Real.sin x
    let s := 1 / Real.sin y
    let m := Real.cos y / Real.sin y
    let n := Real.cos x / Real.sin x
    let p := (m + n) * Real.sin y
    let l := (m + n) * Real.cos y - s
    Real.sin x = 1 / q ∧ Real.cos x = n / q ∧ Real.sin y = 1 / s ∧ Real.cos y = m / s ∧
      Real.sin (x + y) = p / q ∧ Real.cos (x + y) = l / q := by
  intro q s m n p l
  have hpyth := Real.sin_sq_add_cos_sq y
  refine ⟨by simp [q], by simp [q, n]; field_simp, by simp [s], by simp [s, m]; field_simp, ?_, ?_⟩
  · simp only [p, q, m, n]
    rw [Real.sin_add]
    field_simp
  · simp only [l, q, m, n, s]
    rw [Real.cos_add]
    field_simp
    linear_combination (-(Real.sin x)) * hpyth

end Rediscovery.V2.SinAddition
