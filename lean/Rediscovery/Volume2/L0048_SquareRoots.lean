import Mathlib

/-!
# Volume 2, lines 65–106: roots of polynomials, square roots of surds, and roots of `i`

Notebook: `diary/volume_2/raw_research_notebook.md` lines 65–106. Scans: `diary2/page3.jpg`, right-hand page
(lines 65–77), and `diary2/page4.jpg`, both pages.

Three things:

1. A remark that a polynomial of degree `n` has `n` roots (lines 65–66).
2. A formula for the square root of `(a ± c√b)/d` (lines 68–77). The notebook gives `y = b`, `p`, `q` and the
   result, without the working.
3. Roots of `i`: the `2ⁿ`-th root from the `2ⁿ⁻¹`-th (lines 94–99) by the formula of item 2 with the number
   under the radical put equal to `−1`; and the `e`-th root in four cases according to the remainder of `e`
   on division by 4 (the missing page, and lines 101–106).

| Notebook | Meaning | Lean |
|---|---|---|
| `(a ± c√b)/d` | the number whose square root is wanted | `(a + c * √b) / d` |
| `p`, `q` | the unknowns of the trial form `(p ± √y)/q` | `(a + s) / c`, `√(2 * d * (a + s)) / c` |
| `√(a² − bc²)` | | `s`, with `s ^ 2 = a ^ 2 - b * c ^ 2` |
| `ᵉR₄` | remainder of `e` on division by 4 | `e % 4` |
| `4 = F(e)` | 4 is a factor of `e` | `4 ∣ e` |
| `ᵉC_k` | binomial coefficient | `e.choose k` |
| `a^e − ᵉC₂ a^{e−2} + …` | real part of `(a + i)^e` | `reP e a` |
| `ᵉC₁ a^{e−1} − ᵉC₃ a^{e−3} + …` | imaginary part of `(a + i)^e` | `imP e a` |
-/

namespace Rediscovery.V2.SquareRoots

open Complex (I)

/-! ## 1. A polynomial of degree `n` has `n` roots (lines 65–66) -/

/-- **Notebook line 65.** "An algebraic rational polynomial expression of n degree has n roots": over the
complex numbers, counted with multiplicity. The fundamental theorem of algebra (Gauss 1799).

*Faithfulness: STATEMENT ONLY. A remark in the notebook, with no argument. Taken from the library.* -/
theorem n_roots (p : Polynomial ℂ) : p.roots.card = p.natDegree :=
  IsAlgClosed.card_roots_eq_natDegree

/-- **Notebook line 65.** "If 1 solution is known … other solutions … can be found out": when one root `x₀`
is known, the others are the roots of a polynomial of degree one less (the factor theorem).

This explains the note of line 66, "If n ≥ 6, they may not be found out": the remaining roots satisfy an
equation of degree `n − 1`, and equations of degree 5 or more have no general solution by radicals
(Abel 1824; not formalized here).

*Faithfulness: STATEMENT ONLY. A remark in the notebook. Taken from the library.* -/
theorem other_roots {p : Polynomial ℂ} {x₀ : ℂ} (hp : p ≠ 0) (h : p.IsRoot x₀) :
    ∃ q : Polynomial ℂ, p = (Polynomial.X - Polynomial.C x₀) * q ∧ q.natDegree = p.natDegree - 1 := by
  obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr h
  refine ⟨q, rfl, ?_⟩
  have hq : q ≠ 0 := right_ne_zero_of_mul hp
  rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x₀) hq, Polynomial.natDegree_X_sub_C]
  omega

/-! ## 2. The square root of `(a ± c√b)/d` (lines 68–77) -/

/-- **The identity behind the notebook's formula**, in any commutative ring: if `r² = B` and
`s² = a² − B c²`, then `(a + s + c r)² = 2 (a + s)(a + c r)`.

Stated in this generality because the notebook uses its formula twice: with `r = √b` a real square root
(line 75), and with `r = √−1 = i` ("substituting … (−1)", line 96). -/
theorem denest_sq {K : Type*} [CommRing K] (a c B r s : K) (hr : r ^ 2 = B)
    (hs : s ^ 2 = a ^ 2 - B * c ^ 2) : (a + s + c * r) ^ 2 = 2 * (a + s) * (a + c * r) := by
  linear_combination hs + c ^ 2 * hr

/-- **Notebook lines 70–74 (scan).** "Let the square root is of the form (x ± z√y)/t, or (p ± √y)/q, where
p = x/z, q = t/z; then y = b, p = (a ± √(a² − bc²))/c, and q = √(2d(a ± √(a² − bc²)))/c."

The notebook gives these values without the working. Squaring `(p + √b)/q` and comparing with
`(a + c√b)/d` gives two equations, `(p² + b)/q² = a/d` and `2p/q² = c/d`; eliminating `q` gives
`c p² − 2 a p + b c = 0`. This theorem checks that the notebook's `p` is a root of that quadratic, that its
`q` satisfies `q² = 2 p d / c`, and that `(p + √b)/q` then squares to `(a + c√b)/d`. Here `s` is either
value of `±√(a² − bc²)`.

*Faithfulness: STATEMENT ONLY. The trial form and the values of `y`, `p`, `q` are the notebook's; the
derivation is not on the page, and the values are verified here.* -/
theorem trial_form_values (a b c d s : ℝ) (hb : 0 ≤ b) (hc : c ≠ 0) (hd : 0 < d)
    (hs : s ^ 2 = a ^ 2 - b * c ^ 2) (hpos : 0 < a + s) :
    c * ((a + s) / c) ^ 2 - 2 * a * ((a + s) / c) + b * c = 0 ∧
      (√(2 * d * (a + s)) / c) ^ 2 = 2 * ((a + s) / c) * d / c ∧
      (((a + s) / c + √b) / (√(2 * d * (a + s)) / c)) ^ 2 = (a + c * √b) / d := by
  have hq : (√(2 * d * (a + s))) ^ 2 = 2 * d * (a + s) := Real.sq_sqrt (by positivity)
  have hq0 : √(2 * d * (a + s)) ≠ 0 := by
    have : 0 < √(2 * d * (a + s)) := Real.sqrt_pos.mpr (by positivity)
    exact this.ne'
  have key := denest_sq a c b (√b) s (Real.sq_sqrt hb) hs
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination hs
  · rw [div_pow, hq]
    field_simp
  · have h1 : ((a + s) / c + √b) / (√(2 * d * (a + s)) / c) = (a + s + c * √b) / √(2 * d * (a + s)) := by
      field_simp
    rw [h1, div_pow, hq, key]
    field_simp

/-- **Notebook line 75 (scan).** "Then the square root = (a ± √(a² − bc²) + √(bc²)) / √(2d(a ± √(a² − bc²)))",
squared. Here `s` is either of the two values `±√(a² − bc²)`; the formula needs `d (a + s) > 0`.

*Faithfulness: STATEMENT ONLY. The notebook states the formula; it is verified by squaring.* -/
theorem sqrt_formula_sq (a b c d s : ℝ) (hb : 0 ≤ b) (hs : s ^ 2 = a ^ 2 - b * c ^ 2)
    (hpos : 0 < 2 * d * (a + s)) :
    ((a + s + c * √b) / √(2 * d * (a + s))) ^ 2 = (a + c * √b) / d := by
  have hq : (√(2 * d * (a + s))) ^ 2 = 2 * d * (a + s) := Real.sq_sqrt hpos.le
  have key := denest_sq a c b (√b) s (Real.sq_sqrt hb) hs
  have hd : d ≠ 0 := by
    rintro rfl
    simp at hpos
  have has : a + s ≠ 0 := by
    rintro h0
    simp [h0] at hpos
  rw [div_pow, hq, key]
  field_simp

/-- **Notebook line 75, with the `+` sign inside.** For `a, d > 0`, `b, c ≥ 0` and `bc² ≤ a²`:
`√((a + c√b)/d) = (a + √(a² − bc²) + √(bc²)) / √(2d(a + √(a² − bc²)))`. Known: it is the classical rule
for the square root of a binomial surd, `√(a + √B) = √((a + s)/2) + √((a − s)/2)` with `s = √(a² − B)`
(Euclid, *Elements* X; Bhāskara II), written as a single fraction.

*Faithfulness: STATEMENT ONLY, as `sqrt_formula_sq`; that the right-hand side is the positive root is
added.* -/
theorem sqrt_formula (a b c d : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d)
    (h : b * c ^ 2 ≤ a ^ 2) :
    √((a + c * √b) / d)
      = (a + √(a ^ 2 - b * c ^ 2) + √(b * c ^ 2)) / √(2 * d * (a + √(a ^ 2 - b * c ^ 2))) := by
  have hs0 : 0 ≤ √(a ^ 2 - b * c ^ 2) := Real.sqrt_nonneg _
  have hs2 : √(a ^ 2 - b * c ^ 2) ^ 2 = a ^ 2 - b * c ^ 2 := Real.sq_sqrt (by linarith)
  have hbc : √(b * c ^ 2) = c * √b := by rw [Real.sqrt_mul hb, Real.sqrt_sq hc, mul_comm]
  have hsq := sqrt_formula_sq a b c d _ hb hs2 (by positivity)
  rw [hbc, ← hsq, Real.sqrt_sq (by positivity)]

/-- **Notebook line 75, with the `−` sign inside**, valid when `√(a² − bc²) < a`:
`√((a + c√b)/d) = (a − √(a² − bc²) + √(bc²)) / √(2d(a − √(a² − bc²)))`. -/
theorem sqrt_formula_minus (a b c d : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d)
    (h : b * c ^ 2 ≤ a ^ 2) (hlt : √(a ^ 2 - b * c ^ 2) < a) :
    √((a + c * √b) / d)
      = (a - √(a ^ 2 - b * c ^ 2) + √(b * c ^ 2)) / √(2 * d * (a - √(a ^ 2 - b * c ^ 2))) := by
  have hs2 : (-√(a ^ 2 - b * c ^ 2)) ^ 2 = a ^ 2 - b * c ^ 2 := by
    rw [neg_sq]
    exact Real.sq_sqrt (by linarith)
  have hbc : √(b * c ^ 2) = c * √b := by rw [Real.sqrt_mul hb, Real.sqrt_sq hc, mul_comm]
  have hpos : 0 < a + -√(a ^ 2 - b * c ^ 2) := by linarith
  have hsq := sqrt_formula_sq a b c d _ hb hs2 (by positivity)
  have hnum : 0 ≤ (a + -√(a ^ 2 - b * c ^ 2) + c * √b) / √(2 * d * (a + -√(a ^ 2 - b * c ^ 2))) := by
    positivity
  rw [hbc, sub_eq_add_neg, ← hsq, Real.sqrt_sq hnum]

/-- **Notebook line 77 (scan).** "* This formula gives equal sq. rt. in both ±. ∴ The exact formula is ± of
the whole formula": the two choices of sign inside the formula give the same number (the positive square
root), so the two square roots are that number and its negative.

*Faithfulness: STATEMENT ONLY. A remark in the notebook; proved from the two formulas above.* -/
theorem both_signs_equal (a b c d : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d)
    (h : b * c ^ 2 ≤ a ^ 2) (hlt : √(a ^ 2 - b * c ^ 2) < a) :
    (a + √(a ^ 2 - b * c ^ 2) + √(b * c ^ 2)) / √(2 * d * (a + √(a ^ 2 - b * c ^ 2)))
      = (a - √(a ^ 2 - b * c ^ 2) + √(b * c ^ 2)) / √(2 * d * (a - √(a ^ 2 - b * c ^ 2))) := by
  rw [← sqrt_formula a b c d ha hb hc hd h, ← sqrt_formula_minus a b c d hb hc hd h hlt]

/-- "The exact formula is ± of the whole formula": the negative of the formula is the other square root. -/
theorem neg_formula_sq (a b c d s : ℝ) (hb : 0 ≤ b) (hs : s ^ 2 = a ^ 2 - b * c ^ 2)
    (hpos : 0 < 2 * d * (a + s)) :
    (-((a + s + c * √b) / √(2 * d * (a + s)))) ^ 2 = (a + c * √b) / d := by
  rw [neg_sq, sqrt_formula_sq a b c d s hb hs hpos]

/-- **The form `(a − c√b)/d`** (the notebook's general form has `±`):
`√((a − c√b)/d) = (a + √(a² − bc²) − c√b) / √(2d(a + √(a² − bc²)))`. -/
theorem sqrt_formula_sub (a b c d : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d)
    (h : b * c ^ 2 ≤ a ^ 2) :
    √((a - c * √b) / d)
      = (a + √(a ^ 2 - b * c ^ 2) - c * √b) / √(2 * d * (a + √(a ^ 2 - b * c ^ 2))) := by
  have hs0 : 0 ≤ √(a ^ 2 - b * c ^ 2) := Real.sqrt_nonneg _
  have hs2 : √(a ^ 2 - b * c ^ 2) ^ 2 = a ^ 2 - (b * (-c) ^ 2) := by
    rw [neg_sq]
    exact Real.sq_sqrt (by linarith)
  have hsq := sqrt_formula_sq a b (-c) d _ hb hs2 (by positivity)
  -- the numerator is not negative: (c√b)² = bc² = (a − s)(a + s) ≤ (a + s)²
  have hnum : 0 ≤ a + √(a ^ 2 - b * c ^ 2) - c * √b := by
    have h1 : (c * √b) ^ 2 ≤ (a + √(a ^ 2 - b * c ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hb]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ a ^ 2 - b * c ^ 2 by linarith)]
    have h2 := sq_le_sq.mp h1 -- |c√b| ≤ |a + s|
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h2
    linarith
  have hfrac : 0 ≤ (a + √(a ^ 2 - b * c ^ 2) - c * √b) / √(2 * d * (a + √(a ^ 2 - b * c ^ 2))) :=
    div_nonneg hnum (Real.sqrt_nonneg _)
  rw [show (a - c * √b) / d = (a + -c * √b) / d by ring, ← hsq,
    show a + √(a ^ 2 - b * c ^ 2) + -c * √b = a + √(a ^ 2 - b * c ^ 2) - c * √b by ring,
    Real.sqrt_sq hfrac]

/-- **Notebook line 68 (scan): the example `(3 ± √5)/2`.** By the formula, with `a = 3`, `b = 5`, `c = 1`,
`d = 2`: `√(a² − bc²) = 2`, and the square roots are `(1 + √5)/2` (the golden ratio) and `(√5 − 1)/2`. The
notebook names the example and does not work it. -/
theorem example_three_sqrt_five :
    √((3 + √5) / 2) = (1 + √5) / 2 ∧ √((3 - √5) / 2) = (√5 - 1) / 2 := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h51 : (1 : ℝ) ≤ √5 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  constructor
  · rw [show (3 + √5) / 2 = ((1 + √5) / 2) ^ 2 by ring_nf; rw [h5]; ring]
    exact Real.sqrt_sq (by positivity)
  · rw [show (3 - √5) / 2 = ((√5 - 1) / 2) ^ 2 by ring_nf; rw [h5]; ring]
    exact Real.sqrt_sq (by linarith)

/-! ## 3a. The `2ⁿ`-th root of `i` from the `2ⁿ⁻¹`-th (lines 94–99) -/

/-- **Notebook lines 94–99.** "To find ²ⁿ√i, when ²ⁿ⁻¹√i is known. Let ²ⁿ⁻¹√i = (a + i)/b. Then by formulae,
substituting … (−1), we get ²ⁿ√i = (a + √(a²+1) + i)/√(2b(a + √(a²+1))). … ∴ ²ⁿ√i = (a + b + i)/√(2b(a + b))."

The formula of line 75 with the number under the radical equal to `−1` (so `√b` becomes `i`), `c = 1` and
`d = b`; then `√(a² − bc²) = √(a² + 1) = b`. In Lean it is the same identity `denest_sq`, now in the complex
numbers.

*Faithfulness: FAITHFUL. The notebook's substitution into its own formula.* -/
theorem sqrt_of_root_form (a b : ℝ) (hb : 0 < b) (hab : b ^ 2 = a ^ 2 + 1) :
    ((((a + b : ℝ) : ℂ) + I) / ((√(2 * b * (a + b)) : ℝ) : ℂ)) ^ 2 = ((a : ℂ) + I) / (b : ℂ) := by
  have hpos : 0 < a + b := by
    by_contra hneg
    rw [not_lt] at hneg
    nlinarith
  have hq : ((√(2 * b * (a + b)) : ℝ) : ℂ) ^ 2 = 2 * (b : ℂ) * ((a : ℂ) + b) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have key := denest_sq (K := ℂ) (a : ℂ) 1 (-1) I (b : ℂ) Complex.I_sq (by
    have : ((b ^ 2 : ℝ) : ℂ) = ((a ^ 2 + 1 : ℝ) : ℂ) := by rw [hab]
    push_cast at this
    rw [this]
    ring)
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hab' : (a : ℂ) + b ≠ 0 := by exact_mod_cast hpos.ne'
  rw [div_pow, hq]
  push_cast
  rw [show (a : ℂ) + b + I = a + b + 1 * I by ring, key]
  field_simp

/-- **Notebook line 97.** "It can be proved that b = √(a² + 1), in case the number under radical is (−1)":
if `(a + i)/b` (with `b > 0`) is a root of `i` of any order, then `b = √(a² + 1)`, because a root of `i` has
absolute value 1.

*Faithfulness: STATEMENT ONLY. "It can be proved" in the notebook; proved here by taking absolute
values.* -/
theorem b_eq_sqrt (a b : ℝ) (hb : 0 < b) (N : ℕ) (hN : N ≠ 0)
    (h : (((a : ℂ) + I) / (b : ℂ)) ^ N = I) : b = √(a ^ 2 + 1) := by
  have h1 : ‖((a : ℂ) + I) / (b : ℂ)‖ ^ N = 1 := by
    rw [← norm_pow, h, Complex.norm_I]
  have h2 : ‖((a : ℂ) + I) / (b : ℂ)‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN).mp h1
  have h3 : ‖(a : ℂ) + I‖ = √(a ^ 2 + 1) := by
    have := Complex.norm_add_mul_I a 1
    simpa using this
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hb.le, h3, div_eq_one_iff_eq hb.ne'] at h2
  exact h2.symm

/-- The numbers `a`, `b` of lines 94–99, step by step: start from `i = (0 + i)/1` and apply the rule
"`(a + i)/b` becomes `(a + b + i)/√(2b(a + b))`" again and again. `rootSeq n = (aₙ, bₙ)`. -/
noncomputable def rootSeq : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | n + 1 => ((rootSeq n).1 + (rootSeq n).2, √(2 * (rootSeq n).2 * ((rootSeq n).1 + (rootSeq n).2)))

/-- **Notebook lines 94–99, as an induction.** For every `n`, the number `(aₙ + i)/bₙ` obtained by `n`
applications of the notebook's rule is a `2ⁿ`-th root of `i`; and it is again of the shape the rule needs
(`bₙ > 0`, `bₙ² = aₙ² + 1`).

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook gives one step; the induction, and the check that the
new root has the shape `(a + i)/b` with `b = √(a² + 1)` again, are added.* -/
theorem rootSeq_spec (n : ℕ) :
    0 < (rootSeq n).2 ∧ (rootSeq n).2 ^ 2 = (rootSeq n).1 ^ 2 + 1 ∧
      ((((rootSeq n).1 : ℂ) + I) / ((rootSeq n).2 : ℂ)) ^ (2 ^ n) = I := by
  induction n with
  | zero => simp [rootSeq]
  | succ n ih =>
    obtain ⟨hb, hab, hroot⟩ := ih
    have hpos : 0 < (rootSeq n).1 + (rootSeq n).2 := by
      by_contra hneg
      rw [not_lt] at hneg
      nlinarith
    have hrad : 0 < 2 * (rootSeq n).2 * ((rootSeq n).1 + (rootSeq n).2) := by positivity
    refine ⟨Real.sqrt_pos.mpr hrad, ?_, ?_⟩
    · show √(2 * (rootSeq n).2 * ((rootSeq n).1 + (rootSeq n).2)) ^ 2
          = ((rootSeq n).1 + (rootSeq n).2) ^ 2 + 1
      rw [Real.sq_sqrt hrad.le]
      nlinarith
    · have hstep := sqrt_of_root_form (rootSeq n).1 (rootSeq n).2 hb hab
      show ((((((rootSeq n).1 + (rootSeq n).2 : ℝ)) : ℂ) + I)
          / ((√(2 * (rootSeq n).2 * ((rootSeq n).1 + (rootSeq n).2)) : ℝ) : ℂ)) ^ (2 ^ (n + 1)) = I
      rw [pow_succ', pow_mul, hstep, hroot]

/-- The first step: `√i = (1 + i)/√2`. -/
theorem sqrt_I : (((1 : ℂ) + I) / ((√2 : ℝ) : ℂ)) ^ 2 = I := by
  have h := (rootSeq_spec 1).2.2
  simpa [rootSeq] using h

/-! ## 3b. The `e`-th root of `i` (the left-hand page of `page4.jpg`, and lines 101–106) -/

/-- The real part of `(a + i)^e` as a polynomial in `a`: the notebook's
`a^e − ᵉC₂ a^{e−2} + ᵉC₄ a^{e−4} − …` (the sum over even `k` of `(−1)^{k/2} ᵉC_k a^{e−k}`). -/
noncomputable def reP (e : ℕ) (a : ℝ) : ℝ :=
  ∑ k ∈ (Finset.range (e + 1)).filter Even, (-1) ^ (k / 2) * (e.choose k) * a ^ (e - k)

/-- The imaginary part of `(a + i)^e` as a polynomial in `a`: the notebook's
`ᵉC₁ a^{e−1} − ᵉC₃ a^{e−3} + …` (the sum over odd `k` of `(−1)^{(k−1)/2} ᵉC_k a^{e−k}`). -/
noncomputable def imP (e : ℕ) (a : ℝ) : ℝ :=
  ∑ k ∈ (Finset.range (e + 1)).filter Odd, (-1) ^ (k / 2) * (e.choose k) * a ^ (e - k)

/-- **The expansion the four cases rest on** (not written out on the page): `(i + a)^e = reP + i · imP`, by
the binomial theorem and `i² = −1`. -/
theorem I_add_pow (e : ℕ) (a : ℝ) : (I + (a : ℂ)) ^ e = (reP e a : ℂ) + (imP e a : ℂ) * I := by
  rw [add_pow, ← Finset.sum_filter_add_sum_filter_not (Finset.range (e + 1)) Even]
  congr 1
  · rw [reP]
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp hk).2
    have hI : I ^ (j + j) = (-1) ^ j := by rw [← two_mul, pow_mul, Complex.I_sq]
    rw [hI, show (j + j) / 2 = j by omega]
    ring
  · rw [imP, Finset.filter_congr (fun k _ => Nat.not_even_iff_odd)]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp hk).2
    have hI : I ^ (2 * j + 1) = (-1) ^ j * I := by rw [pow_succ, pow_mul, Complex.I_sq]
    rw [hI, show (2 * j + 1) / 2 = j by omega]
    ring

/-- **Cases 1, 2 and 4 (scan of page 4; lines 101–104 for Case 4).** "ᵉ√i = (i + a)/ᵉ√(…), where a is such
that … = 0": if `a` is a root of the real part of `(a + i)^e` and the imaginary part `c` is positive, then
`(i + a)/ᵉ√c` is an `e`-th root of `i`.

On the page the equation for `a` and the number under the `e`-th root are written out separately for
`e` leaving remainder 1, 2 and 0 on division by 4; the three differ only in the sign of the last term and
in the order of the terms, and all are `reP e a = 0` and `imP e a`. (For odd `e` the page divides the
equation by `a`; the root `a = 0` it removes is the root `i` or `−i` it lists first.)

*Faithfulness: STATEMENT ONLY. The page states the method with no working; proved from the expansion.* -/
theorem root_of_I {e : ℕ} (he : e ≠ 0) {a : ℝ} (hre : reP e a = 0) (him : 0 < imP e a) :
    ((I + (a : ℂ)) / (((imP e a) ^ ((e : ℝ)⁻¹) : ℝ) : ℂ)) ^ e = I := by
  have hc : ((((imP e a) ^ ((e : ℝ)⁻¹) : ℝ) : ℂ)) ^ e = (imP e a : ℂ) := by
    rw [← Complex.ofReal_pow, Real.rpow_inv_natCast_pow him.le he]
  have hne : (imP e a : ℂ) ≠ 0 := by exact_mod_cast him.ne'
  rw [div_pow, hc, I_add_pow, hre]
  field_simp
  simp

/-- **Case 3 (scan of page 4).** "if ᵉR₄ = 3, ᵉ√i = −i, or −(i + a)/ᵉ√(1 − ᵉC₂a² + … − ᵉC₁a^{e−1})": for odd
`e`, if `a` is a root of the real part and the imaginary part is negative, then `−(i + a)/ᵉ√(−imP)` is an
`e`-th root of `i`. (For `e` leaving remainder 3 the page's `1 − ᵉC₂a² + … − ᵉC₁a^{e−1}` is `−imP e a`.)

*Faithfulness: STATEMENT ONLY, as `root_of_I`.* -/
theorem root_of_I_neg {e : ℕ} (he : Odd e) {a : ℝ} (hre : reP e a = 0) (him : imP e a < 0) :
    (-(I + (a : ℂ)) / (((-imP e a) ^ ((e : ℝ)⁻¹) : ℝ) : ℂ)) ^ e = I := by
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at he
  have hc : ((((-imP e a) ^ ((e : ℝ)⁻¹) : ℝ) : ℂ)) ^ e = -(imP e a : ℂ) := by
    rw [← Complex.ofReal_pow, Real.rpow_inv_natCast_pow (by linarith) he0]
    push_cast
    ring
  have hne : (imP e a : ℂ) ≠ 0 := by exact_mod_cast him.ne
  rw [div_pow, hc, he.neg_pow, I_add_pow, hre]
  field_simp
  simp

/-- **Case 1 (scan of page 4).** "if ᵉR₄ = 1, ᵉ√i = i": when `e` leaves remainder 1 on division by 4, `i`
is itself an `e`-th root of `i`.

*Faithfulness: STATEMENT ONLY. Stated on the page.* -/
theorem case1_I {e : ℕ} (he : e % 4 = 1) : I ^ e = I := by
  rw [← Nat.div_add_mod e 4, he, pow_add, pow_mul, Complex.I_pow_four]
  simp

/-- **Case 3 (scan of page 4).** "if ᵉR₄ = 3, ᵉ√i = −i": when `e` leaves remainder 3, `−i` is an `e`-th
root of `i`.

*Faithfulness: STATEMENT ONLY. Stated on the page.* -/
theorem case3_neg_I {e : ℕ} (he : e % 4 = 3) : (-I) ^ e = I := by
  have hodd : Odd e := Nat.odd_iff.mpr (by omega)
  rw [hodd.neg_pow, ← Nat.div_add_mod e 4, he, pow_add, pow_mul, Complex.I_pow_four]
  simp [pow_succ]

/-- The polynomials of the four cases for the smallest exponents, as on the page:

* Case 2, `e = 2`: equation `a² − 1 = 0`, under the root `²C₁ a`.
* Case 3, `e = 3`: equation `a (a² − ³C₁) = 0`, under the root `1 − ³C₂ a²` (with the sign changed).
* Case 4, `e = 4`: equation `a⁴ − ⁴C₂ a² + 1 = 0`, under the root `⁴C₁ a³ − ⁴C₁ a`.
* Case 1, `e = 5`: equation `a (a⁴ − ⁵C₂ a² + ⁵C₁) = 0`, under the root `1 − ⁵C₂ a² + ⁵C₁ a⁴`. -/
theorem small_cases (a : ℝ) :
    (reP 2 a = a ^ 2 - 1 ∧ imP 2 a = 2 * a) ∧
      (reP 3 a = a * (a ^ 2 - 3) ∧ imP 3 a = -(1 - 3 * a ^ 2)) ∧
      (reP 4 a = a ^ 4 - 6 * a ^ 2 + 1 ∧ imP 4 a = 4 * a ^ 3 - 4 * a) ∧
      (reP 5 a = a * (a ^ 4 - 10 * a ^ 2 + 5) ∧ imP 5 a = 1 - 10 * a ^ 2 + 5 * a ^ 4) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp [reP, imP, Finset.sum_filter, Finset.sum_range_succ, Nat.choose, Nat.even_iff, Nat.odd_iff] <;>
    ring

/-- **Worked check of Case 3 with `e = 3`** (not in the notebook): the equation `a² − 3 = 0` gives `a = √3`;
the number under the cube root is `1 − 3a² = −8` in the page's form, and `−(i + √3)/∛(−8) = (√3 + i)/2`,
which is `cos 30° + i sin 30°`. Its cube is `i`. -/
theorem cube_root_I : ((((√3 : ℝ) : ℂ) + I) / 2) ^ 3 = I := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hI3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
  have expand : ((((√3 : ℝ) : ℂ) + I) / 2) ^ 3
      = (((√3 : ℝ) : ℂ) ^ 2 * ((√3 : ℝ) : ℂ) + 3 * ((√3 : ℝ) : ℂ) ^ 2 * I
        + 3 * ((√3 : ℝ) : ℂ) * I ^ 2 + I ^ 3) / 8 := by ring
  rw [expand, h3, Complex.I_sq, hI3]
  ring

end Rediscovery.V2.SquareRoots
