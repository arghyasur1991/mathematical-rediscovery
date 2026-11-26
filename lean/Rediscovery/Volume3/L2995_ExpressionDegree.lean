import Mathlib

/-!
# Volume 3, lines 3367 and 3379–3442: "Chapter 8 contd. Self contained entity revisited and redefined"

Notebook: `diary/volume_3/advanced_mathematics.md` lines 3367, 3379–3442 and the footnote at line 3435.

The heading says "Chapter 8 contd.", but the subject is the "self contained entity" of the zeta chapter (lines
2343–2401, in another file), not the mutual remainder series headed "Chapter-8" at line 2984; the number is
the notebook's: the page has "Chapter 8. contd." (and on `page54.jpg` the same subject stands under "Chapter-2
Contd."). On the page the definition of an expression of degree `n` has the expression of degree `n − 1` as an
*exponent*, "∏ S_{m₁}^{E₁(n−1)}", and the condition of line 3429 is headed "A ~~necessary~~ sufficient
condition".

The passage is a scheme for classifying *written expressions*, not numbers:

* **Prime elements** `Sₙ`: a prime number `P`, `e`, `i`, `π`, and the functions `sin( )`, `log( )`.
* An **expression of degree 1**, `E(1)`: a linear combination of products of powers of prime elements whose
  exponents are plain numbers, such as `2³·e⁵·5ᵉ + 3²·sin(e)⁵`. An **expression of degree `n`**, `E(n)`: one in
  which some exponent or argument is itself an `E(n−1)`, such as `(e + 2)⁵`.
* **Secondary elements** `sin( )`, `cos( )`, `log( )` of an expression, with rules for the degree of sums,
  products and powers (Notes 1–4).
* **A sufficient condition for `E` to be a multiple of `P`**: if every term of `E = Σ Eᵢ` is
  `Eᵢ = P^(Eᵢ′)·∏ Eⱼ^(Eⱼ′)` with `Eⱼ ≠ P` and `Eᵢ′ > 0`, then `E` is a multiple of `P`, and "the exponent of
  `P` in `E` is defined as the minimum of `E₁′, E₂′, …, Eₙ′`".

The degree is a property of the way an expression is written (`9 = 3²` is an `E(1)`, `(1 + 2)²` an `E(2)`), so
it is not a function of the number and is **not formalized**. What can be stated about numbers is the
sufficient condition, for whole numbers: it is below, with the two observations that go with it.

| Notebook | Lean |
|---|---|
| `E = Σ_{i=1}^{n} Eᵢ` | `∑ i ∈ s, P ^ e i * c i` |
| `Eᵢ′`, the exponent of `P` in the `i`-th term | `e i` |
| `△_P(E) = △_P()`, `E ≡ 0 (mod P)` | `(P : ℤ) ∣ E` |
-/

namespace Rediscovery.V3.ExprDegree2995

open Finset

/-- **Notebook lines 3429–3439.** "A sufficient condition for `E` to be a multiple of `P`. Let
`E = Σ_{i=1}^{n} Eᵢ`. Then if for all `i` from 1 to `n`, `Eᵢ` can be expressed as `Eᵢ = P^(Eᵢ′)·∏ Eⱼ^(Eⱼ′)`
where `Eⱼ ≠ P` for any `j`, then `E` is a multiple of `P` if `Eᵢ′ > 0` for all `i = 1` to `n`", for
whole-number terms.

*Faithfulness: FAITHFUL (for whole numbers; the notebook means it for expressions with `e`, `π`, `sin` as
well, where "multiple of `P`" is the notion of the zeta chapter).* -/
theorem sufficient_condition {ι : Type*} (s : Finset ι) (P : ℤ) (e : ι → ℕ) (c : ι → ℤ)
    (he : ∀ i ∈ s, 0 < e i) : P ∣ ∑ i ∈ s, P ^ e i * c i := by
  apply Finset.dvd_sum
  intro i hi
  exact Dvd.dvd.mul_right (dvd_pow_self P (he i hi).ne') _

/-- **Notebook line 3440.** "In that case, the exponent of `P` in `E` is defined as the minimum of
`E₁′, E₂′, …, Eₙ′`": `E` is a multiple of `P` raised to that minimum.

*Faithfulness: FAITHFUL (the minimum is a lower bound for the exponent; see `exponent_may_exceed_minimum`).* -/
theorem pow_min_dvd {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (P : ℤ) (e : ι → ℕ) (c : ι → ℤ) :
    P ^ s.inf' hs e ∣ ∑ i ∈ s, P ^ e i * c i := by
  apply Finset.dvd_sum
  intro i hi
  exact Dvd.dvd.mul_right (pow_dvd_pow P (Finset.inf'_le e hi)) _

/-- **Notebook line 3441, Note 1.** "This condition is sufficient but not necessary for `E` to be a multiple
of `P`": `1 + 2` is a multiple of 3, and neither term is.

*Faithfulness: FAITHFUL (an instance; the notebook gives none).* -/
theorem not_necessary : (3 : ℤ) ∣ 1 + 2 ∧ ¬ (3 : ℤ) ∣ 1 ∧ ¬ (3 : ℤ) ∣ 2 := by decide

/-- The exponent "defined as the minimum" can be smaller than the true exponent of `P` in the number:
`3 + 6 = 3¹·1 + 3¹·2 = 3²`. So the definition gives a lower bound; it is a property of the expression. -/
theorem exponent_may_exceed_minimum : (3 : ℤ) ^ 1 * 1 + 3 ^ 1 * 2 = 3 ^ 2 := by norm_num

/-- **Notebook line 3393, the example `(e + 2)⁵`.** The binomial expansion, with the coefficients as they
should be. The page has "`e⁵ + 5·e⁴·2 + 5·e³·2³ + 5·e²·2⁴ + 5·e·2⁴ + 2⁵`", which is not the expansion. The
notebook's conclusion, "(e + 2)⁵ is E(2)", does not depend on the coefficients.

*Faithfulness: CORRECTED (the page's expansion is not the binomial one; it is recomputed).* -/
theorem example_expansion :
    (Real.exp 1 + 2) ^ 5 = Real.exp 1 ^ 5 + 5 * Real.exp 1 ^ 4 * 2 + 10 * Real.exp 1 ^ 3 * 2 ^ 2 +
      10 * Real.exp 1 ^ 2 * 2 ^ 3 + 5 * Real.exp 1 * 2 ^ 4 + 2 ^ 5 := by
  ring

/-- **Notebook line 3418, Note 1.** "`cos x = √(1 − sin² x) = (1 − sin² x)^(1/2)`", used to give `cos x` the same
degree as `sin x`. As an identity it holds where `cos x ≥ 0`.

*Faithfulness: CORRECTED (the condition `cos x ≥ 0` is added; without it the identity is false, for example
at `x = π`. The notebook uses the formula only to give `cos` the degree of `sin`).* -/
theorem cos_eq_sqrt {x : ℝ} (h : 0 ≤ Real.cos x) : Real.cos x = √(1 - Real.sin x ^ 2) := by
  rw [← Real.cos_sq', Real.sqrt_sq h]

end Rediscovery.V3.ExprDegree2995
