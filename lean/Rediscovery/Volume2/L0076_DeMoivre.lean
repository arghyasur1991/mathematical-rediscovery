import Mathlib

/-!
# Volume 2, lines 108–130: De Moivre's theorems

Notebook: `diary/volume_2/raw_research_notebook.md` lines 108–130.

The notebook states two "De moivre's theorems" and proves them:

1. `(cos θ + i sin θ)ⁿ = cos nθ + i sin nθ`, `n ∈ Z`; proof by induction from `n = 1`.
2. `(cos θ + i sin θ)^{1/n} = cos((2kπ + θ)/n) + i sin((2kπ + θ)/n)`, `k = 0, 1, …, n − 1`; proof by raising
   the right-hand side to the power `n` with (1).
3. With `θ = π/2`: `i^{1/n} = cos((4k + 1)π/2n) + i sin((4k + 1)π/2n)`.

| Notebook | Meaning | Lean |
|---|---|---|
| `cos θ + i sin θ` | a complex number of absolute value 1 | `(cos θ : ℂ) + I * (sin θ : ℂ)` with `θ : ℝ` |
| `z^{1/n} = w` | `w` is an `n`-th root of `z` | `w ^ n = z` |

The library has (1) as `Complex.cos_add_sin_mul_I_pow` (for natural `n` and complex `θ`). It is not used
here; the notebook's induction is followed.
-/

namespace Rediscovery.V2.DeMoivre

open Complex (I)

/-- **Notebook lines 116–119, the induction step.** "L.H.S = (cos θ + i sin θ)ᵐ (cos θ + i sin θ)
= (cos mθ + i sin mθ)(cos θ + i sin θ) = (cos mθ cos θ − sin mθ sin θ) + i (sin mθ cos θ + sin θ cos mθ)
= cos (m+1)θ + i sin (m+1)θ."

*Faithfulness: FAITHFUL. The product is multiplied out with `i² = −1` and the addition formulas are used,
as in the notebook.* -/
theorem step (φ θ : ℝ) :
    ((Real.cos φ : ℂ) + I * (Real.sin φ : ℂ)) * ((Real.cos θ : ℂ) + I * (Real.sin θ : ℂ))
      = (Real.cos (φ + θ) : ℂ) + I * (Real.sin (φ + θ) : ℂ) := by
  rw [Real.cos_add, Real.sin_add]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination ((Real.sin φ : ℂ) * (Real.sin θ : ℂ)) * Complex.I_mul_I

/-- **Notebook lines 109 and 113–119: De Moivre's theorem (1), for `n = 1, 2, 3, …`.**
"(cos θ + i sin θ)ⁿ = cos nθ + i sin nθ … Proof: For n = 1, it is true. Let for m it is true. T.P. P(m+1) is
true." Known as De Moivre's formula (De Moivre 1707–1722; Euler 1749).

*Faithfulness: FAITHFUL. Induction from `n = 1`, with the notebook's step.* -/
theorem de_moivre_pos (θ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ((Real.cos θ : ℂ) + I * (Real.sin θ : ℂ)) ^ n
      = (Real.cos (n * θ) : ℂ) + I * (Real.sin (n * θ) : ℂ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    rw [pow_succ, ih, step, show ((m + 1 : ℕ) : ℝ) * θ = (m : ℝ) * θ + θ by push_cast; ring]

/-- **Notebook line 109: "n ∈ Z".** The same formula for every integer `n`.

**GAP IN THE NOTEBOOK.** The induction starts at `n = 1` and goes upwards, so it proves the formula for
positive `n` only. For `n = 0` both sides are 1. For a negative `n` one more fact is needed, that the
reciprocal of `cos φ + i sin φ` is `cos φ − i sin φ = cos(−φ) + i sin(−φ)`; the notebook does not give it.

*Faithfulness: GAP FILLED. Positive `n` by the notebook's induction (`de_moivre_pos`); `n = 0` and
negative `n` are supplied here, from `cos² φ + sin² φ = 1`.* -/
theorem de_moivre_int (θ : ℝ) (n : ℤ) :
    ((Real.cos θ : ℂ) + I * (Real.sin θ : ℂ)) ^ n
      = (Real.cos (n * θ) : ℂ) + I * (Real.sin (n * θ) : ℂ) := by
  cases n with
  | ofNat m =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · simpa using de_moivre_pos θ hm
  | negSucc m =>
    rw [zpow_negSucc, de_moivre_pos θ (Nat.succ_le_succ (Nat.zero_le m))]
    -- the reciprocal of cos φ + i sin φ is cos φ − i sin φ
    apply inv_eq_of_mul_eq_one_right
    rw [Int.cast_negSucc, show (-((m + 1 : ℕ) : ℝ)) * θ = -(((m + 1 : ℕ) : ℝ) * θ) by ring,
      Real.cos_neg, Real.sin_neg]
    have h := Real.sin_sq_add_cos_sq (((m + 1 : ℕ) : ℝ) * θ)
    have hc : ((Real.sin (((m + 1 : ℕ) : ℝ) * θ) : ℂ)) ^ 2 + ((Real.cos (((m + 1 : ℕ) : ℝ) * θ) : ℂ)) ^ 2
        = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, h, Complex.ofReal_one]
    simp only [Complex.ofReal_neg]
    linear_combination hc - ((Real.sin (((m + 1 : ℕ) : ℝ) * θ) : ℂ)) ^ 2 * Complex.I_mul_I

/-- **Notebook lines 110–111 and 121–123: De Moivre's theorem (2).**
"(cos θ + i sin θ)^{1/n} = cos((2kπ + θ)/n) + i sin((2kπ + θ)/n), k = 0, 1, 2, …, (n−1)." The notebook's
proof raises the right-hand side to the power `n` by (1): each of these numbers is an `n`-th root of
`cos θ + i sin θ`. Known as the formula for the `n`-th roots of a complex number.

The notebook's proof shows that each listed number is a root. That the `n` numbers are different from each
other, and that there are no other roots, is not shown (and not claimed in so many words).

*Faithfulness: FAITHFUL.* -/
theorem nth_root (θ : ℝ) {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    ((Real.cos ((2 * k * Real.pi + θ) / n) : ℂ) + I * (Real.sin ((2 * k * Real.pi + θ) / n) : ℂ)) ^ n
      = (Real.cos θ : ℂ) + I * (Real.sin θ : ℂ) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [de_moivre_pos _ hn,
    show (n : ℝ) * ((2 * k * Real.pi + θ) / n) = θ + k * (2 * Real.pi) by field_simp; ring,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- **Notebook lines 125–127.** "Note: 0 ≤ k ≤ n−1, because if k ≥ n, 2kπ = 2(k−n)π + 2nπ … which gives the
same result": `k` and `k + n` give the same root, so only `k = 0, …, n − 1` need be listed.

*Faithfulness: FAITHFUL.* -/
theorem root_period (θ : ℝ) {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    Real.cos ((2 * ((k + n : ℤ) : ℝ) * Real.pi + θ) / n) = Real.cos ((2 * k * Real.pi + θ) / n) ∧
      Real.sin ((2 * ((k + n : ℤ) : ℝ) * Real.pi + θ) / n) = Real.sin ((2 * k * Real.pi + θ) / n) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h : (2 * ((k + n : ℤ) : ℝ) * Real.pi + θ) / n = (2 * k * Real.pi + θ) / n + 2 * Real.pi := by
    push_cast
    field_simp
    ring
  rw [h, Real.cos_add_two_pi, Real.sin_add_two_pi]
  exact ⟨rfl, rfl⟩

/-- **Notebook lines 129–130, (3).** "Putting θ = π/2, we get from (ii),
i^{1/n} = cos((4k+1)π/2n) + i sin(π(4k+1)/2n)": the `n`-th roots of `i`.

*Faithfulness: FAITHFUL. Theorem (2) with `θ = π/2`.* -/
theorem nth_root_of_I {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    ((Real.cos ((4 * k + 1) * Real.pi / (2 * n)) : ℂ)
        + I * (Real.sin ((4 * k + 1) * Real.pi / (2 * n)) : ℂ)) ^ n = I := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h := nth_root (Real.pi / 2) hn k
  rw [show (2 * (k : ℝ) * Real.pi + Real.pi / 2) / n = (4 * k + 1) * Real.pi / (2 * n) by
    field_simp; ring] at h
  rw [h, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

end Rediscovery.V2.DeMoivre
