import Mathlib
import Rediscovery.Volume1.Ch6_Sec1_4_Identities
import Rediscovery.Volume2.L2201_Loops

/-!
# Volume 2, lines 2616–2941: illustrations of relational functions; relations and sets

Notebook: `diary/volume_2/raw_research_notebook.md`. The material between the while loop and the geometry
theorem that is not itself a loop (the loops are in `L2248_LoopExamples.lean`):

| Lines | Page | Content |
|---|---|---|
| 2616–2659 | 67, 68 | "Some illustrations (without proof)": 1) sign of a quadratic, 2) `iⁿ`, 3) `ωⁿ` |
| 2685–2691 | 69 | 7) `arg(x + iy)` |
| 2705–2716 | 69 | 10) the last term of `F_{mk}/F_k` |
| 2718–2727 | 69 | Note on illustration 1: one condition is enough |
| 2749–2765 | 70 | Corollary: where a product of factors `(x − aᵢ)^{±1}` is positive |
| 2770–2794 | 71 | Relations involving complex numbers |
| 2815–2843 | 72 | Notes: `R ∥ Rᶜ`, `R && Rᶜ`; subrelations; union, intersection, difference of relations |
| 2845–2865 | 72–73 | Sets by their determinant function: `N`, `W`, `Z`, the reals |
| 2867–2915 | 73–74 | `C_f` for `A ∪ B`, `A ∩ B`, `A − B`, `A Δ B`; subsets |
| 2919–2929 | 74 | "more examples": coprime tendency (not formalized; on the page `f_n = 1 − ((x % n == 0) && (n ∈ P))_f`, which makes the loop Euler's product), Fibonacci numbers |
| 2931–2941 | 75 | The convention with truth value 1 |

## Notation

| Notebook | Lean |
|---|---|
| `(R)_f` (0 if true, 1 if false) | `Rf R` |
| `g(x)` | `g x` |
| `ⁿR₄` (remainder of `n` by 4) | `n % 4` |
| `A_f` for a set `A` and an element `x` | `Rf (x ∈ A)` |
| the determinant function with truth value 1 (line 2931) | `Lf R` |
-/

namespace Rediscovery.V2.Relational

open Finset

/-! ## Illustration 1: the sign of a quadratic expression (lines 2618–2646, pages 67–68) -/

section Quadratic

variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] [Div α] [MulDivCancelClass α]

/-- The signum of a difference in determinant functions: `g(a − b) = (a < b)_f − (a > b)_f`. Not in the
notebook; a step for the two results below. -/
theorem g_sub_eq_Rf (a b : α) : g (a - b) = Rf (a < b) - Rf (a > b) := by
  rcases lt_trichotomy a b with h | h | h
  · rw [g_of_neg (sub_neg.mpr h), Rf_of_true h, Rf_of_false (not_lt.mpr h.le)]; ring
  · rw [h, sub_self, g_zero, Rf_of_false (lt_irrefl b), sub_self]
  · rw [g_of_pos (sub_pos.mpr h), Rf_of_false (not_lt.mpr h.le), Rf_of_true h]; ring

/-- **Notebook lines 2639–2646 (page 68), illustration 1.** "By calculation we can find
`g[(x − x₁)(x − x₂)] = 1 − (1 + f₃f₄)[f₁f₂(1 − f₅) + f₅(1 − f₁f₃)(1 − f₂f₄)]` where `f₁ = (x > x₁)_f`,
`f₂ = (x < x₂)_f`, `f₃ = (x == x₁)_f`, `f₄ = (x == x₂)_f`, `f₅ = (x₁ > x₂)_f`."

True for all `x, x₁, x₂` (in any order, equal or not).

*Faithfulness: STATEMENT ONLY. Given "without proof" ("by calculation"). Proved here by going through all
the orders of `x, x₁, x₂`.* -/
theorem quadratic_sign (x x₁ x₂ : α) :
    g ((x - x₁) * (x - x₂)) = 1 - (1 + Rf (x = x₁) * Rf (x = x₂)) *
      (Rf (x > x₁) * Rf (x < x₂) * (1 - Rf (x₁ > x₂)) +
        Rf (x₁ > x₂) * (1 - Rf (x > x₁) * Rf (x = x₁)) * (1 - Rf (x < x₂) * Rf (x = x₂))) := by
  rw [g_mul, g_sub_eq_Rf, g_sub_eq_Rf]
  simp only [Rf]
  split_ifs <;> first | (exfalso; order) | norm_num

/-- **Notebook lines 2624–2637 (page 67).** The sign written as a program, as on the page:
"`if (x₁ > x₂) { if (x > x₂ || x < x₁) 1 else if (x == x₂ || x == x₁) 0 else −1 } else
{ if (x > x₁ || x < x₂) 1 else if (x == x₂ || x == x₁) 0 else −1 }`". -/
def quadSignPage (x x₁ x₂ : α) : α :=
  if x₁ > x₂ then (if x > x₂ ∨ x < x₁ then 1 else if x = x₂ ∨ x = x₁ then 0 else -1)
  else (if x > x₁ ∨ x < x₂ then 1 else if x = x₂ ∨ x = x₁ then 0 else -1)

/-- The same program with the two inner conditions exchanged: `x > x₁ || x < x₂` when `x₁ > x₂`, and
`x > x₂ || x < x₁` otherwise. This is the program that the formula of line 2641 expresses. -/
def quadSignFixed (x x₁ x₂ : α) : α :=
  if x₁ > x₂ then (if x > x₁ ∨ x < x₂ then 1 else if x = x₂ ∨ x = x₁ then 0 else -1)
  else (if x > x₂ ∨ x < x₁ then 1 else if x = x₂ ∨ x = x₁ then 0 else -1)

/-- **Notebook lines 2624–2637 (page 67): the program on the page has its two cases exchanged.** When
`x₁ > x₂`, the condition `x > x₂ || x < x₁` holds for every `x`, so the program returns `1` everywhere.
With the conditions exchanged it is the sign of the quadratic.

*Faithfulness: CORRECTED. Counterexample to the page: `x₁ = 3`, `x₂ = 1`, `x = 2` (see
`quadSignPage_counterexample`). The notebook's formula (line 2641) is right and matches the corrected
program, so the slip is in writing out the program, not in the calculation.* -/
theorem quadSignFixed_eq (x x₁ x₂ : α) : g ((x - x₁) * (x - x₂)) = quadSignFixed x x₁ x₂ := by
  rw [g_mul, g_sub_eq_Rf, g_sub_eq_Rf]
  by_cases h1 : x < x₁ <;> by_cases h2 : x > x₁ <;> by_cases h3 : x < x₂ <;> by_cases h4 : x > x₂ <;>
    by_cases h5 : x₁ > x₂ <;> by_cases h6 : x = x₁ <;> by_cases h7 : x = x₂ <;>
    first
    | (exfalso; order)
    | (norm_num [quadSignFixed, Rf, h1, h2, h3, h4, h5, h6, h7]; done)
    | (norm_num [quadSignFixed, Rf, h1, h2, h3, h4, h5, h6, h7]; order)

end Quadratic

/-- The program as written on the page fails at `x₁ = 3`, `x₂ = 1`, `x = 2`: the sign of
`(2 − 3)(2 − 1)` is `−1`, the program returns `1`. -/
theorem quadSignPage_counterexample :
    g (((2 : ℤ) - 3) * (2 - 1)) = -1 ∧ quadSignPage (2 : ℤ) 3 1 = 1 := by decide

/-! ## Note on illustration 1 (lines 2718–2727, page 69) -/

section QuadraticNote

variable {α : Type*} [CommRing α] [LinearOrder α]

/-- **Notebook lines 2719–2720 and 2725–2726 (page 69).** "let `k₁ = (x₁ > x₂) ? x₁ : x₂
= x₁ + f₁(x₂ − x₁)`, `f₁ = (x₁ > x₂)_f`" and "`k₂ = x₂ + f₁(x₁ − x₂)`": the greater and the smaller of the
two numbers, each in one line.

*Faithfulness: FAITHFUL (the one-line rule of line 2278).* -/
theorem k1_k2 (x₁ x₂ : α) :
    x₁ + Rf (x₁ > x₂) * (x₂ - x₁) = max x₁ x₂ ∧ x₂ + Rf (x₁ > x₂) * (x₁ - x₂) = min x₁ x₂ := by
  by_cases h : x₁ > x₂
  · rw [Rf_of_true h, zero_mul, add_zero, zero_mul, add_zero, max_eq_left h.le, min_eq_right h.le]
    exact ⟨rfl, rfl⟩
  · have h' : x₁ ≤ x₂ := not_lt.mp h
    rw [Rf_of_false h, one_mul, one_mul, add_sub_cancel, add_sub_cancel, max_eq_right h',
      min_eq_left h']
    exact ⟨rfl, rfl⟩

variable [IsStrictOrderedRing α] [Div α] [MulDivCancelClass α]

/-- **Notebook lines 2718–2727 (page 69), Note.** "if we first deduce which is the greater no. then only
one condition is enough to get sign of f(x) … Then, `g(f(x)) = 1 − f₂f₃(1 + f₄f₅)` where `f₂ = (x > k₁)_f`,
`f₃ = (x < k₂)_f`, `f₄ = (x == k₁)_f`, `f₅ = (x == k₂)_f`, `k₁ = x₁ + f₁(x₂ − x₁)`,
`k₂ = x₂ + f₁(x₁ − x₂)`, `f₁ = (x₁ > x₂)_f`."

*Faithfulness: STATEMENT ONLY (no calculation is shown). Proved through `k₁ = max`, `k₂ = min`.* -/
theorem quadratic_sign_note (x x₁ x₂ : α) :
    g ((x - x₁) * (x - x₂)) =
      1 - Rf (x > x₁ + Rf (x₁ > x₂) * (x₂ - x₁)) * Rf (x < x₂ + Rf (x₁ > x₂) * (x₁ - x₂)) *
        (1 + Rf (x = x₁ + Rf (x₁ > x₂) * (x₂ - x₁)) * Rf (x = x₂ + Rf (x₁ > x₂) * (x₁ - x₂))) := by
  rw [(k1_k2 x₁ x₂).1, (k1_k2 x₁ x₂).2, g_mul, g_sub_eq_Rf, g_sub_eq_Rf]
  rcases le_total x₁ x₂ with h | h
  · rw [max_eq_right h, min_eq_left h]
    simp only [Rf]
    split_ifs <;> first | (exfalso; order) | norm_num
  · rw [max_eq_left h, min_eq_right h]
    simp only [Rf]
    split_ifs <;> first | (exfalso; order) | norm_num

end QuadraticNote

/-! ## Illustrations 2 and 3: `iⁿ` and `ωⁿ` (lines 2648–2659, page 68) -/

/-- **Notebook lines 2648–2651 (page 68), illustration 2.**
`iⁿ = (1 + f₁f₂f₃ − f₂f₃ − f₃) − i·f₃(f₁f₂ + f₂ − 1)` where `f₁ = (ⁿR₄ == 2)_f`, `f₂ = (ⁿR₄ == 1)_f`,
`f₃ = (ⁿR₄ == 0)_f`.

*Faithfulness: STATEMENT ONLY. Given "without proof"; proved by the four values of `n % 4`.* -/
theorem I_pow_formula (n : ℕ) :
    Complex.I ^ n = (1 + Rf (n % 4 = 2) * Rf (n % 4 = 1) * Rf (n % 4 = 0)
        - Rf (n % 4 = 1) * Rf (n % 4 = 0) - Rf (n % 4 = 0))
      - Complex.I * Rf (n % 4 = 0) * (Rf (n % 4 = 2) * Rf (n % 4 = 1) + Rf (n % 4 = 1) - 1) := by
  rw [Complex.I_pow_eq_pow_mod]
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> simp [Rf, pow_succ]

/-- **Notebook lines 2653–2659 (page 68), illustration 3.** "`ωⁿ`, where `ω³ = 1`,
`= (1 − f₂ − f₁f₂) + ω·f₂(1 − 2f₁)` where `f₁ = (ⁿR₃ == 1)_f`, `f₂ = (ⁿR₃ == 0)_f`."

True for a cube root of unity other than 1, that is, when `ω² + ω + 1 = 0`; the notebook says only
`ω³ = 1` (for `ω = 1` and `n = 2` the right side is `−2`).

*Faithfulness: STATEMENT ONLY. Given "without proof"; proved by the three values of `n % 3`, with
`ω² = −1 − ω`.* -/
theorem omega_pow_formula {K : Type*} [CommRing K] {ω : K} (hω : ω ^ 2 + ω + 1 = 0) (n : ℕ) :
    ω ^ n = (1 - Rf (n % 3 = 0) - Rf (n % 3 = 1) * Rf (n % 3 = 0))
      + ω * Rf (n % 3 = 0) * (1 - 2 * Rf (n % 3 = 1)) := by
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hmod : ω ^ n = ω ^ (n % 3) := by
    conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, h3, one_pow, one_mul]
  rw [hmod]
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> rw [h]
  · simp [Rf]
  · simp [Rf]
  · simp [Rf]
    linear_combination hω

/-- The condition `ω ≠ 1` is needed: with `ω = 1` and `n = 2` the formula gives `−2`, not `1`. -/
theorem omega_pow_formula_needs_primitive :
    (1 : ℤ) ^ 3 = 1 ∧ ((1 - Rf (2 % 3 = 0) - Rf (2 % 3 = 1) * Rf (2 % 3 = 0))
      + 1 * Rf (2 % 3 = 0) * (1 - 2 * Rf (2 % 3 = 1)) : ℤ) = -2 := by
  refine ⟨by norm_num, ?_⟩
  simp [Rf]

/-! ## Illustration 7: `arg(x + iy)` (lines 2685–2691, page 69) -/

/-- **Notebook lines 2685–2691 (page 69), illustration 7.** The right-hand side of
"`arg(x + iy) = α + 2(π − α)f₂ + f₁(1 − 2f₂)(π − 2α)` where `α = tan⁻¹|y/x|`, `f₁ = (x > 0)_f`,
`f₂ = (y > 0)_f`". -/
noncomputable def argExpr (x y : ℝ) : ℝ :=
  Real.arctan |y / x| + 2 * (Real.pi - Real.arctan |y / x|) * Rf (y > 0)
    + Rf (x > 0) * (1 - 2 * Rf (y > 0)) * (Real.pi - 2 * Real.arctan |y / x|)

/-- The reference angle `α = tan⁻¹|y/x|`: `r·cos α = |x|` and `r·sin α = |y|`, `r = √(x² + y²)`. -/
theorem cos_sin_alpha {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    Real.sqrt (x ^ 2 + y ^ 2) * Real.cos (Real.arctan |y / x|) = |x| ∧
    Real.sqrt (x ^ 2 + y ^ 2) * Real.sin (Real.arctan |y / x|) = |y| := by
  have hax : 0 < |x| := abs_pos.mpr hx
  have hr : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1 : 1 + |y / x| ^ 2 = (x ^ 2 + y ^ 2) / |x| ^ 2 := by
    rw [abs_div, div_pow, sq_abs, sq_abs]; field_simp
  have h2 : Real.sqrt (1 + |y / x| ^ 2) = Real.sqrt (x ^ 2 + y ^ 2) / |x| := by
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hax.le]
  rw [Real.cos_arctan, Real.sin_arctan, h2, abs_div]
  constructor <;> field_simp

/-- **Notebook lines 2685–2691 (page 69), illustration 7.** The angle given by the expression is an
argument of `x + iy`: `x = r·cos θ` and `y = r·sin θ` with `r = √(x² + y²)`.

True for `x ≠ 0` (on the imaginary axis `y/x` is not defined; the notebook does not exclude it). The value
lies in `(0, 2π]`: it is the argument counted from `0` to `2π`, and a positive real number gets `2π`, not
`0`.

*Faithfulness: STATEMENT ONLY. Given "without proof"; proved quadrant by quadrant (`θ = α`, `2π − α`,
`π − α`, `π + α`).* -/
theorem arg_expression {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    x = Real.sqrt (x ^ 2 + y ^ 2) * Real.cos (argExpr x y) ∧
    y = Real.sqrt (x ^ 2 + y ^ 2) * Real.sin (argExpr x y) := by
  obtain ⟨hc, hs⟩ := cos_sin_alpha hx y
  unfold argExpr
  rcases lt_or_gt_of_ne hx with hx' | hx' <;> by_cases hy : y > 0
  · -- second quadrant: θ = π − α
    rw [Rf_of_false (not_lt.mpr hx'.le), Rf_of_true hy]
    have hθ : Real.arctan |y / x| + 2 * (Real.pi - Real.arctan |y / x|) * 0
        + 1 * (1 - 2 * 0) * (Real.pi - 2 * Real.arctan |y / x|) = Real.pi - Real.arctan |y / x| := by
      ring
    rw [hθ, Real.cos_pi_sub, Real.sin_pi_sub, mul_neg, hc, hs, abs_of_neg hx', abs_of_pos hy]
    exact ⟨by ring, rfl⟩
  · -- third quadrant (and the negative real axis): θ = π + α
    rw [Rf_of_false (not_lt.mpr hx'.le), Rf_of_false hy]
    have hθ : Real.arctan |y / x| + 2 * (Real.pi - Real.arctan |y / x|) * 1
        + 1 * (1 - 2 * 1) * (Real.pi - 2 * Real.arctan |y / x|) = Real.arctan |y / x| + Real.pi := by
      ring
    rw [hθ, Real.cos_add_pi, Real.sin_add_pi, mul_neg, mul_neg, hc, hs, abs_of_neg hx',
      abs_of_nonpos (not_lt.mp hy)]
    exact ⟨by ring, by ring⟩
  · -- first quadrant: θ = α
    rw [Rf_of_true hx', Rf_of_true hy]
    have hθ : Real.arctan |y / x| + 2 * (Real.pi - Real.arctan |y / x|) * 0
        + 0 * (1 - 2 * 0) * (Real.pi - 2 * Real.arctan |y / x|) = Real.arctan |y / x| := by ring
    rw [hθ, hc, hs, abs_of_pos hx', abs_of_pos hy]
    exact ⟨rfl, rfl⟩
  · -- fourth quadrant (and the positive real axis): θ = 2π − α
    rw [Rf_of_true hx', Rf_of_false hy]
    have hθ : Real.arctan |y / x| + 2 * (Real.pi - Real.arctan |y / x|) * 1
        + 0 * (1 - 2 * 1) * (Real.pi - 2 * Real.arctan |y / x|)
          = 2 * Real.pi - Real.arctan |y / x| := by ring
    rw [hθ, Real.cos_two_pi_sub, Real.sin_two_pi_sub, mul_neg, hc, hs, abs_of_pos hx',
      abs_of_nonpos (not_lt.mp hy)]
    exact ⟨rfl, by ring⟩

/-! ## Illustration 10: the last term of `F_{mk}/F_k` (lines 2705–2716, page 69) -/

/-- **Notebook lines 2709–2716 (page 69).** The notebook's `x`, the last term of the expansion:
`x = f₁[1 − f₃(1 + (−1)ᵏ)] − c(−1)ᵏ(1 − f₁)(1 − f₂(1 + (−1)ᵏ))` where `f₁ = (m % 2 == 0)_f`,
`f₂ = (m % 4 == 0)_f`, `f₃ = ((m − 1) % 4 == 0)_f`. Here `s` stands for `(−1)ᵏ`. (On the page the factor
`(1 − f₁)` is written in above the line, and a second line is struck out.) -/
noncomputable def lastTermX (m : ℕ) (c s : ℤ) : ℤ :=
  Rf (m % 2 = 0) * (1 - Rf ((m - 1) % 4 = 0) * (1 + s))
    - c * s * (1 - Rf (m % 2 = 0)) * (1 - Rf (m % 4 = 0) * (1 + s))

/-- For odd `m = 2t + 1` the notebook's `x` is `(−(−1)ᵏ)ᵗ`. -/
theorem lastTermX_odd (t : ℕ) (c : ℤ) {s : ℤ} (hs : s ^ 2 = 1) :
    lastTermX (2 * t + 1) c s = (-s) ^ t := by
  have hs' : (-s) ^ 2 = 1 := by rw [neg_sq, hs]
  unfold lastTermX
  rw [Rf_of_false (by omega : ¬ (2 * t + 1) % 2 = 0)]
  rcases Nat.even_or_odd' t with ⟨u, hu | hu⟩
  · rw [hu, Rf_of_true (by omega : (2 * (2 * u) + 1 - 1) % 4 = 0), pow_mul, hs', one_pow]; ring
  · rw [hu, Rf_of_false (by omega : ¬ (2 * (2 * u + 1) + 1 - 1) % 4 = 0), pow_succ, pow_mul, hs',
      one_pow]
    ring

/-- For even `m = 2t + 2` the notebook's `x` is `c·(−(−1)ᵏ)ᵗ`. -/
theorem lastTermX_even (t : ℕ) (c : ℤ) {s : ℤ} (hs : s ^ 2 = 1) :
    lastTermX (2 * t + 2) c s = c * (-s) ^ t := by
  have hs' : (-s) ^ 2 = 1 := by rw [neg_sq, hs]
  unfold lastTermX
  rw [Rf_of_true (by omega : (2 * t + 2) % 2 = 0)]
  rcases Nat.even_or_odd' t with ⟨u, hu | hu⟩
  · rw [hu, Rf_of_false (by omega : ¬ (2 * (2 * u) + 2) % 4 = 0), pow_mul, hs', one_pow]
    linear_combination c * hs
  · rw [hu, Rf_of_true (by omega : (2 * (2 * u + 1) + 2) % 4 = 0), pow_succ, pow_mul, hs', one_pow]
    ring

/-- **Notebook lines 2705–2716 (page 69), illustration 10.** "If `F_n` denotes the nth term of General
Fibonacci series, `F_{mk}/F_k = c^{m−1} − (−1)ᵏ·ᵐ⁻²C₁·c^{m−3} + ᵐ⁻³C₂·c^{m−5} − … + x` where
`c = F_{k−1} + F_{k+1}` and `x = …`".

The expansion is Volume 1's `F_mul_expansion` (§6.4, page 56), whose `j`th term is
`(−(−1)ᵏ)ʲ·ᵐ⁻¹⁻ʲC_j·c^{m−1−2j}`. Its last non-zero term is the term `j = t` for `m = 2t + 1` or `2t + 2`:

* `m = 2t + 1`: the last term is `(−(−1)ᵏ)ᵗ`, and the notebook's `x` is equal to it;
* `m = 2t + 2`: the last term is `(t + 1)·c·(−(−1)ᵏ)ᵗ`, and the notebook's `x` is `c·(−(−1)ᵏ)ᵗ`:
  **the coefficient `m/2 = t + 1` is missing**. So `x` is right for odd `m` and for `m = 2`, and wrong for
  even `m ≥ 4`.

*Faithfulness: CORRECTED. Counterexample: `m = 4`, `k = 1`: `F₄/F₁ = 3 = c³ + 2c` with `c = 1`, while
`c³ + x = 2` (see `lastTermX_counterexample`).* -/
theorem last_term (t : ℕ) (c : ℤ) {s : ℤ} (hs : s ^ 2 = 1) :
    (-s) ^ t * (((2 * t + 1) - 1 - t).choose t : ℤ) * c ^ ((2 * t + 1) - 1 - 2 * t)
        = lastTermX (2 * t + 1) c s ∧
    (-s) ^ t * (((2 * t + 2) - 1 - t).choose t : ℤ) * c ^ ((2 * t + 2) - 1 - 2 * t)
        = (t + 1) * lastTermX (2 * t + 2) c s := by
  rw [lastTermX_odd t c hs, lastTermX_even t c hs]
  constructor
  · rw [show 2 * t + 1 - 1 - t = t by omega, show 2 * t + 1 - 1 - 2 * t = 0 by omega,
      Nat.choose_self]
    simp
  · rw [show 2 * t + 2 - 1 - t = t + 1 by omega, show 2 * t + 2 - 1 - 2 * t = 1 by omega,
      Nat.choose_succ_self_right]
    push_cast
    ring

open Rediscovery.V1.Ch6 in
/-- The counterexample for even `m`: `m = 4`, `k = 1`. Here `c = F₀ + F₂ = 1`, `(−1)ᵏ = −1`,
`F₄/F₁ = 3 = c³ − (−1)ᵏ·²C₁·c`, and the notebook's `x` is `1`, so "`c³ + x`" is `2`. -/
theorem lastTermX_counterexample :
    Fz 4 = 3 ∧ Fz 1 = 1 ∧ cLucas 1 = 1 ∧ bracket 1 1 4 = 3 ∧ lastTermX 4 1 (-1) = 1 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  have h := lastTermX_even 1 1 (s := -1) (by norm_num)
  simpa using h

/-! ## Corollary: where a product of factors is positive (lines 2749–2765, page 70) -/

section SignOfProduct

variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] [Div α] [MulDivCancelClass α]
variable {ι : Type*}

/-- The signum of a product is the product of the signums. -/
theorem g_prod (s : Finset ι) (f : ι → α) : g (∏ i ∈ s, f i) = ∏ i ∈ s, g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, g_mul, ih]

open Classical in
/-- **Notebook lines 2749–2759 (page 70), Corollary, for the product `(x − a₁)(x − a₂)…(x − a_n)`.** The
sign of the product at a point `x` that is none of the `aᵢ` is `(−1)` to the number of `aᵢ` above `x`.

This is the content of the notebook's two lists of intervals: `x ∈ (k₁, ∞)` has no `aᵢ` above it,
`x ∈ (k₃, k₂)` has two, …, `x ∈ (k_{2m+1}, k_{2m})` has `2m` (product positive); `x ∈ (k₂, k₁)` has one, …,
`x ∈ (k_{2m}, k_{2m−1})` has `2m − 1` (product negative), where `k₁ > k₂ > …` are the `aᵢ` in descending
order (`sortK` in `L2248_LoopExamples.lean`).

*Faithfulness: STATEMENT ONLY. No proof in the notebook. The passage between "x lies between `k_{j+1}` and
`k_j`" and "exactly `j` of the `aᵢ` are above `x`" is not formalized.* -/
theorem sign_of_product [Fintype ι] (a : ι → α) (x : α) (hx : ∀ i, x ≠ a i) :
    g (∏ i, (x - a i)) = (-1) ^ (univ.filter (fun i => x < a i)).card := by
  rw [g_prod]
  have h : ∀ i ∈ (univ : Finset ι), g (x - a i) = if x < a i then -1 else 1 := by
    intro i _
    by_cases hi : x < a i
    · rw [ite_eq_left hi, g_of_neg (sub_neg.mpr hi)]
    · rw [ite_eq_right hi, g_of_pos (sub_pos.mpr (lt_of_le_of_ne (not_lt.mp hi) (hx i).symm))]
  rw [prod_congr rfl h, prod_ite, prod_const_one, mul_one, prod_const]

/-- **Notebook lines 2758–2765 (page 70).** "The interval `(−∞, k_n)` comes in the domain of (i) or (ii)
depending whether n is even or odd respectively, ∴ `[(−∞, k_n) ∈ D_{(f(x)>0)}]_f = (n % 2 == 0)_f`. It can
also be written as `(−∞, k_n) ∈ D_{((−1)ⁿ f(x) > 0)}`."

Below all the `aᵢ` the sign of the product is `(−1)ⁿ`.

*Faithfulness: STATEMENT ONLY (asserted; it is `sign_of_product` with all `n` of the `aᵢ` above `x`).* -/
theorem sign_below_all [Fintype ι] (a : ι → α) (x : α) (hx : ∀ i, x < a i) :
    g (∏ i, (x - a i)) = (-1) ^ Fintype.card ι := by
  classical
  rw [sign_of_product a x (fun i => (hx i).ne)]
  congr 1
  rw [filter_true_of_mem (fun i _ => hx i), card_univ]

end SignOfProduct

/-- The signum of a real number is unchanged by taking the reciprocal: this is why the exponents `±1` in
the notebook's `f(x) = (x − a₁)^{±1}…(x − a_n)^{±1}` do not affect the sign. -/
theorem g_zpow_pm_one {y : ℝ} (hy : y ≠ 0) {e : ℤ} (he : e = 1 ∨ e = -1) : g (y ^ e) = g y := by
  rcases he with he | he
  · rw [he, zpow_one]
  · rw [he, zpow_neg_one]
    rcases lt_or_gt_of_ne hy with h | h
    · rw [g_of_neg (inv_lt_zero.mpr h), g_of_neg h]
    · rw [g_of_pos (inv_pos.mpr h), g_of_pos h]

open Classical in
/-- **Notebook lines 2749–2757 (page 70), Corollary, as stated:** "If
`f(x) = (x − a₁)^{±1}·(x − a₂)^{±1}…(x − a_n)^{±1}`, then Domain of x when (i) `f(x) > 0`
`= (k₁, ∞) ∪ (k₃, k₂) ∪ … ∪ (k_{2m+1}, k_{2m}) ∪ …`; (ii) `f(x) < 0 = (k₂, k₁) ∪ (k₄, k₃) ∪ …`".

For real `x` different from every `aᵢ`: the sign of `f(x)` is `+1` or `−1` as the number of `aᵢ` above `x`
is even or odd. For the notebook's intervals this needs the `aᵢ` to be different from one another (with a
repeated `aᵢ`, as in `(x − 1)²`, the `k` are not defined; see `sortK_ties`).

*Faithfulness: STATEMENT ONLY.* -/
theorem domain_sign {ι : Type*} [Fintype ι] (a : ι → ℝ) (e : ι → ℤ) (he : ∀ i, e i = 1 ∨ e i = -1)
    (x : ℝ) (hx : ∀ i, x ≠ a i) :
    g (∏ i, (x - a i) ^ e i) = (-1) ^ (univ.filter (fun i => x < a i)).card := by
  rw [← sign_of_product a x hx, g_prod, g_prod]
  exact prod_congr rfl fun i _ => g_zpow_pm_one (sub_ne_zero.mpr (hx i)) (he i)

/-! ## Relations involving complex numbers (lines 2770–2794, page 71) -/

/-- **Notebook lines 2773–2782 (page 71).** "z is complex iff `z != |z|` and `z != −|z|`. Proof: let
`z = a + ib`; ∴ z is complex if `b ≠ 0`. `|z| = √(a² + b²)`. if `a + ib = ±√(a² + b²)` ⇒
`(a + ib)² = a² + b²` ⇒ `a² − b² + 2abi = a² + b²`. But R.H.S is real ∴ `2ab = 0` or `ab = 0`.
∴ `a² − b² = a² + b²` ⇒ `2b² = 0` or `b = 0`. or z is real."

("Complex" here means "not real".) This is the direction the notebook proves: if `z = ±|z|` then `z` is
real.

*Faithfulness: FAITHFUL. Square both sides and compare real parts, as the notebook does. (Its remark
"`2ab = 0`" from the imaginary parts is true and not needed.)* -/
theorem real_of_eq_abs {z : ℂ} (h : z = ((‖z‖ : ℝ) : ℂ) ∨ z = -((‖z‖ : ℝ) : ℂ)) : z.im = 0 := by
  -- (a + ib)² = a² + b²
  have hsq : z ^ 2 = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
    rcases h with h | h
    · exact congrArg (fun w => w ^ 2) h
    · have h' := congrArg (fun w => w ^ 2) h
      simpa [neg_sq] using h'
  -- the real parts: a² − b² = a² + b²
  have hre := congrArg Complex.re hsq
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre' : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [pow_two, Complex.mul_re]; ring
  rw [← Complex.ofReal_pow, Complex.ofReal_re, hnorm, hre'] at hre
  -- 2b² = 0, so b = 0
  have hb : z.im ^ 2 = 0 := by linarith
  exact pow_eq_zero_iff two_ne_zero |>.mp hb

/-- The other direction, which the notebook uses and does not argue: a real number is `|z|` or `−|z|`. -/
theorem eq_abs_of_real {z : ℂ} (h : z.im = 0) : z = ((‖z‖ : ℝ) : ℂ) ∨ z = -((‖z‖ : ℝ) : ℂ) := by
  have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
  have hn : ‖z‖ = |z.re| := by
    conv_lhs => rw [hz]
    simp
  rcases le_total 0 z.re with h0 | h0
  · left
    rw [hn, abs_of_nonneg h0]
    exact hz
  · right
    rw [hn, abs_of_nonpos h0]
    push_cast
    rw [neg_neg]
    exact hz

/-- **Notebook line 2773 (page 71).** "z is complex iff `z != |z|` and `z != −|z|`."

*Faithfulness: FAITHFUL, DETAIL ADDED. One direction is `real_of_eq_abs` (the notebook's proof); the
converse is added.* -/
theorem complex_iff (z : ℂ) :
    z.im ≠ 0 ↔ (z ≠ ((‖z‖ : ℝ) : ℂ) ∧ z ≠ -((‖z‖ : ℝ) : ℂ)) := by
  constructor
  · intro h
    exact ⟨fun h1 => h (real_of_eq_abs (Or.inl h1)), fun h2 => h (real_of_eq_abs (Or.inr h2))⟩
  · rintro ⟨h1, h2⟩ him
    rcases eq_abs_of_real him with h | h
    · exact h1 h
    · exact h2 h

/-- **Notebook line 2794 (page 71), Corollary.** "`(z₁ == z₂)_f = g|z₁ − z₂|` whether `(z₁, z₂) ∈ R` or
`(z₁, z₂) ∈ C`." For complex numbers `|·|` is the modulus, a real number, so `g` of it is `0` or `1`.

*Faithfulness: STATEMENT ONLY (stated as a corollary; the two cases `z₁ = z₂` and `z₁ ≠ z₂`).* -/
theorem Rf_eq_complex (z₁ z₂ : ℂ) : (Rf (z₁ = z₂) : ℝ) = g ‖z₁ - z₂‖ := by
  by_cases h : z₁ = z₂
  · rw [Rf_of_true h, h, sub_self, norm_zero, g_zero]
  · rw [Rf_of_false h, g_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))]

/-- **Notebook lines 2784–2792 (page 71).** "Thus, f(z) which will return 0 if z is complex and 1 if z is
real can be represented as `f(z) = (z == |z|) || (z == −|z|) ? 1 : 0 = 1 − f` where `f = R_f`. Now, we know
`(a == b)_f = g|a − b|`. Similarly, `f = g|z − |z||·g|z + |z|| = g|z² − |z|²|` ∴ `f(z) = 1 − g|z² − |z|²|`.
Since `|z² − |z|²|` is real `g() = 1 or 0`."

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's steps: the OR rule (a product), the corollary for
`==`, then `g(u)·g(v) = g(uv)` and `|u|·|v| = |uv|`, which it uses without saying.* -/
theorem complex_test (z : ℂ) :
    (Rf (z = ((‖z‖ : ℝ) : ℂ) ∨ z = -((‖z‖ : ℝ) : ℂ)) : ℝ) = g ‖z ^ 2 - ((‖z‖ : ℝ) : ℂ) ^ 2‖ ∧
    1 - g ‖z ^ 2 - ((‖z‖ : ℝ) : ℂ) ^ 2‖ = Lf (z.im = 0) := by
  have h1 : (Rf (z = ((‖z‖ : ℝ) : ℂ) ∨ z = -((‖z‖ : ℝ) : ℂ)) : ℝ)
      = g ‖z ^ 2 - ((‖z‖ : ℝ) : ℂ) ^ 2‖ := by
    calc (Rf (z = ((‖z‖ : ℝ) : ℂ) ∨ z = -((‖z‖ : ℝ) : ℂ)) : ℝ)
        = Rf (z = ((‖z‖ : ℝ) : ℂ)) * Rf (z = -((‖z‖ : ℝ) : ℂ)) := Rf_or _ _
      _ = g ‖z - ((‖z‖ : ℝ) : ℂ)‖ * g ‖z + ((‖z‖ : ℝ) : ℂ)‖ := by
          rw [Rf_eq_complex, Rf_eq_complex, sub_neg_eq_add]
      _ = g (‖z - ((‖z‖ : ℝ) : ℂ)‖ * ‖z + ((‖z‖ : ℝ) : ℂ)‖) := (g_mul _ _).symm
      _ = g ‖z ^ 2 - ((‖z‖ : ℝ) : ℂ) ^ 2‖ := by rw [← norm_mul]; congr 2; ring
  refine ⟨h1, ?_⟩
  rw [← h1, Lf]
  congr 1
  exact Rf_congr ⟨real_of_eq_abs, eq_abs_of_real⟩

/-! ## Notes on `R ∥ Rᶜ` and `R && Rᶜ` (lines 2815–2828; page 72) -/

section Notes

variable {α : Type*} [CommRing α] [IsDomain α]

/-- **Notebook lines 2815–2820.** "Note: 1) If `R = R₁ ∥ R₁ᶜ`, `R_f = 0`, i.e. R is true always. Proof: Let
`(R₁)_f = f₁`, `(R₁ᶜ)_f = 1 − f₁` ∴ `R_f = f₁(1 − f₁) = f₁ − f₁² = f₁ − f₁ = 0`."

The law of the excluded middle, in arithmetic.

*Faithfulness: FAITHFUL.* -/
theorem Rf_or_compl (R : Prop) : (Rf (R ∨ ¬R) : α) = 0 := by
  have hsq : (Rf R : α) ^ 2 = Rf R := Rf_sq R
  calc (Rf (R ∨ ¬R) : α) = Rf R * (1 - Rf R) := by rw [Rf_or, Rf_not]
    _ = Rf R - Rf R ^ 2 := by ring
    _ = Rf R - Rf R := by rw [hsq]
    _ = 0 := sub_self _

/-- **Notebook lines 2824–2828.** "2) If `R = R₁ && R₁ᶜ`, `R_f = 1`, i.e. R is false. Proof: Let
`(R₁)_f = f` ⇒ `(R₁ᶜ)_f = 1 − f` ∴ `R_f = 1 − (1 − f)·f = 1 − 0 = 1`."

The law of non-contradiction, in arithmetic.

*Faithfulness: FAITHFUL.* -/
theorem Rf_and_compl (R : Prop) : (Rf (R ∧ ¬R) : α) = 1 := by
  have hsq : (Rf R : α) ^ 2 = Rf R := Rf_sq R
  calc (Rf (R ∧ ¬R) : α) = 1 - (1 - Rf R) * (1 - (1 - Rf R)) := by rw [Rf_and', Rf_not]
    _ = 1 - (Rf R - Rf R ^ 2) := by ring
    _ = 1 - (Rf R - Rf R) := by rw [hsq]
    _ = 1 := by ring

end Notes

/-! ## Subrelations; union, intersection and difference of relations (lines 2830–2843) -/

/-- **Notebook line 2830.** "Subrelation: If R is a relation and `R₁` be another relation such that
whenever `R₁` is true R is also true then `R₁` is called the subrelation of R. Denoted as `R₁ ⊆ R` …
e.g. `(<) ⊆ (≤)`, `(==) ⊆ (≥)`."

*Faithfulness: FAITHFUL (examples of a definition).* -/
theorem subrelation_examples {β : Type*} [LinearOrder β] (a b : β) :
    (a < b → a ≤ b) ∧ (a = b → a ≥ b) :=
  ⟨le_of_lt, fun h => le_of_eq h.symm⟩

/-- **Notebook line 2835.** "If `R₁ ∩ R₂ = φ`, it means both `R₁` and `R₂` can't be true simultaneously.
This is when `R₂ ⊆ R₁ᶜ`."

*Faithfulness: FAITHFUL.* -/
theorem inter_empty_iff (R₁ R₂ : Prop) : ¬ (R₁ ∧ R₂) ↔ (R₂ → ¬ R₁) := by tauto

/-- **Notebook lines 2837–2840.** "`R₁ − R₂` … `R = R₁ ∩ R₂ᶜ` and equivalent to `R₁ && R₂ᶜ`. for e.g.
`(≥) − (>) = (==) ≡ (≥) && (≤)`."

*Faithfulness: FAITHFUL.* -/
theorem relation_difference_example {β : Type*} [LinearOrder β] (a b : β) :
    ((a ≥ b ∧ ¬ a > b) ↔ a = b) ∧ (a = b ↔ (a ≥ b ∧ a ≤ b)) := by
  refine ⟨⟨fun h => le_antisymm (not_lt.mp h.2) h.1, fun h => ⟨le_of_eq h.symm, not_lt.mpr (le_of_eq h)⟩⟩,
    ⟨fun h => ⟨le_of_eq h.symm, le_of_eq h⟩, fun h => le_antisymm h.2 h.1⟩⟩

/-- **Notebook line 2842.** "`R ∪ Rᶜ = R_u`, where `R_u` is the universal relation satisfied by everyone.
`(R_u)_f = 0`, `(φ)_f = 1`."

*Faithfulness: FAITHFUL.* -/
theorem Rf_universal_empty {α : Type*} [Zero α] [One α] :
    (Rf True : α) = 0 ∧ (Rf False : α) = 1 :=
  ⟨Rf_of_true trivial, Rf_of_false not_false⟩

/-! ## Sets given by a determinant function (lines 2845–2865) -/

/-- **Notebook line 2857.** "`Z_f = (x − [x] == 0)_f`, set of integers": a real number is an integer
exactly when it equals its integral part.

*Faithfulness: STATEMENT ONLY.* -/
theorem integer_iff (x : ℝ) : (∃ n : ℤ, x = n) ↔ x - (⌊x⌋ : ℝ) = 0 := by
  constructor
  · rintro ⟨n, rfl⟩
    rw [Int.floor_intCast, sub_self]
  · intro h
    exact ⟨⌊x⌋, by linarith⟩

/-- **Notebook lines 2855–2856.** "`W_f = 1 − (1 − f₁)(1 − f₂)` where `f₁ = (x >= 0)_f`,
`f₂ = (x − [x] == 0)_f`" (set of whole nos): the two conditions for a whole number.

*Faithfulness: STATEMENT ONLY.* -/
theorem whole_iff (x : ℝ) : (∃ n : ℕ, x = n) ↔ (x ≥ 0 ∧ x - (⌊x⌋ : ℝ) = 0) := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨Nat.cast_nonneg n, by rw [Int.floor_natCast]; simp⟩
  · rintro ⟨h0, h⟩
    have hx : x = (⌊x⌋ : ℝ) := by linarith
    have hfl : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr h0
    refine ⟨⌊x⌋.toNat, ?_⟩
    calc x = (⌊x⌋ : ℝ) := hx
      _ = ((⌊x⌋.toNat : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg hfl]
      _ = ((⌊x⌋.toNat : ℕ) : ℝ) := Int.cast_natCast _

/-- **Notebook lines 2847–2852.** "if x is a natural no. it must satisfy the following conditions:
1) `x > 0` 2) `x − [x] = 0`. Thus, `N_f = 1 − (1 − f₁)(1 − f₂)`, where `f₁ = (x > 0)_f`,
`f₂ = (x − [x] == 0)_f`."

*Faithfulness: FAITHFUL (the AND rule of Note (1), line 2443, applied to the two conditions).* -/
theorem natural_formula (x : ℝ) :
    (Rf (∃ n : ℕ, 0 < n ∧ x = n) : ℝ) = 1 - (1 - Rf (x > 0)) * (1 - Rf (x - (⌊x⌋ : ℝ) = 0)) := by
  rw [← Rf_and']
  apply Rf_congr
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨Nat.cast_pos.mpr hn, ((whole_iff _).mp ⟨n, rfl⟩).2⟩
  · rintro ⟨h0, h⟩
    obtain ⟨n, hn⟩ := (whole_iff x).mpr ⟨h0.le, h⟩
    exact ⟨n, Nat.cast_pos.mp (by rw [← hn]; exact h0), hn⟩

/-- **Notebook line 2858.** "`R_f = (z² == |z|²)_f`, set of real nos."

*Faithfulness: STATEMENT ONLY (it is the argument of line 2777, "`(a + ib)² = a² + b²`" ⇒ `b = 0`).* -/
theorem real_iff_sq (z : ℂ) : z.im = 0 ↔ z ^ 2 = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
  constructor
  · intro h
    rcases eq_abs_of_real h with h' | h'
    · exact congrArg (fun w => w ^ 2) h'
    · have h'' := congrArg (fun w => w ^ 2) h'
      simpa [neg_sq] using h''
  · intro hsq
    have hre := congrArg Complex.re hsq
    have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hre' : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [pow_two, Complex.mul_re]; ring
    rw [← Complex.ofReal_pow, Complex.ofReal_re, hnorm, hre'] at hre
    have hb : z.im ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.mp hb

/-- **Notebook lines 2859–2860.** "`Cᶜ_f = (z != z̄)_f`, set of pure complex nos.": a number is not real
exactly when it differs from its conjugate.

*Faithfulness: STATEMENT ONLY.* -/
theorem nonreal_iff_conj (z : ℂ) : z.im ≠ 0 ↔ z ≠ (starRingEnd ℂ) z := by
  rw [Ne, Ne, eq_comm (a := z), Complex.conj_eq_iff_im]

/-! ## The determinant function of `A ∪ B`, `A ∩ B`, `A − B`, `A Δ B` (lines 2867–2905) -/

section Sets

variable {α : Type*} [CommRing α] {U : Type*} (A B : Set U) (x : U)

/-- **Notebook lines 2868–2873.** "1) `C = A ∪ B`: `A_f·B_f`. Proof: `(x ∈ A ∪ B)_f` ⇒
`(x ∈ A or x ∈ B)_f` ∴ `(x ∈ A)_f·(x ∈ B)_f = A_f·B_f`."

*Faithfulness: FAITHFUL.* -/
theorem Rf_union : (Rf (x ∈ A ∪ B) : α) = Rf (x ∈ A) * Rf (x ∈ B) := Rf_or _ _

/-- **Notebook lines 2875–2877.** "2) `A ∩ B`: ∵ `x ∈ A ∩ B` ⇒ `x ∈ A and x ∈ B`:
`1 − (1 − A_f)(1 − B_f)`."

*Faithfulness: FAITHFUL.* -/
theorem Rf_inter : (Rf (x ∈ A ∩ B) : α) = 1 - (1 - Rf (x ∈ A)) * (1 - Rf (x ∈ B)) := Rf_and' _ _

variable [IsDomain α]

/-- **Notebook lines 2879–2884.** "3) `A − B`: ∵ `x ∈ A − B` ⇒ `x ∈ A and x ∉ B` ⇒ `x ∈ A and x ∈ Bᶜ`:
`1 − B_f(1 − A_f)`. 4) `B − A`: `1 − A_f(1 − B_f)`."

*Faithfulness: FAITHFUL.* -/
theorem Rf_diff : (Rf (x ∈ A \ B) : α) = 1 - Rf (x ∈ B) * (1 - Rf (x ∈ A)) := by
  show (Rf (x ∈ A ∧ x ∉ B) : α) = _
  rw [Rf_and', Rf_not]
  ring

/-- **Notebook lines 2886–2903.** "5) Prove that if `C = A Δ B = (A − B) ∪ (B − A)` then
`C_f = 1 − (A_f − B_f)²`. Proof: `C = (A ∪ B) − (A ∩ B)`. Now `(A ∪ B)_f = f₁f₂` … `(A ∩ B)_f =
1 − (1 − f₁)(1 − f₂)`. `C_f = 1 − (1 − f₁f₂)(1 − (1 − f₁)(1 − f₂)) = 1 − {1 − f₁f₂ − (1 − f₁)(1 − f₂)}`
(∵ `f₁(1 − f₁) = 0` ⇒ `f₁f₂(1 − f₁)(1 − f₂) = 0`) `= f₁f₂ + (1 − f₁)(1 − f₂) = 1 − (f₁ + f₂ − 2f₁f₂)
= 1 − (f₁² + f₂² − 2f₁f₂)` (∵ `f₁ = f₁²`) `= 1 − (f₁ − f₂)² = 1 − (A_f − B_f)²`."

In modern terms: with truth as 0, the symmetric difference (exclusive or) is `1 − (f₁ − f₂)²`.

*Faithfulness: FAITHFUL. The notebook's chain line by line.* -/
theorem Rf_symmDiff :
    (Rf (x ∈ (A \ B) ∪ (B \ A)) : α) = 1 - (Rf (x ∈ A) - Rf (x ∈ B)) ^ 2 := by
  have hC : (A \ B) ∪ (B \ A) = (A ∪ B) \ (A ∩ B) := by
    ext y
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have h1 : (Rf (x ∈ A) : α) ^ 2 = Rf (x ∈ A) := Rf_sq _
  have h2 : (Rf (x ∈ B) : α) ^ 2 = Rf (x ∈ B) := Rf_sq _
  calc (Rf (x ∈ (A \ B) ∪ (B \ A)) : α)
      = Rf (x ∈ (A ∪ B) \ (A ∩ B)) := by rw [hC]
    _ = 1 - (1 - (1 - Rf (x ∈ A)) * (1 - Rf (x ∈ B))) * (1 - Rf (x ∈ A) * Rf (x ∈ B)) := by
        rw [Rf_diff, Rf_union, Rf_inter]
    _ = 1 - (1 - Rf (x ∈ A) * Rf (x ∈ B) - (1 - Rf (x ∈ A)) * (1 - Rf (x ∈ B))) := by
        -- ∵ f₁(1 − f₁) = 0
        linear_combination (Rf (x ∈ B) * (1 - Rf (x ∈ B))) * h1
    _ = Rf (x ∈ A) * Rf (x ∈ B) + (1 - Rf (x ∈ A)) * (1 - Rf (x ∈ B)) := by ring
    _ = 1 - (Rf (x ∈ A) + Rf (x ∈ B) - 2 * Rf (x ∈ A) * Rf (x ∈ B)) := by ring
    _ = 1 - (Rf (x ∈ A) ^ 2 + Rf (x ∈ B) ^ 2 - 2 * Rf (x ∈ A) * Rf (x ∈ B)) := by rw [h1, h2]
    _ = 1 - (Rf (x ∈ A) - Rf (x ∈ B)) ^ 2 := by ring

/-- **Notebook line 2905.** "Thus, we see if `A_f = B_f`, `C_f = 1`, else `C_f = 0`."

*Faithfulness: FAITHFUL.* -/
theorem Rf_symmDiff_values :
    ((Rf (x ∈ A) : α) = Rf (x ∈ B) → (Rf (x ∈ (A \ B) ∪ (B \ A)) : α) = 1) ∧
    ((Rf (x ∈ A) : α) ≠ Rf (x ∈ B) → (Rf (x ∈ (A \ B) ∪ (B \ A)) : α) = 0) := by
  rw [Rf_symmDiff]
  constructor
  · intro h
    rw [h, sub_self]; ring
  · intro h
    rcases Rf_eq_zero_or_one (α := α) (x ∈ A) with hA | hA <;>
      rcases Rf_eq_zero_or_one (α := α) (x ∈ B) with hB | hB
    · exact absurd (hA.trans hB.symm) h
    · rw [hA, hB]; ring
    · rw [hA, hB]; ring
    · exact absurd (hA.trans hB.symm) h

end Sets

/-! ## Subsets (lines 2907–2915) and the Fibonacci numbers (lines 2925–2929) -/

section Subsets

variable {α : Type*} [CommRing α]

/-- **Notebook lines 2907–2915.** "if `A ⊆ B` … A has some more conditions to satisfy in addition to B.
∴ If `B_f = f₁` then `A_f = 1 − (1 − f₁)f` where f is the determinant fⁿ of the additional conditions. e.g.
`N ⊆ Z` … `N_f = 1 − (x > 0)_f (1 − Z_f)`."

As written the formula is wrong; the right one, by the AND rule and in agreement with line 2851
(`N_f = 1 − (1 − f₁)(1 − f₂)`), is `A_f = 1 − (1 − f₁)(1 − f)`. The page (74) has the formula as quoted, all
three times.

*Faithfulness: CORRECTED. Counterexample to the form as written: `x` in `B` and satisfying the additional
condition has `f₁ = 0`, `f = 0`, so `1 − (1 − f₁)·f = 1`, which says `x ∉ A`.* -/
theorem subset_formula (P Q : Prop) : (Rf (P ∧ Q) : α) = 1 - (1 - Rf P) * (1 - Rf Q) := Rf_and' P Q

/-- The formula as written fails whenever both conditions hold. -/
theorem subset_formula_as_written_false [Nontrivial α] {P Q : Prop} (hP : P) (hQ : Q) :
    (Rf (P ∧ Q) : α) = 0 ∧ (1 - (1 - Rf P) * Rf Q : α) = 1 ∧ (0 : α) ≠ 1 := by
  refine ⟨Rf_of_true ⟨hP, hQ⟩, ?_, zero_ne_one⟩
  rw [Rf_of_true hP, Rf_of_true hQ]
  ring

/-- **Notebook lines 2925–2929.** "`(x ∈ F)_f` where F is the set of Fibonacci elements is
`[(x ∈ Z) && (√(5x² + 4) ∈ W ∥ √(5x² − 4) ∈ W)]_f = 1 − (1 − f₁)(1 − f₂f₃)`" (`f₁, f₂, f₃` the determinant
functions of the three conditions).

The test itself (a whole number `a` is a Fibonacci number exactly when `5a² + 4` or `5a² − 4` is a perfect
square) is Volume 1, §6.11 (`V1.Ch6.fibonacci_test`). What is asserted here is its determinant function.

*Faithfulness: FAITHFUL (the AND rule and the OR rule).* -/
theorem Rf_and_or (P Q₁ Q₂ : Prop) :
    (Rf (P ∧ (Q₁ ∨ Q₂)) : α) = 1 - (1 - Rf P) * (1 - Rf Q₁ * Rf Q₂) := by
  rw [Rf_and', Rf_or]

end Subsets

/-! ## The convention with truth value 1 (lines 2931–2941) -/

section NewConvention

variable {α : Type*} [CommRing α]

/-- **Notebook lines 2931–2934.** "For further discussion regarding determinant function, it is more
useful when the truth value is considered 1 and false value as 0. In that case, the definitions change as
follows. 1) `K = (R) ? a : b = b + R_f(a − b)`."

The new determinant function is `Lf R = 1 − Rf R` of `L2201_Loops.lean`, the function the notebook already
used as `f_n` for the while loop. In modern terms it is the indicator function (Iverson bracket) of `R`.

*Faithfulness: FAITHFUL.* -/
theorem new_one_line (R : Prop) [Decidable R] (a b : α) :
    (if R then a else b) = b + Lf R * (a - b) := by
  rw [while_one_line R b a]
  ring

/-- **Notebook line 2936.** "2) `(R₁ ∥ R₂ ∥ … Rₙ)_f = 1 − (1 − f₁)(1 − f₂)…(1 − fₙ)`", truth value 1.

*Faithfulness: FAITHFUL (the old OR rule, a product, with every `f` replaced by `1 − f`).* -/
theorem Lf_exists {ι : Type*} (s : Finset ι) (R : ι → Prop) :
    (Lf (∃ i ∈ s, R i) : α) = 1 - ∏ i ∈ s, (1 - Lf (R i)) := by
  unfold Lf
  rw [Rf_exists]
  congr 1
  exact prod_congr rfl fun i _ => by ring

/-- **Notebook line 2938.** "3) `(R₁ && … && Rₙ)_f = f₁f₂…fₙ`", truth value 1.

*Faithfulness: FAITHFUL (the old AND rule `1 − (1 − f₁)…(1 − fₙ)` with every `f` replaced by `1 − f`).* -/
theorem Lf_forall {ι : Type*} (s : Finset ι) (R : ι → Prop) :
    (Lf (∀ i ∈ s, R i) : α) = ∏ i ∈ s, Lf (R i) := by
  unfold Lf
  rw [Rf_forall', sub_sub_cancel]

end NewConvention

end Rediscovery.V2.Relational
