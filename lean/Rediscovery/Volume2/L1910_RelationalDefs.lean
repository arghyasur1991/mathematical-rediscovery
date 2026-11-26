import Mathlib

/-!
# Volume 2, lines 2252–2347: relational functions, the definitions

Notebook: `diary/volume_2/raw_research_notebook.md`, the sections "Relational Functions" (line 2252) and
"Relations / Conditions" (line 2265).

This file holds only the notebook's **definitions** and the few facts every later file needs. The notebook's
theorems about them, each with its proof, are in `L1924_Relations.lean`. The next section of the notebook
(loops, from line 2546) builds on these definitions.

## The idea, in the notebook's words

"Often we come across equations like `k = a, if c > d; = b, if c ≯ d`. … it can be written using ternary
operator `?:` such as `k = (c > d) ? a : b`. But this can't be a mathematically correct eqⁿ as mathematics
don't support ternary operator. … in this chapter we shall see how a conditional eqⁿ can be written in one
line."

A relation `R` (such as `a < b`) is turned into a number `R_f`, its *determinant function*:
**`R_f = 0` when the relation is true and `R_f = 1` when it is false** (line 2364: "R_f = 0 corresponds to
truth value and R_f = 1 corr. to false value"). Then `R ? c : d` is the single formula `c + (d − c)·R_f`.

Note the convention: truth is `0`, the opposite of the usual one. With it, OR is a product and AND is `g` of a
sum.

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `g(x)` | "signum function": `|x|/x` when `x ≠ 0`, `0` when `x = 0` | `g x` |
| `R ? c : d` | the ternary operator: `c` if `R` is true, else `d` | `if R then c else d` |
| `R_f` | determinant function of the relation `R`: `0` if `R` is true, `1` if false | `Rf R` |
| `(a == b)_f = \|g(a−b)\|` | formula (1) | `RfEq a b` |
| `(a < b)_f = \|g(g(a−b)+1)\|` | formula (2) | `RfLt a b` |
| `(a > b)_f = \|g(g(a−b)−1)\|` | formula (3) | `RfGt a b` |
| `(a % b == 0)_f = \|g(a % b)\|` | formula (4); "a divides b is another form of b % a == 0" | `RfMod a b` |
| `(a >= b)_f = 1 − \|g(g(a−b)+1)\|` | formula (5) | `RfGe a b` |
| `(a <= b)_f = 1 − \|g(g(a−b)−1)\|` | formula (6) | `RfLe a b` |
| `(a != b)_f = 1 − \|g(a−b)\|` | formula (7) | `RfNe a b` |
| `R^c` | the complement relation | `¬ R` |
| `R₁ \|\| R₂`, `R₁ && R₂` | compound relations | `R₁ ∨ R₂`, `R₁ ∧ R₂` |

## The number system

The notebook does not say which numbers `a`, `b` are. Its examples use whole numbers (`a % b`) and real
`x` alike. So everything here is stated for any ordered number system `α` that has a division with
`(a·b)/b = a` for `b ≠ 0` (`MulDivCancelClass`): the integers `ℤ` (with whole-number division), the rationals
`ℚ` and the reals `ℝ` are all instances, and the one definition of `g` below is the notebook's `|x|/x` in each
of them. It does **not** work in the natural numbers `ℕ` with truncated subtraction (`3 − 5 = 0` there, so
`|g(3 − 5)|` would say `3 == 5`).

To use these in another file:
`variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] [Div α] [MulDivCancelClass α]`
(the line `L1924_Relations.lean` uses), or simply take `α` to be `ℤ` or `ℝ`.
-/

namespace Rediscovery.V2.Relational

/-! ## The signum function `g` (lines 2260–2263) -/

section Signum

variable {α : Type*} [Ring α] [LinearOrder α] [Div α]

/-- **Notebook lines 2260–2262 (page 57).** "Let us first define an important fⁿ called signum function
(g(x)). g(x) is defined as g(x) = { |x|/x, when x != 0 ; 0, when x = 0 }."

Defined exactly so. Its values are `1` for positive `x`, `−1` for negative `x`, `0` at `0`
(`g_of_pos`, `g_of_neg`, `g_zero`). It is the sign function of the library (`g_eq_sign`). -/
def g (x : α) : α := if x = 0 then 0 else |x| / x

/-- `g(0) = 0`, by definition. -/
@[simp] theorem g_zero : g (0 : α) = 0 := by simp [g]

/-- `g(x) = |x|/x` when `x ≠ 0`, by definition. -/
theorem g_of_ne_zero {x : α} (hx : x ≠ 0) : g x = |x| / x := by simp [g, hx]

variable [IsStrictOrderedRing α] [MulDivCancelClass α]

/-- `g(x) = 1` for positive `x`: there `|x| = x` and `x/x = 1`. -/
theorem g_of_pos {x : α} (hx : 0 < x) : g x = 1 := by
  rw [g_of_ne_zero hx.ne', abs_of_pos hx]
  have h := mul_div_cancel_right₀ (1 : α) hx.ne'
  rwa [one_mul] at h

/-- `g(x) = −1` for negative `x`: there `|x| = −x` and `(−x)/x = −1`. -/
theorem g_of_neg {x : α} (hx : x < 0) : g x = -1 := by
  rw [g_of_ne_zero hx.ne, abs_of_neg hx]
  have h := mul_div_cancel_right₀ (-1 : α) hx.ne
  rwa [neg_one_mul] at h

/-- `g(1) = 1`. -/
@[simp] theorem g_one : g (1 : α) = 1 := g_of_pos one_pos

/-- `g(−1) = −1`. -/
@[simp] theorem g_neg_one : g (-1 : α) = -1 := g_of_neg (neg_neg_of_pos one_pos)

/-- Bridge to the library: the notebook's `g` is the sign function `SignType.sign`
(values `−1, 0, 1`), read as a number. -/
theorem g_eq_sign (x : α) : g x = ((SignType.sign x : SignType) : α) := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [g_of_neg h, sign_neg h]; simp
  · subst h; simp
  · rw [g_of_pos h, sign_pos h]; simp

end Signum

/-! ## The determinant function `R_f` of a relation (lines 2275–2282, 2364) -/

section Determinant

variable {α : Type*} [Zero α] [One α]

open Classical in
/-- **Notebook lines 2276–2282 and 2364.** "Let k = aR_b ? c : d … k = c + (d − c)·f, where f is a function
involving a and b. This f depends on the type of relation bet. a and b and is known as the determinant
function of R. Denoted as R_f. … It is evident that f = 0 or 1 so that k = c or d." And line 2364: "R_f = 0
corresponds to truth value and R_f = 1 corr. to false value."

So `Rf R` is `0` when the relation (statement) `R` is true and `1` when it is false. The notebook's formulas
for particular relations (`RfEq`, `RfLt`, … below) are then *theorems*: each is proved equal to `Rf` of its
relation in `L1924_Relations.lean`. -/
noncomputable def Rf (R : Prop) : α := if R then 0 else 1

/-- `R_f = 0` when `R` is true. -/
theorem Rf_of_true {R : Prop} (h : R) : (Rf R : α) = 0 := by simp [Rf, h]

/-- `R_f = 1` when `R` is false. -/
theorem Rf_of_false {R : Prop} (h : ¬R) : (Rf R : α) = 1 := by simp [Rf, h]

/-- `R_f` written with Lean's own `if … then … else`, whichever way the truth of `R` is decided. -/
theorem Rf_eq_ite (R : Prop) [Decidable R] : (Rf R : α) = if R then 0 else 1 := by
  by_cases h : R <;> simp [Rf, h]

/-- Relations that hold in exactly the same cases have the same determinant function. -/
theorem Rf_congr {R S : Prop} (h : R ↔ S) : (Rf R : α) = Rf S := by
  by_cases hR : R
  · rw [Rf_of_true hR, Rf_of_true (h.mp hR)]
  · rw [Rf_of_false hR, Rf_of_false (fun hS => hR (h.mpr hS))]

/-- **Notebook line 2282.** "It is evident that f = 0 or 1." -/
theorem Rf_eq_zero_or_one (R : Prop) : (Rf R : α) = 0 ∨ (Rf R : α) = 1 := by
  by_cases h : R
  · exact Or.inl (Rf_of_true h)
  · exact Or.inr (Rf_of_false h)

/-- `R_f = 0` exactly when `R` is true (in any number system where `0 ≠ 1`). -/
theorem Rf_eq_zero_iff [NeZero (1 : α)] (R : Prop) : (Rf R : α) = 0 ↔ R := by
  by_cases h : R
  · exact ⟨fun _ => h, fun _ => Rf_of_true h⟩
  · exact ⟨fun h0 => absurd ((Rf_of_false h).symm.trans h0) one_ne_zero, fun hR => absurd hR h⟩

/-- `R_f = 1` exactly when `R` is false. -/
theorem Rf_eq_one_iff [NeZero (1 : α)] (R : Prop) : (Rf R : α) = 1 ↔ ¬R := by
  by_cases h : R
  · exact ⟨fun h1 => absurd ((Rf_of_true h).symm.trans h1) zero_ne_one, fun hR => absurd h hR⟩
  · exact ⟨fun _ => h, fun _ => Rf_of_false h⟩

/-- Two relations with the same determinant function hold in exactly the same cases. The notebook uses this
at line 2511 ("∴ R_f = r_f ⇒ R = r") and at line 2458. -/
theorem iff_of_Rf_eq [NeZero (1 : α)] {R S : Prop} (h : (Rf R : α) = Rf S) : R ↔ S := by
  rw [← Rf_eq_zero_iff (α := α) R, ← Rf_eq_zero_iff (α := α) S, h]

end Determinant

/-! ## The notebook's formula for each simple relation (lines 2286–2347)

These are the arithmetic expressions of the notebook's table "R | R_f", as written. That each one really is
the determinant function of its relation (`RfLt a b = Rf (a < b)`, and so on) is proved in
`L1924_Relations.lean`, following the notebook's proofs. -/

section Formulas

variable {α : Type*} [Ring α] [LinearOrder α] [Div α]

/-- **Notebook line 2287, formula (1).** `a == b | |g(a − b)|`. -/
def RfEq (a b : α) : α := |g (a - b)|

/-- **Notebook line 2296, formula (2).** `a < b | |g(g(a − b) + 1)|`. -/
def RfLt (a b : α) : α := |g (g (a - b) + 1)|

/-- **Notebook line 2307, formula (3).** `a > b | |g(g(a − b) − 1)|`. -/
def RfGt (a b : α) : α := |g (g (a - b) - 1)|

/-- **Notebook lines 2340–2342, formula (5).** `a >= b | 1 − |g(g(a − b) + 1)|`. -/
def RfGe (a b : α) : α := 1 - |g (g (a - b) + 1)|

/-- **Notebook lines 2344–2345, formula (6).** `a <= b | 1 − |g(g(a − b) − 1)|`. -/
def RfLe (a b : α) : α := 1 - |g (g (a - b) - 1)|

/-- **Notebook line 2347, formula (7).** `a != b | 1 − |g(a − b)|`. -/
def RfNe (a b : α) : α := 1 - |g (a - b)|

/-- **Notebook line 2310, formula (4).** `a % b == 0 | |g(a % b)|`, for whole numbers. The notebook counts
"divides" as the seventh simple relation: "a divides b is another form of relation b % a == 0" (line 2271). -/
def RfMod (a b : ℤ) : ℤ := |g (a % b)|

end Formulas

end Rediscovery.V2.Relational
