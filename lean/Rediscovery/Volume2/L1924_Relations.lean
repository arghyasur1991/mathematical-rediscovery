import Mathlib
import Rediscovery.Volume2.L1910_RelationalDefs

/-!
# Volume 2, lines 2265–2544: relations and conditions written as arithmetic

Notebook: `diary/volume_2/raw_research_notebook.md`, the section "Relations / Conditions" (line 2265) up to
the heading "LOOP" (line 2546). The definitions (`g`, `Rf`, `RfEq`, `RfLt`, …) are in
`L1910_RelationalDefs.lean`.

The formulas are as formalized.

## What the section does

A relation `R` is replaced by a number `R_f`, `0` if `R` is true and `1` if false. Then:

* `R ? c : d` is the one formula `c + (d − c)·R_f` (`one_line`);
* each of the seven simple relations has a formula for `R_f` built from the signum function `g`
  (`RfEq_eq`, `RfLt_eq`, `RfGt_eq`, `RfMod_eq`, `RfGe_eq`, `RfLe_eq`, `RfNe_eq`);
* the complement relation has `R^c_f = 1 − R_f` (`Rf_not`);
* OR is the product (`Rf_or`, `Rf_exists`); AND is `g` of the sum (`Rf_and`, `Rf_forall`), or
  `1 − (1 − f₁)⋯(1 − fₙ)` (`Rf_and'`, `Rf_forall'`);
* `if … else if … else` chains and nested ifs become single formulas (`if_else_if`, `if_else_if_two`,
  `nested_if`, and the worked `illustration`);
* De Morgan's laws and the distributive laws for relations are *derived from the arithmetic*
  (`de_morgan_and`, `de_morgan_or`, `and_distrib_or`, `or_distrib_and`);
* second forms of the formulas, without nested `g` (`Rf_le_second_form` and its neighbours).

In modern terms: arithmetization of propositional logic (with truth encoded as `0`), and branch-free
selection.

## Notation

| Notebook | Lean |
|---|---|
| `g(x)` | `g x` |
| `R_f`, `(a < b)_f` | `Rf R`, `Rf (a < b)` |
| `R ? c : d` | `if R then c else d` |
| `R^c` | `¬ R` |
| `R₁ \|\| R₂`, `R₁ && R₂` | `R₁ ∨ R₂`, `R₁ ∧ R₂` |
| `R₁ \|\| … \|\| Rₙ`, `R₁ && … && Rₙ` | `∃ i ∈ s, R i`, `∀ i ∈ s, R i` (`s` a finite set of indices) |
| `a % b` | `a % b` on `ℤ` |

Every statement below holds for all values of the variables: positive, negative and zero, and `a < b`,
`a = b`, `a > b` alike. No formula of this section fails in any case (in `ℤ`, `ℚ`, `ℝ`).
-/

namespace Rediscovery.V2.Relational

/-! ## The conditional equation in one line (lines 2275–2282) -/

section OneLine

variable {α : Type*} [CommRing α]

/-- **Notebook lines 2275–2282.** "Let k = aR_b ? c : d … Then in one line, k can be written as
k = c + (d − c)·f … It is evident that f = 0 or 1 so that k = c or d."

Modern name: branch-free selection (a "multiplexer", or linear interpolation with a 0/1 weight).

*Faithfulness: FAITHFUL. The two cases of the notebook: `R` true gives `f = 0` and `k = c`; `R` false gives
`f = 1` and `k = d`.* -/
theorem one_line (R : Prop) [Decidable R] (c d : α) :
    (if R then c else d) = c + (d - c) * Rf R := by
  by_cases h : R
  · -- R is true: k = c, and f = 0
    rw [ite_eq_left h, Rf_of_true h, mul_zero, add_zero]
  · -- R is false: k = d, and f = 1
    rw [ite_eq_right h, Rf_of_false h, mul_one, add_sub_cancel]

/-- **Notebook line 2497 (Summary 12).** "Since f = 1 or 0, fⁿ = f, n ∈ N."

*Faithfulness: FAITHFUL. From `f = 0 or 1`, as the notebook says; `n ≥ 1` is the notebook's `n ∈ N`.* -/
theorem pow_eq_self_of_zero_or_one {f : α} (hf : f = 0 ∨ f = 1) {n : ℕ} (hn : n ≠ 0) : f ^ n = f := by
  rcases hf with h | h
  · rw [h, zero_pow hn]
  · rw [h, one_pow]

/-- Summary 12 for a determinant function: `(R_f)ⁿ = R_f`. -/
theorem Rf_pow (R : Prop) {n : ℕ} (hn : n ≠ 0) : (Rf R : α) ^ n = Rf R :=
  pow_eq_self_of_zero_or_one (Rf_eq_zero_or_one R) hn

/-- `f² = f` (line 2509: "But we know, f² = f"). -/
theorem Rf_sq (R : Prop) : (Rf R : α) ^ 2 = Rf R := Rf_pow R two_ne_zero

end OneLine

/-- A determinant function is never negative. -/
theorem Rf_nonneg {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] (R : Prop) :
    (0 : α) ≤ Rf R := by
  rcases Rf_eq_zero_or_one (α := α) R with h | h <;> rw [h]
  exact zero_le_one

/-! ## Facts about `g` that the notebook uses -/

section SignumFacts

variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] [Div α] [MulDivCancelClass α]

/-- **Notebook line 2316.** "g() gives 3 values −1, 1, 0."

*Faithfulness: STATEMENT ONLY (a remark; by the three cases `x < 0`, `x = 0`, `x > 0`).* -/
theorem g_values (x : α) : g x = -1 ∨ g x = 0 ∨ g x = 1 := by
  rcases lt_trichotomy x 0 with h | h | h
  · exact Or.inl (g_of_neg h)
  · exact Or.inr (Or.inl (by rw [h, g_zero]))
  · exact Or.inr (Or.inr (g_of_pos h))

/-- **Notebook line 2292.** "When a ≠ b ⇒ g(a − b) = ±1 ⇒ |g(a − b)| = 1": the modulus of `g` is `1` away
from `0`. -/
theorem abs_g_of_ne_zero {x : α} (hx : x ≠ 0) : |g x| = 1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [g_of_neg h, abs_neg, abs_one]
  · rw [g_of_pos h, abs_one]

/-- **Notebook line 2316.** "R_f can only attain 2 values − 1, 0": the modulus of a signum is `0` or `1`.
This is why formulas (1)–(4) are "modulus of a signum function".

*Faithfulness: STATEMENT ONLY (a remark).* -/
theorem abs_g_zero_or_one (x : α) : |g x| = 0 ∨ |g x| = 1 := by
  by_cases h : x = 0
  · left; rw [h, g_zero, abs_zero]
  · exact Or.inr (abs_g_of_ne_zero h)

/-- **Notebook line 2517 (Summary 14.1, page 64).** "Since |g(a − b)| = g(|a − b|)."

*Faithfulness: STATEMENT ONLY. The notebook states it without proof; proved by the three cases.* -/
theorem abs_g (x : α) : |g x| = g |x| := by
  by_cases h : x = 0
  · rw [h, g_zero, abs_zero, g_zero]
  · rw [abs_g_of_ne_zero h, g_of_pos (abs_pos.mpr h)]

/-- `g(xy) = g(x)·g(y)`: the signum of a product. The notebook uses it silently on page 64 (lines 2521–2526):
"g(|a − b|)·g(|g(a − b) + 1|) = g(|a − b|·|g(a − b) + 1|)". -/
theorem g_mul (x y : α) : g (x * y) = g x * g y := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rcases lt_trichotomy y 0 with hy | hy | hy
    · rw [g_of_pos (mul_pos_of_neg_of_neg hx hy), g_of_neg hx, g_of_neg hy]; ring
    · rw [hy, mul_zero, g_zero, mul_zero]
    · rw [g_of_neg (mul_neg_of_neg_of_pos hx hy), g_of_neg hx, g_of_pos hy]; ring
  · rw [hx, zero_mul, g_zero, zero_mul]
  · rcases lt_trichotomy y 0 with hy | hy | hy
    · rw [g_of_neg (mul_neg_of_pos_of_neg hx hy), g_of_pos hx, g_of_neg hy]; ring
    · rw [hy, mul_zero, g_zero, mul_zero]
    · rw [g_of_pos (mul_pos hx hy), g_of_pos hx, g_of_pos hy]; ring

/-- `x·g(x) = |x|`. The notebook uses it silently on page 64 (line 2525–2526):
"g(|(a − b)·g(a − b) + a − b|) = g(||a − b| + a − b|)". -/
theorem mul_g_self (x : α) : x * g x = |x| := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [g_of_neg h, abs_of_neg h]; ring
  · rw [h, g_zero, abs_zero, mul_zero]
  · rw [g_of_pos h, abs_of_pos h, mul_one]

end SignumFacts

/-! ## The table "R | R_f": the four basic relations (lines 2286–2314) -/

section Table

variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] [Div α] [MulDivCancelClass α]

/-- **Notebook lines 2287–2294, formula (1).** `a == b | |g(a − b)|`. "Proof: When a = b, a − b = 0 ⇒
g(a − b) = 0 … if a = b, k = c ⇒ R_f = 0. |g(a − b)| = 0. When a ≠ b ⇒ g(a − b) = ±1 ⇒ |g(a − b)| = 1.
Again, k = d ⇒ R_f = 1 = |g(a − b)|. ∴ R_f = |g(a − b)| … (i)".

*Faithfulness: FAITHFUL. The notebook's two cases.* -/
theorem RfEq_eq (a b : α) : RfEq a b = Rf (a = b) := by
  unfold RfEq
  by_cases h : a = b
  · -- when a = b, a − b = 0 ⇒ g(a − b) = 0; and R_f = 0
    rw [sub_eq_zero.mpr h, g_zero, abs_zero, Rf_of_true h]
  · -- when a ≠ b, g(a − b) = ±1 ⇒ |g(a − b)| = 1; and R_f = 1
    rw [abs_g_of_ne_zero (sub_ne_zero.mpr h), Rf_of_false h]

/-- **Notebook lines 2296–2305, formula (2).** `a < b | |g(g(a − b) + 1)|`. On the page: "Proof: … Again, when
a < b, a − b < 0 ⇒ g(a − b) = −1" [two lines struck out] "∴ R_f = (g(a − b) == −1) ? 0 : 1 = 0 + (1 −
0)·|g(g(a − b) + 1)| From (i) ∴ R_f = |g(g(a − b) + 1)| … (ii)".

*Faithfulness: FAITHFUL, DETAIL ADDED. The proof here goes by the three cases (`g(−1 + 1) = 0`,
`g(1 + 1) = 1`, `g(0 + 1) = 1`), which is what the notebook's one line amounts to; the step "a < b exactly
when g(a − b) = −1" is the detail added.* -/
theorem RfLt_eq (a b : α) : RfLt a b = Rf (a < b) := by
  unfold RfLt
  rcases lt_trichotomy a b with h | h | h
  · -- a < b: a − b < 0 ⇒ g(a − b) = −1, so g(g(a − b) + 1) = g(0) = 0
    rw [g_of_neg (sub_neg.mpr h), neg_add_cancel, g_zero, abs_zero, Rf_of_true h]
  · -- a = b: g(0) + 1 = 1 and g(1) = 1
    rw [h, sub_self, g_zero, zero_add, g_one, abs_one, Rf_of_false (lt_irrefl b)]
  · -- a > b: a − b > 0 ⇒ g(a − b) = 1, and g(1 + 1) = 1
    rw [g_of_pos (sub_pos.mpr h), g_of_pos (by positivity : (0 : α) < 1 + 1), abs_one,
      Rf_of_false (not_lt.mpr h.le)]

/-- **Notebook lines 2307–2308, formula (3).** `a > b | |g(g(a − b) − 1)|`. "Similar proof."

*Faithfulness: FAITHFUL, DETAIL ADDED. "Similar proof" written out: `a > b` gives `g(1 − 1) = 0`;
`a = b` gives `g(0 − 1) = −1`; `a < b` gives `g(−1 − 1) = −1`; and the modulus of `−1` is `1`.* -/
theorem RfGt_eq (a b : α) : RfGt a b = Rf (a > b) := by
  unfold RfGt
  rcases lt_trichotomy a b with h | h | h
  · -- a < b: g(a − b) = −1, and g(−1 − 1) = −1, whose modulus is 1
    rw [g_of_neg (sub_neg.mpr h),
      g_of_neg (by linarith [one_pos (α := α)] : (-1 : α) - 1 < 0), abs_neg, abs_one,
      Rf_of_false (not_lt.mpr h.le)]
  · -- a = b: g(0) − 1 = −1 and g(−1) = −1, whose modulus is 1
    rw [h, sub_self, g_zero, zero_sub, g_neg_one, abs_neg, abs_one, Rf_of_false (lt_irrefl b)]
  · -- a > b: a − b > 0 ⇒ g(a − b) = 1, so g(g(a − b) − 1) = g(0) = 0
    rw [g_of_pos (sub_pos.mpr h), sub_self, g_zero, abs_zero, Rf_of_true h]

/-- **Notebook lines 2310–2314, formula (4).** `a % b == 0 | |g(a % b)|`. "Proof: let
k = (a % b == 0) ? c : d = c + (d − c)·R_f. From (i) R_f = |g((a % b) − 0)| = |g(a % b)|."

*Faithfulness: FAITHFUL. It is formula (1) applied to the two numbers `a % b` and `0`, as the notebook says.*

Here `%` is the remainder of whole-number division in `ℤ` (never negative). With `b = 0`, where a program
would fail, `a % 0 = a` in Lean and the formula says "`a` is `0`". -/
theorem RfMod_eq (a b : ℤ) : RfMod a b = Rf (a % b = 0) := by
  have h := RfEq_eq (a % b) 0
  unfold RfEq at h
  rw [sub_zero] at h
  exact h

/-- **Notebook lines 2270–2271.** "(vii) divides. Basically, a divides b is another form of relation
b % a == 0." So the determinant function of "`a` divides `b`" is `|g(b % a)|`. -/
theorem RfMod_eq_dvd (a b : ℤ) : RfMod b a = Rf (a ∣ b) := by
  rw [RfMod_eq]
  exact Rf_congr (Int.dvd_iff_emod_eq_zero).symm

/-- The same formula with the remainder of the C language (`Int.tmod`: rounds towards zero, so the remainder
of a negative number is negative or zero). There `g` can be `−1`, and the modulus bars of formula (4) are what
make it right. Not in the notebook; a check of its formula against negative numbers. -/
theorem RfMod_c_remainder (a b : ℤ) : |g (Int.tmod a b)| = Rf (b ∣ a) := by
  have h := RfEq_eq (Int.tmod a b) 0
  unfold RfEq at h
  rw [sub_zero] at h
  rw [h]
  exact Rf_congr (Int.dvd_iff_tmod_eq_zero).symm

end Table

/-! ## The complement relation (lines 2316–2338) -/

section Complement

/-- **Notebook lines 2319–2321.** The examples of complement relations: "(>)ᶜ ⇒ <=", "(==)ᶜ ⇒ !=",
"(<)ᶜ ⇒ >=".

*Faithfulness: FAITHFUL ("if a ≯ b ⇒ a <= b").* -/
theorem complement_examples {α : Type*} [LinearOrder α] (a b : α) :
    (¬ (a > b) ↔ a ≤ b) ∧ (¬ (a = b) ↔ a ≠ b) ∧ (¬ (a < b) ↔ a ≥ b) :=
  ⟨not_lt, Iff.rfl, not_lt⟩

variable {α : Type*} [CommRing α] [IsDomain α]

/-- **Notebook lines 2327–2337, the algebra of the proof of (iii).** "k = aR_b ? c : d = c + (d − c)R_f … (i)
… k = aRᶜ_b ? d : c = d + (c − d)Rᶜ_f = d − (d − c)Rᶜ_f … (ii). Subtracting (ii) from (i), we get
0 = c − d + (d − c)(R_f + Rᶜ_f) ⇒ (R_f + Rᶜ_f) = −(c − d)/(d − c) = 1."

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook divides by `d − c`; that needs `c ≠ d`, which it does
not say (if `c = d` the two equations say nothing about `f`).* -/
theorem complement_sum_eq_one {k c d f f' : α} (hcd : c ≠ d) (h1 : k = c + (d - c) * f)
    (h2 : k = d + (c - d) * f') : f + f' = 1 := by
  -- subtracting (ii) from (i): 0 = c − d + (d − c)(f + f')
  have h3 : (0 : α) = c - d + (d - c) * (f + f') := by
    have h4 : k - k = c + (d - c) * f - (d + (c - d) * f') := by rw [← h1, ← h2]
    rw [sub_self] at h4
    rw [h4]; ring
  -- so (d − c)(f + f') = (d − c)·1, and d − c ≠ 0
  have h5 : (d - c) * (f + f') = (d - c) * 1 := by linear_combination -h3
  exact mul_left_cancel₀ (sub_ne_zero.mpr hcd.symm) h5

/-- **Notebook lines 2322–2338, statement (iii).** "One important statement − If R_f = f, then
Rᶜ_f = 1 − f." Modern name: negation is `1 − x` (in any 0/1 encoding).

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's proof: write the same `k` as `R ? c : d` and as
`Rᶜ ? d : c`, put both in one line, subtract. Here with `c = 0`, `d = 1` (any `c ≠ d` would do).* -/
theorem Rf_not (R : Prop) : (Rf (¬R) : α) = 1 - Rf R := by
  classical
  -- k = R ? c : d = c + (d − c)·R_f, with c = 0 and d = 1 … (i)
  have h1 : (if R then (0 : α) else 1) = 0 + (1 - 0) * Rf R := one_line R 0 1
  -- k = Rᶜ ? d : c = d + (c − d)·Rᶜ_f … (ii)
  have h2 : (if ¬R then (1 : α) else 0) = 1 + (0 - 1) * Rf (¬R) := one_line (¬R) 1 0
  -- the two are the same k
  have hk : (if ¬R then (1 : α) else 0) = if R then 0 else 1 := by by_cases h : R <;> simp [h]
  rw [hk] at h2
  have h := complement_sum_eq_one zero_ne_one h1 h2
  linear_combination h

/-- **Notebook line 2496 (Summary 11).** "(Rᶜ)ᶜ = R", in arithmetic: `1 − (1 − f) = f`.

*Faithfulness: STATEMENT ONLY. Stated in the summary without proof; it is statement (iii) twice.* -/
theorem Rf_not_not (R : Prop) : (Rf (¬¬R) : α) = Rf R := by
  rw [Rf_not, Rf_not, sub_sub_cancel]

/-- Summary 11 as a statement about relations, obtained from the arithmetic. -/
theorem complement_complement (R : Prop) : ¬¬R ↔ R :=
  iff_of_Rf_eq (α := ℤ) (Rf_not_not R)

end Complement

/-! ## The other three relations, by complements (lines 2340–2347) -/

section OtherThree

variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] [Div α] [MulDivCancelClass α]

/-- **Notebook lines 2340–2342, formula (5).** `a >= b | 1 − |g(g(a − b) + 1)|`. "Since, (>=) = (<)ᶜ, use
(2) and (iii)."

*Faithfulness: FAITHFUL.* -/
theorem RfGe_eq (a b : α) : RfGe a b = Rf (a ≥ b) := by
  -- (>=) = (<)ᶜ
  rw [Rf_congr (not_lt (a := a) (b := b)).symm, Rf_not, ← RfLt_eq]
  rfl

/-- **Notebook lines 2344–2345, formula (6).** `a <= b | 1 − |g(g(a − b) − 1)|`. "(<=) = (>)ᶜ".

*Faithfulness: FAITHFUL.* -/
theorem RfLe_eq (a b : α) : RfLe a b = Rf (a ≤ b) := by
  -- (<=) = (>)ᶜ
  rw [Rf_congr (not_lt (a := b) (b := a)).symm, Rf_not, ← RfGt_eq]
  rfl

/-- **Notebook line 2347, formula (7).** `a != b | 1 − |g(a − b)|`. "(!=) = (==)ᶜ".

*Faithfulness: FAITHFUL.* -/
theorem RfNe_eq (a b : α) : RfNe a b = Rf (a ≠ b) := by
  -- (!=) = (==)ᶜ
  rw [show (a ≠ b) = ¬ (a = b) from rfl, Rf_not, ← RfEq_eq]
  rfl

/-- All seven formulas at once, as "is `0` exactly when the relation holds" (and `1` otherwise, by
`Rf_eq_zero_or_one`). A summary for use in later files. -/
theorem formulas_eq_zero_iff (a b : α) :
    (RfEq a b = 0 ↔ a = b) ∧ (RfLt a b = 0 ↔ a < b) ∧ (RfGt a b = 0 ↔ a > b) ∧
    (RfGe a b = 0 ↔ a ≥ b) ∧ (RfLe a b = 0 ↔ a ≤ b) ∧ (RfNe a b = 0 ↔ a ≠ b) := by
  rw [RfEq_eq, RfLt_eq, RfGt_eq, RfGe_eq, RfLe_eq, RfNe_eq]
  exact ⟨Rf_eq_zero_iff _, Rf_eq_zero_iff _, Rf_eq_zero_iff _, Rf_eq_zero_iff _, Rf_eq_zero_iff _,
    Rf_eq_zero_iff _⟩

end OtherThree

/-! ## Compound relations: the two theorems (lines 2350–2385) -/

section Compound

section

variable {α : Type*} [CommRing α]

/-- **Notebook lines 2359–2369, Theorem, part 1), for two relations.** "If R is the compound relation
R₁ || R₂ || … || Rₙ, R_f = R₁f·R₂f … Rₙf."

*Faithfulness: FAITHFUL. The notebook's truth-table argument: if either is true its `R_f` is `0` and so is
the product; if neither is, the product is `1·1 = 1`.* -/
theorem Rf_or (R₁ R₂ : Prop) : (Rf (R₁ ∨ R₂) : α) = Rf R₁ * Rf R₂ := by
  by_cases h1 : R₁
  · rw [Rf_of_true (Or.inl h1 : R₁ ∨ R₂), Rf_of_true h1, zero_mul]
  · by_cases h2 : R₂
    · rw [Rf_of_true (Or.inr h2 : R₁ ∨ R₂), Rf_of_true h2, mul_zero]
    · rw [Rf_of_false (not_or.mpr ⟨h1, h2⟩), Rf_of_false h1, Rf_of_false h2, mul_one]

/-- **Notebook lines 2359–2369, Theorem, part 1), for `n` relations.** "Proof: We know R_f = 0 corresponds
to truth value and R_f = 1 corr. to false value. In || (or) case, if any of the relation is true, R_f = 0.
Hence if anyone of R_kf = 0, R_f = 0. It is possible only if all the (R_f)s are multiplied together. If none
of them is 0, R_f = 1·1 … 1 = 1. Hence proved."

Modern statement: with truth as `0`, OR is multiplication.

*Faithfulness: FAITHFUL. The notebook's two cases. (Its remark "it is possible only if all the (R_f)s are
multiplied together" claims the product is the only formula that works; that is not so, and is not used.)* -/
theorem Rf_exists {ι : Type*} (s : Finset ι) (R : ι → Prop) :
    (Rf (∃ i ∈ s, R i) : α) = ∏ i ∈ s, Rf (R i) := by
  by_cases h : ∃ i ∈ s, R i
  · -- one of the relations is true: its R_f is 0, so the product is 0
    obtain ⟨k, hk, hRk⟩ := h
    rw [Rf_of_true (⟨k, hk, hRk⟩ : ∃ i ∈ s, R i)]
    exact (Finset.prod_eq_zero hk (Rf_of_true hRk)).symm
  · -- none is true: the product is 1·1⋯1 = 1
    rw [Rf_of_false h]
    exact (Finset.prod_eq_one fun i hi => Rf_of_false (fun hR => h ⟨i, hi, hR⟩)).symm

end

variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] [Div α] [MulDivCancelClass α]

/-- **Notebook lines 2371–2375, Theorem, part 2), for two relations.** "R₁ && R₂ && … && Rₙ:
R_f = g(R₁f + R₂f + … + Rₙf)."

*Faithfulness: FAITHFUL. The truth table for two relations: `g(0 + 0) = 0`, `g(0 + 1) = 1`,
`g(1 + 0) = 1`, `g(1 + 1) = 1`.* -/
theorem Rf_and (R₁ R₂ : Prop) : (Rf (R₁ ∧ R₂) : α) = g (Rf R₁ + Rf R₂) := by
  by_cases h1 : R₁
  · by_cases h2 : R₂
    · rw [Rf_of_true (⟨h1, h2⟩ : R₁ ∧ R₂), Rf_of_true h1, Rf_of_true h2, add_zero, g_zero]
    · rw [Rf_of_false (fun h : R₁ ∧ R₂ => h2 h.2), Rf_of_true h1, Rf_of_false h2, zero_add, g_one]
  · rw [Rf_of_false (fun h : R₁ ∧ R₂ => h1 h.1), Rf_of_false h1]
    exact (g_of_pos (add_pos_of_pos_of_nonneg one_pos (Rf_nonneg R₂))).symm

/-- **Notebook lines 2371–2375, Theorem, part 2), for `n` relations.** "Proof: Here if all the relations are
true, i.e. all (R_f)s = 0, then R_f = 0, otherwise R_f = 1. Hence if (R₁f + R₂f + … + Rₙf) > 0, g() = 1 …
If all of them are separately 0, g(0) = 0 ∴ R_f = 0. Hence proved."

Modern statement: with truth as `0`, AND is "the sum is not zero".

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's two cases; the detail is that a sum of numbers each
`0` or `1`, one of them `1`, is positive.* -/
theorem Rf_forall {ι : Type*} (s : Finset ι) (R : ι → Prop) :
    (Rf (∀ i ∈ s, R i) : α) = g (∑ i ∈ s, Rf (R i)) := by
  by_cases h : ∀ i ∈ s, R i
  · -- all are true: every R_f is 0, the sum is 0, and g(0) = 0
    rw [Rf_of_true h, Finset.sum_eq_zero (fun i hi => Rf_of_true (h i hi)), g_zero]
  · -- one is false: the sum is > 0, and g of it is 1
    rw [Rf_of_false h]
    obtain ⟨k, hk, hRk⟩ : ∃ k ∈ s, ¬ R k := by
      by_contra hcon
      exact h fun i hi => by_contra fun hRi => hcon ⟨i, hi, hRi⟩
    have hpos : (0 : α) < ∑ i ∈ s, Rf (R i) :=
      Finset.sum_pos' (fun i _ => Rf_nonneg (R i)) ⟨k, hk, by rw [Rf_of_false hRk]; exact one_pos⟩
    rw [g_of_pos hpos]

/-- **Notebook lines 2377–2383, the worked example.** "If R = (R₁ || R₂) && (R₃ || (R₄ && R₅)) …
∴ R_f = g(R₁f·R₂f + R₃f·g(R₄f + R₅f))."

*Faithfulness: FAITHFUL. The notebook's four steps, in its order.* -/
theorem Rf_mixed_example (R₁ R₂ R₃ R₄ R₅ : Prop) :
    (Rf ((R₁ ∨ R₂) ∧ (R₃ ∨ (R₄ ∧ R₅))) : α) = g (Rf R₁ * Rf R₂ + Rf R₃ * g (Rf R₄ + Rf R₅)) := by
  -- (R₁ || R₂)_f = R₁f·R₂f
  have h12 : (Rf (R₁ ∨ R₂) : α) = Rf R₁ * Rf R₂ := Rf_or R₁ R₂
  -- (R₄ && R₅)_f = g(R₄f + R₅f)
  have h45 : (Rf (R₄ ∧ R₅) : α) = g (Rf R₄ + Rf R₅) := Rf_and R₄ R₅
  -- (R₃ || (R₄ && R₅))_f = R₃f·g(R₄f + R₅f)
  have h345 : (Rf (R₃ ∨ (R₄ ∧ R₅)) : α) = Rf R₃ * g (Rf R₄ + Rf R₅) := by rw [Rf_or, h45]
  -- R_f = g( … + … )
  rw [Rf_and, h12, h345]

end Compound

/-! ## "if else if" and nested ifs (lines 2387–2409, 2435–2438) -/

section IfElse

variable {α : Type*} [CommRing α]

/-- **Notebook lines 2391–2404.** "K = R₁ ? a : (R₂ ? b : c) … let k₁ = R₂ ? b : c = b + (c − b)·R₂f
∴ K = R₁ ? a : k₁ = a + (k₁ − a)·R₁f = a + (b + R₂f(c − b) − a)·R₁f."

*Faithfulness: FAITHFUL.* -/
theorem if_else_if (R₁ R₂ : Prop) [Decidable R₁] [Decidable R₂] (a b c : α) :
    (if R₁ then a else if R₂ then b else c) = a + (b + Rf R₂ * (c - b) - a) * Rf R₁ := by
  -- k₁ = R₂ ? b : c = b + (c − b)·R₂f
  have hk1 : (if R₂ then b else c) = b + (c - b) * Rf R₂ := one_line R₂ b c
  -- K = R₁ ? a : k₁ = a + (k₁ − a)·R₁f
  rw [one_line R₁ a, hk1]
  ring

/-- **Notebook lines 2396–2407.** "If there are two else-if, such as K = R₁ ? a : (R₂ ? b : (R₃ ? c : d)) …
Similarly, for (2), k = a + {R₁f (b + (c + R₃f(d − c) − b)·R₂f − a)}."

*Faithfulness: FAITHFUL. "Similarly": the inner ternary first, then the result of (1).* -/
theorem if_else_if_two (R₁ R₂ R₃ : Prop) [Decidable R₁] [Decidable R₂] [Decidable R₃] (a b c d : α) :
    (if R₁ then a else if R₂ then b else if R₃ then c else d) =
      a + Rf R₁ * (b + (c + Rf R₃ * (d - c) - b) * Rf R₂ - a) := by
  -- the innermost: R₃ ? c : d = c + (d − c)·R₃f
  have hk2 : (if R₃ then c else d) = c + (d - c) * Rf R₃ := one_line R₃ c d
  rw [hk2, if_else_if R₁ R₂ a b]
  ring

/-- **Notebook lines 2435–2438, "Nested ifs".** "If inside an if condition, there are another if … it is
written as K = (R₁) ? (R₂ ? a : b) : else part. Likewise, K is solved."

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook does not write the formula; this is "likewise" carried
out, with `e` for the else part.* -/
theorem nested_if (R₁ R₂ : Prop) [Decidable R₁] [Decidable R₂] (a b e : α) :
    (if R₁ then (if R₂ then a else b) else e) =
      (a + (b - a) * Rf R₂) + (e - (a + (b - a) * Rf R₂)) * Rf R₁ := by
  rw [one_line R₁, one_line R₂]

end IfElse

/-! ## The illustration (lines 2411–2431) -/

section Illustration

variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] [Div α] [MulDivCancelClass α]

/-- **Notebook line 2413.** The function of the illustration, by cases:
`f(x) = 2x + 1` for `x < −3`; `x + 2` for `x >= −3 && x < 0`; `3x + 2` for `x >= 0`.
In the ternary form of line 2418. -/
def illustrationCases (x : α) : α :=
  if x < -3 then 2 * x + 1 else if (x ≥ -3 ∧ x < 0) then x + 2 else 3 * x + 2

/-- **Notebook lines 2430–2431 (page 62).** The same function "in one line":
`f(x) = 2x + 1 + (2f·x − x + 1)·|g(g(x + 3) + 1)|`, where `f = g(1 + |g(g(x) + 1)| − |g(g(x + 3) + 1)|)`. -/
def illustrationOneLine (x : α) : α :=
  2 * x + 1 + (2 * g (1 + |g (g x + 1)| - |g (g (x + 3) + 1)|) * x - x + 1) * |g (g (x + 3) + 1)|

/-- **Notebook lines 2411–2431.** "Write f(x) in one line." The one-line formula equals the function defined
by cases, for every `x`.

*Faithfulness: FAITHFUL. The notebook's steps in its order: `(x >= −3)_f`, `(x < 0)_f`, their AND `f`, the
inner ternary `K = x + 2 + 2x·f`, then the outer one.* -/
theorem illustration (x : α) : illustrationCases x = illustrationOneLine x := by
  unfold illustrationCases illustrationOneLine
  -- (x >= −3)_f = 1 − |g(g(x + 3) + 1)|
  have hge : (Rf (x ≥ -3) : α) = 1 - |g (g (x + 3) + 1)| := by
    rw [← RfGe_eq]; unfold RfGe; rw [sub_neg_eq_add]
  -- (x < 0)_f = |g(g(x) + 1)|
  have hlt : (Rf (x < 0) : α) = |g (g x + 1)| := by
    rw [← RfLt_eq]; unfold RfLt; rw [sub_zero]
  -- (x < −3)_f = |g(g(x + 3) + 1)|
  have hlt3 : (Rf (x < -3) : α) = |g (g (x + 3) + 1)| := by
    rw [← RfLt_eq]; unfold RfLt; rw [sub_neg_eq_add]
  -- f = (x >= −3 && x < 0)_f = g(1 + |g(g(x) + 1)| − |g(g(x + 3) + 1)|)
  have hf : (Rf (x ≥ -3 ∧ x < 0) : α) = g (1 + |g (g x + 1)| - |g (g (x + 3) + 1)|) := by
    rw [Rf_and, hge, hlt]; congr 1; ring
  -- K = (x >= −3 && x < 0) ? x + 2 : 3x + 2 = x + 2 + 2x·f … (i)
  have hK : (if (x ≥ -3 ∧ x < 0) then x + 2 else 3 * x + 2) = x + 2 + 2 * x * Rf (x ≥ -3 ∧ x < 0) := by
    rw [one_line]; ring
  -- f(x) = (x < −3) ? 2x + 1 : K = 2x + 1 + (K − 2x − 1)·|g(g(x + 3) + 1)|
  rw [one_line (x < -3), hK, hlt3, hf]
  ring

/-- The one-line formula, checked on each of the three ranges, end points included. -/
theorem illustration_values (x : α) :
    (x < -3 → illustrationOneLine x = 2 * x + 1) ∧
    (-3 ≤ x → x < 0 → illustrationOneLine x = x + 2) ∧
    (0 ≤ x → illustrationOneLine x = 3 * x + 2) := by
  rw [← illustration]
  unfold illustrationCases
  refine ⟨fun h => ite_eq_left h, fun h1 h2 => ?_, fun h => ?_⟩
  · rw [ite_eq_right (not_lt.mpr h1), ite_eq_left ⟨h1, h2⟩]
  · have h3 : ¬ x < -3 := not_lt.mpr (by linarith)
    rw [ite_eq_right h3, ite_eq_right (fun hh => absurd hh.2 (not_lt.mpr h))]

/-- Numerical checks in whole numbers, by direct computation of the one-line formula: at `x = −5` (first
range), at the end point `−3` and at `−1` (second range), at the end point `0` and at `4` (third range). -/
theorem illustration_examples :
    illustrationOneLine (-5 : ℤ) = -9 ∧ illustrationOneLine (-3 : ℤ) = -1 ∧
    illustrationOneLine (-1 : ℤ) = 1 ∧ illustrationOneLine (0 : ℤ) = 2 ∧
    illustrationOneLine (4 : ℤ) = 14 := by decide

end Illustration

/-! ## Note (1): another formula for AND, and De Morgan's law from it (lines 2440–2460, page 62) -/

section Note1

section

variable {α : Type*} [CommRing α]

/-- **Notebook lines 2440–2453, Note (1), for two relations.** `(R₁ && R₂)_f = 1 − (1 − f₁)(1 − f₂)`.

*Faithfulness: FAITHFUL (the truth table; the notebook's argument is in `Rf_forall'`).* -/
theorem Rf_and' (R₁ R₂ : Prop) : (Rf (R₁ ∧ R₂) : α) = 1 - (1 - Rf R₁) * (1 - Rf R₂) := by
  by_cases h1 : R₁
  · by_cases h2 : R₂
    · rw [Rf_of_true (⟨h1, h2⟩ : R₁ ∧ R₂), Rf_of_true h1, Rf_of_true h2]; ring
    · rw [Rf_of_false (fun h : R₁ ∧ R₂ => h2 h.2), Rf_of_true h1, Rf_of_false h2]; ring
  · rw [Rf_of_false (fun h : R₁ ∧ R₂ => h1 h.1), Rf_of_false h1]; ring

/-- **Notebook lines 2440–2453, Note (1), for `n` relations.** "We saw (R₁ && R₂ && … Rₙ)_f =
g(R₁f + … + Rₙf). We can also prove that f = 1 − (1 − f₁)(1 − f₂) … (1 − fₙ) where fₙ = Rₙf. Proof: We know,
for R to be true, all of R₁, …, Rₙ are true, i.e. f₁ = f₂ = … = fₙ = 0 ⇒ 1 − f₁ = … = 1 − fₙ = 1 ⇒
(1 − f₁)(1 − f₂) … (1 − fₙ) = 1. But if f_k = 1, L.H.S = 0 ⇒ R_f = 1. ∴ R_f = 1 − L.H.S."

*Faithfulness: FAITHFUL. The notebook's two cases.* -/
theorem Rf_forall' {ι : Type*} (s : Finset ι) (R : ι → Prop) :
    (Rf (∀ i ∈ s, R i) : α) = 1 - ∏ i ∈ s, (1 - Rf (R i)) := by
  by_cases h : ∀ i ∈ s, R i
  · -- all true: every f is 0, every 1 − f is 1, the product is 1
    rw [Rf_of_true h, Finset.prod_eq_one (fun i hi => by rw [Rf_of_true (h i hi), sub_zero]), sub_self]
  · -- some f_k = 1: the product is 0
    rw [Rf_of_false h]
    obtain ⟨k, hk, hRk⟩ : ∃ k ∈ s, ¬ R k := by
      by_contra hcon
      exact h fun i hi => by_contra fun hRi => hcon ⟨i, hi, hRi⟩
    rw [Finset.prod_eq_zero hk (by rw [Rf_of_false hRk, sub_self]), sub_zero]

end

variable {α : Type*} [CommRing α] [IsDomain α]

/-- **Notebook lines 2454–2457 (page 62).** "We know Rᶜ_f = 1 − R_f ∴ R₁ᶜf = 1 − f₁, R₂ᶜf = 1 − f₂ … etc.
∴ R_f = 1 − R₁ᶜf·R₂ᶜf … Rₙᶜf = 1 − Rᶜ_f. But R₁ᶜf … Rₙᶜf = (R₁ᶜ || R₂ᶜ || … Rₙᶜ)_f."

So the determinant function of the complement of an AND is that of the OR of the complements.

*Faithfulness: FAITHFUL. The notebook's three steps.* -/
theorem Rf_not_forall {ι : Type*} (s : Finset ι) (R : ι → Prop) :
    (Rf (¬ ∀ i ∈ s, R i) : α) = Rf (∃ i ∈ s, ¬ R i) := by
  -- R_f = 1 − (1 − f₁)⋯(1 − fₙ) = 1 − R₁ᶜf ⋯ Rₙᶜf
  have h1 : (Rf (∀ i ∈ s, R i) : α) = 1 - ∏ i ∈ s, Rf (¬ R i) := by
    rw [Rf_forall']
    congr 1
    exact Finset.prod_congr rfl fun i _ => (Rf_not (R i)).symm
  -- and R_f = 1 − Rᶜ_f, so Rᶜ_f = R₁ᶜf ⋯ Rₙᶜf
  have h2 : (Rf (¬ ∀ i ∈ s, R i) : α) = ∏ i ∈ s, Rf (¬ R i) := by
    rw [Rf_not, h1, sub_sub_cancel]
  -- but R₁ᶜf ⋯ Rₙᶜf = (R₁ᶜ || … || Rₙᶜ)_f
  rw [h2, Rf_exists]

/-- **Notebook lines 2458–2460, the conclusion of Note (1).** "Hence, if R = R₁ && R₂ && … && Rₙ, then
Rᶜ = R₁ᶜ || R₂ᶜ || … || Rₙᶜ." De Morgan's law (Augustus De Morgan, 1847), here obtained from the arithmetic
of the determinant functions.

*Faithfulness: FAITHFUL. Equal determinant functions, hence the same relation, as the notebook concludes.* -/
theorem de_morgan_and {ι : Type*} (s : Finset ι) (R : ι → Prop) :
    (¬ ∀ i ∈ s, R i) ↔ ∃ i ∈ s, ¬ R i :=
  iff_of_Rf_eq (α := ℤ) (Rf_not_forall s R)

/-- **Notebook lines 2493–2495 (Summary 10).** "If R = R₁ || R₂ || … || Rₙ, then
Rᶜ = R₁ᶜ && R₂ᶜ && … && Rₙᶜ and vice versa." The other De Morgan law, in arithmetic:
`1 − f₁⋯fₙ = 1 − (1 − (1 − f₁))⋯(1 − (1 − fₙ))`.

*Faithfulness: STATEMENT ONLY. The notebook proves only the "vice versa" (Note (1)); this direction is stated
in the summary without proof. Proved here by the same kind of arithmetic.* -/
theorem Rf_not_exists {ι : Type*} (s : Finset ι) (R : ι → Prop) :
    (Rf (¬ ∃ i ∈ s, R i) : α) = Rf (∀ i ∈ s, ¬ R i) := by
  rw [Rf_not, Rf_exists, Rf_forall']
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [Rf_not, sub_sub_cancel]

/-- Summary 10 as a statement about relations. -/
theorem de_morgan_or {ι : Type*} (s : Finset ι) (R : ι → Prop) :
    (¬ ∃ i ∈ s, R i) ↔ ∀ i ∈ s, ¬ R i :=
  iff_of_Rf_eq (α := ℤ) (Rf_not_exists s R)

end Note1

section Note2

variable {α : Type*} [CommRing α] [LinearOrder α]

/-- **Notebook lines 2462–2464, Note (2).** "We can get another R_f for R ⇒ <=, >= by using or. We know
R = (a <= b) ⇒ R = (a < b) || (a == b) ∴ R_f = (a < b)_f·(a == b)_f."

*Faithfulness: FAITHFUL.* -/
theorem Rf_le_eq_mul (a b : α) : (Rf (a ≤ b) : α) = Rf (a < b) * Rf (a = b) := by
  rw [Rf_congr (le_iff_lt_or_eq (a := a) (b := b)), Rf_or]

/-- **Notebook line 2531 (page 64).** Note (2) for `>=`: "(a >= b)_f = (a > b)_f·(a == b)_f".

*Faithfulness: FAITHFUL (as Note (2), from `(a >= b) = (a > b) || (a == b)`).* -/
theorem Rf_ge_eq_mul (a b : α) : (Rf (a ≥ b) : α) = Rf (a > b) * Rf (a = b) := by
  rw [Rf_congr (show a ≥ b ↔ (a > b ∨ a = b) from by
    constructor
    · intro h; rcases lt_or_eq_of_le h with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'.symm
    · rintro (h | h)
      · exact le_of_lt h
      · exact le_of_eq h.symm), Rf_or]

end Note2

/-! ## Summary 13: the distributive laws, by arithmetic (lines 2498–2513, page 64) -/

section Distributive

variable {α : Type*} [CommRing α]

/-- **Notebook lines 2500–2503.** "Let R = (R₁ || R₂) && R₃. We know, (R₁ || R₂)_f = f₁f₂
∴ R_f = 1 − (1 − f₁f₂)(1 − f₃) = f₁f₂ + f₃ − f₁f₂f₃."

*Faithfulness: FAITHFUL.* -/
theorem Rf_or_and (R₁ R₂ R₃ : Prop) :
    (Rf ((R₁ ∨ R₂) ∧ R₃) : α) = Rf R₁ * Rf R₂ + Rf R₃ - Rf R₁ * Rf R₂ * Rf R₃ := by
  rw [Rf_and', Rf_or]
  ring

/-- **Notebook lines 2505–2510 (page 64).** "Again let r = (R₁ && R₃) || (R₂ && R₃)
∴ r_f = [1 − (1 − f₁)(1 − f₃)][1 − (1 − f₂)(1 − f₃)] = (f₁ + f₃ − f₁f₃)(f₂ + f₃ − f₂f₃)
= f₁f₂ + f₃f₁ − f₁f₂f₃ + f₂f₃ + f₃² − f₂(f₃²) − f₁f₂f₃ − f₁(f₃²) + f₁f₂(f₃²). But we know, f² = f. Hence
cancelling like terms with opp. signs, we get, r_f = f₁f₂ + f₃ − f₁f₂f₃."

*Faithfulness: FAITHFUL. The notebook's lines one by one.* -/
theorem Rf_and_or_and (R₁ R₂ R₃ : Prop) :
    (Rf ((R₁ ∧ R₃) ∨ (R₂ ∧ R₃)) : α) = Rf R₁ * Rf R₂ + Rf R₃ - Rf R₁ * Rf R₂ * Rf R₃ := by
  have hsq : (Rf R₃ : α) ^ 2 = Rf R₃ := Rf_sq R₃
  calc (Rf ((R₁ ∧ R₃) ∨ (R₂ ∧ R₃)) : α)
      = (1 - (1 - Rf R₁) * (1 - Rf R₃)) * (1 - (1 - Rf R₂) * (1 - Rf R₃)) := by
        rw [Rf_or, Rf_and', Rf_and']
    _ = (Rf R₁ + Rf R₃ - Rf R₁ * Rf R₃) * (Rf R₂ + Rf R₃ - Rf R₂ * Rf R₃) := by ring
    _ = Rf R₁ * Rf R₂ + Rf R₃ * Rf R₁ - Rf R₁ * Rf R₂ * Rf R₃ + Rf R₂ * Rf R₃ + Rf R₃ ^ 2
          - Rf R₂ * Rf R₃ ^ 2 - Rf R₁ * Rf R₂ * Rf R₃ - Rf R₁ * Rf R₃ ^ 2
          + Rf R₁ * Rf R₂ * Rf R₃ ^ 2 := by ring
    _ = Rf R₁ * Rf R₂ + Rf R₃ - Rf R₁ * Rf R₂ * Rf R₃ := by rw [hsq]; ring

/-- **Notebook lines 2498–2511 (Summary 13).** "&& is distributive over '||' … i.e.
(R₁ || R₂) && R₃ = (R₁ && R₃) || (R₂ && R₃) … ∴ R_f = r_f ⇒ R = r."

*Faithfulness: FAITHFUL. Both determinant functions computed as the notebook computes them; equal, hence the
same relation.* -/
theorem and_distrib_or (R₁ R₂ R₃ : Prop) : ((R₁ ∨ R₂) ∧ R₃) ↔ ((R₁ ∧ R₃) ∨ (R₂ ∧ R₃)) :=
  iff_of_Rf_eq (α := ℤ) ((Rf_or_and R₁ R₂ R₃).trans (Rf_and_or_and R₁ R₂ R₃).symm)

/-- **Notebook line 2513.** "Similarly, we can prove '||' is distributive over '&&'."

*Faithfulness: FAITHFUL, DETAIL ADDED. "Similarly" carried out: `((R₁ && R₂) || R₃)_f =
(f₁ + f₂ − f₁f₂)f₃`, and `((R₁ || R₃) && (R₂ || R₃))_f = 1 − (1 − f₁f₃)(1 − f₂f₃) =
f₁f₃ + f₂f₃ − f₁f₂f₃²`, equal because `f₃² = f₃`.* -/
theorem or_distrib_and (R₁ R₂ R₃ : Prop) : ((R₁ ∧ R₂) ∨ R₃) ↔ ((R₁ ∨ R₃) ∧ (R₂ ∨ R₃)) := by
  apply iff_of_Rf_eq (α := ℤ)
  have hsq : (Rf R₃ : ℤ) ^ 2 = Rf R₃ := Rf_sq R₃
  calc (Rf ((R₁ ∧ R₂) ∨ R₃) : ℤ)
      = (1 - (1 - Rf R₁) * (1 - Rf R₂)) * Rf R₃ := by rw [Rf_or, Rf_and']
    _ = Rf R₁ * Rf R₃ + Rf R₂ * Rf R₃ - Rf R₁ * Rf R₂ * Rf R₃ := by ring
    _ = Rf R₁ * Rf R₃ + Rf R₂ * Rf R₃ - Rf R₁ * Rf R₂ * Rf R₃ ^ 2 := by rw [hsq]
    _ = 1 - (1 - Rf R₁ * Rf R₃) * (1 - Rf R₂ * Rf R₃) := by ring
    _ = Rf ((R₁ ∨ R₃) ∧ (R₂ ∨ R₃)) := by rw [Rf_and', Rf_or, Rf_or]

end Distributive

/-! ## Summary 14: second forms of the formulas (lines 2515–2544, page 64) -/

section SecondForms

variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] [Div α] [MulDivCancelClass α]

/-- **Notebook lines 2516–2518 (Summary 14.1).** `a == b | g(|a − b|)`, "Since |g(a − b)| = g(|a − b|)".

*Faithfulness: FAITHFUL (given `abs_g`, which the notebook states without proof).* -/
theorem Rf_eq_second_form (a b : α) : (Rf (a = b) : α) = g |a - b| := by
  rw [← RfEq_eq]; unfold RfEq; exact abs_g _

/-- **Notebook lines 2519–2528 (Summary 14.2, page 64).** `a <= b | g(a − b + |a − b|)`. "Proof: We know
(a <= b) = (a < b) || (a == b) ∴ R_f = (a < b)_f·(a == b)_f = |g(a − b)|·|g(g(a − b) + 1)|
= g(|a − b|)·g(|g(a − b) + 1|) = g(|a − b|·|g(a − b) + 1|) = g(|(a − b)·g(a − b) + a − b|)
= g(||a − b| + a − b|). Now, ∵ |x| ≥ −x, or |x| + x ≥ 0, R_f = g(a − b + |a − b|)."

The second form needs one `g` and no nesting: it is `g` of twice the positive part of `a − b`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's chain line by line. The details added are the three
properties of `g` it uses without saying: `|g(x)| = g(|x|)`, `g(x)·g(y) = g(xy)` and `x·g(x) = |x|`.* -/
theorem Rf_le_second_form (a b : α) : (Rf (a ≤ b) : α) = g (a - b + |a - b|) := by
  calc (Rf (a ≤ b) : α)
      = Rf (a < b) * Rf (a = b) := Rf_le_eq_mul a b
    _ = |g (a - b)| * |g (g (a - b) + 1)| := by
        rw [← RfLt_eq, ← RfEq_eq]; unfold RfLt RfEq; ring
    _ = g |a - b| * g |g (a - b) + 1| := by rw [abs_g, abs_g]
    _ = g (|a - b| * |g (a - b) + 1|) := (g_mul _ _).symm
    _ = g |(a - b) * g (a - b) + (a - b)| := by rw [← abs_mul]; congr 2; ring
    _ = g |(|a - b| + (a - b))| := by rw [mul_g_self]
    _ = g (a - b + |a - b|) := by
        -- |x| ≥ −x, or |x| + x ≥ 0
        have h : (0 : α) ≤ |a - b| + (a - b) := by linarith [neg_abs_le (a - b)]
        rw [abs_of_nonneg h, add_comm]

/-- **Notebook lines 2530–2535 (Summary 14.3, page 64).** `a >= b | g(|a − b| − a + b)`. "Proof:
(a >= b)_f = (a > b)_f·(a == b)_f = g(|a − b|)·g(|g(a − b) − 1|) = g(||a − b| − (a − b)|). Now |x| ≥ x or
|x| − x ≥ 0 ∴ R_f = g(|a − b| − a + b)."

*Faithfulness: FAITHFUL, DETAIL ADDED. As for 14.2; the step the notebook leaves out here is
`g(|a − b|)·g(|g(a − b) − 1|) = g(|a − b|·|g(a − b) − 1|) = g(|(a − b)·g(a − b) − (a − b)|)`.* -/
theorem Rf_ge_second_form (a b : α) : (Rf (a ≥ b) : α) = g (|a - b| - a + b) := by
  calc (Rf (a ≥ b) : α)
      = Rf (a > b) * Rf (a = b) := Rf_ge_eq_mul a b
    _ = g |a - b| * g |g (a - b) - 1| := by
        rw [← RfGt_eq, ← RfEq_eq]; unfold RfGt RfEq; rw [abs_g, abs_g]; ring
    _ = g (|a - b| * |g (a - b) - 1|) := (g_mul _ _).symm
    _ = g |(a - b) * g (a - b) - (a - b)| := by rw [← abs_mul]; congr 2; ring
    _ = g |(|a - b| - (a - b))| := by rw [mul_g_self]
    _ = g (|a - b| - a + b) := by
        -- |x| ≥ x, or |x| − x ≥ 0
        have h : (0 : α) ≤ |a - b| - (a - b) := by linarith [le_abs_self (a - b)]
        rw [abs_of_nonneg h]; congr 1; ring

/-- **Notebook lines 2537–2538 (Summary 14.4).** `a > b | 1 − g(a − b + |a − b|)`, "∵ (a > b) = (a <= b)ᶜ".

*Faithfulness: FAITHFUL.* -/
theorem Rf_gt_second_form (a b : α) : (Rf (a > b) : α) = 1 - g (a - b + |a - b|) := by
  rw [Rf_congr (not_le (a := a) (b := b)).symm, Rf_not, Rf_le_second_form]

/-- **Notebook lines 2540–2541 (Summary 14.5).** `a < b | 1 − g(|a − b| − a + b)`, "∵ (a < b) = (a >= b)ᶜ".

*Faithfulness: FAITHFUL.* -/
theorem Rf_lt_second_form (a b : α) : (Rf (a < b) : α) = 1 - g (|a - b| - a + b) := by
  rw [Rf_congr (not_le (a := b) (b := a)).symm, Rf_not, Rf_ge_second_form]

/-- **Notebook lines 2543–2544 (Summary 14.6).** `a != b | 1 − g(|a − b|)`, "∵ (a != b) = (a == b)ᶜ".

*Faithfulness: FAITHFUL.* -/
theorem Rf_ne_second_form (a b : α) : (Rf (a ≠ b) : α) = 1 - g |a - b| := by
  rw [show (a ≠ b) = ¬ (a = b) from rfl, Rf_not, Rf_eq_second_form]

end SecondForms

/-! ## Checks of the formulas on particular numbers

Whole numbers, by direct computation: the three cases `a < b`, `a = b`, `a > b`, with negative numbers and
zero among them. Each formula gives `0` exactly where its relation is true. -/

/-- Formula (1), `a == b`. -/
theorem RfEq_examples :
    RfEq (-2 : ℤ) 3 = 1 ∧ RfEq (3 : ℤ) 3 = 0 ∧ RfEq (0 : ℤ) 0 = 0 ∧ RfEq (5 : ℤ) (-7) = 1 := by decide

/-- Formula (2), `a < b`. -/
theorem RfLt_examples :
    RfLt (-2 : ℤ) 3 = 0 ∧ RfLt (3 : ℤ) 3 = 1 ∧ RfLt (0 : ℤ) 0 = 1 ∧ RfLt (5 : ℤ) (-7) = 1 ∧
    RfLt (-7 : ℤ) (-5) = 0 ∧ RfLt (0 : ℤ) (-1) = 1 := by decide

/-- Formula (3), `a > b`. -/
theorem RfGt_examples :
    RfGt (-2 : ℤ) 3 = 1 ∧ RfGt (3 : ℤ) 3 = 1 ∧ RfGt (0 : ℤ) 0 = 1 ∧ RfGt (5 : ℤ) (-7) = 0 ∧
    RfGt (-7 : ℤ) (-5) = 1 ∧ RfGt (0 : ℤ) (-1) = 0 := by decide

/-- Formulas (5), (6), (7). -/
theorem RfGe_RfLe_RfNe_examples :
    RfGe (-2 : ℤ) 3 = 1 ∧ RfGe (3 : ℤ) 3 = 0 ∧ RfGe (5 : ℤ) (-7) = 0 ∧
    RfLe (-2 : ℤ) 3 = 0 ∧ RfLe (3 : ℤ) 3 = 0 ∧ RfLe (5 : ℤ) (-7) = 1 ∧
    RfNe (-2 : ℤ) 3 = 0 ∧ RfNe (3 : ℤ) 3 = 1 ∧ RfNe (0 : ℤ) 0 = 1 := by decide

/-- Formula (4), `a % b == 0`: `12 % 4`, `13 % 4`, `−12 % 4`, `−13 % 4`, `0 % 5`. -/
theorem RfMod_examples :
    RfMod 12 4 = 0 ∧ RfMod 13 4 = 1 ∧ RfMod (-12) 4 = 0 ∧ RfMod (-13) 4 = 1 ∧ RfMod 0 5 = 0 := by
  decide

end Rediscovery.V2.Relational
