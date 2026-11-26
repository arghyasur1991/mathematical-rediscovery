import Mathlib

/-!
# Volume 3, lines 5487–5627 and 5683–5743: "Chapter-15. Boolean Functions"

Notebook: `diary/volume_3/advanced_mathematics.md` lines 5487–5627 ("Chapter-15 Boolean Functions") and lines
5683–5743 ("Chapter 15 contd.").

* Lines 5685–5687. (i) to (iv) are right for every `x` with the right-hand limit (`page_i_ii`, `page_iii`,
  `page_iv`). What fails is (v), "Similarly, we can obtain F₂ = lt (|y| + y)/(2|y|)", at `x = 0` only: the
  expression is `F̄₃ = F₁ + F₂` (`page_v`).
* Lines 5722–5743. On the page "But F₁(z) = 1, if z == 0; 0, if z != 0. Thus, F₁(z) = F̄₂(z)·F̄₃(z) is not
  valid. But the other true cyclic expressions are valid ∴ F₂(z) = F̄₁(z)·F̄₃(z), F₃(z) = F̄₁(z)·F̄₂(z)" comes
  **after** the complex-valued definitions `F₂(z) = (1 + e^{−jθ})/2`, `F₃(z) = (1 − e^{−jθ})/2`. For these
  `F₂ + F₃ = 1` when `z ≠ 0`, and the two expressions hold for every `z` (`other_cyclic_valid`); the first
  does not (`G1_product_not_valid`). The notebook is right.

Also from the pages: property iv) is written "\overline{f̄₁ ∥ f̄₂} = f₁f₂ = f₁ & f₂; \overline{f̄₁ f̄₂} = f₁ ∥
f₂"; (vi) is "F₂(z) = Cos θ/2" and the definitions have "Cos θ/2" and "Sin |θ/2|" (bars of an absolute value
are scribbled out): right for the principal argument (`principal_argument`); the three first forms "F₁(x) =
\overline{F₂(x) F₃(x)}", with one bar over the product, are crossed out on the page.

## What the passage does

This is the notebook's last treatment of its "relational functions" (Volume 2, lines 2252–2768), started
afresh. There a relation was a number that is `0` when it holds and `1` when it fails; here the modern
convention is used, **`1` for true and `0` for false**, the functions are called *Boolean functions*, and
`f̄ = 1 − f` is written with a bar.

* Three *fundamental functions*: `F₁(x) = 1` iff `x == 0`, `F₂(x) = 1` iff `x > 0`, `F₃(x) = 1` iff `x < 0`.
  Each is the product of the complements of the other two, so two of them suffice.
* Properties: or (`f₁ + f₂ − f₁f₂`), and (`f₁f₂`), `f² = f`, De Morgan's laws.
* "Some important functions in terms of F₁, F₂, F₃": equality and order; a test for "not a whole number" as an
  infinite sum; `|x|`; the whole part `[x]`; `x % y`; a test for primes; the HCF by Euclid's rule; a test for
  rational numbers.
* "Chapter 15 contd.": `F₂` and `F₃` through `|x|/x`, and an extension to complex numbers,
  `F₂(z) = (1 + e^{−jθ})/2`, `F₃(z) = (1 − e^{−jθ})/2` with `θ` the argument of `z`, whose moduli `|cos θ/2|`,
  `|sin θ/2|` the notebook reads as membership values of "two fuzzy sets".

Most of it is right. Slips: the rule given for the HCF stops at `y == 1` and so decides nothing when `x` and
`y` have a common factor (`hcf_rule_not_determining`); the prime test counts 1 as a prime
(`prime_indicator_at_one`); formula (v) for `F₂` through `|x|` gives 1 at `x = 0` (`page_v`,
`right_hand_limit_at_zero`).

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `F₁`, `F₂`, `F₃` | the fundamental functions, with values 0 and 1 | `F1`, `F2`, `F3 : ℝ → ℝ` |
| `f̄` | `1 − f` | `1 - f` |
| `f₁ ∥ f₂`, `f₁ & f₂` | or, and | `f₁ + f₂ - f₁ * f₂`, `f₁ * f₂` |
| `f_z(x)` | `1` iff `x ∉ Z` (item 5 of page 126); `f̄_z(x) = 1` iff `x ∈ Z` | `fZ x`; `IsInt x` for "`x ∈ Z`" |
| `[x]` | whole part | `⌊x⌋` |
| `x % y` | remainder | `%` on `ℕ` |
-/

namespace Rediscovery.V3.Boolean4869

open Finset

/-- `if c then a else b` is `a` when `c` holds. -/
theorem ifPos {α : Type*} {c : Prop} [Decidable c] (h : c) {a b : α} : (if c then a else b) = a := by
  simp [h]

/-- `if c then a else b` is `b` when `c` fails. -/
theorem ifNeg {α : Type*} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} : (if c then a else b) = b := by
  simp [h]

/-! ## The fundamental functions (lines 5510–5525) -/

/-- **Notebook lines 5511–5512.** "F₁(x) = 1, if x == 0; 0, if x != 0". -/
noncomputable def F1 (x : ℝ) : ℝ := if x = 0 then 1 else 0

/-- **Notebook lines 5513–5514.** "F₂(x) = 1, if x > 0; 0, if x ≤ 0". -/
noncomputable def F2 (x : ℝ) : ℝ := if 0 < x then 1 else 0

/-- **Notebook lines 5515–5516.** "F₃(x) = 1, if x < 0; 0, if x ≥ 0". -/
noncomputable def F3 (x : ℝ) : ℝ := if x < 0 then 1 else 0

/-- A value that is `0` or `1`. -/
def IsBool (f : ℝ) : Prop := f = 0 ∨ f = 1

theorem isBool_F1 (x : ℝ) : IsBool (F1 x) := by unfold F1 IsBool; split_ifs <;> simp
theorem isBool_F2 (x : ℝ) : IsBool (F2 x) := by unfold F2 IsBool; split_ifs <;> simp
theorem isBool_F3 (x : ℝ) : IsBool (F3 x) := by unfold F3 IsBool; split_ifs <;> simp

/-- **Notebook lines 5493–5497.** "Thus, if φ is a fⁿ such that φ = φ₁ if f holds; φ₂, if f is false. Can be
written as φ = f φ₁ + f̄ φ₂ where f̄ = 0, if f = 1, and vice versa."

*Faithfulness: FAITHFUL.* -/
theorem select (φ₁ φ₂ : ℝ) : (1 : ℝ) * φ₁ + (1 - 1) * φ₂ = φ₁ ∧ (0 : ℝ) * φ₁ + (1 - 0) * φ₂ = φ₂ := by
  constructor <;> ring

/-- **Notebook lines 5518–5524.** "Actually, one of this 3 itself can be written in terms of the other two.
F₁(x) = F̄₂(x)·F̄₃(x); F₂(x) = F̄₁(x)·F̄₃(x); F₃(x) = F̄₁(x)·F̄₂(x) as can be verified easily. So any 2 of
these funcⁿs constitute a complete set." (In each of the three lines a first form with one bar over the
product, "\overline{F₂(x) F₃(x)}", is crossed out on the page; that form would be 1 everywhere.)

*Faithfulness: FAITHFUL, DETAIL ADDED (the verification: the three cases `x < 0`, `x = 0`, `x > 0`).* -/
theorem cyclic (x : ℝ) :
    F1 x = (1 - F2 x) * (1 - F3 x) ∧ F2 x = (1 - F1 x) * (1 - F3 x) ∧ F3 x = (1 - F1 x) * (1 - F2 x) := by
  unfold F1 F2 F3
  rcases lt_trichotomy x 0 with h | h | h
  · have h1 : x ≠ 0 := h.ne
    have h2 : ¬ 0 < x := not_lt.mpr h.le
    simp [h, h1, h2]
  · subst h
    simp
  · have h1 : x ≠ 0 := h.ne'
    have h2 : ¬ x < 0 := not_lt.mpr h.le
    simp [h, h1, h2]

/-! ## Properties (lines 5530–5554) -/

/-- **Notebook lines 5532–5540, property i).** "If f₃ defined as f₃ = 1, if either f₁ or f₂ holds; 0
otherwise. Can be written as f₃ = f₁ + f₂ − f₁f₂ = 1 − (1 − f₁)(1 − f₂) = 1 − f̄₁ f̄₂ = \overline{f̄₁ f̄₂} (∵
f + f̄ = 1)".

*Faithfulness: FAITHFUL.* -/
theorem or_formula {f₁ f₂ : ℝ} (h₁ : IsBool f₁) (h₂ : IsBool f₂) :
    f₁ + f₂ - f₁ * f₂ = (if f₁ = 1 ∨ f₂ = 1 then 1 else 0) ∧
      f₁ + f₂ - f₁ * f₂ = 1 - (1 - f₁) * (1 - f₂) := by
  refine ⟨?_, by ring⟩
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> norm_num

/-- **Notebook lines 5541–5544, property ii).** "If f₄ defined as f₄ = 1, if both f₁ and f₂ holds; 0 otherwise.
Can be written as f₄ = f₁f₂".

*Faithfulness: FAITHFUL.* -/
theorem and_formula {f₁ f₂ : ℝ} (h₁ : IsBool f₁) (h₂ : IsBool f₂) :
    f₁ * f₂ = if f₁ = 1 ∧ f₂ = 1 then 1 else 0 := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> norm_num

/-- **Notebook lines 5546–5550.** "Then f₃ + f₄ = f₁ + f₂ … Then, (f₁ ∥ f₂) + (f₁ & f₂) = f₁ + f₂".

*Faithfulness: FAITHFUL.* -/
theorem or_add_and (f₁ f₂ : ℝ) : (f₁ + f₂ - f₁ * f₂) + f₁ * f₂ = f₁ + f₂ := by ring

/-- **Notebook line 5551, property iii).** "f² = f".

*Faithfulness: FAITHFUL.* -/
theorem idempotent {f : ℝ} (h : IsBool f) : f ^ 2 = f := by
  rcases h with rfl | rfl <;> norm_num

/-- **De Morgan's laws in the textbook form:** "\overline{f₁ ∥ f₂} = f̄₁ f̄₂ = f̄₁ & f̄₂; \overline{f₁f₂} =
f̄₁ ∥ f̄₂".

Classical: De Morgan's laws (1847), as identities of ordinary algebra. Volume 2 (the relational
functions, lines 2252–2544) derives the same from the convention "0 is true". -/
theorem de_morgan (f₁ f₂ : ℝ) :
    1 - (f₁ + f₂ - f₁ * f₂) = (1 - f₁) * (1 - f₂) ∧
      1 - f₁ * f₂ = (1 - f₁) + (1 - f₂) - (1 - f₁) * (1 - f₂) := by
  constructor <;> ring

/-- **Notebook lines 5552–5554, property iv), "De Morgan's law", as the page has it.**
"\overline{f̄₁ ∥ f̄₂} = f₁f₂ = f₁ & f₂; \overline{f̄₁ f̄₂} = f₁ ∥ f₂".

*Faithfulness: FAITHFUL.* -/
theorem de_morgan_page (f₁ f₂ : ℝ) :
    1 - ((1 - f₁) + (1 - f₂) - (1 - f₁) * (1 - f₂)) = f₁ * f₂ ∧
      1 - (1 - f₁) * (1 - f₂) = f₁ + f₂ - f₁ * f₂ := by
  constructor <;> ring

/-! ## "Some important functions in terms of F₁, F₂, F₃" (page 126; lines 5560–5592) -/

/-- **Notebook lines 5560–5563, items 1–3.** "1. f(x, y) = 1, iff x == y → f(x, y) = F₁(x − y); 2. f(x, y) = 1, iff
x > y → f(x, y) = F₂(x − y); 3. f(x, y) = 1, iff x < y → f(x, y) = F₃(x − y)".

*Faithfulness: FAITHFUL.* -/
theorem relations (x y : ℝ) :
    F1 (x - y) = (if x = y then 1 else 0) ∧ F2 (x - y) = (if y < x then 1 else 0) ∧
      F3 (x - y) = (if x < y then 1 else 0) := by
  unfold F1 F2 F3
  refine ⟨?_, ?_, ?_⟩
  · simp only [sub_eq_zero]
  · simp only [sub_pos]
  · simp only [sub_neg]

/-- **Notebook lines 5567–5569 (page 126, left; numbered 4 on the page).** "f(x) = |x| = x if x ≥ 0; −x if x <
0 → f(x) = −xF₃(x) + x F̄₃(x) = x F̄₃ − x F₃ = x(F̄₃ − F₃). Also, |x| = x if x > 0; −x if x ≤ 0 … = x(F₂ −
F̄₂)".

*Faithfulness: FAITHFUL.* -/
theorem abs_formula (x : ℝ) :
    |x| = x * ((1 - F3 x) - F3 x) ∧ |x| = x * (F2 x - (1 - F2 x)) ∧ |x| = x * (F2 x - F3 x) := by
  unfold F2 F3
  rcases lt_trichotomy x 0 with h | h | h
  · have h2 : ¬ 0 < x := not_lt.mpr h.le
    simp only [h, h2, ↓reduceIte, abs_of_neg h]
    refine ⟨by ring, by ring, by ring⟩
  · subst h
    simp
  · have h2 : ¬ x < 0 := not_lt.mpr h.le
    simp only [h, h2, ↓reduceIte, abs_of_pos h]
    refine ⟨by ring, by ring, by ring⟩

/-- "`x ∈ Z`": `x` is a whole number. -/
def IsInt (x : ℝ) : Prop := ∃ k : ℤ, (k : ℝ) = x

noncomputable instance (x : ℝ) : Decidable (IsInt x) := Classical.propDecidable _

/-- A whole number is the whole part of its absolute value. -/
theorem isInt_iff_abs_eq_floor (x : ℝ) : IsInt x ↔ |x| = ⌊|x|⌋₊ := by
  constructor
  · rintro ⟨k, rfl⟩
    have h : |(k : ℝ)| = ((k.natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h, Nat.floor_natCast]
  · intro h
    rcases abs_choice x with hx | hx
    · refine ⟨(⌊|x|⌋₊ : ℤ), ?_⟩
      push_cast
      rw [← h]
      exact hx
    · refine ⟨-(⌊|x|⌋₊ : ℤ), ?_⟩
      push_cast
      rw [← h, hx]
      ring

/-- The sums over `n = 0, 1, 2, …` of the page: in `Σ g(n) F₂(|x| − n) F₃(|x| − n − 1)` at most one term is not
`0`, the one with `n < |x| < n + 1`. So the sum is `g([|x|])` when `x` is not a whole number, and `0` when it
is. -/
theorem sum_nat_indicator (x : ℝ) (g : ℕ → ℝ) :
    ∑' n : ℕ, g n * (F2 (|x| - n) * F3 (|x| - n - 1)) = if IsInt x then 0 else g ⌊|x|⌋₊ := by
  have hy : 0 ≤ |x| := abs_nonneg x
  have hfl := Nat.floor_le hy
  have hlt := Nat.lt_floor_add_one |x|
  rw [tsum_eq_single ⌊|x|⌋₊]
  · have h3 : F3 (|x| - (⌊|x|⌋₊ : ℝ) - 1) = 1 := by
      unfold F3
      rw [ifPos (by linarith)]
    have h2 : F2 (|x| - (⌊|x|⌋₊ : ℝ)) = if IsInt x then 0 else 1 := by
      unfold F2
      by_cases hint : IsInt x
      · rw [ifPos hint, ← (isInt_iff_abs_eq_floor x).mp hint, sub_self, ifNeg (lt_irrefl 0)]
      · have hne : |x| ≠ (⌊|x|⌋₊ : ℝ) := fun h => hint ((isInt_iff_abs_eq_floor x).mpr h)
        rw [ifNeg hint, ifPos (by rcases lt_or_gt_of_ne hne with h | h <;> linarith)]
    rw [h3, h2, mul_one]
    split_ifs <;> simp
  · intro n hn
    rcases lt_or_gt_of_ne hn with h | h
    · -- n < [|x|]: then n + 1 ≤ |x|
      have h1 : ((n + 1 : ℕ) : ℝ) ≤ (⌊|x|⌋₊ : ℝ) := by exact_mod_cast h
      push_cast at h1
      have : F3 (|x| - n - 1) = 0 := by
        unfold F3
        rw [ifNeg (by linarith)]
      rw [this, mul_zero, mul_zero]
    · -- n > [|x|]: then |x| < n
      have h1 : ((⌊|x|⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
      push_cast at h1
      have : F2 (|x| - n) = 0 := by
        unfold F2
        rw [ifNeg (by linarith)]
      rw [this, zero_mul, mul_zero]

/-- **Notebook lines 5564–5566 (numbered 5 on the page), the function `f_z`.**
"f(x) = Σ_{n=0}^{∞} F₂(|x| − n) F₃(|x| − n − 1)". -/
noncomputable def fZ (x : ℝ) : ℝ := ∑' n : ℕ, F2 (|x| - n) * F3 (|x| - n - 1)

/-- **Notebook lines 5564–5566.** "f(x) = 1, iff x ∉ Z → f(x) = Σ_{n=0}^{∞} F₂(|x| − n) F₃(|x| − n − 1). Then
f̄(x) = 1, iff x ∈ Z".

*Faithfulness: FAITHFUL, DETAIL ADDED (that the infinite sum has at most one term different from 0).* -/
theorem fZ_eq (x : ℝ) : fZ x = if IsInt x then 0 else 1 := by
  have h := sum_nat_indicator x (fun _ => 1)
  simp only [one_mul] at h
  exact h

/-- The sums over all whole numbers `n` of the page: in `Σ_{n=−∞}^{∞} g(n) F₂(x − n) F₃(x − n − 1)` the only term
that can differ from `0` is `n = [x]`, and it does when `x` is not a whole number. -/
theorem sum_int_indicator (x : ℝ) (g : ℤ → ℝ) :
    ∑' n : ℤ, g n * (F2 (x - n) * F3 (x - n - 1)) = if IsInt x then 0 else g ⌊x⌋ := by
  have hfl := Int.floor_le x
  have hlt := Int.lt_floor_add_one x
  rw [tsum_eq_single ⌊x⌋]
  · have h3 : F3 (x - (⌊x⌋ : ℝ) - 1) = 1 := by
      unfold F3
      rw [ifPos (by linarith)]
    have h2 : F2 (x - (⌊x⌋ : ℝ)) = if IsInt x then 0 else 1 := by
      unfold F2
      by_cases hint : IsInt x
      · obtain ⟨k, hk⟩ := hint
        have hint' : IsInt x := ⟨k, hk⟩
        rw [ifPos hint', ← hk, Int.floor_intCast, sub_self, ifNeg (lt_irrefl 0)]
      · have hne : x ≠ (⌊x⌋ : ℝ) := fun h => hint ⟨⌊x⌋, h.symm⟩
        rw [ifNeg hint, ifPos (by rcases lt_or_gt_of_ne hne with h | h <;> linarith)]
    rw [h3, h2, mul_one]
    split_ifs <;> simp
  · intro n hn
    rcases lt_or_gt_of_ne hn with h | h
    · have h1 : ((n + 1 : ℤ) : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast h
      push_cast at h1
      have : F3 (x - n - 1) = 0 := by
        unfold F3
        rw [ifNeg (by linarith)]
      rw [this, mul_zero, mul_zero]
    · have h1 : ((⌊x⌋ + 1 : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
      push_cast at h1
      have : F2 (x - n) = 0 := by
        unfold F2
        rw [ifNeg (by linarith)]
      rw [this, zero_mul, mul_zero]

/-- **Notebook lines 5578–5586 (page 126, right; numbered 6 on the page).** "f(x) = [x] = x iff x ∈ Z; n where
n < x < n + 1 and n ∈ Z ∴ f(x) = x f̄_z(x) + Σ_{n=−∞}^{∞} n F₂(x − n) F₃(x − n − 1) where f̄_z(x) = 1, iff x ∈
Z; 0, otherwise = x \overline{Σ_{n=0}^{∞} F₂(|x| − n) F₃(|x| − n − 1)} + Σ_{n=−∞}^{∞} n F₂(x − n) F₃(x − n −
1) = x \overline{Σ_{n=−∞}^{∞} F₂(x − n) F₃(x − n − 1)} + Σ_{n=−∞}^{∞} n F₂(x − n) F₃(x − n − 1). Any of these
forms is valid."

*Faithfulness: FAITHFUL, DETAIL ADDED (the evaluation of the infinite sums).* -/
theorem floor_formula (x : ℝ) :
    (⌊x⌋ : ℝ) = x * (1 - fZ x) + ∑' n : ℤ, (n : ℝ) * (F2 (x - n) * F3 (x - n - 1)) ∧
    (⌊x⌋ : ℝ) = x * (1 - ∑' n : ℤ, F2 (x - n) * F3 (x - n - 1))
      + ∑' n : ℤ, (n : ℝ) * (F2 (x - n) * F3 (x - n - 1)) := by
  have h1 := sum_int_indicator x (fun n => (n : ℝ))
  have h2 := sum_int_indicator x (fun _ => 1)
  simp only [one_mul] at h2
  rw [h1, h2, fZ_eq]
  by_cases hint : IsInt x
  · simp only [ifPos hint]
    obtain ⟨k, rfl⟩ := hint
    simp
  · simp only [ifNeg hint]
    constructor <;> ring

/-- **Notebook lines 5587–5588 (page 126, right).** "Another useful and less ambiguous form is f(x) = x
f̄_z(x) + Σ_{n=0}^{∞} [n F₂(x) − (n+1) F₃(x)] [F₂(|x| − n) F₃(|x| − n − 1)]".

*Faithfulness: FAITHFUL, DETAIL ADDED (for negative `x` that is not whole, `[x] = −([|x|] + 1)`).* -/
theorem floor_formula_second (x : ℝ) :
    (⌊x⌋ : ℝ) = x * (1 - fZ x)
      + ∑' n : ℕ, ((n : ℝ) * F2 x - ((n : ℝ) + 1) * F3 x) * (F2 (|x| - n) * F3 (|x| - n - 1)) := by
  rw [sum_nat_indicator x (fun n => (n : ℝ) * F2 x - ((n : ℝ) + 1) * F3 x), fZ_eq]
  by_cases hint : IsInt x
  · simp only [ifPos hint]
    obtain ⟨k, rfl⟩ := hint
    simp
  · rw [ifNeg hint, ifNeg hint]
    unfold F2 F3
    have hx0 : x ≠ 0 := fun h => hint ⟨0, by rw [h]; simp⟩
    rcases lt_or_gt_of_ne hx0 with h | h
    · -- x < 0, not whole: [x] = −[−x] − 1
      have h2 : ¬ 0 < x := not_lt.mpr h.le
      rw [ifNeg h2, ifPos h, abs_of_neg h]
      have hfl : ⌊x⌋ = -(⌊-x⌋₊ : ℤ) - 1 := by
        rw [Int.floor_eq_iff]
        have h1 := Nat.floor_le (neg_nonneg.mpr h.le)
        have h3 := Nat.lt_floor_add_one (-x)
        have hne : -x ≠ (⌊-x⌋₊ : ℝ) := fun he => hint ⟨-(⌊-x⌋₊ : ℤ), by push_cast; linarith⟩
        push_cast
        constructor
        · linarith
        · rcases lt_or_gt_of_ne hne with h4 | h4 <;> linarith
      rw [hfl]
      push_cast
      ring
    · have h2 : ¬ x < 0 := not_lt.mpr h.le
      rw [ifPos h, ifNeg h2, abs_of_pos h]
      have hfl : (⌊x⌋ : ℝ) = (⌊x⌋₊ : ℝ) := by
        rw [← Int.natCast_floor_eq_floor h.le]
        norm_cast
      rw [hfl]
      ring

/-- **Notebook lines 5591–5592 (numbered 7 on the page).** "f(x, y) = x % y = x − [x/y] y". For whole
numbers.

*Faithfulness: FAITHFUL (it is the definition of the remainder).* -/
theorem mod_formula (x y : ℕ) : ((x % y : ℕ) : ℝ) = x - ⌊(x : ℝ) / y⌋ * y := by
  have h : ⌊(x : ℝ) / (y : ℝ)⌋ = ((x / y : ℕ) : ℤ) := by
    rw [Int.floor_div_natCast, Int.floor_natCast, Int.natCast_div]
  rw [h, Int.cast_natCast]
  have := Nat.div_add_mod x y
  have h2 : ((y * (x / y) + x % y : ℕ) : ℝ) = (x : ℝ) := by rw [this]
  rw [Nat.cast_add, Nat.cast_mul] at h2
  linarith

/-! ## Page 127: the prime test, the HCF, the test for rational numbers (lines 5598–5627) -/

/-- For whole numbers `x` and `n > 0`: `x/n` is a whole number exactly when `n` is a factor of `x`. -/
theorem isInt_div_iff (x n : ℕ) (hn : 0 < n) : IsInt ((x : ℝ) / n) ↔ n ∣ x := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨k, hk⟩
    have h1 : (k : ℝ) * n = x := by rw [hk]; field_simp
    have h2 : k * (n : ℤ) = (x : ℤ) := by exact_mod_cast h1
    have h3 : (n : ℤ) ∣ (x : ℤ) := Dvd.intro_left k h2
    exact_mod_cast h3
  · rintro ⟨c, rfl⟩
    exact ⟨c, by push_cast; field_simp⟩

/-- **Notebook line 5601 (page 127, left; the second item numbered 7).** "f(x) = 1, iff x is prime, x ∈ P; 0,
otherwise. f(x) = f̄_z(x) F̄₂(Σ_{n=2}^{[x−1]} f̄_z(x/n))": the number of `n` from 2 to `x − 1` with `x/n`
whole is counted, and `F̄₂` asks whether the count is `0`.

For a whole number `x ≥ 2` (for which `f̄_z(x) = 1`).

*Faithfulness: FAITHFUL, DETAIL ADDED (no reason is given on the page).* -/
theorem prime_indicator {x : ℕ} (hx : 2 ≤ x) :
    1 - F2 (∑ n ∈ Icc 2 (x - 1), (1 - fZ ((x : ℝ) / n))) = if x.Prime then 1 else 0 := by
  have hterm : ∀ n ∈ Icc 2 (x - 1), (1 - fZ ((x : ℝ) / n)) = if n ∣ x then 1 else 0 := by
    intro n hn
    have hn' := mem_Icc.mp hn
    rw [fZ_eq]
    by_cases hd : n ∣ x
    · rw [ifPos ((isInt_div_iff x n (by omega)).mpr hd), ifPos hd, sub_zero]
    · rw [ifNeg (fun h => hd ((isInt_div_iff x n (by omega)).mp h)), ifNeg hd, sub_self]
  rw [sum_congr rfl hterm, ← natCast_card_filter]
  unfold F2
  by_cases hp : x.Prime
  · rw [ifPos hp]
    have hempty : {n ∈ Icc 2 (x - 1) | n ∣ x} = ∅ := by
      rw [filter_eq_empty_iff]
      intro n hn hd
      have hn' := mem_Icc.mp hn
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
    rw [hempty]
    simp
  · rw [ifNeg hp]
    obtain ⟨m, hmd, hm1, hmx⟩ := Nat.exists_dvd_of_not_prime hx hp
    have hmem : m ∈ {n ∈ Icc 2 (x - 1) | n ∣ x} := by
      rw [mem_filter, mem_Icc]
      have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hmd (by omega)
      have hle := Nat.le_of_dvd (by omega) hmd
      exact ⟨⟨by omega, by omega⟩, hmd⟩
    have hpos : 0 < #{n ∈ Icc 2 (x - 1) | n ∣ x} := card_pos.mpr ⟨m, hmem⟩
    rw [ifPos (by exact_mod_cast hpos)]
    ring

/-- **The prime test at `x = 1`.** The sum is empty, so the formula gives `1`: it counts 1 as a prime.
(The notebook says "x ∈ P" and gives no range for `x`.) -/
theorem prime_indicator_at_one :
    1 - F2 (∑ n ∈ Icc (2 : ℕ) (1 - 1), (1 - fZ ((1 : ℝ) / (n : ℝ)))) = 1 ∧ ¬ Nat.Prime 1 := by
  refine ⟨?_, Nat.not_prime_one⟩
  simp [F2]

/-- **Notebook lines 5611–5613 and 5621 (page 127), the HCF.** "8. f(x, y) = HCF(x, y): f(x, y) = f(y, x % y),
y != 1; = 1, y == 1; = 0, x ∉ Z or y ∉ Z ∴ f(x, y) = (F̄₁(y − 1) f(y, x % y) + F₁(y − 1)) \overline{f_z(x)
f_z(y)}".

For whole numbers the HCF does satisfy this equation.

*Faithfulness: FAITHFUL for whole numbers (Euclid's rule, as the notebook writes it). The last factor is
written on the page with one bar over the product `f_z(x) f_z(y)`, which is `0` only when neither `x` nor `y`
is whole; "= 0, x ∉ Z or y ∉ Z" needs a bar over each factor. Not formalized for numbers that are not
whole.* -/
theorem hcf_rule (x y : ℕ) :
    (Nat.gcd x y : ℝ) = (1 - F1 ((y : ℝ) - 1)) * Nat.gcd y (x % y) + F1 ((y : ℝ) - 1) := by
  unfold F1
  by_cases hy : y = 1
  · subst hy
    simp
  · have hne : (y : ℝ) - 1 ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast hy
    rw [ifNeg hne, sub_zero, one_mul, add_zero, Nat.gcd_comm y (x % y), ← Nat.gcd_rec, Nat.gcd_comm]

/-- **The rule does not determine the HCF.** The function that is always `1` satisfies the same equation.
The recursion "f(x, y) = f(y, x % y), y != 1; = 1, y == 1" reaches `y == 1` only when `x` and `y` have no
common factor; otherwise it arrives at `y == 0`, where it has nothing to say (`(4, 2) → (2, 0)`). Euclid's
rule stops at `y == 0` with the value `x`. -/
theorem hcf_rule_not_determining (y : ℕ) :
    (1 : ℝ) = (1 - F1 ((y : ℝ) - 1)) * 1 + F1 ((y : ℝ) - 1) ∧ Nat.gcd 4 2 = 2 ∧ 4 % 2 = 0 := by
  refine ⟨by ring, by norm_num, by norm_num⟩

/-- **Euclid's rule with the right stopping place**, in the notebook's notation:
`f(x, y) = F̄₁(y) f(y, x % y) + F₁(y) x`. -/
theorem hcf_rule_corrected (x y : ℕ) :
    (Nat.gcd x y : ℝ) = (1 - F1 (y : ℝ)) * Nat.gcd y (x % y) + F1 (y : ℝ) * x := by
  unfold F1
  by_cases hy : y = 0
  · subst hy
    simp
  · have hne : (y : ℝ) ≠ 0 := by exact_mod_cast hy
    rw [ifNeg hne, sub_zero, one_mul, zero_mul, add_zero, Nat.gcd_comm y (x % y), ← Nat.gcd_rec,
      Nat.gcd_comm]

/-! ## "Chapter 15 contd." (lines 5683–5743) -/

/-- True for `x ≠ 0`; the page has `F̄₃` where this has `F₂` (`page_i_ii`, `page_iii`). -/
theorem F2_sub_F3 {x : ℝ} (hx : x ≠ 0) : F2 x - F3 x = |x| / x := by
  rw [(abs_formula x).2.2]
  field_simp

/-- **Not the notebook's statement:** the page has "F₃ + F̄₃ = 1" (`page_i_ii`), which is true everywhere. -/
theorem F2_add_F3 (x : ℝ) : F2 x + F3 x = 1 - F1 x ∧ F2 0 + F3 0 = 0 := by
  refine ⟨?_, by simp [F2, F3]⟩
  unfold F1 F2 F3
  rcases lt_trichotomy x 0 with h | h | h
  · have h1 : x ≠ 0 := h.ne
    have h2 : ¬ 0 < x := not_lt.mpr h.le
    simp [h, h1, h2]
  · subst h
    simp
  · have h1 : x ≠ 0 := h.ne'
    have h2 : ¬ x < 0 := not_lt.mpr h.le
    simp [h, h1, h2]

/-- **Notebook lines 5690–5694, (iv) and (v).** "∴ Subtracting (iii) from (ii), 2F₃ = 1 − lim_{y→x⁺} y/|y| ⟹
F₃ = lim_{y→x⁺} (|y| − y)/(2|y|) …(iv). Similarly, we can obtain F₂ = lim_{y→x⁺} (|y| + y)/(2|y|) …(v)". For
`x ≠ 0` the limits are the values. For every `x`, with the right-hand limit: `page_iv` (true) and `page_v`
(the limit is `F̄₃`, which is `F₂` except at 0).

*Faithfulness: FAITHFUL (for `x ≠ 0`).* -/
theorem F2_F3_through_abs {x : ℝ} (hx : x ≠ 0) :
    F3 x = (|x| - x) / (2 * |x|) ∧ F2 x = (|x| + x) / (2 * |x|) := by
  unfold F2 F3
  rcases lt_or_gt_of_ne hx with h | h
  · have h2 : ¬ 0 < x := not_lt.mpr h.le
    rw [ifPos h, ifNeg h2, abs_of_neg h]
    have : -x ≠ 0 := neg_ne_zero.mpr hx
    constructor <;> field_simp <;> ring
  · have h2 : ¬ x < 0 := not_lt.mpr h.le
    rw [ifNeg h2, ifPos h, abs_of_pos h]
    constructor <;> field_simp <;> ring

/-- **Notebook line 5689: "The R.H.L is chosen as a convention."** At `x = 0` the right-hand limit of
`(|y| + y)/(2|y|)` is `1`, and that of `(|y| − y)/(2|y|)` is `0`; the function of line 5513 has `F₂(0) = 0`. So
**formula (v) of line 5694 fails at `x = 0`**, and only there (`page_v`); (iv) holds there too. -/
theorem right_hand_limit_at_zero :
    Filter.Tendsto (fun y : ℝ => (|y| + y) / (2 * |y|)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      Filter.Tendsto (fun y : ℝ => (|y| - y) / (2 * |y|)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧ F2 0 = 0 := by
  refine ⟨?_, ?_, by simp [F2]⟩
  · refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : (0 : ℝ) < y := hy
    rw [abs_of_pos hy']
    field_simp
    ring
  · refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : (0 : ℝ) < y := hy
    rw [abs_of_pos hy']
    simp

/-- **Notebook lines 5685–5686, (i) and (ii), as the page has them.** "|x| = x(F̄₃ − F₃) …(i). Also,
F₃ + F̄₃ = 1 ..(ii)". (i) is the formula of item 4 of page 126.

*Faithfulness: FAITHFUL.* -/
theorem page_i_ii (x : ℝ) : |x| = x * ((1 - F3 x) - F3 x) ∧ F3 x + (1 - F3 x) = 1 :=
  ⟨(abs_formula x).1, by ring⟩

/-- **Notebook lines 5687–5688, (iii).** "From (i), F̄₃ − F₃ = |x|/x = lt_{y→x⁺} |y|/y = lt_{y→x⁺} y/|y| …(iii)". For
`x ≠ 0` the quotient is the value; at `x = 0`, where the quotient has no value, `F̄₃ − F₃ = 1`, and that is
the right-hand limit of `y/|y|` ("The R.H.L is chosen as a convention"). So (iii) holds for every `x`.

*Faithfulness: FAITHFUL.* -/
theorem page_iii :
    (∀ x : ℝ, x ≠ 0 → (1 - F3 x) - F3 x = |x| / x) ∧ (1 - F3 0) - F3 0 = 1 ∧
      Filter.Tendsto (fun y : ℝ => y / |y|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  refine ⟨fun x hx => ?_, by simp [F3], ?_⟩
  · rw [(abs_formula x).1]
    field_simp
  · refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : (0 : ℝ) < y := hy
    rw [abs_of_pos hy']
    field_simp

/-- **Notebook lines 5690–5692, (iv), for every `x`.** "∴ Subtracting (iii) from (ii), 2F₃ = 1 − lt_{y→x⁺} y/|y| ⟹
F₃ = lt_{y→x⁺} (|y| − y)/(2|y|) …(iv)": `F₃(x)` is the right-hand limit at every `x`, 0 included.

*Faithfulness: FAITHFUL.* -/
theorem page_iv (x : ℝ) :
    Filter.Tendsto (fun y : ℝ => (|y| - y) / (2 * |y|)) (nhdsWithin x (Set.Ioi x)) (nhds (F3 x)) := by
  unfold F3
  by_cases h : x < 0
  · rw [ifPos h]
    refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y hy
    have hy' : y < 0 := hy
    have hne : y ≠ 0 := hy'.ne
    rw [abs_of_neg hy']
    field_simp
    ring
  · rw [ifNeg h]
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : (0 : ℝ) < y := lt_of_le_of_lt (not_lt.mp h) hy
    rw [abs_of_pos hy']
    simp

/-- **Notebook lines 5693–5694, (v), corrected.** "Similarly, we can obtain F₂ = lt_{y→x⁺} (|y| + y)/(2|y|) …(v)".
Adding (ii) and (iii) gives `F̄₃`, not `F₂`: the right-hand limit at `x` is `F̄₃(x) = F₁(x) + F₂(x)`. So (v) holds
for `x ≠ 0` and fails at `x = 0`, where the limit is 1 and `F₂(0) = 0`.

*Faithfulness: CORRECTED.* -/
theorem page_v (x : ℝ) :
    Filter.Tendsto (fun y : ℝ => (|y| + y) / (2 * |y|)) (nhdsWithin x (Set.Ioi x)) (nhds (1 - F3 x)) ∧
      1 - F3 x = F1 x + F2 x ∧ (1 - F3 (0 : ℝ) = 1 ∧ F2 (0 : ℝ) = 0) := by
  refine ⟨?_, ?_, by simp [F3], by simp [F2]⟩
  · unfold F3
    by_cases h : x < 0
    · rw [ifPos h, sub_self]
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y hy
      have hy' : y < 0 := hy
      rw [abs_of_neg hy']
      simp
    · rw [ifNeg h, sub_zero]
      refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : (0 : ℝ) < y := lt_of_le_of_lt (not_lt.mp h) hy
      rw [abs_of_pos hy']
      field_simp
      ring
  · unfold F1 F2 F3
    rcases lt_trichotomy x 0 with h | h | h
    · have h1 : x ≠ 0 := h.ne
      have h2 : ¬ 0 < x := not_lt.mpr h.le
      simp [h, h1, h2]
    · subst h
      simp
    · have h1 : x ≠ 0 := h.ne'
      have h2 : ¬ x < 0 := not_lt.mpr h.le
      simp [h, h1, h2]

/-- **Notebook lines 5731–5732.** "F₂(z) = (1 + e^{−jθ})/2 = cos(θ/2) e^{−jθ/2}, if z != 0;
F₃(z) = (1 − e^{−jθ})/2 = sin(θ/2) e^{j(π−θ)/2}, if z != 0".

*Faithfulness: FAITHFUL, DETAIL ADDED (the two identities are stated on the page without working).* -/
theorem complex_forms (θ : ℝ) :
    (1 + Complex.exp (-(θ : ℂ) * Complex.I)) / 2
        = Complex.cos (θ / 2) * Complex.exp (-((θ : ℂ) / 2) * Complex.I) ∧
      (1 - Complex.exp (-(θ : ℂ) * Complex.I)) / 2
        = Complex.sin (θ / 2) * Complex.exp (((Real.pi : ℂ) - θ) / 2 * Complex.I) := by
  have e1 : Complex.exp (-(θ : ℂ) * Complex.I)
      = Complex.exp (-((θ : ℂ) / 2) * Complex.I) * Complex.exp (-((θ : ℂ) / 2) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have e2 : Complex.exp ((θ : ℂ) / 2 * Complex.I) * Complex.exp (-((θ : ℂ) / 2) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  have e3 : Complex.exp (((Real.pi : ℂ) - θ) / 2 * Complex.I)
      = Complex.I * Complex.exp (-((θ : ℂ) / 2) * Complex.I) := by
    have : ((Real.pi : ℂ) - θ) / 2 * Complex.I = (Real.pi : ℂ) / 2 * Complex.I + -((θ : ℂ) / 2) * Complex.I := by
      ring
    rw [this, Complex.exp_add]
    congr 1
    rw [Complex.exp_mul_I]
    simp
  constructor
  · rw [Complex.cos, e1]
    linear_combination (-(1 / 2 : ℂ)) * e2
  · rw [Complex.sin, e1, e3]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-(1 / 2 : ℂ)) * e2
      + (Complex.exp ((θ : ℂ) / 2 * Complex.I) * Complex.exp (-((θ : ℂ) / 2) * Complex.I) / 2
        - Complex.exp (-((θ : ℂ) / 2) * Complex.I) * Complex.exp (-((θ : ℂ) / 2) * Complex.I) / 2) * hI

/-- **Notebook lines 5705–5707, (vi) and (vii).** "F₂(z) = |(|z| + z̄)/(2|z|)| = |(r + re^{−jθ})/(2r)| = |(1 +
e^{−jθ})/2|; F₂(z) = Cos θ/2 …(vi). And, F₃(z) = |(|z| − z̄)/(2|z|)| = |Sin θ/2| …(vii)". (On the page the
definitions of line 5702 have absolute values round the two limits, the letter is `j`, and in (vi) the bars of
an absolute value are scribbled out: see `principal_argument`.)

*Faithfulness: FAITHFUL, DETAIL ADDED (through `complex_forms`).* -/
theorem complex_moduli (θ : ℝ) :
    ‖(1 + Complex.exp (-(θ : ℂ) * Complex.I)) / 2‖ = |Real.cos (θ / 2)| ∧
      ‖(1 - Complex.exp (-(θ : ℂ) * Complex.I)) / 2‖ = |Real.sin (θ / 2)| := by
  obtain ⟨h1, h2⟩ := complex_forms θ
  have n1 : ‖Complex.exp (-((θ : ℂ) / 2) * Complex.I)‖ = 1 := by
    have : -((θ : ℂ) / 2) * Complex.I = ((-(θ / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have n2 : ‖Complex.exp (((Real.pi : ℂ) - θ) / 2 * Complex.I)‖ = 1 := by
    have : ((Real.pi : ℂ) - θ) / 2 * Complex.I = (((Real.pi - θ) / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have c1 : Complex.cos ((θ : ℂ) / 2) = ((Real.cos (θ / 2) : ℝ) : ℂ) := by push_cast; rfl
  have c2 : Complex.sin ((θ : ℂ) / 2) = ((Real.sin (θ / 2) : ℝ) : ℂ) := by push_cast; rfl
  constructor
  · rw [h1, norm_mul, n1, mul_one, c1, Complex.norm_real, Real.norm_eq_abs]
  · rw [h2, norm_mul, n2, mul_one, c2, Complex.norm_real, Real.norm_eq_abs]

/-- **Why the page can write "Cos θ/2" without bars, and "Sin |θ/2|"** (line 5706; the definitions of lines
5724–5727): for the principal argument, `−π < θ ≤ π`, `cos(θ/2) ≥ 0`, and `|sin(θ/2)| = sin|θ/2|`. Not stated on
the page. -/
theorem principal_argument {θ : ℝ} (h1 : -Real.pi < θ) (h2 : θ ≤ Real.pi) :
    |Real.cos (θ / 2)| = Real.cos (θ / 2) ∧ |Real.sin (θ / 2)| = Real.sin |θ / 2| := by
  constructor
  · exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
  · rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ θ / 2)]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    · rw [abs_of_nonpos (by linarith : θ / 2 ≤ 0), Real.sin_neg]
      exact abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))

/-- **The reduction to `θ`** (line 5705): for `z = re^{iθ}`, `r > 0`, `(|z| + z̄)/(2|z|) = (1 + e^{−iθ})/2` and
`(|z| − z̄)/(2|z|) = (1 − e^{−iθ})/2`. -/
theorem complex_reduction {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ((r : ℂ) + (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) / (2 * (r : ℂ))
        = (1 + Complex.exp (-(θ : ℂ) * Complex.I)) / 2 ∧
      ((r : ℂ) - (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) / (2 * (r : ℂ))
        = (1 - Complex.exp (-(θ : ℂ) * Complex.I)) / 2 := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  constructor <;> field_simp

/-- **The complex forms agree with the real functions on the real axis**: `θ = 0` (positive numbers) gives
`F₂ = 1`, `F₃ = 0`; `θ = π` (negative numbers) gives `F₂ = 0`, `F₃ = 1`. Not stated on the page; a check. -/
theorem complex_extends_real :
    |Real.cos (0 / 2)| = 1 ∧ |Real.sin (0 / 2)| = 0 ∧ |Real.cos (Real.pi / 2)| = 0 ∧
      |Real.sin (Real.pi / 2)| = 1 := by
  simp

/-- **Notebook lines 5709–5711 and 5722.** "Thus, we can see that for complex numbers, these functions give
values in the range [0, 1] … F₁(z) = (1 − F₂(z))(1 − F₃(z)) = (1 − Cos θ/2)(1 − Sin |θ/2|)", and (the next
page) "Note that F₁(z) in this form can never reach 1": the product is less than 1. Also: at `θ = π/2` the
product is `(1 − 1/√2)²`, not `0`, so it is not the function that is 1 at 0 and 0 elsewhere. (The page's own
"is not valid", lines 5738–5740, is said of the complex-valued forms: `G1_product_not_valid`.)

*Faithfulness: FAITHFUL, DETAIL ADDED (an instance, and the bound).* -/
theorem F1_product_not_valid :
    (1 - |Real.cos (Real.pi / 2 / 2)|) * (1 - |Real.sin (Real.pi / 2 / 2)|) ≠ 0 ∧
      ∀ θ : ℝ, (1 - |Real.cos (θ / 2)|) * (1 - |Real.sin (θ / 2)|) < 1 := by
  constructor
  · rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have h2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [abs_of_pos (by positivity)]
    have : 0 < 1 - Real.sqrt 2 / 2 := by linarith
    positivity
  · intro θ
    have hc := abs_nonneg (Real.cos (θ / 2))
    have hs := abs_nonneg (Real.sin (θ / 2))
    have hc1 := Real.abs_cos_le_one (θ / 2)
    have hs1 := Real.abs_sin_le_one (θ / 2)
    have hsq := Real.sin_sq_add_cos_sq (θ / 2)
    have h1 : 0 < |Real.cos (θ / 2)| + |Real.sin (θ / 2)| := by
      by_contra hneg
      have hc0 : Real.cos (θ / 2) = 0 := abs_eq_zero.mp (by linarith)
      have hs0 : Real.sin (θ / 2) = 0 := abs_eq_zero.mp (by linarith)
      rw [hc0, hs0] at hsq
      norm_num at hsq
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hs1), mul_nonneg hs (sub_nonneg.mpr hc1)]

/-- **For the real-valued forms of the square bracket the two cyclic expressions would fail.** With
`F₁(z) = 0` for `z ≠ 0` they would say `|cos θ/2| = 1 − |sin θ/2|`, which fails at `θ = π/2` (`1/√2` against
`1 − 1/√2`).

**This is not the notebook's statement.** On the page the statement follows "The things in the square bracket
needs to be changed a little", and is made of the complex-valued forms, for which it is true:
`other_cyclic_valid`. -/
theorem other_cyclic_false :
    |Real.cos (Real.pi / 2 / 2)| ≠ (1 - 0) * (1 - |Real.sin (Real.pi / 2 / 2)|) := by
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [abs_of_pos (by positivity)]
  intro h
  have : Real.sqrt 2 = 1 := by linarith
  rw [this] at h2 hpos
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [this] at hsq
  norm_num at hsq

/-! ## The right-hand page of page 130 (lines 5738–5743), read after the left-hand page -/

/-- **Notebook lines 5731–5733**, as a function of `z`: "F₂(z) = (1 + e^{−jθ})/2 …, if z != 0 … and F₂(z) =
F₃(z) = 0, if z == 0", `θ` being the argument of `z`. -/
noncomputable def G2 (z : ℂ) : ℂ :=
  if z = 0 then 0 else (1 + Complex.exp (-(Complex.arg z : ℂ) * Complex.I)) / 2

/-- **Notebook lines 5732–5733**: "F₃(z) = (1 − e^{−jθ})/2 …, if z != 0", and 0 at 0. -/
noncomputable def G3 (z : ℂ) : ℂ :=
  if z = 0 then 0 else (1 - Complex.exp (-(Complex.arg z : ℂ) * Complex.I)) / 2

/-- **Notebook lines 5738–5739.** "But F₁(z) = 1, if z == 0; 0, if z != 0". -/
noncomputable def G1 (z : ℂ) : ℂ := if z = 0 then 1 else 0

/-- **Notebook lines 5741–5743 (page 130, right).** "But the other true cyclic expressions are valid ∴ F₂(z) =
F̄₁(z)·F̄₃(z); F₃(z) = F̄₁(z)·F̄₂(z)": for the complex-valued `F₂`, `F₃` of the left-hand page, and every `z`.
For `z ≠ 0`, `F₂ + F₃ = 1` and `F̄₁ = 1`; at `z = 0` both sides are 0.

*Faithfulness: FAITHFUL, DETAIL ADDED (no reason is given on the page).* -/
theorem other_cyclic_valid (z : ℂ) :
    G2 z = (1 - G1 z) * (1 - G3 z) ∧ G3 z = (1 - G1 z) * (1 - G2 z) := by
  unfold G1 G2 G3
  by_cases h : z = 0
  · simp [h]
  · simp only [ifNeg h]
    constructor <;> ring

/-- **Notebook line 5740 (page 130, right).** "Thus, F₁(z) = F̄₂(z)·F̄₃(z) is not valid" (the page writes the sign
of equality with a stroke through it): at `z = i` (`θ = π/2`) the right-hand side is `1/2`, and `F₁(i) = 0`.

*Faithfulness: FAITHFUL, DETAIL ADDED (an instance).* -/
theorem G1_product_not_valid : G1 Complex.I ≠ (1 - G2 Complex.I) * (1 - G3 Complex.I) := by
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have e : Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I]
    simp
  have he : Complex.exp (-(Complex.arg Complex.I : ℂ) * Complex.I) = -Complex.I := by
    rw [Complex.arg_I]
    have : -((Real.pi / 2 : ℝ) : ℂ) * Complex.I = -((Real.pi : ℂ) / 2 * Complex.I) := by
      push_cast
      ring
    rw [this, Complex.exp_neg, e, Complex.inv_I]
  unfold G1 G2 G3
  rw [ifNeg hI, ifNeg hI, ifNeg hI, he]
  intro h
  have h2 : ((1 : ℂ) - (1 + -Complex.I) / 2) * (1 - (1 - -Complex.I) / 2) = 1 / 2 := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-(1 / 4 : ℂ)) * hI2
  rw [h2] at h
  norm_num at h

end Rediscovery.V3.Boolean4869
