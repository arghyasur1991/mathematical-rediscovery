import Mathlib
import Rediscovery.Volume2.L0843_PartitionFunction

/-!
# Volume 3, lines 5299–5312 and 5366–5428: "Chapter-11 Contd.", the partition numbers `ⁿf_i` and the `E` operator

Notebook: `diary/volume_3/advanced_mathematics.md` lines 5299–5312 ("Chapter - 11 Contd.") and lines 5366–5428
("Ch-11 Contd. The E operator").

## What the passage does

Chapter 11 (line 3703) is about the partition function `P(n)` and the numbers `ⁿf_i`, the number of ways of
writing `n` as a sum with greatest part `i` (equally: with `i` parts).

* Lines 5299–5312 revise the closed formula for `P(m)` of line 3912, which the notebook itself had found to
  fail because the roots of `(1−x)(1−x²)…(1−xⁿ) = 0` are repeated: a root `k` repeated `φ` times is now given
  a polynomial coefficient `b₁ + b₂m + … + b_φ m^{φ−1}`. That is the classical rule for repeated roots. It
  is not formalized in general; its smallest case, `n = 2`, is checked (`modified_formula_n_two`).
* The **`E` operator**, `E f(x) = f(x+1)`, and "partial E operators" `E_x`, `E_y` for functions of several
  variables (`E`, `En`, `Ei`). Classical: the shift operator of the calculus of finite differences (Boole).
* The two recurrences of `ⁿf_i` are written with `E_n` and `E_i`, `E_i` is "solved for" from the second and
  put into the first, giving `φ(E_n) F(n, i) = 0` with
  `φ(x) = x^{i²−i+1} − Σ_{j=1}^{i} x^{(i−1)(j−1)} (x^i − 1)^{i−j}`.
  For `i = 2`, `φ(x) = x³ − x² − x + 1 = (x−1)²(x+1)`, and the notebook gets `ⁿf₂ = ¼((−1)ⁿ − 1) + n/2`, which is
  right (`f_two_closed_form`: it is `[n/2]`). **The general step is not valid** (an operator is divided by
  another, and the `i` in the exponents is treated as fixed while `E_i` changes it), and **the general
  formula is false**: for `i = 3` the operator `φ(E_n)` does not annihilate `ⁿf₃` (`phi_three_fails`). The
  page's further simplification of `φ` is a correct identity (`phi_simplified`).

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `ⁿf_i`, `F(n, i)` | partitions of `n` with greatest part `i` | `f n i` (`Rediscovery.V2.Partitions`) |
| `P(n)` | the partition function | `P n` (same file) |
| `E f(x) = f(x+1)` | shift | `E f` |
| `E_n`, `E_i` | partial shifts | `En F`, `Ei F` |
| `φ(x)` | the polynomial of line 5396 | `phi i x` (the notebook's `j − 1` is the index `j` here) |
-/

namespace Rediscovery.V3.PartitionOps4707

open Finset
open Rediscovery.V2.Partitions

/-! ## The `E` operator (lines 5368–5377; page 121, right) -/

/-- **Notebook lines 5369–5370.** "E operator when operated on a function f(x) gives f(x+1) ∴ E f(x) = f(x+1)". -/
def E {α : Type*} (f : ℕ → α) : ℕ → α := fun x => f (x + 1)

/-- **Notebook line 5370.** "∴ Eⁿ f(x) = f(x+n)".

*Faithfulness: FAITHFUL, DETAIL ADDED (induction).* -/
theorem E_iterate {α : Type*} (f : ℕ → α) (n x : ℕ) : (E^[n] f) x = f (x + n) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [E]
    congr 1

/-- **Notebook lines 5371–5373.** "For a recurrence relation y_{n+2} = a y_{n+1} + b y_n we may write
(E² − aE − b) y_n = 0".

*Faithfulness: FAITHFUL.* -/
theorem recurrence_as_operator {R : Type*} [CommRing R] (a b : R) (y : ℕ → R) :
    (∀ n, y (n + 2) = a * y (n + 1) + b * y n) ↔ ∀ n, (E^[2] y) n - a * (E y) n - b * y n = 0 := by
  constructor
  · intro h n
    rw [E_iterate, E, h n]
    ring
  · intro h n
    have := h n
    rw [E_iterate, E] at this
    linear_combination this

/-- **Notebook lines 5374–5377.** "If f is a function of two or more variables x, y, z, t… then
E_x f(x, y, …) = f(x+1, y, …), E_y f(x, y, …) = f(x, y+1, …) and so on. E_x, E_y, … are called partial E
operators." Here for `F(n, i)`. -/
def En {α : Type*} (F : ℕ → ℕ → α) : ℕ → ℕ → α := fun n i => F (n + 1) i

/-- The partial operator `E_i`. -/
def Ei {α : Type*} (F : ℕ → ℕ → α) : ℕ → ℕ → α := fun n i => F n (i + 1)

theorem En_iterate {α : Type*} (F : ℕ → ℕ → α) (k n i : ℕ) : (En^[k] F) n i = F (n + k) i := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [En]
    congr 1

theorem Ei_iterate {α : Type*} (F : ℕ → ℕ → α) (k n i : ℕ) : (Ei^[k] F) n i = F n (i + k) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [Ei]
    congr 1

/-- The partial operators commute. (Used silently on the page.) -/
theorem En_Ei_comm {α : Type*} (F : ℕ → ℕ → α) : En (Ei F) = Ei (En F) := rfl

/-! ## The two recurrences and their operator forms (lines 5378–5386; page 122) -/

/-- **Notebook line 5382, the first recurrence.** "ⁿf_i = Σ_{j=1}^{i} ^{n−i}f_j" (Theorem 1 of line 3752).

*Faithfulness: restatement (Volume 2, `theorem_1`; proved there and again at line 3752).* -/
theorem first_recurrence {n i : ℕ} (hi : 0 < i) (hin : i < n) : f n i = ∑ j ∈ Icc 1 i, f (n - i) j :=
  theorem_1 hi hin

/-- **Notebook line 5383, the second recurrence.** "ⁿf_i = ^{n−1}f_{i−1} + ^{n−i}f_i" (line 3794).

*Faithfulness: FAITHFUL (the notebook's derivation at lines 3792–3794: the first recurrence for `(n, i)` and
for `(n−1, i−1)`, subtracted).* -/
theorem second_recurrence {n i : ℕ} (hi : 2 ≤ i) (hin : i < n) :
    f n i = f (n - 1) (i - 1) + f (n - i) i := by
  rw [theorem_1 (by omega) hin, theorem_1 (m := i - 1) (n := n - 1) (by omega) (by omega),
    show n - 1 - (i - 1) = n - i by omega]
  have : Icc 1 i = insert i (Icc 1 (i - 1)) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  rw [this, sum_insert (by simp; omega), add_comm]

/-- **Notebook lines 5384–5386.** "If we write ⁿf_i = F(n, i), then in terms of E operator, we can write
1. E_n^i E_i^{i−1} F(n−i, 1) = (Σ_{j=1}^{i} E_i^{j−1}) F(n−i, 1); 2. (E_n^i E_i) F(n−i, i−1) = (E_n^{i−1} +
   E_i) F(n−i, i−1)": each side, written out, is a term of one of the two recurrences.

*Faithfulness: FAITHFUL (what the operator expressions mean).* -/
theorem operator_forms {α : Type*} (F : ℕ → ℕ → α) {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    (En^[i] (Ei^[i - 1] F)) (n - i) 1 = F n i ∧
    (∀ j, 1 ≤ j → (Ei^[j - 1] F) (n - i) 1 = F (n - i) j) ∧
    (En^[i] (Ei F)) (n - i) (i - 1) = F n i ∧
    (En^[i - 1] F) (n - i) (i - 1) = F (n - 1) (i - 1) ∧
    (Ei F) (n - i) (i - 1) = F (n - i) i := by
  refine ⟨?_, fun j hj => ?_, ?_, ?_, ?_⟩
  · rw [En_iterate, Ei_iterate, Nat.sub_add_cancel hin, show 1 + (i - 1) = i by omega]
  · rw [Ei_iterate, show 1 + (j - 1) = j by omega]
  · rw [En_iterate, Ei, Nat.sub_add_cancel hin, Nat.sub_add_cancel hi]
  · rw [En_iterate, show n - i + (i - 1) = n - 1 by omega]
  · rw [Ei, Nat.sub_add_cancel hi]

/-! ## The polynomial `φ` (lines 5388–5396, 5425–5426) -/

/-- **Notebook lines 5391–5396.** "3. E_n^{i²−i+1} − Σ_{j=1}^{i} E_n^{(i−1)(j−1)} (E_n^i − 1)^{i−j} = 0 … or
φ(E_n) = 0 where φ(x) is the polynomial x^{i²−i+1} − Σ_{j=1}^{i} x^{(i−1)(j−1)} (x^i − 1)^{i−j}". -/
def phi {R : Type*} [CommRing R] (i : ℕ) (x : R) : R :=
  x ^ (i ^ 2 - i + 1) - ∑ j ∈ range i, x ^ ((i - 1) * j) * (x ^ i - 1) ^ (i - 1 - j)

/-- **Notebook lines 5410–5411.** "For eg., if i = 2, φ(x) = x³ − x² − x + 1 ∴ (E_n − 1)²(E_n + 1) = 0".

*Faithfulness: FAITHFUL.* -/
theorem phi_two {R : Type*} [CommRing R] (x : R) :
    phi 2 x = x ^ 3 - x ^ 2 - x + 1 ∧ phi 2 x = (x - 1) ^ 2 * (x + 1) := by
  have h : phi 2 x = x ^ 3 - x ^ 2 - x + 1 := by
    simp only [phi, sum_range_succ, range_zero, sum_empty]
    norm_num
    ring
  exact ⟨h, by rw [h]; ring⟩

/-- **Notebook lines 5425–5426 (page 123, left).** "φ(x) = 0 can be further simplified to
(x^i − 1)(x^{i(i−1)}(x − 1) − (x^i − 1)^{i−1}) / (x^i − x^{i−1} − 1) = 0". Written without the division.

*Faithfulness: FAITHFUL, DETAIL ADDED (the page gives the result; the step is the sum of a geometric
progression with ratio `x^{i−1}/(x^i − 1)`).* -/
theorem phi_simplified {R : Type*} [CommRing R] {i : ℕ} (hi : 1 ≤ i) (x : R) :
    phi i x * (x ^ i - x ^ (i - 1) - 1)
      = (x ^ i - 1) * (x ^ (i * (i - 1)) * (x - 1) - (x ^ i - 1) ^ (i - 1)) := by
  have hg := geom_sum₂_mul (x ^ (i - 1)) (x ^ i - 1) i
  have hsum : ∑ j ∈ range i, x ^ ((i - 1) * j) * (x ^ i - 1) ^ (i - 1 - j)
      = ∑ j ∈ range i, (x ^ (i - 1)) ^ j * (x ^ i - 1) ^ (i - 1 - j) :=
    sum_congr rfl fun j _ => by rw [pow_mul]
  have he : i ^ 2 - i + 1 = i * (i - 1) + 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have : (k + 1) ^ 2 = (k + 1) * k + (k + 1) := by ring
    rw [this]
    simp
  have hpow : (x ^ (i - 1)) ^ i = x ^ (i * (i - 1)) := by rw [← pow_mul, mul_comm]
  have hi' : (x ^ i - 1) ^ i = (x ^ i - 1) ^ (i - 1) * (x ^ i - 1) := by
    rw [← pow_succ, Nat.sub_add_cancel hi]
  have hx : x ^ i = x ^ (i - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel hi]
  unfold phi
  rw [hsum, he, pow_succ]
  rw [hpow, hi'] at hg
  generalize ∑ j ∈ range i, (x ^ (i - 1)) ^ j * (x ^ i - 1) ^ (i - 1 - j) = G at *
  generalize x ^ (i * (i - 1)) = Y at *
  generalize (x ^ i - 1) ^ (i - 1) = Z at *
  rw [hx] at hg ⊢
  generalize x ^ (i - 1) = W at *
  linear_combination hg

/-! ## `i = 2` (lines 5410–5423; pages 122, 123) -/

/-- **Notebook lines 5407–5413.** "If there are p equal solutions f_q(i) then F(n, i) = (C₁ + nC₂ + … +
n^{p−1}C_p) f_q(i)^{n−i} … ∴ F(n, 2) = (C₁ + nC₂) 1^{n−2} + C₃ (−1)^{n−2} = C₁ + nC₂ + (−1)ⁿ C₃": every
sequence of this form is annihilated by `(E_n − 1)²(E_n + 1) = E_n³ − E_n² − E_n + 1`.

Classical: the rule for repeated roots of the characteristic equation.

*Faithfulness: FAITHFUL for `i = 2`; the general rule is stated on the page and not formalized.* -/
theorem general_solution_two (C₁ C₂ C₃ : ℚ) (n : ℕ) :
    (C₁ + (n + 3 : ℕ) * C₂ + (-1) ^ (n + 3) * C₃) - (C₁ + (n + 2 : ℕ) * C₂ + (-1) ^ (n + 2) * C₃)
      - (C₁ + (n + 1 : ℕ) * C₂ + (-1) ^ (n + 1) * C₃) + (C₁ + (n : ℕ) * C₂ + (-1) ^ n * C₃) = 0 := by
  push_cast
  ring

/-- The numbers `ⁿf₂` do satisfy `φ(E_n) F(n, 2) = 0`, that is, `F(n+3) − F(n+2) − F(n+1) + F(n) = 0`. -/
theorem f_two_annihilated (n : ℕ) : f (n + 3) 2 + f n 2 = f (n + 2) 2 + f (n + 1) 2 := by
  simp only [f_two]
  omega

/-- **Notebook lines 5414–5421.** "Now, F(2,2) = 1, F(3,2) = 1, F(4,2) = 2; 1 = C₁ + 2C₂ + C₃ …(1);
1 = C₁ + 3C₂ − C₃ …(2); 2 = C₁ + 4C₂ + C₃ …(3). Solving (1), (2), (3), we get C₁ = −1/4, C₃ = 1/4, C₂ = 1/2."

*Faithfulness: FAITHFUL.* -/
theorem constants {C₁ C₂ C₃ : ℚ} (h1 : 1 = C₁ + 2 * C₂ + C₃) (h2 : 1 = C₁ + 3 * C₂ - C₃)
    (h3 : 2 = C₁ + 4 * C₂ + C₃) : C₁ = -1 / 4 ∧ C₂ = 1 / 2 ∧ C₃ = 1 / 4 := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The three values used: `²f₂ = 1`, `³f₂ = 1`, `⁴f₂ = 2`. -/
theorem f_two_values : f 2 2 = 1 ∧ f 3 2 = 1 ∧ f 4 2 = 2 := by
  simp [f_two]

/-- **Notebook line 5423 (page 123, left).** "∴ ⁿf₂ = ¼((−1)ⁿ − 1) + n/2". It is `[n/2]`.

*Faithfulness: FAITHFUL (the formula is right; here it is checked against `ⁿf₂ = [n/2]`, proved in Volume 2
from the first recurrence).* -/
theorem f_two_closed_form (n : ℕ) : (f n 2 : ℚ) = 1 / 4 * ((-1) ^ n - 1) + n / 2 := by
  rw [f_two]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, pow_mul]
    push_cast
    norm_num
  · rw [show (2 * k + 1) / 2 = k by omega, pow_succ, pow_mul]
    push_cast
    norm_num
    ring

/-! ## `i = 3`: the general formula fails -/

/-- For `i = 3`, `φ(x) = x⁷ − x⁶ − x⁵ − x⁴ + 2x³ + x² − 1`. -/
theorem phi_three {R : Type*} [CommRing R] (x : R) :
    phi 3 x = x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 + 2 * x ^ 3 + x ^ 2 - 1 := by
  simp only [phi, sum_range_succ, range_zero, sum_empty]
  norm_num
  ring

/-- **Notebook lines 5388–5396, the general claim `φ(E_n) F(n, i) = 0`, is false for `i = 3`.** With
`ⁿf₃ = 0, 0, 1, 1, 2, 3, 4, 5` for `n = 1, …, 8`:
`⁸f₃ − ⁷f₃ − ⁶f₃ − ⁵f₃ + 2·⁴f₃ + ³f₃ − ¹f₃ = 5 − 4 − 3 − 2 + 2 + 1 − 0 = −1`, not `0`.

(The numbers `ⁿf₃` are annihilated by `(E−1)(E²−1)(E³−1)`, of degree 6, which does not divide `φ`.) -/
theorem phi_three_fails :
    (f 8 3 : ℤ) - f 7 3 - f 6 3 - f 5 3 + 2 * f 4 3 + f 3 3 - f 1 3 = -1 := by
  have h : f 8 3 = 5 ∧ f 7 3 = 4 ∧ f 6 3 = 3 ∧ f 5 3 = 2 ∧ f 4 3 = 1 ∧ f 3 3 = 1 ∧ f 1 3 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [f_three] <;> decide
  obtain ⟨h8, h7, h6, h5, h4, h3, h1⟩ := h
  rw [h8, h7, h6, h5, h4, h3, h1]
  norm_num

/-! ## The modified formula for `P(m)` (lines 5299–5312), in its smallest case -/

/-- **Notebook lines 5299–5312, the case `n = 2`.** "Last part in the previous section need to be modified
like this: If m ≤ n, P(m) is given by P(m) = T(m + n(n+1)/2) …" with `T` now a sum of terms
`(b + b′m + …)k^m`, one for each distinct root `k` of `(1−x)(1−x²)…(1−xⁿ) = 0`, and
`T₁ = T₂ = … = T_{n(n+1)/2 − 1} = 0`, `T_{n(n+1)/2} = 1`.

For `n = 2`: the roots are `1` (twice) and `−1`; `T_k = (−3/4 + k/2)·1^k − ¼(−1)^k = [(k−1)/2]`; `T₁ = T₂ = 0`,
`T₃ = 1`; and `P(m) = T(m + 3)` for `m = 0, 1, 2`.

*Faithfulness: a check of the corrected formula in one case. The general statement is the classical
theory of linear recurrences with repeated roots and is not formalized.* -/
theorem modified_formula_n_two :
    (∀ k : ℕ, 1 ≤ k → (((k - 1) / 2 : ℕ) : ℚ) = (-3 / 4 + k / 2) * 1 ^ k + -1 / 4 * (-1) ^ k) ∧
      (∀ k : ℕ, 4 ≤ k → (k - 1) / 2 + (k - 4) / 2 = (k - 2) / 2 + (k - 3) / 2) ∧
      (P 0 = (0 + 3 - 1) / 2 ∧ P 1 = (1 + 3 - 1) / 2 ∧ P 2 = (2 + 3 - 1) / 2) := by
  refine ⟨fun k hk => ?_, fun k hk => by omega, ?_⟩
  · rcases Nat.even_or_odd' k with ⟨c, rfl | rfl⟩
    · obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
      have h1 : (-1 : ℚ) ^ (2 * (d + 1)) = 1 := Even.neg_one_pow (by simp)
      rw [show (2 * (d + 1) - 1) / 2 = d by omega, h1, one_pow]
      push_cast
      ring
    · have h1 : (-1 : ℚ) ^ (2 * c + 1) = -1 := Odd.neg_one_pow (by simp)
      rw [show (2 * c + 1 - 1) / 2 = c by omega, h1, one_pow]
      push_cast
      ring
  · exact ⟨P_zero, P_small.1, P_small.2.1⟩

end Rediscovery.V3.PartitionOps4707
