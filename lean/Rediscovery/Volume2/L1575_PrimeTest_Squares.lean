import Mathlib
import Rediscovery.Volume1.Ch6_Sec9_Sums
import Rediscovery.Volume1.Ch6_Sec10_GoldenRatio
import Rediscovery.Volume1.Ch6_Sec11_FibonacciTest

/-!
# Volume 2, lines 1905–1960: the last digit of `P`, a product formula, the sum of squares, the Fibonacci test

Notebook: `diary/volume_2/raw_research_notebook.md` lines 1905–1960.

**Line 1907 is struck out on the page**: the notebook withdrew the formula. Lines 1919–1932 and the
alternative proof are right on the page; the Theorem on the last digit is boxed and reads `ᴾR₁₀ = ±1`.

Four separate items:

* line 1905, a "Theorem" stated without proof: which of `F_{P−1}`, `F_{P+1}` the prime `P` divides is decided
  by the last digit of `P`. Volume 1 §6.10 has the same law in terms of the n-function of 5; the statement in
  terms of `P R_10` is only here;
* line 1907, a product formula (Volume 1 §6.7, the first "law of means");
* lines 1908–1934, `F_1² + … + F_k² = F_k F_{k+1}` with two proofs (Volume 1 §6.9.2, in the other order);
* lines 1936–1960, the converse of the Fibonacci test (Volume 1 §6.11).

| Notebook | Meaning | Lean |
|---|---|---|
| `F_n` | Fibonacci number | `F n` (whole-number index), `Fz n` (integer index) (Volume 1) |
| `P R_10` | the last digit of `P` | `P % 10` |
| `P R_10 = ±1` | the last digit is 1 or 9 | `P % 10 = 1 ∨ P % 10 = 9` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
-/

namespace Rediscovery.V2.FibTests

open Rediscovery.V1.Ch6

/-! ## The Theorem of line 1905 -/

/-- `5 ≠ 0` in the integers mod a prime `P ≠ 5`. -/
theorem five_ne_zero_zmod {P : ℕ} (hP : P.Prime) (h5 : P ≠ 5) : (5 : ZMod P) ≠ 0 := by
  intro h0
  have h0' : ((5 : ℕ) : ZMod P) = 0 := by exact_mod_cast h0
  rw [ZMod.natCast_eq_zero_iff] at h0'
  exact h5 ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_five).mp h0')

/-- A prime `P ≠ 5` is a square modulo 5 exactly when it leaves remainder 1 or 4 on division by 5. -/
theorem isSquare_mod_five {P : ℕ} (hP : P.Prime) (h5 : P ≠ 5) :
    IsSquare (P : ZMod 5) ↔ P % 5 = 1 ∨ P % 5 = 4 := by
  rw [← ZMod.natCast_mod P 5]
  have hlt : P % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hne : P % 5 ≠ 0 := fun h0 =>
    h5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hP).mp (Nat.dvd_of_mod_eq_zero h0)).symm
  interval_cases (P % 5)
  · exact absurd rfl hne
  · decide
  · decide
  · decide
  · decide

/-- **Notebook line 1905, "Theorem".** "We know that `P = F(F_{P±1})`. We can show that only if
`P R_10 = ±1`, `P = F(F_{P−1})`, otherwise `P = F(F_{P+1})`. The converse is also true. i.e. if
`P R_10 = ±1`, `P = F(F_{P−1})`."

A prime `P` other than 2 and 5 divides `F_{P−1}` exactly when its last digit is 1 or 9. The classical law
`p ∣ F_{p−(5/p)}` (Lagrange, Legendre, Lucas) with the Legendre symbol `(5/p)` evaluated by quadratic
reciprocity: `(5/p) = (p/5)`.

The notebook gives no proof ("We can show"). Volume 1 §6.10 (page 79) proves that `P = F(F_{P−1})` exactly
when `5^{(P−1)/2}` leaves remainder 1; passing from that to the last digit of `P` is the law of quadratic
reciprocity for 5, which neither volume proves up to this point.

*Faithfulness: STATEMENT ONLY. Proved from Volume 1 §6.10 (`two_mul_F_pred_prime`), Euler's criterion and
quadratic reciprocity (the last two from the library).* -/
theorem prime_dvd_F_pred_iff_last_digit {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) (h5 : P ≠ 5) :
    P ∣ F (P - 1) ↔ P % 10 = 1 ∨ P % 10 = 9 := by
  have := Fact.mk hP
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨s, hs⟩ := hP.odd_of_ne_two hodd
  -- Volume 1 §6.10: 2 F_{P−1} R_P = −(5^{(P−1)/2} − 1)
  have hF : P ∣ F (P - 1) ↔ (5 : ZMod P) ^ ((P - 1) / 2) = 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have h := two_mul_F_pred_prime hP hodd
    constructor
    · intro h0
      rw [h0, mul_zero] at h
      linear_combination h
    · intro h1
      rw [h1, sub_self, neg_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (two_ne_zero_zmod hP hodd)
  -- Euler's criterion: 5^{(P−1)/2} leaves 1 exactly when 5 is a square modulo P
  have hE : (5 : ZMod P) ^ ((P - 1) / 2) = 1 ↔ IsSquare (5 : ZMod P) := by
    rw [ZMod.euler_criterion (p := P) (five_ne_zero_zmod hP h5), show P / 2 = (P - 1) / 2 by omega]
  -- quadratic reciprocity (5 = 4·1 + 1): 5 is a square modulo P exactly when P is a square modulo 5
  have hQR : IsSquare (5 : ZMod P) ↔ IsSquare (P : ZMod 5) := by
    have h := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := P) (by norm_num) hodd
    rw [h]
    norm_num
  rw [hF, hE, hQR, isSquare_mod_five hP h5]
  omega

/-- **Notebook line 1905, the other half:** "otherwise `P = F(F_{P+1})`". A prime other than 2 and 5 divides
`F_{P+1}` exactly when its last digit is 3 or 7.

*Faithfulness: STATEMENT ONLY, as above; that exactly one of the two cases holds is Volume 1 §6.10
(`prime_dvd_F_pred_iff`, `prime_dvd_F_succ_iff`).* -/
theorem prime_dvd_F_succ_iff_last_digit {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) (h5 : P ≠ 5) :
    P ∣ F (P + 1) ↔ P % 10 = 3 ∨ P % 10 = 7 := by
  obtain ⟨s, hs⟩ := hP.odd_of_ne_two hodd
  have hne : P % 5 ≠ 0 := fun h0 =>
    h5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hP).mp (Nat.dvd_of_mod_eq_zero h0)).symm
  rw [prime_dvd_F_succ_iff hP hodd h5, ← prime_dvd_F_pred_iff hP hodd h5,
    prime_dvd_F_pred_iff_last_digit hP hodd h5]
  omega

/-- Examples: `11 = F(F_10)`, `19 = F(F_18)` (last digits 1 and 9); `3 = F(F_4)`, `7 = F(F_8)`,
`13 = F(F_14)`, `17 = F(F_18)` (last digits 3 and 7). A numerical check. -/
theorem last_digit_examples :
    11 ∣ F 10 ∧ 19 ∣ F 18 ∧ 3 ∣ F 4 ∧ 7 ∣ F 8 ∧ 13 ∣ F 14 ∧ 17 ∣ F 18 := by
  simp only [F_eq_fib]
  norm_num

/-! ## Line 1907 -/

/-- **Notebook line 1907.** "`F_a F_{a+2k} − (F_{a+k})² = (−1)^{a+k} F_k`".

The formula is false (`line_1577_struck_out_false`). The true formula of this shape is
`F_a F_{a+2k} − (F_{a+k})² = (−1)^{a+1} (F_k)²`: Catalan's identity (1879), the first "law of means" of Volume
1 §6.7 (`law_of_means_1`) with `a + k` in place of `a`. **The line is struck out on the page** (`page49.jpg`),
so the notebook does not assert it.

*Faithfulness: not a diary result (struck out on the page). The true formula of this shape is proved here
from Volume 1.* -/
theorem line_1577 (a k : ℤ) :
    Fz a * Fz (a + 2 * k) - Fz (a + k) ^ 2 = minusOnePow (a + 1) * Fz k ^ 2 := by
  have h := law_of_means_1 (a + k) k
  rw [show a + k - k = a by ring, show a + k + k = a + 2 * k by ring] at h
  have hs : minusOnePow (a + 2 * k - 1) = minusOnePow (a + 1) := by
    have e : a + 2 * k - 1 = (a + 1) + 2 * (k - 1) := by ring
    rw [e, minusOnePow_add (a + 1) (2 * (k - 1)),
      minusOnePow_even (⟨k - 1, by ring⟩ : Even (2 * (k - 1))), mul_one]
  rw [hs] at h
  rw [h]
  ring

/-- The struck-out formula fails for `a = 1`, `k = 3`: `F_1 F_7 − F_4² = 13 − 9 = 4`, and
`(−1)^4 F_3 = 2`. -/
theorem line_1577_struck_out_false :
    Fz 1 * Fz (1 + 2 * 3) - Fz (1 + 3) ^ 2 ≠ minusOnePow (1 + 3) * Fz 3 := by
  rw [minusOnePow_even ⟨2, by norm_num⟩, show Fz 1 = 1 from rfl, show Fz (1 + 2 * 3) = 13 from rfl,
    show Fz (1 + 3) = 3 from rfl, show Fz 3 = 2 from rfl]
  norm_num

/-! ## `F_1² + F_2² + … + F_k² = F_k F_{k+1}` (lines 1908–1934) -/

/-- **Notebook lines 1910–1911.** "We have `F_1² + F_2² = 1 + 1 = 2 = F_2 F_3`. Thus it is true for
k = 2." -/
theorem sum_sq_base : F 1 ^ 2 + F 2 ^ 2 = F 2 * F 3 := rfl

/-- **Notebook lines 1912–1918.** "Let's assume it is true for k … ∴ `F_1² + … + F_k² + F_{k+1}²
= F_k F_{k+1} + F_{k+1}² = F_{k+1} (F_k + F_{k+1}) = F_{k+1} F_{k+2}`. Thus if for k it's true, it's true for
k+1."

*Faithfulness: FAITHFUL.* -/
theorem sum_sq_step_up (k : ℕ) (h : ∑ j ∈ Finset.range k, F (j + 1) ^ 2 = F k * F (k + 1)) :
    ∑ j ∈ Finset.range (k + 1), F (j + 1) ^ 2 = F (k + 1) * F (k + 2) := by
  rw [Finset.sum_range_succ, h, F_add_two k]
  ring

/-- **Notebook lines 1919–1932.** "Again `F_1² + … + F_{k−1}² = F_k F_{k+1} − F_k² = F_k (F_{k+1} − F_k)
= F_k F_{k−1}` and it's also true for k−1." Written here with `k + 1` for `k`, so that every index is a
whole number.

The page has `= F_k F_{k+1} − F_k² = F_k (F_{k+1} − F_k) = F_{k−1} F_k`, as formalized.

*Faithfulness: FAITHFUL (subtract the last square; the reconstruction agrees with the page).* -/
theorem sum_sq_step_down (k : ℕ)
    (h : ∑ j ∈ Finset.range (k + 1), F (j + 1) ^ 2 = F (k + 1) * F (k + 2)) :
    ∑ j ∈ Finset.range k, F (j + 1) ^ 2 = F k * F (k + 1) := by
  rw [Finset.sum_range_succ, F_add_two k] at h
  nlinarith [h]

/-- **Notebook line 1923.** "Since for k = 2, it is true, it is true for all integers. Hence proved."

For a whole number `k` the statement is `sum_sq_by_induction` of Volume 1. For "all integers" one has to
say what the sum means when `k ≤ 0`; the natural reading (go down by subtracting `F_k²`, as in the step
above) works, because `F_k F_{k+1} − F_{k−1} F_k = F_k²` for every integer `k`:

*Faithfulness: FAITHFUL, DETAIL ADDED (the reading for `k ≤ 0`).* -/
theorem sum_sq_difference (k : ℤ) : Fz k * Fz (k + 1) - Fz (k - 1) * Fz k = Fz k ^ 2 := by
  rw [Fz_add_one k]
  ring

/-- **Notebook line 1908 with the proof of lines 1910–1932.** `F_1² + F_2² + … + F_k² = F_k F_{k+1}`
(Lucas 1876), by induction. Volume 1 §6.9.2, "Alternative proof" (`sum_sq_by_induction`).

*Faithfulness: FAITHFUL.* -/
theorem sum_sq_first_proof (k : ℕ) : ∑ j ∈ Finset.range k, F (j + 1) ^ 2 = F k * F (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => exact sum_sq_step_up k ih

/-- **Notebook lines 1915–1934, "Alternative proof".** "Let `S = F_1² + … + F_k²`
∴ `2S = F_1² + (F_1² + F_2²) + (F_2² + F_3²) + … + (F_{k−1}² + F_k²) + F_k²
= F_1 + F_3 + F_5 + … + F_{2k−1} + F_k²` (`F_{k−1}² + F_k² = F_{2k−1}`) `= F_{2k} + F_k²
= F_k (F_{k−1} + F_{k+1}) + F_k² = F_k (F_{k−1} + F_{k+1} + F_k) = F_k (2F_{k+1})` ∴ `S = F_k F_{k+1}`."

The first proof of Volume 1 §6.9.2 (`sum_sq`): neighbouring squares are paired into `F_{2a+1}` (line 1622),
and the odd-indexed terms are summed.

*Faithfulness: FAITHFUL (the proof is Volume 1's, which follows these lines).* -/
theorem sum_sq_alternative_proof (k : ℕ) : ∑ j ∈ Finset.range k, F (j + 1) ^ 2 = F k * F (k + 1) :=
  sum_sq k

/-! ## The converse of the Fibonacci test (lines 1936–1960) -/

/-- **Notebook lines 1937–1942.** "We already saw the converse to be true. i.e. If a is a fibonacci element,
`5a² ± 4` is a perfect square. In that case, the next term of the series say b, `5b² ∓ 4` (not ±) is a
perfect square. of course that's because, `a(a+b) − b² = ±1` ∴ `b = (a + √(5a² ± 4))/2` … (i) and
`a = (−b + √(5b² ∓ 4))/2` … (ii)": for consecutive terms `a = F_{k−1}`, `b = F_k`, the two square roots are
`2b − a` and `2a + b`, and the signs are opposite. Volume 1 §6.11 (ii), (iii).

*Faithfulness: FAITHFUL.* -/
theorem consecutive_squares (k : ℤ) :
    (2 * Fz k - Fz (k - 1)) ^ 2 = 5 * Fz (k - 1) ^ 2 - 4 * minusOnePow k
      ∧ (2 * Fz (k - 1) + Fz k) ^ 2 = 5 * Fz k ^ 2 + 4 * minusOnePow k :=
  ⟨test_iii k, test_ii k⟩

/-- **Notebook lines 1943–1948.** "∵ a being a whole no., `5a² ± 4` is a perfect square, then … let
`5a² ± 4 = k²` ∴ `b = (a+k)/2` and `5b² ∓ 4` is a perfect square again say `k_1²` ∴ `a = (k_1 − b)/2`."

From `k² = 5a² + 4s` (`s = ±1`) and `2b = a + k`: `5b² − 4s = (2a + b)²`, so `k_1 = 2a + b`. Volume 1
§6.11 (`test_left_neighbour`), where this neighbour is called `c`.

*Faithfulness: FAITHFUL.* -/
theorem next_term {a b k s : ℤ} (hk : k ^ 2 = 5 * a ^ 2 + 4 * s) (hb : 2 * b = k + a) :
    (2 * a + b) ^ 2 = 5 * b ^ 2 - 4 * s :=
  test_left_neighbour hk hb

/-- **Notebook lines 1949–1954.** "Now let C be a no. such that `b(b+c) − c² = ∓1`,
`c = (b + √(5b² ∓ 4))/2 = (b + k_1)/2`. Clearly, `a + b = (k_1 − b)/2 + b = (k_1 + b)/2 = c` ∴ a, b, c
constitute a fibonacci series."

*Faithfulness: FAITHFUL.* -/
theorem three_terms {a b c k₁ : ℤ} (ha : 2 * a = k₁ - b) (hc : 2 * c = b + k₁) : a + b = c := by
  linarith

/-- **Notebook lines 1936 and 1955–1960.** "To prove that if a is any no. such that `5a² ± 4` (one) is a
perfect square then a is a term of General fibonacci series … Hence we see if a no. b, `5b² ± 4 = k_1²`,
`k_1 ∈ W`, then `a = (k_1 − b)/2`, `5a² ∓ 4 = k²`, `k ∈ W`, and b, a, b−a etc. are terms of fibonacci series.
Since 1, 1, 2, … satisfy `5a² ± 4 = k²`, so a, b must be in that series only. Hence proved."

The hard half of the Fibonacci test (Gessel 1972). Volume 1 §6.11 (`fib_test_sufficient`).

**GAP IN THE NOTEBOOK, the same as in Volume 1.** The descent `b, a, b − a, …` is set up correctly, but
that it reaches the pair `1, 0` (the terms stay whole, decrease, and the only pair left at the bottom is
the start of the Fibonacci series) is asserted: "so a, b must be in that series only". Also not shown:
`k − a` is even.

*Faithfulness: GAP FILLED (Volume 1's proof: induction on `a + b` with the step `(a, b) → (b, a − b)`).* -/
theorem converse_test {a k : ℕ} (h : k ^ 2 = 5 * a ^ 2 + 4 ∨ k ^ 2 + 4 = 5 * a ^ 2) : ∃ n, a = F n :=
  fib_test_sufficient h

/-- The test in both directions (lines 1713–1717 and 1936–1960). Volume 1 §6.11 (`fibonacci_test`). -/
theorem fibonacci_test_v2 (a : ℕ) :
    (∃ n, a = F n) ↔ ∃ k : ℕ, k ^ 2 = 5 * a ^ 2 + 4 ∨ k ^ 2 + 4 = 5 * a ^ 2 :=
  fibonacci_test a

end Rediscovery.V2.FibTests
