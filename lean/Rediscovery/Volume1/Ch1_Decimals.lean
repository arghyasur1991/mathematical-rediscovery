import Rediscovery.Volume1.Ch2_Sec5_NFunction

/-!
# Volume 1, Chapter 1: relations with decimals

Diary: `diary/volume_1/math_research_diary.md` lines 12–113 (pages 1–4), written January 2005.

Chapter 1 states facts about the decimal expansion of `a/P` for a prime `P`, with illustrations for
`P = 7` and `P = 13`, and no proofs. The proofs belong to Chapter 2 (the n-function), so this file
imports it. Every general result here is therefore labelled `STATEMENT ONLY` or `CORRECTED`; the diary's
numerical illustrations are checked and labelled `FAITHFUL`.

A decimal expansion is an infinite string. The statements below are about whole numbers only:

| Diary | Meaning | Lean |
|---|---|---|
| `a/b` is a terminating decimal | `a/b = N/10ᵏ` for some whole `N`, `k` | `Terminates a b`, i.e. `∃ k, b ∣ a * 10 ^ k` |
| the `k`-th decimal digit of `a/b` | `⌊a·10ᵏ / b⌋ mod 10` | `decDigit a b k` |
| the `k`-th digit of `a/b` "in base m" | `⌊a·mᵏ / b⌋ mod m` | `baseDigit m a b k` |
| NTR (non-terminating repeating) | not terminating, and the digits repeat | `¬ Terminates a P` and `decDigit a P (k + d) = decDigit a P k` |
| NTNR (non-terminating non-repeating) | irrational | `Irrational` |
| ORV, "original repeating value" | the block that repeats in `1/P`, read as a whole number | `ORV P`, the first `d` digits of `1/P`, `d = nFn 10 P` |
| "the digit of ORV", `m` | the number of digits in the block | `nFn 10 P` (see `period_one_div_iff`) |
| "non-multiple no." | a number `P` does not divide | `¬ P ∣ a` |
| "predecessor of the prime no." | `P − 1` | `P - 1` |

Chapter 2 (diary line 294) says the n-function of `m` "is the no. of digits in the ORV of P in base m".
Here that is proved, for every base `m ≥ 2`: the base-`m` digits of `1/P` repeat after `e` places
exactly when `mᵉ` leaves remainder 1 (`base_period_iff`), that is, when `ᵐN_P` is a factor of `e`
(`digits_of_base_orv`). For base 10 this is `period_one_div_iff`.

Not formalized: the identification of "NTNR decimal" with "irrational number" and of the digit string
with the real number `a/b` (both standard, both a long development).
-/

namespace Rediscovery.V1.Ch1

open Rediscovery.V1.Ch2

/-! ## The objects -/

/-- `a/b` is a **terminating decimal**: with some number `k` of decimal places it is exact, i.e.
`a·10ᵏ` is a multiple of `b`. (Diary line 22.) -/
def Terminates (a b : ℕ) : Prop := ∃ k, b ∣ a * 10 ^ k

/-- The **`k`-th digit after the decimal point** of `a/b` (for `k ≥ 1`): `⌊a·10ᵏ / b⌋ mod 10`. -/
def decDigit (a b k : ℕ) : ℕ := a * 10 ^ k / b % 10

/-- The same in **base `m`** (diary lines 193–197 and 294: "ORV of P in base m"): the `k`-th digit after
the point of `a/b` written in base `m` is `⌊a·mᵏ / b⌋ mod m`. `decDigit a b k` is `baseDigit 10 a b k`. -/
def baseDigit (m a b k : ℕ) : ℕ := a * m ^ k / b % m

/-- **Diary lines 57 and 64: the ORV, "the value repeating when dividend is 1".** The first `d` digits of
`1/P` read as a whole number, where `d = nFn 10 P` is the number of digits in the block. For `P = 7`
it is `142857`; for `P = 13` it is `76923` (written `076923`). -/
noncomputable def ORV (P : ℕ) : ℕ := 10 ^ nFn 10 P / P

/-- Helper. `Terminates a b` says what it should: `a/b = N/10ᵏ` as fractions. -/
theorem terminates_iff_rat {a b : ℕ} (hb : b ≠ 0) :
    Terminates a b ↔ ∃ k N : ℕ, (a : ℚ) / b = N / 10 ^ k := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  constructor
  · rintro ⟨k, N, hN⟩
    refine ⟨k, N, ?_⟩
    have h10 : (10 : ℚ) ^ k ≠ 0 := by positivity
    rw [div_eq_div_iff hb' h10]
    have h : ((a * 10 ^ k : ℕ) : ℚ) = ((b * N : ℕ) : ℚ) := by rw [hN]
    push_cast at h
    linarith
  · rintro ⟨k, N, h⟩
    refine ⟨k, N, ?_⟩
    have h10 : (10 : ℚ) ^ k ≠ 0 := by positivity
    rw [div_eq_div_iff hb' h10] at h
    have h' : ((a * 10 ^ k : ℕ) : ℚ) = ((b * N : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast h'

/-- Helper. The long-division step in base `m`: the whole number `⌊a·mᵏ⁺¹/b⌋` is `⌊a·mᵏ/b⌋` with the
next digit written after it. So `⌊a·mᵏ/b⌋` is `a/b` cut off after `k` places, the point removed. -/
theorem base_long_division_step {m : ℕ} (hm : 0 < m) (a b k : ℕ) :
    a * m ^ (k + 1) / b = m * (a * m ^ k / b) + baseDigit m a b (k + 1) := by
  unfold baseDigit
  have h : a * m ^ (k + 1) / b / m = a * m ^ k / b := by
    rw [Nat.div_div_eq_div_mul, pow_succ, ← mul_assoc, Nat.mul_div_mul_right _ _ hm]
  rw [← h]
  exact (Nat.div_add_mod _ m).symm

/-- Helper. The long-division step in base 10. -/
theorem long_division_step (a b k : ℕ) :
    a * 10 ^ (k + 1) / b = 10 * (a * 10 ^ k / b) + decDigit a b (k + 1) :=
  base_long_division_step (by norm_num) a b k

/-- Helper. A prime other than 2 and 5 is not a factor of 10. -/
theorem prime_not_dvd_ten {P : ℕ} (hP : P.Prime) (h2 : P ≠ 2) (h5 : P ≠ 5) : ¬ P ∣ 10 := by
  intro h
  have h' : P ∣ 2 * 5 := h
  rcases hP.dvd_mul.mp h' with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).mp h)
  · exact h5 ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_five).mp h)

/-- Helper. If `mᵉ` leaves remainder 1 on division by `P`, the base-`m` digits of every `a/P` repeat
after `e` places. -/
theorem baseDigit_add_period {m P e : ℕ} (hP : 0 < P) (he : m ^ e % P = 1) (a : ℕ) {k : ℕ}
    (hk : 1 ≤ k) : baseDigit m a P (k + e) = baseDigit m a P k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  -- m^e = P B + 1
  obtain ⟨B, hB⟩ : ∃ B, m ^ e = P * B + 1 :=
    ⟨m ^ e / P, by have := Nat.div_add_mod (m ^ e) P; omega⟩
  -- a · m^(k+e) = P (a · m^k · B) + a · m^k
  have hsplit : a * m ^ (j + 1 + e) = P * (a * m ^ (j + 1) * B) + a * m ^ (j + 1) := by
    rw [pow_add m (j + 1) e, hB]
    ring
  -- a · m^k · B is a multiple of m, so it does not change the last digit
  have hmul : a * m ^ (j + 1) * B = m * (a * m ^ j * B) := by ring
  unfold baseDigit
  rw [hsplit, Nat.mul_add_div hP, hmul, Nat.mul_add_mod]

/-- Helper. If `10ᵉ` leaves remainder 1 on division by `P`, the digits of every `a/P` repeat after `e`
places. -/
theorem decDigit_add_period {P e : ℕ} (hP : 0 < P) (he : 10 ^ e % P = 1) (a : ℕ) {k : ℕ}
    (hk : 1 ≤ k) : decDigit a P (k + e) = decDigit a P k :=
  baseDigit_add_period hP he a hk

/-! ## 1.2 Relations of prime numbers with terminating and NTNR decimals (pages 1–2) -/

/-- **Diary line 33 (page 1).** "Any non-multiple no. divided by 2 … gives a terminating decimal."
One decimal place is enough: `a/2 = 5a/10`. The condition "non-multiple" is not needed.

*Faithfulness: STATEMENT ONLY. The diary gives no proof.* -/
theorem terminates_div_two (a : ℕ) : Terminates a 2 := ⟨1, ⟨a * 5, by ring⟩⟩

/-- **Diary line 33 (page 1).** "Any non-multiple no. divided by … 5 gives a terminating decimal."
`a/5 = 2a/10`.

*Faithfulness: STATEMENT ONLY. The diary gives no proof.* -/
theorem terminates_div_five (a : ℕ) : Terminates a 5 := ⟨1, ⟨a * 2, by ring⟩⟩

/-- **Diary line 34 (page 1).** "Any multiple no. divided by its corresponding prime factor gives a
terminating decimal where the decimal no. is nothing but 0." If `P` is a factor of `a`, then `a/P`
terminates with no decimal places, and every digit after the point is 0. `P` need not be prime.

*Faithfulness: STATEMENT ONLY. The diary gives no proof.* -/
theorem multiple_div_factor {a P : ℕ} (hP : 0 < P) (h : P ∣ a) :
    Terminates a P ∧ ∀ k, 1 ≤ k → decDigit a P k = 0 := by
  refine ⟨⟨0, by simpa using h⟩, fun k hk => ?_⟩
  obtain ⟨q, rfl⟩ := h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  unfold decDigit
  rw [mul_assoc, Nat.mul_div_cancel_left _ hP, pow_succ, ← mul_assoc, Nat.mul_mod_left]

/-- **Diary line 41 (page 2).** "Square root of any prime no. is NTNR decimals", i.e. `√P` is
irrational. Classical (the Pythagoreans for `√2`; Theodorus and Theaetetus, 5th–4th century BC, in
general).

Only the algebraic core is stated: "NTNR decimal" is read as "irrational".

*Faithfulness: STATEMENT ONLY. The diary gives no proof; this is the library's theorem.* -/
theorem sqrt_prime_irrational {P : ℕ} (hP : P.Prime) : Irrational (Real.sqrt P) :=
  hP.irrational_sqrt

/-! ## 1.3 Relations with NTR decimals: the five facts (pages 2–3) -/

/-- **Diary line 54, Fact 1 (page 2), with line 33.** "The prime no. can't be 2 or 5." For a prime `P`
and a non-multiple `a`, the decimal of `a/P` terminates exactly when `P` is 2 or 5.

*Faithfulness: STATEMENT ONLY. The diary gives no proof. Here: if `P` is a factor of `a·10ᵏ` and not
of `a`, it is a factor of 10.* -/
theorem fact1 {P a : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) : Terminates a P ↔ P = 2 ∨ P = 5 := by
  constructor
  · rintro ⟨k, hk⟩
    by_contra hne
    push Not at hne
    have h10 : P ∣ 10 := hP.dvd_of_dvd_pow ((hP.dvd_mul.mp hk).resolve_left ha)
    exact prime_not_dvd_ten hP hne.1 hne.2 h10
  · rintro (rfl | rfl)
    · exact terminates_div_two a
    · exact terminates_div_five a

/-- **Diary lines 46–50 (page 2) and 104, Recapitulation (1) (page 4).** "Any non-multiple no. divided
by its non-factor prime no. ends in NTR decimals when the prime no. is not 2 or 5": the decimal of
`a/P` does not terminate, and its digits repeat from the first place on, with period `d = nFn 10 P`.

*Faithfulness: STATEMENT ONLY. The diary gives no proof in Chapter 1 (the reason is sketched on page 7:
"the decimal never terminates since there's a remainder, and repeats since the remainder repeats").
Proved here from `10ᵈ = P·B + 1`.* -/
theorem non_terminating_repeating {P a : ℕ} (hP : P.Prime) (h2 : P ≠ 2) (h5 : P ≠ 5)
    (ha : ¬ P ∣ a) :
    ¬ Terminates a P ∧ 0 < nFn 10 P ∧
      ∀ k, 1 ≤ k → decDigit a P (k + nFn 10 P) = decDigit a P k := by
  have h10 := prime_not_dvd_ten hP h2 h5
  refine ⟨fun h => ?_, nFn_pos hP h10, fun k hk => ?_⟩
  · rcases (fact1 hP ha).mp h with h | h
    · exact h2 h
    · exact h5 h
  · exact decDigit_add_period hP.pos (pow_nFn_mod hP h10) a hk

/-- Helper. An identity used for `period_one_div_iff`: with `A = P·Y + r_k`, `E = P·X + r_e` and
`A·E = P·(A·X + Y) + r`, one gets `A·r_e + r_k = A + r`. -/
theorem period_arith {P A E T X Y re rk rke : ℕ} (a1 : P * Y + rk = A) (a2 : P * X + re = E)
    (a3 : P * (A * X + Y) + rke = T) (a4 : T = A * E) : A * re + rk = A + rke := by
  subst a4 a2 a1
  nlinarith [a3]

/-- **Diary line 294 (page 9): "n is no. of digits in the ORV of P in base m before repeating".** In any
base `m ≥ 2` that `P` does not divide: the base-`m` digits of `1/P` repeat after `e` places if and only
if `mᵉ` leaves remainder 1 on division by `P`.

Classical for base 10 (Gauss, *Disquisitiones Arithmeticae*, art. 312–318, 1801).

*Faithfulness: STATEMENT ONLY. The diary identifies the two numbers without proof. Proved here: if the
digits repeat after `e` places then `⌊mᵏ⁺ᵉ/P⌋ = mᵏ·⌊mᵉ/P⌋ + ⌊mᵏ/P⌋` for every `k`, which for
`mᵏ > P` forces the remainder of `mᵉ` to be 1.* -/
theorem base_period_iff {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (hm1 : 1 < m) (e : ℕ) :
    (∀ k, 1 ≤ k → baseDigit m 1 P (k + e) = baseDigit m 1 P k) ↔ m ^ e % P = 1 := by
  constructor
  · intro hper
    -- ⌊m^(k+e)/P⌋ = m^k · ⌊m^e/P⌋ + ⌊m^k/P⌋, digit by digit
    have hx : ∀ k, m ^ (k + e) / P = m ^ k * (m ^ e / P) + m ^ k / P := by
      intro k
      induction k with
      | zero => simp [Nat.div_eq_of_lt hP.one_lt]
      | succ k ih =>
        have s1 := base_long_division_step (by omega : 0 < m) 1 P (k + e)
        have s2 := base_long_division_step (by omega : 0 < m) 1 P k
        have hd := hper (k + 1) (by omega)
        rw [one_mul, one_mul] at s1 s2
        have e1 : k + 1 + e = k + e + 1 := by ring
        rw [e1] at hd ⊢
        rw [s1, ih, hd, s2]
        ring
    -- hence m^k · r_e + r_k = m^k + r_(k+e), where r_j is the remainder of m^j
    have key : ∀ k, m ^ k * (m ^ e % P) + m ^ k % P = m ^ k + m ^ (k + e) % P := by
      intro k
      have a3 := Nat.div_add_mod (m ^ (k + e)) P
      rw [hx k] at a3
      exact period_arith (Nat.div_add_mod (m ^ k) P) (Nat.div_add_mod (m ^ e) P) a3
        (pow_add m k e)
    -- take k = P, so that m^k > P: a remainder r_e ≥ 2 is impossible
    have hre0 : m ^ e % P ≠ 0 := pow_mod_ne_zero hP hm e
    have hk := key P
    have hlt : m ^ (P + e) % P < P := Nat.mod_lt _ hP.pos
    have hbig : P < m ^ P := Nat.lt_pow_self hm1
    by_contra hne
    have h2le : 2 ≤ m ^ e % P := by omega
    have hmul : m ^ P * 2 ≤ m ^ P * (m ^ e % P) := Nat.mul_le_mul_left _ h2le
    omega
  · intro h k hk
    exact baseDigit_add_period hP.pos h 1 hk

/-- **Diary line 294 (page 9), the remark in the definition of the n-function.** "n is no. of digits in
the ORV of P in base m before repeating": the base-`m` digits of `1/P` repeat after `e` places exactly
when `ᵐN_P` is a factor of `e`. So the repeating block has `ᵐN_P` digits, and no fewer.

*Faithfulness: STATEMENT ONLY. No proof in the diary; `base_period_iff` with the principle of §2.5
(`nFn_dvd_of_pow_mod_eq_one`).* -/
theorem digits_of_base_orv {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (hm1 : 1 < m) (e : ℕ) :
    (∀ k, 1 ≤ k → baseDigit m 1 P (k + e) = baseDigit m 1 P k) ↔ nFn m P ∣ e :=
  (base_period_iff hP hm hm1 e).trans
    ⟨nFn_dvd_of_pow_mod_eq_one hP hm, pow_mod_eq_one_of_nFn_dvd hP hm⟩

/-- **Diary line 57 (Fact 2, "m is equal to the digit of ORV").** The decimal digits of `1/P` repeat
after `e` places if and only if `10ᵉ` leaves remainder 1 on division by `P`. So the number of digits
in the ORV, the least such `e`, is the n-function of 10 (the order of 10 mod `P`).

*Faithfulness: STATEMENT ONLY. The base-10 case of `base_period_iff`.* -/
theorem period_one_div_iff {P : ℕ} (hP : P.Prime) (h2 : P ≠ 2) (h5 : P ≠ 5) (e : ℕ) :
    (∀ k, 1 ≤ k → decDigit 1 P (k + e) = decDigit 1 P k) ↔ 10 ^ e % P = 1 :=
  base_period_iff hP (prime_not_dvd_ten hP h2 h5) (by norm_num) e

/-- **Diary line 57, Fact 2 (page 2).** "The product of the prime no. and the ORV is always equal to
(10ᵐ − 1), where m is equal to the digit of ORV." Illustrated in the diary by `142857 × 7 = 999999`.

Classical: the repeating block of `1/P` is `(10ᵈ − 1)/P`, `d` the order of 10 mod `P`.

*Faithfulness: STATEMENT ONLY. Chapter 1 gives an illustration, no proof (page 7 derives
`n = (10ᵈ − 1)/P` by summing the geometric series `n/10ᵈ + n/10²ᵈ + …`). Proved here from
`10ᵈ = P·⌊10ᵈ/P⌋ + 1`.* -/
theorem fact2 {P : ℕ} (hP : P.Prime) (h2 : P ≠ 2) (h5 : P ≠ 5) :
    P * ORV P = 10 ^ nFn 10 P - 1 := by
  have h1 : 10 ^ nFn 10 P % P = 1 := pow_nFn_mod hP (prime_not_dvd_ten hP h2 h5)
  have h := Nat.div_add_mod (10 ^ nFn 10 P) P
  rw [h1] at h
  unfold ORV
  omega

/-- Helper. The ORV fits in `d` digits (`076923` is counted as six digits). -/
theorem orv_lt {P : ℕ} (hP : P.Prime) : ORV P < 10 ^ nFn 10 P :=
  Nat.div_lt_self (by positivity) hP.one_lt

/-- **Diary line 50 (page 2): "It can be written as fraction."** Fact 2 as an identity of fractions:
`1/P = ORV/(10ᵈ − 1)`, which is the value of `0.ORV ORV ORV …`.

*Faithfulness: STATEMENT ONLY. The diary's remark has no proof; this is Fact 2 divided through.* -/
theorem one_div_eq_orv_div {P : ℕ} (hP : P.Prime) (h2 : P ≠ 2) (h5 : P ≠ 5) :
    (1 : ℚ) / P = (ORV P : ℚ) / (10 ^ nFn 10 P - 1) := by
  have h := fact2 hP h2 h5
  have hpos : 1 < 10 ^ nFn 10 P :=
    Nat.one_lt_pow (nFn_pos hP (prime_not_dvd_ten hP h2 h5)).ne' (by norm_num)
  have hq : (P : ℚ) * ORV P = 10 ^ nFn 10 P - 1 := by
    have h' : P * ORV P + 1 = 10 ^ nFn 10 P := by omega
    have h'' : ((P * ORV P + 1 : ℕ) : ℚ) = ((10 ^ nFn 10 P : ℕ) : ℚ) := by rw [h']
    push_cast at h''
    linarith
  have hP0 : (P : ℚ) ≠ 0 := by exact_mod_cast hP.ne_zero
  have hd : (10 : ℚ) ^ nFn 10 P - 1 ≠ 0 := by
    have : (1 : ℚ) < 10 ^ nFn 10 P := by exact_mod_cast hpos
    linarith
  rw [div_eq_div_iff hP0 hd]
  linarith

/-- **Diary line 60, Fact 3 (page 2).** "When the dividend is > than 1, the repeating value is the
product of ORV and the dividend." Illustrated by `3/7`: `428571 = 142857 × 3`.

**As written this is false when the dividend is larger than the prime.** `8/7 = 1.142857…` repeats
`142857`, not `8 × 142857 = 1142856` (`fact3_counterexample`). With the dividend below `P`, which is
the case in every illustration, it is true: the first `d` digits of `a/P` form the number
`a × ORV`, and they repeat (`non_terminating_repeating`).

*Faithfulness: CORRECTED. Hypothesis `a < P` added. No proof in the diary; proved here from
`a·10ᵈ = P·(a·ORV) + a`.* -/
theorem fact3 {P a : ℕ} (hP : P.Prime) (h2 : P ≠ 2) (h5 : P ≠ 5) (ha : a < P) :
    a * 10 ^ nFn 10 P / P = a * ORV P := by
  have h := fact2 hP h2 h5
  have h1le : 1 ≤ 10 ^ nFn 10 P := Nat.one_le_pow _ _ (by norm_num)
  have hsplit : a * 10 ^ nFn 10 P = P * (a * ORV P) + a := by
    have h10 : 10 ^ nFn 10 P = P * ORV P + 1 := by omega
    rw [h10]
    ring
  rw [hsplit, Nat.mul_add_div hP.pos, Nat.div_eq_of_lt ha, add_zero]

/-- **Fact 3 for any dividend.** The first `d` digits after the point of `a/P` form the number
`(a mod P) × ORV`: the dividend must first be reduced below the prime.

*Faithfulness: CORRECTED. The general form of the corrected Fact 3; not in the diary.* -/
theorem fact3_general {P : ℕ} (hP : P.Prime) (h2 : P ≠ 2) (h5 : P ≠ 5) (a : ℕ) :
    a * 10 ^ nFn 10 P / P % 10 ^ nFn 10 P = a % P * ORV P := by
  have h := fact2 hP h2 h5
  have h1le : 1 ≤ 10 ^ nFn 10 P := Nat.one_le_pow _ _ (by norm_num)
  have h10 : 10 ^ nFn 10 P = P * ORV P + 1 := by omega
  -- ⌊a·10^d / P⌋ = a·ORV + ⌊a/P⌋
  have hdiv : a * 10 ^ nFn 10 P / P = a * ORV P + a / P := by
    have hsplit : a * 10 ^ nFn 10 P = P * (a * ORV P) + a := by
      rw [h10]
      ring
    rw [hsplit, Nat.mul_add_div hP.pos]
  -- = 10^d · ⌊a/P⌋ + (a mod P)·ORV
  have hrw : a * ORV P + a / P = 10 ^ nFn 10 P * (a / P) + a % P * ORV P := by
    have ha := Nat.div_add_mod a P
    calc a * ORV P + a / P = (P * (a / P) + a % P) * ORV P + a / P := by rw [ha]
      _ = (P * ORV P + 1) * (a / P) + a % P * ORV P := by ring
      _ = 10 ^ nFn 10 P * (a / P) + a % P * ORV P := by rw [← h10]
  -- and (a mod P)·ORV ≤ P·ORV = 10^d − 1 < 10^d
  have hlt : a % P * ORV P < 10 ^ nFn 10 P := by
    have hle : a % P * ORV P ≤ P * ORV P := Nat.mul_le_mul_right _ (Nat.mod_lt a hP.pos).le
    omega
  rw [hdiv, hrw, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- **Diary line 71, Fact 4 (page 3).** "Generally the multiples of ORV is in the same order in a
loop." Illustrated by `3/7 = 0.428571…`: "if it is written several times the no. 142857 will be formed
inside it".

Stated for the dividends that are remainders of powers of 10 (for these it always holds): the digits
of `(10ʲ mod P)/P` are the digits of `1/P` read from place `j + 1` on. So the block of that fraction is
the ORV started `j` places later, "the same order in a loop". `P` need not be prime. Which dividends
are of this kind is Fact 5.

*Faithfulness: STATEMENT ONLY. The diary gives an illustration, and says "generally". Proved here from
`10ᵏ⁺ʲ = P·(q·10ᵏ) + r·10ᵏ` where `10ʲ = Pq + r`.* -/
theorem fact4 {P : ℕ} (hP : 0 < P) (j : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    decDigit (10 ^ j % P) P k = decDigit 1 P (k + j) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  -- 10^j = P q + r
  obtain ⟨q, r, hqr, hr⟩ : ∃ q r, 10 ^ j = P * q + r ∧ r = 10 ^ j % P :=
    ⟨10 ^ j / P, 10 ^ j % P, (Nat.div_add_mod _ _).symm, rfl⟩
  rw [← hr]
  -- 10^(k+j) = P (q · 10^k) + r · 10^k, and q · 10^k is a multiple of 10
  have hsplit : 1 * 10 ^ (i + 1 + j) = P * (10 * (10 ^ i * q)) + r * 10 ^ (i + 1) := by
    rw [pow_add 10 (i + 1) j, hqr]
    ring
  unfold decDigit
  rw [hsplit, Nat.mul_add_div hP, Nat.mul_add_mod]

/-- **Diary line 74, Fact 5, first sentence (page 3)**, and **line 111, Recapitulation (2)**: "No. of
digits in the ORV is a factor of the predecessor of prime no."

This is the statement that the order of 10 divides `P − 1`: the gap in Theorem 1 of Chapter 2.

*Faithfulness: STATEMENT ONLY. Chapter 1 gives two illustrations (`6 = F(6)` for 7, `6 = F(12)` for
13). The proof used here is `nFn_dvd_pred`, which takes the step from the library (Lagrange's theorem
for the integers mod `P`).* -/
theorem fact5_digits_dvd_pred {P : ℕ} (hP : P.Prime) (h2 : P ≠ 2) (h5 : P ≠ 5) :
    nFn 10 P ∣ P - 1 :=
  nFn_dvd_pred hP (prime_not_dvd_ten hP h2 h5)

/-- **Diary line 74, Fact 5, second sentence (page 3).** "If predecessor is not equal to the no. of
digits, all the multiples of ORV will not be in the same order and loop": if `d ≠ P − 1`, some
dividend `a` between 1 and `P − 1` is not the remainder of any power of 10, so it is not one of the
dividends that Fact 4 puts in the loop of `1/P`. Illustrated in the diary by `2/13`.

*Faithfulness: STATEMENT ONLY. The diary gives an illustration. Proved here by counting: the remainders
of the powers of 10 are at most `d` different numbers, and there are `P − 1` dividends.* -/
theorem fact5_not_all_in_one_loop {P : ℕ} (hP : P.Prime) (h2 : P ≠ 2) (h5 : P ≠ 5)
    (hne : nFn 10 P ≠ P - 1) : ∃ a, 1 ≤ a ∧ a < P ∧ ∀ j, 10 ^ j % P ≠ a := by
  have h10 := prime_not_dvd_ten hP h2 h5
  by_contra hall
  push Not at hall
  -- every dividend 1, …, P − 1 would be one of the d remainders of 10⁰, …, 10^(d−1)
  have sub : Finset.Icc 1 (P - 1) ⊆ (Finset.range (nFn 10 P)).image fun j => 10 ^ j % P := by
    intro a ha
    obtain ⟨ha1, haP⟩ := Finset.mem_Icc.mp ha
    obtain ⟨j, hj⟩ := hall a ha1 (by have := hP.pos; omega)
    rw [pow_mod_mod_nFn hP h10 j] at hj
    exact Finset.mem_image.mpr ⟨j % nFn 10 P, Finset.mem_range.mpr (Nat.mod_lt _ (nFn_pos hP h10)), hj⟩
  have hcard := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Nat.card_Icc, Finset.card_range] at hcard
  have hle := nFn_le_pred hP h10
  omega

/-- **Diary line 76, Fact 5, last sentence (page 3).** "In fact, the amount of diff. looped no. is equal
to the predecessor of P.no. divided by the no. of digits in ORV": there are `(P − 1)/d` different
loops.

Only the algebraic core is stated. Read "`a` and `b` are in the same loop" as "`b` leaves the same
remainder as `a·10ʲ` for some `j`" (Fact 4 shows that such dividends do share a loop; that no others
do is not proved here). The loops are then the classes (cosets) of the non-zero residues mod `P` under
multiplication by powers of 10, and the claim is that the number of classes is `(P − 1)/d`. It is
stated in that language: `u` is 10 as an invertible residue mod `P`, and the count is the size of the
quotient of the group of units by the subgroup of powers of `u`.

This is exactly the fact that would prove `d = F(P − 1)` (each class has `d` members and the classes
fill `1, …, P − 1`). The diary observes it for 7 and 13 and does not prove it, here or in Chapter 2.

*Faithfulness: STATEMENT ONLY. The diary gives two illustrations. The proof here is the library's
Lagrange theorem (`Subgroup.card_eq_card_quotient_mul_card_subgroup`), not an argument of the
diary.* -/
theorem fact5_number_of_loops {P : ℕ} [hPf : Fact P.Prime] (h2 : P ≠ 2) (h5 : P ≠ 5) :
    ∃ u : (ZMod P)ˣ, (u : ZMod P) = 10 ∧
      Nat.card ((ZMod P)ˣ ⧸ Subgroup.zpowers u) = (P - 1) / nFn 10 P := by
  have hP := hPf.out
  have h10 := prime_not_dvd_ten hP h2 h5
  -- 10 is invertible mod P
  have hcop : Nat.Coprime 10 P := ((Nat.Prime.coprime_iff_not_dvd hP).mpr h10).symm
  obtain ⟨u, hu⟩ : ∃ u : (ZMod P)ˣ, (u : ZMod P) = 10 :=
    ⟨ZMod.unitOfCoprime 10 hcop, by rw [ZMod.coe_unitOfCoprime]; norm_num⟩
  refine ⟨u, hu, ?_⟩
  -- the subgroup of powers of 10 has d members
  have hsub : Nat.card (Subgroup.zpowers u) = nFn 10 P := by
    rw [Nat.card_zpowers, ← orderOf_units, hu, nFn_eq_orderOf hP h10]
    norm_num
  -- there are P − 1 non-zero residues
  have hall : Nat.card (ZMod P)ˣ = P - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  -- Lagrange: P − 1 = (number of classes) × d
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers u)
  rw [hall, hsub] at hlag
  exact (Nat.div_eq_of_eq_mul_left (nFn_pos hP h10) hlag).symm

/-- **Diary line 111, Recapitulation (2) (page 4).** "Every prime number except 2 and 5 must be a factor
of (10ᵐ − 1) where m is a factor of its predecessor."

*Faithfulness: STATEMENT ONLY. Facts 2 and 5 together, with `m` the number of digits of the ORV; it
rests on the same library step as Fact 5.* -/
theorem recapitulation_2 {P : ℕ} (hP : P.Prime) (h2 : P ≠ 2) (h5 : P ≠ 5) :
    ∃ m, 0 < m ∧ m ∣ P - 1 ∧ P ∣ 10 ^ m - 1 :=
  ⟨nFn 10 P, nFn_pos hP (prime_not_dvd_ten hP h2 h5), fact5_digits_dvd_pred hP h2 h5,
    Dvd.intro _ (fact2 hP h2 h5)⟩

/-! ## The general statement behind lines 33 and 110 (not stated in the diary) -/

/-- **Not stated in the diary in this generality.** A fraction `a/b` in lowest terms is a terminating
decimal if and only if `b` has no prime factor other than 2 and 5. The diary states the two prime
cases: a prime denominator 2 or 5 (line 33) and a prime denominator other than 2 and 5 (line 110).

*Faithfulness: STATEMENT ONLY. Added for completeness; the diary has neither the statement nor a
proof.* -/
theorem terminates_iff {a b : ℕ} (hb : b ≠ 0) (hab : Nat.Coprime a b) :
    Terminates a b ↔ ∀ p, p.Prime → p ∣ b → p = 2 ∨ p = 5 := by
  constructor
  · rintro ⟨k, hk⟩ p hp hpb
    -- b is a factor of a·10^k and shares no factor with a, so b is a factor of 10^k
    have hb10 : b ∣ 10 ^ k := hab.symm.dvd_of_dvd_mul_left hk
    have hp10 : p ∣ 10 := hp.dvd_of_dvd_pow (hpb.trans hb10)
    by_contra hne
    push Not at hne
    exact prime_not_dvd_ten hp hne.1 hne.2 hp10
  · intro h
    -- a number with no prime factor other than 2 and 5 is a factor of a power of 10
    suffices H : ∀ n, n ≠ 0 → (∀ p, p.Prime → p ∣ n → p = 2 ∨ p = 5) → ∃ k, n ∣ 10 ^ k by
      obtain ⟨k, hk⟩ := H b hb h
      exact ⟨k, Dvd.dvd.mul_left hk a⟩
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn hp
      by_cases h1 : n = 1
      · exact ⟨0, by simp [h1]⟩
      · -- take a prime factor p of n; it is 2 or 5, so a factor of 10; go on with n / p
        obtain ⟨p, hpp, c, rfl⟩ := Nat.exists_prime_and_dvd h1
        have hc0 : c ≠ 0 := by
          rintro rfl
          simp at hn
        have hclt : c < p * c := by
          have := hpp.two_le
          nlinarith [Nat.pos_of_ne_zero hc0]
        obtain ⟨k, hk⟩ := ih c hclt hc0 (fun q hq hqc => hp q hq (Dvd.dvd.mul_left hqc p))
        have hp10 : p ∣ 10 := by
          rcases hp p hpp (Dvd.intro c rfl) with rfl | rfl <;> norm_num
        exact ⟨k + 1, by rw [pow_succ, mul_comm (10 ^ k) 10]; exact Nat.mul_dvd_mul hp10 hk⟩

/-! ## The illustrations (pages 3–4) -/

/-- **Diary line 80 (page 3), illustration of Fact 1.** "Let the prime no. be 7 which is ≠ 2 ≠ 5": so
`1/7` is not a terminating decimal.

*Faithfulness: FAITHFUL. Fact 1 applied to 7.* -/
theorem illustration_fact1 : ¬ Terminates 1 7 := by
  intro h
  have h7 : Nat.Prime 7 := by norm_num
  rcases (fact1 h7 (by norm_num)).mp h with h | h <;> omega

/-- **Diary line 91 (page 3).** For `P = 7` the ORV has 6 digits: `10⁶` leaves remainder 1 on division by
7 and no smaller power does. -/
theorem nFn_ten_seven : nFn 10 7 = 6 := by
  apply nFn_eq_of_min (by norm_num) (by norm_num)
  intro k hk0 hk
  interval_cases k <;> norm_num

/-- **Diary line 102 (page 4).** For `P = 13` the ORV has 6 digits. -/
theorem nFn_ten_thirteen : nFn 10 13 = 6 := by
  apply nFn_eq_of_min (by norm_num) (by norm_num)
  intro k hk0 hk
  interval_cases k <;> norm_num

/-- **Diary line 82, illustration of Fact 2.** "When the dividend is 1, the ORV is 142857, and
142857 × 7 = 999999 = 10⁶ − 1 and 6 = the no. of digit in 142857."

*Faithfulness: FAITHFUL. The diary's arithmetic, checked.* -/
theorem illustration_fact2 : ORV 7 = 142857 ∧ 142857 * 7 = 999999 ∧ 999999 = 10 ^ 6 - 1 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  unfold ORV
  rw [nFn_ten_seven]
  norm_num

/-- **Diary line 84, illustration of Fact 3.** "When dividend is 3 … the repeating value is 428571
which is equal to (142857 × 3)": the first six digits of `3/7` are `428571`.

*Faithfulness: FAITHFUL. The diary's arithmetic, checked.* -/
theorem illustration_fact3 : 3 * 10 ^ 6 / 7 = 428571 ∧ 142857 * 3 = 428571 := by
  constructor <;> norm_num

/-- The counterexample to Fact 3 as written: the first six digits after the point of `8/7 = 1.142857…`
are `142857`, which is not `8 × 142857 = 1142856`. -/
theorem fact3_counterexample : 8 * 10 ^ 6 / 7 % 10 ^ 6 = 142857 ∧ 8 * 142857 ≠ 142857 := by
  constructor <;> norm_num

/-- **Diary lines 86–89, illustration of Fact 4.** "In 428571, if it is written several times the no.
142857 will be formed inside it": the digits of `3/7` are the digits of `1/7` read from the second
place on (`3` is the remainder of `10¹`).

*Faithfulness: FAITHFUL. The diary's observation, checked for every place (an instance of Fact 4).* -/
theorem illustration_fact4 {k : ℕ} (hk : 1 ≤ k) : decDigit 3 7 k = decDigit 1 7 (k + 1) :=
  fact4 (P := 7) (by norm_num) 1 hk

/-- **Diary lines 91–95, illustration of Fact 5 for 7.** "No. of digits in ORV = 6, predecessor of prime
no. 7 = 6, and 6 is a factor of 6, and no. of looped no. = 1 = 6/6."

*Faithfulness: FAITHFUL. The diary's arithmetic, checked.* -/
theorem illustration_fact5_seven : nFn 10 7 ∣ 7 - 1 ∧ (7 - 1) / nFn 10 7 = 1 := by
  rw [nFn_ten_seven]
  constructor <;> norm_num

/-- **Diary lines 101–107 (page 4), illustration of Fact 5 for 13.** "The digits in ORV = 6 (076923) but
the predecessor of 13 = 12. The no. of looped no. = 12/6 = 2 … 076923 and 153846 = 076923 × 2." Also
checked: 2 is not the remainder of any power of 10 on division by 13, so `2/13` is in the second
loop.

*Faithfulness: FAITHFUL. The diary's arithmetic, checked.* -/
theorem illustration_fact5_thirteen :
    ORV 13 = 76923 ∧ (13 - 1) / nFn 10 13 = 2 ∧ 76923 * 2 = 153846 ∧ ∀ j, 10 ^ j % 13 ≠ 2 := by
  have h13 : Nat.Prime 13 := by norm_num
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · unfold ORV
    rw [nFn_ten_thirteen]
    norm_num
  · rw [nFn_ten_thirteen]
  · intro j
    rw [pow_mod_mod_nFn h13 (by norm_num) j, nFn_ten_thirteen]
    have hlt : j % 6 < 6 := Nat.mod_lt _ (by norm_num)
    interval_cases (j % 6) <;> norm_num

end Rediscovery.V1.Ch1
