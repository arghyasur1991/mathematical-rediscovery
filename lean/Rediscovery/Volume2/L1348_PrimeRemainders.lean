import Mathlib
import Rediscovery.Volume1.Ch6_Sec9_Sums
import Rediscovery.Volume1.Ch6_Sec11_FibonacciTest

/-!
# Volume 2, lines 1644–1760: Fibonacci numbers and a prime `P`

Notebook: `diary/volume_2/raw_research_notebook.md` lines 1644–1760. Scan photographs `diary2/page44.jpg`
(lines 1644–1696, dated 2–3 June in the printed planner), `page45.jpg` (lines 1698–1744, 24 June) and the left
page of `page46.jpg` (lines 1736–1760, 24 June).

The passage is the working behind Volume 1 §6.6 (Theorem 2), §6.8 and the first half of §6.11. What it has
that Volume 1 does not:

* the two reflection formulas (Volume 1 §6.8, (ii) and (iii)) are **derived** here, from the formula for the
  sum of two Fibonacci numbers `F_m + F_{m+P}`; Volume 1 states them from "and so on";
* `F_{2P}` leaves the same remainder as `F_P`;
* the prime factors of `F_P`: each is of the form `4k + 1`, hence `F_P` is; and from the remainders of the
  Fibonacci numbers on division by 4, a prime is `6k + 1` or `6k + 5`.

| Notebook | Meaning | Lean |
|---|---|---|
| `F_n`, `n` any integer | Fibonacci number, continued backwards | `Fz n`; `F n` for a whole number `n` (Volume 1) |
| `ᵃR_P`, written `a R_P` | remainder of `a` on division by `P` | `a % P`; an equation between remainders that may be negative is a congruence `≡ … [ZMOD P]` or an equation in `ZMod P` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `R` | `F_{P−1} R_P` | `(F (P - 1) : ZMod P)` |
| `(−1)^m` | `1` if `m` is even, `−1` if odd | `minusOnePow m` (Volume 1) |
-/

namespace Rediscovery.V2.FibPrimeRemainders

open Rediscovery.V1.Ch6

/-! ## Helpers: whole-number and integer indices, and cancelling 2 -/

theorem Fz_pred_cast {P : ℕ} (hP : 0 < P) : Fz ((P : ℤ) - 1) = (F (P - 1) : ℤ) := by
  rw [show (P : ℤ) - 1 = ((P - 1 : ℕ) : ℤ) by omega, Fz_natCast]

theorem Fz_succ_cast (P : ℕ) : Fz ((P : ℤ) + 1) = (F (P + 1) : ℤ) := by
  rw [show (P : ℤ) + 1 = ((P + 1 : ℕ) : ℤ) by push_cast; ring, Fz_natCast]

/-- An odd prime that divides `2x` divides `x`. -/
theorem dvd_of_dvd_two_mul {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) {x : ℤ} (h : (P : ℤ) ∣ 2 * x) :
    (P : ℤ) ∣ x := by
  rcases (Nat.prime_iff_prime_int.mp hP).dvd_or_dvd h with h2 | hx
  · exfalso
    have h2' : P ∣ 2 := by exact_mod_cast h2
    exact hodd ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).mp h2')
  · exact hx

/-! ## The proof that `P` divides `F_{P−1}` or `F_{P+1}` (lines 1644–1664) -/

/-- **Notebook lines 1649–1653 (photograph `page44.jpg`).** "Now, by eqⁿ (i),
`F_1 = F_r F_{2−r} + F_{r−1} F_{1−r}`
⇒ `1 = (−1)^{r−1} F_r F_{r−2} − (−1)^{r−1} (F_{r−1})²`
⇒ `(−1)^{r−1} = F_r F_{r−2} − (F_{r−1})²`
⇒ `(F_{r−1})² = F_r F_{r−2} + (−1)^r`."

Cassini's identity, obtained from the "important theorem" (i) with `m = 1` and the rule for negative
indices. Volume 1 §6.5 gets it from equation (iv) with `n = −1` instead.

*Faithfulness: FAITHFUL. The notebook's four lines.* -/
theorem cassini_from_i (r : ℤ) : Fz (r - 1) ^ 2 = Fz r * Fz (r - 2) + minusOnePow r := by
  -- (i) with m = 1
  have h1 : Fz 1 = Fz r * Fz (2 - r) + Fz (r - 1) * Fz (1 - r) := by
    have h := expansion_ii 1 r
    rw [show (1 : ℤ) + 1 - r = 2 - r by ring] at h
    exact h
  -- F_{2−r} = (−1)^{r−1} F_{r−2} and F_{1−r} = −(−1)^{r−1} F_{r−1}
  have e1 : Fz (2 - r) = minusOnePow (r - 1) * Fz (r - 2) := by
    rw [show 2 - r = -(r - 2) by ring, Fz_neg, show r - 2 - 1 = r - 1 - 2 by ring, minusOnePow_sub,
      minusOnePow_even (⟨1, by norm_num⟩ : Even (2 : ℤ)), mul_one]
  have e2 : Fz (1 - r) = -(minusOnePow (r - 1) * Fz (r - 1)) := by
    rw [show 1 - r = -(r - 1) by ring, Fz_neg, minusOnePow_pred (r - 1)]
    ring
  -- 1 = (−1)^{r−1} F_r F_{r−2} − (−1)^{r−1} (F_{r−1})²
  have line2 : (1 : ℤ)
      = minusOnePow (r - 1) * Fz r * Fz (r - 2) - minusOnePow (r - 1) * Fz (r - 1) ^ 2 := by
    rw [Fz_one, e1, e2] at h1
    linear_combination h1
  -- (−1)^{r−1} = F_r F_{r−2} − (F_{r−1})²
  have hsq := minusOnePow_mul_self (r - 1)
  have line3 : minusOnePow (r - 1) = Fz r * Fz (r - 2) - Fz (r - 1) ^ 2 := by
    linear_combination minusOnePow (r - 1) * line2
      + (Fz r * Fz (r - 2) - Fz (r - 1) ^ 2) * hsq
  -- (F_{r−1})² = F_r F_{r−2} + (−1)^r
  have pred : minusOnePow (r - 1) = -minusOnePow r := minusOnePow_pred r
  linear_combination line3 - pred

/-- **Notebook line 1655 (photograph `page44.jpg`).** "Putting r = P+1, we get
`F_{P−1} F_{P+1} + 1 = (F_P)²`." (`P` odd, so `(−1)^{P+1} = 1`.)

*Faithfulness: FAITHFUL. Substitution in the line before.* -/
theorem putting_r {P : ℕ} (hodd : Odd P) : F (P - 1) * F (P + 1) + 1 = F P ^ 2 := by
  have hpos : 0 < P := hodd.pos
  have h := cassini_from_i ((P : ℤ) + 1)
  have hs : minusOnePow ((P : ℤ) + 1) = 1 := by
    obtain ⟨s, rfl⟩ := hodd
    exact minusOnePow_even ⟨(s : ℤ) + 1, by push_cast; ring⟩
  rw [show (P : ℤ) + 1 - 1 = (P : ℤ) by ring, show (P : ℤ) + 1 - 2 = (P : ℤ) - 1 by ring, hs,
    Fz_natCast, Fz_succ_cast, Fz_pred_cast hpos] at h
  have hz : ((F (P - 1) * F (P + 1) + 1 : ℕ) : ℤ) = ((F P ^ 2 : ℕ) : ℤ) := by
    push_cast
    rw [h]
    ring
  exact_mod_cast hz

/-- **Notebook lines 1645–1646 and 1660–1664 (photograph `page44.jpg`).** "If P is prime and P ≠ 5.
Proof: `F_{P−1} R_P = 1 or 0`. Let `F_{P−1} R_P = R` ∴ `F_{P+1} R_P = 1 − R`
(∵ `P = F(F_{P+1} + F_{P−1} − 1)`) … ∴ `(F_{P−1} F_{P+1} + 1) R_P = (F_{P+1} − F_{P−1})² R_P`
⇒ `(R(1−R) + 1) R_P = (1 − 2R)² R_P` ⇒ `R − R² + 1 = 1 + 4R² − 4R` ⇒ `5R − 5R² = 0`
⇒ `R − R² = 0` or `P = 5` ⇒ `R(1 − R) = 0` ∴ `R = 0`, or, `R = 1` when `P ≠ 5`. Hence, proved."

This is the proof of Theorem 2 of Volume 1 §6.6 (Lucas, 1870s: a prime `p ≠ 2, 5` divides `F_{p−1}` or
`F_{p+1}`). It rests on `P = F(F_{P+1} + F_{P−1} − 1)`, proved in the file before this one (lines 892–927;
Theorem 1 of Volume 1 §6.6, `theorem_1`). `P` must be odd for `(−1)^{P+1} = 1`; the notebook does not say so.

*Faithfulness: FAITHFUL, DETAIL ADDED (`P` odd; that 5 can be cancelled because `P ≠ 5` is prime; that a
product is 0 only if a factor is, again because `P` is prime).* -/
theorem R_zero_or_one {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) (h5 : P ≠ 5) :
    (F (P - 1) : ZMod P) = 0 ∨ (F (P - 1) : ZMod P) = 1 := by
  have := Fact.mk hP
  -- F_{P+1} R_P = 1 − R and F_P R_P = F_{P+1} − F_{P−1} = 1 − 2R
  have h1 := F_succ_prime_zmod hP
  have h2 := F_prime_zmod hP
  -- F_{P−1} F_{P+1} + 1 = (F_P)², read in remainders
  have hc : ((F (P - 1) * F (P + 1) + 1 : ℕ) : ZMod P) = ((F P ^ 2 : ℕ) : ZMod P) := by
    rw [putting_r (hP.odd_of_ne_two hodd)]
  push_cast at hc
  rw [h1, h2] at hc
  -- 5R − 5R² = 0
  have h5R : (5 : ZMod P) * ((F (P - 1) : ZMod P) * (1 - (F (P - 1) : ZMod P))) = 0 := by
    linear_combination hc
  -- P ≠ 5
  have h5ne : (5 : ZMod P) ≠ 0 := by
    intro h0
    have h0' : ((5 : ℕ) : ZMod P) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    exact h5 ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_five).mp h0')
  rcases mul_eq_zero.mp h5R with h | h
  · exact absurd h h5ne
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (by linear_combination -h)

/-- The same in the notebook's words, "`F_{P−1} R_P = 1 or 0`", as remainders. True for `P = 2` as well
(`F_1 = 1`). -/
theorem F_pred_rem {P : ℕ} (hP : P.Prime) (h5 : P ≠ 5) : F (P - 1) % P = 0 ∨ F (P - 1) % P = 1 := by
  by_cases hodd : P = 2
  · subst hodd
    exact Or.inr rfl
  · rcases R_zero_or_one hP hodd h5 with h | h
    · exact Or.inl (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h))
    · right
      have h' : ((F (P - 1) : ℕ) : ZMod P) = ((1 : ℕ) : ZMod P) := by simpa using h
      rw [ZMod.natCast_eq_natCast_iff'] at h'
      rw [h', Nat.mod_eq_of_lt hP.one_lt]

/-- **Notebook line 1649, "(∵ P = F(F_{P±1}))", and Case I of the Proposition (line 1800).** The
conclusion in the form used afterwards: `P` divides `F_{P−1}` (when `R = 0`) or `F_{P+1}` (when `R = 1`).

*Faithfulness: FAITHFUL. Read off `R = 0` or `R = 1` with `F_{P+1} R_P = 1 − R`.* -/
theorem prime_dvd_F_pred_or_succ {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) (h5 : P ≠ 5) :
    P ∣ F (P - 1) ∨ P ∣ F (P + 1) := by
  rcases R_zero_or_one hP hodd h5 with h | h
  · exact Or.inl ((ZMod.natCast_eq_zero_iff _ _).mp h)
  · right
    rw [← ZMod.natCast_eq_zero_iff, F_succ_prime_zmod hP, h, sub_self]

/-! ## `F_{2P}` (lines 1666–1674) -/

/-- **Notebook lines 1666–1674 (photograph `page44.jpg`).** "Now, `F_{2P} = (F_{P+1})² − (F_{P−1})²`
⇒ `F_{2P} R_P = R² − (1−R)² = 2R − 1 = F_P R_P`."

With `R = F_{P−1} R_P` as defined at the top of the page, the middle of this line has `R` and `1 − R` the
wrong way round: `(F_{P+1})² − (F_{P−1})² = (1−R)² − R² = 1 − 2R`, and `F_P R_P = 1 − 2R` (not `2R − 1`).
The two slips cancel and the conclusion `F_{2P} R_P = F_P R_P` is right. It holds for every prime.

*Faithfulness: FAITHFUL for the conclusion; the two middle expressions are CORRECTED (signs).* -/
theorem F_two_mul_prime {P : ℕ} (hP : P.Prime) :
    (F (2 * P) : ZMod P) = (1 - (F (P - 1) : ZMod P)) ^ 2 - (F (P - 1) : ZMod P) ^ 2
      ∧ (F (2 * P) : ZMod P) = 1 - 2 * (F (P - 1) : ZMod P)
      ∧ (F (2 * P) : ZMod P) = (F P : ZMod P) := by
  have h1 := F_succ_prime_zmod hP
  have h2 := F_prime_zmod hP
  -- F_{2P} = (F_{P+1})² − (F_{P−1})²
  have hz : (F (2 * P) : ℤ) = (F (P + 1) : ℤ) ^ 2 - (F (P - 1) : ℤ) ^ 2 := by
    have h := F_two_mul_sq_int (P : ℤ)
    rw [show 2 * (P : ℤ) = ((2 * P : ℕ) : ℤ) by push_cast; ring, Fz_natCast, Fz_succ_cast,
      Fz_pred_cast hP.pos] at h
    exact h
  have hc := congrArg (Int.cast : ℤ → ZMod P) hz
  push_cast at hc
  rw [h1] at hc
  refine ⟨hc, ?_, ?_⟩
  · rw [hc]; ring
  · rw [hc, h2]; ring

/-- The middle of the line as written fails for `P = 7`: `R = F_6 R_7 = 1`, so `R² − (1−R)² = 1` and
`2R − 1 = 1`, while `F_14` and `F_7` both leave 6 (that is, `−1 = 1 − 2R`). -/
theorem F_two_mul_prime_signs_example : F 6 % 7 = 1 ∧ F 14 % 7 = 6 ∧ F 7 % 7 = 6 := by
  simp only [F_eq_fib]
  norm_num

/-! ## The periods (line 1674 and the top of the right page of `page44.jpg`) -/

/-- **Notebook line 1674 (photograph `page44.jpg`).** "`P = F(F_{P−1})` ⇒ If `F_P R_P = 1 = F_1 R_P` then
`F_m R_P = F_{m+P−1} R_P = F_{m+n(P−1)} R_P`."

The series starts again after a zero followed by a 1: equation (v) of Volume 1 §6.8 (`rem_v`), where "and so
on" is made an induction.

*Faithfulness: FAITHFUL, DETAIL ADDED (the proof is Volume 1's).* -/
theorem period_pred {P : ℕ} (hP : P.Prime) (h : P ∣ F (P - 1)) (m n : ℤ) :
    Fz (m + n * ((P : ℤ) - 1)) ≡ Fz m [ZMOD P] :=
  rem_v hP h m n

/-- **Notebook, right page of `page44.jpg`, lines 23–24.** "If `P = F(F_{P+1})` ⇒ `F_P R_P = −1 = −F_1 R_P`,
`F_{P+2} R_P = −F_1 R_P` (the last subscript is hard to read), then
`F_m R_P = F_{m+n(2P+2)} R_P = F_{m+2n(P+1)} R_P` where n is any integer."

Equation (vi) of Volume 1 §6.8 (`rem_vi`) with an even multiplier.

*Faithfulness: FAITHFUL, DETAIL ADDED (the proof is Volume 1's).* -/
theorem period_succ {P : ℕ} (hP : P.Prime) (h : P ∣ F (P + 1)) (m n : ℤ) :
    Fz (m + 2 * n * ((P : ℤ) + 1)) ≡ Fz m [ZMOD P] := by
  have h1 := rem_vi hP h m (2 * n)
  rwa [minusOnePow_even ⟨n, by ring⟩, one_mul] at h1

/-! ## The reflection formulas, from the sum of two terms (lines 1680–1698) -/

/-- **Notebook lines 1680–1684 (photograph `page44.jpg`).** "Now,
`F_m + F_{m+P} = [(−1)^{P+1} (F_{m+P} − F_{m−P}) + (F_{m+2P} − F_m)] / [F_{P+1} + F_{P−1} − (1 + (−1)^P)]`
⇒ `(F_m + F_{m+P}) R_P = (F_{m+2P} + F_{m+P} − F_m − F_{m−P}) R_P` (∵ `(F_{P+1} + F_{P−1}) R_P = 1`)
⇒ `2F_m R_P = (F_{m+2P} − F_{m−P}) R_P`."

The formula for a sum of Fibonacci numbers with indices in arithmetic progression (line 1538), used for two
terms with common difference `P`; its denominator leaves remainder 1.

*Faithfulness: FAITHFUL. The two-term formula is `ap_two` of Volume 1 (Step I of §6.9.1); the rest is the
notebook's computation.* -/
theorem two_F_modEq {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) (m : ℤ) :
    2 * Fz m ≡ Fz (m + 2 * P) - Fz (m - P) [ZMOD P] := by
  have hoddP : Odd (P : ℤ) := by exact_mod_cast hP.odd_of_ne_two hodd
  have hsign : minusOnePow ((P : ℤ) - 1) = 1 := minusOnePow_even (hoddP.sub_odd odd_one)
  -- the formula for two terms, r = P
  have h := ap_two m (P : ℤ)
  rw [hsign, one_mul] at h
  -- the denominator F_{P−1} + F_{P+1} − (1 + (−1)^P) leaves remainder 1
  have hD : ((apDenom (P : ℤ) : ℤ) : ZMod P) = 1 := by
    rw [apDenom, hsign, Fz_pred_cast hP.pos, Fz_succ_cast]
    push_cast
    rw [F_succ_prime_zmod hP]
    ring
  rw [← ZMod.intCast_eq_intCast_iff]
  have hc := congrArg (Int.cast : ℤ → ZMod P) h
  push_cast at hc ⊢
  linear_combination hc - ((Fz m : ZMod P) + (Fz (m + P) : ZMod P)) * hD

/-- **Notebook lines 1687–1688.** "⇒ `2F_m R_P = (F_{m+2P} + (−1)^{P−m} F_{P−m}) R_P
= (F_{m+2P} + (−1)^{m−1} F_{P−m}) R_P`": the term `−F_{m−P}` written with a positive index.

*Faithfulness: FAITHFUL. `F_{−n} = (−1)^{n−1} F_n` and `P` odd.* -/
theorem neg_F_sub_prime {P : ℕ} (hoddP : Odd (P : ℤ)) (m : ℤ) :
    -Fz (m - P) = minusOnePow (m - 1) * Fz ((P : ℤ) - m) := by
  rw [show m - (P : ℤ) = -((P : ℤ) - m) by ring, Fz_neg,
    show (P : ℤ) - m - 1 = (P : ℤ) - (m + 1) by ring, minusOnePow_sub, minusOnePow_odd hoddP,
    minusOnePow_succ, minusOnePow_pred]
  ring

theorem two_F_modEq' {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) (m : ℤ) :
    2 * Fz m ≡ Fz (m + 2 * P) + minusOnePow (m - 1) * Fz ((P : ℤ) - m) [ZMOD P] := by
  have hoddP : Odd (P : ℤ) := by exact_mod_cast hP.odd_of_ne_two hodd
  have h := two_F_modEq hP hodd m
  rwa [sub_eq_add_neg, neg_F_sub_prime hoddP] at h

/-- **Notebook lines 1690–1694, upper signs (photograph `page44.jpg`).** "Now
`F_{m+2P} R_P = F_{m+2P−2(P±1)} R_P` (Acc. as `P = F(F_{P±1})`) `= F_{m∓2} R_P`
∴ `(2F_m − F_{m∓2}) R_P = (−1)^{m−1} F_{P−m} R_P` which on simplification gives,
`± F_{m±1} R_P = (−1)^{m−1} F_{P−m} R_P`." Here the case `P = F(F_{P+1})`:
`F_{m+1} R_P = (−1)^{m−1} F_{P−m} R_P`.

Equation (ii) of Volume 1 §6.8 (`rem_ii`). There it is read off the pattern
`F_{q−n} R_P = ±(−1)ⁿ F_n R_P` ("and so on"); here it is derived from the sum of two terms and the period.

*Faithfulness: FAITHFUL. `2F_m − F_{m−2} = F_{m+1}` is the "simplification".* -/
theorem reflect_succ {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) (h : P ∣ F (P + 1)) (m : ℤ) :
    Fz (m + 1) ≡ minusOnePow (m - 1) * Fz ((P : ℤ) - m) [ZMOD P] := by
  -- 2F_m ≡ F_{m+2P} + (−1)^{m−1} F_{P−m}
  have h1 := two_F_modEq' hP hodd m
  -- F_{m+2P} ≡ F_{m+2P−2(P+1)} = F_{m−2}
  have h2 : Fz (m + 2 * P) ≡ Fz (m - 2) [ZMOD P] := by
    have h := rem_two_q_add hP h (m - 2)
    rwa [show 2 * ((P : ℤ) + 1) + (m - 2) = m + 2 * P by ring] at h
  -- 2F_m − F_{m−2} = F_{m+1}
  have r1 : Fz (m + 1) = Fz m + Fz (m - 1) := Fz_add_one m
  have r2 : Fz (m - 2) = Fz m - Fz (m - 1) := Fz_sub_two m
  rw [← ZMod.intCast_eq_intCast_iff] at h1 h2 ⊢
  have c1 := congrArg (Int.cast : ℤ → ZMod P) r1
  have c2 := congrArg (Int.cast : ℤ → ZMod P) r2
  push_cast at h1 h2 c1 c2 ⊢
  linear_combination h1 + h2 + c1 + c2

/-- **Notebook lines 1690–1694, lower signs.** The case `P = F(F_{P−1})`:
`−F_{m−1} R_P = (−1)^{m−1} F_{P−m} R_P`. Equation (iii) of Volume 1 §6.8 (`rem_iii`).

*Faithfulness: FAITHFUL. `F_{m+2P} R_P = F_{m+2} R_P` and `2F_m − F_{m+2} = −F_{m−1}`.* -/
theorem reflect_pred {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) (h : P ∣ F (P - 1)) (m : ℤ) :
    -Fz (m - 1) ≡ minusOnePow (m - 1) * Fz ((P : ℤ) - m) [ZMOD P] := by
  have h1 := two_F_modEq' hP hodd m
  -- F_{m+2P} ≡ F_{m+2P−2(P−1)} = F_{m+2}
  have h2 : Fz (m + 2 * P) ≡ Fz (m + 2) [ZMOD P] := by
    have h := rem_v hP h (m + 2) 2
    rwa [show m + 2 + 2 * ((P : ℤ) - 1) = m + 2 * P by ring] at h
  -- 2F_m − F_{m+2} = −F_{m−1}
  have r1 : Fz (m + 2) = Fz m + Fz (m + 1) := Fz_add_two m
  have r2 : Fz (m + 1) = Fz m + Fz (m - 1) := Fz_add_one m
  rw [← ZMod.intCast_eq_intCast_iff] at h1 h2 ⊢
  have c1 := congrArg (Int.cast : ℤ → ZMod P) r1
  have c2 := congrArg (Int.cast : ℤ → ZMod P) r2
  push_cast at h1 h2 c1 c2 ⊢
  linear_combination h1 + h2 + c1 + c2

/-- The two formulas just derived are equations (ii) and (iii) of Volume 1 §6.8, which Volume 1 reaches by
another road. A check that the statements agree. -/
theorem reflect_succ_agrees_with_volume_1 {P : ℕ} (hP : P.Prime) (h : P ∣ F (P + 1)) (m : ℤ) :
    Fz (m + 1) ≡ minusOnePow (m - 1) * Fz ((P : ℤ) - m) [ZMOD P] := by
  have h1 := (rem_ii hP h m).mul_left (minusOnePow (m - 1))
  rwa [← mul_assoc, minusOnePow_mul_self, one_mul] at h1

/-- **Notebook lines 1695–1699 (photographs `page44.jpg`, `page45.jpg`).** "Putting m = P−m, we get
`(−1)^m F_m R_P = ± F_{P−m±1} R_P`, according as `P = F(F_{P±1})`." Here the upper signs.

*Faithfulness: FAITHFUL. Substitution, with `(−1)^{P−m−1} = (−1)^m` for odd `P`.* -/
theorem reflect_succ' {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) (h : P ∣ F (P + 1)) (m : ℤ) :
    minusOnePow m * Fz m ≡ Fz ((P : ℤ) - m + 1) [ZMOD P] := by
  have hoddP : Odd (P : ℤ) := by exact_mod_cast hP.odd_of_ne_two hodd
  have h1 := reflect_succ hP hodd h ((P : ℤ) - m)
  have hs : minusOnePow ((P : ℤ) - m - 1) = minusOnePow m := by
    rw [show (P : ℤ) - m - 1 = (P : ℤ) - 1 - m by ring, minusOnePow_sub,
      minusOnePow_even (hoddP.sub_odd odd_one), one_mul]
  rw [hs, show (P : ℤ) - ((P : ℤ) - m) = m by ring] at h1
  exact h1.symm

/-- The lower signs: `(−1)^m F_m R_P = −F_{P−m−1} R_P` when `P = F(F_{P−1})`. -/
theorem reflect_pred' {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) (h : P ∣ F (P - 1)) (m : ℤ) :
    minusOnePow m * Fz m ≡ -Fz ((P : ℤ) - m - 1) [ZMOD P] := by
  have hoddP : Odd (P : ℤ) := by exact_mod_cast hP.odd_of_ne_two hodd
  have h1 := reflect_pred hP hodd h ((P : ℤ) - m)
  have hs : minusOnePow ((P : ℤ) - m - 1) = minusOnePow m := by
    rw [show (P : ℤ) - m - 1 = (P : ℤ) - 1 - m by ring, minusOnePow_sub,
      minusOnePow_even (hoddP.sub_odd odd_one), one_mul]
  rw [hs, show (P : ℤ) - ((P : ℤ) - m) = m by ring] at h1
  exact h1.symm

/-- **Notebook lines 1700–1704 (photograph `page45.jpg`).** "When `P = F(F_{P+1})` and `P ≤ m ≤ 2P` then
`F_m R_P = −F_{m−P−1} R_P` (can be obtained by not changing `F_{m−P}` to `(−1)^{m−1} F_{P−m}`)."

The bounds on `m` are not needed.

*Faithfulness: FAITHFUL. From `2F_m R_P = (F_{m+2P} − F_{m−P}) R_P` at `m − 1`, with `F_{m−P}` left as it
is, as the notebook says.* -/
theorem F_sub_prime_succ {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) (h : P ∣ F (P + 1)) (m : ℤ) :
    Fz m ≡ -Fz (m - P - 1) [ZMOD P] := by
  have h1 := two_F_modEq hP hodd (m - 1)
  have h2 : Fz (m - 1 + 2 * P) ≡ Fz (m - 3) [ZMOD P] := by
    have h := rem_two_q_add hP h (m - 3)
    rwa [show 2 * ((P : ℤ) + 1) + (m - 3) = m - 1 + 2 * P by ring] at h
  -- F_{m−3} − 2F_{m−1} = −F_m
  have r1 : Fz (m - 2) = Fz m - Fz (m - 1) := Fz_sub_two m
  have r2 : Fz (m - 3) = Fz (m - 1) - Fz (m - 2) := by
    have h := Fz_sub_two (m - 1)
    rwa [show m - 1 - 2 = m - 3 by ring, show m - 1 - 1 = m - 2 by ring] at h
  rw [show m - 1 - (P : ℤ) = m - P - 1 by ring] at h1
  rw [← ZMod.intCast_eq_intCast_iff] at h1 h2 ⊢
  have c1 := congrArg (Int.cast : ℤ → ZMod P) r1
  have c2 := congrArg (Int.cast : ℤ → ZMod P) r2
  push_cast at h1 h2 c1 c2 ⊢
  linear_combination h1 + h2 - c1 + c2

/-- **Notebook lines 1703–1704.** "If m = P+k, 0 < k < P, then `F_{P+k} R_P = −F_{k−1} R_P`."

Volume 1 §6.8: `F_{q+n} R_P = −F_n R_P` with `q = P + 1` (`rem_q_add_succ`).

*Faithfulness: FAITHFUL. The line before with `m = P + k`.* -/
theorem F_prime_add {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) (h : P ∣ F (P + 1)) (k : ℤ) :
    Fz ((P : ℤ) + k) ≡ -Fz (k - 1) [ZMOD P] := by
  have h1 := F_sub_prime_succ hP hodd h ((P : ℤ) + k)
  rwa [show (P : ℤ) + k - P - 1 = k - 1 by ring] at h1

/-! ## The general condition, first half (lines 1706–1717) -/

/-- **Notebook lines 1707–1709.** "We know, if a and b are consecutive terms of the series,
`a(a+b) − b² = ±1`": Cassini's identity with `a = F_{k−1}`, `b = F_k`. Volume 1 §6.11 (i) (`test_i`).

*Faithfulness: FAITHFUL (Volume 1's proof: the identity of lines 1408–1411 with `F_{k+1} = a + b`).* -/
theorem consecutive_terms (k : ℤ) :
    Fz (k - 1) * (Fz (k - 1) + Fz k) - Fz k ^ 2 = minusOnePow k :=
  test_i k

/-- **Notebook lines 1710–1711.** "⇒ `a = (−b + √(b² + 4b² ± 4)) / 2` (only + since a and b are positive)
⇒ `a = (√(5b² ± 4) − b) / 2`": the quadratic solved for `a`, written without the square root:
`(2a + b)² = 5b² ± 4`. Volume 1 §6.11 (ii) (`test_ii`).

*Faithfulness: FAITHFUL.* -/
theorem quadratic_solved (k : ℤ) : (2 * Fz (k - 1) + Fz k) ^ 2 = 5 * Fz k ^ 2 + 4 * minusOnePow k :=
  test_ii k

/-- **Notebook lines 1713–1714.** "Since a and b ∈ W, `√(5b² ± 4)` ∈ W. This is the required condition":
if `b` is a Fibonacci number then `5b² + 4` or `5b² − 4` is a perfect square. The easy half of the
Fibonacci test (Gessel 1972). Volume 1 §6.11 (`fib_test_necessary`).

*Faithfulness: FAITHFUL.* -/
theorem required_condition (n : ℕ) : ∃ k : ℕ, k ^ 2 = 5 * F n ^ 2 + 4 ∨ k ^ 2 + 4 = 5 * F n ^ 2 :=
  fib_test_necessary n

/-! ## The half index (top of the right page of `page45.jpg`) -/

/-- **Notebook, photograph `page45.jpg`, right page, lines 21–32.** "Now, `(−1)^m F_m R_P = ± F_{P±1−m} R_P`.
Putting m = (P±1)/2, we get `(−1)^{(P±1)/2} F_{(P±1)/2} R_P = ± F_{(P±1)/2} R_P`. Hence, Either,
`F_{(P±1)/2} R_P = 0` ⇒ `P = F(F_{(P±1)/2})` or `(−1)^{(P±1)/2} = ±1`, i.e. either, `(−1)^{(P+1)/2} = 1` or,
`(−1)^{(P−1)/2} = −1` ⇒ `(−1)^{(P+1)/2} = 1` ⇒ `4 = F(P+1)`. ∴ If `4 ≠ F(P+1)`, ⇒ `4 = F(P−1)`,
`P = F(F_{(P±1)/2})` as obtained earlier."

A prime `P ≡ 1 (mod 4)` divides `F_{q/2}`, where `q` is whichever of `P ± 1` has `P ∣ F_q` (Lucas; Lehmer).
This is the "special case" of Volume 1 §6.8 (`prime_dvd_F_half`). The proof here uses the reflection
formulas as derived in this notebook.

*Faithfulness: FAITHFUL, DETAIL ADDED. When the two signs differ the equation says `2 F_{(P±1)/2}` is a
multiple of `P`; the cancellation of 2 (`P` is odd) is made explicit.* -/
theorem half_index {P : ℕ} (hP : P.Prime) (h4 : 4 ∣ P - 1) {q : ℕ} (hq : q = P + 1 ∨ q = P - 1)
    (h : P ∣ F q) : P ∣ F (q / 2) := by
  have hP2 := hP.two_le
  obtain ⟨t, ht⟩ := h4
  have hodd : P ≠ 2 := by omega
  have key : (P : ℤ) ∣ 2 * (F (q / 2) : ℤ) := by
    rcases hq with rfl | rfl
    · -- q = P + 1 = 4t + 2; m = 2t + 1 is odd, so (−1)^m = −1, and the sign on the right is +
      have hn : (P + 1) / 2 = 2 * t + 1 := by omega
      have hi := reflect_succ' hP hodd h ((2 * t + 1 : ℕ) : ℤ)
      rw [show (P : ℤ) - ((2 * t + 1 : ℕ) : ℤ) + 1 = ((2 * t + 1 : ℕ) : ℤ) by omega,
        minusOnePow_natCast, Fz_natCast, Odd.neg_one_pow ⟨t, rfl⟩] at hi
      rw [hn]
      have hd := Int.modEq_iff_dvd.mp hi
      have e : (F (2 * t + 1) : ℤ) - -1 * (F (2 * t + 1) : ℤ) = 2 * (F (2 * t + 1) : ℤ) := by ring
      rwa [e] at hd
    · -- q = P − 1 = 4t; m = 2t is even, so (−1)^m = 1, and the sign on the right is −
      have hn : (P - 1) / 2 = 2 * t := by omega
      have hi := reflect_pred' hP hodd h ((2 * t : ℕ) : ℤ)
      rw [show (P : ℤ) - ((2 * t : ℕ) : ℤ) - 1 = ((2 * t : ℕ) : ℤ) by omega,
        minusOnePow_natCast, Fz_natCast, Even.neg_one_pow ⟨t, by ring⟩] at hi
      rw [hn]
      have hd := Int.modEq_iff_dvd.mp hi.symm
      have e : 1 * (F (2 * t) : ℤ) - -(F (2 * t) : ℤ) = 2 * (F (2 * t) : ℤ) := by ring
      rwa [e] at hd
  have key' := dvd_of_dvd_two_mul hP hodd key
  exact_mod_cast key'

/-- **Notebook, photograph `page45.jpg`, right page, line 24.** "i.e. either, `(−1)^{(P+1)/2} = 1` or,
`(−1)^{(P−1)/2} = −1` ⇒ `(−1)^{(P+1)/2} = 1` ⇒ `4 = F(P+1)`." Volume 1 §6.8 (`neg_one_pow_half`).

*Faithfulness: FAITHFUL, DETAIL ADDED (Volume 1's proof).* -/
theorem signs_agree_iff {P : ℕ} (hodd : Odd P) :
    ((-1 : ℤ) ^ ((P + 1) / 2) = 1 ↔ 4 ∣ P + 1) ∧ ((-1 : ℤ) ^ ((P - 1) / 2) = -1 ↔ 4 ∣ P + 1) :=
  neg_one_pow_half hodd

/-- `L_{2h} = L_h² − 2(−1)^h`, where `L_h = F_{h−1} + F_{h+1}` (the notebook's `c`). Not in the notebook; a
step of `four_dvd_of_dvd_F_half`. -/
theorem lucas_double (h : ℤ) : cLucas (2 * h) = cLucas h ^ 2 - 2 * minusOnePow h := by
  have a := F_mul_c (h - 1) h
  have b := F_mul_c (h + 1) h
  rw [show h - 1 - h = -1 by ring, Fz_neg_one, show h - 1 + h = 2 * h - 1 by ring] at a
  rw [show h + 1 - h = 1 by ring, Fz_one, show h + 1 + h = 2 * h + 1 by ring] at b
  rw [cLucas, cLucas]
  linear_combination -a - b

/-- **The converse that the notebook uses on the next page (line 1736: "∴ `P_1 = F(F_{(P_1±1)/2})`
∴ `4 = F(P_1 − 1)`").** If an odd prime `P` divides `F_{q/2}`, where `q = P ± 1` and `P ∣ F_q`, then
`4 = F(P − 1)`.

**GAP IN THE NOTEBOOK.** What the notebook derived is an "either … or": either `P = F(F_{(P±1)/2})`, or
`4 = F(P+1)`. That gives `4 ≠ F(P+1) ⇒ P = F(F_{(P±1)/2})`, but not the converse, because the two
alternatives are not shown to exclude each other. (The line "Conversely, If 4 = F(P−1), then P = F(F_k) only
if k = F((P±1)/2)" on the page is not this converse either.) The converse is true, and is proved here from
the notebook's own identities: `c² = 5F_h² + 4(−1)^h` for `c = F_{h−1} + F_{h+1}` (Volume 1,
`cLucas_sq`, a form of line 1470), `F_{q−1} R_P = ∓1`, and the doubling rule above.

*Faithfulness: GAP FILLED (from the diaries' own identities; the argument is not in the notebook).* -/
theorem four_dvd_of_dvd_F_half {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) {q : ℕ}
    (hq : q = P + 1 ∨ q = P - 1) (h : P ∣ F q) (hh : P ∣ F (q / 2)) : 4 ∣ P - 1 := by
  have hP2 := hP.two_le
  obtain ⟨s, hs⟩ := hP.odd_of_ne_two hodd
  obtain ⟨k, hk⟩ : ∃ k, q = 2 * k := by
    rcases hq with rfl | rfl
    · exact ⟨s + 1, by omega⟩
    · exact ⟨s, by omega⟩
  have hk2 : q / 2 = k := by omega
  rw [hk2] at hh
  have hqz : (q : ℤ) = (P : ℤ) + 1 ∨ (q : ℤ) = (P : ℤ) - 1 := by
    rcases hq with rfl | rfl
    · left; push_cast; ring
    · right; omega
  have hdq : (P : ℤ) ∣ Fz (q : ℤ) := by rw [Fz_natCast]; exact_mod_cast h
  have hdk : (P : ℤ) ∣ Fz (k : ℤ) := by rw [Fz_natCast]; exact_mod_cast hh
  -- L_q = 2F_{q−1} + F_q leaves the remainder of 2(P − q)
  have h1 := Fz_q_sub_one_modEq hP hqz hdq
  have hLq : cLucas (q : ℤ) ≡ 2 * ((P : ℤ) - q) [ZMOD P] := by
    rw [cLucas_eq]
    have h2 := (h1.mul_left 2).add hdq.modEq_zero_int
    rwa [add_zero] at h2
  -- L_q = L_k² − 2(−1)^k = 5F_k² + 2(−1)^k leaves the remainder of 2(−1)^k
  have hLq' : cLucas (q : ℤ) ≡ 2 * minusOnePow (k : ℤ) [ZMOD P] := by
    have e : cLucas (q : ℤ) = 2 * minusOnePow (k : ℤ) + 5 * Fz (k : ℤ) ^ 2 := by
      rw [show (q : ℤ) = 2 * (k : ℤ) by rw [hk]; push_cast; ring, lucas_double, cLucas_sq]
      ring
    rw [e]
    have h0 : 5 * Fz (k : ℤ) ^ 2 ≡ 0 [ZMOD P] :=
      (Dvd.dvd.mul_left (dvd_pow hdk two_ne_zero) 5).modEq_zero_int
    have h2 := (Int.ModEq.refl (2 * minusOnePow (k : ℤ))).add h0
    rwa [add_zero] at h2
  -- so (−1)^k = P − q
  have hdiv : (P : ℤ) ∣ 2 * (((P : ℤ) - q) - minusOnePow (k : ℤ)) := by
    have h3 := Int.modEq_iff_dvd.mp (hLq'.symm.trans hLq)
    rwa [← mul_sub] at h3
  have hdiv' := dvd_of_dvd_two_mul hP hodd hdiv
  have he := minusOnePow_eq_or (k : ℤ)
  have heq : ((P : ℤ) - q) - minusOnePow (k : ℤ) = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd hdiv'
    rw [abs_lt]
    rcases he with he | he <;> rcases hqz with hz | hz <;> rw [he, hz] <;> constructor <;> omega
  rw [minusOnePow_natCast] at heq
  rcases hq with rfl | rfl
  · -- q = P + 1: (−1)^k = −1, k is odd
    have hneg : (-1 : ℤ) ^ k = -1 := by
      have : ((P + 1 : ℕ) : ℤ) = (P : ℤ) + 1 := by push_cast; ring
      rw [this] at heq
      linarith
    obtain ⟨u, hu⟩ := (neg_one_pow_eq_neg_one_iff_odd (by norm_num)).mp hneg
    exact ⟨u, by omega⟩
  · -- q = P − 1: (−1)^k = 1, k is even
    have hpos : (-1 : ℤ) ^ k = 1 := by
      have : ((P - 1 : ℕ) : ℤ) = (P : ℤ) - 1 := by omega
      rw [this] at heq
      linarith
    obtain ⟨u, hu⟩ := (neg_one_pow_eq_one_iff_even (by norm_num)).mp hpos
    exact ⟨u, by omega⟩

/-- The two directions together: for an odd prime `P` that divides `F_q`, `q = P ± 1`,
`P = F(F_{q/2})` exactly when `4 = F(P − 1)`. -/
theorem half_index_iff {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) {q : ℕ} (hq : q = P + 1 ∨ q = P - 1)
    (h : P ∣ F q) : P ∣ F (q / 2) ↔ 4 ∣ P - 1 :=
  ⟨four_dvd_of_dvd_F_half hP hodd hq h, fun h4 => half_index hP h4 hq h⟩

/-- **Notebook, photograph `page45.jpg`, right page, lines 28–31.** "∴ If `4 = F(P−1)`, and `P = F(F_k)` then
`k = F((P±1)/2)`. Conversely, If `4 = F(P−1)`, then `P = F(F_k)` only if `k = F((P±1)/2)`."

As written (for every `k` with `P = F(F_k)`) this is false: `13 = F(F_14)`, `4 = F(12)`, and 14 is a factor
of neither `7` nor `6` (`half_index_claim_false`). It is true for the **least** such `k`, which is how the
notebook uses it on the next page. That reading needs the fact that the indices `k` with `P = F(F_k)` are
exactly the multiples of the least one; the notebook asserts this in its "leading prime factor" passage
(lines 876–880, the file before this one). Here it is taken from the library (`Nat.fib_gcd`).

*Faithfulness: CORRECTED (`k` least). Proved with the library's `gcd(F_m, F_n) = F_{gcd(m, n)}`.* -/
theorem least_index_dvd_half {P : ℕ} (hP : P.Prime) (h4 : 4 ∣ P - 1) {q : ℕ}
    (hq : q = P + 1 ∨ q = P - 1) (h : P ∣ F q) {k : ℕ} (hk0 : 0 < k) (hk : P ∣ F k)
    (hmin : ∀ j, 0 < j → j < k → ¬ P ∣ F j) : k ∣ q / 2 := by
  have hh := half_index hP h4 hq h
  have hg : P ∣ F (Nat.gcd k (q / 2)) := by
    rw [F_eq_fib, Nat.fib_gcd]
    exact Nat.dvd_gcd (by rwa [← F_eq_fib]) (by rwa [← F_eq_fib])
  have hgpos : 0 < Nat.gcd k (q / 2) := Nat.gcd_pos_of_pos_left _ hk0
  have hgle : Nat.gcd k (q / 2) ≤ k := Nat.le_of_dvd hk0 (Nat.gcd_dvd_left _ _)
  rcases Nat.lt_or_ge (Nat.gcd k (q / 2)) k with hlt | hge
  · exact absurd hg (hmin _ hgpos hlt)
  · have heq : Nat.gcd k (q / 2) = k := le_antisymm hgle hge
    rw [← heq]
    exact Nat.gcd_dvd_right _ _

/-- The claim as written fails for `P = 13`, `k = 14`. -/
theorem half_index_claim_false :
    Nat.Prime 13 ∧ 4 ∣ 13 - 1 ∧ 13 ∣ F 14 ∧ ¬ 14 ∣ (13 + 1) / 2 ∧ ¬ 14 ∣ (13 - 1) / 2 := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
  rw [F_eq_fib]
  norm_num

/-! ## The prime factors of `F_P` (lines 1735–1753) -/

/-- **Notebook lines 1735–1738 (photograph `page45.jpg`).** "Now, we know If P is a prime no. then
`P = F(F_{P±1})`. Now, if `P_1 = F(F_P)`, `P_1` ∈ Prime then `P = F(P_1 ± 1)` (Here ± does not depend on
`F_P R_P`)."

A prime factor `P_1` of `F_P` (`P` prime) has `P_1 ≡ ±1 (mod P)`: classical (Lucas). The notebook gives no
argument on this page; it is the "leading prime factor theorem" of lines 881–889 (the file before this one)
applied to `F_P`. **As written it fails for `P = P_1 = 5`** (`5 = F(F_5)`, and 5 is a factor of neither 4 nor
6): see `prime_factor_claim_false_at_five`. More precisely, `P` divides that one of `P_1 ± 1` which is the
index `q` with `P_1 = F(F_q)`.

*Faithfulness: CORRECTED (`P_1 ≠ 5`). No proof in this file; proved from Theorem 2 for `P_1` and the
library's `gcd(F_m, F_n) = F_{gcd(m, n)}`.* -/
theorem prime_dvd_index {P P₁ : ℕ} (hP : P.Prime) (hP₁ : P₁.Prime) (h5 : P₁ ≠ 5) (hd : P₁ ∣ F P) :
    ∃ q, (q = P₁ + 1 ∨ q = P₁ - 1) ∧ P₁ ∣ F q ∧ P ∣ q := by
  -- if P₁ divides F_q as well, it divides F_{gcd(P, q)}, and the gcd is 1 or P
  have key : ∀ q, P₁ ∣ F q → P ∣ q := by
    intro q hq
    have hg : P₁ ∣ F (Nat.gcd P q) := by
      rw [F_eq_fib, Nat.fib_gcd]
      exact Nat.dvd_gcd (by rwa [← F_eq_fib]) (by rwa [← F_eq_fib])
    rcases (Nat.dvd_prime hP).mp (Nat.gcd_dvd_left P q) with h1 | hPg
    · rw [h1, F_one] at hg
      exact absurd (Nat.dvd_one.mp hg) hP₁.one_lt.ne'
    · rw [← hPg]
      exact Nat.gcd_dvd_right P q
  by_cases h2 : P₁ = 2
  · subst h2
    have h3 : 2 ∣ F 3 := ⟨1, rfl⟩
    exact ⟨3, Or.inl rfl, h3, key 3 h3⟩
  · rcases theorem_2 hP₁ h2 h5 with h | h
    · exact ⟨P₁ - 1, Or.inr rfl, h, key _ h⟩
    · exact ⟨P₁ + 1, Or.inl rfl, h, key _ h⟩

/-- The statement in the notebook's form: `P = F(P_1 ± 1)`. -/
theorem prime_dvd_prime_factor_pm_one {P P₁ : ℕ} (hP : P.Prime) (hP₁ : P₁.Prime) (h5 : P₁ ≠ 5)
    (hd : P₁ ∣ F P) : P ∣ P₁ + 1 ∨ P ∣ P₁ - 1 := by
  obtain ⟨q, hq, -, hPq⟩ := prime_dvd_index hP hP₁ h5 hd
  rcases hq with rfl | rfl
  · exact Or.inl hPq
  · exact Or.inr hPq

/-- The exception: `5 = F(F_5)`, but 5 is a factor of neither `5 + 1` nor `5 − 1`. -/
theorem prime_factor_claim_false_at_five : 5 ∣ F 5 ∧ ¬ 5 ∣ 5 + 1 ∧ ¬ 5 ∣ 5 - 1 := by
  refine ⟨⟨1, rfl⟩, by norm_num, by norm_num⟩

/-- **Notebook lines 1736–1753 (photographs `page45.jpg`, `page46.jpg`).** "∵ `P = F(P_1 ± 1)`
⇒ `P = F((P_1 ± 1)/2)` (∵ `P_1 ± 1` is even) ∴ `P_1 = F(F_{(P_1±1)/2})` ∴ `4 = F(P_1 − 1)`. If `P_1`, `P_2`
etc. are the prime factors of `F_P`, `4 = F(P_1 − 1) = F(P_2 − 1)` …"

Every prime factor of `F_P` is of the form `4k + 1`, for a prime `P ≠ 3` (`F_3 = 2`). Classical: for odd `n`,
`F_n` is a sum of two squares with no common factor (the notebook's own line 1622), so its odd prime factors
are `4k + 1`. The notebook's road is different: `P` divides the half index `(P_1 ± 1)/2`, so `P_1` divides
`F_{(P_1±1)/2}`, so `4 = F(P_1 − 1)`. The last step is the converse that the notebook does not prove
(`four_dvd_of_dvd_F_half`).

*Faithfulness: GAP FILLED (the last step). The notebook's chain of steps otherwise; `P ≠ 3` and the case
`P_1 = 5` are added.* -/
theorem prime_factor_mod_four {P P₁ : ℕ} (hP : P.Prime) (h3 : P ≠ 3) (hP₁ : P₁.Prime)
    (hd : P₁ ∣ F P) : 4 ∣ P₁ - 1 := by
  by_cases h5 : P₁ = 5
  · subst h5
    exact ⟨1, rfl⟩
  -- P = F(P₁ ± 1), with q the index of P₁
  obtain ⟨q, hq, hdq, hPq⟩ := prime_dvd_index hP hP₁ h5 hd
  -- P₁ is odd: 2 is a factor of F_P only for P = 3
  have h2 : P₁ ≠ 2 := by
    rintro rfl
    rcases hq with rfl | rfl
    · exact h3 ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_three).mp hPq)
    · exact hP.one_lt.ne' (Nat.dvd_one.mp hPq)
  -- P is odd: F_2 = 1 has no prime factor
  have hPodd : P ≠ 2 := by
    rintro rfl
    exact hP₁.one_lt.ne' (Nat.dvd_one.mp hd)
  -- P₁ ± 1 is even, so P = F((P₁ ± 1)/2)
  obtain ⟨s, hs⟩ := hP₁.odd_of_ne_two h2
  have hqeven : 2 * (q / 2) = q := by
    rcases hq with rfl | rfl <;> omega
  have hPh : P ∣ q / 2 := by
    have h' : P ∣ 2 * (q / 2) := by rw [hqeven]; exact hPq
    rcases (Nat.Prime.dvd_mul hP).mp h' with h'' | h''
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).mp h'') hPodd
    · exact h''
  -- ∴ P₁ = F(F_{(P₁±1)/2}), because F_P = F(F_{(P₁±1)/2})
  have hdh : P₁ ∣ F (q / 2) := by
    obtain ⟨c, hc⟩ := hPh
    rw [hc]
    exact dvd_trans hd (F_dvd_F_mul P c)
  -- ∴ 4 = F(P₁ − 1)
  exact four_dvd_of_dvd_F_half hP₁ h2 hq hdq hdh

/-- A number all of whose prime factors are of the form `4k + 1` is of that form. -/
theorem mod_four_of_prime_factors :
    ∀ n : ℕ, 0 < n → (∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1) → n % 4 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hp
    by_cases h1 : n = 1
    · rw [h1]
    · have hpr := Nat.minFac_prime h1
      have hdvd := Nat.minFac_dvd n
      obtain ⟨c, hc⟩ := hdvd
      have hcpos : 0 < c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · rw [h0, mul_zero] at hc; omega
        · exact h0
      have hclt : c < n := by
        have h2 := hpr.two_le
        nlinarith
      have hcmod : c % 4 = 1 :=
        ih c hclt hcpos fun p hpp hpc => hp p hpp (hc ▸ Dvd.dvd.mul_left hpc _)
      have hpmod : n.minFac % 4 = 1 := hp _ hpr (Nat.minFac_dvd n)
      rw [hc, Nat.mul_mod, hpmod, hcmod]

/-- **Notebook line 1753 (photograph `page46.jpg`).** "∴ `4 = F(F_P − 1)`, if P is prime."

Exception `P = 3` (`F_3 = 2`), which the notebook gives two lines later for the conclusion drawn from this.

*Faithfulness: FAITHFUL, DETAIL ADDED (a product of numbers `4k + 1` is of that form: an induction; the
exception `P = 3`). It rests on the gap of the line before.* -/
theorem F_prime_mod_four {P : ℕ} (hP : P.Prime) (h3 : P ≠ 3) : F P % 4 = 1 := by
  refine mod_four_of_prime_factors (F P) (F_pos hP.pos) fun p hp hd => ?_
  have h4 := prime_factor_mod_four hP h3 hp hd
  have h2 := hp.two_le
  obtain ⟨c, hc⟩ := h4
  omega

/-! ## The remainders on division by 4, and primes of the form `6k ± 1` (lines 1754–1760) -/

/-- **Notebook lines 1754–1755.** "We know R-series of 4 in Fibonacci nos is 1, 1, 2, 3, 1, 0, 1, 1 …":
the remainders of `F_1, F_2, …, F_8` on division by 4. -/
theorem R_series_of_four :
    (List.range 8).map (fun i => F (i + 1) % 4) = [1, 1, 2, 3, 1, 0, 1, 1] := by
  simp only [F_eq_fib]
  decide

/-- **Notebook line 1757.** "∴ `F_k R_4 = F_{k+6} R_4`": the remainders repeat with period 6 (the Pisano
period of 4).

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook reads it off the list; here from
`F_{k+6} = 5F_k + 8F_{k+1}`.* -/
theorem F_add_six_mod_four (k : ℕ) : F (k + 6) % 4 = F k % 4 := by
  have h2 : F (k + 2) = F k + F (k + 1) := F_add_two k
  have h3 : F (k + 3) = F (k + 1) + F (k + 2) := F_add_two (k + 1)
  have h4 : F (k + 4) = F (k + 2) + F (k + 3) := F_add_two (k + 2)
  have h5 : F (k + 5) = F (k + 3) + F (k + 4) := F_add_two (k + 3)
  have h6 : F (k + 6) = F (k + 4) + F (k + 5) := F_add_two (k + 4)
  omega

theorem F_mod_four_periodic (r t : ℕ) : F (r + 6 * t) % 4 = F r % 4 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show r + 6 * (t + 1) = r + 6 * t + 6 by ring, F_add_six_mod_four, ih]

/-- **Notebook lines 1757–1758.** "where `F_1`, `F_2` and `F_5` gives remainder 1": in each period the
remainder is 1 exactly at the indices `1 + 6k`, `2 + 6k`, `5 + 6k`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the period, then the six cases).* -/
theorem F_mod_four_eq_one_iff (k : ℕ) : F k % 4 = 1 ↔ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 5 := by
  have hk : F k % 4 = F (k % 6) % 4 := by
    have h := F_mod_four_periodic (k % 6) (k / 6)
    rwa [Nat.mod_add_div] at h
  rw [hk]
  have hlt : k % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have e0 : F 0 % 4 = 0 := rfl
  have e1 : F 1 % 4 = 1 := rfl
  have e2 : F 2 % 4 = 1 := rfl
  have e3 : F 3 % 4 = 2 := rfl
  have e4 : F 4 % 4 = 3 := rfl
  have e5 : F 5 % 4 = 1 := rfl
  interval_cases (k % 6) <;> simp_all

/-- **Notebook lines 1758–1760 (photograph `page46.jpg`).** "… and where `F_{1+6k}` and `F_{5+6k}` are odd
terms. ∴ Any prime no. must be of the form `1+6k` or `5+6k`. exception : 3."

The elementary fact that a prime other than 2 and 3 is `6k ± 1`, reached through the Fibonacci numbers:
`F_P` leaves remainder 1 on division by 4, so `P` is `1`, `2` or `5` more than a multiple of 6, and `P` is
odd. The prime 2 is an exception as well (it is the index `2 + 6·0`); the notebook's "odd terms" leaves it
out without saying so.

*Faithfulness: FAITHFUL, DETAIL ADDED (the exception 2). It rests on `F_prime_mod_four`, and so on the gap
filled there.* -/
theorem prime_mod_six {P : ℕ} (hP : P.Prime) (h2 : P ≠ 2) (h3 : P ≠ 3) : P % 6 = 1 ∨ P % 6 = 5 := by
  have h := (F_mod_four_eq_one_iff P).mp (F_prime_mod_four hP h3)
  obtain ⟨s, hs⟩ := hP.odd_of_ne_two h2
  omega

end Rediscovery.V2.FibPrimeRemainders
