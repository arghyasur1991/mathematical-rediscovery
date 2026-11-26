import Rediscovery.Volume1.Ch5_Sec1_3_WilsonTest

/-!
# Volume 1, Chapter 5, §5.4 Case I: the remainder of `⌊a` on division by a prime `P`, when `a < P`

Diary: `diary/volume_1/math_research_diary.md` lines 1429–1561 (pages 43–46).

The section finds `⁽⌊(P−n)⁾R_P` in terms of `⌊(n−1)`, applies it to `⌊((P−1)/2)`, and ends with the
remainders of the binomial coefficients `ᴾ⁻¹C_a` and `ᴾ⁻ⁿC_r`.

**The diary's fractions and negative numbers.** On these pages the diary writes remainders of fractions
and of negative numbers, for example `R = (−1)ⁿ/⌊(n−1) R_P`. This is arithmetic modulo `P`: `−1` stands for
`P − 1`, and `R = a/b R_P` means `R·b` and `a` leave the same remainder. In Lean this is arithmetic in
`ZMod P`, the whole numbers modulo `P`. An equation `(x : ZMod P) = (y : ZMod P)` between whole numbers
says exactly `x % P = y % P`; fractions are avoided by multiplying out.

| Diary | Meaning | Lean |
|---|---|---|
| `⌊x` | factorial of `x` | `x !` |
| `ᵃR_b` | remainder of `a` on division by `b` | `a % b` |
| `ᵃR_P = ᵇR_P`, with negatives or fractions | congruence modulo `P` | `(a : ZMod P) = b` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `ⁿC_r` | binomial coefficient | `Nat.choose n r` |
| `R_n`, `ᵐN_P` | remainder of `mⁿ`; the n-function | `Rn m P n`, `nFn m P` |
| `(P−2)(P−3)…(P−n+1)` | a product of consecutive numbers going down | `Nat.descFactorial` |
-/

open scoped Nat

namespace Rediscovery.V1.Ch5

open Rediscovery.V1 Rediscovery.V1.Ch2

/-! ## Small tools: passing between remainders and `ZMod P` -/

/-- A whole number below `P` that is `1` modulo `P` is `1`. -/
theorem eq_one_of_cast_eq_one {P r : ℕ} (hP : P.Prime) (hr : r < P) (h : (r : ZMod P) = 1) : r = 1 := by
  have h1 : (r : ZMod P) = ((1 : ℕ) : ZMod P) := by simpa using h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hP.one_lt] at h1
  exact h1

/-- A whole number below `P` that is `−1` modulo `P` is `P − 1`. -/
theorem eq_pred_of_cast_eq_neg_one {P r : ℕ} (hP : P.Prime) (hr : r < P) (h : (r : ZMod P) = -1) :
    r = P - 1 := by
  have h1 : (r : ZMod P) = ((P - 1 : ℕ) : ZMod P) := by
    rw [h, Nat.cast_sub hP.one_le, ZMod.natCast_self]
    simp
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr,
    Nat.mod_eq_of_lt (by have := hP.pos; omega)] at h1
  exact h1

/-- **The test of §5.3 in `ZMod P`:** `⁽⌊(P−2)⁾R_P = 1`. -/
theorem cast_factorial_sub_two {P : ℕ} (hP : P.Prime) : (((P - 2)! : ℕ) : ZMod P) = 1 := by
  rw [← ZMod.natCast_mod, factorial_sub_two_mod hP]
  simp

/-- **Wilson's theorem in `ZMod P`** (diary line 1556: "⁽⌊(P−1)⁾R_P = P − 1 = −1"). -/
theorem cast_factorial_pred {P : ℕ} (hP : P.Prime) : (((P - 1)! : ℕ) : ZMod P) = -1 := by
  rw [← ZMod.natCast_mod, factorial_pred_mod hP, Nat.cast_sub hP.one_le, ZMod.natCast_self]
  simp

/-- **Theorem 1 (Fermat) in remainder form:** `m^(P−1)` leaves remainder 1. -/
theorem pow_pred_mod {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) : m ^ (P - 1) % P = 1 := by
  have m_pos : 0 < m := Nat.pos_of_ne_zero (fun h0 => hm (h0 ▸ dvd_zero P))
  have h := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ m_pos)).mpr (theorem_1 hP hm)
  rw [Nat.ModEq, Nat.mod_eq_of_lt hP.one_lt] at h
  exact h.symm

/-- `1 + 2 + … + n = n(n+1)/2`, without the division. -/
theorem sum_Icc_id_mul_two (n : ℕ) : (∑ i ∈ Finset.Icc 1 n, i) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]
    ring

/-! ## Case I: `a = P − n < P` (pages 43–44) -/

/-- **Diary lines 1436–1438 (page 43).** "Since P − n < P, P ≠ F(⌊(P−n)). ∴ R ≠ 0."

*Faithfulness:* `FAITHFUL`. The diary's reason (a prime does not divide a product of smaller numbers),
quoted from the library. -/
theorem not_dvd_factorial_sub {P n : ℕ} (hP : P.Prime) (hn : 0 < n) : ¬ P ∣ (P - n)! := by
  rw [hP.dvd_factorial]
  have := hP.pos
  omega

/-- The same in `ZMod P`: the factorial of a number below `P` is not `0` modulo `P`. -/
theorem cast_factorial_ne_zero {P a : ℕ} (hP : P.Prime) (ha : a < P) : ((a ! : ℕ) : ZMod P) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff, hP.dvd_factorial]
  omega

/-- **Diary lines 1448–1451 (page 44).** "Since P does not alter the remainder, we can remove all the 'P's
… Since there are n − 2 terms, we have … (−1)^(n−2) ⌊(n−1)."

In general: a product of `k` consecutive numbers going down from `P − c` leaves the same remainder as
`(−1)ᵏ` times the product of `k` consecutive numbers going up from `c`:
`(P−c)(P−c−1)…(P−c−k+1) ≡ (−1)ᵏ · c(c+1)…(c+k−1)`.

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The diary removes the `P`s from the product in one step; here it is
done one factor at a time (induction on the number of factors). -/
theorem removing_Ps {P : ℕ} : ∀ k c : ℕ, c + k ≤ P →
    (((P - c).descFactorial k : ℕ) : ZMod P) = (-1) ^ k * ((c.ascFactorial k : ℕ) : ZMod P) := by
  intro k
  induction k with
  | zero =>
    intro c _
    simp
  | succ k ih =>
    intro c hc
    -- the next factor is P − (c + k), which is −(c + k) modulo P
    rw [Nat.descFactorial_succ, Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_mul, ih c (by omega),
      Nat.sub_sub, Nat.cast_sub (by omega), ZMod.natCast_self]
    push_cast
    ring

/-- **Diary lines 1442–1451 (page 44), the main formula of Case I.** "R = (−1)ⁿ/⌊(n−1) R_P", that is,
`⌊(P−n) · ⌊(n−1) ≡ (−1)ⁿ (mod P)`, for `2 ≤ n ≤ P`.

The diary's steps: `⌊(P−2) = (P−2)(P−3)…(P−n+1) · ⌊(P−n)` and `⁽⌊(P−2)⁾R_P = 1` (the test of §5.3), so
`R` is the inverse of the product; removing the `P`s, the product is `(−2)(−3)…(−(n−1)) =
(−1)^(n−2) ⌊(n−1)`.

This is a known generalization of Wilson's theorem: `(p−n)!(n−1)! ≡ (−1)ⁿ (mod p)`.

*Faithfulness:* `FAITHFUL`. The diary's argument step by step, with `removing_Ps` for the step "remove all the
P's". -/
theorem factorial_sub_mul_factorial_of_two_le {P n : ℕ} (hP : P.Prime) (h2 : 2 ≤ n) (hn : n ≤ P) :
    (((P - n)! : ℕ) : ZMod P) * (((n - 1)! : ℕ) : ZMod P) = (-1) ^ n := by
  -- ⌊(P−2) = ⌊(P−n) · (P−2)(P−3)…(P−n+1); the product has n − 2 terms
  have h1 : (P - n)! * (P - 2).descFactorial (n - 2) = (P - 2)! := by
    have := Nat.factorial_mul_descFactorial (n := P - 2) (k := n - 2) (by omega)
    rwa [show P - 2 - (n - 2) = P - n by omega] at this
  -- removing the P's: the product is (−1)^(n−2) · 2·3·…·(n−1) = (−1)^(n−2) ⌊(n−1)
  have h2' : (((P - 2).descFactorial (n - 2) : ℕ) : ZMod P)
      = (-1) ^ (n - 2) * (((n - 1)! : ℕ) : ZMod P) := by
    rw [removing_Ps (n - 2) 2 (by omega)]
    have := Nat.factorial_mul_ascFactorial 1 (n - 2)
    rw [Nat.factorial_one, one_mul, show 1 + (n - 2) = n - 1 by omega] at this
    rw [this]
  -- ⌊(P−2) leaves remainder 1
  have h3 := congrArg (fun x : ℕ => (x : ZMod P)) h1
  simp only [Nat.cast_mul] at h3
  rw [cast_factorial_sub_two hP, h2'] at h3
  -- (−1)^n = (−1)^(n−2), and its square is 1
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at h3 ⊢
  have hsq : ((-1 : ZMod P) ^ k) * ((-1) ^ k) = 1 := by
    rw [← mul_pow]
    simp
  rw [show k + 2 - 1 = k + 1 by omega] at h3 ⊢
  calc (((P - (k + 2))! : ℕ) : ZMod P) * (((k + 1)! : ℕ) : ZMod P)
      = ((((P - (k + 2))! : ℕ) : ZMod P) * ((-1) ^ k * (((k + 1)! : ℕ) : ZMod P))) * (-1) ^ k := by
        linear_combination (-(((P - (k + 2))! : ℕ) : ZMod P) * (((k + 1)! : ℕ) : ZMod P)) * hsq
    _ = (-1) ^ k := by rw [h3, one_mul]
    _ = (-1) ^ (k + 2) := by rw [pow_add]; simp

/-- **The same formula for all `1 ≤ n ≤ P`** (the diary's range is `0 < n < P`, line 1433).

For `n = 1` the diary's product has no terms and its derivation does not apply; the formula then reads
`⌊(P−1) ≡ −1`, which is the corollary of §5.3 (Wilson's theorem).

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The diary's formula; the case `n = 1`, which the diary's
"n − 2 terms" does not cover, is taken from the corollary of §5.3. -/
theorem factorial_sub_mul_factorial {P n : ℕ} (hP : P.Prime) (h1 : 1 ≤ n) (hn : n ≤ P) :
    (((P - n)! : ℕ) : ZMod P) * (((n - 1)! : ℕ) : ZMod P) = (-1) ^ n := by
  rcases Nat.eq_or_lt_of_le h1 with rfl | h2
  · simp [cast_factorial_pred hP]
  · exact factorial_sub_mul_factorial_of_two_le hP h2 hn

/-- **Diary lines 1453–1455 (page 44), formula (i)**. "Again since ⁽(⌊(n−1))^(P−1)⁾R_P = 1, hence R = (−1)ⁿ
(⌊(n−1))^(P−1)/⌊(n−1) R_P = (−1)ⁿ (⌊(n−1))^(P−2) R_P. This is the required expression for ⁽⌊(P−n)⁾R_P."

*Faithfulness:* `FAITHFUL`. The diary's step: multiply by `(⌊(n−1))^(P−1)`, which is `1` by Theorem 1
(Fermat), and cancel one factor. -/
theorem factorial_sub_eq_pow {P n : ℕ} (hP : P.Prime) (h1 : 1 ≤ n) (hn : n ≤ P) :
    (((P - n)! : ℕ) : ZMod P) = (-1) ^ n * (((n - 1)! : ℕ) : ZMod P) ^ (P - 2) := by
  -- ⁽(⌊(n−1))^(P−1)⁾R_P = 1, by Theorem 1
  have hF : (((n - 1)! : ℕ) : ZMod P) ^ (P - 1) = 1 := by
    have hnd : ¬ P ∣ (n - 1)! := by
      rw [hP.dvd_factorial]
      omega
    exact (zmod_pow_eq_one_iff hP _ _).mpr (pow_pred_mod hP hnd)
  have hi := factorial_sub_mul_factorial hP h1 hn
  have hpow : (((n - 1)! : ℕ) : ZMod P) ^ (P - 1)
      = (((n - 1)! : ℕ) : ZMod P) * (((n - 1)! : ℕ) : ZMod P) ^ (P - 2) := by
    rw [← pow_succ']
    congr 1
    have := hP.two_le
    omega
  calc (((P - n)! : ℕ) : ZMod P)
      = (((P - n)! : ℕ) : ZMod P) * (((n - 1)! : ℕ) : ZMod P) ^ (P - 1) := by rw [hF, mul_one]
    _ = ((((P - n)! : ℕ) : ZMod P) * (((n - 1)! : ℕ) : ZMod P))
          * (((n - 1)! : ℕ) : ZMod P) ^ (P - 2) := by rw [hpow, mul_assoc]
    _ = (-1) ^ n * (((n - 1)! : ℕ) : ZMod P) ^ (P - 2) := by rw [hi]

/-! ## The special case `n = (P+1)/2`: the factorial of `(P−1)/2` (pages 44–45) -/

/-- **Diary lines 1457–1458 (page 44).** "If P − n = n − 1, or n = (P+1)/2, we have
⁽⌊((P−1)/2)⁾R_P = (−1)^((P+1)/2) (⌊((P−1)/2))^(P−2) R_P."

*Faithfulness:* `FAITHFUL`. Formula (ii) with `n = (P+1)/2`, as in the diary. `P` must be odd. -/
theorem half_factorial_eq_pow {P : ℕ} (hP : P.Prime) (hodd : Odd P) :
    ((((P - 1) / 2)! : ℕ) : ZMod P)
      = (-1) ^ ((P + 1) / 2) * ((((P - 1) / 2)! : ℕ) : ZMod P) ^ (P - 2) := by
  obtain ⟨k, rfl⟩ := hodd
  have h := factorial_sub_eq_pow hP (n := k + 1) (by omega) (by omega)
  rw [show 2 * k + 1 - (k + 1) = k by omega, show k + 1 - 1 = k by omega] at h
  rw [show (2 * k + 1 - 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  exact h

/-- **Diary page 44, the line after the special case**. "∴ P = F(⌊((P−1)/2) + (−1)^((P−1)/2)
(⌊((P−1)/2))^(P−2))". The page's next line, "= F((⌊((P−1)/2))^(P−3) + (−1)^((P−1)/2)) … (ii)", is
`half_factorial_pow_sub_three` below.

*Faithfulness:* `FAITHFUL`. The special case with its right side moved to the left; the sign changes because
`(−1)^((P+1)/2) = −(−1)^((P−1)/2)`. -/
theorem half_factorial_add_pow {P : ℕ} (hP : P.Prime) (hodd : Odd P) :
    ((((P - 1) / 2)! : ℕ) : ZMod P)
      + (-1) ^ ((P - 1) / 2) * ((((P - 1) / 2)! : ℕ) : ZMod P) ^ (P - 2) = 0 := by
  have h := half_factorial_eq_pow hP hodd
  obtain ⟨k, rfl⟩ := hodd
  rw [show (2 * k + 1 - 1) / 2 = k by omega] at h ⊢
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, pow_succ] at h
  linear_combination h

/-- **Not a line of the diary.** `(⌊((P−1)/2))² ≡ (−1)^((P+1)/2) (mod P)`: the classical form of the fact above
(a consequence of Wilson's theorem, usually credited to Lagrange; for `P = 4t + 1` it exhibits a square root of
`−1` modulo `P`).

The diary has this with the exponent `P − 3` in place of 2 (see `half_factorial_add_pow` and
`half_factorial_pow_sub_three`). The two forms are equivalent because `R^(P−1) ≡ 1`; the diary does not take
that step. Kept as the classical equivalent; later theorems in this file use it.

*Faithfulness:* not a diary result. The main formula of Case I with `P − n = n − 1`. -/
theorem half_factorial_sq {P : ℕ} (hP : P.Prime) (hodd : Odd P) :
    ((((P - 1) / 2)! : ℕ) : ZMod P) ^ 2 = (-1) ^ ((P + 1) / 2) := by
  obtain ⟨k, rfl⟩ := hodd
  have h := factorial_sub_mul_factorial hP (n := k + 1) (by omega) (by omega)
  rw [show 2 * k + 1 - (k + 1) = k by omega, show k + 1 - 1 = k by omega] at h
  rw [show (2 * k + 1 - 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega, sq]
  exact h

/-- **The classical form in whole numbers, when `(P−1)/2` is even** (`P = 4t + 1`):
`P = F((⌊((P−1)/2))² + 1)`. Not a line of the diary; see `half_factorial_sq`.

*Faithfulness:* not a diary result. A restatement of `half_factorial_sq` without `ZMod`. -/
theorem dvd_half_factorial_sq_add_one {P : ℕ} (hP : P.Prime) (h4 : P % 4 = 1) :
    P ∣ ((P - 1) / 2)! ^ 2 + 1 := by
  have hodd : Odd P := Nat.odd_iff.mpr (by omega)
  have h := half_factorial_sq hP hodd
  have hodd' : Odd ((P + 1) / 2) := Nat.odd_iff.mpr (by omega)
  rw [hodd'.neg_one_pow] at h
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [h]
  ring

/-- **The classical form in whole numbers, when `(P−1)/2` is odd** (`P = 4t + 3`):
`P = F((⌊((P−1)/2))² − 1)`. Not a line of the diary; see `half_factorial_sq`.

*Faithfulness:* not a diary result. A restatement of `half_factorial_sq` without `ZMod`. -/
theorem dvd_half_factorial_sq_sub_one {P : ℕ} (hP : P.Prime) (h4 : P % 4 = 3) :
    P ∣ ((P - 1) / 2)! ^ 2 - 1 := by
  have hodd : Odd P := Nat.odd_iff.mpr (by omega)
  have h := half_factorial_sq hP hodd
  have heven : Even ((P + 1) / 2) := Nat.even_iff.mpr (by omega)
  rw [heven.neg_one_pow] at h
  have hpos : 1 ≤ ((P - 1) / 2)! ^ 2 := Nat.one_le_pow _ _ (Nat.factorial_pos _)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos]
  push_cast
  rw [h]
  ring

/-- **Diary lines 1462–1464 (page 44).** "Let ⁽⌊((P−1)/2)⁾R_P = R. ∴ P = F(R^(P−3) + (−1)^((P−1)/2))", that is,
`R^(P−3) ≡ (−1)^((P+1)/2) (mod P)`. Needs `P ≥ 3`.

*Faithfulness:* `FAITHFUL`. From line 1458 (`R = (−1)^((P+1)/2) R^(P−2)`) by cancelling `R`, as the diary
does. -/
theorem half_factorial_pow_sub_three {P : ℕ} (hP : P.Prime) (hodd : Odd P) :
    ((((P - 1) / 2)! % P : ℕ) : ZMod P) ^ (P - 3) = (-1) ^ ((P + 1) / 2) := by
  have := Fact.mk hP
  rw [ZMod.natCast_mod]
  have h3 : 3 ≤ P := by
    obtain ⟨k, rfl⟩ := hodd
    have := hP.two_le
    omega
  have hR : ((((P - 1) / 2)! : ℕ) : ZMod P) ≠ 0 := cast_factorial_ne_zero hP (by omega)
  have h := half_factorial_eq_pow hP hodd
  have hsq : ((-1 : ZMod P) ^ ((P + 1) / 2)) * ((-1) ^ ((P + 1) / 2)) = 1 := by
    rw [← mul_pow]
    simp
  -- R = ε R^(P−3) R, so 1 = ε R^(P−3), so R^(P−3) = ε
  have hpow : ((((P - 1) / 2)! : ℕ) : ZMod P) ^ (P - 2)
      = ((((P - 1) / 2)! : ℕ) : ZMod P) ^ (P - 3) * ((((P - 1) / 2)! : ℕ) : ZMod P) := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hpow] at h
  have h1 : (1 - (-1) ^ ((P + 1) / 2) * ((((P - 1) / 2)! : ℕ) : ZMod P) ^ (P - 3))
      * ((((P - 1) / 2)! : ℕ) : ZMod P) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · linear_combination (-((((P - 1) / 2)! : ℕ) : ZMod P) ^ (P - 3)) * hsq
      - ((-1 : ZMod P) ^ ((P + 1) / 2)) * h2
  · exact absurd h2 hR

/-- **Diary lines 1466–1474 (page 44).** "If (P−1)/2 is odd, P = F(R^(P−3) − 1). ∴ ᴿN_P = F(P−3). But
ᴿN_P = F(P−1) and P − 3 = P − 1 − 2. ∴ ᴿN_P = F(HCF(P−3, P−1)) = F(2). ∴ R = 1 or P − 1."

For a prime `P = 4t + 3`: `⌊((P−1)/2)` leaves remainder `1` or `P − 1`, i.e. `((P−1)/2)! ≡ ±1 (mod P)`, a
classical consequence of Wilson's theorem. (Which of the two occurs is a deeper question, tied to a class
number: Mordell, 1961. The diary does not address it.)

*Faithfulness:* `FAITHFUL`. The diary's argument through the n-function of `R` and the HCF. (The last
step, from `ᴿN_P = F(2)` to `R = 1 or P − 1`, uses the Chapter 2 fact `eq_one_or_pred_of_sq_mod`.) -/
theorem half_factorial_mod_of_three_mod_four {P : ℕ} (hP : P.Prime) (h4 : P % 4 = 3) :
    ((P - 1) / 2)! % P = 1 ∨ ((P - 1) / 2)! % P = P - 1 := by
  have hodd : Odd P := Nat.odd_iff.mpr (by omega)
  set R := ((P - 1) / 2)! % P with hRdef
  have hRlt : R < P := Nat.mod_lt _ hP.pos
  have hR0 : R ≠ 0 := fun h0 =>
    not_dvd_factorial_sub (n := P - (P - 1) / 2) hP (by omega)
      (by rw [show P - (P - (P - 1) / 2) = (P - 1) / 2 by omega]; exact Nat.dvd_of_mod_eq_zero h0)
  have hRnd : ¬ P ∣ R := fun h => hR0 (Nat.eq_zero_of_dvd_of_lt h hRlt)
  -- P = F(R^(P−3) − 1), because (P+1)/2 is even
  have h1 : R ^ (P - 3) % P = 1 := by
    have h := half_factorial_pow_sub_three hP hodd
    have heven : Even ((P + 1) / 2) := Nat.even_iff.mpr (by omega)
    rw [heven.neg_one_pow] at h
    exact (zmod_pow_eq_one_iff hP R (P - 3)).mp h
  -- ∴ ᴿN_P = F(P − 3); but ᴿN_P = F(P − 1)
  have hd1 : nFn R P ∣ P - 3 := nFn_dvd_of_pow_mod hP hRnd h1
  have hd2 : nFn R P ∣ P - 1 := nFn_dvd_pred hP hRnd
  -- ∴ ᴿN_P = F(HCF(P − 3, P − 1)) = F(2), since P − 3 = P − 1 − 2
  have hd3 : nFn R P ∣ Nat.gcd (P - 3) (P - 1) := Nat.dvd_gcd hd1 hd2
  have hgcd : Nat.gcd (P - 3) (P - 1) ∣ 2 := by
    have h := Nat.dvd_sub (Nat.gcd_dvd_right (P - 3) (P - 1)) (Nat.gcd_dvd_left (P - 3) (P - 1))
    rwa [show P - 1 - (P - 3) = 2 by omega] at h
  have hd4 : nFn R P ∣ 2 := hd3.trans hgcd
  -- so R² leaves remainder 1, and R = 1 or P − 1
  have hsq : R * R % P = 1 := by
    obtain ⟨c, hc⟩ := hd4
    rw [← sq, hc, pow_mul, Nat.pow_mod, pow_nFn_mod hP hRnd, one_pow, Nat.mod_eq_of_lt hP.one_lt]
  exact eq_one_or_pred_of_sq_mod hP (Nat.pos_of_ne_zero hR0) hRlt hsq

/-! ## `(P−1)/2` even: the n-function of `R` is 4 (page 45)

The diary first shows `ᴿN_P = F(4)` and then, "from R-series", that it is not 1 or 2. The second part
uses the first half of the R-series of a number `m` with `ᵐN_P = P − 1`. -/

/-- **Chapter 2, diary line 389 (§2.4 (2)).** "If ᵐN_P is even, R_x + R_{x+n/2} = P": complementary
remainders. Cited on page 45 ("R₁, R₂, …, R_{(P−1)/2} are complements of the other half of the series");
proved here because the shared files do not contain it. -/
theorem Rn_add_half {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (heven : Even (nFn m P)) (x : ℕ) :
    Rn m P (x + nFn m P / 2) = P - Rn m P x := by
  have h1 := Rn_mul m P x (nFn m P / 2)
  rw [Rn_half_eq_pred hP hm heven] at h1
  rw [← h1]
  have h0 : 0 < Rn m P x := Nat.pos_of_ne_zero (pow_mod_ne_zero hP hm x)
  have hlt : Rn m P x < P := Nat.mod_lt _ hP.pos
  -- r(P − 1) = (r − 1)P + (P − r)
  have h2 : Rn m P x * (P - 1) = (P - Rn m P x) + P * (Rn m P x - 1) := by
    zify [(by omega : 1 ≤ P), hlt.le, (by omega : 1 ≤ Rn m P x)]
    ring
  rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- **Diary lines 1491–1494 (page 45).**

Here `n` is the number of remainders in the first half that exceed `(P−1)/2`. The argument is the one of
**Gauss's lemma** (Gauss, 1808), applied to the powers of a primitive root.

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The diary's argument; the step it leaves implicit, that the
"positive" values of the first half are all different and so are exactly `1, …, (P−1)/2`, is made explicit
(two of them equal would mean `R_i = R_j` or `R_i = R_{j+(P−1)/2}` with different indices). -/
theorem prod_first_half {P g : ℕ} (hP : P.Prime) (hg : ¬ P ∣ g) (hfull : nFn g P = P - 1)
    (hodd : Odd P) :
    ((∏ i ∈ Finset.Icc 1 ((P - 1) / 2), Rn g P i : ℕ) : ZMod P) =
      (-1) ^ ((Finset.Icc 1 ((P - 1) / 2)).filter (fun i => (P - 1) / 2 < Rn g P i)).card *
        ((((P - 1) / 2)! : ℕ) : ZMod P) := by
  obtain ⟨h, rfl⟩ := hodd
  rw [show (2 * h + 1 - 1) / 2 = h by omega]
  have hr0 : ∀ i, 0 < Rn g (2 * h + 1) i := fun i => Nat.pos_of_ne_zero (pow_mod_ne_zero hP hg i)
  have hrlt : ∀ i, Rn g (2 * h + 1) i < 2 * h + 1 := fun i => Nat.mod_lt _ hP.pos
  have hfull' : nFn g (2 * h + 1) = 2 * h := by rw [hfull]; omega
  have heven : Even (nFn g (2 * h + 1)) := by rw [hfull']; exact even_two_mul h
  have hhalf : nFn g (2 * h + 1) / 2 = h := by rw [hfull']; omega
  -- the complement of R_k is R_{k+h}
  have hcomp : ∀ k, Rn g (2 * h + 1) (k + h) = 2 * h + 1 - Rn g (2 * h + 1) k := fun k => by
    have := Rn_add_half hP hg heven k
    rwa [hhalf] at this
  -- R_1, …, R_{P−1} are all different
  have inj := Rn_injOn hP hg
  have mem : ∀ k, 1 ≤ k → k ≤ 2 * h → k ∈ (↑(Finset.Icc 1 (nFn g (2 * h + 1))) : Set ℕ) := by
    intro k h1 h2
    rw [hfull']
    simpa using ⟨h1, h2⟩
  -- the "positive value" of a remainder: r itself if r ≤ h, otherwise P − r
  let f : ℕ → ℕ := fun i =>
    if Rn g (2 * h + 1) i ≤ h then Rn g (2 * h + 1) i else 2 * h + 1 - Rn g (2 * h + 1) i
  -- it lies between 1 and h
  have hf_mem : ∀ i, f i ∈ Finset.Icc 1 h := by
    intro i
    have h0 := hr0 i
    have hlt := hrlt i
    simp only [f]
    split_ifs with hc
    · exact Finset.mem_Icc.mpr ⟨h0, hc⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  -- the positive values of R_1, …, R_h are all different
  have hinj : Set.InjOn f (Finset.Icc 1 h : Finset ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    have hlti := hrlt i
    have hltj := hrlt j
    simp only [f] at hij
    split_ifs at hij with hci hcj hcj
    · exact inj (mem i hi.1 (by omega)) (mem j hj.1 (by omega)) hij
    · -- R_i = P − R_j = R_{j+h}: then i = j + h, but i ≤ h
      have := inj (mem i hi.1 (by omega)) (mem (j + h) (by omega) (by omega))
        (hij.trans (hcomp j).symm)
      omega
    · have := inj (mem (i + h) (by omega) (by omega)) (mem j hj.1 (by omega))
        ((hcomp i).trans hij)
      omega
    · have hRij : Rn g (2 * h + 1) i = Rn g (2 * h + 1) j := by omega
      exact inj (mem i hi.1 (by omega)) (mem j hj.1 (by omega)) hRij
  -- so they are exactly 1, …, h, and their product is ⌊h
  have himage : (Finset.Icc 1 h).image f = Finset.Icc 1 h := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr
      exact hf_mem i
    · rw [Finset.card_image_of_injOn hinj]
  have hprodf : ∏ i ∈ Finset.Icc 1 h, f i = h ! := by
    rw [factorial_eq_prod, ← Finset.prod_image (f := fun r => r)
      (fun i hi j hj hij => hinj (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) hij), himage]
  -- each remainder is its positive value, or minus it
  have hsign : ∀ i, ((Rn g (2 * h + 1) i : ℕ) : ZMod (2 * h + 1))
      = (if h < Rn g (2 * h + 1) i then -1 else 1) * ((f i : ℕ) : ZMod (2 * h + 1)) := by
    intro i
    simp only [f]
    by_cases hc : Rn g (2 * h + 1) i ≤ h
    · have hc' : ¬ h < Rn g (2 * h + 1) i := by omega
      simp only [hc, hc', ↓reduceIte, one_mul]
    · have hc' : h < Rn g (2 * h + 1) i := by omega
      simp only [hc, hc', ↓reduceIte]
      rw [Nat.cast_sub (hrlt i).le, ZMod.natCast_self]
      ring
  rw [Nat.cast_prod, Finset.prod_congr rfl (fun i _ => hsign i), Finset.prod_mul_distrib,
    ← Nat.cast_prod, hprodf, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- **Diary lines 1494–1502 (page 45).** "…= R_{1+2+…+(P−1)/2} = R_{(P+1)(P−1)/8}. If 4 = F(P−1),
2 = F(P+1) and (P+1)/2 is odd. ∴ (−1)ⁿ⌊((P−1)/2) R_P = R_{((P−1)/4)·q} where q is odd.
∴ q(P−1)/4 ≠ (P−1)/2, P−1. ∴ (−1)ⁿ⌊((P−1)/2) R_P ≠ (P−1, 1)."

For a prime `P = 4t + 1`: `⌊((P−1)/2)` leaves a remainder different from `1` and from `P − 1`.

*Faithfulness:* `GAP FILLED`. The diary's argument step by step. It again uses a number `m` with
`ᵐN_P = P − 1`, whose existence the diary does not prove (`exists_full_period`, from the library). The
step "the exponent is not (P−1)/2 or P−1, so the remainder is not P−1 or 1" is made explicit with the
n-function: a remainder 1 at exponent `E` forces `P − 1 = F(E)`, a remainder `P − 1` forces
`P − 1 = F(2E)`, and both are impossible because `q` is odd. -/
theorem half_factorial_ne_one_ne_pred {P : ℕ} (hP : P.Prime) (h4 : P % 4 = 1) :
    ((P - 1) / 2)! % P ≠ 1 ∧ ((P - 1) / 2)! % P ≠ P - 1 := by
  -- a number g with ᵍN_P = P − 1
  obtain ⟨g, hg0, hgP, hfull⟩ := exists_full_period hP
  have hg : ¬ P ∣ g := Nat.not_dvd_of_pos_of_lt hg0 hgP
  obtain ⟨t, rfl⟩ : ∃ t, P = 4 * t + 1 := ⟨P / 4, by omega⟩
  have ht : 0 < t := by
    have := hP.two_le
    omega
  have hprod := prod_first_half hP hg hfull ⟨2 * t, by ring⟩
  rw [show (4 * t + 1 - 1) / 2 = 2 * t by omega] at hprod ⊢
  -- the product of the first half is R_{1+2+…+(P−1)/2} = R_E with E = ((P−1)/4)·q, q = (P+1)/2 odd
  have hsum : ∑ i ∈ Finset.Icc 1 (2 * t), i = t * (2 * t + 1) := by
    have := sum_Icc_id_mul_two (2 * t)
    nlinarith
  have hE : ((∏ i ∈ Finset.Icc 1 (2 * t), Rn g (4 * t + 1) i : ℕ) : ZMod (4 * t + 1))
      = ((Rn g (4 * t + 1) (t * (2 * t + 1)) : ℕ) : ZMod (4 * t + 1)) := by
    rw [← ZMod.natCast_mod, prod_Rn, hsum]
  rw [hE] at hprod
  have hRElt : Rn g (4 * t + 1) (t * (2 * t + 1)) < 4 * t + 1 := Nat.mod_lt _ hP.pos
  have hfull' : nFn g (4 * t + 1) = t * 4 := by rw [hfull]; omega
  -- R_E ≠ 1: otherwise P − 1 = 4t would divide E = t·q, so 4 would divide the odd number q
  have hE1 : Rn g (4 * t + 1) (t * (2 * t + 1)) ≠ 1 := by
    intro h1
    have hd := nFn_dvd_of_pow_mod hP hg h1
    rw [hfull'] at hd
    have := Nat.dvd_of_mul_dvd_mul_left ht hd
    omega
  -- R_E ≠ P − 1: otherwise R_{2E} = 1, P − 1 = 4t would divide 2E = 2t·q, so 2 would divide q
  have hE2 : Rn g (4 * t + 1) (t * (2 * t + 1)) ≠ 4 * t + 1 - 1 := by
    intro h2
    have hsq : Rn g (4 * t + 1) (t * (2 * t + 1) + t * (2 * t + 1)) = 1 := by
      rw [← Rn_mul, h2]
      have : (4 * t + 1 - 1) * (4 * t + 1 - 1) = 1 + (4 * t + 1) * (4 * t - 1) := by
        zify [(by omega : 1 ≤ 4 * t + 1), (by omega : 1 ≤ 4 * t)]
        ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hd := nFn_dvd_of_pow_mod hP hg hsq
    rw [hfull', show t * 4 = (2 * t) * 2 by ring,
      show t * (2 * t + 1) + t * (2 * t + 1) = (2 * t) * (2 * t + 1) by ring] at hd
    have := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2 * t) hd
    omega
  -- hence (−1)ⁿ ⌊((P−1)/2) is not ±1, and neither is ⌊((P−1)/2)
  set n := ((Finset.Icc 1 (2 * t)).filter (fun i => 2 * t < Rn g (4 * t + 1) i)).card
  have hlt : (2 * t)! % (4 * t + 1) < 4 * t + 1 := Nat.mod_lt _ hP.pos
  constructor
  · intro h1
    have hc : (((2 * t)! : ℕ) : ZMod (4 * t + 1)) = 1 := by
      rw [← ZMod.natCast_mod, h1]
      simp
    rw [hc, mul_one] at hprod
    rcases neg_one_pow_eq_or (ZMod (4 * t + 1)) n with hn | hn
    · exact hE1 (eq_one_of_cast_eq_one hP hRElt (hprod.trans hn))
    · exact hE2 (eq_pred_of_cast_eq_neg_one hP hRElt (hprod.trans hn))
  · intro h1
    have hc : (((2 * t)! : ℕ) : ZMod (4 * t + 1)) = -1 := by
      rw [← ZMod.natCast_mod, h1, Nat.cast_sub (by omega), ZMod.natCast_self]
      simp
    rw [hc] at hprod
    rcases neg_one_pow_eq_or (ZMod (4 * t + 1)) n with hn | hn
    · rw [hn] at hprod
      exact hE2 (eq_pred_of_cast_eq_neg_one hP hRElt (by rw [hprod]; ring))
    · rw [hn] at hprod
      exact hE1 (eq_one_of_cast_eq_one hP hRElt (by rw [hprod]; ring))

/-- **Diary lines 1468–1489 and 1468–1504 (page 45).** "If (P−1)/2 is even, from (ii),
P = F(R^(P−3) + 1) = F(R^(2(P−3)) − 1) = … = F(R^(P−5) − 1). ∴ ᴿN_P = F(HCF(P−1, P−5)) = F(4)
(∵ 4 = F(P−1), P − 5 = P − 1 − 4). But it can be proved from R-series that ᴿN_P ≠ 1, 2. ∴ ᴿN_P = 4.
… Hence, if R = ⁽⌊((P−1)/2)⁾R_P, where 4 = F(P−1), then ᴿN_P = 4."

For a prime `P = 4t + 1`, `R = ((P−1)/2)! mod P` has multiplicative order exactly 4: it is a square root of
`−1` modulo `P`.

*Faithfulness:* `GAP FILLED`. The diary's chain of steps. The part "ᴿN_P ≠ 1, 2" is
`half_factorial_ne_one_ne_pred`, which contains the one gap (existence of `m` with `ᵐN_P = P − 1`). -/
theorem nFn_half_factorial_of_one_mod_four {P : ℕ} (hP : P.Prime) (h4 : P % 4 = 1) :
    nFn (((P - 1) / 2)! % P) P = 4 := by
  have hodd : Odd P := Nat.odd_iff.mpr (by omega)
  have h5 : 5 ≤ P := by
    have := hP.two_le
    omega
  obtain ⟨hne1, hnepred⟩ := half_factorial_ne_one_ne_pred hP h4
  set R := ((P - 1) / 2)! % P with hRdef
  have hRlt : R < P := Nat.mod_lt _ hP.pos
  have hR0 : R ≠ 0 := fun h0 =>
    not_dvd_factorial_sub (n := P - (P - 1) / 2) hP (by omega)
      (by rw [show P - (P - (P - 1) / 2) = (P - 1) / 2 by omega]; exact Nat.dvd_of_mod_eq_zero h0)
  have hRnd : ¬ P ∣ R := fun h => hR0 (Nat.eq_zero_of_dvd_of_lt h hRlt)
  -- P = F(R^(P−3) + 1), because (P+1)/2 is odd
  have h1 : (R : ZMod P) ^ (P - 3) = -1 := by
    have h := half_factorial_pow_sub_three hP hodd
    have hodd' : Odd ((P + 1) / 2) := Nat.odd_iff.mpr (by omega)
    rwa [hodd'.neg_one_pow] at h
  -- = F(R^(2(P−3)) − 1)
  have h2 : (R : ZMod P) ^ (2 * (P - 3)) = 1 := by
    rw [mul_comm, pow_mul, h1]
    simp
  -- = F(R^(P−5) − 1), because 2(P−3) = (P−5) + (P−1) and R^(P−1) leaves remainder 1
  have h3 : (R : ZMod P) ^ (P - 5) = 1 := by
    have hF : (R : ZMod P) ^ (P - 1) = 1 := (zmod_pow_eq_one_iff hP R (P - 1)).mpr (pow_pred_mod hP hRnd)
    rw [show 2 * (P - 3) = (P - 5) + (P - 1) by omega, pow_add, hF, mul_one] at h2
    exact h2
  -- ∴ ᴿN_P = F(HCF(P−1, P−5)) = F(4)
  have hd1 : nFn R P ∣ P - 5 := nFn_dvd_of_pow_mod hP hRnd ((zmod_pow_eq_one_iff hP R (P - 5)).mp h3)
  have hd2 : nFn R P ∣ P - 1 := nFn_dvd_pred hP hRnd
  have hd3 : nFn R P ∣ Nat.gcd (P - 1) (P - 5) := Nat.dvd_gcd hd2 hd1
  have hgcd : Nat.gcd (P - 1) (P - 5) ∣ 4 := by
    have h := Nat.dvd_sub (Nat.gcd_dvd_left (P - 1) (P - 5)) (Nat.gcd_dvd_right (P - 1) (P - 5))
    rwa [show P - 1 - (P - 5) = 4 by omega] at h
  have hd4 : nFn R P ∣ 4 := hd3.trans hgcd
  -- "But it can be proved from R-series that ᴿN_P ≠ 1, 2"
  have hpos := nFn_pos hP hRnd
  have hpow := pow_nFn_mod hP hRnd
  have hle : nFn R P ≤ 4 := Nat.le_of_dvd (by norm_num) hd4
  have hn1 : nFn R P ≠ 1 := by
    intro h
    rw [h, pow_one, Nat.mod_eq_of_lt hRlt] at hpow
    exact hne1 hpow
  have hn2 : nFn R P ≠ 2 := by
    intro h
    rw [h, sq] at hpow
    rcases eq_one_or_pred_of_sq_mod hP (Nat.pos_of_ne_zero hR0) hRlt hpow with h' | h'
    · exact hne1 h'
    · exact hnepred h'
  have hn3 : nFn R P ≠ 3 := by
    intro h
    rw [h] at hd4
    omega
  omega

/-! ## Binomial coefficients (page 46) -/

/-- **Diary lines 1508–1512 (page 46).** "Now ⁽⌊(P−n)⁾R_P = (−1)ⁿ/⌊(n−1) R_P. Replacing (n−1) by a, we have
⁽⌊(P−1−a)⁾R_P = −(−1)ᵃ/⌊a R_P. ∴ ⁽⌊(P−1−a)·⌊a⁾R_P = −(−1)ᵃ."

*Faithfulness:* `FAITHFUL`. The diary's substitution `n = a + 1`. -/
theorem factorial_pred_sub_mul_factorial {P a : ℕ} (hP : P.Prime) (ha : a ≤ P - 1) :
    (((P - 1 - a)! : ℕ) : ZMod P) * ((a ! : ℕ) : ZMod P) = -(-1) ^ a := by
  have h := factorial_sub_mul_factorial hP (n := a + 1) (by omega) (by have := hP.pos; omega)
  rw [Nat.add_sub_cancel, show P - (a + 1) = P - 1 - a by omega, pow_succ] at h
  rw [h]
  ring

/-- **Diary lines 1512–1517 (page 46).** "Now, ⁽⌊(P−1)⁾R_P = −1. ∴ ⁽⌊(P−1)/(⌊a ⌊(P−1−a))⁾R_P = ᴾ⁻¹C_a R_P =
−1/(−(−1)ᵃ) = (−1)ᵃ. ∴ If P is prime and a < P − 1 then ᴾ⁻¹C_a R_P = (−1)ᵃ." It also holds for `a = P − 1`.

A known congruence: `C(p−1, a) ≡ (−1)ᵃ (mod p)`.

*Faithfulness:* `FAITHFUL`. The diary's computation: `ᴾ⁻¹C_a · ⌊a · ⌊(P−1−a) = ⌊(P−1)`, with the two
remainders just found. -/
theorem choose_pred {P a : ℕ} (hP : P.Prime) (ha : a ≤ P - 1) :
    ((Nat.choose (P - 1) a : ℕ) : ZMod P) = (-1) ^ a := by
  have h1 := congrArg (fun x : ℕ => (x : ZMod P)) (Nat.choose_mul_factorial_mul_factorial ha)
  simp only [Nat.cast_mul] at h1
  rw [cast_factorial_pred hP] at h1
  have h2 := factorial_pred_sub_mul_factorial hP ha
  have hsq : ((-1 : ZMod P) ^ a) * ((-1) ^ a) = 1 := by
    rw [← mul_pow]
    simp
  -- C · (−(−1)ᵃ) = −1, so C = (−1)ᵃ
  linear_combination (-((Nat.choose (P - 1) a : ℕ) : ZMod P)) * hsq - ((-1 : ZMod P) ^ a) * h1
    + ((-1 : ZMod P) ^ a * ((Nat.choose (P - 1) a : ℕ) : ZMod P)) * h2

/-- **Diary lines 1522–1535 (page 46).** "To find ᴾ⁻ⁿC_a R_P, where a ≤ P − n. … Now
ᴾ⁻¹C_a = ⌊(P−1)/(⌊a ⌊(P−1−a)) = ⌊(P−n)·(P−n+1)(P−n+2)…(P−1) / (⌊a ⌊(P−n−a)·(P−n−a+1)…(P−1−a)).
∴ (−1)ᵃ = ᴾ⁻ⁿC_a R_P · (−1)^(n−1)⌊(n−1) / ((−1)^(n−1)(a+n−1)(a+n−2)…(a+1)) R_P. Removing 'P's and
collecting (−1)s together, (−1)ᵃ = ᴾ⁻ⁿC_a · ⌊(n−1)⌊a/⌊(a+n−1) R_P. ∴ ᴾ⁻ⁿC_a R_P = (−1)ᵃ ᵃ⁺ⁿ⁻¹C_a R_P.
Replacing a by r we get ᴾ⁻ⁿC_r R_P = (−1)ʳ ʳ⁺ⁿ⁻¹C_r R_P if r ≤ P − n." (Quoted from the page.)

In modern terms: `C(p−n, r) ≡ C(−n, r) = (−1)ʳ C(n+r−1, r) (mod p)`, the "negative upper index" rule,
valid modulo `p` because `p − n ≡ −n`.

*Faithfulness:* `FAITHFUL`. The diary's computation line by line: the two products of `n − 1` consecutive
numbers (`A` above, `B` below) have their `P`s removed with `removing_Ps`, and the common factors are
cancelled. -/
theorem choose_sub {P n r : ℕ} (hP : P.Prime) (hn : 1 ≤ n) (hr : r ≤ P - n) (hnP : n ≤ P) :
    ((Nat.choose (P - n) r : ℕ) : ZMod P) = (-1) ^ r * ((Nat.choose (r + n - 1) r : ℕ) : ZMod P) := by
  have := Fact.mk hP
  -- ᴾ⁻¹C_r ⌊r ⌊(P−1−r) = ⌊(P−1) and ᴾ⁻ⁿC_r ⌊r ⌊(P−n−r) = ⌊(P−n)
  have e1 := Nat.choose_mul_factorial_mul_factorial (n := P - 1) (k := r) (by omega)
  have e2 := Nat.choose_mul_factorial_mul_factorial (n := P - n) (k := r) hr
  -- ⌊(P−1) = ⌊(P−n) · A, with A = (P−1)(P−2)…(P−n+1)
  have e3 : (P - n)! * (P - 1).descFactorial (n - 1) = (P - 1)! := by
    have := Nat.factorial_mul_descFactorial (n := P - 1) (k := n - 1) (by omega)
    rwa [show P - 1 - (n - 1) = P - n by omega] at this
  -- ⌊(P−1−r) = ⌊(P−n−r) · B, with B = (P−1−r)(P−2−r)…(P−n−r+1)
  have e4 : (P - n - r)! * (P - 1 - r).descFactorial (n - 1) = (P - 1 - r)! := by
    have := Nat.factorial_mul_descFactorial (n := P - 1 - r) (k := n - 1) (by omega)
    rwa [show P - 1 - r - (n - 1) = P - n - r by omega] at this
  -- removing the P's: A = (−1)^(n−1) ⌊(n−1)
  have e5 : (((P - 1).descFactorial (n - 1) : ℕ) : ZMod P)
      = (-1) ^ (n - 1) * (((n - 1)! : ℕ) : ZMod P) := by
    rw [removing_Ps (n - 1) 1 (by omega)]
    have := Nat.factorial_mul_ascFactorial 0 (n - 1)
    simp only [Nat.factorial_zero, one_mul, zero_add] at this
    rw [this]
  -- removing the P's: B = (−1)^(n−1) (r+1)(r+2)…(r+n−1)
  have e6 : (((P - 1 - r).descFactorial (n - 1) : ℕ) : ZMod P)
      = (-1) ^ (n - 1) * (((r + 1).ascFactorial (n - 1) : ℕ) : ZMod P) := by
    rw [Nat.sub_sub, Nat.add_comm 1 r, removing_Ps (n - 1) (r + 1) (by omega)]
  -- ⌊r · (r+1)(r+2)…(r+n−1) = ⌊(r+n−1) = ʳ⁺ⁿ⁻¹C_r ⌊r ⌊(n−1)
  have e7 : r ! * (r + 1).ascFactorial (n - 1) = (r + n - 1)! := by
    have := Nat.factorial_mul_ascFactorial r (n - 1)
    rwa [show r + (n - 1) = r + n - 1 by omega] at this
  have e8 := Nat.choose_mul_factorial_mul_factorial (n := r + n - 1) (k := r) (by omega)
  rw [show r + n - 1 - r = n - 1 by omega] at e8
  -- the same equations modulo P
  have c1 := congrArg (fun x : ℕ => (x : ZMod P)) e1
  have c2 := congrArg (fun x : ℕ => (x : ZMod P)) e2
  have c3 := congrArg (fun x : ℕ => (x : ZMod P)) e3
  have c4 := congrArg (fun x : ℕ => (x : ZMod P)) e4
  have c7 := congrArg (fun x : ℕ => (x : ZMod P)) e7
  have c8 := congrArg (fun x : ℕ => (x : ZMod P)) e8
  simp only [Nat.cast_mul] at c1 c2 c3 c4 c7 c8
  rw [choose_pred hP (by omega)] at c1
  rw [e5] at c3
  rw [e6] at c4
  -- the factors that will be cancelled are not 0 modulo P
  have hy : (((P - n - r)! : ℕ) : ZMod P) ≠ 0 := cast_factorial_ne_zero hP (by omega)
  have hfr : ((r ! : ℕ) : ZMod P) ≠ 0 := cast_factorial_ne_zero hP (by omega)
  have hfn : (((n - 1)! : ℕ) : ZMod P) ≠ 0 := cast_factorial_ne_zero hP (by omega)
  have hs : ((-1 : ZMod P) ^ (n - 1)) ≠ 0 := pow_ne_zero _ (by simp)
  -- (ᴾ⁻ⁿC_r − (−1)ʳ ʳ⁺ⁿ⁻¹C_r) · ⌊r ⌊(n−1) ⌊(P−n−r) (−1)^(n−1) = 0
  have key : (((Nat.choose (P - n) r : ℕ) : ZMod P)
        - (-1) ^ r * ((Nat.choose (r + n - 1) r : ℕ) : ZMod P))
      * (((r ! : ℕ) : ZMod P) * (((n - 1)! : ℕ) : ZMod P) * (((P - n - r)! : ℕ) : ZMod P)
          * (-1) ^ (n - 1)) = 0 := by
    linear_combination ((-1 : ZMod P) ^ (n - 1) * (((n - 1)! : ℕ) : ZMod P)) * c2 + c3 - c1
      - ((-1 : ZMod P) ^ r * ((r ! : ℕ) : ZMod P)) * c4
      + ((-1 : ZMod P) ^ r * (((P - n - r)! : ℕ) : ZMod P) * (-1) ^ (n - 1)) * c7
      - ((-1 : ZMod P) ^ r * (((P - n - r)! : ℕ) : ZMod P) * (-1) ^ (n - 1)) * c8
  rcases mul_eq_zero.mp key with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h (mul_ne_zero (mul_ne_zero (mul_ne_zero hfr hfn) hy) hs)

end Rediscovery.V1.Ch5
