import Rediscovery.Volume1.Ch7_Sec4b_PrimeRemainders
import Rediscovery.Volume1.Ch6_Sec6_Primes

/-!
# Volume 1, Chapter 7, §7.4.1 (end): the theorem on powers of a prime, and its Corr.

Diary: `diary/volume_1/math_research_diary.md` lines 3097–3198 (pages 97–100).

> "Theorem:- If m = P^e, [P is prime] where n = P+1 or P−1 and P = F(F_n), then m = F(F_{P^{e−1}·n})".

That is: if the prime `P` is a factor of `F_n`, with `n = P + 1` or `P − 1`, then `P^e` is a factor of
`F_{P^{e−1} n}`. For `a = b = 1` it is Case II of Theorem 3 of §6.6 (`Ch6.prime_pow_dvd`). In modern terms it
is the "law of repetition" for Lucas sequences (Lucas 1878): if `P ∣ U_n` then `P^e ∣ U_{P^{e−1} n}`.

| Diary | Meaning | Lean |
|---|---|---|
| `F_n` | the general series of §7.1 | `GF a b n` for whole numbers `a`, `b`; `GF`/`GFz` in `ZMod P` for remainders |
| `c` (for a given `k`) | `F_{k−1} + F_{k+1}/b` | `cMult a b k`; as a whole number, `GF a b (k−1) + GU a b (k+1)` |
| `d` (for a given `k`) | `−(−b)^k` | `-(-b) ^ k` |
| the bracket `c^{P−1} + ᴾ⁻²C₁ c^{P−3} d + ᴾ⁻³C₂ c^{P−5} d² + …` | `F_{Pk}/F_k` (equation (xv)) | `gbracket c d P` |
| `t_r`, the `r`th term of the bracket | `ᴾ⁻ʳC_{r−1} c^{P−2r+1} d^{r−1}` | the term `j = r − 1` of `gbracket` |
| `x R_P` | remainder on division by `P` | the image of `x` in `ZMod P` |
| `m = F(F_k)` | `m` is a factor of `F_k` | `(m : ℤ) ∣ GF a b k` |

**What the diary's proof needs and does not say.**
- `b` not a multiple of `P`. Without it the statement is false: `a = 1`, `b = 3`, `P = 3` gives the series
  `0, 3, 3, 12, 21, 57, 120`; `3 = F(F_2)` and `9` is not a factor of `F_6 = 120` (`theorem_needs_b`).
- `a` not a multiple of `P`, for the values `F_{n−1} R_P = 1` (Case I) and `F_{n−1} R_P = −b` (Case II) that the
  proof takes from page 96. The statement is true without this condition, but not by the diary's proof.
- `P` odd, because (xvii)–(xix) are for odd `P`.

`theorem_prime_power` follows the diary's two cases under these three conditions. `prime_pow_dvd_GF` then
proves the statement for every prime `P` that is not a factor of `b`, and every `n` with `P = F(F_n)`, by one
argument that replaces the two cases (not in the diary; it uses the diary's equations (x) and (xv)).
-/

namespace Rediscovery.V1.Ch7

/-! ## Equation (xv) between whole numbers -/

/-- `c = F_k + F_{k+2}/b` (the diary's `c` for the index `k + 1`), computed in a field, is the image of the
whole number `F_k + (F_{k+2}/b)`. -/
theorem cMult_intCast {K : Type*} [Field K] (a b : ℤ) (hb : (b : K) ≠ 0) (k : ℕ) :
    cMult (a : K) (b : K) ((k + 1 : ℕ) : ℤ) = ((GF a b k + GU a b (k + 2) : ℤ) : K) := by
  rw [cMult, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring,
    show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by push_cast; ring, GFz_natCast, GFz_natCast,
    GF_eq_mul_GU (a : K) (b : K) (k + 2), mul_div_cancel_left₀ _ hb]
  push_cast
  rw [GF_intCast, GU_intCast]

/-- **Diary lines 3107–3109 (page 97).** "Now, F_{Pn} = F_n (c^{P−1} + ᴾ⁻²C₁·c^{P−3}·d + …) where c = F_{n−1}
+ F_{n+1}/b and d = −(−b)^n": equation (xv) of §7.3, here as an equation between whole numbers, for whole
numbers `a`, `b ≠ 0`, the index `k + 1` and any `m`.

*Faithfulness: FAITHFUL. It is `multiples_expansion` (equation (xv), which the diary states without proof),
computed in the rationals and brought back to the whole numbers, as in `GF_dvd_GF_mul`.* -/
theorem GF_mul_eq_bracket (a : ℤ) {b : ℤ} (hb : b ≠ 0) (k m : ℕ) :
    GF a b ((k + 1) * m)
      = GF a b (k + 1) * gbracket (GF a b k + GU a b (k + 2)) (-(-b) ^ (k + 1)) m := by
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have h := multiples_expansion (a : ℚ) hbQ ((k + 1 : ℕ) : ℤ) m
  rw [cMult_intCast a b hbQ k, zpow_natCast,
    show ((k + 1 : ℕ) : ℤ) * (m : ℤ) = (((k + 1) * m : ℕ) : ℤ) by push_cast; ring,
    GFz_natCast, GFz_natCast, ← GF_intCast, ← GF_intCast] at h
  have h' : ((GF a b ((k + 1) * m) : ℤ) : ℚ)
      = ((GF a b (k + 1) * gbracket (GF a b k + GU a b (k + 2)) (-(-b) ^ (k + 1)) m : ℤ) : ℚ) := by
    rw [h, Int.cast_mul, gbracket_intCast]
    push_cast
    rfl
  exact_mod_cast h'

section Bracket

variable {P : ℕ} [hP : Fact P.Prime]

/-- **Diary lines 3115–3116 and 3155 (pages 98–99).** "Since P = F(F_n), we have to prove
P = F(c^{P−1} + ᴾ⁻²C₁ c^{P−3}·d + ᴾ⁻³C₂ c^{P−5}·d² + …)" and "Now from (i), we divide, to get
P = F(F_{P^m n}/F_{P^{m−1} n})": if the bracket for the index `k + 1` leaves remainder `0` on division by
`P`, then `P · F_{k+1}` is a factor of `F_{P(k+1)}`.

*Faithfulness: FAITHFUL. Equation (xv) with `m = P`.* -/
theorem lifting_of_bracket (a : ℤ) {b : ℤ} (hb : ¬ (P : ℤ) ∣ b) (k : ℕ)
    (hbr : gbracket (cMult (a : ZMod P) (b : ZMod P) ((k + 1 : ℕ) : ℤ))
      (-(-(b : ZMod P)) ^ ((k + 1 : ℕ) : ℤ)) P = 0) :
    (P : ℤ) * GF a b (k + 1) ∣ GF a b (P * (k + 1)) := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hb (dvd_zero _)
  have hb' : (b : ZMod P) ≠ 0 := fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b P).mp h)
  rw [mul_comm P (k + 1), GF_mul_eq_bracket a hb0 k P, mul_comm (P : ℤ)]
  apply mul_dvd_mul_left
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, gbracket_intCast, ← cMult_intCast a b hb' k]
  rw [zpow_natCast] at hbr
  push_cast
  exact hbr

/-- **Diary lines 3123–3125 (page 98).** "∴ (R.H.S) R_P = r = 2^{P−1} − ᴾ⁻²C₁·2^{P−3} + ᴾ⁻³C₂·2^{P−5} − …
We've already proved in the previous chapter that r is divisible by P." The alternating sum is the bracket
with `c = 2`, `d = −1`; the result of the previous chapter is `Ch6.prime_dvd_altSum` (the Note on page 61).

*Faithfulness: FAITHFUL. The diary's reference to Chapter 6.* -/
theorem gbracket_two_neg_one_zmod : gbracket (2 : ZMod P) (-1) P = 0 := by
  have h := Ch6.prime_dvd_altSum hP.out
  rw [← gbracket_int] at h
  have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mpr h
  rw [gbracket_intCast] at h'
  simpa using h'

/-- **Diary lines 3166–3184 (pages 99–100).** "Now rth term of R.H.S = t_r = ᴾ⁻ʳC_{r−1}·c^{P−2r+1}·d^{r−1} ∴
t_r R_P = ᴾ⁻ʳC_{r−1}·{2(−b)^{P^{m−1}}}^{P−2r+1}·(−b²)^{r−1} =
ᴾ⁻ʳC_{r−1}·2^{P−2r+1}·(−1)^{r−1}·b^{P^{m−1}(P−2r+1)+2(r−1)} = (−1)^{r−1}·ᴾ⁻ʳC_{r−1}·2^{P−2r+1}·K … Hence, K
R_P = 1. ∴ (R.H.S) R_P = 2^{P−1} − ᴾ⁻²C₁·2^{P−3} + ᴾ⁻³C₂ 2^{P−5} − … = a multiple of P."

In general form: if `c = 2x` and `d = −y`, and every `K = y^j · x^{P−1−2j}` leaves remainder 1, then the
bracket leaves the same remainder as `2^{P−1} − ᴾ⁻²C₁ 2^{P−3} + …`, which is `0`. (`j = r − 1`.)

*Faithfulness: FAITHFUL. The diary's term-by-term computation; the terms beyond the middle are `0` because
the binomial coefficient is.* -/
theorem gbracket_two_mul (x y : ZMod P)
    (hK : ∀ j, 2 * j ≤ P - 1 → y ^ j * x ^ (P - 1 - 2 * j) = 1) : gbracket (2 * x) (-y) P = 0 := by
  rw [← gbracket_two_neg_one_zmod (P := P)]
  unfold gbracket
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : 2 * j ≤ P - 1
  · have h := hK j hj
    rw [neg_pow y j, mul_pow]
    linear_combination ((-1) ^ j * ((P - 1 - j).choose j : ZMod P) * 2 ^ (P - 1 - 2 * j)) * h
  · have hz : ((P - 1 - j).choose j : ZMod P) = 0 := by
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [hz]
    ring

/-- **Diary lines 3160–3163 (page 99).** "Now, F_{qn−1} R_P = (F_{n−1} R_P)^q R_P … and, F_{qn+1} R_P =
(F_{n−1} R_P)^q R_P · F_1 R_P … ∴ c R_P = 2·(−b)^{P^{m−1}} R_P" (there with `F_{n−1} R_P = −b`): if
`F_n R_P = 0` and `r = F_{n−1} R_P`, then the `c` of the index `qn` leaves `2 r^q`.

*Faithfulness: FAITHFUL. Equation (xxiii) with `r = −1` and `r = 1` (that is, (xx) and its companion).* -/
theorem cMult_mul_of_zero {a b : ZMod P} (hb : b ≠ 0) {n : ℤ} (h0 : GFz a b n = 0) (q : ℕ) :
    cMult a b (q * n) = 2 * GFz a b (n - 1) ^ q := by
  -- F_{qn−1} = r^q and F_{qn+1} = r^q · F_1
  have h1 := rem_xxiii a hb h0 q (-1)
  have h2 := rem_xxiii a hb h0 q 1
  rw [GFz_neg_one, mul_one] at h1
  rw [GFz_one] at h2
  rw [cMult, show (q : ℤ) * n - 1 = q * n + -1 by ring, h1, h2]
  field_simp
  ring

/-! ## Case I: `n = P − 1` (pages 97–98) -/

/-- **Diary lines 3116–3120 and 3136–3158 (page 98).** "Now, c R_P = F_{n−1} R_P + F_{n+1} R_P / b. ∵ n = P−1,
F_{n−1} R_P = 1, F_{n+1} R_P = b ∴ c R_P = 2 and d R_P = −(−b)^{P−1} = −1", and for the step from `P^m` to
`P^{m+1}`: "where c = F_{P^{m−1}·n−1} + F_{P^{m−1}·n+1}/b; c R_P = F_{n−1} R_P + F_{n+1} R_P / b = 2. The rest
is similar." Here for the index `P^i (P − 1)`, any `i` (the diary's two steps are `i = 0` and `i = m − 1`).

*Faithfulness: CORRECTED. The conditions "`P` is not a factor of `a` or of `b`" are added: with `a = 3`,
`b = 2`, `P = 3`, `n = 2` the value is `c R_P = F_1 + F_3/b = 2 + 22/2 = 13`, which leaves `1 = −2`, not `2`.
With the conditions the proof is the diary's; "the rest is similar" is written out: `F_{qn−1} R_P = 1^q`
and `F_{qn+1} R_P = 1^q · b` by (xx), and `(−b)^{qn}` leaves 1 because `n = P − 1`.* -/
theorem caseI_values (hodd : P ≠ 2) {a b : ZMod P} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : GF a b (P - 1) = 0) (i : ℕ) :
    cMult a b (((P ^ i : ℕ) : ℤ) * ((P : ℤ) - 1)) = 2
      ∧ -(-b) ^ (((P ^ i : ℕ) : ℤ) * ((P : ℤ) - 1)) = -1 := by
  obtain ⟨hn0, hn1⟩ := GFz_pred_zero_and_one hodd ha hb h0
  have hnb : (-b) ≠ 0 := neg_ne_zero_of_ne_zero hb
  constructor
  · rw [cMult_mul_of_zero hb hn0, hn1, one_pow, mul_one]
  · rw [mul_comm, zpow_mul, zpow_pred_eq_one hnb, one_zpow]

/-- **Case I of the theorem, the step (diary lines 3102–3158, pages 97–98).** For `n = P − 1` with
`P = F(F_n)`: the bracket of the index `P^i n` leaves remainder `0` on division by `P`.

*Faithfulness: FAITHFUL, DETAIL ADDED. `c R_P = 2`, `d R_P = −1`, and the result of the previous chapter. The
detail added is the two conditions of `caseI_values` (the conclusion is true without the one on `a`:
`bracket_eq_zero_of_zero`).* -/
theorem caseI_bracket (hodd : P ≠ 2) {a b : ZMod P} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : GF a b (P - 1) = 0) (i : ℕ) :
    gbracket (cMult a b (((P ^ i : ℕ) : ℤ) * ((P : ℤ) - 1)))
      (-(-b) ^ (((P ^ i : ℕ) : ℤ) * ((P : ℤ) - 1))) P = 0 := by
  obtain ⟨hc, hd⟩ := caseI_values hodd ha hb h0 i
  rw [hc, hd]
  exact gbracket_two_neg_one_zmod

/-! ## Case II: `n = P + 1` (pages 98–100) -/

/-- **Diary lines 3173–3177 (page 99).** "where K = b^{P^{m−1}(P−2r+1)+2r−2} = b^{P^{m−1}(P−1) −
2(r−1)(P^{m−1}−1)}. Obviously the exponent of b is a multiple of P−1. Hence, K R_P = 1." Here `j = r − 1` and
`i = m − 1`: `K = (b²)^j · ((−b)^{P^i})^{P−1−2j}`.

*Faithfulness: FAITHFUL, DETAIL ADDED. "Obviously": with `P − 1 = 2s` and `P^i − 1 = (P − 1) g`, the
exponent `2j + P^i (P − 1 − 2j)` is `(P − 1)(1 + 2g(s − j))`. Then Theorem 1 of Chapter 2.* -/
theorem caseII_K (hodd : P ≠ 2) {b : ZMod P} (hb : b ≠ 0) (i j : ℕ) (hj : 2 * j ≤ P - 1) :
    (b ^ 2) ^ j * ((-b) ^ P ^ i) ^ (P - 1 - 2 * j) = 1 := by
  obtain ⟨s, hs⟩ := hP.out.odd_of_ne_two hodd
  obtain ⟨e, he⟩ : ∃ e, s = j + e := ⟨s - j, by omega⟩
  have hE : P - 1 - 2 * j = 2 * e := by omega
  have hP1 : P - 1 = 2 * (j + e) := by omega
  -- P − 1 is a factor of P^i − 1
  obtain ⟨g, hg⟩ : P - 1 ∣ P ^ i - 1 := Nat.sub_one_dvd_pow_sub_one P i
  have hq : P ^ i = 2 * (j + e) * g + 1 := by
    have hpos : 1 ≤ P ^ i := Nat.one_le_pow _ _ hP.out.pos
    rw [hP1] at hg
    omega
  -- K = b^{2j + P^i (P−1−2j)}
  have hK : (b ^ 2) ^ j * ((-b) ^ P ^ i) ^ (P - 1 - 2 * j) = b ^ (2 * (j + P ^ i * e)) := by
    rw [hE, ← pow_mul (-b), show P ^ i * (2 * e) = 2 * (P ^ i * e) by ring, pow_mul (-b), neg_sq,
      ← pow_add, ← pow_mul]
  rw [hK]
  -- the exponent is a multiple of P − 1
  refine pow_eq_one_of_pred_dvd hb ⟨1 + 2 * g * e, ?_⟩
  rw [hq, hP1]
  ring

/-- **Diary lines 3160–3164 (page 99).** "Now, F_{qn−1} R_P = (F_{n−1} R_P)^q R_P = (−b)^q (∵ n = P+1) and,
F_{qn+1} R_P = (F_{n−1} R_P)^q R_P · F_1 R_P = (−b)^q·b ∴ c R_P = 2·(−b)^{P^{m−1}} R_P and d R_P = −(−b)^{P+1}
R_P = −b² R_P". Here for the index `P^i (P + 1)`.

The diary writes `−(−b)^{P+1}` for `d R_P`; the exponent of `d` is `P^{m−1}(P + 1)`, and the two leave the
same remainder because `P^{m−1}(P + 1) − 2` is a multiple of `P − 1`.

*Faithfulness: CORRECTED. The conditions "`P` is not a factor of `a` or of `b`" are added (the value of `c`
is wrong without the first: it comes from `F_{n−1} R_P = −b`, see `conditions_needed_succ`). With them the
proof is the diary's; the detail added is the step from the exponent `P^{m−1}(P + 1)` to `P + 1`.* -/
theorem caseII_values (hodd : P ≠ 2) {a b : ZMod P} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : GF a b (P + 1) = 0) (i : ℕ) :
    cMult a b (((P ^ i : ℕ) : ℤ) * ((P : ℤ) + 1)) = 2 * (-b) ^ P ^ i
      ∧ -(-b) ^ (((P ^ i : ℕ) : ℤ) * ((P : ℤ) + 1)) = -b ^ 2 := by
  obtain ⟨hn0, hn1⟩ := GFz_succ_zero_and_neg hodd ha hb h0
  obtain ⟨s, hs⟩ := hP.out.odd_of_ne_two hodd
  constructor
  · rw [cMult_mul_of_zero hb hn0, hn1]
  · -- (−b)^{P^i (P+1)} = b^{2 P^i (s+1)}, and 2 P^i (s+1) = 2 + (P − 1) M
    obtain ⟨g, hg⟩ : P - 1 ∣ P ^ i - 1 := Nat.sub_one_dvd_pow_sub_one P i
    have hP1 : P - 1 = 2 * s := by omega
    have hq : P ^ i = 2 * s * g + 1 := by
      have hpos : 1 ≤ P ^ i := Nat.one_le_pow _ _ hP.out.pos
      rw [hP1] at hg
      omega
    have hexp : (((P ^ i : ℕ) : ℤ) * ((P : ℤ) + 1)) = ((2 * (P ^ i * (s + 1)) : ℕ) : ℤ) := by
      rw [hs]
      push_cast
      ring
    have hM : 2 * (P ^ i * (s + 1)) = 2 + (P - 1) * (2 * s * g + 2 * g + 1) := by
      rw [hq, hP1]
      ring
    rw [hexp, zpow_natCast, pow_mul, neg_sq, ← pow_mul, hM, pow_add, pow_mul, fermat_zmod hb,
      one_pow, mul_one]

/-- **Case II of the theorem, the step (diary lines 3142–3185, pages 98–100).** For `n = P + 1` with
`P = F(F_n)`: the bracket of the index `P^i n` leaves remainder `0` on division by `P`.

*Faithfulness: FAITHFUL, DETAIL ADDED. `c R_P = 2(−b)^{P^i}`, `d R_P = −b²`, every `K R_P = 1`, and the result
of the previous chapter. The detail added is the two conditions of `caseII_values`.* -/
theorem caseII_bracket (hodd : P ≠ 2) {a b : ZMod P} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : GF a b (P + 1) = 0) (i : ℕ) :
    gbracket (cMult a b (((P ^ i : ℕ) : ℤ) * ((P : ℤ) + 1)))
      (-(-b) ^ (((P ^ i : ℕ) : ℤ) * ((P : ℤ) + 1))) P = 0 := by
  obtain ⟨hc, hd⟩ := caseII_values hodd ha hb h0 i
  rw [hc, hd]
  exact gbracket_two_mul _ _ (fun j hj => caseII_K hodd hb i j hj)

/-! ## The theorem (pages 97–100) -/

/-- The induction of both cases ("by the principle of M.I."): if `P = F(F_n)` and, for every `i`, the
bracket of the index `P^i n` leaves remainder `0`, then `P^{e+1} = F(F_{P^e n})` for every `e`. -/
theorem prime_pow_dvd_of_brackets (a : ℤ) {b : ℤ} (hb : ¬ (P : ℤ) ∣ b) {n : ℕ} (hn : 1 ≤ n)
    (h : (P : ℤ) ∣ GF a b n)
    (hbr : ∀ i : ℕ, gbracket (cMult (a : ZMod P) (b : ZMod P) (((P ^ i * n : ℕ) : ℤ)))
      (-(-(b : ZMod P)) ^ (((P ^ i * n : ℕ) : ℤ))) P = 0) (e : ℕ) :
    (P : ℤ) ^ (e + 1) ∣ GF a b (P ^ e * n) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    -- the index P^e n is at least 1
    obtain ⟨k, hk⟩ : ∃ k, P ^ e * n = k + 1 :=
      ⟨P ^ e * n - 1, by have := Nat.mul_pos (Nat.pow_pos (n := e) hP.out.pos) hn; omega⟩
    -- "we divide, to get P = F(F_{P^m n}/F_{P^{m−1} n})"
    have hlift : (P : ℤ) * GF a b (k + 1) ∣ GF a b (P * (k + 1)) := by
      have h1 := hbr e
      rw [hk] at h1
      exact lifting_of_bracket a hb k h1
    rw [← hk] at hlift
    calc (P : ℤ) ^ (e + 1 + 1) = P * (P : ℤ) ^ (e + 1) := by ring
      _ ∣ P * GF a b (P ^ e * n) := mul_dvd_mul_left _ ih
      _ ∣ GF a b (P * (P ^ e * n)) := hlift
      _ = GF a b (P ^ (e + 1) * n) := by rw [pow_succ]; ring_nf

/-- **The Theorem (diary lines 3097–3191, pages 97–100).** "Theorem:- If m = P^e, [P is prime] where n = P+1
or P−1 and P = F(F_n), then m = F(F_{P^{e−1}·n})." Here with `e + 1` for `e`, for whole numbers `a`, `b` and
an odd prime `P` that is a factor of neither `a` nor `b`.

The diary's proof. Case I, `n = P − 1`: `F_{Pn} = F_n × (bracket)` with `c R_P = 2`, `d R_P = −1`, and the
bracket `2^{P−1} − ᴾ⁻²C₁ 2^{P−3} + …` is a multiple of `P` by the previous chapter; then induction on the
exponent, "the rest is similar". Case II, `n = P + 1`: induction on `e`; `c R_P = 2(−b)^{P^{m−1}}`,
`d R_P = −b²`; each term of the bracket leaves `(−1)^{r−1} ᴾ⁻ʳC_{r−1} 2^{P−2r+1} K` with `K R_P = 1`; the same
alternating sum.

The three conditions are not in the diary. `b` not a multiple of `P` is needed for the statement to be true
(`theorem_needs_b`). `a` not a multiple of `P` and `P` odd are needed for the diary's proof (they give
`F_{n−1} R_P = 1` and `−b` on page 96), not for the statement (`prime_pow_dvd_GF`).

*Faithfulness: CORRECTED. The condition "`P` is not a factor of `b`" is added; without it the statement is
false. With the conditions, the Lean proof follows the diary's two cases (`caseI_bracket`,
`caseII_bracket`).* -/
theorem theorem_prime_power (hodd : P ≠ 2) (a b : ℤ) (ha : ¬ (P : ℤ) ∣ a) (hb : ¬ (P : ℤ) ∣ b)
    {n : ℕ} (hn : n = P - 1 ∨ n = P + 1) (h : (P : ℤ) ∣ GF a b n) (e : ℕ) :
    (P : ℤ) ^ (e + 1) ∣ GF a b (P ^ e * n) := by
  have hP2 := hP.out.two_le
  have ha' : (a : ZMod P) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a P).mp h)
  have hb' : (b : ZMod P) ≠ 0 := fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b P).mp h)
  rcases hn with rfl | rfl
  · -- Case I: n = P − 1
    have h0 : GF (a : ZMod P) (b : ZMod P) (P - 1) = 0 := (dvd_GF_iff a b (P - 1)).mp h
    refine prime_pow_dvd_of_brackets a hb (by omega) h (fun i => ?_) e
    have hbr := caseI_bracket hodd ha' hb' h0 i
    rwa [show ((P ^ i : ℕ) : ℤ) * ((P : ℤ) - 1) = ((P ^ i * (P - 1) : ℕ) : ℤ) by
      push_cast [Nat.cast_sub hP.out.one_le]; ring] at hbr
  · -- Case II: n = P + 1
    have h0 : GF (a : ZMod P) (b : ZMod P) (P + 1) = 0 := (dvd_GF_iff a b (P + 1)).mp h
    refine prime_pow_dvd_of_brackets a hb (by omega) h (fun i => ?_) e
    have hbr := caseII_bracket hodd ha' hb' h0 i
    rwa [show ((P ^ i : ℕ) : ℤ) * ((P : ℤ) + 1) = ((P ^ i * (P + 1) : ℕ) : ℤ) by push_cast; ring]
      at hbr

/-- **The condition on `b` cannot be dropped.** With `a = 1`, `b = 3`, `P = 3`: the series is
`0, 3, 3, 12, 21, 57, 120`. `3 = F(F_2)` with `2 = P − 1`, and `3² = 9` is not a factor of
`F_{3·2} = F_6 = 120`. So the theorem as written on page 97 is false when `P = F(b)`. -/
theorem theorem_needs_b :
    (3 : ℤ) ∣ GF (1 : ℤ) 3 (3 - 1) ∧ GF (1 : ℤ) 3 (3 ^ 1 * (3 - 1)) = 120 ∧ ¬ (3 : ℤ) ^ 2 ∣ 120 := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## The theorem without the conditions on `a`, on `P` and on `n` (not in the diary) -/

/-- **Not in the diary: one argument for both cases.** If `F_K R_P = 0` (for any index `K`, any prime `P`
that is not a factor of `b`), put `r = F_{K−1} R_P`. Then `F_{K+1} R_P = rb`, so `c R_P = 2r`; and the
diary's equation (x) (the Cassini identity of §7.3) gives `r² = (−b)^K`, so `d R_P = −r²`. Each term of the
bracket is then `(−1)^j C 2^{P−1−2j} · r^{P−1}`, and `r^{P−1}` leaves 1. The diary's Case I is `r = 1` and
its Case II is `r = (−b)^{P^{m−1}}`.

It removes the conditions "`a` is not a multiple of `P`", "`P` is odd" and "`n = P ± 1`". -/
theorem bracket_eq_zero_of_zero {a b : ZMod P} (hb : b ≠ 0) {K : ℤ} (h0 : GFz a b K = 0) :
    gbracket (cMult a b K) (-(-b) ^ K) P = 0 := by
  have hnb : (-b) ≠ 0 := neg_ne_zero_of_ne_zero hb
  -- F_{K+1} = r b
  have h1 : GFz a b (K + 1) = GFz a b (K - 1) * b := by
    have h := GFz_add_of_zero a hb h0 1
    rwa [GFz_one] at h
  -- c = 2r
  have hc : cMult a b K = 2 * GFz a b (K - 1) := by
    rw [cMult, h1]
    field_simp
    ring
  -- equation (x): F_{K−1} F_{K+1} − F_K² = −(−b)^{K+1}, so r² = (−b)^K
  have hd : (-b) ^ K = GFz a b (K - 1) ^ 2 := by
    have hx := expansion_x a hb (K - 1)
    rw [show K - 1 + 2 = K + 1 by ring, show K - 1 + 1 = K by ring, h0, h1, zpow_add_one₀ hnb] at hx
    have h2 : b * (-b) ^ K = b * GFz a b (K - 1) ^ 2 := by linear_combination -hx
    exact mul_left_cancel₀ hb h2
  rw [hc, hd]
  by_cases h2 : P = 2
  · -- P = 2: the bracket is c = 2r, and 2 leaves 0
    have h20 : ((P : ℕ) : ZMod P) = 0 := ZMod.natCast_self P
    subst h2
    rw [gbracket_two]
    have h20' : (2 : ZMod 2) = 0 := by exact_mod_cast h20
    rw [h20', zero_mul]
  · -- P odd: every K is r^{P−1}
    have hr : GFz a b (K - 1) ≠ 0 := by
      intro hr0
      rw [hr0] at hd
      exact zpow_ne_zero K hnb (by rw [hd]; ring)
    refine gbracket_two_mul _ _ (fun j hj => ?_)
    rw [← pow_mul, ← pow_add, show 2 * j + (P - 1 - 2 * j) = P - 1 by omega]
    exact fermat_zmod hr

/-- **Not in the diary: the step for any index.** If a prime `P` is a factor of `F_K` and not of `b`, then
`P · F_K` is a factor of `F_{PK}`. -/
theorem lifting (a : ℤ) {b : ℤ} (hb : ¬ (P : ℤ) ∣ b) {K : ℕ} (hK : (P : ℤ) ∣ GF a b K) :
    (P : ℤ) * GF a b K ∣ GF a b (P * K) := by
  cases K with
  | zero => simp
  | succ k =>
    have hb' : (b : ZMod P) ≠ 0 := fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b P).mp h)
    have h0 : GFz (a : ZMod P) (b : ZMod P) ((k + 1 : ℕ) : ℤ) = 0 := by
      rw [GFz_natCast]
      exact (dvd_GF_iff a b (k + 1)).mp hK
    exact lifting_of_bracket a hb k (bracket_eq_zero_of_zero hb' h0)

/-- **The theorem of page 97 for every prime `P` that is not a factor of `b`, and every index `n` with
`P = F(F_n)`:** `P^{e+1} = F(F_{P^e n})`. In modern terms, the law of repetition for the Lucas sequence
`U_n(a, −b)` (Lucas 1878).

*Faithfulness: GAP FILLED. The diary's proof covers `P` odd, `P` not a factor of `a`, `n = P ± 1`
(`theorem_prime_power`). The cases it leaves out, `P = F(a)` and `P = 2`, are filled by `lifting`, from the
diary's equations (x) and (xv) and its Chapter 6 result on the alternating sum.* -/
theorem prime_pow_dvd_GF (a : ℤ) {b : ℤ} (hb : ¬ (P : ℤ) ∣ b) {n : ℕ} (h : (P : ℤ) ∣ GF a b n)
    (e : ℕ) : (P : ℤ) ^ (e + 1) ∣ GF a b (P ^ e * n) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    have hK : (P : ℤ) ∣ GF a b (P ^ e * n) := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero e)) ih
    calc (P : ℤ) ^ (e + 1 + 1) = P * (P : ℤ) ^ (e + 1) := by ring
      _ ∣ P * GF a b (P ^ e * n) := mul_dvd_mul_left _ ih
      _ ∣ GF a b (P * (P ^ e * n)) := lifting a hb hK
      _ = GF a b (P ^ (e + 1) * n) := by rw [pow_succ]; ring_nf

end Bracket

/-! ## The Corr. (page 100) -/

/-- **The Corr. with any index that will do.** Let `m > 0`, and for every prime `p` that is a factor of `m`
let `p` not be a factor of `b` and let `n_p` be an index with `p = F(F_{n_p})`. If `R` is a multiple of
`p^{e_p − 1} n_p` for each such `p` (`p^{e_p}` the power of `p` in `m`), then `m = F(F_R)`. -/
theorem corr_of_index (a b : ℤ) {m : ℕ} (hm : 0 < m) (n : ℕ → ℕ)
    (hb : ∀ p : ℕ, p.Prime → p ∣ m → ¬ (p : ℤ) ∣ b)
    (hn : ∀ p : ℕ, p.Prime → p ∣ m → (p : ℤ) ∣ GF a b (n p)) {R : ℕ}
    (hR : ∀ p : ℕ, p.Prime → p ∣ m → p ^ (m.factorization p - 1) * n p ∣ R) :
    (m : ℤ) ∣ GF a b R := by
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have := Fact.mk hp
  have hpm : p ∣ m := dvd_trans (dvd_pow_self p hk.ne') hpk
  -- k ≤ e_p, the power of p in m
  have hke : k ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hm.ne').mp hpk
  have he : m.factorization p - 1 + 1 = m.factorization p := by omega
  -- p^{e_p} = F(F_{p^{e_p − 1} n_p}), by the theorem
  have h1 : (p : ℤ) ^ (m.factorization p - 1 + 1) ∣ GF a b (p ^ (m.factorization p - 1) * n p) :=
    prime_pow_dvd_GF a (hb p hp hpm) (hn p hp hpm) _
  rw [he] at h1
  -- F_{p^{e_p − 1} n_p} = F(F_R), because the index is a factor of R (§7.3)
  have h2 : GF a b (p ^ (m.factorization p - 1) * n p) ∣ GF a b R := GF_dvd_GF_of_dvd a b (hR p hp hpm)
  have h3 : ((p ^ k : ℕ) : ℤ) ∣ GF a b R := by
    push_cast
    exact dvd_trans (pow_dvd_pow _ hke) (dvd_trans h1 h2)
  exact Int.natCast_dvd.mp h3

/-- **The Corr. (diary lines 3195–3198, page 100).** "Corr: If m = P₁^{e₁}·P₂^{e₂} … P_r^{e_r} where P₁, P₂,
… P_r are primes then, m = F(F_k) where k = P₁^{e₁−1}·P₂^{e₂−1} … P_r^{e_r−1}·n₁n₂…n_r where
n_r = P_r+1 or P_r−1 and P_r = F(F_{n_r})." For `a = b = 1` it is Case III of Theorem 3 of §6.6.

The diary gives no proof. It follows from the theorem for each `P_r^{e_r}`, from "m = F(n) ⇒ F_m = F(F_n)"
(§7.3), and from the fact that powers of different primes have no common factor. As for the theorem, no
`P_r` may be a factor of `b`. The `n_r` here may be any index with `P_r = F(F_{n_r})`, not only `P_r ± 1`.

*Faithfulness: CORRECTED. The condition "no `P_r` is a factor of `b`" is added (for `m = 9`, `a = 1`,
`b = 3`, `n = 2` the statement is false: `theorem_needs_b`). The diary gives no proof; proved from its
theorem and its divisibility result.* -/
theorem corr_composite (a b : ℤ) {m : ℕ} (hm : 0 < m) (n : ℕ → ℕ)
    (hb : ∀ p : ℕ, p.Prime → p ∣ m → ¬ (p : ℤ) ∣ b)
    (hn : ∀ p : ℕ, p.Prime → p ∣ m → (p : ℤ) ∣ GF a b (n p)) :
    (m : ℤ) ∣ GF a b (∏ p ∈ m.primeFactors, p ^ (m.factorization p - 1) * n p) := by
  refine corr_of_index a b hm n hb hn (fun p hp hpm => ?_)
  exact Finset.dvd_prod_of_mem (fun q => q ^ (m.factorization q - 1) * n q)
    (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩)

/-- A check of the theorem and its Corr. on numbers, not in the diary: `a = 3`, `b = 1`, `m = 2 · 3²`.
`2 = F(F_3)` (`F_3 = 10`, `3 = 2 + 1`) and `3 = F(F_2)` (`F_2 = 3`, `2 = 3 − 1`), so the Corr. gives
`18 = F(F_{2⁰·3¹·3·2}) = F(F_18)`; and `9 = F(F_6)` (`F_6 = 360`) is the theorem for `P = 3`, `e = 2`. -/
theorem corr_example :
    GF (3 : ℤ) 1 6 = 360 ∧ (9 : ℤ) ∣ GF (3 : ℤ) 1 6 ∧ (18 : ℤ) ∣ GF (3 : ℤ) 1 18 := by
  refine ⟨by decide, by decide, by decide⟩

end Rediscovery.V1.Ch7
