import Rediscovery.Volume1.Ch6_Sec6_Primes

/-!
# Volume 1, Chapter 6, §6.8: remainders with prime numbers

Diary: `diary/volume_1/math_research_diary.md` lines 2191–2273 (pages 67–69).

| Diary | Meaning | Lean |
|---|---|---|
| `F_n`, `n` any integer | Fibonacci number | `Fz n` (`F n` for a whole number `n`) |
| `a = F(b)` | `a` is a factor of `b` (not a Fibonacci number) | `a ∣ b` |
| `F_k R_P` | remainder of `F_k` on division by `P`; the diary lets it be negative (`−1`, `∓2`) | a congruence `… ≡ … [ZMOD P]` |
| `P` | a prime number | `P` with `hP : P.Prime` |
| `q` | `P + 1` or `P − 1`, whichever has `P = F(F_q)` | `q : ℤ` with `hq : q = P + 1 ∨ q = P − 1` and `h : (P : ℤ) ∣ Fz q` |
| `±`, `∓` | upper sign for `q = P + 1`, lower sign for `q = P − 1` | `±1` is written `q − P`, as the diary does in equation (6) |
| `(−1)ⁿ`, `n` an integer | sign | `minusOnePow n` |

The section finds the remainder of every `F_k` on division by a prime `P` in terms of the `F_n` with
`0 < n < q`. In modern terms: `q` is a multiple of the rank of apparition of `P`, the series repeats modulo
`P` with period `q` (if `q = P − 1`) or `2q` (if `q = P + 1`), and within one period it is symmetric up to
sign about `q/2`.

The diary's equations are numbered twice: (i)–(vi) where they are derived, and (1)–(6) in the summary on
pages 68–69. Both numbers are given below.
-/

namespace Rediscovery.V1.Ch6

/-! ## "and so on": the series starts again after a multiple of `a` -/

/-- A series on the integers that obeys the rule "each term is the sum of the preceding two" and leaves
the remainders `0`, `b` at indices `0`, `1` leaves the remainder of `b F_n` at every index `n`. This is the
induction behind each "and so on" of this section (lines 2201, 2224, 2236, 2238).

Not stated in the diary. -/
theorem modEq_mul_Fz_of_rule {a b : ℤ} {f : ℤ → ℤ} (h0 : f 0 ≡ 0 [ZMOD a]) (h1 : f 1 ≡ b [ZMOD a])
    (rule : ∀ n : ℤ, f (n + 2) = f n + f (n + 1)) (n : ℤ) : f n ≡ b * Fz n [ZMOD a] := by
  -- forwards, two terms at a time
  have fwd : ∀ m : ℕ, f m ≡ b * Fz m [ZMOD a] ∧ f (m + 1) ≡ b * Fz (m + 1) [ZMOD a] := by
    intro m
    induction m with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ m ih =>
      refine ⟨by push_cast; exact ih.2, ?_⟩
      have e : ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 := by push_cast; ring
      rw [e, rule, Fz_add_two, mul_add]
      exact ih.1.add ih.2
  -- backwards, two terms at a time
  have bwd : ∀ m : ℕ, f (-(m : ℤ)) ≡ b * Fz (-(m : ℤ)) [ZMOD a]
      ∧ f (-(m : ℤ) + 1) ≡ b * Fz (-(m : ℤ) + 1) [ZMOD a] := by
    intro m
    induction m with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ m ih =>
      have e : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by push_cast; ring
      refine ⟨?_, by rw [e]; exact ih.1⟩
      have r1 := rule (-((m + 1 : ℕ) : ℤ))
      have r2 := Fz_add_two (-((m + 1 : ℕ) : ℤ))
      have e2 : -((m + 1 : ℕ) : ℤ) + 2 = -(m : ℤ) + 1 := by push_cast; ring
      rw [e2, e] at r1 r2
      have hf : f (-((m + 1 : ℕ) : ℤ)) = f (-(m : ℤ) + 1) - f (-(m : ℤ)) := by linarith
      have hF : Fz (-((m + 1 : ℕ) : ℤ)) = Fz (-(m : ℤ) + 1) - Fz (-(m : ℤ)) := by linarith
      rw [hf, hF, mul_sub]
      exact ih.2.sub ih.1
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact (fwd m).1
  · exact (bwd m).1

/-- **Diary lines 2224–2232 and 2234–2236 (page 68).** "F_q R_P = 0, F_{q+1} R_P = 1 ∴ F_{q+2} R_P = 1 …
and so on. Thus F_{q+n} R_P = F_n R_P", and "F_{q+1} R_P = −1, F_{q+2} R_P = −1, F_{q+3} R_P = −2 and so
on. Hence F_{q+n} R_P = −F_n R_P". In general: if `a = F(F_q)` and `F_{q+1}` leaves the remainder `b`, then
`F_{q+n}` leaves the remainder of `b F_n`, for every integer `n`.

This is the Corr. of page 63 (`F_add_modEq` in `Ch6_Sec6_Primes`) with integer indices.

*Faithfulness: FAITHFUL, DETAIL ADDED. "And so on" is made an induction, forwards and backwards.* -/
theorem Fz_add_modEq {a b q : ℤ} (hq : Fz q ≡ 0 [ZMOD a]) (hb : Fz (q + 1) ≡ b [ZMOD a]) (n : ℤ) :
    Fz (q + n) ≡ b * Fz n [ZMOD a] := by
  refine modEq_mul_Fz_of_rule (f := fun n => Fz (q + n)) (by simpa using hq) hb (fun n => ?_) n
  show Fz (q + (n + 2)) = Fz (q + n) + Fz (q + (n + 1))
  rw [show q + (n + 2) = q + n + 2 by ring, show q + (n + 1) = q + n + 1 by ring, Fz_add_two]

/-- **Diary lines 2201–2202 (page 67).** "Now since F_q R_P = 0, F_{q−1} R_P = ∓1, ∴ F_{q−2} R_P = ±1,
F_{q−3} R_P = ∓2 and so on. Hence F_{q−n} R_P = ±(−1)ⁿ F_n R_P." In general: if `a = F(F_q)` and `F_{q−1}`
leaves the remainder `b`, then `F_{q−n}` leaves the remainder of `−b (−1)ⁿ F_n`.

Going down from `q`, the remainders are `b` times the backward terms `F_{−1}, F_{−2}, F_{−3}, … =
1, −1, 2, …` of §6.5, and `F_{−n} = (−1)^{n−1} F_n`.

*Faithfulness: FAITHFUL, DETAIL ADDED. "And so on" is the induction of `Fz_add_modEq`, read at `−n`; the
pattern the diary reads off the first three terms is the formula for `F_{−n}` of §6.5.* -/
theorem Fz_sub_modEq {a b q : ℤ} (hq : Fz q ≡ 0 [ZMOD a]) (hb : Fz (q - 1) ≡ b [ZMOD a]) (n : ℤ) :
    Fz (q - n) ≡ -(b * minusOnePow n * Fz n) [ZMOD a] := by
  -- F_{q+1} = F_q + F_{q−1} leaves the remainder b too
  have hb1 : Fz (q + 1) ≡ b [ZMOD a] := by
    rw [Fz_add_one]
    simpa using hq.add hb
  have h := Fz_add_modEq hq hb1 (-n)
  rw [Fz_neg, minusOnePow_pred, ← sub_eq_add_neg] at h
  have e : b * (-minusOnePow n * Fz n) = -(b * minusOnePow n * Fz n) := by ring
  rwa [e] at h

/-- **Diary lines 2233, 2237–2244 (page 68).** "Similarly, F_{n+kq} R_P = F_n R_P" and "F_{2q+n} R_P =
F_n R_P … F_{3q+n} R_P = −F_n R_P, F_{4q+n} R_P = F_n R_P and so on": after `k` steps of `q` the remainder
is multiplied by `bᵏ`.

*Faithfulness: FAITHFUL, DETAIL ADDED. "Similarly" and "and so on" are made an induction on `k`.* -/
theorem Fz_add_mul_modEq {a b q : ℤ} (hq : Fz q ≡ 0 [ZMOD a]) (hb : Fz (q + 1) ≡ b [ZMOD a])
    (k : ℕ) (n : ℤ) : Fz (n + k * q) ≡ b ^ k * Fz n [ZMOD a] := by
  induction k with
  | zero => simp [Int.ModEq.refl]
  | succ k ih =>
    have h := Fz_add_modEq hq hb (n + k * q)
    rw [show n + ((k + 1 : ℕ) : ℤ) * q = q + (n + k * q) by push_cast; ring, pow_succ', mul_assoc]
    exact h.trans (ih.mul_left b)

/-- The same for every integer `k`, when `b` is `1` or `−1` (so that `b² = 1`): the diary's "k ∈ Z" in
equations (v) and (vi).

*Faithfulness: FAITHFUL, DETAIL ADDED. For negative `k` the diary gives nothing; it is the statement for
`−k` read at the index `n + kq`.* -/
theorem Fz_add_mul_modEq_int {a b q : ℤ} (hq : Fz q ≡ 0 [ZMOD a]) (hb : Fz (q + 1) ≡ b [ZMOD a])
    (hbb : b * b = 1) (k n : ℤ) : Fz (n + k * q) ≡ b ^ k.natAbs * Fz n [ZMOD a] := by
  rcases Int.eq_nat_or_neg k with ⟨s, rfl | rfl⟩
  · rw [Int.natAbs_natCast]
    exact Fz_add_mul_modEq hq hb s n
  · rw [Int.natAbs_neg, Int.natAbs_natCast]
    -- F_n = F_{(n − sq) + sq} leaves the remainder of bˢ F_{n − sq}; multiply by bˢ
    have h := Fz_add_mul_modEq hq hb s (n + -(s : ℤ) * q)
    rw [show n + -(s : ℤ) * q + s * q = n by ring] at h
    have h2 := h.mul_left (b ^ s)
    have e : b ^ s * (b ^ s * Fz (n + -(s : ℤ) * q)) = Fz (n + -(s : ℤ) * q) := by
      rw [← mul_assoc, ← mul_pow, hbb, one_pow, one_mul]
    rw [e] at h2
    exact h2.symm

/-! ## Case I: `0 < k < q` (page 67) -/

/-- `P = F(F_{P+1})`, said with the integer-indexed series. -/
theorem dvd_Fz_succ_iff {P : ℕ} : (P : ℤ) ∣ Fz ((P : ℤ) + 1) ↔ P ∣ F (P + 1) := by
  rw [show (P : ℤ) + 1 = ((P + 1 : ℕ) : ℤ) by push_cast; ring, Fz_natCast]
  exact Int.natCast_dvd_natCast

/-- `P = F(F_{P−1})`, said with the integer-indexed series. -/
theorem dvd_Fz_pred_iff {P : ℕ} (hP : 0 < P) : (P : ℤ) ∣ Fz ((P : ℤ) - 1) ↔ P ∣ F (P - 1) := by
  rw [show (P : ℤ) - 1 = ((P - 1 : ℕ) : ℤ) by omega, Fz_natCast]
  exact Int.natCast_dvd_natCast

/-- **Diary line 2196 (page 67).** "We have if P = F(F_{P±1}), F_P R_P = ∓1." This is the Corr. of
Theorem 2 (§6.6, page 59), with `∓1` written as `P − q`.

*Faithfulness: FAITHFUL. It is `F_prime_modEq_neg_one` and `F_prime_modEq_one` of §6.6.* -/
theorem F_prime_modEq_sub {P : ℕ} (hP : P.Prime) {q : ℤ} (hq : q = (P : ℤ) + 1 ∨ q = (P : ℤ) - 1)
    (h : (P : ℤ) ∣ Fz q) : (F P : ℤ) ≡ (P : ℤ) - q [ZMOD P] := by
  rcases hq with rfl | rfl
  · rw [show (P : ℤ) - ((P : ℤ) + 1) = -1 by ring]
    exact F_prime_modEq_neg_one hP (dvd_Fz_succ_iff.mp h)
  · rw [show (P : ℤ) - ((P : ℤ) - 1) = 1 by ring]
    exact F_prime_modEq_one hP ((dvd_Fz_pred_iff hP.pos).mp h)

/-- **Diary line 2197 (page 67).** "If q = P + 1, F_{q−1} R_P = F_P R_P = −1 and if q = P − 1, F_{q−1} R_P =
(F_P − F_{P−1}) R_P = 1. ∴ F_{q−1} R_P = ∓1, where q = P ± 1." Here `∓1` is `P − q`.

*Faithfulness: FAITHFUL.* -/
theorem Fz_q_sub_one_modEq {P : ℕ} (hP : P.Prime) {q : ℤ} (hq : q = (P : ℤ) + 1 ∨ q = (P : ℤ) - 1)
    (h : (P : ℤ) ∣ Fz q) : Fz (q - 1) ≡ (P : ℤ) - q [ZMOD P] := by
  have hFP := F_prime_modEq_sub hP hq h
  rcases hq with rfl | rfl
  · -- q = P + 1: F_{q−1} = F_P
    rw [show (P : ℤ) + 1 - 1 = (P : ℤ) by ring, Fz_natCast]
    exact hFP
  · -- q = P − 1: F_{q−1} = F_P − F_{P−1}, and F_{P−1} leaves 0
    have h0 : Fz ((P : ℤ) - 1) ≡ 0 [ZMOD P] := h.modEq_zero_int
    rw [show (P : ℤ) - 1 - 1 = (P : ℤ) - 2 by ring, Fz_sub_two, Fz_natCast]
    simpa using hFP.sub h0

/-- **Diary lines 2201–2202 (page 67).** "Hence F_{q−n} R_P = ±(−1)ⁿ F_n R_P", with `±1` written `q − P`.

*Faithfulness: FAITHFUL, DETAIL ADDED. See `Fz_sub_modEq`.* -/
theorem Fz_q_sub_modEq {P : ℕ} (hP : P.Prime) {q : ℤ} (hq : q = (P : ℤ) + 1 ∨ q = (P : ℤ) - 1)
    (h : (P : ℤ) ∣ Fz q) (n : ℤ) : Fz (q - n) ≡ (q - P) * minusOnePow n * Fz n [ZMOD P] := by
  have h1 := Fz_sub_modEq h.modEq_zero_int (Fz_q_sub_one_modEq hP hq h) n
  have e : -(((P : ℤ) - q) * minusOnePow n * Fz n) = (q - P) * minusOnePow n * Fz n := by ring
  rwa [e] at h1

/-- **Diary line 2203 (page 67), equation (i); equation (1) of the summary (line 2249); and equation (6)
(lines 2265–2266, page 69).** "(−1)ⁿ F_n R_P = ± F_{q−n} R_P", and "Again, ±1 = q − P. Hence eqⁿ (1) can be
written as (−1)ⁿ F_n R_P = (q − P) F_{q−n} R_P."

In modern terms: modulo `P` the series is symmetric about `q/2`, up to the sign `(q − P)(−1)ⁿ`.

*Faithfulness: FAITHFUL. Multiply the previous line by `±1`.* -/
theorem rem_i {P : ℕ} (hP : P.Prime) {q : ℤ} (hq : q = (P : ℤ) + 1 ∨ q = (P : ℤ) - 1)
    (h : (P : ℤ) ∣ Fz q) (n : ℤ) : minusOnePow n * Fz n ≡ (q - P) * Fz (q - n) [ZMOD P] := by
  have h1 := (Fz_q_sub_modEq hP hq h n).mul_left (q - P)
  have hsq : (q - (P : ℤ)) * (q - P) = 1 := by rcases hq with rfl | rfl <;> ring
  have e : (q - (P : ℤ)) * ((q - P) * minusOnePow n * Fz n) = minusOnePow n * Fz n := by
    rw [← mul_assoc, ← mul_assoc, hsq, one_mul]
  rw [e] at h1
  exact h1.symm

/-- **Diary lines 2205–2208 (page 67), equation (ii).** "Now if q = P + 1, we have (−1)ⁿ F_n R_P = ± F_{P+1−n}
R_P or (−1)^{n−1+1} F_{n−1+1} R_P = ± F_{P−(n−1)} R_P. Substituting m = n − 1, we get (−1)^{m−1} F_{m+1} R_P =
± F_{P−m} R_P." Here `q = P + 1`, so the diary's `±` is `+`.

*Faithfulness: FAITHFUL.* -/
theorem rem_ii {P : ℕ} (hP : P.Prime) (h : P ∣ F (P + 1)) (m : ℤ) :
    minusOnePow (m - 1) * Fz (m + 1) ≡ Fz ((P : ℤ) - m) [ZMOD P] := by
  -- (i) with q = P + 1 and n = m + 1
  have h1 := rem_i hP (Or.inl rfl) (dvd_Fz_succ_iff.mpr h) (m + 1)
  rw [show (P : ℤ) + 1 - P = 1 by ring, one_mul, show (P : ℤ) + 1 - (m + 1) = (P : ℤ) - m by ring,
    minusOnePow_succ] at h1
  rwa [minusOnePow_pred]

/-- **Diary lines 2210–2214 (page 67), equation (iii).** "If q = P − 1, we have from (i), (−1)^{n+1−1} F_n R_P
= ± F_{P−1−n} R_P or substituting m = n + 1, we get (−1)^{m−1} F_{m−1} R_P = ± F_{P−m} R_P." Here `q = P − 1`,
so the diary's `±` is `−`.

*Faithfulness: FAITHFUL.* -/
theorem rem_iii {P : ℕ} (hP : P.Prime) (h : P ∣ F (P - 1)) (m : ℤ) :
    minusOnePow (m - 1) * Fz (m - 1) ≡ -Fz ((P : ℤ) - m) [ZMOD P] := by
  -- (i) with q = P − 1 and n = m − 1
  have h1 := rem_i hP (Or.inr rfl) ((dvd_Fz_pred_iff hP.pos).mpr h) (m - 1)
  rw [show (P : ℤ) - 1 - P = -1 by ring, neg_one_mul,
    show (P : ℤ) - 1 - (m - 1) = (P : ℤ) - m by ring] at h1
  exact h1

/-- **Diary lines 2216–2219 (page 67), equation (iv); equation (2) of the summary (line 2250).**
"Combining (ii) and (iii) we get (−1)^{m−1} F_{m±1} R_P = ± F_{P−m} R_P, where P = F(F_{P±1})." With `±1`
written as `q − P`.

*Faithfulness: FAITHFUL.* -/
theorem rem_iv {P : ℕ} (hP : P.Prime) {q : ℤ} (hq : q = (P : ℤ) + 1 ∨ q = (P : ℤ) - 1)
    (h : (P : ℤ) ∣ Fz q) (m : ℤ) :
    minusOnePow (m - 1) * Fz (m + (q - P)) ≡ (q - P) * Fz ((P : ℤ) - m) [ZMOD P] := by
  rcases hq with rfl | rfl
  · rw [show (P : ℤ) + 1 - P = 1 by ring, one_mul]
    exact rem_ii hP (dvd_Fz_succ_iff.mp h) m
  · rw [show (P : ℤ) - 1 - P = -1 by ring, neg_one_mul, ← sub_eq_add_neg]
    exact rem_iii hP ((dvd_Fz_pred_iff hP.pos).mp h) m

/-! ## Case II: `k > q` (pages 68–69) -/

/-- **Diary lines 2224–2232 (page 68).** "When P = F(F_{P−1}), i.e. q = P − 1, we have F_{q+1} R_P = 1,
F_q R_P = 0 ∴ F_{q+2} R_P = 1, … and so on. Thus, F_{q+n} R_P = F_n R_P."

*Faithfulness: FAITHFUL, DETAIL ADDED. See `Fz_add_modEq`.* -/
theorem rem_q_add_pred {P : ℕ} (hP : P.Prime) (h : P ∣ F (P - 1)) (n : ℤ) :
    Fz ((P : ℤ) - 1 + n) ≡ Fz n [ZMOD P] := by
  have hq : Fz ((P : ℤ) - 1) ≡ 0 [ZMOD P] := ((dvd_Fz_pred_iff hP.pos).mpr h).modEq_zero_int
  have hb : Fz ((P : ℤ) - 1 + 1) ≡ 1 [ZMOD P] := by
    rw [show (P : ℤ) - 1 + 1 = (P : ℤ) by ring, Fz_natCast]
    exact F_prime_modEq_one hP h
  simpa using Fz_add_modEq hq hb n

/-- **Diary line 2233 (page 68), equation (v); equation (3) of the summary (line 2258).** "Similarly,
F_{n+kq} R_P = F_n R_P, k ∈ Z, q = P − 1." In modern terms: if `P` divides `F_{P−1}`, the series repeats
modulo `P` with period `P − 1`.

*Faithfulness: FAITHFUL, DETAIL ADDED. See `Fz_add_mul_modEq_int`.* -/
theorem rem_v {P : ℕ} (hP : P.Prime) (h : P ∣ F (P - 1)) (n k : ℤ) :
    Fz (n + k * ((P : ℤ) - 1)) ≡ Fz n [ZMOD P] := by
  have hq : Fz ((P : ℤ) - 1) ≡ 0 [ZMOD P] := ((dvd_Fz_pred_iff hP.pos).mpr h).modEq_zero_int
  have hb : Fz ((P : ℤ) - 1 + 1) ≡ 1 [ZMOD P] := by
    rw [show (P : ℤ) - 1 + 1 = (P : ℤ) by ring, Fz_natCast]
    exact F_prime_modEq_one hP h
  simpa using Fz_add_mul_modEq_int hq hb (one_mul 1) k n

/-- **Diary lines 2234–2236 (page 68).** "But if q = P + 1, F_{q−1} R_P = −1 ∴ F_{q+1} R_P = −1. Again,
F_{q+2} R_P = −1, F_{q+3} R_P = −2 and so on. Hence, F_{q+n} R_P = −F_n R_P."

*Faithfulness: FAITHFUL, DETAIL ADDED. See `Fz_add_modEq`.* -/
theorem rem_q_add_succ {P : ℕ} (hP : P.Prime) (h : P ∣ F (P + 1)) (n : ℤ) :
    Fz ((P : ℤ) + 1 + n) ≡ -Fz n [ZMOD P] := by
  have hq : Fz ((P : ℤ) + 1) ≡ 0 [ZMOD P] := (dvd_Fz_succ_iff.mpr h).modEq_zero_int
  -- F_{q+1} = F_q + F_{q−1} = F_q + F_P leaves −1
  have hb : Fz ((P : ℤ) + 1 + 1) ≡ -1 [ZMOD P] := by
    rw [Fz_add_one, show (P : ℤ) + 1 - 1 = (P : ℤ) by ring, Fz_natCast]
    simpa using hq.add (F_prime_modEq_neg_one hP h)
  simpa using Fz_add_modEq hq hb n

/-- **Diary lines 2237–2240 (page 68), the first equation marked (vi).** "When n = q − 1, we have
F_{2q−1} R_P = (−1)(−1) = 1 ∴ F_{2q} R_P = 0, F_{2q+1} R_P = 1, F_{2q+2} R_P = 1 and so on. Thus,
F_{2q+n} R_P = F_n R_P."

*Faithfulness: FAITHFUL. Two steps of `q`, each changing the sign.* -/
theorem rem_two_q_add {P : ℕ} (hP : P.Prime) (h : P ∣ F (P + 1)) (n : ℤ) :
    Fz (2 * ((P : ℤ) + 1) + n) ≡ Fz n [ZMOD P] := by
  have h1 := rem_q_add_succ hP h ((P : ℤ) + 1 + n)
  have h2 := (rem_q_add_succ hP h n).neg
  rw [neg_neg] at h2
  rw [show 2 * ((P : ℤ) + 1) + n = (P : ℤ) + 1 + ((P : ℤ) + 1 + n) by ring]
  exact h1.trans h2

/-- **Diary line 2244 (page 68), the second equation marked (vi); equation (4) of the summary
(line 2260).** "Hence, F_{n+kq} R_P = (−1)ᵏ F_n R_P, if q = P + 1, k ∈ Z." In modern terms: if `P` divides
`F_{P+1}`, the series repeats modulo `P` with period `2(P + 1)`, and changes sign after `P + 1` steps.

*Faithfulness: FAITHFUL, DETAIL ADDED. See `Fz_add_mul_modEq_int`.* -/
theorem rem_vi {P : ℕ} (hP : P.Prime) (h : P ∣ F (P + 1)) (n k : ℤ) :
    Fz (n + k * ((P : ℤ) + 1)) ≡ minusOnePow k * Fz n [ZMOD P] := by
  have hq : Fz ((P : ℤ) + 1) ≡ 0 [ZMOD P] := (dvd_Fz_succ_iff.mpr h).modEq_zero_int
  have hb : Fz ((P : ℤ) + 1 + 1) ≡ -1 [ZMOD P] := by
    rw [Fz_add_one, show (P : ℤ) + 1 - 1 = (P : ℤ) by ring, Fz_natCast]
    simpa using hq.add (F_prime_modEq_neg_one hP h)
  have h1 := Fz_add_mul_modEq_int hq hb (by norm_num) k n
  -- (−1)^|k| is the sign (−1)ᵏ
  have e : (-1 : ℤ) ^ k.natAbs = minusOnePow k := by
    rcases Int.eq_nat_or_neg k with ⟨s, rfl | rfl⟩
    · rw [Int.natAbs_natCast, minusOnePow_natCast]
    · rw [Int.natAbs_neg, Int.natAbs_natCast, minusOnePow_neg, minusOnePow_natCast]
  rwa [e] at h1

/-- **Diary lines 2262–2263 (page 69), equation (5).** "Since F_P R_P = ∓1, we can write (3) and (4)
together as F_{n+kq} R_P = (F_P R_P)ᵏ F_n R_P." Here for a whole number `k`, so that the power is a power
of whole numbers.

*Faithfulness: FAITHFUL.* -/
theorem rem_5 {P : ℕ} (hP : P.Prime) {q : ℤ} (hq : q = (P : ℤ) + 1 ∨ q = (P : ℤ) - 1)
    (h : (P : ℤ) ∣ Fz q) (n : ℤ) (k : ℕ) : Fz (n + k * q) ≡ (F P : ℤ) ^ k * Fz n [ZMOD P] := by
  rcases hq with rfl | rfl
  · -- q = P + 1: equation (4), and F_P leaves −1
    have hd := dvd_Fz_succ_iff.mp h
    have h4 := rem_vi hP hd n k
    rw [minusOnePow_natCast] at h4
    have hpow : (-1 : ℤ) ^ k ≡ (F P : ℤ) ^ k [ZMOD P] := (F_prime_modEq_neg_one hP hd).symm.pow k
    exact h4.trans (hpow.mul_right _)
  · -- q = P − 1: equation (3), and F_P leaves 1
    have hd := (dvd_Fz_pred_iff hP.pos).mp h
    have h3 := rem_v hP hd n k
    have hpow : (1 : ℤ) ^ k ≡ (F P : ℤ) ^ k [ZMOD P] := (F_prime_modEq_one hP hd).symm.pow k
    rw [one_pow] at hpow
    have h5 := hpow.mul_right (Fz n)
    rw [one_mul] at h5
    exact h3.trans h5

/-! ## Special case: the middle term (page 69) -/

/-- **Diary line 2272 (page 69).** "(−1)^{(P+1)/2} = 1 or (−1)^{(P−1)/2} = −1 which are equivalent and
implies that 4 = F(P + 1)." For an odd number `P`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary states it; it is a matter of whether `(P + 1)/2` is
even.* -/
theorem neg_one_pow_half {P : ℕ} (hodd : Odd P) :
    ((-1 : ℤ) ^ ((P + 1) / 2) = 1 ↔ 4 ∣ P + 1) ∧ ((-1 : ℤ) ^ ((P - 1) / 2) = -1 ↔ 4 ∣ P + 1) := by
  obtain ⟨s, rfl⟩ := hodd
  have h1 : (2 * s + 1 + 1) / 2 = s + 1 := by omega
  have h2 : (2 * s + 1 - 1) / 2 = s := by omega
  rw [h1, h2, neg_one_pow_eq_one_iff_even (by norm_num), neg_one_pow_eq_neg_one_iff_odd (by norm_num)]
  constructor
  · constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, by omega⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, by omega⟩
  · constructor
    · rintro ⟨t, ht⟩
      exact ⟨t + 1, by omega⟩
    · rintro ⟨t, ht⟩
      exact ⟨t - 1, by omega⟩

/-- **Diary lines 2268–2273 (page 69), the special case.** "If n = q − n or n = q/2 then from (1), we get
(−1)^{q/2} F_{q/2} R_P = ± F_{q/2} R_P. Hence either F_{q/2} R_P = 0, or (−1)^{q/2} = ±1 = q − P … which …
implies that 4 = F(P + 1). Thus, if 4 = F(P − 1), ⇒ F_{q/2} R_P = 0."

In modern terms: a prime `P ≡ 1 (mod 4)` divides `F_{(P − (5/P))/2}` (`(5/P)` the Legendre symbol). Known
(Lucas, 1870s; also a result of D. H. Lehmer, 1930). Examples: `13 ∣ F_7`, `17 ∣ F_9`, `29 ∣ F_14`.

The diary's "hence either … or" hides a division by 2: when the two signs differ the equation says
`2 F_{q/2}` is a multiple of `P`, and `P` is odd.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's argument, case by case (`q = P + 1`, `q = P − 1`), with
the cancellation of 2 made explicit.* -/
theorem prime_dvd_F_half {P : ℕ} (hP : P.Prime) (h4 : 4 ∣ P - 1) {q : ℕ}
    (hq : q = P + 1 ∨ q = P - 1) (h : P ∣ F q) : P ∣ F (q / 2) := by
  have hP2 := hP.two_le
  obtain ⟨t, ht⟩ := h4
  -- equation (1) with n = q/2 says that 2 F_{q/2} is a multiple of P
  have key : (P : ℤ) ∣ 2 * (F (q / 2) : ℤ) := by
    rcases hq with rfl | rfl
    · -- q = P + 1 = 4t + 2; n = 2t + 1 is odd, so (−1)ⁿ = −1, and ±1 = +1
      have hn : (P + 1) / 2 = 2 * t + 1 := by omega
      have hi := rem_i hP (Or.inl rfl) (dvd_Fz_succ_iff.mpr h) ((2 * t + 1 : ℕ) : ℤ)
      rw [show (P : ℤ) + 1 - ((2 * t + 1 : ℕ) : ℤ) = ((2 * t + 1 : ℕ) : ℤ) by omega,
        show (P : ℤ) + 1 - P = 1 by ring, minusOnePow_natCast, Fz_natCast,
        Odd.neg_one_pow ⟨t, rfl⟩] at hi
      rw [hn]
      have hd := Int.modEq_iff_dvd.mp hi
      have e : 1 * (F (2 * t + 1) : ℤ) - -1 * (F (2 * t + 1) : ℤ) = 2 * (F (2 * t + 1) : ℤ) := by ring
      rwa [e] at hd
    · -- q = P − 1 = 4t; n = 2t is even, so (−1)ⁿ = 1, and ±1 = −1
      have hn : (P - 1) / 2 = 2 * t := by omega
      have hi := rem_i hP (Or.inr rfl) ((dvd_Fz_pred_iff hP.pos).mpr h) ((2 * t : ℕ) : ℤ)
      rw [show (P : ℤ) - 1 - ((2 * t : ℕ) : ℤ) = ((2 * t : ℕ) : ℤ) by omega,
        show (P : ℤ) - 1 - P = -1 by ring, minusOnePow_natCast, Fz_natCast,
        Even.neg_one_pow ⟨t, by ring⟩] at hi
      rw [hn]
      have hd := Int.modEq_iff_dvd.mp hi.symm
      have e : 1 * (F (2 * t) : ℤ) - -1 * (F (2 * t) : ℤ) = 2 * (F (2 * t) : ℤ) := by ring
      rwa [e] at hd
  -- P is odd, so P is a factor of F_{q/2}
  have key' : P ∣ 2 * F (q / 2) := by exact_mod_cast key
  rcases (Nat.Prime.dvd_mul hP).mp key' with h2 | h2
  · exfalso
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  · exact h2

/-- The examples of the special case: `13 = F(F_7)`, `17 = F(F_9)`, `29 = F(F_14)`. A numerical check, not
in the diary. -/
theorem prime_dvd_F_half_examples : 13 ∣ F 7 ∧ 17 ∣ F 9 ∧ 29 ∣ F 14 := by
  simp only [F_eq_fib]
  norm_num

end Rediscovery.V1.Ch6
