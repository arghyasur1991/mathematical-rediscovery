import Rediscovery.Volume1.Ch6_Sec1_4_Identities

/-!
# Volume 1, Chapter 6, §6.5: negative index; "two important formulas"

Diary: `diary/volume_1/math_research_diary.md` lines 1814–1856 (pages 56–57).

| Diary | Meaning | Lean |
|---|---|---|
| `F_n`, `F_{−n}` | Fibonacci number with any integer index | `Fz n`, `Fz (-n)` |
| `F_n`, `n` a whole number | | `F n` |
| `(−1)ⁿ`, `n` an integer | sign | `minusOnePow n` |
| `c` | `F_{k−1} + F_{k+1}` | `cLucas k` |
| `a = F(b)` | `a` is a factor of `b` (not a Fibonacci number) | `a ∣ b` |

The definition of the negative-index terms (line 1815: "F_{−1} by F_1 − F_0, again F_{−2} = F_0 − F_{−1} and
so on") is `Fneg` / `Fz` in `Ch6_Defs.lean`.
-/

namespace Rediscovery.V1.Ch6

/-! ## The value of `F_{−n}` (page 56) -/

/-- **Diary lines 1816–1823 (page 56).** "We know F_{km} = c F_{k(m−1)} + (−1)^{k−1} F_{k(m−2)}. If m = 1,
we have F_k = c F_0 + (−1)^{k−1} F_{−k}. ∴ F_{−k} = (−1)^{k−1} F_k ⇒ F_{−n} = (−1)^{n−1} F_n." Known;
`Int.fib_neg` in the library.

The rule of §6.4 with `m = 1` involves the index `k(m − 2) = −k`. That is allowed: the rule was derived from
equations (ii) and (v), whose derivations use only "each term is the sum of the preceding two", and the
negative-index terms are defined by that same rule (see the note at the top of `Ch6_Sec1_4_Identities`).
The diary does not say this.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's argument; the detail added is that the rule of §6.4 is
valid when an index is negative. The last step multiplies both sides by `(−1)^{k−1}`.* -/
theorem Fz_neg (n : ℤ) : Fz (-n) = minusOnePow (n - 1) * Fz n := by
  -- the rule of §6.4 with m = 1: F_n = c F_0 + (−1)^{n−1} F_{−n}
  have h := F_mul_rule n 1
  rw [mul_one, show n * (1 - 1) = 0 by ring, show n * (1 - 2) = -n by ring, Fz_zero, mul_zero,
    zero_add] at h
  -- ∴ F_{−n} = (−1)^{n−1} F_n
  rw [h, ← mul_assoc, minusOnePow_mul_self, one_mul]

/-- **Diary line 1824 (page 56).** "Thus if n is odd, F_{−n} is equal to F_n…"

*Faithfulness: FAITHFUL.* -/
theorem Fz_neg_of_odd {n : ℤ} (h : Odd n) : Fz (-n) = Fz n := by
  rw [Fz_neg, minusOnePow_even (Odd.sub_odd h odd_one), one_mul]

/-- **Diary line 1824 (page 56).** "…otherwise F_{−n} is the negative of F_n."

*Faithfulness: FAITHFUL.* -/
theorem Fz_neg_of_even {n : ℤ} (h : Even n) : Fz (-n) = -Fz n := by
  rw [Fz_neg, minusOnePow_odd (Even.sub_odd h odd_one), neg_one_mul]

/-- **Bridge.** The backward terms `Fneg n` (the diary's `F_{−n}`, built by repeated subtraction) in terms
of the ordinary ones: `F_{−n} = (−1)^{n+1} F_n` for a whole number `n`. -/
theorem Fneg_eq (n : ℕ) : Fneg n = (-1) ^ (n + 1) * (F n : ℤ) := by
  rw [← Fz_neg_natCast, Fz_neg, minusOnePow_pred, minusOnePow_natCast, Fz_natCast, pow_succ]
  ring

/-- **Diary line 1757 (page 54): "F_k = F(F_{km}) where m ∈ Z".** The "important theorem" of §6.4 for every
integer `m`, negative ones included.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's induction (`Fz_dvd_Fz_mul_nat`) covers `m ≥ 0`. For
negative `m` the diary gives nothing; it follows from `F_{−n} = ± F_n`.* -/
theorem Fz_dvd_Fz_mul (k m : ℤ) : Fz k ∣ Fz (k * m) := by
  rcases Int.eq_nat_or_neg m with ⟨s, rfl | rfl⟩
  · exact Fz_dvd_Fz_mul_nat k s
  · rw [show k * -(s : ℤ) = -(k * s) by ring, Fz_neg]
    exact Dvd.dvd.mul_left (Fz_dvd_Fz_mul_nat k s) _

/-! ## "Two important formulas" (pages 56–57) -/

/-- **Diary lines 1827–1839 (pages 56–57), formula (1).** "F_{k−1} F_{k+1} − (F_k)² = (−1)^k." This is
**Cassini's identity** (Cassini 1680; Simson 1753).

The diary's proof: "In eqⁿ (iv), if we put a = k + 1 and n + a − 1 = k − 1, then … n = −1", so
`(−1)^k F_{−1} = F_{k+1} F_{k−1} − F_k F_k`, and `F_{−1} = 1`.

*Faithfulness: FAITHFUL.* -/
theorem cassini (k : ℤ) : Fz (k - 1) * Fz (k + 1) - Fz k ^ 2 = minusOnePow k := by
  -- equation (iv) with a = k + 1, n = −1
  have h := expansion_iv (-1) (k + 1)
  rw [show k + 1 - 1 = k by ring, show -1 + (k + 1) - 1 = k - 1 by ring,
    show -1 + (k + 1) = k by ring, Fz_neg_one, mul_one] at h
  rw [h]
  ring

/-- **Diary lines 1844–1850 (page 57), formula (2).** "F_{k−1} F_{k+2} − F_k F_{k+1} = (−1)^k."

The diary's proof: "In eqⁿ (iv), if we put a = k + 2 … so that n = −2, then
F_{k+2} F_{k−1} − F_k F_{k+1} = (−1)^{k+1} F_{−2} = (−1)^k (∵ F_{−2} = −1)."

*Faithfulness: FAITHFUL.* -/
theorem four_consecutive (k : ℤ) :
    Fz (k - 1) * Fz (k + 2) - Fz k * Fz (k + 1) = minusOnePow k := by
  -- equation (iv) with a = k + 2, n = −2
  have h := expansion_iv (-2) (k + 2)
  rw [show k + 2 - 1 = k + 1 by ring, show -2 + (k + 2) - 1 = k - 1 by ring,
    show -2 + (k + 2) = k by ring, Fz_neg_two, minusOnePow_succ] at h
  linarith

/-- **Formula (1) for whole numbers** `k ≥ 1`: `F_{k−1} F_{k+1} − F_k² = (−1)^k`.

*Faithfulness: FAITHFUL. It is `cassini` read in whole numbers.* -/
theorem cassini_nat {k : ℕ} (hk : 1 ≤ k) :
    (F (k - 1) : ℤ) * F (k + 1) - (F k : ℤ) ^ 2 = (-1) ^ k := by
  have h := cassini (k : ℤ)
  rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
    show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, minusOnePow_natCast] at h
  simpa only [Fz_natCast] using h

/-- **Formula (2) for whole numbers** `k ≥ 1`: `F_{k−1} F_{k+2} − F_k F_{k+1} = (−1)^k`.

*Faithfulness: FAITHFUL. It is `four_consecutive` read in whole numbers.* -/
theorem four_consecutive_nat {k : ℕ} (hk : 1 ≤ k) :
    (F (k - 1) : ℤ) * F (k + 2) - (F k : ℤ) * F (k + 1) = (-1) ^ k := by
  have h := four_consecutive (k : ℤ)
  rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
    show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by push_cast; ring,
    show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, minusOnePow_natCast] at h
  simpa only [Fz_natCast] using h

/-- **Diary line 1855 (page 57), formula (1) in words.** "If a, b and c are three consecutive fibonacci
nos., products of the extremes subtracted from the square of the middle is always 1 numerically."

*Faithfulness: FAITHFUL.* -/
theorem three_consecutive_in_words (n : ℕ) :
    ((F (n + 1) : ℤ) ^ 2 - (F n : ℤ) * F (n + 2)).natAbs = 1 := by
  have h := cassini_nat (k := n + 1) (Nat.succ_pos n)
  rw [Nat.add_sub_cancel] at h
  have e : (F (n + 1) : ℤ) ^ 2 - (F n : ℤ) * F (n + 2) = -(-1) ^ (n + 1) := by rw [← h]; ring
  rw [e, Int.natAbs_neg, Int.natAbs_pow]
  simp

/-- **Diary line 1856 (page 57), formula (2) in words.** "If there are four consecutive fibonacci nos.,
numerically difference of the products of extremes and means is always 1."

*Faithfulness: FAITHFUL.* -/
theorem four_consecutive_in_words (n : ℕ) :
    ((F n : ℤ) * F (n + 3) - (F (n + 1) : ℤ) * F (n + 2)).natAbs = 1 := by
  have h := four_consecutive_nat (k := n + 1) (Nat.succ_pos n)
  rw [Nat.add_sub_cancel] at h
  rw [h, Int.natAbs_pow]
  simp

end Rediscovery.V1.Ch6
