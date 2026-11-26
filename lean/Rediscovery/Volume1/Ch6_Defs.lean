import Mathlib

/-!
# Volume 1, Chapter 6 (Fibonacci series): shared definitions

Diary: `diary/volume_1/math_research_diary.md`, §6.1 (lines 1650–1663, page 51), §6.2 (line 1667, page 51),
§6.4 (line 1759, page 54) and §6.5 (line 1815, page 56).

This file holds only what every later section of the chapter needs: the diary's Fibonacci numbers, their
extension to negative indices, the sign `(−1)ⁿ` for an integer `n`, the quantity `c = F_{k−1} + F_{k+1}` and the
golden ratio. Each is defined the way the diary defines it, with a bridge lemma to the library's notion.

| Diary | Meaning | Lean |
|---|---|---|
| `ᵃ_bF_n` | `n`th term of the series `a, b, a+b, a+2b, …` (counted from 1) | `FSeries a b n` |
| `F_n`, `n` a whole number | `n`th term of the "general F-series" `1, 1, 2, 3, 5, …`; `F_0 = 0` | `F n` |
| `F_n`, `n` any integer | the same series continued backwards (§6.5) | `Fz n` |
| `F_{−n}` | the backward terms on their own | `Fneg n` |
| `(−1)ⁿ`, `n` any integer | `1` if `n` is even, `−1` if `n` is odd | `minusOnePow n` |
| `c` (for a given `k`) | `F_{k−1} + F_{k+1}` | `cLucas k` |
| `G.R.` | the golden ratio `(1 + √5)/2` | `GR` |

**Two meanings of the letter F.** In this chapter `F_n` (with a subscript) is a Fibonacci number. In the whole
diary `a = F(b)` (with brackets) means "`a` is a factor of `b`", written `a ∣ b` in Lean. The two are kept apart
here: the Lean names `F`, `Fz`, `Fneg`, `FSeries` are always Fibonacci numbers.

**Numbering.** The diary has `F_1 = F_2 = 1` and `F_0 = 0`. That is the library's numbering too
(`Nat.fib 0 = 0`, `Nat.fib 1 = 1`, `Nat.fib 2 = 1`), so there is no index shift: `F n = Nat.fib n` (`F_eq_fib`)
and `Fz n = Int.fib n` (`Fz_eq_intFib`).
-/

namespace Rediscovery.V1.Ch6

/-! ## §6.1: the F-series -/

/-- **Diary lines 1651–1655 and 1662 (page 51).** "The series starting with a and b such that every term of
the series is the sum of the preceding two": `a, b, a+b, a+2b, 2a+3b, …`. `FSeries a b n` is the `n`th term,
counted from 1 as the diary counts.

The value at `n = 0` is the term before the first one, `b − a`, found the way the diary finds `F_0`
("F_0 = F_2 − F_1", line 1660). The diary asks for `a < b`; with `a ≤ b` the subtraction is exact. -/
def FSeries (a b : ℕ) : ℕ → ℕ
  | 0 => b - a
  | 1 => a
  | 2 => b
  | (n + 3) => FSeries a b (n + 1) + FSeries a b (n + 2)

/-- **Diary lines 1656–1660 (page 51).** "If a = b = 1, then the series is known as the general Fibonacci
series… nth term of F-series shall be denoted as F_n. ∴ F_1 = F_2 = 1. ∴ F_0 = F_2 − F_1 = 0."

The modern name is the Fibonacci sequence; see `F_eq_fib` for the bridge to the library's `Nat.fib`. -/
def F (n : ℕ) : ℕ := FSeries 1 1 n

@[simp] theorem FSeries_zero (a b : ℕ) : FSeries a b 0 = b - a := rfl
@[simp] theorem FSeries_one (a b : ℕ) : FSeries a b 1 = a := rfl
@[simp] theorem FSeries_two (a b : ℕ) : FSeries a b 2 = b := rfl

/-- "Every term of the series is the sum of the preceding two", from the third term on. -/
theorem FSeries_add_three (a b n : ℕ) :
    FSeries a b (n + 3) = FSeries a b (n + 1) + FSeries a b (n + 2) := rfl

/-- The same rule one step earlier, where it needs `a ≤ b` (the term before the first is `b − a`). -/
theorem FSeries_add_two {a b : ℕ} (h : a ≤ b) (n : ℕ) :
    FSeries a b (n + 2) = FSeries a b n + FSeries a b (n + 1) := by
  cases n with
  | zero => simp [Nat.sub_add_cancel h]
  | succ n => rfl

/-- **Diary line 1660.** `F_0 = 0`. -/
@[simp] theorem F_zero : F 0 = 0 := rfl

/-- **Diary line 1658.** `F_1 = 1`. -/
@[simp] theorem F_one : F 1 = 1 := rfl

/-- **Diary line 1658.** `F_2 = 1`. -/
@[simp] theorem F_two : F 2 = 1 := rfl

/-- **Diary line 1655.** Every term is the sum of the preceding two: `F_{n+2} = F_n + F_{n+1}`. -/
theorem F_add_two (n : ℕ) : F (n + 2) = F n + F (n + 1) :=
  FSeries_add_two (le_refl 1) n

/-- **Bridge to the library.** The diary's `F_n` is the library's `Nat.fib n`, with the same numbering
(`F_0 = 0`, `F_1 = F_2 = 1`): no index shift. -/
theorem F_eq_fib (n : ℕ) : F n = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h0 h1 => rw [F_add_two, Nat.fib_add_two, h0, h1]

/-- `F_n > 0` for `n > 0`. -/
theorem F_pos {n : ℕ} (hn : 0 < n) : 0 < F n := by
  rw [F_eq_fib]
  exact Nat.fib_pos.mpr hn

/-! ## §6.5: negative index -/

/-- **Diary line 1815 (page 56).** "We have F_0 = 0, F_1 = 1. We can find F_{−1} by F_1 − F_0. Again
F_{−2} = F_0 − F_{−1} and so on." `Fneg n` is the diary's `F_{−n}`, built backwards by that rule:
`F_{−(n+2)} = F_{−n} − F_{−(n+1)}`. -/
def Fneg : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (n + 2) => Fneg n - Fneg (n + 1)

/-- **Diary line 1815: "Thus F_{−n} is a part of F-series."** The F-series with any integer index: `F_n` for
`n ≥ 0`, and the backward terms `Fneg` for `n < 0`. See `Fz_add_two` (the rule "each term is the sum of the
preceding two" holds at every integer) and `Fz_eq_intFib` (the library's `Int.fib`). -/
def Fz : ℤ → ℤ
  | Int.ofNat n => (F n : ℤ)
  | Int.negSucc n => Fneg (n + 1)

@[simp] theorem Fneg_zero : Fneg 0 = 0 := rfl
@[simp] theorem Fneg_one : Fneg 1 = 1 := rfl
theorem Fneg_add_two (n : ℕ) : Fneg (n + 2) = Fneg n - Fneg (n + 1) := rfl

/-- **Bridge between the two index sets.** For a whole number `n`, the integer-indexed series agrees with
the natural-indexed one. -/
@[simp] theorem Fz_natCast (n : ℕ) : Fz (n : ℤ) = (F n : ℤ) := rfl

/-- For a whole number `n`, `Fz (−n)` is the diary's backward term `F_{−n}`. -/
theorem Fz_neg_natCast (n : ℕ) : Fz (-(n : ℤ)) = Fneg n := by
  cases n with
  | zero => rfl
  | succ n => rfl

@[simp] theorem Fz_zero : Fz 0 = 0 := rfl
@[simp] theorem Fz_one : Fz 1 = 1 := rfl
@[simp] theorem Fz_two : Fz 2 = 1 := rfl

/-- **Diary line 1839:** "F_{−1} = 1". -/
@[simp] theorem Fz_neg_one : Fz (-1) = 1 := rfl

/-- **Diary line 1850:** "F_{−2} = −1". -/
@[simp] theorem Fz_neg_two : Fz (-2) = -1 := rfl

/-- **The rule of the series at every integer index:** `F_{n+2} = F_n + F_{n+1}` for all integers `n`.
For `n ≥ 0` it is `F_add_two`; for `n < 0` it is the backward rule that defines `Fneg`. Everything the
chapter proves about `Fz` is derived from this rule and the two values `F_0 = 0`, `F_1 = 1`. -/
theorem Fz_add_two (n : ℤ) : Fz (n + 2) = Fz n + Fz (n + 1) := by
  rcases n with n | n
  · -- n ≥ 0
    show Fz (((n + 2 : ℕ) : ℤ)) = Fz (n : ℤ) + Fz ((n + 1 : ℕ) : ℤ)
    simp only [Fz_natCast, F_add_two]
    push_cast
    ring
  · -- n = −(n+1)
    rcases n with _ | _ | n
    · -- n = −1: F_1 = F_{−1} + F_0
      rfl
    · -- n = −2: F_0 = F_{−2} + F_{−1}
      rfl
    · -- n = −(n+3): F_{−(n+1)} = F_{−(n+3)} + F_{−(n+2)}
      show Fneg (n + 1) = Fneg (n + 3) + Fneg (n + 2)
      rw [Fneg_add_two (n + 1)]
      ring

/-- The rule read one step later: `F_{n+1} = F_n + F_{n−1}`. -/
theorem Fz_add_one (n : ℤ) : Fz (n + 1) = Fz n + Fz (n - 1) := by
  have h := Fz_add_two (n - 1)
  rw [show n - 1 + 2 = n + 1 by ring, show n - 1 + 1 = n by ring] at h
  rw [h]; ring

/-- The rule read backwards: `F_{n−1} = F_{n+1} − F_n`. -/
theorem Fz_sub_one (n : ℤ) : Fz (n - 1) = Fz (n + 1) - Fz n := by
  rw [Fz_add_one]; ring

/-- The rule read backwards, as in the diary's "F_{−2} = F_0 − F_{−1}": `F_{n−2} = F_n − F_{n−1}`. -/
theorem Fz_sub_two (n : ℤ) : Fz (n - 2) = Fz n - Fz (n - 1) := by
  have h := Fz_add_two (n - 2)
  rw [show n - 2 + 2 = n by ring, show n - 2 + 1 = n - 1 by ring] at h
  rw [h]; ring

/-- A series on the integers that obeys the rule and starts `0, 1` at indices `0, 1` is the F-series. -/
theorem eq_Fz_of_rule {f : ℤ → ℤ} (h0 : f 0 = 0) (h1 : f 1 = 1)
    (rule : ∀ n : ℤ, f (n + 2) = f n + f (n + 1)) (n : ℤ) : f n = Fz n := by
  -- forwards, two terms at a time
  have fwd : ∀ m : ℕ, f m = Fz m ∧ f (m + 1) = Fz (m + 1) := by
    intro m
    induction m with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ m ih =>
      refine ⟨by push_cast; exact ih.2, ?_⟩
      have e : ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 := by push_cast; ring
      rw [e, rule, Fz_add_two, ih.1, ih.2]
  -- backwards, two terms at a time
  have bwd : ∀ m : ℕ, f (-(m : ℤ)) = Fz (-(m : ℤ)) ∧ f (-(m : ℤ) + 1) = Fz (-(m : ℤ) + 1) := by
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
      linarith [ih.1, ih.2]
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact (fwd m).1
  · exact (bwd m).1

/-- **Bridge to the library.** The diary's F-series on the integers is the library's `Int.fib`. -/
theorem Fz_eq_intFib (n : ℤ) : Fz n = Int.fib n :=
  (eq_Fz_of_rule (f := Int.fib) Int.fib_zero Int.fib_one Int.fib_add_two n).symm

/-! ## The sign `(−1)ⁿ` for an integer `n` -/

/-- The diary's `(−1)ⁿ` where the exponent `n` is any integer, as in `(−1)^{a−1}` or `(−1)^{a+k−1}` with
`a`, `k` "any two integers": `1` if `n` is even and `−1` if `n` is odd. (It is the library's
`Int.negOnePow`, read as an integer.) -/
def minusOnePow (n : ℤ) : ℤ := ((n.negOnePow : ℤˣ) : ℤ)

/-- For a whole-number exponent it is the ordinary power. -/
theorem minusOnePow_natCast (n : ℕ) : minusOnePow (n : ℤ) = (-1) ^ n :=
  Int.coe_negOnePow_natCast n

@[simp] theorem minusOnePow_zero : minusOnePow 0 = 1 := rfl
@[simp] theorem minusOnePow_one : minusOnePow 1 = -1 := rfl

theorem minusOnePow_add (m n : ℤ) : minusOnePow (m + n) = minusOnePow m * minusOnePow n := by
  simp [minusOnePow, Int.negOnePow_add]

theorem minusOnePow_succ (n : ℤ) : minusOnePow (n + 1) = -minusOnePow n := by
  simp [minusOnePow, Int.negOnePow_succ]

theorem minusOnePow_pred (n : ℤ) : minusOnePow (n - 1) = -minusOnePow n := by
  have h := minusOnePow_succ (n - 1)
  rw [sub_add_cancel] at h
  rw [h]; ring

theorem minusOnePow_neg (n : ℤ) : minusOnePow (-n) = minusOnePow n := by
  simp [minusOnePow, Int.negOnePow_neg]

theorem minusOnePow_sub (m n : ℤ) : minusOnePow (m - n) = minusOnePow m * minusOnePow n := by
  rw [sub_eq_add_neg, minusOnePow_add, minusOnePow_neg]

/-- `(−1)ⁿ · (−1)ⁿ = 1`. -/
@[simp] theorem minusOnePow_mul_self (n : ℤ) : minusOnePow n * minusOnePow n = 1 := by
  rw [← minusOnePow_add, ← two_mul]
  simp [minusOnePow, Int.negOnePow_two_mul]

theorem minusOnePow_sq (n : ℤ) : minusOnePow n ^ 2 = 1 := by
  rw [sq, minusOnePow_mul_self]

theorem minusOnePow_even {n : ℤ} (h : Even n) : minusOnePow n = 1 := by
  simp [minusOnePow, Int.negOnePow_even n h]

theorem minusOnePow_odd {n : ℤ} (h : Odd n) : minusOnePow n = -1 := by
  simp [minusOnePow, Int.negOnePow_odd n h]

/-- `(−1)ⁿ` is `1` or `−1`. -/
theorem minusOnePow_eq_or (n : ℤ) : minusOnePow n = 1 ∨ minusOnePow n = -1 := by
  rcases Int.even_or_odd n with h | h
  · exact Or.inl (minusOnePow_even h)
  · exact Or.inr (minusOnePow_odd h)

/-! ## §6.4: the quantity `c` -/

/-- **Diary line 1759 (page 54).** "c = F_{k−1} + F_{k+1}", the multiplier in the diary's rule
`F_{km} = c F_{k(m−1)} + (−1)^{k−1} F_{k(m−2)}`. It depends on `k`. The modern name is the `k`th Lucas
number `L_k`. -/
def cLucas (k : ℤ) : ℤ := Fz (k - 1) + Fz (k + 1)

/-- **Diary line 2024:** "C = F_{k−1} + F_{k+1} = 2F_{k−1} + F_k". -/
theorem cLucas_eq (k : ℤ) : cLucas k = 2 * Fz (k - 1) + Fz k := by
  rw [cLucas, Fz_add_one]; ring

/-- **Diary line 1808:** "If k = 1, c = F_0 + F_2 = 1". -/
@[simp] theorem cLucas_one : cLucas 1 = 1 := rfl

/-! ## §6.2: the golden ratio -/

/-- **Diary line 1667 (page 51).** "This G.R. is the golden ratio and its value is (1+√5)/2." The diary
introduces it as the limit of `F_{n+1}/F_n`; that it is the limit is proved in `Ch6_Sec1_4_Identities`. -/
noncomputable def GR : ℝ := (1 + Real.sqrt 5) / 2

/-- **Bridge to the library.** The diary's golden ratio is the library's `Real.goldenRatio`. -/
theorem GR_eq_goldenRatio : GR = Real.goldenRatio := rfl

end Rediscovery.V1.Ch6
