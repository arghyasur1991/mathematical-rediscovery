import Mathlib

/-!
# Volume 3, lines 3083–3112: "Chapter 5 Contd."; a prime factor of `c² + d²`; a bound on quotients

Notebook: `diary/volume_3/advanced_mathematics.md` lines 3083–3112. Scan `diary3/page69.jpg` (right-hand page,
Thursday 10 June 1999), read. The page holds three separate items, divided by ruled lines; the second and
third are marked with a star.

1. Lines 3083–3086, "Chapter 5 contd.": one more step of the notebook's "proceedings" on Fermat's Last Theorem
   (lines 1503–1560, in another file), ending "To be contd."
2. Lines 3091–3096: "To prove, if `P` is a prime no. and `P = F(c² + d²)`, then `4 = F(P−1)`".
3. Lines 3101–3112: "If `m = ^{an}Q_b` then `^{bm}Q_a < n ≤ ^{b(m+1)}Q_a`, where `a < b`".

| Notebook | Meaning | Lean |
|---|---|---|
| `△_P(x) = △_P(y)` | `x` and `y` leave the same remainder on division by `P` | `x ≡ y [ZMOD P]` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `ᵃQ_b`, `ᵃR_b` | quotient and remainder of `a` on division by `b` | `a / b`, `a % b` |
-/

namespace Rediscovery.V3.FLTContd2760

/-! ## 1. "Chapter 5 contd." (lines 3083–3086) -/

/-- **Notebook lines 3085–3086.** "∴ `△_P(c) = △_P(m)`. Now from (2) `△_P((a+b)(k(a+b) + P b^(P−1))) = △_P(c^P)` ⇒
`△_P(m^P (k m^P + P b^(P−1))) = △_P(c)` ⇒ `△_P(m·km) = △_P(c) = △_P(m)` ⇒ `△_P(k) = △_P(1/m)`."

Here (2) is the notebook's equation `c^P = (a+b)(k(a+b) + P b^(P−1))` (line 1516), `a + b = m^P` (line 1553), and
`P = F(c − m)` (line 1559); `P` does not divide `m`. The step is a valid deduction from those three; whether
numbers satisfying them exist is Fermat's Last Theorem, which the notebook does not claim to settle here.

*Faithfulness: FAITHFUL. Each of the notebook's four lines is a line of the proof (in the integers modulo
`P`, where `x^P = x`).* -/
theorem k_mul_m {P : ℕ} (hP : P.Prime) {a b c m k : ℤ}
    (h2 : c ^ P = (a + b) * (k * (a + b) + P * b ^ (P - 1))) (hab : a + b = m ^ P)
    (hcm : c ≡ m [ZMOD P]) (hm : ¬ (P : ℤ) ∣ m) : k * m ≡ 1 [ZMOD P] := by
  have := Fact.mk hP
  -- △(c) = △(m)
  have hc : (c : ZMod P) = (m : ZMod P) := (ZMod.intCast_eq_intCast_iff c m P).mpr hcm
  have hm0 : (m : ZMod P) ≠ 0 := fun h0 => hm ((ZMod.intCast_zmod_eq_zero_iff_dvd m P).mp h0)
  -- from (2): △((a+b)(k(a+b) + P b^(P−1))) = △(c^P)
  have h := congrArg (Int.cast : ℤ → ZMod P) h2
  rw [hab] at h
  push_cast at h
  -- △(m^P (k m^P + P b^(P−1))) = △(c), and then △(m·km) = △(c) = △(m)
  rw [ZMod.pow_card, ZMod.pow_card, hc, ZMod.natCast_self, zero_mul, add_zero] at h
  -- △(k) = △(1/m): cancel m
  have h3 : (m : ZMod P) * ((k : ZMod P) * (m : ZMod P) - 1) = 0 := by linear_combination -h
  have h4 : (k : ZMod P) * (m : ZMod P) = 1 := by
    rcases mul_eq_zero.mp h3 with h5 | h5
    · exact absurd h5 hm0
    · linear_combination h5
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  exact h4

/-- **Notebook line 3086**: "⇒ `△_P(k) = △_P(1/m) = △_P(m^(P−2))`. To be contd."

*Faithfulness: FAITHFUL. `1/m` is `m^(P−2)` because `m^(P−1)` leaves remainder 1 (Volume 1, Theorem 1).* -/
theorem k_eq_pow {P : ℕ} (hP : P.Prime) {a b c m k : ℤ}
    (h2 : c ^ P = (a + b) * (k * (a + b) + P * b ^ (P - 1))) (hab : a + b = m ^ P)
    (hcm : c ≡ m [ZMOD P]) (hm : ¬ (P : ℤ) ∣ m) : k ≡ m ^ (P - 2) [ZMOD P] := by
  have := Fact.mk hP
  have hm0 : (m : ZMod P) ≠ 0 := fun h0 => hm ((ZMod.intCast_zmod_eq_zero_iff_dvd m P).mp h0)
  have h1 := (ZMod.intCast_eq_intCast_iff _ _ P).mpr (k_mul_m hP h2 hab hcm hm)
  push_cast at h1
  have h2' : (m : ZMod P) ^ (P - 1) = 1 := ZMod.pow_card_sub_one_eq_one hm0
  have e : P - 1 = (P - 2) + 1 := by have := hP.two_le; omega
  rw [e, pow_succ] at h2'
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  calc (k : ZMod P) = (k : ZMod P) * ((m : ZMod P) ^ (P - 2) * (m : ZMod P)) := by rw [h2', mul_one]
    _ = ((k : ZMod P) * (m : ZMod P)) * (m : ZMod P) ^ (P - 2) := by ring
    _ = (m : ZMod P) ^ (P - 2) := by rw [h1, one_mul]

/-! ## 2. A prime factor of `c² + d²` (lines 3091–3096) -/

/-- **Notebook lines 3091–3096** (as on `page69.jpg`). "☆ To prove, if `P` is a prime no. and `P = F(c² + d²)`,
then `4 = F(P−1)`. Proof: `P = F(c² + d²) = F(c⁴ − d⁴)` ∴ `4 = F(P−1)`."

Classical: an odd prime dividing a sum of two squares prime to it is of the form `4k + 1` (Fermat; Euler). It is
half of the first supplement to the law of quadratic reciprocity. Volume 2 has the converse direction (the scan
`diary2/page129.jpg`).

The statement needs two conditions the notebook does not write: `P` odd, and `P` not a factor of `c` (so not of
`d`). Without them it is false (`P = 2`, `c = d = 1`; `P = 3`, `c = d = 3`).

The notebook's argument in full: `P` divides `c⁴ − d⁴` and not `c² − d²`, so `c/d` has n-function exactly 4, and
the n-function is a factor of `P − 1`. The last step is Volume 1's `ᵐN_P = F(P−1)` (Lagrange's theorem), taken
here from the library.

*Faithfulness: CORRECTED (the two missing conditions are added). The proof follows the notebook's line.* -/
theorem four_dvd_pred {P : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) {c d : ℤ} (h : (P : ℤ) ∣ c ^ 2 + d ^ 2)
    (hc : ¬ (P : ℤ) ∣ c) : 4 ∣ P - 1 := by
  have := Fact.mk hP
  have hc0 : (c : ZMod P) ≠ 0 := fun h0 => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c P).mp h0)
  have hsum : (c : ZMod P) ^ 2 + (d : ZMod P) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (c ^ 2 + d ^ 2) P).mpr h
    push_cast at this
    exact this
  have hd0 : (d : ZMod P) ≠ 0 := by
    intro h0
    rw [h0] at hsum
    simp at hsum
    exact hc0 hsum
  -- x = c/d satisfies x² = −1
  set x : ZMod P := (c : ZMod P) / (d : ZMod P) with hx
  have hx2 : x ^ 2 = -1 := by
    rw [hx, div_pow, div_eq_iff (pow_ne_zero 2 hd0)]
    linear_combination hsum
  -- P = F(c⁴ − d⁴): x⁴ = 1
  have hx4 : x ^ 2 ^ (1 + 1) = 1 := by
    have : x ^ 2 ^ (1 + 1) = (x ^ 2) ^ 2 := by ring
    rw [this, hx2]
    ring
  -- but P ≠ F(c² − d²): x² ≠ 1, because P is odd
  have hx2' : ¬ x ^ 2 ^ 1 = 1 := by
    rw [pow_one, hx2]
    intro h1
    have h2 : (2 : ZMod P) = 0 := by linear_combination -h1
    have h3 : ((2 : ℕ) : ZMod P) = 0 := by exact_mod_cast h2
    have h4 := (ZMod.natCast_eq_zero_iff 2 P).mp h3
    exact hP2 ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).mp h4)
  -- so the n-function of x is 4, and it is a factor of P − 1
  have hord : orderOf x = 2 ^ (1 + 1) := orderOf_eq_prime_pow hx2' hx4
  have hx0 : x ≠ 0 := div_ne_zero hc0 hd0
  have := ZMod.orderOf_dvd_card_sub_one hx0
  rw [hord] at this
  exact this

/-- The condition "`P` is odd" cannot be dropped: `2 = F(1² + 1²)` and `4 ≠ F(2 − 1)`. -/
example : (2 : ℤ) ∣ 1 ^ 2 + 1 ^ 2 ∧ ¬ (4 ∣ 2 - 1) := by decide

/-- The condition "`P ≠ F(c)`" cannot be dropped: `3 = F(3² + 3²)` and `4 ≠ F(3 − 1)`. -/
example : (3 : ℤ) ∣ 3 ^ 2 + 3 ^ 2 ∧ ¬ (4 ∣ 3 - 1) := by decide

/-! ## 3. A bound on quotients (lines 3101–3112) -/

/-- **Notebook lines 3101–3112, the two bounds that hold always.** "If `m = ^{an}Q_b` then …
`n ≤ ^{b(m+1)}Q_a`", and `^{bm}Q_a ≤ n`. Proof in the notebook: "`m = ^{an}Q_b` ∴ `bm = an − ^{an}R_b`. Let
`^{an}R_b = r` ∴ `an = bm + r` ⇒ `n = (bm + r)/a ≥ bm/a ≥ ^{bm}Q_a`. Also ∵ `r < b`,
`n = (bm + r)/a < b(m+1)/a`. As `n ∈ N` ∴ `n ≤ ^{b(m+1)}Q_a`."

*Faithfulness: FAITHFUL. The notebook's "where `a < b`" is not needed.* -/
theorem quotient_bounds {a b n m : ℕ} (ha : 0 < a) (hb : 0 < b) (hm : m = a * n / b) :
    b * m / a ≤ n ∧ n ≤ b * (m + 1) / a := by
  -- an = bm + r, r < b
  have h1 : b * m + a * n % b = a * n := by rw [hm]; exact Nat.div_add_mod (a * n) b
  have h2 : a * n % b < b := Nat.mod_lt _ hb
  constructor
  · -- n ≥ bm/a
    apply Nat.div_le_of_le_mul
    omega
  · -- n < b(m+1)/a, and n is a whole number
    rw [Nat.le_div_iff_mul_le ha, Nat.mul_add, Nat.mul_comm n a]
    omega

/-- **Notebook lines 3101–3112, as written on the page: "`^{bm}Q_a < n ≤ ^{b(m+1)}Q_a`".** The strict inequality
on the left holds when `b` is not a factor of `an` (the remainder `r` is not 0), which is the case in the
notebook's use of it (`b` a prime, `a` and `n` smaller).

*Faithfulness: CORRECTED. As written the statement is false when `b = F(an)`: `strict_bound_fails`. In the
proof the page has "`n = (bm + r)/a > bm/a`", which needs `r > 0`.* -/
theorem quotient_bounds_strict {a b n m : ℕ} (ha : 0 < a) (hb : 0 < b) (hm : m = a * n / b)
    (hr : ¬ b ∣ a * n) : b * m / a < n ∧ n ≤ b * (m + 1) / a := by
  refine ⟨?_, (quotient_bounds ha hb hm).2⟩
  have h1 : b * m + a * n % b = a * n := by rw [hm]; exact Nat.div_add_mod (a * n) b
  have h3 : 0 < a * n % b := Nat.pos_of_ne_zero fun h0 => hr (Nat.dvd_of_mod_eq_zero h0)
  apply Nat.div_lt_of_lt_mul
  omega

/-- The strict form fails when the remainder is 0: `a = 2`, `b = 4`, `n = 2` (with `a < b`). Then `m = 1` and
`^{bm}Q_a = 2 = n`. -/
theorem strict_bound_fails : (2 : ℕ) < 4 ∧ 2 * 2 / 4 = 1 ∧ ¬ (4 * 1 / 2 < 2) := by decide

end Rediscovery.V3.FLTContd2760
