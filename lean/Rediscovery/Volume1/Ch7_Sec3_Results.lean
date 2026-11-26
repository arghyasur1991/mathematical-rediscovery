import Rediscovery.Volume1.Ch7_Defs
import Rediscovery.Volume1.Ch6_Sec1_4_Identities

/-!
# Volume 1, Chapter 7, §7.3: some important results

Diary: `diary/volume_1/math_research_diary.md` lines 2788–2943 (pages 87–92).

This file comes before `Ch7_Sec2_G` in the import order although §7.3 comes after §7.2 in the diary: the
proof of the conversion formula in §7.2 uses `F_{−n} = (−1)^{n−1} F_n / bⁿ` with the note "(proof later)",
and the proof is special case (b) of this section. Nothing in this section uses `G`.

| Diary | Meaning | Lean |
|---|---|---|
| `F_n` | the general series of §7.1, any integer index | `GFz a b n` |
| `(−b)ⁿ`, `(−1/b)ⁿ`, `n` any integer | integer powers (`b ≠ 0`) | `(-b) ^ n`, `(-1 / b) ^ n` with `n : ℤ` |
| `c` (for a given `k`) | `F_{k−1} + F_{k+1}/b` | `cMult a b k` |
| `d` (for a given `k`) | `−(−b)^k` | `-(-b) ^ k` |
| the bracket `c^{m−1} + ᵐ⁻²C₁ c^{m−3} d + ᵐ⁻³C₂ c^{m−5} d² + …` | | `gbracket c d m` |
| `m = F(n)` | `m` is a factor of `n` | `m ∣ n` |

**Where the numbers live.** The diary takes `a`, `b` real, `b ≠ 0`, and the indices "m, n ∈ Z". Every proof
in this section uses only the rule `F_m = a F_{m−1} + b F_{m−2}` at integer indices and division by `b`, so
the results are stated for any field `K` and `b ≠ 0` (hypothesis `hb`).
-/

namespace Rediscovery.V1.Ch7

section Field

variable {K : Type*} [Field K] (a : K) {b : K}

/-! ## Small facts about integer powers of `−b` and `−1/b` -/

theorem neg_ne_zero_of_ne_zero (hb : b ≠ 0) : -b ≠ 0 := neg_ne_zero.mpr hb

/-- `(−1/b)ⁿ = 1/(−b)ⁿ`. -/
theorem neg_one_div_zpow (b : K) (n : ℤ) : (-1 / b) ^ n = ((-b) ^ n)⁻¹ := by
  rw [show (-1 / b : K) = (-b)⁻¹ by rw [neg_div, inv_neg, one_div], inv_zpow]

/-- `(−1)ⁿ b^{n+1} = −(−b)^{n+1}`: the diary writes the left side on pages 90–91 and the right side on
page 89. -/
theorem neg_one_zpow_mul_zpow_succ (b : K) (n : ℤ) : (-1 : K) ^ n * b ^ (n + 1) = -(-b) ^ (n + 1) := by
  rw [show (-b : K) = -1 * b by ring, mul_zpow, zpow_add_one₀ (by norm_num : (-1 : K) ≠ 0)]
  ring

/-! ## Rule of expansion (1) (pages 87–88) -/

/-- **Diary lines 2798–2804 (page 88).** "R = F_m F_n + b F_{m−1} F_{n−1} = F_m (a F_{n−1} + b F_{n−2}) + b
F_{m−1} F_{n−1} = F_{n−1} (a F_m + b F_{m−1}) + b F_m F_{n−2} = F_{n−1} F_{m+1} + b F_m F_{n−2}": one step,
moving `m` up and `n` down.

*Faithfulness: FAITHFUL. The diary's three lines.* -/
theorem expansion1_step (hb : b ≠ 0) (m n : ℤ) :
    GFz a b m * GFz a b n + b * GFz a b (m - 1) * GFz a b (n - 1)
      = GFz a b (n - 1) * GFz a b (m + 1) + b * GFz a b m * GFz a b (n - 2) := by
  -- F_n = a F_{n−1} + b F_{n−2}
  have hn : GFz a b n = a * GFz a b (n - 1) + b * GFz a b (n - 2) := GFz_rule a hb n
  -- a F_m + b F_{m−1} = F_{m+1}
  have hm : GFz a b (m + 1) = a * GFz a b m + b * GFz a b (m - 1) := GFz_add_one a hb m
  calc GFz a b m * GFz a b n + b * GFz a b (m - 1) * GFz a b (n - 1)
      = GFz a b m * (a * GFz a b (n - 1) + b * GFz a b (n - 2))
          + b * GFz a b (m - 1) * GFz a b (n - 1) := by rw [← hn]
    _ = GFz a b (n - 1) * (a * GFz a b m + b * GFz a b (m - 1)) + b * GFz a b m * GFz a b (n - 2) := by
        ring
    _ = GFz a b (n - 1) * GFz a b (m + 1) + b * GFz a b m * GFz a b (n - 2) := by rw [← hm]

/-- **Diary lines 2806–2807 (page 88).** "In the similar way, we can show that R.H.S = F_{m+r} F_{n−r} + b
F_{m+r−1} F_{n−r−1}, r ∈ Z."

*Faithfulness: FAITHFUL, DETAIL ADDED. "In the similar way" is made an induction on `r`, each step being
`expansion1_step`.* -/
theorem expansion1_r (hb : b ≠ 0) (m n : ℤ) (r : ℕ) :
    GFz a b m * GFz a b n + b * GFz a b (m - 1) * GFz a b (n - 1)
      = GFz a b (m + r) * GFz a b (n - r) + b * GFz a b (m + r - 1) * GFz a b (n - r - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have step := expansion1_step a hb (m + r) (n - r)
    have e1 : m + ((r + 1 : ℕ) : ℤ) = m + r + 1 := by push_cast; ring
    have e2 : n - ((r + 1 : ℕ) : ℤ) = n - r - 1 := by push_cast; ring
    have e3 : m + (r : ℤ) + 1 - 1 = m + r := by ring
    have e4 : n - (r : ℤ) - 1 - 1 = n - r - 2 := by ring
    rw [e1, e2, e3, e4, ih, step]
    ring

/-- **The same for any integer `r`** ("r ∈ Z" in the diary). The diary then takes `r = n`, which may be any
integer.

*Faithfulness: FAITHFUL, DETAIL ADDED. For `r = −s` the equation is `expansion1_r` itself with `m − s`,
`n + s` in place of `m`, `n`, read from right to left.* -/
theorem expansion1_r_int (hb : b ≠ 0) (m n r : ℤ) :
    GFz a b m * GFz a b n + b * GFz a b (m - 1) * GFz a b (n - 1)
      = GFz a b (m + r) * GFz a b (n - r) + b * GFz a b (m + r - 1) * GFz a b (n - r - 1) := by
  rcases Int.eq_nat_or_neg r with ⟨s, rfl | rfl⟩
  · exact expansion1_r a hb m n s
  · have h := expansion1_r a hb (m - s) (n + s) s
    rw [show m - (s : ℤ) + s = m by ring, show n + (s : ℤ) - s = n by ring] at h
    rw [show m + -(s : ℤ) = m - s by ring, show n - -(s : ℤ) = n + s by ring]
    exact h.symm

/-- **Diary lines 2809–2813 (page 88), equation (v).** "Taking r = n, we get R.H.S = F_{m+n} F_0 + b F_{m+n−1}
F_{−1} = b F_{m+n−1}. ∴ b F_{m+n−1} = F_m F_n + b F_{m−1} F_{n−1} … (v)".

*Faithfulness: FAITHFUL. Uses `F_0 = 0` and `F_{−1} = 1`.* -/
theorem expansion_v (hb : b ≠ 0) (m n : ℤ) :
    b * GFz a b (m + n - 1) = GFz a b m * GFz a b n + b * GFz a b (m - 1) * GFz a b (n - 1) := by
  have h := expansion1_r_int a hb m n n
  rw [show n - n = 0 by ring, show (0 : ℤ) - 1 = -1 by ring] at h
  rw [h, GFz_zero, GFz_neg_one]
  ring

/-- **Diary line 2815 (page 88).** "or, F_{m+n−1} = F_m F_n / b + F_{m−1} F_{n−1}".

*Faithfulness: FAITHFUL. (v) divided by `b`.* -/
theorem expansion_v' (hb : b ≠ 0) (m n : ℤ) :
    GFz a b (m + n - 1) = GFz a b m * GFz a b n / b + GFz a b (m - 1) * GFz a b (n - 1) := by
  have h := expansion_v a hb m n
  field_simp
  linear_combination h

/-- **Diary lines 2789 and 2817–2818 (pages 87–88), result (1), equation (vi).** "If k = m + n − 1, so that
n = k − m + 1, we have F_k = F_m F_{k−m+1} / b + F_{m−1} F_{k−m} … (vi)". The diary calls (1) and (2) the
"rule of expansion". For `a = b = 1` it is equation (ii) of §6.3 (`Ch6.expansion_ii`), the addition
formula for Fibonacci numbers; in general it is the addition formula of the Lucas sequence `U_n`.

*Faithfulness: FAITHFUL.* -/
theorem expansion_vi (hb : b ≠ 0) (k m : ℤ) :
    GFz a b k = GFz a b m * GFz a b (k - m + 1) / b + GFz a b (m - 1) * GFz a b (k - m) := by
  have h := expansion_v' a hb m (k - m + 1)
  rw [show m + (k - m + 1) - 1 = k by ring, show k - m + 1 - 1 = k - m by ring] at h
  exact h

/-! ## Rule of expansion (2) (pages 88–89) -/

/-- **Diary lines 2825–2829 (page 88).** "R = F_m F_n − F_{m−1} F_{n+1}
= F_n (a F_{m−1} + b F_{m−2}) − F_{m−1} F_{n+1} = F_{m−1} (a F_n − F_{n+1}) + b F_{m−2} F_n
= −F_{m−1} (b F_{n−1}) + b F_{m−2} F_n = −b (F_{m−1} F_{n−1} − F_{m−2} F_n)".

*Faithfulness: FAITHFUL. The diary's four lines.* -/
theorem expansion2_step (hb : b ≠ 0) (m n : ℤ) :
    GFz a b m * GFz a b n - GFz a b (m - 1) * GFz a b (n + 1)
      = -b * (GFz a b (m - 1) * GFz a b (n - 1) - GFz a b (m - 2) * GFz a b n) := by
  -- F_m = a F_{m−1} + b F_{m−2}
  have hm : GFz a b m = a * GFz a b (m - 1) + b * GFz a b (m - 2) := GFz_rule a hb m
  -- a F_n − F_{n+1} = −b F_{n−1}
  have hn : a * GFz a b n - GFz a b (n + 1) = -(b * GFz a b (n - 1)) := by
    rw [GFz_add_one a hb n]; ring
  calc GFz a b m * GFz a b n - GFz a b (m - 1) * GFz a b (n + 1)
      = GFz a b n * (a * GFz a b (m - 1) + b * GFz a b (m - 2))
          - GFz a b (m - 1) * GFz a b (n + 1) := by rw [← hm]; ring
    _ = GFz a b (m - 1) * (a * GFz a b n - GFz a b (n + 1)) + b * GFz a b (m - 2) * GFz a b n := by ring
    _ = -GFz a b (m - 1) * (b * GFz a b (n - 1)) + b * GFz a b (m - 2) * GFz a b n := by rw [hn]; ring
    _ = -b * (GFz a b (m - 1) * GFz a b (n - 1) - GFz a b (m - 2) * GFz a b n) := by ring

/-- **Diary lines 2831–2832 (page 88).** "In the similar way, we can show that
R.H.S = (−b)^r (F_{m−r} F_{n−r} − F_{m−r−1} F_{n−r+1})".

*Faithfulness: FAITHFUL, DETAIL ADDED. "In the similar way" is made an induction on `r`; each step
(`expansion2_step`) multiplies by `−b` once.* -/
theorem expansion2_r (hb : b ≠ 0) (m n : ℤ) (r : ℕ) :
    GFz a b m * GFz a b n - GFz a b (m - 1) * GFz a b (n + 1)
      = (-b) ^ r * (GFz a b (m - r) * GFz a b (n - r) - GFz a b (m - r - 1) * GFz a b (n - r + 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have step := expansion2_step a hb (m - r) (n - r)
    have e1 : m - ((r + 1 : ℕ) : ℤ) = m - r - 1 := by push_cast; ring
    have e2 : n - ((r + 1 : ℕ) : ℤ) = n - r - 1 := by push_cast; ring
    have e3 : m - (r : ℤ) - 1 - 1 = m - r - 2 := by ring
    have e4 : n - (r : ℤ) - 1 + 1 = n - r := by ring
    rw [e1, e2, e3, e4, ih, step, pow_succ]
    ring

/-- **The same for any integer `r`,** with the integer power `(−b)^r`. The diary takes `r = n`, which may be
any integer.

*Faithfulness: FAITHFUL, DETAIL ADDED. For `r = −s` it is `expansion2_r` itself with `m + s`, `n + s` in
place of `m`, `n`, divided by `(−b)^s`.* -/
theorem expansion2_r_int (hb : b ≠ 0) (m n r : ℤ) :
    GFz a b m * GFz a b n - GFz a b (m - 1) * GFz a b (n + 1)
      = (-b) ^ r * (GFz a b (m - r) * GFz a b (n - r) - GFz a b (m - r - 1) * GFz a b (n - r + 1)) := by
  have hnb : (-b) ≠ 0 := neg_ne_zero_of_ne_zero hb
  rcases Int.eq_nat_or_neg r with ⟨s, rfl | rfl⟩
  · rw [zpow_natCast]
    exact expansion2_r a hb m n s
  · have h := expansion2_r a hb (m + s) (n + s) s
    rw [show m + (s : ℤ) - s - 1 = m - 1 by ring, show m + (s : ℤ) - s = m by ring,
      show n + (s : ℤ) - s + 1 = n + 1 by ring, show n + (s : ℤ) - s = n by ring] at h
    rw [show m - -(s : ℤ) - 1 = m + s - 1 by ring, show m - -(s : ℤ) = m + s by ring,
      show n - -(s : ℤ) + 1 = n + s + 1 by ring, show n - -(s : ℤ) = n + s by ring, h, zpow_neg,
      zpow_natCast, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero s hnb), one_mul]

/-- **Diary lines 2838–2843 (page 89), equation (vii).** "Taking r = n, we get
R.H.S = (−b)ⁿ (F_{m−n} F_0 − F_{m−n−1} F_1) = (−b)ⁿ (−b F_{m−n−1}) = (−b)^{n+1} F_{m−n−1}.
∴ (−b)^{n+1} F_{m−n−1} = F_m F_n − F_{m−1} F_{n+1} … (vii)". For `a = b = 1` it is d'Ocagne's identity
(`Ch6.expansion2_second`).

*Faithfulness: FAITHFUL.* -/
theorem expansion_vii (hb : b ≠ 0) (m n : ℤ) :
    (-b) ^ (n + 1) * GFz a b (m - n - 1) = GFz a b m * GFz a b n - GFz a b (m - 1) * GFz a b (n + 1) := by
  have h := expansion2_r_int a hb m n n
  rw [show n - n + 1 = 1 by ring, show n - n = 0 by ring] at h
  rw [h, GFz_zero, GFz_one, zpow_add_one₀ (neg_ne_zero_of_ne_zero hb)]
  ring

/-- **Diary lines 2790 and 2845–2846 (pages 87, 89), result (2), equation (viii).** "If k = m − n − 1, so
that m = k + n + 1, we have F_k = (−1/b)^{n+1} (F_n F_{k+n+1} − F_{k+n} F_{n+1}) … (viii)".

*Faithfulness: FAITHFUL. (vii) with `m = k + n + 1`, divided by `(−b)^{n+1}`.* -/
theorem expansion_viii (hb : b ≠ 0) (k n : ℤ) :
    GFz a b k
      = (-1 / b) ^ (n + 1) * (GFz a b n * GFz a b (k + n + 1) - GFz a b (k + n) * GFz a b (n + 1)) := by
  have h := expansion_vii a hb (k + n + 1) n
  rw [show k + n + 1 - n - 1 = k by ring, show k + n + 1 - 1 = k + n by ring] at h
  have hne : (-b) ^ (n + 1) ≠ 0 := zpow_ne_zero _ (neg_ne_zero_of_ne_zero hb)
  rw [neg_one_div_zpow, inv_mul_eq_div, eq_div_iff hne]
  linear_combination h

/-! ## Special cases (page 89) -/

/-- **Diary lines 2852–2854 (page 89), special case (a), equation (ix).** "In eqⁿ (vi), if we put
m = k − m + 1, or m = (k+1)/2, we get b F_k = (F_{(k+1)/2})² + b (F_{(k−1)/2})², if k is odd … (ix)".
Here `k = 2j + 1`, so `(k+1)/2 = j + 1` and `(k−1)/2 = j`. For `a = b = 1` it is
`F_{2j+1} = F_{j+1}² + F_j²` (`Ch6.F_two_mul_add_one_int`).

*Faithfulness: FAITHFUL.* -/
theorem expansion_ix (hb : b ≠ 0) (j : ℤ) :
    b * GFz a b (2 * j + 1) = GFz a b (j + 1) ^ 2 + b * GFz a b j ^ 2 := by
  have h := expansion_vi a hb (2 * j + 1) (j + 1)
  rw [show 2 * j + 1 - (j + 1) + 1 = j + 1 by ring, show j + 1 - 1 = j by ring,
    show 2 * j + 1 - (j + 1) = j by ring] at h
  rw [h]
  field_simp

/-- Equation (ix) in the diary's own indices: for odd `k`, with `(k+1)/2` and `(k−1)/2` the exact
halves. -/
theorem expansion_ix_odd (hb : b ≠ 0) {k : ℤ} (hk : Odd k) :
    b * GFz a b k = GFz a b ((k + 1) / 2) ^ 2 + b * GFz a b ((k - 1) / 2) ^ 2 := by
  obtain ⟨j, rfl⟩ := hk
  rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega, show (2 * j + 1 - 1) / 2 = j by omega]
  exact expansion_ix a hb j

/-- **Diary lines 2668, 2749 and 2856–2858 (pages 83, 86, 89), special case (b).** "In eqⁿ (viii), if we
put k = −n we get F_{−n} = (−1/b)^{n+1} (F_n F_1 − F_0 F_{n+1}) ⇒ F_{−n} = (−1)^{n+1} F_n / bⁿ
= (−1)^{n−1} F_n / bⁿ, as stated earlier." For `a = b = 1` it is `F_{−n} = (−1)^{n−1} F_n`
(`Ch6.Fz_neg`).

This is the formula announced on page 83 ("We can later find that…") and used on page 86 with the note
"(proof later)". The proof here does not use anything from §7.2, so there is no circle.

*Faithfulness: FAITHFUL.* -/
theorem GFz_neg (hb : b ≠ 0) (n : ℤ) : GFz a b (-n) = (-1) ^ (n - 1) * GFz a b n / b ^ n := by
  -- (viii) with k = −n
  have h := expansion_viii a hb (-n) n
  rw [show -n + n + 1 = 1 by ring, show -n + n = 0 by ring, GFz_one, GFz_zero] at h
  -- F_{−n} = (−1/b)^{n+1} (F_n b) = (−1)^{n+1} F_n / bⁿ
  have h1 : (-1 / b : K) ^ (n + 1) = (-1) ^ (n + 1) / (b ^ n * b) := by
    rw [div_zpow, zpow_add_one₀ hb]
  -- (−1)^{n+1} = (−1)^{n−1}
  have h2 : (-1 : K) ^ (n + 1) = (-1) ^ (n - 1) := by
    rw [show n + 1 = n - 1 + 2 by ring, zpow_add₀ (by norm_num : (-1 : K) ≠ 0)]
    norm_num
  have hbn : b ^ n ≠ 0 := zpow_ne_zero _ hb
  rw [h, h1, h2]
  field_simp
  ring

/-- **Bridge.** The backward terms `GFneg a b n` (the diary's `F_{−n}`, built by the backward rule) in
terms of the ordinary ones, for a whole number `n ≥ 1`: `F_{−n} = (−1)^{n+1} F_n / bⁿ`. -/
theorem GFneg_eq (hb : b ≠ 0) (n : ℕ) : GFneg a b n = (-1) ^ (n + 1) * GF a b n / b ^ n := by
  have h := GFz_neg a hb (n : ℤ)
  rw [GFz_neg_natCast, GFz_natCast, zpow_natCast] at h
  rw [h, show ((n : ℤ) - 1) = ((n + 1 : ℕ) : ℤ) - 2 by push_cast; ring,
    zpow_sub₀ (by norm_num : (-1 : K) ≠ 0), zpow_natCast]
  norm_num

/-- **Diary lines 2860–2863 (page 89), special case (c), equation (x).** "If k = 1, in eqⁿ (viii), we get
F_1 = (−1/b)^{n+1} (F_n F_{n+2} − (F_{n+1})²) or F_n F_{n+2} − (F_{n+1})² = (−1)^{n+1} b^{n+2}
= −(−b)^{n+2} … (x)". For `a = b = 1` it is Cassini's identity (`Ch6.cassini`).

*Faithfulness: FAITHFUL.* -/
theorem expansion_x (hb : b ≠ 0) (n : ℤ) :
    GFz a b n * GFz a b (n + 2) - GFz a b (n + 1) ^ 2 = -(-b) ^ (n + 2) := by
  have hnb : (-b) ≠ 0 := neg_ne_zero_of_ne_zero hb
  -- (viii) with k = 1: F_1 = (−1/b)^{n+1} (F_n F_{n+2} − (F_{n+1})²)
  have h := expansion_viii a hb 1 n
  rw [show 1 + n + 1 = n + 2 by ring, show 1 + n = n + 1 by ring, GFz_one, neg_one_div_zpow,
    inv_mul_eq_div, eq_div_iff (zpow_ne_zero _ hnb)] at h
  -- multiply through by (−b)^{n+1}
  have hz : (-b) ^ (n + 2) = (-b) ^ (n + 1) * (-b) := by
    rw [show n + 2 = n + 1 + 1 by ring, zpow_add_one₀ hnb]
  rw [hz]
  linear_combination -h

/-- Equation (x) in the diary's middle form: `F_n F_{n+2} − (F_{n+1})² = (−1)^{n+1} b^{n+2}`. -/
theorem expansion_x' (hb : b ≠ 0) (n : ℤ) :
    GFz a b n * GFz a b (n + 2) - GFz a b (n + 1) ^ 2 = (-1) ^ (n + 1) * b ^ (n + 2) := by
  rw [expansion_x a hb n, show n + 2 = n + 1 + 1 by ring, neg_one_zpow_mul_zpow_succ b]

/-- **Diary lines 2865–2868 (page 89), special case (d), equation (xi).** "If k = 2, in eqⁿ (viii), we get
F_2 = (−1/b)^{n+1} (F_n F_{n+3} − F_{n+1} F_{n+2}) or F_n F_{n+3} − F_{n+1} F_{n+2} = −a·(−b)^{n+2} … (xi)".
(`F_2 = ab`.) For `a = b = 1` it is formula (2) of §6.5 (`Ch6.four_consecutive`).

*Faithfulness: FAITHFUL.* -/
theorem expansion_xi (hb : b ≠ 0) (n : ℤ) :
    GFz a b n * GFz a b (n + 3) - GFz a b (n + 1) * GFz a b (n + 2) = -a * (-b) ^ (n + 2) := by
  have hnb : (-b) ≠ 0 := neg_ne_zero_of_ne_zero hb
  -- (viii) with k = 2: F_2 = (−1/b)^{n+1} (F_n F_{n+3} − F_{n+2} F_{n+1})
  have h := expansion_viii a hb 2 n
  rw [show 2 + n + 1 = n + 3 by ring, show 2 + n = n + 2 by ring, GFz_two, neg_one_div_zpow,
    inv_mul_eq_div, eq_div_iff (zpow_ne_zero _ hnb)] at h
  have hz : (-b) ^ (n + 2) = (-b) ^ (n + 1) * (-b) := by
    rw [show n + 2 = n + 1 + 1 by ring, zpow_add_one₀ hnb]
  rw [hz]
  linear_combination -h

/-! ## Product rules (3) and (4) (pages 90–91) -/

/-- **Diary line 2879 (page 90).** The first factor in the proof of (3): "F_{m−n} = (−1)ⁿ (F_m F_{n−1} −
F_{m−1} F_n) / bⁿ" (using (viii)).

*Faithfulness: FAITHFUL. Equation (viii) with `m − n` for `k` and `n − 1` for `n`.* -/
theorem GFz_sub_expansion (hb : b ≠ 0) (m n : ℤ) :
    GFz a b (m - n) = (-1) ^ n * (GFz a b m * GFz a b (n - 1) - GFz a b (m - 1) * GFz a b n) / b ^ n := by
  have h := expansion_viii a hb (m - n) (n - 1)
  rw [show n - 1 + 1 = n by ring, show m - n + (n - 1) + 1 = m by ring,
    show m - n + (n - 1) = m - 1 by ring] at h
  rw [h, div_zpow]
  ring

/-- **Diary line 2879 (page 90).** The second factor in the proof of (3): "F_{m+n} = (F_m F_{n+1} + b F_{m−1}
F_n) / b" (using (vi)).

*Faithfulness: FAITHFUL. Equation (vi) with `m + n` for `k`.* -/
theorem GFz_add_expansion (hb : b ≠ 0) (m n : ℤ) :
    GFz a b (m + n) = (GFz a b m * GFz a b (n + 1) + b * GFz a b (m - 1) * GFz a b n) / b := by
  have h := expansion_vi a hb (m + n) m
  rw [show m + n - m + 1 = n + 1 by ring, show m + n - m = n by ring] at h
  rw [h]
  field_simp

/-- **Diary line 2888–2890 (page 90):** "Now, from (x), we have F_{n−1} F_{n+1} = F_n² + (−1)ⁿ b^{n+1}".
(Equation (x) with `n − 1` in place of `n`.) -/
theorem expansion_x_shift (hb : b ≠ 0) (n : ℤ) :
    GFz a b (n - 1) * GFz a b (n + 1) = GFz a b n ^ 2 + (-1) ^ n * b ^ (n + 1) := by
  have h := expansion_x' a hb (n - 1)
  rw [show n - 1 + 2 = n + 1 by ring, show n - 1 + 1 = n by ring] at h
  linear_combination h

/-- **Diary lines 2882–2886 (page 90).** The product `k₁` in the proof of (3): "k₁ = (F_m F_{n−1} − F_{m−1}
F_n)(F_m F_{n+1} + b F_{m−1} F_n) = F_m² F_{n−1} F_{n+1} − F_m F_{m−1} F_n F_{n+1} + b F_m F_{m−1} F_n F_{n−1}
− b (F_{m−1})² (F_n)² = F_m² F_{n−1} F_{n+1} − F_m F_{m−1} F_n (F_{n+1} − b F_{n−1}) − b (F_{m−1} F_n)² = F_m²
F_{n−1} F_{n+1} − a F_m F_{m−1} F_n² − b F_{m−1}² F_n² = F_m² F_{n−1} F_{n+1} − F_{m−1} F_n² (a F_m + b
F_{m−1}) = F_m² F_{n−1} F_{n+1} − F_n² F_{m−1} F_{m+1}".

*Faithfulness: FAITHFUL. The diary's five lines.* -/
theorem product_k1 (hb : b ≠ 0) (m n : ℤ) :
    (GFz a b m * GFz a b (n - 1) - GFz a b (m - 1) * GFz a b n)
        * (GFz a b m * GFz a b (n + 1) + b * GFz a b (m - 1) * GFz a b n)
      = GFz a b m ^ 2 * (GFz a b (n - 1) * GFz a b (n + 1))
        - GFz a b n ^ 2 * (GFz a b (m - 1) * GFz a b (m + 1)) := by
  -- F_{n+1} − b F_{n−1} = a F_n
  have hn : GFz a b (n + 1) - b * GFz a b (n - 1) = a * GFz a b n := by
    rw [GFz_add_one a hb n]; ring
  -- a F_m + b F_{m−1} = F_{m+1}
  have hm : a * GFz a b m + b * GFz a b (m - 1) = GFz a b (m + 1) := (GFz_add_one a hb m).symm
  calc (GFz a b m * GFz a b (n - 1) - GFz a b (m - 1) * GFz a b n)
        * (GFz a b m * GFz a b (n + 1) + b * GFz a b (m - 1) * GFz a b n)
      = GFz a b m ^ 2 * GFz a b (n - 1) * GFz a b (n + 1)
          - GFz a b m * GFz a b (m - 1) * GFz a b n * GFz a b (n + 1)
          + b * GFz a b m * GFz a b (m - 1) * GFz a b n * GFz a b (n - 1)
          - b * GFz a b (m - 1) ^ 2 * GFz a b n ^ 2 := by ring
    _ = GFz a b m ^ 2 * GFz a b (n - 1) * GFz a b (n + 1)
          - GFz a b m * GFz a b (m - 1) * GFz a b n * (GFz a b (n + 1) - b * GFz a b (n - 1))
          - b * (GFz a b (m - 1) * GFz a b n) ^ 2 := by ring
    _ = GFz a b m ^ 2 * GFz a b (n - 1) * GFz a b (n + 1)
          - a * GFz a b m * GFz a b (m - 1) * GFz a b n ^ 2
          - b * GFz a b (m - 1) ^ 2 * GFz a b n ^ 2 := by rw [hn]; ring
    _ = GFz a b m ^ 2 * GFz a b (n - 1) * GFz a b (n + 1)
          - GFz a b (m - 1) * GFz a b n ^ 2 * (a * GFz a b m + b * GFz a b (m - 1)) := by ring
    _ = GFz a b m ^ 2 * (GFz a b (n - 1) * GFz a b (n + 1))
          - GFz a b n ^ 2 * (GFz a b (m - 1) * GFz a b (m + 1)) := by rw [hm]; ring

/-- `(−1)^m b^{m+1} = (−1)ⁿ b^{n+1} (−b)^{m−n}`: the step from the second to the third line of page 91. -/
theorem sign_pow_split (hb : b ≠ 0) (m n : ℤ) :
    (-1 : K) ^ m * b ^ (m + 1) = (-1) ^ n * b ^ (n + 1) * (-b) ^ (m - n) := by
  rw [neg_one_zpow_mul_zpow_succ b, neg_one_zpow_mul_zpow_succ b,
    show m + 1 = n + 1 + (m - n) by ring, zpow_add₀ (neg_ne_zero_of_ne_zero hb)]
  ring

/-- **Diary lines 2872, 2876–2903 and 2896–2906 (pages 90–91), result (3), equation (xii), read from the
scan.** "F_{m−n} F_{m+n} = (F_m)² − (−b)^{m−n} (F_n)² … (xii)". The diary calls (3) and (4) the "product
rules". For `a = b = 1` it is Catalan's identity, result (1) of §6.7 (`Ch6.law_of_means_1`).

The diary's proof: "L.H.S = (−1)ⁿ (F_m F_{n−1} − F_{m−1} F_n)/bⁿ · (F_m F_{n+1} + b F_{m−1} F_n)/b
(using (vi) and (viii)) = (−1)ⁿ/b^{n+1} · k₁"; then `k₁` is worked out (`product_k1`); "Now, from (x), we
have F_{n−1} F_{n+1} = F_n² + (−1)ⁿ b^{n+1} and F_{m−1} F_{m+1} = F_m² + (−1)^m b^{m+1}. Putting the values,
we get k₁ = F_m² (F_n² + (−1)ⁿ b^{n+1}) − F_n² (F_m² + (−1)^m b^{m+1})
= (−1)ⁿ b^{n+1} F_m² + (−1)^{m+1} b^{m+1} F_n² = (−1)ⁿ b^{n+1} (F_m² − (−b)^{m−n} F_n²).
∴ F_{m−n} F_{m+n} = (−1)ⁿ/b^{n+1} · k₁ = F_m² − (−b)^{m−n} F_n² = R.H.S."

*Faithfulness: FAITHFUL. Each `have` is a line of pages 90–91.* -/
theorem product_rule_xii (hb : b ≠ 0) (m n : ℤ) :
    GFz a b (m - n) * GFz a b (m + n) = GFz a b m ^ 2 - (-b) ^ (m - n) * GFz a b n ^ 2 := by
  have hbn : b ^ n ≠ 0 := zpow_ne_zero _ hb
  have hbn1 : b ^ (n + 1) ≠ 0 := zpow_ne_zero _ hb
  have hsq : (-1 : K) ^ n * (-1) ^ n = 1 := by rw [← mul_zpow]; norm_num
  -- L.H.S = (−1)ⁿ/b^{n+1} · k₁   (using (vi) and (viii))
  have hL : GFz a b (m - n) * GFz a b (m + n)
      = (-1) ^ n / b ^ (n + 1)
        * ((GFz a b m * GFz a b (n - 1) - GFz a b (m - 1) * GFz a b n)
          * (GFz a b m * GFz a b (n + 1) + b * GFz a b (m - 1) * GFz a b n)) := by
    rw [GFz_sub_expansion a hb m n, GFz_add_expansion a hb m n, zpow_add_one₀ hb]
    field_simp
  -- k₁ = F_m² (F_n² + (−1)ⁿ b^{n+1}) − F_n² (F_m² + (−1)^m b^{m+1})   (product_k1 and (x) twice)
  have hk1 : (GFz a b m * GFz a b (n - 1) - GFz a b (m - 1) * GFz a b n)
        * (GFz a b m * GFz a b (n + 1) + b * GFz a b (m - 1) * GFz a b n)
      = GFz a b m ^ 2 * (GFz a b n ^ 2 + (-1) ^ n * b ^ (n + 1))
        - GFz a b n ^ 2 * (GFz a b m ^ 2 + (-1) ^ m * b ^ (m + 1)) := by
    rw [product_k1 a hb m n, expansion_x_shift a hb n, expansion_x_shift a hb m]
  -- k₁ = (−1)ⁿ b^{n+1} (F_m² − (−b)^{m−n} F_n²)
  have hk1' : (GFz a b m * GFz a b (n - 1) - GFz a b (m - 1) * GFz a b n)
        * (GFz a b m * GFz a b (n + 1) + b * GFz a b (m - 1) * GFz a b n)
      = (-1) ^ n * b ^ (n + 1) * (GFz a b m ^ 2 - (-b) ^ (m - n) * GFz a b n ^ 2) := by
    rw [hk1, sign_pow_split hb m n]
    ring
  -- ∴ F_{m−n} F_{m+n} = (−1)ⁿ/b^{n+1} · k₁ = F_m² − (−b)^{m−n} F_n²
  rw [hL, hk1']
  field_simp
  linear_combination (GFz a b m ^ 2 - (-b) ^ (m - n) * GFz a b n ^ 2) * hsq

/-- **Diary lines 2873 and 2906 (pages 90–91), result (4), equation (xiii).**
"F_{m−n} F_{m+n+1} = F_m F_{m+1} − (−b)^{m−n} F_n F_{n+1} … (xiii)"; "In an exactly similar manner, we can
prove (4)." For `a = b = 1` it is result (2) of §6.7 (`Ch6.law_of_means_2`).

The steps here are those of (3) with `F_{m+n+1} = (F_{m+1} F_{n+1} + b F_m F_n)/b` (equation (vi)) as the
second factor: the product
`k₂ = (F_m F_{n−1} − F_{m−1} F_n)(F_{m+1} F_{n+1} + b F_m F_n)` is multiplied out; (x) is used twice; the
four terms left over are `F_m F_n [F_n (F_{m+1} − b F_{m−1}) − F_m (F_{n+1} − b F_{n−1})]`, which is `0`
because both brackets are `a F_m F_n`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary gives no steps for (4), only "in an exactly similar
manner"; the steps are supplied on the model of (3).* -/
theorem product_rule_xiii (hb : b ≠ 0) (m n : ℤ) :
    GFz a b (m - n) * GFz a b (m + n + 1)
      = GFz a b m * GFz a b (m + 1) - (-b) ^ (m - n) * GFz a b n * GFz a b (n + 1) := by
  have hbn : b ^ n ≠ 0 := zpow_ne_zero _ hb
  have hbn1 : b ^ (n + 1) ≠ 0 := zpow_ne_zero _ hb
  have hsq : (-1 : K) ^ n * (-1) ^ n = 1 := by rw [← mul_zpow]; norm_num
  -- F_{m+n+1} = (F_{m+1} F_{n+1} + b F_m F_n)/b   (equation (vi))
  have hB : GFz a b (m + n + 1) = (GFz a b (m + 1) * GFz a b (n + 1) + b * GFz a b m * GFz a b n) / b := by
    have h := GFz_add_expansion a hb (m + 1) n
    rw [show m + 1 + n = m + n + 1 by ring, show m + 1 - 1 = m by ring] at h
    exact h
  -- L.H.S = (−1)ⁿ/b^{n+1} · k₂
  have hL : GFz a b (m - n) * GFz a b (m + n + 1)
      = (-1) ^ n / b ^ (n + 1)
        * ((GFz a b m * GFz a b (n - 1) - GFz a b (m - 1) * GFz a b n)
          * (GFz a b (m + 1) * GFz a b (n + 1) + b * GFz a b m * GFz a b n)) := by
    rw [GFz_sub_expansion a hb m n, hB, zpow_add_one₀ hb]
    field_simp
  -- F_{m+1} − b F_{m−1} = a F_m and F_{n+1} − b F_{n−1} = a F_n
  have hm : GFz a b (m + 1) - b * GFz a b (m - 1) = a * GFz a b m := by
    rw [GFz_add_one a hb m]; ring
  have hn : GFz a b (n + 1) - b * GFz a b (n - 1) = a * GFz a b n := by
    rw [GFz_add_one a hb n]; ring
  -- from (x)
  have hxn := expansion_x_shift a hb n
  have hxm := expansion_x_shift a hb m
  -- k₂ = (−1)ⁿ b^{n+1} F_m F_{m+1} − (−1)^m b^{m+1} F_n F_{n+1}
  have hk2 : (GFz a b m * GFz a b (n - 1) - GFz a b (m - 1) * GFz a b n)
        * (GFz a b (m + 1) * GFz a b (n + 1) + b * GFz a b m * GFz a b n)
      = (-1) ^ n * b ^ (n + 1) * (GFz a b m * GFz a b (m + 1))
        - (-1) ^ m * b ^ (m + 1) * (GFz a b n * GFz a b (n + 1)) := by
    linear_combination (GFz a b m * GFz a b (m + 1)) * hxn - (GFz a b n * GFz a b (n + 1)) * hxm
      + (GFz a b m * GFz a b n ^ 2) * hm - (GFz a b m ^ 2 * GFz a b n) * hn
  -- k₂ = (−1)ⁿ b^{n+1} (F_m F_{m+1} − (−b)^{m−n} F_n F_{n+1})
  have hk2' : (GFz a b m * GFz a b (n - 1) - GFz a b (m - 1) * GFz a b n)
        * (GFz a b (m + 1) * GFz a b (n + 1) + b * GFz a b m * GFz a b n)
      = (-1) ^ n * b ^ (n + 1)
        * (GFz a b m * GFz a b (m + 1) - (-b) ^ (m - n) * GFz a b n * GFz a b (n + 1)) := by
    rw [hk2, sign_pow_split hb m n]
    ring
  rw [hL, hk2']
  field_simp
  linear_combination
    (GFz a b m * GFz a b (m + 1) - (-b) ^ (m - n) * GFz a b n * GFz a b (n + 1)) * hsq

/-! ## Rule of multiples (5) (page 91) -/

/-- **Diary line 2910 (page 91).** "where c = F_{k−1} + F_{k+1}/b": the multiplier in the rule of multiples.
It depends on `k`. In modern terms it is the companion Lucas sequence `V_k(a, −b)`.
-/
def cMult (a b : K) (k : ℤ) : K := GFz a b (k - 1) + GFz a b (k + 1) / b

/-- **Bridge to Chapter 6.** With `a = b = 1` the multiplier is the `c = F_{k−1} + F_{k+1}` of §6.4
(`Ch6.cLucas`, the Lucas number `L_k`). -/
theorem cMult_one_one (k : ℤ) : cMult (1 : K) 1 k = ((Ch6.cLucas k : ℤ) : K) := by
  simp [cMult, GFz_one_one, Ch6.cLucas]

/-- **Diary line 2935 (page 92):** "Putting k = 1, we get c = F_0 + F_2/b = a". (The page has `F_1/b`, a
slip of the pen for `F_2/b`: `F_1/b = 1`. The value `a` is right.)

*Faithfulness: FAITHFUL. The computation, with `F_2 = ab`.* -/
theorem cMult_one (hb : b ≠ 0) : cMult a b 1 = a := by
  rw [cMult, show (1 : ℤ) - 1 = 0 by ring, show (1 : ℤ) + 1 = 2 by ring, GFz_zero, GFz_two]
  field_simp
  ring

/-- **Diary lines 2914–2920 (page 91).** "Proof: We've to prove F_{km} − c F_{k(m−1)} = −(−b)^k F_{k(m−2)}.
L.H.S = F_{km} − F_{k(m−1)} (F_{k−1} + F_{k+1}/b) = F_k F_{k(m−1)+1}/b + F_{k−1} F_{k(m−1)} − F_{k(m−1)}
F_{k−1} − F_{k+1} F_{k(m−1)}/b = (F_k F_{k(m−1)+1} − F_{k+1} F_{k(m−1)})/b = (−b)^{k+1} F_{k(m−2)}/b = −(−b)^k
F_{k(m−2)} = R.H.S."

The second line is equation (vi); the fourth is equation (vii).

*Faithfulness: FAITHFUL. Each `have` is a line of page 91.* -/
theorem rule_of_multiples_aux (hb : b ≠ 0) (k m : ℤ) :
    GFz a b (k * m) - cMult a b k * GFz a b (k * (m - 1)) = -(-b) ^ k * GFz a b (k * (m - 2)) := by
  have hnb : (-b) ≠ 0 := neg_ne_zero_of_ne_zero hb
  -- F_{km} = F_k F_{k(m−1)+1}/b + F_{k−1} F_{k(m−1)}   (equation (vi))
  have h1 : GFz a b (k * m)
      = GFz a b k * GFz a b (k * (m - 1) + 1) / b + GFz a b (k - 1) * GFz a b (k * (m - 1)) := by
    have h := expansion_vi a hb (k * m) k
    rw [show k * m - k + 1 = k * (m - 1) + 1 by ring, show k * m - k = k * (m - 1) by ring] at h
    exact h
  -- L.H.S = (F_k F_{k(m−1)+1} − F_{k+1} F_{k(m−1)})/b
  have h2 : GFz a b (k * m) - cMult a b k * GFz a b (k * (m - 1))
      = (GFz a b k * GFz a b (k * (m - 1) + 1) - GFz a b (k + 1) * GFz a b (k * (m - 1))) / b := by
    rw [h1, cMult]
    field_simp
    ring
  -- F_k F_{k(m−1)+1} − F_{k+1} F_{k(m−1)} = (−b)^{k+1} F_{k(m−2)}   (equation (vii))
  have h3 : GFz a b k * GFz a b (k * (m - 1) + 1) - GFz a b (k + 1) * GFz a b (k * (m - 1))
      = (-b) ^ (k + 1) * GFz a b (k * (m - 2)) := by
    have h := expansion_vii a hb (k * (m - 1) + 1) k
    rw [show k * (m - 1) + 1 - k - 1 = k * (m - 2) by ring,
      show k * (m - 1) + 1 - 1 = k * (m - 1) by ring] at h
    rw [h]
    ring
  -- = (−b)^{k+1} F_{k(m−2)}/b = −(−b)^k F_{k(m−2)}
  rw [h2, h3, zpow_add_one₀ hnb]
  field_simp

/-- **Diary line 2910 (page 91), result (5), equation (xiv).** "F_{km} = c F_{k(m−1)} + (−1)^{k−1} b^k
F_{k(m−2)} … (xiv) where c = F_{k−1} + F_{k+1}/b. This is known as the rule of multiples." For `a = b = 1` it
is the rule of §6.4 (`Ch6.F_mul_rule`). In modern terms: `U_{km} = V_k U_{k(m−1)} − Q^k U_{k(m−2)}` for the
Lucas sequences with `Q = −b` (Lucas, 1870s).

*Faithfulness: FAITHFUL. The diary proves it in the form `rule_of_multiples_aux`;
`(−1)^{k−1} b^k = −(−b)^k`.* -/
theorem rule_of_multiples (hb : b ≠ 0) (k m : ℤ) :
    GFz a b (k * m)
      = cMult a b k * GFz a b (k * (m - 1)) + (-1) ^ (k - 1) * b ^ k * GFz a b (k * (m - 2)) := by
  have h := rule_of_multiples_aux a hb k m
  have hs : (-1 : K) ^ (k - 1) * b ^ k = -(-b) ^ k := by
    have := neg_one_zpow_mul_zpow_succ b (k - 1)
    rwa [show k - 1 + 1 = k by ring] at this
  rw [hs]
  linear_combination h

end Field

/-! ## The Corr. of (5): `F_{km}` in powers of `c` and `d` (page 92) -/

section Bracket

variable {R : Type*} [CommRing R]

/-- **Diary lines 2927–2933 (page 92).** The bracket in "F_{km} = F_k (c^{m−1} + ᵐ⁻²C₁·c^{m−3} d +
ᵐ⁻³C₂·c^{m−5} d² + …) … (xv)"; "Here in R.H.S ( ), the rth term is ᵐ⁻ʳC_{r−1} c^{m−2r+1} d^{r−1}."

Here `j = r − 1` counts the terms from 0. The sum is written up to `j = m − 1`; the terms with
`2j > m − 1` are zero because the binomial coefficient is. This is the bracket of §6.4 (`Ch6.bracket`) over
any commutative ring (`gbracket_int`). -/
def gbracket (c d : R) (m : ℕ) : R :=
  ∑ j ∈ Finset.range m, d ^ j * ((m - 1 - j).choose j : R) * c ^ (m - 1 - 2 * j)

/-- **Bridge to Chapter 6.** Over the integers `gbracket` is the bracket of §6.4. -/
theorem gbracket_int (c e : ℤ) (m : ℕ) : gbracket c e m = Ch6.bracket c e m := rfl

@[simp] theorem gbracket_zero (c d : R) : gbracket c d 0 = 0 := rfl

@[simp] theorem gbracket_one (c d : R) : gbracket c d 1 = 1 := by simp [gbracket]

@[simp] theorem gbracket_two (c d : R) : gbracket c d 2 = c := by
  simp [gbracket, Finset.sum_range_succ]

/-- A ring homomorphism carries the bracket to the bracket. -/
theorem map_gbracket {S : Type*} [CommRing S] (f : R →+* S) (c d : R) (m : ℕ) :
    f (gbracket c d m) = gbracket (f c) (f d) m := by
  simp [gbracket, map_sum]

/-- The bracket of whole numbers, read in any commutative ring. -/
theorem gbracket_intCast (c d : ℤ) (m : ℕ) :
    ((gbracket c d m : ℤ) : R) = gbracket (c : R) (d : R) m :=
  map_gbracket (Int.castRingHom R) c d m

/-- The bracket for `m + 1`, as a sum over the pairs `(j, l)` with `j + l = m`. A step towards
`gbracket_rule`. -/
theorem gbracket_succ_eq_antidiagonal (c d : R) (m : ℕ) :
    gbracket c d (m + 1)
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, d ^ p.1 * (p.2.choose p.1 : R) * c ^ (p.2 - p.1) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, gbracket]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.add_sub_cancel, show m - 2 * j = m - j - j by omega]

/-- The bracket obeys the same two-term rule as `F_{km}`:
`gbracket (m + 2) = c · gbracket (m + 1) + d · gbracket m`. This is Pascal's rule
`ⁿ⁺¹C_{r+1} = ⁿC_r + ⁿC_{r+1}` applied to each term. Not in the diary; it is what makes the diary's
formula (xv) provable. (The proof is that of `Ch6.bracket_rule`, over any commutative ring.) -/
theorem gbracket_rule (c d : R) (m : ℕ) :
    gbracket c d (m + 2) = c * gbracket c d (m + 1) + d * gbracket c d m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [gbracket_succ_eq_antidiagonal c d (m + 2), gbracket_succ_eq_antidiagonal c d (m + 1),
      gbracket_succ_eq_antidiagonal c d m, Finset.Nat.antidiagonal_succ_succ',
      Finset.Nat.antidiagonal_succ]
    simp only [Finset.sum_cons, Finset.sum_map, Function.Embedding.coe_prodMap,
      Function.Embedding.coeFn_mk, Prod.map_fst, Prod.map_snd, Function.Embedding.refl_apply,
      Nat.succ_eq_add_one, Nat.add_sub_add_right]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, add_assoc (c * _), ← Finset.sum_add_distrib]
    have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        d ^ (p.1 + 1) * ((p.2 + 1).choose (p.1 + 1) : R) * c ^ (p.2 - p.1)
          = c * (d ^ (p.1 + 1) * (p.2.choose (p.1 + 1) : R) * c ^ (p.2 - (p.1 + 1)))
            + d * (d ^ p.1 * (p.2.choose p.1 : R) * c ^ (p.2 - p.1)) := by
      intro p _
      rw [Nat.choose_succ_succ]
      push_cast
      by_cases hlt : p.1 + 1 ≤ p.2
      · have hc : c ^ (p.2 - p.1) = c * c ^ (p.2 - (p.1 + 1)) := by
          rw [← pow_succ', show p.2 - (p.1 + 1) + 1 = p.2 - p.1 by omega]
        rw [hc]
        ring
      · rw [Nat.choose_eq_zero_of_lt (by omega : p.2 < p.1 + 1)]
        push_cast
        ring
    rw [Finset.sum_congr rfl hterm]
    simp
    ring

/-- **Diary lines 2939–2941 (page 92), equation (xvi), for any commutative ring.**
"F_m = b (a^{m−1} + ᵐ⁻²C₁ a^{m−3} b + ᵐ⁻³C₂ a^{m−5} b² + …) … (xvi)", in the form `F_m / b = (the bracket)`:
the series `GU a b` is the bracket with `c = a`, `d = b`. For `a = b = 1` it is "the general formula for
F_n" of §6.4 (`Ch6.F_eq_sum_choose`).

*Faithfulness: STATEMENT ONLY here (induction on `m`: both sides obey the same rule). The diary's own
derivation, from (xv) with `k = 1`, is `GFz_eq_mul_gbracket` below; it needs `b ≠ 0`. This version has no
division, so it also covers whole numbers and remainders.* -/
theorem GU_eq_gbracket (a b : R) (m : ℕ) : GU a b m = gbracket a b m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m h0 h1 => rw [GU_add_two, gbracket_rule, h0, h1]

/-- Equation (xvi) for any commutative ring, in the diary's form `F_m = b (…)`. -/
theorem GF_eq_mul_gbracket (a b : R) (m : ℕ) : GF a b m = b * gbracket a b m := by
  rw [GF_eq_mul_GU, GU_eq_gbracket]

end Bracket

section Field

variable {K : Type*} [Field K] (a : K) {b : K}

/-- **Diary lines 2927–2933 (page 92), the Corr., equation (xv).** "Corr. It can be obtained (not shown here)
that F_{km} = F_k (c^{m−1} + ᵐ⁻²C₁·c^{m−3} d + ᵐ⁻³C₂·c^{m−5} d² + …) … (xv) where c = F_{k−1} + F_{k+1}/b and
d = −(−b)^k." For `a = b = 1` it is formula (1) of §6.4 (`Ch6.F_mul_expansion`). In modern terms:
`U_{km}/U_k = U_m(V_k, Q^k)` written as a sum of binomial coefficients (Lucas, 1870s).

*Faithfulness: STATEMENT ONLY. The diary says "not shown here". Proved by induction on `m`: both sides obey
the same two-term rule (`rule_of_multiples_aux`, `gbracket_rule`) and agree for `m = 0, 1`.* -/
theorem multiples_expansion (hb : b ≠ 0) (k : ℤ) (m : ℕ) :
    GFz a b (k * m) = GFz a b k * gbracket (cMult a b k) (-(-b) ^ k) m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m h0 h1 =>
    have rule := rule_of_multiples_aux a hb k ((m + 2 : ℕ) : ℤ)
    rw [show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by push_cast; ring] at rule
    rw [gbracket_rule]
    linear_combination rule + cMult a b k * h1 + (-(-b) ^ k) * h0

/-- **Diary lines 2935–2941 (page 92), equation (xvi).** "Putting k = 1, we get c = F_0 + F_2/b = a, d =
−(−b)¹ = b. F_m = F_1 (a^{m−1} + ᵐ⁻²C₁ a^{m−3} b + ᵐ⁻³C₂ a^{m−5} b² + …) = b (a^{m−1} + ᵐ⁻²C₁ a^{m−3} b +
ᵐ⁻³C₂ a^{m−5} b² + …) … (xvi)".

*Faithfulness: FAITHFUL. It is (xv) with `k = 1`, as in the diary. (The diary does not prove (xv).)* -/
theorem GFz_eq_mul_gbracket (hb : b ≠ 0) (m : ℕ) : GFz a b (m : ℤ) = b * gbracket a b m := by
  have h := multiples_expansion a hb 1 m
  rw [one_mul, GFz_one, cMult_one a hb, zpow_one, neg_neg] at h
  exact h

end Field

/-! ## The conclusion: `m = F(n) ⇒ F_m = F(F_n)` (page 92) -/

/-- **Diary line 2943 (page 92).** "Thus, from eqⁿ (xv), we conclude that if m = F(n) ⇒ F_m = F(F_n), m, n ∈
Z": for whole numbers `a`, `b`, the term `F_k` is a factor of `F_{km}`. For `a = b = 1` it is the "important
theorem" of §6.4 (`Ch6.F_dvd_F_mul`). In modern terms: the Lucas sequence `U_n` is a divisibility sequence
(Lucas, 1870s).

Read literally, with `a`, `b` real, "is a factor of" says nothing (every non-zero real divides every real),
so the statement is taken for whole numbers `a`, `b` and whole-number indices; for a negative index the term
is a fraction, as the diary itself notes on page 93.

**Step left out in the diary.** Equation (xv) gives `F_{km} = F_k × (bracket)`. For "F_k is a factor of
F_{km}" the bracket must be a whole number, so `c = F_{k−1} + F_{k+1}/b` must be one: `F_{k+1}` must be
divisible by `b`. The diary notes that divisibility only on the next page (§7.4) and does not connect the
two. It holds by (xvi): `F_{k+1}/b` is the whole number `GU a b (k+1)`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's argument (equation (xv)), carried out in the rationals
and brought back to the whole numbers; the detail added is that `c` is a whole number. For `b = 0` every
term is `0` and there is nothing to prove.* -/
theorem GF_dvd_GF_mul (a b : ℤ) (k m : ℕ) : GF a b k ∣ GF a b (k * m) := by
  by_cases hb : b = 0
  · subst hb
    simp [GF_b_zero]
  cases k with
  | zero => simp
  | succ k =>
    -- c = F_k + F_{k+2}/b is a whole number; d = −(−b)^{k+1}
    refine ⟨gbracket (GF a b k + GU a b (k + 2)) (-(-b) ^ (k + 1)) m, ?_⟩
    have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    -- equation (xv) in the rationals, with k + 1 in place of k
    have h := multiples_expansion (a : ℚ) hbQ ((k + 1 : ℕ) : ℤ) m
    -- c, computed in the rationals, is the whole number above
    have hc : cMult (a : ℚ) (b : ℚ) ((k + 1 : ℕ) : ℤ) = ((GF a b k + GU a b (k + 2) : ℤ) : ℚ) := by
      rw [cMult, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring,
        show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by push_cast; ring, GFz_natCast, GFz_natCast,
        GF_eq_mul_GU (a : ℚ) (b : ℚ) (k + 2), mul_div_cancel_left₀ _ hbQ]
      push_cast
      rw [GF_intCast, GU_intCast]
    rw [hc, zpow_natCast, show ((k + 1 : ℕ) : ℤ) * (m : ℤ) = (((k + 1) * m : ℕ) : ℤ) by push_cast; ring,
      GFz_natCast, GFz_natCast, ← GF_intCast, ← GF_intCast] at h
    have h' : ((GF a b ((k + 1) * m) : ℤ) : ℚ)
        = ((GF a b (k + 1) * gbracket (GF a b k + GU a b (k + 2)) (-(-b) ^ (k + 1)) m : ℤ) : ℚ) := by
      rw [h, Int.cast_mul, gbracket_intCast]
      push_cast
      rfl
    exact_mod_cast h'

/-- The same in the diary's wording: "if m = F(n) ⇒ F_m = F(F_n)". -/
theorem GF_dvd_GF_of_dvd (a b : ℤ) {m n : ℕ} (h : m ∣ n) : GF a b m ∣ GF a b n := by
  obtain ⟨q, rfl⟩ := h
  exact GF_dvd_GF_mul a b m q

end Rediscovery.V1.Ch7
