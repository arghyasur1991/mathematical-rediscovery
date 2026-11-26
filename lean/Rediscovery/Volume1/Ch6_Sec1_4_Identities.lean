import Rediscovery.Volume1.Ch6_Defs

/-!
# Volume 1, Chapter 6, §6.1–§6.4: the F-series, the golden ratio, the expansions, "an important theorem"

Diary: `diary/volume_1/math_research_diary.md` lines 1650–1812 (pages 51–56).

| Diary | Meaning | Lean |
|---|---|---|
| `F_n` | Fibonacci number, `n` a whole number | `F n` |
| `F_n`, any integer `n` | the series continued backwards (§6.5) | `Fz n` |
| `ᵃ_bF_n` | series starting `a, b` | `FSeries a b n` |
| `(−1)ⁿ`, `n` an integer | sign | `minusOnePow n` |
| `c` | `F_{k−1} + F_{k+1}` | `cLucas k` |
| `G.R.` | golden ratio | `GR` |
| `a = F(b)` | `a` is a factor of `b` (not a Fibonacci number) | `a ∣ b` |
| `ⁿC_r` | binomial coefficient | `Nat.choose n r` |

**Why the equations of §6.3 are stated for integer indices.** The diary derives equations (i)–(v) before it
introduces negative indices (§6.5), but it then uses them with negative indices: equation (iv) with `n = −1`
and `n = −2` (lines 1830–1848), the rule of §6.4 with `m = 1` (line 1819), and "a and k being any two
integers" in §6.7. Each derivation uses only the rule "every term is the sum of the preceding two", which
holds at every integer index (`Fz_add_two`), so the diary's own steps prove the equations for all integers.
They are stated that way here, with the whole-number forms as corollaries.
-/

open Filter Topology

namespace Rediscovery.V1.Ch6

/-! ## §6.1: the series starting with `a` and `b` (page 51) -/

/-- **Diary lines 1662–1663 (page 51).** "If each term of the series is denoted as ᵃ_bF_n, then
ᵃ_bF_n = a F_{n−2} + b F_{n−1}." Here for the terms from the second on, in whole numbers.

The diary's condition `a < b` is not needed.

*Faithfulness: STATEMENT ONLY. The diary lists the first five terms and states the formula without proof;
proved here by induction on `n`.* -/
theorem FSeries_formula_nat (a b n : ℕ) : FSeries a b (n + 2) = a * F n + b * F (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [FSeries_add_three]
  | more n h0 h1 =>
    have rule : FSeries a b (n + 2 + 2) = FSeries a b (n + 2) + FSeries a b (n + 1 + 2) := rfl
    rw [rule, h0, h1, F_add_two (n + 1), F_add_two n]
    ring

/-- **Diary line 1663 (page 51),** for every term including the first, where the formula needs the
negative index `F_{−1} = 1`: `ᵃ_bF_1 = a F_{−1} + b F_0 = a`.

*Faithfulness: STATEMENT ONLY. As `FSeries_formula_nat`; the first term is checked directly.* -/
theorem FSeries_formula (a b : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (FSeries a b n : ℤ) = a * Fz (n - 2) + b * Fz (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  cases m with
  | zero => simp
  | succ m =>
    have e1 : ((m + 1 + 1 : ℕ) : ℤ) - 2 = (m : ℤ) := by push_cast; ring
    have e2 : ((m + 1 + 1 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2, Fz_natCast, Fz_natCast, FSeries_formula_nat]
    push_cast
    ring

/-! ## §6.2: the golden ratio (pages 51–52) -/

/-- **Diary line 1672 (page 52).** "F_{n+1}/F_n = (F_n + F_{n−1})/F_n = 1 + F_{n−1}/F_n."

*Faithfulness: FAITHFUL.* -/
theorem ratio_eq {n : ℕ} (hn : 0 < n) :
    (F (n + 1) : ℝ) / F n = 1 + (F (n - 1) : ℝ) / F n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hpos : (0 : ℝ) < F (m + 1) := by exact_mod_cast F_pos (Nat.succ_pos m)
  have h : (F (m + 1 + 1) : ℝ) = F m + F (m + 1) := by exact_mod_cast F_add_two m
  rw [h, Nat.add_sub_cancel]
  field_simp
  ring

/-- **Diary lines 1674–1682 (page 52).** "Now as n → ∞, F_{n+1}/F_n → F_n/F_{n−1}. Let F_{n+1}/F_n = x.
∴ x = 1 + 1/x, as n → ∞, or x² − x − 1 = 0, whence x = (1 ± √5)/2. When n > 0, x is positive."

What this argument proves: **if** the ratio of consecutive terms tends to a limit `x`, then `x` is the
golden ratio.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's steps in order. Made explicit: `x ≠ 0` (needed to write
`1/x`), which holds because every ratio is at least 1; and the choice of the root `+√5`, for the same
reason.* -/
theorem limit_eq_GR {x : ℝ}
    (h : Tendsto (fun n : ℕ => (F (n + 1) : ℝ) / F n) atTop (𝓝 x)) : x = GR := by
  -- every ratio from n = 1 on is at least 1, so the limit is at least 1
  have hge : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (F (n + 1) : ℝ) / F n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [ratio_eq hn]
    have : (0 : ℝ) ≤ (F (n - 1) : ℝ) / F n := by positivity
    linarith
  have hx1 : 1 ≤ x := ge_of_tendsto h hge
  have hx0 : x ≠ 0 := by linarith
  -- "as n → ∞, F_{n+1}/F_n → F_n/F_{n−1}": the ratio one step later has the same limit x
  have hshift : Tendsto (fun n : ℕ => (F (n + 1 + 1) : ℝ) / F (n + 1)) atTop (𝓝 x) :=
    h.comp (tendsto_add_atTop_nat 1)
  -- F_{n+2}/F_{n+1} = 1 + 1/(F_{n+1}/F_n), which tends to 1 + 1/x
  have hrec : Tendsto (fun n : ℕ => (F (n + 1 + 1) : ℝ) / F (n + 1)) atTop (𝓝 (1 + x⁻¹)) := by
    have h2 : Tendsto (fun n : ℕ => 1 + ((F (n + 1) : ℝ) / F n)⁻¹) atTop (𝓝 (1 + x⁻¹)) :=
      (h.inv₀ hx0).const_add 1
    refine h2.congr fun n => ?_
    rw [ratio_eq (n := n + 1) (Nat.succ_pos n), Nat.add_sub_cancel, inv_div]
  -- "∴ x = 1 + 1/x"
  have hx : x = 1 + x⁻¹ := tendsto_nhds_unique hshift hrec
  -- "or, x² − x − 1 = 0"
  have hquad : x ^ 2 - x - 1 = 0 := by
    have h1 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
    have h2 : x * x = x * (1 + x⁻¹) := by rw [← hx]
    nlinarith
  -- "whence x = (1 ± √5)/2 … x is positive": (2x − 1)² = 5 and 2x − 1 ≥ 0
  have h5 : (2 * x - 1) ^ 2 = 5 := by nlinarith
  have hpos : 0 ≤ 2 * x - 1 := by linarith
  have hsqrt : Real.sqrt 5 = 2 * x - 1 := by rw [← h5, Real.sqrt_sq hpos]
  rw [GR, hsqrt]
  ring

/-- **Diary lines 1666–1667 and 1682 (pages 51–52).** "The ratio between two consecutive terms of F-series
tends to a definite limit as the series increases… Lt_{n→∞} F_{n+1}/F_n = (1+√5)/2." Observed by Kepler
(1611); a proof is usually credited to Robert Simson (1753).

**GAP IN THE DIARY.** The diary's proof starts from "the ratio tends to a definite limit" and finds what the
limit must be (`limit_eq_GR`). That the ratio converges at all is asserted, not proved.

*Faithfulness: GAP FILLED. The existence of the limit is taken from the library
(`tendsto_fib_succ_div_fib_atTop`, proved there from Binet's formula, which the diary reaches only in
§6.10).* -/
theorem tendsto_ratio : Tendsto (fun n : ℕ => (F (n + 1) : ℝ) / F n) atTop (𝓝 GR) := by
  have h := tendsto_fib_succ_div_fib_atTop
  simp only [← F_eq_fib] at h
  exact h

/-! ## §6.3 (1): the first expansion (pages 52–53) -/

/-- **Diary lines 1685–1688 (page 52).** One step of the first expansion:
"m = F_a F_b + F_{a−1} F_{b−1} = F_b (F_{a−1} + F_{a−2}) + F_{a−1} F_{b−1}
= (F_b + F_{b−1}) F_{a−1} + F_{a−2} F_b = F_{b+1} F_{a−1} + F_{a−2} F_b."

*Faithfulness: FAITHFUL.* -/
theorem expansion1_step (a b : ℤ) :
    Fz a * Fz b + Fz (a - 1) * Fz (b - 1) = Fz (a - 1) * Fz (b + 1) + Fz (a - 2) * Fz b := by
  -- F_a = F_{a−1} + F_{a−2}
  have ha : Fz a = Fz (a - 1) + Fz (a - 2) := by rw [Fz_sub_two]; ring
  -- F_b + F_{b−1} = F_{b+1}
  have hb : Fz (b + 1) = Fz b + Fz (b - 1) := Fz_add_one b
  rw [ha, hb]
  ring

/-- **Diary lines 1692–1693 (page 52), equation (i).** "In this way, we get
m = F_a F_b + F_{a−1} F_{b−1} = F_{a−r} F_{b+r} + F_{a−r−1} F_{b+r−1}."

*Faithfulness: FAITHFUL, DETAIL ADDED. "In this way" is made an induction on `r`, each step being
`expansion1_step`.* -/
theorem expansion_i (a b : ℤ) (r : ℕ) :
    Fz a * Fz b + Fz (a - 1) * Fz (b - 1)
      = Fz (a - r) * Fz (b + r) + Fz (a - r - 1) * Fz (b + r - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have step := expansion1_step (a - r) (b + r)
    have e1 : a - ((r + 1 : ℕ) : ℤ) = a - r - 1 := by push_cast; ring
    have e2 : b + ((r + 1 : ℕ) : ℤ) = b + r + 1 := by push_cast; ring
    have e3 : a - r - 1 - 1 = a - r - 2 := by ring
    have e4 : b + (r : ℤ) + 1 - 1 = b + r := by ring
    rw [e1, e2, e3, e4, ih, step]

/-- **Equation (i) for any integer `r`.** The diary puts `r = a − 1` in (i); for that to be allowed for
every integer `a`, (i) is needed for negative `r` too.

*Faithfulness: FAITHFUL, DETAIL ADDED. For `r = −s` the equation is (i) itself with `a + s`, `b − s` in
place of `a`, `b`, read from right to left.* -/
theorem expansion_i_int (a b r : ℤ) :
    Fz a * Fz b + Fz (a - 1) * Fz (b - 1)
      = Fz (a - r) * Fz (b + r) + Fz (a - r - 1) * Fz (b + r - 1) := by
  rcases Int.eq_nat_or_neg r with ⟨s, rfl | rfl⟩
  · exact expansion_i a b s
  · have h := expansion_i (a + s) (b - s) s
    rw [show a + (s : ℤ) - s = a by ring, show b - (s : ℤ) + s = b by ring] at h
    rw [show a - -(s : ℤ) = a + s by ring, show b + -(s : ℤ) = b - s by ring]
    exact h.symm

/-- **Diary lines 1695–1698 (page 52).** "Putting r = a − 1 in (i), we get
m = F_1 F_{b+a−1} + F_0 F_{b+a−2} = F_{b+a−1} (∵ F_0 = 0)."

*Faithfulness: FAITHFUL.* -/
theorem expansion1_sum (a b : ℤ) :
    Fz a * Fz b + Fz (a - 1) * Fz (b - 1) = Fz (b + a - 1) := by
  have h := expansion_i_int a b (a - 1)
  rw [show a - (a - 1) - 1 = 0 by ring, show a - (a - 1) = 1 by ring,
    show b + (a - 1) - 1 = b + a - 2 by ring, show b + (a - 1) = b + a - 1 by ring] at h
  rw [h, Fz_one, Fz_zero]
  ring

/-- **Diary lines 1704–1706 (page 53), equation (ii).** "Now replacing b + a − 1 by n, so that
b = n − a + 1, we get F_n = F_a F_{n+1−a} + F_{a−1} F_{n−a}." This is the addition formula for Fibonacci
numbers (`Nat.fib_add` in the library).

*Faithfulness: FAITHFUL.* -/
theorem expansion_ii (n a : ℤ) : Fz n = Fz a * Fz (n + 1 - a) + Fz (a - 1) * Fz (n - a) := by
  have h := expansion1_sum a (n + 1 - a)
  rw [show n + 1 - a - 1 = n - a by ring, show n + 1 - a + a - 1 = n by ring] at h
  exact h.symm

/-- **Equation (ii) in whole numbers** (the diary's setting on page 53): for `1 ≤ a ≤ n`,
`F_n = F_a F_{n+1−a} + F_{a−1} F_{n−a}`.

*Faithfulness: FAITHFUL. It is `expansion_ii` read in whole numbers.* -/
theorem expansion_ii_nat {n a : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ n) :
    F n = F a * F (n + 1 - a) + F (a - 1) * F (n - a) := by
  have h := expansion_ii (n : ℤ) (a : ℤ)
  rw [show (n : ℤ) + 1 - a = ((n + 1 - a : ℕ) : ℤ) by omega,
    show (a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) by omega,
    show (n : ℤ) - a = ((n - a : ℕ) : ℤ) by omega] at h
  simp only [Fz_natCast] at h
  exact_mod_cast h

/-! ## §6.3 (2): the second expansion (page 53) -/

/-- **Diary lines 1708–1711 (page 53).** One step of the second expansion:
"m = F_a F_b − F_{a−1} F_{b+1} = F_b (F_{a−1} + F_{a−2}) − F_{a−1} F_{b+1}
= F_{a−1} (F_b − F_{b+1}) + F_{a−2} F_b = −F_{a−1} F_{b−1} + F_{a−2} F_b."

*Faithfulness: FAITHFUL.* -/
theorem expansion2_step (a b : ℤ) :
    Fz a * Fz b - Fz (a - 1) * Fz (b + 1) = -(Fz (a - 1) * Fz (b - 1) - Fz (a - 2) * Fz b) := by
  have ha : Fz a = Fz (a - 1) + Fz (a - 2) := by rw [Fz_sub_two]; ring
  have hb : Fz (b + 1) = Fz b + Fz (b - 1) := Fz_add_one b
  rw [ha, hb]
  ring

/-- **Diary lines 1715–1718 (page 53), equation (iii).** "In this way, we get
m = (−1)^r (F_{a−r} F_{b−r} − F_{a−r−1} F_{b−r+1})."

That cannot be meant: the diary's next lines put `r = a − 1` and get the sign `(−1)^{a−1}`, and `r = b` and
get `(−1)^b`.

*Faithfulness: FAITHFUL, DETAIL ADDED. "In this way" is made an induction on `r`; each step
(`expansion2_step`) changes the sign once.* -/
theorem expansion_iii (a b : ℤ) (r : ℕ) :
    Fz a * Fz b - Fz (a - 1) * Fz (b + 1)
      = (-1) ^ r * (Fz (a - r) * Fz (b - r) - Fz (a - r - 1) * Fz (b - r + 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have step := expansion2_step (a - r) (b - r)
    have e1 : a - ((r + 1 : ℕ) : ℤ) = a - r - 1 := by push_cast; ring
    have e2 : b - ((r + 1 : ℕ) : ℤ) = b - r - 1 := by push_cast; ring
    have e3 : a - r - 1 - 1 = a - r - 2 := by ring
    have e4 : b - (r : ℤ) - 1 + 1 = b - r := by ring
    rw [e1, e2, e3, e4, ih, step, pow_succ]
    ring

/-- **Equation (iii) for any integer `r`,** with the sign `(−1)^r` for an integer `r`. Needed because the
diary puts `r = a − 1` and `r = b`, which may be any integers.

*Faithfulness: FAITHFUL, DETAIL ADDED. For `r = −s` it is (iii) itself with `a + s`, `b + s` in place of
`a`, `b`, multiplied by `(−1)^s`.* -/
theorem expansion_iii_int (a b r : ℤ) :
    Fz a * Fz b - Fz (a - 1) * Fz (b + 1)
      = minusOnePow r * (Fz (a - r) * Fz (b - r) - Fz (a - r - 1) * Fz (b - r + 1)) := by
  rcases Int.eq_nat_or_neg r with ⟨s, rfl | rfl⟩
  · rw [minusOnePow_natCast]
    exact expansion_iii a b s
  · have h := expansion_iii (a + s) (b + s) s
    rw [show a + (s : ℤ) - s - 1 = a - 1 by ring, show a + (s : ℤ) - s = a by ring,
      show b + (s : ℤ) - s + 1 = b + 1 by ring, show b + (s : ℤ) - s = b by ring,
      ← minusOnePow_natCast] at h
    rw [minusOnePow_neg, show a - -(s : ℤ) - 1 = a + s - 1 by ring,
      show a - -(s : ℤ) = a + s by ring, show b - -(s : ℤ) + 1 = b + s + 1 by ring,
      show b - -(s : ℤ) = b + s by ring, h, ← mul_assoc, minusOnePow_mul_self, one_mul]

/-- **Diary lines 1718–1721 (page 53).** "Now replacing r by a − 1, we get
m = F_a F_b − F_{a−1} F_{b+1} = (−1)^{a−1} (F_1 F_{b−a+1} − F_0 F_{b−a+2}) = (−1)^{a−1} F_{b−a+1}."
This is known as d'Ocagne's identity.

*Faithfulness: FAITHFUL.* -/
theorem expansion2_first (a b : ℤ) :
    Fz a * Fz b - Fz (a - 1) * Fz (b + 1) = minusOnePow (a - 1) * Fz (b - a + 1) := by
  have h := expansion_iii_int a b (a - 1)
  rw [show a - (a - 1) - 1 = 0 by ring, show a - (a - 1) = 1 by ring,
    show b - (a - 1) + 1 = b - a + 2 by ring, show b - (a - 1) = b - a + 1 by ring] at h
  rw [h, Fz_one, Fz_zero]
  ring

/-- **Diary lines 1722–1724 (page 53).** "and putting r = b, we get
m = (−1)^b (F_{a−b} F_0 − F_{a−b−1} F_1) = (−1)^{b−1} F_{a−b−1}."

*Faithfulness: FAITHFUL.* -/
theorem expansion2_second (a b : ℤ) :
    Fz a * Fz b - Fz (a - 1) * Fz (b + 1) = minusOnePow (b - 1) * Fz (a - b - 1) := by
  have h := expansion_iii_int a b b
  rw [show b - b + 1 = 1 by ring, show b - b = 0 by ring] at h
  rw [h, Fz_one, Fz_zero, minusOnePow_pred]
  ring

/-- **Diary lines 1726–1728 (page 53), equation (iv).** "Now putting n = b − a + 1, such that
b = n + a − 1, we have (−1)^{a−1} F_n = F_a F_{n+a−1} − F_{a−1} F_{n+a}."

*Faithfulness: FAITHFUL.* -/
theorem expansion_iv (n a : ℤ) :
    minusOnePow (a - 1) * Fz n = Fz a * Fz (n + a - 1) - Fz (a - 1) * Fz (n + a) := by
  have h := expansion2_first a (n + a - 1)
  rw [show n + a - 1 - a + 1 = n by ring, show n + a - 1 + 1 = n + a by ring] at h
  exact h.symm

/-- **Diary lines 1730–1735 (page 53), equation (v).** "Again putting n = a − b − 1, such that
a = n + b + 1, we have (−1)^{b−1} F_n = F_b F_{n+b+1} − F_{b+1} F_{n+b}. Replacing b by a, we finally get
(−1)^{a−1} F_n = F_a F_{n+a+1} − F_{a+1} F_{n+a}."

*Faithfulness: FAITHFUL.* -/
theorem expansion_v (n a : ℤ) :
    minusOnePow (a - 1) * Fz n = Fz a * Fz (n + a + 1) - Fz (a + 1) * Fz (n + a) := by
  have h := expansion2_second (n + a + 1) a
  rw [show n + a + 1 - a - 1 = n by ring, show n + a + 1 - 1 = n + a by ring] at h
  rw [← h]
  ring

/-! ## §6.3, special cases: sums and differences of squares (page 54) -/

/-- **Diary lines 1740–1745 (page 54).** "From eqⁿ (ii), if we have a = n + 1 − a … F_n =
(F_{(n+1)/2})² + (F_{(n−1)/2})², if n is odd. Hence, if n is odd, F_n is a sum of squares of two consecutive
fibonacci nos. … F_{2a+1} = (F_{a+1})² + F_a²." Known (Lucas, 1870s); `Nat.fib_two_mul_add_one` in the
library.

*Faithfulness: FAITHFUL.* -/
theorem F_two_mul_add_one_int (a : ℤ) : Fz (2 * a + 1) = Fz (a + 1) ^ 2 + Fz a ^ 2 := by
  -- equation (ii) with n = 2a + 1 and (a + 1) in the place of a
  have h := expansion_ii (2 * a + 1) (a + 1)
  rw [show 2 * a + 1 + 1 - (a + 1) = a + 1 by ring, show a + 1 - 1 = a by ring,
    show 2 * a + 1 - (a + 1) = a by ring] at h
  rw [h]
  ring

/-- **Diary line 1748, in whole numbers:** `F_{2a+1} = (F_{a+1})² + F_a²`.

*Faithfulness: FAITHFUL.* -/
theorem F_two_mul_add_one (a : ℕ) : F (2 * a + 1) = F (a + 1) ^ 2 + F a ^ 2 := by
  have h := F_two_mul_add_one_int (a : ℤ)
  rw [show 2 * (a : ℤ) + 1 = ((2 * a + 1 : ℕ) : ℤ) by push_cast; ring,
    show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; ring] at h
  simp only [Fz_natCast] at h
  exact_mod_cast h

/-- **Diary lines 1748–1750 (page 54).** "Again if n is even and a = n/2 then from (ii),
F_n = F_{n/2} F_{n/2+1} + F_{n/2−1} F_{n/2} = F_{n/2} (F_{n/2+1} + F_{n/2−1})." In modern terms
`F_{2a} = F_a L_a`.

*Faithfulness: FAITHFUL.* -/
theorem F_two_mul_int (a : ℤ) : Fz (2 * a) = Fz a * (Fz (a + 1) + Fz (a - 1)) := by
  -- equation (ii) with n = 2a
  have h := expansion_ii (2 * a) a
  rw [show 2 * a + 1 - a = a + 1 by ring, show 2 * a - a = a by ring] at h
  rw [h]
  ring

/-- **Diary lines 1750–1754 (page 54).** "= (F_{n/2+1} − F_{n/2−1})(F_{n/2+1} + F_{n/2−1})
= (F_{n/2+1})² − (F_{n/2−1})². Hence if n is even, F_n is a difference of squares of two consecutive
alternate fibonacci nos. … F_{2a} = (F_{a+1})² − (F_{a−1})²."

*Faithfulness: FAITHFUL.* -/
theorem F_two_mul_sq_int (a : ℤ) : Fz (2 * a) = Fz (a + 1) ^ 2 - Fz (a - 1) ^ 2 := by
  -- F_a = F_{a+1} − F_{a−1}
  have ha : Fz a = Fz (a + 1) - Fz (a - 1) := by rw [Fz_add_one]; ring
  rw [F_two_mul_int]
  nth_rewrite 1 [ha]
  ring

/-- **Diary line 1754, in whole numbers:** `F_{2a} = (F_{a+1})² − (F_{a−1})²` for `a ≥ 1`.

*Faithfulness: FAITHFUL.* -/
theorem F_two_mul_sq {a : ℕ} (ha : 1 ≤ a) : F (2 * a) = F (a + 1) ^ 2 - F (a - 1) ^ 2 := by
  have h := F_two_mul_sq_int (a : ℤ)
  rw [show 2 * (a : ℤ) = ((2 * a : ℕ) : ℤ) by push_cast; ring,
    show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; ring,
    show (a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) by omega] at h
  simp only [Fz_natCast] at h
  have h' : F (2 * a) + F (a - 1) ^ 2 = F (a + 1) ^ 2 := by
    have : (F (2 * a) : ℤ) + (F (a - 1) : ℤ) ^ 2 = (F (a + 1) : ℤ) ^ 2 := by rw [h]; ring
    exact_mod_cast this
  omega

/-! ## §6.4: "an important theorem" (pages 54–55) -/

/-- **Diary lines 1758–1759 and 1765–1778 (pages 54–55).** "F_{km} = c F_{k(m−1)} + (−1)^{k−1} F_{k(m−2)},
where c = F_{k−1} + F_{k+1}." In modern terms: the numbers `F_{km}` (`m = 0, 1, 2, …`) obey a two-term rule
with multiplier the Lucas number `L_k`.

The diary's proof: by equation (ii), `F_{km} = F_k F_{k(m−1)+1} + F_{k−1} F_{k(m−1)}`; add and subtract
`F_{k+1} F_{k(m−1)}`; the part `F_k F_{k(m−1)+1} − F_{k+1} F_{k(m−1)}` "is of the form
F_a F_b − F_{a−1} F_{b+1}" (with `a = k(m−1) + 1`, `b = k`), so it is `(−1)^{k−1} F_{k(m−1)+1−k−1}`.

The index `k(m−1) + 1 − k − 1` is `a − b − 1`: the diary is using the second of the two values of
`F_a F_b − F_{a−1} F_{b+1}` found on page 53, `(−1)^{b−1} F_{a−b−1}` (`expansion2_second`).

*Faithfulness: FAITHFUL.* -/
theorem F_mul_rule (k m : ℤ) :
    Fz (k * m) = cLucas k * Fz (k * (m - 1)) + minusOnePow (k - 1) * Fz (k * (m - 2)) := by
  -- "F_{km} = F_{k(m−1)+k} = F_k F_{k(m−1)+1} + F_{k−1} F_{k(m−1)}"   (equation (ii))
  have h1 : Fz (k * m) = Fz k * Fz (k * (m - 1) + 1) + Fz (k - 1) * Fz (k * (m - 1)) := by
    have h := expansion_ii (k * m) k
    rw [show k * m + 1 - k = k * (m - 1) + 1 by ring, show k * m - k = k * (m - 1) by ring] at h
    exact h
  -- "This expression is of the form F_a F_b − F_{a−1} F_{b+1}", with a = k(m−1) + 1 and b = k:
  -- F_{k(m−1)+1} F_k − F_{k(m−1)} F_{k+1} = (−1)^{k−1} F_{k(m−1)+1−k−1} = (−1)^{k−1} F_{k(m−2)}
  have h2 : Fz (k * (m - 1) + 1) * Fz k - Fz (k * (m - 1)) * Fz (k + 1)
      = minusOnePow (k - 1) * Fz (k * (m - 2)) := by
    have h := expansion2_second (k * (m - 1) + 1) k
    rw [show k * (m - 1) + 1 - k - 1 = k * (m - 2) by ring,
      show k * (m - 1) + 1 - 1 = k * (m - 1) by ring] at h
    exact h
  -- "F_{km} − F_{k(m−1)} (F_{k−1} + F_{k+1}) = (−1)^{k−1} F_{k(m−2)}"
  rw [h1, ← h2, cLucas]
  ring

/-- **Diary lines 1783–1785 (page 55).** "Now F_{2k} = c F_k + (−1)^{k−1} F_0 = c F_k."

*Faithfulness: FAITHFUL.* -/
theorem F_mul_two (k : ℤ) : Fz (k * 2) = cLucas k * Fz k := by
  have h := F_mul_rule k 2
  rw [show k * (2 - 1) = k by ring, show k * (2 - 2) = 0 by ring, Fz_zero] at h
  rw [h]
  ring

/-- **Diary lines 1757 and 1783–1799 (pages 54–55), the "important theorem".** "k being any no.,
F_k = F(F_{km})": `F_k` is a factor of `F_{km}`. Known (Lucas, 1870s); `Nat.fib_dvd` in the library.

The diary's proof: `F_{2k} = c F_k`; `F_{3k} = c F_{2k} + (−1)^{k−1} F_k`; and if the theorem "works up to
m − 1" then both terms of `F_{km} = c F_{k(m−1)} + (−1)^{k−1} F_{k(m−2)}` are multiples of `F_k`.

*Faithfulness: FAITHFUL. The induction is started at `m = 0` and `m = 1`; the diary's two starting cases
`m = 2` and `m = 3` are then the first two steps.* -/
theorem Fz_dvd_Fz_mul_nat (k : ℤ) (m : ℕ) : Fz k ∣ Fz (k * m) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m h0 h1 =>
    -- F_{k(m+2)} = c F_{k(m+1)} + (−1)^{k−1} F_{km}: "each term of R.H.S is a multiple of F_k"
    have rule := F_mul_rule k ((m + 2 : ℕ) : ℤ)
    rw [show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by push_cast; ring] at rule
    rw [rule]
    exact dvd_add (Dvd.dvd.mul_left h1 _) (Dvd.dvd.mul_left h0 _)

/-- **The "important theorem" in whole numbers:** `F_k ∣ F_{km}`.

*Faithfulness: FAITHFUL. It is `Fz_dvd_Fz_mul_nat` read in whole numbers.* -/
theorem F_dvd_F_mul (k m : ℕ) : F k ∣ F (k * m) := by
  have h := Fz_dvd_Fz_mul_nat (k : ℤ) m
  rw [show (k : ℤ) * (m : ℤ) = ((k * m : ℕ) : ℤ) by push_cast; ring] at h
  simp only [Fz_natCast] at h
  exact_mod_cast h

/-! ## §6.4 (1): `F_{km}` in powers of `c` (page 56) -/

/-- **Diary lines 1804–1806 (page 56).** The bracket in the diary's formula
"F_{km} = F_k (c^{m−1} + (−1)^{k−1} ᵐ⁻²C₁ c^{m−3} + ᵐ⁻³C₂ c^{m−5} + …), where rth term is
(−1)^{(k−1)(r−1)} ᵐ⁻ʳC_{r−1} c^{m−2r+1}".

Here `e` stands for the sign `(−1)^{k−1}` and `j = r − 1` counts the terms from 0. The sum is written up to
`j = m − 1`; the terms with `2j > m − 1` are zero because the binomial coefficient is. -/
def bracket (c e : ℤ) (m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range m, e ^ j * ((m - 1 - j).choose j : ℤ) * c ^ (m - 1 - 2 * j)

@[simp] theorem bracket_zero (c e : ℤ) : bracket c e 0 = 0 := rfl

@[simp] theorem bracket_one (c e : ℤ) : bracket c e 1 = 1 := by simp [bracket]

@[simp] theorem bracket_two (c e : ℤ) : bracket c e 2 = c := by
  simp [bracket, Finset.sum_range_succ]

/-- The bracket for `m + 1`, as a sum over the pairs `(j, l)` with `j + l = m`. A step towards
`bracket_rule`. -/
theorem bracket_succ_eq_antidiagonal (c e : ℤ) (m : ℕ) :
    bracket c e (m + 1)
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, e ^ p.1 * (p.2.choose p.1 : ℤ) * c ^ (p.2 - p.1) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, bracket]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.add_sub_cancel, show m - 2 * j = m - j - j by omega]

/-- The bracket obeys the same two-term rule as `F_{km}`:
`bracket (m + 2) = c · bracket (m + 1) + e · bracket m`. This is Pascal's rule
`ⁿ⁺¹C_{r+1} = ⁿC_r + ⁿC_{r+1}` applied to each term. Not in the diary; it is what makes the diary's
formula provable. -/
theorem bracket_rule (c e : ℤ) (m : ℕ) :
    bracket c e (m + 2) = c * bracket c e (m + 1) + e * bracket c e m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [bracket_succ_eq_antidiagonal c e (m + 2), bracket_succ_eq_antidiagonal c e (m + 1),
      bracket_succ_eq_antidiagonal c e m, Finset.Nat.antidiagonal_succ_succ',
      Finset.Nat.antidiagonal_succ]
    simp only [Finset.sum_cons, Finset.sum_map, Function.Embedding.coe_prodMap,
      Function.Embedding.coeFn_mk, Prod.map_fst, Prod.map_snd, Function.Embedding.refl_apply,
      Nat.succ_eq_add_one, Nat.add_sub_add_right]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, add_assoc (c * _), ← Finset.sum_add_distrib]
    have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        e ^ (p.1 + 1) * ((p.2 + 1).choose (p.1 + 1) : ℤ) * c ^ (p.2 - p.1)
          = c * (e ^ (p.1 + 1) * (p.2.choose (p.1 + 1) : ℤ) * c ^ (p.2 - (p.1 + 1)))
            + e * (e ^ p.1 * (p.2.choose p.1 : ℤ) * c ^ (p.2 - p.1)) := by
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

/-- **Diary lines 1803–1806 (page 56), formula (1) of §6.4.** "In terms of F_k and c = F_{k−1} + F_{k+1},
F_{km} can be written as F_{km} = F_k (c^{m−1} + (−1)^{k−1} ᵐ⁻²C₁ c^{m−3} + ᵐ⁻³C₂ c^{m−5} + …), where rth
term is (−1)^{(k−1)(r−1)} ᵐ⁻ʳC_{r−1} c^{m−2r+1}." In modern terms: the Lucas sequence `U_m(P, Q)` with
`P = L_k`, `Q = (−1)^k`, written as a sum of binomial coefficients (Lucas, 1870s).

*Faithfulness: STATEMENT ONLY. The diary gives the formula with no proof. Proved here by induction on `m`:
both sides obey the same two-term rule (`F_mul_rule`, `bracket_rule`) and agree for `m = 0, 1`.* -/
theorem F_mul_expansion (k : ℤ) (m : ℕ) :
    Fz (k * m) = Fz k * bracket (cLucas k) (minusOnePow (k - 1)) m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m h0 h1 =>
    have rule := F_mul_rule k ((m + 2 : ℕ) : ℤ)
    rw [show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by push_cast; ring] at rule
    rw [rule, h0, h1, bracket_rule]
    ring

/-- **Diary lines 1808–1812 (page 56).** "If k = 1, c = F_0 + F_2 = 1. F_n = 1 + (n−2)/1 + (n−3)(n−4)/2 + …
where rth term = ⁿ⁻ʳC_{r−1}. This is the general formula for F_n, where n is the index no." The Fibonacci
numbers as sums along the shallow diagonals of Pascal's triangle (Lucas, 1870s);
`Nat.fib_succ_eq_sum_choose` in the library. Here `j = r − 1`.

*Faithfulness: FAITHFUL. It is `F_mul_expansion` with `k = 1`, as in the diary.* -/
theorem F_eq_sum_choose (n : ℕ) : F n = ∑ j ∈ Finset.range n, (n - 1 - j).choose j := by
  have h := F_mul_expansion 1 n
  rw [one_mul, Fz_natCast, Fz_one, one_mul, cLucas_one] at h
  have h' : (F n : ℤ) = ((∑ j ∈ Finset.range n, (n - 1 - j).choose j : ℕ) : ℤ) := by
    rw [h, bracket]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  exact_mod_cast h'

end Rediscovery.V1.Ch6
