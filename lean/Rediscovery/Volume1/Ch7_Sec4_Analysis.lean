import Rediscovery.Volume1.Ch7_Sec2_G

/-!
# Volume 1, Chapter 7, §7.4 (first part): analysis of the F-series

Diary: `diary/volume_1/math_research_diary.md` lines 2945–2988 (pages 92–94), the section headed "7.4 Analysis
of F-series; Relation with Prime nos.", up to the heading "Remainders of F_n when divided by prime nos."

The section recalls equations (iii) and (iv) of §7.2 and reads consequences off them: every term is
divisible by `b`, the even-numbered terms by `a`, and two special cases, `a = 0` and `a² + 4b = 0`.

| Diary | Meaning | Lean |
|---|---|---|
| `F_n` | the general series of §7.1 | `GF a b n` (whole-number index), `GFz a b n` (any integer) |
| `k` | `a² + 4b` | `a ^ 2 + 4 * b` |
| the brackets of (iii), (iv) | see `Ch7_Sec2_G` | `sumIII a k m`, `sumIV a k m` |
| "divisible by" | for whole numbers `a`, `b` | `∣` in `ℤ` |

**Which form of (iii) and (iv) is used.** The diary derived (iii) and (iv) by dividing by `d = √(a² + 4b)`,
and here applies them with `a² + 4b = 0`, with `a = 0`, and to whole numbers. Those uses need the equations
for all `a`, `b`, which is `eq_iii_all`, `eq_iv_all`, `two_pow_mul_GF_even`, `two_pow_mul_GF_odd` of
`Ch7_Sec2_G` (proved there without `d`). With those in hand the diary's computations go through as written.
-/

namespace Rediscovery.V1.Ch7

/-! ## Divisibility by `b` and by `a` (page 93) -/

/-- The bracket of (iv) is divisible by `2^{2m}` when `a`, `b` are whole numbers: the fraction in equation
(iv) is the whole number `F_{2m+1}/b`. The diary does not remark on this; its statements about divisibility
by `b` need it. -/
theorem two_pow_dvd_sumIV (a b : ℤ) (m : ℕ) : (2 : ℤ) ^ (2 * m) ∣ sumIV a (a ^ 2 + 4 * b) m :=
  ⟨GU a b (2 * m + 1), (eq_iv_ring a b m).symm⟩

/-- The bracket of (iii), times `a`, is divisible by `2^{2m+1}` when `a`, `b` are whole numbers. -/
theorem two_pow_dvd_sumIII (a b : ℤ) (m : ℕ) :
    (2 : ℤ) ^ (2 * m + 1) ∣ a * sumIII a (a ^ 2 + 4 * b) (m + 1) :=
  ⟨GU a b (2 * m + 2), (eq_iii_ring a b m).symm⟩

/-- **Diary line 2959 (page 93).** "The first thing we notice is that both F_{2m} and F_{2m+1} is divisible
by b."

The diary reads the factor `b` off equations (iii) and (iv). Those have a power of 2 in the denominator, so
the reading is valid only if the rest, (bracket)/2^{2m}, is a whole number. It is: it is `F_n/b`, the series
`GU a b` with the same rule and first terms `0, 1` (`eq_iv_ring`, `eq_iii_ring`; also the diary's own
equation (xvi), `GU_eq_gbracket`).

*Faithfulness: GAP FILLED. Missing step: that the fraction left after taking out `b` is a whole number.
Filled from `GF_eq_mul_GU` (the diary's (xvi) in substance).* -/
theorem b_dvd_GF (a b : ℤ) (n : ℕ) : b ∣ GF a b n :=
  ⟨GU a b n, GF_eq_mul_GU a b n⟩

/-- **Diary line 2959 (page 93).** "Now, if both a and b are positive whole nos., F_n is also a whole no.
when n is positive."

*Faithfulness: STATEMENT ONLY. No reason is given; it is immediate from the rule (sums and products of
whole numbers). Positivity of `a`, `b` is not needed for this.* -/
theorem GF_whole (a b n : ℕ) : ∃ w : ℕ, GF (a : ℝ) (b : ℝ) n = w :=
  ⟨GF a b n, (GF_natCast a b n).symm⟩

/-- **Diary lines 2959–2960 (page 93).** "But ∵ F_{−n} = (−1)^{n−1} F_n / bⁿ, F_{−n} may not be a whole no.
but a fraction." An instance: with `a = 1`, `b = 2`, `F_{−2} = −F_2/b² = −1/2`.

*Faithfulness: FAITHFUL. The diary's formula, with one example to show that a fraction does occur.* -/
theorem GFz_neg_fraction_example :
    GFz (1 : ℚ) 2 (-2) = -1 / 2 ∧ ¬ ∃ z : ℤ, GFz (1 : ℚ) 2 (-2) = z := by
  have h : GFz (1 : ℚ) 2 (-2) = -1 / 2 := by
    rw [GFz_neg (1 : ℚ) (by norm_num : (2 : ℚ) ≠ 0) 2, GFz_two]
    norm_num
  refine ⟨h, ?_⟩
  rintro ⟨z, hz⟩
  rw [h] at hz
  have h2 : (2 * z : ℚ) = -1 := by rw [← hz]; norm_num
  have h3 : 2 * z = -1 := by exact_mod_cast h2
  omega

/-- **Diary line 2960 (page 93).** "F_{2m} is also divisible by a." In fact by `ab = F_2`.

The diary reads the factor `a` off equation (iii). Here the power of 2 in the denominator cannot be argued
away as easily as for `b` (equation (iii) only gives `2^{2m−1} F_{2m} = ab × (whole number)`). The statement
is true by the diary's own result of page 92, "m = F(n) ⇒ F_m = F(F_n)": `F_2 = ab` is a factor of
`F_{2m}`.

*Faithfulness: GAP FILLED. Missing step: as for `b_dvd_GF`. Filled from the diary's result
`GF_dvd_GF_mul` (§7.3).* -/
theorem ab_dvd_GF_even (a b : ℤ) (m : ℕ) : a * b ∣ GF a b (2 * m) := by
  have h := GF_dvd_GF_mul a b 2 m
  rwa [GF_two] at h

theorem a_dvd_GF_even (a b : ℤ) (m : ℕ) : a ∣ GF a b (2 * m) :=
  dvd_trans (dvd_mul_right a b) (ab_dvd_GF_even a b m)

/-! ## Special case (1): `a = 0` (page 93) -/

/-- With `a = 0` the bracket of (iv) reduces to its last term, `k^m`. -/
theorem sumIV_zero {R : Type*} [CommRing R] (k : R) (m : ℕ) : sumIV 0 k m = k ^ m := by
  rw [sumIV, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · simp
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [zero_pow (by omega : 2 * m - 2 * j ≠ 0)]
    simp

/-- **Diary line 2964 (page 93).** "(1) If a = 0, we get F_{2m} = 0".

*Faithfulness: FAITHFUL. From equation (iii), which has the factor `a` (in the form valid for all `a`, `b`,
`eq_iii_all`).* -/
theorem special_a_zero_even (b : ℝ) (m : ℕ) : GF 0 b (2 * m) = 0 := by
  rw [eq_iii_all]
  simp

/-- **Diary lines 2965–2968 (page 93).** "and F_{2m+1} = b k^m / 2^{2m}. Now, k = a² + 4b = 4b
∴ F_{2m+1} = b·(4b)^m / 4^m = b^{m+1}".

*Faithfulness: FAITHFUL. From equation (iv) with `a = 0` (in the form valid for all `a`, `b`,
`eq_iv_all`: the diary's own derivation of (iv) would need `b > 0` here, for `√(4b)` to be real and not
zero).* -/
theorem special_a_zero_odd (b : ℝ) (m : ℕ) : GF 0 b (2 * m + 1) = b ^ (m + 1) := by
  -- F_{2m+1} = b k^m / 2^{2m}
  have h1 : GF 0 b (2 * m + 1) = b * ((0 : ℝ) ^ 2 + 4 * b) ^ m / 2 ^ (2 * m) := by
    rw [eq_iv_all, sumIV_zero]
  -- k = 4b, and (4b)^m / 4^m = b^m
  have h4 : (2 : ℝ) ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
  have h4ne : (4 : ℝ) ^ m ≠ 0 := by positivity
  rw [h1, show (0 : ℝ) ^ 2 + 4 * b = 4 * b by ring, mul_pow, h4, mul_div_assoc,
    mul_div_cancel_left₀ _ h4ne]
  ring

/-- **Diary line 2969 (page 93).** "Thus the series is alternatively 0 and an increasing power of b, i.e.
0, b, 0, b², 0, b³, …" (as stated without proof in §7.1; `GF_a_zero_even`, `GF_a_zero_odd` prove it directly
from the rule, in any semiring). -/
theorem special_a_zero (b : ℝ) (m : ℕ) : GF 0 b (2 * m) = 0 ∧ GF 0 b (2 * m + 1) = b ^ (m + 1) :=
  ⟨special_a_zero_even b m, special_a_zero_odd b m⟩

/-! ## Special case (2): `k = a² + 4b = 0` (pages 93–94) -/

/-- With `k = 0` the bracket of (iii) reduces to its first term, `²ᵐC₁ a^{2m−2}` (here with `m + 1` for
`m`). -/
theorem sumIII_k_zero {R : Type*} [CommRing R] (a : R) (m : ℕ) :
    sumIII a 0 (m + 1) = ((2 * (m + 1) : ℕ) : R) * a ^ (2 * m) := by
  rw [sumIII, Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
  · simp [show 2 * (m + 1) - 2 = 2 * m by omega]
  · intro j _
    simp

/-- With `k = 0` the bracket of (iv) reduces to its first term, `²ᵐ⁺¹C₁ a^{2m}`. -/
theorem sumIV_k_zero {R : Type*} [CommRing R] (a : R) (m : ℕ) :
    sumIV a 0 m = ((2 * m + 1 : ℕ) : R) * a ^ (2 * m) := by
  rw [sumIV, Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
  · simp
  · intro j _
    simp

/-- **Diary lines 2972–2973 (page 93).** "(2) If k = 0, or a² = −4b or b = −a²/4, we get
F_{2m} = ab·²ᵐC₁·a^{2m−2} / 2^{2m−1} = a^{2m−1}·m·b / 2^{2m−2}" (here with `m + 1` for `m`, so that the
exponents are whole numbers).

*Faithfulness: FAITHFUL, given equation (iii) for `k = 0` (`two_pow_mul_GF_even`), which the diary's
derivation of (iii) does not cover.* -/
theorem special_k_zero_even_first {a b : ℝ} (hk : a ^ 2 + 4 * b = 0) (m : ℕ) :
    GF a b (2 * (m + 1)) = a * b * (((2 * (m + 1) : ℕ) : ℝ) * a ^ (2 * m)) / 2 ^ (2 * m + 1)
      ∧ GF a b (2 * (m + 1)) = a ^ (2 * m + 1) * ((m + 1 : ℕ) : ℝ) * b / 2 ^ (2 * m) := by
  have h := two_pow_mul_GF_even a b m
  rw [hk, sumIII_k_zero] at h
  have e1 : GF a b (2 * (m + 1)) = a * b * (((2 * (m + 1) : ℕ) : ℝ) * a ^ (2 * m)) / 2 ^ (2 * m + 1) := by
    have h2 : (2 : ℝ) ^ (2 * m + 1) ≠ 0 := by positivity
    rw [eq_div_iff h2, mul_comm]
    exact h
  refine ⟨e1, ?_⟩
  rw [e1]
  push_cast
  field_simp
  ring

/-- **Diary lines 2974–2975 (page 93).** "= −a^{2m−1}·m·a² / (2^{2m−2}·4) (∵ b = −a²/4)
= −ma·(a/2)^{2m} = −am·(−b)^m": for `a² + 4b = 0`, `F_{2m} = −a m (−b)^m`.

*Faithfulness: FAITHFUL. The diary's substitution `b = −a²/4`, then `(a/2)² = −b`.* -/
theorem special_k_zero_even {a b : ℝ} (hk : a ^ 2 + 4 * b = 0) (m : ℕ) :
    GF a b (2 * m) = -(m * a) * (a / 2) ^ (2 * m) ∧ GF a b (2 * m) = -a * m * (-b) ^ m := by
  -- (a/2)² = −b
  have e : (a / 2) ^ 2 = -b := by linarith [show (a / 2) ^ 2 = a ^ 2 / 4 by ring]
  have key : GF a b (2 * m) = -(m * a) * (a / 2) ^ (2 * m) := by
    cases m with
    | zero => simp
    | succ m =>
      -- F_{2m} = a^{2m−1} m b / 2^{2m−2}, and b = −a²/4
      have hb : b = -a ^ 2 / 4 := by linarith
      rw [(special_k_zero_even_first hk m).2, hb, div_pow]
      push_cast
      field_simp
      ring
  refine ⟨key, ?_⟩
  rw [key, pow_mul, e]
  ring

/-- **Diary lines 2977–2980 (page 93).** "and, F_{2m+1} = b(2m+1)·(a/2)^{2m} = −(2m+1)·(−b)^{m+1}".

*Faithfulness: FAITHFUL, given equation (iv) for `k = 0` (`two_pow_mul_GF_odd`).* -/
theorem special_k_zero_odd {a b : ℝ} (hk : a ^ 2 + 4 * b = 0) (m : ℕ) :
    GF a b (2 * m + 1) = b * (2 * m + 1) * (a / 2) ^ (2 * m)
      ∧ GF a b (2 * m + 1) = -(2 * m + 1) * (-b) ^ (m + 1) := by
  have e : (a / 2) ^ 2 = -b := by linarith [show (a / 2) ^ 2 = a ^ 2 / 4 by ring]
  -- equation (iv) with k = 0: only the first term of the bracket is left
  have h := two_pow_mul_GF_odd a b m
  rw [hk, sumIV_k_zero] at h
  have key : GF a b (2 * m + 1) = b * (2 * m + 1) * (a / 2) ^ (2 * m) := by
    rw [div_pow]
    push_cast at h
    field_simp
    linear_combination h
  refine ⟨key, ?_⟩
  rw [key, pow_mul, e]
  ring

/-- **Diary lines 2980–2981 (page 93).** "Thus the nth term of series is: −(an/2)(−b)^{n/2}, if n is even".

*Faithfulness: FAITHFUL.* -/
theorem nth_term_even {a b : ℝ} (hk : a ^ 2 + 4 * b = 0) {n : ℕ} (hn : Even n) :
    GF a b n = -(a * n / 2) * (-b) ^ (n / 2) := by
  obtain ⟨m, rfl⟩ := hn
  rw [show m + m = 2 * m by ring, (special_k_zero_even hk m).2, Nat.mul_div_cancel_left m (by norm_num)]
  push_cast
  ring

/-- **Diary line 2981 (page 93).** "and = −n(−b)^{(n+1)/2}, if n is odd."

*Faithfulness: FAITHFUL.* -/
theorem nth_term_odd {a b : ℝ} (hk : a ^ 2 + 4 * b = 0) {n : ℕ} (hn : Odd n) :
    GF a b n = -n * (-b) ^ ((n + 1) / 2) := by
  obtain ⟨m, rfl⟩ := hn
  rw [(special_k_zero_odd hk m).2, show (2 * m + 1 + 1) / 2 = m + 1 by omega]
  push_cast
  ring

/-- **Diary lines 2985–2988 (page 94).** "If a = 2, b = −1, we have a² + 4b = 0. ∴ F_n = −(2·n/2)(−b)^{n/2} =
−n (∵ −b = 1) if n is even and F_n = −n(−b)^{(n+1)/2} = −n, if n is odd. ∴ The series is 0, −1, −2, −3, … i.e.
the series of negative natural nos."

*Faithfulness: FAITHFUL. The two formulas for the nth term with `a = 2`, `b = −1`.* -/
theorem example_two_neg_one (n : ℕ) : GF (2 : ℝ) (-1) n = -n := by
  have hk : (2 : ℝ) ^ 2 + 4 * (-1) = 0 := by norm_num
  rcases Nat.even_or_odd n with hn | hn
  · rw [nth_term_even hk hn]
    norm_num
  · rw [nth_term_odd hk hn]
    norm_num

/-- The same for whole numbers: with `a = 2`, `b = −1` the series is `0, −1, −2, −3, …`. -/
theorem example_two_neg_one_int (n : ℕ) : GF (2 : ℤ) (-1) n = -n := by
  have h := example_two_neg_one n
  have h' : ((GF (2 : ℤ) (-1) n : ℤ) : ℝ) = ((-(n : ℤ) : ℤ) : ℝ) := by
    rw [GF_intCast]
    push_cast
    exact h
  exact_mod_cast h'

end Rediscovery.V1.Ch7
