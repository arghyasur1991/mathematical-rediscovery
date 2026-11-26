import Mathlib
import Rediscovery.Volume1.Ch7_Sec2_G

/-!
# Volume 2, lines 1962–2053: "Generalisation of Fibonacci series" (the 'a' F-series)

Notebook: `diary/volume_2/raw_research_notebook.md` lines 1962–2053.

The series of this passage has **one** generator: `F_0 = 0`, `F_1 = 1`, `F_m = a F_{m−1} + F_{m−2}`.

This is the first version of Volume 1, Chapter 7, which has two generators (`F_1 = b`,
`F_m = a F_{m−1} + b F_{m−2}`). The series here is that one with `b = 1`, and every result below is the
corresponding result of Chapter 7 at `b = 1`; the proofs in the notebook are the same as there, step for
step. In modern terms `F_n = U_n(a, −1)`, a Lucas sequence of the first kind (for whole `a` these are the
"`a`-Fibonacci" or metallic-mean sequences; `a = 2` gives the Pell numbers).

| Notebook | Meaning | Lean |
|---|---|---|
| `F^a_n`, or `F_n` "when a doesn't change" | the 'a' F-series, `n` a whole number | `AF a n` (= `Ch7.GF a 1 n`) |
| the same, `n` any integer | continued backwards | `AFz a n` (= `Ch7.GFz a 1 n`) |
| `G_a`, `G` | `(a + √(a² + 4))/2` | `Ga a` (= `Ch7.G a 1`) |
| `k`, `b` (from line 2035) | `k = b² = a² + 4` | `a ^ 2 + 4`, `d` |
| `ⁿC_r` | binomial coefficient | `Nat.choose n r` |
-/

open Filter Topology

namespace Rediscovery.V2.AFSeries

open Rediscovery.V1 Rediscovery.V1.Ch7

/-! ## The series (lines 1963–1973) -/

/-- **Notebook lines 1964–1965.** "Now we define a new series such that `F_0 = 0`, `F_1 = 1`, and
`F_m = a F_{m−1} + F_{m−2}`, m > 1 … lets denote this series by 'a' F-series and its elements by `F^a_n`."
It is the general series of Volume 1, Chapter 7 with second generator 1. -/
def AF {R : Type*} [Semiring R] (a : R) (n : ℕ) : R := GF a 1 n

/-- The 'a' F-series with any integer index (line 1969: "`F^a_1 = a · F^a_0 + F^a_{−1}` or
`F^a_{−1} = 1`", the rule read backwards). -/
def AFz {K : Type*} [Field K] (a : K) (n : ℤ) : K := GFz a 1 n

section Semiring

variable {R : Type*} [Semiring R] (a : R)

@[simp] theorem AF_zero : AF a 0 = 0 := rfl
@[simp] theorem AF_one : AF a 1 = 1 := rfl

/-- The rule of the series: `F_{n+2} = a F_{n+1} + F_n`. -/
theorem AF_add_two (n : ℕ) : AF a (n + 2) = a * AF a (n + 1) + AF a n := by
  rw [AF, AF, AF, GF_add_two, one_mul]

/-- **Notebook line 1968.** "`F^a_0 = 0`, `F^a_1 = 1` ⇒ `F^a_2 = a`, `F^a_3 = a² + 1`."

*Faithfulness: FAITHFUL.* -/
theorem AF_two_three : AF a 2 = a ∧ AF a 3 = a ^ 2 + 1 := by
  refine ⟨?_, ?_⟩
  · rw [AF_add_two]; simp
  · rw [AF_add_two, AF_add_two]; simp [sq]

end Semiring

/-- **Notebook line 1965.** "Obviously, for a=1, the series becomes the General Fibonacci series."

*Faithfulness: FAITHFUL (Volume 1, `GF_one_one`).* -/
theorem AF_one_eq_F (n : ℕ) : AF (1 : ℕ) n = Ch6.F n := GF_one_one n

section Field

variable {K : Type*} [Field K] (a : K)

/-- For a whole number `n` the integer-indexed series is the series. -/
@[simp] theorem AFz_natCast (n : ℕ) : AFz a (n : ℤ) = AF a n := rfl

/-- The rule at every integer index. -/
theorem AFz_add_two (n : ℤ) : AFz a (n + 2) = a * AFz a (n + 1) + AFz a n := by
  have h := GFz_add_two a (one_ne_zero : (1 : K) ≠ 0) n
  rw [one_mul] at h
  exact h

/-- **Notebook lines 1969–1971.** "`F^a_1 = a · F^a_0 + F^a_{−1}` or `F^a_{−1} = 1`. Similar
`F^a_{−2} = −a`, `F^a_{−3} = a² + 1`."

*Faithfulness: FAITHFUL. The rule read backwards, three times.* -/
theorem AFz_neg_values : AFz a (-1) = 1 ∧ AFz a (-2) = -a ∧ AFz a (-3) = a ^ 2 + 1 := by
  have h1 : AFz a (-1) = 1 := rfl
  have h0 : AFz a 0 = 0 := rfl
  have h2 : AFz a (-2) = -a := by
    have h := AFz_add_two a (-2)
    rw [show (-2 : ℤ) + 2 = 0 by norm_num, show (-2 : ℤ) + 1 = -1 by norm_num, h0, h1] at h
    linear_combination -h
  have h3 : AFz a (-3) = a ^ 2 + 1 := by
    have h := AFz_add_two a (-3)
    rw [show (-3 : ℤ) + 2 = -1 by norm_num, show (-3 : ℤ) + 1 = -2 by norm_num, h1, h2] at h
    linear_combination -h
  exact ⟨h1, h2, h3⟩

/-- **Notebook lines 1972–1973.** "We can easily say that `F^a_{−n} = (−1)^{n−1} F^a_n`."

No proof is given. Volume 1 §7.3 proves the general rule `F_{−n} = (−1)^{n−1} F_n / bⁿ` (`GFz_neg`).

*Faithfulness: STATEMENT ONLY (the proof is Volume 1's).* -/
theorem AFz_neg (n : ℤ) : AFz a (-n) = (-1) ^ (n - 1) * AFz a n := by
  have h := GFz_neg a (one_ne_zero : (1 : K) ≠ 0) n
  rw [one_zpow, div_one] at h
  exact h

end Field

/-! ## The limit `G` (lines 1975–1988) -/

/-- **Notebook line 1975.** `G_a = (a + √(a² + 4))/2`. -/
noncomputable def Ga (a : ℝ) : ℝ := G a 1

theorem Ga_eq (a : ℝ) : Ga a = (a + Real.sqrt (a ^ 2 + 4)) / 2 := by
  rw [Ga, G, mul_one]

/-- **Notebook lines 1979–1987, the "Proof".** "When n → ∞, `F_n/F_{n−1}` → `F_{n+1}/F_n`. Let
`F_{n+1}/F_n = x` ∴ `x = a + 1/x` ⇒ `x² − ax − 1 = 0`": **if** the ratio of consecutive terms tends to a
limit `x`, then `x ≠ 0`, `a + 1/x = x` and `x² − ax − 1 = 0`. Volume 1 §7.2 (`limit_is_root`).

*Faithfulness: FAITHFUL, DETAIL ADDED (the terms must be non-zero from some point on; `x ≠ 0`). That the
limit exists is assumed, here as in the notebook.* -/
theorem limit_is_root {a x : ℝ} (hF : ∀ᶠ n in atTop, AF a n ≠ 0)
    (h : Tendsto (fun n : ℕ => AF a (n + 1) / AF a n) atTop (𝓝 x)) :
    x ≠ 0 ∧ a + 1 / x = x ∧ x ^ 2 - a * x - 1 = 0 :=
  Ch7.limit_is_root (one_ne_zero : (1 : ℝ) ≠ 0) hF h

/-- **Notebook line 1975.** "Here `G_a = Lt_{k→∞} F_k/F_{k−1} = (a + √(a² + 4))/2`."

True for `a > 0` (in particular for a whole-number generator `a ≥ 1`). The notebook's argument finds the
two roots of `x² − ax − 1 = 0` and takes the `+` sign without comment; it does not show that the limit
exists. For `a < 0` the limit is the other root (`limit_for_negative_generator`).

*Faithfulness: CORRECTED (`a > 0`), GAP FILLED (existence of the limit, from Volume 1's
`tendsto_ratio_G`, which uses Binet's formula).* -/
theorem tendsto_ratio {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => AF a (n + 1) / AF a n) atTop (𝓝 (Ga a)) :=
  tendsto_ratio_G ha (one_ne_zero : (1 : ℝ) ≠ 0) (by positivity)

/-- For the generator `a = −1` the ratio tends to `−(1 + √5)/2`, which is not `G_a = (−1 + √5)/2`.
(Volume 1, `limit_ne_G_example`.) -/
theorem limit_for_negative_generator :
    Tendsto (fun n : ℕ => AF (-1 : ℝ) (n + 1) / AF (-1 : ℝ) n) atTop (𝓝 (-Ch6.GR))
      ∧ -Ch6.GR ≠ Ga (-1) :=
  limit_ne_G_example

/-- **Notebook line 1988.** "∴ `G² = aG + 1`."

*Faithfulness: FAITHFUL.* -/
theorem Ga_sq (a : ℝ) : Ga a ^ 2 = a * Ga a + 1 := G_sq (by positivity)

theorem Ga_ne_zero (a : ℝ) : Ga a ≠ 0 := root_ne_zero (one_ne_zero : (1 : ℝ) ≠ 0) (Ga_sq a)

/-! ## `G^k = F_k G + F_{k−1}` (lines 1989–2009) -/

/-- **Notebook lines 1991–1994.** "We know, `G¹ = F_1 G + F_0` (∵ `F_1 = 1`, `F_0 = 0`) and
`G² = aG + 1 = F_2 G + F_1` (∵ `F_2 = a`, `F_1 = 1`) ∴ For k = 1, 2, it is true."

*Faithfulness: FAITHFUL.* -/
theorem power_rule_base (a : ℝ) :
    Ga a ^ (1 : ℤ) = AFz a 1 * Ga a + AFz a 0 ∧ Ga a ^ (2 : ℤ) = AFz a 2 * Ga a + AFz a 1 := by
  have h2 : AFz a 2 = a := by
    have h := (AF_two_three a).1
    exact h
  have h1 : AFz a 1 = 1 := rfl
  have h0 : AFz a 0 = 0 := rfl
  refine ⟨?_, ?_⟩
  · rw [h1, h0]; simp
  · rw [h2, h1, zpow_ofNat, Ga_sq]

/-- **Notebook lines 1995–2001.** "Let's assume for k = m, it is true ∴ `G^m = F_m G + F_{m−1}` or
`G^{m+1} = F_m G² + F_{m−1} G = F_m (aG + 1) + F_{m−1} G = G (a F_m + F_{m−1}) + F_m = G · F_{m+1} + F_m`
∴ If P(m) is true, P(m+1) is true."

*Faithfulness: FAITHFUL (Volume 1 §7.2, 1st part, `power_rule_succ`, at `b = 1`).* -/
theorem power_rule_up (a : ℝ) (m : ℤ) (h : Ga a ^ m = AFz a m * Ga a + AFz a (m - 1)) :
    Ga a ^ (m + 1) = AFz a (m + 1) * Ga a + AFz a m := by
  have h' : Ga a ^ m = GFz a 1 m / 1 * Ga a + GFz a 1 (m - 1) := by rw [div_one]; exact h
  have h2 := power_rule_succ (one_ne_zero : (1 : ℝ) ≠ 0) (Ga_sq a) m h'
  rw [div_one, show m + 1 - 1 = m by ring] at h2
  exact h2

/-- **Notebook line 2003.** "Now, `1/G = G − a` (∵ `G² = aG + 1` ⇒ `G − a = 1/G`)."

*Faithfulness: FAITHFUL, DETAIL ADDED (`G ≠ 0`).* -/
theorem inv_Ga (a : ℝ) : 1 / Ga a = Ga a - a := by
  have h := inv_root (one_ne_zero : (1 : ℝ) ≠ 0) (Ga_sq a)
  rw [div_one] at h
  rw [one_div, h]

/-- **Notebook lines 2002–2008.** "Again `G^{m−1} = F_m + F_{m−1}/G` … `G^{m−1} = F_m + F_{m−1} (G − a)
= F_m + F_{m−1} G − F_{m−1} a = F_{m−1} G + F_{m−2}` (∵ `F_m = a F_{m−1} + F_{m−2}`) ∴ P(m−1) is true."

*Faithfulness: FAITHFUL (Volume 1 §7.2, 2nd part, `power_rule_pred`, at `b = 1`).* -/
theorem power_rule_down (a : ℝ) (m : ℤ) (h : Ga a ^ m = AFz a m * Ga a + AFz a (m - 1)) :
    Ga a ^ (m - 1) = AFz a (m - 1) * Ga a + AFz a (m - 2) := by
  have h' : Ga a ^ m = GFz a 1 m / 1 * Ga a + GFz a 1 (m - 1) := by rw [div_one]; exact h
  have h2 := power_rule_pred (one_ne_zero : (1 : ℝ) ≠ 0) (Ga_sq a) m h'
  rw [div_one, show m - 1 - 1 = m - 2 by ring] at h2
  exact h2

/-- **Notebook lines 1989–1990 and 2009.** "We can prove that `G^k = F_k G + F_{k−1}`, `k ∈ Z` …
∴ P(k) is true for all k ∈ Z."

For `a = 1` this is `φⁿ = F_n φ + F_{n−1}` (Volume 1 §6.10 (5)); in general it is the "Power rule" of
Volume 1 §7.2 at `b = 1`.

*Faithfulness: FAITHFUL (induction upwards and downwards from `k = 1`, as in the notebook; Volume 1's
`power_rule`).* -/
theorem power_rule (a : ℝ) (k : ℤ) : Ga a ^ k = AFz a k * Ga a + AFz a (k - 1) := by
  have h := power_rule_G (a := a) (b := 1) one_ne_zero (by positivity) k
  rw [div_one] at h
  exact h

/-! ## The formula for `F_n` (lines 2011–2038) -/

/-- **Notebook lines 2011–2021.** "Now, `F_n = (1/√(a²+4)) (Gⁿ + (−1)^{n+1} G^{−n})`. Proof: R.H.S
`= (1/√(a²+4)) (F_n G + F_{n−1} + (−1)^{n+1} (F_{−n} G + F_{−n−1}))
= (1/√(a²+4)) (F_n G + F_{n−1} + F_n G − F_{n+1}) = (1/√(a²+4)) (2 F_n G − (F_{n+1} − F_{n−1}))
= (1/√(a²+4)) (2 F_n G − a F_n) = F_n (2G − a)/√(a²+4) = F_n`. Hence proved."

Binet's formula for the series, by the power rule at `n` and at `−n` and the rule for negative indices: no
induction. It is the "Alternative proof" of Volume 1 §6.10 (page 79) and the "conversion formula" of
Volume 1 §7.2, here for one generator.

*Faithfulness: FAITHFUL (Volume 1's `conversion_formula_G`, which follows these lines, at `b = 1`).* -/
theorem binet_G (a : ℝ) (n : ℤ) :
    AFz a n = 1 / Real.sqrt (a ^ 2 + 4) * (Ga a ^ n + (-1) ^ (n + 1) * Ga a ^ (-n)) := by
  have h := conversion_formula_G (a := a) (b := 1) one_ne_zero (by positivity) n
  have h2 : 2 * G a 1 - a = Real.sqrt (a ^ 2 + 4) := by
    rw [two_mul_G_sub, mul_one]
  have hs : (-1 : ℝ) ^ (n - 1) = (-1) ^ (n + 1) := by
    rw [show n + 1 = n - 1 + 2 by ring, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    norm_num
  rw [h2, div_one, hs] at h
  exact h

/-- **Notebook lines 2024–2028.** "∴ `G = (a + √(a²+4))/2`, `1/G = G − a = (√(a²+4) − a)/2`
∴ `−1/G = (a − √(a²+4))/2`."

*Faithfulness: FAITHFUL.* -/
theorem inv_Ga_explicit (a : ℝ) :
    1 / Ga a = (Real.sqrt (a ^ 2 + 4) - a) / 2 ∧ -(1 / Ga a) = (a - Real.sqrt (a ^ 2 + 4)) / 2 := by
  rw [inv_Ga, Ga_eq]
  constructor <;> ring

/-- **Notebook lines 2028–2035.**
"∴ `F_n = (1/√(a²+4)) [ ((a + √(a²+4))/2)ⁿ − ((a − √(a²+4))/2)ⁿ ]`."

Binet's formula for `U_n(a, −1)`. Volume 1 §7.2 (`binet_real`).

*Faithfulness: FAITHFUL.* -/
theorem binet_explicit (a : ℝ) (n : ℤ) :
    AFz a n = 1 / Real.sqrt (a ^ 2 + 4)
      * (((a + Real.sqrt (a ^ 2 + 4)) / 2) ^ n - ((a - Real.sqrt (a ^ 2 + 4)) / 2) ^ n) := by
  have h := binet_real (a := a) (b := 1) one_ne_zero (by positivity) n
  rw [mul_one] at h
  exact h

/-- **Notebook lines 2035–2038.** "let `k = b² = a² + 4`:
`F_n = (1/b) [ ((a + b)/2)ⁿ − ((a − b)/2)ⁿ ]`." Here `d` is the notebook's `b`.

*Faithfulness: FAITHFUL, DETAIL ADDED (`b ≠ 0`).* -/
theorem binet_d {a d : ℝ} (hd : d ^ 2 = a ^ 2 + 4) (hd0 : d ≠ 0) (n : ℤ) :
    AFz a n = 1 / d * (((a + d) / 2) ^ n - ((a - d) / 2) ^ n) :=
  binet (a := a) (b := 1) one_ne_zero two_ne_zero (by rw [hd]; ring) hd0 n

/-! ## The two expansions (lines 2041–2051) -/

/-- **Notebook lines 2041–2044, equation (i).** "By simplifying separately for n = 2m and n = 2m+1 and
substituting value of b in terms of k, we get
`F_{2m} = (1/2^{2m−1}) [ ²ᵐC₁ a^{2m−1} + ²ᵐC₃ a^{2m−3} k + ²ᵐC₅ a^{2m−5} k² + … + ²ᵐC_{2m−1} a k^{m−1} ]`",
where `k = a² + 4`.

`sumIII a k m` (Volume 1) is `²ᵐC₁ a^{2m−2} + ²ᵐC₃ a^{2m−4} k + … + ²ᵐC_{2m−1} k^{m−1}`, so the bracket is
`a · sumIII a k m` (`bracket_i` below). Equation (iii) of Volume 1 §7.2 at `b = 1`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook gives the result only; the simplification (binomial
theorem; the even powers of `√k` cancel) is Volume 1's `eq_iii_all`.* -/
theorem expansion_i (a : ℝ) (m : ℕ) :
    AF a (2 * m) = a * sumIII a (a ^ 2 + 4) m / 2 ^ (2 * m - 1) := by
  have h := eq_iii_all a 1 m
  rw [mul_one, mul_one] at h
  exact h

/-- The bracket of (i), term by term as the notebook writes it. -/
theorem bracket_i {R : Type*} [CommRing R] (a k : R) (m : ℕ) :
    a * sumIII a k m
      = ∑ j ∈ Finset.range m, ((2 * m).choose (2 * j + 1) : R) * a ^ (2 * m - 1 - 2 * j) * k ^ j := by
  rw [sumIII, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j < m := Finset.mem_range.mp hj
  rw [show 2 * m - 1 - 2 * j = 2 * m - 2 - 2 * j + 1 by omega, pow_succ]
  ring

/-- **Notebook lines 2047–2051, equation (ii).**
"`F_{2m+1} = [ ²ᵐ⁺¹C₁ a^{2m} + ²ᵐ⁺¹C₃ a^{2m−2} k + … + k^m ] / 2^{2m}` where `k = a² + 4`."

`sumIV a k m` (Volume 1) is exactly this bracket. Equation (iv) of Volume 1 §7.2 at `b = 1`.

*Faithfulness: FAITHFUL, DETAIL ADDED, as for (i) (Volume 1's `eq_iv_all`).* -/
theorem expansion_ii (a : ℝ) (m : ℕ) :
    AF a (2 * m + 1) = sumIV a (a ^ 2 + 4) m / 2 ^ (2 * m) := by
  have h := eq_iv_all a 1 m
  rw [mul_one, one_mul] at h
  exact h

/-- The two expansions without division, for a generator `a` in any commutative ring (whole numbers
included): `2^{2m} F_{2m+1}` and `2^{2m+1} F_{2m+2}` are the two brackets. (Volume 1,
`two_pow_mul_GF_odd`, `two_pow_mul_GF_even`.) -/
theorem expansions_ring {R : Type*} [CommRing R] (a : R) (m : ℕ) :
    2 ^ (2 * m) * AF a (2 * m + 1) = sumIV a (a ^ 2 + 4) m
      ∧ 2 ^ (2 * m + 1) * AF a (2 * m + 2) = a * sumIII a (a ^ 2 + 4) (m + 1) := by
  have h1 := two_pow_mul_GF_odd a 1 m
  have h2 := two_pow_mul_GF_even a 1 m
  rw [mul_one, one_mul] at h1
  rw [mul_one, mul_one] at h2
  exact ⟨h1, h2⟩

/-- A check of (i) and (ii) for the generator `a = 2` (the Pell numbers `0, 1, 2, 5, 12, 29, …`), `k = 8`:
`2³ F_4 = ⁴C₁ 2³ + ⁴C₃ 2 · 8` and `2⁴ F_5 = ⁵C₁ 2⁴ + ⁵C₃ 2² · 8 + 8²`. Not in the notebook. -/
theorem expansion_examples :
    AF (2 : ℤ) 4 = 12 ∧ AF (2 : ℤ) 5 = 29
      ∧ (2 : ℤ) ^ 3 * 12 = Nat.choose 4 1 * 2 ^ 3 + Nat.choose 4 3 * 2 * 8
      ∧ (2 : ℤ) ^ 4 * 29 = Nat.choose 5 1 * 2 ^ 4 + Nat.choose 5 3 * 2 ^ 2 * 8 + 8 ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [AF, GF_add_two]
  · simp [AF, GF_add_two]
  · norm_num [Nat.choose]
  · norm_num [Nat.choose]

end Rediscovery.V2.AFSeries
