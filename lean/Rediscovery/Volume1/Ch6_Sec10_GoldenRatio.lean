import Rediscovery.Volume1.Ch2_Sec5_NFunction
import Rediscovery.Volume1.Ch5_Sec4_FactorialRemainders
import Rediscovery.Volume1.Ch6_Sec6_Primes

/-!
# Volume 1, Chapter 6, §6.10: "a new angle to look at Fibonacci series" (the golden ratio)

Diary: `diary/volume_1/math_research_diary.md` lines 2435–2561 (pages 75–79).

| Diary | Meaning | Lean |
|---|---|---|
| `G` | the golden ratio `(1 + √5)/2` | `GR` |
| `F_n`, `n` any integer | Fibonacci number | `Fz n` (`F n` for a whole number `n`) |
| `Gⁿ`, `n` any integer | power with an integer exponent | `GR ^ n` with `n : ℤ` |
| `(−1)ⁿ`, `n` an integer | sign | `minusOnePow n` |
| `ⁿC_r` | binomial coefficient | `Nat.choose n r` |
| `a R_P` | remainder on division by the prime `P`; the diary divides remainders by 2 and by 4 | an element of `ZMod P` (the integers mod `P`, where 2 can be divided by when `P` is odd) |
| `⁵N_P` | the n-function of Chapter 2: the least `n > 0` with `5ⁿ` leaving remainder 1 | `nFn 5 P` (the modern multiplicative order of 5 mod `P`) |
| `a = F(b)` | `a` is a factor of `b` (not a Fibonacci number) | `a ∣ b` |

Contents: properties (1)–(5) of `G`, with `Gⁿ = F_n G + F_{n−1}` for every integer `n`; formula (6),
`F_n = (Gⁿ − (−1/G)ⁿ)/√5` (Binet's formula), proved twice; the expansions (i), (ii) of `F_n` in powers of 5;
and from them the remainders of `F_{P−1}` and `F_{P+1}` on division by a prime `P`, which decide which of the
two `P` divides (Theorem 2 of §6.6 left that open).
-/

namespace Rediscovery.V1.Ch6

/-! ## Properties (1)–(4) of `G` (pages 75–76) -/

/-- `(√5)² = 5`. -/
theorem sqrt_five_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem sqrt_five_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)

theorem GR_pos : 0 < GR := by
  have := sqrt_five_pos
  rw [GR]
  positivity

theorem GR_ne_zero : GR ≠ 0 := GR_pos.ne'

/-- **Diary lines 2440 and 2450–2452 (pages 75–76), property (1).** "1/G = G − 1." Proof: "1/G = 2/(1+√5)
= 2(√5−1)/((√5+1)(√5−1)) = 2(√5−1)/(5−1) = (√5−1)/2 = (√5+1)/2 − 1 = G − 1."

*Faithfulness: FAITHFUL. The diary's chain, one `=` at a time.* -/
theorem GR_inv : 1 / GR = GR - 1 := by
  have h5 := sqrt_five_sq
  have hpos := sqrt_five_pos
  have hne : Real.sqrt 5 - 1 ≠ 0 := by
    intro h
    have h1 : Real.sqrt 5 = 1 := by linarith
    rw [h1] at h5
    norm_num at h5
  calc 1 / GR = 2 / (1 + Real.sqrt 5) := by rw [GR, one_div_div]
    _ = 2 * (Real.sqrt 5 - 1) / ((Real.sqrt 5 + 1) * (Real.sqrt 5 - 1)) := by
        rw [add_comm 1 (Real.sqrt 5), mul_div_mul_right _ _ hne]
    _ = 2 * (Real.sqrt 5 - 1) / (5 - 1) := by
        rw [show (Real.sqrt 5 + 1) * (Real.sqrt 5 - 1) = Real.sqrt 5 ^ 2 - 1 by ring, h5]
    _ = (Real.sqrt 5 - 1) / 2 := by ring
    _ = (Real.sqrt 5 + 1) / 2 - 1 := by ring
    _ = GR - 1 := by rw [GR, add_comm]

/-- **Diary lines 2441 and 2454–2455 (pages 75–76), property (2).** "G² = G + 1." Proof: "G² = ((1+√5)/2)²
= (1 + 5 + 2√5)/4 = (6 + 2√5)/4 = (3 + √5)/2 = (√5 + 1)/2 + 1 = G + 1."

*Faithfulness: FAITHFUL. The diary's chain, one `=` at a time.* -/
theorem GR_sq : GR ^ 2 = GR + 1 := by
  have h5 := sqrt_five_sq
  calc GR ^ 2 = ((1 + Real.sqrt 5) / 2) ^ 2 := by rw [GR]
    _ = (1 + 5 + 2 * Real.sqrt 5) / 4 := by
        rw [show ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + Real.sqrt 5 ^ 2 + 2 * Real.sqrt 5) / 4 by ring, h5]
    _ = (6 + 2 * Real.sqrt 5) / 4 := by norm_num
    _ = (3 + Real.sqrt 5) / 2 := by ring
    _ = (Real.sqrt 5 + 1) / 2 + 1 := by ring
    _ = GR + 1 := by rw [GR, add_comm (Real.sqrt 5) 1]

/-! ## Property (5): `Gⁿ = F_n G + F_{n−1}` for every integer `n` (pages 75–77) -/

/-- **Diary lines 2462–2472 (page 76), the step up.** "Let P(m) is true ∴ G^m = F_m G + F_{m−1}. We shall
prove P(m+1): G^{m+1} = F_{m+1} G + F_m. L.H.S ⇒ G^{m+1} = G^m · G = G(F_m G + F_{m−1}) = F_m G² + F_{m−1} G
= F_m (G + 1) + F_{m−1} G (From (2)) = F_m + (F_m + F_{m−1}) G = F_{m+1} G + F_m = R.H.S."

*Faithfulness: FAITHFUL. The diary's chain, one `=` at a time.* -/
theorem GR_zpow_step_up {m : ℤ} (h : GR ^ m = Fz m * GR + Fz (m - 1)) :
    GR ^ (m + 1) = Fz (m + 1) * GR + Fz m := by
  have hrule : (Fz (m + 1) : ℝ) = Fz m + Fz (m - 1) := by exact_mod_cast Fz_add_one m
  calc GR ^ (m + 1) = GR ^ m * GR := zpow_add_one₀ GR_ne_zero m
    _ = GR * (Fz m * GR + Fz (m - 1)) := by rw [h]; ring
    _ = Fz m * GR ^ 2 + Fz (m - 1) * GR := by ring
    _ = Fz m * (GR + 1) + Fz (m - 1) * GR := by rw [GR_sq]
    _ = Fz m + (Fz m + Fz (m - 1)) * GR := by ring
    _ = Fz (m + 1) * GR + Fz m := by rw [hrule]; ring

/-- **Diary lines 2475–2480 (page 76), the step down.** "Now G^{m−1} = G^m / G = (G − 1)(G^m) (From (1))
= (G − 1)(F_m G + F_{m−1}) = F_m G² − F_m G + F_{m−1} G − F_{m−1} = F_m (1 + G) − F_{m−2} G − F_{m−1}
= F_{m−1} G + F_{m−2}. Thus P(m−1) is also true if P(m) is true." (From the scan. In the fifth expression the
sign before `F_{m−2} G` is written over a blot; it is read as `−`, the only sign that makes the line true.)

*Faithfulness: FAITHFUL. The diary's chain, one `=` at a time.* -/
theorem GR_zpow_step_down {m : ℤ} (h : GR ^ m = Fz m * GR + Fz (m - 1)) :
    GR ^ (m - 1) = Fz (m - 1) * GR + Fz (m - 2) := by
  have hrule : (Fz (m - 2) : ℝ) = Fz m - Fz (m - 1) := by exact_mod_cast Fz_sub_two m
  calc GR ^ (m - 1) = GR ^ m / GR := by rw [zpow_sub_one₀ GR_ne_zero, div_eq_mul_inv]
    _ = (GR - 1) * GR ^ m := by rw [← GR_inv]; ring
    _ = (GR - 1) * (Fz m * GR + Fz (m - 1)) := by rw [h]
    _ = Fz m * GR ^ 2 - Fz m * GR + Fz (m - 1) * GR - Fz (m - 1) := by ring
    _ = Fz m * (1 + GR) - Fz (m - 2) * GR - Fz (m - 1) := by rw [GR_sq, hrule]; ring
    _ = Fz (m - 1) * GR + Fz (m - 2) := by rw [hrule]; ring

/-- **Diary lines 2445, 2458–2487 (pages 75–77), property (5).** "In general, Gⁿ = F_n G + F_{n−1}, where
n ∈ Z." Known (the powers of the golden ratio; in modern terms `φⁿ = F_n φ + F_{n−1}`).

The diary's proof: P(1) and P(2) are true; P(m) gives P(m+1), "hence P(n) is true for all n ∈ N"; and P(m)
gives P(m−1), "hence P(n) is true for all n ∈ Z".

*Faithfulness: FAITHFUL. The diary's induction in both directions from `n = 1`.* -/
theorem GR_zpow (n : ℤ) : GR ^ n = Fz n * GR + Fz (n - 1) := by
  refine Int.inductionOn' (motive := fun n => GR ^ n = Fz n * GR + Fz (n - 1)) n 1 ?_ ?_ ?_
  · -- P(1): G = F_1 G + F_0
    simp
  · -- P(m) ⇒ P(m+1)
    intro k _ ih
    have h := GR_zpow_step_up ih
    rwa [show k + 1 - 1 = k by ring]
  · -- P(m) ⇒ P(m−1)
    intro k _ ih
    have h := GR_zpow_step_down ih
    rwa [show k - 1 - 1 = k - 2 by ring]

/-- **Property (5) for a whole number `n ≥ 1`:** `Gⁿ = F_n G + F_{n−1}`.

*Faithfulness: FAITHFUL. It is `GR_zpow` read in whole numbers.* -/
theorem GR_pow {n : ℕ} (hn : 1 ≤ n) : GR ^ n = F n * GR + F (n - 1) := by
  have h := GR_zpow (n : ℤ)
  rw [zpow_natCast, show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, Fz_natCast, Fz_natCast] at h
  exact_mod_cast h

/-- **Diary line 2460 (page 76).** "P(2): G² = G + 1 = F_2 G + F_1 is true." -/
theorem GR_pow_two : GR ^ 2 = F 2 * GR + F 1 := by
  rw [GR_sq, F_two, F_one]
  push_cast
  ring

/-- **Diary line 2442 (page 75), property (3).** "G³ = 2G + 1." The diary's "Proof: (1, 2, 5)" gives no
separate proof of (3) and (4); they are (5) with `n = 3` and `n = 4`.

*Faithfulness: STATEMENT ONLY. No separate proof in the diary; here it is (5) with `n = 3`
(`F_3 = 2`, `F_2 = 1`).* -/
theorem GR_pow_three : GR ^ 3 = 2 * GR + 1 := by
  have h := GR_pow (n := 3) (by norm_num)
  rw [h, show F 3 = 2 from rfl, show F (3 - 1) = 1 from rfl]
  push_cast
  ring

/-- **Diary line 2443 (page 75), property (4).** "G⁴ = 3G + 2."

*Faithfulness: STATEMENT ONLY. No separate proof in the diary; here it is (5) with `n = 4`
(`F_4 = 3`, `F_3 = 2`).* -/
theorem GR_pow_four : GR ^ 4 = 3 * GR + 2 := by
  have h := GR_pow (n := 4) (by norm_num)
  rw [h, show F 4 = 3 from rfl, show F (4 - 1) = 2 from rfl]
  push_cast
  ring

/-! ## Formula (6): `F_n = (Gⁿ − (−1/G)ⁿ)/√5` (pages 77–78) -/

/-- **Diary lines 2491–2492 (page 77).** `−1/G = (1 − √5)/2`: the two ways the diary writes the second
term of formula (6) agree. -/
theorem neg_inv_GR : -1 / GR = (1 - Real.sqrt 5) / 2 := by
  rw [neg_div, GR_inv, GR]
  ring

/-- **Diary page 78 (scan), inside the proof of (6).** "(−1/G)^{m−1} (1 − 1/G) = (−1/G)^{m−1} ((G−1)/G)
= (−1/G)^{m−1} (1/G²) (∵ G − 1 = 1/G)": that is, `1 + (−1/G) = (−1/G)²`. The number `−1/G` obeys the same
equation `x² = x + 1` as `G`.

*Faithfulness: FAITHFUL.* -/
theorem neg_inv_GR_sq : -1 / GR + 1 = (-1 / GR) ^ 2 := by
  have e : -1 / GR = -(GR - 1) := by rw [neg_div, GR_inv]
  rw [e]
  linear_combination (-1 : ℝ) * GR_sq

/-- **Diary line 2496 (page 77).** "Now P(1): F_1 = (1/√5)[(1+√5)/2 − (1−√5)/2] = 1 is true." -/
theorem binet_one : ((1 + Real.sqrt 5) / 2 - (1 - Real.sqrt 5) / 2) / Real.sqrt 5 = 1 := by
  rw [div_eq_iff sqrt_five_pos.ne']
  ring

/-- **Diary line 2498 (page 77).** "P(2): F_2 = (1/√5)[((1+√5)/2)² − ((1−√5)/2)²] =
(1/√5)((3+√5)/2 − (3−√5)/2) = 1 is also true." -/
theorem binet_two :
    (((1 + Real.sqrt 5) / 2) ^ 2 - ((1 - Real.sqrt 5) / 2) ^ 2) / Real.sqrt 5 = 1 := by
  rw [div_eq_iff sqrt_five_pos.ne']
  ring

/-- **Diary lines 2489–2517 (pages 77–78), formula (6), first proof.** "A new formula for F_n (in terms of
G). For all n ≥ 1, F_n = (1/√5)[Gⁿ − (−1/G)ⁿ]." This is **Binet's formula** (Binet 1843; known to de Moivre
and Euler a century earlier). In the library: `Real.coe_fib_eq`.

The diary's proof (from the scans of pages 77–78): P(1) and P(2) are true. "Let's assume for n ≤ m, P(n) is
true … We have F_{m+1} = F_m + F_{m−1} = (1/√5)[G^m − (−1/G)^m + G^{m−1} − (−1/G)^{m−1}]
= (1/√5)[G^{m−1}(G + 1) − (−1/G)^{m−1}(1 − 1/G)] ⇒ F_{m+1} = (1/√5)[G^{m−1} · G² − (−1/G)^{m−1}((G−1)/G)]
(∵ G + 1 = G²) = (1/√5)[G^{m+1} − (−1/G)^{m−1}(1/G²)] (∵ G − 1 = 1/G) = (1/√5)[G^{m+1} − (−1/G)^{m+1}]."

It also holds for `n = 0`.

*Faithfulness: FAITHFUL. The diary's induction on two previous cases. It is started here at `n = 0` and
`n = 1`; the diary's second starting case `n = 2` is then the first step (it is also checked directly, as
in the diary, in `binet_two`).* -/
theorem binet (n : ℕ) : (F n : ℝ) = (GR ^ n - (-1 / GR) ^ n) / Real.sqrt 5 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [pow_one, pow_one, neg_inv_GR, GR, binet_one]
    simp
  | more n ih0 ih1 =>
    have hrule : (F (n + 2) : ℝ) = F n + F (n + 1) := by exact_mod_cast F_add_two n
    calc (F (n + 2) : ℝ) = F n + F (n + 1) := hrule
      _ = (GR ^ n - (-1 / GR) ^ n) / Real.sqrt 5
            + (GR ^ (n + 1) - (-1 / GR) ^ (n + 1)) / Real.sqrt 5 := by rw [ih0, ih1]
      _ = (GR ^ n * (GR + 1) - (-1 / GR) ^ n * (-1 / GR + 1)) / Real.sqrt 5 := by
          rw [pow_succ, pow_succ]
          ring
      _ = (GR ^ n * GR ^ 2 - (-1 / GR) ^ n * (-1 / GR) ^ 2) / Real.sqrt 5 := by
          rw [← GR_sq, neg_inv_GR_sq]
      _ = (GR ^ (n + 2) - (-1 / GR) ^ (n + 2)) / Real.sqrt 5 := by rw [← pow_add, ← pow_add]

/-- **Diary line 2492 (page 77), formula (6) written out.**
"F_n = (1/√5)[((1+√5)/2)ⁿ − ((1−√5)/2)ⁿ]."

*Faithfulness: FAITHFUL.* -/
theorem binet_explicit (n : ℕ) :
    (F n : ℝ) = (((1 + Real.sqrt 5) / 2) ^ n - ((1 - Real.sqrt 5) / 2) ^ n) / Real.sqrt 5 := by
  rw [binet, neg_inv_GR, GR]

/-- **Bridge to the library.** The diary's formula (6) is the library's Binet formula
`Real.coe_fib_eq` (with `φ = G` and `ψ = −1/G`). -/
theorem binet_eq_library (n : ℕ) :
    (GR ^ n - (-1 / GR) ^ n) / Real.sqrt 5 = (Nat.fib n : ℝ) := by
  rw [← binet, F_eq_fib]

/-- **Diary lines 2553–2561 (page 79), "Alternative proof of (6)".** "R.H.S = (1/√5)[Gⁿ + (−1)^{n−1} G^{−n}]
= (1/√5)[F_n G + F_{n−1} + (−1)^{n−1}(F_{−n} G + F_{−n−1})]
= (1/√5)[F_n G + F_{n−1} + (−1)^{n−1}((−1)^{n−1} F_n G + (−1)ⁿ F_{n+1})]
= (1/√5)[F_n G + F_{n−1} + F_n G − F_{n+1}] = (1/√5)(2F_n G − F_n) = (F_n/√5)(2G − 1)
= (F_n/√5)(1 + √5 − 1) = F_n = L.H.S."

This proof uses property (5) at the negative index `−n` and the formula for `F_{−n}` of §6.5. It does not
use induction, and it proves formula (6) for every integer `n`, negative ones included (the diary states (6)
for `n ≥ 1` only).

*Faithfulness: FAITHFUL. The diary's substitutions in order; the final simplification is one step.* -/
theorem binet_int (n : ℤ) : (Fz n : ℝ) = (GR ^ n - (-1 / GR) ^ n) / Real.sqrt 5 := by
  -- (−1/G)ⁿ = (−1)ⁿ G^{−n}
  have hψ : (-1 / GR) ^ n = (minusOnePow n : ℝ) * GR ^ (-n) := by
    rw [zpow_neg, ← div_eq_mul_inv, div_zpow]
    congr 1
    exact (Int.cast_negOnePow ℝ n).symm
  -- property (5) for n and for −n
  have hn := GR_zpow n
  have hneg := GR_zpow (-n)
  -- F_{−n} = (−1)^{n−1} F_n and F_{−n−1} = (−1)ⁿ F_{n+1}   (§6.5)
  have h1 : (Fz (-n) : ℝ) = -(minusOnePow n : ℝ) * Fz n := by
    rw [Fz_neg, minusOnePow_pred]
    push_cast
    ring
  have h2 : (Fz (-n - 1) : ℝ) = (minusOnePow n : ℝ) * Fz (n + 1) := by
    rw [show -n - 1 = -(n + 1) by ring, Fz_neg, show n + 1 - 1 = n by ring]
    push_cast
    ring
  have hε : (minusOnePow n : ℝ) * (minusOnePow n : ℝ) = 1 := by
    exact_mod_cast minusOnePow_mul_self n
  have hrule : (Fz (n + 1) : ℝ) = Fz n + Fz (n - 1) := by exact_mod_cast Fz_add_one n
  -- 2G − 1 = √5
  have hG : 2 * GR - 1 = Real.sqrt 5 := by
    rw [GR]
    ring
  rw [eq_div_iff sqrt_five_pos.ne', hψ, hn, hneg, h1, h2, hrule, ← hG]
  linear_combination (-((Fz n : ℝ) * GR - Fz n - Fz (n - 1))) * hε

/-! ## The expansions (i), (ii) in powers of 5 (page 78) -/

/-- `ⁿC₁ + ⁿC₃·5 + ⁿC₅·5² + …`, the first `N` terms. A helper for the diary's expansions (i) and (ii); the
terms with `2j + 1 > n` are zero. -/
def oddSum (N n : ℕ) : ℕ := ∑ j ∈ Finset.range N, n.choose (2 * j + 1) * 5 ^ j

/-- `ⁿC₀ + ⁿC₂·5 + ⁿC₄·5² + …`, the first `N` terms. A helper. -/
def evenSum (N n : ℕ) : ℕ := ∑ j ∈ Finset.range N, n.choose (2 * j) * 5 ^ j

/-- Pascal's rule on the odd places: `ⁿ⁺¹C_{2j+1} = ⁿC_{2j} + ⁿC_{2j+1}`. -/
theorem oddSum_succ (N n : ℕ) : oddSum N (n + 1) = evenSum N n + oddSum N n := by
  unfold oddSum evenSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.choose_succ_succ]
  ring

/-- Pascal's rule on the even places: `ⁿ⁺¹C_{2j+2} = ⁿC_{2j+1} + ⁿC_{2j+2}`. -/
theorem evenSum_succ (N n : ℕ) : evenSum (N + 1) (n + 1) = evenSum (N + 1) n + 5 * oddSum N n := by
  have hL : evenSum (N + 1) (n + 1)
      = (∑ j ∈ Finset.range N, (n + 1).choose (2 * (j + 1)) * 5 ^ (j + 1))
        + (n + 1).choose (2 * 0) * 5 ^ 0 := Finset.sum_range_succ' _ _
  have hR : evenSum (N + 1) n
      = (∑ j ∈ Finset.range N, n.choose (2 * (j + 1)) * 5 ^ (j + 1)) + n.choose (2 * 0) * 5 ^ 0 :=
    Finset.sum_range_succ' _ _
  have hT : ∑ j ∈ Finset.range N, (n + 1).choose (2 * (j + 1)) * 5 ^ (j + 1)
      = (∑ j ∈ Finset.range N, n.choose (2 * (j + 1)) * 5 ^ (j + 1)) + 5 * oddSum N n := by
    rw [oddSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.choose_succ_succ]
    ring
  rw [hL, hR, hT]
  simp
  ring

/-- The two sums in terms of Fibonacci numbers, by induction on `n` (Pascal's rule):
`2(ⁿC₁ + ⁿC₃·5 + …) = 2ⁿ F_n` and `(ⁿC₁ + ⁿC₃·5 + …) + (ⁿC₀ + ⁿC₂·5 + …) = 2ⁿ F_{n+1}`.

Not in the diary, which says of the expansions (i) and (ii): "The simplification is not shown here". The
diary's route is to expand `((1+√5)/2)ⁿ` and `((1−√5)/2)ⁿ` by the binomial theorem in formula (6); the even
powers of `√5` cancel and the odd ones double. -/
theorem oddSum_evenSum (n : ℕ) :
    ∀ N, n < N → 2 * oddSum N n = 2 ^ n * F n ∧ oddSum N n + evenSum N n = 2 ^ n * F (n + 1) := by
  induction n with
  | zero =>
    intro N hN
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hO : oddSum (M + 1) 0 = 0 := by
      unfold oddSum
      exact Finset.sum_eq_zero fun j _ => by simp
    have hE : evenSum (M + 1) 0 = 1 := by
      unfold evenSum
      rw [Finset.sum_range_succ']
      have hz : ∑ j ∈ Finset.range M, Nat.choose 0 (2 * (j + 1)) * 5 ^ (j + 1) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
      rw [hz]
      simp
    rw [hO, hE]
    simp
  | succ n ih =>
    intro N hN
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    obtain ⟨a1, b1⟩ := ih (M + 1) (by omega)
    obtain ⟨a0, -⟩ := ih M (by omega)
    have hO := oddSum_succ (M + 1) n
    have hE := evenSum_succ M n
    have hrule := F_add_two n
    refine ⟨?_, ?_⟩
    · rw [hO, pow_succ]
      linarith
    · rw [hO, hE, pow_succ, show n + 1 + 1 = n + 2 from rfl, hrule]
      linarith

/-- `ⁿC₁ + ⁿC₃·5 + ⁿC₅·5² + … = 2^{n−1} F_n`, written without the subtraction. -/
theorem two_mul_oddSum {n N : ℕ} (h : n < N) : 2 * oddSum N n = 2 ^ n * F n :=
  (oddSum_evenSum n N h).1

/-- **Diary lines 2519–2521 (page 78), expansion (i).** "Now, by expanding ((1+√5)/2)ⁿ and ((1−√5)/2)ⁿ, we
get on simplification F_{2m} = [²ᵐC₁ 5^{m−1} + ²ᵐC₃ 5^{m−2} + … + ²ᵐC_{2m−1}] / 2^{2m−1}." Stated without the
division. Known (Lucas, 1876; in modern form `2^{n−1} F_n = Σ_j C(n, 2j+1) 5^j`).

The diary's sum runs from the highest power of 5 down; the coefficient of `5^{m−1−i}` is written `²ᵐC_{2i+1}`
where the binomial expansion gives `²ᵐC_{2m−2i−1}`. The two are equal.

*Faithfulness: STATEMENT ONLY. "The simplification is not shown here" (the diary's footnote). Proved here by
induction on the index with Pascal's rule (`oddSum_evenSum`), not by expanding formula (6).* -/
theorem F_even_pow5 {m : ℕ} (hm : 1 ≤ m) :
    2 ^ (2 * m - 1) * F (2 * m)
      = ∑ i ∈ Finset.range m, (2 * m).choose (2 * i + 1) * 5 ^ (m - 1 - i) := by
  have h1 : 2 * oddSum (2 * m + 1) (2 * m) = 2 ^ (2 * m) * F (2 * m) := two_mul_oddSum (by omega)
  -- only the first m terms are not zero
  have h2 : oddSum (2 * m + 1) (2 * m) = oddSum m (2 * m) := by
    unfold oddSum
    symm
    apply Finset.sum_subset
    · intro j hj
      rw [Finset.mem_range] at hj ⊢
      omega
    · intro j _ hj
      rw [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  -- the same terms in the opposite order: C(2m, 2m − k) = C(2m, k)
  have h3 : ∑ i ∈ Finset.range m, (2 * m).choose (2 * i + 1) * 5 ^ (m - 1 - i)
      = oddSum m (2 * m) := by
    rw [oddSum, ← Finset.sum_range_reflect (fun j => (2 * m).choose (2 * j + 1) * 5 ^ j) m]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [show 2 * (m - 1 - i) + 1 = 2 * m - (2 * i + 1) by omega, Nat.choose_symm (by omega)]
  have h4 : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [h3]
  rw [h2, h4] at h1
  linarith

/-- **Diary lines 2523–2524 (page 78), expansion (ii).** "and F_{2m+1} = [5^m + ²ᵐ⁺¹C₂ 5^{m−1} + … +
²ᵐ⁺¹C_{2m}] / 2^{2m}." Stated without the division. Known (Lucas, 1876).

*Faithfulness: STATEMENT ONLY. As for (i).* -/
theorem F_odd_pow5 (m : ℕ) :
    2 ^ (2 * m) * F (2 * m + 1)
      = ∑ i ∈ Finset.range (m + 1), (2 * m + 1).choose (2 * i) * 5 ^ (m - i) := by
  have h1 : 2 * oddSum (2 * m + 2) (2 * m + 1) = 2 ^ (2 * m + 1) * F (2 * m + 1) :=
    two_mul_oddSum (by omega)
  have h2 : oddSum (2 * m + 2) (2 * m + 1) = oddSum (m + 1) (2 * m + 1) := by
    unfold oddSum
    symm
    apply Finset.sum_subset
    · intro j hj
      rw [Finset.mem_range] at hj ⊢
      omega
    · intro j _ hj
      rw [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  -- the same terms in the opposite order: C(2m+1, 2m+1 − k) = C(2m+1, k)
  have h3 : ∑ i ∈ Finset.range (m + 1), (2 * m + 1).choose (2 * i) * 5 ^ (m - i)
      = oddSum (m + 1) (2 * m + 1) := by
    rw [oddSum, ← Finset.sum_range_reflect (fun j => (2 * m + 1).choose (2 * j + 1) * 5 ^ j) (m + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [show m + 1 - 1 - i = m - i by omega,
      show 2 * (m - i) + 1 = 2 * m + 1 - 2 * i by omega, Nat.choose_symm (by omega)]
  rw [h3]
  rw [h2, pow_succ] at h1
  linarith

/-- The expansions checked on small cases: `2³ F_4 = ⁴C₁·5 + ⁴C₃` (`24 = 20 + 4`) and
`2⁴ F_5 = 5² + ⁵C₂·5 + ⁵C₄` (`80 = 25 + 50 + 5`). Not in the diary. -/
theorem pow5_examples :
    2 ^ 3 * F 4 = Nat.choose 4 1 * 5 + Nat.choose 4 3
      ∧ 2 ^ 4 * F 5 = 5 ^ 2 + Nat.choose 5 2 * 5 + Nat.choose 5 4 := by
  simp only [F_eq_fib]
  decide

/-! ## Special cases: the remainders of `F_{P−1}` and `F_{P+1}` (pages 78–79) -/

/-- Theorem 1 of Chapter 2 (Fermat's little theorem), as a remainder: `m^{P−1}` leaves remainder 1. -/
theorem pow_pred_mod {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) : m ^ (P - 1) % P = 1 := by
  have m_pos : 0 < m := Nat.pos_of_ne_zero (fun h0 => hm (h0 ▸ dvd_zero P))
  have h := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ m_pos)).mpr (Ch2.theorem_1 hP hm)
  rw [Nat.ModEq, Nat.mod_eq_of_lt hP.one_lt] at h
  exact h.symm

/-- `2^{P−1}` leaves remainder 1 on division by an odd prime `P` (Theorem 1 of Chapter 2 with `m = 2`). The
diary uses this silently when it replaces the divisor `2^{P−1}/2` by `1/2` (page 78). -/
theorem two_pow_pred_zmod {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) : (2 : ZMod P) ^ (P - 1) = 1 := by
  have hnd : ¬ P ∣ 2 := fun h => hodd ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).mp h)
  have h := (Ch2.zmod_pow_eq_one_iff hP 2 (P - 1)).mpr (pow_pred_mod hP hnd)
  exact_mod_cast h

/-- `5^{P−1}` leaves remainder 1 on division by a prime `P ≠ 5` (Theorem 1 of Chapter 2 with `m = 5`). -/
theorem five_pow_pred_zmod {P : ℕ} (hP : P.Prime) (h5 : P ≠ 5) : (5 : ZMod P) ^ (P - 1) = 1 := by
  have hnd : ¬ P ∣ 5 := fun h => h5 ((Nat.prime_dvd_prime_iff_eq hP (by norm_num)).mp h)
  have h := (Ch2.zmod_pow_eq_one_iff hP 5 (P - 1)).mpr (pow_pred_mod hP hnd)
  exact_mod_cast h

/-- **Diary lines 2527–2536 (page 78), the special case.** "F_{P−1} = [ᴾ⁻¹C₁ 5^{(P−3)/2} + ᴾ⁻¹C₃ 5^{(P−5)/2} +
… + ᴾ⁻¹C_{P−2}] / 2^{P−2}. Now, we know ᴾ⁻¹C_a R_P = (−1)ᵃ, when P ∈ Prime. ∴ F_{P−1} R_P = (−1)[5^{(P−3)/2} +
5^{(P−5)/2} + … + 1] / (2^{P−1}/2) = −2 (5^{(P−1)/2} − 1)/(5 − 1) = −{(5^{(P−1)/2} − 1)/2}." Here with the 2
multiplied across: `2 F_{P−1}` leaves the remainder of `−(5^{(P−1)/2} − 1)`, for an odd prime `P`.

The steps: expansion (i) with `2m = P − 1`; every coefficient `ᴾ⁻¹C_a` with `a` odd leaves `−1` (Chapter 5,
page 46: `Ch5.choose_pred`); the sum of the G.P.; and `2^{P−1}` leaves 1 (Theorem 1 of Chapter 2), which
turns the divisor `2^{P−1}/2` into `1/2`. The diary does not name the last step.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's computation, in the integers mod `P`; the detail added is
`2^{P−1} R_P = 1`. (Expansion (i) itself is not proved in the diary; see `F_even_pow5`.)* -/
theorem two_mul_F_pred_prime {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) :
    (2 : ZMod P) * (F (P - 1) : ZMod P) = -((5 : ZMod P) ^ ((P - 1) / 2) - 1) := by
  obtain ⟨s, hs⟩ := hP.odd_of_ne_two hodd
  have hs1 : 1 ≤ s := by
    have := hP.two_le
    omega
  have e1 : P - 1 = 2 * s := by omega
  have e2 : (P - 1) / 2 = s := by omega
  -- expansion (i) with 2m = P − 1, read in the integers mod P
  have hi := F_even_pow5 hs1
  have hcast : (2 : ZMod P) ^ (2 * s - 1) * (F (2 * s) : ZMod P)
      = ∑ i ∈ Finset.range s, (((2 * s).choose (2 * i + 1) : ℕ) : ZMod P) * (5 : ZMod P) ^ (s - 1 - i) := by
    have h := congrArg (fun x : ℕ => (x : ZMod P)) hi
    simpa using h
  -- "we know ᴾ⁻¹C_a R_P = (−1)ᵃ": every coefficient leaves −1
  have hcoef : ∀ i ∈ Finset.range s,
      (((2 * s).choose (2 * i + 1) : ℕ) : ZMod P) * (5 : ZMod P) ^ (s - 1 - i)
        = -(5 : ZMod P) ^ (s - 1 - i) := by
    intro i hi'
    have hi2 : i < s := Finset.mem_range.mp hi'
    have hc := Ch5.choose_pred hP (a := 2 * i + 1) (by omega)
    rw [e1] at hc
    rw [hc, Odd.neg_one_pow ⟨i, rfl⟩]
    ring
  -- the same powers of 5 in increasing order
  have hrefl : ∑ i ∈ Finset.range s, (5 : ZMod P) ^ (s - 1 - i)
      = ∑ j ∈ Finset.range s, (5 : ZMod P) ^ j :=
    Finset.sum_range_reflect (fun j => (5 : ZMod P) ^ j) s
  rw [Finset.sum_congr rfl hcoef, Finset.sum_neg_distrib, hrefl] at hcast
  -- "(Sum of GP series)": (5 − 1)(1 + 5 + … + 5^{s−1}) = 5^s − 1
  have hgp := mul_geom_sum (5 : ZMod P) s
  -- 2^{P−1} leaves 1, and 2^{P−1} = 2 · 2^{P−2}
  have hF := two_pow_pred_zmod hP hodd
  rw [e1] at hF
  have h2 : (2 : ZMod P) ^ (2 * s) = 2 * 2 ^ (2 * s - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [e2, e1]
  linear_combination (4 : ZMod P) * hcast - hgp - (2 * (F (2 * s) : ZMod P)) * (hF - h2)

/-- `(P − 1)/2`, as a remainder on division by an odd `P`, is `−1/2`: twice it leaves `−1`. -/
theorem half_pred_mul_two {P : ℕ} (hodd : Odd P) : (((P - 1) / 2 : ℕ) : ZMod P) * 2 = -1 := by
  obtain ⟨s, rfl⟩ := hodd
  have e : (2 * s + 1 - 1) / 2 = s := by omega
  rw [e]
  have h : ((2 * s + 1 : ℕ) : ZMod (2 * s + 1)) = 0 := ZMod.natCast_self _
  push_cast at h
  linear_combination h

/-- `(P + 1)/2`, as a remainder on division by an odd `P`, is `1/2`: twice it leaves `1`. -/
theorem half_succ_mul_two {P : ℕ} (hodd : Odd P) : (((P + 1) / 2 : ℕ) : ZMod P) * 2 = 1 := by
  obtain ⟨s, rfl⟩ := hodd
  have e : (2 * s + 1 + 1) / 2 = s + 1 := by omega
  rw [e]
  have h : ((2 * s + 1 : ℕ) : ZMod (2 * s + 1)) = 0 := ZMod.natCast_self _
  push_cast at h ⊢
  linear_combination h

/-- **Diary line 2544 (page 79).** "∴ F_{P−1} R_P = ((P−1)/2)(5^{(P−1)/2} − 1)."

*Faithfulness: FAITHFUL. `−(1/2)` is written as the whole number `(P − 1)/2`.* -/
theorem F_pred_prime_rem {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) :
    (F (P - 1) : ZMod P)
      = (((P - 1) / 2 : ℕ) : ZMod P) * ((5 : ZMod P) ^ ((P - 1) / 2) - 1) := by
  have h2 := two_mul_F_pred_prime hP hodd
  have hh := half_pred_mul_two (hP.odd_of_ne_two hodd)
  linear_combination (-(((P - 1) / 2 : ℕ) : ZMod P)) * h2 + (F (P - 1) : ZMod P) * hh

/-- The coefficients `ᴾ⁺¹C_a` with `2 ≤ a ≤ P − 1` are multiples of the prime `P`
(`ᴾ⁺¹C_a = ᴾC_{a−1} + ᴾC_a`, and both are multiples of `P`). Not in the diary; it is the fact the "similarly"
of line 2546 needs, in the place of `ᴾ⁻¹C_a R_P = (−1)ᵃ`. -/
theorem choose_succ_prime_zmod {P : ℕ} (hP : P.Prime) {a : ℕ} (h2 : 2 ≤ a) (ha : a ≤ P - 1) :
    (((P + 1).choose a : ℕ) : ZMod P) = 0 := by
  have hP2 := hP.two_le
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
  rw [Nat.choose_succ_succ, Nat.cast_add,
    (ZMod.natCast_eq_zero_iff _ _).mpr (hP.dvd_choose_self (by omega) (by omega)),
    (ZMod.natCast_eq_zero_iff _ _).mpr (hP.dvd_choose_self (by omega) (by omega)), add_zero]

/-- **Diary line 2546 (page 79), "Similarly we can find …", carried out.** `2 F_{P+1}` leaves the remainder
of `5^{(P−1)/2} + 1`, for an odd prime `P`.

The same computation as for `F_{P−1}`: expansion (i) with `2m = P + 1` gives
`2^P F_{P+1} = ᴾ⁺¹C₁ 5^{(P−1)/2} + ᴾ⁺¹C₃ 5^{(P−3)/2} + … + ᴾ⁺¹C_P`. The first and the last coefficient are
`P + 1`, which leaves 1; all the others leave 0 (`choose_succ_prime_zmod`). And `2^P = 2 · 2^{P−1}` leaves 2.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary says only "similarly"; this is the computation of page 78
repeated for `P + 1`. The fact about `ᴾ⁺¹C_a` is not in the diary.* -/
theorem two_mul_F_succ_prime {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) :
    (2 : ZMod P) * (F (P + 1) : ZMod P) = (5 : ZMod P) ^ ((P - 1) / 2) + 1 := by
  obtain ⟨s, hs⟩ := hP.odd_of_ne_two hodd
  have hP2 := hP.two_le
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have e1 : P + 1 = 2 * (t + 1 + 1) := by omega
  have e2 : (P - 1) / 2 = t + 1 := by omega
  -- expansion (i) with 2m = P + 1, read in the integers mod P
  have hi := F_even_pow5 (m := t + 1 + 1) (by omega)
  rw [← e1] at hi
  have hcast : (2 : ZMod P) ^ P * (F (P + 1) : ZMod P)
      = ∑ i ∈ Finset.range (t + 1 + 1),
          (((P + 1).choose (2 * i + 1) : ℕ) : ZMod P) * (5 : ZMod P) ^ (t + 1 - i) := by
    have h := congrArg (fun x : ℕ => (x : ZMod P)) hi
    simpa using h
  -- the middle coefficients leave 0
  have hmid : ∑ i ∈ Finset.range t,
      (((P + 1).choose (2 * (i + 1) + 1) : ℕ) : ZMod P) * (5 : ZMod P) ^ (t + 1 - (i + 1)) = 0 := by
    refine Finset.sum_eq_zero fun i hi' => ?_
    have hi2 : i < t := Finset.mem_range.mp hi'
    rw [choose_succ_prime_zmod hP (by omega) (by omega), zero_mul]
  -- the first and the last coefficient are P + 1, which leaves 1
  have hfirst : (((P + 1).choose (2 * 0 + 1) : ℕ) : ZMod P) = 1 := by
    rw [show 2 * 0 + 1 = 1 from rfl, Nat.choose_one_right]
    simp
  have hlast : (((P + 1).choose (2 * (t + 1) + 1) : ℕ) : ZMod P) = 1 := by
    rw [show 2 * (t + 1) + 1 = P by omega, Nat.choose_succ_self_right]
    simp
  rw [Finset.sum_range_succ, Finset.sum_range_succ', hmid, hfirst, hlast] at hcast
  -- 2^P = 2 · 2^{P−1}, and 2^{P−1} leaves 1
  have hF := two_pow_pred_zmod hP hodd
  have h2 : (2 : ZMod P) ^ P = 2 * 2 ^ (P - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [h2, hF, show t + 1 - 0 = t + 1 from rfl, show t + 1 - (t + 1) = 0 by omega, pow_zero] at hcast
  rw [e2]
  linear_combination hcast

/-- A check of the last result by another route: Theorem 1 of §6.6 gives `F_{P+1} R_P = 1 − F_{P−1} R_P`, and
the formula for `F_{P−1}` then gives the same remainder for `2 F_{P+1}`. Not in the diary. -/
theorem two_mul_F_succ_prime_check {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) :
    (2 : ZMod P) * (F (P + 1) : ZMod P) = (5 : ZMod P) ^ ((P - 1) / 2) + 1 := by
  have h1 := F_succ_prime_zmod hP
  have h2 := two_mul_F_pred_prime hP hodd
  linear_combination 2 * h1 - h2

/-- **Diary line 2546 (page 79).** "Similarly we can find F_{P+1} R_P = ((P+1)/2)(5^{(P−1)/2} + 1)."

*Faithfulness: FAITHFUL, DETAIL ADDED. See `two_mul_F_succ_prime`; then `1/2` is written as the whole number
`(P + 1)/2`.* -/
theorem F_succ_prime_rem {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) :
    (F (P + 1) : ZMod P)
      = (((P + 1) / 2 : ℕ) : ZMod P) * ((5 : ZMod P) ^ ((P - 1) / 2) + 1) := by
  have h2 := two_mul_F_succ_prime hP hodd
  have hh := half_succ_mul_two (hP.odd_of_ne_two hodd)
  linear_combination (((P + 1) / 2 : ℕ) : ZMod P) * h2 - (F (P + 1) : ZMod P) * hh

/-! ## The condition for `P = F(F_{P−1})` or `P = F(F_{P+1})` (page 79) -/

/-- `5^{(P−1)/2}` leaves remainder 1 exactly when the n-function `⁵N_P` is a factor of `(P − 1)/2`. (§2.5:
`mᵉ` leaves remainder 1 exactly when `ᵐN_P = F(e)`.) -/
theorem five_pow_half_eq_one_iff {P : ℕ} (hP : P.Prime) (h5 : P ≠ 5) :
    (5 : ZMod P) ^ ((P - 1) / 2) = 1 ↔ nFn 5 P ∣ (P - 1) / 2 := by
  have hnd : ¬ P ∣ 5 := fun h => h5 ((Nat.prime_dvd_prime_iff_eq hP (by norm_num)).mp h)
  have hz := Ch2.zmod_pow_eq_one_iff hP 5 ((P - 1) / 2)
  rw [Nat.cast_ofNat] at hz
  rw [hz]
  exact ⟨Ch2.nFn_dvd_of_pow_mod_eq_one hP hnd, Ch2.pow_mod_eq_one_of_nFn_dvd hP hnd⟩

/-- 2 is not a multiple of an odd prime. -/
theorem two_ne_zero_zmod {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) : (2 : ZMod P) ≠ 0 := by
  intro h
  have hd : P ∣ 2 := (ZMod.natCast_eq_zero_iff 2 P).mp (by exact_mod_cast h)
  exact hodd ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).mp hd)

/-- **Diary lines 2547–2548 (page 79) and item (8) of the Recapitulation (lines 2631–2632).** "Thus it is
clear that if ⁵N_P = F((P−1)/2), then P = F(F_{P−1})", and its converse: an odd prime `P ≠ 5` is a factor of
`F_{P−1}` exactly when the n-function `⁵N_P` is a factor of `(P − 1)/2`.

In modern terms: `⁵N_P ∣ (P−1)/2` says `5^{(P−1)/2} ≡ 1 (mod P)`, which by Euler's criterion says that 5 is a
quadratic residue mod `P`. So this is the law of apparition `P ∣ F_{P − (5/P)}` (Lagrange, Gauss, Lucas), with
the Legendre symbol `(5/P)` read off the order of 5.

*Faithfulness: FAITHFUL. Read off the formula `2 F_{P−1} R_P = −(5^{(P−1)/2} − 1)`.* -/
theorem prime_dvd_F_pred_iff {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) (h5 : P ≠ 5) :
    P ∣ F (P - 1) ↔ nFn 5 P ∣ (P - 1) / 2 := by
  have := Fact.mk hP
  have h2 := two_mul_F_pred_prime hP hodd
  rw [← five_pow_half_eq_one_iff hP h5, ← ZMod.natCast_eq_zero_iff]
  constructor
  · intro h0
    rw [h0, mul_zero] at h2
    linear_combination h2
  · intro hX
    rw [hX, sub_self, neg_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left (two_ne_zero_zmod hP hodd)

/-- **Diary line 2550 (page 79) and item (8) of the Recapitulation (line 2633).** "… else,
P = F(F_{P+1})", and its converse: an odd prime `P ≠ 5` is a factor of `F_{P+1}` exactly when `⁵N_P` is not a
factor of `(P − 1)/2`.

"It is clear" needs one more fact: when `5^{(P−1)/2}` does not leave remainder 1 it leaves `−1`. That is so
because its square is `5^{P−1}`, which leaves 1 (Theorem 1 of Chapter 2), and `P` is prime. (In modern
terms, Euler's criterion.)

*Faithfulness: FAITHFUL, DETAIL ADDED. Read off the formula `2 F_{P+1} R_P = 5^{(P−1)/2} + 1`; the detail
added is that `5^{(P−1)/2} R_P` is `1` or `−1`.* -/
theorem prime_dvd_F_succ_iff {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) (h5 : P ≠ 5) :
    P ∣ F (P + 1) ↔ ¬ nFn 5 P ∣ (P - 1) / 2 := by
  have := Fact.mk hP
  have h2 := two_mul_F_succ_prime hP hodd
  have htwo := two_ne_zero_zmod hP hodd
  -- (5^{(P−1)/2})² = 5^{P−1}, which leaves 1
  have hsq : ((5 : ZMod P) ^ ((P - 1) / 2)) ^ 2 = 1 := by
    obtain ⟨s, hs⟩ := hP.odd_of_ne_two hodd
    rw [← pow_mul, show (P - 1) / 2 * 2 = P - 1 by omega]
    exact five_pow_pred_zmod hP h5
  rw [← five_pow_half_eq_one_iff hP h5, ← ZMod.natCast_eq_zero_iff]
  constructor
  · -- F_{P+1} leaves 0, so 5^{(P−1)/2} leaves −1, which is not 1
    intro h0 hX
    rw [h0, mul_zero, hX] at h2
    apply htwo
    linear_combination -h2
  · -- 5^{(P−1)/2} does not leave 1, so it leaves −1, so 2 F_{P+1} leaves 0
    intro hX
    have hprod : ((5 : ZMod P) ^ ((P - 1) / 2) - 1) * ((5 : ZMod P) ^ ((P - 1) / 2) + 1) = 0 := by
      linear_combination hsq
    have hneg : (5 : ZMod P) ^ ((P - 1) / 2) + 1 = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (fun h => hX (by linear_combination h))
    rw [hneg] at h2
    exact (mul_eq_zero.mp h2).resolve_left htwo

/-- **Diary lines 2547–2551 (page 79), as the diary says it.** "Thus it is clear that if
⁵N_P = F((P−1)/2), then P = F(F_{P−1}), else, P = F(F_{P+1}). Thus, we get a condition for P to be a factor
of F_{P−1} or F_{P+1}."

*Faithfulness: FAITHFUL, DETAIL ADDED. See `prime_dvd_F_succ_iff`.* -/
theorem prime_dvd_F_pred_or_succ {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) (h5 : P ≠ 5) :
    (nFn 5 P ∣ (P - 1) / 2 → P ∣ F (P - 1)) ∧ (¬ nFn 5 P ∣ (P - 1) / 2 → P ∣ F (P + 1)) :=
  ⟨(prime_dvd_F_pred_iff hP hodd h5).mpr, (prime_dvd_F_succ_iff hP hodd h5).mpr⟩

/-- The condition on two examples. `P = 11`: `5⁵ = 3125 = 11·284 + 1`, and `11 = F(F_10)` (`F_10 = 55`).
`P = 7`: `5³ = 125 = 7·17 + 6`, and `7 = F(F_8)` (`F_8 = 21`). A numerical check, not in the diary. -/
theorem condition_examples :
    5 ^ ((11 - 1) / 2) % 11 = 1 ∧ 11 ∣ F (11 - 1) ∧ 5 ^ ((7 - 1) / 2) % 7 = 6 ∧ 7 ∣ F (7 + 1) := by
  simp only [F_eq_fib]
  norm_num

end Rediscovery.V1.Ch6
