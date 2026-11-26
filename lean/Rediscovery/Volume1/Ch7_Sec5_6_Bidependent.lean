import Rediscovery.Volume1.Ch7_Sec4_Analysis

/-!
# Volume 1, Chapter 7, the last pages: bidependent series with any seeds, their sum, and modified series

Diary: `diary/volume_1/math_research_diary.md` lines 3231–3404 (pages 101–106, the end of the volume).

**Section numbers.**

| Diary | Meaning | Lean |
|---|---|---|
| "bidependent (B.D.) series" | a series in which each term is `a` times the term before plus `b` times the term before that | any series with the rule `T_n = a T_{n−1} + b T_{n−2}`; with seeds `c`, `d`: `BD a b c d` |
| `a`, `b` | the "first generator" and "second generator" | `a b` |
| "standard B.D. series", `F_n` | the series with `F_0 = 0`, `F_1 = b` (§7.1) | `GF a b n`, `GFz a b n`; `BD a b 0 b` (`BD_standard`) |
| `F_n / b` | | `GU a b n` (no division), or `GFz a b n / b` |
| `G_n`, `T_n` (pages 101–102) | the B.D. series with `F_0 = c`, `F_1 = d` | `BD a b c d n` |
| `G` | `(a + √(a² + 4b))/2`; in the proofs, any root of `x² = a x + b` | `G a b`; `g` with `hG : g ^ 2 = a * g + b` |
| `S` | `F_1 + F_2 + … + F_n` | `∑ r ∈ Finset.range n, GF a b (r + 1)` |
| "modified B.D. series", `T_n` (pages 103–106) | `T_n = a T_{n−1} + b T_{n−2} + p`, or `+ f(n)` | `MBD a b f c d n`; constant `p` is `f = fun _ => p` |
| `R_n` | the part of `T_n` that comes from `p` or `f`: the modified series with seeds `0`, `0` | `MBD a b f 0 0 n` |
| "unidependent (U.D.) series" | each term depends on the one before and a constant: `T_n = a T_{n−1} + p` | the case `b = 0` |

**In modern terms.** A bidependent series is a sequence that obeys a linear recurrence of order 2 with
constant coefficients (`BD_isSolution` is the bridge to the library's `LinearRecurrence`). The Note on page
101 writes the solution with initial values `c`, `d` as a combination of two shifted copies of the
fundamental solution `U_n`. §7.4.3 and §7.4.4 solve the non-homogeneous recurrence: the particular solution
with zero initial values is the convolution `R_n = Σ f(r) U_{n+1−r}` (the discrete form of what is called
Duhamel's principle, or the method of the Green's function / impulse response).

**Where the numbers live.** The definitions and the formulas without `G` need no division when `F_n/b` is
read as `GU a b n`; they are stated for any commutative ring. Then `b = 0` is allowed, and the "limits" of
the Remark on page 106 are plain values (`GU_b_zero`). The formulas with `G` are stated for any root `g`
of `x² = a x + b` in a field, as in `Ch7_Sec2_G`.
-/

open Filter Topology

namespace Rediscovery.V1.Ch7

/-! ## The Note on page 101: a bidependent series with any two seeds -/

/-- **Diary lines 3231–3236 (page 101).** "Till now, we've been studying properties of bidependent series
which has F_0 = 0 and F_1 = b. This is the standard B.D. series. If in a series, we've F_0 = c and F_1 = d,
a and b being the first and second generators respectively, then if G_n is the nth term of the series …":
the bidependent series with seeds `c`, `d`.

The modern name: the solution of the linear recurrence `u_{n+2} = a u_{n+1} + b u_n` with initial values
`c`, `d`. -/
def BD {R : Type*} [Semiring R] (a b c d : R) : ℕ → R
  | 0 => c
  | 1 => d
  | (n + 2) => a * BD a b c d (n + 1) + b * BD a b c d n

section Semiring

variable {R : Type*} [Semiring R] (a b c d : R)

@[simp] theorem BD_zero : BD a b c d 0 = c := rfl
@[simp] theorem BD_one : BD a b c d 1 = d := rfl
theorem BD_add_two (n : ℕ) : BD a b c d (n + 2) = a * BD a b c d (n + 1) + b * BD a b c d n := rfl

/-- **Diary line 3233 (page 101):** "This is the standard B.D. series": with seeds `0`, `b` the series is
the `F_n` of §7.1. -/
theorem BD_standard (n : ℕ) : BD a b 0 b n = GF a b n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h0 h1 => rw [BD_add_two, GF_add_two, h0, h1]

/-- With seeds `0`, `1` the series is `F_n / b` (`GU`). -/
theorem BD_zero_one (n : ℕ) : BD a b 0 1 n = GU a b n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h0 h1 => rw [BD_add_two, GU_add_two, h0, h1]

end Semiring

/-- **Bridge to the library.** A bidependent series is a solution of the linear recurrence `genRec a b`
(`u (n + 2) = b · u n + a · u (n + 1)`), in the library's sense. -/
theorem BD_isSolution {R : Type*} [CommSemiring R] (a b c d : R) :
    (genRec a b).IsSolution (BD a b c d) := by
  intro n
  show BD a b c d (n + 2) = ∑ i : Fin 2, ![b, a] i * BD a b c d (n + i)
  rw [Fin.sum_univ_two, BD_add_two]
  simp [add_comm]

/-- **The Note of page 101 without division:** for `n ≥ 1`, `G_n = F_{n−1} c + (F_n/b) d`, here with `n + 1`
for `n` and `GU` for `F_n/b`. In any commutative ring; `b = 0` is allowed. -/
theorem BD_succ {R : Type*} [CommSemiring R] (a b c d : R) (n : ℕ) :
    BD a b c d (n + 1) = GF a b n * c + GU a b (n + 1) * d := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [BD_add_two]; ring
  | more n h0 h1 =>
    show BD a b c d (n + 1 + 2) = GF a b (n + 2) * c + GU a b (n + 1 + 2) * d
    rw [BD_add_two, h0, h1, GF_add_two, GU_add_two a b (n + 1)]
    ring

section Field

variable {K : Type*} [Field K] (a : K) {b : K}

/-- **Diary lines 3239–3253 (page 101), the Note.** "G_n = F_{n−1} c + (F_n/b) d. Proof: For n = 0, we've G_0
= c = F_{−1} c + F_0 d (∵ F_{−1} = 1). For n = 1, G_1 = d = F_0 c + (F_1/b) d (∵ F_0 = 0, F_1 = b). ∴ P(0) &
P(1) is true. Let P(m) be true, i.e. G_m = F_{m−1} c + (F_m/b) d and P(m−1) be true i.e. G_{m−1} = F_{m−2} c +
(F_{m−1}/b) d. ∴ G_{m+1} = a G_m + b G_{m−1} = a F_{m−1} c + a (F_m/b) d + b F_{m−2} c + F_{m−1} d = c (a
F_{m−1} + b F_{m−2}) + (d/b)(a F_m + b F_{m−1}) = F_m c + (F_{m+1}/b) d. ∴ P(m+1) is also true. ∴ By principle
of MI, P(n) is true for all n ∈ N."

In modern terms: the general solution of the recurrence is `c · b U_{n−1} + d · U_n`.

*Faithfulness: FAITHFUL. The diary's induction, two steps at a time.* -/
theorem BD_eq (hb : b ≠ 0) (c d : K) (n : ℕ) :
    BD a b c d n = GFz a b ((n : ℤ) - 1) * c + GFz a b n / b * d := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [hb]
  | more n h0 h1 =>
    have e1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
    have e2 : ((n + 2 : ℕ) : ℤ) - 1 = (n : ℤ) + 1 := by push_cast; ring
    have e3 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    have e4 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
    -- G_{m+1} = a G_m + b G_{m−1}, then the rule for F twice
    rw [BD_add_two, h0, h1, e1, e2, e3, e4, GFz_add_two a hb n, GFz_add_one a hb n]
    field_simp
    ring

/-- **Diary line 3365–3366 (page 105), Remark 2), for the Note of page 101.** "All the eqⁿs till now are
also valid when term no. is a negative integer": a series on all the integers that obeys the rule
`T_{n+2} = a T_{n+1} + b T_n` everywhere is `T_n = F_{n−1} T_0 + (F_n/b) T_1` for every integer `n`.

*Faithfulness: STATEMENT ONLY. The diary gives no reason. Proved from the fact that a series on the
integers is fixed by the rule and two neighbouring terms (`eq_GFz_of_rule`).* -/
theorem BD_int (hb : b ≠ 0) {T : ℤ → K} (rule : ∀ n : ℤ, T (n + 2) = a * T (n + 1) + b * T n)
    (n : ℤ) : T n = GFz a b (n - 1) * T 0 + GFz a b n / b * T 1 := by
  have key := eq_GFz_of_rule a hb
    (f := fun n => T n - (GFz a b (n - 1) * T 0 + GFz a b n / b * T 1) + GFz a b n) ?_ ?_ ?_ n
  · linear_combination key
  · simp
  · simp [hb]
  · intro n
    rw [rule n, GFz_add_two a hb n, show n + 2 - 1 = n + 1 by ring, show n + 1 - 1 = n by ring,
      GFz_add_one a hb n]
    field_simp
    ring

end Field

/-! ## Equation (xxiv): the general term in terms of `G` (page 102) -/

section Root

variable {K : Type*} [Field K] {a b g : K}

/-- **Diary lines 3257–3261 (page 102), equation (xxiv).** "If T_n represents the nth term of this series and
F_n and F_{n−1} are represented in terms of G, a and b and simplified we'll get T_n = b/(2G−a) [G^{n−1} (c +
dG/b) + (−b/G)^{n−1} (d/G − c)] … (xxiv) where, G = (a + √(a²+4b))/2".

Stated for any root `g` of `x² = a x + b` with `2g ≠ a`; that is all the proof uses.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary gives the result of the simplification; the steps are the
Note of page 101 and the conversion formula of §7.2 for `F_{n−1}` and `F_n`. The condition `2G ≠ a`
(`a² + 4b ≠ 0`) is not in the diary.* -/
theorem general_term_xxiv (hb : b ≠ 0) (hG : g ^ 2 = a * g + b) (h2 : 2 * g - a ≠ 0) (c d : K)
    (n : ℕ) :
    BD a b c d n = b / (2 * g - a)
      * (g ^ ((n : ℤ) - 1) * (c + d * g / b) + (-b / g) ^ ((n : ℤ) - 1) * (d / g - c)) := by
  have hg := root_ne_zero hb hG
  have hβ : (-b / g) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) hg
  -- Gⁿ = G^{n−1} G and (−b/G)ⁿ = (−b/G)^{n−1} (−b/G)
  have e1 : g ^ (n : ℤ) = g ^ ((n : ℤ) - 1) * g := by rw [← zpow_add_one₀ hg, sub_add_cancel]
  have e2 : (-b / g) ^ (n : ℤ) = (-b / g) ^ ((n : ℤ) - 1) * (-b / g) := by
    rw [← zpow_add_one₀ hβ, sub_add_cancel]
  rw [BD_eq a hb, conversion_formula' hb hG h2 ((n : ℤ) - 1), conversion_formula' hb hG h2 (n : ℤ),
    e1, e2]
  field_simp
  ring

/-- **Equation (xxiv) for every integer `n`** (Remark 2) of page 105: "All the eqⁿs till now are also valid
when term no. is a negative integer"): for a series on all the integers that obeys the rule everywhere,
with `T_0 = c`, `T_1 = d`.

*Faithfulness: STATEMENT ONLY, as for `BD_int`; the computation is that of `general_term_xxiv`.* -/
theorem general_term_xxiv_int (hb : b ≠ 0) (hG : g ^ 2 = a * g + b) (h2 : 2 * g - a ≠ 0) {T : ℤ → K}
    (rule : ∀ n : ℤ, T (n + 2) = a * T (n + 1) + b * T n) (n : ℤ) :
    T n = b / (2 * g - a)
      * (g ^ (n - 1) * (T 0 + T 1 * g / b) + (-b / g) ^ (n - 1) * (T 1 / g - T 0)) := by
  have hg := root_ne_zero hb hG
  have hβ : (-b / g) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) hg
  have e1 : g ^ n = g ^ (n - 1) * g := by rw [← zpow_add_one₀ hg, sub_add_cancel]
  have e2 : (-b / g) ^ n = (-b / g) ^ (n - 1) * (-b / g) := by
    rw [← zpow_add_one₀ hβ, sub_add_cancel]
  rw [BD_int a hb rule n, conversion_formula' hb hG h2 (n - 1), conversion_formula' hb hG h2 n, e1, e2]
  field_simp
  ring

/-- Equation (xxiv) for the diary's real `G = (a + √(a² + 4b))/2`, when `a² + 4b > 0`. -/
theorem general_term_xxiv_G {a b : ℝ} (hb : b ≠ 0) (hk : 0 < a ^ 2 + 4 * b) (c d : ℝ) (n : ℕ) :
    BD a b c d n = b / (2 * G a b - a)
      * (G a b ^ ((n : ℤ) - 1) * (c + d * G a b / b) + (-b / G a b) ^ ((n : ℤ) - 1) * (d / G a b - c)) :=
  general_term_xxiv hb (G_sq hk.le) (by rw [two_mul_G_sub]; exact (Real.sqrt_pos.mpr hk).ne') c d n

end Root

/-- **Diary lines 3265–3266 (page 102).** "Special case: If we take a = 0, d = c√b then we have
G = √(4b)/2 = √b".

*Faithfulness: FAITHFUL.* -/
theorem G_zero (b : ℝ) : G 0 b = Real.sqrt b := by
  unfold G
  rw [show (0 : ℝ) ^ 2 + 4 * b = 2 ^ 2 * b by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]
  ring

/-- **Diary lines 3265–3273 (page 102), the special case.** "If we take a = 0, d = c√b … Putting values of
G, a and d in eqⁿ (xxiv), and simplifying we shall get T_n = c(√b)ⁿ. Hence T_0, T_1, …, T_n constitute a
Geometric series, first term being c and common ratio √b. Thus geometric progression is a special case of
bidependent series." For `b > 0`.

*Faithfulness: FAITHFUL. Equation (xxiv) with `G = √b`: the second bracket is `d/G − c = 0` and the first is
`c + dG/b = 2c`.* -/
theorem gp_special_case {b : ℝ} (hb : 0 < b) (c : ℝ) (n : ℕ) :
    BD 0 b c (c * Real.sqrt b) n = c * Real.sqrt b ^ n := by
  have hs : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  have hs0 : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have h := general_term_xxiv (a := 0) hb.ne' (g := Real.sqrt b) (by rw [hs]; ring)
    (by simpa using hs0) c (c * Real.sqrt b) n
  -- d/G − c = 0 and c + dG/b = 2c
  have e1 : c * Real.sqrt b / Real.sqrt b - c = 0 := by field_simp; ring
  have e2 : c + c * Real.sqrt b * Real.sqrt b / b = 2 * c := by
    rw [mul_assoc, ← sq, hs]
    field_simp
    ring
  have e3 : Real.sqrt b ^ n = Real.sqrt b ^ ((n : ℤ) - 1) * Real.sqrt b := by
    rw [← zpow_add_one₀ hs0, sub_add_cancel, zpow_natCast]
  -- b/(2√b) = √b/2
  have e4 : b / (2 * Real.sqrt b) = Real.sqrt b / 2 := by
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hs0) two_ne_zero]
    linear_combination (-2 : ℝ) * hs
  rw [h, e1, e2, mul_zero, add_zero, e3, sub_zero, e4]
  ring

/-- The same special case in any commutative ring, for any `s` with `s² = b`, with no condition on `b`: the
series with `a = 0` and seeds `c`, `cs` is the geometric progression `c sⁿ`. Directly from the rule. -/
theorem BD_geometric {R : Type*} [CommSemiring R] {b s : R} (hs : s ^ 2 = b) (c : R) (n : ℕ) :
    BD 0 b c (c * s) n = c * s ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h0 h1 =>
    rw [BD_add_two, h0, ← hs]
    ring

/-! ## §7.4.2: the sum of a bidependent series to `n` terms (pages 102–103) -/

section Sum

variable {K : Type*} [Field K] {a b g : K}

/-- `G ≠ 1` when `a + b ≠ 1` (`1` is a root of `x² = a x + b` exactly when `a + b = 1`). The diary's formula
(xxv) divides by `G − 1`. -/
theorem root_ne_one (hab : a + b ≠ 1) (hG : g ^ 2 = a * g + b) : g ≠ 1 := by
  rintro rfl
  apply hab
  linear_combination -hG

/-- `−b/G ≠ 1` when `a + b ≠ 1` (`−b/G = a − G` is the other root). The diary's formula (xxv) divides by
`b/G + 1`. -/
theorem neg_b_div_root_ne_one (hb : b ≠ 0) (hab : a + b ≠ 1) (hG : g ^ 2 = a * g + b) :
    -b / g ≠ 1 := by
  have hg := root_ne_zero hb hG
  intro h
  have hgb : g = -b := by
    field_simp at h
    linear_combination -h
  apply hab
  rw [hgb] at hG
  have h1 : b * (a + b - 1) = 0 := by linear_combination hG
  have h2 := (mul_eq_zero.mp h1).resolve_left hb
  linear_combination h2

/-- **Diary lines 3276–3280 (page 102), §7.4.2.** "Let S = F_1 + F_2 + … + F_n. Putting values of F_1, F_2,
…, F_n in terms of G we'll get S = b/(2G−a) [(G⁰ + G + G² + … + Gⁿ) − ((−b/G)⁰ + … + (−b/G)ⁿ)]
= b/(2G−a) [(G^{n+1} − 1)/(G − 1) − ((−b/G)^{n+1} − 1)/(−b/G − 1)]".

The formula divides by `G − 1` and by `−b/G − 1`, so it needs `G ≠ 1` and `−b/G ≠ 1` (together: `a + b ≠ 1`),
besides `b ≠ 0` and `2G ≠ a`. The diary does not say so.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's steps: the conversion formula for each term (the terms
for `r = 0` cancel, `F_0 = 0`), then the sum of two G.P.s. The detail added is the conditions.* -/
theorem sum_xxv_first (hb : b ≠ 0) (hG : g ^ 2 = a * g + b) (h2 : 2 * g - a ≠ 0) (hg1 : g ≠ 1)
    (hβ1 : -b / g ≠ 1) (n : ℕ) :
    ∑ r ∈ Finset.range n, GF a b (r + 1)
      = b / (2 * g - a)
        * ((g ^ (n + 1) - 1) / (g - 1) - ((-b / g) ^ (n + 1) - 1) / (-b / g - 1)) := by
  -- F_r = b/(2G−a) (G^r − (−b/G)^r)
  have hF : ∀ r : ℕ, GF a b r = b / (2 * g - a) * (g ^ r - (-b / g) ^ r) := by
    intro r
    have h := conversion_formula' hb hG h2 (r : ℤ)
    rwa [GFz_natCast, zpow_natCast, zpow_natCast] at h
  -- F_1 + … + F_n = F_0 + F_1 + … + F_n
  have hsum : ∑ r ∈ Finset.range n, GF a b (r + 1) = ∑ r ∈ Finset.range (n + 1), GF a b r := by
    rw [Finset.sum_range_succ']
    simp
  rw [hsum, Finset.sum_congr rfl (fun r _ => hF r), ← Finset.mul_sum, Finset.sum_sub_distrib,
    geom_sum_eq hg1, geom_sum_eq hβ1]

/-- **Diary line 3286 (page 103), equation (xxv).** "or, S = b/(2G−a) [(G^{n+1} − 1)/(G − 1) +
((−b/G)^{n+1} − 1)/(b/G + 1)] … (xxv)".

*Faithfulness: FAITHFUL, DETAIL ADDED, as for `sum_xxv_first`.* -/
theorem sum_xxv (hb : b ≠ 0) (hG : g ^ 2 = a * g + b) (h2 : 2 * g - a ≠ 0) (hab : a + b ≠ 1)
    (n : ℕ) :
    ∑ r ∈ Finset.range n, GF a b (r + 1)
      = b / (2 * g - a)
        * ((g ^ (n + 1) - 1) / (g - 1) + ((-b / g) ^ (n + 1) - 1) / (b / g + 1)) := by
  rw [sum_xxv_first hb hG h2 (root_ne_one hab hG) (neg_b_div_root_ne_one hb hab hG) n,
    show -b / g - 1 = -(b / g + 1) by ring, div_neg]
  ring

end Sum

/-- Equation (xxv) for the diary's real `G`, when `a² + 4b > 0`, `b ≠ 0` and `a + b ≠ 1`. -/
theorem sum_xxv_G {a b : ℝ} (hb : b ≠ 0) (hk : 0 < a ^ 2 + 4 * b) (hab : a + b ≠ 1) (n : ℕ) :
    ∑ r ∈ Finset.range n, GF a b (r + 1)
      = b / (2 * G a b - a)
        * ((G a b ^ (n + 1) - 1) / (G a b - 1) + ((-b / G a b) ^ (n + 1) - 1) / (b / G a b + 1)) :=
  sum_xxv hb (G_sq hk.le) (by rw [two_mul_G_sub]; exact (Real.sqrt_pos.mpr hk).ne') hab n

/-! ## §7.4.3 and §7.4.4: the modified B.D. series (pages 103–106) -/

/-- **Diary lines 3290–3292 (page 103) and lines 3368–3380 (page 105).** "Addition of constant p to T_n of B.D.
series for all n. That means for all n ∈ Z, T_n = a T_{n−1} + b T_{n−2} + p" and "If a series is such that
T_n = a T_{n−1} + b T_{n−2} + f(n) for all n ∈ N … T_n = F_n + R_n where F_n = a F_{n−1} + b F_{n−2} … and
T_0 = F_0 … We know that R_0 = 0, R_1 = f(1)": the series got from the B.D. series with seeds `c`, `d` by
adding `f(n)` at every step from `n = 1` on. So `T_0 = c`, `T_1 = d + f(1)`,
`T_n = a T_{n−1} + b T_{n−2} + f(n)`. The constant `p` of §7.4.3 is `f = fun _ => p`.

**What "seeds c and d" means.** They are the seeds of the B.D. series before `p` is added: the diary's own
values "T_0 = 0, T_1 = p" for `c = d = 0`, and "R_0 = 0, R_1 = f(1)", show that `p` is added to the first
term too, so `T_1 = d + p`, not `d`. (On page 105 the rule is written "T_n = a T_{n−1} + b T_{n−1} + f(n)";
the second index is a slip of the pen for `n − 2`.) -/
def MBD {R : Type*} [Semiring R] (a b : R) (f : ℕ → R) (c d : R) : ℕ → R
  | 0 => c
  | 1 => d + f 1
  | (n + 2) => a * MBD a b f c d (n + 1) + b * MBD a b f c d n + f (n + 2)

section Modified

variable {R : Type*} [CommRing R] (a b : R) (f : ℕ → R) (c d p : R)

@[simp] theorem MBD_zero : MBD a b f c d 0 = c := rfl
@[simp] theorem MBD_one : MBD a b f c d 1 = d + f 1 := rfl
theorem MBD_add_two (n : ℕ) :
    MBD a b f c d (n + 2) = a * MBD a b f c d (n + 1) + b * MBD a b f c d n + f (n + 2) := rfl

/-- **Diary lines 3298–3306 (page 103) and 3356 (page 105).** "Since starting seeds are c and d (say), the
main structure of T_n will be as follows: T_n = c F_{n−1} + d F_n + pq. Since coefficients of c and d remains
unaltered by the addition of p" and "Obviously, T_n = F_n + R_n": the modified series is the B.D. series with
the same seeds plus the modified series with seeds `0`, `0`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's "since coefficients of c and d remains unaltered" and
"obviously" are made an induction on `n` (both sides obey the same rule).* -/
theorem MBD_eq_BD_add (n : ℕ) : MBD a b f c d n = BD a b c d n + MBD a b f 0 0 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h0 h1 =>
    rw [MBD_add_two, MBD_add_two, BD_add_two, h0, h1]
    ring

/-- **Diary lines 3308–3311 (page 103).** "suppose c = d = 0 … ∴ T_0 = 0, T_1 = p, T_2 = ap + p = p(a+1),
T_3 = p(a² + a + b + 1) and so on".

*Faithfulness: FAITHFUL. The rule, three times.* -/
theorem MBD_const_values :
    MBD a b (fun _ => p) 0 0 0 = 0 ∧ MBD a b (fun _ => p) 0 0 1 = p
      ∧ MBD a b (fun _ => p) 0 0 2 = p * (a + 1)
      ∧ MBD a b (fun _ => p) 0 0 3 = p * (a ^ 2 + a + b + 1) := by
  refine ⟨rfl, by simp, ?_, ?_⟩
  · simp [MBD_add_two]; ring
  · simp [MBD_add_two]; ring

/-- **Diary lines 3312–3316 (page 103).** "We will see that T_n satisfies the following relation:
T_n = p (F_n/b + T_{n−1}/p) = p F_n/b + T_{n−1} ∴ T_n − T_{n−1} = p F_n/b" (for `c = d = 0`). Here with
`n + 1` for `n` and `GU` for `F_n/b`.

*Faithfulness: STATEMENT ONLY. The diary reads the relation off the first terms. Proved by induction: the
differences `T_n − T_{n−1}` obey the rule of the B.D. series and start `0, p`.* -/
theorem MBD_const_diff (n : ℕ) :
    MBD a b (fun _ => p) 0 0 (n + 1) = p * GU a b (n + 1) + MBD a b (fun _ => p) 0 0 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [MBD_add_two]; ring
  | more n h0 h1 =>
    -- T_{n+3} and T_{n+2} by the rule; F_{n+3}/b by the rule
    have hA : MBD a b (fun _ => p) 0 0 (n + 1 + 2)
        = a * MBD a b (fun _ => p) 0 0 (n + 2) + b * MBD a b (fun _ => p) 0 0 (n + 1) + p := rfl
    have hB : MBD a b (fun _ => p) 0 0 (n + 2)
        = a * MBD a b (fun _ => p) 0 0 (n + 1) + b * MBD a b (fun _ => p) 0 0 n + p := rfl
    have hU : GU a b (n + 1 + 2) = a * GU a b (n + 2) + b * GU a b (n + 1) := rfl
    have h1' : MBD a b (fun _ => p) 0 0 (n + 2)
        = p * GU a b (n + 2) + MBD a b (fun _ => p) 0 0 (n + 1) := h1
    show MBD a b (fun _ => p) 0 0 (n + 1 + 2)
        = p * GU a b (n + 1 + 2) + MBD a b (fun _ => p) 0 0 (n + 2)
    linear_combination hA - p * hU - hB + a * h1' + b * h0

/-- **Diary lines 3320–3322 (page 104) and the footnote on page 105.** "We can easily see, by writing values
of T_r − T_{r−1} from r = 1 to n and adding T_n = (p/b)(F_1 + F_2 + … + F_n)"; footnote: "This eqⁿ can be
proved by Mathematical induction easily." Here with `GU` for `F_r/b`.

*Faithfulness: FAITHFUL. The diary's adding up of the differences, as an induction on `n`.* -/
theorem MBD_const_eq_sum (n : ℕ) :
    MBD a b (fun _ => p) 0 0 n = p * ∑ r ∈ Finset.range n, GU a b (r + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [MBD_const_diff, ih, Finset.sum_range_succ]; ring

/-- **Diary lines 3327–3328 (page 104), equation (xxvi) without `G` and without division.** "If c, d ≠ 0,
actual general term T_n = c F_{n−1} + F_n d/b + R_n", `R_n = (p/b)(F_1 + … + F_n)`. Here for `n + 1`, in any
commutative ring.

*Faithfulness: FAITHFUL. The three results above put together.* -/
theorem MBD_const_general (n : ℕ) :
    MBD a b (fun _ => p) c d (n + 1)
      = c * GF a b n + d * GU a b (n + 1) + p * ∑ r ∈ Finset.range (n + 1), GU a b (r + 1) := by
  rw [MBD_eq_BD_add, BD_succ, MBD_const_eq_sum]
  ring

/-- **Diary lines 3384–3391 (page 106), §7.4.4, equation (xxvii) without `G`.** "R_1 = f(1), R_2 = a f(1) +
f(2), R_3 = (a² + b) f(1) + a f(2) + f(3) and so on. Since each of f(1), f(2), … f(n) [is] undergoing
bidependent operations, we have R_n = (1/b){f(1) F_n + f(2) F_{n−1} + … + f(n) F_1} = (1/b) Σ_{r=1}^{n} f(r)
F_{n+1−r}". Here with `GU` for `F/b`, and `r` counted from `0`.

In modern terms: the solution of the non-homogeneous recurrence with zero initial values is the convolution
of `f` with the fundamental solution `U_n`.

*Faithfulness: STATEMENT ONLY. The diary's reason ("each of f(1), …, f(n) undergoing bidependent
operations") is the right idea, each `f(r)` enters at step `r` and is then carried along by the rule like
the seed `F_1`, but it is not a proof. Proved by induction on `n`.* -/
theorem MBD_zero_eq_sum (n : ℕ) :
    MBD a b f 0 0 n = ∑ r ∈ Finset.range n, f (r + 1) * GU a b (n - r) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h0 h1 =>
    -- each term f(r) F_{n+2−r}/b, r ≤ n, by the rule
    have hterm : ∀ r ∈ Finset.range n, f (r + 1) * GU a b (n + 2 - r)
        = a * (f (r + 1) * GU a b (n + 1 - r)) + b * (f (r + 1) * GU a b (n - r)) := by
      intro r hr
      have hr' := Finset.mem_range.mp hr
      rw [show n + 2 - r = (n - r) + 2 by omega, show n + 1 - r = (n - r) + 1 by omega, GU_add_two]
      ring
    rw [MBD_add_two, h0, h1, Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ n,
      Finset.sum_range_succ _ n, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    simp
    ring

/-- **Diary lines 3384–3386 (page 106).** "R_1 = f(1), R_2 = a f(1) + f(2),
R_3 = (a² + b) f(1) + a f(2) + f(3)".

*Faithfulness: FAITHFUL. The rule, three times.* -/
theorem MBD_zero_values :
    MBD a b f 0 0 1 = f 1 ∧ MBD a b f 0 0 2 = a * f 1 + f 2
      ∧ MBD a b f 0 0 3 = (a ^ 2 + b) * f 1 + a * f 2 + f 3 := by
  refine ⟨by simp, ?_, ?_⟩
  · simp [MBD_add_two]
  · simp [MBD_add_two]; ring

/-- **Diary line 3376 (page 105) with (xxvii): the general term of §7.4.4,** "T_n = F_n + R_n", for any
seeds, without division: `T_{n+1} = c F_n + d (F_{n+1}/b) + Σ_r f(r) F_{n+2−r}/b`. -/
theorem MBD_general (n : ℕ) :
    MBD a b f c d (n + 1)
      = c * GF a b n + d * GU a b (n + 1)
        + ∑ r ∈ Finset.range (n + 1), f (r + 1) * GU a b (n + 1 - r) := by
  rw [MBD_eq_BD_add, BD_succ, MBD_zero_eq_sum]
  ring

/-- **Diary lines 3394–3396 (page 106).** "Special case: Here, if f(n) is a constant say p, we have
R_n = (p/b) Σ_{r=1}^{n} F_r which is same as obtained earlier": the sum of (xxvii) with `f` constant is `p`
times the sum of §7.4.3 (the same terms in the opposite order).

*Faithfulness: FAITHFUL.* -/
theorem xxvii_const (n : ℕ) :
    ∑ r ∈ Finset.range n, (fun _ : ℕ => p) (r + 1) * GU a b (n - r)
      = p * ∑ r ∈ Finset.range n, GU a b (r + 1) := by
  rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun r => p * GU a b (r + 1)) n]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := Finset.mem_range.mp hr
  rw [show n - 1 - r + 1 = n - r by omega]

end Modified

/-! ## The Remarks: unidependent series, and the "limits" (pages 104–106) -/

section Limits

variable {R : Type*} [CommRing R]

/-- **Diary line 3401 (page 106).** "Lt_{b→0} F_n/b = a^{n−1}": the value of `F_n/b` at `b = 0`. With
`F_n/b` read as the polynomial `GU a b n` there is no indeterminate form: for `b = 0` it is `a^{n−1}`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary states the limit; here it is the value at `b = 0` of the
series `F_n/b`, by the rule. For the limit itself see `tendsto_GF_div`.* -/
theorem GU_b_zero (a : R) (n : ℕ) : GU a 0 (n + 1) = a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [GU_add_two, ih, pow_succ]; ring

/-- **Diary line 3404 (page 106).** "Thus if b = 0, R_n = f(1) a^{n−1} + f(2) a^{n−2} + … + f(n)".

*Faithfulness: FAITHFUL. Equation (xxvii) with `F_m/b = a^{m−1}`.* -/
theorem MBD_b_zero (a : R) (f : ℕ → R) (n : ℕ) :
    MBD a 0 f 0 0 n = ∑ r ∈ Finset.range n, f (r + 1) * a ^ (n - 1 - r) := by
  rw [MBD_zero_eq_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := Finset.mem_range.mp hr
  rw [show n - r = (n - 1 - r) + 1 by omega, GU_b_zero]

/-- **Diary lines 3358–3363 (page 105), Remark 1).** "We saw A.P and G.P. series are special cases of
bidependent series. But in reality, they're unidependent series, i.e. they depend only on the previous term
and a constant. But since unidependent series (U.D.) is also a special case of B.D. series, hence are A.P and
G.P.": with `b = 0` the modified B.D. series depends only on the previous term and the added term.

*Faithfulness: FAITHFUL. The rule with `b = 0`.* -/
theorem MBD_unidependent (a : R) (f : ℕ → R) (c d : R) (n : ℕ) :
    MBD a 0 f c d (n + 2) = a * MBD a 0 f c d (n + 1) + f (n + 2) := by
  rw [MBD_add_two]
  ring

/-- **Diary lines 3332–3344 (page 104) and lines 3350–3354 (page 105), the special case.** "If d = c and a = 1,
b = 0 then G = (1 + √1)/2 = 1 and F_n = 0. ∴ Lt_{G→1} (G^{n+1} − 1)/(G − 1) = n + 1 ∴
R_n = (p/1)(n + 1 + (−1)/1) = p(n) ∴ T_n = c + p(n). Thus, T_0, T_1, …, T_n constitute an A.P. series. Thus
A.P is a special case of modified B.D. series"; footnote: "c F_{n−1} + F_n d/b = c (F_{n−1} + F_n/b)
(∵ d = c) = c (0 + 0/0) (indeterminate) ∴ F_n/b = Lt_{b→0} b/b = 1 ∴ c F_{n−1} + (F_n/b) d = c in this case".

The diary puts `b = 0`, `G = 1` into formula (xxvi), which was derived for `b ≠ 0`, `G ≠ 1`, and takes
limits where it gives `0/0`. That the limit of the formula is the term of the series with `b = 0` is not
shown. It is true (the terms are polynomials in `a`, `b`), and the result is right: with the division-free
form of (xxvi), `F_n/b` at `b = 0`, `a = 1` is exactly `1` and `R_n = pn`.

*Faithfulness: GAP FILLED. Missing step: why the limit of formula (xxvi) is the value of `T_n` at `b = 0`.
Filled by the division-free form `MBD_const_general`, where `b = 0` can simply be put in.* -/
theorem ap_special_case (c p : R) (n : ℕ) : MBD 1 0 (fun _ => p) c c n = c + p * n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [MBD_const_general, GF_b_zero, GU_b_zero,
      Finset.sum_congr rfl (fun r _ => GU_b_zero (1 : R) r)]
    simp

end Limits

/-- The series `F_n/b` depends continuously on `b` (it is a polynomial in `a` and `b`). -/
theorem continuous_GU (a : ℝ) (n : ℕ) : Continuous fun b : ℝ => GU a b n := by
  induction n using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_const
  | more n h0 h1 =>
    show Continuous fun b : ℝ => a * GU a b (n + 1) + b * GU a b n
    exact (continuous_const.mul h1).add (continuous_id.mul h0)

/-- **Diary lines 3398–3401 (page 106), the Remark, as a limit.** "In many cases, these eqⁿs give
indeterminate forms like 0/0; in those cases the required limit is the answer. For eg.
Lt_{b→0} F_n/b = a^{n−1}": as `b → 0` (through `b ≠ 0`), `F_{n+1}/b → aⁿ`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary states the limit without proof; for `b ≠ 0`, `F_n/b` is the
polynomial `GU a b n`, which is continuous, and its value at `b = 0` is `a^{n−1}` (`GU_b_zero`).* -/
theorem tendsto_GF_div (a : ℝ) (n : ℕ) :
    Tendsto (fun b : ℝ => GF a b (n + 1) / b) (𝓝[≠] 0) (𝓝 (a ^ n)) := by
  have h : Tendsto (fun b : ℝ => GU a b (n + 1)) (𝓝 0) (𝓝 (GU a 0 (n + 1))) :=
    (continuous_GU a (n + 1)).tendsto 0
  rw [GU_b_zero] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  refine eventually_nhdsWithin_of_forall fun b hb => ?_
  have hb0 : b ≠ 0 := hb
  show GU a b (n + 1) = GF a b (n + 1) / b
  rw [GF_eq_mul_GU, mul_div_cancel_left₀ _ hb0]

/-- The series with a double root, without division: with `a = 2t` and `b = −t²` (so that `a² + 4b = 0`),
`F_n = −n t^{n+1}`. In any commutative ring, from the rule. -/
theorem GF_double_root_ring {R : Type*} [CommRing R] (t : R) (n : ℕ) :
    GF (2 * t) (-t ^ 2) n = -n * t ^ (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h0 h1 =>
    rw [GF_add_two, h0, h1]
    push_cast
    ring

/-- **Diary line 3402 (page 106).** "and Lt_{b→−a²/4} F_n = −n·(a/2)^{n+1}": the value of `F_n` at
`b = −a²/4`, where `a² + 4b = 0` and the conversion formula gives `0/0`. (It agrees with special case (2) of
page 93, `F_n = n b (a/2)^{n−1}`.)

*Faithfulness: FAITHFUL, DETAIL ADDED. Here as a value, proved from the rule by induction; for the limit
see `tendsto_GF_double_root`.* -/
theorem GF_double_root (a : ℝ) (n : ℕ) : GF a (-a ^ 2 / 4) n = -n * (a / 2) ^ (n + 1) := by
  have h := GF_double_root_ring (a / 2) n
  rwa [show 2 * (a / 2) = a by ring, show -(a / 2) ^ 2 = -a ^ 2 / 4 by ring] at h

/-- The series `F_n` depends continuously on `b`. -/
theorem continuous_GF (a : ℝ) (n : ℕ) : Continuous fun b : ℝ => GF a b n := by
  have h : (fun b : ℝ => GF a b n) = fun b : ℝ => b * GU a b n := by
    funext b
    exact GF_eq_mul_GU a b n
  rw [h]
  exact continuous_id.mul (continuous_GU a n)

/-- **Diary line 3402 (page 106), as a limit.** "Lt_{b→−a²/4} F_n = −n·(a/2)^{n+1}".

*Faithfulness: FAITHFUL, DETAIL ADDED. `F_n` is a polynomial in `b`, so the limit is the value.* -/
theorem tendsto_GF_double_root (a : ℝ) (n : ℕ) :
    Tendsto (fun b : ℝ => GF a b n) (𝓝 (-a ^ 2 / 4)) (𝓝 (-n * (a / 2) ^ (n + 1))) := by
  have h := (continuous_GF a n).tendsto (-a ^ 2 / 4)
  rwa [GF_double_root] at h

/-- **Diary lines 3398–3402 (page 106), the Remark, for the conversion formula itself.** "In many cases,
these eqⁿs give indeterminate forms like 0/0; in those cases the required limit is the answer":
the conversion formula `F_n = b/(2G − a) (Gⁿ − (a − G)ⁿ)` of §7.2 is `0/0` at `b = −a²/4` (there
`2G − a = √(a² + 4b) = 0`), and as `b → −a²/4` from above its limit is `−n (a/2)^{n+1}`, the value of `F_n`
there.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary states the limit; the reason is that for `a² + 4b > 0`,
`b ≠ 0` the formula is equal to `F_n`, which is a polynomial in `b`.* -/
theorem tendsto_conversion_double_root (a : ℝ) (n : ℕ) :
    Tendsto (fun b : ℝ => b / (2 * G a b - a) * (G a b ^ n - (a - G a b) ^ n))
      (𝓝[>] (-a ^ 2 / 4)) (𝓝 (-n * (a / 2) ^ (n + 1))) := by
  have h := (tendsto_GF_double_root a n).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (-a ^ 2 / 4)))
  refine h.congr' ?_
  -- near −a²/4 from above, b ≠ 0 and a² + 4b > 0
  have hne : ∀ᶠ b : ℝ in 𝓝[>] (-a ^ 2 / 4), b ≠ 0 := by
    by_cases ha : a = 0
    · subst ha
      refine eventually_nhdsWithin_of_forall fun b hb => ?_
      have hb' : -(0 : ℝ) ^ 2 / 4 < b := hb
      intro h0
      rw [h0] at hb'
      norm_num at hb'
    · have hsq : 0 < a ^ 2 := lt_of_le_of_ne (sq_nonneg a) (Ne.symm (pow_ne_zero 2 ha))
      have hlt : -a ^ 2 / 4 < 0 := by linarith
      exact eventually_nhdsWithin_of_eventually_nhds
        ((eventually_lt_nhds hlt).mono fun b hb => hb.ne)
  have hpos : ∀ᶠ b : ℝ in 𝓝[>] (-a ^ 2 / 4), 0 < a ^ 2 + 4 * b := by
    refine eventually_nhdsWithin_of_forall fun b hb => ?_
    have hb' : -a ^ 2 / 4 < b := hb
    linarith
  filter_upwards [hne, hpos] with b hb hk
  have hc := conversion_formula'' hb (G_sq hk.le)
    (by rw [two_mul_G_sub]; exact (Real.sqrt_pos.mpr hk).ne') (n : ℤ)
  rw [GFz_natCast, zpow_natCast, zpow_natCast] at hc
  exact hc

/-- **Diary line 3337 (page 104).** "∴ Lt_{G→1} (G^{n+1} − 1)/(G − 1) = n + 1".

*Faithfulness: FAITHFUL, DETAIL ADDED. For `G ≠ 1` the quotient is `1 + G + … + Gⁿ`, which is continuous and
is `n + 1` at `G = 1`.* -/
theorem tendsto_geom_quotient (n : ℕ) :
    Tendsto (fun g : ℝ => (g ^ (n + 1) - 1) / (g - 1)) (𝓝[≠] 1) (𝓝 (n + 1)) := by
  have hc : Continuous fun g : ℝ => ∑ i ∈ Finset.range (n + 1), g ^ i :=
    continuous_finsetSum _ fun i _ => continuous_pow i
  have h : Tendsto (fun g : ℝ => ∑ i ∈ Finset.range (n + 1), g ^ i) (𝓝 1)
      (𝓝 (∑ i ∈ Finset.range (n + 1), (1 : ℝ) ^ i)) := hc.tendsto 1
  have hval : ∑ i ∈ Finset.range (n + 1), (1 : ℝ) ^ i = n + 1 := by simp
  rw [hval] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  refine eventually_nhdsWithin_of_forall fun g hg => ?_
  have hg1 : g ≠ 1 := hg
  show ∑ i ∈ Finset.range (n + 1), g ^ i = (g ^ (n + 1) - 1) / (g - 1)
  exact geom_sum_eq hg1 (n + 1)

/-! ## Equations (xxvi) and (xxvii) in terms of `G` (pages 104 and 106) -/

section RootModified

variable {K : Type*} [Field K] {a b g : K}

/-- **Diary line 3322 (page 104), in the diary's form:** "T_n = (p/b)(F_1 + F_2 + … + F_n)" (for
`c = d = 0`, `b ≠ 0`).

*Faithfulness: FAITHFUL.* -/
theorem MBD_const_eq_sum_div (hb : b ≠ 0) (p : K) (n : ℕ) :
    MBD a b (fun _ => p) 0 0 n = p / b * ∑ r ∈ Finset.range n, GF a b (r + 1) := by
  rw [MBD_const_eq_sum, Finset.sum_congr rfl (fun r _ => GF_eq_mul_GU a b (r + 1)), ← Finset.mul_sum]
  field_simp

/-- **Diary lines 3322–3325 (page 104), `R_n` of equation (xxvi).** "T_n = (p/b)(F_1 + F_2 + … + F_n)
= bp/((2G−a) b) [(G^{n+1} − 1)/(G − 1) + ((−b/G)^{n+1} − 1)/(b/G + 1)]
= p/(2G−a) [(G^{n+1} − 1)/(G − 1) + ((−b/G)^{n+1} − 1)/(b/G + 1)] = R_n (say)".

*Faithfulness: FAITHFUL, DETAIL ADDED. The sum of §7.4.2, equation (xxv); the detail added is its conditions
(`b ≠ 0`, `2G ≠ a`, `a + b ≠ 1`).* -/
theorem R_const_xxvi (hb : b ≠ 0) (hG : g ^ 2 = a * g + b) (h2 : 2 * g - a ≠ 0) (hab : a + b ≠ 1)
    (p : K) (n : ℕ) :
    MBD a b (fun _ => p) 0 0 n
      = p / (2 * g - a) * ((g ^ (n + 1) - 1) / (g - 1) + ((-b / g) ^ (n + 1) - 1) / (b / g + 1)) := by
  rw [MBD_const_eq_sum_div hb, sum_xxv hb hG h2 hab n]
  field_simp

/-- **Diary lines 3327–3331 (page 104), equation (xxvi).** "If c, d ≠ 0, actual general term
T_n = c F_{n−1} + F_n d/b + R_n where, R_n = p/(2G−a) [(G^{n+1} − 1)/(G − 1) +
((−b/G)^{n+1} − 1)/(b/G + 1)]. This is modified B.D. series … (xxvi)".

Here `T_0 = c`, `T_1 = d + p` (see `MBD`). If instead `T_1 = d` is meant, with `p` added from `T_2` on, the
`R_n` in the formula must be `R_{n−1}`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The detail added: the conditions `b ≠ 0`, `2G ≠ a`, `a + b ≠ 1`, and
the reading of "seeds c and d".* -/
theorem general_term_xxvi (hb : b ≠ 0) (hG : g ^ 2 = a * g + b) (h2 : 2 * g - a ≠ 0)
    (hab : a + b ≠ 1) (c d p : K) (n : ℕ) :
    MBD a b (fun _ => p) c d n
      = c * GFz a b ((n : ℤ) - 1) + GFz a b n * d / b
        + p / (2 * g - a)
          * ((g ^ (n + 1) - 1) / (g - 1) + ((-b / g) ^ (n + 1) - 1) / (b / g + 1)) := by
  rw [MBD_eq_BD_add, BD_eq a hb, R_const_xxvi hb hG h2 hab]
  ring

/-- **Diary line 3392–3393 (page 106), equation (xxvii) in terms of `G`.** "= 1/(2G−a) {Σ_{r=1}^{n} G^r
f(n+1−r) − Σ_{r=1}^{n} (−b/G)^r f(n+1−r)} … (xxvii)". Here `r` is counted from `0`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The convolution formula with `F_m/b` in terms of `G` (the conversion
formula of §7.2), and the terms taken in the opposite order. The conditions `b ≠ 0`, `2G ≠ a` are not in
the diary.* -/
theorem R_xxvii (hb : b ≠ 0) (hG : g ^ 2 = a * g + b) (h2 : 2 * g - a ≠ 0) (f : ℕ → K) (n : ℕ) :
    MBD a b f 0 0 n
      = 1 / (2 * g - a)
        * (∑ r ∈ Finset.range n, g ^ (r + 1) * f (n - r)
          - ∑ r ∈ Finset.range n, (-b / g) ^ (r + 1) * f (n - r)) := by
  -- F_m/b = (G^m − (−b/G)^m)/(2G − a)
  have hU : ∀ m : ℕ, GU a b m = 1 / (2 * g - a) * (g ^ m - (-b / g) ^ m) := by
    intro m
    have h := conversion_formula' hb hG h2 (m : ℤ)
    rw [GFz_natCast, zpow_natCast, zpow_natCast, GF_eq_mul_GU] at h
    have h' : b * GU a b m = b * (1 / (2 * g - a) * (g ^ m - (-b / g) ^ m)) := by
      rw [h]
      ring
    exact mul_left_cancel₀ hb h'
  -- the terms in the opposite order
  have hrefl : ∑ r ∈ Finset.range n, f (r + 1) * GU a b (n - r)
      = ∑ r ∈ Finset.range n, f (n - r) * GU a b (r + 1) := by
    rw [← Finset.sum_range_reflect (fun r => f (r + 1) * GU a b (n - r)) n]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.mp hr
    rw [show n - 1 - r + 1 = n - r by omega, show n - (n - 1 - r) = r + 1 by omega]
  rw [MBD_zero_eq_sum, hrefl, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hU]
  ring

end RootModified

end Rediscovery.V1.Ch7
