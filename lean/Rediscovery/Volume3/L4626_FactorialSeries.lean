import Mathlib

/-!
# Volume 3, lines 5209–5297 and 5468–5480: "Chapter-13 Contd. Sum of series"

Notebook: `diary/volume_3/advanced_mathematics.md` lines 5209–5297 and 5468–5480, 24), 3) of the first).

Case IV begins "1/((n+p)(n+q)) = 1/((n+q)²(1 + (p−q)/(n+q)))". In item (4) the limits are `[p]`, and "is
diverging." stands without a condition (it is right for `p ≥ 1`). The heading over item (4) reads "Ch-14
contd" on the page; the subject is Chapter 13's.

## What the passage does

1. `S(m) = Σ_{n=0}^{∞} (1+n)^m/⌊n`. Expanding `(1+n)^m` and using `n^k/⌊n = n^{k−1}/⌊(n−1)`, the notebook gets the
   "required relation" `S(m) = Σ_{k=0}^{m} ᵐC_k S(k−1)`, with `S(0) = e` and "S(−1) = Σ 1/⌊(n+1) = e − 1".
   **The term `k = 0` is wrong**: it is `Σ 1/⌊n = e`, not `e − 1` (for `k = 0` the step `n^k/⌊n = n^{k−1}/⌊(n−1)`
   loses the term `n = 0`). The correct relation is `S(m) = e + Σ_{k=1}^{m} ᵐC_k S(k−1)` (`recursion`);
   as written the relation gives `S(1) = 2e − 1`, and `S(1) = 2e`. In modern terms `S(m) = e·B_{m+1}` with
   `B` the Bell numbers (Dobiński's formula, 1877), and the relation is the recurrence of the Bell numbers.
2. `Σ f(n)/⌊n` for `f(n) = a₀ + a₁n + a₂n² + …` is `(a₀ + a₁)e + Σ a_{m+2} S(m+1)` (`polynomial_series`, for a
   polynomial `f`).
3. `S = Σ_{n=1}^{∞} 1/(n² + an + b)` with `n² + an + b = (n+p)(n+q)`: Case I, `q − p` a positive whole number
   (a finite sum, `case_I`); Case II, `p = q` a whole number (`π²/6` minus a finite sum, `case_II`);
   Cases III and IV and item (4), expansions in powers of `p/n` or `(q−p)/(n+q)` (the term-by-term
   expansions are proved: `inverse_power_expansion`, `case_IV_term`; the interchange of the two summations
   is not formalized).

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `⌊n` | factorial | `n !` |
| `S(m)` | `Σ_{n≥0} (1+n)^m/⌊n` | `S m` |
| `Σ n^k/⌊n` | | `A k` |
| `ᵐC_k` | binomial coefficient | `m.choose k` |
-/

namespace Rediscovery.V3.FactorialSeries4626

open Finset Nat Filter Topology

/-- `Σ_{n=0}^{∞} n^k/⌊n`. -/
noncomputable def A (k : ℕ) : ℝ := ∑' n : ℕ, (n : ℝ) ^ k / n !

/-- **Notebook line 5215.** "S(m) = Σ_{n=0}^{∞} (1+n)^m/⌊n, m ≥ 0". -/
noncomputable def S (m : ℕ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ m / n !

/-- The series `Σ n^k/⌊n` converges ("Obviously, S(m) depends only on m" takes this for granted): since
`n^k/⌊k ≤ eⁿ`, it is dominated by `⌊k·Σ eⁿ/⌊n`. -/
theorem summable_A (k : ℕ) : Summable (fun n : ℕ => (n : ℝ) ^ k / n !) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((Real.summable_pow_div_factorial (Real.exp 1)).mul_left (k ! : ℝ))
  have h := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) k
  have he : Real.exp (n : ℝ) = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
  rw [he] at h
  have hk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have hn : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hk] at h
  rw [div_le_iff₀ hn]
  calc (n : ℝ) ^ k ≤ Real.exp 1 ^ n * k ! := h
    _ = k ! * (Real.exp 1 ^ n / n !) * n ! := by field_simp

theorem hasSum_A (k : ℕ) : HasSum (fun n : ℕ => (n : ℝ) ^ k / n !) (A k) := (summable_A k).hasSum

/-- **Notebook line 5211.** "We know, e = Σ_{n=0}^{∞} 1/⌊n".

*Faithfulness: FAITHFUL (taken as known; from the library).* -/
theorem A_zero : A 0 = Real.exp 1 := by
  unfold A
  have h := congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) 1
  rw [Real.exp_eq_exp_ℝ, h]
  simp

/-- **Notebook lines 5218–5222 (pages 117, 118).** "= Σ ᵐC_k Σ_{n=0}^{∞} (n+1−1)^{k−1}/⌊(n−1)" and "Now
Σ_{n=0}^{∞} (n−1+1)^{k−1}/⌊(n−1) = S(k−1) (∵ 1/⌊(−1) = 0)"; and line 5233, "From above, we also get
Σ (1+n)^m/⌊n = Σ n^m/⌊(n−1), m ≥ 0": for `k ≥ 1`, `Σ n^k/⌊n = S(k−1)`.

*Faithfulness: FAITHFUL (the first term, `n = 0`, is `0` because `k ≥ 1`; the notebook's "1/⌊(−1) = 0").* -/
theorem A_succ (k : ℕ) : A (k + 1) = S k := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_A (k + 1))
  simp only [range_one, sum_singleton, Nat.cast_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    not_false_eq_true, zero_pow, zero_div, sub_zero] at h
  have e : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (k + 1) / (n + 1)!) = fun n : ℕ => ((n : ℝ) + 1) ^ k / n ! := by
    funext n
    have hn : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  rw [e] at h
  exact h.tsum_eq.symm

/-- **Notebook line 5217.** "Now, S(m) = Σ_{k=0}^{m} ᵐC_k Σ_{n=0}^{∞} n^k/⌊n": the binomial theorem, term by term.

*Faithfulness: FAITHFUL, DETAIL ADDED (a finite sum of convergent series may be summed term by term).* -/
theorem S_eq_sum_A (m : ℕ) : S m = ∑ k ∈ range (m + 1), (m.choose k : ℝ) * A k := by
  have h : HasSum (fun n : ℕ => ∑ k ∈ range (m + 1), (m.choose k : ℝ) * ((n : ℝ) ^ k / n !))
      (∑ k ∈ range (m + 1), (m.choose k : ℝ) * A k) :=
    hasSum_sum fun k _ => (hasSum_A k).mul_left _
  have e : (fun n : ℕ => ∑ k ∈ range (m + 1), (m.choose k : ℝ) * ((n : ℝ) ^ k / n !))
      = fun n : ℕ => ((n : ℝ) + 1) ^ m / n ! := by
    funext n
    rw [add_pow, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [one_pow]
    ring
  rw [e] at h
  exact h.tsum_eq

/-- **Notebook lines 5223–5224, "the required relation", corrected.**
`S(m) = e + Σ_{k=1}^{m} ᵐC_k S(k−1)`; written here with `k − 1` as the index.

Classical: with `S(m) = e·B_{m+1}` this is the recurrence `B_{m+1} = Σ ᵐC_k B_k` of the Bell numbers.

*Faithfulness: CORRECTED. The page has "∴ S(m) = Σ_{k=0}^{m} ᵐC_k S(k−1), m > 0 … Here S(0) = Σ 1/⌊n = e and
S(−1) = Σ_{n=0}^{∞} 1/⌊(n+1) = e − 1". The term `k = 0` is `Σ n⁰/⌊n = e`; see `as_written_false`.* -/
theorem recursion (m : ℕ) : S m = Real.exp 1 + ∑ k ∈ range m, (m.choose (k + 1) : ℝ) * S k := by
  rw [S_eq_sum_A, sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, A_zero, add_comm]
  congr 1
  exact sum_congr rfl fun k _ => by rw [A_succ]

/-- **Notebook line 5226.** "Here S(0) = Σ_{n=0}^{∞} 1/⌊n = e".

*Faithfulness: FAITHFUL.* -/
theorem S_zero : S 0 = Real.exp 1 := by
  rw [recursion]
  simp

/-- `S(1) = Σ (1+n)/⌊n = 2e`. -/
theorem S_one : S 1 = 2 * Real.exp 1 := by
  rw [recursion]
  simp [S_zero]
  ring

/-- **Notebook line 5227 (page 118).** "and S(−1) = Σ_{n=0}^{∞} 1/⌊(n+1) = e − 1": the value of this series is
right.

*Faithfulness: FAITHFUL (the value); its use for the term `k = 0` is the slip corrected in `recursion`.* -/
theorem sum_inv_succ_factorial : HasSum (fun n : ℕ => 1 / ((n + 1)! : ℝ)) (Real.exp 1 - 1) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_A 0)
  rw [A_zero] at h
  simpa using h

/-- **The relation as written fails at `m = 1`.** With `S(−1) = e − 1` it gives
`S(1) = ¹C₀·(e − 1) + ¹C₁·S(0) = 2e − 1`; but `S(1) = 2e`. -/
theorem as_written_false :
    S 1 ≠ (Nat.choose 1 0 : ℝ) * (Real.exp 1 - 1) + (Nat.choose 1 1 : ℝ) * S 0 := by
  rw [S_one, S_zero]
  norm_num
  linarith

/-- **Notebook lines 5236–5250, item 2).** "If S = Σ_{n=0}^{∞} f(n)/⌊n where f(n) is a function of n which can
be expanded into Taylor series … let f(n) = a₀ + a₁n + a₂n² + … + a_m n^m + … ∴ S = Σ_m a_m Σ_n n^m/⌊n = a₀ Σ
1/⌊n + a₁ Σ 1/⌊(n−1) + Σ_{m=2}^{∞} a_m Σ n^m/⌊n = (a₀ + a₁)e + Σ_{m=2}^{∞} a_m S(m−1) = (a₀ + a₁)e + Σ a_{m+2}
S(m+1) = (a₀ + a₁)e + S′".

For a polynomial `f` (of degree at most `d + 1`).

*Faithfulness: FAITHFUL, DETAIL ADDED (restricted to polynomials, where the two summations are finite and
infinite and may be exchanged; for an infinite Taylor series the exchange needs a condition, which the
notebook leaves as "S is finite according as S′ is finite").* -/
theorem polynomial_series (a : ℕ → ℝ) (d : ℕ) :
    HasSum (fun n : ℕ => (∑ m ∈ range (d + 2), a m * (n : ℝ) ^ m) / n !)
      ((a 0 + a 1) * Real.exp 1 + ∑ m ∈ range d, a (m + 2) * S (m + 1)) := by
  have h : HasSum (fun n : ℕ => ∑ m ∈ range (d + 2), a m * ((n : ℝ) ^ m / n !))
      (∑ m ∈ range (d + 2), a m * A m) :=
    hasSum_sum fun m _ => (hasSum_A m).mul_left _
  have e : (fun n : ℕ => ∑ m ∈ range (d + 2), a m * ((n : ℝ) ^ m / n !))
      = fun n : ℕ => (∑ m ∈ range (d + 2), a m * (n : ℝ) ^ m) / n ! := by
    funext n
    rw [sum_div]
    exact sum_congr rfl fun m _ => by ring
  have e2 : ∑ m ∈ range (d + 2), a m * A m
      = (a 0 + a 1) * Real.exp 1 + ∑ m ∈ range d, a (m + 2) * S (m + 1) := by
    rw [sum_range_succ', sum_range_succ', A_zero, A_succ 0, S_zero]
    have : ∑ m ∈ range d, a (m + 1 + 1) * A (m + 1 + 1) = ∑ m ∈ range d, a (m + 2) * S (m + 1) :=
      sum_congr rfl fun m _ => by rw [A_succ]
    rw [this]
    ring
  rw [e, e2] at h
  exact h

/-! ## Item 3): `Σ 1/((n+p)(n+q))` (lines 5252–5297) -/

/-- **Notebook lines 5253–5255.** "let n² + an + b = (n+p)(n+q) ∴ S = (1/(q−p)) Σ (1/(n+p) − 1/(n+q))": partial
fractions.

*Faithfulness: FAITHFUL.* -/
theorem partial_fractions {x p q : ℝ} (hp : x + p ≠ 0) (hq : x + q ≠ 0) (hpq : q - p ≠ 0) :
    1 / ((x + p) * (x + q)) = 1 / (q - p) * (1 / (x + p) - 1 / (x + q)) := by
  field_simp
  ring

/-- The sum of the first `N` terms in Case I, exactly: `Σ_{n=1}^{N} (1/(n+p) − 1/(n+p+d)) =
Σ_{j=1}^{d} 1/(p+j) − Σ_{j=1}^{d} 1/(N+p+j)`. -/
theorem case_I_partial (p : ℝ) (d N : ℕ) :
    ∑ n ∈ range N, (1 / ((n : ℝ) + 1 + p) - 1 / ((n : ℝ) + 1 + p + d))
      = ∑ j ∈ range d, 1 / ((j : ℝ) + 1 + p) - ∑ j ∈ range d, 1 / ((N : ℝ) + j + 1 + p) := by
  have h1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1 + p) - 1 / ((n : ℝ) + 1 + p + d)
      = ∑ j ∈ range d, (1 / (((n + j : ℕ) : ℝ) + 1 + p) - 1 / (((n + (j + 1) : ℕ) : ℝ) + 1 + p)) := by
    intro n
    rw [sum_range_sub' (fun j => 1 / (((n + j : ℕ) : ℝ) + 1 + p))]
    push_cast
    ring_nf
  have h2 : ∀ j : ℕ, ∑ n ∈ range N, (1 / (((n + j : ℕ) : ℝ) + 1 + p) - 1 / (((n + (j + 1) : ℕ) : ℝ) + 1 + p))
      = 1 / ((j : ℝ) + 1 + p) - 1 / ((N : ℝ) + j + 1 + p) := by
    intro j
    have e : ∀ n : ℕ, (1 / (((n + j : ℕ) : ℝ) + 1 + p) - 1 / (((n + (j + 1) : ℕ) : ℝ) + 1 + p))
        = 1 / (((n : ℝ) + j) + 1 + p) - 1 / ((((n + 1 : ℕ) : ℝ) + j) + 1 + p) := by
      intro n
      push_cast
      ring_nf
    rw [sum_congr rfl fun n _ => e n, sum_range_sub' (fun n : ℕ => 1 / (((n : ℝ) + j) + 1 + p))]
    simp
  rw [sum_congr rfl fun n _ => h1 n, sum_comm, sum_congr rfl fun j _ => h2 j, sum_sub_distrib]

/-- **Notebook lines 5256–5259, Case I.** "If p and q differ by an integer > 0, i.e. q − p > 0 and
q − p ∈ Z. Then, S = (1/(q−p))(Σ 1/(n+p) − Σ 1/(n+q)) = (1/(q−p))(1/(p+1) + 1/(p+2) + … + 1/q)".

For `p > −1` (so that no term is infinite) and `q = p + d`, `d ≥ 1` a whole number; the sum over `n ≥ 1` is
written with `n + 1`, `n ≥ 0`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The page subtracts two divergent series, "Σ 1/(n+p) − Σ 1/(n+q)";
here the subtraction is done in the sums of the first `N` terms (`case_I_partial`) and the remainder
`Σ_{j=1}^{d} 1/(N+p+j)` tends to 0.* -/
theorem case_I {p : ℝ} (hp : -1 < p) {d : ℕ} (hd : 1 ≤ d) :
    HasSum (fun n : ℕ => 1 / (((n : ℝ) + 1 + p) * ((n : ℝ) + 1 + (p + d))))
      (1 / (d : ℝ) * ∑ j ∈ range d, 1 / ((j : ℝ) + 1 + p)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hpos : ∀ n : ℕ, 0 < (n : ℝ) + 1 + p := fun n => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hterm : ∀ n : ℕ, 1 / (((n : ℝ) + 1 + p) * ((n : ℝ) + 1 + (p + d)))
      = 1 / (d : ℝ) * (1 / ((n : ℝ) + 1 + p) - 1 / ((n : ℝ) + 1 + p + d)) := by
    intro n
    have h1 := hpos n
    have h2 : (n : ℝ) + 1 + p + d ≠ 0 := by positivity
    rw [show (n : ℝ) + 1 + (p + d) = (n : ℝ) + 1 + p + d by ring]
    field_simp
    ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by
    have h1 := hpos n
    have h2 : 0 < (n : ℝ) + 1 + (p + d) := by linarith
    exact (div_pos one_pos (mul_pos h1 h2)).le)]
  have hpart : ∀ N : ℕ, ∑ n ∈ range N, 1 / (((n : ℝ) + 1 + p) * ((n : ℝ) + 1 + (p + d)))
      = 1 / (d : ℝ) * (∑ j ∈ range d, 1 / ((j : ℝ) + 1 + p) - ∑ j ∈ range d, 1 / ((N : ℝ) + j + 1 + p)) := by
    intro N
    rw [sum_congr rfl fun n _ => hterm n, ← mul_sum, case_I_partial]
  simp_rw [hpart]
  have hlim : Tendsto (fun N : ℕ => ∑ j ∈ range d, 1 / ((N : ℝ) + j + 1 + p)) atTop (𝓝 0) := by
    have : Tendsto (fun N : ℕ => ∑ j ∈ range d, 1 / ((N : ℝ) + j + 1 + p)) atTop
        (𝓝 (∑ _j ∈ range d, (0 : ℝ))) := by
      refine tendsto_finsetSum _ fun j _ => ?_
      have h1 : Tendsto (fun N : ℕ => (N : ℝ) + (j + 1 + p)) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have h2 := tendsto_inv_atTop_zero.comp h1
      refine h2.congr fun N => ?_
      simp only [Function.comp_apply, one_div]
      ring_nf
    simpa using this
  have := (tendsto_const_nhds (x := ∑ j ∈ range d, 1 / ((j : ℝ) + 1 + p))).sub hlim
  rw [sub_zero] at this
  exact this.const_mul (1 / (d : ℝ))

/-- **Notebook lines 5263–5266, Case II.** "If p = q ∈ W ∴ S = Σ 1/(n+p)² = Σ 1/n² − (1 + 1/2² + … + 1/p²) =
π²/6 − Σ_{m=1}^{p} 1/m²".

Classical: `Σ 1/n² = π²/6` (Euler 1735), taken as known by the notebook and from the library here.

*Faithfulness: FAITHFUL.* -/
theorem case_II (p : ℕ) :
    HasSum (fun n : ℕ => 1 / (((n : ℝ) + 1 + p) ^ 2)) (Real.pi ^ 2 / 6 - ∑ m ∈ Icc 1 p, 1 / (m : ℝ) ^ 2) := by
  have h := (hasSum_nat_add_iff' (p + 1)).mpr hasSum_zeta_two
  have e1 : (fun n : ℕ => 1 / (((n + (p + 1) : ℕ) : ℝ)) ^ 2) = fun n : ℕ => 1 / (((n : ℝ) + 1 + p) ^ 2) := by
    funext n
    push_cast
    ring_nf
  have e2 : ∑ i ∈ range (p + 1), 1 / (i : ℝ) ^ 2 = ∑ m ∈ Icc 1 p, 1 / (m : ℝ) ^ 2 := by
    rw [sum_range_succ', Nat.cast_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, add_zero]
    rw [range_eq_Ico, sum_Ico_add' (fun m : ℕ => 1 / (m : ℝ) ^ 2) 0 p 1]
    rfl
  rw [e1, e2] at h
  exact h

/-- **Notebook lines 5274–5279 (Case III) and lines 5472–5473 (item (4)).** "Now, 1/(n+p)² = (1/n²)(1 +
p/n)^{−2} = Σ_{m=0}^{∞} (−1)^m (m+1) p^m/n^{m+2}"; "= Σ (1/n^m)(1 + p/n)^{−m} = Σ (1/n^m) Σ_{r=0}^{∞} (−1)^r
^{m+r−1}C_r p^r/n^r": the expansion of `(1 + x)^{−m}` for `|x| < 1`, with `m = k + 1`.

Classical: Newton's binomial series for a negative whole exponent.

*Faithfulness: FAITHFUL (the expansion the notebook uses, from the library). It is valid for `p < n`
only, which is why the notebook splits off the first `[p]` terms; the exchange of the summations over `n`
and `r` that follows is not formalized.* -/
theorem inverse_power_expansion (k : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun r : ℕ => (-1) ^ r * ((k + r).choose r : ℝ) * x ^ r) (1 / (1 + x) ^ (k + 1)) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) k (r := -x)
    (by rw [norm_neg, Real.norm_eq_abs]; exact hx)
  rw [sub_neg_eq_add] at h
  refine h.congr_fun ?_ |>.mono_left le_rfl
  intro r
  rw [add_comm k r, Nat.choose_symm_add, neg_pow]
  ring

/-- **Notebook lines 5286–5290, Case IV.** "If p ≠ q, p, q ∈ R⁺, q > p. We can write 1/((n+p)(n+q)) =
1/((n+q)²(1 + (p−q)/(n+q))) = (1/(n+q)²)(1 + (q−p)/(n+q) + (q−p)²/(n+q)² + …) if (n+q) > q − p or n > −p
(which is true)".

*Faithfulness: FAITHFUL.* -/
theorem case_IV_term {x p q : ℝ} (hp : 0 < x + p) (hpq : p < q) :
    HasSum (fun m : ℕ => (q - p) ^ m / (x + q) ^ (m + 2)) (1 / ((x + p) * (x + q))) := by
  have hq : 0 < x + q := by linarith
  have hr0 : 0 ≤ (q - p) / (x + q) := div_nonneg (by linarith) hq.le
  have hr1 : (q - p) / (x + q) < 1 := by rw [div_lt_one hq]; linarith
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (1 / (x + q) ^ 2)
  have e : (fun m : ℕ => 1 / (x + q) ^ 2 * ((q - p) / (x + q)) ^ m)
      = fun m : ℕ => (q - p) ^ m / (x + q) ^ (m + 2) := by
    funext m
    rw [div_pow, pow_add]
    field_simp
  have e2 : 1 / (x + q) ^ 2 * (1 - (q - p) / (x + q))⁻¹ = 1 / ((x + p) * (x + q)) := by
    have : 1 - (q - p) / (x + q) = (x + p) / (x + q) := by
      field_simp
      ring
    rw [this]
    field_simp
  rw [e, e2] at h
  exact h

end Rediscovery.V3.FactorialSeries4626
