import Mathlib
import Rediscovery.Volume2.L3516_LinearRecurrences

/-!
# Volume 3, lines 4197–4261: "Chapter 12. Series revisited" (Part 1: discrete series)

Notebook: `diary/volume_3/advanced_mathematics.md` lines 4197–4261 ("Part 2 Continuous Series" starts at line
4264, the next file).

**What it revisits.** Volume 2, lines 3995–4155 (`Volume2/L3516_LinearRecurrences.lean`, imported here): the
series in which each term depends on the `r` terms before it. That part of Volume 2 was written from the
back of the book forwards; this chapter is its fair copy in the order of the argument, as a list of
results without proofs. Every statement here is in Volume 2, except:

* the equation for the `b` as a matrix equation `KB = T` with the condition for `K` not to be singular
  (new; the condition is misstated: `K_condition`);
* the example `F_n = −F_{n−1} − F_{n−2}`, with `k = ω, ω²` (new; correct: `omega_example`).

What Volume 2 had and this chapter drops: the derivation of the equation for `k` (equation (i)), the
condition for a G.P., and the L'Hospital argument for the limit of `T_n/T_{n−1}` (only its conclusion is
kept, and the conclusion is wrong in the same way as there).

Notation as in Volume 2's file:

| Notebook | Meaning | Lean |
|---|---|---|
| `T_n = Σ_{i=1}^{r} a_i T_{n−i}` | the rule | `Rule a U` (Volume 2), `a j` for `a_{j+1}` |
| `T_n = Σ b_i k_iⁿ` | the general form | `T b k n` (Volume 2) |
| `a_r + a_{r−1}x + … + a_1x^{r−1} − x^r = 0` | the equation for the `k` | `IsRoot a x` (Volume 2) |
| `K`, `B`, `T` | the matrix `(k_i^j)`, `j = 1 … r`; the column of the `b_i`; the column `T_1, …, T_r` | `Kmat k`, `b`, `fun j => T b k (j+1)` |
| `ω` | a cube root of unity other than 1 | `ω` with `ω² + ω + 1 = 0` |
-/

namespace Rediscovery.V3.Series3732

open Finset Filter Topology
open Rediscovery.V2.Recurrences (T Rule IsRoot)

section General

variable {K : Type*} [Field K] {r : ℕ}

/-! ## The general form and the `a` in terms of the `k` (lines 4198–4202) -/

/-- **Notebook lines 4198–4199 (`page94.jpg`), CORRECTED.** "If T_n = Σ_{i=1}^{r} a_i T_{n−i} then,
T_n = Σ_{i=1}^{r} b_i k_iⁿ": true when the equation for the `k` has `r` distinct solutions. As in Volume 2
(line 4128), the condition is not in the statement; this time it appears a few lines below, as the condition
for `K` not to be singular.

*Faithfulness: CORRECTED (condition added). No proof here or in Volume 2; this is Volume 2's
`general_form`, proved from the library (Vandermonde).* -/
theorem general_form {a k : Fin r → K} (hk : Function.Injective k) (hroot : ∀ m, IsRoot a (k m))
    {U : ℕ → K} (hU : Rule a U) : ∃ b : Fin r → K, ∀ n, U n = T b k n :=
  Rediscovery.V2.Recurrences.general_form hk hroot hU

/-- **Notebook lines 4201–4202 (`page94.jpg`).** "such that a_m = (−1)^{m−1} Σ k_{m₁}k_{m₂}…k_{m_m},
m = 1, 2, … r": with the `a` equal to the signed sums of the products of the `k` taken `m` at a time, every
`k` satisfies the equation for `k` (Vieta's formulas). Volume 2, lines 4095–4110.

*Faithfulness: STATEMENT ONLY (Volume 2's `vieta_general`, from the library).* -/
theorem vieta (k : Fin r → K) (m : Fin r) :
    IsRoot (fun j : Fin r => (-1) ^ (j : ℕ) * (Finset.univ.val.map k).esymm ((j : ℕ) + 1)) (k m) :=
  Rediscovery.V2.Recurrences.vieta_general k m

/-- The statement of lines 4198–4202 read the other way, where no condition is needed: for any `k` and `b`,
the series `Σ b_i k_iⁿ` obeys the rule whose `a_m` are those signed sums.

*Faithfulness: STATEMENT ONLY (Volume 2's `rule_of_roots` and `vieta_general`).* -/
theorem series_of_k (b k : Fin r → K) :
    Rule (fun j : Fin r => (-1) ^ (j : ℕ) * (Finset.univ.val.map k).esymm ((j : ℕ) + 1)) (T b k) :=
  Rediscovery.V2.Recurrences.rule_of_roots b (vieta k)

/-! ## The matrix equation `KB = T` (lines 4204–4206) -/

/-- **Notebook line 4204.** The matrix `K` with rows `(k_1^j, k_2^j, …, k_r^j)`, `j = 1, …, r`. -/
def Kmat (k : Fin r → K) : Matrix (Fin r) (Fin r) K := Matrix.of fun j i => k i ^ ((j : ℕ) + 1)

/-- **Notebook line 4204 (`page94.jpg`).** "[k_i^j]·[b_1, …, b_r]ᵀ = [T_1, …, T_r]ᵀ or KB = T": the
first `r` terms of `Σ b_i k_iⁿ` written as one matrix equation.

*Faithfulness: FAITHFUL.* -/
theorem KB_eq_T (b k : Fin r → K) : (Kmat k).mulVec b = fun j : Fin r => T b k ((j : ℕ) + 1) := by
  funext j
  simp only [Kmat, Matrix.mulVec, dotProduct, Matrix.of_apply, T]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The determinant of `K` is the product of the `k_i` times Vandermonde's determinant of the `k_i`. -/
theorem det_Kmat (k : Fin r → K) : (Kmat k).det = (∏ i, k i) * (Matrix.vandermonde k).det := by
  have h : Kmat k = (Matrix.vandermonde k).transpose * Matrix.diagonal k := by
    ext j i
    rw [Matrix.mul_diagonal]
    simp [Kmat, Matrix.vandermonde_apply, pow_succ]
  rw [h, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, mul_comm]

/-- **Notebook lines 4205–4206 (`page94.jpg`), CORRECTED.** "provided K is not a singular matrix. (k_i ≠ 1 ∀ i
and k_i ≠ k_j, if i ≠ j)".

`K` is not singular exactly when no `k_i` is **0** and the `k_i` are distinct. The page has "k_i ≠ 1"; a `k_i`
equal to 1 does no harm (`K_condition_examples`).

*Faithfulness: CORRECTED (`0` for `1`). The notebook gives no proof; from the library (Vandermonde's
determinant).* -/
theorem K_condition (k : Fin r → K) :
    (Kmat k).det ≠ 0 ↔ (∀ i, k i ≠ 0) ∧ Function.Injective k := by
  rw [det_Kmat, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Matrix.det_vandermonde_ne_zero_iff]
  simp

/-- With `r = 1`: `k_1 = 1` gives `K = [1]`, not singular; `k_1 = 0` gives `K = [0]`, singular although
`k_1 ≠ 1`. -/
theorem K_condition_examples :
    (Kmat (fun _ : Fin 1 => (1 : ℚ))).det ≠ 0 ∧ (Kmat (fun _ : Fin 1 => (0 : ℚ))).det = 0 := by
  constructor
  · rw [K_condition]
    exact ⟨fun _ => one_ne_zero, fun i j _ => Subsingleton.elim i j⟩
  · rw [det_Kmat]
    simp

/-- **Notebook lines 4204–4206.** "KB = T provided K is not a singular matrix": when the `k_i` are distinct
and none is 0, there are `b_i` fitting any given first terms `T_1, …, T_r`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the solution is `B = K⁻¹T`).* -/
theorem exists_b {k : Fin r → K} (h0 : ∀ i, k i ≠ 0) (hk : Function.Injective k) (t : Fin r → K) :
    ∃ b : Fin r → K, ∀ j : Fin r, T b k ((j : ℕ) + 1) = t j := by
  have hdet : IsUnit (Kmat k).det := ((K_condition k).mpr ⟨h0, hk⟩).isUnit
  refine ⟨(Kmat k)⁻¹.mulVec t, fun j => ?_⟩
  have h := congrFun (KB_eq_T ((Kmat k)⁻¹.mulVec t) k) j
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] at h
  exact h.symm

/-! ## The example with `ω` (lines 4210–4216) -/

/-- **Notebook lines 4214–4215 (`page94.jpg`).** "for e.g. if F_n = −F_{n−1} − F_{n−2} (F_1 = F_2 = 1) Then,
k_1 = ω, k_2 = ω²": `ω` and `ω²` are the solutions of the equation for `k`, `x² = −x − 1`.

*Faithfulness: FAITHFUL.* -/
theorem omega_roots {ω : K} (h : ω ^ 2 + ω + 1 = 0) :
    IsRoot ![(-1 : K), -1] ω ∧ IsRoot ![(-1 : K), -1] (ω ^ 2) := by
  unfold IsRoot
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
  constructor
  · norm_num
    linear_combination h
  · norm_num
    linear_combination (ω ^ 2 - ω + 1) * h

/-- **Notebook lines 4214–4216 (`page94.jpg`).** "So, k_1, …, k_r may be imaginary, for e.g. if F_n = −F_{n−1}
− F_{n−2} (F_1 = F_2 = 1) Then, k_1 = ω, k_2 = ω², b_1 = b_2 = −1 ∴ F_n = −(ωⁿ + ω^{2n})."

Correct. (The series is `1, 1, −2, 1, 1, −2, …`.) Not in Volume 2, which only remarked that the `k` may not
be real.

*Faithfulness: FAITHFUL, DETAIL ADDED (the notebook states the result; it is checked for `F_1`, `F_2` and
carried on by the rule).* -/
theorem omega_example {ω : K} (h : ω ^ 2 + ω + 1 = 0) {F : ℕ → K} (h1 : F 1 = 1) (h2 : F 2 = 1)
    (hrec : ∀ n, 1 ≤ n → F (n + 2) = -F (n + 1) - F n) :
    ∀ n, 1 ≤ n → F n = -(ω ^ n + ω ^ (2 * n)) := by
  have key : ∀ n, 1 ≤ n →
      F n = -(ω ^ n + ω ^ (2 * n)) ∧ F (n + 1) = -(ω ^ (n + 1) + ω ^ (2 * (n + 1))) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨?_, ?_⟩
      · rw [h1]
        linear_combination h
      · rw [h2]
        linear_combination (ω ^ 2 - ω + 1) * h
    | succ n hn ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec n hn, ih.1, ih.2]
      linear_combination (ω ^ n + ω ^ (2 * n) * (ω ^ 2 - ω + 1)) * h
  exact fun n hn => (key n hn).1

/-- The example in the general form: `F_n = b_1k_1ⁿ + b_2k_2ⁿ` with `k = (ω, ω²)`, `b = (−1, −1)`. -/
theorem omega_example_T (ω : K) (n : ℕ) : T ![(-1 : K), -1] ![ω, ω ^ 2] n = -(ω ^ n + ω ^ (2 * n)) := by
  unfold T
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← pow_mul]
  ring

end General

/-- Such an `ω` exists among the complex numbers: `ω = −1/2 + (√3/2)·i`. -/
theorem omega_exists : ∃ ω : ℂ, ω ^ 2 + ω + 1 = 0 := by
  refine ⟨⟨-1 / 2, Real.sqrt 3 / 2⟩, ?_⟩
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
    nlinarith
  · simp only [pow_two, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
    ring

/-! ## "Properties" (lines 4221–4261) -/

/-- **Notebook line 4221 (`page94.jpg`), Property 1, CORRECTED.** "Lt_{n→∞} T_n/T_{n−1} = k_m, where
1 ≤ m ≤ r since m has no preference."

The limit, when there is one `k` of greatest size, is that `k` (Volume 2's `ratio_tendsto_dominant`); `m`
does have a preference. And there may be no limit at all: the notebook's own example on the facing page
(`ratio_no_limit`).

*Faithfulness: CORRECTED (as in Volume 2, lines 4064–4091, where the argument by L'Hospital's theorem is
given; here only the conclusion).* -/
theorem property_1 {r : ℕ} (b k : Fin r → ℝ) (m₀ : Fin r) (hb : b m₀ ≠ 0) (hk0 : k m₀ ≠ 0)
    (hdom : ∀ m, m ≠ m₀ → |k m| < |k m₀|) :
    Tendsto (fun n => T b k (n + 1) / T b k n) atTop (𝓝 (k m₀)) :=
  Rediscovery.V2.Recurrences.ratio_tendsto_dominant b k m₀ hb hk0 hdom

/-- The series of the `ω` example, `1, 1, −2, 1, 1, −2, …` (from `F_1`), as real numbers. -/
noncomputable def u (n : ℕ) : ℝ := if n % 3 = 0 then -2 else 1

/-- It is the notebook's series: `F_1 = F_2 = 1` and `F_n = −F_{n−1} − F_{n−2}`. -/
theorem u_spec : u 1 = 1 ∧ u 2 = 1 ∧ ∀ n, u (n + 2) = -u (n + 1) - u n := by
  refine ⟨by unfold u; norm_num, by unfold u; norm_num, ?_⟩
  intro n
  unfold u
  have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h | h | h
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
    norm_num
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    norm_num
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    norm_num

/-- **Property 1 fails for the notebook's own example.** For `F_n = −F_{n−1} − F_{n−2}`, `F_1 = F_2 = 1`, the
ratios `F_{n+1}/F_n` run `1, −2, −1/2, 1, −2, −1/2, …` and have no limit: `ω` and `ω²` have the same size, so
neither prevails. -/
theorem ratio_no_limit : ¬ ∃ L : ℝ, Tendsto (fun n => u (n + 1) / u n) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have h1 : Tendsto (fun j : ℕ => u (3 * j + 1 + 1) / u (3 * j + 1)) atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_mono (fun j => by omega : ∀ j : ℕ, j ≤ 3 * j + 1) tendsto_id)
  have h2 : Tendsto (fun j : ℕ => u (3 * j + 2 + 1) / u (3 * j + 2)) atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_mono (fun j => by omega : ∀ j : ℕ, j ≤ 3 * j + 2) tendsto_id)
  have e1 : (fun j : ℕ => u (3 * j + 1 + 1) / u (3 * j + 1)) = fun _ => 1 := by
    funext j
    unfold u
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    norm_num
  have e2 : (fun j : ℕ => u (3 * j + 2 + 1) / u (3 * j + 2)) = fun _ => -2 := by
    funext j
    unfold u
    rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    norm_num
  rw [e1] at h1
  rw [e2] at h2
  have hL1 := tendsto_nhds_unique h1 tendsto_const_nhds
  have hL2 := tendsto_nhds_unique h2 tendsto_const_nhds
  linarith

section Extra

variable {K : Type*} [Field K] {r : ℕ}

/-- **Notebook lines 4226–4231 (`page94.jpg`), CORRECTED, for order 1.** "If the series is as T_n =
Σ_{m=1}^{r} a_m T_{n−m} + f(n) then T_n = Σ_{m=1}^{r} b_m k_mⁿ + R_n where R_n = f(n)T_1 + f(n−1)T_2 + … +
f(1)T_n = Σ_{m=1}^{n} f(n+1−m)T_m = Σ_{m=1}^{n} (f(n+1−m) Σ_{a=1}^{r} b_a k_a^m)."

The same formula as Volume 2, line 4049; the page confirms that the series multiplying `f` is written with the
same `b` as the first part. That is right only when the first part is the "unit" series (first terms
`0, …, 0, 1`, the series of the "Related concept" at line 3861); in general it is false (`R_formula_fails`).
For order 1 the correct statement is `T_n = T_0·kⁿ + f(n) + f(n−1)k + … + f(1)k^{n−1}`.

*Faithfulness: CORRECTED (Volume 2's `extra_f_order_one`; the correct formula for order `r`, with the unit
series in `R_n`, is not formalized).* -/
theorem extra_f_order_one (κ : K) (f U : ℕ → K) (hU : ∀ n, U (n + 1) = κ * U n + f (n + 1)) (n : ℕ) :
    U n = U 0 * κ ^ n + ∑ i ∈ range n, f (n - i) * κ ^ i :=
  Rediscovery.V2.Recurrences.extra_f_order_one κ f U hU n

/-- **The formula for `R_n` as written is false.** Order 1, `T_n = 2T_{n−1} + 1`, `T_0 = 3`: `T_1 = 7`, and
the formula gives `6 + 6 = 12`. (Volume 2's example.) -/
theorem R_formula_fails : (2 * 3 + 1 : ℚ) ≠ 3 * 2 ^ 1 + ∑ m ∈ Finset.Icc 1 1, 1 * (3 * 2 ^ m) :=
  Rediscovery.V2.Recurrences.line_3567_as_written_false

/-- **Notebook lines 4236–4246.** "1. If f(n) = a = constant then R_n = Σ_{m=1}^{n} (a Σ_{p=1}^{r} b_p k_p^m)
= a Σ_m Σ_p b_p k_p^m ∴ T_n − T_{n−1} = Σ b_m k_mⁿ − Σ b_m k_m^{n−1} + a[…] = Σ b_m k_m^{n−1}(k_m − 1) + a Σ_p
b_p k_pⁿ = Σ b_m k_m^{n−1}[k_m(1 + a) − 1]."

*Faithfulness: FAITHFUL for the algebra (Volume 2's `constant_f_difference`). The expression it starts from
is the formula for `R_n` above.* -/
theorem constant_f_difference (b k : Fin r → K) (a : K) (n : ℕ) :
    (T b k (n + 1) + a * ∑ m ∈ Finset.Icc 1 (n + 1), T b k m) - (T b k n + a * ∑ m ∈ Finset.Icc 1 n, T b k m)
      = ∑ m, b m * k m ^ n * (k m * (1 + a) - 1) :=
  Rediscovery.V2.Recurrences.constant_f_difference b k a n

/-- **Notebook lines 4247–4253.** "If ⟨T_n⟩ is an A.P., RHS must be constant ≠ 0 ∴ k_m = 1
or 0 (all k's shouldn't be 0) ∴ T_n − T_{n−1} = Σ b_m k_m a = d (constant) (∵ k_m^{n−1} = k_m if k_m = 1,
0)": when every `k_m` is 0 or 1 the difference is the constant `a·Σ b_m k_m` (from the second difference
on).

*Faithfulness: FAITHFUL for this direction (Volume 2's `ap_difference`). The "must be" is false:
`ap_converse_fails`.* -/
theorem ap_difference (b : Fin r → K) {k : Fin r → K} (h01 : ∀ m, k m = 0 ∨ k m = 1) (a : K) (n : ℕ) :
    ∑ m, b m * k m ^ (n + 1) * (k m * (1 + a) - 1) = a * ∑ m, b m * k m :=
  Rediscovery.V2.Recurrences.ap_difference b h01 a n

/-- **Notebook lines 4254–4257, CORRECTED.** "Thus, T_n = T_0 + nd = Σ b_m + n·a·Σ b_m k_m
= C + nd where C = T_0."

For `n ≥ 1` the value is `Σ b_m k_m + n·a·Σ b_m k_m`: the constant is `Σ b_m k_m`, not `T_0 = Σ b_m`. The two
differ by the `b_m` that belong to `k_m = 0`, which contribute to `T_0` only (`ap_formula_fails`).

*Faithfulness: CORRECTED.* -/
theorem ap_closed_form (b : Fin r → K) {k : Fin r → K} (h01 : ∀ m, k m = 0 ∨ k m = 1) (a : K) {n : ℕ}
    (hn : 1 ≤ n) :
    T b k n + a * ∑ m ∈ Icc 1 n, T b k m = (∑ m, b m * k m) + n * (a * ∑ m, b m * k m) := by
  have hT : ∀ j, 1 ≤ j → T b k j = ∑ m, b m * k m := by
    intro j hj
    unfold T
    refine sum_congr rfl fun m _ => ?_
    rcases h01 m with h | h
    · rw [h, zero_pow (by omega)]
    · rw [h, one_pow]
  rw [hT n hn, sum_congr rfl fun m hm => hT m (mem_Icc.mp hm).1, sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul]
  ring

end Extra

/-- **The closed form of line 4255 as written fails** when some `k_m = 0`: `r = 1`, `k_1 = 0`, `b_1 = 1`,
`a = 1`: the series is `1, 0, 0, …` (`T_0 = 1`, then `0`), and "Σ b_m + n·a·Σ b_m k_m" is 1 for every `n`. -/
theorem ap_formula_fails :
    T ![(1 : ℚ)] ![0] 1 + 1 * ∑ m ∈ Icc 1 1, T ![(1 : ℚ)] ![0] m = 0
      ∧ (∑ m : Fin 1, ![(1 : ℚ)] m) + 1 * (1 * ∑ m : Fin 1, ![(1 : ℚ)] m * ![(0 : ℚ)] m) = 1 := by
  constructor <;> simp [T]

/-- **"∴ k_m = 1 or 0" (line 4251) is not forced.** The term of `k_m` also drops out of the difference when
`k_m(1 + a) − 1 = 0`, that is `k_m = 1/(1 + a)`. With `a = 1`, `k = (1, 1/2)`, `b = (1, 1)` the difference of
line 4246 is 1 for every `n` (the series is `n + 2`, an A.P.), although `k_2 = 1/2` is neither 0 nor 1. -/
theorem ap_converse_fails (n : ℕ) :
    (T ![(1 : ℚ), 1] ![1, 1 / 2] (n + 1) + 1 * ∑ m ∈ Finset.Icc 1 (n + 1), T ![(1 : ℚ), 1] ![1, 1 / 2] m)
      - (T ![(1 : ℚ), 1] ![1, 1 / 2] n + 1 * ∑ m ∈ Finset.Icc 1 n, T ![(1 : ℚ), 1] ![1, 1 / 2] m) = 1 := by
  rw [Rediscovery.V2.Recurrences.constant_f_difference]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

end Rediscovery.V3.Series3732
