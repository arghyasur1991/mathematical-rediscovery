import Mathlib
import Rediscovery.Volume2.L3516_LinearRecurrences

/-!
# Volume 3, lines 3845–3914: "Related concept" (the reciprocal of a polynomial as a series)

Notebook: `diary/volume_3/advanced_mathematics.md` lines 3845–3914, inside "Chapter − 11. Partition function".
A footnote "* or KB = M" stands in its top margin.

The passage tries to get a closed formula for `P(m)` out of Euler's product: expand
`1/f(x) = Σ T_k x^k` for a polynomial `f`, find the rule the `T_k` obey, "identify this with series given in
previous diary" (Volume 2, lines 3995–4155: `Volume2/L3516_LinearRecurrences.lean`, imported here), and so
write `T_m = Σ b_r k_r^m` with the `k_r` the reciprocals of the roots of `f`. For
`f(x) = (1−x)(1−x²)…(1−xⁿ)` this would give `P(m)`. The notebook then notes that the formula fails, because
the roots are repeated ("Thus these formulas are not real"), and stops ("To be contd.").

| Notebook | Meaning | Lean |
|---|---|---|
| `f(x) = Σ_{m=0}^{n} a_m x^m` | a polynomial (here: any power series whose coefficients vanish after `a_n`) | `f`, `a f m` |
| `T_k` | the coefficients of `1/f(x) = Σ T_k x^k` | `Tc f k` |
| `T_k′` | the coefficients of the product `f(x)·Σ T_k x^k` | the left side of `T_prime` |
| `a_r′ = −a_r/a_0` | the coefficients of the rule for `T` | `fun j : Fin n => -(a f (j+1) / a f 0)` |
| `k_1, …, k_n`; `b_1, …, b_n` | the constants of the "general formula" `T_m = Σ b_r k_r^m` | `k b : Fin n → K` |
| `K`, `B` | the matrix `(k_r^j)` and the column of the `b_r` | `Matrix.of fun j r => k r ^ (j+1)` |
| `n′ = n(n+1)/2` | the degree of `(1−x)(1−x²)…(1−xⁿ)` | `natDegree_fProd` |
-/

namespace Rediscovery.V3.Reciprocal3395

open Finset
open Rediscovery.V2.Recurrences (Rule IsRoot)

section Coefficients

variable {K : Type*} [Field K]

/-- **Notebook line 3846.** `a_m`: the coefficients of `f(x) = Σ a_m x^m`. -/
noncomputable def a (f : PowerSeries K) (m : ℕ) : K := PowerSeries.coeff m f

/-- **Notebook lines 3846–3847.** `T_k`: "Let 1/Σ a_m x^m = Σ_{k=0}^{∞} T_k x^k". -/
noncomputable def Tc (f : PowerSeries K) (k : ℕ) : K := PowerSeries.coeff k f⁻¹

/-- **Notebook lines 3848–3851 (`page86.jpg`).** "On simplification, we can write 1 = Σ T_k′ x^k, where
T_k′ = a_0T_k + a_1T_{k−1} + … + a_nT_{k−n}. Since T_0′ = 1, T_k′ = 0 ∀ k > 0": multiply the series for `1/f`
by `f` and compare coefficients. (The sum is written to `k`; for a polynomial of degree `n` the terms after
`a_n` are zero, and the notebook's terms with index below 0 do not occur.)

*Faithfulness: FAITHFUL.* -/
theorem T_prime (f : PowerSeries K) (h0 : a f 0 ≠ 0) (k : ℕ) :
    ∑ j ∈ range (k + 1), a f j * Tc f (k - j) = if k = 0 then 1 else 0 := by
  have hc : PowerSeries.constantCoeff f ≠ 0 := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f hc
  have hk := congrArg (PowerSeries.coeff k) h
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hk
  exact hk

/-- `T_0 = 1/a_0`. -/
theorem T_zero (f : PowerSeries K) (h0 : a f 0 ≠ 0) : Tc f 0 = 1 / a f 0 := by
  have h := T_prime f h0 0
  rw [zero_add, sum_range_one, ite_eq_left rfl] at h
  rw [eq_div_iff h0]
  linear_combination h

/-- **Notebook lines 3852–3855 (`page86.jpg`).** "∴ we can write T_k = −((a_1/a_0)T_{k−1} + (a_2/a_0)T_{k−2}
+ … + (a_n/a_0)T_{k−n})", for `k > 0`. Here with the sum running to `k`.

*Faithfulness: FAITHFUL (solve `T_k′ = 0` for `T_k`).* -/
theorem T_rec (f : PowerSeries K) (h0 : a f 0 ≠ 0) {k : ℕ} (hk : 0 < k) :
    Tc f k = -∑ j ∈ Icc 1 k, a f j / a f 0 * Tc f (k - j) := by
  have h := T_prime f h0 k
  rw [ite_eq_right (by omega), Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)] at h
  have hI : Ico (0 + 1) (k + 1) = Icc 1 k := by
    ext j
    simp only [mem_Ico, mem_Icc]
    omega
  rw [hI, Nat.sub_zero] at h
  have hs : ∑ j ∈ Icc 1 k, a f j / a f 0 * Tc f (k - j) = (∑ j ∈ Icc 1 k, a f j * Tc f (k - j)) / a f 0 := by
    rw [Finset.sum_div]
    exact sum_congr rfl fun j _ => by ring
  rw [hs, eq_neg_iff_add_eq_zero, ← mul_right_inj' h0]
  rw [mul_zero, mul_add, mul_div_cancel₀ _ h0]
  exact h

/-- The same with the sum running over `r = 1, …, n`, as the notebook writes it, for a polynomial of degree
at most `n`. A term whose index `k − r` would be negative is `0`. -/
theorem T_rec_n (f : PowerSeries K) (h0 : a f 0 ≠ 0) {n : ℕ} (hdeg : ∀ j, n < j → a f j = 0) {k : ℕ}
    (hk : 0 < k) :
    Tc f k = -∑ r ∈ Icc 1 n, a f r / a f 0 * (if r ≤ k then Tc f (k - r) else 0) := by
  rw [T_rec f h0 hk]
  congr 1
  have h1 : ∑ j ∈ Icc 1 k, a f j / a f 0 * Tc f (k - j)
      = ∑ j ∈ Icc 1 k, a f j / a f 0 * (if j ≤ k then Tc f (k - j) else 0) :=
    sum_congr rfl fun j hj => by rw [ite_eq_left (mem_Icc.mp hj).2]
  rw [h1]
  have hbig1 : ∑ j ∈ Icc 1 k, a f j / a f 0 * (if j ≤ k then Tc f (k - j) else 0)
      = ∑ j ∈ Icc 1 (max n k), a f j / a f 0 * (if j ≤ k then Tc f (k - j) else 0) := by
    apply sum_subset (Icc_subset_Icc le_rfl (le_max_right n k))
    intro j hj hnj
    rw [mem_Icc] at hj hnj
    rw [ite_eq_right (by omega), mul_zero]
  have hbig2 : ∑ j ∈ Icc 1 n, a f j / a f 0 * (if j ≤ k then Tc f (k - j) else 0)
      = ∑ j ∈ Icc 1 (max n k), a f j / a f 0 * (if j ≤ k then Tc f (k - j) else 0) := by
    apply sum_subset (Icc_subset_Icc le_rfl (le_max_left n k))
    intro j hj hnj
    rw [mem_Icc] at hj hnj
    rw [hdeg j (by omega), zero_div, zero_mul]
  rw [hbig1, hbig2]

/-- A sum over `r = 1, …, n` as a sum over `j = 0, …, n − 1` with `r = j + 1`. -/
theorem sum_Icc_one_eq (n : ℕ) (F : ℕ → K) : ∑ r ∈ Icc 1 n, F r = ∑ j : Fin n, F ((j : ℕ) + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => F (j + 1)) n]
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), sum_range_succ, ih]

/-- **Notebook lines 3858–3859 (`page86.jpg`).** "let −a_r/a_0 = a_r′ ∴ T_m = Σ_{r=1}^{n} a_r′ T_{m−r}": the
coefficients of `1/f` obey a rule of the kind studied in Volume 2 (lines 4123–4127), with "degree of
dependency" `n`. In Volume 2's form: `T_{N+n} = a_1′T_{N+n−1} + … + a_n′T_N` for every `N ≥ 0`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the bookkeeping of the indices; `n ≥ 1`).* -/
theorem rule_of_reciprocal (f : PowerSeries K) (h0 : a f 0 ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hdeg : ∀ j, n < j → a f j = 0) :
    Rule (fun j : Fin n => -(a f ((j : ℕ) + 1) / a f 0)) (Tc f) := by
  intro N
  rw [T_rec_n f h0 hdeg (show 0 < N + n by omega), sum_Icc_one_eq, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hj := j.isLt
  rw [ite_eq_left (by omega), show N + n - ((j : ℕ) + 1) = N + n - 1 - (j : ℕ) by omega]
  ring

/-- **Notebook lines 3860–3865 (`page86.jpg`).** "Identifying this with series given in previous diary, we
can write, if T_1 = T_2 = … = T_{n−1} = 0, T_n = 1 and T_m = Σ_{r=1}^{n} a_r′ T_{m−r}, ∀ m > n": the series of
Volume 2 starts at index 1 with `n` given terms, so the coefficients of `1/f` are moved up by `n` places. -/
noncomputable def shifted (f : PowerSeries K) (n m : ℕ) : K := if m < n then 0 else Tc f (m - n)

/-- **Notebook line 3861.** "T_1 = T_2 = … = T_{n−1} = 0, T_n = 1", for the series moved up by `n` places,
when `a_0 = 1` (as it is for `(1−x)(1−x²)…(1−xⁿ)`; in general `T_n = 1/a_0`).

*Faithfulness: FAITHFUL, DETAIL ADDED (the condition `a_0 = 1`, which the notebook does not state).* -/
theorem shifted_initial (f : PowerSeries K) (h1 : a f 0 = 1) (n : ℕ) :
    (∀ j < n, shifted f n j = 0) ∧ shifted f n n = 1 := by
  constructor
  · intro j hj
    unfold shifted
    rw [ite_eq_left hj]
  · unfold shifted
    rw [ite_eq_right (lt_irrefl n), Nat.sub_self, T_zero f (by rw [h1]; exact one_ne_zero), h1, div_one]

/-- **Notebook line 3865.** "T_m = Σ_{r=1}^{n} a_r′ T_{m−r}, ∀ m > n", for the series moved up by `n` places.

*Faithfulness: FAITHFUL, DETAIL ADDED.* -/
theorem shifted_rule (f : PowerSeries K) (h0 : a f 0 ≠ 0) {n : ℕ} (hdeg : ∀ j, n < j → a f j = 0) {m : ℕ}
    (hm : n < m) :
    shifted f n m = ∑ r ∈ Icc 1 n, -(a f r / a f 0) * shifted f n (m - r) := by
  unfold shifted
  rw [ite_eq_right (by omega), T_rec_n f h0 hdeg (show 0 < m - n by omega), ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_Icc] at hr
  by_cases h : r ≤ m - n
  · rw [ite_eq_left h, ite_eq_right (by omega), show m - n - r = m - r - n by omega]
    ring
  · rw [ite_eq_right h, ite_eq_left (by omega)]
    ring

/-- **Notebook lines 3867–3869 (`page86.jpg`).** "Where k_1, k_2, …, k_n are the solutions of eqⁿ
a_n′ + a_{n−1}′x + a_{n−2}′x² + … + a_1′x^{n−1} − xⁿ = 0 or, a_0xⁿ + a_1x^{n−1} + … + a_n = 0 … (1)": the
equation for `k` of Volume 2 (line 4153), with `a_r′ = −a_r/a_0`, is equation (1).

*Faithfulness: FAITHFUL (multiply by `−a_0`).* -/
theorem equation_1_iff (f : PowerSeries K) (h0 : a f 0 ≠ 0) (n : ℕ) (x : K) :
    IsRoot (fun j : Fin n => -(a f ((j : ℕ) + 1) / a f 0)) x
      ↔ ∑ j ∈ range (n + 1), a f j * x ^ (n - j) = 0 := by
  unfold IsRoot
  rw [Fin.sum_univ_eq_sum_range (fun j => -(a f (j + 1) / a f 0) * x ^ (n - 1 - j)) n]
  have hS : ∑ j ∈ range n, -(a f (j + 1) / a f 0) * x ^ (n - 1 - j)
      = -(∑ j ∈ range n, a f (j + 1) * x ^ (n - 1 - j)) / a f 0 := by
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hR : ∑ j ∈ range (n + 1), a f j * x ^ (n - j)
      = (∑ j ∈ range n, a f (j + 1) * x ^ (n - 1 - j)) + a f 0 * x ^ n := by
    rw [sum_range_succ', Nat.sub_zero]
    congr 1
    exact sum_congr rfl fun j _ => by rw [show n - (j + 1) = n - 1 - j by omega]
  rw [hS, hR]
  constructor
  · intro h
    rw [h]
    field_simp
    ring
  · intro h
    rw [eq_div_iff h0]
    linear_combination h

/-- **Notebook lines 3870–3872 (`page86.jpg`).** "Now, f(x) = a_0 + a_1x + … + a_nxⁿ. If y = 1/x, we can
write f(y) = f(1/x) = (1/xⁿ)(a_0xⁿ + a_1x^{n−1} + … + a_n)."

*Faithfulness: FAITHFUL.* -/
theorem f_at_reciprocal (c : ℕ → K) (n : ℕ) {x : K} (hx : x ≠ 0) :
    ∑ j ∈ range (n + 1), c j * (1 / x) ^ j = 1 / x ^ n * ∑ j ∈ range (n + 1), c j * x ^ (n - j) := by
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := by
    have := mem_range.mp hj
    omega
  have hpow : x ^ n = x ^ j * x ^ (n - j) := by rw [← pow_add, Nat.add_sub_cancel' hjn]
  rw [hpow, one_div_pow]
  field_simp

/-- **Notebook lines 3873–3876 (`page86.jpg`).** "Hence, if k_1, k_2, …, k_n are solutions of (1), then
1/k_1, 1/k_2, …, 1/k_n are solutions of f(x) = 0. Thus reciprocals of solutions of f(x) = 0 gives k_1, k_2,
…, k_n." (For `k ≠ 0`, which holds when `a_n ≠ 0`.)

*Faithfulness: FAITHFUL, DETAIL ADDED (`k ≠ 0`).* -/
theorem reciprocal_is_root (c : ℕ → K) (n : ℕ) {k : K} (hk : k ≠ 0)
    (h : ∑ j ∈ range (n + 1), c j * k ^ (n - j) = 0) : ∑ j ∈ range (n + 1), c j * (1 / k) ^ j = 0 := by
  rw [f_at_reciprocal c n hk, h, mul_zero]

/-- **Notebook line 3866, "General formula: T_m = Σ_{r=1}^{n} b_r k_r^m", CORRECTED.** True when equation (1)
has `n` distinct solutions `k_1, …, k_n`; then the `b_r` exist and are unique. With a repeated solution it is
false (Volume 2, `general_form_fails_for_repeated_root`; here `formulas_fail_example`). The notebook states it
without the condition and then finds the condition itself (line 3913, `K_singular`).

*Faithfulness: CORRECTED (condition added). No proof in the notebook ("identifying this with series given in
previous diary"); proved from Volume 2's `general_form`, whose proof is from the library (Vandermonde).* -/
theorem general_formula (f : PowerSeries K) (h0 : a f 0 ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hdeg : ∀ j, n < j → a f j = 0) {k : Fin n → K} (hk : Function.Injective k)
    (hroot : ∀ r, ∑ j ∈ range (n + 1), a f j * k r ^ (n - j) = 0) :
    ∃ b : Fin n → K, ∀ m, Tc f m = ∑ r, b r * k r ^ m := by
  obtain ⟨b, hb⟩ := Rediscovery.V2.Recurrences.general_form hk
    (fun r => (equation_1_iff f h0 n (k r)).mpr (hroot r)) (rule_of_reciprocal f h0 hn hdeg)
  exact ⟨b, fun m => hb m⟩

/-- **Notebook lines 3884–3891 and 3913.** "Values of b_1, b_2, … b_n are obtained by
solving the eqⁿ Σ b_r k_r = 0 … Σ b_r k_r^{n−1} = 0, Σ b_r k_rⁿ = 1 or [K][B] = [0, 0, …, 1]"; "Note: All these
formulas fail when K is a singular matrix … (As when k_{r1} = k_{r2} = 1, K is singular)": if two of the `k`
are equal, the matrix `K = (k_r^j)` has two equal columns and its determinant is 0.

*Faithfulness: FAITHFUL (the notebook's own remark).* -/
theorem K_singular {n : ℕ} (k : Fin n → K) {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂) (h : k r₁ = k r₂) :
    (Matrix.of fun (j r : Fin n) => k r ^ ((j : ℕ) + 1)).det = 0 :=
  Matrix.det_zero_of_column_eq hne fun j => by simp [h]

end Coefficients

/-! ## "In our present context": `f(x) = (1−x)(1−x²)…(1−xⁿ)` (lines 3893–3914) -/

open Polynomial in
/-- **Notebook line 3893.** "let f(x) = (1−x)(1−x²)…(1−xⁿ)". -/
noncomputable def fProd (n : ℕ) : Polynomial ℤ := ∏ i ∈ Icc 1 n, (1 - X ^ i)

open Polynomial in
/-- **Notebook lines 3894–3895.** "= Σ_{m=0}^{n(n+1)/2} a_m x^m; let n′ = n(n+1)/2": the degree of
`(1−x)(1−x²)…(1−xⁿ)` is `1 + 2 + … + n`.

*Faithfulness: STATEMENT ONLY (stated; the degrees of the factors add up).* -/
theorem natDegree_fProd (n : ℕ) : (fProd n).natDegree = n * (n + 1) / 2 := by
  have hdeg : ∀ i : ℕ, 1 ≤ i → ((1 : Polynomial ℤ) - X ^ i).natDegree = i := by
    intro i _
    rw [← neg_sub, natDegree_neg, ← C_1, natDegree_X_pow_sub_C]
  have hne : ∀ i ∈ Icc 1 n, ((1 : Polynomial ℤ) - X ^ i) ≠ 0 := by
    intro i hi h0
    have := hdeg i (mem_Icc.mp hi).1
    rw [h0, natDegree_zero] at this
    have := (mem_Icc.mp hi).1
    omega
  unfold fProd
  rw [natDegree_prod _ _ hne, sum_congr rfl fun i hi => hdeg i (mem_Icc.mp hi).1]
  have hsum : ∀ n : ℕ, (∑ i ∈ Icc 1 n, i) * 2 = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega), add_mul, ih]
      ring
  rw [← hsum n, Nat.mul_div_cancel _ (by norm_num)]

/-- **Notebook lines 3905–3909.** "Now roots of f(x) = 0 are consist of roots of 1 − x = 0, 1 − x² = 0, …,
1 − xⁿ = 0 … In general, k = cos(2πa/b) + i·sin(2πa/b) where 1 ≤ a ≤ b ≤ n": each of these numbers satisfies
`1 − x^b = 0`.

*Faithfulness: STATEMENT ONLY (De Moivre's theorem; Volume 2, line 108).* -/
theorem root_of_unity (a b : ℕ) (hb : 0 < b) :
    (Complex.cos (2 * Real.pi * a / b) + Complex.sin (2 * Real.pi * a / b) * Complex.I) ^ b = 1 := by
  rw [Complex.cos_add_sin_mul_I_pow]
  have hb' : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have h : (b : ℂ) * (2 * Real.pi * a / b) = a * (2 * Real.pi) := by
    field_simp
  have hs : Complex.sin ((a : ℂ) * (2 * Real.pi)) = 0 := by
    have h2 : (a : ℂ) * (2 * Real.pi) = ((2 * a : ℕ) : ℂ) * Real.pi := by
      push_cast
      ring
    rw [h2, Complex.sin_nat_mul_pi]
  rw [h, Complex.cos_nat_mul_two_pi, hs]
  simp

open Polynomial in
/-- **Notebook lines 3906 and 3913.** "∴ k_1 = 1, k_2 = −1, k_3 = 1, … and so on"; "(As when k_{r1} = k_{r2}
= 1, K is singular)": for `n ≥ 2` the number 1 is a root of `(1−x)(1−x²)…(1−xⁿ)` at least twice (it is a root
of every factor), so the roots are not distinct and, by `K_singular`, the matrix `K` is singular.

*Faithfulness: FAITHFUL, DETAIL ADDED (the notebook's observation, as a statement about the polynomial).* -/
theorem one_is_repeated_root {n : ℕ} (hn : 2 ≤ n) : ((X : Polynomial ℤ) - 1) ^ 2 ∣ fProd n := by
  have hsub : ({1, 2} : Finset ℕ) ⊆ Icc 1 n := by
    intro i hi
    rw [mem_insert, mem_singleton] at hi
    rw [mem_Icc]
    omega
  have h12 : ((X : Polynomial ℤ) - 1) ^ 2 ∣ ∏ i ∈ ({1, 2} : Finset ℕ), ((1 : Polynomial ℤ) - X ^ i) := by
    rw [prod_pair (by norm_num)]
    exact ⟨X + 1, by ring⟩
  exact h12.trans (prod_dvd_prod_of_subset _ _ _ hsub)

/-- **Notebook lines 3911–3913: "P(m) is given by Σ_{r=1}^{n′} b_r k_r^{m+n′}" and "All these formulas fail …
Thus these formulas are not real". An example of the failure, `n = 2`.** For `f = (1−x)(1−x²) = 1 − x − x² +
x³` the rule is `T_m = T_{m−1} + T_{m−2} − T_{m−3}`, and the coefficients of `1/f` are `1, 1, 2, 2, 3, 3, …`,
that is `⌊m/2⌋ + 1` (the number of partitions of `m` into parts 1 and 2; Volume 2, line 1128). Equation (1) is
`x³ − x² − x + 1 = (x−1)²(x+1) = 0`, with solutions `1, 1, −1`. No combination `b_1·1^m + b_2·1^m + b_3·(−1)^m`
gives that series: such a combination takes only two values.

So the notebook's closing verdict is right for every `n ≥ 2`. (For `n = 1` the formula is right and says
`P(0) = P(1) = 1`.) What does hold for repeated roots is a formula with polynomial coefficients
(here `T_m = m/2 + 3/4 + (−1)^m/4`); the notebook does not reach it.

*Faithfulness: not a statement of the notebook; a check of its Note.* -/
theorem formulas_fail_example :
    (∀ m : ℕ, (((m + 3) / 2 + 1 : ℕ) : ℚ)
        = (((m + 2) / 2 + 1 : ℕ) : ℚ) + (((m + 1) / 2 + 1 : ℕ) : ℚ) - ((m / 2 + 1 : ℕ) : ℚ))
      ∧ (∀ x : ℚ, x ^ 3 = 1 * x ^ 2 + 1 * x + -1 ↔ x = 1 ∨ x = -1)
      ∧ ¬ ∃ b₁ b₂ b₃ : ℚ, ∀ m : ℕ, ((m / 2 + 1 : ℕ) : ℚ) = b₁ * 1 ^ m + b₂ * 1 ^ m + b₃ * (-1) ^ m := by
  refine ⟨?_, ?_, ?_⟩
  · intro m
    have h1 : (m + 3) / 2 = (m + 1) / 2 + 1 := by omega
    have h2 : (m + 2) / 2 = m / 2 + 1 := by omega
    rw [h1, h2]
    push_cast
    ring
  · intro x
    constructor
    · intro h
      have h' : (x - 1) ^ 2 * (x + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h' with h1 | h1
      · left
        have := pow_eq_zero_iff (two_ne_zero) |>.mp h1
        linarith
      · right
        linarith
    · rintro (rfl | rfl) <;> norm_num
  · rintro ⟨b₁, b₂, b₃, h⟩
    have h0 := h 0
    have h2 := h 2
    norm_num at h0 h2
    linarith

end Rediscovery.V3.Reciprocal3395
