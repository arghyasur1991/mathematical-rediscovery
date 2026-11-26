import Mathlib
import Rediscovery.Volume2.L0153_Summation

/-!
# Volume 3, lines 4353–4559: "Chapter 13. Summation" (sums of powers `1ᵐ + 2ᵐ + … + nᵐ`)

Notebook: `diary/volume_3/advanced_mathematics.md` lines 4353–4559. Scans: `diary3/page98.jpg` (Monday 16 /
Tuesday 17 August 1999; read).

This chapter is a second, cleaner treatment of the "Summation" section of Volume 2 (lines 199–324,
`Rediscovery/Volume2/L0153_Summation.lean`, which is imported). The two recursions, the divisibility
properties and the vanishing of the odd coefficients are all there already. What is new in Volume 3:

* a proof of property 3 through result (1) instead of result (2);
* **a proof of property 4** (`n(n+1)(2n+1)` is a factor of `S_m` for even `m`), by adding (1) and (2): Volume 2
  only asserted it;
* the constants `b_r` with `S_m = m! Σ b_r n^{m+1−r}/(m+1−r)!` (equation (8)), their recursion (5), and the
  relations (7), (9), (10) and (11) between them. `b_r` is the Bernoulli number `B_r` (with `B₁ = +½`) divided
  by `r!`; Volume 2's constants were the reciprocals `C_{r+1} = 1/b_r`. Relations (10) and (11) (`theo`) give
  the even `b`'s from one another without the odd ones;
* the vanishing of `b₃, b₅, …`, with the form `C(m, r) = b_{m+1−r}·m!/r!` that the argument needs. Volume 2
  left a gap at exactly that point.

| Notebook | Meaning | Lean |
|---|---|---|
| `S_m` | `1ᵐ + 2ᵐ + … + nᵐ` | `S m n` (Volume 2's) |
| "(Algebraically)", `S_m = n(n+1)φ(n)` | divisibility of polynomials in `n` | `∣` in `ℚ[X]` for `P m` (Volume 2's) |
| `C(r, k)` | "coefficient of `nᵏ` in the expansion of `S_r`" | `Ccoef r k` |
| `a₀, a₁, …, a_m` | `S_m = a₀n^{m+1} + a₁nᵐ + … + a_m n` | `aC m i = Ccoef m (m + 1 − i)` |
| `b₀, b₁, …` | `C(m, r) = b_{m+1−r}·m!/r!` | `b r` |
| `⌊m` | factorial | `m.factorial` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
-/

namespace Rediscovery.V3.Summation13

open Finset Polynomial
open Rediscovery.V2.Summation

/-! ## Results (1) and (2) (lines 4355–4388; `page98.jpg`) -/

/-- **Notebook line 4362 (scan).** "Look at the identity (n+1)^{m+1} − n^{m+1} = Σ_{r=0}^{m} ^{m+1}C_r n^r."

*Faithfulness: FAITHFUL (the binomial theorem).* -/
theorem identity_1 (m n : ℕ) :
    (n + 1) ^ (m + 1) = n ^ (m + 1) + ∑ r ∈ range (m + 1), (m + 1).choose r * n ^ r := by
  rw [add_pow, Finset.sum_range_succ, add_comm]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun r _ => by simp [mul_comm]

/-- **Notebook lines 4364–4372 (scan).** "Similarly, (n−1)^{m+1} − (n−2)^{m+1} = Σ ^{m+1}C_r (n−2)^r; …;
2^{m+1} − 1 = Σ ^{m+1}C_r 1^r. Adding; (n+1)^{m+1} − 1 = Σ_{r=0}^{m} ^{m+1}C_r S_r."

Pascal's identity (1654). The same derivation as Volume 2, lines 318–323.

*Faithfulness: FAITHFUL, DETAIL ADDED (the adding is an induction on `n`; Volume 2's `pascal_sum`).* -/
theorem adding (m n : ℕ) :
    (n + 1) ^ (m + 1) = 1 + ∑ r ∈ range (m + 1), (m + 1).choose r * S r n :=
  pascal_sum m n

/-- **Notebook lines 4374–4387 (scan; boxed, "eqⁿ (i)"); restated at line 4387.**
"S_m = [−(Σ_{r=0}^{m−1} ^{m+1}C_r S_r) + (n+1)^{m+1} − 1] / (m+1)", multiplied through by `m + 1`.

*Faithfulness: FAITHFUL, DETAIL ADDED (take the term in `S_m` out of the sum of `adding`; Volume 2's
`another_form`).* -/
theorem result_1 (m n : ℕ) :
    ((m : ℤ) + 1) * S m n
      = ((n : ℤ) + 1) ^ (m + 1) - 1 - ∑ r ∈ range m, ((m + 1).choose r : ℤ) * (S r n : ℤ) :=
  another_form m n

/-- **Notebook line 4357 as first written (scan) has the wrong sign.** On the left-hand page result 1 reads
"S_m = [1 − (n+1)^{m+1} + Σ_{r=0}^{m−1} ^{m+1}C_r S_r] / (m+1)", the negative of the boxed equation (i) on the
facing page. For `m = 1`, `n = 1` it gives `(1 − 4 + 1)/2 = −1`, and `S₁ = 1`. -/
theorem result_1_first_form_false :
    ((1 : ℤ) + 1) * S 1 1 ≠ 1 - ((1 : ℤ) + 1) ^ (1 + 1) + ∑ r ∈ range 1, ((1 + 1).choose r : ℤ) * (S r 1 : ℤ) := by
  simp

/-- **Notebook line 4377, corrected.** "2) Similarly by using the identity
n^{m+1} − (n−1)^{m+1} = Σ_{r=0}^{m} (−1)^{r+1} ^{m+1}C_r n^r" (scan). The sign of the term in `n^r` is
`(−1)^{m−r}`, written here `(−1)^{m+r}`.

*Faithfulness: CORRECTED (the page's sign `(−1)^{r+1}` is right only for odd `m`:
`identity_2_as_written_false`).* -/
theorem identity_2 (m : ℕ) (n : ℤ) :
    n ^ (m + 1) - (n - 1) ^ (m + 1)
      = ∑ r ∈ range (m + 1), (-1) ^ (m + r) * ((m + 1).choose r : ℤ) * n ^ r := by
  have h : (n - 1) ^ (m + 1)
      = n ^ (m + 1) - ∑ r ∈ range (m + 1), (-1) ^ (m + r) * ((m + 1).choose r : ℤ) * n ^ r := by
    rw [sub_eq_add_neg n 1, add_pow, Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one]
    rw [sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : r ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [show m + 1 - r = (m - r) + 1 by omega, pow_succ, neg_one_pow_sub hr']
    ring
  rw [h]
  ring

/-- The identity with the page's sign `(−1)^{r+1}` fails for `m = 2`, `n = 2`: `8 − 1 = 7`, and
`−1 + 6 − 12 = −7`. -/
theorem identity_2_as_written_false :
    (2 : ℤ) ^ (2 + 1) - (2 - 1) ^ (2 + 1)
      ≠ ∑ r ∈ range (2 + 1), (-1) ^ (r + 1) * ((2 + 1).choose r : ℤ) * 2 ^ r := by
  decide

/-- **Notebook lines 4381–4382 (scan; "eqⁿ (ii)"); restated at line 4388.** "we can get S_m = [n^{m+1} +
Σ_{r=0}^{m−1} (−1)^{m+1−r} ^{m+1}C_r S_r] / (m+1)", multiplied through by `m + 1`.

*Faithfulness: FAITHFUL, DETAIL ADDED (add `identity_2` over `1, …, n`; Volume 2's `recursion`).* -/
theorem result_2 (m n : ℕ) :
    ((m : ℤ) + 1) * S m n
      = (n : ℤ) ^ (m + 1)
        + ∑ r ∈ range m, (-1) ^ (m + 1 + r) * ((m + 1).choose r : ℤ) * (S r n : ℤ) := by
  rw [recursion m n, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show m + 1 + r = (m + r) + 1 by ring, pow_succ]
  ring

/-! ## Properties 1 to 5 (lines 4389–4452; `page99.jpg`, `page100.jpg`) -/

/-- **Notebook lines 4390–4394, property 1 (as the page has it).** "1) If, S_m = (a₀n^{m+1} + a₁nᵐ + … + a_m
n)/a_{m+1} then, a₀ + a₁ + … + a_m = a_{m+1}. Proof: Since S_m = 1 if n = 1. Hence the result." Here `d` is
the notebook's `a_{m+1}`.

*Faithfulness: FAITHFUL (Volume 2's Theorem 1 word for word, with the same proof).* -/
theorem property_1 (m : ℕ) (a : ℕ → ℚ) (d : ℚ)
    (h : ∀ n : ℕ, d * (S m n : ℚ) = ∑ i ∈ range (m + 1), a i * (n : ℚ) ^ (m + 1 - i)) :
    ∑ i ∈ range (m + 1), a i = d :=
  theorem_1 m a d h

/-- **Notebook lines 4396–4397, property 2.** "m+1 = F[n^{m+1} + Σ_{r=0}^{m−1} (−1)^{m+1−r} ^{m+1}C_r S_r]
= F[(n+1)^{m+1} − 1 − Σ_{r=0}^{m−1} ^{m+1}C_r S_r]. Since S_m is a whole no. the result follows from (1) and
(2)."

*Faithfulness: FAITHFUL.* -/
theorem property_2 (m n : ℕ) :
    ((m : ℤ) + 1) ∣ (n : ℤ) ^ (m + 1)
        + ∑ r ∈ range m, (-1) ^ (m + 1 + r) * ((m + 1).choose r : ℤ) * (S r n : ℤ) ∧
    ((m : ℤ) + 1) ∣ ((n : ℤ) + 1) ^ (m + 1) - 1
        - ∑ r ∈ range m, ((m + 1).choose r : ℤ) * (S r n : ℤ) :=
  ⟨⟨S m n, (result_2 m n).symm⟩, ⟨S m n, (result_1 m n).symm⟩⟩

/-- Result (1) as an identity between polynomials in `n`. -/
theorem P_result_1 (m : ℕ) :
    C ((m : ℚ) + 1) * P m
      = (X + 1) ^ (m + 1) - 1 - ∑ r ∈ range m, C (((m + 1).choose r : ℚ)) * P r := by
  apply poly_ext
  intro n
  simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_add, eval_X, eval_one, eval_finsetSum, P_eval]
  have h := congrArg (Int.cast : ℤ → ℚ) (result_1 m n)
  push_cast at h
  rw [h]

/-- **Notebook lines 4398–4420, property 3.** "n(n+1) = F(S_m), m ≠ 0 (Algebraically) i.e.
S_m = n(n+1)φ(n) where φ(n) is a polynomial of n. Proof: We know result is valid for m = 1, 2. Let result
R(m) be valid for m = 1, 2, …, (r−1). Then S_r = [(n+1)^{r+1} − 1 − n − Σ_{k=1}^{r−1} ^{r+1}C_k S_k]/(r+1)
(∵ S₀ = n) … = [(n+1)^{r+1} − (n+1) − n(n+1)ψ(n)]/(r+1) = [(n+1)((n+1)^r − 1) − n(n+1)ψ(n)]/(r+1)
= [n(n+1){(n+1)^{r−1} + … + 1} − n(n+1)ψ(n)]/(r+1) = n(n+1)f(n). Hence proved by the principle of MI."

Volume 2 proved the same statement through result (2), in two cases; this proof through result (1) needs
no cases.

*Faithfulness: FAITHFUL, DETAIL ADDED (strong induction as on the page; the detail added, as in Volume 2, is
that `S_m` is a polynomial in `n` at all).* -/
theorem property_3 : ∀ m : ℕ, 1 ≤ m → (X * (X + 1) : ℚ[X]) ∣ P m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hrec := P_result_1 m
    -- "(∵ S₀ = n)": take the term in `S₀` out of the sum
    have hsplit : ∑ r ∈ range m, C (((m + 1).choose r : ℚ)) * P r
        = X + ∑ r ∈ Finset.Ico 1 m, C (((m + 1).choose r : ℚ)) * P r := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      simp [P_zero]
    -- the rest is `n(n+1)ψ(n)`
    have hrest : (X * (X + 1) : ℚ[X]) ∣ ∑ r ∈ Finset.Ico 1 m, C (((m + 1).choose r : ℚ)) * P r :=
      Finset.dvd_sum fun r hr =>
        Dvd.dvd.mul_left (ih r (Finset.mem_Ico.mp hr).2 (Finset.mem_Ico.mp hr).1) _
    -- "(n+1)^{r+1} − (n+1) = (n+1)((n+1)^r − 1) = n(n+1){(n+1)^{r−1} + … + 1}"
    have hhead : (X * (X + 1) : ℚ[X]) ∣ (X + 1) ^ (m + 1) - 1 - X := by
      have h1 : (X : ℚ[X]) ∣ (X + 1) ^ m - 1 := by
        have h2 := sub_dvd_pow_sub_pow (X + 1 : ℚ[X]) 1 m
        rwa [add_sub_cancel_right, one_pow] at h2
      obtain ⟨g, hg⟩ := h1
      refine ⟨g, ?_⟩
      rw [pow_succ]
      linear_combination (X + 1) * hg
    have hall : (X * (X + 1) : ℚ[X]) ∣ C ((m : ℚ) + 1) * P m := by
      rw [hrec, hsplit, ← sub_sub]
      exact dvd_sub hhead hrest
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hP : P m = C (((m : ℚ) + 1)⁻¹) * (C ((m : ℚ) + 1) * P m) := by
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hm1, C_1, one_mul]
    rw [hP]
    exact Dvd.dvd.mul_left hall _

/-- **Notebook lines 4429–4431 (as the page has them).** "Now adding (1) and (2) we obtain
S_m = [(n+1)^{m+1} + n^{m+1} − 2(Σ_{r=0}^{m−2} ^{m+1}C_r S_r) − 1] / (m+1) if m is even." The sum of (1) and (2)
is `2(m+1) S_m`, and the sum on the right runs over the even `r` only: the page's denominator lacks the
factor 2, and so does the next formula (over `2r+3`). The conclusion drawn from it, the factor `2n+1`, is not
affected. Stated here with the factor 2, as an identity between polynomials.

*Faithfulness: CORRECTED (the denominator `2(m+1)`; Volume 2's `sum_of_forms`).* -/
theorem P_sum_of_forms (m : ℕ) :
    C (2 * ((m : ℚ) + 1)) * P m
      = X ^ (m + 1) + (X + 1) ^ (m + 1) - 1
        - C 2 * ∑ r ∈ (range m).filter (fun r => Even (m + r)), C (((m + 1).choose r : ℚ)) * P r := by
  apply poly_ext
  intro n
  simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_add, eval_X, eval_one, eval_finsetSum, P_eval]
  have h := congrArg (Int.cast : ℤ → ℚ) (sum_of_forms m n)
  push_cast at h
  rw [← h]

/-- **Notebook lines 4424–4451, property 4: the factor `2n + 1`.** "Let the result be denoted by R(m). R(2) is
true. Let R(2), R(4), …, R(2r) be true. … S_{2(r+1)} = [(n+1)^{2r+3} + n^{2r+3} − (2n+1) − 2 Σ_{k=2}^{2r}
^{2r+3}C_k S_k] / (2r+3). Since R(k) is true; k = 2, 4, …, 2r ∴ S_{2(r+1)} = [n^{2r+3} + (n+1)^{2r+3} −
(2n+1)]/(2r+3) − 2(2n+1)φ(n) = (2n+1)ψ(n) − (2n+1)φ(n) = (2n+1)f(n) (∵ n^{2r+3} + (n+1)^{2r+3} = (2n+1)ψ(n))."
(The page; its denominators lack the factor 2, see `P_sum_of_forms`. A first form of the formula is crossed
out.)

*Faithfulness: FAITHFUL, DETAIL ADDED (strong induction over the even numbers, as on the page; "−(2n+1)"
is `−1` together with the term `2·S₀ = 2n` of the sum).* -/
theorem property_4_two_n_add_one : ∀ m : ℕ, 2 ≤ m → Even m → (2 * X + 1 : ℚ[X]) ∣ P m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm he
    have hrec := P_sum_of_forms m
    -- the term `r = 0` of the sum is `S₀ = n`
    have hsplit : ∑ r ∈ (range m).filter (fun r => Even (m + r)), C (((m + 1).choose r : ℚ)) * P r
        = X + ∑ r ∈ Finset.Ico 1 m,
            (if Even (m + r) then C (((m + 1).choose r : ℚ)) * P r else 0) := by
      rw [Finset.sum_filter, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      simp [P_zero, he]
    -- the others are even `r` with `2 ≤ r < m`: multiples of `2n + 1` by the hypothesis
    have hrest : (2 * X + 1 : ℚ[X]) ∣ ∑ r ∈ Finset.Ico 1 m,
        (if Even (m + r) then C (((m + 1).choose r : ℚ)) * P r else 0) := by
      refine Finset.dvd_sum fun r hr => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hr
      split_ifs with hev
      · have her : Even r := by
          rcases he with ⟨k, hk⟩
          rcases hev with ⟨j, hj⟩
          exact ⟨j - k, by omega⟩
        have h2r : 2 ≤ r := by
          rcases her with ⟨k, hk⟩
          omega
        exact Dvd.dvd.mul_left (ih r h2 h2r her) _
      · exact dvd_zero _
    -- "n^{2r+3} + (n+1)^{2r+3} ⋮ n + n + 1 = 2n + 1"
    have hodd : Odd (m + 1) := he.add_one
    have hhead : (2 * X + 1 : ℚ[X]) ∣ X ^ (m + 1) + (X + 1) ^ (m + 1) := by
      have h := hodd.add_dvd_pow_add_pow (X : ℚ[X]) (X + 1)
      have e : (X + (X + 1) : ℚ[X]) = 2 * X + 1 := by ring
      rwa [e] at h
    have hall : (2 * X + 1 : ℚ[X]) ∣ C (2 * ((m : ℚ) + 1)) * P m := by
      rw [hrec, hsplit]
      have e : X ^ (m + 1) + (X + 1) ^ (m + 1) - 1
            - C 2 * (X + ∑ r ∈ Finset.Ico 1 m,
              (if Even (m + r) then C (((m + 1).choose r : ℚ)) * P r else 0))
          = (X ^ (m + 1) + (X + 1) ^ (m + 1)) - (2 * X + 1)
            - C 2 * ∑ r ∈ Finset.Ico 1 m,
              (if Even (m + r) then C (((m + 1).choose r : ℚ)) * P r else 0) := by
        have hC2 : (C (2 : ℚ) : ℚ[X]) = 2 := map_ofNat C 2
        rw [hC2]
        ring
      rw [e]
      exact dvd_sub (dvd_sub hhead dvd_rfl) (Dvd.dvd.mul_left hrest _)
    have hm1 : (2 * ((m : ℚ) + 1)) ≠ 0 := by positivity
    have hP : P m = C ((2 * ((m : ℚ) + 1))⁻¹) * (C (2 * ((m : ℚ) + 1)) * P m) := by
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hm1, C_1, one_mul]
    rw [hP]
    exact Dvd.dvd.mul_left hall _

/-- **Notebook lines 4424–4425 and 4446–4451, property 4.** "n(n+1)(2n+1) = F(S_m) if m is even > 0 … Also
S_m = n(n+1)φ(n) ∀ m > 0. Hence by principle of MI, R(m) is valid ∀ m ∈ 2N."

Volume 2 (line 281, "Theorem 5") asserted this; the proof is new in Volume 3.

*Faithfulness: FAITHFUL, DETAIL ADDED (the two factors are put together because `n(n+1)` and `2n+1` have no
common factor: `(2n+1)² − 4n(n+1) = 1`; the notebook does not say so).* -/
theorem property_4 {m : ℕ} (hm : 2 ≤ m) (he : Even m) : (X * (X + 1) * (2 * X + 1) : ℚ[X]) ∣ P m := by
  have hco : IsCoprime (X * (X + 1) : ℚ[X]) (2 * X + 1) := ⟨-4, 2 * X + 1, by ring⟩
  exact hco.mul_dvd (property_3 m (by omega)) (property_4_two_n_add_one m hm he)

/-- **Notebook line 4452, property 5.** "n²(n+1)² = F(S_m), if m is odd > 1. We can prove this by
considering S_m obtained by subtracting (1) from (2)."

*Faithfulness: STATEMENT ONLY (the notebook gives a direction, not a proof; Volume 2's `theorem_4`, which is
proved there through the derivative of `S_m`).* -/
theorem property_5 {m : ℕ} (hm : 3 ≤ m) (ho : Odd m) : ((X * (X + 1)) ^ 2 : ℚ[X]) ∣ P m :=
  theorem_4 hm ho

/-! ## "S_m in terms of a polynomial": the coefficients (lines 4456–4519; `page100.jpg`, `page101.jpg`) -/

/-- **Notebook line 4461.** "let's denote coefficient of nᵏ in the expansion of S_r by C(r, k)." -/
noncomputable def Ccoef (r k : ℕ) : ℚ := (P r).coeff k

/-- **Notebook lines 4458–4459.** "If S_m = a₀n^{m+1} + a₁nᵐ + … + a_m n": `a_i` is the coefficient of
`n^{m+1−i}`. -/
noncomputable def aC (m i : ℕ) : ℚ := Ccoef m (m + 1 - i)

/-- The coefficients read off the library's form of the polynomial (Faulhaber's formula). A bridge. -/
theorem aC_eq {m i : ℕ} (hi : i ≤ m) : aC m i = bernoulli' i * (m + 1).choose i / (m + 1) := by
  unfold aC Ccoef P
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    have hj' : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hne : m + 1 - i ≠ m + 1 - j := by omega
    simp only [hne, ↓reduceIte]
  · intro h
    exact absurd (mem_range.mpr (Nat.lt_succ_of_le hi)) h

/-- `a_i` here is Volume 2's `a_i` (the coefficient of the "numerator polynomial" `(m+1)!·S_m`) divided by
`(m+1)!`. -/
theorem aC_eq_V2 {m i : ℕ} (hi : i ≤ m) : aC m i = a m i / (m + 1).factorial := by
  have hf : ((m + 1).factorial : ℚ) ≠ 0 := by positivity
  rw [aC_eq hi, a]
  field_simp

/-- The polynomial `S_m` has no power of `n` above `n^{m+1}`: `C(m, k) = 0` for `k > m + 1`. -/
theorem Ccoef_high {m k : ℕ} (hk : m + 1 < k) : Ccoef m k = 0 := by
  unfold Ccoef P
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hne : k ≠ m + 1 - j := by omega
  simp only [hne, ↓reduceIte]

/-- **Notebook line 4469.** "and C(m, m+1) = 1/(m+1) = a₀." -/
theorem Ccoef_top (m : ℕ) : Ccoef m (m + 1) = 1 / (m + 1) := by
  have h := aC_eq (m := m) (i := 0) (Nat.zero_le _)
  simp only [aC, Nat.sub_zero, bernoulli'_zero, Nat.choose_zero_right, Nat.cast_one, one_mul] at h
  exact h

/-- **Notebook lines 4465–4467, relation (3).** "∴ From (2), we have
C(m, r) = (1/(m+1)) Σ_{k=r−1}^{m−1} (−1)^{m+1−k} ^{m+1}C_k C(k, r) … (3) (∵ C(k, r) = 0 if (k − r) <" and the
number after the sign is lost at the edge of the paper (`−1` is what the lower limit needs), for `r ≤ m`,
multiplied through by `m + 1`. The sum is written from `k = 0`; the terms below `k = r − 1` are zero
(`Ccoef_high`).

*Faithfulness: FAITHFUL (compare the coefficients of `nʳ` on the two sides of result (2)).* -/
theorem relation_3 {m r : ℕ} (hr : r ≤ m) :
    ((m : ℚ) + 1) * Ccoef m r
      = ∑ k ∈ range m, (-1) ^ (m + 1 + k) * ((m + 1).choose k : ℚ) * Ccoef k r := by
  have h := congrArg (fun p : ℚ[X] => p.coeff r) (P_recursion m)
  have hne : r ≠ m + 1 := by omega
  simp only [coeff_C_mul, coeff_sub, coeff_X_pow, finsetSum_coeff, hne, ↓reduceIte, zero_sub] at h
  unfold Ccoef
  rw [h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show m + 1 + k = (m + k) + 1 by ring, pow_succ]
  ring

/-- **Notebook lines 4473–4480.** "∴ a₁ = C(m, m) = (1/(m+1)) ^{m+1}C_{m−1} C(m−1, m). Now, C(m−1, m) = 1/m
∴ a₁ = (1/(m+1))·((m+1)(m−1)/2)·(1/m) = 1/2 ∀ m." (The page has `(m−1)` in the middle factor where `m` is
meant, a slip of the pen; the value is right.)

*Faithfulness: FAITHFUL (relation (3) with `r = m`: only the term `k = m − 1` is there).* -/
theorem a_one {m : ℕ} (hm : 1 ≤ m) : Ccoef m m = 1 / 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have h := relation_3 (m := j + 1) (r := j + 1) le_rfl
  rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk => by
    rw [Ccoef_high (by have := mem_range.mp hk; omega), mul_zero]), zero_add, Ccoef_top] at h
  -- `^{m+1}C_{m−1} = (m+1)m/2`
  have hch : ((j + 1 + 1).choose j : ℚ) = ((j : ℚ) + 2) * (j + 1) / 2 := by
    rw [Nat.choose_symm_of_eq_add (show j + 1 + 1 = j + 2 by ring), Nat.cast_choose_two]
    push_cast
    ring
  have hsign : (-1 : ℚ) ^ (j + 1 + 1 + j) = 1 := by
    rw [show j + 1 + 1 + j = 2 * (j + 1) by ring, pow_mul]
    simp
  rw [hch, hsign] at h
  have hj1 : ((j : ℚ) + 1) ≠ 0 := by positivity
  have hj2 : ((j : ℚ) + 1 + 1) ≠ 0 := by positivity
  push_cast at h
  field_simp at h
  have key : ((j : ℚ) + 2) * (Ccoef (j + 1) (j + 1) - 1 / 2) = 0 := by linear_combination (1 / 2) * h
  rcases mul_eq_zero.mp key with h' | h'
  · exact absurd h' (by positivity)
  · linarith

/-- **Notebook lines 4483–4489, (i).** "We know n+1 = F(S_m) ∀ m ≥ 1 ∴ By factor theorem
a₀(−1)^{m+1} + a₁(−1)ᵐ + … + a_m(−1) = 0 or a₀ − a₁ + a₂ − a₃ + … = 0 … (i)."

*Faithfulness: FAITHFUL (Volume 2's `alternating_sum`: the value of the polynomial at `n = −1`).* -/
theorem relation_i {m : ℕ} (hm : 1 ≤ m) : ∑ i ∈ range (m + 1), (-1) ^ i * aC m i = 0 := by
  have h := alternating_sum hm
  have hf : ((m + 1).factorial : ℚ) ≠ 0 := by positivity
  have e : ∑ i ∈ range (m + 1), (-1) ^ i * aC m i
      = (∑ i ∈ range (m + 1), (-1) ^ i * a m i) / (m + 1).factorial := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [aC_eq_V2 (Nat.lt_succ_iff.mp (mem_range.mp hi))]
    ring
  rw [e, h, zero_div]

/-- **Notebook line 4490, (ii).** "Also, a₀ + a₁ + a₂ + … + a_m = S_m|_{n=1} = 1." -/
theorem relation_ii (m : ℕ) : ∑ i ∈ range (m + 1), aC m i = 1 := by
  have h := coeff_sum m
  have hf : ((m + 1).factorial : ℚ) ≠ 0 := by positivity
  have e : ∑ i ∈ range (m + 1), aC m i = (∑ i ∈ range (m + 1), a m i) / (m + 1).factorial := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i hi => aC_eq_V2 (Nat.lt_succ_iff.mp (mem_range.mp hi))
  rw [e, h, div_self hf]

/-- **Notebook lines 4491–4492.** "Subtracting (i) from (ii), we get a₁ + a₃ + a₅ + … = 1/2."

*Faithfulness: FAITHFUL.* -/
theorem odd_coefficients_sum {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ (range (m + 1)).filter Odd, aC m i = 1 / 2 := by
  have h1 := relation_i hm
  have h2 := relation_ii m
  have hterm : ∀ i, aC m i - (-1) ^ i * aC m i = if Odd i then 2 * aC m i else 0 := by
    intro i
    rcases Nat.even_or_odd i with he | ho
    · have hno : ¬ Odd i := Nat.not_odd_iff_even.mpr he
      simp [he.neg_one_pow, hno]
    · simp only [ho.neg_one_pow, ho, ite_true]
      ring
  have h3 : 2 * ∑ i ∈ (range (m + 1)).filter Odd, aC m i = 1 := by
    rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_congr rfl (fun i _ => hterm i),
      Finset.sum_sub_distrib, h1, h2, sub_zero]
  linarith

/-- **Notebook lines 4516–4517.** "From (i) and (ii), we get a₀ + a₂ + … = 1/2."

*Faithfulness: FAITHFUL.* -/
theorem even_coefficients_sum {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ (range (m + 1)).filter Even, aC m i = 1 / 2 := by
  have h1 := relation_i hm
  have h2 := relation_ii m
  have hterm : ∀ i, aC m i + (-1) ^ i * aC m i = if Even i then 2 * aC m i else 0 := by
    intro i
    rcases Nat.even_or_odd i with he | ho
    · simp only [he.neg_one_pow, he, ite_true]
      ring
    · have hno : ¬ Even i := Nat.not_even_iff_odd.mpr ho
      simp [ho.neg_one_pow, hno]
  have h3 : 2 * ∑ i ∈ (range (m + 1)).filter Even, aC m i = 1 := by
    rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_congr rfl (fun i _ => hterm i),
      Finset.sum_add_distrib, h1, h2, add_zero]
  linarith

/-- **Notebook lines 4518–4519.** "We have a₀ = 1/(m+1) ∴ a₂ + a₄ + … = 1/2 − 1/(m+1) = (m−1)/(2(m+1))."

*Faithfulness: FAITHFUL.* -/
theorem even_coefficients_tail {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ (range (m + 1)).filter (fun i => Even i ∧ 2 ≤ i), aC m i
      = ((m : ℚ) - 1) / (2 * (m + 1)) := by
  have h := even_coefficients_sum hm
  have hsplit : ∑ i ∈ (range (m + 1)).filter Even, aC m i
      = aC m 0 + ∑ i ∈ (range (m + 1)).filter (fun i => Even i ∧ 2 ≤ i), aC m i := by
    have hsub : (range (m + 1)).filter Even
        = insert 0 ((range (m + 1)).filter (fun i => Even i ∧ 2 ≤ i)) := by
      ext i
      simp only [mem_filter, mem_range, mem_insert]
      constructor
      · rintro ⟨hi, hev⟩
        rcases hev with ⟨k, hk⟩
        rcases Nat.eq_zero_or_pos k with h0 | hpos
        · left; omega
        · right; exact ⟨hi, ⟨k, hk⟩, by omega⟩
      · rintro (rfl | ⟨hi, hev, -⟩)
        · exact ⟨by omega, ⟨0, rfl⟩⟩
        · exact ⟨hi, hev⟩
    rw [hsub, Finset.sum_insert (by simp)]
  have h0 : aC m 0 = 1 / (m + 1) := by
    unfold aC
    rw [Nat.sub_zero, Ccoef_top]
  have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  rw [hsplit, h0] at h
  field_simp at h ⊢
  linarith

/-! ## The constants `b_r` (lines 4523–4559; `page102.jpg`, `page103.jpg`) -/

/-- **Notebook line 4523 (as the page has it).** "Now lets put C(m, r) = b_{m+1−r}·⌊m/⌊r": `b_r` is the
Bernoulli number `B_r` (with `B₁ = +½`) divided by `r!`. Volume 2's constants are the reciprocals:
`C_{r+1} = 1/b_r`. -/
noncomputable def b (r : ℕ) : ℚ := bernoulli' r / r.factorial

/-- **Notebook line 4523.** `C(m, r) = b_{m+1−r}·m!/r!`, in the form
`a_i = b_i·m!/(m+1−i)!`: the coefficient `a_i` of `S_m` is one constant `b_i`, the same for every `m`, times
`m!/(m+1−i)!`.

*Faithfulness: STATEMENT ONLY. The notebook obtains this form by substituting it into relation (3) and
finding that the `b`'s then satisfy a relation, (5), in which `m` does not occur. That derivation is sound
in outline but is not followed here; the form is read off the library's Faulhaber formula.* -/
theorem aC_eq_b {m i : ℕ} (hi : i ≤ m) :
    aC m i = b i * m.factorial / (m + 1 - i).factorial := by
  have hf1 : (i.factorial : ℚ) ≠ 0 := by positivity
  have hf2 : ((m + 1 - i).factorial : ℚ) ≠ 0 := by positivity
  have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  rw [aC_eq hi, b, Nat.cast_choose ℚ (by omega : i ≤ m + 1), Nat.factorial_succ]
  push_cast
  field_simp

/-- **Notebook line 4531.** "Also b₀ = 1." -/
theorem b_zero : b 0 = 1 := by simp [b]

/-- **Notebook line 4531.** "and b₁ = 1/2." -/
theorem b_one : b 1 = 1 / 2 := by simp [b]

/-- **Notebook lines 4461 and 4493–4515, 4530.** "Properties: a₃ = a₅ = a₇ = … = 0. Proof: … a₁ + a₃ + a₅ + … =
1/2 or, 1/2 + a₃ + a₅ + a₇ + … = 1/2 (∵ a₁ = 1/2) ∴ a₃ + a₅ + … = 0 ∀ m ≥ 1. When m = 3, a₃ = 0; m = 5,
a₃ + a₅ = 0 ⟹ a₅ = 0 (∵ a₃ = 0). And so on." Then, at line 4530: "∴ b₃ = b₅ = … = 0."

The step from "`a₃ = 0` for `m = 3`" to "`a₃ = 0` for `m = 5`" needs a reason, since `a₃` is a different
number for each `m`. The notebook sees this ("This assumption that if a₃ = 0 for m = 3, a₃ = 0 ∀ m, is due to
the fact that a₃ = C(m, m−2) = …, so C(m, m−2) depends on C(k, m−2), k < m. If all the C(k, m−2), k < m, = 0
then by MI principle C(m, m−2) = 0"), but that reason does not work: `C(k, m−2)` for `k < m` are other
coefficients, and they are not zero. The reason that does work is the one of line 4523: `a_i = b_i·m!/(m+1−i)!`
with `b_i` free of `m`. With it the argument is a complete induction, given here. Volume 2 had the same gap
(its lines 313–316).

Classical: the Bernoulli numbers of odd index above 1 are zero.

*Faithfulness: GAP FILLED (the independence of `m`; filled with the notebook's own later form of the
coefficients, `aC_eq_b`. The library's theorem that odd Bernoulli numbers vanish is not used).* -/
theorem b_odd : ∀ p : ℕ, Odd p → 3 ≤ p → b p = 0 := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro ho h3
    -- "a₃ + a₅ + … = 0", for `m = p`
    have hsum : ∑ i ∈ (range (p + 1)).filter (fun i => Odd i ∧ 3 ≤ i), aC p i = 0 := by
      have h1 := odd_coefficients_sum (m := p) (by omega)
      have hsplit : ∑ i ∈ (range (p + 1)).filter Odd, aC p i
          = aC p 1 + ∑ i ∈ (range (p + 1)).filter (fun i => Odd i ∧ 3 ≤ i), aC p i := by
        have hsub : (range (p + 1)).filter Odd
            = insert 1 ((range (p + 1)).filter (fun i => Odd i ∧ 3 ≤ i)) := by
          ext i
          simp only [mem_filter, mem_range, mem_insert]
          constructor
          · rintro ⟨hi, hodd⟩
            rcases hodd with ⟨k, hk⟩
            rcases Nat.eq_zero_or_pos k with h0 | hpos
            · left; omega
            · right; exact ⟨hi, ⟨k, hk⟩, by omega⟩
          · rintro (rfl | ⟨hi, hodd, -⟩)
            · exact ⟨by omega, odd_one⟩
            · exact ⟨hi, hodd⟩
        rw [hsub, Finset.sum_insert (by simp)]
      have ha1 : aC p 1 = 1 / 2 := by
        unfold aC
        rw [Nat.add_sub_cancel]
        exact a_one (by omega)
      rw [hsplit, ha1] at h1
      linarith
    -- every term before the last is zero by the hypothesis, through `a_i = b_i·m!/(m+1−i)!`
    rw [Finset.sum_eq_single p] at hsum
    · rw [aC_eq_b le_rfl] at hsum
      have hf1 : (p.factorial : ℚ) ≠ 0 := by positivity
      have hf2 : ((p + 1 - p).factorial : ℚ) ≠ 0 := by positivity
      have h4 : b p * p.factorial = 0 := by
        rw [div_eq_zero_iff] at hsum
        rcases hsum with h | h
        · exact h
        · exact absurd h hf2
      rcases mul_eq_zero.mp h4 with h | h
      · exact h
      · exact absurd h hf1
    · intro i hi hne
      obtain ⟨hi1, hodd, hi3⟩ := mem_filter.mp hi
      have hip : i < p := by
        have := mem_range.mp hi1
        omega
      rw [aC_eq_b hip.le, ih i hip hodd hi3, zero_mul, zero_div]
    · intro hnot
      exact absurd (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self p), ho, h3⟩) hnot

/-- **The reason given at lines 4504–4514 does not work.** "C(m, m−2) depends on C(k, m−2), k < m. If all the
C(k, m−2), k < m, = 0 then by MI principle C(m, m−2) = 0." Those coefficients are not zero: for `m = 5`,
`k = 4`, `C(4, 3)` is the coefficient of `n³` in `S₄ = n⁵/5 + n⁴/2 + n³/3 − n/30`, which is `1/3`. -/
theorem reason_of_line_3986_fails : Ccoef 4 3 = 1 / 3 := by
  have h := aC_eq (m := 4) (i := 2) (by norm_num)
  simp only [aC] at h
  rw [show 4 + 1 - 2 = 3 by norm_num] at h
  rw [h, bernoulli'_two]
  norm_num [Nat.choose]

/-- **Notebook lines 4461 and 4515: "a₃ = a₅ = a₇ = … = 0 … Hence proved."** In every `S_m` the coefficients
of `n^{m−2}, n^{m−4}, …` are zero.

*Faithfulness: GAP FILLED (see `b_odd`).* -/
theorem a_odd_zero {m i : ℕ} (hi : i ≤ m) (ho : Odd i) (h3 : 3 ≤ i) : aC m i = 0 := by
  rw [aC_eq_b hi, b_odd i ho h3, zero_mul, zero_div]

/-- **Notebook lines 4543–4546, equation (8).** "Thus we have
S_m = m! Σ_{r=0}^{m} b_r n^{m+1−r}/(m+1−r)! … (8) where ⟨b_r⟩ is given by relation (5) and b₀ = 1."

Faulhaber's formula (Faulhaber 1631; Jakob Bernoulli 1713).

*Faithfulness: STATEMENT ONLY (as `aC_eq_b`: from the library's Faulhaber formula).* -/
theorem equation_8 (m n : ℕ) :
    (S m n : ℚ)
      = m.factorial * ∑ r ∈ range (m + 1), b r / (m + 1 - r).factorial * (n : ℚ) ^ (m + 1 - r) := by
  have h := N_eq_poly m n
  have hf : ((m + 1).factorial : ℚ) ≠ 0 := by positivity
  have e : (S m n : ℚ) = (∑ i ∈ range (m + 1), a m i * (n : ℚ) ^ (m + 1 - i)) / (m + 1).factorial := by
    rw [← h]
    field_simp
  rw [e, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have h2 : a m i / (m + 1).factorial = b i * m.factorial / (m + 1 - i).factorial := by
    rw [← aC_eq_V2 hi', aC_eq_b hi']
  calc a m i * (n : ℚ) ^ (m + 1 - i) / (m + 1).factorial
      = a m i / (m + 1).factorial * (n : ℚ) ^ (m + 1 - i) := by ring
    _ = b i * m.factorial / (m + 1 - i).factorial * (n : ℚ) ^ (m + 1 - i) := by rw [h2]
    _ = _ := by ring

/-- **Notebook lines 4547–4549, relation (7).** "From (5) we also get Σ_{t=1}^{a+1} (−1)^t b_{a+1−t}/t! = 0 … (6).
Putting k = a + 1 − t, we get … Σ_{k=0}^{a} (−1)^k b_k/(a+1−k)! = 0 ∀ a ≥ 1 … (7)" (the two labels are on the
page).

*Faithfulness: FAITHFUL, DETAIL ADDED. Obtained here from the notebook's relation (i) (the factor theorem at
`n = −1`) with `a_i = b_i·a!/(a+1−i)!`, which is where (5) comes from too; the notebook reads it off (5).* -/
theorem relation_7 {a : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ range (a + 1), (-1) ^ k * b k / (a + 1 - k).factorial = 0 := by
  have h := relation_i ha
  have hf : (a.factorial : ℚ) ≠ 0 := by positivity
  have e : ∑ i ∈ range (a + 1), (-1) ^ i * aC a i
      = a.factorial * ∑ k ∈ range (a + 1), (-1) ^ k * b k / (a + 1 - k).factorial := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [aC_eq_b (Nat.lt_succ_iff.mp (mem_range.mp hi))]
    ring
  rw [e] at h
  rcases mul_eq_zero.mp h with h' | h'
  · exact absurd h' hf
  · exact h'

/-- **Notebook lines 4532–4538, relation (5).** "In (4) putting k = m + 1 − t and r = m + 1 − a, we ultimately
get b_a = Σ_{t=2}^{a+1} (−1)^t b_{a+1−t}/t! … (5). Thus value of b_a is independent of m. Hence b₀, b₁, … are
constants."

Classical: the defining recursion of the Bernoulli numbers.

*Faithfulness: STATEMENT ONLY (the notebook's derivation by substitution into (3) is not followed; proved here
from (7) by the notebook's change of index `k = a + 1 − t`, read backwards).* -/
theorem relation_5 {a : ℕ} (ha : 1 ≤ a) :
    b a = ∑ t ∈ Finset.Ico 2 (a + 2), (-1) ^ t * b (a + 1 - t) / t.factorial := by
  -- (7) in the index `t = a + 1 − k`, running over `1, …, a + 1`
  have h7 := relation_7 ha
  have hre : ∑ t ∈ Finset.Ico 1 (a + 2), (-1) ^ t * b (a + 1 - t) / t.factorial = 0 := by
    have hrefl : ∑ t ∈ Finset.Ico 1 (a + 2), (-1) ^ t * b (a + 1 - t) / t.factorial
        = ∑ k ∈ range (a + 1), (-1) ^ (a + 1 - k) * b k / (a + 1 - k).factorial := by
      rw [Finset.sum_Ico_eq_sum_range, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have e1 : 1 + (a + 2 - 1 - 1 - k) = a + 1 - k := by omega
      have e2 : a + 1 - (a + 1 - k) = k := by omega
      rw [e1, e2]
    rw [hrefl]
    have hsign : ∀ k ∈ range (a + 1), (-1 : ℚ) ^ (a + 1 - k) * b k / (a + 1 - k).factorial
        = (-1) ^ (a + 1) * ((-1) ^ k * b k / (a + 1 - k).factorial) := by
      intro k hk
      have hk' : k ≤ a + 1 := by have := mem_range.mp hk; omega
      rw [neg_one_pow_sub hk', pow_add]
      have h2 : (-1 : ℚ) ^ k * (-1) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
      calc (-1 : ℚ) ^ (a + 1) * (-1) ^ k * b k / (a + 1 - k).factorial
          = (-1) ^ (a + 1) * ((-1) ^ k * b k / (a + 1 - k).factorial) * 1 := by ring
        _ = _ := by rw [mul_one]
    rw [Finset.sum_congr rfl hsign, ← Finset.mul_sum, h7, mul_zero]
  -- the term `t = 1` is `−b_a`
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)] at hre
  simp only [pow_one, Nat.add_sub_cancel, Nat.factorial_one, Nat.cast_one, div_one] at hre
  linarith

/-- **Notebook lines 4550–4551, relation (9).** "Also from (8), putting n = 1, we have
Σ_{k=0}^{a} b_k/(a+1−k)! = 1/a! … (9)."

*Faithfulness: FAITHFUL.* -/
theorem relation_9 (a : ℕ) : ∑ k ∈ range (a + 1), b k / (a + 1 - k).factorial = 1 / a.factorial := by
  have h := equation_8 a 1
  have hf : (a.factorial : ℚ) ≠ 0 := by positivity
  simp only [S_one_right, Nat.cast_one, one_pow, mul_one] at h
  rw [eq_div_iff hf, mul_comm]
  exact h.symm

/-- A sum in which the odd terms cancel: `Σ_{k ≤ n} (1 + (−1)^k) g(k) = 2 Σ_{j ≤ n/2} g(2j)`. A helper. -/
theorem sum_even_terms (g : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ range (n + 1), (1 + (-1) ^ k) * g k = 2 * ∑ j ∈ range (n / 2 + 1), g (2 * j) := by
  induction n with
  | zero =>
    simp only [Nat.zero_div, zero_add, Finset.sum_range_one, pow_zero, mul_zero]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd (n + 1) with he | ho
    · have h1 : (n + 1) / 2 = n / 2 + 1 := by
        rcases he with ⟨k, hk⟩
        omega
      have h2 : 2 * (n / 2 + 1) = n + 1 := by
        rcases he with ⟨k, hk⟩
        omega
      rw [h1, Finset.sum_range_succ _ (n / 2 + 1), h2, he.neg_one_pow]
      ring
    · have h1 : (n + 1) / 2 = n / 2 := by
        rcases ho with ⟨k, hk⟩
        omega
      rw [h1, ho.neg_one_pow]
      ring

/-- **Notebook lines 4552–4555, relation (10).** "Adding (7) and (9), we have for a ≥ 1,
Σ_{k=0}^{[a/2]} b_{2k}/(a+1−2k)! = 1/(2·a!) … (10). Since b₁, b₃, b₅, … are known, (10) is more important result
than (7) and (9)."

*Faithfulness: FAITHFUL.* -/
theorem relation_10 {a : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ range (a / 2 + 1), b (2 * k) / (a + 1 - 2 * k).factorial = 1 / (2 * a.factorial) := by
  have h7 := relation_7 ha
  have h9 := relation_9 a
  have hadd : ∑ k ∈ range (a + 1), (1 + (-1) ^ k) * (b k / (a + 1 - k).factorial) = 1 / a.factorial := by
    rw [← h9, ← add_zero (∑ k ∈ range (a + 1), b k / (a + 1 - k).factorial), ← h7,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [sum_even_terms (fun k => b k / (a + 1 - k).factorial) a] at hadd
  have hf : (a.factorial : ℚ) ≠ 0 := by positivity
  field_simp at hadd ⊢
  linarith

/-- **Notebook lines 4559–4562, equation (11).** "Thus, b_{2k} = 1/(2·(2k)!) − Σ_{r=0}^{k−1}
b_{2r}/(2(k−r)+1)! for k ≥ 1 --- (11)." A recursion for the even constants alone.

*Faithfulness: FAITHFUL (relation (10) with `a = 2k`, the last term taken to the other side).* -/
theorem theo {k : ℕ} (hk : 1 ≤ k) :
    b (2 * k) = 1 / (2 * (2 * k).factorial)
      - ∑ r ∈ range k, b (2 * r) / (2 * (k - r) + 1).factorial := by
  have h := relation_10 (a := 2 * k) (by omega)
  rw [show 2 * k / 2 = k by omega, Finset.sum_range_succ] at h
  simp only [show 2 * k + 1 - 2 * k = 1 by omega, Nat.factorial_one, Nat.cast_one, div_one] at h
  have hre : ∑ r ∈ range k, b (2 * r) / (2 * k + 1 - 2 * r).factorial
      = ∑ r ∈ range k, b (2 * r) / (2 * (k - r) + 1).factorial := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have : 2 * k + 1 - 2 * r = 2 * (k - r) + 1 := by
      have := mem_range.mp hr
      omega
    rw [this]
  rw [hre] at h
  linarith

/-- The first values: `b₂ = 1/12`, `b₄ = −1/720` (`B₂ = 1/6`, `B₄ = −1/30`). -/
theorem b_values : b 2 = 1 / 12 ∧ b 4 = -1 / 720 := by
  refine ⟨?_, ?_⟩
  · simp [b, bernoulli'_two]; norm_num
  · simp [b, bernoulli'_four, Nat.factorial]; norm_num

end Rediscovery.V3.Summation13
