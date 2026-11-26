import Mathlib
import Rediscovery.Volume1.Ch5_Sec1_3_WilsonTest
import Rediscovery.Volume1.Ch5_Sec4_CaseII_HighestPower
import Rediscovery.Volume2.L2704_GeneralCase

/-!
# Volume 2, lines 3190–3266: "General case: `ᴾE_{f(x)}`". The power of a prime `P` in `⌊x` and in `ˣC_r`, through the digits of `x` in base `P`; the laws of `E`

Notebook: `diary/volume_2/raw_research_notebook.md` lines 3190–3266 (photographs `page81.jpg`, `page82.jpg`;
printed dates 28–31 August of the year-2000 planner).

The section before ("General case", lines 3091–3182, `L2704_GeneralCase.lean`) did the prime 2 with the binary
form. This one repeats it for any prime `P` with the digits of `x` in base `P`, names the sum of the digits
`S_P`, and lists the laws of `E`.

| Notebook | Meaning | Lean |
|---|---|---|
| `ᴾE_m` | the exponent of `P` in `m` ("Power Factors", line 3000) | `multiplicity P m`; `emultiplicity P m` where the notebook writes `∞` |
| `ˣQ_{P^k}` | quotient | `x / P ^ k` |
| `⌊x` | factorial | `x !` |
| `x = a_0 Pⁿ + a_1 Pⁿ⁻¹ + … + a_n`, `0 ≤ a_n < P` | `x` in base `P`; the notebook numbers the digits from the top | `∑ i ∈ range (n + 1), a i * P ^ i` with `a i < P`: here `a i` is the digit of `P ^ i` |
| `Σ a_n`, `S_P` | "Sum of all the digits of x being represented in base P" | `S P x` |
| `S_1, S_2, S_3` | `S_P` of `x`, `r`, `x − r` | `S P x`, `S P r`, `S P (x - r)` |

Imported from Volume 1: `legendre` (page 47); Theorem 1 (Fermat's little theorem); the test of §5.3
(`prime_dvd_factorial_sub_two_sub_one`, `composite_dvd_factorial_sub_two`).
-/

open scoped Nat
open Finset

namespace Rediscovery.V2.PrimeBase

open Rediscovery.V1.Ch5 (legendre)

/-! ## `ᴾE_{⌊x} = (x − Σ a_n)/(P − 1)` (lines 3190–3202; `page81.jpg`, left page) -/

/-- The terms of the expansion below `P^k` add up to less than `P^k` (each digit is below `P`). -/
theorem expansion_lt {P : ℕ} {a : ℕ → ℕ} (ha : ∀ i, a i < P) (k : ℕ) :
    ∑ i ∈ range k, a i * P ^ i < P ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    calc ∑ i ∈ range k, a i * P ^ i + a k * P ^ k < P ^ k + a k * P ^ k := by omega
      _ = (a k + 1) * P ^ k := by ring
      _ ≤ P * P ^ k := Nat.mul_le_mul_right _ (ha k)
      _ = P ^ (k + 1) := by ring

/-- **Notebook line 3197 (`page81.jpg`).** "`= ^{a_0 Pⁿ + … + a_n}Q_P + ^{a_0 Pⁿ + … + a_n}Q_{P²} + …`": the quotient
of `x` by `P^k` is `a_0 P^{n−k} + … + a_{n−k}`: the terms from `P^k` up, each divided by `P^k`.

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The notebook drops the terms below `P^k` without comment; they add up
to less than `P^k`. -/
theorem expansion_div {P : ℕ} {a : ℕ → ℕ} (ha : ∀ i, a i < P) (n k : ℕ) :
    (∑ i ∈ range (n + 1), a i * P ^ i) / P ^ k
      = ∑ i ∈ (range (n + 1)).filter (k ≤ ·), a i * P ^ (i - k) := by
  have hP : 0 < P := lt_of_le_of_lt (Nat.zero_le _) (ha 0)
  have hsplit : ∑ i ∈ range (n + 1), a i * P ^ i
      = P ^ k * (∑ i ∈ (range (n + 1)).filter (k ≤ ·), a i * P ^ (i - k))
        + ∑ i ∈ (range (n + 1)).filter (· < k), a i * P ^ i := by
    rw [← Finset.sum_filter_add_sum_filter_not (range (n + 1)) (k ≤ ·), Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have := (Finset.mem_filter.mp hi).2
      rw [mul_left_comm, ← pow_add]
      congr 2
      omega
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i
      simp [not_le]
  have hlow : ∑ i ∈ (range (n + 1)).filter (· < k), a i * P ^ i < P ^ k := by
    refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset ?_) (expansion_lt ha k)
    intro i hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  rw [hsplit, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlow, add_zero]

/-- **Notebook lines 3197–3198.** "`a_0(P^{n−1} + … + 1) = a_0(Pⁿ − 1)/(P − 1)`": the geometric sum, written
without division. -/
theorem geom (P i : ℕ) (hP : 0 < P) : (P - 1) * ∑ k ∈ Icc 1 i, P ^ (i - k) + 1 = P ^ i := by
  obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero]
    have h : ∑ k ∈ Icc 1 i, (Q + 1) ^ (i + 1 - k) = (Q + 1) * ∑ k ∈ Icc 1 i, (Q + 1) ^ (i - k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have := (Finset.mem_Icc.mp hk).2
      rw [show i + 1 - k = (i - k) + 1 by omega, pow_succ, mul_comm]
    rw [h, pow_succ, ← ih]
    ring

/-- **Notebook lines 3192–3201, without the prime (`page81.jpg`; see the note marked `*` at line 3228).**
"`ˣQ_P + ˣQ_{P²} + … + ˣQ_{Pⁿ}` `= a_0(P^{n−1} + … + 1) + a_1(P^{n−2} + … + 1) + … + a_{n−1}`
`= a_0(Pⁿ − 1)/(P − 1) + a_1(P^{n−1} − 1)/(P − 1) + … + (a_{n−1}(P − 1) + a_n(1 − 1))/(P − 1)`
`= (a_0 Pⁿ + a_1 P^{n−1} + … + a_n − (a_0 + a_1 + … + a_n))/(P − 1)`."

For any base `P` (prime or not): `(P − 1)` times the sum of the quotients of `x` by `P, P², …`, plus the sum of
the digits, is `x`.

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The notebook's regrouping, as an exchange of the order of summation;
the division by `P − 1` is cleared. -/
theorem quotient_sum_digits {P : ℕ} {a : ℕ → ℕ} (ha : ∀ i, a i < P) (n : ℕ) :
    (P - 1) * ∑ k ∈ Icc 1 n, (∑ i ∈ range (n + 1), a i * P ^ i) / P ^ k + ∑ i ∈ range (n + 1), a i
      = ∑ i ∈ range (n + 1), a i * P ^ i := by
  have hP : 0 < P := lt_of_le_of_lt (Nat.zero_le _) (ha 0)
  -- each quotient, term by term
  have h1 : ∑ k ∈ Icc 1 n, (∑ i ∈ range (n + 1), a i * P ^ i) / P ^ k
      = ∑ k ∈ Icc 1 n, ∑ i ∈ range (n + 1), if k ≤ i then a i * P ^ (i - k) else 0 := by
    apply Finset.sum_congr rfl
    intro k _
    rw [expansion_div ha, Finset.sum_filter]
  -- collect by digit: a_i (P^{i−1} + … + 1)
  have h2 : ∀ i ∈ range (n + 1), ∑ k ∈ Icc 1 n, (if k ≤ i then a i * P ^ (i - k) else 0)
      = a i * ∑ k ∈ Icc 1 i, P ^ (i - k) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hset : (Icc 1 n).filter (· ≤ i) = Icc 1 i := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [← Finset.sum_filter, hset, Finset.mul_sum]
  rw [h1, Finset.sum_comm, Finset.sum_congr rfl h2, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  calc (P - 1) * (a i * ∑ k ∈ Icc 1 i, P ^ (i - k)) + a i
      = a i * ((P - 1) * ∑ k ∈ Icc 1 i, P ^ (i - k) + 1) := by ring
    _ = a i * P ^ i := by rw [geom P i hP]

/-- **Notebook lines 3190–3201, result (i) (`page81.jpg`, left page).** "General case: `ᴾE_{f(x)}` (`P < x`) and P
is prime. 1) `f(x) = ⌊x`. Let `x = a_0 Pⁿ + a_1 P^{n−1} + … + a_{n−1}P + a_n` where `0 ≤ a_n < P`
∴ `ᴾE_{⌊x} = ˣQ_P + ˣQ_{P²} + … + ˣQ_{Pⁿ} = … = (x − Σ a_n)/(P − 1)` … (i)".

This is **Legendre's formula in its digit form** (Legendre 1808): `(P − 1)·v_P(x!) = x − s_P(x)`.

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. Volume 1's formula for the exponent (page 47), then the regrouping
`quotient_sum_digits`. The hypothesis `P < x` is not needed. -/
theorem E_factorial_expansion {P : ℕ} (hP : P.Prime) {a : ℕ → ℕ} (ha : ∀ i, a i < P) (n : ℕ) :
    (P - 1) * multiplicity P (∑ i ∈ range (n + 1), a i * P ^ i)! + ∑ i ∈ range (n + 1), a i
      = ∑ i ∈ range (n + 1), a i * P ^ i := by
  rw [legendre hP (expansion_lt ha (n + 1))]
  exact quotient_sum_digits ha n

/-! ## `S_P`, the sum of the digits (lines 3210–3214; `page81.jpg`, right page) -/

/-- **Notebook line 3210.** "by definition, we have `Σ a_n` = Sum of all the digits of x being represented in
base P. Instead of `Σ a_n` lets denote this sum by `S_P`". -/
def S (P x : ℕ) : ℕ := (Nat.digits P x).sum

/-- The last digit and the rest. -/
theorem S_div_add_mod {P : ℕ} (hP : 1 < P) (x : ℕ) : S P x = S P (x / P) + x % P := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [S]
  · unfold S
    rw [Nat.digits_def' hP hx, List.sum_cons, add_comm]

/-- `S_P` of a number written as (rest)(last digit). -/
theorem S_mul_add {P : ℕ} (hP : 1 < P) (m : ℕ) {b : ℕ} (hb : b < P) : S P (P * m + b) = S P m + b := by
  rw [S_div_add_mod hP, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hb]

/-- Every number below `P^{n+1}` is `a_0 Pⁿ + … + a_n` with the digits `a = x / P^i % P`. -/
theorem expansion {P : ℕ} (hP : 0 < P) : ∀ (n x : ℕ), x < P ^ (n + 1) →
    ∑ i ∈ range (n + 1), (x / P ^ i % P) * P ^ i = x := by
  intro n
  induction n with
  | zero =>
    intro x hx
    simp only [zero_add, pow_one] at hx
    simp [Nat.mod_eq_of_lt hx]
  | succ n ih =>
    intro x hx
    rw [Finset.sum_range_succ']
    have hdiv : x / P < P ^ (n + 1) := by
      rw [Nat.div_lt_iff_lt_mul hP]
      calc x < P ^ (n + 1 + 1) := hx
        _ = P ^ (n + 1) * P := by ring
    have hstep : ∑ i ∈ range (n + 1), (x / P ^ (i + 1) % P) * P ^ (i + 1)
        = P * ∑ i ∈ range (n + 1), (x / P / P ^ i % P) * P ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ', Nat.div_div_eq_div_mul]
      ring
    rw [hstep, ih _ hdiv, pow_zero, Nat.div_one, mul_one]
    exact Nat.div_add_mod x P

/-- `S_P` is the sum of those digits. -/
theorem S_eq_sum {P : ℕ} (hP : 1 < P) : ∀ (n x : ℕ), x < P ^ (n + 1) →
    S P x = ∑ i ∈ range (n + 1), x / P ^ i % P := by
  intro n
  induction n with
  | zero =>
    intro x hx
    simp only [zero_add, pow_one] at hx
    rw [S_div_add_mod hP, Nat.div_eq_of_lt hx]
    simp [S]
  | succ n ih =>
    intro x hx
    have hdiv : x / P < P ^ (n + 1) := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      calc x < P ^ (n + 1 + 1) := hx
        _ = P ^ (n + 1) * P := by ring
    rw [Finset.sum_range_succ', S_div_add_mod hP, ih _ hdiv, pow_zero, Nat.div_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ', Nat.div_div_eq_div_mul]

/-- **Notebook lines 3211–3214 and the note `*` of line 3228 (`page81.jpg`, right page).** "∴ from (i),
`S_P = x − E_{⌊x}(P − 1)`. Now `E_{⌊x} = ˣQ_P + ˣQ_{P²} + … + ˣQ_{P^q}` ∴ `S_P = x − (P − 1) Σ ˣQ_{Pⁿ}` *.
… * Though `E_{⌊x} = Σ ˣQ_{Pⁿ}` only when P is prime, the above eqⁿ is true."

For any base `P ≥ 2`: the sum of the digits of `x` is `x − (P − 1)(ˣQ_P + ˣQ_{P²} + …)`.

*Faithfulness:* `FAITHFUL`. The note is right: the regrouping of lines 3194–3201 never uses that `P` is prime
(`quotient_sum_digits`). -/
theorem S_formula {P : ℕ} (hP : 1 < P) {x n : ℕ} (hx : x < P ^ (n + 1)) :
    (P - 1) * ∑ k ∈ Icc 1 n, x / P ^ k + S P x = x := by
  have ha : ∀ i, x / P ^ i % P < P := fun i => Nat.mod_lt _ (by omega)
  have h := quotient_sum_digits ha n
  rw [expansion (by omega) n x hx] at h
  rw [S_eq_sum hP n x hx]
  exact h

/-- **Result (i) of line 3201 with `S_P` (line 3212): `S_P = x − E_{⌊x}(P − 1)`**, `P` prime. -/
theorem E_factorial {P : ℕ} (hP : P.Prime) (x : ℕ) : (P - 1) * multiplicity P x ! + S P x = x := by
  have hx : x < P ^ (x + 1) :=
    lt_of_lt_of_le (Nat.lt_pow_self hP.one_lt) (Nat.pow_le_pow_right hP.pos (by omega))
  rw [legendre hP hx]
  exact S_formula hP.one_lt hx

/-- **Notebook line 3202 (`page81.jpg`).** "Putting P = 2, we get `E_{⌊x} = x − n`, n the no. of '1's as obtained
earlier. (∵ For P = 2, `a_n` = 1 or 0)". The sum of the binary digits is the number of ones, so this is the
result of line 3104 again.

*Faithfulness:* `FAITHFUL`. -/
theorem E_factorial_two (x : ℕ) : multiplicity 2 x ! + GeneralCase.ones x = x := by
  have h := E_factorial Nat.prime_two x
  simpa [S, GeneralCase.ones] using h

/-! ## `ᴾE_{ˣC_r} = (S_2 + S_3 − S_1)/(P − 1)` (lines 3204–3206) -/

/-- **Notebook lines 3204–3206 (`page81.jpg`).** "2) `f(x) = ˣC_r`. Let `Σ a_n` for `x = S_1`, `r = S_2`,
`x − r = S_3` ∴
`ᴾE_{ˣC_r} = (x − S_1)/(P − 1) − ((r − S_2)/(P − 1) + (x − r − S_3)/(P − 1)) = (S_2 + S_3 − S_1)/(P − 1)`."

This is **Kummer's theorem** in its digit-sum form (Kummer 1852; the formula itself is Legendre's applied
three times): `(P − 1)·v_P(C(x, r)) = s_P(r) + s_P(x − r) − s_P(x)`.

*Faithfulness:* `FAITHFUL`. -/
theorem E_choose {P : ℕ} (hP : P.Prime) {x r : ℕ} (h : r ≤ x) :
    (P - 1) * multiplicity P (x.choose r) + S P x = S P r + S P (x - r) := by
  have := Fact.mk hP
  have hfac := Nat.choose_mul_factorial_mul_factorial h
  have hm : multiplicity P x ! = multiplicity P (x.choose r) + multiplicity P r !
      + multiplicity P (x - r)! := by
    rw [← hfac, Nat.multiplicity_mul (mul_ne_zero (Nat.choose_pos h).ne' (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _),
      Nat.multiplicity_mul (Nat.choose_pos h).ne' (Nat.factorial_ne_zero _)]
  have hx := E_factorial hP x
  have hr := E_factorial hP r
  have hxr := E_factorial hP (x - r)
  rw [hm, mul_add, mul_add] at hx
  omega

/-! ## Condition for `ˣC_r` to be coprime to `P` (lines 3216–3224; `page81.jpg`, right page) -/

/-- A number all of whose digits are 0 is 0. -/
theorem eq_zero_of_digits_zero {P : ℕ} (hP : 1 < P) {r : ℕ} (h : ∀ i, r / P ^ i % P = 0) : r = 0 := by
  have hr : r < P ^ (r + 1) :=
    lt_of_lt_of_le (Nat.lt_pow_self hP) (Nat.pow_le_pow_right (by omega) (by omega))
  have := expansion (by omega) r r hr
  rw [← this]
  exact Finset.sum_eq_zero (fun i _ => by rw [h i, zero_mul])

/-- **Notebook lines 3217–3219 (`page81.jpg`).** "`x − r = a_0 Pⁿ + a_1 P^{n−1} + … + P^{n−q}(a_q − b_0) +
P^{n−q−1}(a_{q+1} − b_1) + … + (a_n − b_q)`": when no digit of `r` is larger than the digit of `x` in the same
place, the digits of `x − r` are the differences, so `S_3 = S_1 − S_2`.

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The subtraction place by place is an induction on the number of
digits. -/
theorem S_sub_of_digits_le {P : ℕ} (hP : 1 < P) : ∀ x r : ℕ,
    (∀ i, r / P ^ i % P ≤ x / P ^ i % P) → r ≤ x ∧ S P (x - r) + S P r = S P x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro r h
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · -- every digit of r is 0
      have hr : r = 0 := eq_zero_of_digits_zero hP (fun i => by
        have := h i
        simpa using this)
      subst hr
      simp [S]
    · -- the last digits, and the rest
      have h0 : r % P ≤ x % P := by simpa using h 0
      have hrest : ∀ i, r / P / P ^ i % P ≤ x / P / P ^ i % P := by
        intro i
        have := h (i + 1)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
      obtain ⟨hle, hS⟩ := ih (x / P) (Nat.div_lt_self hx hP) (r / P) hrest
      have hxd := Nat.div_add_mod x P
      have hrd := Nat.div_add_mod r P
      have hmul : P * (r / P) ≤ P * (x / P) := Nat.mul_le_mul_left P hle
      have hsub : x - r = P * (x / P - r / P) + (x % P - r % P) := by
        rw [Nat.mul_sub]
        omega
      refine ⟨by omega, ?_⟩
      rw [hsub, S_mul_add hP _ (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (by omega))),
        S_div_add_mod hP r, S_div_add_mod hP x]
      omega

/-- **Notebook lines 3216–3224, the half the notebook's formulas give.** If every digit of `r` is at most the
digit of `x` in the same place, `ˣC_r` is coprime to `P`: `S_2 + S_3 = S_1`, so `ᴾE_{ˣC_r} = 0`.

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. This half is implicit in the notebook (it argues the other half). -/
theorem coprime_choose_of_digits_le {P : ℕ} (hP : P.Prime) {x r : ℕ}
    (h : ∀ i, r / P ^ i % P ≤ x / P ^ i % P) : ¬ P ∣ x.choose r := by
  obtain ⟨hle, hS⟩ := S_sub_of_digits_le hP.one_lt x r h
  have hE := E_choose hP hle
  have hzero : (P - 1) * multiplicity P (x.choose r) = 0 := by omega
  have hP1 : P - 1 ≠ 0 := by have := hP.two_le; omega
  have hmul : multiplicity P (x.choose r) = 0 := by
    rcases Nat.mul_eq_zero.mp hzero with h1 | h1
    · exact absurd h1 hP1
    · exact h1
  exact (multiplicity_eq_zero (Nat.finiteMultiplicity_iff.mpr ⟨hP.ne_one, Nat.choose_pos hle⟩)).mp hmul

/-- **Notebook lines 3216–3224 (`page81.jpg`, right page).** "Condition for `ˣC_r` to be Coprime to P (i.e.
`ᴾE_{ˣC_r} = 0`). … Now if any of the terms `a_q − b_0, a_{q+1} − b_1, … a_n − b_q` is negative, … The constants
will need change to retain positive values and hence `S_2 + S_3 > S_1` as was proved in case of P = 2. ∴ For
`ˣC_r` to be coprime to P, condition is: `a_q > b_0, a_{q+1} > b_1, … a_n > b_q`."

With `≥` for `>`: `ˣC_r` is coprime to `P` exactly when every digit of `r` is at most the digit of `x` in the
same place. This is **Lucas's theorem** (Lucas 1878) as a criterion.

**Gap in the notebook.** "Hence `S_2 + S_3 > S_1`" (a borrow makes the digit sum of `x − r` larger) is asserted;
"as was proved in case of P = 2" refers to line 3124, where it is asserted too.

*Faithfulness:* `GAP FILLED`. The "if" half is `coprime_choose_of_digits_le`. The "only if" half is filled from
the library (Lucas's theorem, through `GeneralCase.not_dvd_choose_iff_digits`). -/
theorem coprime_choose_iff_digits {P : ℕ} (hP : P.Prime) (x r : ℕ) :
    ¬ P ∣ x.choose r ↔ ∀ i, r / P ^ i % P ≤ x / P ^ i % P :=
  GeneralCase.not_dvd_choose_iff_digits hP x r

/-- **Line 3224 as written, with strict `>`, is false:** `¹C_1 = 1` is coprime to 2, and the digit 1 of `r = 1`
is not below the digit 1 of `x = 1`. The condition has to be `≥`. -/
theorem strict_condition_false : ¬ 2 ∣ Nat.choose 1 1 ∧ ¬ (1 / 2 ^ 0 % 2 < 1 / 2 ^ 0 % 2) := by decide

/-! ## The laws of `E` for any `P` (lines 3230–3236; `page82.jpg`, left page) -/

/-- **Notebook lines 3230–3231, law 1 (`page82.jpg`).** "The laws of `E_x` applies for any value of P. These are
1) `ᴾE_{xy} = ᴾE_x + ᴾE_y`".

True for a prime `P`; **false for a composite `P`** (next theorem). The proof is the one "Power Factors" gives
for `P = 2` (lines 3031–3034): `x = P^m k_1`, `y = P^n k_2` with `k_1`, `k_2` not multiples of `P`; then
`xy = P^{m+n} k_1 k_2` and `k_1 k_2` is not a multiple of `P`. That last step is where `P` must be prime.

*Faithfulness:* `CORRECTED` (the hypothesis "P prime" added). -/
theorem law_1 {P : ℕ} (hP : P.Prime) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    multiplicity P (x * y) = multiplicity P x + multiplicity P y := by
  have hfx : FiniteMultiplicity P x := Nat.finiteMultiplicity_iff.mpr ⟨hP.ne_one, Nat.pos_of_ne_zero hx⟩
  have hfy : FiniteMultiplicity P y := Nat.finiteMultiplicity_iff.mpr ⟨hP.ne_one, Nat.pos_of_ne_zero hy⟩
  -- x = P^m k_1, y = P^n k_2
  obtain ⟨k₁, hk₁, hk₁'⟩ := hfx.exists_eq_pow_mul_and_not_dvd
  obtain ⟨k₂, hk₂, hk₂'⟩ := hfy.exists_eq_pow_mul_and_not_dvd
  apply multiplicity_eq_of_dvd_of_not_dvd
  · -- xy = P^{m+n} k_1 k_2
    rw [pow_add]
    exact mul_dvd_mul (pow_multiplicity_dvd P x) (pow_multiplicity_dvd P y)
  · -- k_1 k_2 is not a multiple of P
    intro hdvd
    have hxy : x * y = P ^ (multiplicity P x + multiplicity P y) * (k₁ * k₂) := by
      conv_lhs => rw [hk₁, hk₂]
      ring
    rw [hxy, pow_succ] at hdvd
    have := Nat.dvd_of_mul_dvd_mul_left (pow_pos hP.pos _) hdvd
    rcases (Nat.Prime.dvd_mul hP).mp this with h | h
    · exact hk₁' h
    · exact hk₂' h

/-- **Law 1 is false for `P = 4`:** `⁴E_2 + ⁴E_2 = 0` but `⁴E_4 = 1`. -/
theorem law_1_false_for_composite :
    multiplicity 4 (2 * 2) ≠ multiplicity 4 2 + multiplicity 4 2 := by
  have h1 : multiplicity 4 2 = 0 := multiplicity_eq_zero_of_not_dvd (by norm_num)
  have h2 : multiplicity 4 (2 * 2) = 1 := Nat.multiplicity_self (by norm_num)
  omega

/-- **Notebook line 3231, law 2.** "2) `ᴾE_{x/y} = ᴾE_x − ᴾE_y`" (`y` a factor of `x`). True for a prime `P`;
false for a composite `P` (`x = 4`, `y = 2`, `P = 4`: the same example).

*Faithfulness:* `CORRECTED` (the hypothesis "P prime" added). From law 1 applied to `x = (x/y)·y`. -/
theorem law_2 {P : ℕ} (hP : P.Prime) {x y : ℕ} (hx : x ≠ 0) (h : y ∣ x) :
    multiplicity P (x / y) = multiplicity P x - multiplicity P y := by
  obtain ⟨c, rfl⟩ := h
  have hy : y ≠ 0 := fun h0 => hx (by rw [h0, zero_mul])
  have hc : c ≠ 0 := fun h0 => hx (by rw [h0, mul_zero])
  rw [Nat.mul_div_cancel_left c (Nat.pos_of_ne_zero hy), mul_comm, law_1 hP hc hy]
  omega

/-- **Notebook line 3232, law 3 (`page82.jpg`).** "3) `ᴾE_{x±y} = ᴾE_y`, if `ᴾE_y < ᴾE_x`." True for every
`P ≥ 2`.

The proof is that of "Power Factors" (lines 3036–3041): `x ± y = Pⁿ(P^{m−n}k_1 ± k_2)` and the bracket is not a
multiple of `P`.

*Faithfulness:* `FAITHFUL`. -/
theorem law_3 {P : ℕ} (hP : 1 < P) {x y : ℕ} (hy : y ≠ 0)
    (h : multiplicity P y < multiplicity P x) : multiplicity P (x + y) = multiplicity P y := by
  have hfy : FiniteMultiplicity P y := Nat.finiteMultiplicity_iff.mpr ⟨by omega, Nat.pos_of_ne_zero hy⟩
  apply multiplicity_eq_of_dvd_of_not_dvd
  · exact dvd_add (pow_dvd_of_le_multiplicity h.le) (pow_multiplicity_dvd P y)
  · intro hdvd
    have hx : P ^ (multiplicity P y + 1) ∣ x := pow_dvd_of_le_multiplicity h
    exact hfy.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _) ((Nat.dvd_add_right hx).mp hdvd)

/-- Law 3 for the difference. -/
theorem law_3_sub {P : ℕ} (hP : 1 < P) {x y : ℕ} (hy : y ≠ 0) (hyx : y ≤ x)
    (h : multiplicity P y < multiplicity P x) : multiplicity P (x - y) = multiplicity P y := by
  have hfy : FiniteMultiplicity P y := Nat.finiteMultiplicity_iff.mpr ⟨by omega, Nat.pos_of_ne_zero hy⟩
  apply multiplicity_eq_of_dvd_of_not_dvd
  · exact Nat.dvd_sub (pow_dvd_of_le_multiplicity h.le) (pow_multiplicity_dvd P y)
  · intro hdvd
    have hx : P ^ (multiplicity P y + 1) ∣ x := pow_dvd_of_le_multiplicity h
    have : P ^ (multiplicity P y + 1) ∣ x - (x - y) := Nat.dvd_sub hx hdvd
    rw [Nat.sub_sub_self hyx] at this
    exact hfy.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _) this

/-- **Notebook line 3234, law 4.** "4) If `ᴾE_x = ᴾE_y`, `ᴾE_{x±y} ≥ (ᴾE_y = ᴾE_x)`." True for every `P ≥ 2`
(for the difference, when it is not 0; for 0 see law 5).

*Faithfulness:* `FAITHFUL` ("Power Factors", lines 3043–3046: `x ± y = P^m(k_1 ± k_2)`). -/
theorem law_4 {P : ℕ} (hP : 1 < P) {x y : ℕ} (hxy : x + y ≠ 0)
    (h : multiplicity P x = multiplicity P y) : multiplicity P y ≤ multiplicity P (x + y) := by
  have hf : FiniteMultiplicity P (x + y) :=
    Nat.finiteMultiplicity_iff.mpr ⟨by omega, Nat.pos_of_ne_zero hxy⟩
  apply hf.le_multiplicity_of_pow_dvd
  exact dvd_add (h ▸ pow_multiplicity_dvd P x) (pow_multiplicity_dvd P y)

/-- Law 4 for the difference. -/
theorem law_4_sub {P : ℕ} (hP : 1 < P) {x y : ℕ} (hxy : y < x)
    (h : multiplicity P x = multiplicity P y) : multiplicity P y ≤ multiplicity P (x - y) := by
  have hf : FiniteMultiplicity P (x - y) :=
    Nat.finiteMultiplicity_iff.mpr ⟨by omega, Nat.sub_pos_of_lt hxy⟩
  apply hf.le_multiplicity_of_pow_dvd
  exact Nat.dvd_sub (h ▸ pow_multiplicity_dvd P x) (pow_multiplicity_dvd P y)

/-- **Notebook line 3235, law 5.** "5) `ᴾE_0 = ∞`": every power of `P` divides 0.

*Faithfulness:* `FAITHFUL`. -/
theorem law_5 (P : ℕ) : emultiplicity P 0 = ⊤ := emultiplicity_zero_right P

/-- **Notebook line 3236, law 6.** "6) `¹E_x = ∞`": every power of 1 divides `x`.

*Faithfulness:* `FAITHFUL`. -/
theorem law_6 (x : ℕ) : emultiplicity 1 x = ⊤ := emultiplicity_one_left x

/-! ## `E` of a function of `x` (lines 3240–3248; `page82.jpg`, left page) -/

/-- **Notebook line 3240.** "But x is dependent of P i.e., `x = f(P) = Pq`, where `E_q = E_x − 1`, unless
`E_x = 0`. (P is a prime no.)". True for every `P ≥ 2`, prime or not.

*Faithfulness:* `FAITHFUL`. -/
theorem E_of_base_mul {P : ℕ} (hP : 1 < P) {q : ℕ} (hq : q ≠ 0) :
    multiplicity P q = multiplicity P (P * q) - 1 := by
  rw [multiplicity_base_mul hP hq, Nat.add_sub_cancel]

/-- **Notebook line 3241.** "if `y = F_x`, i.e. the x-th term of the General Fibonacci series … If `x = 3`,
`²E_3 = 0`, But `²E_{F_3} = ²E_2 = 1`."

*Faithfulness:* `FAITHFUL` (a numerical example). -/
theorem fibonacci_example : multiplicity 2 3 = 0 ∧ multiplicity 2 (Nat.fib 3) = 1 := by
  refine ⟨multiplicity_eq_zero_of_not_dvd (by norm_num), ?_⟩
  rw [show Nat.fib 3 = 2 by rfl]
  exact Nat.multiplicity_self (by norm_num)

/-- **Notebook line 3242.** "Again if `x > P`, then `E_{⌊x} ≠ 0`, even if `E_x = 0`." (Also for `x = P`.)

*Faithfulness:* `FAITHFUL`. `P` is one of the factors of `⌊x`. -/
theorem E_factorial_ne_zero {P x : ℕ} (hP : 1 < P) (h : P ≤ x) : multiplicity P x ! ≠ 0 := by
  have hf : FiniteMultiplicity P x ! :=
    Nat.finiteMultiplicity_iff.mpr ⟨by omega, Nat.factorial_pos x⟩
  exact (multiplicity_ne_zero hf).mpr (Nat.dvd_factorial (by omega) h)

/-- **Notebook line 3243.** "Infact in some cases, `E_{f(x)}` is always `> 0` if `E_x = 0`. For e.g., if
`f(x) = x^{P−1} − 1` and `E_x = 0` then `ᴾE_{f(x)} ≥ 1`."

This is Fermat's little theorem, Theorem 1 of Volume 1, in the language of `E`.

*Faithfulness:* a restatement of Volume 1's Theorem 1 (whose proof has the one gap recorded there). -/
theorem E_fermat {P x : ℕ} (hP : P.Prime) (hx : ¬ P ∣ x) : 1 ≤ emultiplicity P (x ^ (P - 1) - 1) := by
  have h : P ^ 1 ∣ x ^ (P - 1) - 1 := by
    rw [pow_one]
    exact Rediscovery.V1.Ch2.theorem_1 hP hx
  exact_mod_cast le_emultiplicity_of_pow_dvd h

/-- **Notebook line 3244 (`page82.jpg`).** "Again if `f(x) = ⌊x−2 − 1` then `ˣE_{f(x)} = 1`. This is surely
the case when x is prime."

For a prime `x`, `x` divides `⌊x−2 − 1`: Volume 1 §5.3. So `ˣE_{f(x)} ≥ 1`.

*Faithfulness:* `CORRECTED`. "`= 1`" is false (next theorem); "`≥ 1`" is Volume 1's result. -/
theorem E_wilson {x : ℕ} (hx : x.Prime) : 1 ≤ emultiplicity x ((x - 2)! - 1) := by
  have h : x ^ 1 ∣ (x - 2)! - 1 := by
    rw [pow_one]
    exact Rediscovery.V1.Ch5.prime_dvd_factorial_sub_two_sub_one hx
  exact_mod_cast le_emultiplicity_of_pow_dvd h

/-- **"`ˣE_{⌊x−2 − 1} = 1`" fails for the prime 11:** `11²` divides `⌊9 − 1 = 362879 = 11² · 2999`. (It also
fails for `x = 2` and `x = 3`, where `⌊x−2 − 1 = 0`.) -/
theorem E_wilson_eq_one_false : 11 ^ 2 ∣ (11 - 2)! - 1 := by decide

/-- **Notebook line 3248 (`page82.jpg`).** "`ˣE_{⌊x−2}` cannot be calculated as was given earlier since
`x > x − 2`. (Except when x is prime)": for a prime `x` it is 0, since `x` is not among the factors of `⌊x−2`.

*Faithfulness:* `FAITHFUL`. -/
theorem E_prime_factorial_sub_two {x : ℕ} (hx : x.Prime) : multiplicity x (x - 2)! = 0 := by
  apply multiplicity_eq_zero_of_not_dvd
  intro h
  have h1 := hx.dvd_factorial.mp h
  have h2 := hx.two_le
  omega

/-- **Notebook lines 3254–3256 (`page82.jpg`, right page).** "Now ∵ `(P_1, …, P_n) < x`, we can assume they're
`≤ x − 2`. ∵ No prime factor of x can be equal to `x − 1`. ∴ `^{P_r}E_{⌊x−2} > 0`."

*Faithfulness:* `FAITHFUL`. (Volume 1 §5.3 has "all prime factors are less than `P − 2`", which fails for 9;
here it is `≤`, which is right.) -/
theorem prime_factor_E_pos {x p : ℕ} (hx : ¬ x.Prime) (hx0 : 0 < x) (hp : p.Prime) (h : p ∣ x) :
    p ≤ x - 2 ∧ 0 < multiplicity p (x - 2)! := by
  have hle : p ≤ x := Nat.le_of_dvd hx0 h
  have hne : p ≠ x := fun e => hx (e ▸ hp)
  have hne1 : p ≠ x - 1 := by
    intro e
    -- then p divides x and x − 1, so it divides 1
    have h1 : p ∣ x - (x - 1) := Nat.dvd_sub h (Dvd.intro 1 (by omega))
    have h2 : x - (x - 1) = 1 := by omega
    rw [h2] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  have hp2 : p ≤ x - 2 := by omega
  refine ⟨hp2, ?_⟩
  have hf : FiniteMultiplicity p (x - 2)! :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, Nat.factorial_pos _⟩
  exact Nat.pos_of_ne_zero ((multiplicity_ne_zero hf).mpr (hp.dvd_factorial.mpr hp2))

/-- **Notebook lines 3248–3258 (`page82.jpg`, right page).** "`ˣE_{⌊x−2}` cannot be calculated as was given
earlier since `x > x − 2`. (Except when x is prime). In that case, let `x = P_1^{e_1} P_2^{e_2} … P_n^{e_n}` …
i.e. x is not prime. Now ∵ `(P_1, …, P_n) < x`, we can assume they're `≤ x − 2`. ∵ No prime factor of x can be
equal to `x − 1`. ∴ `^{P_r}E_{⌊x−2} > 0`. Let `⌊x−2 = P_1^{…} … P_n^{…}·k` … ∴
`⌊x−2 / x = P_1^{…−e_1} … P_n^{…−e_n} k` which is a whole positive no. ∴ `ˣE_{⌊x−2} ≠ 0`."

A composite `x` divides `⌊x−2`. **False for `x = 4`** (`⌊2 = 2`); true for every composite `x > 4`. The
notebook shows only that each prime factor of `x` divides `⌊x−2`, then takes the quotient to be whole. The same
statement, with the same exception missing, is in Volume 1 §5.3.

*Faithfulness:* `CORRECTED`; the proof is Volume 1's (`composite_dvd_factorial_sub_two`, which splits
`x = ab` and treats `a = b` separately), not the notebook's argument, which has the gap just described. -/
theorem composite_dvd_factorial {x : ℕ} (h4 : 4 < x) (hx : ¬ x.Prime) : multiplicity x (x - 2)! ≠ 0 := by
  have hf : FiniteMultiplicity x (x - 2)! :=
    Nat.finiteMultiplicity_iff.mpr ⟨by omega, Nat.factorial_pos _⟩
  exact (multiplicity_ne_zero hf).mpr (Rediscovery.V1.Ch5.composite_dvd_factorial_sub_two h4 hx)

/-- The exception: 4 is composite and does not divide `⌊2`. -/
theorem composite_dvd_factorial_false_at_four : ¬ (4 ∣ (4 - 2)!) := by decide

/-- A power of `x` divides `N` exactly when, for every prime factor of `x`, its exponent in `N` is at least
that many times its exponent in `x`. -/
theorem pow_dvd_iff_exponents {x N : ℕ} (hx : x ≠ 0) (hN : N ≠ 0) (m : ℕ) :
    x ^ m ∣ N ↔ ∀ p ∈ x.primeFactors, m * multiplicity p x ≤ multiplicity p N := by
  rw [← Nat.factorization_prime_le_iff_dvd (pow_ne_zero m hx) hN]
  constructor
  · intro h p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have := h p pp
    rw [Nat.factorization_pow] at this
    simpa [Nat.factorization_def _ pp] using this
  · intro h p pp
    rw [Nat.factorization_pow]
    by_cases hpx : p ∣ x
    · have := h p (Nat.mem_primeFactors.mpr ⟨pp, hpx, hx⟩)
      simpa [Nat.factorization_def _ pp] using this
    · simp [Nat.factorization_eq_zero_of_not_dvd hpx]

/-- **Notebook line 3263 (`page82.jpg`).** "It is also evident `ˣE_{⌊x−2} = m`, where `^{P_1}E_{⌊x−2} ≥ m e_1`,
`^{P_2}E_{⌊x−2} ≥ m e_2`, …, `^{P_n}E_{⌊x−2} ≥ m e_n` and there is atleast one Prime factor of x say `P_r` such
that `^{P_r}E_{⌊x−2} < e_r(m + 1)`."

The exponent of a composite `x` in a number `N`, from the exponents of the prime factors of `x` (here for any
`N > 0`, not only `⌊x−2`).

*Faithfulness:* `STATEMENT ONLY` ("It is also evident"); proved from unique factorization (library). -/
theorem E_composite {x N : ℕ} (hx : 1 < x) (hN : 0 < N) (m : ℕ) :
    multiplicity x N = m ↔
      (∀ p ∈ x.primeFactors, m * multiplicity p x ≤ multiplicity p N) ∧
      ∃ p ∈ x.primeFactors, multiplicity p N < (m + 1) * multiplicity p x := by
  have hf : FiniteMultiplicity x N := Nat.finiteMultiplicity_iff.mpr ⟨by omega, hN⟩
  rw [hf.multiplicity_eq_iff, pow_dvd_iff_exponents (by omega) hN.ne',
    pow_dvd_iff_exponents (by omega) hN.ne']
  push Not
  rfl

/-- **Notebook lines 3264–3266 (`page82.jpg`).** "If `x = (P^{n+1} − 1)/(P − 1) = Pⁿ + P^{n−1} + … + 1`
∴ `Σ a_n = n + 1` ∴ `ᴾE_{⌊x} = (x − n − 1)/(P − 1)`."

*Faithfulness:* `FAITHFUL`. Result (i) with every digit equal to 1. -/
theorem E_factorial_repunit {P : ℕ} (hP : P.Prime) (n : ℕ) :
    (P - 1) * multiplicity P (∑ i ∈ range (n + 1), P ^ i)! + (n + 1) = ∑ i ∈ range (n + 1), P ^ i := by
  have h := E_factorial_expansion hP (a := fun _ => 1) (fun _ => hP.one_lt) n
  simpa using h

/-- The number of line 3264 is `(P^{n+1} − 1)/(P − 1)`. -/
theorem repunit_eq {P : ℕ} (hP : 2 ≤ P) (n : ℕ) :
    ∑ i ∈ range (n + 1), P ^ i = (P ^ (n + 1) - 1) / (P - 1) := Nat.geomSum_eq hP (n + 1)

end Rediscovery.V2.PrimeBase
