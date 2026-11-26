import Mathlib
import Rediscovery.Volume1.Ch5_Sec4_CaseII_HighestPower

/-!
# Volume 2, lines 2997–3089: "Power Factors" (the power of 2 in a number, in `x!` and in `ˣC_r`)

Notebook: `diary/volume_2/raw_research_notebook.md`, the section "Power Factors" (line 2997) up to the heading
"General case" (line 3091). **The section continues into "General case"** (`E_{x!} = x − n`, `n` the number of
1s in the binary form of `x`), which is the next file.

## What the section does

`ᵐE_P` is the exponent of the prime `P` in `m` (in modern terms the `P`-adic valuation `v_P(m)`); for
`P = 2` it is written `E_m`.

* `E_{x!} = ˣQ₂ + ˣQ₄ + …` (Legendre's formula; Volume 1, page 47, has it for every prime).
* `E_{ˣC_r} = Σ_k ⌊(ʳR_{2ᵏ} + ˣ⁻ʳR_{2ᵏ})/2ᵏ⌋`, each term `0` or `1`: the power of 2 in a binomial coefficient
  is the number of carries when `r` and `x − r` are added in binary. This is **Kummer's theorem** (1852)
  for the prime 2 (`E_choose_carries`, `E_choose_card`).
* `E_{xy} = E_x + E_y`; `E_{x±y} = E_y` if `E_x > E_y`; `E_{x+y} > E_y` if `E_x = E_y` (the valuation
  laws).
* Bounds `x − (q + 1) ≤ E_{x!} ≤ x − 2` for `2^q < x < 2^{q+1}`, and the exact values at `x = 2^q` and
  `x = 2^q + 1`.

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `ᵐE_P` | exponent of the factor `P` for `m` | `Ep P m` (the library's `multiplicity P m`) |
| `E_m` | the same for `P = 2` | `E m` |
| `ᵃQ_b`, `ᵃR_b` | quotient and remainder of `a` by `b` | `a / b`, `a % b` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `⌊x` | factorial | `x.factorial` |
| `ˣC_r` | binomial coefficient | `x.choose r` |
-/

namespace Rediscovery.V2.PowerFactors

open Finset

/-! ## The definition (lines 2999–3001, page 77) -/

/-- **Notebook lines 2999–3000 (page 77).** "If P is a prime no. and m is any other no. greater than or
equal to P then if `Pⁿ = F(m)` and `P ≠ F(m/Pⁿ)` then n is called the exponent of factor P for m and is
denoted `ᵐE_P`."

Defined as the library's `multiplicity`; that it is the notebook's `n` is `Ep_eq_of` and `Ep_spec`.
Modern name: the `P`-adic valuation `v_P(m)`. -/
noncomputable def Ep (P m : ℕ) : ℕ := multiplicity P m

/-- **Notebook line 3000 (page 77).** "If `P = 2`, it is simply denoted as `E_m`." -/
noncomputable def E (m : ℕ) : ℕ := Ep 2 m

/-- The notebook's definition determines `n`: if `Pⁿ` is a factor of `m` and `P` is not a factor of `m/Pⁿ`,
then `n = ᵐE_P`. -/
theorem Ep_eq_of {P m n : ℕ} (h1 : P ^ n ∣ m) (h2 : ¬ P ∣ m / P ^ n) : Ep P m = n := by
  apply multiplicity_eq_of_dvd_of_not_dvd h1
  intro h
  apply h2
  apply Nat.dvd_div_of_mul_dvd
  rw [← pow_succ]
  exact h

/-- And `ᵐE_P` has the two properties of the definition, for a prime `P` and `m > 0`. (The notebook's
condition "m greater than or equal to P" is not needed.) -/
theorem Ep_spec {P m : ℕ} (hP : P.Prime) (hm : 0 < m) : P ^ Ep P m ∣ m ∧ ¬ P ∣ m / P ^ Ep P m := by
  refine ⟨pow_multiplicity_dvd P m, fun h => ?_⟩
  have hdvd : P ^ (Ep P m + 1) ∣ m := by
    obtain ⟨c, hc⟩ := h
    refine ⟨c, ?_⟩
    rw [pow_succ, mul_assoc, ← hc,
      Nat.mul_div_cancel' (show P ^ Ep P m ∣ m from pow_multiplicity_dvd P m)]
  have h' : multiplicity P m + 1 ≤ multiplicity P m :=
    (Nat.pow_dvd_iff_le_multiplicity hP.ne_one hm.ne').mp hdvd
  omega

/-- **Notebook line 3001 (page 77).** "It is evident that `0 ≤ E_m`. If `2 ≠ F(m)`, `n = E_m = 0`."

*Faithfulness: FAITHFUL.* -/
theorem E_eq_zero_of_not_dvd {m : ℕ} (h : ¬ 2 ∣ m) : E m = 0 :=
  Ep_eq_of (by simp) (by simpa using h)

/-! ## Note 1: `E_{xy} = E_x + E_y` (lines 3031–3034, page 77)

Placed first because the notebook's formula for `ˣC_r` (line 3011) already uses it. -/

/-- A number written as `2ᵐ·k` with `k` odd has `E = m`. -/
theorem E_two_pow_mul_odd (m : ℕ) {k : ℕ} (hk : Odd k) : E (2 ^ m * k) = m := by
  apply Ep_eq_of (Dvd.intro k rfl)
  rw [Nat.mul_div_cancel_left k (by positivity)]
  exact hk.not_two_dvd_nat

/-- **Notebook line 3032 (page 77).** "Let `E_x = m` … ∴ `x = 2ᵐk₁` … where `k₁` ∈ odd": every `x > 0` is
`2^{E_x}` times an odd number. -/
theorem exists_odd_part {x : ℕ} (hx : 0 < x) : ∃ k, Odd k ∧ x = 2 ^ E x * k := by
  obtain ⟨h1, h2⟩ := Ep_spec Nat.prime_two hx
  exact ⟨x / 2 ^ E x, Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp h2), (Nat.mul_div_cancel' h1).symm⟩

/-- **Notebook lines 3031–3034 (page 77), Note 1.** "`E_{xy} = E_x + E_y`. Let `E_x = m` and `E_y = n`
∴ `x = 2ᵐk₁`, `y = 2ⁿk₂` where `k₁, k₂` ∈ odd ∴ `xy = 2^{m+n}k₁k₂ = 2^{m+n}k₃` where `k₃` ∈ odd
∴ `E_{xy} = m + n = E_x + E_y`."

The valuation of a product (`v₂(xy) = v₂(x) + v₂(y)`).

*Faithfulness: FAITHFUL.* -/
theorem E_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : E (x * y) = E x + E y := by
  obtain ⟨k₁, hk₁, hx'⟩ := exists_odd_part hx
  obtain ⟨k₂, hk₂, hy'⟩ := exists_odd_part hy
  -- xy = 2^{m+n} k₁k₂
  have hxy : x * y = 2 ^ (E x + E y) * (k₁ * k₂) := by
    conv_lhs => rw [hx', hy']
    ring
  rw [hxy]
  -- k₃ = k₁k₂ is odd
  exact E_two_pow_mul_odd _ (hk₁.mul hk₂)

/-- **Notebook line 3034 (page 77).** "(Similarly, `E_{x/y} = E_x − E_y`)", when `y` is a factor of `x`.

*Faithfulness: FAITHFUL, DETAIL ADDED ("similarly": from `x = y·(x/y)` and Note 1).* -/
theorem E_div {x y : ℕ} (hx : 0 < x) (hy : y ∣ x) : E (x / y) = E x - E y := by
  have hy0 : 0 < y := Nat.pos_of_dvd_of_pos hy hx
  have hq : 0 < x / y := Nat.div_pos (Nat.le_of_dvd hx hy) hy0
  have h := E_mul hy0 hq
  rw [Nat.mul_div_cancel' hy] at h
  omega

/-! ## (i) `E` of a factorial (lines 3005–3007, page 77) -/

/-- **Notebook lines 3005–3007 (page 77), (i).** "Among `x, x − 1, …, 1`, 2 is present `ˣQ₂` times, `2²` is
present `ˣQ₄` times, `2³` is present `ˣQ₈` times and so on. But when `4 = F(q)` then `2 = F(q)` also ∴ 2 is
already counted. An extra 2 (∵ 4 = 2 × 2) is counted. Similarly `ˣQ₈, ˣQ₁₆ …` etc. are counted once. Hence
`E_m = ˣQ₂ + ˣQ₄ + …`"

Legendre's formula (1808) for the prime 2. **This repeats Volume 1, page 47** (lines 1546–1552 there),
where the same count is made for any prime; the Lean proof is Volume 1's (`V1.Ch5.legendre`), which makes
the count exact as an exchange of the order of summation. The sum stops at `2ᵏ` once `x < 2^{k+1}`.

*Faithfulness: FAITHFUL, DETAIL ADDED (as in Volume 1).* -/
theorem E_factorial {x k : ℕ} (hk : x < 2 ^ (k + 1)) :
    E x.factorial = ∑ i ∈ Icc 1 k, x / 2 ^ i :=
  Rediscovery.V1.Ch5.legendre Nat.prime_two hk

/-! ## (ii) `E` of a binomial coefficient: Kummer's theorem for 2 (lines 3009–3027, page 77) -/

/-- **Notebook lines 3009–3011 (page 77), (ii).** "Let `f(x) = ˣC_r`. `ˣC_r = ⌊x / (⌊x−r · ⌊r)`
∴ `E_{ˣC_r} = E_{⌊x} − (E_{⌊x−r} + E_{⌊r})`."

Written without subtraction: `E_{ˣC_r} + (E_{r!} + E_{(x−r)!}) = E_{x!}`.

*Faithfulness: FAITHFUL (from `ˣC_r · r! · (x − r)! = x!` and Note 1).* -/
theorem E_choose_factorial {x r : ℕ} (h : r ≤ x) :
    E (x.choose r) + (E r.factorial + E (x - r).factorial) = E x.factorial := by
  have hc : 0 < x.choose r := Nat.choose_pos h
  rw [← Nat.choose_mul_factorial_mul_factorial h,
    E_mul (Nat.mul_pos hc (Nat.factorial_pos r)) (Nat.factorial_pos _),
    E_mul hc (Nat.factorial_pos r)]
  ring

/-- **Notebook lines 3015–3016 (page 77).** "`E_{f(x)} = ˣQ₂ + ˣQ₄ + … − (ʳQ₂ + ʳQ₄ + … + ˣ⁻ʳQ₂ + ˣ⁻ʳQ₄ + …)
= (ˣQ₂ − (ʳQ₂ + ˣ⁻ʳQ₂)) + (ˣQ₄ − (ʳQ₄ + ˣ⁻ʳQ₄)) + …`"

*Faithfulness: FAITHFUL ((i) for `x`, `r` and `x − r`, grouped by the power of 2).* -/
theorem E_choose_sum {x r K : ℕ} (h : r ≤ x) (hK : x < 2 ^ (K + 1)) :
    E (x.choose r) + ∑ i ∈ Icc 1 K, (r / 2 ^ i + (x - r) / 2 ^ i) = ∑ i ∈ Icc 1 K, x / 2 ^ i := by
  have hr : r < 2 ^ (K + 1) := lt_of_le_of_lt h hK
  have hxr : x - r < 2 ^ (K + 1) := lt_of_le_of_lt (Nat.sub_le x r) hK
  rw [sum_add_distrib, ← E_factorial hK, ← E_factorial hr, ← E_factorial hxr]
  exact E_choose_factorial h

/-- The "carry" of two remainders is `1` if they add up to the divisor or more, otherwise `0`. -/
theorem carry_eq_ite {a b d : ℕ} (hd : 0 < d) :
    (a % d + b % d) / d = if d ≤ a % d + b % d then 1 else 0 := by
  have h1 : a % d < d := Nat.mod_lt _ hd
  have h2 : b % d < d := Nat.mod_lt _ hd
  split_ifs with hle
  · exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · exact Nat.div_eq_of_lt (by omega)

/-- **Notebook lines 3016–3022 (page 77).** "Now `ˣQ₂ − (ʳQ₂ + ˣ⁻ʳQ₂) = ˣQ₂ − ((r − ʳR₂)/2 +
(x − r − ˣ⁻ʳR₂)/2) = (x − ˣR₂)/2 − (x − (ʳR₂ + ˣ⁻ʳR₂))/2 = (ʳR₂ + ˣ⁻ʳR₂ − ˣR₂)/2 = ^{ʳR₂ + ˣ⁻ʳR₂}Q₂
(∵ `ˣR₂ < 2`)", for any divisor `d` in place of 2.

The quotient of `x` exceeds the sum of the quotients of `r` and `x − r` by the quotient of the sum of
their remainders.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook does the divisor 2 and passes to `4, 8, …` with "∴"; the
same computation works for any divisor.* -/
theorem quot_split {x r d : ℕ} (hd : 0 < d) (h : r ≤ x) :
    x / d = r / d + (x - r) / d + (r % d + (x - r) % d) / d := by
  have hx : (r + (x - r)) / d = x / d := by rw [Nat.add_sub_cancel' h]
  rw [← hx, Nat.add_div hd, carry_eq_ite hd]

/-- The step "(∵ `ˣR₂ < 2`)" of line 3022, for a divisor `d`: `ʳR_d + ˣ⁻ʳR_d − ˣR_d` is `d` times the
quotient of `ʳR_d + ˣ⁻ʳR_d` by `d`. -/
theorem rem_split {x r d : ℕ} (h : r ≤ x) :
    r % d + (x - r) % d = x % d + d * ((r % d + (x - r) % d) / d) := by
  have hx : x % d = (r % d + (x - r) % d) % d := by
    rw [← Nat.add_mod, Nat.add_sub_cancel' h]
  rw [hx]
  exact (Nat.mod_add_div _ _).symm

/-- **Notebook line 3025 (page 77).** "∴ `E_{f(x)} = ^{ʳR₂ + ˣ⁻ʳR₂}Q₂ + ^{ʳR₄ + ˣ⁻ʳR₄}Q₄ + …`":

`E_{ˣC_r} = Σ_{k ≥ 1} ⌊(r mod 2ᵏ + (x − r) mod 2ᵏ)/2ᵏ⌋`.

This is **Kummer's theorem** (E. Kummer, 1852) for the prime 2: the `k`th term is the carry out of the
lowest `k` binary places when `r` and `x − r` are added, so the power of 2 in `ˣC_r` is the number of
carries in that addition. The notebook reaches it from Legendre's formula by its own computation; the
library has the theorem as `Nat.Prime.multiplicity_choose` (see `E_choose_card`).

*Faithfulness: FAITHFUL, DETAIL ADDED (the divisor 2 of the notebook's computation replaced by `2ᵏ`).* -/
theorem E_choose_carries {x r K : ℕ} (h : r ≤ x) (hK : x < 2 ^ (K + 1)) :
    E (x.choose r) = ∑ i ∈ Icc 1 K, (r % 2 ^ i + (x - r) % 2 ^ i) / 2 ^ i := by
  have h1 := E_choose_sum h hK
  have h2 : ∑ i ∈ Icc 1 K, x / 2 ^ i = ∑ i ∈ Icc 1 K, (r / 2 ^ i + (x - r) / 2 ^ i)
      + ∑ i ∈ Icc 1 K, (r % 2 ^ i + (x - r) % 2 ^ i) / 2 ^ i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => quot_split (by positivity) h
  omega

/-- **Notebook line 3025 (page 77).** "Now `(^{ʳR_{2ⁿ} + ˣ⁻ʳR_{2ⁿ}}Q_{2ⁿ})` can maximum be 1 or else 0."

*Faithfulness: FAITHFUL, DETAIL ADDED (each remainder is less than the divisor, so the sum is less than
twice the divisor).* -/
theorem carry_le_one {a b d : ℕ} (hd : 0 < d) : (a % d + b % d) / d ≤ 1 := by
  rw [carry_eq_ite hd]
  split_ifs <;> omega

/-- Kummer's theorem in its usual form: `E_{ˣC_r}` is the number of places `k` at which
`r mod 2ᵏ + (x − r) mod 2ᵏ ≥ 2ᵏ` (the number of carries). -/
theorem E_choose_card {x r K : ℕ} (h : r ≤ x) (hK : x < 2 ^ (K + 1)) :
    E (x.choose r) = ((Icc 1 K).filter (fun i => 2 ^ i ≤ r % 2 ^ i + (x - r) % 2 ^ i)).card := by
  rw [E_choose_carries h hK, card_filter]
  exact sum_congr rfl fun i _ => carry_eq_ite (by positivity)

/-- **Notebook line 3026 (page 77).** "If `x ≥ 2ⁿ` but `(r, x − r) < 2ⁿ` then it's 1."

*Faithfulness: FAITHFUL, DETAIL ADDED (then the remainders are `r` and `x − r`, whose sum is `x`).* -/
theorem carry_eq_one {x r d : ℕ} (h : r ≤ x) (hx : d ≤ x) (hr : r < d) (hxr : x - r < d) :
    (r % d + (x - r) % d) / d = 1 := by
  rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hxr, Nat.add_sub_cancel' h]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- **Notebook line 3027 (page 77), first half.** "but if `x < 2ⁿ` … it is 0."

*Faithfulness: FAITHFUL, DETAIL ADDED.* -/
theorem carry_eq_zero {x r d : ℕ} (h : r ≤ x) (hx : x < d) : (r % d + (x - r) % d) / d = 0 := by
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel' h]
  exact Nat.div_eq_of_lt hx

/-- **Notebook line 3027 (page 77), second half: "or `(r / x − r) ≥ 2ⁿ`, it is 0" is false.** With `x = 6`,
`r = 3`, `2ⁿ = 2`: `r ≥ 2ⁿ` and the term is `(1 + 1)/2 = 1`. (Indeed `⁶C₃ = 20` has `E = 2`, the two
carries of `11 + 11` in binary.) -/
theorem carry_remark_counterexample :
    (3 % 2 + (6 - 3) % 2) / 2 = 1 ∧ 3 ≥ 2 ∧ Nat.choose 6 3 = 20 ∧
      ∑ i ∈ Icc 1 2, (3 % 2 ^ i + (6 - 3) % 2 ^ i) / 2 ^ i = 2 := by
  decide

/-- A check of the carry formula: `E` of `⁶C₃ = 20 = 2²·5` is 2. -/
theorem E_choose_example : E (Nat.choose 6 3) = 2 := by
  rw [E_choose_carries (by norm_num : 3 ≤ 6) (by norm_num : 6 < 2 ^ (2 + 1))]
  decide

/-! ## Notes 2 and 3: `E` of a sum or difference (lines 3036–3046, pages 77–78) -/

/-- **Notebook lines 3036–3041 (page 77), Note 2, for the sum.** "If `E_x > E_y` then `E_{x±y} = E_y`. Let
`E_x = m`, `E_y = n` such that `m > n` ∴ `x = 2ᵐk₁`, `y = 2ⁿk₂`, `(k₁, k₂)` odd ∴ `x ± y = 2ᵐk₁ ± 2ⁿk₂
= 2ⁿ(2^{m−n}k₁ ± k₂)` (∵ `m > n`) `= 2ⁿ(2a ± b)` where b is odd ∴ `2a + b` is odd ∴ `E_{x±y} = n = E_y`."

The valuation of a sum of numbers with different valuations is the smaller one.

*Faithfulness: FAITHFUL.* -/
theorem E_add_of_gt {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : E y < E x) : E (x + y) = E y := by
  obtain ⟨k₁, hk₁, hx'⟩ := exists_odd_part hx
  obtain ⟨k₂, hk₂, hy'⟩ := exists_odd_part hy
  have hpow : 2 ^ E x = 2 ^ E y * 2 ^ (E x - E y) := by
    rw [← pow_add]; congr 1; omega
  -- x + y = 2ⁿ(2^{m−n}k₁ + k₂)
  have hsum : x + y = 2 ^ E y * (2 ^ (E x - E y) * k₁ + k₂) := by
    conv_lhs => rw [hx', hy', hpow]
    ring
  rw [hsum]
  apply E_two_pow_mul_odd
  -- 2a + b is odd
  have heven : Even (2 ^ (E x - E y) * k₁) :=
    Even.mul_right (Nat.even_pow.mpr ⟨even_two, by omega⟩) _
  exact heven.add_odd hk₂

/-- **Notebook lines 3036–3041 (page 77), Note 2, for the difference** (`x > y`).

*Faithfulness: FAITHFUL.* -/
theorem E_sub_of_gt {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : E y < E x) (hlt : y < x) :
    E (x - y) = E y := by
  obtain ⟨k₁, hk₁, hx'⟩ := exists_odd_part hx
  obtain ⟨k₂, hk₂, hy'⟩ := exists_odd_part hy
  have hpow : 2 ^ E x = 2 ^ E y * 2 ^ (E x - E y) := by
    rw [← pow_add]; congr 1; omega
  have hx'' : x = 2 ^ E y * (2 ^ (E x - E y) * k₁) := by
    conv_lhs => rw [hx', hpow]
    ring
  have hle : k₂ ≤ 2 ^ (E x - E y) * k₁ := by
    by_contra hcon
    have hxy : x ≤ y := by
      conv_lhs => rw [hx'']
      conv_rhs => rw [hy']
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  -- x − y = 2ⁿ(2^{m−n}k₁ − k₂)
  have hdiff : x - y = 2 ^ E y * (2 ^ (E x - E y) * k₁ - k₂) := by
    rw [Nat.mul_sub]
    exact congrArg₂ (fun u v => u - v) hx'' hy'
  rw [hdiff]
  apply E_two_pow_mul_odd
  have heven : Even (2 ^ (E x - E y) * k₁) :=
    Even.mul_right (Nat.even_pow.mpr ⟨even_two, by omega⟩) _
  exact Nat.Even.sub_odd hle heven hk₂

/-- **Notebook lines 3043–3046, Note 3, for the sum.** "If `E_x = E_y`, `E_{x+y} > E_y`. Let
`E_x = E_y = m`. `x + y = 2ᵐ(k₁ ± k₂)`, `(k₁, k₂)` ∈ odd ∴ `k₁ ± k₂` is even. Hence
`E_{x+y} > (m = E_y = E_x)`."

*Faithfulness: FAITHFUL.* -/
theorem E_add_of_eq {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : E x = E y) : E y < E (x + y) := by
  obtain ⟨k₁, hk₁, hx'⟩ := exists_odd_part hx
  obtain ⟨k₂, hk₂, hy'⟩ := exists_odd_part hy
  have hsum : x + y = 2 ^ E y * (k₁ + k₂) := by
    conv_lhs => rw [hx', hy', h]
    ring
  -- k₁ + k₂ is even
  obtain ⟨c, hc⟩ := hk₁.add_odd hk₂
  have hdvd : 2 ^ (E y + 1) ∣ x + y := ⟨c, by rw [hsum, hc, pow_succ]; ring⟩
  exact (Nat.pow_dvd_iff_le_multiplicity (by norm_num : (2 : ℕ) ≠ 1) (by omega : x + y ≠ 0)).mp hdvd

/-- **Notebook line 3046, Note 3, for the difference** (`x > y`): `E_{x−y} > E_y` when `E_x = E_y`.

*Faithfulness: FAITHFUL.* -/
theorem E_sub_of_eq {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : E x = E y) (hlt : y < x) :
    E y < E (x - y) := by
  obtain ⟨k₁, hk₁, hx'⟩ := exists_odd_part hx
  obtain ⟨k₂, hk₂, hy'⟩ := exists_odd_part hy
  have hx'' : x = 2 ^ E y * k₁ := by
    conv_lhs => rw [hx', h]
  have hdiff : x - y = 2 ^ E y * (k₁ - k₂) := by
    rw [Nat.mul_sub]
    exact congrArg₂ (fun u v => u - v) hx'' hy'
  obtain ⟨c, hc⟩ := Nat.Odd.sub_odd hk₁ hk₂
  have hdvd : 2 ^ (E y + 1) ∣ x - y := ⟨c, by rw [hdiff, hc, pow_succ]; ring⟩
  exact (Nat.pow_dvd_iff_le_multiplicity (by norm_num : (2 : ℕ) ≠ 1) (by omega : x - y ≠ 0)).mp hdvd

/-- **Notebook line 3046.** "… then `x = y`. `x − y = 0`. `E₀ = ∞`." Every power of 2 divides 0; the
library's extended exponent of 0 is `⊤` too.

*Faithfulness: FAITHFUL (a convention).* -/
theorem E_zero_infinite : emultiplicity 2 (0 : ℕ) = ⊤ ∧ ∀ n : ℕ, 2 ^ n ∣ 0 :=
  ⟨emultiplicity_zero_right 2, fun _ => dvd_zero _⟩

/-! ## The highest power `q` and the size of `E_{x!}` (lines 3048–3089; page 78) -/

/-- **Notebook lines 3048–3050.** "Now, we introduce another term q such that `P^q ≤ x < P^{q+1}` or
`0 < ˣQ_{P^q} < P`. For `P = 2`, `0 < ˣQ_{2^q} < 2` or `ˣQ_{2^q} = 1`."

*Faithfulness: FAITHFUL.* -/
theorem quot_top {P x q : ℕ} (hP : 0 < P) (h1 : P ^ q ≤ x) (h2 : x < P ^ (q + 1)) :
    0 < x / P ^ q ∧ x / P ^ q < P :=
  ⟨Nat.div_pos h1 (pow_pos hP q), Nat.div_lt_of_lt_mul (by rwa [pow_succ] at h2)⟩

/-- The same for `P = 2`: the last quotient is 1. -/
theorem quot_top_two {x q : ℕ} (h1 : 2 ^ q ≤ x) (h2 : x < 2 ^ (q + 1)) : x / 2 ^ q = 1 := by
  have h := quot_top (by norm_num) h1 h2
  omega

/-- A step for the upper bound: `2^q·(ˣQ₂ + … + ˣQ_{2^q}) ≤ x·2^q − x`, written without subtraction.
(The notebook's "`= x(2⁻¹ + 2⁻² + … + 2^{−q}) − r`": each quotient is at most the exact fraction.) -/
theorem sum_quot_upper (x q : ℕ) : 2 ^ q * (∑ i ∈ Icc 1 q, x / 2 ^ i) + x ≤ x * 2 ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le q)), pow_succ]
    have hdiv : 2 ^ q * 2 * (x / (2 ^ q * 2)) ≤ x := Nat.mul_div_le x (2 ^ q * 2)
    nlinarith [ih, hdiv]

/-- A step for the lower bound: each of the `q` quotients falls short of the exact fraction by less
than 1. -/
theorem sum_quot_lower (x q : ℕ) :
    (x + 1) * 2 ^ q ≤ 2 ^ q * (∑ i ∈ Icc 1 q, x / 2 ^ i + q) + (x + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le q)), pow_succ]
    have hdiv : x < 2 ^ q * 2 * (x / (2 ^ q * 2) + 1) := Nat.lt_mul_div_succ x (by positivity)
    nlinarith [ih, hdiv]

/-- **Notebook lines 3051–3073.** "∴ `E_{x!} = ˣQ₂ + ˣQ₄ + … + ˣQ_{2^q} = x(2⁻¹ + 2⁻² + … + 2^{−q}) − r`,
where r is a small no. … if `x = 2^q`, `x − ˣQ_{2^q} = x − 1`. But if `x > 2^q` then … `x − 2` …
`E_{x!} = x − 2 − r` … r can maximum be `n − 1` ∴ `x − (n + 1) ≤ E_{x!} ≤ x − 2`", with `n = q`.

For `2^q ≤ x < 2^{q+1}`: `E_{x!} ≤ x − 1`; if `x` is not `2^q` then `E_{x!} ≤ x − 2`; and
`x − (q + 1) ≤ E_{x!}`.

*Faithfulness: GAP FILLED. The notebook's bound on `r` goes "can max be 1 … can max be 2 … and so on", an
induction on the number of terms that is not carried out. (The page has these lines in the quotient notation:
each `ˣQ_{2ⁱ}` is written as a quotient by `2^q`, the sum is `^{x(2^q − 1)}Q_{2^q} − r`, and `r` "can maximum
be n − 1".) The bounds are proved here on the notebook's plan: compare each quotient with the exact fraction
(`sum_quot_upper`, `sum_quot_lower`).* -/
theorem E_factorial_bounds {x q : ℕ} (h1 : 2 ^ q ≤ x) (h2 : x < 2 ^ (q + 1)) :
    E x.factorial ≤ x - 1 ∧ (2 ^ q < x → E x.factorial ≤ x - 2) ∧ x ≤ E x.factorial + q + 1 := by
  rw [E_factorial h2]
  have hU := sum_quot_upper x q
  have hL := sum_quot_lower x q
  have hpos : 0 < 2 ^ q := by positivity
  rw [pow_succ] at h2
  refine ⟨?_, ?_, ?_⟩
  · have h : 2 ^ q * (∑ i ∈ Icc 1 q, x / 2 ^ i + 1) ≤ 2 ^ q * x := by nlinarith
    have := Nat.le_of_mul_le_mul_left h hpos
    omega
  · intro hlt
    have h : 2 ^ q * (∑ i ∈ Icc 1 q, x / 2 ^ i + 1) < 2 ^ q * x := by nlinarith
    have := Nat.lt_of_mul_lt_mul_left h
    omega
  · have h : 2 ^ q * (x + 1) ≤ 2 ^ q * (∑ i ∈ Icc 1 q, x / 2 ^ i + q + 2) := by nlinarith
    have := Nat.le_of_mul_le_mul_left h hpos
    omega

/-- The quotients of `2^q` by `2, 4, …, 2^q` add up to `2^q − 1`. -/
theorem sum_two_pow_quot (q : ℕ) : ∑ i ∈ Icc 1 q, 2 ^ q / 2 ^ i + 1 = 2 ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le q)), Nat.div_self (by positivity)]
    have hterm : ∀ i ∈ Icc 1 q, 2 ^ (q + 1) / 2 ^ i = 2 * (2 ^ q / 2 ^ i) := by
      intro i hi
      rw [mem_Icc] at hi
      rw [Nat.pow_div (by omega) (by norm_num), Nat.pow_div hi.2 (by norm_num), ← pow_succ',
        show q + 1 - i = q - i + 1 by omega]
    rw [sum_congr rfl hterm, ← mul_sum, pow_succ]
    omega

/-- **Notebook lines 3075–3089.** "If `x = 2^q` … `E_{x!}` is accurate. Since `x = 2^q`,
`E_{x!} = ˣQ₂ + ˣQ₄ + … + ˣQ_{2^q} = 2^{q−1} + 2^{q−2} + … + 1 = 2^q − 1 = x − 1`."

*Faithfulness: FAITHFUL.* -/
theorem E_factorial_two_pow (q : ℕ) : E (2 ^ q).factorial = 2 ^ q - 1 := by
  rw [E_factorial (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self q))]
  have := sum_two_pow_quot q
  omega

/-- **Notebook lines 3082–3089.** "When `x = 2^q + 1`, `E_{x!} = (²^q Q₂ + ²^q Q₄ + … + ²^q Q_{2^q}) +
(¹Q₂ + ¹Q₄ + … + ¹Q_{2^q}) = 2^q − 1 = x − 2`" (the second bracket being 0).

True for `q ≥ 1`. For `q = 0` (`x = 2`) it fails: `E_{2!} = 1`, not `x − 2 = 0`; there `x = 2` is itself a
power of 2 (`E_factorial_two`).

*Faithfulness: CORRECTED. The condition `q ≥ 1` is added; the computation is the notebook's.* -/
theorem E_factorial_two_pow_succ {q : ℕ} (hq : 1 ≤ q) : E (2 ^ q + 1).factorial = 2 ^ q - 1 := by
  have h2 : 2 ≤ 2 ^ q := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
  have hlt : 2 ^ q + 1 < 2 ^ (q + 1) := by rw [pow_succ]; omega
  rw [E_factorial hlt]
  have hterm : ∀ i ∈ Icc 1 q, (2 ^ q + 1) / 2 ^ i = 2 ^ q / 2 ^ i := by
    intro i hi
    rw [mem_Icc] at hi
    rw [Nat.add_div_of_dvd_right (pow_dvd_pow 2 hi.2),
      Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega)), add_zero]
  rw [sum_congr rfl hterm]
  have := sum_two_pow_quot q
  omega

/-- The case left out above: `E_{2!} = 1`. -/
theorem E_factorial_two : E (Nat.factorial 2) = 1 := by
  have h : Nat.factorial 2 = 2 ^ 1 * 1 := by decide
  rw [h]
  exact E_two_pow_mul_odd 1 odd_one

end Rediscovery.V2.PowerFactors
