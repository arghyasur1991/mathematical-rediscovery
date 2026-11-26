import Mathlib

/-!
# Volume 3, lines 5317–5359: "An useful result", `Σ (−1)ʳ ᵐC_r (m−r)ⁿ`

Notebook: `diary/volume_3/advanced_mathematics.md` lines 5317–5359.

## What the passage does

Three results are stated:

1. `Σ_{r=0}^{m} (−1)ʳ ᵐC_r (m−r)ᵐ = ⌊m` for all `m ≥ 1`;
2. `Σ_{r=0}^{m} (−1)ʳ ᵐC_r (m−r)^{m−1} = 0`;
3. `S(m, n) = Σ_{r=0}^{m} (−1)ʳ ᵐC_r (m−r)ⁿ` is `0` if `0 ≤ n < m` and `⌊m` if `n = m`.

All three are true. They say that the `m`-th finite difference of `xⁿ` is `0` for `n < m` and `⌊m` for
`n = m` (Euler); `S(m, n)` is `⌊m` times the Stirling number of the second kind, the number of maps of an
`n`-set onto an `m`-set.

The notebook derives 2 from 1 by "differentiating (1) term by term w.r.t. r", and proves the first part
of 3 ("Proof: (Not so elegant)") by "integrating" the identity `Σ (−1)ʳ ᵐC_r = 0` with respect to `r`,
fixing the constant of integration from one small case (`m = 2`, then `m = 3`). **This is not a proof**:
`r` is the index of summation, the identity is one number for each `m` and not a function of `r`, and a
constant found for `m = 2` says nothing about other `m`. The second part of 3 (`n = m`, which is result 1)
is not argued at all. So the three results are `STATEMENT ONLY` here; they are proved from the library's
theory of forward differences.

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `ᵐC_r` | binomial coefficient | `m.choose r` |
| `⌊m` | factorial | `m.factorial` |
| `S(m, n)` | the sum of result 3 | `Ssum m n` |
-/

namespace Rediscovery.V3.Useful4724

open Finset
open fwdDiff

/-- **Notebook line 5324.** "S(m, n) = Σ_{r=0}^{m} (−1)ʳ ᵐC_r (m−r)ⁿ". -/
def Ssum (m n : ℕ) : ℤ := ∑ r ∈ range (m + 1), (-1) ^ r * (m.choose r : ℤ) * ((m : ℤ) - r) ^ n

/-- `S(m, n)` is the `m`-th forward difference of `x ↦ xⁿ` at `0`. Not in the notebook; the bridge to the
library. -/
theorem Ssum_eq_fwdDiff (m n : ℕ) : Ssum m n = (fwdDiff (1 : ℤ))^[m] (fun x : ℤ => x ^ n) 0 := by
  rw [fwdDiff_iter_eq_sum_shift, ← sum_range_reflect]
  unfold Ssum
  refine sum_congr rfl fun r hr => ?_
  have hr' : r ≤ m := by have := mem_range.mp hr; omega
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hr', Nat.choose_symm hr']
  simp [Nat.cast_sub hr']

/-- **Notebook lines 5324–5326, result 3, first part.** "S(m, n) = 0, if 0 ≤ n < m".

Classical: the `m`-th difference of a polynomial of degree below `m` vanishes (Euler).

*Faithfulness: STATEMENT ONLY. The notebook's "proof" (lines 5339–5358, integrating with respect to the
index of summation) is not valid; see the header. Proved from the library.* -/
theorem result_3_lt {m n : ℕ} (h : n < m) : Ssum m n = 0 := by
  rw [Ssum_eq_fwdDiff, fwdDiff_iter_pow_eq_zero_of_lt h]
  rfl

/-- **Notebook line 5327, result 3, second part; and line 5318, result 1.** "= ⌊m, if n = m";
"1) Σ_{r=0}^{m} (−1)ʳ ᵐC_r (m−r)ᵐ = ⌊m ∀ m ≥ 1". (True for `m = 0` as well.)

*Faithfulness: STATEMENT ONLY (no argument is given for this part). Proved from the library.* -/
theorem result_1 (m : ℕ) : Ssum m m = (m.factorial : ℤ) := by
  rw [Ssum_eq_fwdDiff, fwdDiff_iter_eq_factorial]
  simp

/-- **Notebook lines 5319–5321, result 2.** "Differentiating (1) term by term w.r.t r, another result follows:
2) Σ_{r=0}^{m} (−1)ʳ ᵐC_r (m−r)^{m−1} = 0".

*Faithfulness: STATEMENT ONLY. Differentiating with respect to the index of summation is not a valid
step (and it would also bring down a factor `m` and act on `(−1)ʳ ᵐC_r`). The result is the case
`n = m − 1` of result 3.* -/
theorem result_2 {m : ℕ} (hm : 1 ≤ m) : Ssum m (m - 1) = 0 :=
  result_3_lt (by omega)

/-- **Notebook lines 5331–5332.** "S(m, n) = Σ (−1)ʳ ᵐC_r (m−r)ⁿ = Σ_{r=0}^{m} (−1)ʳ ᵐC_r rⁿ (∵ if (3) holds and
n < m)": turning the sum round (`r → m − r`, `ᵐC_r = ᵐC_{m−r}`) gives the second sum **with the sign
`(−1)ᵐ`**. For `n < m` both are `0`, so the sign does no harm there; for `n = m` and odd `m` it matters.

*Faithfulness: FAITHFUL, DETAIL ADDED (the sign `(−1)ᵐ`, which the notebook leaves out).* -/
theorem reflect (m n : ℕ) :
    Ssum m n = (-1) ^ m * ∑ r ∈ range (m + 1), (-1) ^ r * (m.choose r : ℤ) * (r : ℤ) ^ n := by
  unfold Ssum
  rw [← sum_range_reflect, mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hr' : r ≤ m := by have := mem_range.mp hr; omega
  rw [Nat.add_sub_cancel, Nat.choose_symm hr', Nat.cast_sub hr', sub_sub_cancel]
  have e : (-1 : ℤ) ^ m = (-1) ^ (m - r) * (-1) ^ r := by rw [← pow_add, Nat.sub_add_cancel hr']
  have e2 : (-1 : ℤ) ^ r * (-1) ^ r = 1 := by rw [← mul_pow]; norm_num
  rw [e]
  linear_combination ((-1 : ℤ) ^ (m - r) * (m.choose r : ℤ) * (r : ℤ) ^ n) * (-e2)

/-- **Notebook lines 5339–5340, equation (i).** "Now for n = 0, obviously Σ_{r=0}^{m} (−1)ʳ ᵐC_r = (1−1)ᵐ = 0":
the binomial theorem, for `m ≥ 1`.

*Faithfulness: FAITHFUL.* -/
theorem equation_i {m : ℕ} (hm : 1 ≤ m) : ∑ r ∈ range (m + 1), (-1 : ℤ) ^ r * (m.choose r : ℤ) = 0 :=
  Int.alternating_sum_range_choose_of_ne (by omega)

/-- **Notebook lines 5342–5348.** "Integrating (i) w.r.t r, we get Σ (−1)ʳ ᵐC_r·r = C ∀ m. For m = 2,
²C₀·0 − ²C₁·1 + ²C₂·2 = C or C = 0. ∴ for n = 1, result holds too."

What is true: the sum is `0` for every `m ≥ 2`. For `m = 1` it is `−1`, so "= C ∀ m" with `C = 0` is not
right as it stands; the result needs `n < m`.

*Faithfulness: STATEMENT ONLY (the derivation is not valid; this is result 3 with `n = 1`, turned round).* -/
theorem n_one {m : ℕ} (hm : 2 ≤ m) : ∑ r ∈ range (m + 1), (-1 : ℤ) ^ r * (m.choose r : ℤ) * (r : ℤ) ^ 1 = 0 := by
  have h := reflect m 1
  rw [result_3_lt (by omega)] at h
  have hne : (-1 : ℤ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.mp h.symm).resolve_left hne

/-- The two numerical checks of the page: `m = 2` (line 5346) and `m = 3`, `p + 1 = 2` (lines 5354–5356);
and the value `−1` at `m = 1`, `n = 1`, where "C = 0 ∀ m" fails. -/
theorem checks :
    (Nat.choose 2 0 : ℤ) * 0 - Nat.choose 2 1 * 1 + Nat.choose 2 2 * 2 = 0 ∧
    (Nat.choose 3 0 : ℤ) * 0 - Nat.choose 3 1 * 1 ^ 2 + Nat.choose 3 2 * 2 ^ 2 - Nat.choose 3 3 * 3 ^ 2 = 0 ∧
    ∑ r ∈ range (1 + 1), (-1 : ℤ) ^ r * (Nat.choose 1 r : ℤ) * (r : ℤ) ^ 1 = -1 := by
  refine ⟨by decide, by decide, by decide⟩

/-- **Notebook lines 5349–5358, the general step.** "Let for n = p < m − 1, the result holds … Hence (3)
holds for n = p + 1 < m. Hence (3) holds for all n < m." In the form of the turned-round sum: it is `0`
for every `n < m`.

*Faithfulness: STATEMENT ONLY (see `result_3_lt`).* -/
theorem turned_sum_zero {m n : ℕ} (h : n < m) :
    ∑ r ∈ range (m + 1), (-1 : ℤ) ^ r * (m.choose r : ℤ) * (r : ℤ) ^ n = 0 := by
  have h' := reflect m n
  rw [result_3_lt h] at h'
  have hne : (-1 : ℤ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.mp h'.symm).resolve_left hne

end Rediscovery.V3.Useful4724
