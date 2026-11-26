import Mathlib
import Rediscovery.Volume1.Ch2_Sec5_NFunction
import Rediscovery.Volume1.Ch5_Sec4_FactorialRemainders

/-!
# Volume 2, lines 4488–4650: "Very very imp. To find ⌊((P−1)/2 − n) R_P"; the powers `2^((P−1)/2)` and `3^((P−1)/2)`

Notebook: `diary/volume_2/raw_research_notebook.md`. The pages are written **backwards** in this part of the
notebook, so the order of reading is the reverse of the order of the transcript:

| Notebook order | Transcript lines | Photograph |
|---|---|---|
| "Very very imp.": the general formula for `2` | 4639–4650 | `page111.jpg`, left |
| Special cases i), ii) for `2` | 4602–4629 | `page110.jpg`, right |
| Summary for `2`; "To find ⌊((P−1)/3 − n), when 3 = F(P−1)" | 4571–4598 | `page110.jpg`, left |
| End of that; its special case; "Similarly, ⌊((P+1)/3 − n)" | 4545–4568 | `page109.jpg`, right |
| The case `3 = F(P+1)`; its special case | 4512–4538 | `page109.jpg`, left |
| "or 3^((P−1)/2) R_P = (−1)^((P+1)/2) … (−1)^((P±1)/6)" | 4488–4490 | `page108.jpg`, right |

Notebook notation used in this file:

| Notebook | Meaning | Lean |
|---|---|---|
| `⌊n` | `n!` | `n !` |
| `ᵃR_P` | remainder of `a` on division by `P` | `a % P`; whole derivations are done in `ZMod P` ("we won't use R_P symbol in the derivation but it'll be understood as such") |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `ᵐN_P` | the n-function of Volume 1 (the order of `m` modulo `P`) | `nFn m P` |
| `P` | an odd prime | `hP : P.Prime` and a hypothesis that fixes its form |

What these pages do. They compute `⌊((P−1)/2 − n)` modulo `P` by taking `n` factors off `⌊((P−1)/2)` and
writing each factor `(P − (2k+1))/2` as `−(2k+1)/2`. At the value of `n` where the two factorials in the
formula coincide, everything cancels except a power of 2: this gives `2^((P−1)/2) ≡ (−1)^((P±1)/4)`, which
is the **second supplement to the law of quadratic reciprocity** (2 is a square modulo `P` exactly when
`P ≡ ±1 (mod 8)`; Euler, Lagrange 1775, Gauss 1801). The same method with thirds gives
`3^((P−1)/2) ≡ (−1)^((P±1)/6)`, the **quadratic character of 3**. Neither the Legendre symbol nor the law
of reciprocity is used. The case of 3 uses Volume 1's formula `⌊(P−n)·⌊(n−1) ≡ (−1)ⁿ` (§5.4), which rests
on Wilson's theorem; the case of 2 uses nothing from Volume 1.
-/

namespace Rediscovery.V2.QuadraticCharacter

open Rediscovery.V1 Rediscovery.V1.Ch2
open Finset
open scoped Nat

/-! ## The step all four derivations share: taking factors off a factorial -/

/-- **Notebook lines 4644–4650 (`page111.jpg`, left), lines 4578–4581 and 4564–4568.**
"R = ⌊((P−1)/2 − n) = ⌊((P−1)/2) / [((P−1)/2)((P−3)/2)…((P−2n+1)/2)] = r / [(−1)ⁿ·1·3·5…(2n−1)/2ⁿ]", and the
same with thirds.

In general: if `u·d + c` is a multiple of `P`, then each factor `u − k` of `⌊u` is `−(dk + c)/d` modulo
`P`, so taking `j` factors off gives `⌊(u − j) · (c)(d + c)(2d + c)…((j−1)d + c) · (−1)ʲ ≡ ⌊u · dʲ`.
The notebook does this for `(u, d, c) = ((P−1)/2, 2, 1)`, `((P−1)/3, 3, 1)`, `(2(P−1)/3, 3, 2)` and, in
the case `3 = F(P+1)`, for factorials built on `(P+1)/3`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's step, stated once for all its uses; "…" is a product
over `k < j`, and the division is written as a multiplication.* -/
theorem peel {P : ℕ} (u d c a j : ℕ) (hu : u * d + c = a * P) (hj : j ≤ u) :
    (((u - j)! : ℕ) : ZMod P) * (∏ k ∈ range j, ((d * k + c : ℕ) : ZMod P)) * (-1) ^ j
      = ((u ! : ℕ) : ZMod P) * (d : ZMod P) ^ j := by
  -- ⌊u = ⌊(u − j) · u(u − 1)…(u − j + 1)
  have hfac : ((u ! : ℕ) : ZMod P)
      = (((u - j)! : ℕ) : ZMod P) * ∏ k ∈ range j, ((u - k : ℕ) : ZMod P) := by
    rw [← Nat.factorial_mul_descFactorial hj, Nat.descFactorial_eq_prod_range, Nat.cast_mul,
      Nat.cast_prod]
  -- each factor: (u − k)·d ≡ −(dk + c)
  have hstep : ∀ k ∈ range j, ((u - k : ℕ) : ZMod P) * (d : ZMod P)
      = (-1) * ((d * k + c : ℕ) : ZMod P) := by
    intro k hk
    have hk' : k ≤ u := (mem_range.mp hk).le.trans hj
    have h1 : (u - k) * d + (d * k + c) = a * P := by
      have h2 : (u - k) * d + d * k = u * d := by
        rw [mul_comm d k, ← Nat.add_mul, Nat.sub_add_cancel hk']
      linarith
    have h3 : ((u - k : ℕ) : ZMod P) * (d : ZMod P) + ((d * k + c : ℕ) : ZMod P) = 0 := by
      have h4 := congrArg (Nat.cast : ℕ → ZMod P) h1
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul a P, ZMod.natCast_self, mul_zero] at h4
      exact h4
    linear_combination h3
  -- the product of the j factors
  have hprod : (∏ k ∈ range j, ((u - k : ℕ) : ZMod P)) * (d : ZMod P) ^ j
      = (-1) ^ j * ∏ k ∈ range j, ((d * k + c : ℕ) : ZMod P) := by
    calc (∏ k ∈ range j, ((u - k : ℕ) : ZMod P)) * (d : ZMod P) ^ j
        = ∏ k ∈ range j, (((u - k : ℕ) : ZMod P) * (d : ZMod P)) := by
          rw [prod_mul_distrib, prod_const, card_range]
      _ = ∏ k ∈ range j, ((-1) * ((d * k + c : ℕ) : ZMod P)) := prod_congr rfl hstep
      _ = (-1) ^ j * ∏ k ∈ range j, ((d * k + c : ℕ) : ZMod P) := by
          rw [prod_mul_distrib, prod_const, card_range]
  rw [hfac]
  linear_combination (-(((u - j)! : ℕ) : ZMod P)) * hprod

/-- **Notebook line 4650 (`page111.jpg`, left).** "1·3·5…(2n−1) = ⌊(2n−1) / (2ⁿ⁻¹ ⌊(n−1))", written here
with `n = j + 1` and without the division.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook uses this without comment; proved by induction.* -/
theorem odd_prod (j : ℕ) : (∏ k ∈ range (j + 1), (2 * k + 1)) * (2 ^ j * j !) = (2 * j + 1)! := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ, show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by ring,
      Nat.factorial_succ (2 * j + 1 + 1), Nat.factorial_succ (2 * j + 1), ← ih,
      Nat.factorial_succ j, pow_succ]
    ring

/-- **Notebook lines 4598 and 4538 (`page110.jpg` left, `page109.jpg` right).**
"[1·2·4·5…(3n−2)(3n−1)] = [1·2·3…3n] / (3ⁿ·1·2…n)": the numbers below `3n` that are not multiples of 3,
times the multiples of 3, make `⌊(3n)`.

*Faithfulness: FAITHFUL, DETAIL ADDED. Used by the notebook without comment; proved by induction.* -/
theorem three_prod (j : ℕ) :
    (∏ k ∈ range j, (3 * k + 1)) * (∏ k ∈ range j, (3 * k + 2)) * (3 ^ j * j !) = (3 * j)! := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ, prod_range_succ, show 3 * (j + 1) = (3 * j + 2) + 1 by ring,
      Nat.factorial_succ (3 * j + 2), Nat.factorial_succ (3 * j + 1), Nat.factorial_succ (3 * j),
      ← ih, Nat.factorial_succ j, pow_succ]
    ring

/-- `(−1)ⁿ · (−1)ⁿ = 1`, in any ring. -/
theorem neg_one_pow_mul_self {R : Type*} [Ring R] (n : ℕ) : ((-1 : R) ^ n) * ((-1) ^ n) = 1 := by
  rw [← pow_add]
  exact Even.neg_one_pow ⟨n, rfl⟩

/-! ## The number 2 (lines 4639–4650, 4602–4629, 4571–4573) -/

/-- **Notebook lines 4639–4650 (`page111.jpg`, left), "Very very imp. To find ⌊((P−1)/2 − n) R_P".**
"Let ⌊((P−1)/2) R_P = r. ∴ R = r / [((P−1)/2)((P−3)/2)…((P−2n+1)/2)] = r / [(−1)ⁿ·1·3·5…(2n−1)/2ⁿ]
= (−1)ⁿ r·2ⁿ / [⌊(2n−1) / (2ⁿ⁻¹ ⌊(n−1))] = (−1)ⁿ 2^(2n−1) r ⌊(n−1) / ⌊(2n−1)."

With `h = (P−1)/2` and `n = j + 1`, and the division written as a multiplication:
`⌊(h − n) · ⌊(2n−1) ≡ (−1)ⁿ · 2^(2n−1) · ⌊h · ⌊(n−1) (mod P)`, for `1 ≤ n ≤ h`.

`P` need not be prime for this formula; any odd `P` will do.

*Faithfulness: FAITHFUL. The notebook's three steps: take `n` factors off (`peel`), collect the odd
numbers into factorials (`odd_prod`), simplify.* -/
theorem factorial_half_sub {P h j : ℕ} (hh : P = 2 * h + 1) (hj : j + 1 ≤ h) :
    (((h - (j + 1))! : ℕ) : ZMod P) * (((2 * j + 1)! : ℕ) : ZMod P)
      = (-1) ^ (j + 1) * 2 ^ (2 * j + 1) * ((h ! : ℕ) : ZMod P) * ((j ! : ℕ) : ZMod P) := by
  have e1 := peel (P := P) h 2 1 1 (j + 1) (by omega) hj
  have e2 : (∏ k ∈ range (j + 1), ((2 * k + 1 : ℕ) : ZMod P)) * (2 ^ j * ((j ! : ℕ) : ZMod P))
      = (((2 * j + 1)! : ℕ) : ZMod P) := by
    have h0 := congrArg (Nat.cast : ℕ → ZMod P) (odd_prod j)
    rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_mul, Nat.cast_pow] at h0
    exact_mod_cast h0
  have hs := neg_one_pow_mul_self (R := ZMod P) (j + 1)
  rw [Nat.cast_ofNat] at e1
  generalize ((-1 : ZMod P) ^ (j + 1)) = s at *
  generalize (∏ k ∈ range (j + 1), ((2 * k + 1 : ℕ) : ZMod P)) = E at *
  generalize (((h - (j + 1))! : ℕ) : ZMod P) = A at *
  generalize ((h ! : ℕ) : ZMod P) = X at *
  generalize ((j ! : ℕ) : ZMod P) = J at *
  generalize (((2 * j + 1)! : ℕ) : ZMod P) = F at *
  linear_combination (-A) * e2 + (s * 2 ^ j * J) * e1 - (A * E * 2 ^ j * J) * hs

/-- **Notebook lines 4602–4609 (`page110.jpg`, right), special case i).** "Let (P−1)/2 − n = n − 1, or
n = (P+1)/4, when 4 = F(P+1). ∴ ⌊((P+1)/4) = (−1)^((P+1)/4) · 2^((P−1)/2) · r ⌊((P+1)/4) / ⌊((P−1)/2), or
2^((P−1)/2) R_P = (−1)^((P+1)/4) (∵ r = ⌊((P−1)/2) R_P)."

(By the general formula the factorial on both sides is `⌊(n−1) = ⌊((P−3)/4)`, not `⌊((P+1)/4)`; the page
has `n` for `n − 1` in both places. It makes no difference: the same factorial stands on both sides and
is cancelled.)

*Faithfulness: FAITHFUL, DETAIL ADDED. The general formula at `n = (P+1)/4`; the two factorials are
cancelled, which is allowed because the factorial of a number below `P` is not `0` modulo `P`.* -/
theorem two_pow_half_of_four_dvd_succ {P n : ℕ} (hP : P.Prime) (hn : P + 1 = 4 * n) :
    (2 : ZMod P) ^ ((P - 1) / 2) = (-1) ^ n := by
  have h2 := hP.two_le
  have : Fact P.Prime := ⟨hP⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h := factorial_half_sub (P := P) (h := 2 * j + 1) (j := j) (by omega) (by omega)
  rw [show 2 * j + 1 - (j + 1) = j by omega] at h
  have hJ : ((j ! : ℕ) : ZMod P) ≠ 0 := Ch5.cast_factorial_ne_zero hP (by omega)
  have hF : (((2 * j + 1)! : ℕ) : ZMod P) ≠ 0 := Ch5.cast_factorial_ne_zero hP (by omega)
  have hs := neg_one_pow_mul_self (R := ZMod P) (j + 1)
  rw [show (P - 1) / 2 = 2 * j + 1 by omega]
  have key : ((j ! : ℕ) : ZMod P) * (((2 * j + 1)! : ℕ) : ZMod P)
      * ((-1) ^ (j + 1) * 2 ^ (2 * j + 1) - 1) = 0 := by
    linear_combination -h
  rcases mul_eq_zero.mp key with h0 | h0
  · exact absurd h0 (mul_ne_zero hJ hF)
  · linear_combination ((-1 : ZMod P) ^ (j + 1)) * h0 - (2 : ZMod P) ^ (2 * j + 1) * hs

/-- **Notebook lines 4616–4626 (`page110.jpg`, right), special case ii).** "Let (P−1)/2 − n = n, or
n = (P−1)/4, when 4 = F(P−1). ∴ ⌊((P−1)/4) = (−1)^((P−1)/4) · 2^((P−3)/2) · ⌊((P−1)/2) ⌊((P−5)/4) / ⌊((P−3)/2),
or (P−1)/4 = (−1)^((P−1)/4) · 2^((P−3)/2) · ((P−1)/2) (∵ ⌊n / ⌊(n−1) = n), or
2^((P−1)/2) R_P = (−1)^((P−1)/4)."

*Faithfulness: FAITHFUL, DETAIL ADDED. The general formula at `n = (P−1)/4`; "⌊n / ⌊(n−1) = n" is used
twice as in the notebook, and the common factors are cancelled (they are not `0` modulo `P`).* -/
theorem two_pow_half_of_four_dvd_pred {P n : ℕ} (hP : P.Prime) (hn : P - 1 = 4 * n) :
    (2 : ZMod P) ^ ((P - 1) / 2) = (-1) ^ n := by
  have h2 := hP.two_le
  have : Fact P.Prime := ⟨hP⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h := factorial_half_sub (P := P) (h := 2 * j + 2) (j := j) (by omega) (by omega)
  rw [show 2 * j + 2 - (j + 1) = j + 1 by omega, Nat.factorial_succ j,
    show 2 * j + 2 = (2 * j + 1) + 1 by ring, Nat.factorial_succ (2 * j + 1)] at h
  push_cast at h
  have hJ : ((j ! : ℕ) : ZMod P) ≠ 0 := Ch5.cast_factorial_ne_zero hP (by omega)
  have hF : (((2 * j + 1)! : ℕ) : ZMod P) ≠ 0 := Ch5.cast_factorial_ne_zero hP (by omega)
  have hc : ((j : ZMod P) + 1) ≠ 0 := by
    have h1 : (((j + 1 : ℕ)) : ZMod P) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    exact_mod_cast h1
  have hs := neg_one_pow_mul_self (R := ZMod P) (j + 1)
  rw [show (P - 1) / 2 = 2 * j + 2 by omega]
  have key : (((j : ZMod P) + 1) * ((j ! : ℕ) : ZMod P) * (((2 * j + 1)! : ℕ) : ZMod P))
      * ((-1) ^ (j + 1) * 2 ^ (2 * j + 2) - 1) = 0 := by
    linear_combination -h
  rcases mul_eq_zero.mp key with h0 | h0
  · exact absurd h0 (mul_ne_zero (mul_ne_zero hc hJ) hF)
  · linear_combination ((-1 : ZMod P) ^ (j + 1)) * h0 - (2 : ZMod P) ^ (2 * j + 2) * hs

/-- The n-function of `m` is a factor of `e` exactly when `mᵉ` is `1` modulo `P`. (Volume 1, §2.5, in the
form needed here.) -/
theorem nFn_dvd_iff_zmod {P m e : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) :
    nFn m P ∣ e ↔ (m : ZMod P) ^ e = 1 :=
  ⟨fun h => (zmod_pow_eq_one_iff hP m e).mpr (pow_mod_eq_one_of_nFn_dvd hP hm h),
   fun h => nFn_dvd_of_pow_mod_eq_one hP hm ((zmod_pow_eq_one_iff hP m e).mp h)⟩

/-- In `ZMod P` with `P > 2`, `(−1)ⁿ = 1` exactly when `n` is even. -/
theorem neg_one_pow_eq_one_iff {P : ℕ} (hP2 : 2 < P) (n : ℕ) : (-1 : ZMod P) ^ n = 1 ↔ Even n := by
  have : Fact (2 < P) := ⟨hP2⟩
  exact neg_one_pow_eq_one_iff_even (ZMod.neg_one_ne_one)

/-- **Notebook lines 4613–4629 (`page110.jpg`, right).** "Thus if 8 = F(P+1), ²N_P = F((P−1)/2); else,
²N_P ≠ F((P−1)/2)" (for `4 = F(P+1)`).

*Faithfulness: FAITHFUL. From special case i): `2^((P−1)/2)` is `1` exactly when `(P+1)/4` is even.* -/
theorem nFn_two_dvd_half_of_four_dvd_succ {P : ℕ} (hP : P.Prime) (h4 : 4 ∣ P + 1) :
    nFn 2 P ∣ (P - 1) / 2 ↔ 8 ∣ P + 1 := by
  obtain ⟨n, hn⟩ := h4
  have h2 := hP.two_le
  have hP2 : 2 < P := by omega
  have hnd : ¬ P ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) hP2
  rw [nFn_dvd_iff_zmod hP hnd, Nat.cast_ofNat, two_pow_half_of_four_dvd_succ hP hn,
    neg_one_pow_eq_one_iff hP2]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by omega⟩

/-- **Notebook lines 4628–4629 (`page110.jpg`, right).** "Thus, if 8 = F(P−1), ²N_P = F((P−1)/2); else,
²N_P ≠ F((P−1)/2)" (for `4 = F(P−1)`).

*Faithfulness: FAITHFUL. From special case ii).* -/
theorem nFn_two_dvd_half_of_four_dvd_pred {P : ℕ} (hP : P.Prime) (h4 : 4 ∣ P - 1) :
    nFn 2 P ∣ (P - 1) / 2 ↔ 8 ∣ P - 1 := by
  obtain ⟨n, hn⟩ := h4
  have h2 := hP.two_le
  have hP2 : 2 < P := by omega
  have hnd : ¬ P ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) hP2
  rw [nFn_dvd_iff_zmod hP hnd, Nat.cast_ofNat, two_pow_half_of_four_dvd_pred hP hn,
    neg_one_pow_eq_one_iff hP2]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by omega⟩

/-- **Notebook lines 4571–4573 (`page110.jpg`, left, top).** "Hence ²N_P = F((P−1)/2), if and only if
8 = F(P+1) or F(P−1). ∴ 2^((P−1)/2) R_P = (−1)^((P±1)/4), where 4 = F(P±1)."

This is the **second supplement to the law of quadratic reciprocity**: 2 is a quadratic residue of an odd
prime `P` exactly when `P ≡ ±1 (mod 8)` (stated by Fermat, proved by Lagrange 1775; Gauss 1801). By
Euler's criterion "²N_P = F((P−1)/2)" says that 2 is a square modulo `P`; the notebook does not say so.

*Faithfulness: FAITHFUL. The two special cases together: an odd prime has `4 = F(P+1)` or `4 = F(P−1)`.* -/
theorem nFn_two_dvd_half_iff {P : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) :
    nFn 2 P ∣ (P - 1) / 2 ↔ (8 ∣ P + 1 ∨ 8 ∣ P - 1) := by
  have h2 := hP.two_le
  have hodd : P % 2 = 1 := by
    rcases hP.eq_two_or_odd with h | h
    · exact absurd h hP2
    · exact h
  rcases (by omega : P % 4 = 3 ∨ P % 4 = 1) with h | h
  · rw [nFn_two_dvd_half_of_four_dvd_succ hP (by omega)]
    constructor
    · exact Or.inl
    · rintro (h8 | h8)
      · exact h8
      · omega
  · rw [nFn_two_dvd_half_of_four_dvd_pred hP (by omega)]
    constructor
    · exact Or.inr
    · rintro (h8 | h8)
      · omega
      · exact h8

/-- The same in remainders, as the notebook writes it: `2^((P−1)/2) R_P` is `1` when `(P±1)/4` is even and
`P − 1` when it is odd. -/
theorem two_pow_half_mod {P n : ℕ} (hP : P.Prime) (hn : P + 1 = 4 * n ∨ P - 1 = 4 * n) :
    2 ^ ((P - 1) / 2) % P = if Even n then 1 else P - 1 := by
  have hz : (2 : ZMod P) ^ ((P - 1) / 2) = (-1) ^ n := by
    rcases hn with h | h
    · exact two_pow_half_of_four_dvd_succ hP h
    · exact two_pow_half_of_four_dvd_pred hP h
  have hcast : ((2 ^ ((P - 1) / 2) % P : ℕ) : ZMod P) = (-1) ^ n := by
    rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat, hz]
  have hlt : 2 ^ ((P - 1) / 2) % P < P := Nat.mod_lt _ hP.pos
  split_ifs with he
  · rw [he.neg_one_pow] at hcast
    exact Ch5.eq_one_of_cast_eq_one hP hlt hcast
  · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow] at hcast
    exact Ch5.eq_pred_of_cast_eq_neg_one hP hlt hcast

/-! ## The number 3 (lines 4575–4598, 4545–4568, 4512–4538, 4488–4490) -/

/-- **Notebook lines 4575–4598 and 4538–4545 (`page110.jpg` left, `page109.jpg` right), and lines
4562–4568, 4512–4524 (`page109.jpg`).** The computation the two cases of 3 share.

If `3u + 1` and `3v + 2` are multiples of `P`, then
`⌊(u − j) · ⌊(v − j) · ⌊(3j) ≡ ⌊u · ⌊v · 3^(3j) · ⌊j (mod P)`.

For `3 = F(P−1)` the notebook has `u = (P−1)/3`, `v = 2(P−1)/3`: the factors of `⌊u` are
`−1/3, −4/3, …, −(3n−2)/3` and those of `⌊v` are `−2/3, −5/3, …, −(3n−1)/3`, and
"1·2·4·5…(3n−2)(3n−1) = ⌊(3n) / (3ⁿ ⌊n)".

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's computation with `⌊u·⌊v` kept as a symbol (the
notebook puts in its value, `−1`, at once).* -/
theorem factorial_thirds {P : ℕ} (u v a b j : ℕ) (hu : u * 3 + 1 = a * P) (hv : v * 3 + 2 = b * P)
    (hju : j ≤ u) (hjv : j ≤ v) :
    (((u - j)! : ℕ) : ZMod P) * (((v - j)! : ℕ) : ZMod P) * (((3 * j)! : ℕ) : ZMod P)
      = ((u ! : ℕ) : ZMod P) * ((v ! : ℕ) : ZMod P) * 3 ^ (3 * j) * ((j ! : ℕ) : ZMod P) := by
  have e1 := peel (P := P) u 3 1 a j hu hju
  have e2 := peel (P := P) v 3 2 b j hv hjv
  have e3 : (∏ k ∈ range j, ((3 * k + 1 : ℕ) : ZMod P)) * (∏ k ∈ range j, ((3 * k + 2 : ℕ) : ZMod P))
      * (3 ^ j * ((j ! : ℕ) : ZMod P)) = (((3 * j)! : ℕ) : ZMod P) := by
    have h0 := congrArg (Nat.cast : ℕ → ZMod P) (three_prod j)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod, Nat.cast_mul, Nat.cast_pow] at h0
    exact_mod_cast h0
  have hs := neg_one_pow_mul_self (R := ZMod P) j
  rw [Nat.cast_ofNat] at e1 e2
  generalize ((-1 : ZMod P) ^ j) = s at *
  generalize (∏ k ∈ range j, ((3 * k + 1 : ℕ) : ZMod P)) = E₁ at *
  generalize (∏ k ∈ range j, ((3 * k + 2 : ℕ) : ZMod P)) = E₂ at *
  generalize (((u - j)! : ℕ) : ZMod P) = A at *
  generalize (((v - j)! : ℕ) : ZMod P) = B at *
  generalize ((u ! : ℕ) : ZMod P) = U at *
  generalize ((v ! : ℕ) : ZMod P) = V at *
  generalize ((j ! : ℕ) : ZMod P) = J at *
  generalize (((3 * j)! : ℕ) : ZMod P) = F at *
  linear_combination (-(A * B)) * e3 + (3 ^ j * J * (B * E₂ * s)) * e1
    + (3 ^ j * J * (U * 3 ^ j)) * e2 - (3 ^ j * J * (A * B * E₁ * E₂)) * hs

/-- **Notebook lines 4581–4588 (`page110.jpg`, left).** "Now, ⌊((P−1)/3) ⌊(2(P−1)/3) = (−1)^(P − (P−1)/3)
= −1 (∵ ⌊(P−n) ⌊(n−1) = (−1)ⁿ and P − (P−1)/3 is odd)."

*Faithfulness: FAITHFUL. Volume 1's formula of §5.4 (`Ch5.factorial_pred_sub_mul_factorial`) with
`a = (P−1)/3`, which is even because `P` is odd.* -/
theorem third_factorials {P t : ℕ} (hP : P.Prime) (ht : P = 3 * t + 1) (hP2 : P ≠ 2) :
    (((2 * t)! : ℕ) : ZMod P) * ((t ! : ℕ) : ZMod P) = -1 := by
  have hodd : P % 2 = 1 := by
    rcases hP.eq_two_or_odd with h | h
    · exact absurd h hP2
    · exact h
  have h := Ch5.factorial_pred_sub_mul_factorial hP (a := t) (by omega)
  rw [show P - 1 - t = 2 * t by omega, (show Even t from ⟨t / 2, by omega⟩).neg_one_pow] at h
  exact h

/-- **Notebook lines 4575–4598 and 4538–4545 (`page110.jpg` left, `page109.jpg` right), "To find
⌊((P−1)/3 − n), when 3 = F(P−1)".** "∴ ⌊((P−1)/3 − n) R_P = −3^(3n) ⌊n / (⌊(2(P−1)/3 − n) ⌊(3n)) R_P."

With the division written as a multiplication:
`⌊((P−1)/3 − n) · ⌊(2(P−1)/3 − n) · ⌊(3n) ≡ −3^(3n) · ⌊n (mod P)`, for `n ≤ (P−1)/3`.

*Faithfulness: FAITHFUL. The notebook's computation (`factorial_thirds`) with `⌊((P−1)/3)·⌊(2(P−1)/3) = −1`.* -/
theorem factorial_third_sub {P t n : ℕ} (hP : P.Prime) (ht : P = 3 * t + 1) (hP2 : P ≠ 2)
    (hn : n ≤ t) :
    (((t - n)! : ℕ) : ZMod P) * (((2 * t - n)! : ℕ) : ZMod P) * (((3 * n)! : ℕ) : ZMod P)
      = -(3 ^ (3 * n) * ((n ! : ℕ) : ZMod P)) := by
  have h := factorial_thirds (P := P) t (2 * t) 1 2 n (by omega) (by omega) hn (by omega)
  have hw := third_factorials hP ht hP2
  rw [h]
  linear_combination (3 ^ (3 * n) * ((n ! : ℕ) : ZMod P)) * hw

/-- **Notebook lines 4548–4554 (`page109.jpg`, right), special case.** "n = (P−1)/3 − n, or n = (P−1)/6.
∴ ⌊((P−1)/6) = −3^((P−1)/2) ⌊((P−1)/6) / (⌊((P−1)/2))², or 3^((P−1)/2) R_P = (−1)^((P+1)/2)·(−1)
= (−1)^((P−1)/2)."

*Faithfulness: FAITHFUL, DETAIL ADDED. The general formula at `n = (P−1)/6`, then Volume 1's
`(⌊((P−1)/2))² ≡ (−1)^((P+1)/2)` (`Ch5.half_factorial_sq`); `⌊((P−1)/6)` is cancelled because it is not
`0` modulo `P`.* -/
theorem three_pow_half_of_six_dvd_pred {P n : ℕ} (hP : P.Prime) (hn : P - 1 = 6 * n) :
    (3 : ZMod P) ^ ((P - 1) / 2) = (-1) ^ ((P - 1) / 2) := by
  have h2 := hP.two_le
  have : Fact P.Prime := ⟨hP⟩
  have hP2 : P ≠ 2 := by omega
  have h := factorial_third_sub hP (t := 2 * n) (n := n) (by omega) hP2 (by omega)
  rw [show 2 * n - n = n by omega, show 2 * (2 * n) - n = 3 * n by omega] at h
  have hsq := Ch5.half_factorial_sq hP (by
    rcases hP.eq_two_or_odd' with h' | h'
    · exact absurd h' hP2
    · exact h')
  rw [show (P - 1) / 2 = 3 * n by omega, show (P + 1) / 2 = 3 * n + 1 by omega] at hsq
  rw [show (P - 1) / 2 = 3 * n by omega]
  have hJ : ((n ! : ℕ) : ZMod P) ≠ 0 := Ch5.cast_factorial_ne_zero hP (by omega)
  have hsq' : (((3 * n)! : ℕ) : ZMod P) ^ 2 = (-1) ^ (3 * n) * (-1) := by rw [hsq, pow_succ]
  have key : ((n ! : ℕ) : ZMod P) * ((3 : ZMod P) ^ (3 * n) - (-1) ^ (3 * n)) = 0 := by
    linear_combination h - ((n ! : ℕ) : ZMod P) * hsq'
  rcases mul_eq_zero.mp key with h0 | h0
  · exact absurd h0 hJ
  · linear_combination h0

/-- **Notebook lines 4557–4560 (`page109.jpg`, right).** "Thus, if 3 = F(P−1) and 4 = F(P−1), i.e.
12 = F(P−1), then ³N_P = F((P−1)/2). If 6 = F(P−1) but 12 ≠ F(P−1), ³N_P ≠ F((P−1)/2)."

*Faithfulness: FAITHFUL. From the special case: `3^((P−1)/2)` is `1` exactly when `(P−1)/2` is even.* -/
theorem nFn_three_dvd_half_of_six_dvd_pred {P : ℕ} (hP : P.Prime) (h6 : 6 ∣ P - 1) :
    nFn 3 P ∣ (P - 1) / 2 ↔ 12 ∣ P - 1 := by
  obtain ⟨n, hn⟩ := h6
  have h2 := hP.two_le
  have hP3 : 3 < P := by omega
  have hnd : ¬ P ∣ 3 := Nat.not_dvd_of_pos_of_lt (by norm_num) hP3
  rw [nFn_dvd_iff_zmod hP hnd, Nat.cast_ofNat, three_pow_half_of_six_dvd_pred hP hn,
    neg_one_pow_eq_one_iff (by omega)]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨n / 2, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨3 * k, by omega⟩

/-- **Notebook lines 4562–4568 and 4512–4524 (`page109.jpg`), "Similarly, ⌊((P+1)/3 − n)".** The page's
last line of the computation is "= 3^(3n−3) ⌊(n−1) / (⌊(2(P+1)/3 − n) ⌊(3(n−1)))", that is,
`⌊((P+1)/3 − n) · ⌊(2(P+1)/3 − n) · ⌊(3(n−1)) ≡ 3^(3(n−1)) · ⌊(n−1) (mod P)`.

Here `s = (P+1)/3` and `n = j + 1`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's method. The bookkeeping differs in one respect: the
notebook takes `n` factors off `⌊((P+1)/3)` and `n − 2` factors off `⌊((2P−4)/3)`, and pairs those two
factorials by `⌊(P−n)·⌊(n−1) = (−1)ⁿ`; the Lean proof takes `n − 1` factors off each of `⌊((P−2)/3)` and
`⌊((2P−1)/3)`, which are paired by the same formula. The two products differ by moving one factor, and the
second way also covers `n = 1`, where "n − 2 factors" has no meaning.* -/
theorem factorial_third_sub' {P s j : ℕ} (hP : P.Prime) (hs : P + 1 = 3 * s) (hP2 : P ≠ 2)
    (hj : j + 1 ≤ s) :
    (((s - (j + 1))! : ℕ) : ZMod P) * (((2 * s - (j + 1))! : ℕ) : ZMod P) * (((3 * j)! : ℕ) : ZMod P)
      = 3 ^ (3 * j) * ((j ! : ℕ) : ZMod P) := by
  have h2 := hP.two_le
  have hodd : P % 2 = 1 := by
    rcases hP.eq_two_or_odd with h | h
    · exact absurd h hP2
    · exact h
  have h := factorial_thirds (P := P) (2 * s - 1) (s - 1) 2 1 j (by omega) (by omega) (by omega)
    (by omega)
  rw [show 2 * s - 1 - j = 2 * s - (j + 1) by omega, show s - 1 - j = s - (j + 1) by omega] at h
  -- ⌊((2P−1)/3) · ⌊((P−2)/3) = (−1)^((P+1)/3) = 1
  have hw := Ch5.factorial_pred_sub_mul_factorial hP (a := s - 1) (by omega)
  rw [show P - 1 - (s - 1) = 2 * s - 1 by omega,
    (show Odd (s - 1) from ⟨(s - 2) / 2, by omega⟩).neg_one_pow] at hw
  linear_combination h + (3 ^ (3 * j) * ((j ! : ℕ) : ZMod P)) * hw

/-- **Notebook lines 4527–4538 (`page109.jpg`, left) and 3982 (`page108.jpg`, right), special case.**
"n = (P+1)/3 − n, or n = (P+1)/6. ∴ ⌊((P+1)/6) = 3^((P−1)/2 − 2) ⌊((P+1)/6 − 1) / (⌊((P+1)/2) ⌊((P−1)/2 − 2))
⇒ (P+1)/6 = 3^((P−1)/2 − 2) / [(⌊((P−1)/2))² ((P+1)/2)(2/(P−1))(2/(P−3))]
⇒ 1/2 = 3^((P−1)/2 − 1) / [(⌊((P−1)/2))² · 2/3], or 3^((P−1)/2) R_P = (−1)^((P+1)/2)."

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's steps: the general formula at `n = (P+1)/6`; the
factorials rewritten through `⌊((P−1)/2)`; the numbers `(P+1)/6`, `(P+1)/2`, `(P−1)/2`, `(P−3)/2` replaced
by `1/6`, `1/2`, `−1/2`, `−3/2`; then `(⌊((P−1)/2))² ≡ (−1)^((P+1)/2)` from Volume 1. Divisions are written
as multiplications and one cancellation is justified.* -/
theorem three_pow_half_of_six_dvd_succ {P n : ℕ} (hP : P.Prime) (hn : P + 1 = 6 * n) :
    (3 : ZMod P) ^ ((P - 1) / 2) = (-1) ^ ((P + 1) / 2) := by
  have h2 := hP.two_le
  have : Fact P.Prime := ⟨hP⟩
  have hP2 : P ≠ 2 := by omega
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h := factorial_third_sub' hP (s := 2 * (j + 1)) (j := j) (by omega) hP2 (by omega)
  rw [show 2 * (j + 1) - (j + 1) = j + 1 by omega,
    show 2 * (2 * (j + 1)) - (j + 1) = (3 * j + 2) + 1 by omega,
    Nat.factorial_succ j, Nat.factorial_succ (3 * j + 2)] at h
  have hH : ((3 * j + 2)! : ℕ) = (3 * j + 2) * ((3 * j + 1) * (3 * j)!) := by
    rw [Nat.factorial_succ (3 * j + 1), Nat.factorial_succ (3 * j)]
  have hHz := congrArg (Nat.cast : ℕ → ZMod P) hH
  push_cast at h hHz
  have hsq := Ch5.half_factorial_sq hP (by
    rcases hP.eq_two_or_odd' with h' | h'
    · exact absurd h' hP2
    · exact h')
  rw [show (P - 1) / 2 = 3 * j + 2 by omega, show (P + 1) / 2 = 3 * j + 3 by omega] at hsq
  rw [show (P - 1) / 2 = 3 * j + 2 by omega, show (P + 1) / 2 = 3 * j + 3 by omega]
  -- P = 6j + 5 is 0 modulo P
  have hPz : (6 * (j : ZMod P) + 5) = 0 := by
    have h0 : ((6 * j + 5 : ℕ) : ZMod P) = 0 := by
      rw [show 6 * j + 5 = P by omega, ZMod.natCast_self]
    exact_mod_cast h0
  have hJ : ((j ! : ℕ) : ZMod P) ≠ 0 := Ch5.cast_factorial_ne_zero hP (by omega)
  generalize ((j ! : ℕ) : ZMod P) = J at *
  generalize (((3 * j)! : ℕ) : ZMod P) = G at *
  generalize (((3 * j + 2)! : ℕ) : ZMod P) = H at *
  generalize (j : ZMod P) = x at *
  -- cancel ⌊j
  have hE : (3 * x + 2 + 1) * H * (x + 1) * G = 3 ^ (3 * j) := by
    have key : J * ((3 * x + 2 + 1) * H * (x + 1) * G - 3 ^ (3 * j)) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp key with h0 | h0
    · exact absurd h0 hJ
    · linear_combination h0
  -- (⌊((P−1)/2))² = 9 · 3^(3j)
  have hH2 : H ^ 2 = 3 ^ (3 * j + 2) := by
    rw [pow_add]
    linear_combination 12 * (3 * x + 2) * (3 * x + 1) * hE + 12 * (3 * x + 3) * (x + 1) * H * hHz
      - (H ^ 2 * (6 * x + 7) - 3 * 3 ^ (3 * j) * (6 * x + 1)) * hPz
  rw [← hH2, hsq]

/-- **Notebook lines 4489–4490.** "∴ 3^((P−1)/2) R_P = (−1)^((P±1)/6), where 6 = F(P±1)."

This is the **quadratic character of 3**: 3 is a quadratic residue of a prime `P > 3` exactly when
`P ≡ ±1 (mod 12)` (a case of the law of quadratic reciprocity; Euler, Legendre, Gauss 1801).

*Faithfulness: FAITHFUL. The two special cases, with `(−1)^(3n) = (−1)ⁿ`.* -/
theorem three_pow_half {P n : ℕ} (hP : P.Prime) (hn : P + 1 = 6 * n ∨ P - 1 = 6 * n) :
    (3 : ZMod P) ^ ((P - 1) / 2) = (-1) ^ n := by
  have h2 := hP.two_le
  have h3 : ∀ k : ℕ, (-1 : ZMod P) ^ (3 * k) = (-1) ^ k := by
    intro k
    rw [pow_mul]
    norm_num
  rcases hn with h | h
  · rw [three_pow_half_of_six_dvd_succ hP h, show (P + 1) / 2 = 3 * n by omega, h3]
  · rw [three_pow_half_of_six_dvd_pred hP h, show (P - 1) / 2 = 3 * n by omega, h3]

/-- The quadratic character of 3 in the usual form (not written in the notebook, which stops at the
formula above): for a prime `P > 3`, `³N_P = F((P−1)/2)` exactly when `P` leaves remainder 1 or 11 on
division by 12. -/
theorem nFn_three_dvd_half_iff {P : ℕ} (hP : P.Prime) (hP3 : 3 < P) :
    nFn 3 P ∣ (P - 1) / 2 ↔ (P % 12 = 1 ∨ P % 12 = 11) := by
  have hnd : ¬ P ∣ 3 := Nat.not_dvd_of_pos_of_lt (by norm_num) hP3
  have hodd : P % 2 = 1 := by
    rcases hP.eq_two_or_odd with h | h
    · omega
    · exact h
  have hmod3 : P % 3 ≠ 0 := by
    intro h0
    have h3P : 3 ∣ P := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hP).mp h3P with h | h <;> omega
  rw [nFn_dvd_iff_zmod hP hnd, Nat.cast_ofNat]
  rcases (by omega : P % 6 = 1 ∨ P % 6 = 5) with h | h
  · rw [three_pow_half (n := (P - 1) / 6) hP (Or.inr (by omega)), neg_one_pow_eq_one_iff (by omega)]
    constructor
    · rintro ⟨k, hk⟩
      omega
    · intro h12
      exact ⟨(P - 1) / 12, by omega⟩
  · rw [three_pow_half (n := (P + 1) / 6) hP (Or.inl (by omega)), neg_one_pow_eq_one_iff (by omega)]
    constructor
    · rintro ⟨k, hk⟩
      omega
    · intro h12
      exact ⟨(P + 1) / 12, by omega⟩

/-! ## Checks on small primes -/

/-- `2^((P−1)/2) R_P` for `P = 7, 17` (residue: 1) and `P = 3, 5, 11, 13` (non-residue: `P − 1`). -/
theorem examples_two :
    2 ^ ((7 - 1) / 2) % 7 = 1 ∧ 2 ^ ((17 - 1) / 2) % 17 = 1 ∧ 2 ^ ((3 - 1) / 2) % 3 = 3 - 1
      ∧ 2 ^ ((5 - 1) / 2) % 5 = 5 - 1 ∧ 2 ^ ((11 - 1) / 2) % 11 = 11 - 1
      ∧ 2 ^ ((13 - 1) / 2) % 13 = 13 - 1 := by
  decide

/-- `3^((P−1)/2) R_P` for `P = 11, 13` (1) and `P = 5, 7, 17, 19` (`P − 1`). -/
theorem examples_three :
    3 ^ ((11 - 1) / 2) % 11 = 1 ∧ 3 ^ ((13 - 1) / 2) % 13 = 1 ∧ 3 ^ ((5 - 1) / 2) % 5 = 5 - 1
      ∧ 3 ^ ((7 - 1) / 2) % 7 = 7 - 1 ∧ 3 ^ ((17 - 1) / 2) % 17 = 17 - 1
      ∧ 3 ^ ((19 - 1) / 2) % 19 = 19 - 1 := by
  decide

end Rediscovery.V2.QuadraticCharacter
