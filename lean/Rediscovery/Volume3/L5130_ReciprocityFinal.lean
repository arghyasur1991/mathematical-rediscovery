import Mathlib
import Rediscovery.Volume3.L0452_ModifiableEntityDefs
import Rediscovery.Volume3.L2587_EisensteinForm

/-!
# Volume 3, lines 5807–5942 (the end of the notebook): `q^((P−1)/2) R_P` once more, and the law of quadratic reciprocity

Notebook: `diary/volume_3/advanced_mathematics.md` lines 5807–5942. They have the sums as read here
(`Σ ^{iP}Q_q = Q Σ i + Σ ^{iR}Q_q`, `S = Σ ^{iR}Q_q`); the two cases of the example `q = 5` are stated modulo
10 on the page ("Let ᴾR₁₀ = 1", "If ᴾR₁₀ = 9").

## What the passage does

This is the last return to the main thread of the volume. It starts from the third of the three forms of
lines 2918–2924 (`Rediscovery.V3.Eisenstein2587.third_form`), quoted as "From Ch 1, we had":

  `q^((P−1)/2) R_P = (−1)^M`,  `M = (q−1)(P²−1)/8 + ((P−1)/2)·n + Σ_{i=1}^{n} ᴾⁱQ_q`,  `n = ᑫQ₂`  … (i)

1. `q = 2`: `⟨M⟩ = ⟨(P²−1)/8⟩` (`M_two`).
2. `q` odd: `M = ((q−1)/8)((P−1)(P+3) + Q(q+1)) + S` … (ii), with `Q = ᴾQ_q`, `R = ᴾR_q`,
   `S = Σ_{i=1}^{(q−1)/2} ^{iR}Q_q` (`M_odd`, `S₁_split`, `equation_ii`).
3. Example `q = 5`: `5^((P−1)/2) R_P = 1` exactly when `P = 10t ± 1` (`five`).
4. `q = 4K + 1`: `⟨M⟩ = ⟨KQ + S⟩`; `q = 4K − 1`: `⟨M⟩ = ⟨(P−1)/2 + KQ + S⟩` (`equation_iii_one`,
   `equation_iii_three`). So for `q ≡ 1 (mod 4)` the sign depends on `P` only through `Q` and `R`.
5. Special Case 1 (`q = 4K+1`, `ᴾR_q = 1`): the remainder is `1` (`special_case_1`).
   Special Case 2 (`q = 4K+1`, `ᴾR_q = q − 1`): the notebook's boxed `⟨M⟩ = ⟨(q+3)/4⟩` is **wrong** when
   `K` is even (`q = 17`, `P = 67`); the remainder is always `1` (`special_case_2`).
6. The last page: from two of the forms and "[Exchanging P and q]",

  `(q^((P−1)/2) R_P)·(P^((q−1)/2) R_q) = (−1)^{((P−1)/2)((q−1)/2)}`,

   the **law of quadratic reciprocity** in Legendre's form (`reciprocity`, `reciprocity_legendre`).

## What is taken from where

The page's "(i)" is proved in `L2587_EisensteinForm.lean` (`second_form`, `third_form`) following pages 65–66
of the notebook, with one input from the library there: Eisenstein's lemma (`eisenstein_library`), which
stands in for the notebook's formula (4) of line 1910. Formula (4) is derived in the notebook's own way in
`L0001_QuadraticCharacter.lean` and `L1437_QuadraticCharacterContd.lean`. To show exactly what the last page
needs, `reciprocity_of_formula_4` proves the law from formula (4) **as a hypothesis** (for the two moduli `P`
and `q`), by the notebook's own steps and without the library's reciprocity law, Gauss's lemma or Eisenstein's
lemma.

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `ᵃR_b`, `ᵃQ_b` | remainder and quotient of `a` on division by `b` | `a % b`, `a / b` |
| `q^((P−1)/2) R_P = ±1` | the remainder, taken as `+1` or `−1` | an equation in `ZMod P`: `(q : ZMod P) ^ ((P − 1) / 2) = (−1) ^ E` |
| `⟨E⟩` | `E` as a power of `−1` (Chapter 2: the modifiable entity with modulus 2) | `E % 2`; `SamePower` of `L0452_ModifiableEntityDefs.lean` (`samePower_of_mod_two`) |
| `M` | the exponent of (i) | `M P q` |
| `S₁` | `Σ_{i=1}^{(q−1)/2} ᴾⁱQ_q` | `S₁ P q` |
| `Q`, `R` | `ᴾQ_q`, `ᴾR_q` | `P / q`, `P % q` |
| `S` | `Σ_{i=1}^{(q−1)/2} ^{iR}Q_q` | `S P q` |
| `K` | `ᑫQ₄` for `q = 4K+1`; `(q+1)/4` for `q = 4K−1` | `q / 4`, `(q + 1) / 4` |
-/

namespace Rediscovery.V3.Reciprocity5130

open Finset
open Rediscovery.V3.Eisenstein2587 (sq_sub_one_div_eight odd_prime_form second_form
  third_form lattice_instance remainder_form_of_formula_4)
open Rediscovery.V3.QuotSum2461 (quotient_split sum_quot_rem)
open Rediscovery.V3.Modifiable (SamePower)

/-- Powers of `−1` with exponents of the same parity are equal: what the notebook means by `⟨E₁⟩ = ⟨E₂⟩`. -/
theorem pow_parity {A : Type*} [Ring A] {m n : ℕ} (h : m % 2 = n % 2) : (-1 : A) ^ m = (-1) ^ n :=
  Rediscovery.V3.Eisenstein2587.neg_one_pow_congr h

/-! ## The exponent `M` of equation (i) (lines 5807–5810; page 132, left) -/

/-- **Notebook lines 5808–5810.** "M = (q−1)(P²−1)/8 + ((P−1)/2)·n + Σ_{i=1}^{n} ᴾⁱQ_q, where n = ᑫQ₂". -/
def M (P q : ℕ) : ℕ :=
  (q - 1) * ((P ^ 2 - 1) / 8) + (P - 1) / 2 * (q / 2) + ∑ i ∈ Icc 1 (q / 2), P * i / q

/-- **Notebook line 5821.** "where S₁ = Σ_{i=1}^{(q−1)/2} ᴾⁱQ_q". -/
def S₁ (P q : ℕ) : ℕ := ∑ i ∈ Icc 1 ((q - 1) / 2), P * i / q

/-- **Notebook line 5833.** "where, S = Σ_{i=1}^{(q−1)/2} ^{iR}Q_q, R = ᴾR_q". -/
def S (P q : ℕ) : ℕ := ∑ i ∈ Icc 1 ((q - 1) / 2), P % q * i / q

/-- `⟨E₁⟩ = ⟨E₂⟩` in the sense of Chapter 2 (`SamePower`) is equality of the remainders on division by 2.
The bridge from the statements below (written with `% 2`) to the notebook's brackets. -/
theorem samePower_of_mod_two {a b : ℕ} (h : a % 2 = b % 2) : SamePower (a : ℤ) (b : ℤ) := by
  show ((2 : ℕ) : ℤ) ∣ (a : ℤ) - (b : ℤ)
  omega

/-- **Notebook lines 5807–5810, equation (i).** "From Ch 1, we had, q^((P−1)/2) R_P = (−1)^M, where
M = (q−1)(P²−1)/8 + ((P−1)/2)n + Σ_{i=1}^{n} ᴾⁱQ_q where n = ᑫQ₂ … (i)", for every `0 < q < P`.

It is the last form of lines 2922–2924 ("Chapter 1 contd."), not a formula of Chapter 1 itself.

*Faithfulness: restatement of `third_form` (file `L2587_EisensteinForm.lean`).* -/
theorem equation_i {P q : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (hq0 : 0 < q) (hqP : q < P) :
    (q : ZMod P) ^ ((P - 1) / 2) = (-1) ^ M P q :=
  third_form hP hP2 hq0 hqP

/-! ## `q = 2` (lines 5815–5817; page 132, right) -/

/-- **Notebook lines 5815–5817.** "Since, for q = 2, we have ⟨M⟩ = ⟨(P²−1)/8 + (P−1)/2 + ᴾQ₂⟩ =
⟨(P²−1)/8 + 2((P−1)/2)⟩ = ⟨(P²−1)/8⟩".

*Faithfulness: FAITHFUL.* -/
theorem M_two {P : ℕ} (hP : P % 2 = 1) : M P 2 % 2 = ((P ^ 2 - 1) / 8) % 2 := by
  have e : M P 2 = (P ^ 2 - 1) / 8 + (P - 1) / 2 + P / 2 := by
    unfold M
    norm_num
  rw [e]
  omega

/-- **The same lines, as a statement about 2.** `2^((P−1)/2) R_P = (−1)^{(P²−1)/8}`: the second supplement to
the law of quadratic reciprocity, read off (i).

*Faithfulness: FAITHFUL.* -/
theorem two_pow_half {P : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) :
    (2 : ZMod P) ^ ((P - 1) / 2) = (-1) ^ ((P ^ 2 - 1) / 8) := by
  have h2 := hP.two_le
  have hodd : P % 2 = 1 := by have := hP.eq_two_or_odd; omega
  have h := equation_i hP hP2 (q := 2) (by norm_num) (by omega)
  rw [Nat.cast_ofNat] at h
  rw [h]
  exact pow_parity (M_two hodd)

/-! ## `q` odd: equation (ii) (lines 5818–5836; pages 132 right, 133 left) -/

/-- **Notebook lines 5819–5822.** "If q is odd prime, n = (q−1)/2. Then, eq (i) becomes,
⟨M⟩ = ((q−1)/8)(P²−1 + 2(P−1)) + S₁ where S₁ = Σ_{i=1}^{(q−1)/2} ᴾⁱQ_q ∴ ⟨M⟩ = (q−1)(P+3)(P−1)/8 + S₁".

An equality of numbers, not only of parities; `q` need only be odd.

*Faithfulness: FAITHFUL.* -/
theorem M_odd {P q : ℕ} (hP : P % 2 = 1) (hq : q % 2 = 1) :
    M P q = (q - 1) * (P + 3) * (P - 1) / 8 + S₁ P q := by
  obtain ⟨c, hc⟩ : ∃ c, q = 2 * c + 1 := ⟨q / 2, by omega⟩
  obtain ⟨h, hh⟩ : ∃ h, P = 2 * h + 1 := ⟨P / 2, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, h * (h + 1) = 2 * d := by
    rcases Nat.even_mul_succ_self h with ⟨d, hd⟩
    exact ⟨d, by omega⟩
  have e1 : (P ^ 2 - 1) / 8 = d := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    have : P ^ 2 = 4 * (h * (h + 1)) + 1 := by rw [hh]; ring
    omega
  have e2 : (q - 1) * (P + 3) * (P - 1) / 8 = 2 * (c * d) + c * h := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [hc, hh, show 2 * c + 1 - 1 = 2 * c by omega, show 2 * h + 1 - 1 = 2 * h by omega]
    have : 2 * c * (2 * h + 1 + 3) * (2 * h) = 8 * (c * (h * (h + 1))) + 8 * (c * h) := by ring
    rw [this, hd]
    ring
  unfold M S₁
  rw [e1, e2, show q / 2 = c by omega, show (q - 1) / 2 = c by omega, show q - 1 = 2 * c by omega,
    show (P - 1) / 2 = h by omega]
  ring

/-- **Notebook lines 5823–5833.** "S₁ can be simplified as follows: Let ᴾQ_q = Q and ᴾR_q = R ∴ P = Qq + R
⟹ nP = nQq + nR ∴ ⁿᴾQ_q = nQ + ⁿᴿQ_q ⟹ Σ_{i=1}^{(q−1)/2} ᴾⁱQ_q = Q Σ i + Σ ^{iR}Q_q ⟹
S₁ = Q(q−1)(q+1)/8 + S".

*Faithfulness: FAITHFUL.* -/
theorem S₁_split {P q : ℕ} (hq : q % 2 = 1) : S₁ P q = P / q * ((q - 1) * (q + 1) / 8) + S P q := by
  obtain ⟨c, hc⟩ : ∃ c, q = 2 * c + 1 := ⟨q / 2, by omega⟩
  have hT : (q - 1) * (q + 1) / 8 = ∑ i ∈ Icc 1 c, i := by
    rw [← sq_sub_one_div_eight hc]
    congr 1
    rw [hc, show 2 * c + 1 - 1 = 2 * c by omega]
    have : (2 * c + 1) ^ 2 = 2 * c * (2 * c + 1 + 1) + 1 := by ring
    omega
  unfold S₁ S
  rw [hT, show (q - 1) / 2 = c by omega, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => quotient_split q P i (by omega)

/-- **Notebook lines 5834–5836, equation (ii).** "Then, ⟨M⟩ = (q−1)(P−1)(P+3)/8 + (q−1)Q(q+1)/8 + S;
M = ((q−1)/8)((P−1)(P+3) + Q(q+1)) + S … (ii)".

*Faithfulness: FAITHFUL.* -/
theorem equation_ii {P q : ℕ} (hP : P % 2 = 1) (hq : q % 2 = 1) :
    M P q = (q - 1) * ((P - 1) * (P + 3) + P / q * (q + 1)) / 8 + S P q := by
  rw [M_odd hP hq, S₁_split hq]
  obtain ⟨c, hc⟩ : ∃ c, q = 2 * c + 1 := ⟨q / 2, by omega⟩
  obtain ⟨h, hh⟩ : ∃ h, P = 2 * h + 1 := ⟨P / 2, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, h * (h + 1) = 2 * d := by
    rcases Nat.even_mul_succ_self h with ⟨d, hd⟩
    exact ⟨d, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, c * (c + 1) = 2 * t := by
    rcases Nat.even_mul_succ_self c with ⟨t, ht⟩
    exact ⟨t, by omega⟩
  have e1 : (q - 1) * (P + 3) * (P - 1) / 8 = 2 * (c * d) + c * h := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [hc, hh, show 2 * c + 1 - 1 = 2 * c by omega, show 2 * h + 1 - 1 = 2 * h by omega]
    have : 2 * c * (2 * h + 1 + 3) * (2 * h) = 8 * (c * (h * (h + 1))) + 8 * (c * h) := by ring
    rw [this, hd]
    ring
  have e2 : (q - 1) * (q + 1) / 8 = t := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [hc, show 2 * c + 1 - 1 = 2 * c by omega]
    have : 2 * c * (2 * c + 1 + 1) = 4 * (c * (c + 1)) := by ring
    rw [this, ht]
    ring
  have e3 : (q - 1) * ((P - 1) * (P + 3) + P / q * (q + 1)) / 8 = 2 * (c * d) + c * h + P / q * t := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [hc, show 2 * c + 1 - 1 = 2 * c by omega]
    nth_rewrite 1 [hh]
    nth_rewrite 1 [hh]
    rw [show 2 * h + 1 - 1 = 2 * h by omega]
    have : 2 * c * (2 * h * (2 * h + 1 + 3) + P / (2 * c + 1) * (2 * c + 1 + 1))
        = 8 * (c * (h * (h + 1))) + 8 * (c * h) + 4 * (P / (2 * c + 1) * (c * (c + 1))) := by ring
    rw [this, hd, ht]
    ring
  rw [e1, e2, e3]
  ring

/-! ## Example: `q = 5` (lines 5838–5865; page 133) -/

/-- **Notebook lines 5838–5841.** "Example: q = 5; From (ii), M = (P−1)(P+3)/2 + 3Q + S or,
⟨M⟩ = ⟨(P−1)(P+1)/2 + Q + S⟩ = ⟨Q + S⟩".

*Faithfulness: FAITHFUL.* -/
theorem five_parity {P : ℕ} (hP : P % 2 = 1) : M P 5 % 2 = (P / 5 + S P 5) % 2 := by
  rw [equation_ii hP (by norm_num)]
  obtain ⟨h, hh⟩ : ∃ h, P = 2 * h + 1 := ⟨P / 2, by omega⟩
  have e : (P - 1) * (P + 3) = 4 * (h * (h + 2)) := by
    rw [hh, show 2 * h + 1 - 1 = 2 * h by omega]
    ring
  rw [e]
  generalize h * (h + 2) = Y
  omega

/-- The sum `S` for `q = 5` has two terms: `ᴿQ₅ + ²ᴿQ₅`. -/
theorem S_five (P : ℕ) : S P 5 = P % 5 / 5 + 2 * (P % 5) / 5 := by
  unfold S
  rw [show (5 - 1) / 2 = 1 + 1 by norm_num, sum_Icc_succ_top (by norm_num), Icc_self, sum_singleton,
    mul_one, mul_comm (P % 5) (1 + 1)]

/-- **Notebook lines 5842–5865.** "Let ᴾR₁₀ = 1 ⟹ P = 10t + 1 ∴ Q = 2t, R = 1, S = 0 ∴ ⟨M⟩ = ⟨0⟩. If ᴾR₁₀ = 9,
P = 10t − 1 ∴ Q = 2t − 1, R = 4 ⟹ S = ⁴Q₅ + ⁸Q₅ = 1 ∴ Q + S = 2t ⟹ ⟨M⟩ = 0 again. For ᴾR₅ = 2, P = 5t + 2
∴ Q = t, R = 2 ⟹ S = 0 ∴ ⟨M⟩ = ⟨t⟩. But since P is odd, t is odd. So M = 1. For ᴾR₅ = 3, Q = t, S = ³Q₅ + ⁶Q₅
= 1 ∴ Q + S = t + 1. But t is even, so M = 1. Hence, only when ᴾR₅ = 1 or 4, 5^((P−1)/2) R_P = 1, i.e.
P = 10t ± 1."

Classical: the quadratic character of 5 (Euler; proved by Lagrange 1775). Volume 1, page 79, reaches the
same division of the primes through the Fibonacci numbers.

*Faithfulness: FAITHFUL (the four cases of the page).* -/
theorem five {P : ℕ} (hP : P.Prime) (hP5 : 5 < P) :
    (5 : ZMod P) ^ ((P - 1) / 2) = if P % 5 = 1 ∨ P % 5 = 4 then 1 else -1 := by
  have hodd : P % 2 = 1 := by have := hP.eq_two_or_odd; omega
  have h := equation_i hP (by omega) (q := 5) (by norm_num) hP5
  rw [Nat.cast_ofNat] at h
  rw [h]
  have hpar := five_parity hodd
  rw [S_five] at hpar
  have hdiv := Nat.div_add_mod P 5
  have hlt := Nat.mod_lt P (show 0 < 5 by norm_num)
  have hR0 : P % 5 ≠ 0 := by
    intro h0
    have hd : 5 ∣ P := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hP).mp hd with h1 | h1 <;> omega
  split_ifs with hc
  · refine Even.neg_one_pow (Nat.even_iff.mpr ?_)
    rcases hc with hc | hc <;> rw [hc] at hpar hdiv <;> omega
  · have hc' : P % 5 = 2 ∨ P % 5 = 3 := by omega
    refine Odd.neg_one_pow (Nat.odd_iff.mpr ?_)
    rcases hc' with hc' | hc' <;> rw [hc'] at hpar hdiv <;> omega

/-- "i.e. P = 10t ± 1": for an odd number, remainder 1 or 4 on division by 5 is remainder 1 or 9 on
division by 10. -/
theorem ten_t_plus_minus_one {P : ℕ} (hP : P % 2 = 1) :
    (P % 5 = 1 ∨ P % 5 = 4) ↔ (P % 10 = 1 ∨ P % 10 = 9) := by
  omega

/-! ## `q = 4K + 1` and `q = 4K − 1`: equation (iii) (lines 5869–5889; page 134) -/

/-- **Notebook lines 5869–5871.** "If q = 4K + 1, ⟨M⟩ = ⟨(K/2)[(P−1)(P+3)] + KQ(2K+1) + S⟩ = ⟨KQ + S⟩".

*Faithfulness: FAITHFUL.* -/
theorem M_four_K_add_one {P q K : ℕ} (hP : P % 2 = 1) (hq : q = 4 * K + 1) :
    M P q % 2 = (K * (P / q) + S P q) % 2 := by
  rw [equation_ii hP (by omega)]
  obtain ⟨h, hh⟩ : ∃ h, P = 2 * h + 1 := ⟨P / 2, by omega⟩
  have e : (q - 1) * ((P - 1) * (P + 3) + P / q * (q + 1)) / 8
      = 2 * (K * (h * (h + 2))) + 2 * (K * K * (P / q)) + K * (P / q) := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    have e1 : q - 1 = 4 * K := by omega
    have e2 : q + 1 = 4 * K + 2 := by omega
    have e3 : (P - 1) * (P + 3) = 4 * (h * (h + 2)) := by
      rw [hh, show 2 * h + 1 - 1 = 2 * h by omega]
      ring
    rw [e1, e2, e3]
    ring
  rw [e]
  omega

/-- **Notebook lines 5873–5876.** "If q = 4K − 1, ⟨M⟩ = ⟨((2K−1)/4)[(P−1)(P+3)] + KQ + S⟩ =
⟨((P−1)/2)((P−1)/2 + 2) + KQ + S⟩ = ⟨(P−1)/2 + KQ + S⟩".

*Faithfulness: FAITHFUL.* -/
theorem M_four_K_sub_one {P q K : ℕ} (hP : P % 2 = 1) (hq : q + 1 = 4 * K) :
    M P q % 2 = ((P - 1) / 2 + K * (P / q) + S P q) % 2 := by
  rw [equation_ii hP (by omega)]
  obtain ⟨h, hh⟩ : ∃ h, P = 2 * h + 1 := ⟨P / 2, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, h * (h + 1) = 2 * d := by
    rcases Nat.even_mul_succ_self h with ⟨d, hd⟩
    exact ⟨d, by omega⟩
  have e : (q - 1) * ((P - 1) * (P + 3) + P / q * (q + 1)) / 8
      = 2 * (k * (h * (h + 2) + K * (P / q))) + 2 * d + h + K * (P / q) := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    have e1 : q - 1 = 4 * k + 2 := by omega
    have e2 : q + 1 = 4 * K := by omega
    have e3 : (P - 1) * (P + 3) = 4 * (h * (h + 2)) := by
      rw [hh, show 2 * h + 1 - 1 = 2 * h by omega]
      ring
    have e4 : h * (h + 2) = 2 * d + h := by
      have : h * (h + 2) = h * (h + 1) + h := by ring
      omega
    rw [e1, e2, e3, e4]
    ring
  rw [e, show (P - 1) / 2 = h by omega]
  omega

/-- **Notebook lines 5878–5882, equation (iii), first half.** "Thus, q^((P−1)/2) = (−1)^M, where M = KQ + S,
if ᑫR₄ = 1 and K = ᑫQ₄, Q = ᴾQ_q and, S = Σ_{i=1}^{n} ^{iR}Q_q, n = (q−1)/2 = 2K, R = ᴾR_q".

For `q ≡ 1 (mod 4)` the sign depends on `P` only through the quotient and the remainder of `P` by `q`,
and not on `P` modulo 4: half of the reciprocity law.

*Faithfulness: FAITHFUL.* -/
theorem equation_iii_one {P q : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (hq : q % 4 = 1) (hqP : q < P) :
    (q : ZMod P) ^ ((P - 1) / 2) = (-1) ^ (q / 4 * (P / q) + S P q) := by
  have hodd : P % 2 = 1 := by have := hP.eq_two_or_odd; omega
  rw [equation_i hP hP2 (by omega) hqP]
  exact pow_parity (M_four_K_add_one hodd (by omega))

/-- **Notebook lines 5887–5889, equation (iii), second half.** "and, M = (P−1)/2 + KQ + S if ᑫR₄ = 3, and
K = (q+1)/4, rest being same".

*Faithfulness: FAITHFUL.* -/
theorem equation_iii_three {P q : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (hq : q % 4 = 3) (hqP : q < P) :
    (q : ZMod P) ^ ((P - 1) / 2) = (-1) ^ ((P - 1) / 2 + (q + 1) / 4 * (P / q) + S P q) := by
  have hodd : P % 2 = 1 := by have := hP.eq_two_or_odd; omega
  rw [equation_i hP hP2 (by omega) hqP]
  exact pow_parity (M_four_K_sub_one hodd (by omega))

/-- Equation (iii) in the brackets of Chapter 2: `⟨M⟩ = ⟨KQ + S⟩` for `q = 4K + 1`. -/
theorem equation_iii_one_bracket {P q K : ℕ} (hP : P % 2 = 1) (hq : q = 4 * K + 1) :
    SamePower (M P q : ℤ) ((K * (P / q) + S P q : ℕ) : ℤ) :=
  samePower_of_mod_two (M_four_K_add_one hP hq)

/-! ## Special cases (lines 5891–5920; pages 134 right, 135 left) -/

/-- **Notebook lines 5891–5898, Special Case 1.** "If ᑫR₄ = 1, ᴾR_q = 1. From (iii), ⟨M⟩ = KQ + S;
S = Σ ⁱQ_q = 0, since i < q and Q = (P−1)/q = even; ∴ ⟨M⟩ = 0. Hence, if q = 4K+1, then
q^((P−1)/2) R_P = 1 if ᴾR_q = 1".

*Faithfulness: FAITHFUL.* -/
theorem special_case_1 {P q : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (hq : q % 4 = 1) (hqP : q < P)
    (hR : P % q = 1) : (q : ZMod P) ^ ((P - 1) / 2) = 1 := by
  have hodd : P % 2 = 1 := by have := hP.eq_two_or_odd; omega
  rw [equation_iii_one hP hP2 hq hqP]
  apply Even.neg_one_pow
  -- S = 0, since i < q
  have hS : S P q = 0 := by
    unfold S
    refine sum_eq_zero fun i hi => ?_
    have := mem_Icc.mp hi
    rw [hR, one_mul]
    exact Nat.div_eq_of_lt (by omega)
  -- Q = (P−1)/q is even
  have hQ : Even (P / q) := by
    have hdiv := Nat.div_add_mod P q
    rw [hR] at hdiv
    by_contra hc
    rw [Nat.not_even_iff_odd] at hc
    have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
    obtain ⟨x, hx⟩ := hqodd.mul hc
    omega
  rw [hS, add_zero]
  exact hQ.mul_left _

/-- **Notebook lines 5906–5911 (page 135, left).** "Now, R = q − 1 ⟹ Q₁ = 1 − 1; 2R = 2q − 2 ⟹ Q₂ = 2 − 1; …
((q−1)/2)R = ((q−1)/2)q − (q−1)/2 ⟹ Q_{(q−1)/2} = (q−1)/2 − 1 ∴ ⟨S⟩ = ((q−1)/2)((q+1)/4) − (q−1)/2": for
`q = 4K + 1` and `ᴾR_q = q − 1`, `S = K(2K+1) − 2K`.

*Faithfulness: FAITHFUL.* -/
theorem special_case_2_S {P q K : ℕ} (hq : q = 4 * K + 1) (hK : 0 < K) (hR : P % q = q - 1) :
    S P q + 2 * K = K * (2 * K + 1) := by
  have hterm : ∀ i ∈ Icc 1 (2 * K), (q - 1) * i / q + 1 = i := by
    intro i hi
    have hi' := mem_Icc.mp hi
    have e : (q - 1) * i = q * (i - 1) + (q - i) := by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, show s + 1 - (j + 1) = s - j by omega]
      have hjs : j ≤ s := by omega
      obtain ⟨u, rfl⟩ : ∃ u, s = j + u := ⟨s - j, by omega⟩
      rw [Nat.add_sub_cancel_left]
      ring
    rw [e, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
    omega
  have hsum : S P q + 2 * K = ∑ i ∈ Icc 1 (2 * K), i := by
    unfold S
    rw [hR, show (q - 1) / 2 = 2 * K by omega]
    have hcard : 2 * K = ∑ _i ∈ Icc 1 (2 * K), 1 := by simp
    nth_rewrite 2 [hcard]
    rw [← sum_add_distrib]
    exact sum_congr rfl hterm
  rw [hsum]
  have h2 := Rediscovery.V3.QuotSum2461.two_mul_sum_Icc (2 * K)
  have : 2 * K * (2 * K + 1) = 2 * (K * (2 * K + 1)) := by ring
  omega

/-- **Notebook lines 5912–5914, as they should read.** `⟨S⟩ = ⟨K⟩`. The page has "∴ ⟨S⟩ = ⟨(q+1)/2⟩ =
⟨2K+1⟩ = ⟨1⟩": the factor `K` of `((q−1)/2)((q+1)/4) = K(2K+1)` is lost.

*Faithfulness: CORRECTED (see `special_case_2_as_written_false`).* -/
theorem special_case_2_S_parity {P q K : ℕ} (hq : q = 4 * K + 1) (hK : 0 < K) (hR : P % q = q - 1) :
    S P q % 2 = K % 2 := by
  have h := special_case_2_S hq hK hR
  have e : K * (2 * K + 1) = 2 * (K * K) + K := by ring
  omega

/-- **Notebook lines 5900–5920, Special Case 2, corrected.** "If ᑫR₄ = 1, ᴾR_q = q − 1 …": the remainder
`q^((P−1)/2) R_P` is `1`, for every `q = 4K + 1`.

The page ends, in a box, with "⟨M⟩ = ⟨(q+3)/4⟩", from `⟨S⟩ = ⟨1⟩`, `Q = (P+1)/q − 1 = odd`, `⟨M⟩ = ⟨K·odd + 1⟩ =
⟨K+1⟩`. With `⟨S⟩ = ⟨K⟩` the same steps give `⟨M⟩ = ⟨K·odd + K⟩ = ⟨0⟩`.

*Faithfulness: CORRECTED. The page's steps, with its slip in `⟨S⟩` put right.* -/
theorem special_case_2 {P q : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (hq : q % 4 = 1) (hq1 : 1 < q)
    (hqP : q < P) (hR : P % q = q - 1) : (q : ZMod P) ^ ((P - 1) / 2) = 1 := by
  have hodd : P % 2 = 1 := by have := hP.eq_two_or_odd; omega
  rw [equation_iii_one hP hP2 hq hqP]
  apply Even.neg_one_pow
  obtain ⟨K, hK⟩ : ∃ K, q = 4 * K + 1 := ⟨q / 4, by omega⟩
  have hSpar := special_case_2_S_parity hK (by omega) hR
  -- "ᴾQ_q = (P+1)/q − 1 = odd"
  have hQ : (P / q) % 2 = 1 := by
    have hdiv := Nat.div_add_mod P q
    rw [hR] at hdiv
    by_contra hc
    have he : (P / q) % 2 = 0 := by omega
    obtain ⟨x, hx⟩ : ∃ x, P / q = 2 * x := ⟨P / q / 2, by omega⟩
    rw [hx] at hdiv
    have : q * (2 * x) = 2 * (q * x) := by ring
    omega
  rw [show q / 4 = K by omega, Nat.even_iff, Nat.add_mod, Nat.mul_mod, hQ, hSpar]
  omega

/-- **The box of line 5920 is wrong for `q = 17`, `P = 67`.** `17 = 4·4 + 1`, `67 = 4·17 − 1`, and `17³³`
leaves remainder `1` on division by `67`; but `(q+3)/4 = 5` is odd, so the box gives `−1`. The same lines
give `⟨S⟩ = ⟨1⟩`, and `S = 28`. (The box is right exactly when `K` is odd: `q = 5, 13, 29, …`.) -/
theorem special_case_2_as_written_false :
    17 % 4 = 1 ∧ 67 % 17 = 17 - 1 ∧ 17 ^ ((67 - 1) / 2) % 67 = 1 ∧ ((17 + 3) / 4) % 2 = 1
      ∧ S 67 17 = 28 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩

/-! ## The last page: the law of quadratic reciprocity (lines 5928–5943) -/

/-- **Notebook lines 5928–5929, the page's (i).** "Now, We know, q^((P−1)/2) R_P = (−1)^{((P²−1)/8)(q−1) +
Σ_{i=1}^{(P−1)/2} ᑫⁱQ_P} … (i)", for `0 < q < P`.

*Faithfulness: restatement of `second_form` (lines 2918–2920).* -/
theorem page_i {P q : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (hq0 : 0 < q) (hqP : q < P) :
    (q : ZMod P) ^ ((P - 1) / 2)
      = (-1) ^ ((q - 1) * ((P ^ 2 - 1) / 8) + ∑ i ∈ Icc 1 ((P - 1) / 2), q * i / P) :=
  second_form hP hP2 hq0 hqP

/-- **Notebook line 5894, the page's (ii).** "= (−1)^{(q−1)(P²−1)/8 + (P−1)(q−1)/(2·2) + Σ_{i=1}^{(q−1)/2} ᴾⁱQ_q}
… (ii)", for odd `q`: from (i) by "A very important theorem" with `k = (P−1)/2` (the two sums of quotients
add up to `(P−1)(q−1)/4`).

Here `x` stands for `q^((P−1)/2) R_P` and the page's (i) is the hypothesis.

*Faithfulness: FAITHFUL (the step is that of lines 2922–2924).* -/
theorem page_ii_of_i {P q : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (hq : q % 2 = 1) (hqP : q < P)
    {A : Type*} [Ring A] {x : A}
    (hi : x = (-1) ^ ((q - 1) * ((P ^ 2 - 1) / 8) + ∑ i ∈ Icc 1 ((P - 1) / 2), q * i / P)) :
    x = (-1) ^ ((q - 1) * ((P ^ 2 - 1) / 8) + (P - 1) / 2 * ((q - 1) / 2) + S₁ P q) := by
  rw [hi]
  apply pow_parity
  have hlat := lattice_instance hP hP2 (by omega) hqP
  unfold S₁
  rw [show (q - 1) / 2 = q / 2 by omega]
  generalize (q - 1) * ((P ^ 2 - 1) / 8) = A at *
  generalize (P - 1) / 2 * (q / 2) = B at *
  generalize ∑ i ∈ Icc 1 ((P - 1) / 2), q * i / P = S at *
  generalize ∑ i ∈ Icc 1 (q / 2), P * i / q = S' at *
  omega

/-- **Notebook line 5932 and "[Exchanging P and q]", the page's (iii).** "Hence, P^((q−1)/2) R_q =
(−1)^{(P−1)(q²−1)/8 + Σ_{i=1}^{(q−1)/2} ᴾⁱQ_q} … (iii)".

Here `y` stands for `P^((q−1)/2) R_q`. The hypothesis is the page's (i) with `P` and `q` exchanged, in the
only form in which the earlier pages have it ("for all 0 < q < P"): for the modulus `q` and the number
`R = ᴾR_q`, which is below `q` and leaves the same remainder as `P`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The page exchanges the letters in (i). But (i) was proved for a
number smaller than the modulus, and after the exchange the number `P` is the larger one. The step from
`R` to `P` is added here; it is the notebook's own `ⁿᴾQ_q = nQ + ⁿᴿQ_q` of line 5827, with `P − 1 + Q` and
`R − 1` of the same parity because `q` is odd.* -/
theorem page_iii_of_i {P q : ℕ} (hq : q % 2 = 1) {A : Type*} [Ring A] {y : A}
    (hi : y = (-1) ^ ((P % q - 1) * ((q ^ 2 - 1) / 8) + ∑ i ∈ Icc 1 ((q - 1) / 2), P % q * i / q))
    (hR0 : 0 < P % q) :
    y = (-1) ^ ((P - 1) * ((q ^ 2 - 1) / 8) + S₁ P q) := by
  rw [hi]
  apply pow_parity
  obtain ⟨c, hc⟩ : ∃ c, q = 2 * c + 1 := ⟨q / 2, by omega⟩
  have hsplit := S₁_split (P := P) hq
  have hT : (q - 1) * (q + 1) / 8 = (q ^ 2 - 1) / 8 := by
    congr 1
    rw [hc, show 2 * c + 1 - 1 = 2 * c by omega]
    have : (2 * c + 1) ^ 2 = 2 * c * (2 * c + 1 + 1) + 1 := by ring
    omega
  rw [hT] at hsplit
  rw [hsplit]
  change _ = ((P - 1) * ((q ^ 2 - 1) / 8) + (P / q * ((q ^ 2 - 1) / 8) + S P q)) % 2
  unfold S
  have hdiv := Nat.div_add_mod P q
  -- P − 1 + Q = (R − 1) + 2(cQ + Q)
  have hkey : P - 1 + P / q = (P % q - 1) + 2 * (c * (P / q) + P / q) := by
    have : q * (P / q) = 2 * (c * (P / q)) + P / q := by rw [hc]; ring
    omega
  have hkey2 : (P - 1) * ((q ^ 2 - 1) / 8) + P / q * ((q ^ 2 - 1) / 8)
      = (P % q - 1) * ((q ^ 2 - 1) / 8) + 2 * ((c * (P / q) + P / q) * ((q ^ 2 - 1) / 8)) := by
    rw [← add_mul, hkey]
    ring
  generalize ∑ i ∈ Icc 1 ((q - 1) / 2), P % q * i / q = SR at *
  omega

/-- **Notebook line 5942: "Now, ∀ K₁, K₂ ⟨K₁K₂(K₁+K₂)⟩ is even = ⟨0⟩".**

*Faithfulness: FAITHFUL, DETAIL ADDED (no reason is given on the page: one of `K₁`, `K₂`, `K₁ + K₂` is even).* -/
theorem K_product_even (K₁ K₂ : ℕ) : Even (K₁ * K₂ * (K₁ + K₂)) := by
  rcases Nat.even_or_odd K₁ with h1 | h1
  · exact (h1.mul_right K₂).mul_right _
  · rcases Nat.even_or_odd K₂ with h2 | h2
    · exact (h2.mul_left K₁).mul_right _
    · exact (h1.add_odd h2).mul_left _

/-- **Notebook lines 5937–5941 (page 135, right).** "∴ (q^((P−1)/2) R_P)(P^((q−1)/2) R_q) =
(−1)^{(q−1)(P−1)(P+1)/8 + (q−1)(P−1)(q+1)/8 + ((P−1)/2)((q−1)/2)} = (−1)^{((q−1)(P−1)/8)(P+q+2) +
((P−1)/2)((q−1)/2)}. Let q = 2K₁ + 1, P = 2K₂ + 1 ∴ ⟨(q−1)(P−1)(P+q+2)/8⟩ = ⟨K₁K₂(K₁+K₂+2)⟩ = ⟨K₁K₂(K₁+K₂)⟩":
the sum of the exponents of (ii) and (iii) has the parity of `((P−1)/2)((q−1)/2)`. (The two sums `Σ ᴾⁱQ_q` are
the same sum and go out.)

*Faithfulness: FAITHFUL.* -/
theorem exponent_sum {P q : ℕ} (hP : P % 2 = 1) (hq : q % 2 = 1) (S' : ℕ) :
    (((q - 1) * ((P ^ 2 - 1) / 8) + (P - 1) / 2 * ((q - 1) / 2) + S')
      + ((P - 1) * ((q ^ 2 - 1) / 8) + S')) % 2 = ((P - 1) / 2 * ((q - 1) / 2)) % 2 := by
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, q = 2 * K₁ + 1 := ⟨q / 2, by omega⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, P = 2 * K₂ + 1 := ⟨P / 2, by omega⟩
  obtain ⟨d₁, hd₁⟩ : ∃ d, K₁ * (K₁ + 1) = 2 * d := by
    rcases Nat.even_mul_succ_self K₁ with ⟨d, hd⟩
    exact ⟨d, by omega⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d, K₂ * (K₂ + 1) = 2 * d := by
    rcases Nat.even_mul_succ_self K₂ with ⟨d, hd⟩
    exact ⟨d, by omega⟩
  have e1 : (P ^ 2 - 1) / 8 = d₂ := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    have : P ^ 2 = 4 * (K₂ * (K₂ + 1)) + 1 := by rw [hK₂]; ring
    omega
  have e2 : (q ^ 2 - 1) / 8 = d₁ := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    have : q ^ 2 = 4 * (K₁ * (K₁ + 1)) + 1 := by rw [hK₁]; ring
    omega
  -- (q−1)(P²−1)/8 + (P−1)(q²−1)/8 = K₁K₂(K₁+K₂+2), which has the parity of K₁K₂(K₁+K₂)
  have e3 : (q - 1) * d₂ + (P - 1) * d₁ = K₁ * K₂ * (K₁ + K₂) + 2 * (K₁ * K₂) := by
    rw [show q - 1 = 2 * K₁ by omega, show P - 1 = 2 * K₂ by omega]
    have : 2 * K₁ * d₂ + 2 * K₂ * d₁ = K₁ * (2 * d₂) + K₂ * (2 * d₁) := by ring
    rw [this, ← hd₁, ← hd₂]
    ring
  obtain ⟨e, he⟩ := K_product_even K₁ K₂
  rw [e1, e2]
  generalize (P - 1) / 2 * ((q - 1) / 2) = B at *
  generalize (q - 1) * d₂ = X at *
  generalize (P - 1) * d₁ = Y at *
  omega

/-- **The last page, as an argument: from the page's (i), twice, to the law.** `x` stands for
`q^((P−1)/2) R_P` and `y` for `P^((q−1)/2) R_q`. If (i) holds for `q` with the modulus `P`, and for `ᴾR_q`
with the modulus `q`, then `x` and `y` are `(−1)^{e₁}` and `(−1)^{e₂}` with `e₁ + e₂` of the parity of
`((P−1)/2)((q−1)/2)`.

*Faithfulness: FAITHFUL, DETAIL ADDED (see `page_iii_of_i`).* -/
theorem reciprocity_of_page_i {P q : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (hq : q % 2 = 1) (hqP : q < P)
    (hR0 : 0 < P % q) {A B : Type*} [Ring A] [Ring B] {x : A} {y : B}
    (hx : x = (-1) ^ ((q - 1) * ((P ^ 2 - 1) / 8) + ∑ i ∈ Icc 1 ((P - 1) / 2), q * i / P))
    (hy : y = (-1) ^ ((P % q - 1) * ((q ^ 2 - 1) / 8) + ∑ i ∈ Icc 1 ((q - 1) / 2), P % q * i / q)) :
    ∃ e₁ e₂ : ℕ, x = (-1) ^ e₁ ∧ y = (-1) ^ e₂ ∧ (e₁ + e₂) % 2 = ((P - 1) / 2 * ((q - 1) / 2)) % 2 := by
  have hodd : P % 2 = 1 := by have := hP.eq_two_or_odd; omega
  exact ⟨_, _, page_ii_of_i hP hP2 hq hqP hx, page_iii_of_i hq hy hR0, exponent_sum hodd hq _⟩

/-- **The last line of the notebook:** "∴ (q^((P−1)/2) R_P)(P^((q−1)/2) R_q) = (−1)^{((P−1)/2)((q−1)/2)}", for
odd primes `q < P`.

Classical: **the law of quadratic reciprocity** in Legendre's form (conjectured by Euler 1783 and Legendre
1785; first proved by Gauss, 1796). The remainders are stated as: `q^((P−1)/2)` is `(−1)^{e₁}` modulo `P`,
`P^((q−1)/2)` is `(−1)^{e₂}` modulo `q`, and `e₁ + e₂` has the parity of `((P−1)/2)((q−1)/2)`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The page's argument (`reciprocity_of_page_i`), with its "(i)" taken
from `second_form` of `L2587_EisensteinForm.lean`. Through that file one result of the library is used,
Eisenstein's lemma, in place of the notebook's formula (4); `reciprocity_of_formula_4` shows the same
conclusion from formula (4) with nothing from the library.* -/
theorem reciprocity {P q : ℕ} (hP : P.Prime) (hq : q.Prime) (hq2 : q ≠ 2) (hqP : q < P) :
    ∃ e₁ e₂ : ℕ, (q : ZMod P) ^ ((P - 1) / 2) = (-1) ^ e₁ ∧ (P : ZMod q) ^ ((q - 1) / 2) = (-1) ^ e₂ ∧
      (e₁ + e₂) % 2 = ((P - 1) / 2 * ((q - 1) / 2)) % 2 := by
  have hP2 : P ≠ 2 := by have := hq.two_le; omega
  have hqodd : q % 2 = 1 := by have := hq.eq_two_or_odd; omega
  have hR0 : 0 < P % q := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    rcases (Nat.dvd_prime hP).mp (Nat.dvd_of_mod_eq_zero h0) with h | h
    · exact hq.one_lt.ne' h
    · omega
  have hy := second_form hq hq2 hR0 (Nat.mod_lt P hq.pos)
  rw [ZMod.natCast_mod] at hy
  exact reciprocity_of_page_i hP hP2 hqodd hqP hR0 (second_form hP hP2 hq.pos hqP) hy

/-! ## The same from formula (4) alone -/

/-- **Notebook lines 2918–2920, from the remainder form** (a hypothesis here): the page's (i). The parity
step of `second_form`, separated from its source. -/
theorem page_i_of_remainder_form {P q : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (hq0 : 0 < q)
    {A : Type*} [Ring A] {x : A}
    (hrem : x = (-1) ^ ((P ^ 2 - 1) / 8 + ∑ i ∈ Icc 1 ((P - 1) / 2), q * i % P)) :
    x = (-1) ^ ((q - 1) * ((P ^ 2 - 1) / 8) + ∑ i ∈ Icc 1 ((P - 1) / 2), q * i / P) := by
  rw [hrem]
  apply pow_parity
  have hform := odd_prime_form hP hP2
  have e := sum_quot_rem q P ((P - 1) / 2)
  rw [sq_sub_one_div_eight hform]
  generalize (P - 1) / 2 = h at *
  generalize ∑ i ∈ Icc 1 h, q * i / P = SQ at *
  generalize ∑ i ∈ Icc 1 h, q * i % P = SR at *
  generalize ∑ i ∈ Icc 1 h, i = T at *
  obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have e1 : P * SQ = 2 * (h * SQ) + SQ := by rw [hform]; ring
  have e2 : (s + 1) * T = s * T + T := by ring
  omega

/-- **The law of quadratic reciprocity from formula (4), by the notebook's steps only.**

Formula (4) of line 1910 is `q′^((N−1)/2) R_N = (−1)^{(q′−1)(N+q′)/4 + Σ_{i=1}^{(q′−1)/2} ᴺⁱQ_{q′}}`, for a prime
modulus `N` and every odd `q′ < N` (the notebook, line 284: "true also when q is odd but composite"). It
is assumed here for the two moduli `N = P` and `N = q`. From it:

* Eisenstein's lemma and the form with remainders, for all `0 < q′ < N` (pages 65–66;
  `remainder_form_of_formula_4`);
* the page's (i) (`page_i_of_remainder_form`);
* the last page (`reciprocity_of_page_i`).

Nothing is taken from the library's theory of quadratic residues. Formula (4) itself is derived in the
notebook's way in `L0001_QuadraticCharacter.lean` (formula (1), no library reciprocity; it rests on
Wilson's theorem) and `L1437_QuadraticCharacterContd.lean` (the step from (1) to (4)).

*Faithfulness: FAITHFUL, DETAIL ADDED (the chain of the notebook's own results, assembled; the notebook
quotes only the last link, "Now, We know").* -/
theorem reciprocity_of_formula_4 {P q : ℕ} (hP : P.Prime) (hq : q.Prime) (hq2 : q ≠ 2) (hqP : q < P)
    (H4P : ∀ q' : ℕ, q' % 2 = 1 → q' < P → (q' : ZMod P) ^ ((P - 1) / 2)
      = (-1) ^ ((q' - 1) * (P + q') / 4 + ∑ i ∈ Icc 1 ((q' - 1) / 2), P * i / q'))
    (H4q : ∀ q' : ℕ, q' % 2 = 1 → q' < q → (q' : ZMod q) ^ ((q - 1) / 2)
      = (-1) ^ ((q' - 1) * (q + q') / 4 + ∑ i ∈ Icc 1 ((q' - 1) / 2), q * i / q')) :
    ∃ e₁ e₂ : ℕ, (q : ZMod P) ^ ((P - 1) / 2) = (-1) ^ e₁ ∧ (P : ZMod q) ^ ((q - 1) / 2) = (-1) ^ e₂ ∧
      (e₁ + e₂) % 2 = ((P - 1) / 2 * ((q - 1) / 2)) % 2 := by
  have hP2 : P ≠ 2 := by have := hq.two_le; omega
  have hqodd : q % 2 = 1 := by have := hq.eq_two_or_odd; omega
  have hR0 : 0 < P % q := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    rcases (Nat.dvd_prime hP).mp (Nat.dvd_of_mod_eq_zero h0) with h | h
    · exact hq.one_lt.ne' h
    · omega
  have hx := page_i_of_remainder_form hP hP2 hq.pos
    (remainder_form_of_formula_4 hP hP2 H4P hq.pos hqP)
  have hy := page_i_of_remainder_form hq hq2 hR0
    (remainder_form_of_formula_4 hq hq2 H4q hR0 (Nat.mod_lt P hq.pos))
  rw [ZMod.natCast_mod] at hy
  exact reciprocity_of_page_i hP hP2 hqodd hqP hR0 hx hy

/-! ## The law in the library's notation -/

/-- A number that is `1` or `−1`, and is `(−1)^e` modulo an odd prime, is `(−1)^e`. -/
theorem eq_neg_one_pow_of_cast {P : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) {x : ℤ} (hx : x = 1 ∨ x = -1)
    {e : ℕ} (h : (x : ZMod P) = (-1) ^ e) : x = (-1) ^ e := by
  have : Fact (2 < P) := ⟨by have := hP.two_le; omega⟩
  rcases Nat.even_or_odd e with he | he
  · rw [he.neg_one_pow] at h ⊢
    rcases hx with rfl | rfl
    · rfl
    · exfalso
      push_cast at h
      exact ZMod.neg_one_ne_one h
  · rw [he.neg_one_pow] at h ⊢
    rcases hx with rfl | rfl
    · exfalso
      push_cast at h
      exact ZMod.neg_one_ne_one h.symm
    · rfl

/-- **The last line of the notebook in the notation of the library:** for odd primes `q < P`, the
product of the Legendre symbols `(q/P)(P/q)` is `(−1)^{((P−1)/2)((q−1)/2)}`. This is the statement of
`legendreSym.quadratic_reciprocity` in Mathlib; it is proved here from `reciprocity`, not from the library's
theorem. -/
theorem reciprocity_legendre {P q : ℕ} [hP : Fact P.Prime] [hq : Fact q.Prime] (hq2 : q ≠ 2)
    (hqP : q < P) : legendreSym P q * legendreSym q P = (-1) ^ ((P - 1) / 2 * ((q - 1) / 2)) := by
  have hP2 : P ≠ 2 := by have := hq.out.two_le; omega
  have hPodd : P % 2 = 1 := by have := hP.out.eq_two_or_odd; omega
  have hqodd : q % 2 = 1 := by have := hq.out.eq_two_or_odd; omega
  obtain ⟨e₁, e₂, h1, h2, hpar⟩ := reciprocity hP.out hq.out hq2 hqP
  have hne1 : ((q : ℤ) : ZMod P) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => absurd (Nat.le_of_dvd hq.out.pos hd) (by omega)
  have hne2 : ((P : ℤ) : ZMod q) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    rcases (Nat.dvd_prime hP.out).mp hd with h | h
    · exact hq.out.one_lt.ne' h
    · omega
  have c1 : legendreSym P q = (-1) ^ e₁ := by
    apply eq_neg_one_pow_of_cast hP.out hP2 (legendreSym.eq_one_or_neg_one P hne1)
    rw [legendreSym.eq_pow, Int.cast_natCast, show P / 2 = (P - 1) / 2 by omega, h1]
  have c2 : legendreSym q P = (-1) ^ e₂ := by
    apply eq_neg_one_pow_of_cast hq.out hq2 (legendreSym.eq_one_or_neg_one q hne2)
    rw [legendreSym.eq_pow, Int.cast_natCast, show q / 2 = (q - 1) / 2 by omega, h2]
  rw [c1, c2, ← pow_add]
  exact pow_parity hpar

end Rediscovery.V3.Reciprocity5130
