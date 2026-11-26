import Mathlib
import Rediscovery.Volume2.L3431_QuadraticCharacter

/-!
# Volume 2, lines 4464–4473 and 4492–4505: prime factors of `1 + 5 + … + 5^{2n}`; a check of the corrected "Ultimate formula" at `q = 3`

Notebook: `diary/volume_2/raw_research_notebook.md`.

**Order of writing**:

1. lines 4488–4490 (`page108.jpg` right, top): the last two lines of the notebook's derivation of the
   remainder of `3^((P−1)/2)`. The derivation is on the pages written before. **Those three lines are
   formalized, following the notebook, in `L4001_QuadraticCharacter.lean`** (`three_pow_half_of_six_dvd_succ`,
   `three_pow_half`), by the agent for lines 4512–5388; they are not redone here. The page confirms that
   file's reading of line 4489: "∴ 3^((P−1)/2) R_P = (−1)^((P±1)/6) R_P where 6 = F(P ± 1)".
2. lines 4492–4505 (`page108.jpg` right) and lines 4464–4473 (`page108.jpg` left, top): "To prove if
   P = F((5^{2n+1} − 1)/4) then ᴾR₁₀ = ±1".

The first section below is **not** a formalization of lines 4488–4490. It checks that the corrected
"Ultimate formula" of line 3927 (`QuadChar.ultimate_formula_corrected`), put to `q = 3`, gives the same
values as the notebook's own result for 3. The formula as the notebook wrote it does not: for `P = 13` it
gives `−1`, and the notebook's line 4489 gives `(−1)^((13−1)/6) = +1`.

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `ᵃR_b` | remainder of `a` on division by `b`; `−1` stands for `b − 1` | `a % b`; `(a : ZMod b)` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `a ≠ m(5)`, `a = m(5)` | `a` is not / is a multiple of 5 | `¬ 5 ∣ a`, `5 ∣ a` |
| `P` | a prime number | `P` with `hP : P.Prime` |
-/

namespace Rediscovery.V2.FiveAndThree

open Rediscovery.V2.QuadChar

/-! ## A check: the corrected "Ultimate formula" (line 3927) at `q = 3` agrees with lines 4488–4490 -/

/-- The corrected "Ultimate formula" (line 3927) for `q = 3`: the exponent has the parity of
`(P − 1)/2 + 1 + S`. -/
theorem corrected_formula_three {P a : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (ha : (a * (P % 3)) % 3 = 1) :
    (3 : ZMod P) ^ ((P - 1) / 2) = (-1) ^ ((P - 1) / 2 + 1 + S a 3) := by
  have h := ultimate_formula_corrected hP (by norm_num : Nat.Prime 3) hP2 (by norm_num) ha
  have e1 : (3 - 1) * (P - 1) / 4 = (P - 1) / 2 := by omega
  have e2 : (3 - 1) * (3 + 1) / 8 = 1 := by norm_num
  have h3 : ((3 : ℕ) : ZMod P) = 3 := by norm_cast
  rw [e1, e2, h3] at h
  exact h

/-- **Check against notebook line 4488** ("or 3^((P−1)/2) R_P = (−1)^((P+1)/2)", the case `6 = F(P + 1)`).
The corrected formula of line 3927 with `q = 3`, `a = 2`, `S = 2` gives the same value. The notebook's own
derivation of this line is in `L4001_QuadraticCharacter.lean` (`three_pow_half_of_six_dvd_succ`).
-/
theorem corrected_formula_at_three_of_dvd_succ {P : ℕ} (hP : P.Prime) (h : 6 ∣ P + 1) :
    (3 : ZMod P) ^ ((P - 1) / 2) = (-1) ^ ((P + 1) / 2) := by
  obtain ⟨c, hc⟩ := h
  have hP2 : P ≠ 2 := by omega
  have hS : S 2 3 = 2 := by decide
  rw [corrected_formula_three hP hP2 (a := 2) (by omega), hS]
  apply neg_one_pow_of_mod_two_eq
  omega

/-- The companion case `6 = F(P − 1)`: the corrected formula with `q = 3`, `a = 1`, `S = 1` gives
`3^((P−1)/2) R_P = (−1)^((P−1)/2)`, the notebook's line 4554 (`three_pow_half_of_six_dvd_pred` in
`L4001_QuadraticCharacter.lean`). -/
theorem corrected_formula_at_three_of_dvd_pred {P : ℕ} (hP : P.Prime) (h : 6 ∣ P - 1) :
    (3 : ZMod P) ^ ((P - 1) / 2) = (-1) ^ ((P - 1) / 2) := by
  obtain ⟨c, hc⟩ := h
  have hP2 : P ≠ 2 := fun h2 => by
    subst h2
    omega
  have hP1 : 1 ≤ P := hP.one_lt.le
  have hS : S 1 3 = 1 := by decide
  rw [corrected_formula_three hP hP2 (a := 1) (by omega), hS]
  apply neg_one_pow_of_mod_two_eq
  omega

/-- **Check against notebook lines 4489–4490** ("∴ 3^((P−1)/2) R_P = (−1)^((P±1)/6) R_P where
6 = F(P ± 1)", read from `page108.jpg`). The corrected formula of line 3927 at `q = 3` gives exactly this:
`(−1)^((P−1)/6)` if 6 divides `P − 1` and `(−1)^((P+1)/6)` if 6 divides `P + 1`. So the correction agrees
with the result the notebook had derived for 3 on the pages written before; the formula as written does not
(`P = 13`).

The notebook's own derivation of the line is formalized in `L4001_QuadraticCharacter.lean` (`three_pow_half`). -/
theorem corrected_formula_at_three {P : ℕ} (hP : P.Prime) :
    (6 ∣ P - 1 → (3 : ZMod P) ^ ((P - 1) / 2) = (-1) ^ ((P - 1) / 6))
      ∧ (6 ∣ P + 1 → (3 : ZMod P) ^ ((P - 1) / 2) = (-1) ^ ((P + 1) / 6)) := by
  constructor
  · intro h
    rw [corrected_formula_at_three_of_dvd_pred hP h]
    apply neg_one_pow_of_mod_two_eq
    obtain ⟨c, hc⟩ := h
    omega
  · intro h
    rw [corrected_formula_at_three_of_dvd_succ hP h]
    apply neg_one_pow_of_mod_two_eq
    obtain ⟨c, hc⟩ := h
    omega

/-! ## Prime factors of `(5^{2n+1} − 1)/4` (page 108 right and left) -/

/-- **Notebook lines 4495–4499 (page 108 right).** "(5^{2n+1} − 1)/4 = 1 + 5 + 5² + … + 5^{2n} =
1 + 5(1 + 5 + … + 5^{2n−1}) = 1 + 5(1 + 5)((5^{2n} − 1)/(5² − 1)) = 1 + 30((5^{2n} − 1)/24) = 1 + 30k".

*Faithfulness: FAITHFUL (the same regrouping, as one computation).* -/
theorem sum_form (n : ℕ) : (5 ^ (2 * n + 1) - 1) / 4 = 1 + 30 * ((5 ^ (2 * n) - 1) / 24) := by
  have hdvd : 24 ∣ 5 ^ (2 * n) - 1 := by
    have h := Nat.sub_one_dvd_pow_sub_one 25 n
    rwa [show (25 : ℕ) ^ n = 5 ^ (2 * n) by rw [pow_mul]; norm_num] at h
  obtain ⟨k, hk⟩ := hdvd
  have hpos : 1 ≤ 5 ^ (2 * n) := Nat.one_le_pow _ _ (by norm_num)
  have h5 : 5 ^ (2 * n) = 24 * k + 1 := by omega
  rw [pow_succ, h5]
  omega

/-- **Notebook lines 4492–4493 (page 108 right), the statement.** "To prove if P = F((5^{2n+1} − 1)/4) then
ᴾR₁₀ = ±1 i.e. P = 10k ± 1": every prime factor of `1 + 5 + 5² + … + 5^{2n}` ends in 1 or 9.

The statement is true. **The notebook's proof is not valid** (see `expansion_as_written_false`): it rests
on a wrong multiplication, and no argument of that kind can work, since being of the form `30k + 1` does
not prevent factors ending in 3 or 7 (`91 = 7 × 13`). What makes it true is that `5 · (5ⁿ)²` leaves
remainder 1, so 5 is a square modulo `P`; then the notebook's own result of line 3907
(`QuadChar.five_character`, itself from the unproved "Ultimate formula") gives `ᴾR₁₀ = ±1`.

*Faithfulness: GAP FILLED. Statement as in the notebook; the proof is not the notebook's. It uses
`5^((P−1)/2) R_P = 1 ⇔ ᴾR₁₀ = ±1` (line 3907) and Euler's criterion (library).* -/
theorem prime_factor_ends_in_one_or_nine {P n : ℕ} (hP : P.Prime) (h : P ∣ (5 ^ (2 * n + 1) - 1) / 4) :
    P % 10 = 1 ∨ P % 10 = 9 := by
  have := Fact.mk hP
  have hpos : 1 ≤ 5 ^ (2 * n + 1) := Nat.one_le_pow _ _ (by norm_num)
  rw [sum_form] at h
  -- the number is 1 + 30k: odd and not a multiple of 5
  have hP2 : P ≠ 2 := by
    rintro rfl
    omega
  have hP5 : P ≠ 5 := by
    rintro rfl
    omega
  -- P divides 5^{2n+1} − 1
  have hdvd : P ∣ 5 ^ (2 * n + 1) - 1 := by
    have h4 : (5 ^ (2 * n + 1) - 1) / 4 ∣ 5 ^ (2 * n + 1) - 1 := Nat.div_dvd_of_dvd (by
      have h1 := sum_form n
      have h24 : 24 ∣ 5 ^ (2 * n) - 1 := by
        have h := Nat.sub_one_dvd_pow_sub_one 25 n
        rwa [show (25 : ℕ) ^ n = 5 ^ (2 * n) by rw [pow_mul]; norm_num] at h
      obtain ⟨k, hk⟩ := h24
      have h1' : 1 ≤ 5 ^ (2 * n) := Nat.one_le_pow _ _ (by norm_num)
      exact ⟨30 * k + 1, by rw [pow_succ]; omega⟩)
    exact dvd_trans (by rw [sum_form]; exact h) h4
  -- so 5 · (5ⁿ)² leaves remainder 1
  have hone : (5 : ZMod P) ^ (2 * n + 1) = 1 := by
    have h1 : ((5 ^ (2 * n + 1) - 1 : ℕ) : ZMod P) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub hpos] at h1
    push_cast at h1
    linear_combination h1
  have h5ne : (5 : ZMod P) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hone
    exact zero_ne_one hone
  have hx : (5 : ZMod P) ^ n ≠ 0 := pow_ne_zero _ h5ne
  -- 5 is a square modulo P
  have hsq : IsSquare (5 : ZMod P) := by
    refine ⟨((5 : ZMod P) ^ n)⁻¹, ?_⟩
    have h2 : (5 : ZMod P) * ((5 : ZMod P) ^ n * (5 : ZMod P) ^ n) = 1 := by
      rw [← hone]
      ring
    rw [← mul_inv]
    exact eq_inv_of_mul_eq_one_left h2
  have heul := (ZMod.euler_criterion P h5ne).mp hsq
  have hhalf : (P - 1) / 2 = P / 2 := by
    have := Nat.odd_iff.mp (hP.odd_of_ne_two hP2)
    omega
  rw [← hhalf] at heul
  exact (five_character hP hP2 hP5).mp heul

/-- **Notebook lines 4500–4505 (page 108 right).** "Let's assume P = F(1 + 30k) and P ≠ 10k₁ ± 1. ∵ P ≠
10k₁ + 5 ∴ P = 10k₁ + 3 or P = 10k₂ + 7 ∴ (1 + 30k)/(10k₁ + 3) = 10k₂ + 7": if a number ending in 3 divides
a number ending in 1, the quotient ends in 7.

*Faithfulness: FAITHFUL, DETAIL ADDED (the last digits).* -/
theorem cofactor_ends_in_seven {k k₁ Q : ℕ} (h : (10 * k₁ + 3) * Q = 30 * k + 1) : Q % 10 = 7 := by
  have h1 : ((10 * k₁ + 3) * Q) % 10 = 1 := by rw [h]; omega
  rw [Nat.mul_mod, show (10 * k₁ + 3) % 10 = 3 by omega] at h1
  have hQ : Q % 10 < 10 := Nat.mod_lt _ (by norm_num)
  interval_cases hq : Q % 10 <;> simp_all

/-- **Notebook line 4464 (page 108 left), the slip.** "100 k₁k₂ + 100(k₁ + k₂) + 21 = 30k + 1" is written
for `(10k₁ + 3)(10k₂ + 7)`. That product is `100 k₁k₂ + 70 k₁ + 30 k₂ + 21`; the two differ whenever
`7k₁ + 3k₂ ≠ 10(k₁ + k₂)`, for example `13 × 7 = 91`, not `121`. -/
theorem expansion_as_written_false :
    (10 * 1 + 3) * (10 * 0 + 7) ≠ 100 * 1 * 0 + 100 * (1 + 0) + 21 := by
  decide

/-- The correct product. -/
theorem expansion_corrected (k₁ k₂ : ℕ) :
    (10 * k₁ + 3) * (10 * k₂ + 7) = 100 * k₁ * k₂ + 70 * k₁ + 30 * k₂ + 21 := by
  ring

/-- **Notebook lines 4468–4472 (page 108 left).** "⇒ 10(k₁k₂ + k₁ + k₂) + 2 = 3k = 3((5^{2n} − 1)/24) or,
80(k₁k₂ + k₁ + k₂) + 16 = 5^{2n} − 1 or, 80(k₁k₂ + k₁ + k₂) + 17 = 5^{2n} which is not possible since
17 ≠ m(5) but 80 = m(5)". The last inference is right: `80m + 17` is never a power of 5.

*Faithfulness: FAITHFUL (this step; the equation it is applied to comes from the wrong product).* -/
theorem eighty_m_plus_seventeen (m n : ℕ) (hn : 0 < n) : 80 * m + 17 ≠ 5 ^ (2 * n) := by
  intro h
  have h5 : 5 ∣ 5 ^ (2 * n) := dvd_pow_self 5 (by omega)
  rw [← h] at h5
  omega

/-- **With the correct product the argument gives no contradiction.** The equation becomes
`80 k₁k₂ + 56 k₁ + 24 k₂ + 17 = 5^{2n}`, and divisibility by 5 only asks `k₁ − k₂ + 2` to be a multiple of
5: for instance `k₁ = 0`, `k₂ = 2` gives `65`. And a number `30k + 1` can perfectly well have a factor
ending in 3 or 7: `91 = 30·3 + 1 = 7 × 13`. So the conclusion cannot follow from last digits and
divisibility by 5 alone. -/
theorem corrected_argument_gives_nothing :
    5 ∣ 80 * 0 * 2 + 56 * 0 + 24 * 2 + 17 ∧ (91 = 30 * 3 + 1 ∧ 91 = 7 * 13) := by
  decide

end Rediscovery.V2.FiveAndThree
