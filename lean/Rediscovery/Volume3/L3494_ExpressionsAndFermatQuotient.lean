import Mathlib
import Rediscovery.Volume1.Ch2_Sec1_Theorem1

/-!
# Volume 3, lines 3951–4013: "Chapter-4 contd." (expressions `P₁^e₁ … Pₙ^eₙ` modulo `P`); the quotient `q(a) = (a^(P−1) − 1)/P`

Notebook: `diary/volume_3/advanced_mathematics.md` lines 3951–4013.

Three short passages.

1. **"Chapter-4 contd."** (lines 3951–3995). The heading on the page does read "Chapter-4"; Chapter 4 of this
   volume is "Puzzles" (line 1388), which this does not continue. In content it goes with the "expressions of
   degree n" of lines 3379–3442 and the remainders of powers. It counts the exponent lists of an expression
   `E = P₁^e₁ P₂^e₂ … Pₙ^eₙ` (the `P_m` the primes below a prime `P`, the `e_m` integers) "in E (mod P)", and
   the number of them with `E < 1`.
2. **The quotient** `q(a) = (a^(P−1) − 1)/P` (lines 3997–4006): `q(ab) ≡ q(a) + q(b) (mod P)`. This is the
   **Fermat quotient** and its logarithmic law (Eisenstein 1850). The notebook's proof is complete.
3. **"Analogy of (m^(P−1) − 1)/P and log_e m"** (lines 4010–4013), which uses the "derivative modulo `P`" of
   Chapter 10 (lines 3625–3662, another file).

| Notebook | Meaning | Lean |
|---|---|---|
| `E = P₁^e₁ … Pₙ^eₙ` | an expression of the first degree: a product of powers of the primes below `P` with integer exponents | `E p e`, a rational number |
| `n_m = ^{P_m}N_P` | the n-function of `P_m` with respect to `P` (Volume 1): the least `n > 0` with `P_m^n ≡ 1` | `n m`; `orderOf` in `ZMod P` |
| `n(E)` | "total possible combinations of E" | `(box n).card` |
| `n′(E)` | the number of them with `E < 1` | `((box n).filter fun e => E p e < 1).card` |
| `q(a)` | `(a^(P−1) − 1)/P` | `q P a` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
-/

namespace Rediscovery.V3.Expr3494

open Finset

/-! ## "Chapter-4 contd.": counting the exponents (lines 3951–3984) -/

/-- **Notebook lines 3955–3957.** "Let E be an expression of the form P₁^e₁ P₂^e₂ … Pₙ^eₙ where P₁, … Pₙ are
all the prime nos. < P another prime no. and e₁, … eₙ ∈ Z": the value of the expression, as a rational
number. -/
def E {k : ℕ} (p : Fin k → ℕ) (e : Fin k → ℤ) : ℚ := ∏ m, (p m : ℚ) ^ e m

/-- **Notebook lines 3958–3964.** "e₁ … eₙ can each take (2n₁−1)(2n₂−1)…(2n_k−1) values … for e.g. if n_m = 3,
e_m can take values −2, −1, 0, 1, 2, i.e. 5 = 2·3 − 1 values": the exponent lists with `−n_m < e_m < n_m`. -/
def box {k : ℕ} (n : Fin k → ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun m => Ioo (-(n m : ℤ)) (n m)

/-- **Notebook lines 3965–3967 (`page89.jpg`).** "Thus total possible combinations of E = n(E) =
(2n₁−1)·(2n₂−1)…(2n_n−1) = Π_{m=1}^{n} (2n_m − 1)."

*Faithfulness: FAITHFUL (a count of exponent lists).* -/
theorem card_box {k : ℕ} (n : Fin k → ℕ) : (box n).card = ∏ m, (2 * n m - 1) := by
  unfold box
  rw [Fintype.card_piFinset]
  refine prod_congr rfl fun m _ => ?_
  rw [Int.card_Ioo]
  omega

/-- **Notebook lines 3964–3965 (`page89.jpg`).** "All other values give repeated values of E (mod P)": every
integer power of a number modulo `P` equals one with exponent between 0 and its n-function (its order),
so exponents outside `−n_m < e_m < n_m` give nothing new modulo `P`.

*Faithfulness: FAITHFUL, DETAIL ADDED (in the integers modulo `P`, where the reciprocals exist).* -/
theorem other_values_repeat {P : ℕ} [Fact P.Prime] (x : (ZMod P)ˣ) (e : ℤ) :
    ∃ e' : ℤ, 0 ≤ e' ∧ e' < orderOf x ∧ x ^ e = x ^ e' := by
  have hpos : (0 : ℤ) < orderOf x := by exact_mod_cast orderOf_pos x
  exact ⟨e % orderOf x, Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos, (zpow_mod_orderOf x e).symm⟩

/-- **Notebook line 3975, "n(E) is the all possible values of p and q so that E (mod P) is unique": not so.**
Inside the range `−n_m < e_m < n_m` the values modulo `P` already repeat: `e` and `e − n_m` give the same.
For `P = 7`, `P₁ = 2`, `n₁ = 3`: `2¹ ≡ 2⁻²`, because `2¹·2² = 8 ≡ 1`. So the exponent `e₁` gives 3 different
values modulo 7, not `2·3 − 1 = 5`; and `n(E)` can exceed the number `P − 1` of possible values (for `P = 7`:
the n-functions of 2, 3, 5 are 3, 6, 6 and `n(E) = 5·11·11 = 605`).

*Faithfulness: not a statement of the notebook; a check of line 3975.* -/
theorem values_not_unique :
    (2 : ZMod 7) ^ 1 * 2 ^ 2 = 1 ∧ (2 : ZMod 7) ^ 3 = 1 ∧ (3 : ZMod 7) ^ 6 = 1 ∧ (5 : ZMod 7) ^ 6 = 1
      ∧ (2 * 3 - 1) * (2 * 6 - 1) * (2 * 6 - 1) = 605 := by
  decide

/-- `E` of the opposite exponents is the reciprocal. -/
theorem E_neg {k : ℕ} (p : Fin k → ℕ) (e : Fin k → ℤ) : E p (-e) = (E p e)⁻¹ := by
  unfold E
  rw [← prod_inv_distrib]
  exact prod_congr rfl fun m _ => by rw [Pi.neg_apply, zpow_neg]

theorem E_pos {k : ℕ} {p : Fin k → ℕ} (hp : ∀ m, 0 < p m) (e : Fin k → ℤ) : 0 < E p e := by
  unfold E
  exact prod_pos fun m _ => zpow_pos (by exact_mod_cast hp m) _

theorem neg_mem_box {k : ℕ} (n : Fin k → ℕ) {e : Fin k → ℤ} (he : e ∈ box n) : -e ∈ box n := by
  unfold box at he ⊢
  rw [Fintype.mem_piFinset] at he ⊢
  intro m
  have := mem_Ioo.mp (he m)
  rw [Pi.neg_apply, mem_Ioo]
  omega

/-- **Notebook line 3984 (`page89.jpg`).** "But if p₁/q₁ is one possibility, q₁/p₁ is also a
possibility … Also, if p₁ > q₁, q₁ < p₁ or q₁/p₁ < 1": turning every exponent round pairs the expressions
below 1 with the expressions above 1, so there are as many of the one as of the other.

*Faithfulness: FAITHFUL.* -/
theorem card_lt_one_eq_card_gt_one {k : ℕ} {p : Fin k → ℕ} (hp : ∀ m, 0 < p m) (n : Fin k → ℕ) :
    ((box n).filter fun e => E p e < 1).card = ((box n).filter fun e => 1 < E p e).card := by
  refine card_nbij' (fun e => -e) (fun e => -e) ?_ ?_ ?_ ?_
  · intro e he
    rw [mem_coe, mem_filter] at he ⊢
    exact ⟨neg_mem_box n he.1, by rw [E_neg, one_lt_inv₀ (E_pos hp e)]; exact he.2⟩
  · intro e he
    rw [mem_coe, mem_filter] at he ⊢
    refine ⟨neg_mem_box n he.1, ?_⟩
    rw [E_neg]
    exact inv_lt_one_of_one_lt₀ he.2
  · intro e _
    exact neg_neg e
  · intro e _
    exact neg_neg e

/-- **Notebook lines 3970–3971 and the last lines of `page89.jpg` left, CORRECTED.** "From all these values,
no. of values where E < 1, n′(E) = n(E)/2 = ½·Π(2n_m − 1) … Thus total possibilities so that E < 1 is n(E)/2."

`n(E)` is a product of odd numbers, so it is odd and `n(E)/2` is not a whole number. The pairing leaves out
the expressions equal to 1 (all exponents 0 is one): twice the number with `E < 1`, plus the number with
`E = 1`, is `n(E)`. So `n′(E) ≤ (n(E) − 1)/2`, with equality when `E = 1` only for all exponents 0 (true for
distinct primes, by unique factorization; that last step is not formalized).

*Faithfulness: CORRECTED.* -/
theorem two_mul_card_lt_one {k : ℕ} {p : Fin k → ℕ} (hp : ∀ m, 0 < p m) (n : Fin k → ℕ) :
    2 * ((box n).filter fun e => E p e < 1).card + ((box n).filter fun e => E p e = 1).card
      = (box n).card := by
  have h3 : ∀ e ∈ box n, (if E p e < 1 then 1 else 0) + (if 1 < E p e then 1 else 0)
      + (if E p e = 1 then 1 else 0) = (1 : ℕ) := by
    intro e _
    rcases lt_trichotomy (E p e) 1 with h | h | h
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), ite_eq_right h.ne]
    · rw [ite_eq_right (by rw [h]; exact lt_irrefl 1), ite_eq_right (by rw [h]; exact lt_irrefl 1), ite_eq_left h]
    · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h, ite_eq_right h.ne']
  have hsum := sum_congr rfl h3
  rw [sum_add_distrib, sum_add_distrib, ← card_filter, ← card_filter, ← card_filter, sum_const, smul_eq_mul,
    mul_one, ← card_lt_one_eq_card_gt_one hp n] at hsum
  omega

/-- `n(E)` is odd (when every `n_m ≥ 1`), so it has no half. -/
theorem card_box_odd {k : ℕ} {n : Fin k → ℕ} (hn : ∀ m, 1 ≤ n m) : Odd (box n).card := by
  rw [card_box]
  refine Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one fun m _ => ?_
  exact ⟨n m - 1, by have := hn m; omega⟩

/-- All exponents 0 gives `E = 1`, and lies in the range when every `n_m ≥ 1`. -/
theorem zero_mem_eq_one {k : ℕ} (p : Fin k → ℕ) {n : Fin k → ℕ} (hn : ∀ m, 1 ≤ n m) :
    (0 : Fin k → ℤ) ∈ (box n).filter fun e => E p e = 1 := by
  rw [mem_filter]
  refine ⟨?_, by simp [E]⟩
  unfold box
  rw [Fintype.mem_piFinset]
  intro m
  have := hn m
  rw [Pi.zero_apply, mem_Ioo]
  omega

/-- **Notebook line 3975 (`page89.jpg`), "since p₁ ≢ q₁ (mod P), p₁/q₁ ≢ q₁/p₁ (mod P)": not always.**
`p₁/q₁ ≡ q₁/p₁` exactly when `p₁² ≡ q₁²`, which also happens for `p₁ ≡ −q₁`: modulo 5, `2 ≢ 3` and
`2² = 4 ≡ 9 = 3²`, so `2/3 ≡ 3/2`.

*Faithfulness: not a statement of the notebook; a counterexample to its step.* -/
theorem reciprocal_may_coincide : (2 : ZMod 5) ≠ 3 ∧ (2 : ZMod 5) ^ 2 = 3 ^ 2 := by
  decide

/-! ## The quotient `q(a) = (a^(P−1) − 1)/P` (lines 3997–4006, `page89.jpg` right) -/

/-- **Notebook line 3997.** "If q(a) ≡ (a^(P−1) − 1)/P (mod P)": the Fermat quotient of `a` to the prime `P`.
A whole number when `P` is not a factor of `a` (Fermat's little theorem, Theorem 1 of Volume 1). -/
def q (P a : ℕ) : ℕ := (a ^ (P - 1) - 1) / P

/-- `a^(P−1) = P·q(a) + 1`, by Theorem 1 of Volume 1. -/
theorem pow_eq {P a : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) : a ^ (P - 1) = P * q P a + 1 := by
  have h := Nat.mul_div_cancel' (Rediscovery.V1.Ch2.theorem_1 hP ha)
  have hpos : 1 ≤ a ^ (P - 1) :=
    Nat.one_le_pow _ _ (Nat.pos_of_ne_zero fun h0 => ha (h0 ▸ dvd_zero P))
  unfold q
  omega

/-- **Notebook lines 3999–4003 (`page89.jpg`).** "Now q(a) ≡ (a^(P−1) − 1)/P and q(b) ≡ (b^(P−1) − 1)/P
∴ q(a)q(b)·P ≡ (a^(P−1) − 1)(b^(P−1) − 1)/P ≡ ((ab)^(P−1) − 1)/P − (a^(P−1) − 1)/P − (b^(P−1) − 1)/P ≡
q(ab) − q(a) − q(b)": the exact relation, before reducing modulo `P`.

*Faithfulness: FAITHFUL.* -/
theorem q_mul_exact {P a b : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) (hb : ¬ P ∣ b) :
    q P (a * b) = P * q P a * q P b + q P a + q P b := by
  have hA := pow_eq hP ha
  have hB := pow_eq hP hb
  have hAB : (a * b) ^ (P - 1) - 1 = P * (P * q P a * q P b + q P a + q P b) := by
    rw [mul_pow, hA, hB]
    have : (P * q P a + 1) * (P * q P b + 1) = P * (P * q P a * q P b + q P a + q P b) + 1 := by ring
    rw [this, Nat.add_sub_cancel]
  show ((a * b) ^ (P - 1) - 1) / P = _
  rw [hAB, Nat.mul_div_cancel_left _ hP.pos]

/-- **Notebook lines 3997–4006 (`page89.jpg`):** "★ If q(a) ≡ (a^(P−1) − 1)/P (mod P) then
q(ab) ≡ q(a) + q(b). Proof: … But LHS ≡ 0 ∴ q(ab) ≡ q(a) + q(b). Hence proved."

The logarithmic law of the **Fermat quotient** (Eisenstein 1850). The notebook does not state that `P` must
not be a factor of `a` or `b` (it is needed for `q` to be a whole number).

*Faithfulness: FAITHFUL, DETAIL ADDED (the conditions on `a` and `b`).* -/
theorem q_mul {P a b : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) (hb : ¬ P ∣ b) :
    q P (a * b) ≡ q P a + q P b [MOD P] := by
  rw [q_mul_exact hP ha hb]
  have h0 : P * q P a * q P b ≡ 0 [MOD P] := by
    rw [Nat.modEq_zero_iff_dvd, mul_assoc]
    exact dvd_mul_right P _
  simpa [add_assoc] using h0.add_right (q P a + q P b)

/-- An example, `P = 7`: `q(2) = 9`, `q(3) = 104`, `q(6) = 6665`, and `6665 ≡ 9 + 104 = 113 ≡ 1 (mod 7)`.
(A check; the notebook gives none.) -/
theorem q_example : q 7 2 = 9 ∧ q 7 3 = 104 ∧ q 7 6 = 6665 ∧ 6665 % 7 = (9 + 104) % 7 := by
  decide

/-! ## "Analogy of (m^(P−1) − 1)/P and log_e m" (lines 4010–4013, `page90.jpg` left) -/

/-- **Notebook line 4012.** "1) q(mn) = q(m) + q(n)", beside `log(mn) = log m + log n`.

*Faithfulness: FAITHFUL (the result above; modulo `P`).* -/
theorem analogy_1 {P m n : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (hn : ¬ P ∣ n) :
    q P (m * n) ≡ q P m + q P n [MOD P] ∧
      ∀ x y : ℝ, 0 < x → 0 < y → Real.log (x * y) = Real.log x + Real.log y :=
  ⟨q_mul hP hm hn, fun _ _ hx hy => Real.log_mul hx.ne' hy.ne'⟩

/-- **Notebook line 4013, second half.** "[d/dn (mⁿ)]_{(mod P)} = mⁿ·q(m)": with the "leading derivative
modulo `P`" of Chapter 10 (line 3660: for `f(x) = m^x`, the quotient `(m^(x+P−1) − m^x)/P`), the derivative
of `mⁿ` is `mⁿ·q(m)`. An exact identity.

*Faithfulness: FAITHFUL (the identity; the definition of the derivative modulo `P` is Chapter 10's).* -/
theorem analogy_2 {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (n : ℕ) :
    m ^ (n + (P - 1)) - m ^ n = P * (m ^ n * q P m) := by
  rw [pow_add, pow_eq hP hm]
  have : m ^ n * (P * q P m + 1) = P * (m ^ n * q P m) + m ^ n := by ring
  rw [this, Nat.add_sub_cancel]

/-- **Notebook line 4013, first half.** "d/dn (mⁿ) = mⁿ·log_e m".

*Faithfulness: STATEMENT ONLY (quoted as known; library).* -/
theorem analogy_2_real {m : ℝ} (hm : 0 < m) (x : ℝ) :
    HasDerivAt (fun n : ℝ => m ^ n) (m ^ x * Real.log m) x :=
  (Real.hasStrictDerivAt_const_rpow hm x).hasDerivAt

end Rediscovery.V3.Expr3494
