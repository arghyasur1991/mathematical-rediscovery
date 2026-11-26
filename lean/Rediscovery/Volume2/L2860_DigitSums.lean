import Mathlib
import Rediscovery.Volume2.L2794_PrimeBase

/-!
# Volume 2, lines 3268–3508: "Properties regarding `S_P`". The sum of the digits in base `P`, the repeated sum `ˣA_P`, and their link with `ᴾE_{⌊x}`

Notebook: `diary/volume_2/raw_research_notebook.md` lines 3268–3508 (photographs `page82.jpg` (heading only)
to `page87.jpg`; printed dates 31 August – 12 September of the year-2000 planner).

Three things changed in what the notebook is credited with:
- **Note 2 of line 3300 is crossed out on the page.** It comes back on the next page (lines 3311–3312) with the
  condition on the constant added; `note_2` is that note for `n = 1`.
- **Line 3377 reads "As such `⁰A_P = P − 1` ∵ `P − 1 = F(0)`"**. The notebook fixes the value at 0, which its
  definition leaves out. `A` below is the repeated digit sum (0 at 0); `A0` is the notebook's function with
  that value, and Prop 1 holds for it without exception (`prop_1_with_convention`).
- **One line of the proof of the Corr. (line 3329) has `≤` where `≥` is true**; see `corr`.

`S_P` was introduced at line 3210 (`L2794_PrimeBase.lean`): the sum of the digits of `x` in base `P`, with
`S_P = x − (P − 1)(ˣQ_P + ˣQ_{P²} + …)`. Here the notebook repeats the operation until a single digit is left
(`ˣA_P`; in base 10 this is the *digital root*), shows that `ˣA_P` is the remainder of `x` on division by `P − 1`
(with `P − 1` in place of 0: "casting out nines" in base `P`), follows the carries when `q(P − 1)` is added to
`x`, and returns to `ᴾE_{⌊x}`.

| Notebook | Meaning | Lean |
|---|---|---|
| `ˣS_P` | sum of the digits of `x` in base `P` | `S P x` (from `PrimeBase`) |
| `ˣ_nS_P` | "the no. of times `S_P` is carried out on x" is `n` | `Sn P n x` |
| `ˣA_P` | "the absolute relative value": the value at which `ˣ_nS_P` stops, "in the range 1 and P − 1" | `A P x` |
| `ˣQ_b`, `ˣR_b` | quotient, remainder | `x / b`, `x % b` |
| `ᴾE_{⌊x}` | exponent of `P` in `x!` | `multiplicity P x !` |
| `k, k′, k″, …` | the carries (lines 3404–3418) | `k`; `k′ + k″ + …` is `carrySum P m c` |
| `a` | `ˣA_P` (line 3444 on) | `A P x` |

The base `P` is any number `≥ 2` unless a result uses `ᴾE`, where `P` is prime.
-/

open scoped Nat
open Finset

namespace Rediscovery.V2.DigitSums

open Rediscovery.V2.PrimeBase (S S_div_add_mod S_mul_add S_formula E_factorial law_2)

/-! ## `ˣ_nS_P` and `ˣA_P` (lines 3270–3272) -/

/-- **Notebook line 3271.** "Lets denote the no. of times `S_P` is carried out on x by n, and the resulting `S_P`
by `ˣ_nS_P`. `ˣ_nS_P` can be called the relative value of x to P of n-th order." -/
def Sn (P n x : ℕ) : ℕ := (S P)^[n] x

theorem S_le (P x : ℕ) : S P x ≤ x := Nat.digit_sum_le P x

/-- **Notebook line 3272.** "`ˣS_P` when `x < P` is `x`." -/
theorem S_of_lt {P x : ℕ} (hP : 1 < P) (hx : x < P) : S P x = x := by
  have h := S_mul_add hP 0 hx
  simpa [S] using h

/-- **Notebook line 3272.** "`ˣ_nS_P` decreases with increase in n": as long as the number has more than one
digit, the sum of its digits is smaller. -/
theorem S_lt {P x : ℕ} (hP : 1 < P) (hx : P ≤ x) : S P x < x := by
  rw [S_div_add_mod hP]
  have h1 := S_le P (x / P)
  have h2 := Nat.div_add_mod x P
  have h3 : 1 ≤ x / P := (Nat.one_le_div_iff (by omega)).mpr hx
  have h4 : 2 * (x / P) ≤ P * (x / P) := Nat.mul_le_mul_right _ hP
  omega

/-- The sum of the digits of a positive number is positive. -/
theorem S_pos {P : ℕ} (hP : 1 < P) : ∀ x : ℕ, 0 < x → 0 < S P x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rw [S_div_add_mod hP]
    by_cases h0 : x % P = 0
    · have h2 := Nat.div_add_mod x P
      have hdiv : 0 < x / P := by
        rcases Nat.eq_zero_or_pos (x / P) with h | h
        · rw [h, mul_zero] at h2
          omega
        · exact h
      have := ih (x / P) (Nat.div_lt_self hx hP) hdiv
      omega
    · omega

/-- **The notebook's `ˣA_P`** (line 3272): "after a certain n, `ˣ_nS_P` will be less than P. Obviously with
subsequent increase of n, `ˣ_nS_P` will be the same … We shall call this value the absolute relative value of P
or in brief `ˣA_P`." Defined by carrying out `S_P` until the result is below `P`. In base 10 this is the
digital root. -/
def A (P x : ℕ) : ℕ := if _h : 1 < P ∧ P ≤ x then A P (S P x) else x
termination_by x
decreasing_by exact S_lt _h.1 _h.2

theorem A_of_lt {P x : ℕ} (hx : x < P) : A P x = x := by
  rw [A]
  simp [not_le.mpr hx]

theorem A_of_ge {P x : ℕ} (hP : 1 < P) (hx : P ≤ x) : A P x = A P (S P x) := by
  rw [A]
  simp [hP, hx]

/-- `ˣA_P` does not change when `S_P` is carried out once more. -/
theorem A_S {P : ℕ} (hP : 1 < P) (x : ℕ) : A P (S P x) = A P x := by
  rcases lt_or_ge x P with hx | hx
  · rw [S_of_lt hP hx]
  · rw [A_of_ge hP hx]

/-- **Notebook line 3272.** "the minimum value of `ˣ_nS_P` … is in the range 1 and P − 1": the upper end. -/
theorem A_lt {P : ℕ} (hP : 1 < P) : ∀ x : ℕ, A P x < P := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases lt_or_ge x P with hx | hx
    · rw [A_of_lt hx]
      exact hx
    · rw [A_of_ge hP hx]
      exact ih _ (S_lt hP hx)

/-- The lower end of the range: `1 ≤ ˣA_P` for `x ≥ 1`. -/
theorem A_pos {P : ℕ} (hP : 1 < P) : ∀ x : ℕ, 0 < x → 0 < A P x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro h0
    rcases lt_or_ge x P with hx | hx
    · rw [A_of_lt hx]
      exact h0
    · rw [A_of_ge hP hx]
      exact ih _ (S_lt hP hx) (S_pos hP x h0)

theorem A_le {P : ℕ} (hP : 1 < P) : ∀ x : ℕ, A P x ≤ x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases lt_or_ge x P with hx | hx
    · rw [A_of_lt hx]
    · rw [A_of_ge hP hx]
      exact le_trans (ih _ (S_lt hP hx)) (S_le P x)

/-- **Notebook line 3272, in the notebook's own terms:** from some `n` on, `ˣ_nS_P` is the same, and that value
is `ˣA_P`.

*Faithfulness:* `FAITHFUL, DETAIL ADDED` (the descent is an induction). -/
theorem exists_Sn_eq_A {P : ℕ} (hP : 1 < P) : ∀ x : ℕ, ∃ n, ∀ m, n ≤ m → Sn P m x = A P x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases lt_or_ge x P with hx | hx
    · refine ⟨0, fun m _ => ?_⟩
      rw [A_of_lt hx]
      exact Function.iterate_fixed (S_of_lt hP hx) m
    · obtain ⟨n, hn⟩ := ih _ (S_lt hP hx)
      refine ⟨n + 1, fun m hm => ?_⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [A_of_ge hP hx, ← hn m' (by omega)]
      exact Function.iterate_succ_apply (S P) m' x

/-! ## `ˣS_P` and `ˣA_P` leave the remainder of `x` on division by `P − 1` -/

/-- **Notebook line 3212, read as a statement about `P − 1`:** "`S_P = x − E_{⌊x}(P − 1)`", so `x − ˣS_P` is a
multiple of `P − 1`. (For base 10: a number and the sum of its digits leave the same remainder on division by
9.)

*Faithfulness:* `FAITHFUL`. From `S_formula` (line 3214). -/
theorem S_modEq {P : ℕ} (hP : 1 < P) (x : ℕ) : S P x ≡ x [MOD P - 1] := by
  have hx : x < P ^ (x + 1) :=
    lt_of_lt_of_le (Nat.lt_pow_self hP) (Nat.pow_le_pow_right (by omega) (by omega))
  have h := S_formula hP hx
  exact (Nat.modEq_iff_dvd' (S_le P x)).mpr ⟨∑ k ∈ Icc 1 x, x / P ^ k, by omega⟩

theorem A_modEq {P : ℕ} (hP : 1 < P) : ∀ x : ℕ, A P x ≡ x [MOD P - 1] := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases lt_or_ge x P with hx | hx
    · rw [A_of_lt hx]
    · rw [A_of_ge hP hx]
      exact (ih _ (S_lt hP hx)).trans (S_modEq hP x)

/-- **Notebook line 3368.** "`1 ≤ ˣA_P < P`. In this range only `P − 1` is a multiple of `P − 1`": two numbers
in the range `1, …, P − 1` that leave the same remainder on division by `P − 1` are equal. -/
theorem eq_of_modEq_of_range {P a b : ℕ} (ha : 0 < a) (ha' : a < P) (hb : 0 < b) (hb' : b < P)
    (h : a ≡ b [MOD P - 1]) : a = b := by
  rcases le_total a b with hab | hab
  · have hdvd := (Nat.modEq_iff_dvd' hab).mp h
    have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  · have hdvd := (Nat.modEq_iff_dvd' hab).mp h.symm
    have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega

/-- Numbers `≥ 1` that leave the same remainder on division by `P − 1` have the same `A_P`. -/
theorem A_congr {P x y : ℕ} (hP : 1 < P) (hx : 0 < x) (hy : 0 < y) (h : x ≡ y [MOD P - 1]) :
    A P x = A P y :=
  eq_of_modEq_of_range (A_pos hP x hx) (A_lt hP x) (A_pos hP y hy) (A_lt hP y)
    (((A_modEq hP x).trans h).trans (A_modEq hP y).symm)

/-! ## Prop 1 (lines 3273–3309) -/

/-- **Notebook lines 3280–3284, Case 1.** "If `a_{n−1} + 1 < P`. We have `ˣS_P = Σ a_n` and
`^{x+P−1}S_P = a_0 + … + a_{n−1} + 1 + a_n − 1 = Σ a_n` ∴ `ˣS_P = ^{x+P−1}S_P`."

Here `x = P(Pc + a) + b`: last digit `b` (the notebook's `a_n`), the digit before it `a` (`a_{n−1}`). The
notebook does not say so, but the case needs `a_n ≥ 1` (Case 3 is `a_n = 0`).

*Faithfulness:* `FAITHFUL, DETAIL ADDED` (the hypothesis `a_n ≥ 1`). -/
theorem case_1 {P : ℕ} (hP : 1 < P) {c a b : ℕ} (ha : a + 1 < P) (hb1 : 1 ≤ b) (hb : b < P) :
    S P (P * (P * c + a) + b + (P - 1)) = S P (P * (P * c + a) + b) := by
  have e : P * (P * c + a) + b + (P - 1) = P * (P * c + (a + 1)) + (b - 1) := by
    zify [hb1, show 1 ≤ P by omega]
    ring
  rw [e, S_mul_add hP _ (show b - 1 < P by omega), S_mul_add hP c ha, S_mul_add hP _ hb,
    S_mul_add hP c (show a < P by omega)]
  omega

/-- **Notebook lines 3290–3295, Case 2.** "If `a_{n−1} + 1 = P`.
`x + P − 1 = a_0 Pⁿ + … + P²(a_{n−2} + 1) + a_n − 1`,
`^{x+P−1}S_P = a_0 + a_1 + … + a_{n−2} + 1 + a_n − 1 = Σ a_n − a_{n−1} = ˣS_P − (P − 1)` (∵ `a_{n−1} = P − 1`)
⇒ `ˣS_P = ^{x+P−1}S_P + P − 1` … (i)". As the notebook says two lines on, this needs `a_{n−2} + 1 < P`.

*Faithfulness:* `FAITHFUL, DETAIL ADDED` (`a_n ≥ 1`, and `a_{n−2} + 1 < P` made a hypothesis). -/
theorem case_2 {P : ℕ} (hP : 1 < P) {c a b : ℕ} (ha : a + 1 < P) (hb1 : 1 ≤ b) (hb : b < P) :
    S P (P * (P * (P * c + a) + (P - 1)) + b + (P - 1)) + (P - 1)
      = S P (P * (P * (P * c + a) + (P - 1)) + b) := by
  have e : P * (P * (P * c + a) + (P - 1)) + b + (P - 1)
      = P * (P * (P * c + (a + 1)) + 0) + (b - 1) := by
    zify [hb1, show 1 ≤ P by omega]
    ring
  rw [e, S_mul_add hP _ (show b - 1 < P by omega), S_mul_add hP _ (show 0 < P by omega),
    S_mul_add hP c ha, S_mul_add hP _ hb, S_mul_add hP _ (show P - 1 < P by omega),
    S_mul_add hP c (show a < P by omega)]
  omega

/-- **Notebook lines 3304–3307, Case 3.** "If `a_n = 0`, we have `x + P − 1 = a_0 Pⁿ + … + P a_{n−1} + P − 1`
∴ `^{x+P−1}S_P = ˣS_P + P − 1`."

*Faithfulness:* `FAITHFUL`. -/
theorem case_3 {P : ℕ} (hP : 1 < P) (m : ℕ) : S P (P * m + (P - 1)) = S P (P * m) + (P - 1) := by
  have h := S_mul_add hP m (show 0 < P by omega)
  rw [add_zero] at h
  rw [S_mul_add hP m (show P - 1 < P by omega), h, add_zero]

/-- **Prop 1 (notebook lines 3273–3309).** "`ˣA_P = ^{x+q(P−1)}A_P` (`q ∈ W`)."

Adding a multiple of `P − 1` does not change the digital root. Known (casting out nines, in base `P`).
`x ≥ 1` is needed for the repeated digit sum `A` (0 at 0, while `^{P−1}A_P = P − 1`). The notebook later sets
`⁰A_P = P − 1` (line 3377, `page85.jpg`); with that value there is no exception: `prop_1_with_convention`.

**Gap in the notebook.** The three cases give `^{x+P−1}S_P = ˣS_P` (Case 1) or `ˣS_P ∓ (P − 1)` (Cases 2, 3) for
the digit patterns they treat. Case 2 with more than one carry is left to "otherwise we have to resort to
`ˣ_2S_P` and so on", and the step from "`S_P` differs by `P − 1`" to "`A_P` is equal" is the proposition itself
for a smaller number; the notebook does not close this circle ("Similar proof as in case 2, follows").

*Faithfulness:* `GAP FILLED`, from the notebook's own results: `S_P = x − E_{⌊x}(P − 1)` (line 3212) makes
`ˣS_P`, hence `ˣA_P`, leave the same remainder as `x` on division by `P − 1`, and in the range `1, …, P − 1` that
remainder fixes the number (line 3368). -/
theorem prop_1 {P : ℕ} (hP : 1 < P) {x : ℕ} (hx : 0 < x) (q : ℕ) :
    A P (x + q * (P - 1)) = A P x := by
  apply A_congr hP (by omega) hx
  exact ((Nat.modEq_iff_dvd' (Nat.le_add_right x _)).mpr
    ⟨q, by rw [Nat.add_sub_cancel_left, mul_comm]⟩).symm

/-- For the repeated digit sum itself Prop 1 needs `x ≥ 1`: the digit sum of 0 is 0, and `²A_3 = 2`. This is
not a slip of the notebook's: 0 is outside "the range 1 and P − 1" of its definition, and line 3377 gives
`⁰A_P = P − 1` (see `A0`). -/
theorem prop_1_false_at_zero : A 3 (0 + 1 * (3 - 1)) ≠ A 3 0 := by
  rw [A_of_lt (by norm_num), A_of_lt (by norm_num)]
  norm_num

/-- **Note 1 (notebook line 3299).** "If `P = 2`, `ˣA_P = 1`. ∴ the range 1 and `P − 1`, i.e. 1 coincide in this
case."

*Faithfulness:* `FAITHFUL`. -/
theorem note_1 {x : ℕ} (hx : 0 < x) : A 2 x = 1 := by
  have h1 := A_pos (by norm_num : 1 < 2) x hx
  have h2 := A_lt (by norm_num : 1 < 2) x
  omega

/-- Adding 1 raises the sum of the digits by at most 1. -/
theorem S_succ_le {P : ℕ} (hP : 1 < P) : ∀ c : ℕ, S P (c + 1) ≤ S P c + 1 := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    have hc := Nat.div_add_mod c P
    have hlt := Nat.mod_lt c (show 0 < P by omega)
    by_cases hd : c % P + 1 < P
    · have e : c + 1 = P * (c / P) + (c % P + 1) := by omega
      rw [e, S_mul_add hP _ hd, S_div_add_mod hP c]
      omega
    · have e : c + 1 = P * (c / P + 1) + 0 := by
        rw [mul_add]
        omega
      have hm : c / P < c := by
        have : 2 * (c / P) ≤ P * (c / P) := Nat.mul_le_mul_right _ hP
        omega
      have := ih (c / P) hm
      rw [e, S_mul_add hP _ (show 0 < P by omega), S_div_add_mod hP c]
      omega

/-- **The Note of lines 3311–3312 (`page84.jpg`) for `n = 1`.** "In the formation of `ˣ_{n−1}S_P`, coefficient
of P must be less than `P − 1` and the constant must be greater than 0. For `ˣS_P` to be `= ^{x+P−1}S_P`,
formation of x is to be considered. ∵ `x = ˣ_0S_P` in real sense."

(Note 2 of line 3300, on `page83.jpg`, is an earlier wording without the condition on the constant, written for
`ˣ_nS_P`; it is crossed out on the page.)

With `x = P(Pc + a) + b`: `^{x+P−1}S_P = ˣS_P` exactly when `a < P − 1` and `b > 0`.

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. "If" is Case 1. "Only if" is Cases 2 and 3 with any number of
carries, which needs `S_succ_le` (not in the notebook). For the general note about `ˣ_nS_P` (line 3311) see
`note_general_false`. -/
theorem note_2 {P : ℕ} (hP : 1 < P) {c a b : ℕ} (ha : a < P) (hb : b < P) :
    S P (P * (P * c + a) + b + (P - 1)) = S P (P * (P * c + a) + b) ↔ a + 1 < P ∧ 1 ≤ b := by
  constructor
  · intro h
    by_contra hcon
    rcases Nat.eq_zero_or_pos b with rfl | hb1
    · -- the constant is 0: Case 3
      rw [add_zero, case_3 hP] at h
      omega
    · -- the coefficient of P is P − 1: a carry
      have ha' : a = P - 1 := by omega
      subst ha'
      have e : P * (P * c + (P - 1)) + b + (P - 1) = P * (P * (c + 1) + 0) + (b - 1) := by
        zify [hb1, show 1 ≤ P by omega]
        ring
      rw [e, S_mul_add hP _ (show b - 1 < P by omega), S_mul_add hP _ (show 0 < P by omega),
        S_mul_add hP _ hb, S_mul_add hP c (show P - 1 < P by omega)] at h
      have := S_succ_le hP c
      omega
  · rintro ⟨h1, h2⟩
    exact case_1 hP h1 h2 hb

/-- **The Note of lines 3311–3312 (`page84.jpg`) for the second order, read literally, is false.** "General
condition for `ˣ_nS_P = ^{x+P−1}_nS_P`. In the formation of `ˣ_{n−1}S_P`, coefficient of P must be less than
`P − 1` and the constant must be greater than 0."

In base 3, `x = 17` is `122` and `ˣS_3 = 5`, which is `12` in base 3: coefficient of `P` is `1 < P − 1`, constant
`2 > 0`. But `ˣ_2S_3 = 3` and `^{x+P−1}_2S_3 = 1`. For `n = 1` the note is right (`note_2`). -/
theorem note_general_false :
    S 3 17 = 3 * 1 + 2 ∧ Sn 3 2 17 = 3 ∧ Sn 3 2 (17 + (3 - 1)) = 1 := by
  simp [Sn, S]

/-! ## The Corr.: low multiples of `P − 1` (lines 3316–3356; `page84.jpg`) -/

/-- **Notebook lines 3318–3320 and 3343 (`page84.jpg`).** "Let `x = k(P − 1)`, `1 ≤ k < P − 1` …
`x = Pk − k = P(k − 1) + P − k`", and "`^{qx}S_P = qk − 1 + P − qk = P − 1`".

Every multiple `m(P − 1)` with `1 ≤ m ≤ P − 1` has digits `m − 1` and `P − m`, so its digit sum is `P − 1`.

*Faithfulness:* `FAITHFUL`. -/
theorem S_mul_pred {P : ℕ} (hP : 1 < P) {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ P - 1) :
    S P (m * (P - 1)) = P - 1 := by
  have e : m * (P - 1) = P * (m - 1) + (P - m) := by
    zify [h1, show 1 ≤ P by omega, show m ≤ P by omega]
    ring
  rw [e, S_mul_add hP _ (show P - m < P by omega), S_of_lt hP (show m - 1 < P by omega)]
  omega

/-- **Corr. (notebook lines 3316–3356, `page84.jpg`).** "If x is a low multiple of `P − 1`,
`ˣS_P = ^{2x}S_P = ^{3x}S_P = … = ^{qx}S_P`, for `q ≤ (P − 1)²/x`. It is clear, that `x ≤ (P − 1)²`."

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The page gives two arguments: the Note applied step by step, and the
digits of `qx = P(qk − 1) + P − qk`. The second is followed. On the page it runs through three inequalities
"From (i), `qx ≤ P(qk − 1) + P − (P−1)²/x × x/(P−1)` ⇒ `qx ≤ P((P−1)²/x · x/(P−1) − 1) + P − (P − 1)` ⇒
`qx ≤ P(P − 2) + 1`, i.e. coefficient of `P < P − 1` and constant `≥ 1 > 0`". The first of them is true with `≥`,
not `≤` (`P = 5`, `x = 4`, `q = 1`: 4 and 1).
What the conclusion needs, `qk − 1 ≤ P − 2` and `P − qk ≥ 1`, follows from `qk ≤ P − 1`, which is how it is done
here. -/
theorem corr {P : ℕ} (hP : 1 < P) {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    (h : q * (k * (P - 1)) ≤ (P - 1) ^ 2) : S P (q * (k * (P - 1))) = S P (k * (P - 1)) := by
  have hqk : q * k ≤ P - 1 := by
    have h' : (q * k) * (P - 1) ≤ (P - 1) * (P - 1) := by
      calc (q * k) * (P - 1) = q * (k * (P - 1)) := by ring
        _ ≤ (P - 1) ^ 2 := h
        _ = (P - 1) * (P - 1) := by ring
    exact Nat.le_of_mul_le_mul_right h' (by omega)
  have hk' : k ≤ P - 1 := le_trans (Nat.le_mul_of_pos_left k hq) hqk
  rw [← mul_assoc, S_mul_pred hP (Nat.mul_pos hq hk) hqk, S_mul_pred hP hk hk']

/-- **Notebook lines 3341–3342 (`page84.jpg`).** "For e.g., `12 = F(24)` ∴ For q in the range 1, 6:
`^{24q}S_13 = 12`." And the range is exact: for `q = 7` the sum is 24.

*Faithfulness:* `FAITHFUL` (a numerical example). -/
theorem corr_example : (∀ q, 1 ≤ q → q ≤ 6 → S 13 (24 * q) = 12) ∧ S 13 (24 * 7) = 24 := by
  constructor
  · intro q h1 h6
    have h := S_mul_pred (P := 13) (by norm_num) (m := 2 * q) (by omega) (by omega)
    rw [show 24 * q = 2 * q * (13 - 1) by ring]
    exact h
  · rw [show 24 * 7 = 13 * 12 + 12 by norm_num, S_mul_add (by norm_num) _ (by norm_num),
      S_of_lt (by norm_num) (by norm_num)]

/-! ## The carries when a number is added (lines 3395–3418) -/

/-- **The notebook's `k′ + k″ + k‴ + …`** (lines 3405–3418): "let `^{a_{n−1}+q−k}Q_P = k′` …
`^{a_{n−2}+k′}Q_P = k″` … and so on until `a_{n−m} + k^{(m−1)} < P`". When `c` is added to `m`, the last digit
of `m` takes `c`; the quotient by `P` of what it then holds is carried to the next digit, and so on. This is
the sum of everything carried. -/
def carrySum (P : ℕ) (m c : ℕ) : ℕ :=
  if _h : 1 < P ∧ 0 < c then (m % P + c) / P + carrySum P (m / P) ((m % P + c) / P) else 0
termination_by m + c
decreasing_by
  have h1 : m / P + (m % P + c) / P = (m + c) / P := by
    rw [add_comm, ← Nat.add_mul_div_left _ _ (show 0 < P by omega)]
    congr 1
    have := Nat.mod_add_div m P
    omega
  rw [h1]
  exact Nat.div_lt_self (by omega) _h.1

theorem carrySum_zero_right (P m : ℕ) : carrySum P m 0 = 0 := by
  rw [carrySum]
  simp

theorem carrySum_pos {P : ℕ} (hP : 1 < P) (m : ℕ) {c : ℕ} (hc : 0 < c) :
    carrySum P m c = (m % P + c) / P + carrySum P (m / P) ((m % P + c) / P) := by
  rw [carrySum]
  simp [hP, hc]

/-- **Notebook lines 3412–3416.** "`∴ ʸS_P = kP + a_n − q + a_{n−1} + q − k − k′P + a_{n−2} + k′ − k″P + …`
`= k(P − 1) − k′(P − 1) − k″(P − 1) − … + a_n + a_{n−1} + …`": each carry lowers the sum of the digits by
`P − 1`. For any `m` and `c`: `S_P(m + c) = S_P(m) + c − (P − 1)(k′ + k″ + …)`.

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The notebook's "and so on" is an induction. -/
theorem S_add {P : ℕ} (hP : 1 < P) : ∀ n m c : ℕ, m + c = n →
    S P (m + c) + (P - 1) * carrySum P m c = S P m + c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m c hn
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · rw [carrySum_zero_right]
      simp
    · -- t is what the last digit carries
      set t := (m % P + c) / P with ht
      have hdm := Nat.div_add_mod m P
      have hdt := Nat.div_add_mod (m % P + c) P
      rw [← ht] at hdt
      have hlt := Nat.mod_lt (m % P + c) (show 0 < P by omega)
      have e : m + c = P * (m / P + t) + (m % P + c) % P := by
        rw [mul_add]
        omega
      have hsmall : m / P + t < n := by
        have h2 : 2 * (m / P + t) ≤ P * (m / P + t) := Nat.mul_le_mul_right _ hP
        omega
      have hrec := ih (m / P + t) hsmall (m / P) t rfl
      rw [carrySum_pos hP m hc, ← ht, e, S_mul_add hP _ hlt, S_div_add_mod hP m, mul_add]
      obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
      rw [Nat.add_sub_cancel] at hrec ⊢
      rw [add_mul, one_mul] at hdt
      omega

/-- With nothing to add to (`m = 0`) the carries are the quotients `ᶜQ_P + ᶜQ_{P²} + …` (line 3423). -/
theorem carrySum_zero_left {P : ℕ} (hP : 1 < P) {c n : ℕ} (hc : c < P ^ (n + 1)) :
    carrySum P 0 c = ∑ i ∈ Icc 1 n, c / P ^ i := by
  have h1 := S_add hP c 0 c (zero_add c)
  have h2 := S_formula hP hc
  rw [zero_add] at h1
  have h3 : S P 0 = 0 := by simp [S]
  have h4 : (P - 1) * carrySum P 0 c = (P - 1) * ∑ i ∈ Icc 1 n, c / P ^ i := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) h4

/-- For a prime `P` those quotients add up to `ᴾE_{⌊c}` (Volume 1, page 47), as the notebook uses from line
3012 on. -/
theorem carrySum_zero_left_prime {P : ℕ} (hP : P.Prime) (c : ℕ) :
    carrySum P 0 c = multiplicity P c ! := by
  have hc : c < P ^ (c + 1) :=
    lt_of_lt_of_le (Nat.lt_pow_self hP.one_lt) (Nat.pow_le_pow_right hP.pos (by omega))
  rw [carrySum_zero_left hP.one_lt hc, Rediscovery.V1.Ch5.legendre hP hc]

/-- **The `k` of lines 3399 and 3432, corrected:** the least `k` with `0 ≤ kP + a_n − q < P`, which is `(q − a_n)/P`
rounded up (0 if `q ≤ a_n`). The notebook writes `k = ^{q−a_n}Q_P + 1`; that is one too many when `P` divides
`q − a_n` (see `k_as_written_false`). -/
def kOf (P b q : ℕ) : ℕ := (q + (P - 1 - b)) / P

theorem kOf_spec {P b q : ℕ} (hP : 1 < P) (hb : b < P) :
    kOf P b q ≤ q ∧ q ≤ kOf P b q * P + b ∧ kOf P b q * P + b < q + P := by
  have h1 : kOf P b q * P ≤ q + (P - 1 - b) := Nat.div_mul_le_self _ _
  have h2 : q + (P - 1 - b) < kOf P b q * P + P := by
    have := Nat.lt_mul_div_succ (q + (P - 1 - b)) (show 0 < P by omega)
    rw [mul_add, mul_one, mul_comm] at this
    exact this
  refine ⟨?_, by omega, by omega⟩
  by_contra hcon
  have h3 : (q + 1) * P ≤ kOf P b q * P := Nat.mul_le_mul_right P (by omega)
  have h4 : q * 2 ≤ q * P := Nat.mul_le_mul_left q hP
  rw [add_mul, one_mul] at h3
  omega

/-- **Notebook lines 3395–3418: "Find `^{x+q(P−1)}S_P` when `ˣS_P` is given."** "Let
`x = a_0 Pⁿ + … + a_{n−1}P + a_n` ∴ `x + q(P − 1) = a_0 Pⁿ + … + P(a_{n−1} + q) + a_n − q`. Now if `a_n − q`
is negative, then we have `0 ≤ kP + a_n − q < P` … ∴ `y = a_0 Pⁿ + … + P(a_{n−1} + q − k) + kP + a_n − q` …
`ʸS_P = (P − 1)(k − k′ − k″ − …) + ˣS_P`".

Here `x = Pm + b` (last digit `b = a_n`), `k = kOf P b q`, and `k′ + k″ + …` is the sum of the carries when
`q − k` is added to `m`.

*Faithfulness:* `CORRECTED` in one point: `k` is taken as its defining inequality gives it (the closed form
written in the notebook is off by one when `P` divides `q − a_n`). The derivation itself is followed as
written; its "and so on" is `S_add`. -/
theorem S_add_mul_pred {P : ℕ} (hP : 1 < P) (m : ℕ) {b : ℕ} (hb : b < P) (q : ℕ) :
    S P (P * m + b + q * (P - 1)) + (P - 1) * carrySum P m (q - kOf P b q)
      = S P (P * m + b) + (P - 1) * kOf P b q := by
  obtain ⟨hk1, hk2, hk3⟩ := kOf_spec (q := q) hP hb
  set k := kOf P b q with hk
  -- y = P(m + q − k) + (kP + a_n − q)
  have e : P * m + b + q * (P - 1) = P * (m + (q - k)) + (k * P + b - q) := by
    zify [hk1, hk2, show 1 ≤ P by omega]
    ring
  have hadd := S_add hP _ m (q - k) rfl
  rw [e, S_mul_add hP _ (show k * P + b - q < P by omega), S_mul_add hP m hb]
  obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hadd ⊢
  rw [mul_add, mul_one] at hk2 hk3 ⊢
  rw [mul_comm Q k]
  omega

/-- **Notebook lines 3420–3424.** "Now if `x < P`, `a_n = x`, `a_{n−1} = … = a_0 = 0` ∴
`^{x+q(P−1)}S_P = x + (P − 1)(k − ^{q−k}Q_P − ^{q−k}Q_{P²} − …)` (∵ `ˣS_P = x`, when `x < P`)."

*Faithfulness:* `CORRECTED` in the same point (`k`); otherwise as written. -/
theorem S_small_add {P : ℕ} (hP : 1 < P) {x : ℕ} (hx : x < P) (q : ℕ) {n : ℕ}
    (hn : q - kOf P x q < P ^ (n + 1)) :
    S P (x + q * (P - 1)) + (P - 1) * ∑ i ∈ Icc 1 n, (q - kOf P x q) / P ^ i
      = x + (P - 1) * kOf P x q := by
  have h := S_add_mul_pred hP 0 hx q
  rw [mul_zero, zero_add, carrySum_zero_left hP hn, S_of_lt hP hx] at h
  exact h

/-- The same for a prime `P`, with `ᴾE_{⌊q−k}` for the quotients (line 3432: "`= ᴾE_{⌊q−k}`"). -/
theorem S_small_add_prime {P : ℕ} (hP : P.Prime) {x : ℕ} (hx : x < P) (q : ℕ) :
    S P (x + q * (P - 1)) + (P - 1) * multiplicity P (q - kOf P x q)!
      = x + (P - 1) * kOf P x q := by
  have h := S_add_mul_pred hP.one_lt 0 hx q
  rw [mul_zero, zero_add, carrySum_zero_left_prime hP, S_of_lt hP.one_lt hx] at h
  exact h

/-! ## Multiples of `P − 1` (lines 3345–3369; `page84.jpg`, right page) -/

/-- **Notebook lines 3345–3366 (`page84.jpg`).** "If `x = q(P − 1)`, finding `ˣS_P` and `ˣA_P`. Let
`x = q(P − 1) = Pq − q = P(q − k) + kP − q` (To make the coefficients positive and `< P`) ∵ `0 ≤ kP − q < P` …
Now let `^{q−k}Q_P = k′` … `ˣS_P` = Sum of coefficients `= kP − q + q − k − k′P + k′ − k″P + k″ − …`
`= (P − 1)(k − k′ − k″ − …) = (P − 1)(k − ^{q−k}Q_P − ^{q−k}Q_{P²} − …)`".

*Faithfulness:* `CORRECTED` in the same point: `k` is `q/P` rounded up, not `^qQ_P + 1` (next theorem).
Otherwise the page's derivation, which is the case `x = 0` of lines 3395–3424. -/
theorem S_mul_pred_formula {P : ℕ} (hP : 1 < P) (q : ℕ) {n : ℕ} (hn : q - kOf P 0 q < P ^ (n + 1)) :
    S P (q * (P - 1)) + (P - 1) * ∑ i ∈ Icc 1 n, (q - kOf P 0 q) / P ^ i = (P - 1) * kOf P 0 q := by
  have h := S_small_add hP (show 0 < P by omega) q hn
  rw [zero_add, zero_add] at h
  exact h

/-- **Notebook line 3351 (`page84.jpg`).** "⇒ `P(k − 1) < q ≤ Pk` ∴ `k − 1 = ^qQ_P` ⇒ `k = ^qQ_P + 1`."

**A slip:** when `P` divides `q` the inequality gives `k = ^qQ_P`. With `k = ^qQ_P + 1` the formula
`ˣS_P = (P − 1)(k − ^{q−k}Q_P − …)` is false for `P = 3`, `q = 3`: `x = 6` is `20` in base 3, `ˣS_3 = 2`, and the
formula gives `2·(2 − 0) = 4`. -/
theorem k_as_written_false : S 3 (3 * (3 - 1)) ≠ (3 - 1) * ((3 / 3 + 1) - (3 - (3 / 3 + 1)) / 3) := by
  rw [show 3 * (3 - 1) = 3 * 2 + 0 by norm_num, S_mul_add (by norm_num) _ (by norm_num),
    S_of_lt (by norm_num) (by norm_num)]
  norm_num

/-- **Notebook line 3367.** "∴ If `P − 1 = F(x)`, `P − 1 = F(ˣS_P)`".

*Faithfulness:* `FAITHFUL`. Read off the formula of the lines before. -/
theorem pred_dvd_S {P : ℕ} (hP : 1 < P) {x : ℕ} (h : P - 1 ∣ x) : P - 1 ∣ S P x := by
  obtain ⟨q, rfl⟩ := h
  have hn : q - kOf P 0 q < P ^ (q + 1) :=
    lt_of_le_of_lt (Nat.sub_le _ _)
      (lt_of_lt_of_le (Nat.lt_pow_self hP) (Nat.pow_le_pow_right (by omega) (by omega)))
  have hf := S_mul_pred_formula hP q hn
  rw [mul_comm] at hf
  exact (Nat.dvd_add_left (Dvd.intro _ rfl)).mp (Dvd.intro _ hf.symm)

/-- **Notebook line 3367, continued.** "`= F(ˣ_2S_P) = … = F(ˣA_P)`".

*Faithfulness:* `FAITHFUL, DETAIL ADDED` (the chain is an induction). -/
theorem pred_dvd_A {P : ℕ} (hP : 1 < P) : ∀ x : ℕ, P - 1 ∣ x → P - 1 ∣ A P x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro h
    rcases lt_or_ge x P with hx | hx
    · rw [A_of_lt hx]
      exact h
    · rw [A_of_ge hP hx]
      exact ih _ (S_lt hP hx) (pred_dvd_S hP h)

/-- **Notebook lines 3368–3369 (`page84.jpg`).** "But `1 ≤ ˣA_P < P`. In this range only `P − 1` is a multiple
of `P − 1`. ∴ If `P − 1 = F(x)`, `ˣA_P = P − 1`."

*Faithfulness:* `FAITHFUL`. (`x ≥ 1` is understood.) -/
theorem A_of_pred_dvd {P : ℕ} (hP : 1 < P) {x : ℕ} (hx : 0 < x) (h : P - 1 ∣ x) : A P x = P - 1 := by
  have h1 := A_pos hP x hx
  have h2 := A_lt hP x
  have h3 := Nat.le_of_dvd h1 (pred_dvd_A hP x h)
  omega

/-! ## `ˣA_P` for any `x`, and its arithmetic (lines 3371–3393) -/

/-- **Notebook lines 3371–3377 (`page85.jpg`): "Finding `ˣA_P` for any x."** "We know,
`ˣA_P = ^{x−(P−1)}A_P = … = ^{x−q(P−1)}A_P`. But when `x − q(P − 1) < P`, `^{x−q(P−1)}A_P = x − q(P − 1)`
which is equal to `ˣR_{P−1}`. But when `ˣR_{P−1} = 0` i.e., `P − 1 = F(x)`, ∵ `ˣA_P` cannot be 0, it is equal
to `(P − 1)`, which is as obtained earlier. i.e., when `P − 1 ≠ F(x)`, `ˣA_P = ˣR_{P−1}` and `P − 1 = F(x)`,
`ˣA_P = P − 1`."

The digital root in base `P` is the remainder on division by `P − 1`, with `P − 1` in place of 0. Known (in
base 10: casting out nines).

*Faithfulness:* `FAITHFUL`. Prop 1 to come down to the remainder; the lines before for the multiples. -/
theorem A_eq {P : ℕ} (hP : 1 < P) {x : ℕ} (hx : 0 < x) :
    A P x = if P - 1 ∣ x then P - 1 else x % (P - 1) := by
  split_ifs with h
  · exact A_of_pred_dvd hP hx h
  · -- x = ˣR_{P−1} + ˣQ_{P−1}(P − 1), and the remainder is below P
    have hr : 0 < x % (P - 1) := Nat.pos_of_ne_zero (fun h0 => h (Nat.dvd_of_mod_eq_zero h0))
    have hlt : x % (P - 1) < P - 1 := Nat.mod_lt _ (by omega)
    have e : x = x % (P - 1) + x / (P - 1) * (P - 1) := by
      have := Nat.mod_add_div x (P - 1)
      rw [mul_comm] at this
      omega
    conv_lhs => rw [e]
    rw [prop_1 hP hr, A_of_lt (by omega)]

/-- **Notebook line 3377.** "As such `⁰A_P = P − 1` ∵ `P − 1 = F(0)`."

The notebook's function: the repeated digit sum for `x ≥ 1`, and `P − 1` at 0. The definition (line 3272) puts
`ˣA_P` "in the range 1 and P − 1" and so leaves 0 out; this line fills it in from the rule just found.

*Faithfulness:* definition. -/
def A0 (P x : ℕ) : ℕ := if x = 0 then P - 1 else A P x

/-- **Lines 3376–3377 without exception.** "when `P − 1 ≠ F(x)`, `ˣA_P = ˣR_{P−1}` and `P − 1 = F(x)`,
`ˣA_P = P − 1`. As such `⁰A_P = P − 1`." With the value at 0 the rule holds for every `x`.

*Faithfulness:* `FAITHFUL` (`A_eq` and the value at 0). -/
theorem A0_eq {P : ℕ} (hP : 1 < P) (x : ℕ) :
    A0 P x = if P - 1 ∣ x then P - 1 else x % (P - 1) := by
  unfold A0
  by_cases h0 : x = 0
  · subst h0
    simp
  · simp only [h0, ↓reduceIte]
    exact A_eq hP (Nat.pos_of_ne_zero h0)

/-- **Prop 1 with the notebook's value at 0:** `ˣA_P = ^{x+q(P−1)}A_P` for every `x`, 0 included
(compare `prop_1_false_at_zero`). -/
theorem prop_1_with_convention {P : ℕ} (hP : 1 < P) (x q : ℕ) :
    A0 P (x + q * (P - 1)) = A0 P x := by
  rw [A0_eq hP, A0_eq hP]
  have hd : P - 1 ∣ x + q * (P - 1) ↔ P - 1 ∣ x := Nat.dvd_add_left (Dvd.intro_left q rfl)
  simp only [hd, Nat.add_mul_mod_self_right]

/-- **"Important" for the difference, in the notebook's own form** (lines 3381–3385): `^{x−y}A_P = (ˣA_P − ʸA_P)A_P`
when `ʸA_P ≤ ˣA_P`. When the two are equal the right side is `⁰A_P`, and the rule holds because of line 3377:
that is what the value at 0 is for. (`A_sub` below avoids 0 by adding `P − 1`.) -/
theorem A0_sub {P : ℕ} (hP : 1 < P) {x y : ℕ} (hyx : y ≤ x) (h : A P y ≤ A P x) :
    A0 P (x - y) = A0 P (A P x - A P y) := by
  have hm : x - y ≡ A P x - A P y [MOD P - 1] := by
    apply Nat.ModEq.add_right_cancel (A_modEq hP y).symm
    rw [Nat.sub_add_cancel hyx, Nat.sub_add_cancel h]
    exact (A_modEq hP x).symm
  have hd : P - 1 ∣ x - y ↔ P - 1 ∣ A P x - A P y := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hm]
  rw [A0_eq hP, A0_eq hP]
  simp only [hd]
  rw [show (x - y) % (P - 1) = (A P x - A P y) % (P - 1) from hm]

/-- **"Important" (notebook lines 3381–3385), for the sum.** "If x and y are two nos., then
`^{x±y}A_P = (ˣA_P ± ʸA_P)A_P`. Proof:
`^{x±y}A_P = ^{x±y}R_{P−1} = (ˣR_{P−1} ± ʸR_{P−1})R_{P−1} = (ˣA_P ± ʸA_P)A_P`."

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The notebook's proof, through remainders on division by `P − 1`;
written with congruences so that the remainder 0 (where `A_P` is `P − 1`) needs no separate case. -/
theorem A_add {P : ℕ} (hP : 1 < P) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    A P (x + y) = A P (A P x + A P y) := by
  have hax := A_pos hP x hx
  apply A_congr hP (by omega) (by omega)
  exact ((A_modEq hP x).add (A_modEq hP y)).symm

/-- **The same for the difference.** The notebook writes `(ˣA_P − ʸA_P)A_P`; when `ˣA_P ≤ ʸA_P` that is `A_P` of
0 or of a negative number, which the notebook's proof reads as a remainder on division by `P − 1`. Adding
`P − 1` (which does not change `A_P`, Prop 1) keeps everything positive.

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. -/
theorem A_sub {P : ℕ} (hP : 1 < P) {x y : ℕ} (hy : 0 < y) (hyx : y < x) :
    A P (x - y) = A P (A P x + (P - 1) - A P y) := by
  have hax := A_pos hP x (by omega)
  have hay := A_lt hP y
  apply A_congr hP (by omega) (by omega)
  -- compare after adding y to both
  apply Nat.ModEq.add_right_cancel' y
  have h1 : x - y + y = x := by omega
  have h2 : A P x + (P - 1) - A P y + y ≡ A P x + (P - 1) - A P y + A P y [MOD P - 1] :=
    Nat.ModEq.add_left _ (A_modEq hP y).symm
  have h3 : A P x + (P - 1) - A P y + A P y = A P x + (P - 1) := by omega
  have h4 : A P x + (P - 1) ≡ x [MOD P - 1] := by
    have := (A_modEq hP x).add (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (P - 1)))
    simpa using this
  rw [h1]
  rw [h3] at h2
  exact (h2.trans h4).symm

/-- **2) (notebook lines 3387–3389).** "`^{xy}A_P = (ˣA_P · ʸA_P)A_P`. Proof: `^{xy}A_P = ^{xy}R_{P−1} =
(ˣR_{P−1} · ʸR_{P−1})R_{P−1} = (ˣA_P · ʸA_P)A_P`."

*Faithfulness:* `FAITHFUL, DETAIL ADDED` (as for the sum). -/
theorem A_mul {P : ℕ} (hP : 1 < P) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    A P (x * y) = A P (A P x * A P y) := by
  apply A_congr hP (Nat.mul_pos hx hy) (Nat.mul_pos (A_pos hP x hx) (A_pos hP y hy))
  exact ((A_modEq hP x).mul (A_modEq hP y)).symm

/-- **Note (notebook lines 3391–3392), the sum of n numbers.** "`^{x_1 ± x_2 ± … ± x_n}A_P =
(^{x_1}A_P ± ^{x_2}A_P ± … ± ^{x_n}A_P)A_P`" (here with `+`).

*Faithfulness:* `FAITHFUL, DETAIL ADDED` (induction on the number of terms). -/
theorem A_sum {P : ℕ} (hP : 1 < P) {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x : ι → ℕ)
    (hx : ∀ i ∈ s, 0 < x i) : A P (∑ i ∈ s, x i) = A P (∑ i ∈ s, A P (x i)) := by
  classical
  have hcong : ∑ i ∈ s, x i ≡ ∑ i ∈ s, A P (x i) [MOD P - 1] := by
    clear hs hx
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (A_modEq hP (x a)).symm.add ih
  exact A_congr hP (Finset.sum_pos hx hs) (Finset.sum_pos (fun i hi => A_pos hP _ (hx i hi)) hs) hcong

/-- **Note (notebook line 3393), the product of n numbers.** "`^{x_1 · x_2 … x_n}A_P = (^{x_1}A_P · ^{x_2}A_P …
^{x_n}A_P)A_P`".

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. -/
theorem A_prod {P : ℕ} (hP : 1 < P) {ι : Type*} (s : Finset ι) (x : ι → ℕ)
    (hx : ∀ i ∈ s, 0 < x i) : A P (∏ i ∈ s, x i) = A P (∏ i ∈ s, A P (x i)) := by
  classical
  have hcong : ∏ i ∈ s, x i ≡ ∏ i ∈ s, A P (x i) [MOD P - 1] := by
    clear hx
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact (A_modEq hP (x a)).symm.mul ih
  exact A_congr hP (Finset.prod_pos hx) (Finset.prod_pos (fun i hi => A_pos hP _ (hx i hi))) hcong

/-! ## Condition for `ˣS_P` to be equal to `ˣA_P` (lines 3426–3452; `page86.jpg`, left page) -/

/-- Every `x ≥ 1` is `a + q(P − 1)` with `a = ˣA_P`; `q` is the notebook's `(x − y)/(P − 1)` of line 3427. -/
theorem x_eq_A_add {P : ℕ} (hP : 1 < P) (x : ℕ) :
    x = A P x + (x - A P x) / (P - 1) * (P - 1) := by
  have hdvd := (Nat.modEq_iff_dvd' (A_le hP x)).mp (A_modEq hP x)
  have := A_le hP x
  rw [Nat.div_mul_cancel hdvd]
  omega

/-- **Notebook lines 3426–3428 and 3432 (`page85.jpg`, `page86.jpg`).** "Let `ˣA_P = y`. Then
`q = (x − y)/(P − 1)`. Then `ˣS_P = y + (P − 1)(k − ^{q−k}Q_P − ^{q−k}Q_{P²} − …)`" "`= … ᴾE_{⌊q−k}` where …
and `k = ^{(q − ˣA_P)}Q_P + 1`."

For a prime `P` and `x ≥ 1`, with `a = ˣA_P`, `q = (x − a)/(P − 1)` and `k` the least number with
`0 ≤ kP + a − q < P`: `ˣS_P = a + (P − 1)(k − ᴾE_{⌊q−k})`.

*Faithfulness:* `CORRECTED`: with `k = ^{q−a}Q_P + 1` as written it is false when `P` divides `q − a`
(`S_formula_as_written_false`); with `k` taken from its defining inequality the notebook's derivation goes
through as written. -/
theorem S_eq_A_add {P : ℕ} (hP : P.Prime) (x : ℕ) :
    S P x + (P - 1) * multiplicity P ((x - A P x) / (P - 1) - kOf P (A P x) ((x - A P x) / (P - 1)))!
      = A P x + (P - 1) * kOf P (A P x) ((x - A P x) / (P - 1)) := by
  have h := S_small_add_prime hP (A_lt hP.one_lt x) ((x - A P x) / (P - 1))
  rw [← x_eq_A_add hP.one_lt x] at h
  exact h

/-- **The formula with `k = ^{q−a}Q_P + 1`, as on the page, is false:** `P = 3`, `x = 3` (`10` in base 3):
`ˣS_3 = 1 = a`, `q = 1`, `q − a = 0`, so the page's `k` is 1 and the formula gives `1 + 2·(1 − ³E_{⌊0}) = 3`.
The right `k` is 0. -/
theorem S_formula_as_written_false :
    S 3 3 = 1 ∧ A 3 3 = 1 ∧ (3 - A 3 3) / (3 - 1) = 1 ∧ kOf 3 1 1 = 0 ∧
      S 3 3 ≠ 1 + (3 - 1) * (((1 - 1) / 3 + 1) - multiplicity 3 (1 - ((1 - 1) / 3 + 1))!) := by
  have hS : S 3 3 = 1 := by
    rw [show 3 = 3 * 1 + 0 by norm_num, S_mul_add (by norm_num) _ (by norm_num),
      S_of_lt (by norm_num) (by norm_num)]
  have hA : A 3 3 = 1 := by
    rw [A_of_ge (by norm_num) (by norm_num), hS, A_of_lt (by norm_num)]
  refine ⟨hS, hA, by rw [hA], by decide, ?_⟩
  rw [hS]
  have h0 : multiplicity 3 (1 - ((1 - 1) / 3 + 1))! = 0 :=
    multiplicity_eq_zero_of_not_dvd (by decide)
  rw [h0]
  norm_num

/-- **Notebook lines 3430–3432 (`page86.jpg`).** "If `ˣS_P = ˣA_P = y`, we have
`(P − 1)(k − ^{q−k}Q_P − ^{q−k}Q_{P²} − …) = 0` ⇒ `k = ^{q−k}Q_P + ^{q−k}Q_{P²} + … = ᴾE_{⌊q−k}`".

*Faithfulness:* `FAITHFUL` (with the `k` of `S_eq_A_add`). -/
theorem S_eq_A_iff {P : ℕ} (hP : P.Prime) (x : ℕ) :
    S P x = A P x ↔
      kOf P (A P x) ((x - A P x) / (P - 1))
        = multiplicity P ((x - A P x) / (P - 1) - kOf P (A P x) ((x - A P x) / (P - 1)))! := by
  have h := S_eq_A_add hP x
  have hP1 : 0 < P - 1 := by have := hP.two_le; omega
  constructor
  · intro hS
    rw [hS] at h
    exact (Nat.eq_of_mul_eq_mul_left hP1 (by omega)).symm
  · intro hk
    rw [← hk] at h
    omega

/-- **Note (notebook lines 3436–3442, `page86.jpg`).** "If `q < ˣA_P`, ∵ `ˣA_P < P` we have `q < P` and
`ˣA_P − q < P` ∴ `^{q − ˣA_P}Q_P = −1` ∴ `k = 0`. Again since `ᴾE_{⌊q−k} = ᴾE_{⌊q}`, where `q < P` ∴
`ᴾE_{⌊q−k} = 0` … This implies that if `ˣQ_{P−1} < ˣR_{P−1}` then `ˣS_P = ˣA_P`, always."

True for any base `P ≥ 2`: then `x = P·ˣQ_{P−1} + (ˣR_{P−1} − ˣQ_{P−1})` has just these two digits.

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The notebook reads it off its formula (`k = 0`, `E = 0`); here the
two digits are written down, which is the same computation. -/
theorem S_eq_A_of_quot_lt_rem {P : ℕ} (hP : 1 < P) {x : ℕ} (h : x / (P - 1) < x % (P - 1)) :
    S P x = A P x := by
  have hlt : x % (P - 1) < P - 1 := Nat.mod_lt _ (by omega)
  have hx : 0 < x := by
    rcases Nat.eq_zero_or_pos x with rfl | h0
    · simp at h
    · exact h0
  have hndvd : ¬ (P - 1 ∣ x) := fun hd => by
    rw [Nat.mod_eq_zero_of_dvd hd] at h
    exact absurd h (Nat.not_lt_zero _)
  have hA : A P x = x % (P - 1) := by
    rw [A_eq hP hx]
    simp [hndvd]
  rw [hA]
  -- x = P·Q + (R − Q), with Q = ˣQ_{P−1} and R = ˣR_{P−1}
  have h1 := Nat.div_add_mod x (P - 1)
  generalize x / (P - 1) = Q at h h1
  generalize x % (P - 1) = R at h h1 hlt ⊢
  have e : x = P * Q + (R - Q) := by
    obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h1
    rw [add_mul, one_mul]
    omega
  rw [e, S_mul_add hP _ (by omega), S_of_lt hP (by omega)]
  omega

/-- **Notebook lines 3443–3452 (`page86.jpg`).** "If `P − 1 = F(x − y)`, then let `q_1 = ˣQ_{P−1}`,
`q_2 = ʸQ_{P−1}` and `ˣA_P = ʸA_P = a`. Then we have `ˣS_P = a + (P − 1)(k_1 − ᴾE_{⌊q_1−k_1})` and
`ʸS_P = a + (P − 1)(k_2 − ᴾE_{⌊q_2−k_2})` ∴
`ˣS_P − ʸS_P = (P − 1)(k_1 − k_2 − (ᴾE_{⌊q_1−k_1} − ᴾE_{⌊q_2−k_2}))` … So if `ˣS_P = ʸS_P`, it implies
`k_1 − k_2 = ᴾE_{⌊q_1−k_1 / ⌊q_2−k_2}`."

Written without subtraction: if `ˣA_P = ʸA_P` and `ˣS_P = ʸS_P` then `k_1 + ᴾE_{⌊q_2−k_2} = k_2 + ᴾE_{⌊q_1−k_1}`.

*Faithfulness:* `FAITHFUL` (with the `k` of `S_eq_A_add`). -/
theorem S_eq_S_imp {P : ℕ} (hP : P.Prime) {x y : ℕ} (hA : A P x = A P y) (hS : S P x = S P y) :
    kOf P (A P x) ((x - A P x) / (P - 1))
        + multiplicity P ((y - A P y) / (P - 1) - kOf P (A P y) ((y - A P y) / (P - 1)))!
      = kOf P (A P y) ((y - A P y) / (P - 1))
        + multiplicity P ((x - A P x) / (P - 1) - kOf P (A P x) ((x - A P x) / (P - 1)))! := by
  have hx := S_eq_A_add hP x
  have hy := S_eq_A_add hP y
  have hP1 : 0 < P - 1 := by have := hP.two_le; omega
  apply Nat.eq_of_mul_eq_mul_left hP1
  rw [mul_add, mul_add]
  omega

/-! ## When `ˣA_P = P − 1` (lines 3456–3470; `page86.jpg`, right page) -/

/-- **Notebook lines 3456–3466 (`page86.jpg`).** "When `ˣA_P = P − 1`, we get
`ˣS_P = P − 1 + (P − 1)(k − ᴾE_{⌊q−k})` ⇒ `ˣS_P = (P − 1)(1 + k − ᴾE_{⌊q−k})` where
`q = (x − (P − 1))/(P − 1)` and `k = ^{q−(P−1)}Q_P + 1` ⇒ … ⇒ `q = t − 1`, `k = ᵗQ_P`, say where
`x = t(P − 1)` ∴ `ˣS_P = (P − 1)(1 + ᵗQ_P − ᴾE_{⌊q − ᵗQ_P})`."

For `x = t(P − 1)`, `t ≥ 1`: `ˣS_P = (P − 1)(1 + k − ᴾE_{⌊t−1−k})` with `k = (t − 1)/P`.

*Faithfulness:* `CORRECTED`. With `k = ᵗQ_P` as written it is false when `P` divides `t` (`P = 3`, `t = 3`,
`x = 6`: the formula gives 4, and `⁶S_3 = 2`); the right `k` is `^{t−1}Q_P`. The two agree unless `P` divides
`t`. -/
theorem S_mul_pred_eq {P : ℕ} (hP : P.Prime) {t : ℕ} (ht : 1 ≤ t) :
    S P (t * (P - 1)) + (P - 1) * multiplicity P (t - 1 - (t - 1) / P)!
      = (P - 1) * (1 + (t - 1) / P) := by
  have h := S_small_add_prime hP (show P - 1 < P by have := hP.two_le; omega) (t - 1)
  have e : P - 1 + (t - 1) * (P - 1) = t * (P - 1) := by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  have hk : kOf P (P - 1) (t - 1) = (t - 1) / P := by
    unfold kOf
    rw [Nat.sub_self, add_zero]
  rw [e, hk] at h
  rw [h]
  ring

/-- The page's `k = ᵗQ_P` fails at `P = 3`, `t = 3`. -/
theorem S_mul_pred_as_written_false :
    S 3 (3 * (3 - 1)) ≠ (3 - 1) * (1 + 3 / 3 - multiplicity 3 (3 - 1 - 3 / 3)!) := by
  rw [show 3 * (3 - 1) = 3 * 2 + 0 by norm_num, S_mul_add (by norm_num) _ (by norm_num),
    S_of_lt (by norm_num) (by norm_num)]
  have h0 : multiplicity 3 (3 - 1 - 3 / 3)! = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
  rw [h0]
  norm_num

/-! ## `q − k = ˣQ_P`, and formula (i) (lines 3461–3488; `page86.jpg`, `page87.jpg`) -/

/-- **Notebook lines 3461–3478 (`page86.jpg`, `page87.jpg`).** "Now, `q − k = (x − a)/(P − 1) − ^{q−a}Q_P − 1 = …
= (x − (P − R))/P = ˣQ_P` (∵ `r < P` ⇒ `P − r < P`) ⇒ `q − k = ˣQ_P`."

*Faithfulness:* `CORRECTED` in the same point (`k`). With the right `k` this is immediate from
`x = P(q − k) + (kP + a − q)`, the last term being a digit; the notebook's computation with `R = ^{q−a}R_P` is the
same thing and fails only for `R = 0`, the case in which its `k` is one too many (`P = 3`, `x = 3`: `q = 1`, the
page's `k = 1`, `q − k = 0`, but `ˣQ_P = 1`). -/
theorem quot_sub_k {P : ℕ} (hP : 1 < P) (x : ℕ) :
    (x - A P x) / (P - 1) - kOf P (A P x) ((x - A P x) / (P - 1)) = x / P := by
  obtain ⟨hk1, hk2, hk3⟩ := kOf_spec (q := (x - A P x) / (P - 1)) hP (A_lt hP x)
  set q := (x - A P x) / (P - 1) with hq
  set k := kOf P (A P x) q with hk
  have hx := x_eq_A_add hP x
  rw [← hq] at hx
  have e : x = P * (q - k) + (k * P + A P x - q) := by
    conv_lhs => rw [hx]
    zify [hk1, hk2, show 1 ≤ P by omega]
    ring
  conv_rhs => rw [e]
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]

/-- `ᴾE_{⌊x} = ˣQ_P + ᴾE_{⌊ˣQ_P}`, which line 3481–3483 uses ("`ˣQ_{P−1} − ˣQ_P − ᴾE_{⌊ˣQ_P}` …
`= ˣQ_{P−1} − ᴾE_{⌊x}`"). From the notebook's own formula `S_P = x − E_{⌊x}(P − 1)` at `x` and at `ˣQ_P`. -/
theorem E_factorial_step {P : ℕ} (hP : P.Prime) (x : ℕ) :
    multiplicity P x ! = x / P + multiplicity P (x / P)! := by
  have h1 := E_factorial hP x
  have h2 := E_factorial hP (x / P)
  have h3 := S_div_add_mod hP.one_lt x
  have h4 := Nat.div_add_mod x P
  have hP1 : 0 < P - 1 := by have := hP.two_le; omega
  apply Nat.eq_of_mul_eq_mul_left hP1
  obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h1 h2 ⊢
  rw [add_mul, one_mul] at h4
  rw [mul_add]
  omega

/-- **Formula (i) (notebook lines 3481–3488, `page87.jpg`).** "∴ `ˣS_P = a + (P − 1)(ˣQ_{P−1} − ˣQ_P − ᴾE_{⌊ˣQ_P})`
`= a + (P − 1)(ˣQ_{P−1} − ᴾE_{⌊x})`. We can obtain it thus too: We know `ᴾE_{⌊x} = (x − ˣS_P)/(P − 1)` ⇒
`ˣS_P = x − (P − 1)(ᴾE_{⌊x})` ⇒ `ˣS_P = a + x − a − (P − 1)(ᴾE_{⌊x}) = a + (P − 1)((x − a)/(P − 1) − ᴾE_{⌊x})`
`= a + (P − 1)(ˣQ_{P−1} − ᴾE_{⌊x})` … (i)".

*Faithfulness:* `CORRECTED` in the last step only. The form with `(x − a)/(P − 1)` is proved by the notebook's
second derivation. The last step, `(x − a)/(P − 1) = ˣQ_{P−1}`, holds unless `P − 1` divides `x` (next two
theorems). -/
theorem formula_i {P : ℕ} (hP : P.Prime) (x : ℕ) :
    S P x + (P - 1) * multiplicity P x ! = A P x + (P - 1) * ((x - A P x) / (P - 1)) := by
  have h1 := E_factorial hP x
  have h2 := x_eq_A_add hP.one_lt x
  rw [mul_comm ((x - A P x) / (P - 1))] at h2
  omega

/-- The same reached the first way (lines 3478–3481): through `q − k = ˣQ_P`. -/
theorem formula_i_first_way {P : ℕ} (hP : P.Prime) (x : ℕ) :
    S P x + (P - 1) * (x / P + multiplicity P (x / P)!)
      = A P x + (P - 1) * ((x - A P x) / (P - 1)) := by
  rw [← E_factorial_step hP x]
  exact formula_i hP x

/-- `(x − a)/(P − 1)` is `ˣQ_{P−1}` when `P − 1` does not divide `x`: then (i) holds as written. -/
theorem formula_i_as_written {P : ℕ} (hP : P.Prime) {x : ℕ} (hx : 0 < x) (h : ¬ (P - 1 ∣ x)) :
    S P x + (P - 1) * multiplicity P x ! = A P x + (P - 1) * (x / (P - 1)) := by
  have hf := formula_i hP x
  have hA : A P x = x % (P - 1) := by
    rw [A_eq hP.one_lt hx]
    simp [h]
  have hq : (x - A P x) / (P - 1) = x / (P - 1) := by
    rw [hA]
    have h1 := Nat.div_add_mod x (P - 1)
    have h2 : x - x % (P - 1) = (P - 1) * (x / (P - 1)) := by omega
    rw [h2, Nat.mul_div_cancel_left _ (by have := hP.two_le; omega)]
  rw [hq] at hf
  exact hf

/-- **(i) as written fails when `P − 1` divides `x`:** `P = 3`, `x = 2`: `ˣS_3 = 2`, `a = 2`, `ˣQ_2 = 1`,
`³E_{⌊2} = 0`, and `a + (P − 1)(ˣQ_{P−1} − ᴾE_{⌊x}) = 4`. (There `(x − a)/(P − 1) = ˣQ_{P−1} − 1`, as the
notebook itself writes at line 3457.) -/
theorem formula_i_as_written_false :
    S 3 2 + (3 - 1) * multiplicity 3 2 ! ≠ A 3 2 + (3 - 1) * (2 / (3 - 1)) := by
  have h0 : multiplicity 3 2 ! = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
  rw [S_of_lt (by norm_num) (by norm_num), A_of_lt (by norm_num), h0]
  norm_num

/-! ## Two numbers with the same `S_P` (lines 3492–3498; `page87.jpg`) -/

/-- **Notebook lines 3492–3498 (`page87.jpg`).** "Let `x > y`; Then, Again, if `P − 1 = F(x − y)`, `ʸA_P = ˣA_P = a`.
`ʸS_P = a + (P − 1)(ʸQ_{P−1} − ᴾE_{⌊y})` … (ii). Sub (ii) from (i), ∴ `ˣS_P − ʸS_P = (P − 1)(ˣQ_{P−1} − ʸQ_{P−1} −
(ᴾE_{⌊x/⌊y}))`. If `ˣS_P = ʸS_P`, it implies that … `(x − y)/(P − 1) = ᴾE_{⌊x/⌊y}`."

If `x ≥ y` have the same digit sum in base `P`, then `x − y = (P − 1)·ᴾE_{⌊x/⌊y}`. (That `P − 1` divides `x − y`
then follows; it need not be assumed.)

*Faithfulness:* `FAITHFUL`. Subtract `S_P = x − (P − 1)E_{⌊x}` for `y` from the same for `x`; law 2 for the
quotient of the factorials. -/
theorem same_S_imp {P : ℕ} (hP : P.Prime) {x y : ℕ} (hyx : y ≤ x) (h : S P x = S P y) :
    (P - 1) * multiplicity P (x ! / y !) = x - y := by
  have hx := E_factorial hP x
  have hy := E_factorial hP y
  rw [law_2 hP (Nat.factorial_ne_zero x) (Nat.factorial_dvd_factorial hyx), Nat.mul_sub]
  omega

/-! ## Carrying `S_P` out n times (lines 3500–3508; `page87.jpg`) -/

/-- **Notebook lines 3500–3508 (`page87.jpg`).** "Now, `ˣS_P = a + (P − 1)(ˣQ_{P−1} − ᴾE_{⌊x})` ∴
`ˣ_2S_P = a + (P − 1)(^{ˣS_P}Q_{P−1} − ᴾE_{⌊ˣS_P}) = a + (P − 1)(ˣQ_{P−1} − ᴾE_{⌊x} − ᴾE_{⌊ˣS_P})` (∵
`^{ˣS_P}Q_{P−1} = ˣQ_{P−1} − ᴾE_{⌊x}`) … Similarly,
`ˣ_nS_P = a + (P − 1)(ˣQ_{P−1} − ᴾE_{⌊x ⌊ˣS_P … ⌊ˣ_{n−1}S_P})`."

Without subtraction: `x = ˣ_nS_P + (P − 1)(ᴾE_{⌊x} + ᴾE_{⌊ˣS_P} + … + ᴾE_{⌊ˣ_{n−1}S_P})`.

*Faithfulness:* `FAITHFUL, DETAIL ADDED` ("Similarly" is an induction on `n`). -/
theorem Sn_formula {P : ℕ} (hP : P.Prime) (x n : ℕ) :
    (P - 1) * ∑ j ∈ range n, multiplicity P (Sn P j x)! + Sn P n x = x := by
  induction n with
  | zero => simp [Sn]
  | succ n ih =>
    have hstep : Sn P (n + 1) x = S P (Sn P n x) := Function.iterate_succ_apply' (S P) n x
    have hE := E_factorial hP (Sn P n x)
    rw [Finset.sum_range_succ, mul_add, hstep]
    omega

/-- **Notebook line 3508 (`page87.jpg`).** "Now after certain n, `ˣ_nS_P = a`. ∴
`ˣQ_{P−1} = ᴾE_{⌊x ⌊ˣS_P ⌊ˣ_2S_P … ⌊ˣ_{n−1}S_P}`, when `ˣ_nS_P = a`
`= Σ ˣQ_{Pⁿ} + Σ ^{ˣS_P}Q_{Pⁿ} + … + Σ ^{ˣ_{n−1}S_P}Q_{Pⁿ}`."

*Faithfulness:* `FAITHFUL` (with `(x − a)/(P − 1)` for `ˣQ_{P−1}`, as in (i)). -/
theorem Sn_eq_A_imp {P : ℕ} (hP : P.Prime) {x n : ℕ} (h : Sn P n x = A P x) :
    ∑ j ∈ range n, multiplicity P (Sn P j x)! = (x - A P x) / (P - 1) := by
  have hf := Sn_formula hP x n
  rw [h] at hf
  have hP1 : 0 < P - 1 := by have := hP.two_le; omega
  have hx : x - A P x = (P - 1) * ∑ j ∈ range n, multiplicity P (Sn P j x)! := by omega
  rw [hx, Nat.mul_div_cancel_left _ hP1]

/-- **Notebook line 3508 (`page87.jpg`).** "When `ˣS_P = a`, `ˣQ_{P−1} = ᴾE_{⌊x} = Σ ˣQ_{Pⁿ}`."

*Faithfulness:* `FAITHFUL` (the case `n = 1`; same remark on `ˣQ_{P−1}`). -/
theorem S_eq_A_imp {P : ℕ} (hP : P.Prime) {x : ℕ} (h : S P x = A P x) :
    multiplicity P x ! = (x - A P x) / (P - 1) := by
  have := Sn_eq_A_imp hP (x := x) (n := 1) h
  simpa [Sn] using this

end Rediscovery.V2.DigitSums
