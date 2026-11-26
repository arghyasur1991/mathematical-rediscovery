import Mathlib
import Rediscovery.Volume1.Ch5_Sec4_FactorialRemainders
import Rediscovery.Volume2.L3431_QuadraticCharacter

/-!
# Volume 3, lines 23–290: "Derivation of `q^((P−1)/2) R_P`, where `q` is odd prime" (Chapter 1)

Notebook: `diary/volume_3/advanced_mathematics.md` lines 23–290. Scans `diary3/page1.jpg` … `page6.jpg` were
all read (printed dates Friday 1 January to Wednesday 13 January 1999; the printed dates are the planner's,
not the dates of writing).

## What the passage does

`q^((P−1)/2)` leaves remainder `1` or `P − 1` on division by an odd prime `P` (Euler's criterion); which of
the two is, in modern notation, the Legendre symbol `(q/P)`. Volume 2 ended with a congruence for `q^{qn}`
in factorials, equation (ii) there, and a closed formula stated "Without proof", which is false as written
(Volume 2 file `L3431_QuadraticCharacter.lean`). **This passage is the derivation.** It starts from that
congruence ("We know, (from prev. diary) that … (i)"), chooses `n` so that `qn` is as close as possible to
`(P−1)/2`, pairs the factorials `⌊T_m` so that each pair is `±1` by Wilson's theorem, and reaches

  `q^((P−1)/2) R_P = (−1)^{(q−1)(P−1)/4 + (q−1)(q+1)/8 + S}`,  `S = a₁ + a₂ + … + a_{(q−1)/2}`  … (1)

where `a_m < q` is the number with `q = F(a_m P − m)`. This is the true formula (it corrects the one in
Volume 2 in both places where that one is wrong).

**In modern terms (1) is the law of quadratic reciprocity** (stated by Euler 1783 and Legendre 1785, proved
by Gauss 1796) in Euler's form: `S` depends only on the remainder of `P` on division by `q`, so (1) says that
`(q/P)` depends only on the remainders of `P` on division by `q` and by `4` (lines 285–290). To pass to the
usual form `(q/P) = (−1)^{(q−1)(P−1)/4} (P/q)` one needs `(P/q) = (−1)^{(q−1)(q+1)/8 + S}`, a form of Gauss's
lemma; the notebook works towards that under "To find S" (lines 294–363 and 1705–1878).

## What is machine-checked here, and how it differs from the page

Everything in Case I (`r = ᴾR_q` odd) is proved by the notebook's own steps, from equation (i) and Wilson's
theorem (through Volume 1's `(⌊(P−1−a) · ⌊a) R_P = −(−1)ᵃ`). Two things are not as on the page:

* **A sign is dropped on the page** (line 135–139): `⌊((P−r)/2) · ⌊((P−1)/2)` is replaced by
  `1 / [((P−1)/2)((P−3)/2)…((P−r+2)/2)]`, which takes `(⌊((P−1)/2))²` to be `1`; it is `(−1)^((P+1)/2)`. So the
  intermediate result "`q^((P−1)/2) R_P = t₁`" is false when `P` leaves remainder 1 on division by 4
  (`t1_as_written_false`: `q = 3`, `P = 13`). The final formula of the page (line 183) is nevertheless the
  right one: with the sign restored, the simplification that the page leaves out ("Simplifying more and
  removing confined even and odd quantities, we can find the following"; the attempt at it is struck out)
  gives exactly line 183 (`caseI_line_140`).
* **The list in the proof that `(−1)^{K₁}` is constant** (lines 259–271) is shifted by one ("b₁ = 1 or q …");
  the value it then gives, `(−1)^{(q−1)(q+1)/8 − 1}`, is the right one (`K1_parity`).

Case II (`r` even) is only sketched on the page ("It can be similarly proved"); see the section on it below.

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `ᵃR_b` | remainder of `a` on division by `b` | `a % b`; "inside `[ ]_P`": arithmetic in `ZMod P` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `⌊x` | factorial of `x` | `x !` |
| `a_m` (`1 ≤ m < q`) | the number below `q` with `q = F(a_m P − m)` | `a m`, with `IsMultipleSeries P q a` (Volume 2) |
| `(a_m P − m)/q` | | `N P q a m` (Volume 2) |
| `r` | `ᴾR_q` in Case I (odd); `q − ᴾR_q` in Case II | `2 * j + 1` |
| `n` | `(P − r)/(2q)` in Case I | `n`, with `P = 2 * q * n + (2 * j + 1)` |
| `T_m` | `(a_m P − m)/q − n` | `T P q a n m` |
| `S` | `a₁ + … + a_{(q−1)/2}` | `S1 a k` with `q = 2k + 1` |
| `K₁` | `Σ_{m=1}^{(r−1)/2} a_m + Σ_{m=r+1}^{(q+r)/2−1} a_m` | `K1 a j c` |
| `t` | `(−1)^{S + (q−1)(3q−1)/8}` | the power of `−1` with exponent `∑ m ∈ Icc 1 k, (N m + 1)` |
-/

namespace Rediscovery.V3.QuadChar


-- Lean would otherwise find "ZMod P has more than one element" through a detour (the additive group of
-- ZMod P is simple), which drags in facts about cyclic groups. Switching that instance off here makes Lean
-- use the direct fact (P > 1). It changes no statement and no proof step.
attribute [-instance] ZMod.instIsSimpleAddGroup

open Finset Nat
open Rediscovery.V2.QuadChar (IsMultipleSeries N mul_N_add N_lt formula_ii_odd prod_pairs_odd
  prod_pairs_even)

variable {P q : ℕ} {a : ℕ → ℕ}

/-- Powers of `−1` with exponents of the same parity are equal: what the notebook means by "as a power of
(−1)" and by "removing confined even and odd quantities". -/
theorem neg_one_pow_congr {R : Type*} [Ring R] {m n : ℕ} (h : m % 2 = n % 2) :
    (-1 : R) ^ m = (-1) ^ n := by
  rw [neg_one_pow_eq_pow_mod_two m, neg_one_pow_eq_pow_mod_two n, h]

/-! ## The numbers `a_m` -/

/-- `a_m P` leaves remainder `m` on division by `q`: the definition "`q = F(a_m P − m)`". -/
theorem a_mul_mod (hq : q < P) (h : IsMultipleSeries P q a) {m : ℕ} (hm0 : 0 < m) (hm : m < q) :
    a m * P % q = m := by
  rw [← mul_N_add hq h hm0 hm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]

theorem coprime_q_P (hP : P.Prime) (hq0 : 0 < q) (hq : q < P) : Nat.Coprime q P :=
  Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hP).mpr (Nat.not_dvd_of_pos_of_lt hq0 hq))

/-- The step the notebook uses three times (lines 69–74, 110–115, 242–249): if `q = F(sP − P)`, that is
`q = F(s − 1)`, and `s` lies between `2` and `2q − 2`, then `s = q + 1`. ("∵ a_t < q".) -/
theorem eq_q_add_one (hP : P.Prime) (hq1 : 1 < q) (hq : q < P) {s : ℕ} (h2 : 2 ≤ s) (hs : s + 2 ≤ 2 * q)
    (hmod : s * P % q = P % q) : s = q + 1 := by
  have hcop := coprime_q_P hP (by omega) hq
  have h1 : s * P ≡ 1 * P [MOD q] := by rw [Nat.ModEq, one_mul]; exact hmod
  have h3 : s ≡ 1 [MOD q] := Nat.ModEq.cancel_right_of_coprime hcop h1
  rw [Nat.ModEq, Nat.mod_eq_of_lt hq1] at h3
  rcases Nat.lt_or_ge s q with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h3
    omega
  · have h4 : (s - q) % q = 1 := by rw [← Nat.mod_eq_sub_mod hge]; exact h3
    rw [Nat.mod_eq_of_lt (by omega)] at h4
    omega

/-- The numbers `a_m` are different for different `m`. -/
theorem a_injective (hq : q < P) (h : IsMultipleSeries P q a) {m m' : ℕ} (hm0 : 0 < m) (hm : m < q)
    (hm0' : 0 < m') (hm' : m' < q) (heq : a m = a m') : m = m' := by
  rw [← a_mul_mod hq h hm0 hm, ← a_mul_mod hq h hm0' hm', heq]

/-- **Notebook line 120.** "Again, a_r = 1 ∵ q = F(1·P − r)." -/
theorem a_rem (hP : P.Prime) (hq1 : 1 < q) (hq : q < P) (h : IsMultipleSeries P q a) {r : ℕ}
    (hr0 : 0 < r) (hr : r < q) (hPr : P % q = r) : a r = 1 := by
  have hcop := coprime_q_P hP (by omega) hq
  have h1 : a r * P ≡ 1 * P [MOD q] := by
    rw [Nat.ModEq, one_mul, a_mul_mod hq h hr0 hr, hPr]
  have h3 : a r ≡ 1 [MOD q] := Nat.ModEq.cancel_right_of_coprime hcop h1
  rw [Nat.ModEq, Nat.mod_eq_of_lt hq1, Nat.mod_eq_of_lt (h.lt r hr0 hr)] at h3
  exact h3

/-- **Notebook lines 69–74 and 242–252.** "a_m + a_{r−m} = q + 1 (∵ q = F(a_m P − m) = F(a_{r−m} P − r + m)
⇒ q = F(P(a_m + a_{r−m}) − r) = F(r(a_m + a_{r−m} − 1)) = F(a_m + a_{r−m} − 1) ∴ a_m + a_{r−m} = q + 1
(∵ a_t < q)). Again when m > r, a_m + a_{q+r−m} = q + 1 (Similar reason)."

Both in one statement: if `m + m'` leaves the remainder of `P` on division by `q`, then
`a_m + a_{m'} = q + 1`. Here `P` may leave any remainder; the notebook's `r` is `ᴾR_q`.

*Faithfulness: FAITHFUL. The notebook's chain of "= F(…)"; its last step "∵ a_t < q" is `eq_q_add_one`.
(The notebook replaces `P` by `r` inside `F( )` where this proof keeps `P`; it is the same step.)* -/
theorem a_add_a_complement (hP : P.Prime) (hq1 : 1 < q) (hq : q < P) (h : IsMultipleSeries P q a)
    {m m' : ℕ} (hm0 : 0 < m) (hm : m < q) (hm0' : 0 < m') (hm' : m' < q)
    (hsum : (m + m') % q = P % q) : a m + a m' = q + 1 := by
  have e1 := mul_N_add hq h hm0 hm
  have e2 := mul_N_add hq h hm0' hm'
  have b1 := h.pos m hm0 hm
  have b2 := h.lt m hm0 hm
  have b1' := h.pos m' hm0' hm'
  have b2' := h.lt m' hm0' hm'
  refine eq_q_add_one hP hq1 hq (by omega) (by omega) ?_
  -- (a_m + a_{m'}) P = q (…) + (m + m')
  have h3 : (a m + a m') * P = q * (N P q a m + N P q a m') + (m + m') := by
    rw [add_mul, mul_add]
    omega
  rw [h3, Nat.mul_add_mod, hsum]

/-! ## Factorials "inside `[ ]_P`" -/

/-- `⌊(h + j) = ⌊h · (h+1)(h+2)…(h+j)`. -/
theorem factorial_add_eq_prod (h j : ℕ) : (h + j)! = h ! * ∏ i ∈ Icc 1 j, (h + i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc, ← ih, ← add_assoc, Nat.factorial_succ]
    ring

/-- **Notebook lines 92–93.** "∴ ⌊T_m ⌊T_n = ⌊T_m ⌊(P − T_m) = ⌊T_m ⌊(P−1−T_m) (P − T_m) =
(−1)^{T_m − 1} (−T_m)", for a pair with `T_m + T_n = P`. (`+ 1` for the page's `− 1` in the exponent, to stay
among the whole numbers; the two powers of `−1` are equal.)

*Faithfulness: FAITHFUL. The notebook's two steps; the second is Volume 1, page 46,
"(⌊(P−1−a) · ⌊a) R_P = −(−1)ᵃ", which comes from Wilson's theorem.* -/
theorem pair_sum_P (hP : P.Prime) {t t' : ℕ} (hsum : t + t' = P) (ht : t < P) :
    ((t ! : ℕ) : ZMod P) * ((t' ! : ℕ) : ZMod P) = (-1) ^ (t + 1) * (-(t : ZMod P)) := by
  -- ⌊(P − t) = (P − t) · ⌊(P − 1 − t)
  have ht'eq : t' = (P - 1 - t) + 1 := by omega
  have h1 : ((t' ! : ℕ) : ZMod P) = (((P - 1 - t) + 1 : ℕ) : ZMod P) * (((P - 1 - t)! : ℕ) : ZMod P) := by
    rw [ht'eq, Nat.factorial_succ, Nat.cast_mul]
  -- P − t leaves the remainder of −t
  have h2 : (((P - 1 - t) + 1 : ℕ) : ZMod P) = -(t : ZMod P) := by
    have h4 : (((P - 1 - t) + 1 + t : ℕ) : ZMod P) = 0 := by
      rw [show (P - 1 - t) + 1 + t = P by omega]
      exact ZMod.natCast_self P
    push_cast at h4 ⊢
    linear_combination h4
  -- Volume 1, page 46
  have h5 := Rediscovery.V1.Ch5.factorial_pred_sub_mul_factorial hP (a := t) (by omega)
  rw [h1, h2, pow_succ]
  linear_combination (-(t : ZMod P)) * h5

/-- **Notebook lines 105–106.** "Here T_m + T_n = P − 1 ∴ ⌊T_m ⌊T_n = (−1)^{T_m − 1}."

*Faithfulness: FAITHFUL (Volume 1, page 46).* -/
theorem pair_sum_pred (hP : P.Prime) {t t' : ℕ} (hsum : t + t' = P - 1) :
    ((t ! : ℕ) : ZMod P) * ((t' ! : ℕ) : ZMod P) = (-1) ^ (t + 1) := by
  have h5 := Rediscovery.V1.Ch5.factorial_pred_sub_mul_factorial hP (a := t) (by omega)
  rw [show P - 1 - t = t' by omega] at h5
  rw [pow_succ]
  linear_combination h5

/-! ## Case I: `ᴾR_q = r` odd, `n = (P − r)/(2q)` (lines 46–183) -/

/-- **Notebook lines 50–54.** `T_m = (a_m P − m)/q − (P − r)/(2q) = (P(2a_m − 1) + r − 2m)/(2q)`: the numbers
whose factorials stand on the right of (i) once `n` is chosen. -/
def T (P q : ℕ) (a : ℕ → ℕ) (n m : ℕ) : ℕ := N P q a m - n

/-- The standing assumptions of Case I. `q = 2(j + c + 1) + 1` is odd and at least 3; `r = 2j + 1` is the
(odd) remainder of `P` on division by `q`; `n = (P − r)/(2q)`. The number `c + 1` is `(q − r)/2`. -/
structure CaseI (P q : ℕ) (a : ℕ → ℕ) (j c n : ℕ) : Prop where
  prime : P.Prime
  lt : q < P
  series : IsMultipleSeries P q a
  hq : q = 2 * (j + c + 1) + 1
  hP : P = 2 * q * n + (2 * j + 1)

namespace CaseI

variable {j c n : ℕ}

theorem rem (h : CaseI P q a j c n) : P % q = 2 * j + 1 := by
  have h1 := h.hP
  have h2 := h.hq
  rw [h1, show 2 * q * n + (2 * j + 1) = q * (2 * n) + (2 * j + 1) by ring, Nat.mul_add_mod,
    Nat.mod_eq_of_lt (by omega)]

/-- `n` is not more than any `(a_m P − m)/q`, so equation (i) may be used with this `n`; and
`q T_m + m + q n = a_m P`. -/
theorem T_spec (h : CaseI P q a j c n) {m : ℕ} (hm0 : 0 < m) (hm : m < q) :
    n ≤ N P q a m ∧ q * T P q a n m + m + q * n = a m * P := by
  have e := mul_N_add h.lt h.series hm0 hm
  have hpos := h.series.pos m hm0 hm
  have hge : P ≤ a m * P := Nat.le_mul_of_pos_left P hpos
  have hP := h.hP
  have hn : n ≤ N P q a m := by
    by_contra hc
    have h1 : q * (N P q a m + 1) ≤ q * n := Nat.mul_le_mul_left q (by omega)
    have h2 : q * (N P q a m + 1) = q * N P q a m + q := by ring
    have h3 : 2 * q * n = 2 * (q * n) := by ring
    omega
  refine ⟨hn, ?_⟩
  unfold T
  have h4 : q * (N P q a m - n) + q * n = q * N P q a m := by
    rw [← mul_add, Nat.sub_add_cancel hn]
  omega

/-- **Notebook lines 50–54:** `2q T_m = P(2a_m − 1) + r − 2m`, without the subtractions. -/
theorem two_q_T (h : CaseI P q a j c n) {m : ℕ} (hm0 : 0 < m) (hm : m < q) :
    2 * (q * T P q a n m) + 2 * m + P = 2 * (a m * P) + (2 * j + 1) := by
  have h1 := (h.T_spec hm0 hm).2
  have h2 := h.hP
  have h3 : 2 * q * n = 2 * (q * n) := by ring
  omega

theorem T_lt (h : CaseI P q a j c n) {m : ℕ} (hm0 : 0 < m) (hm : m < q) : T P q a n m < P :=
  lt_of_le_of_lt (Nat.sub_le _ _) (N_lt h.lt h.series hm0 hm)

/-- **Notebook lines 80–89.** "Thus when m < r, we've the following complementary pairs … (∵ m + n = r) …
and T_m + T_n = (Pq + 0)/q = P (∵ a_m + a_n − 1 = q, m + n = r)."

*Faithfulness: FAITHFUL.* -/
theorem T_add_T_low (h : CaseI P q a j c n) {m : ℕ} (hm0 : 0 < m) (hm : m < 2 * j + 1) :
    T P q a n m + T P q a n (2 * j + 1 - m) = P := by
  have hq := h.hq
  have hq1 : 1 < q := by omega
  have hr := h.rem
  have hmq : m < q := by omega
  have hm' : 2 * j + 1 - m < q := by omega
  have hm0' : 0 < 2 * j + 1 - m := by omega
  have hsum := a_add_a_complement h.prime hq1 h.lt h.series hm0 hmq hm0' hm'
    (by rw [hr, show m + (2 * j + 1 - m) = 2 * j + 1 by omega, Nat.mod_eq_of_lt (by omega)])
  have t1 := h.two_q_T hm0 hmq
  have t2 := h.two_q_T hm0' hm'
  -- 2q (T_m + T_n) = 2 q P
  have h3 : (a m + a (2 * j + 1 - m)) * P = a m * P + a (2 * j + 1 - m) * P := by ring
  rw [hsum] at h3
  have h4 : (q + 1) * P = q * P + P := by ring
  have h5 : q * (T P q a n m + T P q a n (2 * j + 1 - m))
      = q * T P q a n m + q * T P q a n (2 * j + 1 - m) := by ring
  have h6 : q * (T P q a n m + T P q a n (2 * j + 1 - m)) = q * P := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) h6

/-- **Notebook lines 97–105.** "When m, n > r, we've the following pairs … (∵ m + n = q + r). Here
T_m + T_n = (Pq − q)/q = P − 1 (∵ a_m + a_n − 1 = q, m + n = q + r)."

*Faithfulness: FAITHFUL.* -/
theorem T_add_T_high (h : CaseI P q a j c n) {m : ℕ} (hm0 : 2 * j + 1 < m) (hm : m < q) :
    T P q a n m + T P q a n (q + (2 * j + 1) - m) = P - 1 := by
  have hq := h.hq
  have hq1 : 1 < q := by omega
  have hr := h.rem
  have hm' : q + (2 * j + 1) - m < q := by omega
  have hm0' : 0 < q + (2 * j + 1) - m := by omega
  have hsum := a_add_a_complement h.prime hq1 h.lt h.series (by omega) hm hm0' hm'
    (by rw [hr, show m + (q + (2 * j + 1) - m) = 2 * j + 1 + q by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)])
  have t1 := h.two_q_T (by omega) hm
  have t2 := h.two_q_T hm0' hm'
  have h3 : (a m + a (q + (2 * j + 1) - m)) * P = a m * P + a (q + (2 * j + 1) - m) * P := by ring
  rw [hsum] at h3
  have h4 : (q + 1) * P = q * P + P := by ring
  have h5 : q * (T P q a n m + T P q a n (q + (2 * j + 1) - m) + 1)
      = q * T P q a n m + q * T P q a n (q + (2 * j + 1) - m) + q := by ring
  have h6 : q * (T P q a n m + T P q a n (q + (2 * j + 1) - m) + 1) = q * P := by omega
  have h7 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) h6
  omega

/-- **Notebook lines 120–121.** "Again, a_r = 1 ∵ q = F(1·P − r) ∴ T_r = (P − r)/(2q)" `= n`.

*Faithfulness: FAITHFUL.* -/
theorem T_r (h : CaseI P q a j c n) : T P q a n (2 * j + 1) = n := by
  have hq := h.hq
  have har := a_rem h.prime (by omega) h.lt h.series (r := 2 * j + 1) (by omega) (by omega) h.rem
  have t1 := (h.T_spec (m := 2 * j + 1) (by omega) (by omega)).2
  rw [har, one_mul] at t1
  have h2 := h.hP
  have h3 : 2 * q * n = 2 * (q * n) := by ring
  have h4 : q * T P q a n (2 * j + 1) = q * n := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) h4

/-- **Notebook lines 108–118.** "When we assemble all the pairs we find ⌊T_r and ⌊T_{(q+r)/2} sitting
isolated. Now q = F(a_{(q+r)/2} P − (q+r)/2) = F(2aP − r) where a = a_{(q+r)/2} = F((2a − 1)P + P − r) = F(2a − 1)
(∵ q = F(P − r)) ∵ a < q, obviously q = 2a − 1 or, a = (q+1)/2. ∴ T_{(q+r)/2} = (Pq + r − q − r)/(2q) =
(P−1)/2." Here `(q + r)/2 = 2j + c + 2`.

*Faithfulness: FAITHFUL (the number `(q+r)/2` is its own partner in the pairing `m + n = q + r`).* -/
theorem T_mid (h : CaseI P q a j c n) : 2 * T P q a n (2 * j + c + 2) + 1 = P := by
  have hq := h.hq
  have h1 := h.T_add_T_high (m := 2 * j + c + 2) (by omega) (by omega)
  rw [show q + (2 * j + 1) - (2 * j + c + 2) = 2 * j + c + 2 by omega] at h1
  have := h.prime.two_le
  omega

/-- **Notebook line 130.** "Inside [ ]_P, T_m becomes (r − 2m)/(2q)": `2q T_m` leaves the remainder of
`r − 2m`.

*Faithfulness: FAITHFUL.* -/
theorem two_q_T_cast (h : CaseI P q a j c n) {m : ℕ} (hm0 : 0 < m) (hm : m < q) :
    2 * (q : ZMod P) * (T P q a n m : ZMod P) + 2 * (m : ZMod P) = ((2 * j + 1 : ℕ) : ZMod P) := by
  have h1 := congrArg (fun x : ℕ => (x : ZMod P)) (h.two_q_T hm0 hm)
  simp only [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero, mul_zero, add_zero, zero_add,
    Nat.cast_ofNat] at h1
  push_cast
  linear_combination h1

/-- The exponent `k` of the notebook (line 128), with `+ 1` for its `− 1`:
`Σ_{m=1}^{(r−1)/2} (T_m + 1) + Σ_{m=r+1}^{(q+r)/2−1} (T_m + 1)`. Here `r + 1 = 2j + 2` and
`(q+r)/2 = 2j + c + 2`. -/
def kExp (P q : ℕ) (a : ℕ → ℕ) (j c n : ℕ) : ℕ :=
  ∑ m ∈ Icc 1 j, (T P q a n m + 1) + ∑ m ∈ Ico (2 * j + 2) (2 * j + c + 2), (T P q a n m + 1)

/-- **Notebook lines 126–128: the right side of (i) with the pairs put together.** "∴ R.H.S = t ⌊((P−r)/2)
⌊((P−1)/2) ⌊((P−r)/2q) / ⌊((P−r)/2q) · (−T₁)(−T₂)…(−T_{(r−1)/2}) · (−1)^k where k = Σ_{m=1}^{(r−1)/2} (T_m − 1) +
Σ_{m=r+1}^{(q+r)/2−1} (T_m − 1)."

The product of all the `⌊T_m`, `1 ≤ m < q`.

*Faithfulness: FAITHFUL, DETAIL ADDED ("when we assemble all the pairs" is a regrouping of the product,
done here with Volume 2's two pairing lemmas).* -/
theorem prod_T_factorial (h : CaseI P q a j c n) :
    ∏ m ∈ Ico 1 q, (((T P q a n m)! : ℕ) : ZMod P)
      = (-1) ^ kExp P q a j c n * (∏ m ∈ Icc 1 j, (-(T P q a n m : ZMod P)))
        * ((n ! : ℕ) : ZMod P) * ((((P - 1) / 2)! : ℕ) : ZMod P) := by
  have hq := h.hq
  set F : ℕ → ZMod P := fun m => (((T P q a n m)! : ℕ) : ZMod P) with hF
  -- split at r
  have s1 : ∏ m ∈ Ico 1 q, F m = (∏ m ∈ Ico 1 (2 * j + 1), F m) * ∏ m ∈ Ico (2 * j + 1) q, F m :=
    (Finset.prod_Ico_consecutive F (by omega) (by omega)).symm
  have s2 : ∏ m ∈ Ico (2 * j + 1) q, F m = F (2 * j + 1) * ∏ m ∈ Ico (2 * j + 1 + 1) q, F m :=
    Finset.prod_eq_prod_Ico_succ_bot (by omega) F
  -- the pairs below r
  have s3 : ∏ m ∈ Ico 1 (2 * j + 1), F m = ∏ m ∈ Icc 1 j, (F m * F (2 * j + 1 - m)) :=
    prod_pairs_odd F j
  -- the pairs above r, and the middle term
  have s4 : ∏ m ∈ Ico (2 * j + 1 + 1) q, F m
      = (∏ x ∈ Ico 1 (c + 1), (F (x + (2 * j + 1)) * F (2 * (c + 1) - x + (2 * j + 1))))
        * F (c + 1 + (2 * j + 1)) := by
    have h1 := Finset.prod_Ico_add' F 1 (2 * (c + 1)) (2 * j + 1)
    rw [show 1 + (2 * j + 1) = 2 * j + 1 + 1 by ring, show 2 * (c + 1) + (2 * j + 1) = q by omega] at h1
    rw [← h1]
    exact prod_pairs_even (fun x => F (x + (2 * j + 1))) (by omega)
  -- each pair below r
  have p1 : ∀ m ∈ Icc 1 j, F m * F (2 * j + 1 - m)
      = (-1) ^ (T P q a n m + 1) * (-(T P q a n m : ZMod P)) := by
    intro m hm
    have hm' := mem_Icc.mp hm
    exact pair_sum_P h.prime (h.T_add_T_low (by omega) (by omega)) (h.T_lt (by omega) (by omega))
  -- each pair above r
  have p2 : ∀ x ∈ Ico 1 (c + 1), F (x + (2 * j + 1)) * F (2 * (c + 1) - x + (2 * j + 1))
      = (-1) ^ (T P q a n (x + (2 * j + 1)) + 1) := by
    intro x hx
    have hx' := mem_Ico.mp hx
    have hsum := h.T_add_T_high (m := x + (2 * j + 1)) (by omega) (by omega)
    rw [show q + (2 * j + 1) - (x + (2 * j + 1)) = 2 * (c + 1) - x + (2 * j + 1) by omega] at hsum
    exact pair_sum_pred h.prime hsum
  -- the two isolated terms
  have i1 : F (2 * j + 1) = ((n ! : ℕ) : ZMod P) := by
    simp only [hF]
    rw [h.T_r]
  have i2 : F (c + 1 + (2 * j + 1)) = ((((P - 1) / 2)! : ℕ) : ZMod P) := by
    simp only [hF]
    have hm := h.T_mid
    rw [show c + 1 + (2 * j + 1) = 2 * j + c + 2 by ring,
      show T P q a n (2 * j + c + 2) = (P - 1) / 2 by omega]
  -- the pairs above r, indexed by m = x + r
  have s5 : ∏ x ∈ Ico 1 (c + 1), (-1 : ZMod P) ^ (T P q a n (x + (2 * j + 1)) + 1)
      = ∏ m ∈ Ico (2 * j + 2) (2 * j + c + 2), (-1 : ZMod P) ^ (T P q a n m + 1) := by
    have h1 := Finset.prod_Ico_add' (fun m => (-1 : ZMod P) ^ (T P q a n m + 1)) 1 (c + 1) (2 * j + 1)
    rw [show 1 + (2 * j + 1) = 2 * j + 2 by ring, show c + 1 + (2 * j + 1) = 2 * j + c + 2 by ring] at h1
    exact h1
  rw [s1, s2, s3, s4, Finset.prod_congr rfl p1, Finset.prod_congr rfl p2, i1, i2, s5,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  unfold kExp
  rw [pow_add]
  ring

/-- **Notebook lines 130–133: the product `(−T₁)(−T₂)…(−T_{(r−1)/2})`.** "Inside [ ]_P T_m becomes
(r − 2m)/(2q) … = ((r−2)/2q)((r−4)/2q)…(1/2q) (−1)^{(r−1)/2}": multiplied by `(2q)^{(r−1)/2}` it is the product
of the numbers `−(r − 2m)`.

*Faithfulness: FAITHFUL.* -/
theorem prod_neg_T (h : CaseI P q a j c n) :
    (2 * (q : ZMod P)) ^ j * ∏ m ∈ Icc 1 j, (-(T P q a n m : ZMod P))
      = ∏ m ∈ Icc 1 j, (-((2 * j + 1 - 2 * m : ℕ) : ZMod P)) := by
  have hq := h.hq
  have hstep : ∀ m ∈ Icc 1 j, (2 * (q : ZMod P)) * (-(T P q a n m : ZMod P))
      = -((2 * j + 1 - 2 * m : ℕ) : ZMod P) := by
    intro m hm
    have hm' := mem_Icc.mp hm
    have h1 := h.two_q_T_cast (m := m) (by omega) (by omega)
    rw [Nat.cast_sub (by omega)]
    push_cast at h1 ⊢
    linear_combination -h1
  calc (2 * (q : ZMod P)) ^ j * ∏ m ∈ Icc 1 j, (-(T P q a n m : ZMod P))
      = ∏ m ∈ Icc 1 j, ((2 * (q : ZMod P)) * (-(T P q a n m : ZMod P))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    _ = _ := Finset.prod_congr rfl hstep

/-- `(P − 1)/2 = qn + (r − 1)/2` in Case I. -/
theorem half (h : CaseI P q a j c n) : (P - 1) / 2 = q * n + j := by
  have h1 := h.hP
  have h2 : 2 * q * n = 2 * (q * n) := by ring
  omega

/-- **Notebook lines 135–137: the factors `((P−1)/2)((P−3)/2)…((P−r+2)/2)`.** `⌊((P−1)/2)` is `⌊((P−r)/2)`
times these `(r−1)/2` factors, and each factor `(P − i)/2` leaves the remainder of `−i/2`: multiplied by
`2^{(r−1)/2}` their product is the same product of the numbers `−(r − 2m)` as in `prod_neg_T`. This is the
cancellation "= (1/q^{(r−1)/2}) · [((P−1)/2)…((P−r+2)/2)] / [((P−1)/2)…((P−r+2)/2)]" of the notebook.

*Faithfulness: FAITHFUL.* -/
theorem two_pow_mul_half_factorial (h : CaseI P q a j c n) :
    (2 : ZMod P) ^ j * ((((P - 1) / 2)! : ℕ) : ZMod P)
      = (((q * n)! : ℕ) : ZMod P) * ∏ m ∈ Icc 1 j, (-((2 * j + 1 - 2 * m : ℕ) : ZMod P)) := by
  have hP := h.hP
  have hstep : ∀ i ∈ Icc 1 j, (2 : ZMod P) * ((q * n + i : ℕ) : ZMod P)
      = -((2 * j + 1 - 2 * i : ℕ) : ZMod P) := by
    intro i hi
    have hi' := mem_Icc.mp hi
    have h4 : ((2 * (q * n + i) + (2 * j + 1 - 2 * i) : ℕ) : ZMod P) = 0 := by
      have h3 : 2 * (q * n + i) + (2 * j + 1 - 2 * i) = P := by
        have : 2 * q * n = 2 * (q * n) := by ring
        omega
      rw [h3]
      exact ZMod.natCast_self P
    rw [Nat.cast_add] at h4
    push_cast at h4 ⊢
    linear_combination h4
  have hprod : (2 : ZMod P) ^ j * ∏ i ∈ Icc 1 j, ((q * n + i : ℕ) : ZMod P)
      = ∏ i ∈ Icc 1 j, (-((2 * j + 1 - 2 * i : ℕ) : ZMod P)) := by
    rw [← Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      Nat.add_sub_cancel]
  rw [h.half, factorial_add_eq_prod, Nat.cast_mul, Nat.cast_prod, ← hprod]
  ring

/-- `P` is odd and at least 5 in Case I (it is an odd number greater than `q ≥ 3`). -/
theorem P_odd (h : CaseI P q a j c n) : Odd P := by
  have h1 := h.hP
  exact ⟨q * n + j, by rw [h1]; ring⟩

theorem two_ne_zero' (h : CaseI P q a j c n) : (2 : ZMod P) ≠ 0 := by
  intro h0
  have h1 : ((2 : ℕ) : ZMod P) = 0 := by exact_mod_cast h0
  rw [ZMod.natCast_eq_zero_iff] at h1
  have h2 := Nat.le_of_dvd (by norm_num) h1
  have h3 := h.lt
  have h4 := h.hq
  omega

/-- **Notebook lines 126–139, Case I, with the dropped sign restored.** The notebook concludes
"∴ [q^{(P−r)/2 + (r−1)/2}]_P = t₁ ⇒ q^((P−1)/2) R_P = t₁", where `t₁ = t (−1)^k`. The true result has one more
factor, `(−1)^((P+1)/2)`: it is the value of `(⌊((P−1)/2))²` (Volume 1, page 44), which the page takes to be `1`
when it writes `⌊((P−r)/2) · ⌊((P−1)/2)` as `1 / [((P−1)/2)((P−3)/2)…((P−r+2)/2)]`.

In the exponent: `n(q−1) + Σ_{m=1}^{(q−1)/2} (N_m + 1)` is the exponent of `t` (Volume 2, equation (ii)),
`kExp` is the notebook's `k`, and `(P+1)/2` is the restored sign.

*Faithfulness: CORRECTED. Every step is the notebook's (equation (i), the pairs, the two isolated terms,
"inside [ ]_P T_m becomes (r−2m)/(2q)", the cancellation of the odd numbers `1, 3, …, r − 2`), with the value
of `(⌊((P−1)/2))²` put in. See `t1_as_written_false` and `t1_as_written_iff`.* -/
theorem main (h : CaseI P q a j c n) :
    (q : ZMod P) ^ ((P - 1) / 2)
      = (-1) ^ (n * (q - 1) + ∑ m ∈ Icc 1 (j + c + 1), (N P q a m + 1) + kExp P q a j c n
          + (P + 1) / 2) := by
  have hq := h.hq
  have hPp := Fact.mk h.prime
  -- equation (i) (Volume 2, equation (ii)), with n = (P − r)/(2q)
  have hi := formula_ii_odd h.prime h.lt h.series (k := j + c + 1) hq (n := n)
    (fun r hr0 hr => (h.T_spec hr0 hr).1)
  have hprod : ∏ r ∈ Ico 1 q, (((N P q a r - n)! : ℕ) : ZMod P)
      = ∏ m ∈ Ico 1 q, (((T P q a n m)! : ℕ) : ZMod P) := rfl
  rw [hprod, h.prod_T_factorial] at hi
  -- the three facts about the factorials
  have ha := h.prod_neg_T
  rw [mul_pow] at ha
  have hb := h.two_pow_mul_half_factorial
  have hc := Rediscovery.V1.Ch5.half_factorial_sq h.prime h.P_odd
  -- names
  set D : ZMod P := ∏ m ∈ Icc 1 j, (-((2 * j + 1 - 2 * m : ℕ) : ZMod P)) with hD
  set B : ZMod P := ∏ m ∈ Icc 1 j, (-(T P q a n m : ZMod P)) with hB
  set s : ZMod P := (-1) ^ (n * (q - 1) + ∑ m ∈ Icc 1 (j + c + 1), (N P q a m + 1)) with hs
  set κ : ZMod P := (-1) ^ kExp P q a j c n with hκ
  set nf : ZMod P := ((n ! : ℕ) : ZMod P) with hnf
  set hf : ZMod P := (((q * n)! : ℕ) : ZMod P) with hhf
  set Hf : ZMod P := ((((P - 1) / 2)! : ℕ) : ZMod P) with hHf
  -- the non-zero quantities to be cancelled
  have hn_lt : n < P := by
    have h1 := h.hP
    have h2 : n ≤ 2 * q * n := Nat.le_mul_of_pos_left n (by omega)
    omega
  have hnf0 : nf ≠ 0 := Rediscovery.V1.Ch5.cast_factorial_ne_zero h.prime hn_lt
  have h20 : (2 : ZMod P) ^ j ≠ 0 := pow_ne_zero j h.two_ne_zero'
  have hD0 : D ≠ 0 := by
    rw [hD, Finset.prod_ne_zero_iff]
    intro m hm
    have hm' := mem_Icc.mp hm
    rw [neg_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
    have h3 := h.lt
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  -- the algebra of lines 131–139
  have key : (q : ZMod P) ^ (q * n) * (q : ZMod P) ^ j * (nf * 2 ^ j * D)
      = s * κ * (-1) ^ ((P + 1) / 2) * (nf * 2 ^ j * D) := by
    linear_combination ((q : ZMod P) ^ j * 2 ^ j * D) * hi + (s * hf * κ * nf * Hf * D) * ha
      - (s * κ * nf * Hf * D) * hb + (s * κ * nf * 2 ^ j * D) * hc
  have key2 := mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hnf0 h20) hD0) key
  rw [h.half, pow_add, key2, hs, hκ, ← pow_add, ← pow_add]

/-- **The notebook's "q^((P−1)/2) R_P = t₁" (line 139) is right exactly when `P` leaves remainder 3 on
division by 4.** -/
theorem t1_as_written_iff (h : CaseI P q a j c n) :
    (q : ZMod P) ^ ((P - 1) / 2)
        = (-1) ^ (n * (q - 1) + ∑ m ∈ Icc 1 (j + c + 1), (N P q a m + 1) + kExp P q a j c n)
      ↔ P % 4 = 3 := by
  have hPp := Fact.mk h.prime
  rw [h.main, pow_add]
  have hne : (-1 : ZMod P) ≠ 1 := by
    intro h1
    apply h.two_ne_zero'
    linear_combination -h1
  have hunit : ((-1 : ZMod P) ^ (n * (q - 1) + ∑ m ∈ Icc 1 (j + c + 1), (N P q a m + 1)
      + kExp P q a j c n)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  constructor
  · intro h1
    have h2 : (-1 : ZMod P) ^ ((P + 1) / 2) = 1 := by
      have h3 := mul_left_cancel₀ hunit (h1.trans (mul_one _).symm)
      exact h3
    rw [neg_one_pow_eq_one_iff_even hne] at h2
    obtain ⟨u, hu⟩ := h2
    obtain ⟨v, hv⟩ := h.P_odd
    omega
  · intro h1
    have h2 : Even ((P + 1) / 2) := ⟨(P + 1) / 4, by omega⟩
    rw [h2.neg_one_pow, mul_one]

end CaseI

/-- **The intermediate result of line 139 as written is false:** `q = 3`, `P = 13`. Here `ᴾR_q = r = 1`,
`n = 2`, `a₁ = 1`, `a₂ = 2`; there are no pairs, so `k = 0`, and `t = (−1)^{S + (q−1)(3q−1)/8} = (−1)^{1+2} = −1`.
The page gives `q^((P−1)/2) R_P = t₁ = −1`; but `3⁶ = 729 = 13·56 + 1`. -/
theorem t1_as_written_false :
    (3 : ZMod 13) ^ ((13 - 1) / 2) ≠ (-1) ^ (1 + (3 - 1) * (3 * 3 - 1) / 8 + 0) := by
  decide

/-! ## The exponent: "To simplify t₁", "Calculation of k", and the constancy of `(−1)^{K₁}`
(lines 143–183 and 234–273) -/

/-- **Notebook lines 228 and 279 (as on the page).** `S = Σ_{m=1}^{(q−1)/2} a_m`. -/
def S1 (a : ℕ → ℕ) (k : ℕ) : ℕ := ∑ m ∈ Icc 1 k, a m

/-- **Notebook line 161.** `K₁ = Σ_{m=1}^{(r−1)/2} a_m + Σ_{m=r+1}^{(q+r)/2−1} a_m`, with `r = 2j + 1` and
`(q+r)/2 = 2j + c + 2`. -/
def K1 (a : ℕ → ℕ) (j c : ℕ) : ℕ := ∑ m ∈ Icc 1 j, a m + ∑ m ∈ Ico (2 * j + 2) (2 * j + c + 2), a m

/-- `1 + 2 + … + j`, plus `1 + 2 + … + c`, plus `jc + (j + c + 1)`, is `1 + 2 + … + (j + c + 1)`. -/
theorem tri_add (j c : ℕ) :
    ∑ m ∈ Icc 1 j, m + ∑ m ∈ Icc 1 c, m + j * c + (j + c + 1) = ∑ m ∈ Icc 1 (j + c + 1), m := by
  have h1 := Rediscovery.V1.Ch5.sum_Icc_id_mul_two j
  have h2 := Rediscovery.V1.Ch5.sum_Icc_id_mul_two c
  have h3 := Rediscovery.V1.Ch5.sum_Icc_id_mul_two (j + c + 1)
  apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2)
  rw [add_mul, add_mul, add_mul, h1, h2, h3]
  ring

/-- **Notebook lines 158–159.** "Σm = Σ_{m=r+1}^{(q+r)/2−1} m …": the sum of the numbers from `r + 1` to
`r + c` is `1 + 2 + … + c` plus `c r`. -/
theorem sum_Ico_shift (j c : ℕ) :
    ∑ m ∈ Ico (2 * j + 2) (2 * j + c + 2), m = ∑ m ∈ Icc 1 c, m + c * (2 * j + 1) := by
  have h1 := Finset.sum_Ico_add' (fun m : ℕ => m) 1 (c + 1) (2 * j + 1)
  rw [show 1 + (2 * j + 1) = 2 * j + 2 by ring, show c + 1 + (2 * j + 1) = 2 * j + c + 2 by ring] at h1
  rw [← h1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, Finset.Ico_add_one_right_eq_Icc,
    smul_eq_mul, Nat.add_sub_cancel]

/-- **"Removing confined even and odd quantities" (line 182): the parity computation of Case I.** From the
exact values of the sums of the `N_m`, of the `T_m` over the two families of pairs, and of the numbers `m`
themselves, the exponent of `CaseI.main` has the parity of `S + K₁ + 1 + ((q−1)/2)((P−1)/2)`.

Here `Y`, `X₁`, `X₂` stand for the sums of `N_m + 1`, of `T_m` (`m < r`) and of `T_m` (`m > r`); `Ka + Kb` is
`K₁`; `t`, `tj`, `tc` are `1 + 2 + …` up to `(q−1)/2`, `j`, `c`. The computation is done among the residues
modulo 2. -/
theorem parity_caseI {q P j c n H S Y X₁ X₂ Ka Kb t tj tc : ℕ} (hq : q = 2 * (j + c + 1) + 1)
    (hP : P = 2 * H + 1) (hH : q * n + j = H)
    (I1 : q * Y + t = S * P + (j + c + 1) * q)
    (I2 : q * X₁ + tj + j * (q * n) = Ka * P)
    (I3 : q * X₂ + (tc + c * (2 * j + 1)) + c * (q * n) = Kb * P)
    (I4 : tj + tc + j * c + (j + c + 1) = t) :
    (n * (q - 1) + Y + ((X₁ + j) + (X₂ + c)) + (H + 1)) % 2
      = (S + (Ka + Kb) + 1 + (j + c + 1) * H) % 2 := by
  rw [← ZMod.natCast_eq_natCast_iff']
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hq2 : (q : ZMod 2) = 1 := by
    rw [hq]
    push_cast
    linear_combination ((j : ZMod 2) + c + 1) * h2
  have hP2 : (P : ZMod 2) = 1 := by
    rw [hP]
    push_cast
    linear_combination (H : ZMod 2) * h2
  have hqm : ((q - 1 : ℕ) : ZMod 2) = 0 := by
    rw [show q - 1 = 2 * (j + c + 1) by omega]
    push_cast
    linear_combination ((j : ZMod 2) + c + 1) * h2
  have c1 := congrArg (Nat.cast : ℕ → ZMod 2) I1
  have c2 := congrArg (Nat.cast : ℕ → ZMod 2) I2
  have c3 := congrArg (Nat.cast : ℕ → ZMod 2) I3
  have c4 := congrArg (Nat.cast : ℕ → ZMod 2) I4
  have c5 := congrArg (Nat.cast : ℕ → ZMod 2) hH
  push_cast at c1 c2 c3 c4 c5
  rw [hq2, hP2] at c1 c2 c3
  rw [hq2] at c5
  have eY : (Y : ZMod 2) = S + (j + c + 1) + t := by linear_combination c1 - (t : ZMod 2) * h2
  have eX1 : (X₁ : ZMod 2) = Ka + tj + j * n := by
    linear_combination c2 - ((tj : ZMod 2) + j * n) * h2
  have eX2 : (X₂ : ZMod 2) = Kb + tc + c + c * n := by
    linear_combination c3 - ((tc : ZMod 2) + c * j + c + c * n) * h2
  have eH : (H : ZMod 2) = n + j := by linear_combination -c5
  push_cast
  rw [hqm, eY, eX1, eX2, eH, ← c4]
  generalize (S : ZMod 2) = s
  generalize (Ka : ZMod 2) = ka
  generalize (Kb : ZMod 2) = kb
  generalize (tj : ZMod 2) = x
  generalize (tc : ZMod 2) = y
  generalize (j : ZMod 2) = u
  generalize (c : ZMod 2) = v
  generalize (n : ZMod 2) = w
  revert s ka kb x y u v w
  decide

/-- **Notebook lines 254–266, the counting argument.** "If we denote b₁, b₂, …, b_{(q−3)/2} as the 'a's under
consideration, then there's a complement c_m for each b_m such that b_m + c_m = q + 1. Again c_m ≠ b_n for
any n. Thus … K₁ = Σ b_m is constant [as a power of −1] for a given q."

A set `B` of `k − 1` numbers from `2` to `2k`, no two of which add up to `2k + 2` (in particular none is
`k + 1`), holds exactly one number of each pair `{v, 2k + 2 − v}`, `v = 2, …, k`; the two numbers of a pair
are both even or both odd; so the sum of `B` has the parity of `2 + 3 + … + k`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the notebook's argument, made a counting of the pairs).* -/
theorem transversal_parity (k : ℕ) (B : Finset ℕ) (hrange : ∀ b ∈ B, 2 ≤ b ∧ b ≤ 2 * k)
    (hcomp : ∀ b ∈ B, ∀ b' ∈ B, b + b' ≠ 2 * k + 2) (hcard : B.card = k - 1) :
    (∑ b ∈ B, b) % 2 = (∑ v ∈ Icc 2 k, v) % 2 := by
  -- each b is sent to the smaller number of its pair
  set g : ℕ → ℕ := fun b => min b (2 * k + 2 - b) with hg
  have hmem : ∀ b ∈ B, g b ∈ Icc 2 k := by
    intro b hb
    have h1 := hrange b hb
    have h2 := hcomp b hb b hb
    simp only [hg, mem_Icc]
    omega
  have hinj : Set.InjOn g ↑B := by
    intro b hb b' hb' heq
    have h1 := hrange b hb
    have h1' := hrange b' hb'
    have h2 := hcomp b hb b' hb'
    have h3 := hcomp b hb b hb
    have h3' := hcomp b' hb' b' hb'
    simp only [hg] at heq
    omega
  have himg : B.image g = Icc 2 k := by
    apply Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmem)
    rw [Finset.card_image_of_injOn hinj, hcard, Nat.card_Icc]
    omega
  rw [← himg, Finset.sum_image hinj, Finset.sum_nat_mod B 2 (fun b => b),
    Finset.sum_nat_mod B 2 (fun b => g b)]
  congr 1
  refine Finset.sum_congr rfl fun b hb => ?_
  have h1 := hrange b hb
  simp only [hg]
  omega

namespace CaseI

variable {j c n : ℕ}

/-- **Notebook lines 29–30 and 163: the exponent of `t`.** "t = (−1)^{(8PS + (q−1)(3q−1))/(8q)} =
(−1)^{PS + (q−1)(3q−1)/8} = (−1)^{S + (q−1)(3q−1)/8} (∵ q is odd)." The exponent of `t` is
`Σ_{m=1}^{(q−1)/2} (N_m + 1)` (Volume 2); this is its exact value, `q Σ(N_m + 1) + Σm = S P + q(q−1)/2`. -/
theorem sum_N (h : CaseI P q a j c n) :
    q * ∑ m ∈ Icc 1 (j + c + 1), (N P q a m + 1) + ∑ m ∈ Icc 1 (j + c + 1), m
      = S1 a (j + c + 1) * P + (j + c + 1) * q := by
  have hq := h.hq
  have hterm : ∑ m ∈ Icc 1 (j + c + 1), (q * (N P q a m + 1) + m)
      = ∑ m ∈ Icc 1 (j + c + 1), (a m * P + q) :=
    Finset.sum_congr rfl fun m hm => by
      have hm' := mem_Icc.mp hm
      have := mul_N_add h.lt h.series (r := m) (by omega) (by omega)
      rw [mul_add, mul_one]
      omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Nat.card_Icc] at hterm
  simp only [smul_eq_mul, Nat.add_sub_cancel] at hterm
  exact hterm

/-- **Notebook lines 149–156, "Calculation of k", the pairs below `r`.** `q Σ T_m + Σ m + ((r−1)/2) q n =
(Σ a_m) P`, the sums over `m = 1, …, (r−1)/2`. -/
theorem sum_T_low (h : CaseI P q a j c n) :
    q * ∑ m ∈ Icc 1 j, T P q a n m + ∑ m ∈ Icc 1 j, m + j * (q * n) = (∑ m ∈ Icc 1 j, a m) * P := by
  have hq := h.hq
  have hterm : ∑ m ∈ Icc 1 j, (q * T P q a n m + m + q * n) = ∑ m ∈ Icc 1 j, a m * P :=
    Finset.sum_congr rfl fun m hm => by
      have hm' := mem_Icc.mp hm
      exact (h.T_spec (m := m) (by omega) (by omega)).2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Nat.card_Icc, ← Finset.sum_mul] at hterm
  simp only [smul_eq_mul, Nat.add_sub_cancel] at hterm
  exact hterm

/-- **"Calculation of k", the pairs above `r`:** the same over `m = r + 1, …, (q+r)/2 − 1`. -/
theorem sum_T_high (h : CaseI P q a j c n) :
    q * ∑ m ∈ Ico (2 * j + 2) (2 * j + c + 2), T P q a n m
        + (∑ m ∈ Icc 1 c, m + c * (2 * j + 1)) + c * (q * n)
      = (∑ m ∈ Ico (2 * j + 2) (2 * j + c + 2), a m) * P := by
  have hq := h.hq
  have hterm : ∑ m ∈ Ico (2 * j + 2) (2 * j + c + 2), (q * T P q a n m + m + q * n)
      = ∑ m ∈ Ico (2 * j + 2) (2 * j + c + 2), a m * P :=
    Finset.sum_congr rfl fun m hm => by
      have hm' := mem_Ico.mp hm
      exact (h.T_spec (m := m) (by omega) (by omega)).2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Nat.card_Ico, ← Finset.sum_mul, sum_Ico_shift] at hterm
  simp only [smul_eq_mul] at hterm
  rw [show 2 * j + c + 2 - (2 * j + 2) = c by omega] at hterm
  exact hterm

/-- **Notebook lines 168–183, Case I.** "∴ t₁ = t (−1)^k = … Simplifying more and removing confined even and
odd quantities, we can find the following: q^((P−1)/2) R_P = (−1)^{S + K₁ − 1 + ((q−1)/2)((P−1)/2)}." (`+ 1` for
the page's `− 1`.)

*Faithfulness: GAP FILLED. The page gives no working for this step (its attempt, "where p = …", is struck
out), and from the page's own `t₁` the step would give a different exponent,
`S + K₁ + ((q+1)/2)((P−1)/2)`, which is wrong when `P` leaves remainder 1 on division by 4. From the corrected
`main` the step is right; it is carried out here from the notebook's "Calculation of k" (`sum_N`, `sum_T_low`,
`sum_T_high`) by `parity_caseI`.* -/
theorem line_140 (h : CaseI P q a j c n) :
    (q : ZMod P) ^ ((P - 1) / 2)
      = (-1) ^ (S1 a (j + c + 1) + K1 a j c + 1 + (j + c + 1) * ((P - 1) / 2)) := by
  rw [h.main]
  apply neg_one_pow_congr
  have hhalf := h.half
  have hP : P = 2 * ((P - 1) / 2) + 1 := by
    obtain ⟨u, hu⟩ := h.P_odd
    omega
  have hk : kExp P q a j c n
      = (∑ m ∈ Icc 1 j, T P q a n m + j) + (∑ m ∈ Ico (2 * j + 2) (2 * j + c + 2), T P q a n m + c) := by
    unfold kExp
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Nat.card_Icc, Nat.card_Ico]
    simp only [smul_eq_mul, mul_one, Nat.add_sub_cancel]
    rw [show 2 * j + c + 2 - (2 * j + 2) = c by omega]
  have hpar := parity_caseI (q := q) (P := P) (j := j) (c := c) (n := n) (H := (P - 1) / 2)
    h.hq hP hhalf.symm h.sum_N h.sum_T_low h.sum_T_high (tri_add j c)
  rw [hk, show (P + 1) / 2 = (P - 1) / 2 + 1 by omega]
  unfold K1
  exact hpar

/-- **Notebook lines 234–273.** "We can prove that (−1)^{K₁} is constant for a given q … It is equal to
(−1)^{1+2+…+(q−3)/2} = (−1)^{(q²−9)/8} = (−1)^{(q−1)(q+1)/8 − 1}."

`K₁ + 1` has the parity of `1 + 2 + … + (q−1)/2 = (q−1)(q+1)/8`.

The numbers `a_m` "under consideration" are `(q−3)/2` of the numbers `2, …, q − 1` (the number `1` is `a_r`
and `(q+1)/2` is `a_{(q+r)/2}`, the two isolated terms), no two of them complementary, because the complement
of `a_m` is `a_{r−m}` or `a_{q+r−m}`, which is not under consideration.

*Faithfulness: CORRECTED in one detail. The argument is the notebook's. On the page the list of pairs is
"b₁ = 1 or q, b₂ = 2 or q − 1, …, b_{(q−3)/2} = (q−3)/2 or (q+5)/2", shifted by one (`1` and `q` cannot occur;
the pairs are `{2, q−1}, …, {(q−1)/2, (q+3)/2}`), and the sum is written `1 + 2 + … + (q−3)/2`, which is not
`(q²−9)/8`; but the value the page then gives, `(q²−9)/8 = (q−1)(q+1)/8 − 1 = 2 + 3 + … + (q−1)/2`, is the right
one.* -/
theorem K1_parity (h : CaseI P q a j c n) :
    (K1 a j c + 1) % 2 = (∑ m ∈ Icc 1 (j + c + 1), m) % 2 := by
  classical
  have hq := h.hq
  have hq1 : 1 < q := by omega
  have hr := h.rem
  -- the indices under consideration
  set I : Finset ℕ := Icc 1 j ∪ Ico (2 * j + 2) (2 * j + c + 2) with hI
  have hmemI : ∀ m, m ∈ I ↔ (1 ≤ m ∧ m ≤ j) ∨ (2 * j + 2 ≤ m ∧ m < 2 * j + c + 2) := by
    intro m
    rw [hI, mem_union, mem_Icc, mem_Ico]
  have hdisj : Disjoint (Icc 1 j) (Ico (2 * j + 2) (2 * j + c + 2)) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    have := mem_Icc.mp h1
    have := mem_Ico.mp h2
    omega
  have hinj : Set.InjOn a ↑I := by
    intro m hm m' hm' heq
    have h1 := (hmemI m).mp hm
    have h1' := (hmemI m').mp hm'
    exact a_injective h.lt h.series (by omega) (by omega) (by omega) (by omega) heq
  -- a_r = 1
  have har := a_rem h.prime hq1 h.lt h.series (r := 2 * j + 1) (by omega) (by omega) hr
  -- the values under consideration
  have hrange : ∀ b ∈ I.image a, 2 ≤ b ∧ b ≤ 2 * (j + c + 1) := by
    intro b hb
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hb
    have h1 := (hmemI m).mp hm
    have b1 := h.series.pos m (by omega) (by omega)
    have b2 := h.series.lt m (by omega) (by omega)
    have hne : a m ≠ 1 := by
      intro h1'
      have := a_injective h.lt h.series (m := m) (m' := 2 * j + 1) (by omega) (by omega) (by omega)
        (by omega) (h1'.trans har.symm)
      omega
    omega
  have hcomp : ∀ b ∈ I.image a, ∀ b' ∈ I.image a, b + b' ≠ 2 * (j + c + 1) + 2 := by
    intro b hb b' hb' hsum
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hb
    obtain ⟨m', hm', rfl⟩ := mem_image.mp hb'
    have h1 := (hmemI m).mp hm
    have h1' := (hmemI m').mp hm'
    rcases h1 with hlow | hhigh
    · -- the complement of a_m is a_{r−m}
      have hc := a_add_a_complement h.prime hq1 h.lt h.series (m := m) (m' := 2 * j + 1 - m)
        (by omega) (by omega) (by omega) (by omega)
        (by rw [hr, show m + (2 * j + 1 - m) = 2 * j + 1 by omega, Nat.mod_eq_of_lt (by omega)])
      have heq : a m' = a (2 * j + 1 - m) := by omega
      have := a_injective h.lt h.series (m := m') (m' := 2 * j + 1 - m) (by omega) (by omega) (by omega)
        (by omega) heq
      omega
    · -- the complement of a_m is a_{q+r−m}
      have hc := a_add_a_complement h.prime hq1 h.lt h.series (m := m) (m' := q + (2 * j + 1) - m)
        (by omega) (by omega) (by omega) (by omega)
        (by rw [hr, show m + (q + (2 * j + 1) - m) = 2 * j + 1 + q by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)])
      have heq : a m' = a (q + (2 * j + 1) - m) := by omega
      have := a_injective h.lt h.series (m := m') (m' := q + (2 * j + 1) - m) (by omega) (by omega)
        (by omega) (by omega) heq
      omega
  have hcard : (I.image a).card = (j + c + 1) - 1 := by
    rw [Finset.card_image_of_injOn hinj, hI, Finset.card_union_of_disjoint hdisj, Nat.card_Icc,
      Nat.card_Ico]
    omega
  have hsumB : ∑ b ∈ I.image a, b = K1 a j c := by
    rw [Finset.sum_image hinj, hI, Finset.sum_union hdisj]
    rfl
  have htr := transversal_parity (j + c + 1) (I.image a) hrange hcomp hcard
  rw [hsumB] at htr
  -- 1 + (2 + 3 + … + k) = 1 + 2 + … + k
  have hsplit : ∑ m ∈ Icc 1 (j + c + 1), m = 1 + ∑ m ∈ Icc 2 (j + c + 1), m := by
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  rw [hsplit]
  omega

/-- **Notebook lines 275–282, formula (1), Case I.** "Thus, we have for both cases the following formula — If
q is odd prime, q^((P−1)/2) R_P = (−1)^{(q−1)(P−1)/4 + (q−1)(q+1)/8 + S} where S = Σ_{m=1}^{(q−1)/2} a_m, a_m
< q, where q = F(a_m P − m)."

Classical: the law of quadratic reciprocity (Euler 1783, Legendre 1785; proved by Gauss 1796), in the form
"`(q/P)` is determined by the remainders of `P` on division by `q` and by `4`".

Here for every odd `q` with `3 ≤ q < P`, prime or not ("This formula is true also when q is odd but
composite", line 284): the derivation never uses that `q` is prime.

*Faithfulness: GAP FILLED. The notebook's derivation, with the sign of `main` restored and the two steps
without working supplied (`line_140`, `K1_parity`). Nothing is taken from the library's quadratic reciprocity:
the proof rests on equation (i) of Volume 2 and on Wilson's theorem in the form of Volume 1, page 46.* -/
theorem formula_1 (h : CaseI P q a j c n) :
    (q : ZMod P) ^ ((P - 1) / 2)
      = (-1) ^ ((q - 1) * (P - 1) / 4 + (q - 1) * (q + 1) / 8 + S1 a ((q - 1) / 2)) := by
  rw [h.line_140]
  apply neg_one_pow_congr
  have hq := h.hq
  have hK := h.K1_parity
  have htri := Rediscovery.V1.Ch5.sum_Icc_id_mul_two (j + c + 1)
  obtain ⟨H, hH⟩ : ∃ H, P = 2 * H + 1 := by
    obtain ⟨u, hu⟩ := h.P_odd
    exact ⟨u, hu⟩
  have e1 : (P - 1) / 2 = H := by omega
  have e2 : (q - 1) * (P - 1) / 4 = (j + c + 1) * H := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [hq, hH, show 2 * (j + c + 1) + 1 - 1 = 2 * (j + c + 1) by omega,
      show 2 * H + 1 - 1 = 2 * H by omega]
    ring
  have e3 : (q - 1) * (q + 1) / 8 = ∑ m ∈ Icc 1 (j + c + 1), m := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [hq, show 2 * (j + c + 1) + 1 - 1 = 2 * (j + c + 1) by omega]
    calc 2 * (j + c + 1) * (2 * (j + c + 1) + 1 + 1) = 4 * ((j + c + 1) * (j + c + 1 + 1)) := by ring
      _ = 4 * ((∑ m ∈ Icc 1 (j + c + 1), m) * 2) := by rw [htri]
      _ = (∑ m ∈ Icc 1 (j + c + 1), m) * 8 := by ring
  have e4 : (q - 1) / 2 = j + c + 1 := by omega
  rw [e1, e2, e3, e4]
  omega

end CaseI

/-! ## Case II: `ᴾR_q` even, `r = q − ᴾR_q` odd, `n = (P + r)/(2q)` (lines 189–237 and 275)

The page gives Case II in outline: the formula for `T_m`, the two kinds of pairs ("when m < q − r,
T_m + T_n = P − 1 and when m > q − r, T_m + T_n = P − 2"), the value of a pair of the second kind, the two
isolated terms, the assembled right side, and then "If we simplify … all the terms except t·(−1)^k q^{(r+1)/2}
gets cancelled … Again simplifying as in case I … we shall again end up finding that q^((P−1)/2) R_P =
(−1)^{S + K₁ − 1 + ((q−1)/2)((P−1)/2)}", and for the constancy of `(−1)^{K₁}`: "It can be similarly proved for
Case II where r is even."

Below, the outline is carried out. As in Case I the page's intermediate "q^((P−1)/2) R_P = t·(−1)^k" is off
by a sign (here `(−1)^((P+1)/2)`, the page's `k` being counted as in `kExp`); the final formula is right. -/

/-- The sum of the numbers from `b + 1` to `b + j` is `1 + 2 + … + j` plus `j b`. -/
theorem sum_Ico_shift' (b j : ℕ) :
    ∑ m ∈ Ico (b + 1) (b + j + 1), m = ∑ m ∈ Icc 1 j, m + j * b := by
  have h1 := Finset.sum_Ico_add' (fun m : ℕ => m) 1 (j + 1) b
  rw [show 1 + b = b + 1 by ring, show j + 1 + b = b + j + 1 by ring] at h1
  rw [← h1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, Finset.Ico_add_one_right_eq_Icc,
    smul_eq_mul, Nat.add_sub_cancel]

/-- **Notebook lines 202–205.** "For the 2nd case ⌊T_m ⌊T_n = ⌊T_m ⌊(P−2−T_m) = ⌊T_m ⌊(P−1−T_m)/(P−1−T_m) =
… = (−1)^{T_m − 1}/T_n": for a pair with `T_m + T_n = P − 2`. On the page the last denominator is written `T_n`;
it is `P − 1 − T_m = T_n + 1`, which leaves the remainder of `−(T_m + 1)`. Multiplied out:
`⌊T_m ⌊T_n · (T_m + 1) = (−1)^{T_m}` inside `[ ]_P`.

*Faithfulness: CORRECTED (the page's `T_n` for `T_n + 1`).* -/
theorem pair_sum_pred2 (hP : P.Prime) {t t' : ℕ} (hsum : t + t' = P - 2) :
    ((t ! : ℕ) : ZMod P) * ((t' ! : ℕ) : ZMod P) * ((t + 1 : ℕ) : ZMod P) = (-1) ^ t := by
  have h2le := hP.two_le
  have h5 := Rediscovery.V1.Ch5.factorial_pred_sub_mul_factorial hP (a := t) (by omega)
  rw [show P - 1 - t = t' + 1 by omega, Nat.factorial_succ, Nat.cast_mul] at h5
  have h4 : ((t' + 1 + (t + 1) : ℕ) : ZMod P) = 0 := by
    rw [show t' + 1 + (t + 1) = P by omega]
    exact ZMod.natCast_self P
  rw [Nat.cast_add] at h4
  linear_combination -h5 + (((t ! : ℕ) : ZMod P) * ((t' ! : ℕ) : ZMod P)) * h4

/-- The standing assumptions of Case II. `q = 2(j + c + 1) + 1`; `r = 2j + 1` is odd, and `P` leaves the
even remainder `q − r = 2(c + 1)` on division by `q`; `n = (P + r)/(2q)`. -/
structure CaseII (P q : ℕ) (a : ℕ → ℕ) (j c n : ℕ) : Prop where
  prime : P.Prime
  lt : q < P
  series : IsMultipleSeries P q a
  hq : q = 2 * (j + c + 1) + 1
  hP : P + (2 * j + 1) = 2 * q * n

namespace CaseII

variable {j c n : ℕ}

theorem rem (h : CaseII P q a j c n) : P % q = 2 * c + 2 := by
  have h1 := h.hP
  have h2 := h.hq
  have h3 := h.lt
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
    refine ⟨n - 1, ?_⟩
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0] at h1
      omega
    · omega
  have h4 : 2 * q * (n' + 1) = q * (2 * n' + 1) + q := by ring
  have h5 : P = q * (2 * n' + 1) + (2 * c + 2) := by omega
  rw [h5, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- `n` is not more than any `(a_m P − m)/q`; and `q T_m + m + q n = a_m P`. -/
theorem T_spec (h : CaseII P q a j c n) {m : ℕ} (hm0 : 0 < m) (hm : m < q) :
    n ≤ N P q a m ∧ q * T P q a n m + m + q * n = a m * P := by
  have e := mul_N_add h.lt h.series hm0 hm
  have hpos := h.series.pos m hm0 hm
  have hge : P ≤ a m * P := Nat.le_mul_of_pos_left P hpos
  have hP := h.hP
  have hq := h.hq
  have hlt := h.lt
  have hn : n ≤ N P q a m := by
    by_contra hc
    have h1 : q * (N P q a m + 1) ≤ q * n := Nat.mul_le_mul_left q (by omega)
    have h2 : q * (N P q a m + 1) = q * N P q a m + q := by ring
    have h3 : 2 * q * n = 2 * (q * n) := by ring
    omega
  refine ⟨hn, ?_⟩
  unfold T
  have h4 : q * (N P q a m - n) + q * n = q * N P q a m := by
    rw [← mul_add, Nat.sub_add_cancel hn]
  omega

/-- **Notebook lines 193–194.** "Here T_m = (a_m P − m)/q − (P + r)/(2q) = (P(2a_m − 1) − r − 2m)/(2q)",
without the subtractions. -/
theorem two_q_T (h : CaseII P q a j c n) {m : ℕ} (hm0 : 0 < m) (hm : m < q) :
    2 * (q * T P q a n m) + 2 * m + P + (2 * j + 1) = 2 * (a m * P) := by
  have h1 := (h.T_spec hm0 hm).2
  have h2 := h.hP
  have h3 : 2 * q * n = 2 * (q * n) := by ring
  omega

/-- **Notebook lines 196–198.** "Again finding complementary pairs, we can find when m < q − r,
T_m + T_n = P − 1" (the partner of `m` is `q − r − m`).

*Faithfulness: FAITHFUL, DETAIL ADDED (the notebook states the result; it is found as in Case I).* -/
theorem T_add_T_first (h : CaseII P q a j c n) {m : ℕ} (hm0 : 0 < m) (hm : m < 2 * c + 2) :
    T P q a n m + T P q a n (2 * c + 2 - m) = P - 1 := by
  have hq := h.hq
  have hq1 : 1 < q := by omega
  have hr := h.rem
  have hmq : m < q := by omega
  have hm' : 2 * c + 2 - m < q := by omega
  have hm0' : 0 < 2 * c + 2 - m := by omega
  have hsum := a_add_a_complement h.prime hq1 h.lt h.series hm0 hmq hm0' hm'
    (by rw [hr, show m + (2 * c + 2 - m) = 2 * c + 2 by omega, Nat.mod_eq_of_lt (by omega)])
  have t1 := h.two_q_T hm0 hmq
  have t2 := h.two_q_T hm0' hm'
  have h3 : (a m + a (2 * c + 2 - m)) * P = a m * P + a (2 * c + 2 - m) * P := by ring
  rw [hsum] at h3
  have h4 : (q + 1) * P = q * P + P := by ring
  have h5 : q * (T P q a n m + T P q a n (2 * c + 2 - m) + 1)
      = q * T P q a n m + q * T P q a n (2 * c + 2 - m) + q := by ring
  have h6 : q * (T P q a n m + T P q a n (2 * c + 2 - m) + 1) = q * P := by omega
  have h7 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) h6
  omega

/-- **Notebook lines 199–200.** "and when m > q − r, T_m + T_n = P − 2" (the partner of `m` is
`2q − r − m`).

*Faithfulness: FAITHFUL, DETAIL ADDED.* -/
theorem T_add_T_second (h : CaseII P q a j c n) {m : ℕ} (hm0 : 2 * c + 2 < m) (hm : m < q) :
    T P q a n m + T P q a n (q + (2 * c + 2) - m) = P - 2 := by
  have hq := h.hq
  have hq1 : 1 < q := by omega
  have hr := h.rem
  have hm' : q + (2 * c + 2) - m < q := by omega
  have hm0' : 0 < q + (2 * c + 2) - m := by omega
  have hsum := a_add_a_complement h.prime hq1 h.lt h.series (by omega) hm hm0' hm'
    (by rw [hr, show m + (q + (2 * c + 2) - m) = 2 * c + 2 + q by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)])
  have t1 := h.two_q_T (by omega) hm
  have t2 := h.two_q_T hm0' hm'
  have h3 : (a m + a (q + (2 * c + 2) - m)) * P = a m * P + a (q + (2 * c + 2) - m) * P := by ring
  rw [hsum] at h3
  have h4 : (q + 1) * P = q * P + P := by ring
  have h5 : q * (T P q a n m + T P q a n (q + (2 * c + 2) - m) + 2)
      = q * T P q a n m + q * T P q a n (q + (2 * c + 2) - m) + 2 * q := by ring
  have h6 : q * (T P q a n m + T P q a n (q + (2 * c + 2) - m) + 2) = q * P := by omega
  have h7 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) h6
  omega

/-- **Notebook line 211.** "T_{(q−r)/2} = (P−1)/2" (the number `(q−r)/2 = c + 1` is its own partner). -/
theorem T_mid (h : CaseII P q a j c n) : 2 * T P q a n (c + 1) + 1 = P := by
  have h1 := h.T_add_T_first (m := c + 1) (by omega) (by omega)
  rw [show 2 * c + 2 - (c + 1) = c + 1 by omega] at h1
  have := h.prime.two_le
  omega

/-- **Notebook line 211.** "T_{q−r} = (P + r)/(2q) − 1" `= n − 1` (because `a_{q−r} = 1`). -/
theorem T_e (h : CaseII P q a j c n) : T P q a n (2 * c + 2) + 1 = n := by
  have hq := h.hq
  have hlt := h.lt
  have har := a_rem h.prime (by omega) h.lt h.series (r := 2 * c + 2) (by omega) (by omega) h.rem
  have t1 := (h.T_spec (m := 2 * c + 2) (by omega) (by omega)).2
  rw [har, one_mul] at t1
  have h2 := h.hP
  have h3 : 2 * q * n = 2 * (q * n) := by ring
  have h4 : q * (T P q a n (2 * c + 2) + 1) = q * T P q a n (2 * c + 2) + q := by ring
  have h5 : q * (T P q a n (2 * c + 2) + 1) = q * n := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) h5

/-- The exponent `k` of Case II: `Σ (T_m + 1)` over the pairs of the first kind (`m = 1, …, (q−r)/2 − 1`),
plus `Σ T_m` over the pairs of the second kind (`m = q − r + 1, …, q − (r+1)/2`). -/
def kExp (P q : ℕ) (a : ℕ → ℕ) (j c n : ℕ) : ℕ :=
  ∑ m ∈ Icc 1 c, (T P q a n m + 1) + ∑ m ∈ Ico (2 * c + 3) (2 * c + j + 3), T P q a n m

/-- **Notebook line 214: the right side of (i) with the pairs put together.** "∴ [R.H.S]_P =
t ⌊((P+r)/2) ⌊((P−1)/2) · (−1)^k / [((P+r)/(2q)) Π T_m] where m varies from q − r + 1 to q − (r+1)/2" (with
`T_m + 1` for the page's `T_m` in the product, see `pair_sum_pred2`).

The product of all the `⌊T_m`, times the product of the numbers `T_m + 1` over the pairs of the second
kind, is `(−1)^k ⌊((P−1)/2) ⌊(n − 1)`.

*Faithfulness: CORRECTED (as `pair_sum_pred2`).* -/
theorem prod_T_factorial (h : CaseII P q a j c n) :
    (∏ m ∈ Ico 1 q, (((T P q a n m)! : ℕ) : ZMod P))
        * ∏ m ∈ Ico (2 * c + 3) (2 * c + j + 3), ((T P q a n m + 1 : ℕ) : ZMod P)
      = (-1) ^ kExp P q a j c n * ((((P - 1) / 2)! : ℕ) : ZMod P)
        * (((T P q a n (2 * c + 2))! : ℕ) : ZMod P) := by
  have hq := h.hq
  set F : ℕ → ZMod P := fun m => (((T P q a n m)! : ℕ) : ZMod P) with hF
  -- split at q − r
  have s1 : ∏ m ∈ Ico 1 q, F m = (∏ m ∈ Ico 1 (2 * (c + 1)), F m) * ∏ m ∈ Ico (2 * (c + 1)) q, F m :=
    (Finset.prod_Ico_consecutive F (by omega) (by omega)).symm
  have s2 : ∏ m ∈ Ico (2 * (c + 1)) q, F m = F (2 * (c + 1)) * ∏ m ∈ Ico (2 * (c + 1) + 1) q, F m :=
    Finset.prod_eq_prod_Ico_succ_bot (by omega) F
  -- the pairs of the first kind, and the middle term
  have s3 : ∏ m ∈ Ico 1 (2 * (c + 1)), F m
      = (∏ m ∈ Ico 1 (c + 1), (F m * F (2 * (c + 1) - m))) * F (c + 1) :=
    prod_pairs_even F (by omega)
  -- the pairs of the second kind
  have s4 : ∏ m ∈ Ico (2 * (c + 1) + 1) q, F m
      = ∏ x ∈ Icc 1 j, (F (x + 2 * (c + 1)) * F (2 * j + 1 - x + 2 * (c + 1))) := by
    have h1 := Finset.prod_Ico_add' F 1 (2 * j + 1) (2 * (c + 1))
    rw [show 1 + 2 * (c + 1) = 2 * (c + 1) + 1 by ring, show 2 * j + 1 + 2 * (c + 1) = q by omega] at h1
    rw [← h1]
    exact prod_pairs_odd (fun x => F (x + 2 * (c + 1))) j
  have p1 : ∀ m ∈ Ico 1 (c + 1), F m * F (2 * (c + 1) - m) = (-1) ^ (T P q a n m + 1) := by
    intro m hm
    have hm' := mem_Ico.mp hm
    have hsum := h.T_add_T_first (m := m) (by omega) (by omega)
    rw [show 2 * c + 2 - m = 2 * (c + 1) - m by omega] at hsum
    exact pair_sum_pred h.prime hsum
  have p2 : ∀ x ∈ Icc 1 j, (F (x + 2 * (c + 1)) * F (2 * j + 1 - x + 2 * (c + 1)))
      * ((T P q a n (x + 2 * (c + 1)) + 1 : ℕ) : ZMod P) = (-1) ^ T P q a n (x + 2 * (c + 1)) := by
    intro x hx
    have hx' := mem_Icc.mp hx
    have hsum := h.T_add_T_second (m := x + 2 * (c + 1)) (by omega) (by omega)
    rw [show q + (2 * c + 2) - (x + 2 * (c + 1)) = 2 * j + 1 - x + 2 * (c + 1) by omega] at hsum
    exact pair_sum_pred2 h.prime hsum
  -- the product of the T_m + 1, indexed by x
  have s5 : ∏ m ∈ Ico (2 * c + 3) (2 * c + j + 3), ((T P q a n m + 1 : ℕ) : ZMod P)
      = ∏ x ∈ Icc 1 j, ((T P q a n (x + 2 * (c + 1)) + 1 : ℕ) : ZMod P) := by
    have h1 := Finset.prod_Ico_add' (fun m => ((T P q a n m + 1 : ℕ) : ZMod P)) 1 (j + 1) (2 * (c + 1))
    rw [show 1 + 2 * (c + 1) = 2 * c + 3 by ring, show j + 1 + 2 * (c + 1) = 2 * c + j + 3 by ring,
      Finset.Ico_add_one_right_eq_Icc] at h1
    exact h1.symm
  have s6 : ∑ m ∈ Ico (2 * c + 3) (2 * c + j + 3), T P q a n m
      = ∑ x ∈ Icc 1 j, T P q a n (x + 2 * (c + 1)) := by
    have h1 := Finset.sum_Ico_add' (fun m => T P q a n m) 1 (j + 1) (2 * (c + 1))
    rw [show 1 + 2 * (c + 1) = 2 * c + 3 by ring, show j + 1 + 2 * (c + 1) = 2 * c + j + 3 by ring,
      Finset.Ico_add_one_right_eq_Icc] at h1
    exact h1.symm
  have i2 : F (c + 1) = ((((P - 1) / 2)! : ℕ) : ZMod P) := by
    simp only [hF]
    have hm := h.T_mid
    rw [show T P q a n (c + 1) = (P - 1) / 2 by omega]
  have hsecond : (∏ x ∈ Icc 1 j, (F (x + 2 * (c + 1)) * F (2 * j + 1 - x + 2 * (c + 1))))
      * ∏ x ∈ Icc 1 j, ((T P q a n (x + 2 * (c + 1)) + 1 : ℕ) : ZMod P)
      = (-1) ^ ∑ x ∈ Icc 1 j, T P q a n (x + 2 * (c + 1)) := by
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl p2, Finset.prod_pow_eq_pow_sum]
  have hfirst : ∏ m ∈ Ico 1 (c + 1), (F m * F (2 * (c + 1) - m))
      = (-1) ^ ∑ m ∈ Icc 1 c, (T P q a n m + 1) := by
    rw [Finset.prod_congr rfl p1, Finset.prod_pow_eq_pow_sum, Finset.Ico_add_one_right_eq_Icc]
  unfold kExp
  rw [s1, s2, s3, s4, s5, s6, hfirst, i2, pow_add, ← hsecond, show 2 * (c + 1) = 2 * c + 2 by ring]
  ring

/-- `(P − 1)/2 + (r + 1)/2 = qn` in Case II. -/
theorem half (h : CaseII P q a j c n) : q * n = (P - 1) / 2 + (j + 1) := by
  have h1 := h.hP
  have h2 : 2 * q * n = 2 * (q * n) := by ring
  omega

theorem P_odd (h : CaseII P q a j c n) : Odd P := by
  have h1 := h.hP
  have h2 : 2 * q * n = 2 * (q * n) := by ring
  have h3 := h.lt
  have h4 := h.hq
  exact ⟨q * n - j - 1, by omega⟩

theorem two_ne_zero' (h : CaseII P q a j c n) : (2 : ZMod P) ≠ 0 := by
  intro h0
  have h1 : ((2 : ℕ) : ZMod P) = 0 := by exact_mod_cast h0
  rw [ZMod.natCast_eq_zero_iff] at h1
  have h2 := Nat.le_of_dvd (by norm_num) h1
  have h3 := h.lt
  have h4 := h.hq
  omega

/-- "Inside [ ]_P": `2q (T_m + 1)` leaves the remainder of `r − 2x` for `m = q − r + x`, so `(2q)^{(r−1)/2}`
times the product of the `T_m + 1` is the product of the odd numbers `r − 2x`. -/
theorem prod_T_succ (h : CaseII P q a j c n) :
    (2 * (q : ZMod P)) ^ j * ∏ m ∈ Ico (2 * c + 3) (2 * c + j + 3), ((T P q a n m + 1 : ℕ) : ZMod P)
      = ∏ x ∈ Icc 1 j, ((2 * j + 1 - 2 * x : ℕ) : ZMod P) := by
  have hq := h.hq
  have h1 := Finset.prod_Ico_add' (fun m => ((T P q a n m + 1 : ℕ) : ZMod P)) 1 (j + 1) (2 * (c + 1))
  rw [show 1 + 2 * (c + 1) = 2 * c + 3 by ring, show j + 1 + 2 * (c + 1) = 2 * c + j + 3 by ring,
    Finset.Ico_add_one_right_eq_Icc] at h1
  rw [← h1]
  have hstep : ∀ x ∈ Icc 1 j, (2 * (q : ZMod P)) * ((T P q a n (x + 2 * (c + 1)) + 1 : ℕ) : ZMod P)
      = ((2 * j + 1 - 2 * x : ℕ) : ZMod P) := by
    intro x hx
    have hx' := mem_Icc.mp hx
    have t1 := h.two_q_T (m := x + 2 * (c + 1)) (by omega) (by omega)
    have t2 := congrArg (fun y : ℕ => (y : ZMod P)) t1
    simp only [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero, mul_zero, add_zero, Nat.cast_ofNat] at t2
    have hqc : (q : ZMod P) = 2 * ((j : ZMod P) + c + 1) + 1 := by
      rw [hq]
      push_cast
      ring
    rw [Nat.cast_sub (by omega)]
    push_cast at t2 ⊢
    linear_combination t2 + 2 * hqc
  calc (2 * (q : ZMod P)) ^ j * ∏ x ∈ Icc 1 j, ((T P q a n (x + 2 * (c + 1)) + 1 : ℕ) : ZMod P)
      = ∏ x ∈ Icc 1 j, ((2 * (q : ZMod P)) * ((T P q a n (x + 2 * (c + 1)) + 1 : ℕ) : ZMod P)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    _ = _ := Finset.prod_congr rfl hstep

/-- `⌊((P+r)/2)` is `⌊((P−1)/2)` times `(r+1)/2` factors, each of which, doubled, leaves the remainder of
an odd number `2i − 1`. -/
theorem two_pow_mul_factorial (h : CaseII P q a j c n) :
    (2 : ZMod P) ^ (j + 1) * (((q * n)! : ℕ) : ZMod P)
      = ((((P - 1) / 2)! : ℕ) : ZMod P) * ∏ i ∈ Icc 1 (j + 1), ((2 * i - 1 : ℕ) : ZMod P) := by
  obtain ⟨H, hH⟩ : ∃ H, P = 2 * H + 1 := h.P_odd
  have e1 : (P - 1) / 2 = H := by omega
  have hstep : ∀ i ∈ Icc 1 (j + 1), (2 : ZMod P) * ((H + i : ℕ) : ZMod P) = ((2 * i - 1 : ℕ) : ZMod P) := by
    intro i hi
    have hi' := mem_Icc.mp hi
    have h4 : ((2 * (H + i) : ℕ) : ZMod P) = ((P + (2 * i - 1) : ℕ) : ZMod P) := by
      congr 1
      omega
    rw [Nat.cast_add, ZMod.natCast_self, zero_add] at h4
    rw [← h4]
    push_cast
    ring
  have hprod : (2 : ZMod P) ^ (j + 1) * ∏ i ∈ Icc 1 (j + 1), ((H + i : ℕ) : ZMod P)
      = ∏ i ∈ Icc 1 (j + 1), ((2 * i - 1 : ℕ) : ZMod P) := by
    rw [← Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      Nat.add_sub_cancel]
  rw [h.half, e1, factorial_add_eq_prod, Nat.cast_mul, Nat.cast_prod, ← hprod]
  ring

/-- The odd numbers `1, 3, …, 2j − 1`, written from the top down or from the bottom up; and with `2j + 1`. -/
theorem prod_odd (P j : ℕ) :
    ∏ i ∈ Icc 1 (j + 1), ((2 * i - 1 : ℕ) : ZMod P)
      = (∏ x ∈ Icc 1 j, ((2 * j + 1 - 2 * x : ℕ) : ZMod P)) * ((2 * j + 1 : ℕ) : ZMod P) := by
  rw [Finset.prod_Icc_succ_top (by omega), show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
  congr 1
  have h1 := Finset.prod_Ico_reflect (fun i => ((2 * i - 1 : ℕ) : ZMod P)) 1 (m := j + 1) (n := j + 1)
    (by omega)
  rw [show j + 1 + 1 - (j + 1) = 1 by omega, show j + 1 + 1 - 1 = j + 1 by omega,
    Finset.Ico_add_one_right_eq_Icc] at h1
  rw [← h1]
  refine Finset.prod_congr rfl fun x hx => ?_
  have hx' := mem_Icc.mp hx
  congr 1
  omega

/-- **Notebook lines 214–221, Case II, with the sign restored.** The page: "all the terms except
t·(−1)^k q^{(r+1)/2} gets cancelled. L.H.S = q^{(P+r)/2} ∴ q^((P−1)/2) R_P = t·(−1)^k." The true result has the
further factor `(−1)^((P+1)/2)`, the value of `(⌊((P−1)/2))²`.

*Faithfulness: CORRECTED. The notebook's outline carried out: equation (i) with `n = (P + r)/(2q)`, the two
kinds of pairs, the isolated terms `⌊((P−1)/2)` and `⌊(n − 1)`, and the cancellation of the odd numbers
`1, 3, …, r`.* -/
theorem main (h : CaseII P q a j c n) :
    (q : ZMod P) ^ ((P - 1) / 2)
      = (-1) ^ (n * (q - 1) + ∑ m ∈ Icc 1 (j + c + 1), (N P q a m + 1) + kExp P q a j c n
          + (P + 1) / 2) := by
  have hq := h.hq
  have hlt := h.lt
  have hPp := Fact.mk h.prime
  have hi := formula_ii_odd h.prime h.lt h.series (k := j + c + 1) hq (n := n)
    (fun r hr0 hr => (h.T_spec hr0 hr).1)
  have hprod : ∏ r ∈ Ico 1 q, (((N P q a r - n)! : ℕ) : ZMod P)
      = ∏ m ∈ Ico 1 q, (((T P q a n m)! : ℕ) : ZMod P) := rfl
  rw [hprod] at hi
  have hpf := h.prod_T_factorial
  have ha := h.prod_T_succ
  rw [mul_pow] at ha
  have hb := h.two_pow_mul_factorial
  have hd := prod_odd P j
  have hc := Rediscovery.V1.Ch5.half_factorial_sq h.prime h.P_odd
  -- n = (n − 1) + 1, and 2 q n leaves the remainder of r
  have hTe := h.T_e
  have hn1 : ((n ! : ℕ) : ZMod P)
      = ((n : ℕ) : ZMod P) * (((T P q a n (2 * c + 2))! : ℕ) : ZMod P) := by
    conv_lhs => rw [← hTe]
    rw [Nat.factorial_succ, Nat.cast_mul, hTe]
  have ha3 : 2 * (q : ZMod P) * (n : ZMod P) = ((2 * j + 1 : ℕ) : ZMod P) := by
    have h1 := congrArg (fun y : ℕ => (y : ZMod P)) h.hP
    simp only [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero, zero_add, Nat.cast_ofNat] at h1
    push_cast at h1 ⊢
    linear_combination -h1
  rw [hn1] at hi
  -- names
  set U : ZMod P := ∏ m ∈ Ico (2 * c + 3) (2 * c + j + 3), ((T P q a n m + 1 : ℕ) : ZMod P) with hU
  set D₁ : ZMod P := ∏ x ∈ Icc 1 j, ((2 * j + 1 - 2 * x : ℕ) : ZMod P) with hD₁
  set D₂ : ZMod P := ∏ i ∈ Icc 1 (j + 1), ((2 * i - 1 : ℕ) : ZMod P) with hD₂
  set Fprod : ZMod P := ∏ m ∈ Ico 1 q, (((T P q a n m)! : ℕ) : ZMod P) with hFprod
  set r' : ZMod P := ((2 * j + 1 : ℕ) : ZMod P) with hr'
  set s : ZMod P := (-1) ^ (n * (q - 1) + ∑ m ∈ Icc 1 (j + c + 1), (N P q a m + 1)) with hs
  set κ : ZMod P := (-1) ^ kExp P q a j c n with hκ
  set nf1 : ZMod P := (((T P q a n (2 * c + 2))! : ℕ) : ZMod P) with hnf1
  set hf : ZMod P := (((q * n)! : ℕ) : ZMod P) with hhf
  set Hf : ZMod P := ((((P - 1) / 2)! : ℕ) : ZMod P) with hHf
  -- non-zero quantities
  have hT_lt : T P q a n (2 * c + 2) < P :=
    lt_of_le_of_lt (Nat.sub_le _ _) (N_lt h.lt h.series (by omega) (by omega))
  have hnf0 : nf1 ≠ 0 := Rediscovery.V1.Ch5.cast_factorial_ne_zero h.prime hT_lt
  have hr0 : r' ≠ 0 := by
    rw [hr', Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hD0 : D₁ ≠ 0 := by
    rw [hD₁, Finset.prod_ne_zero_iff]
    intro x hx
    have hx' := mem_Icc.mp hx
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hq0 : (q : ZMod P) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hlt
  -- cancel ⌊(n − 1)
  have main2 : (q : ZMod P) ^ (q * n) * (n : ZMod P) * U = s * κ * hf * Hf := by
    have h1 : ((q : ZMod P) ^ (q * n) * (n : ZMod P) * U) * nf1 = (s * κ * hf * Hf) * nf1 := by
      linear_combination U * hi + (s * hf) * hpf
    exact mul_right_cancel₀ hnf0 h1
  -- the algebra
  have key : (q : ZMod P) ^ (q * n) * (r' * D₁)
      = s * κ * (-1) ^ ((P + 1) / 2) * (q : ZMod P) ^ (j + 1) * (r' * D₁) := by
    linear_combination (2 ^ (j + 1) * (q : ZMod P) ^ (j + 1)) * main2
      - ((q : ZMod P) ^ (q * n) * 2 ^ j * (q : ZMod P) ^ j * U) * ha3
      - ((q : ZMod P) ^ (q * n) * r') * ha
      + (s * κ * Hf * (q : ZMod P) ^ (j + 1)) * hb
      + (s * κ * (q : ZMod P) ^ (j + 1) * D₂) * hc
      + (s * κ * (-1) ^ ((P + 1) / 2) * (q : ZMod P) ^ (j + 1)) * hd
  have key2 := mul_right_cancel₀ (mul_ne_zero hr0 hD0) key
  rw [h.half, pow_add] at key2
  have key3 := mul_right_cancel₀ (pow_ne_zero (j + 1) hq0) key2
  rw [key3, hs, hκ, ← pow_add, ← pow_add]

end CaseII

/-- **Notebook line 229 (as on the page).** `K₁` in Case II: `Σ_{m=1}^{(q−r)/2−1} a_m + Σ_{m=q−r+1}^{q−(r+1)/2} a_m`,
with `q − r = 2c + 2` and `q − (r+1)/2 = 2c + j + 2`. -/
def K1II (a : ℕ → ℕ) (j c : ℕ) : ℕ := ∑ m ∈ Icc 1 c, a m + ∑ m ∈ Ico (2 * c + 3) (2 * c + j + 3), a m

/-- The parity computation of Case II ("Again simplifying as in case I", line 225). -/
theorem parity_caseII {q P j c n H S Y X₁ X₂ Ka Kb t tj tc : ℕ} (hq : q = 2 * (j + c + 1) + 1)
    (hP : P = 2 * H + 1) (hH : q * n = H + (j + 1))
    (I1 : q * Y + t = S * P + (j + c + 1) * q)
    (I2 : q * X₁ + tc + c * (q * n) = Ka * P)
    (I3 : q * X₂ + (tj + j * (2 * c + 2)) + j * (q * n) = Kb * P)
    (I4 : tj + tc + j * c + (j + c + 1) = t) :
    (n * (q - 1) + Y + ((X₁ + c) + X₂) + (H + 1)) % 2
      = (S + (Ka + Kb) + 1 + (j + c + 1) * H) % 2 := by
  rw [← ZMod.natCast_eq_natCast_iff']
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hq2 : (q : ZMod 2) = 1 := by
    rw [hq]
    push_cast
    linear_combination ((j : ZMod 2) + c + 1) * h2
  have hP2 : (P : ZMod 2) = 1 := by
    rw [hP]
    push_cast
    linear_combination (H : ZMod 2) * h2
  have hqm : ((q - 1 : ℕ) : ZMod 2) = 0 := by
    rw [show q - 1 = 2 * (j + c + 1) by omega]
    push_cast
    linear_combination ((j : ZMod 2) + c + 1) * h2
  have c1 := congrArg (Nat.cast : ℕ → ZMod 2) I1
  have c2 := congrArg (Nat.cast : ℕ → ZMod 2) I2
  have c3 := congrArg (Nat.cast : ℕ → ZMod 2) I3
  have c4 := congrArg (Nat.cast : ℕ → ZMod 2) I4
  have c5 := congrArg (Nat.cast : ℕ → ZMod 2) hH
  push_cast at c1 c2 c3 c4 c5
  rw [hq2, hP2] at c1 c2 c3
  rw [hq2] at c5
  have eY : (Y : ZMod 2) = S + (j + c + 1) + t := by linear_combination c1 - (t : ZMod 2) * h2
  have eX1 : (X₁ : ZMod 2) = Ka + tc + c * n := by
    linear_combination c2 - ((tc : ZMod 2) + c * n) * h2
  have eX2 : (X₂ : ZMod 2) = Kb + tj + j * n := by
    linear_combination c3 - ((tj : ZMod 2) + j * n + j * (c + 1)) * h2
  have eH : (H : ZMod 2) = n + j + 1 := by linear_combination -c5 - ((j : ZMod 2) + 1) * h2
  push_cast
  rw [hqm, eY, eX1, eX2, eH, ← c4]
  generalize (S : ZMod 2) = s
  generalize (Ka : ZMod 2) = ka
  generalize (Kb : ZMod 2) = kb
  generalize (tj : ZMod 2) = x
  generalize (tc : ZMod 2) = y
  generalize (j : ZMod 2) = u
  generalize (c : ZMod 2) = v
  generalize (n : ZMod 2) = w
  revert s ka kb x y u v w
  decide

namespace CaseII

variable {j c n : ℕ}

theorem sum_N (h : CaseII P q a j c n) :
    q * ∑ m ∈ Icc 1 (j + c + 1), (N P q a m + 1) + ∑ m ∈ Icc 1 (j + c + 1), m
      = S1 a (j + c + 1) * P + (j + c + 1) * q := by
  have hq := h.hq
  have hterm : ∑ m ∈ Icc 1 (j + c + 1), (q * (N P q a m + 1) + m)
      = ∑ m ∈ Icc 1 (j + c + 1), (a m * P + q) :=
    Finset.sum_congr rfl fun m hm => by
      have hm' := mem_Icc.mp hm
      have := mul_N_add h.lt h.series (r := m) (by omega) (by omega)
      rw [mul_add, mul_one]
      omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Nat.card_Icc] at hterm
  simp only [smul_eq_mul, Nat.add_sub_cancel] at hterm
  exact hterm

theorem sum_T_first (h : CaseII P q a j c n) :
    q * ∑ m ∈ Icc 1 c, T P q a n m + ∑ m ∈ Icc 1 c, m + c * (q * n) = (∑ m ∈ Icc 1 c, a m) * P := by
  have hq := h.hq
  have hterm : ∑ m ∈ Icc 1 c, (q * T P q a n m + m + q * n) = ∑ m ∈ Icc 1 c, a m * P :=
    Finset.sum_congr rfl fun m hm => by
      have hm' := mem_Icc.mp hm
      exact (h.T_spec (m := m) (by omega) (by omega)).2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Nat.card_Icc, ← Finset.sum_mul] at hterm
  simp only [smul_eq_mul, Nat.add_sub_cancel] at hterm
  exact hterm

theorem sum_T_second (h : CaseII P q a j c n) :
    q * ∑ m ∈ Ico (2 * c + 3) (2 * c + j + 3), T P q a n m
        + (∑ m ∈ Icc 1 j, m + j * (2 * c + 2)) + j * (q * n)
      = (∑ m ∈ Ico (2 * c + 3) (2 * c + j + 3), a m) * P := by
  have hq := h.hq
  have hterm : ∑ m ∈ Ico (2 * c + 3) (2 * c + j + 3), (q * T P q a n m + m + q * n)
      = ∑ m ∈ Ico (2 * c + 3) (2 * c + j + 3), a m * P :=
    Finset.sum_congr rfl fun m hm => by
      have hm' := mem_Ico.mp hm
      exact (h.T_spec (m := m) (by omega) (by omega)).2
  have hshift : ∑ m ∈ Ico (2 * c + 3) (2 * c + j + 3), m = ∑ m ∈ Icc 1 j, m + j * (2 * c + 2) := by
    have := sum_Ico_shift' (2 * c + 2) j
    rw [show 2 * c + 2 + 1 = 2 * c + 3 by ring, show 2 * c + 2 + j + 1 = 2 * c + j + 3 by ring] at this
    exact this
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Nat.card_Ico, ← Finset.sum_mul, hshift] at hterm
  simp only [smul_eq_mul] at hterm
  rw [show 2 * c + j + 3 - (2 * c + 3) = j by omega] at hterm
  exact hterm

/-- **Notebook lines 225–229, Case II.** "Again simplifying as in case I for R.H.S we shall again end up
finding that q^((P−1)/2) R_P = (−1)^{S + K₁ − 1 + ((q−1)/2)((P−1)/2)}. Here S = Σ_{m=1}^{(q−1)/2} a_m and
K₁ = Σ_{m=1}^{(q−r)/2−1} a_m + Σ_{m=q−r+1}^{q−(r+1)/2} a_m."

*Faithfulness: GAP FILLED (the notebook says "as in case I" and gives the result; carried out here).* -/
theorem line_174 (h : CaseII P q a j c n) :
    (q : ZMod P) ^ ((P - 1) / 2)
      = (-1) ^ (S1 a (j + c + 1) + K1II a j c + 1 + (j + c + 1) * ((P - 1) / 2)) := by
  rw [h.main]
  apply neg_one_pow_congr
  have hhalf := h.half
  have hP : P = 2 * ((P - 1) / 2) + 1 := by
    obtain ⟨u, hu⟩ := h.P_odd
    omega
  have hk : kExp P q a j c n
      = (∑ m ∈ Icc 1 c, T P q a n m + c) + ∑ m ∈ Ico (2 * c + 3) (2 * c + j + 3), T P q a n m := by
    unfold kExp
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
    simp only [smul_eq_mul, mul_one, Nat.add_sub_cancel]
  have hpar := parity_caseII (q := q) (P := P) (j := j) (c := c) (n := n) (H := (P - 1) / 2)
    h.hq hP hhalf h.sum_N h.sum_T_first h.sum_T_second (tri_add j c)
  rw [hk, show (P + 1) / 2 = (P - 1) / 2 + 1 by omega]
  unfold K1II
  exact hpar

/-- **Notebook line 275.** "It can be similarly proved for Case II where r is even": `K₁ + 1` has the parity
of `1 + 2 + … + (q−1)/2` in Case II too.

*Faithfulness: FAITHFUL, DETAIL ADDED ("similarly": the isolated terms are now `a_{q−r} = 1` and
`a_{(q−r)/2} = (q+1)/2`).* -/
theorem K1_parity (h : CaseII P q a j c n) :
    (K1II a j c + 1) % 2 = (∑ m ∈ Icc 1 (j + c + 1), m) % 2 := by
  classical
  have hq := h.hq
  have hq1 : 1 < q := by omega
  have hr := h.rem
  set I : Finset ℕ := Icc 1 c ∪ Ico (2 * c + 3) (2 * c + j + 3) with hI
  have hmemI : ∀ m, m ∈ I ↔ (1 ≤ m ∧ m ≤ c) ∨ (2 * c + 3 ≤ m ∧ m < 2 * c + j + 3) := by
    intro m
    rw [hI, mem_union, mem_Icc, mem_Ico]
  have hdisj : Disjoint (Icc 1 c) (Ico (2 * c + 3) (2 * c + j + 3)) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    have := mem_Icc.mp h1
    have := mem_Ico.mp h2
    omega
  have hinj : Set.InjOn a ↑I := by
    intro m hm m' hm' heq
    have h1 := (hmemI m).mp hm
    have h1' := (hmemI m').mp hm'
    exact a_injective h.lt h.series (by omega) (by omega) (by omega) (by omega) heq
  have har := a_rem h.prime hq1 h.lt h.series (r := 2 * c + 2) (by omega) (by omega) hr
  have hrange : ∀ b ∈ I.image a, 2 ≤ b ∧ b ≤ 2 * (j + c + 1) := by
    intro b hb
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hb
    have h1 := (hmemI m).mp hm
    have b1 := h.series.pos m (by omega) (by omega)
    have b2 := h.series.lt m (by omega) (by omega)
    have hne : a m ≠ 1 := by
      intro h1'
      have := a_injective h.lt h.series (m := m) (m' := 2 * c + 2) (by omega) (by omega) (by omega)
        (by omega) (h1'.trans har.symm)
      omega
    omega
  have hcomp : ∀ b ∈ I.image a, ∀ b' ∈ I.image a, b + b' ≠ 2 * (j + c + 1) + 2 := by
    intro b hb b' hb' hsum
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hb
    obtain ⟨m', hm', rfl⟩ := mem_image.mp hb'
    have h1 := (hmemI m).mp hm
    have h1' := (hmemI m').mp hm'
    rcases h1 with hlow | hhigh
    · have hc := a_add_a_complement h.prime hq1 h.lt h.series (m := m) (m' := 2 * c + 2 - m)
        (by omega) (by omega) (by omega) (by omega)
        (by rw [hr, show m + (2 * c + 2 - m) = 2 * c + 2 by omega, Nat.mod_eq_of_lt (by omega)])
      have heq : a m' = a (2 * c + 2 - m) := by omega
      have := a_injective h.lt h.series (m := m') (m' := 2 * c + 2 - m) (by omega) (by omega) (by omega)
        (by omega) heq
      omega
    · have hc := a_add_a_complement h.prime hq1 h.lt h.series (m := m) (m' := q + (2 * c + 2) - m)
        (by omega) (by omega) (by omega) (by omega)
        (by rw [hr, show m + (q + (2 * c + 2) - m) = 2 * c + 2 + q by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)])
      have heq : a m' = a (q + (2 * c + 2) - m) := by omega
      have := a_injective h.lt h.series (m := m') (m' := q + (2 * c + 2) - m) (by omega) (by omega)
        (by omega) (by omega) heq
      omega
  have hcard : (I.image a).card = (j + c + 1) - 1 := by
    rw [Finset.card_image_of_injOn hinj, hI, Finset.card_union_of_disjoint hdisj, Nat.card_Icc,
      Nat.card_Ico]
    omega
  have hsumB : ∑ b ∈ I.image a, b = K1II a j c := by
    rw [Finset.sum_image hinj, hI, Finset.sum_union hdisj]
    rfl
  have htr := transversal_parity (j + c + 1) (I.image a) hrange hcomp hcard
  rw [hsumB] at htr
  have hsplit : ∑ m ∈ Icc 1 (j + c + 1), m = 1 + ∑ m ∈ Icc 2 (j + c + 1), m := by
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  rw [hsplit]
  omega

/-- **Formula (1) in Case II** (see `CaseI.formula_1` and `formula_1`).

*Faithfulness: GAP FILLED (the notebook's outline of Case II, carried out).* -/
theorem formula_1 (h : CaseII P q a j c n) :
    (q : ZMod P) ^ ((P - 1) / 2)
      = (-1) ^ ((q - 1) * (P - 1) / 4 + (q - 1) * (q + 1) / 8 + S1 a ((q - 1) / 2)) := by
  rw [h.line_174]
  apply neg_one_pow_congr
  have hq := h.hq
  have hK := h.K1_parity
  have htri := Rediscovery.V1.Ch5.sum_Icc_id_mul_two (j + c + 1)
  obtain ⟨H, hH⟩ : ∃ H, P = 2 * H + 1 := h.P_odd
  have e1 : (P - 1) / 2 = H := by omega
  have e2 : (q - 1) * (P - 1) / 4 = (j + c + 1) * H := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [hq, hH, show 2 * (j + c + 1) + 1 - 1 = 2 * (j + c + 1) by omega,
      show 2 * H + 1 - 1 = 2 * H by omega]
    ring
  have e3 : (q - 1) * (q + 1) / 8 = ∑ m ∈ Icc 1 (j + c + 1), m := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [hq, show 2 * (j + c + 1) + 1 - 1 = 2 * (j + c + 1) by omega]
    calc 2 * (j + c + 1) * (2 * (j + c + 1) + 1 + 1) = 4 * ((j + c + 1) * (j + c + 1 + 1)) := by ring
      _ = 4 * ((∑ m ∈ Icc 1 (j + c + 1), m) * 2) := by rw [htri]
      _ = (∑ m ∈ Icc 1 (j + c + 1), m) * 8 := by ring
  have e4 : (q - 1) / 2 = j + c + 1 := by omega
  rw [e1, e2, e3, e4]
  omega

end CaseII

/-! ## Formula (1), and what follows from it (lines 275–290) -/

/-- **Notebook lines 275–284, formula (1).** "Thus, we have for both cases the following formula — If q is odd
prime, q^((P−1)/2) R_P = (−1)^{(q−1)(P−1)/4 + (q−1)(q+1)/8 + S}, where S = Σ_{m=1}^{(q−1)/2} a_m, a_m < q,
where q = F(a_m P − m) … This formula is true also when q is odd but composite."

For every odd `q` with `3 ≤ q < P`, `P` prime; `q` need not be prime.

Classical: **the law of quadratic reciprocity** (Euler 1783, Legendre 1785; first proved by Gauss, 1796), in
the form in which the sign `(q/P)` is given by the remainders of `P` on division by `q` (through `S`) and by
`4`. I have not seen it derived this way, from a factorial congruence and Wilson's theorem alone; that has
not been checked against the literature.

*Faithfulness: GAP FILLED. The proof is the notebook's: equation (i) from the previous volume, the choice
of `n`, the complementary pairs, "Calculation of k", the constancy of `(−1)^{K₁}`. Three things are added: the
sign of `(⌊((P−1)/2))²` that the page drops (`CaseI.main`, `CaseII.main`); the simplification of the exponent,
which the page leaves out; and Case II in full, which the page only outlines. The library's quadratic
reciprocity is not used.* -/
theorem formula_1 (hP : P.Prime) (hq3 : 3 ≤ q) (hqodd : Odd q) (hqP : q < P)
    (h : IsMultipleSeries P q a) :
    (q : ZMod P) ^ ((P - 1) / 2)
      = (-1) ^ ((q - 1) * (P - 1) / 4 + (q - 1) * (q + 1) / 8 + S1 a ((q - 1) / 2)) := by
  obtain ⟨k, hk⟩ := hqodd
  have hPodd : Odd P := hP.odd_of_ne_two (by omega)
  obtain ⟨H, hH⟩ := hPodd
  have hdiv := Nat.div_add_mod P q
  have hr_lt : P % q < q := Nat.mod_lt P (by omega)
  have hr_pos : 0 < P % q := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have hdvd : q ∣ P := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hP).mp hdvd with h1 | h1 <;> omega
  rcases Nat.even_or_odd (P % q) with ⟨e, he⟩ | ⟨j, hj⟩
  · -- Case II: the remainder is even
    have hdodd : Odd (P / q) := by
      by_contra hc
      rw [Nat.not_odd_iff_even] at hc
      obtain ⟨x, hx⟩ := (hc.mul_left q : Even (q * (P / q)))
      omega
    obtain ⟨n', hn'⟩ := hdodd
    have hcase : CaseII P q a (k - e) (e - 1) (n' + 1) :=
      { prime := hP
        lt := hqP
        series := h
        hq := by omega
        hP := by
          have h1 : q * (P / q) = q * (2 * n' + 1) := by rw [hn']
          have h2 : q * (2 * n' + 1) = 2 * q * n' + q := by ring
          have h3 : 2 * q * (n' + 1) = 2 * q * n' + 2 * q := by ring
          omega }
    exact hcase.formula_1
  · -- Case I: the remainder is odd
    have hdeven : Even (P / q) := by
      by_contra hc
      rw [Nat.not_even_iff_odd] at hc
      obtain ⟨x, hx⟩ := (Odd.mul ⟨k, hk⟩ hc : Odd (q * (P / q)))
      omega
    obtain ⟨n, hn⟩ := hdeven
    have hcase : CaseI P q a j (k - j - 1) n :=
      { prime := hP
        lt := hqP
        series := h
        hq := by omega
        hP := by
          have h1 : q * (P / q) = q * (n + n) := by rw [hn]
          have h2 : q * (n + n) = 2 * q * n := by ring
          omega }
    exact hcase.formula_1

/-- **Notebook line 282, the boxed form (1).** "or, q^((P−1)/2) R_P = (−1)^{(q−1)(2P+q−1)/8 + S} … (1)."

*Faithfulness: FAITHFUL (the two exponents are equal).* -/
theorem formula_1_boxed (hP : P.Prime) (hq3 : 3 ≤ q) (hqodd : Odd q) (hqP : q < P)
    (h : IsMultipleSeries P q a) :
    (q : ZMod P) ^ ((P - 1) / 2) = (-1) ^ ((q - 1) * (2 * P + q - 1) / 8 + S1 a ((q - 1) / 2)) := by
  rw [formula_1 hP hq3 hqodd hqP h]
  obtain ⟨k, hk⟩ := hqodd
  obtain ⟨H, hH⟩ := hP.odd_of_ne_two (by omega)
  have htri := Rediscovery.V1.Ch5.sum_Icc_id_mul_two k
  have e2 : (q - 1) * (P - 1) / 4 = k * H := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [hk, hH, show 2 * k + 1 - 1 = 2 * k by omega, show 2 * H + 1 - 1 = 2 * H by omega]
    ring
  have e3 : (q - 1) * (q + 1) / 8 = ∑ m ∈ Icc 1 k, m := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [hk, show 2 * k + 1 - 1 = 2 * k by omega]
    calc 2 * k * (2 * k + 1 + 1) = 4 * (k * (k + 1)) := by ring
      _ = 4 * ((∑ m ∈ Icc 1 k, m) * 2) := by rw [htri]
      _ = (∑ m ∈ Icc 1 k, m) * 8 := by ring
  have e5 : (q - 1) * (2 * P + q - 1) / 8 = k * H + ∑ m ∈ Icc 1 k, m := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [hk, hH, show 2 * k + 1 - 1 = 2 * k by omega,
      show 2 * (2 * H + 1) + (2 * k + 1) - 1 = 4 * H + 2 * k + 2 by omega]
    calc 2 * k * (4 * H + 2 * k + 2) = 8 * (k * H) + 4 * (k * (k + 1)) := by ring
      _ = 8 * (k * H) + 4 * ((∑ m ∈ Icc 1 k, m) * 2) := by rw [htri]
      _ = (k * H + ∑ m ∈ Icc 1 k, m) * 8 := by ring
  rw [e2, e3, e5]

/-- **Notebook line 285.** "If P₁ and P₂ are two prime nos. such that ᴾ¹R_q = ᴾ²R_q, then we have
S₁ = S₂ = S": the numbers `a_m`, and so `S`, depend only on the remainder of `P` on division by `q`.

*Faithfulness: FAITHFUL, DETAIL ADDED (stated without reason on the page).* -/
theorem S_eq_of_rem_eq {P₁ P₂ : ℕ} {a₁ a₂ : ℕ → ℕ} (hP₁ : P₁.Prime) (hq1 : 1 < q) (hq₁ : q < P₁)
    (hq₂ : q < P₂) (h₁ : IsMultipleSeries P₁ q a₁) (h₂ : IsMultipleSeries P₂ q a₂)
    (hrem : P₁ % q = P₂ % q) (k : ℕ) (hk : k < q) : S1 a₁ k = S1 a₂ k := by
  unfold S1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := mem_Icc.mp hm
  have hcop := coprime_q_P hP₁ (by omega) hq₁
  -- a₁(m) P₁ and a₂(m) P₁ leave the same remainder m
  have e1 := a_mul_mod hq₁ h₁ (m := m) (by omega) (by omega)
  have e2 := a_mul_mod hq₂ h₂ (m := m) (by omega) (by omega)
  have e3 : a₂ m * P₁ % q = m := by
    rw [Nat.mul_mod, hrem, ← Nat.mul_mod]
    exact e2
  have h1 : a₁ m * P₁ ≡ a₂ m * P₁ [MOD q] := by rw [Nat.ModEq, e1, e3]
  have h3 : a₁ m ≡ a₂ m [MOD q] := Nat.ModEq.cancel_right_of_coprime hcop h1
  rw [Nat.ModEq, Nat.mod_eq_of_lt (h₁.lt m (by omega) (by omega)),
    Nat.mod_eq_of_lt (h₂.lt m (by omega) (by omega))] at h3
  exact h3

/-- **Notebook lines 285–290.** "∴ If q^((P₁−1)/2) R_{P₁} = r₁ and q^((P₂−1)/2) R_{P₂} = r₂ then r₁/r₂ =
(−1)^{((q−1)/8)(2P₁ + q − 1 − 2P₂ − (q−1))} = (−1)^{(q−1)(P₁−P₂)/4}. If r₂ is known, r₁ can be found out."

The two remainders are `(−1)^{e₁}` and `(−1)^{e₂}`, and `e₁ + e₂` has the parity of `(q−1)(P₁−P₂)/4`.

Classical: **Euler's form of the law of quadratic reciprocity** (Euler, 1783): whether `q` is a square
modulo `P` depends only on the remainder of `P` on division by `4q`.

*Faithfulness: FAITHFUL (formula (1) for `P₁` and for `P₂`, with `S₁ = S₂`).* -/
theorem ratio_of_two_primes {P₁ P₂ : ℕ} {a₁ a₂ : ℕ → ℕ} (hP₁ : P₁.Prime) (hP₂ : P₂.Prime) (hq3 : 3 ≤ q)
    (hqodd : Odd q) (hq₁ : q < P₁) (hq₂ : q < P₂) (h₁ : IsMultipleSeries P₁ q a₁)
    (h₂ : IsMultipleSeries P₂ q a₂) (hrem : P₁ % q = P₂ % q) (hle : P₂ ≤ P₁) :
    ∃ e₁ e₂ : ℕ, (q : ZMod P₁) ^ ((P₁ - 1) / 2) = (-1) ^ e₁ ∧ (q : ZMod P₂) ^ ((P₂ - 1) / 2) = (-1) ^ e₂ ∧
      (e₁ + e₂) % 2 = ((q - 1) * (P₁ - P₂) / 4) % 2 := by
  refine ⟨_, _, formula_1 hP₁ hq3 hqodd hq₁ h₁, formula_1 hP₂ hq3 hqodd hq₂ h₂, ?_⟩
  have hS := S_eq_of_rem_eq hP₁ (by omega) hq₁ hq₂ h₁ h₂ hrem ((q - 1) / 2) (by omega)
  rw [hS]
  obtain ⟨k, hk⟩ := hqodd
  obtain ⟨H₁, hH₁⟩ := hP₁.odd_of_ne_two (by omega)
  obtain ⟨H₂, hH₂⟩ := hP₂.odd_of_ne_two (by omega)
  have e1 : (q - 1) * (P₁ - 1) / 4 = k * H₁ := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [hk, hH₁, show 2 * k + 1 - 1 = 2 * k by omega, show 2 * H₁ + 1 - 1 = 2 * H₁ by omega]
    ring
  have e2 : (q - 1) * (P₂ - 1) / 4 = k * H₂ := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [hk, hH₂, show 2 * k + 1 - 1 = 2 * k by omega, show 2 * H₂ + 1 - 1 = 2 * H₂ by omega]
    ring
  have e3 : (q - 1) * (P₁ - P₂) / 4 = k * H₁ - k * H₂ := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [hk, hH₁, hH₂, show 2 * k + 1 - 1 = 2 * k by omega,
      show 2 * H₁ + 1 - (2 * H₂ + 1) = 2 * (H₁ - H₂) by omega, ← Nat.mul_sub]
    ring
  have hmono : k * H₂ ≤ k * H₁ := Nat.mul_le_mul_left k (by omega)
  rw [e1, e2, e3]
  omega

/-- **Euler's criterion for `q`, as a by-product (line 56: "since q^((P−1)/2) R_P = ±1").** The derivation
does not assume it: formula (1) gives `q^((P−1)/2) = ±1` inside `[ ]_P`. -/
theorem pow_half_eq_one_or_neg_one (hP : P.Prime) (hq3 : 3 ≤ q) (hqodd : Odd q) (hqP : q < P)
    (h : IsMultipleSeries P q a) :
    (q : ZMod P) ^ ((P - 1) / 2) = 1 ∨ (q : ZMod P) ^ ((P - 1) / 2) = -1 := by
  rw [formula_1 hP hq3 hqodd hqP h]
  exact neg_one_pow_eq_or (ZMod P) _

end Rediscovery.V3.QuadChar
