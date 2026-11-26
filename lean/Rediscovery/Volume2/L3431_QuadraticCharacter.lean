import Mathlib
import Rediscovery.Volume1.Ch5_Sec4_FactorialRemainders
import Rediscovery.Volume1.Ch6_Sec10_GoldenRatio

/-!
# Volume 2, lines 3901–3969: the remainder of `q^((P−1)/2)` on division by a prime `P`

Notebook: `diary/volume_2/raw_research_notebook.md` lines 3901–3969.

**The order of writing is the reverse of the order of the transcript.** From line 3901 to the end of the
file the notebook was written from the back of the book towards the front, so the pages (and the transcript,
which follows the photographs) run backwards. This passage was written in the order

1. lines 3956–3969 (`page98.jpg` left, printed date Friday 6 October): equation (i);
2. lines 3936–3952 (`page97.jpg` right, Thursday 5 October): the denominator, equation (ii);
3. lines 3912–3928 (`page97.jpg` left, Wednesday 4 October): the value of `t`, two special cases, and the
   "Ultimate formula … Without proof";
4. lines 3901–3909 (`page96.jpg` right, Tuesday 3 October): composite `m`; the remainder of `5^((P−1)/2)`;
   which of `F_{P−1}`, `F_{P+1}` a prime divides.

This file follows the order of writing.

**What comes before it in the notebook.** On the pages written earlier the notebook works out the cases
`q = 2` and `q = 3` by the same method: a product of consecutive numbers below `(P−1)/2`, or below `(P∓1)/3`,
written modulo `P`, then a special value of `n`. It gets `2^((P−1)/2) R_P = (−1)^((P±1)/4)` and
`3^((P−1)/2) R_P = (−1)^((P±1)/6)`, both correctly. The passage here is the generalization to any `q`:
equation (i) below with `q = 3` and `3 = F(P − 1)` is that file's `factorial_third_sub`.

## What the passage does, in modern terms

`q^((P−1)/2)` leaves remainder `1` or `P − 1` on division by an odd prime `P` (Euler's criterion); which one
is the Legendre symbol `(q/P)`. The notebook wants a formula for it. Its route: for `r = 1, …, q − 1` let
`a_r < q` be the number with `q = F(a_r P − r)`, and `N_r = (a_r P − r)/q`. Then `N_r` leaves the same
remainder as `−r/q`, so the product `N_r (N_r − 1) … (N_r − n + 1)` can be worked out; multiplying over all
`r` gives equation (i), a congruence for `q^{qn}` in factorials. The factorials `⌊N_r` pair up to `±1`
(the result of Volume 1, page 46). Up to here every step is proved and correct.

The last step, the "Ultimate formula", is stated "Without proof". **As written it is false** (it gives `−1`
for `q = 3`, `P = 13`, where `3⁶ = 729 = 13·56 + 1`). With two changes it is true, and it is then the law
of quadratic reciprocity (Legendre 1785, Gauss 1796) combined with Gauss's lemma: see
`ultimate_formula_corrected`.

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `ᵃR_b` | remainder of `a` on division by `b` | `a % b` |
| `[a]_R` ("signifies `ᵃR_P`"), remainders with fractions and negatives | arithmetic modulo `P` | `(a : ZMod P)` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `⌊x` | factorial of `x` | `x !` |
| `a_r` (`1 ≤ r < q`) | the number below `q` with `q = F(a_r P − r)` | `a r`, with `IsMultipleSeries P q a` |
| "multiple R-series of `a₁` w.r.t. `q`" | the remainders of `a₁, 2a₁, 3a₁, …` on division by `q` | `fun r => (a₁ * r) % q` |
| `(a_r P − r)/q` | | `N P q a r` |
| `t` | the sign (and, for even `q`, the factor `⌊((P−1)/2)`) in equation (ii) | the power of `−1` in `formula_ii_odd` |
| `F_n` | Fibonacci numbers, `F_1 = F_2 = 1` | `Rediscovery.V1.Ch6.F n` |
-/

namespace Rediscovery.V2.QuadChar

open Finset Nat

/-! ## The numbers `a_r` and `(a_r P − r)/q` (page 98 left, page 97 right) -/

/-- **Notebook lines 3956, 3964 (page 98 left).** "Let 0 < q ≤ P and let q = F(a₁P − 1) where 1 ≤ a₁ < q …
Similarly, if q = F(a₂P − 2) = F(a₃P − 3) … = F(a_{q−1}P − (q−1))": for each `r` from `1` to `q − 1`,
`a_r` is a number from `1` to `q − 1` with `q` a factor of `a_r P − r`. -/
structure IsMultipleSeries (P q : ℕ) (a : ℕ → ℕ) : Prop where
  pos : ∀ r, 0 < r → r < q → 0 < a r
  lt : ∀ r, 0 < r → r < q → a r < q
  dvd : ∀ r, 0 < r → r < q → q ∣ a r * P - r

/-- The whole number `(a_r P − r)/q` of the notebook. -/
def N (P q : ℕ) (a : ℕ → ℕ) (r : ℕ) : ℕ := (a r * P - r) / q

variable {P q : ℕ} {a : ℕ → ℕ}

/-- `q · (a_r P − r)/q + r = a_r P`. -/
theorem mul_N_add (hq : q < P) (h : IsMultipleSeries P q a) {r : ℕ} (hr0 : 0 < r) (hr : r < q) :
    q * N P q a r + r = a r * P := by
  have h1 := h.pos r hr0 hr
  have h2 : r ≤ a r * P :=
    calc r ≤ 1 * P := by omega
      _ ≤ a r * P := Nat.mul_le_mul_right P h1
  unfold N
  rw [Nat.mul_div_cancel' (h.dvd r hr0 hr)]
  omega

/-- `(a_r P − r)/q` is less than `P`. -/
theorem N_lt (hq : q < P) (h : IsMultipleSeries P q a) {r : ℕ} (hr0 : 0 < r) (hr : r < q) :
    N P q a r < P := by
  have e := mul_N_add hq h hr0 hr
  have hlt := h.lt r hr0 hr
  by_contra hc
  have h1 : q * P ≤ q * N P q a r := Nat.mul_le_mul_left q (Nat.le_of_not_lt hc)
  have h2 : a r * P < q * P := Nat.mul_lt_mul_of_pos_right hlt (by omega)
  omega

/-- "Within remainder []s w.r.t. P": `q · (a_r P − r)/q` leaves the remainder of `−r`. -/
theorem cast_q_mul_N (hq : q < P) (h : IsMultipleSeries P q a) {r : ℕ} (hr0 : 0 < r) (hr : r < q) :
    (q : ZMod P) * (N P q a r : ZMod P) = -(r : ZMod P) := by
  have e := congrArg (fun x : ℕ => (x : ZMod P)) (mul_N_add hq h hr0 hr)
  simp only [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero, mul_zero] at e
  linear_combination e

/-- **Notebook lines 3961–3966 (page 98 left).** "∴ ⌊((a₁P−1)/q − n) = ⌊((a₁P−1)/q) / [((a₁P−1)/q)
((a₁P−(1+q))/q) … ((a₁P−(q(n−1)+1))/q)]. Within remainder []s w.r.t P, we have
⌊((a₁P−1)/q − n) / ⌊((a₁P−1)/q) = (−1)ⁿ qⁿ / [1·(1+q)(1+2q)…(1+q(n−1))] … We can similarly get for
(a_r P − r), 1 ≤ r < q: ⌊((a_rP−r)/q − n) / ⌊((a_rP−r)/q) = (−1)ⁿ qⁿ / [r(r+q)…(r+q(n−1))]".

Multiplied out (no fractions): `qⁿ · ⌊N_r` and `(−1)ⁿ · r(r+q)…(r+q(n−1)) · ⌊(N_r − n)` leave the same
remainder.

*Faithfulness: FAITHFUL. The notebook's two steps: `⌊N = ⌊(N−n) · N(N−1)…(N−n+1)`, and each factor
`N − j = (a_r P − (r + qj))/q` leaves the remainder of `−(r + qj)/q`.* -/
theorem page98_single (hq : q < P) (h : IsMultipleSeries P q a) {r : ℕ} (hr0 : 0 < r) (hr : r < q)
    {n : ℕ} (hn : n ≤ N P q a r) :
    (q : ZMod P) ^ n * (((N P q a r)! : ℕ) : ZMod P)
      = (-1) ^ n * (∏ j ∈ range n, ((r + q * j : ℕ) : ZMod P)) * (((N P q a r - n)! : ℕ) : ZMod P) := by
  -- ⌊N = ⌊(N − n) · N(N−1)…(N−n+1)
  have hfact : (N P q a r)! = (N P q a r - n)! * ∏ j ∈ range n, (N P q a r - j) := by
    rw [← Nat.descFactorial_eq_prod_range, Nat.factorial_mul_descFactorial hn]
  -- each factor, times q, leaves the remainder of −(r + q j)
  have hstep : ∀ j ∈ range n, (q : ZMod P) * ((N P q a r - j : ℕ) : ZMod P)
      = -((r + q * j : ℕ) : ZMod P) := by
    intro j hj
    have hjn : j ≤ N P q a r := le_trans (le_of_lt (mem_range.mp hj)) hn
    rw [Nat.cast_sub hjn]
    push_cast
    linear_combination cast_q_mul_N hq h hr0 hr
  have hprod : (q : ZMod P) ^ n * ∏ j ∈ range n, ((N P q a r - j : ℕ) : ZMod P)
      = (-1) ^ n * ∏ j ∈ range n, ((r + q * j : ℕ) : ZMod P) := by
    calc (q : ZMod P) ^ n * ∏ j ∈ range n, ((N P q a r - j : ℕ) : ZMod P)
        = ∏ j ∈ range n, ((q : ZMod P) * ((N P q a r - j : ℕ) : ZMod P)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ = ∏ j ∈ range n, (-((r + q * j : ℕ) : ZMod P)) := Finset.prod_congr rfl hstep
      _ = (-1) ^ n * ∏ j ∈ range n, ((r + q * j : ℕ) : ZMod P) := by
          rw [Finset.prod_neg, Finset.card_range]
  rw [hfact]
  push_cast
  push_cast at hprod
  linear_combination (((N P q a r - n)! : ℕ) : ZMod P) * hprod

/-- **Notebook line 3969 (page 98 left), the denominator "(1·2…(q−1))(q+1)(q+2)…(qn−1)".** The numbers
`r + qj` (`1 ≤ r < q`, `0 ≤ j < n`) are the numbers up to `qn` that are not multiples of `q`; with the
multiples `q, 2q, …, nq` (product `qⁿ ⌊n`) they make up `⌊(qn)`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook writes the product out and says "after simplifying";
here it is an induction on `n`.* -/
theorem prod_residues (q n : ℕ) (hq : 0 < q) :
    (∏ r ∈ Ico 1 q, ∏ j ∈ range n, (r + q * j)) * (q ^ n * n !) = (q * n)! := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- the next block of q numbers: qn+1, …, qn+q
    have hblock : (∏ r ∈ Ico 1 q, (r + q * n)) * (q * (n + 1)) = ∏ i ∈ range q, (q * n + 1 + i) := by
      obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
      rw [Finset.prod_range_succ, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
      congr 1
      · exact Finset.prod_congr rfl fun i _ => by ring
      · ring
    have hnext : (q * (n + 1))! = (q * n)! * ∏ i ∈ range q, (q * n + 1 + i) := by
      rw [← Nat.ascFactorial_eq_prod_range, Nat.factorial_mul_ascFactorial]
      congr 1
    have hsplit : (∏ r ∈ Ico 1 q, ∏ j ∈ range (n + 1), (r + q * j))
        = (∏ r ∈ Ico 1 q, ∏ j ∈ range n, (r + q * j)) * ∏ r ∈ Ico 1 q, (r + q * n) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ => Finset.prod_range_succ _ _
    rw [hsplit, hnext, ← hblock, ← ih, pow_succ, Nat.factorial_succ]
    ring

/-- **Notebook lines 3967–3969 (page 98 left), equation (i).** "Multiplying all of them, we get after
simplifying (−q)^{n(q−1)} / [(1·2…(q−1))(q+1)(q+2)…(qn−1)] = [⌊((a₁P−1)/q − n) … ⌊((a_{q−1}P−(q−1))/q − n)]
/ [⌊((a₁P−1)/q) … ⌊((a_{q−1}P−(q−1))/q)] ⇒ q^{qn} = (−1)^{n(q−1)} (⌊(qn) / ⌊n) [⌊((a₁P−1)/q − n) …] /
[⌊((a₁P−1)/q) …] … (i)".

Multiplied out: `q^{qn} · ⌊n · Π_r ⌊N_r` and `(−1)^{n(q−1)} · ⌊(qn) · Π_r ⌊(N_r − n)` leave the same
remainder on division by `P`. Here `0 < q < P` and `n` is at most every `N_r` (the notebook states
`n ≤ (a₁P−1)/q` only; the argument uses it for every `r`). `P` need not be prime for this step.

I have not seen this congruence stated elsewhere; that has not been checked against the literature.

*Faithfulness: FAITHFUL. The product over `r` of `page98_single`, then `prod_residues`.* -/
theorem formula_i (hq0 : 0 < q) (hq : q < P) (h : IsMultipleSeries P q a) {n : ℕ}
    (hn : ∀ r, 0 < r → r < q → n ≤ N P q a r) :
    (q : ZMod P) ^ (q * n) * ((n ! : ℕ) : ZMod P) * ∏ r ∈ Ico 1 q, (((N P q a r)! : ℕ) : ZMod P)
      = (-1) ^ (n * (q - 1)) * (((q * n)! : ℕ) : ZMod P)
        * ∏ r ∈ Ico 1 q, (((N P q a r - n)! : ℕ) : ZMod P) := by
  -- multiply the q − 1 congruences
  have hall : ∏ r ∈ Ico 1 q, ((q : ZMod P) ^ n * (((N P q a r)! : ℕ) : ZMod P))
      = ∏ r ∈ Ico 1 q, ((-1) ^ n * (∏ j ∈ range n, ((r + q * j : ℕ) : ZMod P))
          * (((N P q a r - n)! : ℕ) : ZMod P)) :=
    Finset.prod_congr rfl fun r hr =>
      page98_single hq h (by have := (mem_Ico.mp hr).1; omega) (mem_Ico.mp hr).2
        (hn r (by have := (mem_Ico.mp hr).1; omega) (mem_Ico.mp hr).2)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico] at hall
  push_cast at hall
  -- the denominators together are ⌊(qn) / (qⁿ ⌊n)
  have hres := congrArg (fun x : ℕ => (x : ZMod P)) (prod_residues q n hq0)
  push_cast at hres
  have hpow : (q : ZMod P) ^ (q * n) = ((q : ZMod P) ^ n) ^ (q - 1) * (q : ZMod P) ^ n := by
    rw [← pow_mul, ← pow_add]
    congr 1
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  have hsign : ((-1 : ZMod P) ^ n) ^ (q - 1) = (-1) ^ (n * (q - 1)) := by rw [← pow_mul]
  rw [hpow, ← hsign, ← hres]
  linear_combination ((q : ZMod P) ^ n * ((n ! : ℕ) : ZMod P)) * hall

/-! ## The denominator of (i) (page 97 right) -/

/-- **Notebook line 3941 (page 97 right).** "Again a_r + a_{q−r} = q."

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook gives no reason; it is that `q` is a factor of
`(a_r + a_{q−r}) P − q` and has no factor in common with the prime `P`, and `0 < a_r + a_{q−r} < 2q`.* -/
theorem a_add_a (hP : P.Prime) (hq : q < P) (h : IsMultipleSeries P q a) {r : ℕ} (hr0 : 0 < r)
    (hr : r < q) : a r + a (q - r) = q := by
  have e1 := mul_N_add hq h hr0 hr
  have e2 := mul_N_add hq h (r := q - r) (by omega) (by omega)
  have hsum : q * (N P q a r + N P q a (q - r) + 1) = (a r + a (q - r)) * P := by
    have h3 : q * (N P q a r + N P q a (q - r) + 1)
        = q * N P q a r + q * N P q a (q - r) + q := by ring
    have h4 : (a r + a (q - r)) * P = a r * P + a (q - r) * P := by ring
    omega
  have hcop : Nat.Coprime q P :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hP).mpr (Nat.not_dvd_of_pos_of_lt (by omega) hq))
  have hdvd : q ∣ a r + a (q - r) := hcop.dvd_of_dvd_mul_right ⟨_, hsum.symm⟩
  obtain ⟨c, hc⟩ := hdvd
  have h1 := h.pos r hr0 hr
  have h2 := h.lt r hr0 hr
  have h3 := h.lt (q - r) (by omega) (by omega)
  have hc2 : c < 2 := by
    by_contra hcon
    have : q * 2 ≤ q * c := Nat.mul_le_mul_left q (Nat.le_of_not_lt hcon)
    omega
  interval_cases c
  · omega
  · omega

/-- **Notebook lines 3936–3940 (page 97 right).** "We notice that, q = F(a₁P − 1) = F(a₁rP − r). But
q = F(a_rP − r) ∴ a_r = (a₁r) R_q ∴ a₁, a₂, …, a_{q−1} is the multiple R series of a₁ w.r.t q": `a_r` is the
remainder of `a₁ r` on division by `q`.

*Faithfulness: FAITHFUL, DETAIL ADDED (`P` is cancelled, which is allowed because `q < P` and `P` is
prime).* -/
theorem a_eq_mul_mod (hP : P.Prime) (hq : q < P) (h : IsMultipleSeries P q a) (hq1 : 1 < q) {r : ℕ}
    (hr0 : 0 < r) (hr : r < q) : a r = (a 1 * r) % q := by
  have e1 := mul_N_add hq h (r := 1) (by norm_num) hq1
  have er := mul_N_add hq h hr0 hr
  have hcop : Nat.Coprime q P :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hP).mpr (Nat.not_dvd_of_pos_of_lt (by omega) hq))
  have h1 : (a 1 * r) * P ≡ a r * P [MOD q] := by
    have h2 : (a 1 * r) * P = q * (N P q a 1 * r) + r := by
      calc (a 1 * r) * P = (a 1 * P) * r := by ring
        _ = (q * N P q a 1 + 1) * r := by rw [e1]
        _ = q * (N P q a 1 * r) + r := by ring
    rw [h2, ← er]
    unfold Nat.ModEq
    rw [Nat.mul_add_mod, Nat.mul_add_mod]
  have h3 : a 1 * r ≡ a r [MOD q] := Nat.ModEq.cancel_right_of_coprime hcop h1
  have h4 := h.lt r hr0 hr
  rw [Nat.ModEq, Nat.mod_eq_of_lt h4] at h3
  exact h3.symm

/-- **Notebook lines 3942–3943 (page 97 right).** "∴ (a_r P − r)/q + (a_{q−r} P − (q − r))/q = P − 1."

*Faithfulness: FAITHFUL.* -/
theorem N_add_N (hP : P.Prime) (hq : q < P) (h : IsMultipleSeries P q a) {r : ℕ} (hr0 : 0 < r)
    (hr : r < q) : N P q a r + N P q a (q - r) = P - 1 := by
  have e1 := mul_N_add hq h hr0 hr
  have e2 := mul_N_add hq h (r := q - r) (by omega) (by omega)
  have ha := a_add_a hP hq h hr0 hr
  have hsum : q * (N P q a r + N P q a (q - r) + 1) = q * P := by
    have h3 : q * (N P q a r + N P q a (q - r) + 1)
        = q * N P q a r + q * N P q a (q - r) + q := by ring
    have h4 : q * P = a r * P + a (q - r) * P := by rw [← add_mul, ha]
    omega
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hsum
  omega

/-- The two factorials of a pair multiply to `±1`: `⌊N_r · ⌊N_{q−r}` leaves the remainder of
`(−1)^{N_r + 1}`. This is the result of Volume 1, page 46, "(⌊(P−1−a) · ⌊a) R_P = −(−1)ᵃ", which itself
comes from Wilson's theorem (Volume 1, §5.3); it is what the notebook uses to pass from the product of line
3945 to the power of `−1` of line 3947.

*Faithfulness: FAITHFUL (the notebook's own earlier result, cited without a reference).* -/
theorem factorial_pair (hP : P.Prime) (hq : q < P) (h : IsMultipleSeries P q a) {r : ℕ} (hr0 : 0 < r)
    (hr : r < q) :
    (((N P q a r)! : ℕ) : ZMod P) * (((N P q a (q - r))! : ℕ) : ZMod P) = (-1) ^ (N P q a r + 1) := by
  have hsum := N_add_N hP hq h hr0 hr
  have hle : N P q a r ≤ P - 1 := by omega
  have h1 := Rediscovery.V1.Ch5.factorial_pred_sub_mul_factorial hP hle
  rw [show P - 1 - N P q a r = N P q a (q - r) by omega] at h1
  rw [pow_succ]
  linear_combination h1

/-- For odd `q = 2k + 1`, a product over `r = 1, …, q − 1` taken in the pairs `r`, `q − r`. -/
theorem prod_pairs_odd {M : Type*} [CommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∏ r ∈ Ico 1 (2 * k + 1), f r = ∏ r ∈ Icc 1 k, (f r * f (2 * k + 1 - r)) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_mul_distrib,
    Finset.prod_Ico_reflect f 1 (m := k + 1) (n := 2 * k + 1) (by omega)]
  rw [show 2 * k + 1 + 1 - (k + 1) = k + 1 by omega, show 2 * k + 1 + 1 - 1 = 2 * k + 1 by omega]
  exact (Finset.prod_Ico_consecutive f (by omega) (by omega)).symm

/-- For even `q = 2k`, the same, with the middle term `r = k` left over. -/
theorem prod_pairs_even {M : Type*} [CommMonoid M] (f : ℕ → M) {k : ℕ} (hk : 0 < k) :
    ∏ r ∈ Ico 1 (2 * k), f r = (∏ r ∈ Ico 1 k, (f r * f (2 * k - r))) * f k := by
  rw [Finset.prod_mul_distrib, Finset.prod_Ico_reflect f 1 (m := k) (n := 2 * k) (by omega)]
  rw [show 2 * k + 1 - k = k + 1 by omega, show 2 * k + 1 - 1 = 2 * k by omega]
  rw [← Finset.prod_Ico_consecutive f (show 1 ≤ k by omega) (show k ≤ 2 * k by omega),
    ← Finset.prod_Ico_consecutive f (show k ≤ k + 1 by omega) (show k + 1 ≤ 2 * k by omega)]
  simp only [Nat.Ico_succ_singleton, Finset.prod_singleton]
  rw [mul_assoc, mul_comm (f k)]

/-- **Notebook lines 3944–3947 (page 97 right), `q` odd.** "∴ Denom. of R.H.S becomes
Π_{r=1}^{(q−1)/2} ⌊((a_rP−r)/q) ⌊((a_{q−r}P−(q−r))/q) (If q is odd) … In []_R, RHS denom =
(−1)^{Σ_{r=1}^{(q−1)/2} ((a_rP−r)/q − 1)} (If q is odd)".

The page has `− 1` in the exponent; `+ 1` is used here to stay in the whole numbers. The two exponents
differ by the even number `q − 1`, so the powers of `−1` are equal.

*Faithfulness: FAITHFUL.* -/
theorem denominator_odd (hP : P.Prime) (hq : q < P) (h : IsMultipleSeries P q a) {k : ℕ}
    (hk : q = 2 * k + 1) :
    ∏ r ∈ Ico 1 q, (((N P q a r)! : ℕ) : ZMod P) = (-1) ^ ∑ r ∈ Icc 1 k, (N P q a r + 1) := by
  subst hk
  rw [prod_pairs_odd, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun r hr =>
    factorial_pair hP hq h (by have := (mem_Icc.mp hr).1; omega) (by have := (mem_Icc.mp hr).2; omega)

/-- **Notebook line 3946 (page 97 right): the middle term for even `q`.** With `q = 2k`, `a_k = k` and
`(a_k P − k)/q = (P − 1)/2`: the factor "⌊((P−1)/2)" of the even case.

*Faithfulness: FAITHFUL, DETAIL ADDED (from `a_r + a_{q−r} = q` at `r = q/2`; the notebook writes the
factor down without comment).* -/
theorem N_middle (hP : P.Prime) (hq : q < P) (h : IsMultipleSeries P q a) {k : ℕ} (hk0 : 0 < k)
    (hk : q = 2 * k) : N P q a k = (P - 1) / 2 := by
  have h1 := N_add_N hP hq h (r := k) hk0 (by omega)
  rw [show q - k = k by omega] at h1
  omega

/-- **Notebook lines 3946, 3948 (page 97 right), `q` even.** "and, (Π_{r=1}^{q/2−1} ⌊((a_rP−r)/q)
⌊((a_{q−r}P−(q−r))/q)) ⌊((P−1)/2) (If q is even) … = (−1)^{Σ_{r=1}^{q/2−1} ((a_rP−r)/q − 1)} ⌊((P−1)/2),
if q is even". (`+ 1` for the page's `− 1`, as in `denominator_odd`.)

*Faithfulness: FAITHFUL.* -/
theorem denominator_even (hP : P.Prime) (hq : q < P) (h : IsMultipleSeries P q a) {k : ℕ} (hk0 : 0 < k)
    (hk : q = 2 * k) :
    ∏ r ∈ Ico 1 q, (((N P q a r)! : ℕ) : ZMod P)
      = (-1) ^ (∑ r ∈ Ico 1 k, (N P q a r + 1)) * ((((P - 1) / 2)! : ℕ) : ZMod P) := by
  have hmid := N_middle hP hq h hk0 hk
  subst hk
  rw [prod_pairs_even _ hk0, hmid, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.prod_congr rfl fun r hr =>
    factorial_pair hP hq h (by have := (mem_Ico.mp hr).1; omega) (by have := (mem_Ico.mp hr).2; omega)

/-! ## Equation (ii) and the value of `t` (page 97 right and left) -/

/-- **Notebook lines 3950–3952 (page 97 right) and 3442 (page 97 left), equation (ii) for odd `q`.** "On
further simplifications and combining with (i), we'll get [q^{qn}]_P = [t ⌊(qn) ⌊((a₁P−1)/q − n)
⌊((a₂P−2)/q − n) … ⌊((a_{q−1}P−(q−1))/q − n) / ⌊n] … (ii)", where (page 97 left)
"t = (−1)^{n(q−1) ± (8P Σ_{r=1}^{(q−1)/2} a_r + (q−1)(3q−1))/(8q)}, if q is odd".

Here `t` is the power of `−1` with exponent `n(q−1) + Σ_{r=1}^{(q−1)/2} (N_r + 1)`; `t_exponent_odd` shows
that the sum is the notebook's fraction.

*Faithfulness: FAITHFUL. Equation (i) with the denominator replaced by its value; `±` in the exponent is
harmless because the denominator is `±1`.* -/
theorem formula_ii_odd (hP : P.Prime) (hq : q < P) (h : IsMultipleSeries P q a) {k : ℕ}
    (hk : q = 2 * k + 1) {n : ℕ} (hn : ∀ r, 0 < r → r < q → n ≤ N P q a r) :
    (q : ZMod P) ^ (q * n) * ((n ! : ℕ) : ZMod P)
      = (-1) ^ (n * (q - 1) + ∑ r ∈ Icc 1 k, (N P q a r + 1)) * (((q * n)! : ℕ) : ZMod P)
        * ∏ r ∈ Ico 1 q, (((N P q a r - n)! : ℕ) : ZMod P) := by
  have hi := formula_i (by omega) hq h hn
  rw [denominator_odd hP hq h hk] at hi
  have hsq : ((-1 : ZMod P) ^ ∑ r ∈ Icc 1 k, (N P q a r + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    simp
  rw [pow_add]
  linear_combination ((-1 : ZMod P) ^ ∑ r ∈ Icc 1 k, (N P q a r + 1)) * hi
    - ((q : ZMod P) ^ (q * n) * ((n ! : ℕ) : ZMod P)) * hsq

/-- **Notebook line 3913 (page 97 left), equation (ii) for even `q`.** "t = [(−1)^{n(q−1) ±
(8P Σ_{r=1}^{q/2−1} a_r − 5q(q−2))/(8q)} / ⌊((P−1)/2)], if q is even". Multiplied out: the factor
`⌊((P−1)/2)` stays on the left.

*Faithfulness: FAITHFUL.* -/
theorem formula_ii_even (hP : P.Prime) (hq : q < P) (h : IsMultipleSeries P q a) {k : ℕ} (hk0 : 0 < k)
    (hk : q = 2 * k) {n : ℕ} (hn : ∀ r, 0 < r → r < q → n ≤ N P q a r) :
    (q : ZMod P) ^ (q * n) * ((n ! : ℕ) : ZMod P) * ((((P - 1) / 2)! : ℕ) : ZMod P)
      = (-1) ^ (n * (q - 1) + ∑ r ∈ Ico 1 k, (N P q a r + 1)) * (((q * n)! : ℕ) : ZMod P)
        * ∏ r ∈ Ico 1 q, (((N P q a r - n)! : ℕ) : ZMod P) := by
  have hi := formula_i (by omega) hq h hn
  rw [denominator_even hP hq h hk0 hk] at hi
  have hsq : ((-1 : ZMod P) ^ ∑ r ∈ Ico 1 k, (N P q a r + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    simp
  rw [pow_add]
  linear_combination ((-1 : ZMod P) ^ ∑ r ∈ Ico 1 k, (N P q a r + 1)) * hi
    - ((q : ZMod P) ^ (q * n) * ((n ! : ℕ) : ZMod P) * ((((P - 1) / 2)! : ℕ) : ZMod P)) * hsq

/-- **Notebook line 3912 (page 97 left): the exponent of `t` for odd `q`.** "(8P Σ_{r=1}^{(q−1)/2} a_r +
(q−1)(3q−1))/(8q)": this fraction is the whole number `Σ_{r=1}^{(q−1)/2} (N_r + 1)`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the notebook gives the result of the summation only).* -/
theorem t_exponent_odd (hq : q < P) (h : IsMultipleSeries P q a) {k : ℕ} (hk : q = 2 * k + 1) :
    8 * q * ∑ r ∈ Icc 1 k, (N P q a r + 1) = 8 * P * ∑ r ∈ Icc 1 k, a r + (q - 1) * (3 * q - 1) := by
  subst hk
  have hterm : ∑ r ∈ Icc 1 k, ((2 * k + 1) * (N P (2 * k + 1) a r + 1) + r)
      = ∑ r ∈ Icc 1 k, (a r * P + (2 * k + 1)) :=
    Finset.sum_congr rfl fun r hr => by
      have := mul_N_add hq h (r := r) (by have := (mem_Icc.mp hr).1; omega)
        (by have := (mem_Icc.mp hr).2; omega)
      rw [mul_add, mul_one]
      omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Nat.card_Icc] at hterm
  have hgauss := Rediscovery.V1.Ch5.sum_Icc_id_mul_two k
  simp only [smul_eq_mul, Nat.add_sub_cancel] at hterm
  rw [show 2 * k + 1 - 1 = 2 * k by omega, show 3 * (2 * k + 1) - 1 = 6 * k + 2 by omega]
  nlinarith [hterm, hgauss]

/-- **Notebook line 3913 (page 97 left): the exponent of `t` for even `q`.** The page has
"(8P Σ_{r=1}^{q/2−1} a_r − 5q(q−2))/(8q)", which is `Σ_{r=1}^{q/2−1} (N_r − 1)`. With `+ 1` in place of `− 1`
(see `denominator_odd`) the numerator is `8P Σ a_r + 3q(q−2)`; the two differ by `8q(q−2)`, an even multiple
of `8q`.

*Faithfulness: FAITHFUL, DETAIL ADDED.* -/
theorem t_exponent_even (hq : q < P) (h : IsMultipleSeries P q a) {k : ℕ} (hk0 : 0 < k)
    (hk : q = 2 * k) :
    8 * q * ∑ r ∈ Ico 1 k, (N P q a r + 1) = 8 * P * ∑ r ∈ Ico 1 k, a r + 3 * q * (q - 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  subst hk
  rw [Finset.Ico_add_one_right_eq_Icc]
  have hterm : ∑ r ∈ Icc 1 j, ((2 * (j + 1)) * (N P (2 * (j + 1)) a r + 1) + r)
      = ∑ r ∈ Icc 1 j, (a r * P + (2 * (j + 1))) :=
    Finset.sum_congr rfl fun r hr => by
      have := mul_N_add hq h (r := r) (by have := (mem_Icc.mp hr).1; omega)
        (by have := (mem_Icc.mp hr).2; omega)
      rw [mul_add, mul_one]
      omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Nat.card_Icc] at hterm
  have hgauss := Rediscovery.V1.Ch5.sum_Icc_id_mul_two j
  simp only [smul_eq_mul, Nat.add_sub_cancel] at hterm
  rw [show 2 * (j + 1) - 2 = 2 * j by omega]
  nlinarith [hterm, hgauss]

/-! ## Two special cases (page 97 left) -/

/-- **Notebook line 3915 (page 97 left).** "(i) If q = F(P−1), a_r = r."

*Faithfulness: FAITHFUL, DETAIL ADDED (the notebook states it; the reason is that `P` leaves remainder 1 on
division by `q`).* -/
theorem a_eq_of_dvd_pred (hq : q < P) (h : IsMultipleSeries P q a) (hd : q ∣ P - 1) {r : ℕ}
    (hr0 : 0 < r) (hr : r < q) : a r = r := by
  have e := mul_N_add hq h hr0 hr
  obtain ⟨c, hc⟩ := hd
  have hP : P = q * c + 1 := by omega
  have h1 : (a r * P) % q = r % q := by rw [← e, Nat.mul_add_mod]
  have h2 : (a r * P) % q = a r % q := by
    rw [hP, mul_add, mul_one, Nat.mul_left_comm, Nat.mul_add_mod]
  have h3 := h.lt r hr0 hr
  rw [h2, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt hr] at h1
  exact h1

/-- **Notebook line 3920 (page 97 left).** "(ii) If q = F(P+1), a_r = q − r."

*Faithfulness: FAITHFUL, DETAIL ADDED.* -/
theorem a_eq_of_dvd_succ (hq : q < P) (h : IsMultipleSeries P q a) (hd : q ∣ P + 1) {r : ℕ}
    (hr0 : 0 < r) (hr : r < q) : a r = q - r := by
  have e := mul_N_add hq h hr0 hr
  have h1 : q ∣ a r + r := by
    have h2 : q ∣ a r * (P + 1) := Dvd.dvd.mul_left hd _
    have h3 : a r * (P + 1) = q * N P q a r + (a r + r) := by
      rw [mul_add, mul_one, ← e]
      ring
    rw [h3] at h2
    exact (Nat.dvd_add_right (dvd_mul_right q _)).mp h2
  obtain ⟨d, hd'⟩ := h1
  have hpos := h.pos r hr0 hr
  have hlt := h.lt r hr0 hr
  have hd2 : d < 2 := by
    by_contra hcon
    have : q * 2 ≤ q * d := Nat.mul_le_mul_left q (Nat.le_of_not_lt hcon)
    omega
  interval_cases d <;> omega

/-- **Notebook lines 3916–3917 (page 97 left), case (i), `q` odd.** "So as a special case,
t = (−1)^{n(q−1) ± ((q−1)/2)[((P−1)/(2q))((q+1)/2) + 1]}, if q is odd". With `q = 2k + 1` and
`M = (P−1)/(2q)`, the exponent of `t` beyond `n(q−1)` is `k (M(k+1) + 1)`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the summation of `a_r = r` is carried out).* -/
theorem special_i_odd (hq : q < P) (h : IsMultipleSeries P q a) {k M : ℕ} (hk : q = 2 * k + 1)
    (hM : P - 1 = 2 * q * M) :
    ∑ r ∈ Icc 1 k, (N P q a r + 1) = k * (M * (k + 1) + 1) := by
  have hd : q ∣ P - 1 := ⟨2 * M, by rw [hM]; ring⟩
  have ht := t_exponent_odd hq h hk
  have ha : ∑ r ∈ Icc 1 k, a r = ∑ r ∈ Icc 1 k, r :=
    Finset.sum_congr rfl fun r hr =>
      a_eq_of_dvd_pred hq h hd (by have := (mem_Icc.mp hr).1; omega)
        (by have := (mem_Icc.mp hr).2; omega)
  have hgauss := Rediscovery.V1.Ch5.sum_Icc_id_mul_two k
  rw [ha] at ht
  subst hk
  have hP : P = 2 * (2 * k + 1) * M + 1 := by omega
  rw [show 2 * k + 1 - 1 = 2 * k by omega, show 3 * (2 * k + 1) - 1 = 6 * k + 2 by omega] at ht
  have h8 : 8 * P * ∑ r ∈ Icc 1 k, r = 4 * P * (k * (k + 1)) := by
    rw [← hgauss]
    ring
  rw [h8] at ht
  refine Nat.eq_of_mul_eq_mul_left (show 0 < 8 * (2 * k + 1) by positivity) ?_
  rw [ht]
  nth_rewrite 1 [hP]
  ring

/-- For odd `q = 2k + 1`: `2 Σ_{r=1}^{k} (q − r) = k(3k + 1)`. -/
theorem two_mul_sum_sub (k : ℕ) : 2 * ∑ r ∈ Icc 1 k, (2 * k + 1 - r) = k * (3 * k + 1) := by
  have hs : ∑ r ∈ Icc 1 k, (2 * k + 1 - r) + ∑ r ∈ Icc 1 k, r = k * (2 * k + 1) := by
    rw [← Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun r hr => show 2 * k + 1 - r + r = 2 * k + 1 by
        have := (mem_Icc.mp hr).2; omega)]
    simp
  have hgauss := Rediscovery.V1.Ch5.sum_Icc_id_mul_two k
  nlinarith [hs, hgauss]

/-- **Notebook lines 3918–3922 (page 97 left), case (ii), `q` odd.** "∴ t = … = (−1)^{n(q−1) ±
(P+1)(q−1)(3q−1)/(8q)}, if q is odd". With `q = 2k + 1` and `P + 1 = qK`, the exponent beyond `n(q−1)` is
`K k (3k + 1)/2`, which is the notebook's `(P+1)(q−1)(3q−1)/(8q)`.

*Faithfulness: FAITHFUL, DETAIL ADDED.* -/
theorem special_ii_odd (hq : q < P) (h : IsMultipleSeries P q a) {k K : ℕ} (hk : q = 2 * k + 1)
    (hK : P + 1 = q * K) :
    2 * ∑ r ∈ Icc 1 k, (N P q a r + 1) = K * k * (3 * k + 1) := by
  have hd : q ∣ P + 1 := ⟨K, hK⟩
  have ht := t_exponent_odd hq h hk
  have ha : ∑ r ∈ Icc 1 k, a r = ∑ r ∈ Icc 1 k, (q - r) :=
    Finset.sum_congr rfl fun r hr =>
      a_eq_of_dvd_succ hq h hd (by have := (mem_Icc.mp hr).1; omega)
        (by have := (mem_Icc.mp hr).2; omega)
  rw [ha] at ht
  subst hk
  have hA2 := two_mul_sum_sub k
  rw [show 2 * k + 1 - 1 = 2 * k by omega, show 3 * (2 * k + 1) - 1 = 6 * k + 2 by omega] at ht
  refine Nat.eq_of_mul_eq_mul_left (show 0 < 4 * (2 * k + 1) by positivity) ?_
  calc 4 * (2 * k + 1) * (2 * ∑ r ∈ Icc 1 k, (N P (2 * k + 1) a r + 1))
      = 8 * (2 * k + 1) * ∑ r ∈ Icc 1 k, (N P (2 * k + 1) a r + 1) := by ring
    _ = 8 * P * ∑ r ∈ Icc 1 k, (2 * k + 1 - r) + 2 * k * (6 * k + 2) := ht
    _ = 4 * P * (2 * ∑ r ∈ Icc 1 k, (2 * k + 1 - r)) + 4 * (k * (3 * k + 1)) := by ring
    _ = 4 * (P + 1) * (k * (3 * k + 1)) := by rw [hA2]; ring
    _ = 4 * (2 * k + 1) * (K * k * (3 * k + 1)) := by rw [hK]; ring

/-- **Notebook line 3918 (page 97 left), case (i), `q` even.** "= (−1)^{n(q−1) ± (q−2)(P−5)/8} / ⌊((P−1)/2),
if q is even." With `q = 2k`: `Σ_{r=1}^{k−1} (N_r + 1) = (k−1)(P+3)/4`, and the page's
`(q−2)(P−5)/8 = (k−1)(P−5)/4` is this less the even number `2(k−1)` (the page sums `N_r − 1`).

*Faithfulness: FAITHFUL, DETAIL ADDED.* -/
theorem special_i_even (hq : q < P) (h : IsMultipleSeries P q a) {k : ℕ} (hk0 : 0 < k)
    (hk : q = 2 * k) (hd : q ∣ P - 1) :
    4 * ∑ r ∈ Ico 1 k, (N P q a r + 1) = (k - 1) * (P + 3) := by
  have ht := t_exponent_even hq h hk0 hk
  have ha : ∑ r ∈ Ico 1 k, a r = ∑ r ∈ Ico 1 k, r :=
    Finset.sum_congr rfl fun r hr =>
      a_eq_of_dvd_pred hq h hd (by have := (mem_Ico.mp hr).1; omega)
        (by have := (mem_Ico.mp hr).2; omega)
  rw [ha] at ht
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  subst hk
  rw [Finset.Ico_add_one_right_eq_Icc] at ht ⊢
  have hgauss := Rediscovery.V1.Ch5.sum_Icc_id_mul_two j
  rw [show 2 * (j + 1) - 2 = 2 * j by omega] at ht
  rw [Nat.add_sub_cancel]
  refine Nat.eq_of_mul_eq_mul_left (show 0 < 4 * (j + 1) by positivity) ?_
  have h8 : 8 * P * ∑ r ∈ Icc 1 j, r = 4 * P * (j * (j + 1)) := by
    rw [← hgauss]
    ring
  rw [h8] at ht
  linarith [ht]

/-- For even `q = 2(j + 1)`: `2 Σ_{r=1}^{j} (q − r) = 3j(j + 1)`. -/
theorem two_mul_sum_sub_even (j : ℕ) : 2 * ∑ r ∈ Icc 1 j, (2 * (j + 1) - r) = 3 * j * (j + 1) := by
  have hs : ∑ r ∈ Icc 1 j, (2 * (j + 1) - r) + ∑ r ∈ Icc 1 j, r = j * (2 * (j + 1)) := by
    rw [← Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun r hr => show 2 * (j + 1) - r + r = 2 * (j + 1) by
        have := (mem_Icc.mp hr).2; omega)]
    simp
  have hgauss := Rediscovery.V1.Ch5.sum_Icc_id_mul_two j
  nlinarith [hs, hgauss]

/-- **Notebook line 3918 (page 97 left), case (ii), `q` even.** "∴ t = (−1)^{n(q−1) ± (q−2)(3P−5)/8} /
⌊((P−1)/2), if q is even." With `q = 2k`: `Σ_{r=1}^{k−1} (N_r + 1) = 3(k−1)(P+1)/4`; the page's
`(q−2)(3P−5)/8 = (k−1)(3P−5)/4` is this less `2(k−1)`.

*Faithfulness: FAITHFUL, DETAIL ADDED.* -/
theorem special_ii_even (hq : q < P) (h : IsMultipleSeries P q a) {k : ℕ} (hk0 : 0 < k)
    (hk : q = 2 * k) (hd : q ∣ P + 1) :
    4 * ∑ r ∈ Ico 1 k, (N P q a r + 1) = 3 * (k - 1) * (P + 1) := by
  have ht := t_exponent_even hq h hk0 hk
  have ha : ∑ r ∈ Ico 1 k, a r = ∑ r ∈ Ico 1 k, (q - r) :=
    Finset.sum_congr rfl fun r hr =>
      a_eq_of_dvd_succ hq h hd (by have := (mem_Ico.mp hr).1; omega)
        (by have := (mem_Ico.mp hr).2; omega)
  rw [ha] at ht
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  subst hk
  rw [Finset.Ico_add_one_right_eq_Icc] at ht ⊢
  have hA2 := two_mul_sum_sub_even j
  rw [show 2 * (j + 1) - 2 = 2 * j by omega] at ht
  rw [Nat.add_sub_cancel]
  refine Nat.eq_of_mul_eq_mul_left (show 0 < 4 * (j + 1) by positivity) ?_
  have h8 : 8 * P * ∑ r ∈ Icc 1 j, (2 * (j + 1) - r) = 4 * P * (3 * j * (j + 1)) := by
    rw [← hA2]
    ring
  rw [h8] at ht
  linarith [ht]

/-! ## The "Ultimate formula" (page 97 left) -/

/-- **Notebook lines 3925–3928 (page 97 left).** "then let a₁, a₂, a₃, …, a_{q−1} be the multiple r-series
of a w.r.t q … where, S = Σ_{i=1}^{(q−1)/2} a_i": the sum of the remainders of `a, 2a, …, ((q−1)/2)a` on
division by `q`. -/
def S (a q : ℕ) : ℕ := ∑ i ∈ Icc 1 ((q - 1) / 2), (a * i) % q

/-- Powers of `−1` with exponents of the same parity are equal. -/
theorem neg_one_pow_of_mod_two_eq {R : Type*} [Ring R] {m n : ℕ} (h : m % 2 = n % 2) :
    (-1 : R) ^ m = (-1) ^ n := by
  rw [neg_one_pow_eq_pow_mod_two m, neg_one_pow_eq_pow_mod_two n, h]

/-- `S` depends only on the remainder of `a` on division by `q`. -/
theorem S_add_self (a q : ℕ) : S (a + q) q = S a q := by
  unfold S
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_mul, Nat.add_mul_mod_self_left]

/-- **The sum `S` and the Legendre symbol**, for odd `a`. See `legendreSym_eq_neg_one_pow_S`. -/
theorem legendreSym_eq_neg_one_pow_S_of_odd {q : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) {a : ℕ}
    (ha1 : a % 2 = 1) (ha0 : (a : ZMod q) ≠ 0) :
    legendreSym q a = (-1) ^ ((q - 1) * (q + 1) / 8 + S a q) := by
  have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hq.out.odd_of_ne_two hq2)
  obtain ⟨k, hk⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
  have hk2 : q / 2 = k := by omega
  have hk3 : (q - 1) / 2 = k := by omega
  rw [ZMod.eisenstein_lemma hq2 ha1 ha0, hk2, Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc]
  -- a·Σi = q·Σ⌊ia/q⌋ + S
  have hsplit : a * ∑ i ∈ Icc 1 k, i = q * ∑ i ∈ Icc 1 k, (i * a / q) + S a q := by
    unfold S
    rw [hk3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_comm i a]
      exact (Nat.div_add_mod (a * i) q).symm
  have hgauss := Rediscovery.V1.Ch5.sum_Icc_id_mul_two k
  -- (q−1)(q+1)/8 = Σi
  have hT : (q - 1) * (q + 1) / 8 = ∑ i ∈ Icc 1 k, i := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [hk, show 2 * k + 1 - 1 = 2 * k by omega]
    calc 2 * k * (2 * k + 1 + 1) = 4 * (k * (k + 1)) := by ring
      _ = 4 * ((∑ i ∈ Icc 1 k, i) * 2) := by rw [hgauss]
      _ = (∑ i ∈ Icc 1 k, i) * 8 := by ring
  rw [hT]
  apply neg_one_pow_of_mod_two_eq
  have h1 : (a * ∑ i ∈ Icc 1 k, i) % 2 = (∑ i ∈ Icc 1 k, i) % 2 := by
    rw [Nat.mul_mod, ha1, one_mul, Nat.mod_mod]
  have h2 : (q * ∑ i ∈ Icc 1 k, (i * a / q) + S a q) % 2
      = (∑ i ∈ Icc 1 k, (i * a / q) + S a q) % 2 := by
    rw [Nat.add_mod, Nat.mul_mod, hqodd, one_mul, Nat.mod_mod, ← Nat.add_mod]
  rw [hsplit] at h1
  omega

/-- **The sum `S` and the Legendre symbol** (a form of Gauss's lemma). For an odd prime `q` and `a` not a
multiple of `q`: `(a/q) = (−1)^{(q−1)(q+1)/8 + S}`, where `S` is the sum of the remainders of
`a, 2a, …, ((q−1)/2)a` on division by `q`.

Not in the notebook; it is what makes the corrected formula below a theorem. Proved from Eisenstein's lemma
(library): `a·Σi = q·Σ⌊ia/q⌋ + S`, and for odd `a` the Legendre symbol is `(−1)^{Σ⌊ia/q⌋}`; an even `a` is
replaced by `a + q`. -/
theorem legendreSym_eq_neg_one_pow_S {q : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) {a : ℕ}
    (ha0 : (a : ZMod q) ≠ 0) :
    legendreSym q a = (-1) ^ ((q - 1) * (q + 1) / 8 + S a q) := by
  have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hq.out.odd_of_ne_two hq2)
  rcases Nat.mod_two_eq_zero_or_one a with he | ho
  · have h1 : ((a + q : ℕ) : ZMod q) ≠ 0 := by simpa using ha0
    have h2 := legendreSym_eq_neg_one_pow_S_of_odd hq2 (a := a + q) (by omega) h1
    rw [S_add_self] at h2
    rw [← h2, legendreSym.mod q (a : ℤ), legendreSym.mod q ((a + q : ℕ) : ℤ)]
    congr 1
    push_cast
    simp
  · exact legendreSym_eq_neg_one_pow_S_of_odd hq2 ho ha0

/-- **Notebook lines 3924–3928 (page 97 left), "Ultimate formula for q^((P−1)/2) R_P where q is odd
prime", CORRECTED.** "If ᴾR_q = r and a be a no. < q such that q = F(ar − 1) then let a₁, a₂, a₃, …,
a_{q−1} be the multiple r-series of a w.r.t q. then, q^((P−1)/2) R_P = (−1)^{(q−1)(P−1)/2 + (q−1)(q+1)/8 +
S − 1} where S = Σ_{i=1}^{(q−1)/2} a_i. **Without proof.**"

As written the formula is false (`ultimate_formula_as_written_false`); it is right exactly when `P` and `q`
both leave remainder 3 on division by 4 (`ultimate_formula_as_written_of_three_mod_four`). The true formula
has `(q−1)(P−1)/4` for `(q−1)(P−1)/2`, and no `− 1`:

`q^((P−1)/2) R_P = (−1)^{(q−1)(P−1)/4 + (q−1)(q+1)/8 + S}`.

In modern terms: `(−1)^{(q−1)(q+1)/8 + S}` is the Legendre symbol `(a/q) = (P/q)` (Gauss's lemma), so the
formula says `(q/P) = (−1)^{(q−1)(P−1)/4} (P/q)`: **the law of quadratic reciprocity** (conjectured by Euler
and Legendre, proved by Gauss in 1796).

*Faithfulness: CORRECTED. The notebook has no proof ("Without proof"); the proof here is the library's
quadratic reciprocity and Eisenstein's lemma. The notebook's own derivation (equations (i), (ii)) is not
used: it does not reach this formula.* -/
theorem ultimate_formula_corrected {P q a : ℕ} (hP : P.Prime) (hq : q.Prime) (hP2 : P ≠ 2)
    (hq2 : q ≠ 2) (ha : (a * (P % q)) % q = 1) :
    (q : ZMod P) ^ ((P - 1) / 2)
      = (-1) ^ ((q - 1) * (P - 1) / 4 + (q - 1) * (q + 1) / 8 + S a q) := by
  have := Fact.mk hP
  have := Fact.mk hq
  have hPodd : P % 2 = 1 := Nat.odd_iff.mp (hP.odd_of_ne_two hP2)
  have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  -- a P leaves remainder 1 on division by q
  have hmod : (a * P) % q = 1 := by
    rw [← Nat.mul_mod_mod]
    exact ha
  have ha0 : (a : ZMod q) ≠ 0 := by
    intro h0
    have h1 : ((a * P : ℕ) : ZMod q) = 0 := by
      push_cast
      rw [h0, zero_mul]
    rw [ZMod.natCast_eq_zero_iff] at h1
    have := Nat.mod_eq_zero_of_dvd h1
    omega
  -- (P/q) = (a/q), because (a/q)(P/q) = (aP/q) = (1/q) = 1
  have hprod : legendreSym q a * legendreSym q P = 1 := by
    rw [← legendreSym.mul, legendreSym.mod]
    have h1 : ((a : ℤ) * (P : ℤ)) % (q : ℤ) = 1 := by
      have := congrArg (fun x : ℕ => (x : ℤ)) hmod
      push_cast at this
      exact this
    rw [h1, legendreSym.at_one]
  have hsq := legendreSym.sq_one q (a := (a : ℤ)) (by exact_mod_cast ha0)
  have hPa : legendreSym q P = legendreSym q a := by
    have h1 : legendreSym q P = legendreSym q a * (legendreSym q a * legendreSym q P) := by
      rw [← mul_assoc, ← sq, hsq, one_mul]
    rw [h1, hprod, mul_one]
  -- reciprocity (library), the sum S, and Euler's criterion
  have hrec := legendreSym.quadratic_reciprocity' (p := q) (q := P) hq2 hP2
  have hS := legendreSym_eq_neg_one_pow_S hq2 ha0
  have heul := legendreSym.eq_pow P (q : ℤ)
  have e1 : (P - 1) / 2 = P / 2 := by omega
  have e2 : (q - 1) * (P - 1) / 4 = q / 2 * (P / 2) := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    obtain ⟨u, hu⟩ : ∃ u, q = 2 * u + 1 := ⟨q / 2, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, P = 2 * v + 1 := ⟨P / 2, by omega⟩
    rw [hu, hv, show (2 * u + 1) / 2 = u by omega, show (2 * v + 1) / 2 = v by omega,
      show 2 * u + 1 - 1 = 2 * u by omega, show 2 * v + 1 - 1 = 2 * v by omega]
    ring
  have h3 : (q : ZMod P) ^ (P / 2) = ((legendreSym P q : ℤ) : ZMod P) := by
    rw [heul]
    norm_cast
  rw [e1, e2, add_assoc, pow_add, h3, hrec, hPa, hS]
  push_cast
  rfl

/-- **The "Ultimate formula" as written is false.** For `q = 3`, `P = 13`: `ᴾR_q = 1`, `a = 1`, `S = a₁ = 1`,
and the exponent `(q−1)(P−1)/2 + (q−1)(q+1)/8 + S − 1` is `12 + 1 + 1 − 1 = 13`, so the formula gives `−1`;
but `3⁶ = 729 = 13·56 + 1`. It also contradicts the notebook's own result for 3, derived on the pages
written before (line 4489): `3^((P−1)/2) R_P = (−1)^((P−1)/6) = +1` for `P = 13`. -/
theorem ultimate_formula_as_written_false :
    (3 : ZMod 13) ^ ((13 - 1) / 2)
      ≠ (-1) ^ ((3 - 1) * (13 - 1) / 2 + (3 - 1) * (3 + 1) / 8 + S 1 3 - 1) := by
  decide

/-- **When the "Ultimate formula" as written is right:** when `P` and `q` both leave remainder 3 on
division by 4. (Then `(q−1)(P−1)/4` is odd, which is what the stray `− 1` supplies; `(q−1)(P−1)/2` is
always even and contributes nothing.) In the other three cases it has the wrong sign. -/
theorem ultimate_formula_as_written_of_three_mod_four {P q a : ℕ} (hP : P.Prime) (hq : q.Prime)
    (hP4 : P % 4 = 3) (hq4 : q % 4 = 3) (ha : (a * (P % q)) % q = 1) :
    (q : ZMod P) ^ ((P - 1) / 2)
      = (-1) ^ ((q - 1) * (P - 1) / 2 + (q - 1) * (q + 1) / 8 + S a q - 1) := by
  rw [ultimate_formula_corrected hP hq (by rintro rfl; omega) (by rintro rfl; omega) ha]
  apply neg_one_pow_of_mod_two_eq
  obtain ⟨u, hu⟩ : ∃ u, q = 4 * u + 3 := ⟨q / 4, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, P = 4 * v + 3 := ⟨P / 4, by omega⟩
  have e1 : (q - 1) * (P - 1) / 4 = 2 * (2 * u * v + u + v) + 1 := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [hu, hv, show 4 * u + 3 - 1 = 4 * u + 2 by omega, show 4 * v + 3 - 1 = 4 * v + 2 by omega]
    ring
  have e2 : (q - 1) * (P - 1) / 2 = 2 * (2 * (2 * u * v + u + v) + 1) := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [hu, hv, show 4 * u + 3 - 1 = 4 * u + 2 by omega, show 4 * v + 3 - 1 = 4 * v + 2 by omega]
    ring
  have e3 : 1 ≤ (q - 1) * (q + 1) / 8 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have : 3 ≤ q := by omega
    nlinarith [Nat.sub_add_cancel (show 1 ≤ q by omega)]
  rw [e1, e2]
  omega

/-! ## Composite `m`; the remainders of `2^((P−1)/2)` and `5^((P−1)/2)`; the Fibonacci series
(page 96 right) -/

/-- **Notebook lines 3901–3904 (page 96 right).** "If we know q^((P−1)/2) R_P when q is odd prime, and
knowing 2^((P−1)/2) R_P = (−1)^{(P−1)(P+1)/8}, we can easily find m^((P−1)/2) R_P where m is composite. If
m = P₁^{e₁} · P₂^{e₂} … Pₙ^{eₙ} and P_r^((P−1)/2) R_P = R_r then, we have m^((P−1)/2) R_P = R₁^{e₁} R₂^{e₂} …
Rₙ^{eₙ}."

*Faithfulness: FAITHFUL (a power of a product).* -/
theorem composite_rule {ι : Type*} (s : Finset ι) (p e : ι → ℕ) (P k : ℕ) :
    ((∏ i ∈ s, p i ^ e i : ℕ) : ZMod P) ^ k = ∏ i ∈ s, ((p i : ZMod P) ^ k) ^ e i := by
  push_cast
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, mul_comm]

/-- **Notebook line 3902 (page 96 right).** "knowing, 2^((P−1)/2) R_P = (−1)^{(P−1)(P+1)/8}": the second
supplement to the law of quadratic reciprocity (Lagrange, Gauss).

"Knowing" refers to the notebook's own result: on the pages written earlier (lines 4602–4629 and 4571–4573)
it derives `2^((P−1)/2) R_P = (−1)^((P±1)/4)`, where `4 = F(P ± 1)`, correctly; that derivation is formalized
in `L4001_QuadraticCharacter.lean` (`two_pow_half_mod`). The exponent `(P−1)(P+1)/8` written here has the
same parity as `(P ± 1)/4`.

*Faithfulness: restatement of that result in another form. Proved here from the library's value of the
Legendre symbol at 2, because this file does not import `L4001_QuadraticCharacter`.* -/
theorem two_character {P : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) :
    (2 : ZMod P) ^ ((P - 1) / 2) = (-1) ^ ((P - 1) * (P + 1) / 8) := by
  have := Fact.mk hP
  have hPodd : P % 2 = 1 := Nat.odd_iff.mp (hP.odd_of_ne_two hP2)
  have heul := legendreSym.eq_pow P 2
  rw [legendreSym.at_two hP2, ZMod.χ₈_nat_eq_if_mod_eight] at heul
  have e1 : (P - 1) / 2 = P / 2 := by omega
  have h2 : ((2 : ℤ) : ZMod P) = 2 := by norm_cast
  rw [e1, ← h2, ← heul]
  obtain ⟨c, hc⟩ : ∃ c, P = 8 * c + P % 8 := ⟨P / 8, by omega⟩
  have h8 : P % 8 = 1 ∨ P % 8 = 3 ∨ P % 8 = 5 ∨ P % 8 = 7 := by omega
  have hne : ¬ P % 2 = 0 := by omega
  rcases h8 with h | h | h | h
  · have e : (P - 1) * (P + 1) / 8 = 2 * (4 * c * c + c) := by
      apply Nat.div_eq_of_eq_mul_left (by norm_num)
      rw [hc, h, show 8 * c + 1 - 1 = 8 * c by omega]
      ring
    rw [e, pow_mul]
    simp [hne, h]
  · have e : (P - 1) * (P + 1) / 8 = 2 * (4 * c * c + 3 * c) + 1 := by
      apply Nat.div_eq_of_eq_mul_left (by norm_num)
      rw [hc, h, show 8 * c + 3 - 1 = 8 * c + 2 by omega]
      ring
    rw [e, pow_succ, pow_mul]
    simp [hne, h]
  · have e : (P - 1) * (P + 1) / 8 = 2 * (4 * c * c + 5 * c + 1) + 1 := by
      apply Nat.div_eq_of_eq_mul_left (by norm_num)
      rw [hc, h, show 8 * c + 5 - 1 = 8 * c + 4 by omega]
      ring
    rw [e, pow_succ, pow_mul]
    simp [hne, h]
  · have e : (P - 1) * (P + 1) / 8 = 2 * (4 * c * c + 7 * c + 3) := by
      apply Nat.div_eq_of_eq_mul_left (by norm_num)
      rw [hc, h, show 8 * c + 7 - 1 = 8 * c + 6 by omega]
      ring
    rw [e, pow_mul]
    simp [hne, h]

/-- The corrected formula for `q = 5`: the exponent has the parity of `S + 1`. -/
theorem five_pow_half {P a : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (ha : (a * (P % 5)) % 5 = 1) :
    (5 : ZMod P) ^ ((P - 1) / 2) = (-1) ^ (S a 5 + 1) := by
  have hPodd : P % 2 = 1 := Nat.odd_iff.mp (hP.odd_of_ne_two hP2)
  have h := ultimate_formula_corrected hP (by norm_num : Nat.Prime 5) hP2 (by norm_num) ha
  have e1 : (5 - 1) * (P - 1) / 4 = P - 1 := Nat.mul_div_cancel_left _ (by norm_num)
  have e2 : (5 - 1) * (5 + 1) / 8 = 3 := by norm_num
  rw [e1, e2] at h
  have h5 : ((5 : ℕ) : ZMod P) = 5 := by norm_cast
  rw [h5] at h
  rw [h]
  apply neg_one_pow_of_mod_two_eq
  omega

/-- **Notebook lines 3906–3907 (page 96 right).** "By the above formula, we can find that
5^((P−1)/2) R_P = 1 only when ᴾR₁₀ = 1 or −1." For a prime `P` other than 2 and 5, `5^((P−1)/2)` leaves
remainder 1 exactly when `P` ends in 1 or 9.

In modern terms: 5 is a quadratic residue of `P` exactly when `P ≡ ±1 (mod 10)`; a case of the law of
quadratic reciprocity (known to Euler and Lagrange).

*Faithfulness: GAP FILLED. The notebook's derivation is "by the above formula", which it does not prove and
which is false as written. Here the statement is derived the notebook's way **from the corrected formula**
(itself from the library): for `ᴾR₅ = 1, 2, 3, 4` the number `a` is `1, 3, 2, 4` and `S` is `3, 4, 6, 7`. With
the formula as the notebook wrote it the answer would come out the other way round (`S` even), so the
notebook either used a correct version of the formula here or took the result from examples.* -/
theorem five_character {P : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (hP5 : P ≠ 5) :
    (5 : ZMod P) ^ ((P - 1) / 2) = 1 ↔ (P % 10 = 1 ∨ P % 10 = 9) := by
  have := Fact.mk hP
  have hPodd : P % 2 = 1 := Nat.odd_iff.mp (hP.odd_of_ne_two hP2)
  have h5 : P % 5 ≠ 0 := by
    intro h
    exact hP5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hP).mp (Nat.dvd_of_mod_eq_zero h)).symm
  have hneg : (-1 : ZMod P) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod P) = 0 := by
      push_cast
      linear_combination -h
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact hP2 ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).mp h2)
  have hS1 : S 1 5 = 3 := by decide
  have hS3 : S 3 5 = 4 := by decide
  have hS2 : S 2 5 = 6 := by decide
  have hS4 : S 4 5 = 7 := by decide
  have hmod5 : P % 5 = 1 ∨ P % 5 = 2 ∨ P % 5 = 3 ∨ P % 5 = 4 := by omega
  rcases hmod5 with h | h | h | h
  · rw [five_pow_half hP hP2 (a := 1) (by rw [h]), hS1]
    constructor
    · intro _; omega
    · intro _; norm_num
  · rw [five_pow_half hP hP2 (a := 3) (by rw [h]), hS3]
    constructor
    · intro h1
      rw [Odd.neg_one_pow (by decide)] at h1
      exact absurd h1 hneg
    · intro h1; omega
  · rw [five_pow_half hP hP2 (a := 2) (by rw [h]), hS2]
    constructor
    · intro h1
      rw [Odd.neg_one_pow (by decide)] at h1
      exact absurd h1 hneg
    · intro h1; omega
  · rw [five_pow_half hP hP2 (a := 4) (by rw [h]), hS4]
    constructor
    · intro _; omega
    · intro _; norm_num

/-- **Notebook lines 3908–3909 (page 96 right).** "∴ In the 'F-series', P = F(F_{P−1}) when ᴾR₁₀ = 1 or −1,
i.e. ᴾR₁₀ = ±1": a prime `P` other than 2 and 5 is a factor of the Fibonacci number `F_{P−1}` exactly when
`P` ends in 1 or 9.

This is the classical law of apparition (Lagrange 1775, Lucas 1876), in the explicit form. Volume 1 (page
79) had reached "decided by the n-function of 5"; this line replaces that condition by the last digit of
`P`. **It finishes Volume 1's question, but through the "Ultimate formula", which the notebook does not
prove.**

*Faithfulness: FAITHFUL (Volume 1's `prime_dvd_F_pred_iff`, then the previous result).* -/
theorem prime_dvd_F_pred_iff_mod_ten {P : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (hP5 : P ≠ 5) :
    P ∣ Rediscovery.V1.Ch6.F (P - 1) ↔ (P % 10 = 1 ∨ P % 10 = 9) := by
  rw [Rediscovery.V1.Ch6.prime_dvd_F_pred_iff hP hP2 hP5,
    ← Rediscovery.V1.Ch6.five_pow_half_eq_one_iff hP hP5]
  exact five_character hP hP2 hP5

/-- **Notebook line 3909 (page 96 right).** "= F(F_{P+1}), when ᴾR₁₀ ≠ ±1": a prime `P` other than 2 and 5
is a factor of `F_{P+1}` exactly when `P` ends in 3 or 7.

*Faithfulness: FAITHFUL (Volume 1's `prime_dvd_F_succ_iff`, then `five_character`).* -/
theorem prime_dvd_F_succ_iff_mod_ten {P : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (hP5 : P ≠ 5) :
    P ∣ Rediscovery.V1.Ch6.F (P + 1) ↔ (P % 10 = 3 ∨ P % 10 = 7) := by
  have hPodd : P % 2 = 1 := Nat.odd_iff.mp (hP.odd_of_ne_two hP2)
  have h5 : P % 5 ≠ 0 := by
    intro h
    exact hP5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hP).mp (Nat.dvd_of_mod_eq_zero h)).symm
  rw [Rediscovery.V1.Ch6.prime_dvd_F_succ_iff hP hP2 hP5,
    ← Rediscovery.V1.Ch6.five_pow_half_eq_one_iff hP hP5, five_character hP hP2 hP5]
  omega

end Rediscovery.V2.QuadChar
