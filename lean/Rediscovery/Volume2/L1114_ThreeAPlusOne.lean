import Mathlib

/-!
# Volume 2, lines 1400–1507: "An important theorem (unproved)" — the map `a → (3a+1)/2^m`

Notebook: `diary/volume_2/raw_research_notebook.md` lines 1400–1507.

**The heading on the page is "An important theorem (unproved)".** The statement under it is the Collatz
(`3n + 1`) conjecture, which is open. The notebook does not claim a proof and does not attempt one. It is
stated here as a proposition (`ImportantTheoremUnproved`), **not** as a theorem, and nothing below depends on
it.

What the notebook does prove is conditional: *if* an odd number `a` comes to 1, then `a` has a closed form
in the exponents of 2 met on the way (equations (i), (ii), (iii)); the case where every halving is a single
one; and that the exponents are fixed by `a`.

| Notebook | Meaning | Lean |
|---|---|---|
| "halved until an odd no. comes" | divide by the largest power of 2 | `oddPart n` |
| "multiplied by 3 and added to 1, then again halved until an odd no. comes" | one odd-to-odd step | `next a` |
| "1 will definitely come" | some iterate is 1 | `ComesToOne a` |
| `m₁, m₂, …, m_k` and `2u` | the numbers of halvings, in order from the **1** end back to `a` | `d i`, counted from the `a` end: `d 0 = m_k`, …, `d (k−1) = m₁`, `d k = 2u` |
| the odd numbers on the way | | `y 0 = a`, `y 1`, …, `y (k+1) = 1` |
| `m, m₁, …, m_{k−1}` of equation (ii) | sums of the halvings still to come | `expSum d k`, `expSum d (k−1)`, …, `expSum d 1` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `C_a` | coprime tendency (Volume 1, Chapter 4): Euler's totient | `Nat.totient a` |

The notebook writes its formulas as quotients, e.g. `a = [2^m(2^{2u}−1) − (3·2^{m₁} + … + 3^k)] / 3^{k+1}`.
They are stated here multiplied out, in whole numbers:
`3^{k+1} · a + (3·2^{m₁} + … + 3^k) = 2^m (2^{2u} − 1)`.
-/

namespace Rediscovery.V2.ThreeAPlusOne

open Finset

/-! ## The process and the unproved statement (lines 1400–1409, page 38) -/

/-- **Notebook line 1402–1403.** "If a is even, it is halved until an odd no. comes": the odd part of `n`,
that is `n` divided by the largest power of 2 that divides it. -/
def oddPart (n : ℕ) : ℕ := n / 2 ^ n.factorization 2

/-- The number of halvings: the exponent of the largest power of 2 dividing `n`. -/
def halvings (n : ℕ) : ℕ := n.factorization 2

/-- `n = 2^(halvings n) · oddPart n`. -/
theorem two_pow_mul_oddPart (n : ℕ) : 2 ^ halvings n * oddPart n = n :=
  Nat.ordProj_mul_ordCompl_eq_self n 2

/-- The odd part of a non-zero number is odd. -/
theorem oddPart_odd {n : ℕ} (hn : n ≠ 0) : Odd (oddPart n) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact Nat.not_dvd_ordCompl Nat.prime_two hn

/-- **Notebook lines 1403–1405.** "Then this odd no. is multiplied by 3 and added to 1. Then it is again
halved until an odd no comes": from one odd number to the next. In the notebook's symbols `(3a+1)/2^k`. -/
def next (a : ℕ) : ℕ := oddPart (3 * a + 1)

/-- **Notebook lines 1405–1406.** "After a certain time, 1 will definitely come", for the number `a`. -/
def ComesToOne (a : ℕ) : Prop := ∃ n, next^[n] (oddPart a) = 1

/-- **Notebook lines 1400–1406, "An important theorem (unproved)".** "If a no. (a) is changed continuously
as follows, it will ultimately come to 1. Firstly, if a is even, it is halved until an odd no. comes. Then
this odd no. is multiplied by 3 and added to 1. Then it is again halved until an odd no comes. After a
certain time, 1 will definitely come."

This is the **Collatz conjecture** (L. Collatz, 1937), which is **open**. It is a definition of a proposition
here, not a theorem: no proof exists, the notebook calls it "unproved", and no result in this file uses it.

*Faithfulness: NOT FORMALIZED as a theorem (open problem); the statement only.* -/
def ImportantTheoremUnproved : Prop := ∀ a : ℕ, 0 < a → ComesToOne a

/-! ## The chain of odd numbers and its exponents -/

/-- A run of `n` steps of the process, written with its halvings: `3·y_i + 1 = 2^{d_i} · y_{i+1}` for
`i < n`. The notebook's "(3a+1)/2^k is also odd, then (3((3a+1)/2^k)+1)/2^m is also odd, …" (line 1407). -/
def IsRun (y d : ℕ → ℕ) (n : ℕ) : Prop := ∀ i < n, 3 * y i + 1 = 2 ^ d i * y (i + 1)

/-- The number of halvings in the first `j` steps: `d_0 + d_1 + … + d_{j−1}`. -/
def expSum (d : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range j, d i

@[simp] theorem expSum_zero (d : ℕ → ℕ) : expSum d 0 = 0 := by simp [expSum]

theorem expSum_succ (d : ℕ → ℕ) (j : ℕ) : expSum d (j + 1) = expSum d j + d j := by
  simp [expSum, sum_range_succ]

/-- The iterates of `next`, with their halvings, are a run. -/
theorem isRun_iterate (a n : ℕ) :
    IsRun (fun i => next^[i] a) (fun i => halvings (3 * next^[i] a + 1)) n := by
  intro i _
  show 3 * next^[i] a + 1 = 2 ^ halvings (3 * next^[i] a + 1) * next^[i + 1] a
  rw [Function.iterate_succ_apply', next, two_pow_mul_oddPart]

/-! ## Equation (i) (lines 1411–1426, pages 38–39) -/

/-- **Notebook line 1420.** "Since, 3 = F(2^m − 1), if m is even": `2^m − 1` is a multiple of 3 exactly when
`m` is even. (The notebook says "if"; it uses "only if" to write `m = 2u`.)

*Faithfulness: STATEMENT ONLY. Asserted in passing.* -/
theorem three_dvd_two_pow_sub_one_iff (m : ℕ) : 3 ∣ 2 ^ m - 1 ↔ Even m := by
  have h4 : ∀ t : ℕ, 4 ^ t % 3 = 1 := fun t => by simp [Nat.pow_mod]
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h : 2 ^ (t + t) % 3 = 1 := by rw [← two_mul, pow_mul]; exact h4 t
    refine iff_of_true ?_ ⟨t, rfl⟩
    generalize 2 ^ (t + t) = x at h hpos ⊢
    omega
  · have h : 2 ^ (2 * t + 1) % 3 = 2 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, show 2 ^ 2 = 4 from rfl, h4 t]
    refine iff_of_false ?_ (by rw [Nat.not_even_iff_odd]; exact ⟨t, rfl⟩)
    generalize 2 ^ (2 * t + 1) = x at h hpos ⊢
    omega

/-- The last number of halvings is even: if the run ends at 1 then `3·y_k + 1 = 2^{d_k}`, so `d_k = 2u`.
The notebook's "say m = 2u" (line 1421). -/
theorem last_exponent_even {y d : ℕ → ℕ} {k : ℕ} (hrun : IsRun y d (k + 1)) (hend : y (k + 1) = 1) :
    Even (d k) := by
  have h := hrun k (Nat.lt_succ_self k)
  rw [hend, mul_one] at h
  rw [← three_dvd_two_pow_sub_one_iff, ← h]
  exact ⟨y k, by omega⟩

/-- **The general step behind equation (i).** After `n` steps of a run,
`3ⁿ · y_0 + (3^{n−1} + 3^{n−2}·2^{d_0} + … + 2^{d_0+…+d_{n−2}}) = 2^{d_0+…+d_{n−1}} · y_n`.

The notebook reaches this by undoing the steps one at a time from the 1 end (lines 1411–1423: "Multiplying
by 2^m, we get … and so on") and then "By simplifying" (line 1425). Here it is an induction on the number of
steps: one more step multiplies the equation by 3 and adds `2^{d_0+…+d_{n−1}}`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's "and so on … By simplifying" is made an induction.* -/
theorem run_formula {y d : ℕ → ℕ} {n : ℕ} (hrun : IsRun y d n) :
    3 ^ n * y 0 + ∑ j ∈ range n, 3 ^ (n - 1 - j) * 2 ^ expSum d j = 2 ^ expSum d n * y n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun i hi => hrun i (Nat.lt_succ_of_lt hi))
    have hstep := hrun n (Nat.lt_succ_self n)
    -- the earlier terms of the sum each gain a factor 3
    have hsum : ∑ j ∈ range n, 3 ^ (n + 1 - 1 - j) * 2 ^ expSum d j
        = 3 * ∑ j ∈ range n, 3 ^ (n - 1 - j) * 2 ^ expSum d j := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hj' : j < n := mem_range.mp hj
      rw [show n + 1 - 1 - j = (n - 1 - j) + 1 by omega, pow_succ]
      ring
    rw [sum_range_succ, hsum, show n + 1 - 1 - n = 0 by omega, pow_zero, one_mul, expSum_succ]
    calc 3 ^ (n + 1) * y 0 + (3 * ∑ j ∈ range n, 3 ^ (n - 1 - j) * 2 ^ expSum d j + 2 ^ expSum d n)
        = 3 * (3 ^ n * y 0 + ∑ j ∈ range n, 3 ^ (n - 1 - j) * 2 ^ expSum d j) + 2 ^ expSum d n := by ring
      _ = 3 * (2 ^ expSum d n * y n) + 2 ^ expSum d n := by rw [ih']
      _ = 2 ^ expSum d n * (3 * y n + 1) := by ring
      _ = 2 ^ (expSum d n + d n) * y (n + 1) := by rw [hstep, pow_add]; ring

/-- **Notebook lines 1425–1426 (page 39), equation (i).** "By simplifying, we get a =
[2^{m₁+m₂+…+m_k}(2^{2u}−1) − (3·2^{m₂+…+m_k} + 3²(2^{m₃+…+m_k}) + … + 3^k)] / 3^{k+1}".

Here the run is `a = y_0 → y_1 → … → y_k → y_{k+1} = 1`, with `k + 1` steps; `expSum d k = m₁ + … + m_k`,
`d k = 2u`, and the term `3^{k−j} · 2^{expSum d j}` is the notebook's `3^{k−j} · 2^{m_{k−j+1}+…+m_k}`.

This is the well-known formula for a number whose `3n+1` trajectory reaches 1, in terms of its "parity
vector"; it appears throughout the literature on the problem (for example Crandall, 1978; Böhm and
Sontacchi, 1978). References from memory, not checked.

*Faithfulness: FAITHFUL, DETAIL ADDED. It is `run_formula` for `k + 1` steps with the last term of the sum
taken to the right side, as the notebook's `2^{…}(2^{2u} − 1)` does.* -/
theorem equation_i {y d : ℕ → ℕ} {k : ℕ} (hrun : IsRun y d (k + 1)) (hend : y (k + 1) = 1) :
    3 ^ (k + 1) * y 0 + ∑ j ∈ range k, 3 ^ (k - j) * 2 ^ expSum d j
      = 2 ^ expSum d k * (2 ^ d k - 1) := by
  have h := run_formula hrun
  -- the last term of the sum is 2^{m₁+…+m_k}
  have e1 : ∑ j ∈ range (k + 1), 3 ^ (k + 1 - 1 - j) * 2 ^ expSum d j
      = ∑ j ∈ range k, 3 ^ (k - j) * 2 ^ expSum d j + 2 ^ expSum d k := by
    rw [sum_range_succ, show k + 1 - 1 - k = 0 by omega, pow_zero, one_mul]
    congr 1
  have e2 : 2 ^ expSum d (k + 1) = 2 ^ expSum d k * 2 ^ d k := by rw [expSum_succ, pow_add]
  rw [e1, e2, hend, mul_one] at h
  rw [Nat.mul_sub_one]
  omega

/-- **If an odd number comes to 1, it has the form of equation (i).** This is what the notebook's lines
1407–1426 establish, joined to the definition of the process: for `a` with `next^[k+1] a = 1`, the numbers
of halvings on the way are exponents for which equation (i) holds.

It is a conditional statement. Whether every `a` comes to 1 is the open question.

*Faithfulness: FAITHFUL, DETAIL ADDED (the notebook's derivation, started from the process as defined).* -/
theorem comesToOne_formula {a k : ℕ} (h : next^[k + 1] a = 1) :
    ∃ d : ℕ → ℕ, Even (d k) ∧
      3 ^ (k + 1) * a + ∑ j ∈ range k, 3 ^ (k - j) * 2 ^ expSum d j = 2 ^ expSum d k * (2 ^ d k - 1) := by
  have hrun := isRun_iterate a (k + 1)
  exact ⟨_, last_exponent_even hrun h, equation_i hrun h⟩

/-- The run `3 → 5 → 1` (`3·3 + 1 = 2·5`, `3·5 + 1 = 2⁴`), and equation (i) for it: `k = 1`, `m₁ = 1`,
`2u = 4`: `3² · 3 + 3 = 2 · (2⁴ − 1)`. A check, not in the notebook. -/
theorem example_three : 3 * 3 + 1 = 2 ^ 1 * 5 ∧ 3 * 5 + 1 = 2 ^ 4 * 1 ∧ 3 ^ 2 * 3 + 3 = 2 ^ 1 * (2 ^ 4 - 1) := by
  norm_num

/-! ## Equation (ii): the exponents renamed (lines 1429–1436, page 39) -/

/-- **Notebook lines 1429–1436 (page 39), equation (ii).** "If we take m₁+m₂+…+m_k = m, m₂+m₃+…+m_k = m₁, …,
m_k = m_{k−1}, then a = [2^m(2^{2u}−1) − (3·2^{m₁} + 3²·2^{m₂} + … + 3^k)] / 3^{k+1} … (ii)".

The new `m_i` is `M i = expSum d (k − i)`: `M 0 = m`, `M k = 0`, and the `i`th term of the bracket is
`3^i · 2^{M i}` for `i = 1, …, k`.

*Faithfulness: FAITHFUL. A renaming; the sum is read from the other end.* -/
theorem equation_ii {y d : ℕ → ℕ} {k : ℕ} (hrun : IsRun y d (k + 1)) (hend : y (k + 1) = 1) :
    3 ^ (k + 1) * y 0 + ∑ i ∈ range k, 3 ^ (i + 1) * 2 ^ expSum d (k - (i + 1))
      = 2 ^ expSum d (k - 0) * (2 ^ d k - 1) := by
  rw [Nat.sub_zero, ← equation_i hrun hend]
  congr 1
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < k := mem_range.mp hj
  rw [show k - 1 - j + 1 = k - j by omega, show k - (k - j) = j by omega]

/-- **Notebook line 1436: "where (u, k) ∈ W, and m > m₁ > m₂ > … m_{k−1} ≥ 1".** The renamed exponents
decrease strictly, because each step halves at least once (`3y + 1` is even for odd `y`).

*Faithfulness: FAITHFUL, DETAIL ADDED (the notebook states the inequalities without comment).* -/
theorem exponents_decrease {d : ℕ → ℕ} {k : ℕ} (hd : ∀ i < k, 1 ≤ d i) {i : ℕ} (hi : i < k) :
    expSum d (k - (i + 1)) < expSum d (k - i) := by
  have h : k - i = (k - (i + 1)) + 1 := by omega
  rw [h, expSum_succ]
  have := hd (k - (i + 1)) (by omega)
  omega

/-- Each step of a run of odd numbers halves at least once. -/
theorem one_le_exponent {y d : ℕ → ℕ} {n : ℕ} (hrun : IsRun y d n) (hodd : ∀ i ≤ n, Odd (y i))
    {i : ℕ} (hi : i < n) : 1 ≤ d i := by
  by_contra h0
  have hd0 : d i = 0 := by omega
  have h := hrun i hi
  rw [hd0, pow_zero, one_mul] at h
  obtain ⟨s, hs⟩ := hodd i hi.le
  obtain ⟨t, ht⟩ := hodd (i + 1) (by omega)
  omega

/-! ## Equation (iii): `a` replaced by `2a + 1` (lines 1437–1451, page 39) -/

/-- **Notebook lines 1437–1445 (page 39), equation (iii).** "Since a is odd, replace it by 2a+1. ∴ After
further simplifications we get a = [2^m(2^{2u}−1) − (3·2^{m₁} + … + 3^k + 3^{k+1})] / (2·3^{k+1}) ⇒ a =
[2^{m−1}(2^{2u}−1) − (3·2^{m₁−1} + … + 3^{k−1}·2^{m_{k−1}−1} + 3^k·2)] / 3^{k+1} (∵ (3^k + 3^{k+1})/2 =
3^k(3+1)/2 = 2·3^k). If we take m−1 = m, m₁−1 = m₁ and so on, then we get a = [2^m(2^{2u}−1) − (3·2^{m₁} +
3²·2^{m₂} + … + 3^{k−1}·2^{m_{k−1}} + 2·3^k)] / 3^{k+1}, where (u, k) ∈ W and m > m₁ > … > m_{k−1} ≥ 0 …
(iii)".

Here `N i` are the new exponents, so the hypothesis is equation (ii) for the odd number `2a + 1` with
exponents `N i + 1`.

*Faithfulness: FAITHFUL. The notebook's two steps: move `3^{k+1}` across, then halve.* -/
theorem equation_iii (a k X : ℕ) (N : ℕ → ℕ)
    (h : 3 ^ (k + 1) * (2 * a + 1) + (∑ i ∈ Icc 1 (k - 1), 3 ^ i * 2 ^ (N i + 1) + 3 ^ k)
      = 2 ^ (N 0 + 1) * X) :
    3 ^ (k + 1) * a + (∑ i ∈ Icc 1 (k - 1), 3 ^ i * 2 ^ N i + 2 * 3 ^ k) = 2 ^ N 0 * X := by
  have hs : ∑ i ∈ Icc 1 (k - 1), 3 ^ i * 2 ^ (N i + 1) = 2 * ∑ i ∈ Icc 1 (k - 1), 3 ^ i * 2 ^ N i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [hs] at h
  -- "(3^k + 3^{k+1})/2 = 2·3^k"
  have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
  have h2 : 2 ^ (N 0 + 1) = 2 * 2 ^ N 0 := by ring
  rw [h3, h2] at h
  rw [h3]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by norm_num)
  linarith

/-- **Notebook lines 1449–1451 (page 39): "When m_{k−1} = 0, a is odd otherwise a is even."** In equation
(iii), with `k ≥ 2`, `m ≥ 1` and `m₁, …, m_{k−2} ≥ 1` (all of which follow from
`m > m₁ > … > m_{k−1} ≥ 0`): `a` is odd exactly when `m_{k−1} = 0`.

*Faithfulness: STATEMENT ONLY. Asserted without proof; it is a count of the odd terms.* -/
theorem equation_iii_parity (a t X : ℕ) (N : ℕ → ℕ) (hN0 : 1 ≤ N 0)
    (hN : ∀ i ∈ Icc 1 t, 1 ≤ N i)
    (h : 3 ^ (t + 2 + 1) * a + (∑ i ∈ Icc 1 (t + 2 - 1), 3 ^ i * 2 ^ N i + 2 * 3 ^ (t + 2)) = 2 ^ N 0 * X) :
    Odd a ↔ N (t + 1) = 0 := by
  have h3 : ∀ n : ℕ, 3 ^ n % 2 = 1 := fun n => by simp [Nat.pow_mod]
  -- split off the last term of the bracket, `3^{k−1} · 2^{m_{k−1}}`
  have hsplit : ∑ i ∈ Icc 1 (t + 2 - 1), 3 ^ i * 2 ^ N i
      = ∑ i ∈ Icc 1 t, 3 ^ i * 2 ^ N i + 3 ^ (t + 1) * 2 ^ N (t + 1) := by
    rw [show t + 2 - 1 = t + 1 by omega, sum_Icc_succ_top (by omega)]
  -- the other terms are even
  have heven : 2 ∣ ∑ i ∈ Icc 1 t, 3 ^ i * 2 ^ N i := by
    refine dvd_sum fun i hi => ?_
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (hN i hi)
    rw [hs, pow_add, pow_one]
    exact ⟨3 ^ i * 2 ^ s, by ring⟩
  have hR : 2 ∣ 2 ^ N 0 * X := by
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hN0
    rw [hs, pow_add, pow_one, mul_assoc]
    exact Dvd.intro _ rfl
  rw [hsplit] at h
  obtain ⟨E, hE⟩ := heven
  obtain ⟨R, hR'⟩ := hR
  have ha : 3 ^ (t + 2 + 1) * a % 2 = a % 2 := by rw [Nat.mul_mod, h3]; simp
  rcases Nat.eq_zero_or_pos (N (t + 1)) with h0 | hpos
  · -- the last term is odd, so `a` is odd
    rw [h0, pow_zero, mul_one] at h
    have := h3 (t + 1)
    refine iff_of_true ?_ h0
    rw [Nat.odd_iff]
    omega
  · -- the last term is even, so `a` is even
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hpos
    have hlast : 3 ^ (t + 1) * 2 ^ N (t + 1) = 2 * (3 ^ (t + 1) * 2 ^ s) := by rw [hs]; ring
    rw [hlast] at h
    refine iff_of_false ?_ (by omega)
    rw [Nat.not_odd_iff]
    omega

/-- **Notebook line 1449: "Thus every no. can be expressed as a where a is the above no."** That every
whole number `a` has the form (iii) says that every odd number `2a + 1` comes to 1: it is the "important
theorem" again, in another form, and it is **open**. The notebook has derived the form only for numbers
that come to 1. Stated as a proposition, not a theorem.

*Faithfulness: NOT FORMALIZED as a theorem (it is the open statement).* -/
def EveryNumberHasFormIII : Prop := ∀ a : ℕ, ∃ k, next^[k + 1] (2 * a + 1) = 1

/-- The proposition above is the "important theorem" restricted to odd numbers: not a new fact. -/
theorem everyNumberHasFormIII_of_importantTheorem (h : ImportantTheoremUnproved) :
    EveryNumberHasFormIII := by
  intro a
  obtain ⟨n, hn⟩ := h (2 * a + 1) (by omega)
  -- the odd part of an odd number is itself
  have hodd : oddPart (2 * a + 1) = 2 * a + 1 := by
    have h0 : (2 * a + 1).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by omega)
    simp [oddPart, h0]
  rw [hodd] at hn
  -- one more step from 1 gives 1 again, so the number of steps can be taken positive
  have hone : next 1 = 1 := by
    have h4 : (4 : ℕ).factorization 2 = 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]
      simp
    simp [next, oddPart, h4]
  exact ⟨n, by rw [Function.iterate_succ_apply', hn, hone]⟩

/-! ## The case of single halvings (lines 1452–1473, page 39) -/

/-- **Notebook lines 1456–1458.** "2^{k−1} + 3·2^{k−2} + … + 3^{k−2}·2 + 3^{k−1} = 3^k − 2^k", used with a
factor 3: `3·2^{k−1} + 3²·2^{k−2} + … + 3^k = 3(3^k − 2^k)`. Written without subtraction.

*Faithfulness: FAITHFUL, DETAIL ADDED (the notebook sums the geometric series in one line).* -/
theorem geometric (k : ℕ) : ∑ j ∈ range k, 3 ^ (k - j) * 2 ^ j + 3 * 2 ^ k = 3 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsum : ∑ j ∈ range k, 3 ^ (k + 1 - j) * 2 ^ j = 3 * ∑ j ∈ range k, 3 ^ (k - j) * 2 ^ j := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hj' : j < k := mem_range.mp hj
      rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
      ring
    rw [sum_range_succ, hsum, show k + 1 - k = 1 by omega]
    have e1 : 3 ^ (k + 1 + 1) = 3 * 3 ^ (k + 1) := by ring
    have e2 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [e1, ← ih, e2]
    ring

/-- **Notebook lines 1454–1461 (page 39).** "In eqⁿ (i), When m = k, then it can be easily seen that
m₁ = k−1, m₂ = k−2, …, m_{k−1} = 1. ∴ 2a+1 = [2^k(2^{2u}−1) − (3·2^{k−1} + 3²·2^{k−2} + … + 3^{k−1}·2 + 3^k)]
/ 3^{k+1} = … = (2^k(2^{2u}−1) − 3(3^k − 2^k)) / 3^{k+1} = [2^{2u+k} − 2^k − 3^{k+1} + 3·2^k] / 3^{k+1}
= [2^{k+2u} + 2^{k+1}] / 3^{k+1} − 1 ⇒ 2a+1 = 2^{k+1}(2^{2u−1}+1)/3^{k+1} − 1."

So: when every step but the last halves exactly once, the odd number `A = 2a + 1` satisfies
`3^{k+1}(A + 1) = 2^{k+1}(2^{2u−1} + 1)`.

*Faithfulness: FAITHFUL. The notebook's lines, with the geometric sum from `geometric`.* -/
theorem single_halvings {y d : ℕ → ℕ} {k u : ℕ} (hrun : IsRun y d (k + 1)) (hend : y (k + 1) = 1)
    (hsingle : ∀ i < k, d i = 1) (hu : d k = 2 * u) (hu1 : 1 ≤ u) :
    3 ^ (k + 1) * (y 0 + 1) = 2 ^ (k + 1) * (2 ^ (2 * u - 1) + 1) := by
  -- "m₁ = k−1, m₂ = k−2, …": the halvings so far are `j` after `j` steps
  have hexp : ∀ j ≤ k, expSum d j = j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih => rw [expSum_succ, ih (by omega), hsingle j (by omega)]
  have h := equation_i hrun hend
  have hsum : ∑ j ∈ range k, 3 ^ (k - j) * 2 ^ expSum d j = ∑ j ∈ range k, 3 ^ (k - j) * 2 ^ j :=
    sum_congr rfl fun j hj => by rw [hexp j (mem_range.mp hj).le]
  rw [hsum, hexp k le_rfl, hu] at h
  have hg := geometric k
  -- 2^{2u} = 2 · 2^{2u−1}
  have hpow : 2 ^ (2 * u) = 2 * 2 ^ (2 * u - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpos : 1 ≤ 2 ^ (2 * u - 1) := Nat.one_le_two_pow
  rw [hpow] at h
  have e : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [e]
  -- 3^{k+1}·A + (3^{k+1} − 3·2^k) = 2^k(2·2^{2u−1} − 1)
  have hsub : 2 ^ k * (2 * 2 ^ (2 * u - 1) - 1) + 2 ^ k = 2 ^ k * (2 * 2 ^ (2 * u - 1)) := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  nlinarith [h, hg, hsub]

/-- **Notebook line 1462 (page 39), corrected.** The page goes on: "⇒ a = 2^k(2^{2u−1}+1)/3^{k+1}". From
`2a + 1 = X − 1` the correct step is `a = X/2 − 1`: the "− 1" has been dropped. The corrected relation is
`3^{k+1}(a + 1) = 2^k(2^{2u−1} + 1)`.

*Faithfulness: CORRECTED. A slip in the notebook (the page was checked); see `line_1174_as_written_false`.* -/
theorem single_halvings_half {y d : ℕ → ℕ} {k u a : ℕ} (hrun : IsRun y d (k + 1)) (hend : y (k + 1) = 1)
    (hsingle : ∀ i < k, d i = 1) (hu : d k = 2 * u) (hu1 : 1 ≤ u) (ha : y 0 = 2 * a + 1) :
    3 ^ (k + 1) * (a + 1) = 2 ^ k * (2 ^ (2 * u - 1) + 1) := by
  have h := single_halvings hrun hend hsingle hu hu1
  rw [ha, show (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k by ring] at h
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by norm_num)
  linarith

/-- **Line 1462 as written is false.** For the run `3 → 5 → 1` (`k = 1`, `u = 2`, single halving first):
`2a + 1 = 3`, so `a = 1`; the notebook's `a = 2^k(2^{2u−1}+1)/3^{k+1}` gives `2·9/9 = 2`. -/
theorem line_1174_as_written_false :
    3 * 3 + 1 = 2 ^ 1 * 5 ∧ 3 * 5 + 1 = 2 ^ (2 * 2) * 1 ∧ 3 = 2 * 1 + 1 ∧
      2 ^ 1 * (2 ^ (2 * 2 - 1) + 1) / 3 ^ (1 + 1) = 2 ∧ (2 : ℕ) ≠ 1 := by
  norm_num

/-- **Notebook lines 1466–1468 (page 39), corrected.** "Now, if 3^{k+1} = F(2^{2u−1}+1), it implies
2(2u−1) = F(C_{3^{k+1}}) = F(3^k·2) ⇒ 2u−1 = F(3^k)."

As written, the conclusion says that `2u − 1` is a factor of `3^k`. That is the wrong way round and false
(`three_pow_dvd_as_written_false`). What is true is that `3^k` is a factor of `2u − 1`, and conversely. The
notebook's reason is `2^{2(2u−1)}` leaving remainder 1 on division by `3^{k+1}`; from that one can only
conclude that the *least* such exponent divides `2(2u−1)`, and one needs that the least exponent is the
whole coprime tendency `C_{3^{k+1}} = 2·3^k` (2 is a primitive root of every power of 3), which the notebook
does not prove.

Proved here from the library ("lifting the exponent": the power of 3 in `2ⁿ + 1` is one more than the power
of 3 in `n`, for odd `n`).

*Faithfulness: CORRECTED. The divisibility is reversed in the notebook; the corrected statement is proved by
other means.* -/
theorem three_pow_dvd_iff {k n : ℕ} (hn : Odd n) : 3 ^ (k + 1) ∣ 2 ^ n + 1 ↔ 3 ^ k ∣ n := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hlte : multiplicity 3 (2 ^ n + 1 ^ n) = multiplicity 3 (2 + 1) + multiplicity 3 n :=
    Nat.multiplicity_pow_add_pow (by decide) (by norm_num) (by norm_num) hn
  rw [one_pow, show (2 : ℕ) + 1 = 3 from rfl, Nat.multiplicity_self (by norm_num)] at hlte
  rw [Nat.pow_dvd_iff_le_multiplicity (by norm_num) (by positivity), hlte,
    Nat.pow_dvd_iff_le_multiplicity (by norm_num) (Nat.pos_of_ne_zero (fun h => by simp [h] at hn)).ne']
  omega

/-- **Lines 1466–1468 as written are false.** `3² = 9` is a factor of `2¹⁵ + 1 = 32769`, but `15` is not a
factor of `3`; nor is `15` a power of 3, as the next line ("replacing 2u−1 by 3^a") would need. -/
theorem three_pow_dvd_as_written_false : 3 ^ (1 + 1) ∣ 2 ^ 15 + 1 ∧ ¬ 15 ∣ 3 ^ 1 := by
  norm_num

/-- **Notebook lines 1472–1473 (page 39).** "So replacing 2u−1 by 3^a, we get a = 2^k(2^{3^a}+1)/3^{k+1} ⇒
a = 2^k(2^{3^k}+1)/3^{k+1}." The division is exact: `3^{k+1}` is a factor of `2^{3^k} + 1`. (This is one
family; by `three_pow_dvd_iff` every odd multiple of `3^k` serves as `2u − 1`, not only `3^k`.)

*Faithfulness: STATEMENT ONLY (the divisibility that the notebook's formula needs).* -/
theorem three_pow_dvd_two_pow_three_pow (k : ℕ) : 3 ^ (k + 1) ∣ 2 ^ 3 ^ k + 1 :=
  (three_pow_dvd_iff (Odd.pow (by decide))).mpr dvd_rfl

/-- The family for `k = 2`: `2u − 1 = 9`, `2a + 1 = 2³·(2⁹ + 1)/3³ − 1 = 151`, and the run is
`151 → 227 → 341 → 1` with halvings `1, 1, 10`. A check, not in the notebook. -/
theorem example_151 :
    3 * 151 + 1 = 2 ^ 1 * 227 ∧ 3 * 227 + 1 = 2 ^ 1 * 341 ∧ 3 * 341 + 1 = 2 ^ 10 * 1 ∧
      3 ^ 3 * (151 + 1) = 2 ^ 3 * (2 ^ 9 + 1) := by
  norm_num

/-! ## The exponents are fixed by `a` (lines 1475–1507, page 40) -/

/-- **Notebook lines 1493–1500 (page 40).** "From here we get 2^{m_{k−2}} = F(3(3a+1)/2^{m_{k−1}} + 1). Which
is possible only when (3a+1)/2^{m_{k−1}} is odd, i.e., 2^{m_{k−1}} is the largest even factor of 3a+1, i.e.
constant for 'a'."

In whole numbers: if `3a + 1 = 2^m · b = 2^{m'} · b'` with `b` and `b'` odd, then `m = m'` and `b = b'`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's point, that the power of 2 is the largest one dividing
`3a + 1`; "largest" is made exact here.* -/
theorem exponent_unique {x m m' b b' : ℕ} (h : x = 2 ^ m * b) (h' : x = 2 ^ m' * b')
    (hb : Odd b) (hb' : Odd b') : m = m' ∧ b = b' := by
  -- it is enough to treat m ≤ m'
  have key : ∀ {m m' b b' : ℕ}, 2 ^ m * b = 2 ^ m' * b' → Odd b → m ≤ m' → m = m' ∧ b = b' := by
    intro m m' b b' heq hb hle
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [pow_add, mul_assoc] at heq
    have hbb : b = 2 ^ t * b' := Nat.eq_of_mul_eq_mul_left (by positivity) heq
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simpa using hbb
    · exfalso
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [pow_add, pow_one, mul_assoc] at hbb
      obtain ⟨c, hc⟩ := hb
      omega
  rcases le_total m m' with hle | hle
  · exact key (h.symm.trans h') hb hle
  · obtain ⟨h1, h2⟩ := key (h'.symm.trans h) hb' hle
    exact ⟨h1.symm, h2.symm⟩

/-- **Notebook lines 1501–1507 (page 40).** "Similarly, 2^{m_{k−2}} is the largest even factor of
3((3a+1)/2^{m_{k−1}}) + 1, i.e. a constant for certain 'a', and so on. In this way,
(u, k, m, m₁, m₂, …, m_{k−1}) are constants for a certain odd no. 'a', even when they are defined as in
eqⁿ (iii)."

Two runs of odd numbers that start at the same number agree, in the numbers and in the halvings, for as long
as both go on.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's "and so on" is an induction along the run.* -/
theorem run_unique {y d y' d' : ℕ → ℕ} {n : ℕ} (hrun : IsRun y d n) (hrun' : IsRun y' d' n)
    (hodd : ∀ i ≤ n, Odd (y i)) (hodd' : ∀ i ≤ n, Odd (y' i)) (h0 : y 0 = y' 0) :
    ∀ i ≤ n, y i = y' i ∧ ∀ j < i, d j = d' j := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨h0, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ i ih =>
    intro hi
    obtain ⟨hy, hd⟩ := ih (by omega)
    have h1 := hrun i (by omega)
    have h2 := hrun' i (by omega)
    rw [← hy] at h2
    obtain ⟨hm, hb⟩ := exponent_unique h1 h2 (hodd (i + 1) hi) (hodd' (i + 1) hi)
    refine ⟨hb, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact hd j hlt
    · exact hm

/-- **Notebook lines 1475–1477 (page 40), as written, are false:** "Now we will prove that there is only one
series of constants (u, k, m, m₁, m₂, …, m_{k−1}) for a certain odd no. (a)."

The number 5 has two: `k = 0`, `u = 2` (the run `5 → 1`: `3·5 = 2⁴ − 1`), and `k = 1`, `m = 4`, `u = 1` (the
run `5 → 1 → 1`: `3²·5 + 3 = 2⁴(2² − 1)`). The reason is that 1 is followed by 1 again (`3·1 + 1 = 2²`), so a
run can be carried on past its first 1. The notebook's argument fixes each exponent in turn but not where to
stop.

*Faithfulness: CORRECTED. See `series_unique` for the statement that is true.* -/
theorem two_series_for_five :
    3 ^ (0 + 1) * 5 = 2 ^ 0 * (2 ^ (2 * 2) - 1) ∧ 3 ^ (1 + 1) * 5 + 3 ^ 1 * 2 ^ 0 = 2 ^ 4 * (2 ^ (2 * 1) - 1) := by
  norm_num

/-- **The uniqueness that is true.** If two runs of odd numbers start at the same `a` and each stops the
first time it reaches 1, they have the same length (the same `k`), the same numbers and the same halvings
(the same `m`'s and the same `u`).

*Faithfulness: CORRECTED. The notebook's argument (`run_unique`) with the missing condition added: the run
stops at its first 1.* -/
theorem series_unique {y d y' d' : ℕ → ℕ} {n n' : ℕ} (hrun : IsRun y d n) (hrun' : IsRun y' d' n')
    (hodd : ∀ i ≤ n, Odd (y i)) (hodd' : ∀ i ≤ n', Odd (y' i)) (h0 : y 0 = y' 0)
    (hend : y n = 1) (hend' : y' n' = 1)
    (hfirst : ∀ i < n, y i ≠ 1) (hfirst' : ∀ i < n', y' i ≠ 1) :
    n = n' ∧ ∀ j < n, d j = d' j := by
  -- a shorter run would give the longer one a 1 before its end
  have hlen : n = n' := by
    rcases lt_trichotomy n n' with hlt | heq | hgt
    · exfalso
      have h := run_unique hrun (fun i hi => hrun' i (by omega)) hodd
        (fun i hi => hodd' i (by omega)) h0 n le_rfl
      exact hfirst' n hlt (h.1 ▸ hend)
    · exact heq
    · exfalso
      have h := run_unique (fun i hi => hrun i (by omega)) hrun'
        (fun i hi => hodd i (by omega)) hodd' h0 n' le_rfl
      exact hfirst n' hgt (h.1.symm ▸ hend')
  subst hlen
  exact ⟨rfl, (run_unique hrun hrun' hodd hodd' h0 n le_rfl).2⟩

end Rediscovery.V2.ThreeAPlusOne
