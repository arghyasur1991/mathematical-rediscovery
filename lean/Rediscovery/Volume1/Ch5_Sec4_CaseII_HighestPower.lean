import Rediscovery.Volume1.Ch5_Sec4_FactorialRemainders

/-!
# Volume 1, Chapter 5, §5.4 Case II: `a ≥ P`. The highest power of `P` in `⌊a`, and the remainder of
`⌊a / Pᵉ`

Diary: `diary/volume_1/math_research_diary.md` lines 1539–1636 (pages 47–50).

Two results:

* **The formula for `e`** (page 47, lines 1546–1552): the highest power of `P` dividing `⌊a` is
  `e = ᵃQ_P + ᵃQ_{P²} + … + ᵃQ_{Pᵏ}`. This is **Legendre's formula** (Legendre, 1808). The diary proves it
  by counting the multiples of `P`, of `P²`, and so on, up to `a`.
* **Formula (i)** (page 48, lines 1585–1591): if `a` has digits `a_r` in base `P` then
  `⌊a / Pᵉ ≡ (−1)^S · ⌊a_0 ⌊a_1 … ⌊a_n (mod P)`, with `S` the sum of each digit times the exponent of its
  power of `P`. For odd `P`, `(−1)^S = (−1)^e` (a remark; not proved in this file), and this is the known
  generalization of Wilson's theorem to `n!` with the factors `p` removed.

| Diary | Meaning | Lean |
|---|---|---|
| `⌊a` | factorial of `a` | `a !` |
| `ᵃQ_b`, `ᵃR_b` | quotient and remainder of `a` on division by `b` | `a / b`, `a % b` |
| `e` | "the highest power of P such that Pᵉ = F(⌊a) but P ≠ F(⌊a/Pᵉ)" | `multiplicity P a !` |
| `⌊a / Pᵉ` | the factorial with every factor `P` taken out | `factorialQuot P a` |
| `a_r = ⁽ᵃQ_{Pʳ}⁾R_P` (line 1591) | the digit of `Pʳ` in `a` written in base `P` | `a / P ^ r % P` |
| `S` | sum of (digit × exponent of its power of `P`) | `∑ r ∈ Finset.range (n+1), r * (a / P ^ r % P)` |
| `x R_P = y R_P` with negatives | congruence modulo `P` | `(x : ZMod P) = y` |
-/

open scoped Nat

namespace Rediscovery.V1.Ch5

open Rediscovery.V1 Rediscovery.V1.Ch2

/-! ## The highest power of `P` in `⌊a` (page 47) -/

/-- **Diary lines 1541–1542 (page 47).** "If a ≥ P, ⁽⌊a⁾R_P = 0, always." True for every `P > 0`, prime or
not.

*Faithfulness:* `FAITHFUL`. `P` is one of the factors `1, …, a`. -/
theorem factorial_mod_eq_zero {P a : ℕ} (hP : 0 < P) (h : P ≤ a) : a ! % P = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial hP h)

/-- A step of the diary's count (lines 1546–1549): the power of `P` in `⌊a` is the sum of the powers of
`P` in `1, 2, …, a`. -/
theorem multiplicity_factorial_eq_sum {P : ℕ} (hP : P.Prime) (a : ℕ) :
    multiplicity P a ! = ∑ m ∈ Finset.Ioc 0 a, multiplicity P m := by
  have := Fact.mk hP
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.factorial_succ, Nat.multiplicity_mul (by omega) (Nat.factorial_ne_zero a), ih,
      Finset.sum_Ioc_succ_top (by omega), add_comm]

/-- A step of the diary's count (lines 1546–1549): the power of `P` in a number `m` is the number of
`i ≥ 1` for which `m` is a multiple of `Pⁱ` ("there may be P² too, of which one P is included…"). -/
theorem multiplicity_eq_card {P m k : ℕ} (hP : P.Prime) (hm : 0 < m) (hk : m < P ^ (k + 1)) :
    multiplicity P m = ((Finset.Icc 1 k).filter (fun i => P ^ i ∣ m)).card := by
  have hle : multiplicity P m ≤ k := by
    have h1 : P ^ multiplicity P m ≤ m := Nat.le_of_dvd hm (pow_multiplicity_dvd P m)
    have h2 := (Nat.pow_lt_pow_iff_right hP.one_lt).mp (lt_of_le_of_lt h1 hk)
    omega
  have hset : (Finset.Icc 1 k).filter (fun i => P ^ i ∣ m) = Finset.Icc 1 (multiplicity P m) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc,
      Nat.pow_dvd_iff_le_multiplicity hP.ne_one (by omega)]
    omega
  rw [hset, Nat.card_Icc]
  omega

/-- **Diary lines 1546–1552 (page 47), "the formula for e".** "e is the total no. of P and its multiples
present less than or equal to a. No. of P and its multiples = ᵃQ_P. But there may be P² too, of which one
P is included in ᵃQ_P. … Again if there are higher powers of P and multiples, only one of them will be
included each time and so on. Hence all total, e = ᵃQ_P + ᵃQ_{P²} + … + ᵃQ_{Pᵏ}, where Pᵏ ≤ a < Pᵏ⁺¹."

This is **Legendre's formula** (Legendre, *Essai sur la théorie des nombres*, 2nd ed., 1808) for the
exponent of a prime in a factorial. The lower bound `Pᵏ ≤ a` is not needed.

The Lean proof is the diary's count written as a double sum: the exponent is the number of pairs `(m, i)`
with `1 ≤ m ≤ a`, `i ≥ 1` and `Pⁱ ∣ m`; counted by `m` it is the exponent of `P` in `⌊a`, counted by `i` it
is `ᵃQ_{Pⁱ}` for each `i`.

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The diary's counting argument, made exact as an exchange of the
order of summation. -/
theorem legendre {P a k : ℕ} (hP : P.Prime) (hk : a < P ^ (k + 1)) :
    multiplicity P a ! = ∑ i ∈ Finset.Icc 1 k, a / P ^ i := by
  -- the exponent of P in ⌊a is the sum of the exponents in 1, …, a
  rw [multiplicity_factorial_eq_sum hP a]
  -- each of those is the number of i with Pⁱ ∣ m
  have h1 : ∀ m ∈ Finset.Ioc 0 a, multiplicity P m
      = ∑ i ∈ Finset.Icc 1 k, if P ^ i ∣ m then 1 else 0 := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    rw [multiplicity_eq_card hP hm.1 (lt_of_le_of_lt hm.2 hk), Finset.card_filter]
  -- count by i instead: the number of multiples of Pⁱ up to a is ᵃQ_{Pⁱ}
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.card_filter, Nat.Ioc_filter_dvd_card_eq_div]

/-- **Diary lines 1543–1544 and 1550–1554 (page 47), in the diary's own words:** with
`e = ᵃQ_P + ᵃQ_{P²} + … + ᵃQ_{Pᵏ}`, "Pᵉ = F(⌊a) but P ≠ F(⌊a/Pᵉ)", and so "⁽⌊a/Pᵉ⁾R_P ≠ 0".

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. A restatement of `legendre`. -/
theorem legendre_dvd {P a k : ℕ} (hP : P.Prime) (hk : a < P ^ (k + 1)) :
    P ^ (∑ i ∈ Finset.Icc 1 k, a / P ^ i) ∣ a ! ∧
      ¬ P ∣ a ! / P ^ (∑ i ∈ Finset.Icc 1 k, a / P ^ i) := by
  have := Fact.mk hP
  rw [← legendre hP hk]
  refine ⟨pow_multiplicity_dvd P a !, fun hdvd => ?_⟩
  -- otherwise P^(e+1) would divide ⌊a
  apply pow_succ_multiplicity_not_dvd (p := P) (Nat.factorial_ne_zero a)
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨c, ?_⟩
  rw [pow_succ, mul_assoc, ← hc, Nat.mul_div_cancel' (pow_multiplicity_dvd P a !)]

/-- **Diary line 1549 (page 47), as on the page:** "∴ e ≥ ᵃQ_P + ᵃQ_{P²}".

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The first two terms of the count in `legendre`. -/
theorem legendre_two_terms_le {P a : ℕ} (hP : P.Prime) : a / P + a / P ^ 2 ≤ multiplicity P a ! := by
  have hk : a < P ^ (a + 2 + 1) :=
    lt_of_lt_of_le (Nat.lt_pow_self hP.one_lt) (Nat.pow_le_pow_right hP.pos (by omega))
  rw [legendre hP hk]
  have hsub : Finset.Icc 1 2 ⊆ Finset.Icc 1 (a + 2) := Finset.Icc_subset_Icc_right (by omega)
  calc a / P + a / P ^ 2 = ∑ i ∈ Finset.Icc 1 2, a / P ^ i := by
        rw [show Finset.Icc 1 2 = {1, 2} by rfl]
        simp
    _ ≤ ∑ i ∈ Finset.Icc 1 (a + 2), a / P ^ i :=
        Finset.sum_le_sum_of_subset hsub

/-- **The diary's `⌊a / Pᵉ`** (lines 1543–1544): the factorial of `a` divided by the highest power of `P`
that divides it. -/
noncomputable def factorialQuot (P a : ℕ) : ℕ := a ! / P ^ multiplicity P a !

/-- **Diary line 1554 (page 47).** "∴ ⁽⌊a/Pᵉ⁾R_P ≠ 0."

*Faithfulness:* `FAITHFUL`. By the choice of `e` as the highest power. -/
theorem not_dvd_factorialQuot {P : ℕ} (hP : P.Prime) (a : ℕ) : ¬ P ∣ factorialQuot P a := by
  have := Fact.mk hP
  intro hdvd
  apply pow_succ_multiplicity_not_dvd (p := P) (Nat.factorial_ne_zero a)
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨c, ?_⟩
  unfold factorialQuot at hc
  rw [pow_succ, mul_assoc, ← hc, Nat.mul_div_cancel' (pow_multiplicity_dvd P a !)]

/-- If `N = Pᵗ · u` and `P` does not divide `u`, then `Pᵗ` is the highest power of `P` in `N` and the
quotient is `u`. A tool for what follows. -/
theorem quot_eq_of {P N t u : ℕ} (hP : P.Prime) (h : N = P ^ t * u) (hu : ¬ P ∣ u) :
    multiplicity P N = t ∧ N / P ^ multiplicity P N = u := by
  have := Fact.mk hP
  have hu0 : u ≠ 0 := fun h0 => hu (h0 ▸ dvd_zero P)
  have hm : multiplicity P N = t := by
    rw [h, Nat.multiplicity_mul (pow_ne_zero _ hP.ne_zero) hu0, Nat.multiplicity_prime_pow,
      multiplicity_eq_zero_of_not_dvd hu, add_zero]
  refine ⟨hm, ?_⟩
  rw [hm, h, Nat.mul_div_cancel_left _ (pow_pos hP.pos t)]

/-! ## The remainder of `⌊a / Pᵉ`: two digits (pages 47–48) -/

/-- **Diary lines 1556–1561 (page 47).** "We know ⁽⌊(P−1)⁾R_P = P − 1 = −1. ∴ P = F(⌊(P−1) + 1) = F(⌊(P−1) −
(−1)) = F((P+1)⌊(P−1) − (P+1)(−1)) = F(⌊(P+1)/P − (−1)). ∴ ⁽⌊(P+1)/P⁾R_P = −1."

*Faithfulness:* `FAITHFUL`. The diary's step: `⌊(P+1)/P = (P+1)·⌊(P−1)`, and `P + 1` leaves remainder 1. -/
theorem succ_factorial_div {P : ℕ} (hP : P.Prime) : (((P + 1)! / P : ℕ) : ZMod P) = -1 := by
  have h1 : (P + 1)! = P * ((P + 1) * (P - 1)!) := by
    rw [Nat.factorial_succ, factorial_step hP.one_le]
    ring
  rw [h1, Nat.mul_div_cancel_left _ hP.pos, Nat.cast_mul, cast_factorial_pred hP]
  push_cast
  rw [ZMod.natCast_self]
  ring

/-- **Diary line 1565 (page 48), the step "(P+2)…(P+n) R_P = ⌊n".** A product of `n` consecutive numbers
starting just above a multiple of `P` leaves the same remainder as `⌊n`:
`(Pc+1)(Pc+2)…(Pc+n) ≡ 1·2·…·n`.

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The diary drops the multiples of `P` from the factors in one
step; here one factor at a time. -/
theorem cast_ascFactorial {P : ℕ} (c n : ℕ) :
    (((P * c + 1).ascFactorial n : ℕ) : ZMod P) = ((n ! : ℕ) : ZMod P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.ascFactorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, ih]
    congr 1
    push_cast
    rw [ZMod.natCast_self]
    ring

/-- **Diary lines 1565–1573 (page 48), "In this way, we can prove that…", without fractions.**
`⌊(Pq + n) = P^q · ⌊q · M`, where `M` leaves the remainder of `(−1)^q ⌊n` (for `n < P`; any `q`).

The diary goes from `q` to `q + 1` like this (shown for `q = 0, 1`): take `n = P − 1`, where
`⌊(P−1)` contributes `−1`; multiply by the next number, `P(q+1)`, which contributes the new factor `P`
and the factor `q + 1`; then multiply by `(P(q+1)+1)…(P(q+1)+n)`, which leaves the remainder of `⌊n`.
That is the induction step below.

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The diary does the steps `q = 1` and `q = 2` and says "in this
way"; here it is an induction on `q`, stated without division so that it holds for every `q`. -/
theorem factorial_mul_add {P : ℕ} (hP : P.Prime) : ∀ q n : ℕ, n < P →
    ∃ M : ℕ, (P * q + n)! = P ^ q * q ! * M ∧
      (M : ZMod P) = (-1) ^ q * ((n ! : ℕ) : ZMod P) := by
  intro q
  induction q with
  | zero =>
    intro n _
    exact ⟨n !, by simp, by simp⟩
  | succ q ih =>
    intro n hn
    -- the case n = P − 1 of the previous step: ⌊(Pq + P − 1) = P^q ⌊q M', M' ≡ (−1)^q ⌊(P−1) = (−1)^(q+1)
    obtain ⟨M', hM', hM'c⟩ := ih (P - 1) (by have := hP.pos; omega)
    rw [cast_factorial_pred hP] at hM'c
    refine ⟨M' * (P * (q + 1) + 1).ascFactorial n, ?_, ?_⟩
    · -- ⌊(P(q+1) + n) = ⌊(P(q+1)) · (P(q+1)+1)…(P(q+1)+n), and ⌊(P(q+1)) = P(q+1) · ⌊(Pq + P − 1)
      have h1 : (P * (q + 1))! = P * (q + 1) * (P * q + (P - 1))! := by
        have h0 : P * (q + 1) = (P * q + (P - 1)) + 1 := by
          have := hP.pos
          rw [mul_add]
          omega
        rw [h0, Nat.factorial_succ]
      rw [← Nat.factorial_mul_ascFactorial (P * (q + 1)) n, h1, hM', Nat.factorial_succ, pow_succ]
      ring
    · rw [Nat.cast_mul, hM'c, cast_ascFactorial, pow_succ]

/-- **Diary line 1573 (page 48).** "In this way, we can prove that ⁽⌊(Pq+n)/P^q⁾R_P = (−1)^q ⌊q ⌊n R_P
(q, n < P)."

The condition `q < P` is not needed for this congruence (for `q ≥ P` both sides are `0` modulo `P`); it
is what makes `P^q` the highest power (`multiplicity_factorial_mul_add_of_lt`).

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The diary's formula; the induction "in this way" is
`factorial_mul_add`. -/
theorem factorial_div_pow {P : ℕ} (hP : P.Prime) (q : ℕ) {n : ℕ} (hn : n < P) :
    (((P * q + n)! / P ^ q : ℕ) : ZMod P)
      = (-1) ^ q * ((q ! : ℕ) : ZMod P) * ((n ! : ℕ) : ZMod P) := by
  obtain ⟨M, hM, hMc⟩ := factorial_mul_add hP q n hn
  rw [hM, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hP.pos q), Nat.cast_mul, hMc]
  ring

/-- For `q, n < P`, the highest power of `P` in `⌊(Pq + n)` is `P^q`: the diary's `e` is `q`. -/
theorem multiplicity_factorial_mul_add_of_lt {P : ℕ} (hP : P.Prime) {q n : ℕ} (hq : q < P)
    (hn : n < P) : multiplicity P (P * q + n)! = q := by
  have := Fact.mk hP
  obtain ⟨M, hM, hMc⟩ := factorial_mul_add hP q n hn
  have hMnd : ¬ P ∣ M := by
    rw [← ZMod.natCast_eq_zero_iff, hMc]
    exact mul_ne_zero (pow_ne_zero _ (by simp)) (cast_factorial_ne_zero hP hn)
  have hqnd : ¬ P ∣ q ! := by
    rw [hP.dvd_factorial]
    omega
  have hnd : ¬ P ∣ q ! * M := fun hd => (hP.dvd_mul.mp hd).elim hqnd hMnd
  exact (quot_eq_of hP (by rw [hM, mul_assoc]) hnd).1

/-- **Diary line 1565 (page 48).** "⌊(P+n)/P = ⌊(P+1)/P · (P+2)…(P+n) R_P = (−1)⌊n R_P (n < P)."

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The case `q = 1` of `factorial_div_pow`. -/
theorem add_factorial_div {P n : ℕ} (hP : P.Prime) (hn : n < P) :
    (((P + n)! / P : ℕ) : ZMod P) = -((n ! : ℕ) : ZMod P) := by
  have h := factorial_div_pow hP 1 hn
  simp only [mul_one, pow_one, Nat.factorial_one, Nat.cast_one] at h
  rw [h]
  ring

/-- **Diary lines 1567–1568 (page 48).** "When n = P − 1, ⁽⌊(2P−1)/P⁾R_P = (−1)⌊(P−1) R_P = (−1)(−1) = 1."

*Faithfulness:* `FAITHFUL`. The diary's step from the previous line and Wilson's theorem. -/
theorem two_mul_sub_one_factorial_div {P : ℕ} (hP : P.Prime) :
    (((2 * P - 1)! / P : ℕ) : ZMod P) = 1 := by
  have h := add_factorial_div hP (n := P - 1) (by have := hP.pos; omega)
  rw [show P + (P - 1) = 2 * P - 1 by have := hP.pos; omega, cast_factorial_pred hP] at h
  rw [h]
  ring

/-- **Diary line 1569 (page 48).** "∴ ⁽⌊(2P)/P²⁾R_P = 1·2 = ⌊2."

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The case `q = 2`, `n = 0` of `factorial_div_pow`. -/
theorem two_mul_factorial_div {P : ℕ} (hP : P.Prime) : (((2 * P)! / P ^ 2 : ℕ) : ZMod P) = 2 := by
  have h := factorial_div_pow hP 2 (n := 0) hP.pos
  rw [add_zero, mul_comm P 2] at h
  rw [h]
  norm_num

/-- **Diary line 1570 (page 48), as on the page.** "∴ ⁽⌊(2P+n)/P²⁾R_P = (−1)^(2·1) ⌊2 ⌊n R_P (n < P)."

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The case `q = 2` of `factorial_div_pow`. -/
theorem two_mul_add_factorial_div {P n : ℕ} (hP : P.Prime) (hn : n < P) :
    (((2 * P + n)! / P ^ 2 : ℕ) : ZMod P) = (-1) ^ (2 * 1) * ((2 ! : ℕ) : ZMod P) * ((n ! : ℕ) : ZMod P) := by
  have h := factorial_div_pow hP 2 hn
  rw [mul_comm P 2] at h
  rw [h]

/-- **Diary lines 1575–1577 (page 48).** "When q = n = P − 1, we have ⁽⌊(P(P−1)+P−1)/P^(P−1)⁾R_P =
⁽⌊(P²−1)/P^(P−1)⁾R_P = (−1)^(P−1) ⌊(P−1) ⌊(P−1) R_P = (−1)(−1) = 1."

The diary takes `(−1)^(P−1) = 1`, that is, `P` odd. For `P = 2` the result still holds, because `−1` and
`1` are the same modulo 2.

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The diary's substitution in `factorial_div_pow`; the case
`P = 2` is added. -/
theorem sq_sub_one_factorial_div {P : ℕ} (hP : P.Prime) :
    (((P ^ 2 - 1)! / P ^ (P - 1) : ℕ) : ZMod P) = 1 := by
  have hpos := hP.pos
  have h := factorial_div_pow hP (P - 1) (n := P - 1) (by omega)
  have h1 : P * (P - 1) + (P - 1) = P ^ 2 - 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, P = k + 1 := ⟨P - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring_nf
    omega
  rw [h1, cast_factorial_pred hP] at h
  rw [h]
  rcases hP.eq_two_or_odd' with rfl | hodd
  · decide
  · obtain ⟨k, rfl⟩ := hodd
    rw [show 2 * k + 1 - 1 = 2 * k by omega, pow_mul]
    simp

/-- **Diary line 1579 (page 48), as on the page.** "∴ ⁽⌊(P²)/P^(P+1)⁾R_P = (−1)^(2·1) = 1."

*Faithfulness:* `FAITHFUL`. The diary's step: `⌊(P²) = P² · ⌊(P²−1)`, so the quotient is the previous one. -/
theorem sq_factorial_div {P : ℕ} (hP : P.Prime) :
    (((P ^ 2)! / P ^ (P + 1) : ℕ) : ZMod P) = (-1) ^ (2 * 1) := by
  have hpos := hP.pos
  have h2 := hP.two_le
  -- P^(P−1) divides ⌊(P²−1): it is P^q with q = P − 1 in `factorial_mul_add`
  obtain ⟨M, hM, -⟩ := factorial_mul_add hP (P - 1) (P - 1) (by omega)
  have h1 : P * (P - 1) + (P - 1) = P ^ 2 - 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, P = k + 1 := ⟨P - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring_nf
    omega
  rw [h1] at hM
  -- ⌊(P²) = P² · ⌊(P²−1), and P^(P+1) = P² · P^(P−1)
  have h3 : (P ^ 2)! = P ^ 2 * (P ^ 2 - 1)! := factorial_step (Nat.one_le_pow _ _ hpos)
  have h4 : P ^ (P + 1) = P ^ 2 * P ^ (P - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have h5 : (P ^ 2)! / P ^ (P + 1) = (P ^ 2 - 1)! / P ^ (P - 1) := by
    rw [h3, h4, Nat.mul_div_mul_left _ _ (pow_pos hpos 2)]
  rw [h5, sq_sub_one_factorial_div hP]
  simp

/-! ## The general formula (i) (page 48) -/

/-- **One step of "If we proceed in the same way…" (page 48).** Writing `a = Pq + n` with `n < P`:
the highest power of `P` in `⌊a` is `q` more than in `⌊q`, and
`⌊a / Pᵉ ≡ (−1)^q · (⌊q / Pᵉ') · ⌊n (mod P)`. -/
theorem factorialQuot_mul_add {P : ℕ} (hP : P.Prime) (q : ℕ) {n : ℕ} (hn : n < P) :
    multiplicity P (P * q + n)! = q + multiplicity P q ! ∧
      ((factorialQuot P (P * q + n) : ℕ) : ZMod P)
        = (-1) ^ q * ((factorialQuot P q : ℕ) : ZMod P) * ((n ! : ℕ) : ZMod P) := by
  have := Fact.mk hP
  obtain ⟨M, hM, hMc⟩ := factorial_mul_add hP q n hn
  -- ⌊q = P^t · u with P not dividing u
  have hq : q ! = P ^ multiplicity P q ! * factorialQuot P q :=
    (Nat.mul_div_cancel' (pow_multiplicity_dvd P q !)).symm
  have hMnd : ¬ P ∣ M := by
    rw [← ZMod.natCast_eq_zero_iff, hMc]
    exact mul_ne_zero (pow_ne_zero _ (by simp)) (cast_factorial_ne_zero hP hn)
  have hnd : ¬ P ∣ factorialQuot P q * M := fun hd =>
    (hP.dvd_mul.mp hd).elim (not_dvd_factorialQuot hP q) hMnd
  have h : (P * q + n)! = P ^ (q + multiplicity P q !) * (factorialQuot P q * M) := by
    rw [hM, pow_add]
    nth_rewrite 1 [hq]
    ring
  obtain ⟨h1, h2⟩ := quot_eq_of hP h hnd
  refine ⟨h1, ?_⟩
  have h3 : factorialQuot P (P * q + n) = factorialQuot P q * M := h2
  rw [h3, Nat.cast_mul, hMc]
  ring

/-- **The sign rule the diary uses silently (page 48).** `(−1)^q = (−1)^(sum of the base-P digits of q)`
modulo `P`. For odd `P` this is "(−1)^P = −1", used on the page when it passes from `(−1)^(Pq₁+q₂)` to
`(−1)^(q₁+q₂)`; for `P = 2` it holds because `−1` and `1` are the same modulo 2. -/
theorem neg_one_pow_digit_sum {P : ℕ} (hP : P.Prime) : ∀ n q : ℕ, q < P ^ (n + 1) →
    (-1 : ZMod P) ^ (∑ r ∈ Finset.range (n + 1), q / P ^ r % P) = (-1) ^ q := by
  rcases hP.eq_two_or_odd' with rfl | hodd
  · intro n q _
    have h : (-1 : ZMod 2) = 1 := by decide
    simp [h]
  · intro n
    induction n with
    | zero =>
      intro q hq
      rw [zero_add, pow_one] at hq
      simp [Nat.mod_eq_of_lt hq]
    | succ n ih =>
      intro q hq
      have hq' : q / P < P ^ (n + 1) := by
        rw [Nat.div_lt_iff_lt_mul hP.pos]
        rwa [pow_succ] at hq
      have hdig : ∀ r, q / P ^ (r + 1) % P = q / P / P ^ r % P := by
        intro r
        rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [Finset.sum_range_succ']
      simp only [hdig, pow_zero, Nat.div_one]
      rw [pow_add, ih (q / P) hq']
      conv_rhs => rw [← Nat.div_add_mod q P, pow_add, pow_mul, hodd.neg_one_pow]

/-- **Diary lines 1585–1591 (page 48), formula (i).** "If we proceed in the same way, we shall be able to
prove that if a = a₀Pⁿ + a₁Pⁿ⁻¹ + … + aₙ₋₁P + aₙ (a_r < P), then ⁽⌊a/Pᵉ⁾R_P = (−1)^(a₀n + a₁(n−1) + … + aₙ₋₁)
⌊a₀ ⌊a₁ ⌊a₂ … ⌊aₙ R_P. a₀n + a₁(n−1) + … + aₙ₋₁ = Σ a_r(n−r) = S (say). ∴ ⁽⌊a/Pᵉ⁾R_P = (−1)^S ⌊a₀ ⌊a₁ … ⌊aₙ
R_P … (i)"

In Lean the digits are indexed by the exponent of their power of `P`: the digit of `Pʳ` is
`a / P ^ r % P`, and `S` is the sum of `r` times that digit. This is the diary's `S`.

For odd `P` the sign `(−1)^S` equals `(−1)^e` (a remark; not proved here), and the formula is the classical
one for `n!` with the factors `p` removed.

*Faithfulness:* `GAP FILLED`. The diary works out one, two and three digits and then asserts the general
formula ("if we proceed in the same way, we shall be able to prove"). The general step is not carried
out. It is filled here by induction on the number of digits, using the diary's own step
(`factorialQuot_mul_add`) and the sign rule `neg_one_pow_digit_sum`. Nothing is taken from the library
beyond arithmetic. -/
theorem factorialQuot_formula {P : ℕ} (hP : P.Prime) : ∀ n a : ℕ, a < P ^ (n + 1) →
    ((factorialQuot P a : ℕ) : ZMod P) =
      (-1) ^ (∑ r ∈ Finset.range (n + 1), r * (a / P ^ r % P)) *
        ∏ r ∈ Finset.range (n + 1), (((a / P ^ r % P)! : ℕ) : ZMod P) := by
  intro n
  induction n with
  | zero =>
    -- one digit: a < P, e = 0, and ⌊a / P⁰ = ⌊a
    intro a ha
    rw [zero_add, pow_one] at ha
    have hnd : ¬ P ∣ a ! := by
      rw [hP.dvd_factorial]
      omega
    have h : factorialQuot P a = a ! := (quot_eq_of hP (t := 0) (by simp) hnd).2
    simp [h, Nat.mod_eq_of_lt ha]
  | succ n ih =>
    -- a = P·q + a₀ with q = a / P having one digit fewer
    intro a ha
    have hq : a / P < P ^ (n + 1) := by
      rw [Nat.div_lt_iff_lt_mul hP.pos]
      rwa [pow_succ] at ha
    obtain ⟨-, hrec⟩ := factorialQuot_mul_add hP (a / P) (Nat.mod_lt a hP.pos)
    rw [Nat.div_add_mod] at hrec
    -- the digits of a above the last one are the digits of q
    have hdig : ∀ r, a / P ^ (r + 1) % P = a / P / P ^ r % P := by
      intro r
      rw [pow_succ', Nat.div_div_eq_div_mul]
    -- so S(a) = S(q) + (digit sum of q)
    have hsum : ∑ r ∈ Finset.range (n + 1), (r + 1) * (a / P / P ^ r % P)
        = ∑ r ∈ Finset.range (n + 1), r * (a / P / P ^ r % P)
          + ∑ r ∈ Finset.range (n + 1), a / P / P ^ r % P := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [Finset.sum_range_succ', Finset.prod_range_succ']
    simp only [hdig, pow_zero, Nat.div_one, zero_mul, add_zero]
    rw [hrec, ih (a / P) hq, hsum, pow_add, neg_one_pow_digit_sum hP n (a / P) hq]
    ring

/-- **Diary line 1581 (page 48).** "Similarly, ⁽⌊(P²q₁ + Pq₂ + n)/Pᵉ⁾R_P = (−1)^(2q₁+q₂) ⌊q₁ ⌊q₂ ⌊n R_P
((q₁, q₂, n) < P)."

The page has "P²q₁ + P²q₂ + n". The second term must be `Pq₂`: with `P²q₂` the number is `P²(q₁+q₂) + n` and
the formula fails.

*Faithfulness:* `CORRECTED`. `P²q₂` is read as `Pq₂`, a slip of the pen in the diary; the corrected
statement is the three-digit case of formula (i). -/
theorem three_digit_factorialQuot {P q₁ q₂ n : ℕ} (hP : P.Prime) (h1 : q₁ < P) (h2 : q₂ < P)
    (hn : n < P) :
    ((factorialQuot P (P ^ 2 * q₁ + P * q₂ + n) : ℕ) : ZMod P)
      = (-1) ^ (2 * q₁ + q₂) * ((q₁ ! : ℕ) : ZMod P) * ((q₂ ! : ℕ) : ZMod P) * ((n ! : ℕ) : ZMod P) := by
  have hpos := hP.pos
  -- the number is P·(P·q₁ + q₂) + n: apply the step twice
  have e1 : P ^ 2 * q₁ + P * q₂ + n = P * (P * q₁ + q₂) + n := by ring
  obtain ⟨-, r1⟩ := factorialQuot_mul_add hP (P * q₁ + q₂) hn
  obtain ⟨-, r2⟩ := factorialQuot_mul_add hP q₁ h2
  have hq1 : factorialQuot P q₁ = q₁ ! := by
    have hnd : ¬ P ∣ q₁ ! := by
      rw [hP.dvd_factorial]
      omega
    exact (quot_eq_of hP (t := 0) (by simp) hnd).2
  rw [e1, r1, r2, hq1]
  -- (−1)^(Pq₁+q₂) · (−1)^q₁ = (−1)^(2q₁+q₂): for odd P because (−1)^P = −1, for P = 2 because −1 = 1
  have hsign : (-1 : ZMod P) ^ (P * q₁ + q₂) * (-1) ^ q₁ = (-1) ^ (2 * q₁ + q₂) := by
    rcases hP.eq_two_or_odd' with rfl | hodd
    · have h : (-1 : ZMod 2) = 1 := by decide
      simp [h]
    · have hs : ((-1 : ZMod P) ^ q₁) * (-1) ^ q₁ = 1 := by
        rw [← mul_pow]
        simp
      rw [pow_add, pow_mul, hodd.neg_one_pow, pow_add (-1 : ZMod P) (2 * q₁) q₂, pow_mul, neg_one_sq,
        one_pow, one_mul]
      linear_combination ((-1 : ZMod P) ^ q₂) * hs
  rw [← hsign]
  ring

/-- The counterexample to line 1581 read literally, with `P = 3`, `q₁ = 2`, `q₂ = 1`, `n = 0`: the number
`P²q₁ + P²q₂ + n` is 27, the highest power of 3 in `⌊27` is `3¹³`, and `⌊27/3¹³` leaves remainder 2 on
division by 3. The formula's right side, `(−1)^(2·2+1)·⌊2·⌊1·⌊0 = −2`, leaves remainder 1. -/
theorem line_1530_literal_counterexample :
    3 ^ 13 ∣ (3 ^ 2 * 2 + 3 ^ 2 * 1 + 0)! ∧ (3 ^ 2 * 2 + 3 ^ 2 * 1 + 0)! / 3 ^ 13 % 3 = 2 := by
  decide

/-! ## The note and its corollary (page 49) -/

/-- Any two signs are equal or opposite. -/
theorem neg_one_pow_eq_or_neg {R : Type*} [Ring R] (x y : ℕ) :
    (-1 : R) ^ x = (-1) ^ y ∨ (-1 : R) ^ x = -(-1) ^ y := by
  rcases neg_one_pow_eq_or R x with hx | hx <;> rcases neg_one_pow_eq_or R y with hy | hy <;>
    simp [hx, hy]

/-- **Diary lines 1599–1615 (page 49), the Note, as on the page.** "If a₁ and a₂ be any two nos. and Pⁿ ≤ a₁ <
Pⁿ⁺¹, then ⁽⌊a₁ ⌊a₂ / P^(e₁)⁾R_P will differ from ⁽⌊(a₁ + a₂Pⁿ⁺¹)/P^(e₂)⁾R_P only in the sign or are equal."

The diary's proof: by formula (i) both sides are `±` the product of the factorials of the digits of `a₁`
and of `a₂`, because the digits of `a₁ + a₂Pⁿ⁺¹` are those of `a₁` followed by those of `a₂`. The lower
bound `Pⁿ ≤ a₁` is not needed.

*Faithfulness:* `FAITHFUL`. The diary's argument from formula (i); the statement about the digits of
`a₁ + a₂Pⁿ⁺¹` is checked explicitly. (It rests on formula (i), which is labelled `GAP FILLED`.) -/
theorem note_sign {P : ℕ} (hP : P.Prime) {k a₁ : ℕ} (a₂ : ℕ) (h : a₁ < P ^ (k + 1)) :
    ((factorialQuot P (a₁ + a₂ * P ^ (k + 1)) : ℕ) : ZMod P)
        = ((a₁ ! * a₂ ! / P ^ multiplicity P (a₁ ! * a₂ !) : ℕ) : ZMod P) ∨
      ((factorialQuot P (a₁ + a₂ * P ^ (k + 1)) : ℕ) : ZMod P)
        = -((a₁ ! * a₂ ! / P ^ multiplicity P (a₁ ! * a₂ !) : ℕ) : ZMod P) := by
  have hpos := hP.pos
  -- ⌊a₁⌊a₂ / P^(e₁) is the product of the two quotients
  have hprod : a₁ ! * a₂ ! / P ^ multiplicity P (a₁ ! * a₂ !) = factorialQuot P a₁ * factorialQuot P a₂ := by
    have h1 : a₁ ! = P ^ multiplicity P a₁ ! * factorialQuot P a₁ :=
      (Nat.mul_div_cancel' (pow_multiplicity_dvd P a₁ !)).symm
    have h2 : a₂ ! = P ^ multiplicity P a₂ ! * factorialQuot P a₂ :=
      (Nat.mul_div_cancel' (pow_multiplicity_dvd P a₂ !)).symm
    have h3 : a₁ ! * a₂ ! = P ^ (multiplicity P a₁ ! + multiplicity P a₂ !)
        * (factorialQuot P a₁ * factorialQuot P a₂) := by
      rw [pow_add]
      nth_rewrite 1 [h1, h2]
      ring
    have hnd : ¬ P ∣ factorialQuot P a₁ * factorialQuot P a₂ := fun hd =>
      (hP.dvd_mul.mp hd).elim (not_dvd_factorialQuot hP a₁) (not_dvd_factorialQuot hP a₂)
    exact (quot_eq_of hP h3 hnd).2
  rw [hprod, Nat.cast_mul]
  -- a₂ has at most a₂ + 1 digits
  have h2 : a₂ < P ^ (a₂ + 1) :=
    lt_of_lt_of_le (Nat.lt_pow_self hP.one_lt) (Nat.pow_le_pow_right hpos (by omega))
  -- so a₁ + a₂Pᵏ⁺¹ has at most (k + 1) + (a₂ + 1) digits
  have h3 : a₁ + a₂ * P ^ (k + 1) < P ^ ((k + 1 + a₂) + 1) := by
    have : a₁ + a₂ * P ^ (k + 1) < (a₂ + 1) * P ^ (k + 1) := by
      rw [add_mul, one_mul]
      omega
    calc a₁ + a₂ * P ^ (k + 1) < (a₂ + 1) * P ^ (k + 1) := this
      _ ≤ P ^ (a₂ + 1) * P ^ (k + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = P ^ ((k + 1 + a₂) + 1) := by rw [← pow_add]; congr 1; omega
  -- formula (i) for a₁, for a₂ and for a₁ + a₂Pᵏ⁺¹
  have f1 := factorialQuot_formula hP k a₁ h
  have f2 := factorialQuot_formula hP a₂ a₂ h2
  have f3 := factorialQuot_formula hP (k + 1 + a₂) (a₁ + a₂ * P ^ (k + 1)) h3
  -- the first k + 1 digits of a₁ + a₂Pᵏ⁺¹ are those of a₁
  have dig1 : ∀ r ∈ Finset.range (k + 1),
      (a₁ + a₂ * P ^ (k + 1)) / P ^ r % P = a₁ / P ^ r % P := by
    intro r hr
    rw [Finset.mem_range] at hr
    have e : a₂ * P ^ (k + 1) = P ^ r * (P * (a₂ * P ^ (k - r))) := by
      rw [show k + 1 = r + 1 + (k - r) by omega, pow_add, pow_succ]
      ring
    rw [e, Nat.add_mul_div_left _ _ (pow_pos hpos r), Nat.add_mul_mod_self_left]
  -- the next digits are those of a₂
  have dig2 : ∀ s, (a₁ + a₂ * P ^ (k + 1)) / P ^ (k + 1 + s) % P = a₂ / P ^ s % P := by
    intro s
    rw [pow_add P (k + 1) s, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (pow_pos hpos (k + 1)),
      Nat.div_eq_of_lt h, zero_add]
  -- so the product of the digit factorials is the product of the two products
  have hP3 : ∏ r ∈ Finset.range (k + 1 + a₂ + 1),
        ((((a₁ + a₂ * P ^ (k + 1)) / P ^ r % P)! : ℕ) : ZMod P)
      = (∏ r ∈ Finset.range (k + 1), (((a₁ / P ^ r % P)! : ℕ) : ZMod P))
        * ∏ s ∈ Finset.range (a₂ + 1), (((a₂ / P ^ s % P)! : ℕ) : ZMod P) := by
    rw [show k + 1 + a₂ + 1 = (k + 1) + (a₂ + 1) by omega, Finset.prod_range_add]
    congr 1
    · exact Finset.prod_congr rfl (fun r hr => by rw [dig1 r hr])
    · exact Finset.prod_congr rfl (fun s _ => by rw [dig2 s])
  rw [f3, hP3, f1, f2]
  -- the two sides have the same product and signs (−1)^(k₃) and (−1)^(k₁+k₂): equal or opposite
  rcases neg_one_pow_eq_or_neg (R := ZMod P)
      (∑ r ∈ Finset.range (k + 1 + a₂ + 1), r * ((a₁ + a₂ * P ^ (k + 1)) / P ^ r % P))
      ((∑ r ∈ Finset.range (k + 1), r * (a₁ / P ^ r % P))
        + ∑ r ∈ Finset.range (a₂ + 1), r * (a₂ / P ^ r % P)) with hs | hs
  · left
    rw [hs, pow_add]
    ring
  · right
    rw [hs, pow_add]
    ring

/-- **Diary lines 1617–1627 (page 49), the corollary.** "If q is any no., then ⁽⌊q/P^(e₁)⁾R_P and
⁽⌊(Pq)/P^(e₂)⁾R_P differ only in sign or are equal."

The diary's proof: the digits of `Pq` are those of `q` moved up one place, so formula (i) gives the same
product of factorials with signs `(−1)^(S₁)` and `(−1)^(S₂)`.

*Faithfulness:* `FAITHFUL`. The diary's digit argument, taken as the case `a₁ = 0`, `n + 1 = 1` of the
Note (whose proof is that same argument). -/
theorem corollary_sign {P : ℕ} (hP : P.Prime) (q : ℕ) :
    ((factorialQuot P (P * q) : ℕ) : ZMod P) = ((factorialQuot P q : ℕ) : ZMod P) ∨
      ((factorialQuot P (P * q) : ℕ) : ZMod P) = -((factorialQuot P q : ℕ) : ZMod P) := by
  have h := note_sign hP (k := 0) (a₁ := 0) q (by simpa using hP.pos)
  simp only [zero_add, pow_one, Nat.factorial_zero, one_mul] at h
  rw [mul_comm q P] at h
  exact h

end Rediscovery.V1.Ch5
