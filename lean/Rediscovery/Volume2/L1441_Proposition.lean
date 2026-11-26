import Mathlib
import Rediscovery.Volume1.Ch6_Sec8_PrimeRemainders
import Rediscovery.Volume1.Ch6_Sec7_LawOfMeans

/-!
# Volume 2, lines 1764–1903: the Proposition (every number divides a Fibonacci number, and the remainders repeat)

Notebook: `diary/volume_2/raw_research_notebook.md` lines 1764–1903.

This is the working behind Theorem 3 of Volume 1 §6.6. The first half of the Proposition (a number `k` with
`a = F(F_k)`) is that theorem, with the same cases and the same gap at the prime 5. The second half (the
remainders `F_m R_a` repeat) and Note (2) (they repeat after `2k`) are not in Volume 1.

| Notebook | Meaning | Lean |
|---|---|---|
| `F_n` | Fibonacci number; any integer index | `F n` for a whole number `n`, `Fz n` for an integer (Volume 1) |
| `x R_a` | remainder of `x` on division by `a` | a congruence `≡ … [ZMOD a]` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `b_1` | `F_{k−1} R_a` | `Fz (k - 1)`, read modulo `a` |
| `c` | `F_{k−1} + F_{k+1}` | `cLucas k` (Volume 1) |
| `C_a` | the "coprime tendency" of `a` (Volume 1, Chapter 4) | `Nat.totient a` |
-/

namespace Rediscovery.V2.FibDivisors

open Rediscovery.V1.Ch6

/-! ## Proof of the 2nd half (lines 1769–1793) -/

/-- **Notebook lines 1773–1775 (photograph `page46.jpg`).** "`a = F(F_k)` ∴ `F_k R_a = 0`. Now, let
`F_{k−1} R_a = b_1` ∴ `F_{k+1} R_a = b_1`, `F_{k+2} R_a = b_1` and hence `F_{k+m} R_a = b_1 F_m R_a`."

After a term that is a multiple of `a`, the series starts again, multiplied by `b_1`. Volume 1 §6.6
(`F_add_modEq`) and §6.8 (`Fz_add_modEq`).

*Faithfulness: FAITHFUL, DETAIL ADDED ("and hence" is an induction; the proof is Volume 1's).* -/
theorem shift {a k : ℤ} (hk : a ∣ Fz k) (m : ℤ) : Fz (k + m) ≡ Fz (k - 1) * Fz m [ZMOD a] := by
  have h0 : Fz k ≡ 0 [ZMOD a] := hk.modEq_zero_int
  -- F_{k+1} = F_k + F_{k−1} leaves the remainder b_1
  have h1 : Fz (k + 1) ≡ Fz (k - 1) [ZMOD a] := by
    rw [Fz_add_one]
    have h := h0.add (Int.ModEq.refl (Fz (k - 1)))
    rwa [zero_add] at h
  exact Fz_add_modEq h0 h1 m

/-- **Notebook lines 1776–1777.** "⇒ `F_{2k−1} R_a = b_1 F_{k−1} R_a = b_1² R_a`. Let `b_1² R_a = b_2`."

*Faithfulness: FAITHFUL. The line before with `m = k − 1`.* -/
theorem F_two_k_pred {a k : ℤ} (hk : a ∣ Fz k) : Fz (2 * k - 1) ≡ Fz (k - 1) ^ 2 [ZMOD a] := by
  have h := shift hk (k - 1)
  rwa [show k + (k - 1) = 2 * k - 1 by ring, ← sq] at h

/-- **Notebook lines 1779–1780 (photograph `page46.jpg`).** "If `b_2 = 1`, then `F_{2k+1} R_a = 1`,
`F_{2k+2} R_a = 1 = F_2 R_a` ∴ `k_1 = 2k` and `F_m R_a = F_{m+2kn} R_a`."

*Faithfulness: FAITHFUL, DETAIL ADDED. `F_{2k}` is a multiple of `a` and the next term leaves 1, so the
series starts again unchanged; the repetition is Volume 1's `Fz_add_mul_modEq_int`.* -/
theorem period_two_k_of_sq {a k : ℤ} (hk : a ∣ Fz k) (hb : Fz (k - 1) ^ 2 ≡ 1 [ZMOD a]) (m n : ℤ) :
    Fz (m + 2 * k * n) ≡ Fz m [ZMOD a] := by
  -- F_{2k} is a multiple of a
  have h2k : Fz (2 * k) ≡ 0 [ZMOD a] := by
    have h := Fz_dvd_Fz_mul k 2
    rw [mul_comm] at h
    exact (dvd_trans hk h).modEq_zero_int
  -- F_{2k+1} = F_{2k} + F_{2k−1} leaves 1
  have h2k1 : Fz (2 * k + 1) ≡ 1 [ZMOD a] := by
    rw [Fz_add_one]
    have h := h2k.add ((F_two_k_pred hk).trans hb)
    rwa [zero_add] at h
  have h := Fz_add_mul_modEq_int h2k h2k1 (by norm_num) n m
  rwa [one_pow, one_mul, show m + n * (2 * k) = m + 2 * k * n by ring] at h

/-- **What `b_1²` is.** `(F_{k−1})² = F_k F_{k−2} + (−1)^k` (the notebook's line 1653), so when `a = F(F_k)`
the remainder `b_2` of `b_1²` is that of `(−1)^k`: it is `1` when `k` is even and `a − 1` when `k` is odd.
The notebook does not draw this conclusion; it settles the rest of the passage.

*Faithfulness: not in the notebook at this point; from Cassini's identity (line 1653; Volume 1 §6.5).* -/
theorem sq_pred_modEq {a k : ℤ} (hk : a ∣ Fz k) : Fz (k - 1) ^ 2 ≡ minusOnePow k [ZMOD a] := by
  have hc := cassini k
  have h1 : Fz (k + 1) = Fz k + Fz (k - 1) := Fz_add_one k
  have e : Fz (k - 1) ^ 2 = minusOnePow k + Fz k * (Fz k - Fz (k - 1)) := by
    rw [h1] at hc
    linear_combination hc
  rw [e]
  have h0 : Fz k * (Fz k - Fz (k - 1)) ≡ 0 [ZMOD a] := (Dvd.dvd.mul_right hk _).modEq_zero_int
  have h := (Int.ModEq.refl (minusOnePow k)).add h0
  rwa [add_zero] at h

/-- So `b_1⁴` always leaves remainder 1. -/
theorem fourth_power_pred {a k : ℤ} (hk : a ∣ Fz k) : Fz (k - 1) ^ 4 ≡ 1 [ZMOD a] := by
  have h := (sq_pred_modEq hk).pow 2
  rwa [← pow_mul, minusOnePow_sq] at h

/-- **Notebook line 1781 (photograph `page46.jpg`).** "If `b_2 ≠ 1`, `b_1 ≠ b_2` (∵ If `b_1 = b_2 = b_1² R_a`
⇒ `b_1 (b_1 − 1) R_a = 0` or `b_1 = 0` as `b_1 ≠ 1`)."

For remainders modulo a composite number, `b² R_a = b` does not force `b = 0` or `b = 1`
(`idempotent_counterexample`). Here it does, because `b_1` has an inverse modulo `a` (`b_1⁴` leaves 1), and
then `b_1 = 0` is impossible too. The notebook does not give this reason.

*Faithfulness: GAP FILLED (that `b_1` can be cancelled; from Cassini's identity).* -/
theorem eq_one_of_sq_eq_self {a k : ℤ} (hk : a ∣ Fz k) (h : Fz (k - 1) ^ 2 ≡ Fz (k - 1) [ZMOD a]) :
    Fz (k - 1) ≡ 1 [ZMOD a] := by
  have h4 := fourth_power_pred hk
  -- b⁵ ≡ b⁴ from b² ≡ b, and b⁴ ≡ 1
  have h5 : Fz (k - 1) ^ 3 * Fz (k - 1) ^ 2 ≡ Fz (k - 1) ^ 3 * Fz (k - 1) [ZMOD a] := h.mul_left _
  have e1 : Fz (k - 1) ^ 3 * Fz (k - 1) ^ 2 = Fz (k - 1) ^ 4 * Fz (k - 1) := by ring
  have e2 : Fz (k - 1) ^ 3 * Fz (k - 1) = Fz (k - 1) ^ 4 := by ring
  rw [e1, e2] at h5
  have h6 := (h4.mul_right (Fz (k - 1))).symm.trans (h5.trans h4)
  rwa [one_mul] at h6

/-- `3² R_6 = 3`, and 3 is neither 0 nor 1: the step of line 1781 needs more than it says. -/
theorem idempotent_counterexample : (3 : ℤ) ^ 2 ≡ 3 [ZMOD 6] ∧ ¬ (3 : ℤ) ≡ 0 [ZMOD 6] ∧ ¬ (3 : ℤ) ≡ 1 [ZMOD 6] := by
  decide

/-- **Notebook lines 1787–1793, the 2nd half of the Proposition.** "∴ The same process will continue till
`bⁿ R_a = 1`. ∵ `1 ≤ b_1 < a`, and every time a different remainder occurs, a time must come when
`F_{nk−1} R_a = 1`. In that case `k_1 = nk` and `F_m R_a = F_{m+nkt} R_a`, where t is any integer. Hence,
proved."

The remainders of the Fibonacci numbers on division by any `a` are periodic, with a period `k_1` that is a
multiple of `k`. In modern terms: the Pisano period `π(a)` exists and the rank of apparition divides it
(Lagrange; Lucas; Wall 1960).

**GAP IN THE NOTEBOOK.** "Every time a different remainder occurs, [so] a time must come when [it is] 1" is
the counting argument of Theorem 1 of Volume 1. It needs that `b_1` can be cancelled modulo `a`, i.e. that
`b_1` and `a` have no common factor; the notebook does not say so (see `eq_one_of_sq_eq_self`). It is true:
by Cassini's identity `b_1² R_a = ±1`. That gives more than the notebook claims: `n = 4` always works (and
`n = 2` when `k` is even), so `k_1` is a factor of `4k`.

*Faithfulness: GAP FILLED (from Cassini's identity, the notebook's own line 1653, in place of the counting
argument).* -/
theorem second_half {a : ℤ} {k : ℕ} (hk0 : 1 ≤ k) (hk : a ∣ (F k : ℤ)) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 4 ∧ (F (n * k - 1) : ℤ) ≡ 1 [ZMOD a]
      ∧ ∀ m t : ℤ, Fz (m + n * k * t) ≡ Fz m [ZMOD a] := by
  have hkz : a ∣ Fz (k : ℤ) := by rwa [Fz_natCast]
  refine ⟨4, by norm_num, le_refl 4, ?_, ?_⟩
  · -- F_{4k−1} leaves the remainder of b_1⁴ (the Corr. of Volume 1 §6.6), which is 1
    have hb : (F (k - 1) : ℤ) ≡ Fz ((k : ℤ) - 1) [ZMOD a] := by
      rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, Fz_natCast]
    have h := corollary_powers hk0 hk.modEq_zero_int hb (n := 4) (by norm_num)
    exact h.trans (fourth_power_pred hkz)
  · -- the series repeats after 4k: use the case "b_2 = 1" for the index 2k
    intro m t
    have h2k : a ∣ Fz (2 * (k : ℤ)) := by
      have h := Fz_dvd_Fz_mul (k : ℤ) 2
      rw [mul_comm] at h
      exact dvd_trans hkz h
    have hsq : Fz (2 * (k : ℤ) - 1) ^ 2 ≡ 1 [ZMOD a] := by
      have h := (F_two_k_pred hkz).pow 2
      rw [← pow_mul, show 2 * 2 = 4 from rfl] at h
      exact h.trans (fourth_power_pred hkz)
    have h := period_two_k_of_sq h2k hsq m t
    rwa [show m + 2 * (2 * (k : ℤ)) * t = m + ((4 : ℕ) : ℤ) * k * t by push_cast; ring] at h

/-! ## Proof of the 1st half (lines 1795–1852) -/

/-- **Notebook lines 1799–1800, Case I.** "If a is prime, We already know, `a = F(F_{P±1})`. Hence, proved."

**Gap, as in Volume 1:** the result cited excludes 5 (line 1400: "If P is prime and P ≠ 5"), and
`5 = F(F_5)` only. For 2 it holds (`2 = F(F_3)`).

*Faithfulness: FAITHFUL for a prime other than 5 (Theorem 2 of Volume 1 §6.6, proved again at lines
1400–1421 of this notebook).* -/
theorem case_I {p : ℕ} (hp : p.Prime) (h5 : p ≠ 5) : p ∣ F (p - 1) ∨ p ∣ F (p + 1) := by
  by_cases h2 : p = 2
  · subst h2
    exact Or.inr ⟨1, rfl⟩
  · exact theorem_2 hp h2 h5

/-- The prime 5 is not covered by Case I: `5 = F(F_5)`, and 5 is a factor of neither `F_4 = 3` nor
`F_6 = 8`. -/
theorem case_I_five : ¬ 5 ∣ F (5 - 1) ∧ ¬ 5 ∣ F (5 + 1) ∧ 5 ∣ F 5 := by
  refine ⟨?_, ?_, ⟨1, rfl⟩⟩ <;> rw [F_eq_fib] <;> norm_num

/-- **Notebook lines 1804–1808, Case II (photograph `page46.jpg`).** "If `a = P_1 P_2 P_3 … P_n`, where
`P_1, P_2, P_3` etc. are different prime nos. with no repetitions. Here, `P_1 = F(F_{P_1±1})`,
`P_2 = F(F_{P_2±1})` etc. ∴ `a = F(F_{(P_1±1)(P_2±1)(P_3±1)…(P_n±1)})`. Hence, proved."

Here for any indices `κ(p)` with `p = F(F_{κ(p)})`.

*Faithfulness: FAITHFUL, DETAIL ADDED. Left out in the notebook: `F_k = F(F_{km})` (Volume 1 §6.4), and that
different primes which each divide a number divide it together.* -/
theorem case_II (S : Finset ℕ) (κ : ℕ → ℕ) (hS : ∀ p ∈ S, p.Prime) (hκ : ∀ p ∈ S, p ∣ F (κ p)) :
    (∏ p ∈ S, p) ∣ F (∏ p ∈ S, κ p) := by
  refine Finset.prod_primes_dvd _ (fun p hp => (hS p hp).prime) fun p hp => ?_
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem κ hp
  rw [hc]
  exact dvd_trans (hκ p hp) (F_dvd_F_mul _ c)

/-- **Notebook line 1815, Case III (photograph `page47.jpg`).** "we have
`F_{Pk} = F_k (c^{P−1} − (−1)^k c^{P−3} · ᴾ⁻²C₁ + …)`", with `c = F_{k−1} + F_{k+1}`. The "Ultimate formula"
of line 388; Volume 1 §6.4 (`F_mul_expansion`), where `bracket c e m` is the bracket
`c^{m−1} + e · ᵐ⁻²C₁ c^{m−3} + e² · ᵐ⁻³C₂ c^{m−5} + …` and `e = (−1)^{k−1} = −(−1)^k`.

*Faithfulness: restatement (proved in Volume 1 by the rule of multiples).* -/
theorem ultimate_formula (k : ℤ) (m : ℕ) :
    Fz (k * m) = Fz k * bracket (cLucas k) (minusOnePow (k - 1)) m :=
  F_mul_expansion k m

/-- **Notebook lines 1825–1826 (photograph `page47.jpg`).** "We can prove that m being any no.,
`(2^{m−1} − ᵐ⁻²C₁ 2^{m−3} + … = m)`."

The alternating sum is **equal to** `m`, for every whole number `m`. Volume 1 (§6.6, line 1991) says only that
`m` is a factor of it, and argues that through Chapter 5 for prime `m`; the formalization of Volume 1 proved
the equality and marked it "not in the diary". It is in this notebook, without proof.

*Faithfulness: STATEMENT ONLY. Proved in Volume 1's files by induction (both sides obey
`x_{m+2} = 2x_{m+1} − x_m`).* -/
theorem alternating_sum_eq (m : ℕ) : bracket 2 (-1) m = m := bracket_two_neg_one m

/-- **Notebook lines 1812–1828, Case III, the step (photograph `page47.jpg`).** "Let `P = F(F_k)`, `k = P+1`
or `P−1` … ∵ k is even, `−(−1)^k = −1`; `c = F_{k−1} + F_{k+1}` ⇒ `c R_P = F_{k−1} R_P + F_{k+1} R_P`. If
`k = P−1`, `c R_P = 1 + 1 = 2`, `k = P+1`, `c R_P = −1 − 1 = −2`.
∴ `(F_{Pk}/F_k) R_P = ((±2)^{P−1} − ᴾ⁻²C₁ (±2)^{P−3} + …) R_P = 2^{P−1} − ᴾ⁻²C₁ 2^{P−3} + ᴾ⁻³C₂ 2^{P−5} − …`
(∵ P−1, P−3, … are even) … ∴ `(F_{Pk}/F_k) R_P = P R_P = 0` ∴ `P = F(F_{Pk}/F_k)` ⇒ `P² = F(F_{Pk})`
(∵ `P = F(F_k)`)."

Stated for any even index `K` with `P = F(F_K)` and `F_{K−1} R_P = ±1`, which is what the notebook uses again
for `K = Pk`, `P²k`, … (lines 1829–1843). Volume 1 §6.6 (`lifting`).

*Faithfulness: FAITHFUL, DETAIL ADDED (the proof is Volume 1's, which follows the same lines).* -/
theorem case_III_step {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) {K : ℕ} (hK0 : 1 ≤ K) (hKeven : Even K)
    (hK : (F K : ℤ) ≡ 0 [ZMOD P])
    (hpm : (F (K - 1) : ℤ) ≡ 1 [ZMOD P] ∨ (F (K - 1) : ℤ) ≡ -1 [ZMOD P]) :
    (P : ℤ) * (F K : ℤ) ∣ (F (P * K) : ℤ) :=
  lifting hP hodd hK0 hKeven hK hpm

/-- **Notebook line 1829.** "∵ `F_{k−1} R_P = ±1`, `F_{nk−1} R_P = (±1)ⁿ` as proved earlier." The Corr. of
Volume 1 §6.6 (`corollary_powers`).

*Faithfulness: FAITHFUL, DETAIL ADDED (Volume 1's induction).* -/
theorem powers_of_b {a b : ℤ} {k : ℕ} (hk0 : 1 ≤ k) (hk : (F k : ℤ) ≡ 0 [ZMOD a])
    (hb : (F (k - 1) : ℤ) ≡ b [ZMOD a]) {n : ℕ} (hn : 1 ≤ n) : (F (n * k - 1) : ℤ) ≡ b ^ n [ZMOD a] :=
  corollary_powers hk0 hk hb hn

/-- **Notebook lines 1811–1844, Case III (photograph `page47.jpg`).** "If `a = Pⁿ`, n is any whole no.
P ∈ Prime … `P² = F(F_{Pk})` … ∴ `P³ = F(F_{P²k})`. Let us prove now that if `Pⁿ = F(F_{P^{n−1}k})` then
`P^{n+1} = F(F_{Pⁿk})` … Hence, proved."

For a prime `P` with `P = F(F_{P−1})` or `P = F(F_{P+1})` and `P ≠ 2`. (The prime 5 has no such index.)
Volume 1 §6.6, Theorem 3, Case II (`prime_pow_dvd_pred`, `prime_pow_dvd_succ`).

*Faithfulness: FAITHFUL, DETAIL ADDED (Volume 1's proof: induction on `n` with the step above).* -/
theorem case_III {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) {k : ℕ} (hk : k = P - 1 ∨ k = P + 1)
    (h : P ∣ F k) (n : ℕ) : P ^ (n + 1) ∣ F (P ^ n * k) := by
  rcases hk with rfl | rfl
  · exact prime_pow_dvd_pred hP h n
  · exact prime_pow_dvd_succ hP hodd h n

/-- **Notebook lines 1850–1852, Note (1).** "In Case III, if P = 2, the proof is slightly different.
∵ `c R_2 = ±2 R_2 = 0`, ⇒ `2ⁿ = F(F_{2^{n−1}k})`, the rest proof being similar." With `k = 3`.
Volume 1 §6.6 (`two_pow_dvd`).

*Faithfulness: FAITHFUL (Volume 1's proof: `F_{2K} = c F_K` and `c` is even).* -/
theorem note_1 (n : ℕ) : 2 ^ (n + 1) ∣ F (2 ^ n * 3) := two_pow_dvd n

/-- **Notebook lines 1764–1766 and 1795–1848, the 1st half of the Proposition.** "If a be any no. prime or
non-prime then there must be a no. k such that `a = F(F_k)` … Hence for all numbers, the proposition is
proved." (Case IV, line 1846: "If `a = P_1^{e_1} · P_2^{e_2} … P_n^{e_n}`. The proof is similar to that of
Case II.")

Theorem 3 of Volume 1 §6.6 (`theorem_3`): every `a ≥ 1` divides `F_k` for some `k > 0` (Lucas, 1870s).

*Faithfulness: GAP FILLED, as in Volume 1: Cases I and III do not cover the prime 5 and its powers.* -/
theorem first_half {a : ℕ} (ha : 0 < a) : ∃ k, 0 < k ∧ a ∣ F k := theorem_3 ha

/-! ## Note (2), the Exception and the modified statement (lines 1854–1892; `page48.jpg`) -/

/-- **Notebook lines 1854–1878, Note (2).** "… if `F_{k−1} R_a = b` … We can however prove [that]
`b² R_a = 1` … or `a = F(b² − 1)` … ⇒ `F_{2k−1} R_a = 1`. Hence, proved. ∴ `F_m R_a = F_{m+2k} R_a`, where
`a = F(F_k)`."

True when `k` is even, which is the case for the `k` the notebook builds from the indices `P ± 1` of odd
primes. In general `b² R_a` is the remainder of `(−1)^k` (`sq_pred_modEq`), and the claim fails for odd `k`:
`note_2_false_for_odd_index`.

The notebook's proof: each prime factor `P_i` of `a` divides `b² − 1`, because `F_{k_i−1} R_{P_i} = ±1`;
"but together" `a` divides `b² − 1`. Two steps do not hold as given: for a prime factor that is repeated,
`P_i = F(b² − 1)` does not give `P_i^{e_i} = F(b² − 1)`; and `F_{k_i−1} R_{P_i} = ±1` fails for `P_i = 5`
(`F_4 = 3`), which the notebook then treats as the Exception.

*Faithfulness: CORRECTED (`k` even), GAP FILLED (from Cassini's identity, not the notebook's argument).* -/
theorem note_2 {a k : ℤ} (hk : a ∣ Fz k) (heven : Even k) :
    Fz (k - 1) ^ 2 ≡ 1 [ZMOD a] ∧ Fz (2 * k - 1) ≡ 1 [ZMOD a]
      ∧ ∀ m n : ℤ, Fz (m + 2 * k * n) ≡ Fz m [ZMOD a] := by
  have hb : Fz (k - 1) ^ 2 ≡ 1 [ZMOD a] := by
    have h := sq_pred_modEq hk
    rwa [minusOnePow_even heven] at h
  exact ⟨hb, (F_two_k_pred hk).trans hb, period_two_k_of_sq hk hb⟩

/-- For odd `k` the claim of Note (2) fails: `13 = F(F_7)`, `F_6 = 8`, and `8² = 64` leaves `12`, not `1`,
on division by 13; `F_15 = 610` leaves `12` where `F_1` leaves `1`. -/
theorem note_2_false_for_odd_index :
    13 ∣ F 7 ∧ F 6 ^ 2 % 13 = 12 ∧ F (1 + 2 * 7) % 13 ≠ F 1 % 13 := by
  refine ⟨⟨1, rfl⟩, ?_, ?_⟩ <;> rw [F_eq_fib] <;> norm_num

/-- With an odd index the series changes sign after `2k` and repeats after `4k`:
`F_{m+2k} R_a = −F_m R_a`. (Not in the notebook; it is what happens at the "exceptions".) -/
theorem odd_index_sign {a k : ℤ} (hk : a ∣ Fz k) (hodd : Odd k) (m : ℤ) :
    Fz (m + 2 * k) ≡ -Fz m [ZMOD a] := by
  have h2k : a ∣ Fz (2 * k) := by
    have h := Fz_dvd_Fz_mul k 2
    rw [mul_comm] at h
    exact dvd_trans hk h
  have h := shift h2k m
  have hb : Fz (2 * k - 1) ≡ -1 [ZMOD a] := by
    have h1 := (F_two_k_pred hk).trans (sq_pred_modEq hk)
    rwa [minusOnePow_odd hodd] at h1
  have h3 := h.trans (hb.mul_right (Fz m))
  rwa [show 2 * k + m = m + 2 * k by ring, neg_one_mul] at h3

/-- **Notebook lines 1883–1888 and 1892, the Exception: "(Exception − 5, 10)".** "If `P_1 = 5`, we get
`F_{k−1} R_{P_1} = 3` … `F_{k−1} R_{10} ≠ 1`. But for all other nos. the result is true."

For `a = 5` with `k = 5`, and for `a = 10` with `k = 15` (the indices given by the notebook's rule), the
series does not repeat after `2k`.

*Faithfulness: FAITHFUL (the two numerical facts).* -/
theorem exception_five_ten :
    (5 ∣ F 5 ∧ F (1 + 2 * 5) % 5 ≠ F 1 % 5) ∧ (10 ∣ F 15 ∧ F (1 + 2 * 15) % 10 ≠ F 1 % 10) := by
  refine ⟨⟨⟨1, rfl⟩, ?_⟩, ⟨?_, ?_⟩⟩ <;> rw [F_eq_fib] <;> norm_num

/-- **"But for all other nos. the result is true" (line 1888) is not so.** For `a = 25` the notebook's rule
(the Corr. below) gives `k = 5^{2−1} · 5 = 25`; `25 = F(F_25)`, and `F_51` leaves `24`, not `1`, on division
by 25. The same happens for every `a = 5^f` and `a = 2 · 5^f`: these are the numbers for which the rule
gives an odd `k`. So the list "5, 10" is incomplete (25, 50, 125, 250, …).

*Faithfulness: CORRECTED (a counterexample to "all other nos.").* -/
theorem exception_twenty_five : 25 ∣ F 25 ∧ F (1 + 2 * 25) % 25 ≠ F 1 % 25 := by
  constructor <;> rw [F_eq_fib] <;> norm_num

/-- **Notebook line 1892, "the modified statement of the proposition".** "for 'a' being any no. prime or
non-prime, there exists another no. k such that `a = F(F_k)` and `F_m R_a = F_{m+2nk} R_a` where m and n are
any whole no. or integer. (Exception − 5, 10)."

As a statement that such a `k` **exists**, it is true for every `a ≥ 1`, 5 and 10 included: any even `k`
with `a = F(F_k)` will do (for `a = 5`, `k = 10`; for `a = 10`, `k = 30`). The exceptions are exceptions to
the particular `k` of the notebook's rule, not to the statement.

*Faithfulness: GAP FILLED. The existence of `k` is the 1st half; the period `2k` is from Cassini's identity
(`note_2`), not from the notebook's argument for Note (2).* -/
theorem modified_statement {a : ℕ} (ha : 0 < a) :
    ∃ k : ℕ, 0 < k ∧ a ∣ F k ∧ ∀ m n : ℤ, Fz (m + 2 * n * k) ≡ Fz m [ZMOD a] := by
  obtain ⟨k₀, hk₀, hdvd⟩ := first_half ha
  refine ⟨k₀ * 2, by omega, dvd_trans hdvd (F_dvd_F_mul k₀ 2), fun m n => ?_⟩
  have hk : (a : ℤ) ∣ Fz ((k₀ * 2 : ℕ) : ℤ) := by
    rw [Fz_natCast]
    exact_mod_cast dvd_trans hdvd (F_dvd_F_mul k₀ 2)
  have h := (note_2 hk ⟨(k₀ : ℤ), by push_cast; ring⟩).2.2 m n
  rwa [show m + 2 * ((k₀ * 2 : ℕ) : ℤ) * n = m + 2 * n * ((k₀ * 2 : ℕ) : ℤ) by ring] at h

/-- The modified statement for the two "exceptions", with an even index: `k = 10` for 5 and `k = 30` for
10. -/
theorem modified_statement_five_ten :
    (5 ∣ F 10 ∧ ∀ m n : ℤ, Fz (m + 2 * n * 10) ≡ Fz m [ZMOD 5])
      ∧ (10 ∣ F 30 ∧ ∀ m n : ℤ, Fz (m + 2 * n * 30) ≡ Fz m [ZMOD 10]) := by
  have h5 : (5 : ℕ) ∣ F 10 := by rw [F_eq_fib]; norm_num
  have h10 : (10 : ℕ) ∣ F 30 := by rw [F_eq_fib]; norm_num
  refine ⟨⟨h5, fun m n => ?_⟩, ⟨h10, fun m n => ?_⟩⟩
  · have hk : (5 : ℤ) ∣ Fz 10 := by
      rw [show (10 : ℤ) = ((10 : ℕ) : ℤ) by norm_num, Fz_natCast]
      exact_mod_cast h5
    have h := (note_2 hk ⟨5, by norm_num⟩).2.2 m n
    rwa [show m + 2 * (10 : ℤ) * n = m + 2 * n * 10 by ring] at h
  · have hk : (10 : ℤ) ∣ Fz 30 := by
      rw [show (30 : ℤ) = ((30 : ℕ) : ℤ) by norm_num, Fz_natCast]
      exact_mod_cast h10
    have h := (note_2 hk ⟨15, by norm_num⟩).2.2 m n
    rwa [show m + 2 * (30 : ℤ) * n = m + 2 * n * 30 by ring] at h

/-! ## The Corrs. (lines 1894–1900; `page48.jpg`) -/

/-- A step **not in the notebook**: `F_{nj}` and `F_{nj+1}` modulo `F_n²`. For `j = i + 1`:
`F_{n(i+1)} = (i+1) F_n F_{n+1}^i + F_n² t` and `F_{n(i+1)+1} = F_{n+1}^{i+1} + F_n² u` for some integers
`t`, `u`. By induction on `i`, with the addition formula (the "important theorem" of line 1610). -/
theorem F_mul_mod_sq (n : ℤ) (i : ℕ) :
    (∃ t : ℤ, Fz (n * ((i : ℤ) + 1)) = ((i : ℤ) + 1) * Fz n * Fz (n + 1) ^ i + Fz n ^ 2 * t)
      ∧ ∃ u : ℤ, Fz (n * ((i : ℤ) + 1) + 1) = Fz (n + 1) ^ (i + 1) + Fz n ^ 2 * u := by
  induction i with
  | zero => exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  | succ i ih =>
    obtain ⟨⟨t, ht⟩, ⟨u, hu⟩⟩ := ih
    have e1 := F_add_expansion (n * ((i : ℤ) + 1)) n
    have e2 := F_add_expansion (n * ((i : ℤ) + 1) + 1) n
    have e3 : Fz (n * ((i : ℤ) + 1) - 1) = Fz (n * ((i : ℤ) + 1) + 1) - Fz (n * ((i : ℤ) + 1)) :=
      Fz_sub_one _
    rw [show n * ((i : ℤ) + 1) + 1 - 1 = n * ((i : ℤ) + 1) by ring] at e2
    push_cast
    refine ⟨⟨t * Fz (n + 1) + Fz n * u - ((i : ℤ) + 1) * Fz (n + 1) ^ i - Fz n * t, ?_⟩,
      ⟨u * Fz (n + 1) + ((i : ℤ) + 1) * Fz (n + 1) ^ i + Fz n * t, ?_⟩⟩
    · rw [show n * ((i : ℤ) + 1 + 1) = n * ((i : ℤ) + 1) + n by ring]
      linear_combination e1 + Fz n * e3 + (Fz (n + 1) - Fz n) * ht + Fz n * hu
    · rw [show n * ((i : ℤ) + 1 + 1) + 1 = n * ((i : ℤ) + 1) + 1 + n by ring]
      linear_combination e2 + Fz (n + 1) * hu + Fz n * ht

/-- The step from `P` to `P²` for **every** prime and every index: if `p = F(F_n)` then
`p · F_n = F(F_{pn})`. The notebook's Case III does this for an odd prime with `n` a multiple of `p ± 1`
(through the "Ultimate formula"), and Note (1) for `p = 2`; the prime 5 is covered by neither. This proof
is a different one (from `F_mul_mod_sq`) and is **not in the notebook**. Known as the law of repetition
(Lucas). -/
theorem prime_mul_dvd {p n : ℕ} (hp : p.Prime) (h : p ∣ F n) : p * F n ∣ F (p * n) := by
  obtain ⟨i, rfl⟩ : ∃ i, p = i + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  obtain ⟨⟨t, ht⟩, -⟩ := F_mul_mod_sq (n : ℤ) i
  have hz : ((i + 1 : ℕ) : ℤ) * (F n : ℤ) ∣ (F ((i + 1) * n) : ℤ) := by
    have e : (F ((i + 1) * n) : ℤ)
        = (F n : ℤ) * (((i : ℤ) + 1) * Fz ((n : ℤ) + 1) ^ i + (F n : ℤ) * t) := by
      rw [← Fz_natCast, show (((i + 1) * n : ℕ) : ℤ) = (n : ℤ) * ((i : ℤ) + 1) by push_cast; ring, ht,
        Fz_natCast]
      ring
    rw [e, mul_comm]
    apply mul_dvd_mul_left
    apply dvd_add
    · exact ⟨Fz ((n : ℤ) + 1) ^ i, by push_cast; ring⟩
    · exact Dvd.dvd.mul_right (by exact_mod_cast h) t
  exact_mod_cast hz

/-- If `p = F(F_n)` then `p^{e+1} = F(F_{p^e n})`, for every prime `p`. (Case III of the notebook, without
its restrictions; by induction on `e` with the step above.) -/
theorem prime_pow_dvd_general {p n : ℕ} (hp : p.Prime) (h : p ∣ F n) (e : ℕ) :
    p ^ (e + 1) ∣ F (p ^ e * n) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    have hp1 : p ∣ F (p ^ e * n) := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero e)) ih
    have h2 := prime_mul_dvd hp hp1
    rw [show p ^ (e + 1) * n = p * (p ^ e * n) by ring, show p ^ (e + 1 + 1) = p * p ^ (e + 1) by ring]
    exact dvd_trans (mul_dvd_mul_left p ih) h2

/-- **Notebook lines 1894–1897, Corr.** "If `a = p_1^{e_1} p_2^{e_2} … p_m^{e_m}`, `(p_1, p_2 … p_m)` ∈ Prime
and different then `k = p_1^{e_1−1} p_2^{e_2−1} … p_m^{e_m−1} · LCM(k_1, k_2 … k_m)` … where
`p_r = F(F_{k_r})`."

That is: `a = F(F_k)` for this `k`. Here for any indices `κ(p)` with `p = F(F_{κ(p)})`. The least common
multiple makes this sharper than the product of Volume 1 §6.6 (Case III there).

*Faithfulness: GAP FILLED. The notebook gives it as a corollary of Cases III and IV. Those do not cover a
prime factor 5, nor indices other than `p ± 1`; the step for a prime power is proved here by another
argument (`prime_pow_dvd_general`), not the notebook's.* -/
theorem corr_lcm {a : ℕ} (ha : 0 < a) (κ : ℕ → ℕ) (hκ : ∀ p ∈ a.primeFactors, p ∣ F (κ p)) :
    a ∣ F ((∏ p ∈ a.primeFactors, p ^ (a.factorization p - 1)) * a.primeFactors.lcm κ) := by
  set K := (∏ p ∈ a.primeFactors, p ^ (a.factorization p - 1)) * a.primeFactors.lcm κ with hK
  by_cases h0 : F K = 0
  · rw [h0]
    exact dvd_zero a
  · rw [← Nat.factorization_prime_le_iff_dvd ha.ne' h0]
    intro p hp
    by_cases hpa : p ∣ a
    · have hmem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, ha.ne'⟩
      have hv := hp.factorization_pos_of_dvd ha.ne' hpa
      rw [← hp.pow_dvd_iff_le_factorization h0]
      -- p^e divides F_{p^{e−1} κ(p)}, and p^{e−1} κ(p) is a factor of K
      have h1 := prime_pow_dvd_general hp (hκ p hmem) (a.factorization p - 1)
      rw [Nat.sub_add_cancel hv] at h1
      refine dvd_trans h1 ?_
      have hdiv : p ^ (a.factorization p - 1) * κ p ∣ K :=
        mul_dvd_mul (Finset.dvd_prod_of_mem (fun q => q ^ (a.factorization q - 1)) hmem)
          (Finset.dvd_lcm hmem)
      obtain ⟨c, hc⟩ := hdiv
      rw [hc]
      exact F_dvd_F_mul _ c
    · rw [Nat.factorization_eq_zero_of_not_dvd hpa]
      exact Nat.zero_le _

/-- **Notebook line 1896.** "`= a · LCM(k_1, k_2 … k_m) / (p_1 p_2 … p_m)`": the product of the
`p_r^{e_r−1}` is `a` divided by the product of its different prime factors.

*Faithfulness: FAITHFUL, DETAIL ADDED.* -/
theorem prod_pow_pred_eq {a : ℕ} (ha : 0 < a) :
    ∏ p ∈ a.primeFactors, p ^ (a.factorization p - 1) = a / ∏ p ∈ a.primeFactors, p := by
  have h1 : (∏ p ∈ a.primeFactors, p ^ (a.factorization p - 1)) * (∏ p ∈ a.primeFactors, p) = a := by
    rw [← Finset.prod_mul_distrib]
    have h2 : ∀ p ∈ a.primeFactors, p ^ (a.factorization p - 1) * p = p ^ a.factorization p := by
      intro p hp
      have hv := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd ha.ne'
        (Nat.dvd_of_mem_primeFactors hp)
      rw [← pow_succ, Nat.sub_add_cancel hv]
    rw [Finset.prod_congr rfl h2]
    exact Nat.prod_factorization_pow_eq_self ha.ne'
  have hpos : 0 < ∏ p ∈ a.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact (Nat.div_eq_of_eq_mul_left hpos h1.symm).symm

/-- **Notebook lines 1898–1900, Corr (2).** "`C_a = a (P_1−1)(P_2−1)…(P_m−1) / (P_1 P_2 … P_m)`. Hence if
`k_1 = P_1−1`, `k_2 = P_2−1` and so on, then `k = F(C_a)`": if every prime factor `p` of `a` has
`p = F(F_{p−1})`, the index `k` is a factor of the coprime tendency `C_a` (Euler's totient), and so
`a = F(F_{C_a})`. The Note at the end of Volume 1 §6.6 (`dvd_F_totient`).

*Faithfulness: FAITHFUL, DETAIL ADDED (Volume 1's proof; the conclusion `a = F(F_{C_a})` is what is
formalized).* -/
theorem corr_2 {a : ℕ} (h : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ F (p - 1)) : a ∣ F (Nat.totient a) :=
  dvd_F_totient h

end Rediscovery.V2.FibDivisors
