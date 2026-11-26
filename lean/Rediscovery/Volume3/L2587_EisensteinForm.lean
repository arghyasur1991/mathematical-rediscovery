import Mathlib
import Rediscovery.Volume3.L2461_QuotientSumTheorem

/-!
# Volume 3, lines 2888–2949 and the end of the left-hand page of `page65.jpg`: `q^((P−1)/2) R_P` through sums of quotients and of remainders

Notebook: `diary/volume_3/advanced_mathematics.md` lines 2888–2949.

## What the passage does

`q^((P−1)/2)` leaves remainder `1` or `P − 1` on division by an odd prime `P` (Euler's criterion); which of
the two is the Legendre symbol `(q/P)`. Chapter 1 of this volume reached, for odd `q < P`,

  `q^((P−1)/2) R_P = (−1)^{(q−1)(P+q)/4 + S₁}`, `S₁ = ᴾQ_q + ²ᴾQ_q + … + ^{P(q−1)/2}Q_q` … (4)   (line 1910)

(formalized in other files: `L0001_QuadraticCharacter.lean` for formula (1), from the notebook's own
derivation; `L1437_QuadraticCharacterContd.lean` for the step from (1) to (4)). This passage does four
things with it.

1. With "A very important theorem" for `k = (P−1)/2`,
   `Σ_{i=1}^{(q−1)/2} ᴾⁱQ_q + Σ_{i=1}^{(P−1)/2} ᑫⁱQ_P = (P−1)(q−1)/4`, formula (4) becomes
   **`q^((P−1)/2) R_P = (−1)^{Σ_{i=1}^{(P−1)/2} ᑫⁱQ_P}`** for odd `q`: this is **Eisenstein's lemma** (1844).
2. (lines 2891–2908) "To prove: `q^((P−1)/2) R_P = (−1)^{(P²−1)/8 + Σ_{i=1}^{(P−1)/2} ᑫⁱR_P}` for all
   `0 < q < P`": Case I, `q` odd, from item 1; Case II, `q` even, from Case I for `P − q`. This is **Gauss's
   lemma** (1808) in the form "the sum of the remainders of `q, 2q, …, ((P−1)/2)q` decides", valid for even
   `q` too.
3. (lines 2918–2924) two more forms of the exponent, the last one through `Σ_{i=1}^{n} ᴾⁱQ_q` with `n = ᑫQ₂`.
4. (lines 2926–2943) "To prove: if `2^((P−1)/2) R_P = −1`, `²N_P = P − 1`": **crossed out on the page**. It is
   false (`claim_false`: `P = 43`). And (lines 2944–2949) a congruence for the binomial coefficient
   `^{(P−1)/2}C_n`.

**How formula (4) is treated here.** As in `L1437_QuadraticCharacterContd.lean`, the results that the
notebook derives from (4) are proved from (4) **as a hypothesis**, following the page
(`eisenstein_of_formula_4`, `remainder_form_of_formula_4`); and they are also proved outright, with
Eisenstein's lemma taken from the library (`eisenstein_library`, `remainder_form`), so that the later
results do not depend on the hypothesis.

**Not in the notebook:** `reciprocity_form` shows what item 2 adds to (4): applied to the modulus `q`, it
identifies `(−1)^{S₁}` with `P^((q−1)/2) R_q`, and (4) is then the law of quadratic reciprocity in its usual
form. The notebook does not draw this conclusion in these lines.

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `ᵃR_b`, `ᵃQ_b` | remainder and quotient of `a` on division by `b` | `a % b`, `a / b` |
| `q^((P−1)/2) R_P = ±1` | the remainder, taken as `+1` or `−1` | an equation in `ZMod P`: `(q : ZMod P) ^ ((P − 1) / 2) = (−1) ^ E` |
| `(−1)^E` with `E` "as a power of (−1)", `⟨E⟩` | only the parity of `E` matters | `neg_one_pow_congr` |
| `Σ` ("we'll write Σ_{i=1}^{(P−1)/2} as Σ only") | | `∑ i ∈ Icc 1 ((P − 1) / 2), …` |
| `ᵐN_P` | the n-function (Volume 1): the least `d > 0` with `mᵈ` leaving remainder 1 | `orderOf (m : ZMod P)` |
| `ᴾ⁻¹E₂` | the exponent of 2 in `P − 1` | stated through "`(P−1)/ᵐN_P` is odd" |
| `△_P(E)` | `E` up to multiples of `P`, fractions allowed | an equation in `ZMod P` |
| `⌊n` | factorial | `n.factorial` |
| `ⁿC_r` | binomial coefficient | `n.choose r` |
-/

namespace Rediscovery.V3.Eisenstein2587

open Finset
open Rediscovery.V3.QuotSum2461

/-- Powers of `−1` with exponents of the same parity are equal: what the notebook means by treating an
exponent "as a power of (−1)". -/
theorem neg_one_pow_congr {R : Type*} [Ring R] {m n : ℕ} (h : m % 2 = n % 2) :
    (-1 : R) ^ m = (-1) ^ n := by
  rw [neg_one_pow_eq_pow_mod_two (R := R) m, neg_one_pow_eq_pow_mod_two (R := R) n, h]

/-- **Notebook lines 2891–2898.** "(P²−1)/8" is `1 + 2 + … + (P−1)/2` ("q Σ i"). -/
theorem sq_sub_one_div_eight {P h : ℕ} (hP : P = 2 * h + 1) : (P ^ 2 - 1) / 8 = ∑ i ∈ Icc 1 h, i := by
  have h2 := two_mul_sum_Icc h
  apply Nat.div_eq_of_eq_mul_left (by norm_num)
  have e : P ^ 2 = 4 * (h * (h + 1)) + 1 := by rw [hP]; ring
  rw [e, ← h2]
  omega

/-- An odd prime is `2h + 1` with `h = (P−1)/2`. -/
theorem odd_prime_form {P : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) : P = 2 * ((P - 1) / 2) + 1 := by
  have := hP.eq_two_or_odd
  omega

theorem coprime_of_lt {P q : ℕ} (hP : P.Prime) (hq0 : 0 < q) (hqP : q < P) : Nat.Coprime q P :=
  ((Nat.Prime.coprime_iff_not_dvd hP).mpr fun h => absurd (Nat.le_of_dvd hq0 h) (by omega)).symm

/-! ## The left-hand page of `page65.jpg`: the boxed formula with `r`, and Eisenstein's lemma -/

/-- From formula (1) in the form of line 1882 ("S = r₁ + r₂ + … + r_{(q−1)/2}", the remainders of `P, 2P, …`
on division by `q`), with `r = ᴾR_q`: the sum of those remainders has the parity of `r(q²−1)/8 + Σ ʳⁱQ_q`.

Here `x` stands for `q^((P−1)/2) R_P`, and formula (1) is the hypothesis `h1`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the page gives the result only; the step is `qS₁ + S₂ = r(q²−1)/8`,
line 1715 of the notebook).* -/
theorem boxed_with_r {P q : ℕ} (hq : q % 2 = 1) {R : Type*} [Ring R] {x : R}
    (h1 : x = (-1) ^ ((q - 1) * (2 * P + q - 1) / 8 + ∑ i ∈ Icc 1 ((q - 1) / 2), P * i % q)) :
    x = (-1) ^ ((q - 1) * (2 * P + q - 1) / 8 + P % q * ((q ^ 2 - 1) / 8)
      + ∑ i ∈ Icc 1 ((q - 1) / 2), P % q * i / q) := by
  rw [h1]
  apply neg_one_pow_congr
  obtain ⟨c, hc⟩ : ∃ c, q = 2 * c + 1 := ⟨q / 2, by omega⟩
  have hc2 : (q - 1) / 2 = c := by omega
  rw [hc2, sq_sub_one_div_eight hc]
  have e := sum_quot_rem (P % q) q c
  have e2 : ∑ i ∈ Icc 1 c, P * i % q = ∑ i ∈ Icc 1 c, P % q * i % q :=
    sum_congr rfl fun i _ => by rw [Nat.mod_mul_mod]
  rw [e2]
  generalize ∑ i ∈ Icc 1 c, P % q * i / q = SQ at *
  generalize ∑ i ∈ Icc 1 c, P % q * i % q = SR at *
  generalize P % q * ∑ i ∈ Icc 1 c, i = rT at *
  have e3 : q * SQ = 2 * (c * SQ) + SQ := by rw [hc]; ring
  omega

/-- `n = ᑫ⁽⁽ᴾ⁺¹⁾ᐟ²⁾Q_P = ᑫQ₂`. **Notebook line 2922 and the note at the head of `page66.jpg`:** "where n =
^{q((P+1)/2)}Q_P" and "n = (q−1)/2, if q is odd; = q/2, if q is even; = ᑫQ₂". -/
theorem n_eq {P q h : ℕ} (hP : P = 2 * h + 1) (hq : q < P) : q * (h + 1) / P = q / 2 := by
  obtain ⟨c, hc | hc⟩ : ∃ c, q = 2 * c ∨ q = 2 * c + 1 := ⟨q / 2, by omega⟩
  · rw [hc, show 2 * c / 2 = c by omega]
    apply Nat.div_eq_of_lt_le
    · have e : 2 * c * (h + 1) = c * P + c := by rw [hP]; ring
      omega
    · have e : 2 * c * (h + 1) = c * P + c := by rw [hP]; ring
      have e2 : (c + 1) * P = c * P + P := by ring
      omega
  · rw [hc, show (2 * c + 1) / 2 = c by omega]
    apply Nat.div_eq_of_lt_le
    · have e : (2 * c + 1) * (h + 1) = c * P + c + h + 1 := by rw [hP]; ring
      omega
    · have e : (2 * c + 1) * (h + 1) = c * P + c + h + 1 := by rw [hP]; ring
      have e2 : (c + 1) * P = c * P + P := by ring
      omega

/-- The "very important theorem" for `a = q`, `b = P`, `k = (P−1)/2`, `n = ᑫ⁽ᵏ⁺¹⁾Q_P = ᑫQ₂`; for every
`0 < q < P`.

Classical: the lattice-point count of Eisenstein's proof (and of Gauss's third proof) of quadratic
reciprocity.

*Faithfulness: FAITHFUL.* -/
theorem lattice_instance {P q : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (hq0 : 0 < q) (hqP : q < P) :
    ∑ i ∈ Icc 1 ((P - 1) / 2), q * i / P + ∑ i ∈ Icc 1 (q / 2), P * i / q
      = (P - 1) / 2 * (q / 2) := by
  have hform := odd_prime_form hP hP2
  have h := notebook_form (a := q) (b := P) (k := (P - 1) / 2) hq0 (coprime_of_lt hP hq0 hqP)
    (by have := hP.two_le; omega)
  rwa [n_eq hform hqP] at h

/-- The same for odd `q`, in the page's form `(P−1)(q−1)/4`. -/
theorem lattice_instance_odd {P q : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (hq : q % 2 = 1) (hqP : q < P) :
    ∑ i ∈ Icc 1 ((q - 1) / 2), P * i / q + ∑ i ∈ Icc 1 ((P - 1) / 2), q * i / P
      = (P - 1) * (q - 1) / 4 := by
  have h := lattice_instance hP hP2 (by omega) hqP
  have hform := odd_prime_form hP hP2
  rw [show (q - 1) / 2 = q / 2 by omega, add_comm, h]
  symm
  apply Nat.div_eq_of_eq_mul_left (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c, q = 2 * c + 1 := ⟨q / 2, by omega⟩
  have e1 : q / 2 = c := by omega
  have e2 : q - 1 = 2 * c := by omega
  have e3 : P - 1 = 2 * ((P - 1) / 2) := by omega
  rw [e1, e2, e3, show 2 * ((P - 1) / 2) / 2 = (P - 1) / 2 by omega]
  ring

/-- **The left-hand page of `page65.jpg` and lines 2888–2890: "Now, q^((P−1)/2) R_P = (−1)^{(q−1)(P+q)/4 +
Σ_{i=1}^{(q−1)/2} ᴾⁱQ_q} = (−1)^{(q−1)(P+q)/4 + Σ_{i=1}^{(P−1)/2} ᑫⁱQ_P − (q−1)(P−1)/4} = (−1)^{(q−1)(q+1)/4 +
S} where S = Σ_{i=1}^{(P−1)/2} ᑫⁱQ_P. ∵ (q²−1)/4 is always even, ∴ q^((P−1)/2) R_P = (−1)^{Σ_{i=1}^{(P−1)/2}
(ᑫⁱQ_P)}".**

Classical: **Eisenstein's lemma** (1844), for odd `q < P`.

Here `x` stands for `q^((P−1)/2) R_P`, and formula (4) of line 1910 is the hypothesis `h4`.

*Faithfulness: FAITHFUL. The page's three steps: formula (4); the sum of the two quotient sums is
`(P−1)(q−1)/4` (`lattice_instance_odd`); `(q²−1)/4` is even.* -/
theorem eisenstein_of_formula_4 {P q : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (hq : q % 2 = 1) (hqP : q < P)
    {R : Type*} [Ring R] {x : R}
    (h4 : x = (-1) ^ ((q - 1) * (P + q) / 4 + ∑ i ∈ Icc 1 ((q - 1) / 2), P * i / q)) :
    x = (-1) ^ ∑ i ∈ Icc 1 ((P - 1) / 2), q * i / P := by
  rw [h4]
  apply neg_one_pow_congr
  have hlat := lattice_instance_odd hP hP2 hq hqP
  have hform := odd_prime_form hP hP2
  obtain ⟨c, hc⟩ : ∃ c, q = 2 * c + 1 := ⟨q / 2, by omega⟩
  generalize (P - 1) / 2 = h at *
  -- (q−1)(P+q)/4 = c(h + c + 1) and (P−1)(q−1)/4 = hc
  have e4 : (q - 1) * (P + q) / 4 = c * h + c * (c + 1) := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [hc, hform, show 2 * c + 1 - 1 = 2 * c by omega]
    ring
  have e5 : (P - 1) * (q - 1) / 4 = c * h := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [hc, hform, show 2 * c + 1 - 1 = 2 * c by omega, show 2 * h + 1 - 1 = 2 * h by omega]
    ring
  -- "(q²−1)/4 is always even"
  obtain ⟨d, hd⟩ := Nat.even_mul_succ_self c
  rw [e4]
  rw [e5] at hlat
  generalize ∑ i ∈ Icc 1 ((q - 1) / 2), P * i / q = S' at *
  generalize ∑ i ∈ Icc 1 h, q * i / P = S at *
  omega

/-- **Eisenstein's lemma from the library**, in the notebook's form: for an odd prime `P` and odd
`0 < q < P`, `q^((P−1)/2) R_P = (−1)^{Σ_{i=1}^{(P−1)/2} ᑫⁱQ_P}`. Not the notebook's derivation; it shows that the
result of `eisenstein_of_formula_4` is true, without the hypothesis. -/
theorem eisenstein_library {P q : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (hq : q % 2 = 1) (hqP : q < P) :
    (q : ZMod P) ^ ((P - 1) / 2) = (-1) ^ ∑ i ∈ Icc 1 ((P - 1) / 2), q * i / P := by
  have : Fact P.Prime := ⟨hP⟩
  have hform := odd_prime_form hP hP2
  have hne : (q : ZMod P) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  have h := ZMod.eisenstein_lemma hP2 hq hne
  have hpow := legendreSym.eq_pow P (q : ℤ)
  rw [h] at hpow
  have e1 : ∑ x ∈ Ico 1 (P / 2).succ, x * q / P = ∑ i ∈ Icc 1 ((P - 1) / 2), q * i / P := by
    rw [show (P - 1) / 2 = P / 2 by omega]
    refine sum_congr ?_ fun x _ => by rw [mul_comm]
    ext x
    simp only [mem_Ico, mem_Icc, Nat.lt_succ_iff]
  rw [e1, show P / 2 = (P - 1) / 2 by omega] at hpow
  push_cast at hpow
  exact hpow.symm

/-! ## "To prove": the form with remainders, for all `0 < q < P` (lines 2891–2908; page 65, right) -/

/-- **Notebook lines 2894–2898, Case I.** "If q is odd, LHS = q^((P−1)/2) R_P = (−1)^{Σ ᑫⁱQ_P} = (−1)^{P·Σ
ᑫⁱQ_P} = (−1)^{q Σ i + Σ ᑫⁱR_P} = (−1)^{(P²−1)/8 + Σ ᑫⁱR_P} = RHS": the two exponents have the same parity,
for odd `P` and odd `q`.

*Faithfulness: FAITHFUL.* -/
theorem case_I_parity {P q h : ℕ} (hP : P = 2 * h + 1) (hq : q % 2 = 1) :
    ((P ^ 2 - 1) / 8 + ∑ i ∈ Icc 1 h, q * i % P) % 2 = (∑ i ∈ Icc 1 h, q * i / P) % 2 := by
  have e := sum_quot_rem q P h
  rw [sq_sub_one_div_eight hP]
  obtain ⟨c, hc⟩ : ∃ c, q = 2 * c + 1 := ⟨q / 2, by omega⟩
  generalize ∑ i ∈ Icc 1 h, q * i / P = SQ at *
  generalize ∑ i ∈ Icc 1 h, q * i % P = SR at *
  generalize ∑ i ∈ Icc 1 h, i = T at *
  have e1 : P * SQ = 2 * (h * SQ) + SQ := by rw [hP]; ring
  have e2 : q * T = 2 * (c * T) + T := by rw [hc]; ring
  omega

/-- Case I as a statement about `x = q^((P−1)/2) R_P`. -/
theorem case_I {P q : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (hq : q % 2 = 1) {R : Type*} [Ring R] {x : R}
    (hE : x = (-1) ^ ∑ i ∈ Icc 1 ((P - 1) / 2), q * i / P) :
    x = (-1) ^ ((P ^ 2 - 1) / 8 + ∑ i ∈ Icc 1 ((P - 1) / 2), q * i % P) := by
  rw [hE]
  exact neg_one_pow_congr (case_I_parity (odd_prime_form hP hP2) hq).symm

/-- **Notebook lines 2902–2904.** The remainders of `(P − q)i` and of `qi` add up to `P`. -/
theorem compl_rem {P q i : ℕ} (hP : P.Prime) (hq0 : 0 < q) (hqP : q < P) (hi0 : 0 < i) (hiP : i < P) :
    (P - q) * i % P + q * i % P = P := by
  have hnd : ∀ t, 0 < t → t < P → ¬ P ∣ t * i := by
    intro t ht0 htP hd
    rcases (hP.dvd_mul).mp hd with h | h
    · exact absurd (Nat.le_of_dvd ht0 h) (by omega)
    · exact absurd (Nat.le_of_dvd hi0 h) (by omega)
  have h1 : 0 < (P - q) * i % P :=
    Nat.pos_of_ne_zero fun h0 => hnd (P - q) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h0)
  have h2 : 0 < q * i % P :=
    Nat.pos_of_ne_zero fun h0 => hnd q hq0 hqP (Nat.dvd_of_mod_eq_zero h0)
  have h3 : (P - q) * i % P < P := Nat.mod_lt _ hP.pos
  have h4 : q * i % P < P := Nat.mod_lt _ hP.pos
  have h5 : ((P - q) * i % P + q * i % P) % P = 0 := by
    rw [← Nat.add_mod, ← Nat.add_mul, Nat.sub_add_cancel hqP.le, Nat.mul_mod_right]
  exact Nat.eq_of_dvd_of_lt_two_mul (by omega) (Nat.dvd_of_mod_eq_zero h5) (by omega)

/-- **Notebook lines 2900–2907, Case II.** "If q is even, we've P − q is odd. Also, LHS = q^((P−1)/2) R_P =
(P−q)^((P−1)/2) R_P·(−1)^((P−1)/2) = (−1)^{(P−1)/2 + (P²−1)/8 + Σ ⁽ᴾ⁻ᑫ⁾ⁱR_P} = (−1)^{P(P−1)/2 + (P²−1)/8 +
PΣ(1) + Σ ᑫⁱR_P} = (−1)^{(P²−1)/8 + Σ ᑫⁱR_P} = RHS."

From the result for `P − q` to the result for `q`; the parity of `q` is not used.

*Faithfulness: FAITHFUL.* -/
theorem case_II {P q : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (hq0 : 0 < q) (hqP : q < P)
    (hc : ((P - q : ℕ) : ZMod P) ^ ((P - 1) / 2)
      = (-1) ^ ((P ^ 2 - 1) / 8 + ∑ i ∈ Icc 1 ((P - 1) / 2), (P - q) * i % P)) :
    (q : ZMod P) ^ ((P - 1) / 2)
      = (-1) ^ ((P ^ 2 - 1) / 8 + ∑ i ∈ Icc 1 ((P - 1) / 2), q * i % P) := by
  have hform := odd_prime_form hP hP2
  -- q = −(P − q) modulo P
  have hneg : (q : ZMod P) = -((P - q : ℕ) : ZMod P) := by
    rw [Nat.cast_sub hqP.le, ZMod.natCast_self]
    ring
  -- the two sums of remainders add up to P·(P−1)/2
  have hsum : ∑ i ∈ Icc 1 ((P - 1) / 2), (P - q) * i % P + ∑ i ∈ Icc 1 ((P - 1) / 2), q * i % P
      = P * ((P - 1) / 2) := by
    rw [← sum_add_distrib, sum_congr rfl fun i hi => compl_rem hP hq0 hqP
      (by have := mem_Icc.mp hi; omega) (by have := mem_Icc.mp hi; omega), sum_const, Nat.card_Icc,
      smul_eq_mul, Nat.add_sub_cancel, mul_comm]
  rw [hneg, neg_pow, hc, ← pow_add]
  apply neg_one_pow_congr
  generalize (P - 1) / 2 = h at *
  generalize (P ^ 2 - 1) / 8 = T at *
  generalize ∑ i ∈ Icc 1 h, (P - q) * i % P = SR' at *
  generalize ∑ i ∈ Icc 1 h, q * i % P = SR at *
  have e : P * h = 2 * (h * h) + h := by rw [hform]; ring
  omega

/-- **Notebook lines 2891 and 2908, "To prove: q^((P−1)/2) R_P = (−1)^{(P²−1)/8 + Σ_{i=1}^{(P−1)/2} (ᑫⁱR_P)} for all
0 < q < P … Hence proved for all q ∈ [1, P−1]", from formula (4).**

Classical: **Gauss's lemma** (1808), in the form "the parity of the sum of the least positive remainders
of `q, 2q, …, ((P−1)/2)q`", together with `(2/P) = (−1)^{(P²−1)/8}`; it holds for even `q` as well as odd.

The hypothesis `H4` is formula (4) of line 1910, for every odd number below `P` (the notebook says, line
284, that it "is true also when q is odd but composite"; for `q' = 1` it reads `1 = 1`).

*Faithfulness: FAITHFUL. The page's proof: Case I through Eisenstein's lemma (`eisenstein_of_formula_4`,
`case_I`), Case II through `P − q` (`case_II`).* -/
theorem remainder_form_of_formula_4 {P : ℕ} (hP : P.Prime) (hP2 : P ≠ 2)
    (H4 : ∀ q' : ℕ, q' % 2 = 1 → q' < P → (q' : ZMod P) ^ ((P - 1) / 2)
      = (-1) ^ ((q' - 1) * (P + q') / 4 + ∑ i ∈ Icc 1 ((q' - 1) / 2), P * i / q'))
    {q : ℕ} (hq0 : 0 < q) (hqP : q < P) :
    (q : ZMod P) ^ ((P - 1) / 2)
      = (-1) ^ ((P ^ 2 - 1) / 8 + ∑ i ∈ Icc 1 ((P - 1) / 2), q * i % P) := by
  have hodd : ∀ q' : ℕ, q' % 2 = 1 → q' < P → (q' : ZMod P) ^ ((P - 1) / 2)
      = (-1) ^ ((P ^ 2 - 1) / 8 + ∑ i ∈ Icc 1 ((P - 1) / 2), q' * i % P) := fun q' h1 h2 =>
    case_I hP hP2 h1 (eisenstein_of_formula_4 hP hP2 h1 h2 (H4 q' h1 h2))
  have hform := odd_prime_form hP hP2
  rcases Nat.mod_two_eq_zero_or_one q with he | ho
  · exact case_II hP hP2 hq0 hqP (hodd (P - q) (by omega) (by omega))
  · exact hodd q ho hqP

/-- **The same theorem without the hypothesis** (Eisenstein's lemma from the library in place of formula
(4)); Cases I and II are the page's. Used below. -/
theorem remainder_form {P q : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (hq0 : 0 < q) (hqP : q < P) :
    (q : ZMod P) ^ ((P - 1) / 2)
      = (-1) ^ ((P ^ 2 - 1) / 8 + ∑ i ∈ Icc 1 ((P - 1) / 2), q * i % P) := by
  have hodd : ∀ q' : ℕ, q' % 2 = 1 → q' < P → (q' : ZMod P) ^ ((P - 1) / 2)
      = (-1) ^ ((P ^ 2 - 1) / 8 + ∑ i ∈ Icc 1 ((P - 1) / 2), q' * i % P) := fun q' h1 h2 =>
    case_I hP hP2 h1 (eisenstein_library hP hP2 h1 h2)
  have hform := odd_prime_form hP hP2
  rcases Nat.mod_two_eq_zero_or_one q with he | ho
  · exact case_II hP hP2 hq0 hqP (hodd (P - q) (by omega) (by omega))
  · exact hodd q ho hqP

/-! ## Two more forms (lines 2918–2924; page 66, left) -/

/-- **Notebook lines 2918–2920.** "Also, (−1)^{(P²−1)/8 + Σ ᑫⁱR_P} = (−1)^{(P²−1)/8 + q Σ i − P·Σ ᑫⁱQ_P} =
(−1)^{(P²−1)(q−1)/8 + Σ ᑫⁱQ_P}", for all `0 < q < P`.

*Faithfulness: FAITHFUL.* -/
theorem second_form {P q : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (hq0 : 0 < q) (hqP : q < P) :
    (q : ZMod P) ^ ((P - 1) / 2)
      = (-1) ^ ((q - 1) * ((P ^ 2 - 1) / 8) + ∑ i ∈ Icc 1 ((P - 1) / 2), q * i / P) := by
  rw [remainder_form hP hP2 hq0 hqP]
  apply neg_one_pow_congr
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

/-- **Notebook lines 2922–2924.** "= (−1)^{(q−1)(P²−1)/8 + (P−1)/2·n + Σ_{i=1}^{n} ᴾⁱQ_q} where n = ^{q((P+1)/2)}Q_P.
Any of these expressions can be used to find q^((P−1)/2) R_P", with `n = ᑫQ₂` (`n_eq`), for all `0 < q < P`.

For odd `q` the last sum is the `S₁` of formula (4).

*Faithfulness: FAITHFUL (the "very important theorem" with `k = (P−1)/2`).* -/
theorem third_form {P q : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (hq0 : 0 < q) (hqP : q < P) :
    (q : ZMod P) ^ ((P - 1) / 2)
      = (-1) ^ ((q - 1) * ((P ^ 2 - 1) / 8) + (P - 1) / 2 * (q / 2)
        + ∑ i ∈ Icc 1 (q / 2), P * i / q) := by
  rw [second_form hP hP2 hq0 hqP]
  apply neg_one_pow_congr
  have hlat := lattice_instance hP hP2 hq0 hqP
  generalize (q - 1) * ((P ^ 2 - 1) / 8) = A at *
  generalize (P - 1) / 2 * (q / 2) = B at *
  generalize ∑ i ∈ Icc 1 ((P - 1) / 2), q * i / P = S at *
  generalize ∑ i ∈ Icc 1 (q / 2), P * i / q = S' at *
  omega

/-- **Notebook line 2934.** "Now, 2^((P−1)/2) R_P = (−1)^{(P²−1)/8}": the case `q = 2` of the theorem (the sum of
the remainders of `2, 4, …, P − 1` is `2(1 + 2 + … + (P−1)/2)`, even).

Classical: the second supplement to the law of quadratic reciprocity. Volume 2 (lines 4571–4629) has it
as `(−1)^{(P±1)/4}`, by factorials.

*Faithfulness: FAITHFUL (from the page's own theorem at `q = 2`; the page quotes it).* -/
theorem two_pow_half {P : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) :
    (2 : ZMod P) ^ ((P - 1) / 2) = (-1) ^ ((P ^ 2 - 1) / 8) := by
  have h2 := hP.two_le
  have hform := odd_prime_form hP hP2
  have h := remainder_form hP hP2 (q := 2) (by norm_num) (by omega)
  rw [Nat.cast_ofNat] at h
  rw [h]
  apply neg_one_pow_congr
  have e : ∑ i ∈ Icc 1 ((P - 1) / 2), 2 * i % P = 2 * ∑ i ∈ Icc 1 ((P - 1) / 2), i := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => Nat.mod_eq_of_lt ?_
    have := mem_Icc.mp hi
    omega
  rw [e]
  omega

/-! ## Not in the notebook: what the theorem adds to formula (4) -/

/-- **Not in the notebook.** Let `q < P` be odd primes. The page's theorem (`remainder_form`), applied to the
modulus `q` and the number `ᴾR_q`, gives `P^((q−1)/2) R_q = (−1)^{S₁}` with `S₁ = Σ_{i=1}^{(q−1)/2} ᴾⁱQ_q`,
the sum in formula (4). So formula (4) says

  `q^((P−1)/2) R_P = (−1)^{((P−1)/2)((q−1)/2)} · P^((q−1)/2) R_q`,

the **law of quadratic reciprocity** (Legendre 1785; Gauss 1796) in its usual form. Stated here as: the
two remainders are `(−1)^{S₁}` and `(−1)^{((P−1)/2)((q−1)/2) + S₁}`.

Formula (4) is the hypothesis `h4`; the notebook derives it in Chapter 1 (see the header). -/
theorem reciprocity_form {P q : ℕ} (hP : P.Prime) (hq : q.Prime) (hq2 : q ≠ 2) (hqP : q < P)
    (h4 : (q : ZMod P) ^ ((P - 1) / 2)
      = (-1) ^ ((q - 1) * (P + q) / 4 + ∑ i ∈ Icc 1 ((q - 1) / 2), P * i / q)) :
    (P : ZMod q) ^ ((q - 1) / 2) = (-1) ^ ∑ i ∈ Icc 1 ((q - 1) / 2), P * i / q ∧
      (q : ZMod P) ^ ((P - 1) / 2)
        = (-1) ^ ((P - 1) / 2 * ((q - 1) / 2) + ∑ i ∈ Icc 1 ((q - 1) / 2), P * i / q) := by
  have hP2 : P ≠ 2 := by have := hq.two_le; omega
  have hPform := odd_prime_form hP hP2
  have hqform := odd_prime_form hq hq2
  constructor
  · -- the remainder r of P on division by q is not 0
    have hr0 : 0 < P % q := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      have hd : q ∣ P := Nat.dvd_of_mod_eq_zero h0
      rcases (Nat.dvd_prime hP).mp hd with h | h
      · exact hq.one_lt.ne' h
      · omega
    have hrem := remainder_form hq hq2 hr0 (Nat.mod_lt P hq.pos)
    rw [ZMod.natCast_mod] at hrem
    rw [hrem]
    have e2 : ∑ i ∈ Icc 1 ((q - 1) / 2), P % q * i % q = ∑ i ∈ Icc 1 ((q - 1) / 2), P * i % q :=
      sum_congr rfl fun i _ => by rw [Nat.mod_mul_mod]
    rw [e2]
    exact neg_one_pow_congr (case_I_parity hqform (by omega))
  · rw [h4]
    apply neg_one_pow_congr
    generalize (P - 1) / 2 = h at *
    generalize (q - 1) / 2 = c at *
    have e4 : (q - 1) * (P + q) / 4 = c * h + c * (c + 1) := by
      apply Nat.div_eq_of_eq_mul_left (by norm_num)
      rw [hqform, hPform, show 2 * c + 1 - 1 = 2 * c by omega]
      ring
    obtain ⟨d, hd⟩ := Nat.even_mul_succ_self c
    rw [e4, mul_comm h c]
    omega

/-! ## The crossed-out claim about 2 (lines 2926–2943; page 66) -/

/-- **Notebook line 2926: "To prove: If 2^((P−1)/2) R_P = −1, ²N_P = P − 1", with a cross after it on the page.**

**False.** For `P = 43`: `2²¹` leaves remainder `42 = P − 1`, and `2¹⁴` leaves remainder 1, so `²N_P ≤ 14`. -/
theorem claim_false : Nat.Prime 43 ∧ 2 ^ ((43 - 1) / 2) % 43 = 43 - 1 ∧ 2 ^ 14 % 43 = 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- **Notebook lines 2930–2933 (page 66).** "We know, if m^((P−1)/2) R_P = P − 1, then ᵐN_P ≠ P − 1 only if
ᵐN_P = 2ᵃq, q is odd and (P−1)/2ᵃ is odd, i.e. ᴾ⁻¹E₂ = a. This is because ᵐN_P = F(P−1) ∴ If ᵐN_P = 2ᵃq,
2ᵃq = F(P−1) or q = F((P−1)/2ᵃ). Since 2^((P−1)/2) R_P = P − 1, ²N_P ≠ F((P−1)/2), i.e. 2ᵃq ≠ F((P−1)/2). This is
possible only if 2ᵃ ≠ F((P−1)/2) as q = F((P−1)/2) ∴ (P−1)/2ᵃ is odd."

The valid part of the attempt: if `m^((P−1)/2)` leaves remainder `P − 1`, the n-function of `m` contains the
whole power of 2 that is in `P − 1`; that is, `(P−1)/ᵐN_P` is odd. (It does not follow that `ᵐN_P = P − 1`.)

*Faithfulness: FAITHFUL (the page's argument: `ᵐN_P` divides `P − 1` and not `(P−1)/2`). Lagrange's
theorem, "ᵐN_P = F(P−1)", is used as known, from the library; see `VOLUME1_SUMMARY.md`.* -/
theorem order_has_full_power_of_two {P : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) {m : ZMod P}
    (h : m ^ ((P - 1) / 2) = -1) : Odd ((P - 1) / orderOf m) := by
  have : Fact P.Prime := ⟨hP⟩
  have : Fact (2 < P) := ⟨by have := hP.two_le; omega⟩
  have hform := odd_prime_form hP hP2
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by have := hP.two_le; omega)] at h
    exact neg_ne_zero.mpr one_ne_zero h.symm
  -- ᵐN_P = F(P − 1)
  obtain ⟨c, hc⟩ := ZMod.orderOf_dvd_card_sub_one hm0
  have hd0 : 0 < orderOf m := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hc
    have := hP.two_le
    omega
  rw [hc, Nat.mul_div_cancel_left c hd0]
  -- if (P−1)/ᵐN_P were even, ᵐN_P would be a factor of (P−1)/2
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  obtain ⟨e, he⟩ := hodd
  have h2 : (P - 1) / 2 = orderOf m * e := by
    rw [hc, he]
    have : orderOf m * (e + e) = 2 * (orderOf m * e) := by ring
    omega
  rw [h2, pow_mul, pow_orderOf_eq_one, one_pow] at h
  exact ZMod.neg_one_ne_one h.symm

/-- **Notebook lines 2934–2936 (page 66).** "Now, 2^((P−1)/2) R_P = (−1)^{(P²−1)/8}. If LHS = P − 1, then (P²−1)/8 =
(P−1)(P+1)/8 is odd. Let P ⊕ 1 = 4a ∴ a is odd": `P + 1` or `P − 1` is four times an odd number.

*Faithfulness: FAITHFUL, DETAIL ADDED.* -/
theorem plus_or_minus {P : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (h : (2 : ZMod P) ^ ((P - 1) / 2) = -1) :
    Odd ((P ^ 2 - 1) / 8) ∧
      ((∃ a, Odd a ∧ P + 1 = 4 * a) ∨ (∃ a, Odd a ∧ P - 1 = 4 * a)) := by
  have : Fact (2 < P) := ⟨by have := hP.two_le; omega⟩
  have hform := odd_prime_form hP hP2
  rw [two_pow_half hP hP2] at h
  have hodd : Odd ((P ^ 2 - 1) / 8) := (neg_one_pow_eq_neg_one_iff_odd ZMod.neg_one_ne_one).mp h
  refine ⟨hodd, ?_⟩
  rw [sq_sub_one_div_eight hform] at hodd
  have h2 := two_mul_sum_Icc ((P - 1) / 2)
  generalize (P - 1) / 2 = k at *
  generalize ∑ i ∈ Icc 1 k, i = T at *
  rw [Nat.odd_iff] at hodd
  -- k = 4u + s
  obtain ⟨u, s, hs, hk⟩ : ∃ u s, s < 4 ∧ k = 4 * u + s := ⟨k / 4, k % 4, by omega, by omega⟩
  have hs' : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hs' with rfl | rfl | rfl | rfl
  · exfalso
    have e : k * (k + 1) = 2 * (2 * (4 * (u * u) + u)) := by rw [hk]; ring
    omega
  · left
    exact ⟨2 * u + 1, ⟨u, rfl⟩, by omega⟩
  · right
    exact ⟨2 * u + 1, ⟨u, rfl⟩, by omega⟩
  · exfalso
    have e : k * (k + 1) = 2 * (2 * (4 * (u * u) + 7 * u + 3)) := by rw [hk]; ring
    omega

/-- **Notebook lines 2937 and 2943 (pages 66 left, right).** "Case I: If ⊕ = +, then 4 ≠ F(P−1) ∴ (P−1)/2 is
odd. Thus ᴾ⁻¹E₂ = 1." The attempt ends here.

*Faithfulness: FAITHFUL.* -/
theorem case_plus {P a : ℕ} (h : P + 1 = 4 * a) : ¬ 4 ∣ P - 1 ∧ Odd ((P - 1) / 2) := by
  constructor
  · omega
  · rw [Nat.odd_iff]
    omega

/-! ## A congruence for `^{(P−1)/2}C_n` (lines 2944–2949; page 66, right) -/

/-- **Notebook line 2946.** "LHS = △_P((P−1)/2 · (P−3)/2 ⋯ (P+1−2n)/2 / ⌊n) = △_P((1/2ⁿ)(P−1)(P−3)⋯(P+1−2n)/⌊n
…)": the product of the `n` factors `(P−1)/2, (P−3)/2, …`, times `2ⁿ`, is `(−1)(−3)(−5)⋯(−(2n−1))` modulo
`P`. -/
theorem desc_factorial_half {P h : ℕ} (hP : P = 2 * h + 1) {n : ℕ} (hn : n ≤ h) :
    (h.descFactorial n : ZMod P) * 2 ^ n = ∏ j ∈ range n, (-((2 * j + 1 : ℕ) : ZMod P)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ihn := ih (by omega)
    -- 2(h − n) = P − (2n + 1)
    have hfac : ((h - n : ℕ) : ZMod P) * 2 = -((2 * n + 1 : ℕ) : ZMod P) := by
      have h1 : (h - n) * 2 + (2 * n + 1) = P := by omega
      have h2 : (((h - n) * 2 + (2 * n + 1) : ℕ) : ZMod P) = 0 := by
        rw [h1]; exact ZMod.natCast_self P
      push_cast at h2 ⊢
      linear_combination h2
    rw [Nat.descFactorial_succ, prod_range_succ, ← ihn, pow_succ, Nat.cast_mul]
    linear_combination (h.descFactorial n : ZMod P) * 2 ^ n * hfac

/-- **Notebook line 2946.** "(P−2)(P−4)⋯(P−2n) / ((−1)ⁿ 2·4⋯(2n))": the even numbers, modulo `P`. -/
theorem prod_even (P n : ℕ) :
    ∏ j ∈ range n, (-((2 * j + 2 : ℕ) : ZMod P)) = (-1) ^ n * 2 ^ n * (n.factorial : ZMod P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

/-- **Notebook line 2949.** "⌊(P−1) / ⌊(P−2n−1)", that is `(P−1)(P−2)⋯(P−2n)`, is `(−1)^{2n}⌊(2n) = ⌊(2n)` modulo
`P`: the odd and the even factors together. -/
theorem prod_odd_mul_prod_even (P n : ℕ) :
    (∏ j ∈ range n, (-((2 * j + 1 : ℕ) : ZMod P))) * ∏ j ∈ range n, (-((2 * j + 2 : ℕ) : ZMod P))
      = ((2 * n).factorial : ZMod P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (2 * (n + 1)).factorial = (2 * n + 2) * ((2 * n + 1) * (2 * n).factorial) := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    rw [prod_range_succ, prod_range_succ, e, Nat.cast_mul, Nat.cast_mul, ← ih]
    ring

/-- **Notebook lines 2944–2949.** "△_P(^{(P−1)/2}C_n) = △_P((−1)ⁿ/2^{2n−1} · ^{2n−1}C_{n−1}) =
△_P((−1)ⁿ/2^{2n} · ²ⁿC_n). Proof: LHS = … = △_P(((−1)ⁿ/2^{2n}) ⌊(P−1) / (⌊(P−2n−1) (⌊n)²) = △_P((−1)ⁿ ⌊(2n)
⌊(P−1) / (2^{2n} ⌊(2n) ⌊(P−2n−1) (⌊n)²) = △_P(((−1)^{n+2n}/2^{2n}) ²ⁿC_n) = △_P(((−1)ⁿ/2^{2n}) ²ⁿC_n). Hence
proved."

Without fractions: `^{(P−1)/2}C_n · 4ⁿ ≡ (−1)ⁿ · ²ⁿC_n (mod P)`, for `n ≤ (P−1)/2`.

Classical: a known congruence (it expresses `C(−1/2, n) = (−1/4)ⁿ C(2n, n)` modulo `P`).

*Faithfulness: FAITHFUL, DETAIL ADDED. The page's steps: put the factors over `2ⁿ`; multiply above and
below by `(P−2)(P−4)⋯(P−2n) = (−1)ⁿ 2·4⋯(2n)`; the numerator becomes `(P−1)(P−2)⋯(P−2n)`, which is `⌊(2n)`.
The "…" are made inductions, and the cancellation of `(⌊n)²` is justified (`⌊n` is not a multiple of `P`).* -/
theorem half_choose {P : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) {n : ℕ} (hn : n ≤ (P - 1) / 2) :
    (((P - 1) / 2).choose n : ZMod P) * 4 ^ n = (-1) ^ n * ((2 * n).choose n : ZMod P) := by
  have : Fact P.Prime := ⟨hP⟩
  have hform := odd_prime_form hP hP2
  generalize (P - 1) / 2 = h at *
  -- ⌊n is not 0 modulo P
  have hfact : (n.factorial : ZMod P) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hP.dvd_factorial]
    omega
  have h1 := desc_factorial_half hform hn
  have h2 := prod_even P n
  have h3 := prod_odd_mul_prod_even P n
  rw [← h1, h2, Nat.descFactorial_eq_factorial_mul_choose] at h3
  have h4 : ((2 * n).factorial : ZMod P)
      = ((2 * n).choose n : ZMod P) * n.factorial * n.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at this
    rw [← this]
    push_cast
    ring
  rw [h4] at h3
  push_cast at h3
  have hsq : ((-1 : ZMod P) ^ n) * (-1) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  have h5 : (n.factorial : ZMod P) * n.factorial
      * ((h.choose n : ZMod P) * 4 ^ n - (-1) ^ n * ((2 * n).choose n : ZMod P)) = 0 := by
    have e4 : (4 : ZMod P) ^ n = 2 ^ n * 2 ^ n := by
      rw [← mul_pow]; norm_num
    rw [e4]
    linear_combination ((-1 : ZMod P) ^ n) * h3
      - (n.factorial : ZMod P) * n.factorial * (h.choose n : ZMod P) * 2 ^ n * 2 ^ n * hsq
  rcases mul_eq_zero.mp h5 with h6 | h6
  · exact absurd (mul_self_eq_zero.mp h6) hfact
  · exact sub_eq_zero.mp h6

/-- **Notebook line 2944, the first form.** "△_P(^{(P−1)/2}C_n) = △_P((−1)ⁿ/2^{2n−1} · ^{2n−1}C_{n−1})", for `n ≥ 1`
(written with `n = m + 1`): `^{(P−1)/2}C_{m+1} · 2^{2m+1} ≡ (−1)^{m+1} · ^{2m+1}C_m`.

*Faithfulness: FAITHFUL, DETAIL ADDED (`²ⁿC_n = 2·^{2n−1}C_{n−1}`, which the page uses without comment).* -/
theorem half_choose' {P : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) {m : ℕ} (hm : m + 1 ≤ (P - 1) / 2) :
    (((P - 1) / 2).choose (m + 1) : ZMod P) * 2 ^ (2 * m + 1)
      = (-1) ^ (m + 1) * ((2 * m + 1).choose m : ZMod P) := by
  have : Fact P.Prime := ⟨hP⟩
  have h := half_choose hP hP2 hm
  have hc : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose m := by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.choose_succ_succ, Nat.choose_symm_half]
    ring
  rw [hc] at h
  have h2 : (2 : ZMod P) ≠ 0 := by
    have h2' : ((2 : ℕ) : ZMod P) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      have := hP.two_le
      omega
    exact_mod_cast h2'
  have e : (4 : ZMod P) ^ (m + 1) = 2 * 2 ^ (2 * m + 1) := by
    rw [show (4 : ZMod P) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
      pow_succ]
    ring
  rw [e] at h
  push_cast at h
  apply mul_left_cancel₀ h2
  linear_combination h

/-- A check on `P = 7`, `n = 2`: `³C₂ = 3`, `4² = 16`, `⁴C₂ = 6`, and `3·16 = 48 ≡ 6 (mod 7)`. -/
theorem half_choose_example : (Nat.choose 3 2 * 4 ^ 2) % 7 = ((-1 : ℤ) ^ 2 * Nat.choose 4 2) % 7 := by
  decide

end Rediscovery.V3.Eisenstein2587
