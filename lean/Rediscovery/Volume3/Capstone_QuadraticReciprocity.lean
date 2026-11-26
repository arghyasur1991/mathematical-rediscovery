import Mathlib
import Rediscovery.Volume3.L0001_QuadraticCharacter
import Rediscovery.Volume3.L0236_ToFindS
import Rediscovery.Volume3.L1437_QuadraticCharacterContd
import Rediscovery.Volume3.L2297_Frequencies
import Rediscovery.Volume3.L2461_QuotientSumTheorem
import Rediscovery.Volume3.L2587_EisensteinForm
import Rediscovery.Volume3.L5130_ReciprocityFinal

/-!
# Capstone: the notebook's proof of the law of quadratic reciprocity, joined into one theorem

Volume 3 (`diary/volume_3/advanced_mathematics.md`) proves the law in three places: Chapter 1 (lines 23–290),
"Chapter 1 Contd." (lines 1640–1913 and 2580–2949), and the last pages. Each place was formalized by itself,
and where one needed a result of another it took that result **as a hypothesis** (the files were written at
the same time). This file discharges those hypotheses. Nothing here is new mathematics: it is an assembly,
with two small bridges, of theorems proved in the files it imports.

Result: `quadratic_reciprocity`, for distinct odd primes `p`, `q`, **with no hypothesis**, and without the
library's theory of quadratic residues. What it does rest on is at the end of this comment.

## The route, step by step

"`[ ]_P`" is the notebook's remainder bracket (arithmetic modulo `P`); `⌊x` is the factorial; `ᵃR_b`, `ᵃQ_b`
are the remainder and the quotient of `a` on division by `b`; `⟨E⟩` is `E` "as a power of (−1)" (only the
parity of `E` matters). Throughout, `P` is a prime and `q < P`.

| # | The notebook's step | Where | Lean | Label |
|---|---|---|---|---|
| 0a | Wilson's theorem, `⌊(P−1) R_P = P − 1`, by the powers of a number `m` whose n-function is `P − 1` | Volume 1, §5.3, lines 1371–1391 (pages 41–42) | `V1.Ch5.factorial_pred_mod`, `factorial_sub_two_mod` (`Volume1/Ch5_Sec1_3_WilsonTest.lean`) | GAP FILLED: that such an `m` exists (a primitive root) is assumed; from the library. It also uses Theorem 1 of §2.1 (Fermat), whose step "the period divides `P − 1`" is a gap filled from the library |
| 0b | `⌊(P−n) · ⌊(n−1) = (−1)ⁿ` in `[ ]_P`; `(⌊((P−1)/2))² = (−1)^((P+1)/2)`; `⌊(P−1−a) · ⌊a = −(−1)ᵃ` | Volume 1, §5.4, lines 1429–1512 (pages 43–46) | `V1.Ch5.factorial_sub_mul_factorial`, `half_factorial_sq`, `factorial_pred_sub_mul_factorial` (`Volume1/Ch5_Sec4_FactorialRemainders.lean`) | FAITHFUL (FAITHFUL, DETAIL ADDED for "remove all the P's" and for the case `n = 1`) |
| 1 | Equations (i) and (ii): `q^{qn} = t ⌊(qn) Π⌊(N_r − n) / ⌊n` in `[ ]_P`, where `q = F(a_r P − r)`, `N_r = (a_r P − r)/q` | Volume 2, lines 3936–3969 (pages 97–98) | `V2.QuadChar.formula_i`, `formula_ii_odd` (`Volume2/L3431_QuadraticCharacter.lean`) | FAITHFUL |
| 2 | Formula (1): `q^((P−1)/2) R_P = (−1)^{(q−1)(2P+q−1)/8 + S}`, `S = a₁ + … + a_{(q−1)/2}`, for odd `q ≥ 3`: choose `n` with `qn` next to `(P−1)/2`, pair the factorials by step 0b | Volume 3, lines 23–282 (pages 1–6) | `V3.QuadChar.formula_1`, `formula_1_boxed` (`L0001_QuadraticCharacter.lean`) | GAP FILLED: a sign dropped in each of the two cases is restored; the simplification of the exponent, given without working, is supplied; Case II, only outlined, is done in full |
| A | bridge: the numbers `a_m` are the remainders of `a₁, 2a₁, …` on division by `q`, and `a₁` exists | (Volume 2, lines 3936–3940 and 3956; Volume 3, line 306) | `isMultipleSeries_of_inverse`, below | not the notebook's own step (it joins the conventions of two files); the existence of `a₁`, which the notebook supposes, is from the library |
| 3 | "A very important theorem": `⟨r₁ + … + r_{(q−1)/2}⟩ = ⟨a₁ + … + a_{(q−1)/2}⟩`, `r_m = ᵐᴾR_q` | Volume 3, lines 1831–1878 (pages 41–42) | `V3.QuadCharContd.very_important_theorem`, `sum_bval` (`L1437_QuadraticCharacterContd.lean`) | FAITHFUL, DETAIL ADDED; inside it one GAP FILLED ("Now obviously `b₁, b₂, …` consists all the nos. from 1 to `(q−1)/2`": that the `b_m` are different is not said) |
| 4 | Formula (4): `q^((P−1)/2) R_P = (−1)^{(q−1)(P+q)/4 + S₁}`, `S₁ = ᴾQ_q + ²ᴾQ_q + … + ^{P(q−1)/2}Q_q` | Volume 3, lines 1882–1910 (page 43) | `V3.QuadCharContd.exponent_parity`; **`formula_4`, below** | FAITHFUL (the step from (1) to (4)) |
| B | bridge: (4) for `q = 1` (both sides are 1) | — | inside `formula_4` | not the notebook's own step |
| 5 | the frequency distribution of the quotients; "A very important theorem" (the second of that name): `Σ_{i≤k} ᵃⁱQ_b + Σ_{i≤n} ᵇⁱQ_a = kn`, `n = ᵃ⁽ᵏ⁺¹⁾Q_b` | Volume 3, lines 2716–2743 and 2753–2825 (pages 61–64) | `V3.Freq2297.sum_freq_lt`, `freq_eq_sub`; `V3.QuotSum2461.very_important_theorem`, `notebook_form` (`L2297_Frequencies.lean`, `L2461_QuotientSumTheorem.lean`) | CORRECTED: `a`, `b` must have no common factor, and `k < b − 1` |
| 6 | `Σ_{i≤(q−1)/2} ᴾⁱQ_q + Σ_{i≤(P−1)/2} ᑫⁱQ_P = (P−1)(q−1)/4`, and from (4): `q^((P−1)/2) R_P = (−1)^{Σ ᑫⁱQ_P}` | Volume 3, the left-hand page of `page65.jpg` and lines 2888–2890 | `V3.Eisenstein2587.lattice_instance`, `eisenstein_of_formula_4` (`L2587_EisensteinForm.lean`); **`eisenstein`, below** | FAITHFUL |
| 7 | "To prove: `q^((P−1)/2) R_P = (−1)^{(P²−1)/8 + Σ ᑫⁱR_P}` for all `0 < q < P`": odd `q` from step 6, even `q` through `P − q` | Volume 3, lines 2891–2908 (page 65, right) | `V3.Eisenstein2587.case_I`, `case_II`, `remainder_form_of_formula_4`; **`remainder_form`, below** | FAITHFUL |
| 8 | `= (−1)^{(P²−1)(q−1)/8 + Σ ᑫⁱQ_P}`, the "(i)" of the last page | Volume 3, lines 2918–2920 (page 66), quoted at 5242–5243 | `V3.Reciprocity5130.page_i_of_remainder_form` (`L5130_ReciprocityFinal.lean`) | FAITHFUL |
| 9 | the last page: (ii) by step 6; (iii) "[Exchanging P and q]"; the product; `⟨K₁K₂(K₁+K₂)⟩ = ⟨0⟩`; "∴ `(q^((P−1)/2) R_P)(P^((q−1)/2) R_q) = (−1)^{((P−1)/2)((q−1)/2)}`" | Volume 3, lines 5928–5943 | `V3.Reciprocity5130.page_ii_of_i`, `page_iii_of_i`, `exponent_sum`, `reciprocity_of_page_i`, `reciprocity_of_formula_4` | FAITHFUL, DETAIL ADDED: (i) was proved for a number below the modulus, and after the exchange `P` is the larger; the step from `ᴾR_q` to `P` is added, by the notebook's own line 5827 |
| 10 | assembly: steps 4 and 9 joined; the statement made symmetric in the two primes | — | **`reciprocity_of_lt`, `quadratic_reciprocity`, below** | not the notebook's own step (the notebook does not join them in one place; its last page begins "Now, We know") |

`L0236_ToFindS.lean` ("To find S", lines 294–363) is imported, as the other parts of the chapter are, but
nothing in it is used: the notebook reaches (4) by the route of step 3, not by the one begun there.

## The two bridges

* **A.** Chapter 1 (and Volume 2) describe the `a_m` by their property, `q = F(a_m P − m)` with
  `0 < a_m < q` (`IsMultipleSeries`). "Chapter 1 Contd." takes one number `a` with `aP` leaving remainder 1 and
  writes `a_m` for the remainder of `a·m`. The notebook says they are the same ("a₁, a₂, …, a_{q−1} is the
  multiple R series of a₁ w.r.t q"). `isMultipleSeries_of_inverse` proves the direction needed here. That a
  number `a₁` exists at all is supposed by the notebook ("let q = F(a₁P − 1) where 1 ≤ a₁ < q"); here it is
  the library's `Nat.exists_mul_mod_eq_one_of_coprime` (Bézout).
* **B.** The last pages use (4) for every odd number below the prime, and `1` is one of them; formula (1) is
  proved for `q ≥ 3`. For `q = 1` both sides of (4) are `1`.

No other difference of convention had to be bridged: the case `q > P` does not arise (the last page reduces
`P` modulo `q` before using (i), step 9), and `q = 3` is covered by formula (1).

## What the theorem rests on

Checked by `demo/DependencyCheck.lean`, which walks everything the proof uses (output in the note).

* **Not used, directly or indirectly:** the library's reciprocity law, Legendre or Jacobi symbol, Euler's
  criterion, Gauss's lemma, Eisenstein's lemma, Gauss sums, and the library's Wilson's theorem.
* **Used, and deep:** that a prime has a primitive root (`ZMod.isCyclic_units_prime`), and that the period
  of the powers of `m` divides `P − 1` (`ZMod.orderOf_dvd_card_sub_one`, Lagrange's theorem; in the library
  it comes from Fermat's little theorem). **Both enter in one place only: Volume 1's proof of Wilson's
  theorem** (step 0a). If Wilson's theorem is granted, what remains is elementary arithmetic: division with
  remainder, Euclid's lemma for a prime, cancellation modulo a prime, the existence of an inverse modulo
  `q` (bridge A), finite sums and products, counting.
* One oddity of the machine, not of the argument: in `CaseI.main` and `CaseII.main` Lean's instance search
  found "the residues modulo `P` form a commutative group under addition" by a detour ("a group with a prime
  number of elements is simple, and a simple nilpotent group is commutative"), so the dependency walk also
  meets Lagrange's theorem for subgroups of that additive group. Nothing in the argument uses it.
* The corollary in the library's language, `quadratic_reciprocity_legendre`, needs one more thing: the
  library's Euler's criterion (`legendreSym.eq_pow`), to say that the notebook's `q^((P−1)/2) R_P` is the
  Legendre symbol. The notebook's law is about that remainder; it does not speak of squares.

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `ᵃR_b`, `ᵃQ_b` | remainder and quotient of `a` on division by `b` | `a % b`, `a / b` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `q^((P−1)/2) R_P = (−1)^E` | the remainder is `1` or `P − 1`, according to the parity of `E` | `(q : ZMod P) ^ ((P − 1) / 2) = (−1) ^ E`; in whole numbers, `remainder_of_cast` |
| `⟨E₁⟩ = ⟨E₂⟩` | `E₁` and `E₂` have the same parity | `E₁ % 2 = E₂ % 2` |
| `a_m` | the number below `q` with `q = F(a_m P − m)` | `(a * m) % q`, with `(a * P) % q = 1` |
| `S₁` of formula (4) | `ᴾQ_q + ²ᴾQ_q + … + ^{P(q−1)/2}Q_q` | `∑ i ∈ Icc 1 ((q − 1) / 2), P * i / q` |
-/

namespace Rediscovery.V3.Capstone

open Finset
open Rediscovery.V2.QuadChar (IsMultipleSeries)

/-! ## Bridge A: the numbers `a_m` of Chapter 1 are the remainders of `a₁, 2a₁, 3a₁, …` -/

/-- **Notebook, Volume 2 lines 3936–3940 and Volume 3 line 306.** "a_r = (a₁r) R_q ∴ a₁, a₂, …, a_{q−1} is the
multiple R series of a₁ w.r.t q"; "We can see that a_r = ʳᵃ¹R_q". Read the other way: if `aP` leaves
remainder 1 on division by `q`, the remainders of `a, 2a, …, (q−1)a` are numbers `a_m` below `q` with
`q = F(a_m P − m)`.

This joins the two descriptions of the `a_m` that the files use (`IsMultipleSeries` in Chapter 1,
`(a * m) % q` in "Chapter 1 Contd.").

*Faithfulness: not the notebook's own step (a bridge between two files); the facts used are the notebook's
`r_{a_n} = n` of line 1850 (`inv_series`) and "no `a_m` is 0" (`a_pos`).* -/
theorem isMultipleSeries_of_inverse {P q a : ℕ} (hqP : q < P) (haP : (a * P) % q = 1) :
    IsMultipleSeries P q (fun m => (a * m) % q) where
  pos := fun _ hm0 hm => QuadCharContd.a_pos haP hm0 hm
  lt := fun m _ hm => Nat.mod_lt (a * m) (by omega)
  dvd := fun m hm0 hm => by
    have hpos : 0 < (a * m) % q := QuadCharContd.a_pos haP hm0 hm
    -- `a_m P` leaves remainder `m` on division by `q`
    have hrem : ((a * m) % q * P) % q = m := by
      rw [mul_comm ((a * m) % q) P]
      exact QuadCharContd.inv_series haP hm
    -- and `a_m P` is not less than `m`
    have hle : m ≤ (a * m) % q * P :=
      calc m ≤ 1 * P := by omega
        _ ≤ (a * m) % q * P := Nat.mul_le_mul_right P hpos
    apply (Nat.modEq_iff_dvd' hle).mp
    rw [Nat.ModEq, hrem, Nat.mod_eq_of_lt hm]

/-! ## Step 4: formula (4), with no hypothesis -/

/-- **Notebook line 1910, equation (4), with nothing assumed.** "∴ q^((P−1)/2) R_P = (−1)^{(q−1)(P+q)/4 + S₁}
… (4) where S₁ = ᴾQ_q + ²ᴾQ_q + … + ^{P(q−1)/2}Q_q", for a prime `P` and every odd `q < P` (`q` need not be
prime: line 284, "This formula is true also when q is odd but composite").

Classical: **the law of quadratic reciprocity in Eisenstein's form** (Legendre 1785; first proved by Gauss,
1796; Eisenstein's form 1844): `(−1)^{S₁}` is `P^((q−1)/2) R_q`, and `(q−1)(P+q)/4` has the parity of
`((P−1)/2)((q−1)/2)`. The notebook does not say so at this point; it does on its last page.

The proof is the notebook's: formula (1) of line 282 (`QuadChar.formula_1_boxed`, from Chapter 1) and the
step from (1) to (4) of lines 1831–1910 (`QuadCharContd.exponent_parity`, which contains "A very important
theorem"). In `L1437_QuadraticCharacterContd.lean` formula (1) was a hypothesis; here it is supplied.

*Faithfulness: GAP FILLED. The gaps are those of the two steps joined (in formula (1): two dropped signs,
an exponent simplified without working, Case II in outline; in the very important theorem: one "obviously").
Two details are added here: a number `a₁` with `q = F(a₁P − 1)` exists (from the library; the notebook
supposes it), and the case `q = 1`, where both sides are 1.* -/
theorem formula_4 {P q : ℕ} (hP : P.Prime) (hq : q % 2 = 1) (hqP : q < P) :
    (q : ZMod P) ^ ((P - 1) / 2)
      = (-1) ^ ((q - 1) * (P + q) / 4 + ∑ i ∈ Icc 1 ((q - 1) / 2), P * i / q) := by
  rcases Nat.lt_or_ge q 3 with hlt | hq3
  · -- bridge B: `q = 1`; both sides are `1`
    obtain rfl : q = 1 := by omega
    simp
  · have hPodd : P % 2 = 1 := by have := hP.eq_two_or_odd; omega
    -- "let q = F(a₁P − 1) where 1 ≤ a₁ < q": such a number exists, because `q` and `P` have no common factor
    have hcop : Nat.Coprime P q := (QuadChar.coprime_q_P hP (by omega) hqP).symm
    obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by omega)
    have haP : (a * P) % q = 1 := by rw [mul_comm]; exact ha
    -- formula (1), from Chapter 1 (bridge A turns `a` into the series `a_m`)
    have h1 := QuadChar.formula_1_boxed hP hq3 (Nat.odd_iff.mpr hq) hqP
      (isMultipleSeries_of_inverse hqP haP)
    rw [h1]
    -- from (1) to (4): "Chapter 1 Contd."
    exact QuadCharContd.neg_one_pow_congr (QuadCharContd.exponent_parity hq hPodd haP)

/-! ## Steps 6 and 7 without the hypothesis: Eisenstein's lemma and Gauss's lemma, by the notebook's route -/

/-- "∴ q^((P−1)/2) R_P = (−1)^{Σ_{i=1}^{(P−1)/2} (ᑫⁱQ_P)}", for an odd prime `P` and odd `q < P`.

Classical: **Eisenstein's lemma** (1844). `L2587_EisensteinForm.lean` has it from formula (4) as a hypothesis
(`eisenstein_of_formula_4`) and, separately, from the library (`eisenstein_library`). This is the first of
the two with the hypothesis supplied; the library's lemma is not used.

*Faithfulness: GAP FILLED (through `formula_4`; the step itself is FAITHFUL).* -/
theorem eisenstein {P q : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (hq : q % 2 = 1) (hqP : q < P) :
    (q : ZMod P) ^ ((P - 1) / 2) = (-1) ^ ∑ i ∈ Icc 1 ((P - 1) / 2), q * i / P :=
  Eisenstein2587.eisenstein_of_formula_4 hP hP2 hq hqP (formula_4 hP hq hqP)

/-- **Notebook lines 2891–2908, with nothing assumed.** "To prove: q^((P−1)/2) R_P = (−1)^{(P²−1)/8 +
Σ_{i=1}^{(P−1)/2} (ᑫⁱR_P)} for all 0 < q < P … Hence proved for all q ∈ [1, P−1]."

Classical: **Gauss's lemma** (1808) in the form "the sum of the remainders of `q, 2q, …, ((P−1)/2)q`",
together with the value of `2^((P−1)/2) R_P`; even `q` included.

*Faithfulness: GAP FILLED (through `formula_4`; the step itself is FAITHFUL).* -/
theorem remainder_form {P q : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (hq0 : 0 < q) (hqP : q < P) :
    (q : ZMod P) ^ ((P - 1) / 2)
      = (-1) ^ ((P ^ 2 - 1) / 8 + ∑ i ∈ Icc 1 ((P - 1) / 2), q * i % P) :=
  Eisenstein2587.remainder_form_of_formula_4 hP hP2 (fun _ h1 h2 => formula_4 hP h1 h2) hq0 hqP

/-! ## Steps 9 and 10: the law -/

/-- **The last line of the notebook, with nothing assumed, as the notebook has it (`q < P`).**
"∴ (q^((P−1)/2) R_P)(P^((q−1)/2) R_q) = (−1)^{((P−1)/2)((q−1)/2)}".

`Reciprocity5130.reciprocity_of_formula_4` proves this from formula (4) for the two moduli `P` and `q`;
`formula_4` supplies both.

*Faithfulness: GAP FILLED (the assembly of the notebook's steps 0–9 of the header; the gaps are theirs).* -/
theorem reciprocity_of_lt {P q : ℕ} (hP : P.Prime) (hq : q.Prime) (hq2 : q ≠ 2) (hqP : q < P) :
    ∃ e₁ e₂ : ℕ, (q : ZMod P) ^ ((P - 1) / 2) = (-1) ^ e₁ ∧ (P : ZMod q) ^ ((q - 1) / 2) = (-1) ^ e₂ ∧
      (e₁ + e₂) % 2 = ((P - 1) / 2 * ((q - 1) / 2)) % 2 :=
  Reciprocity5130.reciprocity_of_formula_4 hP hq hq2 hqP
    (fun _ h1 h2 => formula_4 hP h1 h2) (fun _ h1 h2 => formula_4 hq h1 h2)

/-- **The law of quadratic reciprocity, by the notebook's proof, with no hypothesis.** For distinct odd
primes `p` and `q`:

  `q^((p−1)/2)` is `(−1)^{e₁}` in `[ ]_p`,  `p^((q−1)/2)` is `(−1)^{e₂}` in `[ ]_q`,  and
  `⟨e₁ + e₂⟩ = ⟨((p−1)/2)((q−1)/2)⟩`.

That is the notebook's last line, "(q^((P−1)/2) R_P)(P^((q−1)/2) R_q) = (−1)^{((P−1)/2)((q−1)/2)}": each
remainder is `1` or `−1`, and their product is `(−1)^{((P−1)/2)((q−1)/2)}`. The statement is symmetric in the
two primes; the notebook has `q < P`, and the other order is the same statement with the letters exchanged.

Classical: **the law of quadratic reciprocity** in Legendre's form (conjectured by Euler 1783 and Legendre
1785; first proved by Gauss, 1796).

The proof uses nothing from the library's theory of quadratic residues (no Legendre symbol, Euler's
criterion, Gauss's lemma, Eisenstein's lemma or reciprocity law): see `demo/DependencyCheck.lean`. Through
Volume 1's proof of Wilson's theorem it does use two facts that the notebooks assume and do not prove: a
prime has a primitive root, and the period of the powers of `m` divides `P − 1`.

*Faithfulness: GAP FILLED. Every step is the notebook's (header, steps 0–9); the repairs made to them are
listed there. Joining the steps into one statement,
and the symmetric form, are not the notebook's.* -/
theorem quadratic_reciprocity {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) :
    ∃ e₁ e₂ : ℕ, (q : ZMod p) ^ ((p - 1) / 2) = (-1) ^ e₁ ∧ (p : ZMod q) ^ ((q - 1) / 2) = (-1) ^ e₂ ∧
      (e₁ + e₂) % 2 = ((p - 1) / 2 * ((q - 1) / 2)) % 2 := by
  rcases Nat.lt_or_gt_of_ne hpq with hlt | hgt
  · -- `p < q`: the notebook's `P` is `q` and its `q` is `p`
    obtain ⟨e₁, e₂, h1, h2, hpar⟩ := reciprocity_of_lt hq hp hp2 hlt
    exact ⟨e₂, e₁, h2, h1, by rw [add_comm, hpar, mul_comm]⟩
  · exact reciprocity_of_lt hp hq hq2 hgt

/-! ## The same in whole-number remainders -/

/-- What "`x R_P = (−1)^e`" says about the remainder itself: it is `1` when `e` is even and `P − 1` when `e`
is odd. -/
theorem remainder_of_cast {P x e : ℕ} (hP : P.Prime) (h : ((x : ℕ) : ZMod P) = (-1) ^ e) :
    (e % 2 = 0 ∧ x % P = 1) ∨ (e % 2 = 1 ∧ x % P = P - 1) := by
  have hlt : x % P < P := Nat.mod_lt _ hP.pos
  have hc : ((x % P : ℕ) : ZMod P) = (-1) ^ e := by rw [ZMod.natCast_mod]; exact h
  rcases Nat.even_or_odd e with he | he
  · rw [he.neg_one_pow] at hc
    exact Or.inl ⟨Nat.even_iff.mp he, Rediscovery.V1.Ch5.eq_one_of_cast_eq_one hP hlt hc⟩
  · rw [he.neg_one_pow] at hc
    exact Or.inr ⟨Nat.odd_iff.mp he, Rediscovery.V1.Ch5.eq_pred_of_cast_eq_neg_one hP hlt hc⟩

/-- **The law with no notation but division with remainder.** For distinct odd primes `p` and `q`:

* `q^((p−1)/2)` leaves remainder `1` or `p − 1` on division by `p`;
* `p^((q−1)/2)` leaves remainder `1` or `q − 1` on division by `q`;
* the two are of the same kind (both `1`, or both "−1") exactly when `((p−1)/2)((q−1)/2)` is even, that is,
  unless both primes leave remainder 3 on division by 4.

*Faithfulness: restatement of `quadratic_reciprocity`.* -/
theorem quadratic_reciprocity_remainders {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) :
    (q ^ ((p - 1) / 2) % p = 1 ∨ q ^ ((p - 1) / 2) % p = p - 1) ∧
    (p ^ ((q - 1) / 2) % q = 1 ∨ p ^ ((q - 1) / 2) % q = q - 1) ∧
    ((q ^ ((p - 1) / 2) % p = 1 ↔ p ^ ((q - 1) / 2) % q = 1) ↔ Even ((p - 1) / 2 * ((q - 1) / 2))) := by
  obtain ⟨e₁, e₂, h1, h2, hpar⟩ := quadratic_reciprocity hp hq hp2 hq2 hpq
  have c1 := remainder_of_cast hp (x := q ^ ((p - 1) / 2)) (by rw [Nat.cast_pow]; exact h1)
  have c2 := remainder_of_cast hq (x := p ^ ((q - 1) / 2)) (by rw [Nat.cast_pow]; exact h2)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  rw [Nat.even_iff]
  generalize (p - 1) / 2 * ((q - 1) / 2) = B at *
  generalize q ^ ((p - 1) / 2) % p = x at *
  generalize p ^ ((q - 1) / 2) % q = y at *
  omega

/-! ## The law in the library's language -/

/-- **The law in Mathlib's notation, proved from `quadratic_reciprocity` above and not from Mathlib's
theorem:** for distinct odd primes, the product of the Legendre symbols `(p/q)(q/p)` is
`(−1)^{(p/2)(q/2)}` (`p / 2` is `(p−1)/2`). The statement is, word for word, that of
`legendreSym.quadratic_reciprocity` (checked just below).

The Legendre symbol `(a/p)` of the library is defined through squares modulo `p`. The notebook's object is
the remainder of `a^((p−1)/2)`. That the two agree is Euler's criterion, and it is taken here from the
library (`legendreSym.eq_pow`, with `legendreSym.eq_one_or_neg_one`). This is the only place where this file
uses the library's theory of quadratic residues.

*Faithfulness: not the notebook's own step (a translation into the library's language).* -/
theorem quadratic_reciprocity_legendre {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p ≠ 2)
    (hq : q ≠ 2) (hpq : p ≠ q) : legendreSym q p * legendreSym p q = (-1) ^ (p / 2 * (q / 2)) := by
  have hp' : p.Prime := Fact.out
  have hq' : q.Prime := Fact.out
  have hpodd : p % 2 = 1 := by have := hp'.eq_two_or_odd; omega
  have hqodd : q % 2 = 1 := by have := hq'.eq_two_or_odd; omega
  obtain ⟨e₁, e₂, h1, h2, hpar⟩ := quadratic_reciprocity hp' hq' hp hq hpq
  have hne1 : ((q : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp' hq').mp hd)
  have hne2 : ((p : ℤ) : ZMod q) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hq' hp').mp hd).symm
  -- Euler's criterion (library): the Legendre symbol is the notebook's remainder
  have c1 : legendreSym p q = (-1) ^ e₁ := by
    apply Reciprocity5130.eq_neg_one_pow_of_cast hp' hp (legendreSym.eq_one_or_neg_one p hne1)
    rw [legendreSym.eq_pow, Int.cast_natCast, show p / 2 = (p - 1) / 2 by omega, h1]
  have c2 : legendreSym q p = (-1) ^ e₂ := by
    apply Reciprocity5130.eq_neg_one_pow_of_cast hq' hq (legendreSym.eq_one_or_neg_one q hne2)
    rw [legendreSym.eq_pow, Int.cast_natCast, show q / 2 = (q - 1) / 2 by omega, h2]
  rw [c1, c2, ← pow_add]
  apply QuadCharContd.neg_one_pow_congr
  rw [show p / 2 = (p - 1) / 2 by omega, show q / 2 = (q - 1) / 2 by omega]
  omega

/-- **Agreement with Mathlib's statement.** Lean accepts this equation only if the two theorems state the
same proposition (same primes, same hypotheses, same conclusion). It compares the statements; it does not
make one proof depend on the other. -/
example : @quadratic_reciprocity_legendre = @legendreSym.quadratic_reciprocity := rfl

end Rediscovery.V3.Capstone
