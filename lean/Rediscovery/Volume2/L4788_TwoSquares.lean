import Mathlib
import Rediscovery.Volume1.Ch2_Sec6_7_CompoundNFunction
import Rediscovery.Volume1.Ch3_Sec1_3_MSeries

/-!
# Volume 2, lines 5345–5388 and the two pages of `page129.jpg`: numbers of the form `x² + y²`; a prime `4k + 1` is a sum of two squares

Notebook: `diary/volume_2/raw_research_notebook.md`. This is the last topic of the notebook as photographed.
It begins on the last photograph, `page129.jpg`, and then runs backwards:

| Notebook order | Transcript lines | Photograph |
|---|---|---|
| "If n = x² + y² … two important prop. of n"; (1), (2); "Another important hypothesis"; "An indirect proof:" | at the end | `page129.jpg`, left |
| The indirect proof; two numbers with `P = F(n² + 1)`; `(m² + 1)/P = M_m + 1` | at the end | `page129.jpg`, right |
| `M_(P−m) = P − 2m + M_m`; "If pq = m² + n² and q = a² + b², then p is a ₂T²" | 5363–5388 | `page128.jpg`, right |
| "Proof of prop (1). By reductio ad absurdum" | 5345–5359 | `page128.jpg`, left |

| Notebook | Meaning | Lean |
|---|---|---|
| `x, y ∈ W` | whole numbers | `ℕ` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `₂T²` | a sum of two squares | `∃ x y, n = x ^ 2 + y ^ 2` |
| `₂T₁²`, `₂T₂²` | a sum of two squares in one way, in two ways | not formalized as a notion |
| `ᵐN_P` | the n-function (order of `m` modulo `P`) | `nFn m P` |
| `C_a` | coprime tendency (Euler's totient) | `Ch4.C a` |
| `M_m` | the `m`-th element of the M-series of `m` (Volume 1, Chapter 3): the quotient of `m·m` by `P` | `Ch3.M m P m` |

What the pages do. They state Fermat's theorem that a prime `4k + 1` is a sum of two squares and reduce it
to "prop (1)": a prime that divides a sum of two squares to an odd power is itself a sum of two squares.
This is the plan of Euler's proof (1747–1749): find `m` with `P = F(m² + 1)`, then descend. The first step
is done correctly from Volume 1's count of numbers with a given n-function. The proof given for prop (1)
is not valid (see `claim_one_way_false`), so the theorem is **reduced to prop (1), not proved**.
-/

namespace Rediscovery.V2.TwoSquaresProof

open Rediscovery.V1 Rediscovery.V1.Ch2

/-! ## The two properties (`page129.jpg`, left) -/

/-- **`page129.jpg`, left.** "In short, we can say if P = p² + q², and P is odd, then P = 4k+1, k ∈ W. It
can be seen from the fact that either p or q is even and the other is odd, hence
P = (2a)² + (2b+1)² = 4a² + 4b² + 4b + 1 = 4(a² + b² + b) + 1 = 4k + 1."

*Faithfulness: FAITHFUL.* -/
theorem odd_sum_two_squares {p q : ℕ} (hodd : Odd (p ^ 2 + q ^ 2)) : ∃ k, p ^ 2 + q ^ 2 = 4 * k + 1 := by
  rcases Nat.even_or_odd p with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases Nat.even_or_odd q with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · -- both even: the sum is even
    exfalso
    obtain ⟨k, hk⟩ := hodd
    have h : (a + a) ^ 2 + (b + b) ^ 2 = 2 * (2 * a ^ 2 + 2 * b ^ 2) := by ring
    omega
  · exact ⟨a ^ 2 + b ^ 2 + b, by ring⟩
  · exact ⟨a ^ 2 + a + b ^ 2, by ring⟩
  · -- both odd: the sum is even
    exfalso
    obtain ⟨k, hk⟩ := hodd
    have h : (2 * a + 1) ^ 2 + (2 * b + 1) ^ 2 = 2 * (2 * a ^ 2 + 2 * a + 2 * b ^ 2 + 2 * b + 1) := by
      ring
    omega

/-- **`page129.jpg`, left, property (1), and lines 5355–5359 (`page128.jpg`, left).** "(1) If a² = F(n),
a ∈ N and n/a² isn't a perfect square, then if P = F(n/a²), P = p² + q², p, q ∈ W"; and at the end of its
proof, "This proves that if a is of the form m² + n², m, n ∈ W then every prime factor of a with odd
exponent is of the form m² + n²".

The second wording is the one stated here: `n.factorization P` is the exponent of `P` in `n`.

A classical theorem (Fermat; proved by Euler, 1749): the primes that divide a sum of two squares to an odd
power are 2 and the primes `4k + 1`.

*Faithfulness: GAP FILLED. The notebook's proof (lines 5345–5355) is not valid: see
`claim_one_way_false` for the step that fails. The statement is true and is taken from the library's
characterization of the sums of two squares (`Nat.eq_sq_add_sq_iff`) together with the library's proof of
Fermat's theorem (`Nat.Prime.sq_add_sq`). So nothing on these pages proves it.* -/
theorem prop_1 {n x y P : ℕ} (hn : n = x ^ 2 + y ^ 2) (hP : P.Prime)
    (hodd : Odd (n.factorization P)) : ∃ p q, P = p ^ 2 + q ^ 2 := by
  have : Fact P.Prime := ⟨hP⟩
  have hiff := Nat.eq_sq_add_sq_iff.mp ⟨x, y, hn⟩
  have h0 : n.factorization P ≠ 0 := by
    intro h
    rw [h] at hodd
    exact absurd hodd (by decide)
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at h0
  have hmem : P ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hP, Nat.dvd_of_factorization_pos h0, hn0⟩
  have h4 : P % 4 ≠ 3 := by
    intro h
    have he := hiff P hmem h
    rw [Nat.padicValNat_def, ← Nat.factorization_def n hP] at he
    exact (Nat.not_even_iff_odd.mpr hodd) he
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq h4
  exact ⟨a, b, hab.symm⟩

/-- **Property (1) read literally is false.** "n/a² isn't a perfect square" does not make the exponent of
`P` odd: `18 = 3² + 3²`, `a = 1`, `18` is not a perfect square, `3 = F(18)`, and 3 is not a sum of two
squares. What is meant is that `a²` is the largest square in `n` (see `prop_1_squarefree`). -/
theorem prop_1_literal_false :
    (18 : ℕ) = 3 ^ 2 + 3 ^ 2 ∧ 1 ^ 2 ∣ 18 ∧ ¬ IsSquare (18 / 1 ^ 2) ∧ Nat.Prime 3 ∧ 3 ∣ 18 / 1 ^ 2
      ∧ ¬ ∃ p q : ℕ, 3 = p ^ 2 + q ^ 2 := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num, ?_⟩
  · rintro ⟨r, hr⟩
    norm_num at hr
    have h1 : r ≤ 4 := by nlinarith
    interval_cases r <;> omega
  · rintro ⟨p, q, h⟩
    have h1 : p ≤ 1 := by nlinarith
    have h2 : q ≤ 1 := by nlinarith
    interval_cases p <;> interval_cases q <;> omega

/-- **Property (1) with `a²` the largest square in `n`** (so that `n/a²` has no square factor).

*Faithfulness: CORRECTED. The hypothesis "n/a² isn't a perfect square" is replaced by "n/a² has no square
factor"; then the exponent of `P` in `n` is odd and `prop_1` applies.* -/
theorem prop_1_squarefree {n x y a P : ℕ} (hn : n = x ^ 2 + y ^ 2) (ha : a ^ 2 ∣ n)
    (hsf : Squarefree (n / a ^ 2)) (hP : P.Prime) (hPd : P ∣ n / a ^ 2) :
    ∃ p q, P = p ^ 2 + q ^ 2 := by
  have hm0 : n / a ^ 2 ≠ 0 := hsf.ne_zero
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hm0
  have hfac : a ^ 2 * (n / a ^ 2) = n := Nat.mul_div_cancel' ha
  apply prop_1 hn hP
  have h1 : n.factorization P = 2 * a.factorization P + 1 := by
    conv_lhs => rw [← hfac]
    rw [Nat.factorization_mul (pow_ne_zero 2 ha0) hm0, Nat.factorization_pow]
    simp [Nat.factorization_eq_one_of_squarefree hsf hP hPd]
  rw [h1]
  exact ⟨a.factorization P, rfl⟩

/-- **`page129.jpg`, left, property (2) and "Combining (1) and (2)".** "(2) If 2ᵐ = F(n), m ∈ W and n/2ᵐ is
odd, then if P = F(n/2ᵐ), P = p² + q², p, q ∈ W and P is of the form 4k+1"; "Combining (1) and (2), we can
say that if a² = F(n), a ∈ N, and n/a² isn't a perfect square then every odd factor of (n/a²) is of the
form (4k+1, k ∈ W) and equal to p² + q², p, q ∈ W."

With the same reading as above (`n/a²` without square factor). As written, (2) is false for the same
reason as (1): `n = 18`, `m = 1`, `P = 3`.

*Faithfulness: CORRECTED. From `prop_1_squarefree` and `odd_sum_two_squares`.* -/
theorem combining_1_and_2 {n x y a d : ℕ} (hn : n = x ^ 2 + y ^ 2) (ha : a ^ 2 ∣ n)
    (hsf : Squarefree (n / a ^ 2)) (hd : d ∣ n / a ^ 2) (hodd : Odd d) :
    (∃ k, d = 4 * k + 1) ∧ ∃ p q, d = p ^ 2 + q ^ 2 := by
  have h2 : ∃ p q, d = p ^ 2 + q ^ 2 := by
    rw [Nat.eq_sq_add_sq_iff]
    intro q hq hq4
    exfalso
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ n / a ^ 2 := (Nat.dvd_of_mem_primeFactors hq).trans hd
    obtain ⟨p', q', hpq⟩ := prop_1_squarefree hn ha hsf hqp hqd
    obtain ⟨k, hk⟩ := odd_sum_two_squares (p := p') (q := q')
      (by rw [← hpq]; exact Nat.odd_iff.mpr (by omega))
    omega
  obtain ⟨p, q, hpq⟩ := h2
  obtain ⟨k, hk⟩ := odd_sum_two_squares (p := p) (q := q) (hpq ▸ hodd)
  exact ⟨⟨k, hpq.trans hk⟩, p, q, hpq⟩

/-! ## "An indirect proof" (`page129.jpg`, right) -/

/-- **`page129.jpg`, right.** "We know, if a = F(P−1), there are C_a nos. n's ≤ P−1 such that
P = F(nᵃ − 1) [the numbers with n-function `a`]. Putting a = 4, we get there C₄ = 2 nos. n₁ and n₂."

*Faithfulness: FAITHFUL. Volume 1's count (§2.6, `Ch2.card_b_eq_C`, which there rests on a primitive root)
with `a = 4`.* -/
theorem two_numbers_of_order_four {P k : ℕ} (hP : P.Prime) (hk : P = 4 * k + 1) :
    ∃ n₁ n₂, n₁ ≠ n₂ ∧ (1 ≤ n₁ ∧ n₁ ≤ P - 1 ∧ nFn n₁ P = 4) ∧ (1 ≤ n₂ ∧ n₂ ≤ P - 1 ∧ nFn n₂ P = 4) := by
  have h4 : 4 ∣ P - 1 := ⟨k, by omega⟩
  have hcard := card_b_eq_C (a := 1) hP (Nat.not_dvd_of_pos_of_lt one_pos hP.one_lt) h4
  have hc : ∀ b, cnFn 1 b P = nFn b P := fun b => by rw [cnFn_comm, cnFn_one_right hP]
  simp only [hc] at hcard
  rw [Ch4.C_eq_totient, show Nat.totient 4 = 2 by decide, Finset.card_eq_two] at hcard
  obtain ⟨n₁, n₂, hne, hset⟩ := hcard
  have h1 : n₁ ∈ (Finset.Icc 1 (P - 1)).filter fun b => nFn b P = 4 := by rw [hset]; simp
  have h2 : n₂ ∈ (Finset.Icc 1 (P - 1)).filter fun b => nFn b P = 4 := by rw [hset]; simp
  rw [Finset.mem_filter, Finset.mem_Icc] at h1 h2
  exact ⟨n₁, n₂, hne, ⟨h1.1.1, h1.1.2, h1.2⟩, ⟨h2.1.1, h2.1.2, h2.2⟩⟩

/-- **`page129.jpg`, right.** "… such that P = F((n₁⁴ − 1)/(n₁² − 1)) = F((n₂⁴ − 1)/(n₂² − 1))
⇒ P = F(n₁² + 1) = F(n₂² + 1)"; and above it, "P = F((a⁴ − b⁴)/(a² − b²)) = F(a² + b²)".

*Faithfulness: FAITHFUL, DETAIL ADDED. `P` divides `n⁴ − 1 = (n² − 1)(n² + 1)` and not `n² − 1`, because 4
is the least exponent; so it divides `n² + 1`.* -/
theorem dvd_sq_add_one_of_nFn_four {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (h4 : nFn m P = 4) :
    P ∣ m ^ 2 + 1 := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h0 => hm (h0 ▸ dvd_zero P))
  have hsq : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm0
  have h1 : m ^ 4 % P = 1 := by
    rw [← h4]
    exact pow_nFn_mod hP hm
  have h2 : P ∣ m ^ 4 - 1 := dvd_sub_one_of_mod_eq_one hP.one_lt h1
  have hfac : m ^ 4 - 1 = (m ^ 2 - 1) * (m ^ 2 + 1) := by
    obtain ⟨t, ht⟩ : ∃ t, m ^ 2 = t + 1 := ⟨m ^ 2 - 1, by omega⟩
    have e : m ^ 4 = (m ^ 2) ^ 2 := by ring
    rw [e, ht, Nat.add_sub_cancel]
    apply Nat.sub_eq_of_eq_add
    ring
  rw [hfac] at h2
  rcases (Nat.Prime.dvd_mul hP).mp h2 with h | h
  · exfalso
    have h3 : m ^ 2 % P = 1 := mod_eq_one_of_dvd_sub_one hP.one_lt (Nat.pow_pos hm0) h
    exact pow_mod_ne_one_of_lt_nFn (by norm_num) (by rw [h4]; norm_num) h3
  · exact h

/-- **`page129.jpg`, right.** "Thus if P = 4k+1, there are always two natural nos. a and b such that
P = F(a² + b²)": here with `b = 1`, as in the notebook's next lines.

In modern words: `−1` is a quadratic residue of a prime `4k + 1` (the first supplement to the law of
quadratic reciprocity; Euler).

*Faithfulness: FAITHFUL.* -/
theorem exists_sq_add_one {P k : ℕ} (hP : P.Prime) (hk : P = 4 * k + 1) :
    ∃ m, 1 ≤ m ∧ m ≤ P - 1 ∧ P ∣ m ^ 2 + 1 := by
  obtain ⟨n₁, -, -, ⟨h1, h2, h3⟩, -⟩ := two_numbers_of_order_four hP hk
  have hnd : ¬ P ∣ n₁ := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  exact ⟨n₁, h1, h2, dvd_sq_add_one_of_nFn_four hP hnd h3⟩

/-- **`page129.jpg`, "Another important hypothesis … An indirect proof".** "If (4k+1, k ∈ W) is a prime
no. P, then P = p² + q², p, q ∈ W. It is the converse of property (2). An indirect proof: If P = 4k+1, it
follows that 4 = F(P−1) … there are always two natural nos. a and b such that P = F(a² + b²). Hence, P is
of the form p² + q², p, q ∈ W, as follows from property (1)."

**Fermat's theorem on sums of two squares** (Fermat 1640; first proof Euler 1749).

*Faithfulness: GAP FILLED. The reduction is the notebook's and is correct: `P = F(m² + 1)` with `m < P`
(`exists_sq_add_one`), and `P` then divides `m² + 1` exactly once (a detail the notebook does not check),
so property (1) applies. But property (1) is not proved in the notebook, and the library's proof of it
uses this very theorem. The honest summary: the notebook reduces the theorem to property (1), as Euler
did, and does not prove property (1).* -/
theorem fermat_two_squares {P k : ℕ} (hP : P.Prime) (hk : P = 4 * k + 1) :
    ∃ p q, P = p ^ 2 + q ^ 2 := by
  obtain ⟨m, hm1, hmP, hdvd⟩ := exists_sq_add_one hP hk
  have h2 := hP.two_le
  -- m² + 1 = P·t with 0 < t < P, so P divides m² + 1 exactly once
  obtain ⟨t, ht⟩ := hdvd
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
  have htP : t < P := by
    by_contra hge
    have h1 : P * P ≤ P * t := Nat.mul_le_mul_left P (not_lt.mp hge)
    have h3 : m ^ 2 + 1 < P * P := by
      have hm' : m + 1 ≤ P := by omega
      nlinarith
    omega
  have hndt : ¬ P ∣ t := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ht0) htP
  have hodd : Odd ((m ^ 2 + 1 ^ 2).factorization P) := by
    rw [one_pow, ht, Nat.factorization_mul hP.ne_zero ht0]
    simp [hP.factorization_self, Nat.factorization_eq_zero_of_not_dvd hndt]
  exact prop_1 rfl hP hodd

/-! ## The M-series (`page129.jpg` right, and lines 5363–5372) -/

/-- **`page129.jpg`, right.** "We can see that (m² + 1)/P, if P = F(m² + 1), is = M_m + 1. Proof: We know
M_(R_n) = (R_n·m − R_(n+1))/P. Now R₂ = m ∴ M_m = (m² − R₃)/P. Now, when ᵐN_P = 4, R₁ + R₃ = P ⇒ 1 + R₃ = P
⇒ R₃ = P − 1 ∴ M_m = (m² − (P−1))/P = (m² + 1)/P − 1 ∴ (m² + 1)/P = M_m + 1."

`M_m` is the quotient of `m·m` by `P` (Volume 1, Chapter 3; here the page counts the remainders from
`R₁ = 1`).

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's reason: `m²` leaves remainder `P − 1`. `P` need not
be prime, only greater than 1.* -/
theorem quotient_eq_M_add_one {P m : ℕ} (hP : 1 < P) (h : P ∣ m ^ 2 + 1) :
    (m ^ 2 + 1) / P = Ch3.M m P m + 1 := by
  obtain ⟨t, ht⟩ := h
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at ht)
  -- m·m = P(t − 1) + (P − 1)
  have hmm : m * m = P * (t - 1) + (P - 1) := by
    have h1 : P * (t - 1) + P = P * t := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel ht0]
    have h2 : m * m = m ^ 2 := (sq m).symm
    omega
  unfold Ch3.M
  rw [ht, Nat.mul_div_cancel_left _ (by omega), hmm, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt (by omega)]
  omega

/-- **`page129.jpg`, right, last line.** "∴ Inevitably M_m is a perfect square (acc. to prop (1))."

**False.** `41 = F(32² + 1)` (`1025 = 25·41`) and `M₃₂ = 24`, which is not a square. It holds for every
prime `4k + 1` below 41 (`P = 5, 13, 17, 29, 37`), which is presumably where the belief came from: there
`(m² + 1)/P` is one of `1, 2, 5, 10, 17, 26`, each a square plus one. Property (1) only says that
`(m² + 1)/P` is a sum of two squares. -/
theorem M_not_square : 41 ∣ 32 ^ 2 + 1 ∧ Ch3.M 32 41 32 = 24 ∧ ¬ IsSquare (24 : ℕ) := by
  refine ⟨by norm_num, by decide, ?_⟩
  rintro ⟨r, hr⟩
  have h1 : r ≤ 4 := by nlinarith
  interval_cases r <;> omega

/-- The cases where the claim does hold: all `m` with `P = F(m² + 1)` for the primes `4k + 1` below 41. -/
theorem M_square_small :
    Ch3.M 2 5 2 = 0 ^ 2 ∧ Ch3.M 3 5 3 = 1 ^ 2 ∧ Ch3.M 5 13 5 = 1 ^ 2 ∧ Ch3.M 8 13 8 = 2 ^ 2
      ∧ Ch3.M 4 17 4 = 0 ^ 2 ∧ Ch3.M 13 17 13 = 3 ^ 2 ∧ Ch3.M 12 29 12 = 2 ^ 2
      ∧ Ch3.M 17 29 17 = 3 ^ 2 ∧ Ch3.M 6 37 6 = 0 ^ 2 ∧ Ch3.M 31 37 31 = 5 ^ 2 := by
  decide

/-- **Notebook line 5364 (`page128.jpg`, right).** "Now, if P = F(m² + 1) ⇒ P = F((P−m)² + 1)."

*Faithfulness: STATEMENT ONLY (no reason is written; it is `(P − m)² ≡ m²`).* -/
theorem dvd_complement {P m : ℕ} (hm : m ≤ P) (h : P ∣ m ^ 2 + 1) : P ∣ (P - m) ^ 2 + 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, P = m + d := ⟨P - m, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have e : (m + d) * (m + d) + (m ^ 2 + 1) = d ^ 2 + 1 + (m + d) * (2 * m) := by ring
  have h1 : (m + d) ∣ (m + d) * (m + d) + (m ^ 2 + 1) := dvd_add (dvd_mul_right _ _) h
  rw [e] at h1
  exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp h1

/-- **Notebook lines 5365–5369 (`page128.jpg`, right).** "Now, acc. to formula M_(P−m) = P − 2m + M_m."

*Faithfulness: STATEMENT ONLY. The "formula" is quoted; it follows from `quotient_eq_M_add_one` for `m`
and for `P − m`. Written without subtraction: `M_(P−m) + 2m = P + M_m`.* -/
theorem M_complement {P m : ℕ} (hP : 1 < P) (hm : m ≤ P) (h : P ∣ m ^ 2 + 1) :
    Ch3.M (P - m) P (P - m) + 2 * m = P + Ch3.M m P m := by
  have h1 := quotient_eq_M_add_one hP h
  have hc := dvd_complement hm h
  have h2 := quotient_eq_M_add_one hP hc
  obtain ⟨t, ht⟩ := h
  obtain ⟨s, hs⟩ := hc
  rw [ht, Nat.mul_div_cancel_left _ (by omega)] at h1
  rw [hs, Nat.mul_div_cancel_left _ (by omega)] at h2
  -- (P − m)² + 1 = m² + 1 + P(P − 2m), so s + 2m = t + P
  obtain ⟨d, rfl⟩ : ∃ d, P = m + d := ⟨P - m, by omega⟩
  rw [Nat.add_sub_cancel_left] at hs h2 ⊢
  have key : (m + d) * (s + 2 * m) = (m + d) * (t + (m + d)) := by
    have e1 : (m + d) * (s + 2 * m) = (d ^ 2 + 1) + (m + d) * (2 * m) := by rw [mul_add, ← hs]
    have e2 : (m + d) * (t + (m + d)) = (m ^ 2 + 1) + (m + d) * (m + d) := by rw [mul_add, ← ht]
    rw [e1, e2]
    ring
  have h3 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m + d) key
  omega

/-! ## "If pq = m² + n² and q = a² + b², then p is a ₂T²" (lines 5377–5388; `page128.jpg`, right) -/

/-- **Notebook lines 5379–5382.** "Proof: pq = m² + n² ⇒ p(a² + b²) = m² + n² ⇒ m = ax + by, n = ay − bx,
where p = x² + y² ∴ p(a² + b²) = (ax + by)² + (ay − bx)². Simplifying, we will get x = (am − bn)/(a² + b²),
y = (an + bm)/(a² + b²)." (On the page the two numerators read `am + bn` and `an − bm`; with the page's
own `m = ax + by`, `n = ay − bx` the signs are as written here.)

What the computation shows: these two *fractions* have squares adding up to `p`.

*Faithfulness: FAITHFUL, for what it proves. The notebook concludes "Since values of x and y can be found
out, p is a ₂T²"; that needs `x` and `y` to be whole numbers, which is not shown (see `quotient_two_squares`).* -/
theorem rational_solution {p a b m n : ℚ} (hq : a ^ 2 + b ^ 2 ≠ 0)
    (h : p * (a ^ 2 + b ^ 2) = m ^ 2 + n ^ 2) :
    ((a * m - b * n) / (a ^ 2 + b ^ 2)) ^ 2 + ((a * n + b * m) / (a ^ 2 + b ^ 2)) ^ 2 = p := by
  rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hq)]
  linear_combination (-(a ^ 2 + b ^ 2)) * h

/-- The other direction of the same computation: if `p = x² + y²` then `pq` is the sum of the squares of
`ax + by` and `ay − bx`. -/
theorem product_two_squares (a b x y : ℤ) :
    (x ^ 2 + y ^ 2) * (a ^ 2 + b ^ 2) = (a * x + b * y) ^ 2 + (a * y - b * x) ^ 2 := by
  ring

/-- **Notebook lines 5377–5378 and 5387 (`page128.jpg`, right).** "If pq = m² + n² and q = a² + b², then p
is a ₂T²."

True for all positive whole numbers. For a prime `q` this is Euler's lemma (1749), where one shows that
one of `am ± bn` is a multiple of `q`; for general `q` it follows from the full two-squares theorem.

*Faithfulness: GAP FILLED. The notebook's computation gives fractions `x`, `y` (`rational_solution`); that
they can be taken whole is the missing step. Filled from the library (`Nat.eq_sq_add_sq_iff`): a prime
`4k + 3` divides `pq` and `q` to even powers, hence `p` to an even power.* -/
theorem quotient_two_squares {p q : ℕ} (hq : q ≠ 0) (hpq : ∃ m n, p * q = m ^ 2 + n ^ 2)
    (hq2 : ∃ a b, q = a ^ 2 + b ^ 2) : ∃ x y, p = x ^ 2 + y ^ 2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact ⟨0, 0, by norm_num⟩
  rw [Nat.eq_sq_add_sq_iff] at hpq hq2 ⊢
  intro r hr hr4
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have h1 := hpq r (Nat.mem_primeFactors.mpr ⟨hrp, hrd.mul_right q, mul_ne_zero hp.ne' hq⟩) hr4
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hrp, Nat.factorization_mul hp.ne' hq] at h1
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hrp]
  by_cases hrq : r ∣ q
  · have h2 := hq2 r (Nat.mem_primeFactors.mpr ⟨hrp, hrq, hq⟩) hr4
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ hrp] at h2
    simp only [Finsupp.coe_add, Pi.add_apply] at h1
    exact (Nat.even_add.mp h1).mpr h2
  · simpa [Nat.factorization_eq_zero_of_not_dvd hrq] using h1

/-- **Notebook line 5388.** "Conversely if q is ₂T² and P is not ₂T² then Pq is not ₂T²."

*Faithfulness: FAITHFUL. The same statement, turned round.* -/
theorem product_not_two_squares {p q : ℕ} (hq : q ≠ 0) (hq2 : ∃ a b, q = a ^ 2 + b ^ 2)
    (hp : ¬ ∃ x y, p = x ^ 2 + y ^ 2) : ¬ ∃ m n, p * q = m ^ 2 + n ^ 2 :=
  fun h => hp (quotient_two_squares hq h hq2)

/-! ## "Proof of prop (1). By reductio ad absurdum" (lines 5345–5359; `page128.jpg`, left) -/

/-- **Notebook lines 5351–5352.** "Now let r be ₂T₁² = x² + y² ∴ Pqr = (ax + by)² + (ay − bx)² =
(ay + bx)² + (ax − by)² = ₂T₂²": the product of two sums of two squares is a sum of two squares in two
ways.

The identity of Diophantus, Brahmagupta and Fibonacci.

*Faithfulness: FAITHFUL (the identity; that the two ways are different is assumed by the notebook and is
not always so, e.g. when `b = 0`).* -/
theorem two_ways (a b x y : ℤ) :
    (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) = (a * x + b * y) ^ 2 + (a * y - b * x) ^ 2
      ∧ (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) = (a * y + b * x) ^ 2 + (a * x - b * y) ^ 2 := by
  constructor <;> ring

/-- **The step of the proof that fails (notebook lines 5347–5350 and 5354–5355).** "If we assume none of
P and q are of form m² + n², then Pq = ₂T₁² [a sum of two squares in one way only]. Since if
Pq = a² + b² = c² + d², we can easily find that P = (…)² + (…)²", and later "But Pqr = P(qr), where P and
qr are not of form m² + n² ∴ P(qr) = ₂T₁² and not ₂T₂²."

The claim "if neither factor is a sum of two squares, the product is a sum of two squares in at most one
way" is false when the second factor is composite, and the proof applies it to the composite `qr`:
`3` and `195` are not sums of two squares, and `3·195 = 585 = 24² + 3² = 21² + 12²`.

(For two *primes* the claim is true: two different representations of `Pq` give, by Euler's
factorization method, `P` and `q` as sums of two squares. The formula for this on the page,
"P = ((a ± c)/(b ± d))² + ((a ∓ c)/(b ± d))²", could not be read with certainty.) -/
theorem claim_one_way_false :
    (¬ ∃ x y : ℕ, 3 = x ^ 2 + y ^ 2) ∧ (¬ ∃ x y : ℕ, 195 = x ^ 2 + y ^ 2)
      ∧ 3 * 195 = 24 ^ 2 + 3 ^ 2 ∧ 3 * 195 = 21 ^ 2 + 12 ^ 2 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · rintro ⟨x, y, h⟩
    have h1 : x ≤ 1 := by nlinarith
    have h2 : y ≤ 1 := by nlinarith
    interval_cases x <;> interval_cases y <;> omega
  · rintro ⟨x, y, h⟩
    have h1 : x ≤ 13 := by nlinarith
    have h2 : y ≤ 13 := by nlinarith
    interval_cases x <;> interval_cases y <;> omega

end Rediscovery.V2.TwoSquaresProof
