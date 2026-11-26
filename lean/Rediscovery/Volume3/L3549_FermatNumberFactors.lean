import Mathlib
import Rediscovery.Volume1.Ch2_Sec8_9_PrimesOfForm
import Rediscovery.Volume2.L4128_PrimitiveRoot

/-!
# Volume 3, lines 4015–4125: "A very important theorem" (the prime factors of `2^(2ⁿ) + 1`)

Notebook: `diary/volume_3/advanced_mathematics.md` lines 4015–4125.

The theorem: every prime factor `P` of the Fermat number `2^(2ⁿ) + 1` has `2^(n+1) = F(P − 1)`, that is
`P = k·2^(n+1) + 1`. This is **Euler's theorem on the factors of Fermat numbers** (Euler 1732, the result
that led him to the factor 641 of `2^32 + 1`; Lucas 1878 improved it to `k·2^(n+2) + 1` for `n ≥ 2`). In the
library: `Nat.pow_pow_add_primeFactors_one_lt`.

The notebook gives two proofs.

* The first (lines 4019–4086) is headed, in the notebook's own hand at the top of `page91.jpg`, "Not so
  good proof". Its steps (i), (ii), (iii) and the use of the theorem on HCF are correct. It then claims
  `HCF(P_i − 1, P_i′ − 1, M − 1) = 2^{m_1}` for every `i`, where `2^{m_1}` is the smallest power of 2 among
  the `P_j − 1`; the proof of that (the "Note") does not hold, and the claim is false for `2^(2⁹) + 1`
  (`hcf_claim_fails`). It also treats the Fermat number as a product of *distinct* primes. The conclusion
  can be reached from steps (i) and (ii) alone (`first_proof`).
* The second ("Aliter Proof", lines 4091–4125) is complete and correct: it is the classical argument through
  the n-function (order) of 2, done for a prime power `P^e`. It extends Volume 1, §2.9 (the starred result
  of page 20, `Ch2.fermat_number_star`), where the same argument was applied to the Fermat number itself.

| Notebook | Meaning | Lean |
|---|---|---|
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `M` | the Fermat number `2^(2ⁿ) + 1` | `2 ^ 2 ^ n + 1` |
| `P_i′` | `M / P_i` | `(2 ^ 2 ^ n + 1) / P` |
| `HCF` | highest common factor | `Nat.gcd` |
| `²N_Q` | the n-function of 2 with respect to `Q`: the least `d > 0` with `Q = F(2ᵈ − 1)` (the order of 2) | `nFn 2 Q` (Volume 1) |
| "N.A." | not admissible: a contradiction | — |
-/

namespace Rediscovery.V3.FermatNumber3549

open Rediscovery.V1 Rediscovery.V1.Ch2
open Rediscovery.V2.PrimitiveRoot (hcf_theorem)

/-! ## Helpers -/

/-- "`P = F(a − 1)`" said as "`a` leaves the same remainder as 1". -/
theorem dvd_sub_one_iff {P a : ℕ} (ha : 1 ≤ a) : P ∣ a - 1 ↔ a ≡ 1 [MOD P] := by
  rw [← Nat.modEq_iff_dvd' ha]
  exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩

/-- A Fermat number is odd, so every factor of it is odd. -/
theorem odd_of_dvd {Q n : ℕ} (h : Q ∣ 2 ^ 2 ^ n + 1) : Odd Q :=
  Odd.of_dvd_nat (Even.add_one (Nat.even_pow.mpr ⟨even_two, by positivity⟩)) h

/-- A prime factor of a Fermat number is not a factor of 2. -/
theorem not_dvd_two {P n : ℕ} (hP : P.Prime) (h : P ∣ 2 ^ 2 ^ n + 1) : ¬ P ∣ 2 := by
  intro h2
  have hP2 : P = 2 := (Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).mp h2
  have hodd := odd_of_dvd h
  rw [hP2] at hodd
  exact absurd hodd (by decide)

/-! ## The first proof (lines 4019–4086; "Not so good proof") -/

/-- **Notebook line 4034 (`page90.jpg`).** "Then we've, P_i = F(2^(M−1) − 1) … (i)", where `M = 2^(2ⁿ) + 1`.
No reason is given; it is special case (i) of Volume 1, §2.9 (page 20): the Fermat number itself is a factor
of `2^(M−1) − 1`.

*Faithfulness: FAITHFUL (Volume 1's `fermat_number_dvd`).* -/
theorem eq_i {P n : ℕ} (h : P ∣ 2 ^ 2 ^ n + 1) : P ∣ 2 ^ (2 ^ 2 ^ n + 1 - 1) - 1 :=
  h.trans (fermat_number_dvd n)

/-- **Notebook line 4035 (`page90.jpg`).** "and P_i = F(2^(P_i − 1) − 1) … (ii)": Fermat's little theorem
(Theorem 1 of Volume 1) for the base 2.

*Faithfulness: FAITHFUL (Volume 1's `theorem_1`).* -/
theorem eq_ii {P n : ℕ} (hP : P.Prime) (h : P ∣ 2 ^ 2 ^ n + 1) : P ∣ 2 ^ (P - 1) - 1 :=
  theorem_1 hP (not_dvd_two hP h)

/-- **Notebook lines 4033 and 4036–4038 (`page90.jpg`).** "let's denote P_i′ = (2^(2ⁿ) + 1)/P_i = M/P_i …
∴ P_i = F(2^(P_i − 1)(2^(M − P_i) − 1)) = F(2^(P_i(P_i′ − 1)) − 1) = F(2^(P_i′ − 1) − 1) … (iii)".

The three steps: subtract (ii) from (i); `M − P_i = P_i(P_i′ − 1)`; and `2^(P_i) ≡ 2`, so the factor `P_i`
in the exponent can be dropped.

*Faithfulness: FAITHFUL, DETAIL ADDED (the reasons for dropping the factor `2^(P_i − 1)` and the factor
`P_i` of the exponent, both Fermat's little theorem).* -/
theorem eq_iii {P n : ℕ} (hP : P.Prime) (h : P ∣ 2 ^ 2 ^ n + 1) :
    P ∣ 2 ^ ((2 ^ 2 ^ n + 1) / P - 1) - 1 := by
  have h_i : 2 ^ (2 ^ 2 ^ n + 1 - 1) ≡ 1 [MOD P] := (dvd_sub_one_iff Nat.one_le_two_pow).mp (eq_i h)
  have h_ii : 2 ^ (P - 1) ≡ 1 [MOD P] := (dvd_sub_one_iff Nat.one_le_two_pow).mp (eq_ii hP h)
  obtain ⟨P', hP'⟩ := h
  have hP'pos : 1 ≤ P' := by
    rcases Nat.eq_zero_or_pos P' with h0 | hpos
    · rw [h0, mul_zero] at hP'
      exact absurd hP' (Nat.succ_ne_zero _)
    · exact hpos
  have hdiv : (2 ^ 2 ^ n + 1) / P = P' := by
    rw [hP']
    exact Nat.mul_div_cancel_left _ hP.pos
  rw [hdiv]
  -- M − 1 = (P − 1) + P(P′ − 1)
  have hexp : 2 ^ 2 ^ n + 1 - 1 = (P - 1) + P * (P' - 1) := by
    have h1 : P * P' = P * (P' - 1) + P := by
      conv_lhs => rw [← Nat.sub_add_cancel hP'pos, Nat.mul_succ]
    have := hP.pos
    omega
  -- P = F(2^(P−1)(2^(M−P) − 1)), so P = F(2^(P(P′−1)) − 1)
  have h1 : 2 ^ (P * (P' - 1)) ≡ 1 [MOD P] := by
    have hsplit : 2 ^ (2 ^ 2 ^ n + 1 - 1) = 2 ^ (P - 1) * 2 ^ (P * (P' - 1)) := by rw [hexp, pow_add]
    calc 2 ^ (P * (P' - 1)) = 1 * 2 ^ (P * (P' - 1)) := (one_mul _).symm
      _ ≡ 2 ^ (P - 1) * 2 ^ (P * (P' - 1)) [MOD P] := h_ii.symm.mul_right _
      _ = 2 ^ (2 ^ 2 ^ n + 1 - 1) := hsplit.symm
      _ ≡ 1 [MOD P] := h_i
  -- 2^P leaves the remainder of 2
  have h2P : 2 ^ P ≡ 2 [MOD P] := by
    have hpow : 2 ^ P = 2 ^ (P - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hP.pos]
    rw [hpow]
    simpa using h_ii.mul_right 2
  -- = F(2^(P′−1) − 1)
  have h3 : 2 ^ (P' - 1) ≡ 1 [MOD P] :=
    calc 2 ^ (P' - 1) ≡ (2 ^ P) ^ (P' - 1) [MOD P] := (h2P.pow _).symm
      _ = 2 ^ (P * (P' - 1)) := (pow_mul _ _ _).symm
      _ ≡ 1 [MOD P] := h1
  exact (dvd_sub_one_iff Nat.one_le_two_pow).mpr h3

/-- **Notebook lines 4039–4040 (`page90.jpg`).** "From (ii) and (iii), we've
P_i = F(2^(HCF(P_i − 1, P_i′ − 1)) − 1)": the theorem on HCF of Volume 2 (line 4726).

*Faithfulness: FAITHFUL.* -/
theorem from_ii_iii {P n : ℕ} (hP : P.Prime) (h : P ∣ 2 ^ 2 ^ n + 1) :
    P ∣ 2 ^ Nat.gcd (P - 1) ((2 ^ 2 ^ n + 1) / P - 1) - 1 :=
  hcf_theorem (by norm_num) (eq_ii hP h) (eq_iii hP h)

/-- **Notebook lines 4043–4044 (`page90.jpg`).** "Also From (i) and (ii), we've
P_i = F(2^(HCF(M − 1, P_i − 1)) − 1)".

*Faithfulness: FAITHFUL.* -/
theorem from_i_ii {P n : ℕ} (hP : P.Prime) (h : P ∣ 2 ^ 2 ^ n + 1) :
    P ∣ 2 ^ Nat.gcd (2 ^ 2 ^ n + 1 - 1) (P - 1) - 1 :=
  hcf_theorem (by norm_num) (eq_i h) (eq_ii hP h)

/-- **Notebook line 4045 (`page90.jpg`).** "∴ P_i = F(2^(HCF(P_i − 1, P_i′ − 1, M − 1)) − 1)".

*Faithfulness: FAITHFUL.* -/
theorem from_all {P n : ℕ} (hP : P.Prime) (h : P ∣ 2 ^ 2 ^ n + 1) :
    P ∣ 2 ^ Nat.gcd (Nat.gcd (P - 1) ((2 ^ 2 ^ n + 1) / P - 1)) (2 ^ 2 ^ n + 1 - 1) - 1 :=
  hcf_theorem (by norm_num) (from_ii_iii hP h) (eq_i h)

/-- What is true of the HCF of line 4046: since `M − 1 = 2^(2ⁿ)`, it is a power of 2, and it is a factor of
`P_i − 1`. -/
theorem hcf_is_pow_two (P n : ℕ) :
    ∃ t, Nat.gcd (Nat.gcd (P - 1) ((2 ^ 2 ^ n + 1) / P - 1)) (2 ^ 2 ^ n + 1 - 1) = 2 ^ t
      ∧ 2 ^ t ∣ P - 1 := by
  obtain ⟨t, -, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show Nat.gcd (Nat.gcd (P - 1) ((2 ^ 2 ^ n + 1) / P - 1)) (2 ^ 2 ^ n + 1 - 1) ∣ 2 ^ 2 ^ n by
      have := Nat.gcd_dvd_right (Nat.gcd (P - 1) ((2 ^ 2 ^ n + 1) / P - 1)) (2 ^ 2 ^ n + 1 - 1)
      rwa [Nat.add_sub_cancel] at this)
  refine ⟨t, ht, ?_⟩
  rw [← ht]
  exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)

/-- A number that does not leave remainder 1 has a prime factor that does not leave remainder 1 (a product
of numbers that leave remainder 1 leaves remainder 1). Used for `hcf_claim_fails`. -/
theorem exists_prime_factor_not_one {N m : ℕ} (hN : N ≠ 0) (h : N % m ≠ 1 % m) :
    ∃ Q, Q.Prime ∧ Q ∣ N ∧ Q % m ≠ 1 % m := by
  by_contra hcon
  apply h
  have hall : ∀ Q, Q.Prime → Q ∣ N → Q % m = 1 % m := fun Q hQ hd =>
    by_contra fun hne => hcon ⟨Q, hQ, hd, hne⟩
  have hmap : N.primeFactorsList.map (· % m) = N.primeFactorsList.map (fun _ => 1 % m) :=
    List.map_congr_left fun Q hQ =>
      hall Q (Nat.prime_of_mem_primeFactorsList hQ) (Nat.dvd_of_mem_primeFactorsList hQ)
  rw [← Nat.prod_primeFactorsList hN, List.prod_nat_mod, hmap, List.map_const', List.prod_replicate,
    ← Nat.pow_mod, one_pow]

set_option exponentiation.threshold 600 in
/-- **Notebook lines 4046–4050 and 4066–4086: "But HCF(P_i − 1, P_i′ − 1, M − 1) = 2^{m_1} ∀ i = 1, 2, … n",
where `2^{m_1}` is "the smallest power of 2 that divides one of (P_i − 1)'s". False in general.**

For `n = 9`: `P = 2424833 = 37·2¹⁶ + 1` is a prime factor of `M = 2^(2⁹) + 1`, and
`HCF(P − 1, P′ − 1, M − 1) = 2¹⁶`. But `M` has another prime factor `Q` for which `2¹²` is not a factor of
`Q − 1`, so `m_1 ≤ 11`. (`M` has the factor `7455602825647884208337395736200454918783366342657`, which
leaves remainder `2¹¹ + 1` on division by `2¹²`; it is in fact prime, which is not needed and not checked
here.)

The claim does hold for `n = 5, 6, 7` (checked by computer), where there are two prime factors. In general
`HCF(P_i − 1, P_i′ − 1, M − 1)` is `2^{m_i}`, the power of 2 in `P_i − 1` itself (when `m_i ≤ 2ⁿ`).

*Faithfulness: not a statement of the notebook; a counterexample to its step.* -/
theorem hcf_claim_fails :
    Nat.Prime 2424833 ∧ 2424833 ∣ 2 ^ 2 ^ 9 + 1
      ∧ Nat.gcd (Nat.gcd (2424833 - 1) ((2 ^ 2 ^ 9 + 1) / 2424833 - 1)) (2 ^ 2 ^ 9 + 1 - 1) = 2 ^ 16
      ∧ ∃ Q, Q.Prime ∧ Q ∣ 2 ^ 2 ^ 9 + 1 ∧ ¬ 2 ^ 12 ∣ Q - 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have hdvd : 7455602825647884208337395736200454918783366342657 ∣ 2 ^ 2 ^ 9 + 1 := by norm_num
  obtain ⟨Q, hQ, hQd, hQm⟩ := exists_prime_factor_not_one
    (N := 7455602825647884208337395736200454918783366342657) (m := 2 ^ 12) (by norm_num) (by norm_num)
  refine ⟨Q, hQ, hQd.trans hdvd, ?_⟩
  intro h12
  apply hQm
  have h1 : 1 ≡ Q [MOD 2 ^ 12] := (Nat.modEq_iff_dvd' hQ.one_le).mpr h12
  exact h1.symm

/-- **Notebook lines 4068–4071 (`page91.jpg`), the Note.** "First if i = 1, P_1′ = (1 + 2^{m_2}a_2)
(1 + 2^{m_3}a_3)…(1 + 2^{m_n}a_n) = 1 + 2^{m_2}a_2 + 2^{m_3}k where k is odd = 1 + 2^{m_2}a′ where a′ is
odd": for two factors with odd `a_2`, `a_3` this is right when `m_2 < m_3`.

*Faithfulness: FAITHFUL for two factors with different exponents, which is the case the notebook's lines
cover.* -/
theorem note_two_factors {m₂ m₃ a₂ a₃ : ℕ} (h : m₂ < m₃) (ha₂ : Odd a₂) :
    ∃ a', Odd a' ∧ (1 + 2 ^ m₂ * a₂) * (1 + 2 ^ m₃ * a₃) = 1 + 2 ^ m₂ * a' := by
  obtain ⟨d, rfl⟩ : ∃ d, m₃ = m₂ + (d + 1) := ⟨m₃ - m₂ - 1, by omega⟩
  refine ⟨a₂ + 2 * (2 ^ d * a₃ + 2 ^ (m₂ + d) * a₂ * a₃), ?_, ?_⟩
  · exact ha₂.add_even (even_two_mul _)
  · rw [pow_add, pow_succ, pow_add]
    ring

/-- **The Note fails when two of the exponents are equal:** `(1 + 2·1)(1 + 2·1) = 9 = 1 + 2³·1`, not
`1 + 2·(odd)`. The Note also takes every prime to the first power, and (for `i ≠ 1`, "where m > m_1")
supposes that only `P_1` has the smallest exponent. In a Fermat number the smallest exponent is never
attained only once, counting a repeated prime as often as it occurs (the product of the primes leaves
remainder 1 on division by `2^(2ⁿ)`), so the case the Note proves does not occur. -/
theorem note_fails_equal_exponents :
    (1 + 2 ^ 1 * 1) * (1 + 2 ^ 1 * 1) = 1 + 2 ^ 3 * 1 ∧ ¬ ∃ a', Odd a' ∧ (9 : ℕ) = 1 + 2 ^ 1 * a' := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨a', ha', h⟩
  have : a' = 4 := by omega
  rw [this] at ha'
  exact absurd ha' (by decide)

/-- **Notebook lines 4099–4109 (`page91.jpg`), Aliter proof, the case `m_i < n`, first step.**
"∴ P_i^{e_i} = F(2^(2^{m_i}(2^{n−m_i} − 1)) + 1) (if m_i < n)": from `Q = F(2^(2ⁿ) + 1)` and
`Q = F(2^(2^m) − 1)`.

*Faithfulness: FAITHFUL, DETAIL ADDED (`2^(2ⁿ) + 1 = 2^(2ⁿ − 2^m)(2^(2^m) − 1) + 2^(2ⁿ − 2^m) + 1`).* -/
theorem aliter_lt_step {Q n m : ℕ} (hmn : m < n) (h1 : Q ∣ 2 ^ 2 ^ n + 1) (h2 : Q ∣ 2 ^ 2 ^ m - 1) :
    Q ∣ 2 ^ (2 ^ m * (2 ^ (n - m) - 1)) + 1 := by
  have hexp : 2 ^ n = 2 ^ m * (2 ^ (n - m) - 1) + 2 ^ m := by
    have h : 2 ^ n = 2 ^ m * 2 ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' hmn.le]
    have h' : 1 ≤ 2 ^ (n - m) := Nat.one_le_two_pow
    rw [h, ← Nat.mul_succ]
    congr 1
    omega
  have hsplit : 2 ^ 2 ^ n + 1
      = 2 ^ (2 ^ m * (2 ^ (n - m) - 1)) * (2 ^ 2 ^ m - 1) + (2 ^ (2 ^ m * (2 ^ (n - m) - 1)) + 1) := by
    obtain ⟨c, hc⟩ : ∃ c, 2 ^ 2 ^ m = c + 1 := ⟨2 ^ 2 ^ m - 1, by
      have : 1 ≤ 2 ^ 2 ^ m := Nat.one_le_two_pow
      omega⟩
    rw [hexp, pow_add, hc, Nat.add_sub_cancel]
    ring
  rw [hsplit] at h1
  exact (Nat.dvd_add_right (Dvd.dvd.mul_left h2 _)).mp h1

/-- **Notebook lines 4100–4102 (`page91.jpg`).** "But 2^(2^{m_i}) = P_i^{e_i}q + 1 ∴ P_i^{e_i} =
F((P_i^{e_i}q + 1)^(2^{n−m_i} − 1) + 1) = F(2) N.A."

*Faithfulness: FAITHFUL.* -/
theorem aliter_lt_NA {Q m j : ℕ} (h2 : Q ∣ 2 ^ 2 ^ m - 1) (h3 : Q ∣ 2 ^ (2 ^ m * j) + 1) : Q ∣ 2 := by
  have hx : 2 ^ 2 ^ m ≡ 1 [MOD Q] := (dvd_sub_one_iff Nat.one_le_two_pow).mp h2
  have h4 : 2 ^ (2 ^ m * j) + 1 ≡ 2 [MOD Q] := by
    rw [pow_mul]
    simpa using (hx.pow j).add_right 1
  exact (Nat.modEq_zero_iff_dvd).mp (h4.symm.trans ((Nat.modEq_zero_iff_dvd).mpr h3))

/-- **Notebook line 4099 (`page91.jpg`).** "We can see, if n = m_i, P_i^{e_i} = F(2), N.A.": a common factor
of `2^(2ⁿ) + 1` and `2^(2ⁿ) − 1` is a factor of their difference.

*Faithfulness: FAITHFUL.* -/
theorem aliter_eq_NA {Q n : ℕ} (h1 : Q ∣ 2 ^ 2 ^ n + 1) (h2 : Q ∣ 2 ^ 2 ^ n - 1) : Q ∣ 2 := by
  have h3 := Nat.dvd_sub h1 h2
  have h4 : 2 ^ 2 ^ n + 1 - (2 ^ 2 ^ n - 1) = 2 := by
    have : 1 ≤ 2 ^ 2 ^ n := Nat.one_le_two_pow
    omega
  rwa [h4] at h3

/-- **Notebook lines 4103–4110 (`page91.jpg`) and line 4064 (first proof).** "∴ m_i ≮ n and m_i ≠ n ∴ m_i >
n … ∴ m_i ≥ n+1"; and, in the first proof, "i.e. 2^(2ⁿ) + 1 = F(2^(2^{m_1}) − 1). But this is possible only
when m_1 ≥ n+1" (no reason given there): a number `Q > 2` that is a factor of `2^(2ⁿ) + 1` and of
`2^(2^m) − 1` has `m ≥ n + 1`.

*Faithfulness: FAITHFUL (the two cases of the Aliter proof).* -/
theorem exponent_gt {Q n m : ℕ} (hQ : 2 < Q) (h1 : Q ∣ 2 ^ 2 ^ n + 1) (h2 : Q ∣ 2 ^ 2 ^ m - 1) :
    n + 1 ≤ m := by
  have hNA : ¬ Q ∣ 2 := fun h => absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
  rcases Nat.lt_trichotomy m n with hlt | rfl | hgt
  · exact absurd (aliter_lt_NA h2 (aliter_lt_step hlt h1 h2)) hNA
  · exact absurd (aliter_eq_NA h1 h2) hNA
  · omega

/-- **Notebook lines 4058–4065 (`page91.jpg`), the end of the first proof, as written.** "∴ P_i =
F(2^(2^{m_1}) − 1), ∀ i ∴ P_1P_2…P_n = F(2^(2^{m_1}) − 1) (∵ P_i's are distinct) i.e. 2^(2ⁿ) + 1 =
F(2^(2^{m_1}) − 1). But this is possible only when m_1 ≥ n+1. Hence proved."

Valid as an inference: **if** every prime factor of the Fermat number is a factor of `2^(2^m) − 1`, **and**
the Fermat number is a product of distinct primes, then `m ≥ n + 1`. Neither "if" is established: the
first is the false claim of `hcf_claim_fails`; the second leaves out the exponents `e_i` of the statement
(whether every Fermat number is free of square factors is an open question; it is not claimed here).

*Faithfulness: FAITHFUL (the inference only, with its two suppositions as hypotheses).* -/
theorem first_proof_end {n m : ℕ} (hsq : Squarefree (2 ^ 2 ^ n + 1))
    (hall : ∀ P, P.Prime → P ∣ 2 ^ 2 ^ n + 1 → P ∣ 2 ^ 2 ^ m - 1) : n + 1 ≤ m := by
  have hM : 2 ^ 2 ^ n + 1 ∣ 2 ^ 2 ^ m - 1 := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    exact Finset.prod_primes_dvd _ (fun P hP => (Nat.prime_of_mem_primeFactors hP).prime)
      (fun P hP => hall P (Nat.prime_of_mem_primeFactors hP) (Nat.dvd_of_mem_primeFactors hP))
  have h2 : 2 < 2 ^ 2 ^ n + 1 := by
    have : 2 ^ 1 ≤ 2 ^ 2 ^ n := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    omega
  exact exponent_gt h2 dvd_rfl hM

/-- **The theorem by the first proof, repaired.** From the notebook's (i) and (ii), its theorem on HCF and
its "possible only when": `P = F(2^(HCF(M−1, P−1)) − 1)`; that HCF is a power of 2, say `2^t`, and a factor
of `P − 1`; `P = F(2^(2ⁿ) + 1)` and `P = F(2^(2^t) − 1)` give `t ≥ n + 1`. No use of `P′`, of the claim about
`2^{m_1}`, or of the primes being distinct.

*Faithfulness: GAP FILLED. The step "HCF(P_i − 1, P_i′ − 1, M − 1) = 2^{m_1} ∀ i" of line 4046 is false in
general and its proof (the Note) is not valid; it is replaced by the true statement that this HCF is a
power of 2 dividing `P_i − 1`. Everything used is the notebook's own.* -/
theorem first_proof {P n : ℕ} (hP : P.Prime) (h : P ∣ 2 ^ 2 ^ n + 1) : 2 ^ (n + 1) ∣ P - 1 := by
  have hgcd := from_i_ii hP h
  rw [Nat.add_sub_cancel] at hgcd
  obtain ⟨t, -, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_left (2 ^ 2 ^ n) (P - 1))
  rw [ht] at hgcd
  have hP2 : 2 < P := by
    have h2 := hP.two_le
    rcases Nat.lt_or_ge 2 P with h3 | h3
    · exact h3
    · exact absurd (show P ∣ 2 by rw [show P = 2 by omega]) (not_dvd_two hP h)
  have hle := exponent_gt hP2 h hgcd
  have h1 : 2 ^ t ∣ P - 1 := ht ▸ Nat.gcd_dvd_right (2 ^ 2 ^ n) (P - 1)
  exact (pow_dvd_pow 2 hle).trans h1

/-! ## "Aliter Proof of the theorem" (lines 4091–4125; `page91.jpg`, `page92.jpg`) -/

/-- **Notebook line 4096 (`page91.jpg`).** "Then P_i^{e_i} = F(2^(2·2ⁿ) − 1)": the Fermat number is a factor
of `2^(2^(n+1)) − 1 = (2^(2ⁿ) − 1)(2^(2ⁿ) + 1)`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the difference of two squares).* -/
theorem aliter_start {Q n : ℕ} (h : Q ∣ 2 ^ 2 ^ n + 1) : Q ∣ 2 ^ 2 ^ (n + 1) - 1 := by
  refine h.trans ?_
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ 2 ^ n = c + 1 := ⟨2 ^ 2 ^ n - 1, by
    have : 1 ≤ 2 ^ 2 ^ n := Nat.one_le_two_pow
    omega⟩
  rw [pow_succ, pow_mul, hc]
  have hsq : (c + 1) ^ 2 = c * (c + 1 + 1) + 1 := by ring
  rw [hsq, Nat.add_sub_cancel]
  exact Dvd.intro_left c rfl

/-- **Notebook lines 4093–4118 (`page91.jpg`) and the Note of line 4125 (`page92.jpg`).** "Let ²N_{P_i^{e_i}}
= 2^{m_i} (* ²N_{P_i^{e_i}} = F(2·2ⁿ), it is of the form 2^{m_i}) … ∴ m_i ≥ n+1 ∀ i"; "Note: In fact
²N_{P_i^{e_i}} = 2^{n+1} ∀ i = 1, 2, …, m (∵ P_i^{e_i} = F(2^(2ⁿ) + 1) = F(2^(2^{n+1}) − 1) and ²N ≥ n+1)":
the n-function of 2 with respect to a prime power `P^e` that is a factor of `2^(2ⁿ) + 1` is exactly
`2^(n+1)`.

In modern words: the order of 2 modulo `P^e` is `2^(n+1)`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's steps in order: the n-function is a factor of
`2·2ⁿ`, so it is `2^m`; `m < n` and `m = n` are "N.A."; so `m ≥ n + 1`, and being a factor of `2^(n+1)` it is
`2^(n+1)`. The step "the n-function is a factor of every exponent that works" is Volume 1's unstated
principle (`nFn_dvd_of_pow_mod_eq_one'`).* -/
theorem aliter_order {P e n : ℕ} (hP : P.Prime) (he : 1 ≤ e) (h : P ^ e ∣ 2 ^ 2 ^ n + 1) :
    nFn 2 (P ^ e) = 2 ^ (n + 1) := by
  have hQ1 : 1 < P ^ e := Nat.one_lt_pow (by omega) hP.one_lt
  have hodd : Odd (P ^ e) := odd_of_dvd h
  have hQ2 : 2 < P ^ e := by
    rcases Nat.lt_or_ge 2 (P ^ e) with h3 | h3
    · exact h3
    · have h2 : P ^ e = 2 := by omega
      rw [h2] at hodd
      exact absurd hodd (by decide)
  have hcop : Nat.Coprime 2 (P ^ e) := Nat.coprime_two_left.mpr hodd
  -- ²N = F(2·2ⁿ), so it is of the form 2^m
  have hmod : 2 ^ 2 ^ (n + 1) % P ^ e = 1 :=
    mod_eq_one_of_dvd_sub_one hQ1 (Nat.pow_pos (by norm_num)) (aliter_start h)
  have hd : nFn 2 (P ^ e) ∣ 2 ^ (n + 1) := nFn_dvd_of_pow_mod_eq_one' hQ1 hcop hmod
  obtain ⟨m, hm_le, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  -- i.e. P^e = F(2^(2^m) − 1)
  have h2 : P ^ e ∣ 2 ^ 2 ^ m - 1 := by
    have := (nFn_spec_of_coprime hQ1 hcop).2
    rw [hm] at this
    exact dvd_sub_one_of_mod_eq_one hQ1 this
  -- m ≮ n and m ≠ n, so m ≥ n + 1
  have hge := exponent_gt hQ2 h h2
  rw [hm, show m = n + 1 by omega]

/-- **Notebook lines 4091–4124, the theorem by the Aliter proof:** "Let 2^(2ⁿ) + 1 = P_1^{e_1}·P_2^{e_2}…
P_m^{e_m} … ∴ m_i ≥ n+1 ∀ i. Also P_i^{e_i} = F(2^(P_i^{e_i−1}(P_i − 1)) − 1) ∴ HCF(P_i^{e_i−1}(P_i − 1),
2^{m_i}) = 2^{m_i}, m_i ≥ n+1 ∴ 2^{m_i} = F(P_i − 1) (∵ P_i^{e_i−1} is odd) or 2^{n+1} = F(P_i − 1) ∀ i.
Hence proved."

*Faithfulness: FAITHFUL, DETAIL ADDED. "Also P^e = F(2^(P^{e−1}(P−1)) − 1)" is Euler's theorem for a prime
power (Volume 1, §2.9, `euler_theorem`, which Volume 1 has with a gap filled from the library). The rest is
the notebook's argument.* -/
theorem aliter {P e n : ℕ} (hP : P.Prime) (he : 1 ≤ e) (h : P ^ e ∣ 2 ^ 2 ^ n + 1) :
    2 ^ (n + 1) ∣ P - 1 := by
  have hQ1 : 1 < P ^ e := Nat.one_lt_pow (by omega) hP.one_lt
  have hodd : Odd (P ^ e) := odd_of_dvd h
  have hcop : Nat.Coprime 2 (P ^ e) := Nat.coprime_two_left.mpr hodd
  have hord := aliter_order hP he h
  -- Also P^e = F(2^(P^(e−1)(P−1)) − 1)
  have heuler : P ^ e ∣ 2 ^ (P ^ (e - 1) * (P - 1)) - 1 := by
    have := euler_theorem hQ1 hcop
    rwa [Ch4.C_eq_totient, Nat.totient_prime_pow hP (by omega)] at this
  -- ∴ HCF(P^(e−1)(P−1), 2^m) = 2^m: the n-function 2^(n+1) is a factor of P^(e−1)(P−1)
  have hdvd : 2 ^ (n + 1) ∣ P ^ (e - 1) * (P - 1) := by
    rw [← hord]
    exact nFn_dvd_of_pow_mod_eq_one' hQ1 hcop
      (mod_eq_one_of_dvd_sub_one hQ1 (Nat.pow_pos (by norm_num)) heuler)
  -- ∴ 2^m = F(P − 1) (∵ P^(e−1) is odd)
  have hPodd : Odd P := by
    have h1 : P ∣ 2 ^ 2 ^ n + 1 := (dvd_pow_self P (by omega)).trans h
    exact odd_of_dvd h1
  have hcop' : Nat.Coprime (2 ^ (n + 1)) (P ^ (e - 1)) :=
    Nat.Coprime.pow _ _ (Nat.coprime_two_left.mpr hPodd)
  exact hcop'.dvd_of_dvd_mul_left hdvd

/-- **Notebook lines 4015–4017, "A very important theorem":** "If 2^(2ⁿ) + 1 = P_1^{e_1}P_2^{e_2}…P_n^{e_n}
such that P_1, P_2, …, P_n are distinct prime nos. then 2^{n+1} = F(P_i − 1), i = 1, 2, … n."

Euler's theorem on the factors of Fermat numbers (1732).

*Faithfulness: FAITHFUL, DETAIL ADDED (the Aliter proof; see `aliter`). The first proof does not establish
it as written (see `first_proof`).* -/
theorem very_important_theorem {P n : ℕ} (hP : P.Prime) (h : P ∣ 2 ^ 2 ^ n + 1) : 2 ^ (n + 1) ∣ P - 1 :=
  aliter hP le_rfl (by rwa [pow_one])

/-- The theorem in the library's form: a prime factor of the Fermat number `Fₙ` is `k·2^(n+1) + 1`. (The
library has it as `Nat.pow_pow_add_primeFactors_one_lt`, and Lucas's sharper `k·2^(n+2) + 1` for `n > 1` as
`Nat.fermat_primeFactors_one_lt`; the sharper form is not in the notebook.) -/
theorem library_form {P n : ℕ} (hP : P.Prime) (h : P ∣ Nat.fermatNumber n) :
    ∃ k, P = k * 2 ^ (n + 1) + 1 := by
  obtain ⟨k, hk⟩ := very_important_theorem hP h
  have := hP.one_le
  exact ⟨k, by rw [mul_comm]; omega⟩

/-- The two examples known to Euler: `641 = 5·2⁷ + 1` and `6700417 = 52347·2⁷ + 1` are the prime factors of
`2^(2⁵) + 1`, and `2⁶` is a factor of both `641 − 1` and `6700417 − 1`. (A check; the notebook gives no
example.) -/
theorem example_F5 : 2 ^ 2 ^ 5 + 1 = 641 * 6700417 ∧ 2 ^ (5 + 1) ∣ 641 - 1 ∧ 2 ^ (5 + 1) ∣ 6700417 - 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end Rediscovery.V3.FermatNumber3549
