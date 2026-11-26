import Rediscovery.Volume1.Ch4_Sec5_7_Tendencies

/-!
# Volume 1, Chapter 4, §4.8–4.9: prime capacity; the approximate method; primes between consecutive squares

Diary: `diary/volume_1/math_research_diary.md` lines 1255–1343 (pages 38–40), written early 2005. Pages 38–39
were checked against the scans.

Diary notation used in this file:

| Diary | Meaning | Lean |
|---|---|---|
| `P_n[a]`, "prime capacity of a" | the number of primes `≤ a` (the prime-counting function `π(a)`) | `primeCapacity a` |
| `P₁, P₂, …, P_m` | the primes up to `√a`; `m = P_n[√a]` | `smallPrimes a` |
| `ₐC_(P₁P₂…P_m)` | the numbers `≤ a` coprime to `P₁P₂…P_m` (partial coprime tendency, §4.6) | `partialC a (∏ p ∈ smallPrimes a, p)` |
| `C.R.[n]` | coprime ratio `C_n / n` | `CR n` |
| `≈` | "approximately equal" | not a Lean relation: see below |

**What is exact and what is an estimate.** The diary's formula `P_n[a] = ₐC_(P₁…P_m) + m − 1` is exact; it is
Legendre's formula (1808) and is proved here (`legendre_formula`). The next step replaces `ₐC_(P₁…P_m)` by
`a (1 − 1/P₁)…(1 − 1/P_m)`, using the "almost proportional" rule of §4.6. That is an estimate with no
error bound in the diary; it is recorded as a definition (`primeCapacityEstimate`), and its error is
identified exactly (`primeCapacity_sub_estimate`), not bounded.

**§4.9 is not formalized as a theorem.** "There must be at least one prime no. between two consecutive
squares" is Legendre's conjecture, an open problem. The diary's argument subtracts two estimates and treats
the result as exact. This file contains the correct statements that the argument uses, an exact
reformulation of the question (`primes_between_squares_eq_coprimes`), and a checked example showing that the
inference "the estimate is positive, so the count is positive" is not valid for the kind of count involved
(`no_coprime_in_87_consecutive`).

Each result names the diary lines it follows and says how faithful the Lean proof is.
-/

namespace Rediscovery.V1.Ch4

/-! ## §4.8 Prime capacity (page 38) -/

/-- **Diary line 1256, the prime capacity `P_n[a]`.** "Total number of prime numbers (excluding 1) before a
no 'a' is called the prime capacity of a. If a is prime, a is included." The number of primes `≤ a`. -/
def primeCapacity (a : ℕ) : ℕ := ((Finset.Icc 1 a).filter Nat.Prime).card

/-- The prime capacity is the prime-counting function `π(a)` of the library. -/
theorem primeCapacity_eq_primeCounting (a : ℕ) : primeCapacity a = Nat.primeCounting a := by
  unfold primeCapacity Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, h2⟩, hp⟩
    exact ⟨by omega, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨⟨hp.pos, by omega⟩, hp⟩

/-- **Diary line 1257: the statement is false.** "Since prime numbers less than a are coprime to a, ∴ P_n[a] ≤
C_a for all a." (Checked on the page: this is what is written.) The reason given overlooks the primes that are
factors of `a`: they are less than `a` and not coprime to it. Smallest counterexample `a = 6`: the primes up
to 6 are 2, 3, 5, so `P_n[6] = 3`, but `C_6 = 2`.

(The inequality fails exactly for `a = 6, 12, 18, 24, 30, 42, 60` among all `a ≤ 200000`: checked by
computer, not in Lean.) -/
theorem primeCapacity_le_C_false : primeCapacity 6 = 3 ∧ C 6 = 2 := by decide

/-- **Diary line 1257, corrected.** The diary's reason is right for the primes that are not factors of `a`:
they are coprime to `a`. So is the number 1, which is not a prime. Counting gives
`P_n[a] + 1 ≤ C_a + (number of different prime factors of a)`, for `a ≥ 1`. For `a` prime this is
`P_n[a] ≤ C_a`, the diary's inequality.

*Faithfulness: CORRECTED. Counterexample to the diary's statement: `primeCapacity_le_C_false`. The proof is
the diary's reason, applied only to the primes that do not divide `a`.* -/
theorem primeCapacity_add_one_le {a : ℕ} (ha : 1 ≤ a) :
    primeCapacity a + 1 ≤ C a + a.primeFactors.card := by
  -- T: the primes up to a
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (Finset.Icc 1 a).filter Nat.Prime := ⟨_, rfl⟩
  have hTcard : primeCapacity a = T.card := by rw [hT]; rfl
  -- split them into factors of a and non-factors of a
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun p => p ∣ a)
  -- the ones that are factors of a are the prime factors of a
  have hdiv : (T.filter fun p => p ∣ a) = a.primeFactors := by
    ext p
    simp only [hT, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_, hp⟩, hpa⟩
      exact ⟨hp, hpa, by omega⟩
    · rintro ⟨hp, hpa, _⟩
      exact ⟨⟨⟨hp.pos, Nat.le_of_dvd (by omega) hpa⟩, hp⟩, hpa⟩
  -- "prime numbers less than a are coprime to a": true for the non-factors; and 1 is coprime to a
  have hsub : insert 1 (T.filter fun p => ¬ p ∣ a)
      ⊆ (Finset.Icc 1 a).filter fun n => Nat.Coprime n a := by
    intro n hn
    rw [Finset.mem_insert] at hn
    rcases hn with rfl | hn
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ha⟩, one_coprime a⟩
    · simp only [hT, Finset.mem_filter] at hn
      exact Finset.mem_filter.mpr
        ⟨hn.1.1, ((prime_coprime_iff_not_multiple hn.1.2 a).mpr hn.2).symm⟩
  have h1 : (1 : ℕ) ∉ T.filter fun p => ¬ p ∣ a := by
    intro h
    simp only [hT, Finset.mem_filter] at h
    exact Nat.not_prime_one h.1.2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem h1, ← C_eq_card_Icc] at hcard
  rw [hdiv] at hsplit
  omega

/-! ## §4.8 (i) The method: Legendre's formula, exact (page 38) -/

/-- **Diary line 1263.** "If P is the greatest prime no. before √a, then P² < a. Any greater prime no. has
its square greater than a. Therefore, multiples of a greater prime no. is also a multiple of at least one
prime no. less than √a."

Read for numbers up to `a`: if `n ≤ a` is a multiple of a prime `q` with `q² > a`, and `n` is not `q`
itself, then `n` has a prime factor `p` with `p² ≤ a`.

The diary gives no reason for "therefore". The reason: `n = q·c` with `1 < c`, and `c < q` because
`q·q > a ≥ n`; any prime factor `p` of `c` has `p·p ≤ c·q = n ≤ a`. The proof does not use that `q` is
prime, so the statement is kept for any `q` with `q² > a`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's statement; the cofactor argument behind "therefore" is
supplied.* -/
theorem exists_small_prime_factor {a q n : ℕ} (hqa : a < q * q) (hn0 : 0 < n)
    (hn : n ≤ a) (hqn : q ∣ n) (hne : n ≠ q) : ∃ p, p.Prime ∧ p * p ≤ a ∧ p ∣ n := by
  -- n = q·c
  obtain ⟨c, rfl⟩ := hqn
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hn0
  have hc1 : c ≠ 1 := by
    rintro rfl
    simp at hne
  -- c < q, since q·q > a ≥ q·c
  have hcq : c < q := by
    by_contra h
    have hle : q * q ≤ q * c := Nat.mul_le_mul_left q (Nat.le_of_not_lt h)
    omega
  -- a prime factor p of c
  refine ⟨c.minFac, Nat.minFac_prime hc1, ?_, Dvd.dvd.mul_left (Nat.minFac_dvd c) q⟩
  have hle : c.minFac ≤ c := Nat.minFac_le (Nat.pos_of_ne_zero hc0)
  calc c.minFac * c.minFac ≤ c * q := Nat.mul_le_mul hle (hle.trans hcq.le)
    _ = q * c := mul_comm c q
    _ ≤ a := hn

/-- **Diary line 1268.** "∴ All nos. less than a which are coprime to (P₁P₂…P_m) are prime nos. due to the
reason given above." (Apart from 1, which the diary subtracts in the next line.) The primes `P₁, …, P_m` are
the primes `p` with `p² ≤ a`.

This is the principle of the sieve of Eratosthenes.

*Faithfulness: FAITHFUL, DETAIL ADDED. "Due to the reason given above" is written out: a prime factor `q`
of `n` is not one of the `Pᵢ`, so `q² > a`; if `n` were not `q` itself, the previous result would give `n`
a factor among the `Pᵢ`.* -/
theorem prime_of_coprime_small_primes {a n : ℕ} (h1 : 1 < n) (hn : n ≤ a)
    (hcop : ∀ p, p.Prime → p * p ≤ a → Nat.Coprime n p) : n.Prime := by
  -- take a prime factor q of n
  have hq : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hqn : n.minFac ∣ n := Nat.minFac_dvd n
  -- no Pᵢ is a factor of n
  have hnot : ∀ p, p.Prime → p * p ≤ a → ¬ p ∣ n := by
    intro p hp hpa hpn
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (hcop p hp hpa).symm hpn)
  -- so q is "a greater prime": its square is greater than a
  have hqa : a < n.minFac * n.minFac := by
    by_contra h
    exact hnot _ hq (Nat.le_of_not_lt h) hqn
  -- n is a multiple of q; if n were not q, some Pᵢ would be a factor of n
  by_contra hnp
  have hne : n ≠ n.minFac := by
    intro h
    apply hnp
    rw [h]
    exact hq
  obtain ⟨p, hp, hpa, hpn⟩ := exists_small_prime_factor hqa (by omega) hn hqn hne
  exact hnot p hp hpa hpn

/-- **Diary line 1267, the primes `P₁, P₂, …, P_m` "less than √a".** The primes `p` with `p² ≤ a`. A prime
equal to `√a` is included, as the diary's convention for `P_n[·]` requires ("if a is prime, a is included");
without it the formula below would be wrong for `a` the square of a prime. -/
def smallPrimes (a : ℕ) : Finset ℕ := (Finset.Icc 1 a).filter fun p => p.Prime ∧ p * p ≤ a

/-- **Diary line 1267.** "Let P_n[√a] = m": the number of these primes is the prime capacity of the whole
part of `√a`. -/
theorem card_smallPrimes (a : ℕ) : (smallPrimes a).card = primeCapacity (Nat.sqrt a) := by
  unfold smallPrimes primeCapacity
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, hp, hpp⟩
    exact ⟨⟨h1, Nat.le_sqrt.mpr hpp⟩, hp⟩
  · rintro ⟨⟨h1, h2⟩, hp⟩
    have hpp : p * p ≤ a := Nat.le_sqrt.mp h2
    exact ⟨⟨h1, le_trans (Nat.le_mul_self p) hpp⟩, hp, hpp⟩

/-- Coprime to the product `P₁P₂…P_m` means coprime to each `Pᵢ`. -/
theorem coprime_prod_smallPrimes_iff {a n : ℕ} :
    Nat.Coprime n (∏ p ∈ smallPrimes a, p) ↔ ∀ p, p.Prime → p * p ≤ a → Nat.Coprime n p := by
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro h p hp hpa
    exact h p (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.pos, le_trans (Nat.le_mul_self p) hpa⟩, hp, hpa⟩)
  · intro h p hp
    obtain ⟨_, hp', hpa⟩ := Finset.mem_filter.mp hp
    exact h p hp' hpa

/-- **Diary line 1269, the exact formula.** "Hence P_n[a] = ₐC_(P₁P₂…P_m) + m − 1. Subtracting 1, since 1 is
not a prime no." Written without subtraction: `P_n[a] + 1 = ₐC_(P₁…P_m) + m`.

This is **Legendre's formula** `π(a) = Φ(a, m) + m − 1`, `m = π(√a)` (Legendre, *Essai sur la théorie des
nombres*, 2nd ed., 1808), the counting form of the sieve of Eratosthenes. It is exact.

The numbers up to `a` coprime to `P₁…P_m` are 1 and the primes greater than `√a`; the primes up to `a` are
those and `P₁, …, P_m`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's derivation. Made explicit: every prime greater than `√a`
is coprime to the product (the diary only argues that the coprime numbers are primes), and the primes
`P₁, …, P_m` themselves are the `m` that are added back.* -/
theorem legendre_formula {a : ℕ} (ha : 1 ≤ a) :
    primeCapacity a + 1 = partialC a (∏ p ∈ smallPrimes a, p) + (smallPrimes a).card := by
  -- T: the primes up to a
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (Finset.Icc 1 a).filter Nat.Prime := ⟨_, rfl⟩
  have hTcard : primeCapacity a = T.card := by rw [hT]; rfl
  -- they are P₁, …, P_m and the greater primes
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun p => p * p ≤ a)
  have hsmall : (T.filter fun p => p * p ≤ a) = smallPrimes a := by
    ext p
    simp only [hT, smallPrimes, Finset.mem_filter]
    tauto
  -- the numbers up to a coprime to P₁…P_m are 1 and the greater primes
  have hcop : ((Finset.Icc 1 a).filter fun n => Nat.Coprime n (∏ p ∈ smallPrimes a, p))
      = insert 1 (T.filter fun p => ¬ p * p ≤ a) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_insert, hT, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hc⟩
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · left
        exact h.symm
      · right
        rw [coprime_prod_smallPrimes_iff] at hc
        -- "all nos. less than a which are coprime to (P₁P₂…P_m) are prime nos."
        have hprime : n.Prime := prime_of_coprime_small_primes h h2 hc
        refine ⟨⟨⟨h1, h2⟩, hprime⟩, fun hnn => ?_⟩
        -- and n is not one of the Pᵢ, because n is not coprime to itself
        have hn1 := (Nat.coprime_self n).mp (hc n hprime hnn)
        omega
    · rintro (rfl | ⟨⟨⟨h1, h2⟩, hprime⟩, hbig⟩)
      · exact ⟨⟨le_rfl, ha⟩, one_coprime _⟩
      · refine ⟨⟨h1, h2⟩, ?_⟩
        rw [coprime_prod_smallPrimes_iff]
        intro p hp hpa
        -- two different primes are coprime
        exact (Nat.coprime_primes hprime hp).mpr (by rintro rfl; exact hbig hpa)
  have h1 : (1 : ℕ) ∉ T.filter fun p => ¬ p * p ≤ a := by
    intro h
    simp only [hT, Finset.mem_filter] at h
    exact Nat.not_prime_one h.1.2
  have hpartial : partialC a (∏ p ∈ smallPrimes a, p)
      = (T.filter fun p => ¬ p * p ≤ a).card + 1 := by
    unfold partialC
    rw [hcop, Finset.card_insert_of_notMem h1]
  rw [hsmall] at hsplit
  omega

/-- The formula in the diary's form, with `m = P_n[√a]`: `P_n[a] + 1 = ₐC_(P₁…P_m) + P_n[√a]`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The previous result with `m` written as the diary writes it.* -/
theorem legendre_formula' {a : ℕ} (ha : 1 ≤ a) :
    primeCapacity a + 1 = partialC a (∏ p ∈ smallPrimes a, p) + primeCapacity (Nat.sqrt a) := by
  rw [legendre_formula ha, card_smallPrimes]

/-- A check of the formula at `a = 100`: the primes up to 10 are 2, 3, 5, 7 (product 210); 22 numbers up to
100 are coprime to 210; and `22 + 4 − 1 = 25` is the number of primes up to 100. -/
theorem legendre_formula_at_100 :
    smallPrimes 100 = {2, 3, 5, 7} ∧ partialC 100 210 = 22 ∧ primeCapacity 100 = 25 := by decide

/-! ## §4.8 (i) The approximation (pages 38–39) -/

/-- **Diary lines 1270–1273, the approximate value.** "Approximate value of ₐC_(P₁…P_m)
= a ((P₁−1)/P₁)((P₂−1)/P₂)…((P_m−1)/P_m) ∴ P_n[a] = n ≈ a ((P₁−1)/P₁)…((P_m−1)/P_m) + m − 1."

This is a number the diary computes, not a theorem. It is an estimate: the diary gives no bound for the
error and says itself that the accuracy decreases as `a` grows. (Line 1277 then drops the `− 1`.) -/
def primeCapacityEstimate (a : ℕ) : ℚ :=
  a * ∏ p ∈ smallPrimes a, (1 - 1 / (p : ℚ)) + (smallPrimes a).card - 1

/-- The product `(1 − 1/P₁)…(1 − 1/P_m)` is the coprime ratio `C.R.[P₁P₂…P_m]`; this is how §4.9 writes it
(`r`). From the product formula of §4.4. -/
theorem CR_prod_smallPrimes (a : ℕ) :
    CR (∏ p ∈ smallPrimes a, p) = ∏ p ∈ smallPrimes a, (1 - 1 / (p : ℚ)) := by
  have hprime : ∀ p ∈ smallPrimes a, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hne : (∏ p ∈ smallPrimes a, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hprime p hp).ne_zero
  rw [CR_eq_prod_primeFactors hne, Nat.primeFactors_prod hprime]

/-- **Where the approximation enters, exactly.** The error of the diary's estimate of `P_n[a]` is the error
of the "almost proportional" rule of §4.6 for the number `P₁P₂…P_m` at `b = a`, and nothing else:

`P_n[a] − (estimate) = ₐC_(P₁…P_m) − a·C.R.[P₁…P_m]`.

So any statement about how good the estimate is must be a statement about how evenly the numbers coprime to
`P₁…P_m` are spread up to `a`. Here `a` is far smaller than the period `P₁…P_m`, the case in which
§4.6 itself says the count "can only be approximately calculated". -/
theorem primeCapacity_sub_estimate {a : ℕ} (ha : 1 ≤ a) :
    (primeCapacity a : ℚ) - primeCapacityEstimate a
      = partialC a (∏ p ∈ smallPrimes a, p) - partialEstimate a (∏ p ∈ smallPrimes a, p) := by
  have h : ((primeCapacity a + 1 : ℕ) : ℚ)
      = ((partialC a (∏ p ∈ smallPrimes a, p) + (smallPrimes a).card : ℕ) : ℚ) := by
    rw [legendre_formula ha]
  push_cast at h
  rw [primeCapacityEstimate, partialEstimate, CR_prod_smallPrimes]
  linarith

/-- The estimate at `a = 100`: `100 · (1/2)(2/3)(4/5)(6/7) + 4 − 1 = 181/7 ≈ 25.86`, against the true value
25. -/
theorem primeCapacityEstimate_at_100 : primeCapacityEstimate 100 = 181 / 7 := by
  have hs : smallPrimes 100 = {2, 3, 5, 7} := by decide
  rw [primeCapacityEstimate, hs]
  norm_num [Finset.prod_insert, Finset.card_insert_of_notMem]

/-! ## §4.9 "There must be at least one prime no. between two consecutive squares" (pages 39–40)

**NOT FORMALIZED as a theorem.** This statement is Legendre's conjecture (attributed to Legendre; one of
Landau's four problems, 1912). It is an open problem. What follows are the correct steps of the
diary's argument, the exact form of the question, and a checked example of why the last step fails.
-/

/-- **Diary line 1317, Case II.** "C.R.[P₁P₂…P_q P_(q+1)] = ((P_(q+1) − 1)/P_(q+1)) · C.R.[P₁…P_q]": one
more prime `P`, not a factor of `a`, multiplies the coprime ratio by `(P − 1)/P`. Exact.

*Faithfulness: FAITHFUL. It is §4.4 (3), Case II, divided by `P·a`.* -/
theorem CR_mul_prime_of_not_dvd {P a : ℕ} (hP : P.Prime) (h : ¬ P ∣ a) (ha : a ≠ 0) :
    CR (P * a) = ((P : ℚ) - 1) / P * CR a := by
  have hPQ : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne_zero
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  rw [CR, CR, C_mul_prime_of_not_dvd' hP h, Nat.cast_mul, Nat.cast_sub hP.one_lt.le, Nat.cast_one,
    Nat.cast_mul]
  field_simp

/-- **Diary lines 1302–1306, Case I, the algebra.** From the two estimates `n ≈ r·a² + q` and
`m ≈ r·(a+1)² + q`: their difference is `r·(2a + 1)`. Exact as algebra; it is a difference of two
*estimates*, not `m − n`.

*Faithfulness: FAITHFUL. The diary's subtraction.* -/
theorem case_I_difference (r q : ℚ) (a : ℕ) :
    (r * ((a : ℚ) + 1) ^ 2 + q) - (r * (a : ℚ) ^ 2 + q) = r * (2 * a + 1) := by ring

/-- **Diary lines 1323–1327, Case II, the algebra.** From `n ≈ r·a² + q` and
`m ≈ (r·a/(a+1))·(a+1)² + q + 1 = r·a·(a+1) + q + 1`: the difference is `r·a + 1`. Exact as algebra; again
a difference of two estimates.

*Faithfulness: FAITHFUL. The diary's subtraction.* -/
theorem case_II_difference (r q : ℚ) (a : ℕ) :
    (r * a / ((a : ℚ) + 1) * ((a : ℚ) + 1) ^ 2 + q + 1) - (r * (a : ℚ) ^ 2 + q) = r * a + 1 := by
  have ha : (a : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- **The exact form of the question, for one number.** For `n` strictly between `a²` and `(a+1)²`: `n` is
prime exactly when it is coprime to every prime `p ≤ a`. This is the diary's sieve principle (line 1268)
applied to that range; it is exact. -/
theorem prime_iff_coprime_between_squares {a n : ℕ} (h1 : a ^ 2 < n) (h2 : n < (a + 1) ^ 2) :
    n.Prime ↔ ∀ p, p.Prime → p ≤ a → Nat.Coprime n p := by
  constructor
  · intro hn p hp hpa
    -- p ≤ a ≤ a² < n, so p and n are different primes
    have hle : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
    exact (Nat.coprime_primes hn hp).mpr (by omega)
  · intro hcop
    have hn1 : 1 < n := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp at h2
        omega
      · have hle : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
        omega
    apply prime_of_coprime_small_primes hn1 le_rfl
    intro p hp hpn
    apply hcop p hp
    -- p·p ≤ n < (a+1)², so p < a + 1
    by_contra hpa
    have hle : (a + 1) * (a + 1) ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
    have hsq : (a + 1) ^ 2 = (a + 1) * (a + 1) := by ring
    omega

/-- **The exact form of the question, as a count.** The primes strictly between `a²` and `(a+1)²` are
exactly the numbers there that are coprime to the product of all primes up to `a` (the library's
`primorial a`).

So §4.9 (Legendre's conjecture) is the statement that this set is never empty for `a ≥ 1`. The diary's
estimate for its size, in Case I, is `r·(2a + 1)` with `r = C.R.[P₁…P_q]`, the "almost proportional" value
for a stretch of `2a + 1` consecutive numbers. -/
theorem primes_between_squares_eq_coprimes (a : ℕ) :
    (Finset.Ioo (a ^ 2) ((a + 1) ^ 2)).filter Nat.Prime
      = (Finset.Ioo (a ^ 2) ((a + 1) ^ 2)).filter fun n => Nat.Coprime n (primorial a) := by
  apply Finset.filter_congr
  intro n hn
  rw [Finset.mem_Ioo] at hn
  rw [prime_iff_coprime_between_squares hn.1 hn.2, primorial, Nat.coprime_prod_right_iff]
  constructor
  · intro h p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    exact h p hp.2 (by omega)
  · intro h p hp hpa
    exact h p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

/-- **Why "the estimate is positive, so the count is positive" is not a valid step.** The diary's last step
(lines 1307 and 1333) is: the number of primes between the squares is approximately `r·(2a + 1) > 0`, hence
it is greater than 0. By the previous result that number is a count of numbers coprime to `P₁…P_q` in a
stretch of `2a + 1` consecutive numbers, and `r·(2a + 1)` is the "almost proportional" estimate for *any*
such stretch. For some stretches the true count is 0.

Take `a = 43`. The primes up to 43 are 2, 3, …, 43; `2a + 1 = 87`. Every one of the 87 consecutive numbers
from `11909319841073624` to `11909319841073710` has a common factor with `2·3·5·…·43`. -/
theorem no_coprime_in_87_consecutive :
    ∀ x ∈ Finset.Icc (11909319841073623 + 1) (11909319841073623 + 87),
      ¬ Nat.Coprime x (2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43) := by decide

/-- The product in the previous result is the product of all primes up to 43. -/
theorem primorial_43 : primorial 43 = 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 := by
  decide

/-- For that stretch of 87 numbers the estimate `r·(2a + 1)` is more than 12, while the true count is 0
(`no_coprime_in_87_consecutive`). So an estimate of this kind, however large, does not by itself show that
the count is positive; a bound on the error is needed, and for the stretch between two consecutive squares
no such bound is known. -/
theorem estimate_for_87_consecutive :
    (87 : ℚ) * ((1 - 1 / 2) * (1 - 1 / 3) * (1 - 1 / 5) * (1 - 1 / 7) * (1 - 1 / 11) * (1 - 1 / 13)
      * (1 - 1 / 17) * (1 - 1 / 19) * (1 - 1 / 23) * (1 - 1 / 29) * (1 - 1 / 31) * (1 - 1 / 37)
      * (1 - 1 / 41) * (1 - 1 / 43)) > 12 := by norm_num

end Rediscovery.V1.Ch4
