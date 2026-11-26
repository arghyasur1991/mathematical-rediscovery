import Mathlib

/-!
# Volume 2, lines 3514–3528: "Sum of all factors of a no."

Notebook: `diary/volume_2/raw_research_notebook.md` lines 3514–3528 (photograph `page87.jpg`, right page;
printed date 12 September of the year-2000 planner).

A short self-contained note: the sum of all the factors of `a = P_1^{e_1} P_2^{e_2} … P_n^{e_n}` is the product of
the sums `1 + P_i + … + P_i^{e_i}`. This is the classical formula for the divisor function `σ(a)` (in Euclid for
the special case behind perfect numbers; in general form in Descartes and Wallis, 17th century).

| Notebook | Meaning | Lean |
|---|---|---|
| `S` | "the sum of all factors" of `a` | `∑ d ∈ a.divisors, d` |
| `P_1, …, P_n ∈ P` | the prime factors of `a` | `a.primeFactors` |
| `e_i` | the exponent of `P_i` in `a` | `a.factorization p` |
| `(P^{e+1} − 1)/(P − 1)` | | the same, with `/` on `ℕ` (the division is exact) |
-/

open Finset

namespace Rediscovery.V2.SumOfFactors

/-- **Notebook line 3517.** "All factors of `P_1^{e_1}` are `1, P_1, P_1², …, P_1^{e_1}`".

*Faithfulness:* `STATEMENT ONLY`. Stated as known; from the library. -/
theorem factors_prime_pow {P : ℕ} (hP : P.Prime) (e : ℕ) :
    (P ^ e).divisors = (range (e + 1)).image (P ^ ·) := by
  rw [Nat.divisors_prime_pow hP, Finset.map_eq_image]
  rfl

/-- **Notebook line 3518.** "∴ let `S_1 = 1 + P_1 + P_1² + … + P_1^{e_1}`": the sum of the factors of a prime
power.

*Faithfulness:* `FAITHFUL`. -/
theorem S1 {P : ℕ} (hP : P.Prime) (e : ℕ) : ∑ d ∈ (P ^ e).divisors, d = ∑ i ∈ range (e + 1), P ^ i := by
  rw [Nat.divisors_prime_pow hP, Finset.sum_map]
  rfl

/-- **Notebook line 3519.** "`= (P_1^{e_1+1} − 1)/(P_1 − 1)`": the geometric sum.

*Faithfulness:* `FAITHFUL` (the sum of a geometric progression, taken as known). -/
theorem S1_closed {P : ℕ} (hP : 2 ≤ P) (e : ℕ) :
    ∑ i ∈ range (e + 1), P ^ i = (P ^ (e + 1) - 1) / (P - 1) := Nat.geomSum_eq hP (e + 1)

/-- **Notebook lines 3520–3526 (`page87.jpg`).** "Now when `a = P_1^{e_1}·P_2^{e_2}`, all factors of a are formed by
joining all factors of `P_2^{e_2}` with all factors of `P_1^{e_1}`. Hence they're
`S_2 = Σ_{m=1,n=1}^{e_1,e_2} P_1^m P_2^n = (1 + P_1 + … + P_1^{e_1})(1 + P_2 + … + P_2^{e_2})`
`= ((P_1^{e_1+1} − 1)/(P_1 − 1))((P_2^{e_2+1} − 1)/(P_2 − 1))`."

(The double sum on the page starts at `m = 1, n = 1`; it has to start at 0, as the next expression does.)

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The "joining" (every factor of `a` is, in one way only, a factor of
`P_1^{e_1}` times a factor of `P_2^{e_2}`) is asserted in the notebook; it holds because the two prime powers have
no common factor, and is taken from the library (`Nat.Coprime.sum_divisors_mul`). -/
theorem S2 {P₁ P₂ : ℕ} (h1 : P₁.Prime) (h2 : P₂.Prime) (hne : P₁ ≠ P₂) (e₁ e₂ : ℕ) :
    ∑ d ∈ (P₁ ^ e₁ * P₂ ^ e₂).divisors, d
      = (∑ i ∈ range (e₁ + 1), P₁ ^ i) * (∑ j ∈ range (e₂ + 1), P₂ ^ j) := by
  have hcop : Nat.Coprime (P₁ ^ e₁) (P₂ ^ e₂) :=
    Nat.Coprime.pow e₁ e₂ ((Nat.coprime_primes h1 h2).mpr hne)
  rw [hcop.sum_divisors_mul, S1 h1, S1 h2]

/-- The same in the closed form of line 3526. -/
theorem S2_closed {P₁ P₂ : ℕ} (h1 : P₁.Prime) (h2 : P₂.Prime) (hne : P₁ ≠ P₂) (e₁ e₂ : ℕ) :
    ∑ d ∈ (P₁ ^ e₁ * P₂ ^ e₂).divisors, d
      = ((P₁ ^ (e₁ + 1) - 1) / (P₁ - 1)) * ((P₂ ^ (e₂ + 1) - 1) / (P₂ - 1)) := by
  rw [S2 h1 h2 hne, S1_closed h1.two_le, S1_closed h2.two_le]

/-- **Notebook lines 3527–3528 (`page87.jpg`).** "In the same way, it can be proved that
`S = ((P_1^{e_1+1} − 1)/(P_1 − 1))((P_2^{e_2+1} − 1)/(P_2 − 1)) … ((P_n^{e_n+1} − 1)/(P_n − 1))`."

The formula for the sum of the divisors, `σ(a)`.

*Faithfulness:* `STATEMENT ONLY`. The notebook writes no proof for `n` primes ("in the same way": one more
prime power at a time). The product over the primes is taken from the library (`Nat.sum_divisors`, which is
proved in that way); the geometric sums are `S1_closed`. -/
theorem sum_of_factors {a : ℕ} (ha : a ≠ 0) :
    ∑ d ∈ a.divisors, d = ∏ p ∈ a.primeFactors, (p ^ (a.factorization p + 1) - 1) / (p - 1) := by
  rw [Nat.sum_divisors ha]
  apply Finset.prod_congr rfl
  intro p hp
  exact S1_closed (Nat.prime_of_mem_primeFactors hp).two_le _

/-- A check: `12 = 2²·3`, the factors `1, 2, 3, 4, 6, 12` add up to `28 = ((2³ − 1)/(2 − 1))((3² − 1)/(3 − 1))`. -/
theorem sum_of_factors_twelve :
    ∑ d ∈ (12 : ℕ).divisors, d = 28 ∧ ((2 ^ 3 - 1) / (2 - 1)) * ((3 ^ 2 - 1) / (3 - 1)) = 28 := by
  decide

end Rediscovery.V2.SumOfFactors
