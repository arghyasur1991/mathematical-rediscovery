import Mathlib
import Rediscovery.Volume1.Ch4_Sec8_9_PrimeCapacity

/-!
# Volume 3, lines 5430–5460: "Chapter 9 Contd.", a bound for the error of the prime-counting estimate

Notebook: `diary/volume_3/advanced_mathematics.md` lines 5430–5460.

## What the passage does

Chapter 9 (line 3302) starts from Volume 1's estimate of the number of primes up to `x`,
`P(x) ≈ x(1 − 1/P₁)…(1 − 1/P_m) + P(√x)` (`P₁, …, P_m` the primes up to `√x`, `m = P(√x)`), and calls the error
`f(x)`: `f(x) + P(x) = xΠ(1 − 1/Pᵢ) + P(√x)` (line 3307). This passage bounds the error:

  "Result: `|1 − P(√x) + f(x)| < 2^{P(√x) − 1}`".

The proof writes the count as the alternating sum of whole parts
`x − Σ[x/Pᵢ] + Σ[x/PᵢPⱼ] − …` (Legendre's inclusion–exclusion sum), replaces each whole part `[y]` by
`y` or `y − 1` according to its sign, and counts the terms of each sign: `ᵐC₁ + ᵐC₃ + … = 2^{m−1}`.

**That argument is right, and it is formalized as it stands** (`alternating_floor_bound`): the alternating
sum differs from `xΠ(1 − 1/Pᵢ)` by less than `2^{m−1}`. It is the standard bound for the error of Legendre's
sieve.

**Two slips.** (1) The page sets `π(x)` itself equal to the alternating sum. Volume 1 (line 1269, exact
and proved there) has `π(x) = (the sum) + m − 1`: the sum counts 1 and the primes above `√x` only. (2) In
the next line the page puts `π(x) = xΠ + m − 1 − f(x)`, where the definition of line 3307 gives
`xΠ + m − f(x)`. With slip (1) put right and the definition kept, the argument gives `|f(x) − 1| < 2^{m−1}`
(`result_corrected`), not `|f(x) + 1 − m| < 2^{m−1}`. The Result as stated is false at `x = 4`
(`result_as_stated_fails_at_four`: the left side is exactly 1).

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `P(x)`, from this page on `π(x)` | the number of primes up to `x` | `primeCapacity a` (Volume 1; `= Nat.primeCounting a`) |
| `P₁, …, P_m`, `m = π(√x)` | the primes up to `√x` | `smallPrimes a` (Volume 1), `#(smallPrimes a)` |
| `[y]` | whole part | `⌊y⌋` |
| `ᵐC_r` | binomial coefficient | counted as subsets with `r` elements |
| `x − Σ[x/Pᵢ] + Σ[x/PᵢPⱼ] − …` | Legendre's sum | `legendreSum x s` |
| `f(x)` | `xΠ(1 − 1/Pᵢ) + π(√x) − π(x)` | `fdev a` |
-/

namespace Rediscovery.V3.LegendreBound4826

open Finset
open Rediscovery.V1.Ch4

/-- **Notebook line 5437.** "x − Σ[x/Pᵢ] + Σ[x/PᵢPⱼ] − …": one term for every set `t` of the numbers `Pᵢ`,
with sign `(−1)^{#t}`. -/
noncomputable def legendreSum (x : ℝ) (s : Finset ℕ) : ℤ :=
  ∑ t ∈ s.powerset, (-1) ^ #t * ⌊x / ∏ p ∈ t, (p : ℝ)⌋

/-- **Notebook line 5441.** "Now y − 1 < [y] ≤ y or [y] ≤ y, −[y] < 1 − y; −[y] ≥ −y, [y] > y − 1."

*Faithfulness: FAITHFUL.* -/
theorem floor_bounds (y : ℝ) :
    y - 1 < ⌊y⌋ ∧ (⌊y⌋ : ℝ) ≤ y ∧ -(⌊y⌋ : ℝ) < 1 - y ∧ -y ≤ -(⌊y⌋ : ℝ) := by
  have h1 := Int.sub_one_lt_floor y
  have h2 := Int.floor_le y
  refine ⟨h1, h2, by linarith, by linarith⟩

/-- **Notebook lines 5449–5450.** "= ᵐC₁ + ᵐC₃ + … + x(1 − 1/P₁)…(1 − 1/P_m)": the terms without the whole
parts add up to the product. `x(1 − 1/P₁)…(1 − 1/P_m) = x − Σ x/Pᵢ + Σ x/PᵢPⱼ − …`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the page takes the expansion of the product for granted).* -/
theorem prod_expansion (x : ℝ) (s : Finset ℕ) :
    x * ∏ p ∈ s, (1 - 1 / (p : ℝ)) = ∑ t ∈ s.powerset, (-1) ^ #t * (x / ∏ p ∈ t, (p : ℝ)) := by
  have e : ∏ p ∈ s, (1 - 1 / (p : ℝ)) = ∏ p ∈ s, (-(1 / (p : ℝ)) + 1) :=
    prod_congr rfl fun p _ => by ring
  rw [e, prod_add, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_const_one, mul_one, prod_neg]
  simp only [one_div, prod_inv_distrib]
  ring

/-- The signs `(−1)^{#t}` over all subsets of a non-empty set add up to `0`: `(1 − 1)ᵐ = 0`. -/
theorem sum_signs {s : Finset ℕ} (hs : s.Nonempty) : ∑ t ∈ s.powerset, (-1 : ℝ) ^ #t = 0 := by
  have h := sum_powerset_neg_one_pow_card (x := s)
  simp only [hs.ne_empty, ↓reduceIte] at h
  exact_mod_cast h

/-- **Notebook lines 5449–5450: "ᵐC₁ + ᵐC₃ + … = 2^{m−1}".** The number of subsets with an odd number of
elements, counted here as the sum of `(1 − (−1)^{#t})/2`.

*Faithfulness: FAITHFUL, DETAIL ADDED (stated without reason: half of `(1+1)ᵐ − (1−1)ᵐ`).* -/
theorem count_odd {s : Finset ℕ} (hs : s.Nonempty) :
    ∑ t ∈ s.powerset, (1 - (-1 : ℝ) ^ #t) / 2 = 2 ^ (#s - 1) := by
  rw [← sum_div, sum_sub_distrib, sum_signs hs, sum_const, card_powerset]
  have hc : #s = (#s - 1) + 1 := by have := hs.card_pos; omega
  nth_rewrite 1 [hc]
  rw [pow_succ]
  simp

/-- **Notebook line 5456: "ᵐC₀ + ᵐC₂ + … = 2^{m−1}"** (used for the bound from below). -/
theorem count_even {s : Finset ℕ} (hs : s.Nonempty) :
    ∑ t ∈ s.powerset, (1 + (-1 : ℝ) ^ #t) / 2 = 2 ^ (#s - 1) := by
  rw [← sum_div, sum_add_distrib, sum_signs hs, sum_const, card_powerset]
  have hc : #s = (#s - 1) + 1 := by have := hs.card_pos; omega
  nth_rewrite 1 [hc]
  rw [pow_succ]
  simp

/-- **Notebook lines 5448–5460, the argument of the page.** "∴ [sum] < x + (ᵐC₁ − Σ x/Pᵢ) + Σ x/PᵢPⱼ + (ᵐC₃ −
Σ x/PᵢPⱼP_k) + … = ᵐC₁ + ᵐC₃ + … + x(1 − 1/P₁)…(1 − 1/P_m) = 2^{m−1} + xΠ(1 − 1/Pᵢ) … Also, [sum] > (x − ᵐC₀)
− Σ x/Pᵢ + (Σ x/PᵢPⱼ − ᵐC₂) + … = xΠ(1 − 1/Pᵢ) − 2^{m−1}":

the alternating sum of whole parts differs from `xΠ(1 − 1/Pᵢ)` by less than `2^{m−1}`.

For any real `x` and any non-empty set `s` of whole numbers; that the `Pᵢ` are primes is not used.

Classical: the error term of Legendre's sieve (Legendre 1808).

*Faithfulness: FAITHFUL. Each whole part is replaced by `y` or `y − 1` according to the sign of its term
(`floor_bounds`), and the terms of each sign are counted (`count_odd`, `count_even`). The page writes
`π(x)` for the sum; see `result_corrected` for what the sum is.* -/
theorem alternating_floor_bound {s : Finset ℕ} (hs : s.Nonempty) (x : ℝ) :
    |(legendreSum x s : ℝ) - x * ∏ p ∈ s, (1 - 1 / (p : ℝ))| < 2 ^ (#s - 1) := by
  rw [prod_expansion, legendreSum]
  push_cast
  rw [← sum_sub_distrib]
  -- each term lies between −(1 + (−1)^{#t})/2 and (1 − (−1)^{#t})/2
  have hterm : ∀ t ∈ s.powerset,
      -((1 + (-1 : ℝ) ^ #t) / 2) ≤ (-1 : ℝ) ^ #t * ⌊x / ∏ p ∈ t, (p : ℝ)⌋ - (-1) ^ #t * (x / ∏ p ∈ t, (p : ℝ))
      ∧ (-1 : ℝ) ^ #t * ⌊x / ∏ p ∈ t, (p : ℝ)⌋ - (-1) ^ #t * (x / ∏ p ∈ t, (p : ℝ)) ≤ (1 - (-1 : ℝ) ^ #t) / 2
      ∧ (Odd #t → (-1 : ℝ) ^ #t * ⌊x / ∏ p ∈ t, (p : ℝ)⌋ - (-1) ^ #t * (x / ∏ p ∈ t, (p : ℝ))
          < (1 - (-1 : ℝ) ^ #t) / 2)
      ∧ (Even #t → -((1 + (-1 : ℝ) ^ #t) / 2)
          < (-1 : ℝ) ^ #t * ⌊x / ∏ p ∈ t, (p : ℝ)⌋ - (-1) ^ #t * (x / ∏ p ∈ t, (p : ℝ))) := by
    intro t _
    obtain ⟨h1, h2, -, -⟩ := floor_bounds (x / ∏ p ∈ t, (p : ℝ))
    rcases Nat.even_or_odd #t with he | ho
    · rw [he.neg_one_pow]
      refine ⟨by linarith, by linarith, fun ho => absurd he (Nat.not_even_iff_odd.mpr ho), fun _ => by linarith⟩
    · rw [ho.neg_one_pow]
      refine ⟨by linarith, by linarith, fun _ => by linarith, fun he => absurd he (Nat.not_even_iff_odd.mpr ho)⟩
  obtain ⟨a, ha⟩ := hs
  rw [abs_lt]
  constructor
  · -- from below: the empty set is a term of even size
    rw [← count_even ⟨a, ha⟩, ← sum_neg_distrib]
    exact sum_lt_sum (fun t ht => (hterm t ht).1)
      ⟨∅, empty_mem_powerset s, (hterm ∅ (empty_mem_powerset s)).2.2.2 (by simp)⟩
  · -- from above: a set with one element is a term of odd size
    rw [← count_odd ⟨a, ha⟩]
    have hmem : ({a} : Finset ℕ) ∈ s.powerset := mem_powerset.mpr (singleton_subset_iff.mpr ha)
    exact sum_lt_sum (fun t ht => (hterm t ht).2.1) ⟨{a}, hmem, (hterm {a} hmem).2.2.1 (by simp)⟩

/-! ## What the alternating sum counts -/

/-- **Legendre's identity (the notebook's line 5437, put right).** The numbers `n ≤ a` divisible by none
of the primes in `s` are counted by the alternating sum `a − Σ[a/Pᵢ] + Σ[a/PᵢPⱼ] − …`.

Classical: Legendre's formula `Φ(a, m) = Σ_{d ∣ P₁…P_m} μ(d)⌊a/d⌋` (1808); the principle of inclusion and
exclusion.

*Faithfulness: STATEMENT ONLY. The page writes the sum down as known ("∴ π(x) = x − Σ[x/Pᵢ] + …"), and for
`π(x)`, which it is not. Proved here by multiplying out `Π(1 − [Pᵢ ∣ n])` and summing over `n`.* -/
theorem coprime_count_expansion (a : ℕ) (s : Finset ℕ) (hprime : ∀ p ∈ s, p.Prime) :
    (#{n ∈ Icc 1 a | ∀ p ∈ s, ¬ p ∣ n} : ℤ) = ∑ t ∈ s.powerset, (-1) ^ #t * ((a / ∏ p ∈ t, p : ℕ) : ℤ) := by
  have h1 : (#{n ∈ Icc 1 a | ∀ p ∈ s, ¬ p ∣ n} : ℤ)
      = ∑ n ∈ Icc 1 a, ∏ p ∈ s, (-(if p ∣ n then (1 : ℤ) else 0) + 1) := by
    rw [natCast_card_filter]
    refine sum_congr rfl fun n _ => ?_
    have e : ∀ p ∈ s, (-(if p ∣ n then (1 : ℤ) else 0) + 1) = if ¬ p ∣ n then 1 else 0 := by
      intro p _
      split_ifs <;> simp
    rw [prod_congr rfl e, prod_boole]
  have h2 : ∀ n, ∏ p ∈ s, (-(if p ∣ n then (1 : ℤ) else 0) + 1)
      = ∑ t ∈ s.powerset, (-1) ^ #t * (if (∏ p ∈ t, p) ∣ n then (1 : ℤ) else 0) := by
    intro n
    rw [prod_add]
    refine sum_congr rfl fun t ht => ?_
    rw [prod_const_one, mul_one, prod_neg, prod_boole]
    have hiff : (∀ p ∈ t, p ∣ n) ↔ (∏ p ∈ t, p) ∣ n :=
      ⟨fun h => prod_primes_dvd n (fun p hp => (hprime p (mem_powerset.mp ht hp)).prime) h,
        fun h p hp => (dvd_prod_of_mem _ hp).trans h⟩
    simp only [hiff]
  rw [h1]
  simp_rw [h2]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sum]
  congr 1
  rw [← natCast_card_filter, ← Nat.Ioc_filter_dvd_card_eq_div a (∏ p ∈ t, p)]
  congr 2

/-- The same sum with whole parts of real quotients: `legendreSum`. -/
theorem legendreSum_natCast (a : ℕ) (s : Finset ℕ) :
    legendreSum (a : ℝ) s = ∑ t ∈ s.powerset, (-1) ^ #t * ((a / ∏ p ∈ t, p : ℕ) : ℤ) := by
  unfold legendreSum
  refine sum_congr rfl fun t _ => ?_
  rw [← Nat.cast_prod, Int.floor_div_natCast, Int.floor_natCast, Int.natCast_div]

/-- **What the alternating sum is: `π(a) − π(√a) + 1`, not `π(a)`.** Volume 1's exact formula (line 1269,
`Rediscovery.V1.Ch4.legendre_formula`: "P_n[a] = ₐC_(P₁P₂…P_m) + m − 1") with the inclusion–exclusion sum
for the count of numbers coprime to `P₁…P_m`.

*Faithfulness: CORRECTED. Line 5437 has "π(x) = x − Σ[x/Pᵢ] + Σ[x/PᵢPⱼ] − …"; for `x = 10` the sum is
`10 − 5 − 3 + 1 = 3` and `π(10) = 4`.* -/
theorem legendreSum_eq {a : ℕ} (ha : 1 ≤ a) :
    (primeCapacity a : ℤ) + 1 = legendreSum (a : ℝ) (smallPrimes a) + #(smallPrimes a) := by
  have hprime : ∀ p ∈ smallPrimes a, p.Prime := fun p hp => (mem_filter.mp hp).2.1
  have h := legendre_formula ha
  have hcount : partialC a (∏ p ∈ smallPrimes a, p) = #{n ∈ Icc 1 a | ∀ p ∈ smallPrimes a, ¬ p ∣ n} := by
    unfold partialC
    congr 1
    refine filter_congr fun n _ => ?_
    rw [Nat.coprime_prod_right_iff]
    refine forall₂_congr fun p hp => ?_
    rw [Nat.coprime_comm, (hprime p hp).coprime_iff_not_dvd]
  rw [legendreSum_natCast, ← coprime_count_expansion a _ hprime, ← hcount]
  exact_mod_cast h

/-- The check of the previous statement at `x = 10`: the alternating sum is 3, and there are 4 primes. -/
theorem line_4830_fails_at_ten :
    smallPrimes 10 = {2, 3} ∧ (10 : ℤ) - 10 / 2 - 10 / 3 + 10 / 6 = 3 ∧ primeCapacity 10 = 4 := by
  decide

/-! ## The Result -/

/-- **Notebook line 3307 (Chapter 9), the deviation `f`.** "f(a) + P(a) = aΠ(1 − 1/Pᵢ) + P(√a)". -/
noncomputable def fdev (a : ℕ) : ℝ :=
  a * ∏ p ∈ smallPrimes a, (1 - 1 / (p : ℝ)) + #(smallPrimes a) - primeCapacity a

/-- **Notebook lines 5431 and 5460, the Result, corrected.** For `a ≥ 4`, with `m = π(√a)`:

  `|π(a) − π(√a) + 1 − aΠ(1 − 1/Pᵢ)| < 2^{π(√a) − 1}`, that is, `|f(a) − 1| < 2^{m−1}`.

*Faithfulness: CORRECTED. The page's argument (`alternating_floor_bound`), with the alternating sum
identified correctly (`legendreSum_eq`). The page states `|1 − P(√x) + f(x)| < 2^{P(√x)−1}`.* -/
theorem result_corrected {a : ℕ} (ha : 4 ≤ a) : |fdev a - 1| < 2 ^ (#(smallPrimes a) - 1) := by
  have hne : (smallPrimes a).Nonempty :=
    ⟨2, mem_filter.mpr ⟨mem_Icc.mpr ⟨by norm_num, by omega⟩, by norm_num, by omega⟩⟩
  have hb := alternating_floor_bound hne (a : ℝ)
  have he := legendreSum_eq (a := a) (by omega)
  have he' : (legendreSum (a : ℝ) (smallPrimes a) : ℝ)
      = (primeCapacity a : ℝ) + 1 - #(smallPrimes a) := by
    have : ((primeCapacity a : ℤ) + 1 : ℝ) = ((legendreSum (a : ℝ) (smallPrimes a) + #(smallPrimes a) : ℤ) : ℝ) := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) he
    push_cast at this
    linarith
  rw [he'] at hb
  unfold fdev
  rw [abs_sub_comm] at hb
  convert hb using 2
  ring

/-- **The Result as stated is false at `x = 4`.** There `m = π(2) = 1`, the only prime up to `√4` is 2,
`xΠ = 4·(1 − 1/2) = 2`, `π(4) = 2`, so `f(4) = 2 + 1 − 2 = 1` and `|1 − m + f| = 1`, which is not less than
`2^{m−1} = 1`. (The same happens at `x = 6` and `x = 8`.) -/
theorem result_as_stated_fails_at_four :
    smallPrimes 4 = {2} ∧ primeCapacity 4 = 2 ∧ fdev 4 = 1 ∧
      ¬ (|1 - (#(smallPrimes 4) : ℝ) + fdev 4| < 2 ^ (#(smallPrimes 4) - 1)) := by
  have hs : smallPrimes 4 = {2} := by decide
  have hp : primeCapacity 4 = 2 := by decide
  have hf : fdev 4 = 1 := by
    unfold fdev
    rw [hs, hp]
    norm_num
  refine ⟨hs, hp, hf, ?_⟩
  rw [hf, hs]
  norm_num

end Rediscovery.V3.LegendreBound4826
