import Mathlib

/-!
# Volume 3, lines 2230–2274: "Chapter 7. Zeta function" (the Euler product, two proofs)

Notebook: `diary/volume_3/advanced_mathematics.md` lines 2230–2274. The printed dates are the planner's, not
the dates of writing.

## What the chapter contains

The whole of "Chapter 7" is one definition, one remark on convergence, and one theorem with two proofs:

* the definition `ζ(x) = 1 + 1/2ˣ + 1/3ˣ + …`, written `S_x`;
* "Obviously for `x > 1`, `ζ(x)` is convergent" (no reason given);
* "A very important theorem": `S_x = 1 / [(1 − 1/2ˣ)(1 − 1/3ˣ)…(1 − 1/pˣ)…]`, the **Euler product** (Euler
  1737), "where p is a prime no. and x > 0";
* first proof: take out the multiples of 2, then of 3, then of 5, … (Euler's own proof, a sieve);
* "Aliter": expand each factor as a geometric series and multiply out (the usual textbook proof).

There is nothing else: no special values (`ζ(2) = π²/6` is neither proved nor quoted), no zeros, no
functional equation, no complex argument (`x` is a real number throughout), nothing about the distribution
of primes. Nothing in the chapter touches an open problem.

## What is and is not justified on the page

* The theorem is stated for `x > 0`. For `0 < x ≤ 1` the series does not converge (`not_summable_term`), so
  `S_x` is not a number and the statement has no meaning; the hypothesis has to be `x > 1`, which is what
  the page itself says two lines earlier for convergence. `x > 0` is what the geometric series of the
  "Aliter" needs. The corrected statement is proved here.
* First proof. Each sieve step is an exact identity between convergent series and is proved here as the
  page does it (`sieve_step`, `sieve`). The last step, "Thus upto infinity `S_x(1 − 1/2ˣ)(1 − 1/3ˣ)… = 1`",
  is a passage to the limit that the page does not justify: one needs that what is left after the `1`
  (`1/5ˣ + 1/7ˣ + …`, later `1/7ˣ + 1/11ˣ + …`) tends to `0`. It does, because it is part of the tail of a
  convergent series (`T_primesBelow_le`, `tendsto_T`); that argument is added here.
* "Aliter". The geometric series is right (`geometric`). The product of infinitely many infinite series is
  multiplied out term by term with no justification; the statement that each `1/tˣ` then occurs (once) is
  unique factorization, which the page appeals to in words. Here the finite product over the primes below
  `N` is expanded by the library's lemma on smooth numbers (`expansion`), and the passage `N → ∞` is proved
  (`tendsto_smooth`).

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `1/nˣ` | a term of the series, `x` real | `term x n` (`= 1 / (n:ℝ) ^ x`, real power; `term x 0 = 0`) |
| `ζ(x)`, `S_x` | `1 + 1/2ˣ + 1/3ˣ + …` | `S x` (`= ∑' n, term x n`); for `x > 1` it is the library's `riemannZeta x` (`S_eq_riemannZeta`) |
| the right-hand side after the primes in `s` have been taken out | sum of `1/nˣ` over the `n` with no factor in `s` | `T x s` |
| `1/∏(1 − 1/pˣ)` | product over all primes | limit of `∏ p ∈ Nat.primesBelow N, (1 − term x p)⁻¹` as `N → ∞` |
-/

namespace Rediscovery.V3.Zeta1971

open Filter Topology Finset

/-! ## The definition (lines 2232–2235) -/

/-- The term `1/nˣ` of the notebook's series. For `n = 0` and `x ≠ 0` it is `0`, so the sum may be taken
over all natural numbers. -/
noncomputable def term (x : ℝ) (n : ℕ) : ℝ := 1 / (n : ℝ) ^ x

/-- **Notebook lines 2232–2233.** "It is function ζ(x) defined as ζ(x) = 1 + 1/2ˣ + 1/3ˣ + … to ∞ … we'll
denote ζ(x) by S_x for simplicity." -/
noncomputable def S (x : ℝ) : ℝ := ∑' n : ℕ, term x n

theorem term_zero {x : ℝ} (hx : x ≠ 0) : term x 0 = 0 := by
  simp [term, Real.zero_rpow hx]

theorem term_one (x : ℝ) : term x 1 = 1 := by
  simp [term]

theorem term_nonneg (x : ℝ) (n : ℕ) : 0 ≤ term x n := by
  unfold term
  positivity

/-- `1/(mn)ˣ = (1/mˣ)(1/nˣ)`: the fact behind "the next prime no. can be taken common". -/
theorem term_mul (x : ℝ) (m n : ℕ) : term x (m * n) = term x m * term x n := by
  unfold term
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n), one_div, one_div, one_div,
    mul_inv]

/-- **Notebook line 2235.** "Obviously for x > 1, ζ(x) is convergent."

Classical: the `p`-series test (Oresme, 14th century, for `x = 1`; Cauchy's condensation test in general).

*Faithfulness: STATEMENT ONLY. The page gives no reason; taken from the library.* -/
theorem summable_term {x : ℝ} (hx : 1 < x) : Summable (term x) :=
  Real.summable_one_div_nat_rpow.mpr hx

/-- The converse, which the page does not state: the series converges **only** for `x > 1`. In particular
it does not converge for `0 < x ≤ 1`, the range that the statement of the theorem ("x > 0") adds. -/
theorem not_summable_term {x : ℝ} (hx : x ≤ 1) : ¬ Summable (term x) := fun h =>
  absurd (Real.summable_one_div_nat_rpow.mp h) (not_lt.mpr hx)

/-- The harmonic series `1 + 1/2 + 1/3 + …` does not converge: the case `x = 1` of the theorem as stated. -/
theorem not_summable_at_one : ¬ Summable (term 1) := not_summable_term le_rfl

/-- For `x > 1` the notebook's `S_x` is the Riemann zeta function of the library at the real point `x`. -/
theorem S_eq_riemannZeta {x : ℝ} (hx : 1 < x) : ((S x : ℝ) : ℂ) = riemannZeta (x : ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hx), S, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  simp [term, Complex.ofReal_cpow (Nat.cast_nonneg n)]

/-- `S_x ≥ 1`: the series starts with `1` and its terms are not negative. -/
theorem one_le_S {x : ℝ} (hx : 1 < x) : 1 ≤ S x := by
  have h := (summable_term hx).le_tsum 1 (fun j _ => term_nonneg x j)
  rwa [term_one] at h

/-! ## First proof: the sieve (lines 2242–2255) -/

/-- The numbers that are left after the multiples of the primes in `s` have been taken out: "RHS is deprived
of all previous prime nos." -/
def Surv (s : Finset ℕ) : Set ℕ := {n | n ≠ 0 ∧ ∀ p ∈ s, ¬ p ∣ n}

/-- The right-hand side at a stage of the sieve: the sum of `1/nˣ` over the numbers with no factor in `s`.
For `s = {2}` it is `1 + 1/3ˣ + 1/5ˣ + 1/7ˣ + …`, for `s = {2, 3}` it is `1 + 1/5ˣ + 1/7ˣ + 1/11ˣ + …`. -/
noncomputable def T (x : ℝ) (s : Finset ℕ) : ℝ := ∑' n : ℕ, (Surv s).indicator (term x) n

/-- Before anything is taken out, the right-hand side is `S_x`. -/
theorem T_empty {x : ℝ} (hx : x ≠ 0) : T x ∅ = S x := by
  unfold T S
  refine tsum_congr fun n => ?_
  by_cases h : n = 0
  · subst h
    simp [Surv, term_zero hx]
  · simp [Surv, h]

/-- **Notebook lines 2243–2248, one step of the sieve.** "S_x = 1 + 1/2ˣ(1 + 1/2ˣ + 1/3ˣ + …) + 1/3ˣ +
1/5ˣ + 1/7ˣ + … ∴ S_x(1 − 1/2ˣ) = 1 + 1/3ˣ + 1/5ˣ + 1/7ˣ + 1/9ˣ + … = 1 + 1/3ˣ(1 + 1/3ˣ + 1/5ˣ + 1/7ˣ + …)
+ 1/5ˣ + 1/7ˣ + 1/11ˣ + 1/13ˣ + …".

In general: if the primes in `s` have been taken out and `p` is a prime not in `s`, the terms that are left
split into the multiples of `p`, which are `1/pˣ` times the same sum, and the rest.

*Faithfulness: FAITHFUL, DETAIL ADDED. This is the page's step, for any stage; the page does it for 2 and
for 3 and says "in each case". Added: why the multiples of `p` that are left are exactly `p` times the
numbers that are left (a prime of `s` that divides `p·m` divides `m`), and that the series may be split
(they converge, `x > 1`).* -/
theorem sieve_step {x : ℝ} (hx : 1 < x) {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) {p : ℕ} (hp : p.Prime)
    (hps : p ∉ s) : T x s = term x p * T x s + T x (insert p s) := by
  have hsum := summable_term hx
  -- term by term: a term that is left is either a multiple of p, or is still left after p is taken out
  have hpt : ∀ n, (Surv s).indicator (term x) n
      = (if p ∣ n then term x p * (Surv s).indicator (term x) (n / p) else 0)
        + (Surv (insert p s)).indicator (term x) n := by
    intro n
    by_cases hpn : p ∣ n
    · obtain ⟨m, rfl⟩ := hpn
      have hpm : p * m / p = m := Nat.mul_div_cancel_left m hp.pos
      have h2 : p * m ∉ Surv (insert p s) := fun h => h.2 p (mem_insert_self p s) (dvd_mul_right p m)
      rw [ite_eq_left (dvd_mul_right p m), hpm, Set.indicator_of_notMem h2, add_zero]
      by_cases hm : m ∈ Surv s
      · have h3 : p * m ∈ Surv s := by
          refine ⟨mul_ne_zero hp.ne_zero hm.1, fun q hq hdiv => ?_⟩
          rcases ((hs q hq).dvd_mul).mp hdiv with h | h
          · exact hps (((Nat.prime_dvd_prime_iff_eq (hs q hq) hp).mp h) ▸ hq)
          · exact hm.2 q hq h
        rw [Set.indicator_of_mem h3, Set.indicator_of_mem hm, term_mul]
      · have h3 : p * m ∉ Surv s := by
          intro h
          apply hm
          refine ⟨fun h0 => h.1 (by rw [h0, mul_zero]), fun q hq hdiv =>
            h.2 q hq (dvd_mul_of_dvd_right hdiv p)⟩
        rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem hm, mul_zero]
    · rw [ite_eq_right hpn, zero_add]
      by_cases hn : n ∈ Surv s
      · have h3 : n ∈ Surv (insert p s) := by
          refine ⟨hn.1, fun q hq => ?_⟩
          rcases mem_insert.mp hq with rfl | hq
          · exact hpn
          · exact hn.2 q hq
        rw [Set.indicator_of_mem hn, Set.indicator_of_mem h3]
      · have h3 : n ∉ Surv (insert p s) := fun h => hn ⟨h.1, fun q hq => h.2 q (mem_insert_of_mem hq)⟩
        rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem h3]
  -- the multiples of p: "1/pˣ (1 + …)", the same sum again
  have hmult : ∑' n : ℕ, (if p ∣ n then term x p * (Surv s).indicator (term x) (n / p) else 0)
      = term x p * T x s := by
    have hinj : Function.Injective (fun m : ℕ => p * m) := fun a b h =>
      Nat.eq_of_mul_eq_mul_left hp.pos h
    have hsupp : Function.support
        (fun n : ℕ => if p ∣ n then term x p * (Surv s).indicator (term x) (n / p) else 0)
        ⊆ Set.range (fun m : ℕ => p * m) := by
      intro n hn
      by_contra hc
      apply hn
      have hnd : ¬ p ∣ n := fun ⟨m, hm⟩ => hc ⟨m, hm.symm⟩
      simp [hnd]
    rw [← hinj.tsum_eq hsupp]
    simp only [dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hp.pos]
    rw [tsum_mul_left]
    rfl
  have hs2 : Summable ((Surv (insert p s)).indicator (term x)) := hsum.indicator _
  have hs1 : Summable
      (fun n : ℕ => if p ∣ n then term x p * (Surv s).indicator (term x) (n / p) else 0) := by
    refine ((hsum.indicator (Surv s)).sub hs2).congr fun n => ?_
    have := hpt n
    linarith
  calc T x s = ∑' n : ℕ, ((if p ∣ n then term x p * (Surv s).indicator (term x) (n / p) else 0)
        + (Surv (insert p s)).indicator (term x) n) := tsum_congr hpt
    _ = term x p * T x s + T x (insert p s) := by rw [hs1.tsum_add hs2, hmult]; rfl

/-- **Notebook lines 2245, 2248, 2252.** "S_x(1 − 1/2ˣ) = 1 + 1/3ˣ + 1/5ˣ + …", "S_x(1 − 1/2ˣ)(1 − 1/3ˣ) =
1 + 1/5ˣ + 1/7ˣ + …", "Thus in each case, we see that RHS is deprived of all previous prime nos.": after
any finite set `s` of primes has been used, `S_x · ∏_{p ∈ s} (1 − 1/pˣ)` is the sum over the numbers with
no factor in `s`.

*Faithfulness: FAITHFUL, DETAIL ADDED ("in each case" made an induction on the set of primes used).* -/
theorem sieve {x : ℝ} (hx : 1 < x) (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) :
    S x * ∏ p ∈ s, (1 - term x p) = T x s := by
  induction s using Finset.induction_on with
  | empty => simp [T_empty (by linarith : x ≠ 0)]
  | insert p s hps ih =>
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hp : p.Prime := hs p (mem_insert_self p s)
    have hstep := sieve_step hx hs' hp hps
    rw [prod_insert hps, mul_left_comm, ih hs']
    linarith

/-- The first two stages, as on the page: `S_x(1 − 1/2ˣ)` is the sum over the odd numbers, and
`S_x(1 − 1/2ˣ)(1 − 1/3ˣ)` the sum over the numbers divisible by neither 2 nor 3. -/
theorem sieve_two_three {x : ℝ} (hx : 1 < x) :
    S x * (1 - term x 2) = T x {2} ∧ S x * ((1 - term x 2) * (1 - term x 3)) = T x {2, 3} := by
  constructor
  · have h := sieve hx {2} (by simp [Nat.prime_two])
    simpa using h
  · have h := sieve hx {2, 3} (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact Nat.prime_two
      · rw [mem_singleton.mp hq]; exact Nat.prime_three)
    rwa [prod_insert (by decide), prod_singleton] at h

/-- **Notebook line 2252 (page 52: "But 1 in RHS always stays the same").** The `1` is never taken out. -/
theorem one_le_T {x : ℝ} (hx : 1 < x) (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) : 1 ≤ T x s := by
  have hmem : (1 : ℕ) ∈ Surv s :=
    ⟨one_ne_zero, fun q hq h => (hs q hq).one_lt.ne' (Nat.dvd_one.mp h)⟩
  have h := ((summable_term hx).indicator (Surv s)).le_tsum 1
    (fun j _ => Set.indicator_nonneg (fun n _ => term_nonneg x n) j)
  rwa [Set.indicator_of_mem hmem, term_one] at h

/-- After the primes below `N` have been taken out, everything that is left apart from the `1` is at least
`N`; so the right-hand side exceeds `1` by at most the tail `1/Nˣ + 1/(N+1)ˣ + …` of the series.

**This is the step the page does not have**: it is what makes "Thus upto infinity … = 1" true. -/
theorem T_primesBelow_le {x : ℝ} (hx : 1 < x) (N : ℕ) :
    T x (Nat.primesBelow N) ≤ 1 + ∑' k : ℕ, term x (k + N) := by
  have hsum := summable_term hx
  set g : ℕ → ℝ := fun n => (if n = 1 then (1 : ℝ) else 0) + {n : ℕ | N ≤ n}.indicator (term x) n
    with hg
  have hg2 : Summable ({n : ℕ | N ≤ n}.indicator (term x)) := hsum.indicator _
  have hg1 : Summable (fun n : ℕ => if n = 1 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {1}) (fun b hb => by simp [mem_singleton.not.mp hb])
  have hle : ∀ n, (Surv (Nat.primesBelow N)).indicator (term x) n ≤ g n := by
    intro n
    have h0 : 0 ≤ g n := add_nonneg (by split_ifs <;> norm_num)
      (Set.indicator_nonneg (fun n _ => term_nonneg x n) n)
    by_cases hn : n ∈ Surv (Nat.primesBelow N)
    · rw [Set.indicator_of_mem hn]
      by_cases h1 : n = 1
      · subst h1
        have : 0 ≤ {n : ℕ | N ≤ n}.indicator (term x) 1 :=
          Set.indicator_nonneg (fun n _ => term_nonneg x n) 1
        simp only [hg, ite_true, term_one]
        linarith
      · -- the least prime factor of n was not taken out, so it is at least N
        have hmin : n.minFac.Prime := Nat.minFac_prime h1
        have hNle : N ≤ n.minFac := by
          by_contra hlt
          exact hn.2 n.minFac (Nat.mem_primesBelow.mpr ⟨not_le.mp hlt, hmin⟩) (Nat.minFac_dvd n)
        have hNn : N ≤ n := hNle.trans (Nat.minFac_le (Nat.pos_of_ne_zero hn.1))
        have hmem : n ∈ {n : ℕ | N ≤ n} := hNn
        simp only [hg, ite_eq_right h1, zero_add, Set.indicator_of_mem hmem, le_refl]
    · rw [Set.indicator_of_notMem hn]
      exact h0
  have htail : ∑' n : ℕ, {n : ℕ | N ≤ n}.indicator (term x) n = ∑' k : ℕ, term x (k + N) := by
    have h := Summable.sum_add_tsum_nat_add N hg2
    have hz : ∑ i ∈ range N, {n : ℕ | N ≤ n}.indicator (term x) i = 0 :=
      sum_eq_zero fun i hi => Set.indicator_of_notMem (by simpa using mem_range.mp hi) _
    have hshift : ∀ i : ℕ, {n : ℕ | N ≤ n}.indicator (term x) (i + N) = term x (i + N) := fun i =>
      Set.indicator_of_mem (by simp) _
    rw [hz, zero_add, tsum_congr hshift] at h
    exact h.symm
  calc T x (Nat.primesBelow N) ≤ ∑' n : ℕ, g n :=
        (hsum.indicator _).tsum_le_tsum hle (hg1.add hg2)
    _ = 1 + ∑' k : ℕ, term x (k + N) := by
        rw [hg, hg1.tsum_add hg2, tsum_ite_eq, htail]

/-- As more primes are taken out, the right-hand side tends to the `1` that "always stays the same". -/
theorem tendsto_T {x : ℝ} (hx : 1 < x) :
    Tendsto (fun N : ℕ => T x (Nat.primesBelow N)) atTop (𝓝 1) := by
  have hup : Tendsto (fun N : ℕ => 1 + ∑' k : ℕ, term x (k + N)) atTop (𝓝 1) := by
    simpa using (tendsto_sum_nat_add (term x)).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup ?_ ?_
  · intro N
    exact one_le_T hx _ fun q hq => (Nat.mem_primesBelow.mp hq).2
  · intro N
    exact T_primesBelow_le hx N

/-- **Notebook line 2253.** "Thus upto infinity S_x(1 − 1/2ˣ)(1 − 1/3ˣ)(1 − 1/5ˣ)… = 1": the product over
the primes below `N`, times `S_x`, tends to `1`.

*Faithfulness: GAP FILLED. The sieve is the page's. The passage to the limit is asserted on the page ("RHS
is deprived of all previous prime nos. … But 1 in RHS always stays the same. Thus upto infinity"): that the
terms after the `1` disappear in the limit is not argued. It is filled by `T_primesBelow_le` (those terms
are part of the tail of the convergent series), with the library's fact that the tail of a convergent
series tends to 0.* -/
theorem euler_product_sieve {x : ℝ} (hx : 1 < x) :
    Tendsto (fun N : ℕ => S x * ∏ p ∈ Nat.primesBelow N, (1 - term x p)) atTop (𝓝 1) := by
  have h := tendsto_T hx
  refine h.congr fun N => ?_
  exact (sieve hx _ fun q hq => (Nat.mem_primesBelow.mp hq).2).symm

/-- **Notebook lines 2237–2238 and 2254, "A very important theorem".** "S_x = 1/[(1 − 1/2ˣ)(1 − 1/3ˣ)…
(1 − 1/pˣ)…∞] where p is a prime no. and x > 0 … ⇒ S_x = 1/∏(1 − 1/pˣ). Hence proved."

Classical: the **Euler product** for the zeta function (Euler, 1737, by this very argument).

The infinite product is stated as the limit of the products over the primes below `N`.

*Faithfulness: CORRECTED. The page has "x > 0"; the series converges only for `x > 1`
(`not_summable_term`), so for `0 < x ≤ 1` there is no `S_x`. With `x > 1` the statement is true and is
obtained here from the page's first proof (`euler_product_sieve`).* -/
theorem euler_product {x : ℝ} (hx : 1 < x) :
    Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, (1 - term x p)⁻¹) atTop (𝓝 (S x)) := by
  have hS : S x ≠ 0 := (lt_of_lt_of_le one_pos (one_le_S hx)).ne'
  have h1 : Tendsto (fun N : ℕ => (S x)⁻¹ * (S x * ∏ p ∈ Nat.primesBelow N, (1 - term x p))) atTop
      (𝓝 ((S x)⁻¹ * 1)) := (euler_product_sieve hx).const_mul _
  have h2 : Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, (1 - term x p)) atTop (𝓝 (S x)⁻¹) := by
    rw [mul_one] at h1
    refine h1.congr fun N => ?_
    rw [inv_mul_cancel_left₀ hS]
  have h3 := h2.inv₀ (inv_ne_zero hS)
  rw [inv_inv] at h3
  refine h3.congr fun N => ?_
  rw [prod_inv_distrib]

/-- The same in the library's form: for `x > 1` the product of `(1 − p^(−x))⁻¹` over all primes is the
Riemann zeta function at `x`, which is the notebook's `S_x`. From the library; a check, not the page's
argument. -/
theorem euler_product_library {x : ℝ} (hx : 1 < x) :
    ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-(x : ℂ)))⁻¹ = ((S x : ℝ) : ℂ) := by
  rw [S_eq_riemannZeta hx]
  exact riemannZeta_eulerProduct_tprod (by simpa using hx)

/-! ## "Aliter": the geometric series (lines 2257–2274) -/

/-- **Notebook line 2257 (page 52: "We know for x > 0, 0 < 1/mˣ < 1").** For `m > 1`. -/
theorem term_pos_lt_one {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 1 < m) : 0 < term x m ∧ term x m < 1 := by
  have h1 : (1 : ℝ) < (m : ℝ) ^ x := Real.one_lt_rpow (by exact_mod_cast hm) hx
  unfold term
  constructor
  · positivity
  · rw [div_lt_one (by linarith)]
    exact h1

/-- **Notebook lines 2258–2259.** "∴ 1/(1 − 1/mˣ) = 1 + 1/mˣ + 1/m²ˣ + … + ∞ (an infinite G.P. with first
term 1 and C.R. 1/mˣ)."

*Faithfulness: FAITHFUL (the sum of an infinite geometric progression, from the library).* -/
theorem geometric {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 1 < m) :
    (1 - term x m)⁻¹ = ∑' k : ℕ, term x m ^ k := by
  obtain ⟨h0, h1⟩ := term_pos_lt_one hx hm
  exact (tsum_geometric_of_lt_one h0.le h1).symm

/-- The terms of that progression are `1/m^{kx}`, i.e. `1/(mᵏ)ˣ`. -/
theorem term_pow (x : ℝ) (m k : ℕ) : term x m ^ k = term x (m ^ k) := by
  induction k with
  | zero => simp [term_one]
  | succ k ih => rw [pow_succ, pow_succ, ih, term_mul]

/-- `n ↦ 1/nˣ` as a multiplicative map, for the library's lemma. -/
noncomputable def termHom (x : ℝ) : ℕ →* ℝ where
  toFun := term x
  map_one' := term_one x
  map_mul' := term_mul x

/-- **Notebook lines 2260–2271, the finite part.** "(1 + 1/2ˣ + 1/2²ˣ + 1/2³ˣ + …)(1 + 1/3ˣ + 1/3²ˣ + …)…
Obviously in the overall expansion every term is a result of combination of 1/2^{m₁x}, 1/3^{m₂x}, …,
1/pₙ^{mₙx}, … where mᵢ ≥ 0 ∴ That term = 1/(2^{m₁} 3^{m₂} … pₙ^{mₙ} …)ˣ. Obviously, this is the general
expression for any no. … any no. t can be expressed as product of some powers of all the prime nos.; if a
prime no. ≠ F(t), its power is 0."

For the primes below `N`: the product of their geometric series is the sum of `1/tˣ` over the numbers `t`
all of whose prime factors are below `N`.

*Faithfulness: GAP FILLED. The page multiplies out all the (infinitely many, infinite) series at once and
gives unique factorization as the reason in words. The expansion of the finite product is taken from the
library (`EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers`), whose proof is this argument
made exact.* -/
theorem expansion {x : ℝ} (hx : 1 < x) (N : ℕ) :
    ∏ p ∈ Nat.primesBelow N, (∑' k : ℕ, term x p ^ k) = ∑' t : Nat.smoothNumbers N, term x t := by
  have h := EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers (f := termHom x)
    (summable_term hx) N
  rw [← show (∑' t : Nat.smoothNumbers N, termHom x t) = ∑' t : Nat.smoothNumbers N, term x t from rfl,
    ← h]
  refine prod_congr rfl fun p hp => ?_
  exact (geometric (by linarith) (Nat.mem_primesBelow.mp hp).2.one_lt).symm

/-- **Notebook lines 2271–2273.** "Thus the overall expansion is sum of 1/tˣ where t varies from 1 to ∞
including all natural nos. = 1 + 1/2ˣ + 1/3ˣ + … ∞ = S_x": as `N` grows, the sum over the numbers with all
prime factors below `N` tends to `S_x`, because it contains every term up to `1/(N−1)ˣ`.

Not on the page as a limit; this is the missing justification. -/
theorem tendsto_smooth {x : ℝ} (hx : 1 < x) :
    Tendsto (fun N : ℕ => ∑' t : Nat.smoothNumbers N, term x t) atTop (𝓝 (S x)) := by
  have hsum := summable_term hx
  have hx0 : x ≠ 0 := by linarith
  have hlow : Tendsto (fun N : ℕ => ∑ i ∈ range N, term x i) atTop (𝓝 (S x)) :=
    hsum.hasSum.tendsto_sum_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
  · intro N
    show ∑ i ∈ range N, term x i ≤ ∑' t : Nat.smoothNumbers N, term x t
    rw [tsum_subtype (Nat.smoothNumbers N) (term x)]
    have hind : Summable ((Nat.smoothNumbers N).indicator (term x)) := hsum.indicator _
    have heq : ∑ i ∈ range N, term x i = ∑ i ∈ range N, (Nat.smoothNumbers N).indicator (term x) i := by
      refine sum_congr rfl fun i hi => ?_
      by_cases h0 : i = 0
      · subst h0
        rw [term_zero hx0]
        exact (Set.indicator_apply_eq_zero.mpr fun _ => term_zero hx0).symm
      · rw [Set.indicator_of_mem
          (Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero h0) (mem_range.mp hi))]
    rw [heq]
    exact hind.sum_le_tsum _ fun i _ => Set.indicator_nonneg (fun n _ => term_nonneg x n) i
  · intro N
    show ∑' t : Nat.smoothNumbers N, term x t ≤ S x
    rw [tsum_subtype (Nat.smoothNumbers N) (term x)]
    exact (hsum.indicator _).tsum_le_tsum
      (fun n => Set.indicator_le_self' (fun n _ => term_nonneg x n) n) hsum

/-- **Notebook lines 2257–2274, the "Aliter" as a whole.** The product of `1/(1 − 1/pˣ)` over the primes
below `N` tends to `S_x`.

*Faithfulness: GAP FILLED. The page's three steps (geometric series; multiply out; every number occurs),
with the two things it leaves out supplied: the expansion of the finite product (library, see `expansion`)
and the passage to the limit (`tendsto_smooth`).* -/
theorem euler_product_aliter {x : ℝ} (hx : 1 < x) :
    Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, (1 - term x p)⁻¹) atTop (𝓝 (S x)) := by
  refine (tendsto_smooth hx).congr fun N => ?_
  rw [← expansion hx N]
  refine prod_congr rfl fun p hp => ?_
  exact (geometric (by linarith) (Nat.mem_primesBelow.mp hp).2.one_lt).symm

end Rediscovery.V3.Zeta1971
