import Mathlib
import Rediscovery.Volume1.Defs

/-!
# Volume 2, lines 3530–3664: "the basic properties of the nos. that can be expressed as sum of two squares"

Notebook: `diary/volume_2/raw_research_notebook.md` lines 3530–3664 (photographs `page88.jpg`–`page90.jpg`;
printed dates 13–18 September of the year-2000 planner).

The Corr. is the sentence after it (see `corr_false`).

Six properties of the numbers `m = a² + b²` ("sq. sum nos."), then a proof of Prop (2). The classical results
are: the product identity (Diophantus; Brahmagupta; Fibonacci 1225); Fermat's theorem that a prime `4k + 1` is
a sum of two squares (stated by Fermat 1640, proved by Euler 1749); and the theorem that a prime factor with
an odd exponent of a sum of two squares is itself one (Euler). The notebook's Prop (6) is derived from Prop
(2), and the proof of Prop (2) given at lines 3590–3654 does not hold (see `prop_2`); the same proof is written
out again at the end of the volume (lines 5345–5359).

| Notebook | Meaning | Lean |
|---|---|---|
| "sq. sum no.", `[S]` | `m = a² + b²` with `a, b` whole numbers | `IsSqSum m` |
| `[S]_n` | a sq. sum no. "where n is the no. of ways" (line 3642) | `ways m = n` |
| `ᴾE_m` | exponent of the prime `P` in `m` | `multiplicity P m` |
| `P = F(m)` | `P` is a factor of `m` | `P ∣ m` |
| `(k R_P) N_P` | the n-function of `k` for `P` (Volume 1, §2.5): the least `n > 0` with `kⁿ` leaving remainder 1 | `Rediscovery.V1.nFn k P` |

Negative numbers appear in the product identity (`ad − bc`), so it is stated in `ℤ`.
-/

namespace Rediscovery.V2.TwoSquaresProps

open Rediscovery.V1 (nFn nFn_dvd_pred nFn_eq_orderOf)

/-- **Notebook line 3530.** "nos. that can be expressed as sum of two squares, i.e. `m = a² + b²`"; from line
3545 on, "sq. sum no.". -/
def IsSqSum (m : ℕ) : Prop := ∃ a b : ℕ, m = a ^ 2 + b ^ 2

/-- **Notebook line 3642.** "sq. sum nos. shall be symbolically written as `[S]_n` where n is the no. of ways":
the number of ways `m = a² + b²` with `a ≤ b`. -/
def ways (m : ℕ) : ℕ :=
  ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    (fun p => p.1 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = m)).card

/-! ## Prop 1: the product (lines 3532–3538) -/

/-- **Prop 1 (notebook lines 3532–3537).** "If `m = a² + b²`, `n = c² + d²` then `mn = k_1² + k_2² = k_3² + k_4²`
where `k_1 = ac + bd`, `k_2 = ad − bc`, `k_3 = ad + bc`, `k_4 = ac − bd`".

The two-squares identity (Diophantus, *Arithmetica* III.19; Brahmagupta 628; Fibonacci 1225).

*Faithfulness:* `STATEMENT ONLY`. The notebook recalls it; checked by multiplying out. -/
theorem prop_1 (a b c d : ℤ) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 ∧
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * d + b * c) ^ 2 + (a * c - b * d) ^ 2 :=
  ⟨by ring, by ring⟩

/-- **Notebook line 3537.** "if m and n are two nos. which can be represented as the sum of two squares, mn can
also be rep. as the sum of two squares".

*Faithfulness:* `FAITHFUL`. With `k_1 = ac + bd` and `k_2 = ad − bc` (its size, since it may be negative). -/
theorem prop_1_nat {m n : ℕ} (hm : IsSqSum m) (hn : IsSqSum n) : IsSqSum (m * n) := by
  obtain ⟨a, b, rfl⟩ := hm
  obtain ⟨c, d, rfl⟩ := hn
  refine ⟨a * c + b * d, Int.natAbs ((a : ℤ) * d - b * c), ?_⟩
  zify
  rw [sq_abs]
  ring

/-- **Notebook line 3538, the part that holds.** "In general, if `a_1, a_2, …, a_n` are n nos. being rep. by sum
of two squares, `a_1 a_2 … a_n` can also be rep. as that".

*Faithfulness:* `FAITHFUL, DETAIL ADDED` (induction on the number of factors). -/
theorem prod_isSqSum {ι : Type*} (s : Finset ι) (f : ι → ℕ) (h : ∀ i ∈ s, IsSqSum (f i)) :
    IsSqSum (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact prop_1_nat (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- **Notebook lines 3537–3538: "in 2 ways … in `2^{n−1}` ways".** As a count of different representations
this is **false**: for `2 = 1² + 1²` and `5 = 1² + 2²` the two expressions of Prop 1 are the same, and
`10 = 1² + 3²` in one way only. (`2`, `5` and `10` are all `[S]_1`: so "Product of two `[S]_1` is a `[S]_2`",
line 3646, fails too.) -/
theorem two_ways_coincide :
    ((1 * 1 + 1 * 2 : ℤ) = 1 * 2 + 1 * 1 ∧ ((1 : ℤ) * 2 - 1 * 1) ^ 2 = (1 * 1 - 1 * 2) ^ 2) ∧
    ways 2 = 1 ∧ ways 5 = 1 ∧ ways 10 = 1 := by
  refine ⟨⟨by norm_num, by norm_num⟩, by decide, by decide, by decide⟩

/-- **When the two ways of Prop 1 are different.** If `a, b, c, d` are positive, `a ≠ b` and `c ≠ d`, then
`(ac + bd, |ad − bc|)` and `(ad + bc, |ac − bd|)` are different pairs. This is the corrected form of "in 2
ways"; it applies to two odd primes that are sums of two squares. -/
theorem two_ways_distinct {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a ≠ b) (hcd : c ≠ d) :
    a * c + b * d ≠ a * d + b * c ∧ ((a : ℤ) * c + b * d) ^ 2 ≠ ((a : ℤ) * c - b * d) ^ 2 := by
  constructor
  · intro h
    have h' : (a : ℤ) * c + b * d = a * d + b * c := by exact_mod_cast h
    have hprod : ((a : ℤ) - b) * ((c : ℤ) - d) = 0 := by linear_combination h'
    rcases mul_eq_zero.mp hprod with h1 | h1
    · exact hab (by omega)
    · exact hcd (by omega)
  · intro h
    have h4 : (4 : ℤ) * a * b * c * d = 0 := by linear_combination h
    have hpos : (0 : ℤ) < 4 * a * b * c * d := by positivity
    omega

/-! ## Prop 2: prime factors (lines 3542–3546; proof at lines 3590–3654) -/

/-- **Prop 2 (notebook lines 3542–3546), with its footnote.** "Converse of (1). If `m = a² + b²`, and P is a prime
factor of m. Then `P = c² + d²`, `(c, d ∈ W)`, i.e. all prime factors of a sq. sum nos. are also sq. sum nos.
* `ᴾE_m` must be odd."

True with the footnote (Euler, 1749: a prime that divides a sum of two squares to an odd power is a sum of two
squares).

**The notebook's proof (lines 3590–3654) is not valid.** In order:
1. "`Pq = (a² + b²)/P^{2k}` ⇒ `Pq = c² + d²` (from prop (5))": Prop (5) divides `a` and `b` by `c`, which needs
   `P^k` to divide both (see `prop_5_div`).
2. "let `n = c² + d²` ∴ There'll be a no. k such that `n = F(k² + 1)`": needs `c`, `d` without a common factor
   (`dvd_sq_add_one_of_coprime`, `dvd_sq_add_one_false`).
3. "⇒ `(k R_P) N_P = 4` … `P = 4k + 1`": right for odd `P` (`four_dvd_pred`). It shows `P` is of the form
   `4k + 1`, not yet that `P` is a sum of two squares; that is Prop (6), which the notebook derives from Prop
   (2).
4. "If `q = r² + s²` then we can easily find `P = a_1² + b_1²` … Solving (i) and (ii)": the solution is in
   fractions (`solving_i_ii`, `solving_i_ii_not_whole`).
5. "if `Pq = a² + b² = c² + d²` … then P is also a sq-sum no.": false (`two_reps_claim_false`).
6. "Product of two `[S]_1` is a `[S]_2`": false (`two_ways_coincide`).

*Faithfulness:* `STATEMENT ONLY`. Proved from the library: the description of the sums of two squares by their
prime factors (`Nat.eq_sq_add_sq_iff`) and Fermat's theorem (`Nat.Prime.sq_add_sq`). -/
theorem prop_2 {m P : ℕ} (hP : P.Prime) (hm : IsSqSum m) (hodd : Odd (multiplicity P m)) :
    IsSqSum P := by
  have := Fact.mk hP
  by_contra hcon
  -- otherwise P is of the form 4k + 3
  have h3 : P % 4 = 3 := by
    by_contra h
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq h
    exact hcon ⟨a, b, hab.symm⟩
  have hpos : 0 < multiplicity P m := hodd.pos
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [multiplicity_zero_right] at hpos
    exact lt_irrefl _ hpos
  have hmem : P ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hP, dvd_of_multiplicity_pos hpos, hm0⟩
  have heven := (Nat.eq_sq_add_sq_iff.mp hm) P hmem h3
  rw [Nat.padicValNat_def] at heven
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- A number is not a sum of two squares when no pair of numbers up to its square root gives it. -/
theorem not_isSqSum_three : ¬ IsSqSum 3 := by
  rintro ⟨a, b, h⟩
  have ha : a ≤ 1 := by nlinarith
  have hb : b ≤ 1 := by nlinarith
  interval_cases a <;> interval_cases b <;> omega

/-- **Prop 2 without the footnote is false:** `9 = 0² + 3²` and its prime factor 3 is not a sum of two squares. -/
theorem prop_2_needs_odd_exponent : IsSqSum 9 ∧ ¬ IsSqSum 3 :=
  ⟨⟨0, 3, by norm_num⟩, not_isSqSum_three⟩

/-! ## Prop 3: multiplying by a power of 2 (lines 3550–3562) -/

/-- **Prop 3 (notebook lines 3550–3558).** "If `m = a² + b²` … then `2ⁿm = a_1² + b_1²`. Proof: We know,
`2 = 1² + 1²` ∴ `2m = (a² + b²)(1² + 1²) = (a + b)² + (a − b)²` (from (i)) … Similarly, `2²m = 2·2m` … and so on."

*Faithfulness:* `FAITHFUL`. Prop 1 with `2 = 1² + 1²`, repeated. -/
theorem prop_3 {m : ℕ} (hm : IsSqSum m) (n : ℕ) : IsSqSum (2 ^ n * m) := by
  induction n with
  | zero => simpa using hm
  | succ n ih =>
    rw [pow_succ, mul_comm (2 ^ n) 2, mul_assoc]
    exact prop_1_nat ⟨1, 1, by norm_num⟩ ih

/-- The step of Prop 3: `2(a² + b²) = (a + b)² + (a − b)²`. -/
theorem prop_3_step (a b : ℤ) : 2 * (a ^ 2 + b ^ 2) = (a + b) ^ 2 + (a - b) ^ 2 := by ring

/-- **Notebook lines 3559–3561.** "In general, `2ⁿm = [2^{(n−1)/2}(a + b)]² + [2^{(n−1)/2}(a − b)]²` if n is odd."

*Faithfulness:* `FAITHFUL` (`n = 2j + 1`). -/
theorem prop_3_odd (a b : ℤ) (j : ℕ) :
    2 ^ (2 * j + 1) * (a ^ 2 + b ^ 2) = (2 ^ j * (a + b)) ^ 2 + (2 ^ j * (a - b)) ^ 2 := by
  ring

/-- **Notebook line 3562.** "`= (2^{n/2} a)² + (2^{n/2} b)²`, if n is even."

*Faithfulness:* `FAITHFUL` (`n = 2j`). -/
theorem prop_3_even (a b : ℤ) (j : ℕ) :
    2 ^ (2 * j) * (a ^ 2 + b ^ 2) = (2 ^ j * a) ^ 2 + (2 ^ j * b) ^ 2 := by
  ring

/-! ## Prop 4: an odd sum of two squares is `4k + 1` (lines 3564–3570) -/

/-- **Prop 4 (notebook lines 3564–3570).** "If `m = a² + b²`, and m is odd, then `m = 4k + 1`. Proof: If m is odd,
either of a or b must be odd but not both. ∴ let `a = 2c`, `b = 2d + 1` ∴ `m = (2c)² + (2d + 1)² =
4(c² + d² + d) + 1`."

*Faithfulness:* `FAITHFUL`. -/
theorem prop_4 {m a b : ℕ} (h : m = a ^ 2 + b ^ 2) (hodd : Odd m) : m % 4 = 1 := by
  rw [Nat.odd_iff] at hodd
  rcases Nat.even_or_odd' a with ⟨c, rfl | rfl⟩ <;> rcases Nat.even_or_odd' b with ⟨d, rfl | rfl⟩
  · -- both even: m would be even
    have : m = 2 * (2 * c ^ 2 + 2 * d ^ 2) := by rw [h]; ring
    omega
  · have : m = 4 * (c ^ 2 + d ^ 2 + d) + 1 := by rw [h]; ring
    omega
  · have : m = 4 * (c ^ 2 + d ^ 2 + c) + 1 := by rw [h]; ring
    omega
  · -- both odd: m would be even
    have : m = 2 * (2 * c ^ 2 + 2 * c + 2 * d ^ 2 + 2 * d + 1) := by rw [h]; ring
    omega

/-! ## Prop 5: squares as factors (lines 3572–3574) -/

/-- **Prop 5 (notebook lines 3572–3573).** "If `m = a² + b²` ⇒ `c²m = (ac)² + (bc)² = a_1² + b_1²`."

*Faithfulness:* `FAITHFUL`. -/
theorem prop_5 {m a b : ℕ} (h : m = a ^ 2 + b ^ 2) (c : ℕ) : c ^ 2 * m = (a * c) ^ 2 + (b * c) ^ 2 := by
  rw [h]
  ring

/-- If `u·v` and `v > 0` are sums of two squares, so is `u`. From the library's description of the sums of two
squares (every prime `4k + 3` occurs to an even power). Used for the two places where the notebook divides. -/
theorem isSqSum_of_mul {u v : ℕ} (hv : 0 < v) (huv : IsSqSum (u * v)) (hv' : IsSqSum v) :
    IsSqSum u := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · exact ⟨0, 0, by norm_num⟩
  unfold IsSqSum at huv hv' ⊢
  rw [Nat.eq_sq_add_sq_iff] at huv hv' ⊢
  intro t ht h3
  have tp := Nat.prime_of_mem_primeFactors ht
  have := Fact.mk tp
  have hdvd : t ∣ u := Nat.dvd_of_mem_primeFactors ht
  have h1 := huv t (Nat.mem_primeFactors.mpr ⟨tp, Dvd.dvd.mul_right hdvd v,
    Nat.mul_ne_zero hu.ne' hv.ne'⟩) h3
  rw [Nat.padicValNat_def, Nat.multiplicity_mul hu.ne' hv.ne'] at h1
  have h2 : Even (multiplicity t v) := by
    by_cases htv : t ∣ v
    · have := hv' t (Nat.mem_primeFactors.mpr ⟨tp, htv, hv.ne'⟩) h3
      rwa [Nat.padicValNat_def] at this
    · rw [multiplicity_eq_zero_of_not_dvd htv]
      exact Even.zero
  rw [Nat.padicValNat_def]
  exact (Nat.even_add.mp h1).mpr h2

/-- **Prop 5, second half (notebook line 3574).** "Similarly, If `c² = F(m)`, `m/c² = (a/c)² + (b/c)² =
a_1² + b_1²`."

The statement is true: `m/c²` is a sum of two squares of whole numbers.

**Gap in the notebook.** `(a/c)² + (b/c)²` are whole only if `c` divides `a` and `b`, which does not follow from
`c² = F(m)`: `25 = 3² + 4²`, `c = 5` (`prop_5_div_not_direct`). The numbers `a_1`, `b_1` exist, but are not
`a/c`, `b/c`.

*Faithfulness:* `GAP FILLED` from the library (`isSqSum_of_mul`). -/
theorem prop_5_div {m c : ℕ} (hc : c ^ 2 ∣ m) (hm : IsSqSum m) : IsSqSum (m / c ^ 2) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · exact ⟨0, 0, by simp⟩
  · obtain ⟨k, rfl⟩ := hc
    rw [Nat.mul_div_cancel_left k (by positivity)]
    exact isSqSum_of_mul (v := c ^ 2) (by positivity) (by rwa [mul_comm]) ⟨c, 0, by ring⟩

/-- The case the notebook's line covers: `c` divides `a` and `b`. -/
theorem prop_5_div_direct {a b c : ℕ} (ha : c ∣ a) (hb : c ∣ b) (hc : 0 < c) :
    (a ^ 2 + b ^ 2) / c ^ 2 = (a / c) ^ 2 + (b / c) ^ 2 := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  rw [Nat.mul_div_cancel_left a' hc, Nat.mul_div_cancel_left b' hc,
    show (c * a') ^ 2 + (c * b') ^ 2 = c ^ 2 * (a' ^ 2 + b' ^ 2) by ring,
    Nat.mul_div_cancel_left _ (by positivity)]

/-- `25 = 3² + 4²` and `5² = F(25)`, but 5 divides neither 3 nor 4. -/
theorem prop_5_div_not_direct : (25 : ℕ) = 3 ^ 2 + 4 ^ 2 ∧ 5 ^ 2 ∣ 25 ∧ ¬ (5 ∣ 3) ∧ ¬ (5 ∣ 4) := by
  decide

/-! ## Inside the proof of Prop (2): `P = F(k² + 1)` ⇒ `P = 4k + 1` (lines 3599–3611; `page89.jpg`) -/

/-- **Notebook lines 3599–3601 (`page89.jpg`).** "Now, let `n = c² + d²` ∴ There'll be a no. k such that
`n = F(k² + 1)` As proved earlier in this diary".

The earlier place is lines 689–704 ("If `4k + 1 = m² + n²` … then `4k + 1 = F(1 + l²)`"), where the two numbers
have no common factor. That condition is needed (next theorem).

*Faithfulness:* `CORRECTED` (the hypothesis that `c`, `d` have no common factor added); the proof is the
library's (`ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime`), not the earlier passage's, which belongs to
another file. -/
theorem dvd_sq_add_one_of_coprime {n c d : ℕ} (h : n = c ^ 2 + d ^ 2) (hcd : Nat.Coprime c d) :
    ∃ k, n ∣ k ^ 2 + 1 := by
  have hn : NeZero n := ⟨by
    rintro rfl
    have h0 := Nat.add_eq_zero_iff.mp h.symm
    have hc : c = 0 := by simpa using h0.1
    have hd : d = 0 := by simpa using h0.2
    subst hc hd
    simp at hcd⟩
  obtain ⟨y, hy⟩ := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime h hcd
  refine ⟨y.val, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hy]
  ring

/-- **Without that condition the step is false:** `9 = 0² + 3²` divides no `k² + 1`. -/
theorem dvd_sq_add_one_false : (9 : ℕ) = 0 ^ 2 + 3 ^ 2 ∧ ¬ ∃ k : ℕ, 9 ∣ k ^ 2 + 1 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨k, hk⟩
  have h3 : 3 ∣ k ^ 2 + 1 := dvd_trans (by norm_num) hk
  have hmod : (k ^ 2 + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
  have hlt := Nat.mod_lt k (show 0 < 3 by norm_num)
  rw [Nat.add_mod, Nat.pow_mod] at hmod
  interval_cases k % 3 <;> simp at hmod

/-- **Notebook lines 3605–3611 (`page89.jpg`).** "⇒ `P = F(k² + 1) = F((k⁴ − 1)/(k² − 1))` ∴
`(k R_P) N_P = 4`. But it can only happen if `4 = F(P − 1)` or, `P = 4k + 1`, `k ∈ W`."

An odd prime that divides `k² + 1` is of the form `4k + 1`: `k⁴` leaves remainder 1 and `k²` does not, so the
n-function of `k` is 4, and the n-function divides `P − 1`. (Classical: `−1` is a square only modulo primes
`4k + 1`. `P = 2` is an exception the notebook does not mention: `2 = F(1² + 1)`.)

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The notebook's argument, with `P ≠ 2` added. "The n-function divides
`P − 1`" is Volume 1's `nFn_dvd_pred`, which rests on the step Volume 1 does not prove (Lagrange's theorem). -/
theorem four_dvd_pred {P k : ℕ} (hP : P.Prime) (h2 : P ≠ 2) (h : P ∣ k ^ 2 + 1) :
    nFn k P = 4 ∧ 4 ∣ P - 1 := by
  have := Fact.mk hP
  -- P does not divide k
  have hk : ¬ P ∣ k := fun hd => by
    have h1 : P ∣ 1 := (Nat.dvd_add_right (Dvd.dvd.pow hd two_ne_zero)).mp h
    exact hP.one_lt.ne' (Nat.dvd_one.mp h1)
  -- k² leaves −1
  have hsq : (k : ZMod P) ^ 2 = -1 := by
    have h0 : ((k ^ 2 + 1 : ℕ) : ZMod P) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at h0
    linear_combination h0
  -- −1 is not 1, as P is odd
  have hne : (k : ZMod P) ^ 2 ≠ 1 := by
    rw [hsq]
    intro h1
    have h20 : ((2 : ℕ) : ZMod P) = 0 := by
      push_cast
      linear_combination -h1
    have hdvd := (ZMod.natCast_eq_zero_iff 2 P).mp h20
    exact h2 ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).mp hdvd)
  -- k⁴ leaves 1
  have h4 : (k : ZMod P) ^ 4 = 1 := by
    calc (k : ZMod P) ^ 4 = ((k : ZMod P) ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hsq]; ring
  have horder : orderOf (k : ZMod P) = 4 := by
    have := orderOf_eq_prime_pow (x := (k : ZMod P)) (p := 2) (n := 1) (by simpa using hne)
      (by simpa using h4)
    simpa using this
  have hn : nFn k P = 4 := by rw [nFn_eq_orderOf hP hk, horder]
  exact ⟨hn, hn ▸ nFn_dvd_pred hP hk⟩

/-! ## Inside the proof of Prop (2): dividing by a sq. sum no. (lines 3615–3626; `page89.jpg`) -/

/-- **Notebook lines 3615–3620 (`page89.jpg`).** "Now `Pq = c² + d²`. If `q = r² + s²` then we can easily find
`P = a_1² + b_1²` such that `a_1 r + b_1 s = c` … (i), `a_1 s − b_1 r = d` … (ii). Solving (i) and (ii), we
can get `a_1` and `b_1`."

Solving gives `a_1 = (cr + ds)/(r² + s²)`, `b_1 = (cs − dr)/(r² + s²)`, and these do satisfy (i), (ii) and
`P = a_1² + b_1²`, as fractions.

*Faithfulness:* `FAITHFUL` for what the lines compute. That `a_1`, `b_1` are whole numbers is not shown, and is
not always so (next theorem). -/
theorem solving_i_ii {P c d r s : ℚ} (hq : r ^ 2 + s ^ 2 ≠ 0) (h : P * (r ^ 2 + s ^ 2) = c ^ 2 + d ^ 2) :
    (c * r + d * s) / (r ^ 2 + s ^ 2) * r + (c * s - d * r) / (r ^ 2 + s ^ 2) * s = c ∧
    (c * r + d * s) / (r ^ 2 + s ^ 2) * s - (c * s - d * r) / (r ^ 2 + s ^ 2) * r = d ∧
    P = ((c * r + d * s) / (r ^ 2 + s ^ 2)) ^ 2 + ((c * s - d * r) / (r ^ 2 + s ^ 2)) ^ 2 := by
  refine ⟨by field_simp; ring, by field_simp; ring, ?_⟩
  have hP : P = (c ^ 2 + d ^ 2) / (r ^ 2 + s ^ 2) := by
    field_simp
    exact h
  rw [hP]
  field_simp
  ring

/-- **The solution need not be whole:** `P = q = 5`, `Pq = 25 = 3² + 4²`, `q = 1² + 2²` give `a_1 = 11/5`. -/
theorem solving_i_ii_not_whole :
    (5 : ℚ) * (1 ^ 2 + 2 ^ 2) = 3 ^ 2 + 4 ^ 2 ∧ ((3 : ℚ) * 1 + 4 * 2) / (1 ^ 2 + 2 ^ 2) = 11 / 5 := by
  norm_num

/-- **Notebook lines 3616–3626 (`page89.jpg`), the statement.** "If `q = r² + s²` then we can easily find
`P = a_1² + b_1²` … So If P is not a sq-sum no, `(c² + d²)/P` is not too. … So, we conclude, product of two nos.
only one of which is a sq-sum is not a sq-sum no."

True: if `Pq` and `q ≠ 0` are sums of two squares, so is `P`.

**Gap in the notebook:** the whole-number solution (see above). In the classical proof (Euler) this is done
for a *prime* `q`, with a choice of signs.

*Faithfulness:* `GAP FILLED` from the library (`isSqSum_of_mul`). -/
theorem quotient_isSqSum {P q : ℕ} (hq : 0 < q) (hPq : IsSqSum (P * q)) (hq' : IsSqSum q) :
    IsSqSum P :=
  isSqSum_of_mul hq hPq hq'

/-- Line 3626 in its own words: one factor a sq. sum no. and the other not, the product is not. -/
theorem product_not_isSqSum {P q : ℕ} (hq : 0 < q) (hq' : IsSqSum q) (hP : ¬ IsSqSum P) :
    ¬ IsSqSum (P * q) :=
  fun h => hP (quotient_isSqSum hq h hq')

/-! ## Inside the proof of Prop (2): a number represented in two ways (lines 3627–3638; `page89.jpg`) -/

/-- **Notebook lines 3631–3634 (`page89.jpg`).** "If we assume, `a = mx + ny`, `b = my − nx`, `c = mx − ny`,
`d = my + nx`, we get, `(a + c)/(d − b) = m/n` and `(a + c)/(b + d) = x/y`".

These are the formulas of **Euler's factorization method**: two representations of a number as a sum of two
squares give a factorization of it into two sums of two squares.

*Faithfulness:* `FAITHFUL`. The identities, with the fractions cleared. -/
theorem two_reps_identities (m n x y : ℤ) :
    (m * x + n * y) ^ 2 + (m * y - n * x) ^ 2 = (m ^ 2 + n ^ 2) * (x ^ 2 + y ^ 2) ∧
    (m * x - n * y) ^ 2 + (m * y + n * x) ^ 2 = (m ^ 2 + n ^ 2) * (x ^ 2 + y ^ 2) ∧
    ((m * x + n * y) + (m * x - n * y)) * n = ((m * y + n * x) - (m * y - n * x)) * m ∧
    ((m * x + n * y) + (m * x - n * y)) * y = ((m * y - n * x) + (m * y + n * x)) * x :=
  ⟨by ring, by ring, by ring, by ring⟩

/-- 195 is not a sum of two squares. -/
theorem not_isSqSum_195 : ¬ IsSqSum 195 := by
  rintro ⟨a, b, h⟩
  have ha : a < 14 := by nlinarith
  have hb : b < 14 := by nlinarith
  have hall : ∀ a < 14, ∀ b < 14, a ^ 2 + b ^ 2 ≠ 195 := by decide
  exact hall a ha b hb h.symm

/-- **Notebook lines 3627–3630 and 3635–3638 (`page89.jpg`, `page90.jpg`).** "Again if Product of two nos. P and q
is a sq. sum no. rep. in 2 ways, i.e. `Pq = a² + b² = c² + d²`, `a ≠ c`, and `a ≠ d`, then P is also a sq-sum no.
… i.e. we find `P = m² + n²` = sq-sum no., `q = x² + y²` = sq sum no. Thus if P and q are not sq. sum no., but Pq
is so, Pq can only be rep. in one way."

**False:** `3 × 195 = 585 = 3² + 24² = 12² + 21²`, and neither 3 nor 195 is a sum of two squares. The two
representations do give `585 = (m² + n²)(x² + y²)` (here `45 × 13`), but nothing makes that factorization the
given one `P × q`.

No corrected form is proved separately: for a prime `P` that does not divide `q` the conclusion is Prop (2)
itself (`prop_2`), and needs no second representation. -/
theorem two_reps_claim_false :
    (3 * 195 : ℕ) = 3 ^ 2 + 24 ^ 2 ∧ (3 * 195 : ℕ) = 12 ^ 2 + 21 ^ 2 ∧ ¬ IsSqSum 3 ∧ ¬ IsSqSum 195 :=
  ⟨by norm_num, by norm_num, not_isSqSum_three, not_isSqSum_195⟩

/-! ## Prop 6: a prime `4k + 1` (lines 3578–3588; `page89.jpg`) -/

/-- **Notebook lines 3581–3583 (`page89.jpg`).** "⇒ `4 = F(m − 1)` ∴ There are two nos. a, b less than m such that
`m = F((a⁴ − b⁴)/(a² − b²)) = F(a² + b²)`".

For a prime `m = 4k + 1` there is `k < m` with `m = F(k² + 1)` (the notebook's `a`, with `b = 1`).

*Faithfulness:* `STATEMENT ONLY`. The notebook gives no argument here; it needs a number whose n-function is 4,
which follows from the existence of a number with n-function `m − 1` (not proved before this point in either
volume; lines 4716–4723 of this volume return to it). Taken from the library (`−1` is a square modulo a prime
`4k + 1`, Euler's criterion). -/
theorem exists_sq_add_one {m : ℕ} (hm : m.Prime) (h4 : m % 4 = 1) : ∃ k, k < m ∧ m ∣ k ^ 2 + 1 := by
  have := Fact.mk hm
  obtain ⟨y, hy⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := m)).mpr (by omega)
  refine ⟨y.val, ZMod.val_lt y, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hy]
  ring

/-- **Prop 6 (notebook lines 3578–3588, `page89.jpg`).** "If m is an odd prime no. of the form `m = 4k + 1`,
`k ∈ N`, then m is a sq. sum no. i.e. `m = a² + b²`, `(a, b) ∈ W`. Proof: … ∴ There are two nos. a, b less than m
such that `m = F(a² + b²)` ∴ `m = c² + d²`, `(c, d) ∈ W` (from prop (2)). Hence proved."

**Fermat's theorem on sums of two squares** (stated by Fermat 1640; first proof Euler 1749).

The Lean proof follows the notebook's reduction to Prop (2): `m` divides `k² + 1²` with `k < m`, and then
exactly once, since `k² + 1 < m²`; so its exponent is odd and Prop (2) applies.

*Faithfulness:* `GAP FILLED`, twice: the two numbers come from the library (`exists_sq_add_one`), and the odd
exponent that Prop (2) requires is not checked in the notebook (for two numbers `a, b < m` it can fail:
`5 = F(3² + 4²)` with exponent 2; it holds with `b = 1`). **This is not a proof of Fermat's theorem from the
notebook's own results:** Prop (2) has no valid proof in the notebook, and `prop_2` here rests on the library's
proof of this very theorem. -/
theorem prop_6 {m : ℕ} (hm : m.Prime) (h4 : m % 4 = 1) : IsSqSum m := by
  obtain ⟨k, hk, hdvd⟩ := exists_sq_add_one hm h4
  -- m divides k² + 1 once and not twice
  have hmult : multiplicity m (k ^ 2 + 1) = 1 := by
    apply multiplicity_eq_of_dvd_of_not_dvd
    · rw [pow_one]
      exact hdvd
    · intro h2
      have hle := Nat.le_of_dvd (by positivity) h2
      have h2le := hm.two_le
      -- but k < m gives k² + 1 < m²
      have h3 : (k + 1) * (k + 1) ≤ m * m := Nat.mul_le_mul hk hk
      have hmm : m ^ (1 + 1) = m * m := by ring
      rw [hmm] at hle
      have hk0 : k = 0 := by nlinarith
      subst hk0
      nlinarith
  exact prop_2 (m := k ^ 2 + 1) hm ⟨k, 1, by ring⟩ (by rw [hmult]; exact odd_one)

/-! ## `[S]_1`: the number of ways (lines 3638–3664) -/

/-- **Notebook line 3654, the "`[S]_1`" in it.** "Thus every prime factor … with an odd exponent in a `[S]` is a
`[S]_1`": a prime is a sum of two squares in at most one way.

True and classical (the uniqueness half of Fermat's theorem; Euler). The notebook's argument for it does not
hold (see `prop_2`).

*Faithfulness:* `STATEMENT ONLY`. Proved here in the standard way: `p` divides `(ad − bc)(ad + bc)`, and the
identities of Prop 1 bound both factors by `p`. -/
theorem prime_unique_rep {p a b c d : ℕ} (hp : p.Prime) (h1 : a ^ 2 + b ^ 2 = p)
    (h2 : c ^ 2 + d ^ 2 = p) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  -- none of a, b, c, d is 0: a prime is not a square
  have pos : ∀ {u v : ℕ}, u ^ 2 + v ^ 2 = p → 0 < u := by
    intro u v h
    by_contra h0
    have hu : u = 0 := by omega
    subst hu
    rw [zero_pow two_ne_zero, zero_add] at h
    exact Nat.Prime.not_prime_pow (le_refl 2) (h ▸ hp)
  have ha : 0 < a := pos h1
  have hb : 0 < b := pos (by rw [add_comm]; exact h1)
  have hc : 0 < c := pos h2
  have hd : 0 < d := pos (by rw [add_comm]; exact h2)
  have h1' : (a : ℤ) ^ 2 + b ^ 2 = p := by exact_mod_cast h1
  have h2' : (c : ℤ) ^ 2 + d ^ 2 = p := by exact_mod_cast h2
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hppos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  -- p divides (ad − bc)(ad + bc)
  have key : ((a : ℤ) * d - b * c) * (a * d + b * c) = p * ((a : ℤ) ^ 2 - c ^ 2) := by
    linear_combination (-(c : ℤ) ^ 2) * h1' + (a : ℤ) ^ 2 * h2'
  have hdvd : (p : ℤ) ∣ ((a : ℤ) * d - b * c) * (a * d + b * c) := ⟨_, key⟩
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd with h | h
  · -- p divides ad − bc; (ac + bd)² + (ad − bc)² = p²
    have id1 : ((a : ℤ) * c + b * d) ^ 2 + (a * d - b * c) ^ 2 = p ^ 2 := by
      linear_combination ((c : ℤ) ^ 2 + d ^ 2) * h1' + (p : ℤ) * h2'
    have hpos : (0 : ℤ) < a * c + b * d := by positivity
    have hlt : ((a : ℤ) * d - b * c) ^ 2 < (p : ℤ) ^ 2 := by nlinarith
    have habs : |(a : ℤ) * d - b * c| < p := abs_lt_of_sq_lt_sq hlt hppos.le
    have hzero : (a : ℤ) * d - b * c = 0 := Int.eq_zero_of_abs_lt_dvd h habs
    have hsq : ((a : ℤ) * c + b * d) ^ 2 = (p : ℤ) ^ 2 := by
      rw [hzero] at id1
      linarith
    have hsum : (a : ℤ) * c + b * d = p := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h' | h'
      · exact h'
      · linarith
    have hac : (a : ℤ) * p = c * p := by
      linear_combination (-(a : ℤ)) * hsum + (b : ℤ) * hzero + (c : ℤ) * h1'
    have hac' : a = c := by exact_mod_cast mul_right_cancel₀ hp0 hac
    subst hac'
    have hbd : b ^ 2 = d ^ 2 := by omega
    exact Or.inl ⟨rfl, Nat.pow_left_injective (by norm_num) hbd⟩
  · -- p divides ad + bc; (ac − bd)² + (ad + bc)² = p²
    have id2 : ((a : ℤ) * c - b * d) ^ 2 + (a * d + b * c) ^ 2 = p ^ 2 := by
      linear_combination ((c : ℤ) ^ 2 + d ^ 2) * h1' + (p : ℤ) * h2'
    have hpos : (0 : ℤ) < a * d + b * c := by positivity
    have hge : (p : ℤ) ≤ a * d + b * c := Int.le_of_dvd hpos h
    have hle : (a : ℤ) * d + b * c ≤ p := by nlinarith [sq_nonneg ((a : ℤ) * c - b * d)]
    have heq : (a : ℤ) * d + b * c = p := le_antisymm hle hge
    have hzero : (a : ℤ) * c - b * d = 0 := by
      have h0 : ((a : ℤ) * c - b * d) ^ 2 = 0 := by
        rw [heq] at id2
        linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.mp h0
    have had : (a : ℤ) * p = d * p := by
      linear_combination (-(a : ℤ)) * heq + (b : ℤ) * hzero + (d : ℤ) * h1'
    have had' : a = d := by exact_mod_cast mul_right_cancel₀ hp0 had
    subst had'
    have hbc : b ^ 2 = c ^ 2 := by omega
    exact Or.inr ⟨rfl, Nat.pow_left_injective (by norm_num) hbc⟩

/-- **Corr. (notebook lines 3657–3658, `page90.jpg`).** "No composite no. with two or more prime factors
having odd exp. can be `[S]_1`. Proof: We know every P.F having odd exp. in `[S]` is a `[S]_1`. ∴ Two or more
P.F. when multiplied, gives `[S]_n` where `n > 1`, ∴ `n ≠ 1`."

**False:** `10 = 2 × 5` is composite, has two prime factors with odd exponent, and `10 = 1² + 3²` in one way
only. (The prime 2 is the reason: `2 = 1² + 1²` gives the same pair twice in Prop 1.) -/
theorem corr_false : ¬ Nat.Prime 10 ∧ ways 10 = 1 := by
  refine ⟨by norm_num, by decide⟩

/-- **The Corr., corrected:** the product of two odd primes that are sums of two squares (they may be equal)
is a sum of two squares in two different ways, the two of Prop 1.

*Faithfulness:* `CORRECTED`. -/
theorem corr_corrected {p q a b c d : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (h1 : a ^ 2 + b ^ 2 = p) (h2 : c ^ 2 + d ^ 2 = q) :
    ((p : ℤ) * q = (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 ∧
      (p : ℤ) * q = (a * d + b * c) ^ 2 + (a * c - b * d) ^ 2) ∧
    a * c + b * d ≠ a * d + b * c ∧ ((a : ℤ) * c + b * d) ^ 2 ≠ ((a : ℤ) * c - b * d) ^ 2 := by
  have pos : ∀ {r u v : ℕ}, r.Prime → u ^ 2 + v ^ 2 = r → 0 < u := by
    intro r u v hr h
    by_contra h0
    have hu : u = 0 := by omega
    subst hu
    rw [zero_pow two_ne_zero, zero_add] at h
    exact Nat.Prime.not_prime_pow (le_refl 2) (h ▸ hr)
  -- an odd prime is not 2a²
  have ne : ∀ {r u v : ℕ}, r.Prime → r ≠ 2 → u ^ 2 + v ^ 2 = r → u ≠ v := by
    intro r u v hr hr2 h huv
    subst huv
    have hdvd : 2 ∣ r := ⟨u ^ 2, by omega⟩
    exact hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp hdvd).symm
  have h1' : (a : ℤ) ^ 2 + b ^ 2 = p := by exact_mod_cast h1
  have h2' : (c : ℤ) ^ 2 + d ^ 2 = q := by exact_mod_cast h2
  refine ⟨⟨?_, ?_⟩, two_ways_distinct (pos hp h1) (pos hp (by rw [add_comm]; exact h1)) (pos hq h2)
    (pos hq (by rw [add_comm]; exact h2)) (ne hp hp2 h1) (ne hq hq2 h2)⟩
  · rw [← h1', ← h2']
    ring
  · rw [← h1', ← h2']
    ring

end Rediscovery.V2.TwoSquaresProps
