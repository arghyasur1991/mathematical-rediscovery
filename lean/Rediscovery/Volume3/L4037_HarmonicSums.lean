import Mathlib

/-!
# Volume 3, lines 4562–4606: "Harmonic Series" (the sums `1/1ᵐ + 1/2ᵐ + … + 1/nᵐ` modulo a prime)

Notebook: `diary/volume_3/advanced_mathematics.md` lines 4562–4606 (within "Chapter 13. Summation"). Scan
`diary3/page103.jpg` (Friday 27 / Saturday 28 August 1999); the quotations follow the page.

`H_m = 1/1ᵐ + 1/2ᵐ + … + 1/nᵐ`. The page: "Obviously H_m (⌊n)ᵐ ∈ W. We denote H_m (⌊n)ᵐ by N_m": `N_m` is the
whole number `(n!)ᵐ H_m` (`N` below; `H_mul_factorial_pow`). For `n < P` the two have the same powers of `P`
as factors (`prime_pow_dvd_N_iff`), so the properties are proved for the numerator, as before, and restated
for the page's `N_m` (`property_1_page`, `property_ii_page`, `property_iii_page`). The idea: modulo a prime
`P`, `1/r ≡ r^{P−2}`, so `H_m ≡ S_{m(P−2)}`, a sum of positive powers, and Chapter 13's factor properties of
`S` are applied with `n = P − 1` or `n = (P−1)/2`. On the page a first step of (ii), "∴ P² = F(S_{m(P−2)})",
is struck out, and iv) gives the congruence modulo `Pⁿ` that (ii) needs.

**The step is not valid as it stands.** The properties "`n+1 = F(S_m)`", "`(n+1)² = F(S_m)`",
"`2n+1 = F(S_{2m})`" are *algebraic* (`S_m` is a polynomial in `n` with fractional coefficients), and they
are used here for numbers. That is allowed only when `P` does not divide a denominator of the polynomial,
and for exponents as large as `m(P−2)` it can. The checked position:

| Property | As stated | True when |
|---|---|---|
| i) `P = F(N_m)`, `n = P−1` | false for `(P−1) ∣ m` (`P = 3`, `m = 2`: `5/4`) | `(P−1) ∤ m` (`property_1`) |
| ii) `P² = F(N_m)`, `m` odd, `n = P−1` | false (`P = 3`, `m = 1`: `3/2`; `P = 5`, `m = 3`: `2035/1728`) | `(P−1) ∤ (m+1)` (`property_ii`); for `m = 1`, `P ≥ 5` this is **Wolstenholme's theorem** (1862) (`wolstenholme`) |
| iii) `P = F(N_{2m})`, `n = (P−1)/2` | false for `(P−1) ∣ 2m` (`P = 3`, `m = 1`: `1`) | `(P−1) ∤ 2m` (`property_iii`) |
| iv) `1/r ≡ r^{P^{n−1}(P−1)−1} (mod Pⁿ)` | true (`property_iv`: Euler's theorem) | |

| Notebook | Meaning | Lean |
|---|---|---|
| `H_m` (`H_m(n)`) | `1/1ᵐ + … + 1/nᵐ` | `H m n : ℚ` |
| `N_m` | `H_m (⌊n)ᵐ`, a whole number | `N m n`; the proofs work with the numerator `(H m n).num` |
| `P = F(N_m)` | `P` is a factor of `N_m` | `(P : ℤ) ∣ (N m n : ℤ)`, the same as `(P : ℤ) ∣ (H m n).num` for `n < P` |
| `1/r ≡ … (mod P)` | the inverse of `r` among the residues | `(r : ZMod P)⁻¹` |
-/

namespace Rediscovery.V3.HarmonicSums

open Finset

/-- **Notebook lines 4563–4567.** "When m < 0, S_m = 1/1^{−m} + 1/2^{−m} + … + 1/n^{−m}. We cannot find a general
expression for S_m in terms of n in this case. We denote S_m by H_{−m}. Thus,
H_m = 1/1ᵐ + 1/2ᵐ + … + 1/nᵐ, m > 0" (first written "m ≥ 0"; the lower stroke of the sign is scribbled out).
(For `m = 1` the harmonic numbers; in general the generalized harmonic numbers.) -/
def H (m n : ℕ) : ℚ := ∑ r ∈ Ico 1 (n + 1), 1 / (r : ℚ) ^ m

/-! ## The page's `N_m` (lines 4568–4569) -/

/-- **Notebook lines 4568–4569 (as the page has them).** "Obviously H_m (⌊n)ᵐ ∈ W. We denote H_m (⌊n)ᵐ by N_m":
the whole number `(n!)ᵐ H_m = Σ_{r=1}^{n} (n!/r)ᵐ`. -/
def N (m n : ℕ) : ℕ := ∑ r ∈ Ico 1 (n + 1), (n.factorial / r) ^ m

/-- **Notebook line 4568.** "Obviously H_m (⌊n)ᵐ ∈ W": the product is the whole number `N_m`.

*Faithfulness: FAITHFUL, DETAIL ADDED ("Obviously": each `n!/r` is a whole number).* -/
theorem H_mul_factorial_pow (m n : ℕ) : H m n * (n.factorial : ℚ) ^ m = (N m n : ℚ) := by
  rw [H, N, Finset.sum_mul]
  push_cast
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨h1, h2⟩ := mem_Ico.mp hr
  have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  rw [Nat.cast_div (Nat.dvd_factorial h1 (by omega)) hr0, div_pow]
  ring

/-- The page's `N_m = (n!)ᵐ H_m` and the numerator of the fraction `H_m`:
`numerator · (n!)ᵐ = N_m · denominator`. -/
theorem num_mul_factorial_pow (m n : ℕ) :
    (H m n).num * (n.factorial : ℤ) ^ m = (N m n : ℤ) * ((H m n).den : ℤ) := by
  have hden : ((H m n).den : ℚ) ≠ 0 := by exact_mod_cast (H m n).den_ne_zero
  have h1 : ((H m n).num : ℚ) = H m n * (H m n).den := by
    have := Rat.num_div_den (H m n)
    field_simp at this
    linarith
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [h1, ← H_mul_factorial_pow]
  ring

/-- For `n < P` the page's `N_m` and the numerator of `H_m` have the same powers of `P` as factors: `(n!)ᵐ`
and the denominator of `H_m` are prime to `P`. So each property below can be read with either. -/
theorem prime_pow_dvd_N_iff {P : ℕ} (hP : P.Prime) (m k : ℕ) {n : ℕ} (hn : n < P) :
    (P : ℤ) ^ k ∣ (N m n : ℤ) ↔ (P : ℤ) ^ k ∣ (H m n).num := by
  have hrel := num_mul_factorial_pow m n
  have hnd : ¬ P ∣ n.factorial := by rw [hP.dvd_factorial]; omega
  have h0 : IsCoprime (P : ℤ) (n.factorial : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hP).mpr hnd)
  have hcoF : IsCoprime ((P : ℤ) ^ k) ((n.factorial : ℤ) ^ m) := h0.pow
  have hdenF : ((H m n).den : ℤ) ∣ (n.factorial : ℤ) ^ m := by
    have hco : IsCoprime ((H m n).den : ℤ) (H m n).num := (Rat.isCoprime_num_den (H m n)).symm
    exact hco.dvd_of_dvd_mul_left ⟨(N m n : ℤ), by rw [hrel]; ring⟩
  have hcoD : IsCoprime ((P : ℤ) ^ k) ((H m n).den : ℤ) := hcoF.of_isCoprime_of_dvd_right hdenF
  constructor
  · intro h
    exact hcoF.dvd_of_dvd_mul_right (by rw [hrel]; exact Dvd.dvd.mul_right h _)
  · intro h
    exact hcoD.dvd_of_dvd_mul_right (by rw [← hrel]; exact Dvd.dvd.mul_right h _)

/-! ## The reduction to sums of powers (lines 4573–4582) -/

/-- **Notebook lines 4573–4574.** "We know that 1/r ≡ r^{P−2} (mod P)."

*Faithfulness: FAITHFUL (from Fermat's little theorem, which the notebook cites as known).* -/
theorem inverse_as_power {P : ℕ} [Fact P.Prime] {r : ZMod P} (hr : r ≠ 0) : r⁻¹ = r ^ (P - 2) := by
  have hP := (Fact.out : P.Prime).two_le
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ', show P - 2 + 1 = P - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one hr

/-- A whole number between 1 and `P − 1` is not zero among the residues modulo `P`. -/
theorem natCast_ne_zero {P r : ℕ} [Fact P.Prime] (h1 : 1 ≤ r) (h2 : r < P) : (r : ZMod P) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt h1 h2

/-- The numerator of `H_m(n)` modulo `P`, for `n < P`: it is the denominator times the sum of the `m`-th
powers of the inverses. This gives "`H_m (mod P)`" a meaning (the denominator is not a multiple of `P`). The
notebook uses it without comment. Proved by clearing denominators with `(n!)ᵐ`. -/
theorem num_eq {P : ℕ} [Fact P.Prime] (m : ℕ) {n : ℕ} (hn : n < P) :
    ((H m n).num : ZMod P) = ((H m n).den : ZMod P) * ∑ r ∈ Ico 1 (n + 1), ((r : ZMod P)⁻¹) ^ m := by
  have hP := (Fact.out : P.Prime)
  -- `(n!)ᵐ H_m` is the whole number `A = Σ (n!/r)ᵐ`
  have hHA : H m n * (n.factorial : ℚ) ^ m = ((∑ r ∈ Ico 1 (n + 1), (n.factorial / r) ^ m : ℕ) : ℚ) := by
    rw [H, Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨h1, h2⟩ := mem_Ico.mp hr
    have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    rw [Nat.cast_div (Nat.dvd_factorial h1 (by omega)) hr0, div_pow]
    ring
  -- so `N · (n!)ᵐ = A · (denominator)`
  have hint : (H m n).num * (n.factorial : ℤ) ^ m
      = ((∑ r ∈ Ico 1 (n + 1), (n.factorial / r) ^ m : ℕ) : ℤ) * ((H m n).den : ℤ) := by
    have hden : ((H m n).den : ℚ) ≠ 0 := by exact_mod_cast (H m n).den_ne_zero
    have h1 : ((H m n).num : ℚ) = H m n * (H m n).den := by
      have := Rat.num_div_den (H m n)
      field_simp at this
      linarith
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    rw [h1, ← hHA]
    ring
  have hmod : ((H m n).num : ZMod P) * (n.factorial : ZMod P) ^ m
      = ((∑ r ∈ Ico 1 (n + 1), (n.factorial / r) ^ m : ℕ) : ZMod P) * ((H m n).den : ZMod P) := by
    have := congrArg (Int.cast : ℤ → ZMod P) hint
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] using this
  -- modulo `P`: `n!/r = n! · r⁻¹`
  have hA : ((∑ r ∈ Ico 1 (n + 1), (n.factorial / r) ^ m : ℕ) : ZMod P)
      = (n.factorial : ZMod P) ^ m * ∑ r ∈ Ico 1 (n + 1), ((r : ZMod P)⁻¹) ^ m := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨h1, h2⟩ := mem_Ico.mp hr
    have hr0 : (r : ZMod P) ≠ 0 := natCast_ne_zero h1 (by omega)
    have hdiv : ((n.factorial / r : ℕ) : ZMod P) = (n.factorial : ZMod P) * (r : ZMod P)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hr0]
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod P) (Nat.div_mul_cancel (Nat.dvd_factorial h1 (by omega)))
    rw [Nat.cast_pow, hdiv, mul_pow]
  rw [hA] at hmod
  -- `n!` is not a multiple of `P`
  have hF : (n.factorial : ZMod P) ^ m ≠ 0 := by
    apply pow_ne_zero
    rw [Ne, ZMod.natCast_eq_zero_iff, hP.dvd_factorial]
    omega
  apply mul_right_cancel₀ hF
  rw [hmod]
  ring

/-- **Notebook lines 4579–4582.** "∴ H_m ≡ 1^{m(P−2)} + 2^{m(P−2)} + … + n^{m(P−2)} (mod P) (for all m)
≡ S_{m(P−2)} (mod P)", for `n < P`: the sum of the `m`-th powers of the inverses is the power sum
`S_{m(P−2)}`.

*Faithfulness: FAITHFUL (term by term, from `inverse_as_power`).* -/
theorem H_congr_S {P : ℕ} [Fact P.Prime] (m : ℕ) {n : ℕ} (hn : n < P) :
    ∑ r ∈ Ico 1 (n + 1), ((r : ZMod P)⁻¹) ^ m = ((∑ r ∈ Ico 1 (n + 1), r ^ (m * (P - 2)) : ℕ) : ZMod P) := by
  push_cast
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨h1, h2⟩ := mem_Ico.mp hr
  rw [inverse_as_power (natCast_ne_zero h1 (by omega)), ← pow_mul, mul_comm]

/-! ## Property 1 (lines 4573–4586) -/

/-- The whole numbers `1, …, P − 1` are the residues with an inverse. A helper. -/
theorem sum_Ico_eq_sum_units {P : ℕ} [Fact P.Prime] (g : ZMod P → ZMod P) :
    ∑ r ∈ Ico 1 P, g (r : ZMod P) = ∑ u : (ZMod P)ˣ, g (u : ZMod P) := by
  have hP := (Fact.out : P.Prime)
  symm
  refine Finset.sum_bij (fun u _ => (u : ZMod P).val) ?_ ?_ ?_ ?_
  · intro u _
    exact mem_Ico.mpr ⟨ZMod.val_pos.mpr u.ne_zero, ZMod.val_lt _⟩
  · intro u _ v _ h
    exact Units.ext (ZMod.val_injective P h)
  · intro r hr
    obtain ⟨h1, h2⟩ := mem_Ico.mp hr
    refine ⟨Units.mk0 _ (natCast_ne_zero h1 h2), mem_univ _, ?_⟩
    simp [ZMod.val_natCast_of_lt h2]
  · intro u _
    rw [ZMod.natCast_zmod_val]

/-- The sum of the `m`-th powers of the inverses of `1, …, P − 1` is 0 modulo `P` unless `P − 1` is a
factor of `m`. Classical (the power sums over a finite field); from the library. -/
theorem sum_inv_pow_eq_zero {P m : ℕ} [Fact P.Prime] (hm : ¬ (P - 1) ∣ m) :
    ∑ r ∈ Ico 1 P, ((r : ZMod P)⁻¹) ^ m = 0 := by
  classical
  rw [sum_Ico_eq_sum_units (fun x => x⁻¹ ^ m)]
  have h := FiniteField.sum_pow_units (ZMod P) m
  simp only [ZMod.card, hm, ↓reduceIte] at h
  rw [← h]
  -- `u → u⁻¹` only rearranges the terms
  refine Fintype.sum_equiv (Equiv.inv (ZMod P)ˣ) (fun u => ((u : ZMod P)⁻¹) ^ m)
    (fun u => (u : ZMod P) ^ m) fun u => ?_
  rw [Equiv.inv_apply, Units.val_inv_eq_inv_val]

/-- **Notebook lines 4573–4586, property 1, corrected.** "If P is a prime no., then P = F(N_m) if n = P − 1.
Proof: … H_m ≡ S_{m(P−2)} (mod P). Now n+1 = F(S_m) ∀ m ≥ 1 ∴ If n = P−1, P = F(S_{m(P−2)}) ∴ H_m ≡ 0 (mod P)
⟹ P = F(N_m)."

True exactly when `P − 1` is not a factor of `m`; the notebook says "(for all m)". The step
"`n+1 = F(S_k)` ∴ `P = F(S_k)` at `n = P − 1`" passes from the polynomial to its value, which is not allowed
when `P` divides a denominator of the polynomial (it does when `(P−1) ∣ k`).

*Faithfulness: CORRECTED (condition added; counterexample `property_1_as_stated_false`). The reduction to
power sums is the notebook's; the vanishing of the power sum is taken from the library instead of the
factor property of `S`.* -/
theorem property_1 {P m : ℕ} (hP : P.Prime) (hm : ¬ (P - 1) ∣ m) : (P : ℤ) ∣ (H m (P - 1)).num := by
  have : Fact P.Prime := ⟨hP⟩
  have hP2 := hP.two_le
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, num_eq m (by omega : P - 1 < P),
    show P - 1 + 1 = P by omega, sum_inv_pow_eq_zero hm, mul_zero]

/-- A rational number written as a fraction in lowest terms has that numerator. -/
theorem num_of_eq {q : ℚ} {a b : ℤ} (h : q = a / b) (hb : 0 < b) (hc : Nat.Coprime a.natAbs b.natAbs) :
    q.num = a := by
  rw [h]
  exact Rat.num_div_eq_of_coprime hb hc

/-- **Property 1 as stated is false.** `P = 3`, `m = 2`, `n = 2`: `H₂ = 1 + 1/4 = 5/4`, and 3 is not a factor
of 5. -/
theorem property_1_as_stated_false : ¬ (3 : ℤ) ∣ (H 2 (3 - 1)).num := by
  have hI : (Ico 1 (3 - 1 + 1) : Finset ℕ) = {1, 2} := by decide
  have hH : H 2 (3 - 1) = ((5 : ℤ) : ℚ) / ((4 : ℤ) : ℚ) := by
    rw [H, hI]
    norm_num
  rw [num_of_eq hH (by norm_num) (by decide)]
  decide

/-! ## Property ii (lines 4586–4592): Wolstenholme's theorem, and where the statement fails -/

/-- **Notebook lines 4586–4592, property ii, is false as stated.** "ii) If m is odd, (n+1)² = F(S_m)
∴ P² = F(N_m) if m is odd and n = P − 1."

* `P = 3`, `m = 1`: `H₁(2) = 3/2`, and 9 is not a factor of 3.
* `P = 5`, `m = 3`: `H₃(4) = 2035/1728`, and 25 is not a factor of `2035 = 5·11·37`.

What is true (classical; `property_ii` below): for odd `m`, `P²` is a factor of `N_m` when `P − 1` is not a
factor of `m + 1`. For `m = 1` that is every prime `P ≥ 5`: **Wolstenholme's theorem** (1862). The
notebook's derivation fails for the reason given at `property_1`: with the exponent `m(P²(P−1) − 1)` that
is needed modulo `P²`, the polynomial `S` has `P` in its denominators. -/
theorem property_ii_as_stated_false :
    ¬ ((3 : ℤ) ^ 2 ∣ (H 1 (3 - 1)).num) ∧ ¬ ((5 : ℤ) ^ 2 ∣ (H 3 (5 - 1)).num) := by
  constructor
  · have hI : (Ico 1 (3 - 1 + 1) : Finset ℕ) = {1, 2} := by decide
    have hH : H 1 (3 - 1) = ((3 : ℤ) : ℚ) / ((2 : ℤ) : ℚ) := by
      rw [H, hI]
      norm_num
    rw [num_of_eq hH (by norm_num) (by decide)]
    decide
  · have hI : (Ico 1 (5 - 1 + 1) : Finset ℕ) = {1, 2, 3, 4} := by decide
    have hH : H 3 (5 - 1) = ((2035 : ℤ) : ℚ) / ((1728 : ℤ) : ℚ) := by
      rw [H, hI]
      norm_num
    rw [num_of_eq hH (by norm_num) (by norm_num)]
    decide

/-- **Wolstenholme's theorem in the two smallest cases** (`m = 1`): `H₁(4) = 25/12` and `H₁(6) = 49/20`, so
`5²` and `7²` are factors of the numerators. A check of property ii where it is true (the general theorem is
`wolstenholme` below). -/
theorem wolstenholme_examples :
    (5 : ℤ) ^ 2 ∣ (H 1 (5 - 1)).num ∧ (7 : ℤ) ^ 2 ∣ (H 1 (7 - 1)).num := by
  constructor
  · have hI : (Ico 1 (5 - 1 + 1) : Finset ℕ) = {1, 2, 3, 4} := by decide
    have hH : H 1 (5 - 1) = ((25 : ℤ) : ℚ) / ((12 : ℤ) : ℚ) := by
      rw [H, hI]
      norm_num
    rw [num_of_eq hH (by norm_num) (by norm_num)]
    decide
  · have hI : (Ico 1 (7 - 1 + 1) : Finset ℕ) = {1, 2, 3, 4, 5, 6} := by decide
    have hH : H 1 (7 - 1) = ((49 : ℤ) : ℚ) / ((20 : ℤ) : ℚ) := by
      rw [H, hI]
      norm_num
    rw [num_of_eq hH (by norm_num) (by norm_num)]
    decide

/-! ### Property ii with the condition that makes it true

The classical argument, in whole numbers: with `F = (P−1)!` and `c_r = F/r`, the sum `A = Σ c_rᵐ` is paired
`r ↔ P − r`; `c_r + c_{P−r} = P·e_r`, so for odd `m` each pair is `P·m·e_r·c_r^{m−1}` modulo `P²`; and
`Σ e_r c_r^{m−1} ≡ −Fᵐ Σ r^{−(m+1)} ≡ 0 (mod P)` when `P − 1` is not a factor of `m + 1`. This is not the
notebook's argument. -/

/-- `N_m·(n!)ᵐ = A·(denominator)`, `A = Σ (n!/r)ᵐ`: the numerator with the denominators cleared. -/
theorem num_mul (m n : ℕ) :
    (H m n).num * (n.factorial : ℤ) ^ m
      = ((∑ r ∈ Ico 1 (n + 1), (n.factorial / r) ^ m : ℕ) : ℤ) * ((H m n).den : ℤ) := by
  have hHA : H m n * (n.factorial : ℚ) ^ m = ((∑ r ∈ Ico 1 (n + 1), (n.factorial / r) ^ m : ℕ) : ℚ) := by
    rw [H, Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨h1, h2⟩ := mem_Ico.mp hr
    have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    rw [Nat.cast_div (Nat.dvd_factorial h1 (by omega)) hr0, div_pow]
    ring
  have hden : ((H m n).den : ℚ) ≠ 0 := by exact_mod_cast (H m n).den_ne_zero
  have h1 : ((H m n).num : ℚ) = H m n * (H m n).den := by
    have := Rat.num_div_den (H m n)
    field_simp at this
    linarith
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [h1, ← hHA]
  ring

/-- To the first order: `(u + w)ⁿ = uⁿ + n·u^{n−1}·w + w²·t`. -/
theorem first_order (u w : ℤ) (n : ℕ) :
    ∃ t : ℤ, (u + w) ^ n = u ^ n + n * u ^ (n - 1) * w + w ^ 2 * t := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, by simp⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      refine ⟨t * (u + w) + (k + 1) * u ^ k, ?_⟩
      rw [pow_succ, ht]
      simp only [Nat.add_sub_cancel]
      push_cast
      ring

/-- A pair of `m`-th powers, `m` odd, whose bases add up to a multiple `P·e` of `P`:
`xᵐ + (Pe − x)ᵐ = P·(m·e·x^{m−1}) + P²·t`. -/
theorem pair_expand (x e P : ℤ) (k : ℕ) :
    ∃ t : ℤ, x ^ (2 * k + 1) + (P * e - x) ^ (2 * k + 1)
      = P * ((2 * k + 1 : ℕ) * e * x ^ (2 * k)) + P ^ 2 * t := by
  obtain ⟨t, ht⟩ := first_order (-x) (P * e) (2 * k + 1)
  refine ⟨e ^ 2 * t, ?_⟩
  rw [show P * e - x = -x + P * e by ring, ht]
  simp only [Nat.add_sub_cancel]
  have h1 : (-x) ^ (2 * k + 1) = -x ^ (2 * k + 1) := Odd.neg_pow ⟨k, rfl⟩ x
  have h2 : (-x) ^ (2 * k) = x ^ (2 * k) := Even.neg_pow ⟨k, by ring⟩ x
  rw [h1, h2]
  ring

/-- **Notebook lines 4586–4592, property ii, corrected.** For an odd `m` and a prime `P` such that `P − 1` is
not a factor of `m + 1`, `P²` is a factor of the numerator of `1 + 1/2ᵐ + … + 1/(P−1)ᵐ`.

For `m = 1` the condition is `P ≥ 5`: **Wolstenholme's theorem** (1862), in the form for the first power.
The general case is classical too, by the same pairing `r ↔ P − r`.

*Faithfulness: CORRECTED (condition added: `property_ii_as_stated_false`). The proof is the classical
pairing argument, not the notebook's: the notebook's step from the factor `(n+1)²` of the polynomial `S` to
the number `P²` is not valid.* -/
theorem property_ii {P : ℕ} (hP : P.Prime) (k : ℕ) (hm : ¬ (P - 1) ∣ (2 * k + 1) + 1) :
    (P : ℤ) ^ 2 ∣ (H (2 * k + 1) (P - 1)).num := by
  have hPf : Fact P.Prime := ⟨hP⟩
  have hP2 := hP.two_le
  have hPne2 : P ≠ 2 := by
    rintro rfl
    exact hm (one_dvd _)
  have hPodd : Odd P := hP.odd_of_ne_two hPne2
  set F : ℕ := (P - 1).factorial with hF
  have hdvdF : ∀ r ∈ Ico 1 P, r ∣ F := fun r hr =>
    Nat.dvd_factorial (mem_Ico.mp hr).1 (by have := (mem_Ico.mp hr).2; omega)
  have hc : ∀ r ∈ Ico 1 P, F / r * r = F := fun r hr => Nat.div_mul_cancel (hdvdF r hr)
  have hmem : ∀ r ∈ Ico 1 P, P - r ∈ Ico 1 P := fun r hr => by
    have := mem_Ico.mp hr
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  -- `c_r + c_{P−r} = P·e_r`, with `e_r·r·(P − r) = F`
  have hpair : ∀ r ∈ Ico 1 P, ∃ e : ℕ, F / r + F / (P - r) = P * e ∧ e * (r * (P - r)) = F := by
    intro r hr
    have h1 := hc r hr
    have h2 := hc (P - r) (hmem r hr)
    have hr' := mem_Ico.mp hr
    have htot : (F / r + F / (P - r)) * (r * (P - r)) = P * F := by
      have e1 : (F / r + F / (P - r)) * (r * (P - r))
          = (F / r * r) * (P - r) + (F / (P - r) * (P - r)) * r := by ring
      rw [e1, h1, h2, ← Nat.mul_add, Nat.sub_add_cancel (by omega : r ≤ P), mul_comm]
    have hco : Nat.Coprime P (r * (P - r)) :=
      Nat.Coprime.mul_right (Nat.coprime_of_lt_prime (by omega) hr'.2 hP)
        (Nat.coprime_of_lt_prime (by omega) (by omega) hP)
    obtain ⟨e, he⟩ : P ∣ F / r + F / (P - r) := hco.dvd_of_dvd_mul_right ⟨F, htot⟩
    refine ⟨e, he, ?_⟩
    rw [he, mul_assoc] at htot
    exact Nat.eq_of_mul_eq_mul_left hP.pos htot
  choose! e he1 he2 using hpair
  -- each pair, to the first order
  have hexp : ∀ r ∈ Ico 1 P, ∃ t : ℤ, ((F / r : ℕ) : ℤ) ^ (2 * k + 1) + ((F / (P - r) : ℕ) : ℤ) ^ (2 * k + 1)
      = (P : ℤ) * ((2 * k + 1 : ℕ) * (e r : ℤ) * ((F / r : ℕ) : ℤ) ^ (2 * k)) + (P : ℤ) ^ 2 * t := by
    intro r hr
    have h := he1 r hr
    have hz : ((F / (P - r) : ℕ) : ℤ) = (P : ℤ) * (e r : ℤ) - ((F / r : ℕ) : ℤ) := by
      have h' : ((F / r + F / (P - r) : ℕ) : ℤ) = ((P * e r : ℕ) : ℤ) := by rw [h]
      rw [Nat.cast_add, Nat.cast_mul] at h'
      linarith
    rw [hz]
    exact pair_expand _ _ _ k
  choose! t ht using hexp
  -- twice the sum, by pairs
  have hrefl : ∑ j ∈ Ico 1 P, ((F / (P - j) : ℕ) : ℤ) ^ (2 * k + 1)
      = ∑ j ∈ Ico 1 P, ((F / j : ℕ) : ℤ) ^ (2 * k + 1) := by
    have h := Finset.sum_Ico_reflect (fun j : ℕ => (((F / j : ℕ) : ℤ) ^ (2 * k + 1) : ℤ)) 1
      (show P ≤ P + 1 by omega)
    rwa [show P + 1 - P = 1 by omega, show P + 1 - 1 = P by omega] at h
  have htwice : 2 * ∑ r ∈ Ico 1 P, ((F / r : ℕ) : ℤ) ^ (2 * k + 1)
      = (P : ℤ) * ((2 * k + 1 : ℕ) * ∑ r ∈ Ico 1 P, (e r : ℤ) * ((F / r : ℕ) : ℤ) ^ (2 * k))
        + (P : ℤ) ^ 2 * ∑ r ∈ Ico 1 P, t r := by
    rw [two_mul]
    nth_rewrite 2 [← hrefl]
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.mul_sum (a := ((2 * k + 1 : ℕ) : ℤ))]
    congr 2
    exact Finset.sum_congr rfl fun r _ => by ring
  -- the inner sum is a multiple of `P`
  have hinner : (P : ℤ) ∣ ∑ r ∈ Ico 1 P, (e r : ℤ) * ((F / r : ℕ) : ℤ) ^ (2 * k) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    have hterm : ∀ r ∈ Ico 1 P, (e r : ZMod P) * ((F / r : ℕ) : ZMod P) ^ (2 * k)
        = -(F : ZMod P) ^ (2 * k + 1) * ((r : ZMod P)⁻¹) ^ (2 * k + 1 + 1) := by
      intro r hr
      obtain ⟨h1, h2⟩ := mem_Ico.mp hr
      have hr0 : (r : ZMod P) ≠ 0 := natCast_ne_zero h1 h2
      have hcr : ((F / r : ℕ) : ZMod P) = (F : ZMod P) * (r : ZMod P)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ hr0]
        exact_mod_cast congrArg (Nat.cast : ℕ → ZMod P) (hc r hr)
      have her : (e r : ZMod P) = -(F : ZMod P) * ((r : ZMod P)⁻¹) ^ 2 := by
        have h3 := congrArg (Nat.cast : ℕ → ZMod P) (he2 r hr)
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h2.le, ZMod.natCast_self, zero_sub] at h3
        field_simp
        linear_combination -h3
      rw [hcr, her]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_inv_pow_eq_zero hm, mul_zero]
  -- so `P²` divides `2A`, and `A`
  obtain ⟨s, hs⟩ := hinner
  have h2A : (P : ℤ) ^ 2 ∣ ((∑ r ∈ Ico 1 P, (F / r) ^ (2 * k + 1) : ℕ) : ℤ) * 2 := by
    refine ⟨(2 * k + 1 : ℕ) * s + ∑ r ∈ Ico 1 P, t r, ?_⟩
    simp only [Nat.cast_sum, Nat.cast_pow]
    rw [hs] at htwice
    linear_combination htwice
  have hA : (P : ℤ) ^ 2 ∣ ((∑ r ∈ Ico 1 P, (F / r) ^ (2 * k + 1) : ℕ) : ℤ) := by
    have hco : IsCoprime ((P : ℤ) ^ 2) (2 : ℤ) := by
      have h := Nat.isCoprime_iff_coprime.mpr
        (Nat.Coprime.pow_left 2 ((Nat.coprime_primes hP Nat.prime_two).mpr hPne2))
      exact_mod_cast h
    exact hco.dvd_of_dvd_mul_right h2A
  -- back to the numerator
  have hnum := num_mul (2 * k + 1) (P - 1)
  rw [show P - 1 + 1 = P by omega] at hnum
  have hdvd : (P : ℤ) ^ 2 ∣ (H (2 * k + 1) (P - 1)).num * ((P - 1).factorial : ℤ) ^ (2 * k + 1) := by
    rw [hnum]
    exact Dvd.dvd.mul_right hA _
  have hcoF : IsCoprime ((P : ℤ) ^ 2) (((P - 1).factorial : ℤ) ^ (2 * k + 1)) := by
    have hnd : ¬ P ∣ (P - 1).factorial := by
      rw [hP.dvd_factorial]
      omega
    have h := Nat.isCoprime_iff_coprime.mpr
      (Nat.Coprime.pow 2 (2 * k + 1) ((Nat.Prime.coprime_iff_not_dvd hP).mpr hnd))
    exact_mod_cast h
  exact hcoF.dvd_of_dvd_mul_right hdvd

/-- **Wolstenholme's theorem** (1862), first-power form: for a prime `P ≥ 5`, `P²` is a factor of the
numerator of `1 + 1/2 + … + 1/(P−1)`. The case `m = 1` of `property_ii`. -/
theorem wolstenholme {P : ℕ} (hP : P.Prime) (h5 : 5 ≤ P) : (P : ℤ) ^ 2 ∣ (H 1 (P - 1)).num := by
  have h := property_ii hP 0 (by
    intro hdvd
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega)
  simpa using h

/-! ## Property iii (lines 4596–4599) -/

/-- The inverses of `r` and of `P − r` have the same even powers, so the sum over `1, …, P − 1` is twice the
sum over the first half. -/
theorem sum_half {P h m : ℕ} [Fact P.Prime] (hPh : P = 2 * h + 1) :
    ∑ r ∈ Ico 1 P, ((r : ZMod P)⁻¹) ^ (2 * m) = 2 * ∑ r ∈ Ico 1 (h + 1), ((r : ZMod P)⁻¹) ^ (2 * m) := by
  have hsplit : (∑ r ∈ Ico 1 (h + 1), ((r : ZMod P)⁻¹) ^ (2 * m))
      + ∑ r ∈ Ico (h + 1) P, ((r : ZMod P)⁻¹) ^ (2 * m) = ∑ r ∈ Ico 1 P, ((r : ZMod P)⁻¹) ^ (2 * m) :=
    Finset.sum_Ico_consecutive _ (by omega) (by omega)
  have hrefl : ∑ j ∈ Ico 1 (h + 1), (((P - j : ℕ) : ZMod P)⁻¹) ^ (2 * m)
      = ∑ j ∈ Ico (h + 1) P, ((j : ZMod P)⁻¹) ^ (2 * m) := by
    have := Finset.sum_Ico_reflect (fun r : ℕ => (((r : ZMod P)⁻¹) ^ (2 * m) : ZMod P)) 1
      (show h + 1 ≤ P + 1 by omega)
    rwa [show P + 1 - (h + 1) = h + 1 by omega, show P + 1 - 1 = P by omega] at this
  have hsame : ∑ j ∈ Ico 1 (h + 1), (((P - j : ℕ) : ZMod P)⁻¹) ^ (2 * m)
      = ∑ j ∈ Ico 1 (h + 1), ((j : ZMod P)⁻¹) ^ (2 * m) := by
    apply Finset.sum_congr rfl
    intro r hr
    have hr' : r ≤ P := by have := (mem_Ico.mp hr).2; omega
    have hev : Even (2 * m) := ⟨m, by ring⟩
    rw [Nat.cast_sub hr', ZMod.natCast_self, zero_sub, inv_neg, hev.neg_pow]
  rw [← hsplit, ← hrefl, hsame]
  ring

/-- **Notebook lines 4596–4599, property iii, corrected.** "iii) P = F(N_{2m}) if n = (P−1)/2. We know
2n+1 = F(S_{2m}), m ≥ 1 ∴ if n = (P−1)/2, P = F(S_{2m(P−2)}) = F(N_{2m})."

True when `P − 1` is not a factor of `2m` (and `P` is odd).

*Faithfulness: CORRECTED (condition added; counterexample `property_iii_as_stated_false`. The proof here
pairs `r` with `P − r`, which is the content of the factor `2n + 1`, and uses the library for the full sum).* -/
theorem property_iii {P m : ℕ} (hP : P.Prime) (hodd : Odd P) (hm : ¬ (P - 1) ∣ 2 * m) :
    (P : ℤ) ∣ (H (2 * m) ((P - 1) / 2)).num := by
  have : Fact P.Prime := ⟨hP⟩
  have hP2 := hP.two_le
  obtain ⟨h, hh⟩ := hodd
  have hhalf : (P - 1) / 2 = h := by omega
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hhalf, num_eq (2 * m) (by omega : h < P)]
  have h1 := sum_half (m := m) hh
  rw [sum_inv_pow_eq_zero hm] at h1
  have h2 : (2 : ZMod P) ≠ 0 := by
    have : ((2 : ℕ) : ZMod P) ≠ 0 := natCast_ne_zero (by norm_num) (by omega)
    exact_mod_cast this
  rcases mul_eq_zero.mp h1.symm with h3 | h3
  · exact absurd h3 h2
  · rw [h3, mul_zero]

/-- **Property iii as stated is false.** `P = 3`, `m = 1`, `n = 1`: `H₂(1) = 1`, and 3 is not a factor of 1.
Also `P = 5`, `m = 2`, `n = 2`: `H₄(2) = 17/16`. -/
theorem property_iii_as_stated_false :
    ¬ (3 : ℤ) ∣ (H (2 * 1) ((3 - 1) / 2)).num ∧ ¬ (5 : ℤ) ∣ (H (2 * 2) ((5 - 1) / 2)).num := by
  constructor
  · have hI : (Ico 1 ((3 - 1) / 2 + 1) : Finset ℕ) = {1} := by decide
    have hH : H (2 * 1) ((3 - 1) / 2) = ((1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) := by
      rw [H, hI]
      norm_num
    rw [num_of_eq hH (by norm_num) (by decide)]
    decide
  · have hI : (Ico 1 ((5 - 1) / 2 + 1) : Finset ℕ) = {1, 2} := by decide
    have hH : H (2 * 2) ((5 - 1) / 2) = ((17 : ℤ) : ℚ) / ((16 : ℤ) : ℚ) := by
      rw [H, hI]
      norm_num
    rw [num_of_eq hH (by norm_num) (by norm_num)]
    decide

/-! ## The properties for the page's `N_m = H_m (⌊n)ᵐ` -/

/-- **Property i) for the page's `N_m`** (line 4573 as the page has them: "If P is a prime no. and
n = P−1, then P = F(N_m)"), with the condition that makes it true. -/
theorem property_1_page {P m : ℕ} (hP : P.Prime) (hm : ¬ (P - 1) ∣ m) : (P : ℤ) ∣ (N m (P - 1) : ℤ) := by
  have hlt : P - 1 < P := by have := hP.two_le; omega
  have h := (prime_pow_dvd_N_iff hP m 1 hlt).mpr (by simpa using property_1 hP hm)
  simpa using h

/-- Property i) is false as stated for the page's `N_m` too: for `P = 3`, `m = 2`, `n = 2`,
`N₂ = (2!/1)² + (2!/2)² = 5`. -/
theorem property_1_page_as_stated_false : ¬ (3 : ℤ) ∣ (N 2 (3 - 1) : ℤ) := by
  decide

/-- **Property (ii) for the page's `N_m`** (line 4592: "∴ P² = F(N_m) if m is odd and n = P−1"), with the
condition that makes it true. -/
theorem property_ii_page {P : ℕ} (hP : P.Prime) (k : ℕ) (hm : ¬ (P - 1) ∣ (2 * k + 1) + 1) :
    (P : ℤ) ^ 2 ∣ (N (2 * k + 1) (P - 1) : ℤ) :=
  (prime_pow_dvd_N_iff hP (2 * k + 1) 2 (by have := hP.two_le; omega)).mpr (property_ii hP k hm)

/-- **Property (iii) for the page's `N_m`** (line 4596: "P = F(N_{2m}) if n = (P−1)/2"), with the condition
that makes it true. -/
theorem property_iii_page {P m : ℕ} (hP : P.Prime) (hodd : Odd P) (hm : ¬ (P - 1) ∣ 2 * m) :
    (P : ℤ) ∣ (N (2 * m) ((P - 1) / 2) : ℤ) := by
  have hlt : (P - 1) / 2 < P := by have := hP.two_le; omega
  have h := (prime_pow_dvd_N_iff hP (2 * m) 1 hlt).mpr (by simpa using property_iii hP hodd hm)
  simpa using h

/-! ## Property iv (lines 4603–4606) -/

/-- **Notebook line 4603, property iv (as the page has it).** "Since 1/r ≡ r^{P^{n−1}(P−1)−1} (mod Pⁿ)", for `r`
not a multiple of `P` and `n ≥ 1`: `r · r^{P^{n−1}(P−1)−1} ≡ 1`.

Classical: Euler's theorem, `φ(Pⁿ) = P^{n−1}(P−1)`.

*Faithfulness: STATEMENT ONLY (asserted with "Since"; the library's form of Euler's theorem).* -/
theorem property_iv {P r n : ℕ} (hP : P.Prime) (hn : 1 ≤ n) (hr : ¬ P ∣ r) :
    r * r ^ (P ^ (n - 1) * (P - 1) - 1) ≡ 1 [MOD P ^ n] := by
  have hpos : 1 ≤ P ^ (n - 1) * (P - 1) :=
    Nat.mul_pos (pow_pos hP.pos _) (by have := hP.two_le; omega)
  rw [← pow_succ', Nat.sub_add_cancel hpos]
  have hco : Nat.Coprime r (P ^ n) :=
    Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd hP).mpr hr).symm
  have h := Nat.ModEq.pow_totient hco
  rwa [Nat.totient_prime_pow hP hn] at h

/-- **Notebook lines 4605–4606 (as the page has them).** "P^{n−1}(P−1) − 1 is always odd if P is prime > 2."

*Faithfulness: FAITHFUL, DETAIL ADDED (no reason is given: `P − 1` is even).* -/
theorem property_iv_exponent_odd {P : ℕ} (n : ℕ) (hP : P.Prime) (h2 : 2 < P) :
    Odd (P ^ (n - 1) * (P - 1) - 1) := by
  have ho : Odd P := hP.odd_of_ne_two (by omega)
  have heven : Even (P ^ (n - 1) * (P - 1)) := (Nat.Odd.sub_odd ho odd_one).mul_left _
  have hpos : 1 ≤ P ^ (n - 1) * (P - 1) :=
    Nat.mul_pos (pow_pos hP.pos _) (by omega)
  obtain ⟨k, hk⟩ := heven
  exact ⟨k - 1, by omega⟩

/-- The page's condition "> 2" is needed: for `P = 2`, `n = 1` the exponent is 0. -/
theorem property_iv_exponent_two : ¬ Odd (2 ^ (1 - 1) * (2 - 1) - 1) := by decide

end Rediscovery.V3.HarmonicSums
