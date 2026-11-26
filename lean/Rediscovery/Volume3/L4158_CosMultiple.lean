import Mathlib
import Rediscovery.Volume1.Defs
import Rediscovery.Volume3.L0673_ModifiableEntityContd

/-!
# Volume 3, lines 4697–4725: "An important formula" for `cos nx`, and "Chapter 2 (contd.)"

Notebook: `diary/volume_3/advanced_mathematics.md` lines 4697–4725. Scan `diary3/page106.jpg` (Friday 3 /
Saturday 4 September 1999; read).

**The formula**:

> (1) Since `cos nx = Re{(cos x + i sin x)ⁿ}`, we've
> `cos nx = Σ_{r=0}^{m} (−1)^r cos^{n−2r} x (ⁿC_{2(r+1)} + ⁿC_{2r})`, `m = n/2` or `(n−1)/2`.

It is right for `n = 0, 1, 2, 3` and **false from `n = 4` on** (`cos 4x = 8c⁴ − 8c² + 1`, and the formula gives
`7c⁴ − 7c² + 1`). The true coefficient of `(−1)^r cos^{n−2r} x` is
`K(n, r) = Σ_{j ≥ r} ⁿC_{2j}·ʲC_r = ⁿC_{2r} + (r+1)·ⁿC_{2r+2} + …` (from `sin^{2j} x = (1 − cos² x)^j`); the
notebook's coefficient is the first two terms of this sum without the factor `r + 1`. In modern terms the
right-hand side is the Chebyshev polynomial `T_n(cos x)`.

**Chapter 2 (contd.)** (right-hand page) puts `x = 2π/n` and replaces `cos(2π/n)` by its "equivalent"
`(m² + 1)/2m` modulo a prime `P`, where `ᵐN_P = n` (the result of lines 790–809,
`L0673_ModifiableEntityContd.lean`):

> `Σ_{r=0}^{l} (−1)^r ((m²+1)/2m)^{n−2r} (ⁿC_{2(r+1)} + ⁿC_{2r}) ≡ 1 (mod P)`.

With the notebook's coefficients this is false (`P = 11`, `m = 3`, `n = 5`); with `K(n, r)` it is true, for
every `m` with `mⁿ ≡ 1 (mod P)`, and is proved here without trigonometry (`chapter_2_contd`). It is the
statement `T_n((m + m⁻¹)/2) = 1` of the earlier file, written out.

| Notebook | Meaning | Lean |
|---|---|---|
| `ⁿC_r` | binomial coefficient | `n.choose r` |
| the corrected coefficient | `Σ_j ⁿC_{2j}·ʲC_r` | `K n r` |
| `ᵐN_P` | the n-function (Volume 1): the least `n > 0` with `mⁿ ≡ 1 (mod P)` | `Rediscovery.V1.nFn m P` |
| `a ≡ b (mod P)` for fractions | equality of residues | `=` in `ZMod P` |
-/

namespace Rediscovery.V3.CosMultiple4158

open Finset

/-! ## Algebra: the even part of a binomial expansion -/

/-- A sum in which the odd terms cancel: `Σ_{k ≤ n} (1 + (−1)^k) g(k) = 2 Σ_{j ≤ n/2} g(2j)`. A helper. -/
theorem sum_even_terms {R : Type*} [CommRing R] (g : ℕ → R) (n : ℕ) :
    ∑ k ∈ range (n + 1), (1 + (-1) ^ k) * g k = 2 * ∑ j ∈ range (n / 2 + 1), g (2 * j) := by
  induction n with
  | zero =>
    simp only [Nat.zero_div, zero_add, Finset.sum_range_one, pow_zero, mul_zero]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd (n + 1) with he | ho
    · have h1 : (n + 1) / 2 = n / 2 + 1 := by
        rcases he with ⟨k, hk⟩
        omega
      have h2 : 2 * (n / 2 + 1) = n + 1 := by
        rcases he with ⟨k, hk⟩
        omega
      rw [h1, Finset.sum_range_succ _ (n / 2 + 1), h2, he.neg_one_pow]
      ring
    · have h1 : (n + 1) / 2 = n / 2 := by
        rcases ho with ⟨k, hk⟩
        omega
      rw [h1, ho.neg_one_pow]
      ring

/-- "Re{(cos x + i sin x)ⁿ}" as algebra: `(c + d)ⁿ + (c − d)ⁿ = 2 Σ_j ⁿC_{2j} c^{n−2j} d^{2j}`.

*The binomial theorem, with the odd powers of `d` cancelling.* -/
theorem even_part {R : Type*} [CommRing R] (c d : R) (n : ℕ) :
    (c + d) ^ n + (c - d) ^ n
      = 2 * ∑ j ∈ range (n / 2 + 1), (n.choose (2 * j) : R) * c ^ (n - 2 * j) * d ^ (2 * j) := by
  have h1 : (c + d) ^ n = ∑ k ∈ range (n + 1), d ^ k * c ^ (n - k) * (n.choose k : R) := by
    rw [add_comm, add_pow]
  have h2 : (c - d) ^ n = ∑ k ∈ range (n + 1), (-1) ^ k * (d ^ k * c ^ (n - k) * (n.choose k : R)) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow]
    ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  have h3 : ∀ k ∈ range (n + 1), d ^ k * c ^ (n - k) * (n.choose k : R)
      + (-1) ^ k * (d ^ k * c ^ (n - k) * (n.choose k : R))
      = (1 + (-1) ^ k) * (d ^ k * c ^ (n - k) * (n.choose k : R)) := fun k _ => by ring
  rw [Finset.sum_congr rfl h3, sum_even_terms]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ## The corrected coefficients -/

/-- The true coefficient of `(−1)^r cos^{n−2r} x` in `cos nx`: `K(n, r) = Σ_j ⁿC_{2j}·ʲC_r`. The notebook has
`ⁿC_{2(r+1)} + ⁿC_{2r}` in its place. -/
def K (n r : ℕ) : ℕ := ∑ j ∈ range (n / 2 + 1), n.choose (2 * j) * j.choose r

/-- "`sin^{2j} x = (1 − cos² x)^j`", expanded and collected by powers of `c`:
`Σ_j ⁿC_{2j} c^{n−2j} (c² − 1)^j = Σ_r (−1)^r c^{n−2r} K(n, r)`. -/
theorem collect {R : Type*} [CommRing R] (c : R) (n : ℕ) :
    ∑ j ∈ range (n / 2 + 1), (n.choose (2 * j) : R) * c ^ (n - 2 * j) * (c ^ 2 - 1) ^ j
      = ∑ r ∈ range (n / 2 + 1), (-1) ^ r * c ^ (n - 2 * r) * (K n r : R) := by
  -- expand `(c² − 1)^j`, extending the inner sum to the full range (the extra terms have `ʲC_r = 0`)
  have hexp : ∀ j ∈ range (n / 2 + 1), (n.choose (2 * j) : R) * c ^ (n - 2 * j) * (c ^ 2 - 1) ^ j
      = ∑ r ∈ range (n / 2 + 1), (-1) ^ r * c ^ (n - 2 * r) * ((n.choose (2 * j) * j.choose r : ℕ) : R) := by
    intro j hj
    have hj' : j ≤ n / 2 := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have h2j : 2 * j ≤ n := by omega
    rw [sub_eq_neg_add (c ^ 2) 1, add_pow, Finset.mul_sum]
    have hsub : range (j + 1) ⊆ range (n / 2 + 1) := Finset.range_subset_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hr' : r ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hr)
      have e : c ^ (n - 2 * r) = c ^ (n - 2 * j) * (c ^ 2) ^ (j - r) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      rw [e]
      push_cast
      ring
    · intro r _ hr
      have hr' : j < r := by
        rw [mem_range, not_lt] at hr
        omega
      rw [Nat.choose_eq_zero_of_lt hr']
      simp
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [K, Nat.cast_sum, Finset.mul_sum]

/-! ## "An important formula" (lines 4697–4705) -/

/-- **Notebook lines 4697–4705, corrected.** "(1) Since cos nx = Re{(cos x + i sin x)ⁿ}, we've
cos nx = Σ_{r=0}^{m} (−1)^r cos^{n−2r} x (ⁿC_{2(r+1)} + ⁿC_{2r}) where m = n/2, if n is even; = (n−1)/2, if n is
odd", with the coefficient `K(n, r) = Σ_j ⁿC_{2j}·ʲC_r` in place of `ⁿC_{2(r+1)} + ⁿC_{2r}`.

Classical: the expansion of `cos nx` in powers of `cos x` (Viète; the Chebyshev polynomial `T_n`).

*Faithfulness: CORRECTED (`important_formula_as_written_false`). The derivation is the one the notebook
names: the real part of `(cos x + i sin x)ⁿ`, then `sin² = 1 − cos²`.* -/
theorem important_formula (n : ℕ) (x : ℝ) :
    Real.cos (n * x) = ∑ r ∈ range (n / 2 + 1), (-1) ^ r * Real.cos x ^ (n - 2 * r) * (K n r : ℝ) := by
  -- in the complex numbers, with `c = cos x`, `d = i sin x`
  have hplus : (Complex.cos x + Complex.sin x * Complex.I) ^ n
      = Complex.cos (n * x) + Complex.sin (n * x) * Complex.I := Complex.cos_add_sin_mul_I_pow n x
  have hminus : (Complex.cos x - Complex.sin x * Complex.I) ^ n
      = Complex.cos (n * x) - Complex.sin (n * x) * Complex.I := by
    have h := Complex.cos_add_sin_mul_I_pow n (-(x : ℂ))
    simp only [Complex.cos_neg, Complex.sin_neg, mul_neg, neg_mul] at h
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h
    exact h
  have h1 := even_part (Complex.cos x) (Complex.sin x * Complex.I) n
  rw [hplus, hminus] at h1
  -- `d² = c² − 1`
  have hd : ∀ j : ℕ, (Complex.sin x * Complex.I) ^ (2 * j) = (Complex.cos x ^ 2 - 1) ^ j := by
    intro j
    rw [pow_mul]
    congr 1
    have := Complex.sin_sq_add_cos_sq (x : ℂ)
    rw [mul_pow, Complex.I_sq]
    linear_combination -this
  have h2 : ∑ j ∈ range (n / 2 + 1), (n.choose (2 * j) : ℂ) * Complex.cos x ^ (n - 2 * j)
        * (Complex.sin x * Complex.I) ^ (2 * j)
      = ∑ r ∈ range (n / 2 + 1), (-1) ^ r * Complex.cos x ^ (n - 2 * r) * (K n r : ℂ) := by
    rw [← collect]
    exact Finset.sum_congr rfl fun j _ => by rw [hd j]
  rw [h2] at h1
  have h3 : Complex.cos (n * x)
      = ∑ r ∈ range (n / 2 + 1), (-1) ^ r * Complex.cos x ^ (n - 2 * r) * (K n r : ℂ) := by
    have h4 : (2 : ℂ) * Complex.cos (n * x)
        = 2 * ∑ r ∈ range (n / 2 + 1), (-1) ^ r * Complex.cos x ^ (n - 2 * r) * (K n r : ℂ) := by
      rw [← h1]
      ring
    exact mul_left_cancel₀ two_ne_zero h4
  -- back to the real numbers
  have h5 : ((Real.cos (n * x) : ℝ) : ℂ)
      = ((∑ r ∈ range (n / 2 + 1), (-1) ^ r * Real.cos x ^ (n - 2 * r) * (K n r : ℝ) : ℝ) : ℂ) := by
    push_cast
    exact h3
  exact Complex.ofReal_injective h5

/-- **The formula as written on the page is false for `n = 4`.** At `x = π/3` (`cos x = 1/2`):
`cos 4x = −1/2`, and the formula gives `7/16 − 7/4 + 1 = −5/16`. -/
theorem important_formula_as_written_false :
    Real.cos ((4 : ℕ) * (Real.pi / 3))
      ≠ ∑ r ∈ range (4 / 2 + 1), (-1) ^ r * Real.cos (Real.pi / 3) ^ (4 - 2 * r)
          * (((4 : ℕ).choose (2 * (r + 1)) + (4 : ℕ).choose (2 * r) : ℕ) : ℝ) := by
  have hcos : Real.cos ((4 : ℕ) * (Real.pi / 3)) = -(1 / 2) := by
    have e : ((4 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi / 3 + Real.pi := by push_cast; ring
    rw [e, Real.cos_add_pi, Real.cos_pi_div_three]
  rw [hcos, Real.cos_pi_div_three]
  norm_num [Finset.sum_range_succ, Nat.choose]

/-- The notebook's coefficient is the true one for `n ≤ 3` (which may be how the formula was found), and
for `n = 4` it is `7` where `8` is needed. -/
theorem coefficients_small :
    (∀ n ≤ 3, ∀ r ≤ n / 2, K n r = n.choose (2 * (r + 1)) + n.choose (2 * r)) ∧
    K 4 0 = 8 ∧ (4 : ℕ).choose (2 * (0 + 1)) + (4 : ℕ).choose (2 * 0) = 7 := by
  refine ⟨?_, by decide, by decide⟩
  intro n hn r hr
  interval_cases n <;> interval_cases r <;> decide

/-- The first terms of the true coefficient: `K(n, r) = ⁿC_{2r} + (r+1)·ⁿC_{2r+2} + …`; for `n ≤ 5` the sum
stops there. This shows what the notebook's `ⁿC_{2(r+1)} + ⁿC_{2r}` lacks: the factor `r + 1` and the later
terms. -/
theorem coefficients_up_to_five :
    ∀ n ≤ 5, ∀ r ≤ n / 2, K n r = n.choose (2 * r) + (r + 1) * n.choose (2 * r + 2)
      + (r + 2).choose r * n.choose (2 * r + 4) := by
  intro n hn r hr
  interval_cases n <;> interval_cases r <;> decide

/-! ## "Chapter 2 (contd.)" (lines 4711–4725) -/

/-- **Notebook lines 4711–4724, corrected.** "We already know that if ᵐN_P = n then
((m²+1)/2m) ≡ (cos 2πk/n) (mod P) … (i) for (∀ k coprime to n). Now putting x = 2π/n in (1), we've
cos 2π = 1 = Σ_{r=0} (cos 2π/n)^{n−2r} (ⁿC_{2(r+1)} + ⁿC_{2r}) (−1)^r and by (i),
Σ_{r=0}^{l} (−1)^r ((m²+1)/2m)^{n−2r} (ⁿC_{2(r+1)} + ⁿC_{2r}) ≡ 1 (mod P) where l = n/2, if n is even; or
= (n−1)/2, if n is odd. To be contd."

With the corrected coefficients `K(n, r)`, and in any field where `2 ≠ 0`: if `mⁿ = 1` then the sum is 1.
No cosine is needed: `c = (m + m⁻¹)/2` and `d = (m − m⁻¹)/2` satisfy `c + d = m`, `c − d = m⁻¹`,
`d² = c² − 1`, and the even part of `(c + d)ⁿ + (c − d)ⁿ = mⁿ + m⁻ⁿ = 2` is the sum. So the notebook's
passage from the cosine to its "equivalent" gives a true congruence, though the passage itself is not a
proof.

*Faithfulness: CORRECTED (`chapter_2_contd_as_written_false`); the Lean proof is algebraic, not the
notebook's substitution of (i) into (1).* -/
theorem chapter_2_contd {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {m : F} {n : ℕ} (hm : m ^ n = 1)
    (hn : n ≠ 0) :
    ∑ r ∈ range (n / 2 + 1), (-1) ^ r * ((m ^ 2 + 1) / (2 * m)) ^ (n - 2 * r) * (K n r : F) = 1 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [zero_pow hn] at hm
    exact zero_ne_one hm
  set c : F := (m ^ 2 + 1) / (2 * m) with hc
  set d : F := (m ^ 2 - 1) / (2 * m) with hd
  have hcd1 : c + d = m := by
    rw [hc, hd]
    field_simp
    ring
  have hcd2 : c - d = m⁻¹ := by
    rw [hc, hd]
    field_simp
    ring
  have hd2 : d ^ 2 = c ^ 2 - 1 := by
    have : (c + d) * (c - d) = 1 := by rw [hcd1, hcd2, mul_inv_cancel₀ hm0]
    linear_combination -this
  have h1 := even_part c d n
  rw [hcd1, hcd2, inv_pow, hm, inv_one] at h1
  have h3 : ∑ j ∈ range (n / 2 + 1), (n.choose (2 * j) : F) * c ^ (n - 2 * j) * d ^ (2 * j)
      = ∑ r ∈ range (n / 2 + 1), (-1) ^ r * c ^ (n - 2 * r) * (K n r : F) := by
    rw [← collect]
    exact Finset.sum_congr rfl fun j _ => by rw [pow_mul, hd2]
  rw [h3] at h1
  have h4 : (2 : F) * 1 = 2 * ∑ r ∈ range (n / 2 + 1), (-1) ^ r * c ^ (n - 2 * r) * (K n r : F) := by
    rw [← h1]
    ring
  exact (mul_left_cancel₀ h2 h4).symm

/-- **The same, in the notebook's terms:** `P` an odd prime, `m` not a multiple of `P`, `n = ᵐN_P` (the
n-function of Volume 1). -/
theorem chapter_2_contd_nFn {P m : ℕ} [hPf : Fact P.Prime] (hodd : P ≠ 2) (hm : ¬ P ∣ m) :
    ∑ r ∈ range (Rediscovery.V1.nFn m P / 2 + 1),
      (-1 : ZMod P) ^ r * (((m : ZMod P) ^ 2 + 1) / ((2 : ZMod P) * (m : ZMod P))) ^ (Rediscovery.V1.nFn m P - 2 * r)
        * (K (Rediscovery.V1.nFn m P) r : ZMod P) = 1 := by
  have hP : P.Prime := hPf.out
  have h2 : (2 : ZMod P) ≠ 0 := by
    have h : ((2 : ℕ) : ZMod P) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      exact hodd ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).mp hdvd)
    exact_mod_cast h
  have hpow : ((m : ZMod P)) ^ Rediscovery.V1.nFn m P = 1 := by
    have h := Rediscovery.V1.pow_nFn_mod hP hm
    have h1 : ((m ^ Rediscovery.V1.nFn m P : ℕ) : ZMod P) = ((1 : ℕ) : ZMod P) := by
      rw [ZMod.natCast_eq_natCast_iff', h, Nat.mod_eq_of_lt hP.one_lt]
    simpa using h1
  exact chapter_2_contd h2 hpow (Rediscovery.V1.nFn_pos hP hm).ne'

/-- **The congruence as written on the page is false.** `P = 11`, `m = 3`: `3⁵ = 243 = 22·11 + 1` and no
smaller power of 3 leaves 1, so `n = ᵐN_P = 5`; `(m²+1)/2m = 10/6 ≡ 9` (indeed `2·3·9 = 54 ≡ 10`); the
notebook's sum is `11c⁵ − 15c³ + 5c ≡ 0`, not 1. (The true polynomial `16c⁵ − 20c³ + 5c` gives 1.) -/
theorem chapter_2_contd_as_written_false :
    (3 : ZMod 11) ^ 5 = 1 ∧ (∀ k : Fin 5, 0 < k.val → (3 : ZMod 11) ^ k.val ≠ 1) ∧
    (2 : ZMod 11) * 3 * 9 = 3 ^ 2 + 1 ∧
    ∑ r ∈ range (5 / 2 + 1), (-1 : ZMod 11) ^ r * (9 : ZMod 11) ^ (5 - 2 * r)
        * (((5 : ℕ).choose (2 * (r + 1)) + (5 : ℕ).choose (2 * r) : ℕ) : ZMod 11) ≠ 1 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  show ∑ r ∈ range 3, (-1 : ZMod 11) ^ r * (9 : ZMod 11) ^ (5 - 2 * r)
        * (((5 : ℕ).choose (2 * (r + 1)) + (5 : ℕ).choose (2 * r) : ℕ) : ZMod 11) ≠ 1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  decide

/-- **How this joins the earlier file.** The corrected sum is the Chebyshev polynomial: lines 790–809 gave
`T_n((x² + 1)/2x) = 1` for an `n`-th root `x` of 1 (`cos_equivalent_of_root_of_one` in
`L0673_ModifiableEntityContd.lean`); `chapter_2_contd` is the same statement with `T_n` written out in
powers of its argument. -/
theorem same_as_chebyshev {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {m : F} {n : ℕ} (hm : m ^ n = 1)
    (hn : n ≠ 0) :
    (Polynomial.Chebyshev.T F n).eval ((m ^ 2 + 1) / (2 * m))
      = ∑ r ∈ range (n / 2 + 1), (-1) ^ r * ((m ^ 2 + 1) / (2 * m)) ^ (n - 2 * r) * (K n r : F) := by
  rw [chapter_2_contd h2 hm hn, Rediscovery.V3.Modifiable.cos_equivalent_of_root_of_one h2 hm hn]

end Rediscovery.V3.CosMultiple4158
