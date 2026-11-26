import Mathlib

/-!
# Volume 2, lines 5051–5064: a divisor of sums of powers

Notebook: `diary/volume_2/raw_research_notebook.md` lines 5051–5064; the right-hand page of `page121.jpg`. In
the notebook's own (backward) order it stands between the volumes of the sphere and the cone
(`L4550_CircleSphereCone.lean`) and the magic squares (`L4258_MagicSquare.lean`). Nothing on the page says
what it was for.

| Notebook | Meaning | Lean |
|---|---|---|
| `y = (xᵐ − 1)/(x − 1)` | `1 + x + x² + … + xᵐ⁻¹` | `∑ j ∈ range m, x ^ j` |
| `z = x^(ma₁) + x^(ma₂+1) + … + x^(ma_m+m−1)` | one power of `x` from each class of exponents modulo `m` | `∑ j ∈ range m, x ^ (m * a j + j)` |
| `y = F(z)` | `y` is a factor of `z` | `y ∣ z` |
-/

namespace Rediscovery.V2.GeometricDivisor

open Finset

/-- **Notebook lines 5062–5064, the note.** "z − y = (x^(ma₁) − 1) + x(x^(ma₂) − 1) + x²(x^(ma₃) − 1) + … +
x^(m−1)(x^(ma_m) − 1) = div. by y."

*Faithfulness: FAITHFUL.* -/
theorem z_sub_y {R : Type*} [CommRing R] (x : R) (m : ℕ) (a : ℕ → ℕ) :
    ∑ j ∈ range m, x ^ (m * a j + j) - ∑ j ∈ range m, x ^ j
      = ∑ j ∈ range m, x ^ j * (x ^ (m * a j) - 1) := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

/-- **Notebook lines 5051–5052 and 5062–5064.** "If y = (xᵐ − 1)/(x − 1) [in the margin:
(x^(m−1) + x^(m−2) + … 1)], and z = x^(ma₁) + x^(ma₂+1) + … + x^(ma_m+m−1), then y = F(z)." ("m is odd",
written after the fraction, is struck out on the page.)

`1 + x + … + xᵐ⁻¹` divides any sum of `m` powers of `x` whose exponents leave the remainders
`0, 1, …, m − 1` on division by `m`. Elementary; with `x = 10` it says that the repunit `11…1` (`m` ones)
divides such sums of powers of ten.

*Faithfulness: FAITHFUL, DETAIL ADDED. The Lean proof is the notebook's note: each term
`xʲ(x^(ma) − 1)` of `z − y` is a multiple of `xᵐ − 1`, hence of `y`. The notebook's first proof (lines
5054–5060, "Dividing z by y, we'll get the remainder …") is `y_dvd_z_by_remainder` below.* -/
theorem y_dvd_z {R : Type*} [CommRing R] (x : R) (m : ℕ) (a : ℕ → ℕ) :
    (∑ j ∈ range m, x ^ j) ∣ ∑ j ∈ range m, x ^ (m * a j + j) := by
  -- y is a factor of xᵐ − 1
  have hy : (∑ j ∈ range m, x ^ j) ∣ x ^ m - 1 := ⟨x - 1, (geom_sum_mul x m).symm⟩
  -- each term of z − y is a multiple of y
  have hterm : ∀ j ∈ range m, (∑ j ∈ range m, x ^ j) ∣ x ^ j * (x ^ (m * a j) - 1) := by
    intro j _
    have h1 : x ^ m - 1 ∣ x ^ (m * a j) - 1 := by
      rw [pow_mul]
      simpa using sub_dvd_pow_sub_pow (x ^ m) 1 (a j)
    exact (hy.trans h1).mul_left _
  have hz : ∑ j ∈ range m, x ^ (m * a j + j)
      = ∑ j ∈ range m, x ^ j * (x ^ (m * a j) - 1) + ∑ j ∈ range m, x ^ j := by
    rw [← z_sub_y]
    ring
  rw [hz]
  exact dvd_add (dvd_sum hterm) dvd_rfl

/-- **Notebook lines 5054–5058, the first proof: the remainder.** "Dividing z by y, we'll get the
remainder as R = x^(ma₂+1) + x^(ma₃+2) + … + x^(ma_m+m−1) − (x^(ma₁−1) + x^(ma₁−2) + x^(ma₁−3) + …
x^(ma₁−m+1)) = (x^(ma₂+1) − x^(ma₁−m+1)) + (x^(ma₃+2) − x^(ma₁−m+2)) + … + (x^(ma_m+m−1) − x^(ma₁−1)) =
x^(ma₁−m+1)(x^(m(a₂−a₁+1)) − 1) + x^(ma₁−m+2)(x^(m(a₃−a₁+1)) − 1) + … + x^(ma₁−1)(x^(m(a_m+1−a₁)) − 1)."

`R` is `z − x^(ma₁−m+1)·y`: the product `x^(ma₁−m+1)(1 + x + … + x^(m−1))` ends in `x^(ma₁)`, which takes
away the first term of `z`.

For the exponents on the page to be whole numbers one needs `a₁ ≥ 1` and `a_j ≥ a₁ − 1`; the page does
not say so. Here the number of terms is `m + 1`, `a₁ = c + 1`, and the other `a`'s are `c + d j`, so that
`ma₁ − m + j` becomes `(m+1)c + j` and `m(a_j − a₁ + 1)` becomes `(m+1)·d`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the two conditions).* -/
theorem remainder_identity {R : Type*} [CommRing R] (x : R) (m c : ℕ) (d : ℕ → ℕ) :
    x ^ ((m + 1) * (c + 1)) + ∑ j ∈ range m, x ^ ((m + 1) * (c + d j) + (j + 1))
        - x ^ ((m + 1) * c + 1) * ∑ i ∈ range (m + 1), x ^ i
      = ∑ j ∈ range m, x ^ ((m + 1) * c + (j + 1)) * (x ^ ((m + 1) * d j) - 1) := by
  have h0 : x ^ ((m + 1) * c + 1) * ∑ i ∈ range (m + 1), x ^ i
      = ∑ i ∈ range m, x ^ ((m + 1) * c + 1) * x ^ i + x ^ ((m + 1) * c + 1) * x ^ m := by
    rw [sum_range_succ, mul_add, mul_sum]
  have h1 : x ^ ((m + 1) * (c + 1)) = x ^ ((m + 1) * c + 1) * x ^ m := by
    rw [← pow_add]
    congr 1
    ring
  have h2 : ∑ j ∈ range m, x ^ ((m + 1) * (c + d j) + (j + 1)) - ∑ i ∈ range m, x ^ ((m + 1) * c + 1) * x ^ i
      = ∑ j ∈ range m, x ^ ((m + 1) * c + (j + 1)) * (x ^ ((m + 1) * d j) - 1) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sub, mul_one, ← pow_add, ← pow_add]
    congr 2 <;> ring
  rw [h0, h1, ← h2]
  ring

/-- **Notebook lines 5059–5060.** "Now each term is a multiple of y, hence y = F(R) = F(z)": the theorem,
by the first proof.

*Faithfulness: FAITHFUL, DETAIL ADDED (as `remainder_identity`).* -/
theorem y_dvd_z_by_remainder {R : Type*} [CommRing R] (x : R) (m c : ℕ) (d : ℕ → ℕ) :
    (∑ i ∈ range (m + 1), x ^ i)
      ∣ x ^ ((m + 1) * (c + 1)) + ∑ j ∈ range m, x ^ ((m + 1) * (c + d j) + (j + 1)) := by
  have hy : (∑ i ∈ range (m + 1), x ^ i) ∣ x ^ (m + 1) - 1 := ⟨x - 1, (geom_sum_mul x (m + 1)).symm⟩
  have hterm : ∀ j ∈ range m,
      (∑ i ∈ range (m + 1), x ^ i) ∣ x ^ ((m + 1) * c + (j + 1)) * (x ^ ((m + 1) * d j) - 1) := by
    intro j _
    have h1 : x ^ (m + 1) - 1 ∣ x ^ ((m + 1) * d j) - 1 := by
      rw [pow_mul]
      simpa using sub_dvd_pow_sub_pow (x ^ (m + 1)) 1 (d j)
    exact (hy.trans h1).mul_left _
  have hz : x ^ ((m + 1) * (c + 1)) + ∑ j ∈ range m, x ^ ((m + 1) * (c + d j) + (j + 1))
      = ∑ j ∈ range m, x ^ ((m + 1) * c + (j + 1)) * (x ^ ((m + 1) * d j) - 1)
        + x ^ ((m + 1) * c + 1) * ∑ i ∈ range (m + 1), x ^ i := by
    rw [← remainder_identity]
    ring
  rw [hz]
  exact dvd_add (dvd_sum hterm) (dvd_mul_left _ _)

/-- The same for whole numbers `x`. -/
theorem y_dvd_z_nat (x m : ℕ) (a : ℕ → ℕ) :
    (∑ j ∈ range m, x ^ j) ∣ ∑ j ∈ range m, x ^ (m * a j + j) := by
  have h := y_dvd_z (x : ℤ) m a
  exact_mod_cast h

/-- An instance: `111` divides `10⁶ + 10¹ + 10⁵` (`m = 3`, `a = (2, 0, 1)`). -/
theorem example_repunit : (111 : ℕ) ∣ 10 ^ 6 + 10 ^ 1 + 10 ^ 5 := by
  decide

end Rediscovery.V2.GeometricDivisor
