import Mathlib

/-!
# Volume 2, lines 4747–4764: "average of n terms is less than or equal to their root mean square"

Notebook: `diary/volume_2/raw_research_notebook.md` lines 4747–4764, the right-hand page of `page113.jpg`
(read from the photograph). In the notebook's own (backward) order this page comes just before the theorem on
HCF (`L4128_PrimitiveRoot.lean`) and just after the magic squares (`L4258_MagicSquare.lean`).

| Notebook | Meaning | Lean |
|---|---|---|
| `x₁, x₂, …, xₙ` | `n` real numbers | `x 0, …, x (n − 1)` for `x : ℕ → ℝ` |
| `Σ xᵢxᵣ` | the sum over the `n(n−1)/2` pairs | `∑ i ∈ range n, ∑ j ∈ range i, x i * x j` |
| `Σ (xᵢ − xⱼ)²`, `i = 1, j ≥ i` | the sum over the pairs | `∑ i ∈ range n, ∑ j ∈ range i, (x i - x j) ^ 2` |
-/

namespace Rediscovery.V2.MeanSquare

open Finset

/-- **Notebook lines 4754–4755.** "x₁² + x₂² + … + xₙ² + 2Σxᵢxᵣ" is the square of the sum.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook expands the square in one step; proved by induction on
`n`.* -/
theorem sq_sum (x : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, x i) ^ 2
      = ∑ i ∈ range n, x i ^ 2 + 2 * ∑ i ∈ range n, ∑ j ∈ range i, x i * x j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ, add_sq, ih, ← mul_sum]
    ring

/-- **Notebook lines 4756–4759 and 4763–4764 (`page113.jpg`, right).** "Now, we know xᵢxᵣ has n(n−1)/2
terms out of which xᵢ is contained in n−1 terms each. Since xᵢ can combine with (n−1) terms. Now since
coefficients of xᵢ² is (n−1) we can easily write L.H.S = (x₁² − 2x₁x₂ + x₂²) + … = Σ(xᵢ − xᵣ)²"; and
"Thus, nΣxₙ² − (Σxₙ)² = Σ (xᵢ − xⱼ)²".

A case of Lagrange's identity (the one behind the Cauchy–Schwarz inequality), with the second set of
numbers all equal to 1.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's counting (each `xᵢ²` is needed `n − 1` times, once
for each other term) is replaced by an induction on `n`: adding a term `xₙ` adds `Σⱼ (xₙ − xⱼ)²` to both
sides.* -/
theorem n_sum_sq_sub_sq_sum (x : ℕ → ℝ) (n : ℕ) :
    n * ∑ i ∈ range n, x i ^ 2 - (∑ i ∈ range n, x i) ^ 2
      = ∑ i ∈ range n, ∑ j ∈ range i, (x i - x j) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ, ← ih]
    have h : ∑ j ∈ range n, (x n - x j) ^ 2
        = n * x n ^ 2 - 2 * x n * ∑ j ∈ range n, x j + ∑ j ∈ range n, x j ^ 2 := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
        mul_sum]
    rw [h]
    push_cast
    ring

/-- **Notebook line 4755.** "(n−1)x₁² + (n−1)x₂² + … + (n−1)xₙ² − 2Σxᵢxᵣ ≥ 0."

*Faithfulness: FAITHFUL. A sum of squares of real numbers ("which is ≥ 0, if xᵢ's are real").* -/
theorem sq_sum_le (x : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, x i) ^ 2 ≤ n * ∑ i ∈ range n, x i ^ 2 := by
  have h := n_sum_sq_sub_sq_sum x n
  have h0 : 0 ≤ ∑ i ∈ range n, ∑ j ∈ range i, (x i - x j) ^ 2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  linarith

/-- **Notebook lines 4747–4761 (`page113.jpg`, right), the theorem.** "Σxₙ/n ≤ √(Σxₙ²/n), i.e. average of
n terms is less than or equal to their root mean square … Proof: Squaring both sides, … Hence proved."

The inequality between the arithmetic mean and the quadratic mean (root mean square); a case of the
Cauchy–Schwarz inequality.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's proof: square both sides, clear the denominators,
write the difference as `Σ(xᵢ − xⱼ)²`. "Squaring both sides" is valid when the mean is not negative; when
it is negative the inequality holds at once. Both cases are covered here by `|mean| ≤ √…`.* -/
theorem mean_le_root_mean_square (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ range n, x i) / n ≤ Real.sqrt ((∑ i ∈ range n, x i ^ 2) / n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  -- squaring both sides: (Σx)²/n² ≤ Σx²/n
  have hsq : ((∑ i ∈ range n, x i) / n) ^ 2 ≤ (∑ i ∈ range n, x i ^ 2) / n := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hn']
    have h := sq_sum_le x n
    nlinarith [h, hn']
  exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)

end Rediscovery.V2.MeanSquare
