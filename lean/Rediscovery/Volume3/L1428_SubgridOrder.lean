import Mathlib

/-!
# Volume 3, lines 1628–1638: "Chapter 4 Contd." (the Fifteen puzzle): the order of the subgrid `S(P, Q, R)`

Notebook: `diary/volume_3/advanced_mathematics.md` lines 1628–1638 (`diary3/page37.jpg`, right-hand page, Saturday
27 March 1999). Chapter 4 ("Puzzles", the Fifteen puzzle) begins
at line 1388. There (line 1477, `page34.jpg` left) `S(P, Q, R)` is "the smallest subgrid
containing P, Q and R": `P` the square to be moved, `Q` where it is to go, `R` the blank.

This fragment gives the size of that subgrid: "Let P(i₁, j₁), Q(i₂, j₂), R(i₃, j₃). Then if S is a (m × n)
subgrid, then m and n are given by, m = max(|i₁−i₂|, |i₁−i₃|, |i₂−i₃|), n = max(|j₁−j₂|, |j₂−j₃|,
|j₁−j₃|). Obviously the no. of rows/columns must be equal to the biggest difference. To be contd."

**It is off by one.** Rows `i_min, …, i_max` are `i_max − i_min + 1` rows, and `i_max − i_min` is the
biggest difference. The notebook's own first example (line 1478: `P(1,3)`, `Q(2,2)`, `R(3,1)`) is drawn as
a `3 × 3` subgrid; the biggest difference is 2.

| Notebook | Lean |
|---|---|
| row numbers `i₁, i₂, i₃` of `P`, `Q`, `R` (or column numbers `j₁, j₂, j₃`) | integers `i₁ i₂ i₃` |
| the rows of the smallest subgrid containing them | `Finset.Icc (min …) (max …)` |
-/

namespace Rediscovery.V3.Subgrid

/-- The biggest of the three differences is the distance between the extreme rows. -/
theorem biggest_difference (i₁ i₂ i₃ : ℤ) :
    max |i₁ - i₂| (max |i₁ - i₃| |i₂ - i₃|) = max i₁ (max i₂ i₃) - min i₁ (min i₂ i₃) := by
  rcases le_total i₁ i₂ with h12 | h12 <;> rcases le_total i₁ i₃ with h13 | h13 <;>
    rcases le_total i₂ i₃ with h23 | h23 <;>
    simp only [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos, h12, h13, h23, max_eq_left,
      max_eq_right, min_eq_left, min_eq_right] <;>
    omega

/-- **Notebook lines 1630–1634, CORRECTED.** "m = max(|i₁−i₂|, |i₁−i₃|, |i₂−i₃|) … Obviously the no. of
rows/columns must be equal to the biggest difference."

The number of rows (or columns) of the smallest subgrid containing the three squares is the biggest
difference **plus one**.

*Faithfulness: CORRECTED (the "+ 1" is missing in the notebook; see `as_written_false`).* -/
theorem rows_of_subgrid (i₁ i₂ i₃ : ℤ) :
    ((Finset.Icc (min i₁ (min i₂ i₃)) (max i₁ (max i₂ i₃))).card : ℤ)
      = max |i₁ - i₂| (max |i₁ - i₃| |i₂ - i₃|) + 1 := by
  rw [biggest_difference, Int.card_Icc_of_le]
  · ring
  · have h1 : min i₁ (min i₂ i₃) ≤ i₁ := min_le_left _ _
    have h2 : i₁ ≤ max i₁ (max i₂ i₃) := le_max_left _ _
    omega

/-- **The formula as written fails on the notebook's own example** (line 1478): `P(1, 3)`, `Q(2, 2)`,
`R(3, 1)` occupy rows 1, 2, 3, three rows (the notebook draws a `3 × 3` subgrid), and the biggest
difference of the row numbers is 2. -/
theorem as_written_false :
    (Finset.Icc (min (1 : ℤ) (min 2 3)) (max 1 (max 2 3))).card = 3
      ∧ max |(1 : ℤ) - 2| (max |(1 : ℤ) - 3| |(2 : ℤ) - 3|) = 2 := by
  constructor
  · decide
  · norm_num

end Rediscovery.V3.Subgrid
