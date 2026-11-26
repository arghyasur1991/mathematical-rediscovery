import Mathlib
import Rediscovery.Volume1.Ch6_Sec9_Sums

/-!
# Volume 2, lines 1608–1642: "An important theorem" (the addition formula) and what follows from it

Notebook: `diary/volume_2/raw_research_notebook.md` lines 1608–1642.

This is the working that became Volume 1 §6.3 (the "expansion" formulas (ii) and (v), the two formulas for
`F_m` with `m` odd and `m` even). Two things here are not in Volume 1:

* the proof of (i) by direct expansion of `F_m` (`F_m = F_{m−1} + F_{m−2} = 2F_{m−2} + F_{m−3} = …`);
  Volume 1 proves it by shifting the indices of `F_a F_b + F_{a−1} F_{b−1}`;
* Corr (1), the sum of the first `2n` squares through `F_3 + F_7 + … + F_{4n−1}`.

| Notebook | Meaning | Lean |
|---|---|---|
| `F_n`, `n` any integer | Fibonacci number, `F_0 = 0`, `F_1 = 1`, continued backwards | `Fz n` (Volume 1, `Ch6_Defs`) |
| `F_n`, `n` a whole number | the same | `F n` (Volume 1) |
| `(−1)^r` | `1` if `r` is even, `−1` if odd | `minusOnePow r` (Volume 1) |
-/

namespace Rediscovery.V2.FibExpansion

open Rediscovery.V1.Ch6

/-! ## Equation (i) (lines 1608–1616) -/

/-- **Notebook lines 1612–1614.** "`F_m = F_{m−1} + F_{m−2} = F_{m−2} + F_{m−2} + F_{m−3} = 2F_{m−2} + F_{m−3}
= F_{m−3} + 2F_{m−3} + 2F_{m−4} = 3F_{m−3} + 2F_{m−4}`": the first three lines of the expansion.

*Faithfulness: FAITHFUL. The rule of the series, three times.* -/
theorem first_expansions (m : ℤ) :
    Fz m = Fz (m - 1) + Fz (m - 2) ∧ Fz m = 2 * Fz (m - 2) + Fz (m - 3)
      ∧ Fz m = 3 * Fz (m - 3) + 2 * Fz (m - 4) := by
  have h1 : Fz m = Fz (m - 1) + Fz (m - 2) := by
    have h := Fz_sub_two m
    rw [h]; ring
  have h2 : Fz (m - 1) = Fz (m - 2) + Fz (m - 3) := by
    have h := Fz_sub_two (m - 1)
    rw [show m - 1 - 2 = m - 3 by ring, show m - 1 - 1 = m - 2 by ring] at h
    rw [h]; ring
  have h3 : Fz (m - 2) = Fz (m - 3) + Fz (m - 4) := by
    have h := Fz_sub_two (m - 2)
    rw [show m - 2 - 2 = m - 4 by ring, show m - 2 - 1 = m - 3 by ring] at h
    rw [h]; ring
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, h2]; ring
  · rw [h1, h2, h3]; ring

/-- One step of the notebook's expansion, in general: the coefficients `F_r, F_{r−1}` become
`F_{r+1}, F_r` when `F_{m−r+1}` is replaced by `F_{m−r} + F_{m−r−1}`. (In the three lines above the
coefficients are `1, 1`, then `2, 1`, then `3, 2`.) -/
theorem expansion_step (m r : ℤ) :
    Fz r * Fz (m - r + 1) + Fz (r - 1) * Fz (m - r)
      = Fz (r + 1) * Fz (m - r) + Fz r * Fz (m - r - 1) := by
  have h1 : Fz (m - r + 1) = Fz (m - r) + Fz (m - r - 1) := Fz_add_one (m - r)
  have h2 : Fz (r + 1) = Fz r + Fz (r - 1) := Fz_add_one r
  rw [h1, h2]
  ring

/-- **Notebook lines 1608–1616, "An important theorem", equation (i).**
"T.P. `F_m = F_r F_{m−r+1} + F_{r−1} F_{m−r}` … In this way, we get
`F_m = F_r F_{m−r+1} + F_{r−1} F_{m−r}` … (i)". Here for `r = 1, 2, 3, …` and any integer `m`.

The addition formula for Fibonacci numbers (`F_{a+b} = F_a F_{b+1} + F_{a−1} F_b`; in the library,
`Nat.fib_add`). It is equation (ii) of Volume 1 §6.3, where the proof is different (see the file header).

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's expansion; "in this way" is made an induction on
`r`.* -/
theorem important_theorem (m : ℤ) {r : ℕ} (hr : 1 ≤ r) :
    Fz m = Fz r * Fz (m - r + 1) + Fz ((r : ℤ) - 1) * Fz (m - r) := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ r _ ih =>
    have h := expansion_step m (r : ℤ)
    rw [ih, h]
    push_cast
    rw [show m - ((r : ℤ) + 1) + 1 = m - r by ring, show (r : ℤ) + 1 - 1 = r by ring,
      show m - ((r : ℤ) + 1) = m - r - 1 by ring]

/-- Equation (i) for every integer `r` (the notebook goes on to use it with `r = P + 1` and with negative
indices, line 1650). This is Volume 1's `expansion_ii`.

*Faithfulness: for `r ≥ 1` it is `important_theorem`; for the other `r` it is taken from Volume 1.* -/
theorem important_theorem_int (m r : ℤ) : Fz m = Fz r * Fz (m - r + 1) + Fz (r - 1) * Fz (m - r) := by
  have h := expansion_ii m r
  rw [show m + 1 - r = m - r + 1 by ring] at h
  exact h

/-- **Notebook lines 1618–1619, equation (ii).** "In the similar way, we can prove,
`F_m = (−1)^{r−1} (F_r F_{m+r+1} − F_{r+1} F_{m+r})` … (ii)".

d'Ocagne's identity. Equation (v) of Volume 1 §6.3.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook gives no steps ("in the similar way"); the proof is
Volume 1's (`expansion_v`, the same kind of step-by-step shift).* -/
theorem important_theorem_ii (m r : ℤ) :
    Fz m = minusOnePow (r - 1) * (Fz r * Fz (m + r + 1) - Fz (r + 1) * Fz (m + r)) := by
  have h := expansion_v m r
  have hsq := minusOnePow_mul_self (r - 1)
  linear_combination (-Fz m) * hsq + minusOnePow (r - 1) * h

/-! ## The two special cases (lines 1621–1629) -/

/-- **Notebook lines 1621–1622 (photograph `page43.jpg`).** "In (i) if we put r = (m+1)/2, we get
`F_m = (F_{(m+1)/2})² + (F_{(m−1)/2})²` if m is odd."

*Faithfulness: FAITHFUL. Substitution in (i), as in the notebook.* -/
theorem F_of_odd {m : ℤ} (hm : Odd m) : Fz m = Fz ((m + 1) / 2) ^ 2 + Fz ((m - 1) / 2) ^ 2 := by
  obtain ⟨j, rfl⟩ := hm
  have e1 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
  have e2 : (2 * j + 1 - 1) / 2 = j := by omega
  -- (i) with r = (m+1)/2 = j + 1
  have h := important_theorem_int (2 * j + 1) (j + 1)
  rw [show 2 * j + 1 - (j + 1) + 1 = j + 1 by ring, show j + 1 - 1 = j by ring,
    show 2 * j + 1 - (j + 1) = j by ring] at h
  rw [e1, e2, h]
  ring

/-- **Notebook lines 1624–1625.** "and if r = m/2, we get `F_m = F_{m/2} (F_{m/2+1} + F_{m/2−1})` if m is
even."

*Faithfulness: FAITHFUL. Substitution in (i).* -/
theorem F_of_even {m : ℤ} (hm : Even m) : Fz m = Fz (m / 2) * (Fz (m / 2 + 1) + Fz (m / 2 - 1)) := by
  obtain ⟨j, rfl⟩ := hm
  have e : (j + j) / 2 = j := by omega
  -- (i) with r = m/2 = j
  have h := important_theorem_int (j + j) j
  rw [show j + j - j + 1 = j + 1 by ring, show j + j - j = j by ring] at h
  rw [e, h]
  ring

/-- **Notebook lines 1626–1629 (photograph `page43.jpg`).**
"`= F_{m/2} (F_{m/2} + 2F_{m/2−1}) = (F_{m/2})² + 2 F_{m/2} F_{m/2−1} + (F_{m/2−1})² − (F_{m/2−1})²
= (F_{m/2} + F_{m/2−1})² − (F_{m/2−1})² = (F_{m/2+1})² − (F_{m/2−1})²`."

*Faithfulness: FAITHFUL. The notebook's four steps, one by one.* -/
theorem F_of_even_sq {m : ℤ} (hm : Even m) : Fz m = Fz (m / 2 + 1) ^ 2 - Fz (m / 2 - 1) ^ 2 := by
  have hrule : Fz (m / 2 + 1) = Fz (m / 2) + Fz (m / 2 - 1) := Fz_add_one (m / 2)
  calc Fz m
      = Fz (m / 2) * (Fz (m / 2 + 1) + Fz (m / 2 - 1)) := F_of_even hm
    _ = Fz (m / 2) * (Fz (m / 2) + 2 * Fz (m / 2 - 1)) := by rw [hrule]; ring
    _ = Fz (m / 2) ^ 2 + 2 * Fz (m / 2) * Fz (m / 2 - 1) + Fz (m / 2 - 1) ^ 2 - Fz (m / 2 - 1) ^ 2 := by
        ring
    _ = (Fz (m / 2) + Fz (m / 2 - 1)) ^ 2 - Fz (m / 2 - 1) ^ 2 := by ring
    _ = Fz (m / 2 + 1) ^ 2 - Fz (m / 2 - 1) ^ 2 := by rw [hrule]

/-! ## Corr (1): the sum of squares through `F_3 + F_7 + F_11 + …` (lines 1631–1638) -/

/-- **Notebook line 1633.** "∵ `F_1² + F_2² = F_3`, `F_3² + F_4² = F_7` and so on": two neighbouring squares
make one Fibonacci number, by the formula for odd index.

*Faithfulness: FAITHFUL. The odd case above, at index `4i + 3`.* -/
theorem sq_pair (i : ℕ) : F (2 * i + 1) ^ 2 + F (2 * i + 2) ^ 2 = F (4 * i + 3) := by
  have h := F_two_mul_add_one (2 * i + 1)
  rw [show 2 * (2 * i + 1) + 1 = 4 * i + 3 by ring, show 2 * i + 1 + 1 = 2 * i + 2 by ring] at h
  rw [h]
  ring

/-- **Notebook line 1634.** "∴ `S = F_3 + F_7 + F_11 + … + F_{4n−1}`", where
`S = (F_1)² + (F_2)² + … + (F_{2n})²`.

*Faithfulness: FAITHFUL, DETAIL ADDED ("and so on" made an induction on `n`).* -/
theorem sum_sq_eq_sum_F (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), F (j + 1) ^ 2 = ∑ i ∈ Finset.range n, F (4 * i + 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, ← sq_pair n, add_assoc]

/-- **Notebook line 1637 (photograph `page43.jpg`), equation (iii).**
"`= (F_{4n+2} + F_{4n} − 1) / 5`": the sum `F_3 + F_7 + … + F_{4n−1}`, by the formula for a sum of Fibonacci
numbers with indices in arithmetic progression (`m = 3`, `r = 4`).

On the page the `− 1` of the numerator sits low, next to the subscript `4n`. It is read as
`F_{4n+2} + F_{4n} − 1`, which is what the formula of line 1538 gives (`F_{4n+2} + F_{4n−1}` would be false: for
`n = 2`, `5 (F_3 + F_7) = 75` and `F_10 + F_7 = 68`).

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook says only that the sum "can be found out by applying"
the formula; the substitution is carried out here (denominator `F_4 + 2F_3 − 2 = 5`).* -/
theorem sum_F_4i3 (n : ℕ) : 5 * ∑ i ∈ Finset.range n, F (4 * i + 3) + 1 = F (4 * n + 2) + F (4 * n) := by
  -- the formula of line 1538 with m = 3, r = 4, last index 4n − 1
  have h := ap_sum_last 3 4 (k := n) (n := 4 * (n : ℤ) - 1) (by ring)
  have hD : apDenom 4 = 5 := by
    rw [apDenom, show (4 : ℤ) - 1 = 3 by ring, minusOnePow_odd ⟨1, by norm_num⟩]
    rfl
  rw [hD, show (4 : ℤ) - 1 = 3 by ring, minusOnePow_odd ⟨1, by norm_num⟩,
    show (3 : ℤ) - 4 = -1 by ring, Fz_neg_one, show Fz 3 = 2 from rfl,
    show 4 * (n : ℤ) - 1 + 4 = 4 * n + 3 by ring] at h
  -- F_{4n+3} − F_{4n−1} = F_{4n+2} + F_{4n}
  have r1 : Fz (4 * (n : ℤ) + 3) = Fz (4 * n + 1) + Fz (4 * n + 2) := by
    have := Fz_add_two (4 * (n : ℤ) + 1)
    rw [show 4 * (n : ℤ) + 1 + 2 = 4 * n + 3 by ring, show 4 * (n : ℤ) + 1 + 1 = 4 * n + 2 by ring] at this
    exact this
  have r2 : Fz (4 * (n : ℤ) + 1) = Fz (4 * n) + Fz (4 * n - 1) := Fz_add_one (4 * (n : ℤ))
  -- back to whole numbers
  have hcast : ((∑ i ∈ Finset.range n, F (4 * i + 3) : ℕ) : ℤ) = apSum 3 4 n := by
    rw [apSum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Fz_natCast]
    congr 1
    push_cast
    ring
  have e1 : Fz (4 * (n : ℤ) + 2) = (F (4 * n + 2) : ℤ) := by
    rw [← Fz_natCast]; congr 1
  have e2 : Fz (4 * (n : ℤ)) = (F (4 * n) : ℤ) := by
    rw [← Fz_natCast]; congr 1
  have hz : 5 * ((∑ i ∈ Finset.range n, F (4 * i + 3) : ℕ) : ℤ) + 1
      = (F (4 * n + 2) : ℤ) + (F (4 * n) : ℤ) := by
    rw [hcast, ← e1, ← e2]
    linear_combination h + r1 + r2
  exact_mod_cast hz

/-- **Notebook lines 1631–1634, Corr (1).** "`S = (F_1)² + (F_2)² + (F_3)² + … + (F_{2n})²` can be found out
by applying (1) … `= (F_{4n+2} + F_{4n} − 1) / 5`."

*Faithfulness: FAITHFUL, DETAIL ADDED (the two steps above put together).* -/
theorem sum_sq_two_mul (n : ℕ) :
    5 * ∑ j ∈ Finset.range (2 * n), F (j + 1) ^ 2 + 1 = F (4 * n + 2) + F (4 * n) := by
  rw [sum_sq_eq_sum_F, sum_F_4i3]

/-- **Notebook lines 1637–1638.** "By adding `(F_{2n+1})²`, we get `S = F_1² + … + (F_{2n+1})²
= (F_{4n+2} + F_{4n} − 1 + (F_{2n+1})² · 5) / 5`." (The next line on the page is struck out.)

*Faithfulness: FAITHFUL. One more term.* -/
theorem sum_sq_two_mul_succ (n : ℕ) :
    5 * ∑ j ∈ Finset.range (2 * n + 1), F (j + 1) ^ 2 + 1
      = F (4 * n + 2) + F (4 * n) + F (2 * n + 1) ^ 2 * 5 := by
  rw [Finset.sum_range_succ, mul_add, add_right_comm, sum_sq_two_mul]
  ring

/-- A check of Corr (1) against the closed form found later in the notebook (line 1908,
`F_1² + … + F_k² = F_k F_{k+1}`): the two agree exactly when `F_{4n+2} + F_{4n} − 1 = 5 F_{2n} F_{2n+1}`,
which is true. Not in the notebook. -/
theorem corr1_agrees_with_closed_form (n : ℕ) :
    5 * (F (2 * n) * F (2 * n + 1)) + 1 = F (4 * n + 2) + F (4 * n) := by
  rw [← sum_sq (2 * n), sum_sq_two_mul]

/-! ## Corr (2) (lines 1641–1642) -/

/-- **Notebook lines 1641–1642.** "(2) If we put r = a, m − r + 1 = b in (i), we get
`F_{a+b−1} = F_a F_b + F_{a−1} F_{b−1}`."

*Faithfulness: FAITHFUL. Substitution in (i).* -/
theorem corr_2 (a b : ℤ) : Fz (a + b - 1) = Fz a * Fz b + Fz (a - 1) * Fz (b - 1) := by
  have h := important_theorem_int (a + b - 1) a
  rw [show a + b - 1 - a + 1 = b by ring, show a + b - 1 - a = b - 1 by ring] at h
  exact h

end Rediscovery.V2.FibExpansion
