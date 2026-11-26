import Mathlib
import Rediscovery.Volume1.Ch6_Sec9_Sums

/-!
# Volume 2, lines 1536–1606: sums of Fibonacci numbers whose indices are in arithmetic progression

Notebook: `diary/volume_2/raw_research_notebook.md` lines 1536–1606 (the second half of "Fibonacci series
(Contd.)", which starts at line 1509). Scan photographs: `diary2/page41.jpg` and `page42.jpg`, and the left
page of `page43.jpg`.

The denominator of the combined formula (line 1598) is the notebook's own slip.

This passage is the working from which Volume 1 §6.9.1 was later copied out. Volume 1 keeps only the formula
for `F_m + F_{m+r} + … + F_n` and proves it by induction. Volume 2 has two more things:

* the step from the form of the formula first found (line 1058, in the file before this one) to the final
  form (line 1538);
* the **alternating** sum `F_m − F_{m+r} + F_{m+2r} − …` (lines 1543–1606), which is not in Volume 1.

| Notebook | Meaning | Lean |
|---|---|---|
| `F_n`, `n` any integer | Fibonacci number, `F_0 = 0`, `F_1 = 1`, continued backwards | `Fz n` (Volume 1, `Ch6_Defs`) |
| `(−1)^r`, `r` any integer | `1` if `r` is even, `−1` if odd | `minusOnePow r` (Volume 1) |
| `F_m + F_{m+r} + … + F_n` (`k` terms) | `Σ_{j<k} F_{m+rj}`, `n = m + r(k−1)` | `apSum m r k` (Volume 1, `Ch6_Sec9_Sums`) |
| `F_r + 2F_{r−1} − (1 + (−1)^r)` | the denominator of the formula | `denom r` |
| `F_m − F_{m+r} + F_{m+2r} − … F_n` | `Σ_{j<k} (−1)^j F_{m+rj}` | `altSum m r k` |

The notebook writes its formulas as quotients. They are stated here cross-multiplied, `S · denominator =
numerator`, in the integers (the denominator is not zero when `r ≠ 0`: Volume 1, `apDenom_ne_zero`).
-/

namespace Rediscovery.V2.FibSumsAP

open Rediscovery.V1.Ch6

/-! ## The denominator and the identity of line 1523 -/

/-- **Notebook lines 1513, 1538.** The denominator as Volume 2 writes it:
`F_r + 2F_{r−1} − (1 + (−1)^r)`. -/
def denom (r : ℤ) : ℤ := Fz r + 2 * Fz (r - 1) - (1 + minusOnePow r)

/-- Volume 2's denominator is Volume 1's (`F_{r−1} + F_{r+1} − (1 + (−1)^r)`, line 2282 of Volume 1): the
same number, written with `F_{r+1} = F_r + F_{r−1}`. In modern terms `L_r − 1 − (−1)^r`. -/
theorem denom_eq_apDenom (r : ℤ) : denom r = apDenom r := by
  rw [apDenom_eq, denom, cLucas_eq]
  ring

/-- For odd `r` the denominator is `F_r + 2F_{r−1}` (line 1563). -/
theorem denom_of_odd {r : ℤ} (hr : Odd r) : denom r = Fz r + 2 * Fz (r - 1) := by
  rw [denom, minusOnePow_odd hr]
  ring

/-- **Notebook line 1523 (statement) and lines 1525–1536 (proof, "Hence, proved").**
"Now, we can prove `F_r F_{n+r−1} − F_{r−1} F_{n+r} = (−1)^{r+1} F_n`."

Known as d'Ocagne's identity. The proof (lowering both indices `r` times) lies in the file before this one;
it is the argument of Volume 1 §6.3 (iv), and the Lean proof is that one (`expansion_iv`).

*Faithfulness: restatement of a result proved in lines 1525–1536; taken here from Volume 1.* -/
theorem ocagne (n r : ℤ) :
    Fz r * Fz (n + r - 1) - Fz (r - 1) * Fz (n + r) = minusOnePow (r + 1) * Fz n := by
  have h := expansion_iv n r
  have e : minusOnePow (r + 1) = minusOnePow (r - 1) := by
    rw [minusOnePow_succ, minusOnePow_pred]
  rw [e, h]

/-! ## The final form of the formula (lines 1538–1541) -/

/-- **Notebook lines 1518–1538.** "Removing the brackets in the formula, we get numerator
`N_r = F_r F_{n+r−1} − F_r F_{m−1} − F_{r−1} F_{n+r} + F_{n+r} + F_{r−1} F_m − F_m
= (F_r F_{n+r−1} − F_{r−1} F_{n+r}) − (F_r F_{m−1} − F_{r−1} F_m) + F_{n+r} − F_m`", and then, by the identity
of line 1523 used twice, `= (−1)^{r+1} (F_n − F_{m−r}) + (F_{n+r} − F_m)`.

*Faithfulness: FAITHFUL. Regroup, then the identity of line 1523 at `n` and at `m − r`.* -/
theorem numerator_simplified (m n r : ℤ) :
    Fz r * (Fz (n + r - 1) - Fz (m - 1)) - (Fz (r - 1) - 1) * (Fz (n + r) - Fz m)
      = minusOnePow (r + 1) * (Fz n - Fz (m - r)) + (Fz (n + r) - Fz m) := by
  -- the identity of line 1523 at n
  have h1 := ocagne n r
  -- and at m − r, where it reads F_r F_{m−1} − F_{r−1} F_m = (−1)^{r+1} F_{m−r}
  have h2 := ocagne (m - r) r
  rw [show m - r + r - 1 = m - 1 by ring, show m - r + r = m by ring] at h2
  linear_combination h1 - h2

/-- **Notebook line 1538, the step "∴".** If a sum `S` satisfies the formula in the form of line 1058
(`S = [F_r (F_{n+r−1} − F_{m−1}) − (F_{r−1} − 1)(F_{n+r} − F_m)] / [F_r + 2F_{r−1} − (1 + (−1)^r)]`), then it
satisfies it in the final form
`S = [(−1)^{r+1} (F_n − F_{m−r}) + (F_{n+r} − F_m)] / [F_r + 2F_{r−1} − (1 + (−1)^r)]`.

*Faithfulness: FAITHFUL. This is exactly the notebook's step; the formula of line 1058 itself belongs to the
file before this one.* -/
theorem formula_1243_of_formula_839 (m n r S : ℤ)
    (h839 : S * denom r
      = Fz r * (Fz (n + r - 1) - Fz (m - 1)) - (Fz (r - 1) - 1) * (Fz (n + r) - Fz m)) :
    S * denom r = minusOnePow (r + 1) * (Fz n - Fz (m - r)) + (Fz (n + r) - Fz m) := by
  rw [h839, numerator_simplified]

/-- **Notebook line 1538.**
"∴ Σ = [(−1)^{r+1} (F_n − F_{m−r}) + (F_{n+r} − F_m)] / [F_r + 2F_{r−1} − (1 + (−1)^r)]", the sum being
`F_m + F_{m+r} + … + F_n` (`k` terms, `n = m + r(k−1)`).

This is the formula of Volume 1 §6.9.1 (line 2282 there), known in the literature as the sum of Fibonacci
numbers with indices in arithmetic progression.

*Faithfulness: the statement is the notebook's. The Lean proof is Volume 1's induction on the number of terms
(`ap_sum`), not the derivation of lines 1012–1060, which is outside this file. See
`formula_1243_of_formula_839` for the step made here.* -/
theorem sum_formula (m r : ℤ) (k : ℕ) {n : ℤ} (hn : n = m + r * (k - 1)) :
    apSum m r k * denom r = minusOnePow (r + 1) * (Fz n - Fz (m - r)) + (Fz (n + r) - Fz m) := by
  have e : minusOnePow (r + 1) = minusOnePow (r - 1) := by
    rw [minusOnePow_succ, minusOnePow_pred]
  rw [denom_eq_apDenom, e]
  exact ap_sum_last m r hn

/-- **Notebook lines 1058 and 1511–1513.** The formula in the form first found, proved here from the final
form. So the two forms are equivalent, and both are true.

*Faithfulness: not the notebook's derivation (lines 1012–1060, the file before this one); obtained backwards
from `sum_formula`.* -/
theorem sum_formula_839 (m r : ℤ) (k : ℕ) {n : ℤ} (hn : n = m + r * (k - 1)) :
    apSum m r k * denom r
      = Fz r * (Fz (n + r - 1) - Fz (m - 1)) - (Fz (r - 1) - 1) * (Fz (n + r) - Fz m) := by
  rw [numerator_simplified]
  exact sum_formula m r k hn

/-- **Notebook lines 1540–1541.** "Putting m = r, we get
`S_r = F_r + F_{2r} + … + F_{rk} = [(−1)^{r+1} F_{rk} + F_{r(k+1)} − F_r] / [F_r + 2F_{r−1} − (1 + (−1)^r)]`."

Putting `m = r` in the formula gives the last term `− F_r` (`F_{m−r} = F_0 = 0`).

*Faithfulness: FAITHFUL. Substitution `m = r`, `n = rk`, as in the notebook.* -/
theorem S_r (r : ℤ) (k : ℕ) :
    apSum r r k * denom r = minusOnePow (r + 1) * Fz (r * k) + Fz (r * (k + 1)) - Fz r := by
  have h := sum_formula r r k (n := r * k) (by ring)
  rw [sub_self, Fz_zero, sub_zero, show r * (k : ℤ) + r = r * (k + 1) by ring] at h
  rw [h]
  ring

/-- **Notebook lines 1558–1559.** "(1) In all the above formulas, r ≠ 0. If r = 0,
`S = F_m + … + F_m = k F_m` (k terms)."

*Faithfulness: FAITHFUL. A sum of `k` equal terms.* -/
theorem apSum_r_zero (m : ℤ) (k : ℕ) : apSum m 0 k = k * Fz m := by
  simp [apSum]

/-- The reason for "r ≠ 0": at `r = 0` the denominator is `0` (and for `r ≠ 0` it is not: Volume 1,
`apDenom_ne_zero`). -/
theorem denom_zero : denom 0 = 0 := by
  rw [denom_eq_apDenom, apDenom_zero]

theorem denom_ne_zero {r : ℤ} (hr : r ≠ 0) : denom r ≠ 0 := by
  rw [denom_eq_apDenom]
  exact apDenom_ne_zero hr

/-! ## The alternating sum, Case I: `r` odd (lines 1543–1563) -/

/-- **Notebook line 1543.** "Finding sum of series `S = F_m − F_{m+r} + F_{m+2r} − … F_n`": the sum of
`k` terms with alternating signs, the last index being `n = m + r(k−1)`. -/
def altSum (m r : ℤ) (k : ℕ) : ℤ := ∑ j ∈ Finset.range k, (-1) ^ j * Fz (m + r * j)

theorem altSum_succ (m r : ℤ) (k : ℕ) :
    altSum m r (k + 1) = altSum m r k + (-1) ^ k * Fz (m + r * k) :=
  Finset.sum_range_succ _ _

/-- **Notebook lines 1545–1548.** "We know, F_1 = 1, F_0 = 0 … F_{−2} = F_0 − F_{−1} = 0 − 1 = −1,
F_{−3} = F_{−1} − F_{−2} = 1 − (−1) = 2 and so on. ∴ `F_{−r} = (−1)^{r−1} F_r`."

The notebook reads the rule off the first few backward terms. It is proved in Volume 1 §6.5 (`Fz_neg`), from
the rule of multiples.

*Faithfulness: STATEMENT ONLY here (examples and "and so on"); the proof is Volume 1's.* -/
theorem F_neg (r : ℤ) : Fz (-r) = minusOnePow (r - 1) * Fz r := Fz_neg r

/-- The first backward terms, as the notebook computes them. -/
theorem F_neg_examples : Fz (-1) = 1 ∧ Fz (-2) = -1 ∧ Fz (-3) = 2 := ⟨rfl, rfl, rfl⟩

/-- For odd `r`, `(−1)^{rj} = (−1)^j`. -/
theorem minusOnePow_odd_mul {r : ℤ} (hr : Odd r) (j : ℕ) : minusOnePow (r * j) = (-1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show r * ((j + 1 : ℕ) : ℤ) = r * j + r by push_cast; ring, minusOnePow_add, ih,
      minusOnePow_odd hr, pow_succ]

/-- **Notebook lines 1550–1551.** "∴ If r is odd, `F_{−(m+r)}` and `F_{−m}` will have opposite signs":
going from `m` to `m + r` reverses the sign that relates `F_{−x}` to `F_x`.

*Faithfulness: FAITHFUL. Read off `F_{−r} = (−1)^{r−1} F_r`.* -/
theorem opposite_signs {r : ℤ} (hr : Odd r) (m : ℤ) :
    minusOnePow (m + r - 1) = -minusOnePow (m - 1) := by
  rw [show m + r - 1 = m - 1 + r by ring, minusOnePow_add, minusOnePow_odd hr]
  ring

/-- **Notebook lines 1552–1553.** "Hence, if m is odd, `S = F_{−m} + F_{−m−r} + F_{−m−2r} + … F_{−n}`."
For any `m`, with the sign `(−1)^{m−1}` in front (it is `1` when `m` is odd; the notebook treats only that
case).

*Faithfulness: FAITHFUL, DETAIL ADDED. Term by term from `F_{−x} = (−1)^{x−1} F_x`; the case of even `m`
is added.* -/
theorem altSum_eq_neg_index {r : ℤ} (hr : Odd r) (m : ℤ) (k : ℕ) :
    altSum m r k = minusOnePow (m - 1) * ∑ j ∈ Finset.range k, Fz (-m - r * j) := by
  rw [altSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := Fz_neg (m + r * j)
  have hs : minusOnePow (m + r * j - 1) = minusOnePow (m - 1) * (-1) ^ j := by
    rw [show m + r * (j : ℤ) - 1 = m - 1 + r * j by ring, minusOnePow_add, minusOnePow_odd_mul hr]
  rw [show -m - r * (j : ℤ) = -(m + r * j) by ring, h, hs]
  have hsq := minusOnePow_mul_self (m - 1)
  linear_combination (-(-1 : ℤ) ^ j * Fz (m + r * j)) * hsq

/-- The sum `F_{−m} + F_{−m−r} + … + F_{−n}` read from the other end is a sum of the first kind, starting
at `−n` with the same common difference `r`. (Lines 1554–1555: "It is similar to the above formula. So in the
formula if we put n = −m, m = −n …") -/
theorem sum_neg_index_eq_apSum (m r : ℤ) (k : ℕ) {n : ℤ} (hn : n = m + r * (k - 1)) :
    ∑ j ∈ Finset.range k, Fz (-m - r * j) = apSum (-n) r k := by
  rw [apSum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < k := Finset.mem_range.mp hj
  have e : ((k - 1 - j : ℕ) : ℤ) = (k : ℤ) - 1 - j := by omega
  rw [e, hn]
  congr 1
  ring

/-- **Notebook lines 1554–1556.** "So in the formula if we put n = −m, m = −n, we get
`S = [(−1)^{r+1} (F_{−m} − F_{−n−r}) + (F_{−m+r} − F_{−n})] / [F_r + 2F_{r−1} − (1 + (−1)^r)]`", for odd `r`
and odd `m`.

*Faithfulness: FAITHFUL. The formula of line 1538 applied to the sum read backwards.* -/
theorem altSum_odd_first {r m : ℤ} (hr : Odd r) (hm : Odd m) (k : ℕ) {n : ℤ}
    (hn : n = m + r * (k - 1)) :
    altSum m r k * denom r
      = minusOnePow (r + 1) * (Fz (-m) - Fz (-n - r)) + (Fz (-m + r) - Fz (-n)) := by
  have hsign : minusOnePow (m - 1) = 1 := minusOnePow_even (Odd.sub_odd hm odd_one)
  rw [altSum_eq_neg_index hr, hsign, one_mul, sum_neg_index_eq_apSum m r k hn]
  exact sum_formula (-n) r k (n := -m) (by rw [hn]; ring)

/-- **Notebook lines 1561–1563.** "Putting `F_{−k} = (−1)^{k−1} F_k` in each place and simplifying, we
finally get `S = [(F_m − F_{m−r}) + (−1)^{m−n} (F_{n+r} − F_n)] / [F_r + 2F_{r−1}]`", for odd `r`.

The result holds for every `m`, odd or even (the notebook derives it for odd `m`).

*Faithfulness: CORRECTED (one index), otherwise FAITHFUL, DETAIL ADDED: the notebook's substitution, carried
out; the case of even `m` is added.* -/
theorem altSum_odd {r : ℤ} (hr : Odd r) (m : ℤ) (k : ℕ) {n : ℤ} (hn : n = m + r * (k - 1)) :
    altSum m r k * (Fz r + 2 * Fz (r - 1))
      = (Fz m - Fz (m - r)) + minusOnePow (m - n) * (Fz (n + r) - Fz n) := by
  -- the sum read backwards, and the formula of line 1538 for it
  have hT := sum_formula (-n) r k (n := -m) (by rw [hn]; ring)
  rw [denom_of_odd hr, minusOnePow_even (Odd.add_odd hr odd_one), one_mul] at hT
  -- "Putting F_{−k} = (−1)^{k−1} F_k in each place"
  have e1 : Fz (-m) = minusOnePow (m - 1) * Fz m := Fz_neg m
  have e2 : Fz (-n - r) = -(minusOnePow (n - 1) * Fz (n + r)) := by
    rw [show -n - r = -(n + r) by ring, Fz_neg, show n + r - 1 = n - 1 + r by ring, minusOnePow_add,
      minusOnePow_odd hr]
    ring
  have e3 : Fz (-m + r) = -(minusOnePow (m - 1) * Fz (m - r)) := by
    rw [show -m + r = -(m - r) by ring, Fz_neg, show m - r - 1 = m - 1 - r by ring, minusOnePow_sub,
      minusOnePow_odd hr]
    ring
  have e4 : Fz (-n) = minusOnePow (n - 1) * Fz n := Fz_neg n
  have e5 : minusOnePow (m - n) = minusOnePow (m - 1) * minusOnePow (n - 1) := by
    rw [← minusOnePow_sub]
    congr 1
    ring
  rw [e1, e2, e3, e4] at hT
  rw [altSum_eq_neg_index hr, sum_neg_index_eq_apSum m r k hn, e5]
  have hsq := minusOnePow_mul_self (m - 1)
  linear_combination minusOnePow (m - 1) * hT + (Fz m - Fz (m - r)) * hsq

/-! ## The alternating sum, Case II and the combined formula (lines 1565–1606) -/

/-- **Notebook lines 1585–1587 (and 1277–1278 for the other parity).** "When (n−m)/r is even,
`S = F_m + F_{m+2r} + … + F_n − (F_{m+r} + F_{m+3r} + … + F_{n−r})`": the alternating sum is the terms in the
even places minus the terms in the odd places, and each of the two is a sum of the first kind with common
difference `2r`. Here for an even number `2t` of terms. -/
theorem altSum_two_mul (m r : ℤ) (t : ℕ) :
    altSum m r (2 * t) = apSum m (2 * r) t - apSum (m + r) (2 * r) t := by
  induction t with
  | zero => simp [altSum, apSum]
  | succ t ih =>
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, altSum_succ, altSum_succ, ih, apSum_succ, apSum_succ,
      pow_succ, pow_mul]
    have e1 : m + r * ((2 * t : ℕ) : ℤ) = m + 2 * r * t := by push_cast; ring
    have e2 : m + r * ((2 * t + 1 : ℕ) : ℤ) = m + r + 2 * r * t := by push_cast; ring
    rw [e1, e2]
    norm_num
    ring

/-- The same for an odd number `2t + 1` of terms. -/
theorem altSum_two_mul_succ (m r : ℤ) (t : ℕ) :
    altSum m r (2 * t + 1) = apSum m (2 * r) (t + 1) - apSum (m + r) (2 * r) t := by
  rw [altSum_succ, altSum_two_mul, apSum_succ, pow_mul]
  have e1 : m + r * ((2 * t : ℕ) : ℤ) = m + 2 * r * t := by push_cast; ring
  rw [e1]
  norm_num
  ring

/-- The formula of line 1538 for common difference `2r`, where `(−1)^{2r+1} = −1`:
`S · k = −(F_n − F_{m−2r}) + (F_{n+2r} − F_m)`, with `k` the denominator for `2r`
(the notebook's "let k = …", line 1574). -/
theorem sum_formula_two_mul (m r : ℤ) (t : ℕ) {n : ℤ} (hn : n = m + 2 * r * (t - 1)) :
    apSum m (2 * r) t * denom (2 * r) = -(Fz n - Fz (m - 2 * r)) + (Fz (n + 2 * r) - Fz m) := by
  have h := sum_formula m (2 * r) t hn
  rw [minusOnePow_odd (⟨r, rfl⟩ : Odd (2 * r + 1))] at h
  rw [h]
  ring

/-- **Notebook lines 1574–1583, equation (i).** When `(n − m)/r` is odd (an even number of terms):
`S = [(F_{m−2r} − F_{m−r} − F_m + F_{m+r}) − (F_{n−r} − F_n − F_{n+r} + F_{n+2r})] / k`, where `k` is the
denominator for common difference `2r`.

What is formalized is the computation the notebook sets out (`page42.jpg`): split the sum, apply the formula
of line 1538 to each half, collect.

*Faithfulness: FAITHFUL, DETAIL ADDED (the method is the notebook's).* -/
theorem altSum_i (m r : ℤ) (t : ℕ) {n : ℤ} (hn : n = m + r * (2 * t - 1)) :
    altSum m r (2 * t) * denom (2 * r)
      = (Fz (m - 2 * r) - Fz (m - r) - Fz m + Fz (m + r))
        - (Fz (n - r) - Fz n - Fz (n + r) + Fz (n + 2 * r)) := by
  -- the terms in the even places: F_m + F_{m+2r} + … + F_{n−r}
  have h1 := sum_formula_two_mul m r t (n := n - r) (by rw [hn]; ring)
  -- the terms in the odd places: F_{m+r} + F_{m+3r} + … + F_n
  have h2 := sum_formula_two_mul (m + r) r t (n := n) (by rw [hn]; ring)
  rw [show n - r + 2 * r = n + r by ring] at h1
  rw [show m + r - 2 * r = m - r by ring] at h2
  rw [altSum_two_mul, sub_mul, h1, h2]
  ring

/-- **Notebook lines 1585–1595, equation (ii).** "When (n−m)/r is even" (an odd number of terms):
`S = [(F_{m−2r} − F_{m−r} − F_m + F_{m+r}) + (F_{n−r} − F_n − F_{n+r} + F_{n+2r})] / k`.

*Faithfulness: FAITHFUL, DETAIL ADDED, as for (i).* -/
theorem altSum_ii (m r : ℤ) (t : ℕ) {n : ℤ} (hn : n = m + r * (2 * t)) :
    altSum m r (2 * t + 1) * denom (2 * r)
      = (Fz (m - 2 * r) - Fz (m - r) - Fz m + Fz (m + r))
        + (Fz (n - r) - Fz n - Fz (n + r) + Fz (n + 2 * r)) := by
  -- the terms in the even places: F_m + F_{m+2r} + … + F_n
  have h1 := sum_formula_two_mul m r (t + 1) (n := n) (by rw [hn]; push_cast; ring)
  -- the terms in the odd places: F_{m+r} + F_{m+3r} + … + F_{n−r}
  have h2 := sum_formula_two_mul (m + r) r t (n := n - r) (by rw [hn]; ring)
  rw [show n - r + 2 * r = n + r by ring, show m + r - 2 * r = m - r by ring] at h2
  rw [altSum_two_mul_succ, sub_mul, h1, h2]
  ring

/-- **Notebook lines 1597–1603 (photograph `page43.jpg`, left page).** "Combining (i) and (ii), we get
`S = [(F_{m−2r} − F_{m−r} − F_m + F_{m+r}) + (−1)^{(n−m)/r} (F_{n−r} − F_n − F_{n+r} + F_{n+2r})] / […]`.
This eqⁿ is also satisfied whether r is even or odd (r ≠ 0)."

Here `x = (n − m)/r` is the number of terms less one, so the sum has `x + 1` terms.

**The denominator.** On the page the denominator is written `F_r + 2F_{r−1} − (1 + (−1)^r)`, the denominator
for common difference `r`. Equations (i) and (ii) have the denominator for common difference `2r`,
`F_{2r} + 2F_{2r−1} − (1 + (−1)^{2r})` (in modern terms `L_{2r} − 2`), and with that the combined formula is
true for every `r`. As written it is false: see `altSum_combined_as_written_false`.

*Faithfulness: CORRECTED (the denominator). The proof is the notebook's: (i) or (ii) according to the parity
of `x`.* -/
theorem altSum_combined (m r : ℤ) (x : ℕ) {n : ℤ} (hn : n = m + r * x) :
    altSum m r (x + 1) * denom (2 * r)
      = (Fz (m - 2 * r) - Fz (m - r) - Fz m + Fz (m + r))
        + (-1) ^ x * (Fz (n - r) - Fz n - Fz (n + r) + Fz (n + 2 * r)) := by
  rcases Nat.even_or_odd' x with ⟨t, rfl | rfl⟩
  · -- x even: equation (ii)
    rw [altSum_ii m r t (n := n) (by rw [hn]; push_cast; ring), pow_mul]
    norm_num
  · -- x odd: equation (i)
    rw [show 2 * t + 1 + 1 = 2 * (t + 1) by ring,
      altSum_i m r (t + 1) (n := n) (by rw [hn]; push_cast; ring), pow_succ, pow_mul]
    norm_num
    ring

/-- The combined formula with the denominator as written on the page fails for `m = 1`, `r = 2`, three
terms (`n = 5`): `F_1 − F_3 + F_5 = 4`, the written denominator is `F_2 + 2F_1 − 2 = 1`, and the numerator is
`(F_{−3} − F_{−1} − F_1 + F_3) + (F_3 − F_5 − F_7 + F_9) = 2 + 18 = 20`. (The right denominator is
`F_4 + 2F_3 − 2 = 5`.) -/
theorem altSum_combined_as_written_false :
    altSum 1 2 3 * denom 2
      ≠ (Fz (1 - 2 * 2) - Fz (1 - 2) - Fz 1 + Fz (1 + 2))
        + (-1) ^ 2 * (Fz (5 - 2) - Fz 5 - Fz (5 + 2) + Fz (5 + 2 * 2)) := by
  have h2 : minusOnePow 2 = 1 := minusOnePow_even ⟨1, by norm_num⟩
  have hS : altSum 1 2 3 = 4 := by
    simp only [altSum, Finset.sum_range_succ, Finset.sum_range_zero]
    rfl
  have hD : denom 2 = 1 := by
    rw [denom, h2]
    rfl
  rw [hS, hD, show Fz (1 - 2 * 2) = 2 from rfl, show Fz (1 - 2) = 1 from rfl, show Fz 1 = 1 from rfl,
    show Fz (1 + 2) = 2 from rfl, show Fz (5 - 2) = 2 from rfl, show Fz 5 = 5 from rfl,
    show Fz (5 + 2) = 13 from rfl, show Fz (5 + 2 * 2) = 34 from rfl]
  norm_num

/-- The same example with the right denominator: `4 · 5 = 20`. -/
theorem altSum_combined_example : altSum 1 2 3 = 4 ∧ denom (2 * 2) = 5 := by
  have h4 : minusOnePow (2 * 2) = 1 := minusOnePow_even ⟨2, by norm_num⟩
  refine ⟨?_, ?_⟩
  · simp only [altSum, Finset.sum_range_succ, Finset.sum_range_zero]
    rfl
  · rw [denom, h4]
    rfl

/-- **Notebook lines 1604–1606 (photograph `page43.jpg`).** "If r = 0, `S = F_m − F_m + F_m − …` to n terms.
If n is even, S = 0, else, n is odd, `S = F_m`."

*Faithfulness: FAITHFUL. The terms cancel in pairs.* -/
theorem altSum_r_zero_even (m : ℤ) (t : ℕ) : altSum m 0 (2 * t) = 0 := by
  rw [altSum_two_mul]
  simp [apSum]

theorem altSum_r_zero_odd (m : ℤ) (t : ℕ) : altSum m 0 (2 * t + 1) = Fz m := by
  rw [altSum_two_mul_succ]
  simp [apSum]
  ring

end Rediscovery.V2.FibSumsAP
