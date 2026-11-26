import Rediscovery.Volume1.Ch6_Sec6_Primes
import Rediscovery.Volume1.Ch6_Sec7_LawOfMeans

/-!
# Volume 1, Chapter 6, §6.9: sum to series of the Fibonacci series

Diary: `diary/volume_1/math_research_diary.md` lines 2277–2433 (pages 70–75).

| Diary | Meaning | Lean |
|---|---|---|
| `F_n`, `n` any integer | Fibonacci number | `Fz n` (`F n` for a whole number `n`) |
| `(−1)ⁿ`, `n` an integer | sign | `minusOnePow n` |
| `S_m` (for fixed `r`, `k`) | `F_m + F_{m+r} + … + F_{m+r(k−1)}`, a sum of `k` terms | `apSum m r k` |
| `C` | `F_{r−1} + F_{r+1} − 1 + (−1)^{r−1}`, the denominator of the formula | `apDenom r` |
| the numerator | `(−1)^{r−1}(F_{m+r(k−1)} − F_{m−r}) + (F_{m+rk} − F_m)` | `apNum m r k` |
| `P(m, k)` | the formula of §6.9.1 for `k` terms starting at index `m` | `apSum m r k * apDenom r = apNum m r k` |

§6.9.1: the sum of Fibonacci numbers whose indices are in arithmetic progression. §6.9.2: the sum of the
squares.

The diary proves the formula of §6.9.1 with the denominator multiplied across ("T.P. (F_m + F_{m+r})(F_{r−1}
+ F_{r+1} − 1 + (−1)^{r−1}) = …", "where C … gets cancelled"). It is stated that way here, and as a quotient
for `r ≠ 0` (`ap_sum_div`); for `r = 0` the denominator is zero.
-/

namespace Rediscovery.V1.Ch6

/-! ## §6.9.1: indices in arithmetic progression (pages 70–73) -/

/-- **Diary line 2281 (page 70).** "If index of a finite no. of fibonacci elements are in A.P, say
m, m + r, …, m + r(k − 1)": the sum `F_m + F_{m+r} + … + F_{m+r(k−1)}` of `k` terms. The diary calls it `S_m`
(line 2366). -/
def apSum (m r : ℤ) (k : ℕ) : ℤ := ∑ j ∈ Finset.range k, Fz (m + r * j)

/-- **Diary line 2346 (page 73).** "C = F_{r−1} + F_{r+1} − 1 + (−1)^{r−1}", the denominator of the formula.
In the statement (line 2282) it is written `F_{r−1} + F_{r+1} − (1 + (−1)^r)`; see `apDenom_eq`. In modern
terms `L_r − 1 − (−1)^r`. -/
def apDenom (r : ℤ) : ℤ := Fz (r - 1) + Fz (r + 1) - 1 + minusOnePow (r - 1)

/-- **Diary line 2282 (page 70).** The numerator of the formula:
`(−1)^{r−1} (F_{m+r(k−1)} − F_{m−r}) + (F_{m+rk} − F_m)`. -/
def apNum (m r : ℤ) (k : ℕ) : ℤ :=
  minusOnePow (r - 1) * (Fz (m + r * (k - 1)) - Fz (m - r)) + (Fz (m + r * k) - Fz m)

/-- The sum of `k + 1` terms is the sum of `k` terms and one more. -/
theorem apSum_succ (m r : ℤ) (k : ℕ) : apSum m r (k + 1) = apSum m r k + Fz (m + r * k) :=
  Finset.sum_range_succ _ _

/-- The two ways the diary writes the denominator (lines 2282 and 2296) agree. -/
theorem apDenom_eq (r : ℤ) : apDenom r = cLucas r - (1 + minusOnePow r) := by
  rw [apDenom, cLucas, minusOnePow_pred]
  ring

/-- **Diary lines 2292–2319 (page 71), Step I: `P(m, 2)`.** "For k = 2, we shall prove P(m, 2) is true, i.e.
T.P. (F_m + F_{m+r})(F_{r−1} + F_{r+1} − 1 + (−1)^{r−1}) = (−1)^{r−1} F_{m+r} + (−1)^r F_{m−r} + F_{m+2r} − F_m."

The diary's proof (from the scan of page 71):
- "Expanding F_{m−r} and F_{m+2r}": `F_{m−r} = F_{−r} F_{m+1} + F_{−r−1} F_m` and
  `F_{m+2r} = F_{r+1} F_{m+r} + F_r F_{m+r−1}` (equation (ii) of §6.3);
- `(−1)^r (F_{−r} F_{m+1} + F_{−r−1} F_m) = F_{r+1} F_m − F_r F_{m+1}` (§6.5);
- after cancelling: "T.P. F_m F_{r−1} + F_r F_{m+1} = F_r F_{m+r−1} − F_{r−1} F_{m+r} + F_{m+r} + (−1)^r F_m";
- the left side is `F_{m+r}` (equation (ii)) and `F_r F_{m+r−1} − F_{r−1} F_{m+r} = (−1)^{r−1} F_m` (§6.3 (2)):
  "T.P. F_{m+r} = (−1)^{r−1} F_m + F_{m+r} − (−1)^{r−1} F_m = F_{m+r}, which is definitely true."

*Faithfulness: FAITHFUL. The four expansions the diary uses, then its cancellations in one step.* -/
theorem ap_two (m r : ℤ) :
    (Fz m + Fz (m + r)) * apDenom r
      = minusOnePow (r - 1) * (Fz (m + r) - Fz (m - r)) + (Fz (m + 2 * r) - Fz m) := by
  have hε : minusOnePow (r - 1) * minusOnePow (r - 1) = 1 := minusOnePow_mul_self _
  have he : minusOnePow r = -minusOnePow (r - 1) := by rw [minusOnePow_pred]; ring
  -- "Expanding F_{m−r}": F_{m−r} = F_{−r} F_{m+1} + F_{−r−1} F_m
  have hA : Fz (m - r) = Fz (-r) * Fz (m + 1) + Fz (-r - 1) * Fz m := by
    have h := expansion_ii (m - r) (-r)
    rwa [show m - r + 1 - -r = m + 1 by ring, show m - r - -r = m by ring] at h
  -- "and F_{m+2r}": F_{m+2r} = F_{r+1} F_{m+r} + F_r F_{m+r−1}
  have hB : Fz (m + 2 * r) = Fz (r + 1) * Fz (m + r) + Fz r * Fz (m + r - 1) := by
    have h := expansion_ii (m + 2 * r) (r + 1)
    rwa [show m + 2 * r + 1 - (r + 1) = m + r by ring, show r + 1 - 1 = r by ring,
      show m + 2 * r - (r + 1) = m + r - 1 by ring] at h
  -- F_{−r} = (−1)^{r−1} F_r and F_{−r−1} = (−1)^r F_{r+1}
  have hnr : Fz (-r) = minusOnePow (r - 1) * Fz r := Fz_neg r
  have hnr1 : Fz (-r - 1) = -minusOnePow (r - 1) * Fz (r + 1) := by
    rw [show -r - 1 = -(r + 1) by ring, Fz_neg, show r + 1 - 1 = r by ring, he]
  -- F_m F_{r−1} + F_r F_{m+1} = F_{m+r}
  have hC : Fz (m + r) = Fz r * Fz (m + 1) + Fz (r - 1) * Fz m := by
    have h := expansion_ii (m + r) r
    rwa [show m + r + 1 - r = m + 1 by ring, show m + r - r = m by ring] at h
  -- F_r F_{m+r−1} − F_{r−1} F_{m+r} = (−1)^{r−1} F_m
  have hD : Fz r * Fz (m + r - 1) - Fz (r - 1) * Fz (m + r) = minusOnePow (r - 1) * Fz m := by
    have h := expansion2_first r (m + r - 1)
    rwa [show m + r - 1 + 1 = m + r by ring, show m + r - 1 - r + 1 = m by ring] at h
  rw [apDenom, hA, hB, hnr, hnr1]
  linear_combination (-(Fz m * Fz (r + 1) - Fz r * Fz (m + 1))) * hε - hC - hD

/-- **Diary page 73 (scan), inside Step II.** "(F_{r−1} F_{m+rk} + F_{r+1} F_{m+rk}) = (F_{r−1} F_{m+rk} +
F_r F_{m+rk+1}) + (F_{r+1} F_{m+rk} − F_r F_{m+rk+1}) = F_{m+r(k+1)} + (−1)^r F_{m+r(k−1)}": for any index `n`,
`(F_{r−1} + F_{r+1}) F_n = F_{n+r} + (−1)^r F_{n−r}`. In modern terms `L_r F_n = F_{n+r} + (−1)^r F_{n−r}`.
It is the rule of §6.4 (`F_mul_rule`) with any index `n` in place of a multiple of `k`.

*Faithfulness: FAITHFUL. Add and subtract `F_r F_{n+1}`; the first bracket is equation (ii) of §6.3, the
second is §6.3 (2).* -/
theorem F_mul_c (n r : ℤ) :
    (Fz (r - 1) + Fz (r + 1)) * Fz n = Fz (n + r) + minusOnePow r * Fz (n - r) := by
  -- F_{r−1} F_n + F_r F_{n+1} = F_{n+r}
  have h1 : Fz (n + r) = Fz r * Fz (n + 1) + Fz (r - 1) * Fz n := by
    have h := expansion_ii (n + r) r
    rwa [show n + r + 1 - r = n + 1 by ring, show n + r - r = n by ring] at h
  -- F_{r+1} F_n − F_r F_{n+1} = (−1)^r F_{n−r}
  have h2 : Fz (r + 1) * Fz n - Fz r * Fz (n + 1) = minusOnePow r * Fz (n - r) := by
    have h := expansion2_first (r + 1) n
    rwa [show r + 1 - 1 = r by ring, show n - (r + 1) + 1 = n - r by ring] at h
  linear_combination h2 - h1

/-- **Diary lines 2297–2357 (pages 72–73), Step II: from `P(m, k)` to `P(m, k + 1)`,** with the denominator
`C` cancelled: the numerator for `k` terms, plus `C F_{m+rk}`, is the numerator for `k + 1` terms.

The diary's lines (from the scan of page 73): "Now, L.H.S = (−1)^{r−1}(F_{m+r(k−1)} − F_{m−r}) − F_m +
F_{r−1} F_{m+rk} + F_{r+1} F_{m+rk} + (−1)^{r−1} F_{m+rk} = … = (−1)^{r−1}(F_{m+rk} − F_{m−r}) − F_m +
F_{m+r(k+1)} + (−1)^r F_{m+r(k−1)} − (−1)^r F_{m+r(k−1)} = (−1)^{r−1}(F_{m+rk} − F_{m−r}) + (F_{m+r(k+1)} − F_m)
= R.H.S."

*Faithfulness: FAITHFUL. The step that does the work is `F_mul_c`.* -/
theorem ap_step (m r : ℤ) (k : ℕ) :
    apNum m r k + Fz (m + r * k) * apDenom r = apNum m r (k + 1) := by
  have he : minusOnePow r = -minusOnePow (r - 1) := by rw [minusOnePow_pred]; ring
  have hc := F_mul_c (m + r * k) r
  rw [he] at hc
  unfold apNum apDenom
  rw [show m + r * (((k + 1 : ℕ) : ℤ) - 1) = m + r * k by push_cast; ring,
    show m + r * ((k + 1 : ℕ) : ℤ) = m + r * k + r by push_cast; ring,
    show m + r * ((k : ℤ) - 1) = m + r * k - r by ring]
  linear_combination hc

/-- **Diary lines 2281–2282 and 2358 (pages 70, 73), the formula of §6.9.1.**
"F_m + F_{m+r} + … + F_{m+r(k−1)} = [(−1)^{r−1}(F_{m+r(k−1)} − F_{m−r}) + (F_{m+rk} − F_m)] /
[F_{r−1} + F_{r+1} − (1 + (−1)^r)]", with the denominator multiplied across, for `k ≥ 2` terms.
"Since P(m, 2) is true it follows for all values of k, P(m, k) is true, r being any integer."

In modern terms: `Σ_{j<k} F_{m+rj} = [F_{m+rk} − F_m − (−1)^r (F_{m+r(k−1)} − F_{m−r})] / (L_r − 1 − (−1)^r)`.
A known closed form (it follows from `L_r F_n = F_{n+r} + (−1)^r F_{n−r}` by summing; a formula of this kind
is in K. Siler, *The Fibonacci Quarterly*, 1963: reference from memory, not checked).

*Faithfulness: FAITHFUL. The diary's induction on `k`: Step I (`ap_two`) is the case `k = 2`, Step II
(`ap_step`) goes from `k` to `k + 1`.* -/
theorem ap_sum_of_two_le (m r : ℤ) {k : ℕ} (hk : 2 ≤ k) : apSum m r k * apDenom r = apNum m r k := by
  induction k, hk using Nat.le_induction with
  | base =>
    -- Step I
    have hS : apSum m r 2 = Fz m + Fz (m + r) := by simp [apSum, Finset.sum_range_succ]
    rw [hS, ap_two, apNum, show m + r * (((2 : ℕ) : ℤ) - 1) = m + r by push_cast; ring,
      show m + r * ((2 : ℕ) : ℤ) = m + 2 * r by push_cast; ring]
  | succ k hk ih =>
    -- Step II
    rw [apSum_succ, add_mul, ih, ap_step]

/-- **The formula of §6.9.1 for any number of terms,** `k = 0` and `k = 1` included.

On page 71 the diary begins "for k = 1, P(m, 1): F_m = (−1)^{r−1}(…" and strikes the line out; its induction
starts at `k = 2`. The case `k = 1` is not trivial: it says
`(F_{r−1} + F_{r+1}) F_m = F_{m+r} + (−1)^r F_{m−r}`, which is `F_mul_c`. The case `k = 0` (no terms) is
trivial, and Step II then gives every `k`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's Step II, started from the empty sum, so that `k = 1` is
covered too.* -/
theorem ap_sum (m r : ℤ) (k : ℕ) : apSum m r k * apDenom r = apNum m r k := by
  induction k with
  | zero =>
    rw [apSum, Finset.sum_range_zero, zero_mul, apNum,
      show m + r * (((0 : ℕ) : ℤ) - 1) = m - r by push_cast; ring,
      show m + r * ((0 : ℕ) : ℤ) = m by push_cast; ring]
    ring
  | succ k ih => rw [apSum_succ, add_mul, ih, ap_step]

/-- A Fibonacci number with non-zero index is not zero. -/
theorem Fz_ne_zero {r : ℤ} (hr : r ≠ 0) : Fz r ≠ 0 := by
  rcases Int.eq_nat_or_neg r with ⟨n, rfl | rfl⟩
  · have hn : 0 < n := by omega
    rw [Fz_natCast]
    exact_mod_cast (F_pos hn).ne'
  · have hn : 0 < n := by omega
    have h2 : (F n : ℤ) ≠ 0 := by exact_mod_cast (F_pos hn).ne'
    rw [Fz_neg, Fz_natCast]
    rcases minusOnePow_eq_or ((n : ℤ) - 1) with h | h <;> rw [h] <;> simpa using h2

/-- The denominator of the formula is zero for `r = 0`: `F_{−1} + F_1 − 1 + (−1)^{−1} = 1 + 1 − 1 − 1`. -/
theorem apDenom_zero : apDenom 0 = 0 := by
  rw [apDenom, show (0 : ℤ) - 1 = -1 by ring, show (0 : ℤ) + 1 = 1 by ring, Fz_neg_one, Fz_one,
    minusOnePow_neg, minusOnePow_one]
  ring

/-- The denominator of the formula is not zero when `r ≠ 0`. Not in the diary. It uses
`c² = 5 F_r² + 4(−1)^r` (`cLucas_sq`, a consequence of formula (1) of §6.5): for even `r` the denominator is
`c − 2`, and `c = 2` would give `F_r = 0`; for odd `r` it is `c`, and `c = 0` would give `5 F_r² = 4`. -/
theorem apDenom_ne_zero {r : ℤ} (hr : r ≠ 0) : apDenom r ≠ 0 := by
  intro h0
  rw [apDenom_eq] at h0
  have hsq := cLucas_sq r
  have hF := Fz_ne_zero hr
  rcases minusOnePow_eq_or r with he | he
  · rw [he] at h0 hsq
    have hc : cLucas r = 2 := by linarith
    rw [hc] at hsq
    have h5 : Fz r ^ 2 = 0 := by linarith
    exact hF (by simpa using h5)
  · rw [he] at h0 hsq
    have hc : cLucas r = 0 := by linarith
    rw [hc] at hsq
    have h5 : 5 * Fz r ^ 2 = 4 := by linarith
    generalize Fz r ^ 2 = x at h5
    omega

/-- **Diary line 2282 (page 70), the formula as the diary writes it, a quotient,** for `r ≠ 0`.

**The condition `r ≠ 0` is missing in the diary** ("r being any integer", line 2358). For `r = 0` the
denominator is zero (`apDenom_zero`) and so is the numerator, so the formula reads `k F_m = 0/0`. For every
other `r` the denominator is not zero (`apDenom_ne_zero`).

*Faithfulness: CORRECTED. The hypothesis `r ≠ 0` is added; the proof is the diary's (`ap_sum`), followed by
the division.* -/
theorem ap_sum_div {r : ℤ} (hr : r ≠ 0) (m : ℤ) (k : ℕ) :
    (apSum m r k : ℚ) = (apNum m r k : ℚ) / (apDenom r : ℚ) := by
  have hD : (apDenom r : ℚ) ≠ 0 := by exact_mod_cast apDenom_ne_zero hr
  rw [eq_div_iff hD]
  exact_mod_cast ap_sum m r k

/-- **Diary lines 2362–2363 (page 73).** "If we put m + r(k − 1) = n, we get F_m + F_{m+r} + … + F_n =
[(−1)^{r−1}(F_n − F_{m−r}) + (F_{n+r} − F_m)] / [F_{r−1} + F_{r+1} − (1 + (−1)^r)] if r = F(n − m)."

*Faithfulness: FAITHFUL. A renaming of the last index.* -/
theorem ap_sum_last (m r : ℤ) {k : ℕ} {n : ℤ} (hn : n = m + r * (k - 1)) :
    apSum m r k * apDenom r
      = minusOnePow (r - 1) * (Fz n - Fz (m - r)) + (Fz (n + r) - Fz m) := by
  rw [ap_sum, apNum, hn, show m + r * ((k : ℤ) - 1) + r = m + r * k by ring]

/-! ## Corollaries (pages 73–74) -/

/-- **Diary lines 2365–2371 (page 73), Corr. (1).** "Let k be a constant and r also a constant. Then let
S_m = F_m + F_{m+r} + … + F_{m+r(k−1)} … ∴ S_m + S_{m+1} = F_{m+2} + F_{m+2+r} + … + F_{m+2+r(k−1)} = S_{m+2}.
Hence S_m + S_{m+1} = S_{m+2}": the sums themselves form a series of the Fibonacci kind.

*Faithfulness: FAITHFUL. Term by term.* -/
theorem apSum_add (m r : ℤ) (k : ℕ) : apSum m r k + apSum (m + 1) r k = apSum (m + 2) r k := by
  unfold apSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show m + 2 + r * (j : ℤ) = m + r * j + 2 by ring,
    show m + 1 + r * (j : ℤ) = m + r * j + 1 by ring, Fz_add_two]

/-- **Diary lines 2375–2385 (page 74), Corr. (2), in general.** Moving the first index on by `r` drops the
first term and adds one at the end: `S_{m+r} − S_m = F_{m+rk} − F_m`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary does `m = 0` and `m = r` and says "in general"; the
general case is an induction on the number of terms.* -/
theorem apSum_shift (m r : ℤ) (k : ℕ) : apSum (m + r) r k - apSum m r k = Fz (m + r * k) - Fz m := by
  induction k with
  | zero => simp [apSum]
  | succ k ih =>
    rw [apSum_succ, apSum_succ,
      show m + r + r * (k : ℤ) = m + r * ((k + 1 : ℕ) : ℤ) by push_cast; ring]
    linarith

/-- **Diary lines 2375–2380 (page 74).** "We have S_0 = F_0 + F_r + F_{2r} + … + F_{r(k−1)} = … = S_r − F_{rk}
∴ S_r − S_0 = F_{rk}."

*Faithfulness: FAITHFUL.* -/
theorem apSum_shift_zero (r : ℤ) (k : ℕ) : apSum r r k - apSum 0 r k = Fz (r * k) := by
  have h := apSum_shift 0 r k
  rwa [zero_add, zero_add, Fz_zero, sub_zero] at h

/-- **Diary lines 2380–2385 (page 74).** "Again, S_r = F_r + F_{2r} + … + F_{rk} = S_{2r} + F_r − F_{r(k+1)}
∴ S_{2r} − S_r = F_{r(k+1)} − F_r. In general, S_{nr} − S_{r(n−1)} = F_{r(k+n−1)} − F_{r(n−1)}."

*Faithfulness: FAITHFUL.* -/
theorem apSum_shift_mul (r n : ℤ) (k : ℕ) :
    apSum (n * r) r k - apSum (r * (n - 1)) r k = Fz (r * (k + n - 1)) - Fz (r * (n - 1)) := by
  have h := apSum_shift (r * (n - 1)) r k
  rwa [show r * (n - 1) + r = n * r by ring,
    show r * (n - 1) + r * (k : ℤ) = r * (k + n - 1) by ring] at h

/-! ## Special cases (page 74) -/

/-- **Diary lines 2388–2391 (page 74), special case 1.** "F_1 + F_2 + … + F_n = S (say). Here m = 1, r = 1 ∴ S
= [(−1)^{1−1}(F_n − F_{1−1}) + F_{n+1} − F_1] / [F_0 + F_2 − 1 + (−1)^{1−1}] = (F_n + F_{n+1} − 1)/1 = F_{n+2}
− 1." Known (Lucas, 1876).

*Faithfulness: FAITHFUL. The formula with `m = 1`, `r = 1`, as in the diary.* -/
theorem sum_F (n : ℕ) : (∑ j ∈ Finset.range n, F (j + 1)) + 1 = F (n + 2) := by
  have h := ap_sum 1 1 n
  -- the denominator: F_0 + F_2 − 1 + (−1)^0 = 1
  have hD : apDenom 1 = 1 := by
    rw [apDenom, show (1 : ℤ) - 1 = 0 by ring, show (1 : ℤ) + 1 = 2 by ring, Fz_zero, Fz_two,
      minusOnePow_zero]
    ring
  -- the numerator: (F_n − F_0) + (F_{n+1} − F_1) = F_{n+2} − 1
  have hN : apNum 1 1 n = (F (n + 2) : ℤ) - 1 := by
    rw [apNum, show (1 : ℤ) + 1 * ((n : ℤ) - 1) = n by ring, show (1 : ℤ) - 1 = 0 by ring,
      show (1 : ℤ) + 1 * (n : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, minusOnePow_zero, Fz_zero,
      Fz_one, Fz_natCast, Fz_natCast, F_add_two]
    push_cast
    ring
  have hS : apSum 1 1 n = ((∑ j ∈ Finset.range n, F (j + 1) : ℕ) : ℤ) := by
    rw [apSum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (1 : ℤ) + 1 * (j : ℤ) = ((j + 1 : ℕ) : ℤ) by push_cast; ring, Fz_natCast]
  rw [hD, hN, hS, mul_one] at h
  omega

/-- **Diary lines 2394–2397 (page 74), special case 2, first half.** "We can also see S = F_1 + F_3 + … +
F_{2n+1} = F_{2n+2} … by putting m = 1, r = 2." Known (Lucas, 1876).

*Faithfulness: FAITHFUL. The formula with `m = 1`, `r = 2`, as the diary says.* -/
theorem sum_F_odd (n : ℕ) : ∑ j ∈ Finset.range (n + 1), F (2 * j + 1) = F (2 * n + 2) := by
  have h := ap_sum 1 2 (n + 1)
  -- the denominator: F_1 + F_3 − 1 + (−1)^1 = 1
  have hD : apDenom 2 = 1 := by
    rw [apDenom, show (2 : ℤ) - 1 = 1 by ring, show (2 : ℤ) + 1 = 3 by ring, Fz_one,
      minusOnePow_one, show Fz 3 = 2 from rfl]
    ring
  -- the numerator: −(F_{2n+1} − F_{−1}) + (F_{2n+3} − F_1) = F_{2n+2}
  have hN : apNum 1 2 (n + 1) = (F (2 * n + 2) : ℤ) := by
    rw [apNum, show (1 : ℤ) + 2 * (((n + 1 : ℕ) : ℤ) - 1) = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring,
      show (1 : ℤ) - 2 = -1 by ring, show (2 : ℤ) - 1 = 1 by ring,
      show (1 : ℤ) + 2 * ((n + 1 : ℕ) : ℤ) = ((2 * n + 1 + 2 : ℕ) : ℤ) by push_cast; ring,
      minusOnePow_one, Fz_neg_one, Fz_one, Fz_natCast, Fz_natCast, F_add_two]
    push_cast
    ring
  have hS : apSum 1 2 (n + 1) = ((∑ j ∈ Finset.range (n + 1), F (2 * j + 1) : ℕ) : ℤ) := by
    rw [apSum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (1 : ℤ) + 2 * (j : ℤ) = ((2 * j + 1 : ℕ) : ℤ) by push_cast; ring, Fz_natCast]
  rw [hD, hN, hS, mul_one] at h
  exact_mod_cast h

/-- **Diary lines 2395–2397 (page 74), special case 2, second half.** "… and S = F_2 + F_4 + … + F_{2n} =
F_{2n+1} − 1 by putting … m = 2, r = 2." Known (Lucas, 1876).

*Faithfulness: FAITHFUL. The formula with `m = 2`, `r = 2`, as the diary says.* -/
theorem sum_F_even (n : ℕ) : (∑ j ∈ Finset.range n, F (2 * j + 2)) + 1 = F (2 * n + 1) := by
  have h := ap_sum 2 2 n
  have hD : apDenom 2 = 1 := by
    rw [apDenom, show (2 : ℤ) - 1 = 1 by ring, show (2 : ℤ) + 1 = 3 by ring, Fz_one,
      minusOnePow_one, show Fz 3 = 2 from rfl]
    ring
  -- the numerator: −(F_{2n} − F_0) + (F_{2n+2} − F_2) = F_{2n+1} − 1
  have hN : apNum 2 2 n = (F (2 * n + 1) : ℤ) - 1 := by
    rw [apNum, show (2 : ℤ) + 2 * ((n : ℤ) - 1) = ((2 * n : ℕ) : ℤ) by push_cast; ring,
      show (2 : ℤ) - 2 = 0 by ring, show (2 : ℤ) - 1 = 1 by ring,
      show (2 : ℤ) + 2 * (n : ℤ) = ((2 * n + 2 : ℕ) : ℤ) by push_cast; ring,
      minusOnePow_one, Fz_zero, Fz_two, Fz_natCast, Fz_natCast, F_add_two]
    push_cast
    ring
  have hS : apSum 2 2 n = ((∑ j ∈ Finset.range n, F (2 * j + 2) : ℕ) : ℤ) := by
    rw [apSum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (2 : ℤ) + 2 * (j : ℤ) = ((2 * j + 2 : ℕ) : ℤ) by push_cast; ring, Fz_natCast]
  rw [hD, hN, hS, mul_one] at h
  omega

/-! ## §6.9.2: the sum of the squares (pages 74–75) -/

/-- **Diary line 2414 (page 75), from §6.3 (page 54).** `F_{2n} = F_n (F_{n−1} + F_{n+1})`, in whole numbers,
with `n = a + 1`. -/
theorem F_two_mul_nat (a : ℕ) : F (2 * (a + 1)) = F (a + 1) * (F a + F (a + 2)) := by
  have h := F_two_mul_int ((a + 1 : ℕ) : ℤ)
  rw [show 2 * ((a + 1 : ℕ) : ℤ) = ((2 * (a + 1) : ℕ) : ℤ) by push_cast; ring,
    show ((a + 1 : ℕ) : ℤ) + 1 = ((a + 2 : ℕ) : ℤ) by push_cast; ring,
    show ((a + 1 : ℕ) : ℤ) - 1 = (a : ℤ) by push_cast; ring] at h
  simp only [Fz_natCast] at h
  have h' : (F (2 * (a + 1)) : ℤ) = ((F (a + 1) * (F a + F (a + 2)) : ℕ) : ℤ) := by
    rw [h]
    push_cast
    ring
  exact_mod_cast h'

/-- **Diary lines 2399–2418 (pages 74–75), §6.9.2, first proof.** "S = F_1² + F_2² + … + F_n². To find S.
2S = (F_1² + F_1²) + (F_2² + F_2²) + … + (F_n² + F_n²) = F_1² + F_n² + (F_1² + F_2²) + (F_2² + F_3²) + … +
(F_{n−1}² + F_n²) = F_1 + F_n² + F_3 + F_5 + … + F_{2n−1} (∵ F_a² + F_{a+1}² = F_{2a+1}) = F_1 + F_3 + … +
F_{2n−1} + F_n² = F_{2n} + F_n² (By (2) above) = F_n (F_{n−1} + F_{n+1}) + F_n² = F_n (F_{n−1} + F_n + F_{n+1})
= F_n (2F_{n+1}) ⇒ S = F_n F_{n+1}." Here `n = N + 1`. The identity is known (Lucas, 1876); this derivation,
which pairs neighbouring squares and uses `F_a² + F_{a+1}² = F_{2a+1}` and the sum of the odd-indexed terms,
is not the usual one.

*Faithfulness: FAITHFUL. Each `=` of the diary is one `have` below.* -/
theorem sum_sq_succ (N : ℕ) : ∑ j ∈ Finset.range (N + 1), F (j + 1) ^ 2 = F (N + 1) * F (N + 2) := by
  -- S written with its last term apart, and with its first term apart
  have hA : ∑ j ∈ Finset.range (N + 1), F (j + 1) ^ 2
      = (∑ a ∈ Finset.range N, F (a + 1) ^ 2) + F (N + 1) ^ 2 := Finset.sum_range_succ _ _
  have hB : ∑ j ∈ Finset.range (N + 1), F (j + 1) ^ 2
      = (∑ a ∈ Finset.range N, F (a + 2) ^ 2) + F 1 ^ 2 := Finset.sum_range_succ' _ _
  -- "(∵ F_a² + F_{a+1}² = F_{2a+1})"
  have hC : ∑ a ∈ Finset.range N, (F (a + 1) ^ 2 + F (a + 2) ^ 2)
      = ∑ a ∈ Finset.range N, F (2 * a + 3) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have h := F_two_mul_add_one (a + 1)
    rw [show 2 * (a + 1) + 1 = 2 * a + 3 by ring] at h
    rw [h]
    ring
  -- "F_1 + F_3 + … + F_{2n−1}" with its first term apart; it is F_{2n} "by (2) above"
  have hD : ∑ j ∈ Finset.range (N + 1), F (2 * j + 1)
      = (∑ a ∈ Finset.range N, F (2 * a + 3)) + F 1 := Finset.sum_range_succ' _ _
  have hE := sum_F_odd N
  -- "= F_n (F_{n−1} + F_{n+1})"
  have hF := F_two_mul_nat N
  rw [show 2 * (N + 1) = 2 * N + 2 by ring] at hF
  have hrule := F_add_two N
  -- 2S = F_1² + F_n² + (F_1² + F_2²) + … + (F_{n−1}² + F_n²)
  have h2S : 2 * ∑ j ∈ Finset.range (N + 1), F (j + 1) ^ 2
      = F 1 ^ 2 + F (N + 1) ^ 2 + ∑ a ∈ Finset.range N, (F (a + 1) ^ 2 + F (a + 2) ^ 2) := by
    rw [Finset.sum_add_distrib]
    nth_rewrite 1 [two_mul, hA]
    rw [hB]
    ring
  -- = F_1 + F_n² + F_3 + … + F_{2n−1} = F_{2n} + F_n² = F_n (F_{n−1} + F_n + F_{n+1}) = F_n (2 F_{n+1})
  have h2S' : 2 * ∑ j ∈ Finset.range (N + 1), F (j + 1) ^ 2 = 2 * (F (N + 1) * F (N + 2)) := by
    rw [h2S, hC, F_one, one_pow]
    rw [F_one] at hD
    calc 1 + F (N + 1) ^ 2 + ∑ a ∈ Finset.range N, F (2 * a + 3)
        = F (N + 1) ^ 2 + ((∑ a ∈ Finset.range N, F (2 * a + 3)) + 1) := by ring
      _ = F (N + 1) ^ 2 + F (2 * N + 2) := by rw [← hD, hE]
      _ = F (N + 1) * (F N + F (N + 1) + F (N + 2)) := by rw [hF]; ring
      _ = 2 * (F (N + 1) * F (N + 2)) := by rw [hrule]; ring
  omega

/-- **Diary lines 2399 and 2418 (pages 74–75), §6.9.2.** `F_1² + F_2² + … + F_n² = F_n F_{n+1}`, for every
`n` (for `n = 0` both sides are 0).

*Faithfulness: FAITHFUL. It is `sum_sq_succ`.* -/
theorem sum_sq (n : ℕ) : ∑ j ∈ Finset.range n, F (j + 1) ^ 2 = F n * F (n + 1) := by
  cases n with
  | zero => simp
  | succ N => exact sum_sq_succ N

/-- **Diary lines 2420–2433 (page 75), §6.9.2, alternative proof.** "for n = 1, S = F_1² = F_1 F_2. Hence
P(n) is true for n = 1. Let's assume P(k) is true ∴ F_1² + F_2² + … + F_k² = F_k F_{k+1}. Now F_1² + … + F_k²
+ F_{k+1}² = F_k F_{k+1} + F_{k+1}² = F_{k+1}(F_k + F_{k+1}) = F_{k+1} F_{k+2}. Hence P(k + 1) is true
whenever P(k) is true."

*Faithfulness: FAITHFUL. The diary's induction (started at `n = 0`, where both sides are 0; the diary's
`n = 1` is then the first step).* -/
theorem sum_sq_by_induction (n : ℕ) : ∑ j ∈ Finset.range n, F (j + 1) ^ 2 = F n * F (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    -- = F_k F_{k+1} + F_{k+1}² = F_{k+1} (F_k + F_{k+1}) = F_{k+1} F_{k+2}
    rw [Finset.sum_range_succ, ih, F_add_two k]
    ring

end Rediscovery.V1.Ch6
