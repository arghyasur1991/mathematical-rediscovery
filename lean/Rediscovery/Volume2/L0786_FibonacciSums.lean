import Rediscovery.Volume1.Ch6_Sec9_Sums

/-!
# Volume 2, lines 984–1060 and 1509–1541: "Sum of Series in Fibonacci"

Notebook: `diary/volume_2/raw_research_notebook.md` lines 984–1060 ("Sum of Series in Fibonacci") and lines
1509–1541 ("Fibonacci series (Contd.)", which takes the same formula up again).

**Relation to Volume 1.** Volume 1, §6.9 states the formula for `F_m + F_{m+r} + … + F_n` and says "We shall
not go here into derivation of the formulas which are lengthy and tedious", proving it by induction instead.
The derivation is here, in Volume 2: lines 1012–1060 find the formula for `S_1`, and lines 1518–1538 bring its
numerator to the form used in Volume 1.

| Notebook | Meaning | Lean |
|---|---|---|
| `F_n`, `n` any integer | Fibonacci number | `Fz n` (Volume 1); `F n` for a whole number `n` |
| `ⁿC_r` | binomial coefficient | `Nat.choose n r` |
| `S_j` (for fixed `r`, `k`) | `F_j + F_{j+r} + … + F_{j+r(k−1)}`, `k` terms | `apSum j r k` (Volume 1, §6.9) |
| the denominator | `F_r + 2F_{r−1} − (1 + (−1)^r)` | `denom r` |
-/

namespace Rediscovery.V2.FibSums

open Finset Rediscovery.V1.Ch6

/-! ## `F_1 + F_2 + … + F_n = F_{n+2} − 1` by Pascal's triangle (lines 985–1010, page 28) -/

/-- **Notebook.** "Now, ʳC_r + ʳ⁺¹C_r + … + ⁿC_r = ⁿ⁺¹C_{r+1}": the sum down a column of Pascal's triangle
(the "hockey-stick" identity; classical).

*Faithfulness: STATEMENT ONLY (quoted as known; the library's `Nat.sum_Icc_choose`).* -/
theorem column_sum (n r : ℕ) : ∑ m ∈ Icc r n, m.choose r = (n + 1).choose (r + 1) :=
  Nat.sum_Icc_choose n r

/-- The same, counted from the top of the triangle: `⁰C_j + ¹C_j + … + ᴺ⁻¹C_j = ᴺC_{j+1}`. -/
theorem column_sum_range (j N : ℕ) : ∑ m ∈ range N, m.choose j = N.choose (j + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

/-- The terms `ⁱ⁻ʲC_j` (`i = 0, …, n − 1`) of column `j` add up to `ⁿ⁻ʲC_{j+1}`. -/
theorem column_of_F (n j : ℕ) (hj : j < n) : ∑ i ∈ range n, (i - j).choose j = (n - j).choose (j + 1) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = j + N := ⟨n - j, by omega⟩
  rw [sum_range_add, Nat.add_sub_cancel_left, ← column_sum_range]
  have hfirst : ∑ i ∈ range j, (i - j).choose j = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [show i - j = 0 by omega]
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [hfirst, zero_add]
  exact sum_congr rfl fun m _ => by rw [Nat.add_sub_cancel_left]

/-- **Notebook lines 985–1010 (page 28): "Let S = F_1 + F_2 + F_3 + … + F_{n−1} + F_n … = F_{n+2} − 1".**

The notebook's proof, from the scan: write each `F_i` by the "general formula" `F_i = 1 + ⁱ⁻²C₁ + ⁱ⁻³C₂ + …`
(Volume 1, §6.4), "Let n be odd", and add. The rows `0, …, (n−1)/2` of Pascal's triangle occur complete and
give `1 + 2 + 2² + … + 2^{(n−1)/2} = 2^{(n+1)/2} − 1`; the rest is added by columns with
`ʳC_r + … + ⁿC_r = ⁿ⁺¹C_{r+1}`, giving
`[ⁿC₁ − ^{(n+1)/2}C₁] + [ⁿ⁻¹C₂ − ^{(n+1)/2}C₂] + … = F_{n+2} − 2 − (2^{(n+1)/2} − 2)`. Then "S = 2^{(n+1)/2} −
1 + F_{n+2} − 2 − 2^{(n+1)/2} + 2 = F_{n+2} − 1". The argument is correct and complete for odd `n`; the case
of even `n` ("(1) Let n be odd" suggests a "(2)") is not on the page.

Known (Lucas, 1876). In Volume 1 the same sum is obtained differently, as a special case of the formula of
§6.9.1.

*Faithfulness: FAITHFUL, DETAIL ADDED, with this difference: the Lean proof adds whole columns in one go
(`ⁿ⁻ʲC_{j+1}` for column `j`), for every `n`. The notebook first takes out the complete rows as powers of 2
and adds the remaining part of each column; the powers of 2 then cancel. The two ingredients (the general
formula for `F_i` and the column sum) are the notebook's.* -/
theorem sum_F_by_columns (n : ℕ) : (∑ i ∈ range n, F (i + 1)) + 1 = F (n + 2) := by
  -- each F_{i+1} by the general formula, padded with zero terms
  have hF : ∀ i ∈ range n, F (i + 1) = ∑ j ∈ range n, (i - j).choose j := by
    intro i hi
    have hi' := mem_range.mp hi
    rw [F_eq_sum_choose]
    have hsub : ∑ j ∈ range (i + 1), (i + 1 - 1 - j).choose j = ∑ j ∈ range n, (i + 1 - 1 - j).choose j := by
      apply sum_subset (range_subset_range.mpr (by omega))
      intro j hj hnj
      rw [mem_range] at hj hnj
      rw [show i + 1 - 1 - j = 0 by omega]
      exact Nat.choose_eq_zero_of_lt (by omega)
    rw [hsub]
    exact sum_congr rfl fun j _ => by rw [Nat.add_sub_cancel]
  -- add by columns
  have hcols : ∑ i ∈ range n, F (i + 1) = ∑ j ∈ range n, (n - j).choose (j + 1) := by
    rw [sum_congr rfl hF, sum_comm]
    exact sum_congr rfl fun j hj => column_of_F n j (mem_range.mp hj)
  -- F_{n+2} = 1 + ⁿC₁ + ⁿ⁻¹C₂ + …
  have hF2 : F (n + 2) = ∑ j ∈ range n, (n - j).choose (j + 1) + 1 := by
    rw [F_eq_sum_choose, sum_range_succ', sum_range_succ]
    simp only [Nat.sub_zero, Nat.choose_zero_right]
    rw [show n + 2 - 1 - (n + 1) = 0 by omega, Nat.choose_eq_zero_of_lt (by omega : 0 < n + 1), add_zero]
    congr 1
    exact sum_congr rfl fun j _ => by rw [show n + 2 - 1 - (j + 1) = n - j by omega]
  rw [hcols, hF2]

/-- **Notebook lines 1007–1010 (page 28).** "Now, F_m + … + F_n = F_1 + … + F_{m−1} + … + F_n − (F_1 + … +
F_{m−1}) = F_{n+2} − 1 − (F_{m+1} − 1) = F_{n+2} − F_{m+1}." Written without subtraction, for `1 ≤ m ≤ n + 1`.

*Faithfulness: FAITHFUL.* -/
theorem sum_F_from_to {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n + 1) :
    (∑ i ∈ Ico m (n + 1), F i) + F (m + 1) = F (n + 2) := by
  have hall : ∀ N : ℕ, (∑ i ∈ Ico 1 (N + 1), F i) + 1 = F (N + 2) := by
    intro N
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel, ← sum_F_by_columns N]
    congr 1
    exact sum_congr rfl fun i _ => by rw [add_comm]
  have hsplit := sum_Ico_consecutive F hm hmn
  have h1 := hall n
  have h2 := hall (m - 1)
  rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega] at h2
  omega

/-- The same for integer indices and a run of `r` consecutive terms:
`F_{a+1} + F_{a+2} + … + F_{a+r} = F_{a+r+2} − F_{a+2}`. -/
theorem sum_consecutive (a : ℤ) (r : ℕ) : ∑ j ∈ range r, Fz (a + j + 1) = Fz (a + r + 2) - Fz (a + 2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih]
    have h := Fz_add_two (a + r + 1)
    rw [show a + r + 1 + 2 = a + ((r + 1 : ℕ) : ℤ) + 2 by push_cast; ring,
      show a + r + 1 + 1 = a + r + 2 by ring] at h
    rw [h]
    ring

/-! ## The general sum: the equations for `S_1, …, S_r` (lines 1012–1028) -/

/-- **Notebook line 1019, equation (1).** "∴ S_1 + S_2 + … + S_r = F_{rk+2} − 1 (from (1))": the `r` sums
together are `F_1 + F_2 + … + F_{rk}`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The regrouping is done `r` terms at a time (induction on `k`).* -/
theorem equation_1 (r k : ℕ) :
    ∑ j ∈ range r, apSum ((j : ℤ) + 1) r k = Fz ((r : ℤ) * k + 2) - 1 := by
  induction k with
  | zero => simp [apSum]
  | succ k ih =>
    have hstep : ∑ j ∈ range r, apSum ((j : ℤ) + 1) r (k + 1)
        = ∑ j ∈ range r, apSum ((j : ℤ) + 1) r k + ∑ j ∈ range r, Fz ((r : ℤ) * k + j + 1) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [apSum_succ]
      congr 2
      ring
    rw [hstep, ih, sum_consecutive]
    have e : (r : ℤ) * ((k + 1 : ℕ) : ℤ) + 2 = (r : ℤ) * k + r + 2 := by push_cast; ring
    rw [e]
    ring

/-- **Notebook lines 1020–1021, equation (2).** "S_{r−1} + S_r = F_{1+r} + … + F_{1+r(k−1)} + F_{1+rk} =
S_1 − 1 + F_{1+rk}".

*Faithfulness: FAITHFUL.* -/
theorem equation_2 (r : ℤ) (k : ℕ) :
    apSum (r - 1) r k + apSum r r k = apSum 1 r k - 1 + Fz (1 + r * k) := by
  -- S_{r−1} + S_r = S_{r+1}, term by term
  have h1 := apSum_add (r - 1) r k
  rw [show r - 1 + 1 = r by ring, show r - 1 + 2 = 1 + r by ring] at h1
  -- S_{r+1} is S_1 without its first term and with one more at the end
  have h2 := apSum_shift 1 r k
  rw [Fz_one] at h2
  linarith

/-- **Notebook lines 1022–1025, equations (3), (4), …, (r).** "S_{r−3} + S_{r−2} = S_{r−1} … S_2 + S_3 = S_4,
S_1 + S_2 = S_3": the sums form a series of the Fibonacci kind.

*Faithfulness: restatement of Volume 1, §6.9, Corr. (1) (`Rediscovery.V1.Ch6.apSum_add`).* -/
theorem equation_chain (j r : ℤ) (k : ℕ) : apSum j r k + apSum (j + 1) r k = apSum (j + 2) r k :=
  apSum_add j r k

/-- **Notebook lines 1026–1028.** "From (r), S_2 = S_3 − S_1. (r+1), (r−1) ⇒ 2S_3 − S_1 = S_4 ⇒
S_3 = (S_4 + S_1)/2. ⇒ S_4 + S_1 + 2S_4 = 2S_5 ⇒ S_4 = (2S_5 − S_1)/3": the first steps of the elimination,
without the divisions.

*Faithfulness: FAITHFUL.* -/
theorem elimination_steps (r : ℤ) (k : ℕ) :
    apSum 2 r k = apSum 3 r k - apSum 1 r k ∧
    2 * apSum 3 r k = apSum 4 r k + apSum 1 r k ∧
    3 * apSum 4 r k = 2 * apSum 5 r k - apSum 1 r k := by
  have h1 := apSum_add 1 r k
  have h2 := apSum_add 2 r k
  have h3 := apSum_add 3 r k
  norm_num at h1 h2 h3
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Notebook lines 1022–1025 used "and so on":** by equations (3)–(r), every `S_j` is made of `S_1` and
`S_2` with Fibonacci numbers as coefficients: `S_{i+1} = F_i S_2 + F_{i−1} S_1`. Stated for two neighbouring
indices so that the induction goes through. -/
theorem S_form (r : ℤ) (k i : ℕ) :
    apSum ((i : ℤ) + 1) r k = Fz i * apSum 2 r k + Fz ((i : ℤ) - 1) * apSum 1 r k ∧
      apSum ((i : ℤ) + 2) r k = Fz ((i : ℤ) + 1) * apSum 2 r k + Fz i * apSum 1 r k := by
  induction i with
  | zero => simp
  | succ i ih =>
    constructor
    · push_cast
      rw [show (i : ℤ) + 1 + 1 = i + 2 by ring, show (i : ℤ) + 1 - 1 = i by ring]
      exact ih.2
    · have h := apSum_add ((i : ℤ) + 1) r k
      push_cast
      rw [← h, show (i : ℤ) + 1 + 1 = i + 2 by ring, ih.1, ih.2, Fz_add_two (i : ℤ), Fz_add_one (i : ℤ)]
      ring

/-- **The pattern of the elimination** (the notebook does `j = 2, 3, 4`):
`F_j S_j = F_{j−1} S_{j+1} + (−1)^{j+1} S_1`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the general step, by induction; it uses formula (1) of Volume 1,
§6.5, `F_{j−1} F_{j+1} − F_j² = (−1)^j`).* -/
theorem elimination_pattern (r : ℤ) (k j : ℕ) :
    Fz j * apSum j r k = Fz (j - 1) * apSum (j + 1) r k + (-1) ^ (j + 1) * apSum 1 r k := by
  rcases j with _ | j
  · -- j = 0: F_0 S_0 = F_{−1} S_1 − S_1
    simp
  · have h1 := (S_form r k j).1
    have h2 := (S_form r k j).2
    have hc := cassini ((j : ℤ) + 1)
    rw [show (j : ℤ) + 1 - 1 = j by ring, show (j : ℤ) + 1 + 1 = j + 2 by ring, minusOnePow_succ,
      minusOnePow_natCast] at hc
    have hF := Fz_add_two (j : ℤ)
    have hF' := Fz_add_one (j : ℤ)
    push_cast
    rw [show (j : ℤ) + 1 - 1 = j by ring, show (j : ℤ) + 1 + 1 = j + 2 by ring, h1, h2,
      show (-1 : ℤ) ^ (j + 1 + 1) = (-1) ^ j by rw [pow_succ, pow_succ]; ring]
    rw [hF] at hc
    rw [hF'] at hc ⊢
    linear_combination (-apSum 1 r k) * hc

/-- **Notebook lines 1047–1048.** "F_1 − F_2 + … + (−1)^{r+1} F_r = 1 + (−1)^{r+1} F_{r−1} (can be obtained …)".

*Faithfulness: STATEMENT ONLY. Asserted; proved here by induction on `r`.* -/
theorem alternating_sum (r : ℕ) :
    ∑ j ∈ range r, (-1 : ℤ) ^ j * Fz ((j : ℤ) + 1) = 1 + (-1) ^ (r + 1) * Fz ((r : ℤ) - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih]
    have h := Fz_add_one (r : ℤ)
    push_cast
    rw [show (r : ℤ) + 1 - 1 = r by ring, h, pow_succ, pow_succ]
    ring

/-! ## The formula for `S_1` and its numerator (lines 1044–1060, 1509–1541) -/

/-- **Notebook lines 1050, 1052, 1058, 1513:** the denominator, "F_r + 2F_{r−1} − (1 + (−1)^r)". It is the
denominator of Volume 1, §6.9 (`F_{r−1} + F_{r+1} − (1 + (−1)^r)`), written with `F_{r+1} = F_r + F_{r−1}`. -/
def denom (r : ℕ) : ℤ := Fz r + 2 * Fz ((r : ℤ) - 1) - (1 + (-1) ^ r)

/-- The notebook's denominator is Volume 1's. -/
theorem denom_eq_apDenom (r : ℕ) : denom r = apDenom r := by
  rw [denom, apDenom_eq, cLucas_eq, minusOnePow_natCast]
  ring

/-- **Notebook line 1050.** "Simplifying (n), we ultimately get S_1 = [F_r (F_{rk+2} − 1) − (F_{r+1} −
1)(F_{rk+1} − 1)] / [F_{r+1} + F_{r−1} − (1 + (−1)^r)]". With the denominator multiplied across.

The notebook reaches it from equations (1), (2) and (3)–(r) by eliminating `S_2, …, S_r` (lines 1026–1046).
The proof here uses the same equations: by (3)–(r), `S_j = F_{j−1} S_2 + F_{j−2} S_1`; then (1) and (2) are
two equations for `S_1` and `S_2`, and `S_2` is eliminated.

This derivation is the one Volume 1, §6.9 leaves out.

*Faithfulness: STATEMENT ONLY. The notebook has a derivation, but it is not the one checked here: same
equations, different (and unverified) order of elimination.* -/
theorem S1_formula (r k : ℕ) :
    apSum 1 r k * denom r
      = Fz r * (Fz ((r : ℤ) * k + 2) - 1) - (Fz ((r : ℤ) + 1) - 1) * (Fz ((r : ℤ) * k + 1) - 1) := by
  -- the sum of S_1, …, S_r is S_{r+2} − S_2
  have hsum : ∀ n : ℕ, ∑ j ∈ range n, apSum ((j : ℤ) + 1) r k = apSum ((n : ℤ) + 2) r k - apSum 2 r k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      have h := apSum_add ((n : ℤ) + 1) (r : ℤ) k
      push_cast
      rw [show (n : ℤ) + 1 + 1 = n + 2 by ring, show (n : ℤ) + 1 + 2 = n + 1 + 2 by ring] at h
      linarith
  -- equation (1)
  have h1 := equation_1 r k
  rw [hsum r, (S_form (r : ℤ) k r).2] at h1
  -- equation (2), as S_{r+1} = S_1 − 1 + F_{1+rk}
  have h2 := apSum_shift 1 (r : ℤ) k
  rw [Fz_one, show (1 : ℤ) + r = r + 1 by ring, (S_form (r : ℤ) k r).1] at h2
  -- F_{r−1} F_{r+1} − F_r² = (−1)^r
  have hc := cassini (r : ℤ)
  rw [minusOnePow_natCast] at hc
  have hF := Fz_add_one (r : ℤ)
  rw [denom, show (1 : ℤ) + r * k = r * k + 1 by ring] at *
  rw [hF] at hc h1 ⊢
  linear_combination Fz r * h1 - (Fz r + Fz ((r : ℤ) - 1) - 1) * h2 + apSum 1 r k * hc

/-- **Notebook lines 1051–1052.** "which on further simplification, gives
S_1 = [F_r F_{rk} − (F_{r−1} − 1)(F_{rk+1} − 1)] / [F_r + 2F_{r−1} − (1 + (−1)^r)]": the two numerators are
equal.

*Faithfulness: FAITHFUL (`F_{r+1} = F_r + F_{r−1}` and `F_{rk+2} = F_{rk+1} + F_{rk}`).* -/
theorem S1_numerator (r k : ℕ) :
    Fz r * (Fz ((r : ℤ) * k + 2) - 1) - (Fz ((r : ℤ) + 1) - 1) * (Fz ((r : ℤ) * k + 1) - 1)
      = Fz r * Fz ((r : ℤ) * k) - (Fz ((r : ℤ) - 1) - 1) * (Fz ((r : ℤ) * k + 1) - 1) := by
  rw [Fz_add_two ((r : ℤ) * k), Fz_add_one (r : ℤ)]
  ring

/-- **Notebook line 1523–1536: "Now, we can prove F_r F_{n+r−1} − F_{r−1} F_{n+r} = (−1)^{r+1} F_n."**
"Proof: L.H.S = F_r F_{n+r−1} − F_{r−1}(F_{n+r−1} + F_{n+r−2}) = −F_{r−1} F_{n+r−2} + F_{n+r−1}(F_r − F_{r−1})
= −F_{r−1} F_{n+r−2} + F_{r−2}(F_{n+r−2} + F_{n+r−3}) = F_{r−2} F_{n+r−3} − F_{n+r−2}(F_{r−1} − F_{r−2}).
In this way, we get (−1)^{r−1}[F_{r−(r−1)} F_{n+r−r} − F_{r−r} F_{n+1}] = (−1)^{r−1} F_n. Hence, proved."

One step of the descent: lowering `r` by 1 changes the sign.

*Faithfulness: FAITHFUL (the notebook's first two lines).* -/
theorem descent_step (n r : ℤ) :
    Fz r * Fz (n + r - 1) - Fz (r - 1) * Fz (n + r)
      = -(Fz (r - 1) * Fz (n + (r - 1) - 1) - Fz (r - 1 - 1) * Fz (n + (r - 1))) := by
  have h1 := Fz_add_two (n + r - 2)
  rw [show n + r - 2 + 2 = n + r by ring, show n + r - 2 + 1 = n + r - 1 by ring] at h1
  have h2 := Fz_add_two (r - 2)
  rw [show r - 2 + 2 = r by ring, show r - 2 + 1 = r - 1 by ring] at h2
  rw [show n + (r - 1) - 1 = n + r - 2 by ring, show r - 1 - 1 = r - 2 by ring,
    show n + (r - 1) = n + r - 1 by ring, h1, h2]
  ring

/-- **Notebook lines 1523–1536,** the identity itself. In modern terms it is d'Ocagne's identity; Volume 1,
§6.3 (2) has it too (`expansion2_first`), proved there another way.

*Faithfulness: FAITHFUL, DETAIL ADDED. "In this way, we get" is an induction on `r`, down to
`F_1 F_n − F_0 F_{n+1}`.* -/
theorem numerator_identity (n : ℤ) (r : ℕ) :
    Fz r * Fz (n + r - 1) - Fz ((r : ℤ) - 1) * Fz (n + r) = (-1) ^ (r + 1) * Fz n := by
  induction r with
  | zero =>
    -- F_0 F_{n−1} − F_{−1} F_n = −F_n
    simp
  | succ r ih =>
    have h := descent_step n ((r + 1 : ℕ) : ℤ)
    push_cast at h ⊢
    rw [show (r : ℤ) + 1 - 1 = r by ring] at h ⊢
    rw [h, ih, pow_succ, pow_succ]
    ring

/-- **Notebook lines 1518–1522 and 1538.** "Removing the brackets in the formula, we get numerator
N_r = F_r F_{n+r−1} − F_r F_{m−1} − F_{r−1} F_{n+r} + F_{n+r} + F_{r−1} F_m − F_m
= (F_r F_{n+r−1} − F_{r−1} F_{n+r}) − (F_r F_{m−1} − F_{r−1} F_m) + F_{n+r} − F_m", and with the identity above,
used at `n` and at `m − r`, "(−1)^{r+1} (F_n − F_{m−r}) + (F_{n+r} − F_m)".

*Faithfulness: FAITHFUL.* -/
theorem numerator_simplified (m n : ℤ) (r : ℕ) :
    Fz r * (Fz (n + r - 1) - Fz (m - 1)) - (Fz ((r : ℤ) - 1) - 1) * (Fz (n + r) - Fz m)
      = (-1) ^ (r + 1) * (Fz n - Fz (m - r)) + (Fz (n + r) - Fz m) := by
  have h1 := numerator_identity n r
  have h2 := numerator_identity (m - r) r
  rw [show m - r + r - 1 = m - 1 by ring, show m - (r : ℤ) + r = m by ring] at h2
  linear_combination h1 - h2

/-- **Notebook line 1538: the formula in its final form,**
"Σ = [(−1)^{r+1} (F_n − F_{m−r}) + (F_{n+r} − F_m)] / [F_r + 2F_{r−1} − (1 + (−1)^r)]", for
`F_m + F_{m+r} + … + F_n`, `n = m + r(k−1)`. With the denominator multiplied across.

This is the formula of Volume 1, §6.9.1, which is proved there by induction on the number of terms.

*Faithfulness: restatement of `Rediscovery.V1.Ch6.ap_sum_last` (FAITHFUL there).* -/
theorem sum_formula (m : ℤ) (r k : ℕ) :
    apSum m r k * denom r
      = (-1) ^ (r + 1) * (Fz (m + r * (k - 1)) - Fz (m - r)) + (Fz (m + r * (k - 1) + r) - Fz m) := by
  rw [denom_eq_apDenom, ap_sum_last m (r : ℤ) rfl, minusOnePow_pred, minusOnePow_natCast, pow_succ]
  ring

/-- **Notebook lines 1053–1060 and 1511–1513: the formula in its first form,**
"S = [F_r (F_{n+r−1} − F_{m−1}) − (F_{r−1} − 1)(F_{n+r} − F_m)] / [F_r + 2F_{r−1} − (1 + (−1)^r)]. It can be
proved, the above formula is true not only for S_1 but also for S_2, S_3 … etc."

**No proof in the notebook for `m ≠ 1`** ("It can be proved"). It follows from the final form
(`sum_formula`, Volume 1's induction) by reading `numerator_simplified` backwards.

*Faithfulness: STATEMENT ONLY.* -/
theorem sum_formula_first_form (m : ℤ) (r k : ℕ) :
    apSum m r k * denom r
      = Fz r * (Fz (m + r * (k - 1) + r - 1) - Fz (m - 1))
        - (Fz ((r : ℤ) - 1) - 1) * (Fz (m + r * (k - 1) + r) - Fz m) := by
  rw [sum_formula, numerator_simplified]

/-- The first form at `m = 1` is the formula for `S_1` of line 1052: the two derivations agree. A check. -/
theorem S1_formula_agrees (r k : ℕ) :
    Fz r * (Fz (1 + r * ((k : ℤ) - 1) + r - 1) - Fz (1 - 1))
        - (Fz ((r : ℤ) - 1) - 1) * (Fz (1 + r * ((k : ℤ) - 1) + r) - Fz 1)
      = Fz r * Fz ((r : ℤ) * k) - (Fz ((r : ℤ) - 1) - 1) * (Fz ((r : ℤ) * k + 1) - 1) := by
  rw [show (1 : ℤ) + r * ((k : ℤ) - 1) + r - 1 = r * k by ring,
    show (1 : ℤ) + r * ((k : ℤ) - 1) + r = r * k + 1 by ring, show (1 : ℤ) - 1 = 0 by ring, Fz_zero, Fz_one]
  ring

/-- **Notebook lines 1540–1541.** "Putting m = r, we get
S_r = F_r + F_{2r} + … + F_{rk} = [(−1)^{r+1} F_{rk} + F_{r(k+1)} − F_r] / [F_r + 2F_{r−1} − (1 + (−1)^r)]."
The last term of the numerator is `F_m = F_r`.

*Faithfulness: FAITHFUL (the substitution `m = r`).* -/
theorem Sr_formula (r k : ℕ) :
    apSum r r k * denom r = (-1) ^ (r + 1) * Fz ((r : ℤ) * k) + Fz ((r : ℤ) * (k + 1)) - Fz r := by
  rw [sum_formula, show (r : ℤ) + r * ((k : ℤ) - 1) = r * k by ring, sub_self, Fz_zero,
    show (r : ℤ) * k + r = r * (k + 1) by ring]
  ring

end Rediscovery.V2.FibSums
