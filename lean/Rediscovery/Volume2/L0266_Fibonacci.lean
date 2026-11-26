import Mathlib
import Rediscovery.Volume1.Ch6_Sec9_Sums
import Rediscovery.Volume1.Ch6_Sec10_GoldenRatio

/-!
# Volume 2, lines 328–488: Fibonacci series (an earlier pass over the ground of Volume 1, Chapter 6)

Notebook: `diary/volume_2/raw_research_notebook.md` lines 328–488.

Where the page differs from the docstrings below:

* Lines 340–389. Many indices were first written with "+1" (the numbering `F₁ = 0`) and the "+1" was later
  blotted out by the diarist (the numbering `F₀ = 0`). Each form is true in its own numbering.
* Lines 349–351. The page's example is "F₁₀ = 34, F₇ = 8, F₄ = 2 … 34 = 4×8+2", in the notebook's numbering.
* Lines 364–372. The page has `c = F_k + F_{k+2} = F_{2k+1}/F_{k+1}` and the derivation
  "F_kF_{k+1} + F_{k+2}F_{k+1} = F_{2k+1} ⇒ F_{k+1}(F_k + F_{k+2}) = F_{2k+1}. But, F_{k+1}C = F_{2k+1}
  ∴ C = F_k + F_{k+2}": the first statement of `derivation_of_C`, in the notebook's numbering.
* Line 378. The page has "F_{k−1}F_{k+2} − F_kF_{k+1} = (−1)^(k+1)": `four_consecutive'` in the notebook's
  numbering.
* Line 389. The page has "c = F_k + F_{k+2} = 2F_k + F_{k+1}", which is true.
* Lines 408–413. The page's proof is in the notebook's numbering ("n = 1 + ak … exception F₅").
* Lines 427–428. The page has `P_(1+n) = F(F_(1+n) / LCM(F_(1+m₁), …, F_(1+m_r)))`. Not formalized.
* Lines 430–436. **The Corollary on the page is "P = F(F_{1+P} ± 1)"**, with the "± 1" outside the index: `P`
  divides `F_P − 1` or `F_P + 1` in Volume 1's numbering. See `corollary_page`,
  `corollary_from_hypothesis_page` and `converse_false_page`.
* Line 488. The page has the "± 1".
* On the pages and not formalized here: the `x` of the Ultimate formula, "An important ratio", the limit of
  `F_n/F_(n−1)` by `x = 1 + 1/x`, and the left-hand page of `page17.jpg` (the sum `S`, the statements for `2P`).

**Relation to Volume 1.** These pages cover what became Chapter 6 of Volume 1 ("Fibonacci series",
`Rediscovery/Volume1/Ch6_*.lean`): the definitions, the two-term rule with the constant
`C = F_{k−1} + F_{k+1}`, the "Ultimate formula", the series from any two starting numbers, and
`P = F(F_{P±1})` for a prime `P`. Here most of it is stated from observation; Volume 1 proves it. In
particular **`P = F(F_{P±1})` is here a "Corollary" of an unproved "important hypothesis"; in Volume 1 it
is Theorem 2 of §6.6, with a complete proof.** Each result below says which Volume 1 theorem it is.

**Numbering.** In these pages the "general fibonacci series" is `0, 1, 1, 2, 3, 5, 8, 13, 21, …` counted from
1, so the notebook's `F₁ = 0`, `F₂ = 1`: its `F_n` is Volume 1's (and the library's) `F_{n−1}`. Several
formulas are right only in this numbering (`ᵃ_bF_n = aF_{n−1} + bF_n`, the index `1 + km`,
`F_n = 1 + ⁿ⁻³C₁ + ⁿ⁻⁴C₂ + …`); line 484 says "(Here it assumed that F₁ = 1)" where it changes over.

| Notebook | Meaning | Lean |
|---|---|---|
| `F_n` (these pages) | `n`th term of `0, 1, 1, 2, 3, …`, counted from 1 | `Fnb n`, with `Fnb (n + 1) = F n` |
| `F_n` (Volume 1) | `n`th term of `1, 1, 2, 3, …`; `F₀ = 0` | `F n` (`= Nat.fib n`), `Fz n` for integer `n` |
| `ᵃ_bF_n` | `n`th term of `a, b, a+b, …` | `FSeries a b n` |
| `C` (for a given `k`) | `F_{k−1} + F_{k+1}` | `cLucas k` |
| `P = F(a)` | `P` is a factor of `a` | `P ∣ a` |
| `P_{n+1}` | "leading prime factor" of the notebook's `F_{n+1}` | `IsLeading P n` |
-/

namespace Rediscovery.V2.Fibonacci

open Rediscovery.V1.Ch6 Filter Topology

/-! ## Definitions (lines 328–337) -/

/-- **Notebook line 334.** "General Fibonacci series: The series with 0 and 1 as the starting nos. … It is
0, 1, 1, 2, 3, 5, 8, 13, 21, …". `Fnb n` is its `n`th term, counted from 1 (the notebook's numbering in
these pages). -/
def Fnb (n : ℕ) : ℕ := FSeries 0 1 n

/-- The first nine terms, as listed on line 334. -/
theorem Fnb_first_terms :
    [Fnb 1, Fnb 2, Fnb 3, Fnb 4, Fnb 5, Fnb 6, Fnb 7, Fnb 8, Fnb 9] = [0, 1, 1, 2, 3, 5, 8, 13, 21] := by
  decide

/-- **Bridge between the two numberings.** The notebook's `F_{n+1}` (series from 0, 1) is Volume 1's
`F_n` (series from 1, 1, with `F₀ = 0`). -/
theorem Fnb_succ (n : ℕ) : Fnb (n + 1) = F n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h0 h1 =>
    rw [Fnb, FSeries_add_three, F_add_two]
    rw [Fnb] at h0 h1
    rw [h0, h1]

/-- **Notebook lines 336–337.** "Golden Ratio: The ratio between F_{n+1} and F_n tends to a definite real
no. as n increases … It is equal to (1 + √5)/2."

*Faithfulness: restatement of Volume 1, §6.2 (`tendsto_ratio`). No argument here.* -/
theorem golden_ratio : Tendsto (fun n : ℕ => (F (n + 1) : ℝ) / F n) atTop (𝓝 GR) := tendsto_ratio

/-! ## "Factors of F_n" and the two-term rule (lines 339–385) -/

/-- **Notebook lines 340–341.** "if k = 3, F_{mk+1} is a multiple of 2, i.e. it is an even no., m being any
whole no. Again, if k = 4, F_{mk+1} is a multiple of 3".

*Faithfulness: STATEMENT ONLY. Observations in the notebook. They are cases of Volume 1's "important
theorem" `F_k = F(F_{km})` (§6.4, `F_dvd_F_mul`).* -/
theorem factors_two_three (m : ℕ) : 2 ∣ Fnb (3 * m + 1) ∧ 3 ∣ Fnb (4 * m + 1) := by
  rw [Fnb_succ, Fnb_succ]
  exact ⟨F_dvd_F_mul 3 m, F_dvd_F_mul 4 m⟩

/-- **Notebook lines 342 and 359.** "F_{1+kn} = C × F_{1+k(n−1)} ± F_{1+k(n−2)}, where C is another
constant which depends on k … C = F_{k−1} + F_{k+1}". For any three terms `k` apart, wherever they start:
`F_{j+2k} = C · F_{j+k} − (−1)ᵏ F_j`. The sign `±` is `−(−1)ᵏ` ("either + or − is valid for a specific k").

*Faithfulness: STATEMENT ONLY. Found by observation here (one numerical example). It is Volume 1's
`F_mul_c` (page 73), proved there.* -/
theorem two_term_rule (j k : ℤ) :
    Fz (j + 2 * k) = cLucas k * Fz (j + k) - minusOnePow k * Fz j := by
  have h := F_mul_c (j + k) k
  rw [show j + k + k = j + 2 * k by ring, show j + k - k = j by ring] at h
  rw [cLucas]
  linarith

/-- **Notebook lines 349–351.** "e.g. if k = 3, C = 4. Let n be 3. F₁₀ = 4 × F₇ + F₄; F₁₀ = 55, F₇ = 13,
F₄ = 3; 55 = 4 × 13 + 3." The numbers quoted are those of the series `1, 1, 2, 3, …` (Volume 1's
numbering). In the numbering of line 334 the same relation reads `34 = 4 × 8 + 2`. Both hold. -/
theorem example_k_three :
    cLucas 3 = 4 ∧ F 10 = 55 ∧ F 7 = 13 ∧ F 4 = 3 ∧ F 10 = 4 * F 7 + F 4 ∧
      Fnb 10 = 4 * Fnb 7 + Fnb 4 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  rw [cLucas, show (3 : ℤ) - 1 = ((2 : ℕ) : ℤ) by norm_num, show (3 : ℤ) + 1 = ((4 : ℕ) : ℤ) by norm_num,
    Fz_natCast, Fz_natCast]
  decide

/-- **Notebook lines 364–372, "Derivation of C = F_{k−1} + F_{k+1}".** The derivation is not followed line by
line. It uses the expansions `F₁F_k + F₂F_{k−1} = F_{k+1}`, …, a line ending in `F_k(F_{k+1} + F_{k−1})`, the
relation `F_{k+1}F_{k−1} = F_k² + (−1)ᵏ`, and the conclusion. These three facts do give the rule for the terms
`0, k, 2k` and `1, k+1, 2k+1`: `F_{2k} = F_k (F_{k+1} + F_{k−1})` and `F_{2k+1} = C · F_{k+1} − (−1)ᵏ`.

*Faithfulness: STATEMENT ONLY (the notebook's derivation is not followed line by line); the three facts
are Volume 1's `F_two_mul_int`, `cassini` and `F_two_mul_add_one_int`.* -/
theorem derivation_of_C (k : ℤ) :
    Fz (2 * k) = Fz k * (Fz (k + 1) + Fz (k - 1)) ∧
      Fz (k - 1) * Fz (k + 1) - Fz k ^ 2 = minusOnePow k ∧
      Fz (2 * k + 1) = cLucas k * Fz (k + 1) - minusOnePow k := by
  refine ⟨F_two_mul_int k, cassini k, ?_⟩
  have h1 := F_two_mul_add_one_int k
  have h2 := cassini k
  rw [cLucas]
  linear_combination h1 - h2

/-- **Notebook line 372.** "This way again, it follows that F_{2k} = (F_k)² + (F_{k+1})²". It is right in the
notebook's numbering (`F₁ = 0`): in Volume 1's numbering it is `F_{2k−1} = F_{k−1}² + F_k²` (§6.3,
`F_two_mul_add_one`).

*Faithfulness: restatement of a Volume 1 result, in the other numbering.* -/
theorem Fnb_two_mul {k : ℕ} (hk : 1 ≤ k) : Fnb (2 * k) = Fnb k ^ 2 + Fnb (k + 1) ^ 2 := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (t + 1) = (2 * t + 1) + 1 by ring, Fnb_succ, Fnb_succ, Fnb_succ, F_two_mul_add_one]
  ring

/-- **Notebook lines 378–380.** "Thus, for every four consecutive fibonacci nos the product of the extremes
differ by 1 from the product of the means."

*Faithfulness: restatement of Volume 1, §6.5 (`four_consecutive`).* -/
theorem four_consecutive' (k : ℤ) :
    Fz (k - 1) * Fz (k + 2) - Fz k * Fz (k + 1) = minusOnePow k := four_consecutive k

/-- **Notebook line 381.** "F_{1+km} = (F_k + F_{k+2}) F_{1+k(m−1)} − (−1)ᵏ F_{1+k(m−2)}", in the notebook's
numbering: there `F_k + F_{k+2}` is the constant `C`, and the terms `F_{1+km}` are the multiples
`F_{km}` of Volume 1.

*Faithfulness: restatement of Volume 1's "important theorem" §6.4 (`F_mul_rule`), in the other numbering.* -/
theorem rule_notebook_numbering {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) :
    (Fnb (1 + k * m) : ℤ)
      = ((Fnb k : ℤ) + Fnb (k + 2)) * Fnb (1 + k * (m - 1)) - (-1) ^ k * Fnb (1 + k * (m - 2)) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 2 := ⟨m - 2, by omega⟩
  have h := F_mul_rule ((t + 1 : ℕ) : ℤ) ((s + 2 : ℕ) : ℤ)
  rw [show (1 + (t + 1) * (s + 2)) = (t + 1) * (s + 2) + 1 by ring,
    show (1 + (t + 1) * (s + 2 - 1)) = (t + 1) * (s + 1) + 1 by
      rw [show s + 2 - 1 = s + 1 by omega]; ring,
    show (1 + (t + 1) * (s + 2 - 2)) = (t + 1) * s + 1 by
      rw [show s + 2 - 2 = s by omega]; ring,
    show t + 1 + 2 = (t + 2) + 1 by ring, Fnb_succ, Fnb_succ, Fnb_succ, Fnb_succ, Fnb_succ]
  have e1 : ((t + 1 : ℕ) : ℤ) * ((s + 2 : ℕ) : ℤ) = (((t + 1) * (s + 2) : ℕ) : ℤ) := by push_cast; ring
  have e2 : ((t + 1 : ℕ) : ℤ) * (((s + 2 : ℕ) : ℤ) - 1) = (((t + 1) * (s + 1) : ℕ) : ℤ) := by
    push_cast; ring
  have e3 : ((t + 1 : ℕ) : ℤ) * (((s + 2 : ℕ) : ℤ) - 2) = (((t + 1) * s : ℕ) : ℤ) := by push_cast; ring
  have e4 : cLucas ((t + 1 : ℕ) : ℤ) = (F t : ℤ) + F (t + 2) := by
    rw [cLucas, show ((t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) by push_cast; ring,
      show ((t + 1 : ℕ) : ℤ) + 1 = ((t + 2 : ℕ) : ℤ) by push_cast; ring, Fz_natCast, Fz_natCast]
  have e5 : minusOnePow (((t + 1 : ℕ) : ℤ) - 1) = -(-1) ^ (t + 1) := by
    rw [show ((t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) by push_cast; ring, minusOnePow_natCast, pow_succ]
    ring
  rw [e1, e2, e3, e4, e5, Fz_natCast, Fz_natCast, Fz_natCast] at h
  rw [h]
  ring

/-- **Notebook lines 383–385.** "∴ for any value of m, (F_{1+km} + (−1)ᵏ F_{1+k(m−2)}) / F_{1+k(m−1)} is a
constant when k is constant": the previous result divided through.

*Faithfulness: FAITHFUL (given line 381).* -/
theorem ratio_constant {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) (hne : Fnb (1 + k * (m - 1)) ≠ 0) :
    ((Fnb (1 + k * m) : ℚ) + (-1) ^ k * Fnb (1 + k * (m - 2))) / Fnb (1 + k * (m - 1))
      = (Fnb k : ℚ) + Fnb (k + 2) := by
  have h := congrArg (Int.cast : ℤ → ℚ) (rule_notebook_numbering hk hm)
  push_cast at h
  have hne' : (Fnb (1 + k * (m - 1)) : ℚ) ≠ 0 := by exact_mod_cast hne
  rw [div_eq_iff hne', h]
  ring

/-! ## The "Ultimate formula" and the series from any two numbers (lines 387–404) -/

/-- **Notebook lines 387–389, "Ultimate formula".**
"F_{mk} = F_k (c^{m−1} − (−1)ᵏ ᵐ⁻²C₁ c^{m−3} + ᵐ⁻³C₂ c^{m−5} − … + …), where c = F_{k−1} + F_{k+1}".

*Faithfulness: restatement of Volume 1, §6.4 formula (1) (`F_mul_expansion`, proved there by induction).
No proof here.* -/
theorem ultimate_formula (k : ℤ) (m : ℕ) :
    Fz (k * m) = Fz k * bracket (cLucas k) (minusOnePow (k - 1)) m ∧
      cLucas k = Fz k + 2 * Fz (k - 1) := by
  refine ⟨F_mul_expansion k m, ?_⟩
  rw [cLucas_eq]
  ring

/-- **Notebook lines 395–398.** "Substituting k for 1, c = F₀ + F₂ = 1 and … we have
F_n = 1 + ⁿ⁻³C₁ + ⁿ⁻⁴C₂ + … + x", in the notebook's numbering: its `F_n` is the sum of the binomial
coefficients `ⁿ⁻²⁻ʲC_j`.

*Faithfulness: restatement of Volume 1, §6.4 (`F_eq_sum_choose`), in the other numbering.* -/
theorem Fnb_sum_choose (n : ℕ) : Fnb (n + 1) = ∑ j ∈ Finset.range n, (n - 1 - j).choose j := by
  rw [Fnb_succ, F_eq_sum_choose]

/-- **Notebook line 398.** "where x = 1 + ((n−3)/4)(1 − (−1)ⁿ)": the last term of that sum. For even `n`
the last term is `1`; for odd `n` it is `ⁿ⁻²⁻ʲC_j` with `j = (n−3)/2`, which is `(n−1)/2`. The notebook's
single formula gives both.

*Faithfulness: STATEMENT ONLY. Checked for each parity.* -/
theorem last_term (t : ℕ) :
    ((1 : ℚ) + ((2 * t + 2 : ℕ) - 3 : ℚ) / 4 * (1 - (-1) ^ (2 * t + 2)) = ((2 * t + 2 - 2 - t).choose t : ℕ))
      ∧ ((1 : ℚ) + ((2 * t + 3 : ℕ) - 3 : ℚ) / 4 * (1 - (-1) ^ (2 * t + 3))
          = ((2 * t + 3 - 2 - t).choose t : ℕ)) := by
  constructor
  · rw [show 2 * t + 2 - 2 - t = t by omega, Nat.choose_self,
      Even.neg_one_pow ⟨t + 1, by ring⟩]
    simp
  · rw [show 2 * t + 3 - 2 - t = t + 1 by omega, Nat.choose_succ_self_right,
      Odd.neg_one_pow ⟨t + 1, by ring⟩]
    push_cast
    ring

/-- **Notebook lines 400–403, "Universal Fibonacci series".** "If a and b are the starting nos … Here each
fibonacci no. is denoted as ᵃ_bF_n. ᵃ_bF_n = a F_{n−1} + b F_n where F_n is the nth fibonacci no. of general
fibonacci series" (notebook numbering).

*Faithfulness: restatement of Volume 1, §6.1 (`FSeries_formula_nat`: there `ᵃ_bF_n = aF_{n−2} + bF_{n−1}`,
the same formula in the other numbering).* -/
theorem universal_series (a b n : ℕ) :
    FSeries a b (n + 2) = a * Fnb (n + 1) + b * Fnb (n + 2) := by
  rw [Fnb_succ, Fnb_succ, FSeries_formula_nat]

/-- **Notebook lines 454–455.** "F_n F_m + F_{n+1} F_{m+1} = F_{n+m+1}. This is an important formula. It
immediately follows that F_m F_{n−1} + F_{m+1} F_n = F_{m+n}" (Volume 1's numbering).

*Faithfulness: restatement of Volume 1, §6.3 equation (ii) (`expansion_ii`).* -/
theorem important_formula (n m : ℕ) : F n * F m + F (n + 1) * F (m + 1) = F (n + m + 1) := by
  have h := expansion_ii ((n + m + 1 : ℕ) : ℤ) ((n + 1 : ℕ) : ℤ)
  rw [show ((n + m + 1 : ℕ) : ℤ) + 1 - ((n + 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
    show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring,
    show ((n + m + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) = (m : ℤ) by push_cast; ring] at h
  simp only [Fz_natCast] at h
  have h' : (F (n + m + 1) : ℤ) = ((F n * F m + F (n + 1) * F (m + 1) : ℕ) : ℤ) := by
    rw [h]
    push_cast
    ring
  exact_mod_cast h'.symm

/-- The second form of line 458: `F_m F_{n−1} + F_{m+1} F_n = F_{m+n}`. -/
theorem important_formula' (m n : ℕ) : F m * F n + F (m + 1) * F (n + 1) = F (m + (n + 1)) := by
  rw [important_formula]
  ring_nf

/-- **Notebook line 404.** "Thus if a and b are two consecutive general fibonacci nos say F_m and F_{m+1},
then F_m F_{n−1} + F_{m+1} F_n = F_{m+n−1}" (notebook numbering; with `m`, `n` written `m + 1`, `n + 2`).

*Faithfulness: FAITHFUL. From the formula for the universal series, as in the notebook: the series that
starts with two consecutive terms of the general series is that series, shifted.* -/
theorem consecutive_start (m n : ℕ) :
    Fnb (m + 1) * Fnb (n + 1) + Fnb (m + 2) * Fnb (n + 2) = Fnb (m + n + 2) := by
  rw [Fnb_succ, Fnb_succ, Fnb_succ, Fnb_succ, Fnb_succ, important_formula]

/-! ## "Prime no. and Fibonacci series" (lines 407–413) -/

/-- **Notebook lines 408–413.** "if F_n is a prime no. then [the index] is also a prime no. … Proof: Assume n
is not a prime no. It is equal to ak, where a and k are natural nos. greater than 1. ∴ n = ak. But we know
F_{ak} is a multiple of F_a and F_k. ∴ when F_a > 1 or k > 2, F_n is not a prime no. ∴ For F_n to be a
prime no., n must be a prime no. (exception F₄). Hence proved." Known (Lucas); in Volume 1's numbering.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's argument. Two things are made explicit: of the two
factors `a ≤ k` the larger one, `k`, is used, and `k > 2` fails only for `n = 4`; and `F_k` is a proper
factor because `1 < F_k < F_n` for `2 < k < n`.* -/
theorem prime_index {n : ℕ} (h : (F n).Prime) : n.Prime ∨ n = 4 := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hnp, hn4⟩ := hcon
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> simp [F] at h <;> exact absurd h (by decide)
  -- "It is equal to ak, where a and k are natural nos. greater than 1"
  obtain ⟨a, ha_dvd, ha2, ha_lt⟩ : ∃ a, a ∣ n ∧ 2 ≤ a ∧ a < n := by
    have := (Nat.not_prime_iff_exists_dvd_lt hn2).mp hnp
    obtain ⟨a, h1, h2, h3⟩ := this
    exact ⟨a, h1, h2, h3⟩
  obtain ⟨k, rfl⟩ := ha_dvd
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> omega
  -- one of the two factors is greater than 2, unless n = 4
  have hbig : ∃ d, d ∣ a * k ∧ 3 ≤ d ∧ d < a * k := by
    by_cases hk3 : 3 ≤ k
    · exact ⟨k, Dvd.intro_left a rfl, hk3, by nlinarith⟩
    · have hk : k = 2 := by omega
      subst hk
      have ha3 : 3 ≤ a := by omega
      exact ⟨a, Dvd.intro 2 rfl, ha3, by omega⟩
  obtain ⟨d, ⟨q, hq⟩, hd3, hdlt⟩ := hbig
  -- "F_{ak} is a multiple of F_a and F_k"
  have hdvd : F d ∣ F (a * k) := by
    rw [hq]
    exact F_dvd_F_mul d q
  -- 1 < F_d < F_n
  have h1 : 1 < F d := by
    rw [F_eq_fib]
    have := Nat.fib_add_two_strictMono (show 0 < d - 2 by omega)
    simp only [show d - 2 + 2 = d by omega] at this
    simpa using this
  have h2 : F d < F (a * k) := by
    rw [F_eq_fib, F_eq_fib]
    have := Nat.fib_add_two_strictMono (show d - 2 < a * k - 2 by omega)
    simp only [show d - 2 + 2 = d by omega, show a * k - 2 + 2 = a * k by omega] at this
    exact this
  rcases (Nat.dvd_prime h).mp hdvd with h3 | h3 <;> omega

/-- **Notebook line 408, in the notebook's numbering.** "if F_n is a prime no. then n−1 is also a prime no. (n
> 5)". -/
theorem prime_index_notebook {n : ℕ} (hn : 5 < n) (h : (Fnb n).Prime) : (n - 1).Prime := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  rw [Fnb_succ] at h
  rcases prime_index h with h1 | h1
  · simpa using h1
  · omega

/-! ## The "leading prime factor" and the "important hypothesis" (lines 418–436) -/

/-- **Notebook lines 419–421.** "Let P be a prime no. If P = F(F_{n+1}), but P ≠ F(F_{a+1}), where a = F(n),
then P is called the leading prime factor of F_{n+1}. … It is denoted as P_{n+1}." In Volume 1's numbering:
`P` divides `F_n` and no `F_a` with `a` a proper factor of `n`.

The modern name is a *primitive prime divisor* of `F_n` (Carmichael 1913), and `n` is then the *rank of
apparition* (or entry point) of `P`. -/
def IsLeading (P n : ℕ) : Prop :=
  P.Prime ∧ 0 < n ∧ P ∣ F n ∧ ∀ a, a ∣ n → a < n → ¬ P ∣ F a

/-- **Notebook line 421.** "A fibonacci no. may or may not have a leading prime factor." Examples of
each: `2` is the leading prime factor of `F₃ = 2`, `3` of `F₄ = 3`, `5` of `F₅ = 5`, `13` of `F₇ = 13`; and
`F₆ = 8` has none (its only prime factor 2 already divides `F₃`). -/
theorem leading_examples :
    IsLeading 2 3 ∧ IsLeading 3 4 ∧ IsLeading 5 5 ∧ IsLeading 13 7 ∧ ∀ P, ¬ IsLeading P 6 := by
  have key : ∀ P n : ℕ, P.Prime → 0 < n → P ∣ F n → (∀ a < n, a ∣ n → ¬ P ∣ F a) → IsLeading P n :=
    fun P n h1 h2 h3 h4 => ⟨h1, h2, h3, fun a ha hlt => h4 a hlt ha⟩
  refine ⟨key 2 3 (by norm_num) (by norm_num) (by decide) (by decide),
    key 3 4 (by norm_num) (by norm_num) (by decide) (by decide),
    key 5 5 (by norm_num) (by norm_num) (by decide) (by decide),
    key 13 7 (by norm_num) (by norm_num) (by decide) (by decide), ?_⟩
  rintro P ⟨hP, -, hdvd, hmin⟩
  have h8 : F 6 = 2 ^ 3 := by decide
  rw [h8] at hdvd
  have hP2 : P = 2 := (Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).mp (hP.dvd_of_dvd_pow hdvd)
  subst hP2
  exact hmin 3 (by decide) (by decide) (by decide)

/-- If `P` is the leading prime factor of `F_n` and `P` divides `F_m`, then `n` divides `m`. From the
library's `gcd(F_m, F_n) = F_{gcd(m,n)}` (Lucas); the notebook does not have this fact. -/
theorem IsLeading.dvd_of_dvd {P n m : ℕ} (h : IsLeading P n) (hm : P ∣ F m) : n ∣ m := by
  obtain ⟨hP, hn, hdvd, hmin⟩ := h
  have hg : P ∣ F (Nat.gcd n m) := by
    rw [F_eq_fib, Nat.fib_gcd, ← F_eq_fib, ← F_eq_fib]
    exact Nat.dvd_gcd hdvd hm
  have hle : Nat.gcd n m ≤ n := Nat.gcd_le_left m hn
  rcases Nat.lt_or_ge (Nat.gcd n m) n with hlt | hge
  · exact absurd hg (hmin _ (Nat.gcd_dvd_left n m) hlt)
  · have : Nat.gcd n m = n := le_antisymm hle hge
    rw [← this]
    exact Nat.gcd_dvd_right n m

/-- **Notebook lines 423–425, "An important hypothesis".** "If P_{n+1} is the leading prime factor of
F_{n+1}, then n = F(P_{n+1} ± 1), or F(P_{n+1}) (Exceptions)": the index divides `P − 1` or `P + 1`, or is
`P` itself (which happens only for `P = 5`, the "exception").

In the notebook this is a hypothesis, with no proof. It is true: it is the classical law of apparition
(Lucas 1878), "the rank of apparition of a prime `P` divides `P − (5/P)`".

*Faithfulness: STATEMENT ONLY. Proved here from Volume 1's Theorem 2 of §6.6 (`theorem_2`: `P` divides
`F_{P−1}` or `F_{P+1}`) and the gcd property of Fibonacci numbers from the library.* -/
theorem important_hypothesis {P n : ℕ} (h : IsLeading P n) : n ∣ P - 1 ∨ n ∣ P + 1 ∨ n = P := by
  have hP := h.1
  by_cases h2 : P = 2
  · subst h2
    exact Or.inr (Or.inl (h.dvd_of_dvd (by decide)))
  by_cases h5 : P = 5
  · subst h5
    have hn5 : n ∣ 5 := h.dvd_of_dvd (by decide)
    rcases (Nat.dvd_prime (by norm_num)).mp hn5 with h1 | h1
    · subst h1
      exact absurd h.2.2.1 (by decide)
    · exact Or.inr (Or.inr h1)
  rcases theorem_2 hP h2 h5 with h1 | h1
  · exact Or.inl (h.dvd_of_dvd h1)
  · exact Or.inr (Or.inl (h.dvd_of_dvd h1))

/-- **Notebook lines 430–432, the "Corollary" and its "Proof".** "If P is a prime no., P = F(F_{P±1}).
Proof – … According to the above hypothesis … Hence proved."

What the hypothesis does give is this: *if* `P` divides some Fibonacci number, then the first one it divides,
`F_n`, has `P` as leading prime factor, so by the hypothesis `n` divides `P − 1` or `P + 1` (or is `P`), and
`F_n` divides `F_{P−1}` or `F_{P+1}` (or is `F_P`). So the corollary rests on two things the notebook does not
have at this point: the hypothesis itself, and that every prime divides some Fibonacci number. The case
`n = P` (that is, `P = 5`, where `5` divides `F₅` and neither `F₄` nor `F₆`) is not in the corollary as
stated.

*Faithfulness: GAP FILLED. The inference from the hypothesis (taken here as an assumption `H`), with the
missing premise made an explicit assumption, and the third case kept.* -/
theorem corollary_from_hypothesis
    (H : ∀ q n : ℕ, IsLeading q n → n ∣ q - 1 ∨ n ∣ q + 1 ∨ n = q)
    {P : ℕ} (hP : P.Prime) (hex : ∃ m, 0 < m ∧ P ∣ F m) :
    P ∣ F (P - 1) ∨ P ∣ F (P + 1) ∨ P ∣ F P := by
  classical
  -- the first Fibonacci number that P divides
  have hlead : IsLeading P (Nat.find hex) :=
    ⟨hP, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun a ha hlt hdvd =>
      Nat.find_min hex hlt ⟨Nat.pos_of_dvd_of_pos ha (Nat.find_spec hex).1, hdvd⟩⟩
  have hF := (Nat.find_spec hex).2
  rcases H P _ hlead with ⟨q, hq⟩ | ⟨q, hq⟩ | hq
  · exact Or.inl (hq ▸ hF.trans (F_dvd_F_mul _ q))
  · exact Or.inr (Or.inl (hq ▸ hF.trans (F_dvd_F_mul _ q)))
  · rw [hq] at hF
    exact Or.inr (Or.inr hF)

/-- **Notebook line 431, the Corollary itself.** "If P is a prime no., P = F(F_{P±1})."

*Faithfulness: restatement. This is Theorem 2 of Volume 1, §6.6 (`theorem_2`), proved there for an odd
prime `P ≠ 5` by a complete argument that does not use the hypothesis. The exceptions (`P = 5`; and
`P = 2`, which divides `F₃`) are not stated here.* -/
theorem corollary {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) (h5 : P ≠ 5) : P ∣ F (P - 1) ∨ P ∣ F (P + 1) :=
  theorem_2 hP hodd h5

/-- **Notebook line 436.** "But, its converse is not true": a number `P` that divides `F_{P−1}` or
`F_{P+1}` need not be prime. The notebook gives no example; `323 = 17 · 19` divides `F₃₂₄` (it is the
smallest composite of this kind, now called a Fibonacci pseudoprime).

*Faithfulness: STATEMENT ONLY. A counterexample is supplied.* -/
theorem converse_false : ¬ Nat.Prime 323 ∧ 323 ∣ F (323 + 1) := by
  refine ⟨by norm_num, ?_⟩
  rw [F_eq_fib]
  norm_num

/-! ### The Corollary as the page states it

`diary2/page15.jpg` has "If P is a prime no., P = F(F_{1+P} ± 1)", and its proof ends "In any case,
F_{1+P} being the product of all the leading PFs, P = F(F_{1+P} ± 1)". In Volume 1's numbering: `P` divides
`F_P − 1` or `F_P + 1`. -/

/-- **The Corollary of `page15.jpg`.** "If P is a prime no., P = F(F_{1+P} ± 1)."

*Faithfulness: restatement. It is the Note to Theorem 2 of Volume 1, §6.6 (`prime_dvd_F_pm_one`), proved
there for an odd prime `P ≠ 5`.* -/
theorem corollary_page {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) (h5 : P ≠ 5) : P ∣ F P - 1 ∨ P ∣ F P + 1 :=
  prime_dvd_F_pm_one hP hodd h5

/-- A product of numbers that each leave 1 or `P − 1` on division by `P` leaves 1 or `P − 1`. -/
theorem pm_one_of_prime_factors {P : ℕ} (hP : P.Prime) (N : ℕ)
    (h : ∀ q : ℕ, q.Prime → q ∣ N → (q : ZMod P) = 1 ∨ (q : ZMod P) = -1) :
    (N : ZMod P) = 1 ∨ (N : ZMod P) = -1 := by
  have : Fact P.Prime := ⟨hP⟩
  induction N using Nat.recOnMul with
  | zero =>
    rcases h P hP (dvd_zero P) with h1 | h1
    · rw [ZMod.natCast_self] at h1
      exact absurd h1 zero_ne_one
    · rw [ZMod.natCast_self] at h1
      exact absurd h1.symm (neg_ne_zero.mpr one_ne_zero)
  | one => exact Or.inl Nat.cast_one
  | prime p hp => exact h p hp dvd_rfl
  | mul a b iha ihb =>
    have ha := iha fun q hq hd => h q hq (hd.mul_right b)
    have hb := ihb fun q hq hd => h q hq (hd.mul_left a)
    rw [Nat.cast_mul]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> simp

/-- **The proof on `page15.jpg`.** "But as P is prime, all the prime factors of F_{1+P} is its leading PF.
∴ According to the above hypothesis, P = (P_{1+P} ± 1). In any case, F_{1+P} being the product of all the
leading PFs, P = F(F_{1+P} ± 1)." Every prime factor `q` of `F_P` is a leading prime factor of `F_P` (the
only proper factor of `P` is 1, and `F₁ = 1`), so by the hypothesis `P` divides `q − 1` or `q + 1`, or
`q = P`; and a product of numbers that are `±1` modulo `P` is `±1` modulo `P`.

*Faithfulness: GAP FILLED. The hypothesis is taken as an assumption `H` (the notebook does not prove it);
the last step is the notebook's, with the detail added; and the case `q = P` (that is, `P` a factor of
`F_P`, which happens for `P = 5`) is excluded by an explicit assumption that the notebook does not state.* -/
theorem corollary_from_hypothesis_page
    (H : ∀ q n : ℕ, IsLeading q n → n ∣ q - 1 ∨ n ∣ q + 1 ∨ n = q)
    {P : ℕ} (hP : P.Prime) (hne : ¬ P ∣ F P) :
    ((F P : ℕ) : ZMod P) = 1 ∨ ((F P : ℕ) : ZMod P) = -1 := by
  apply pm_one_of_prime_factors hP
  intro q hq hqd
  have hlead : IsLeading q P := by
    refine ⟨hq, hP.pos, hqd, fun a ha hlt hd => ?_⟩
    rcases (Nat.dvd_prime hP).mp ha with h1 | h1
    · subst h1
      have h11 : F 1 = 1 := by decide
      rw [h11] at hd
      exact hq.one_lt.ne' (Nat.dvd_one.mp hd)
    · omega
  rcases H q P hlead with h1 | h1 | h1
  · left
    have hq1 : 1 ≤ q := hq.one_lt.le
    have h0 : ((q - 1 : ℕ) : ZMod P) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h1
    rw [Nat.cast_sub hq1, Nat.cast_one, sub_eq_zero] at h0
    exact h0
  · right
    have h0 : ((q + 1 : ℕ) : ZMod P) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h1
    rw [Nat.cast_add, Nat.cast_one] at h0
    exact eq_neg_of_add_eq_zero_left h0
  · exact absurd (h1 ▸ hqd) hne

/-- **"But, its converse isn't true"** for the Corollary as the page has it: `4` is not prime and divides
`F₄ + 1 = 4`. (`14` is the next: `F₁₄ + 1 = 378 = 14 · 27`.)

*Faithfulness: STATEMENT ONLY. Counterexamples are supplied.* -/
theorem converse_false_page : ¬ Nat.Prime 4 ∧ 4 ∣ F 4 + 1 ∧ ¬ Nat.Prime 14 ∧ 14 ∣ F 14 + 1 := by
  refine ⟨by norm_num, by decide, by norm_num, ?_⟩
  rw [F_eq_fib]
  norm_num

/-! ## The approximate ratio of two Fibonacci numbers (lines 458–471) -/

/-- **Notebook lines 458–463.** "Lt F_{n+1}/F_n ≈ (1+√5)/2 … Thus, if F_a and F_b are two fibonacci nos. where
a − b = c is a constant then … F_a ≈ F_b ((1+√5)/2)ᶜ … when a, b → ∞. This is the approximate ratio of 2
fibonacci nos."

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook applies the ratio of consecutive terms `c` times; here
that is an induction on `c`.* -/
theorem tendsto_ratio_c (c : ℕ) :
    Tendsto (fun b : ℕ => (F (b + c) : ℝ) / F b) atTop (𝓝 (GR ^ c)) := by
  induction c with
  | zero =>
    rw [pow_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with b hb
    have : (F b : ℝ) ≠ 0 := by exact_mod_cast (F_pos hb).ne'
    simp [this]
  | succ c ih =>
    have h1 : Tendsto (fun b : ℕ => (F (b + c + 1) : ℝ) / F (b + c)) atTop (𝓝 GR) :=
      tendsto_ratio.comp (tendsto_add_atTop_nat c)
    have h2 := h1.mul ih
    rw [pow_succ']
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with b hb
    have hne : (F (b + c) : ℝ) ≠ 0 := by exact_mod_cast (F_pos (by omega : 0 < b + c)).ne'
    rw [show b + (c + 1) = b + c + 1 by ring]
    field_simp

/-- **Notebook lines 465–471.** "It follows that F_{1+km}/F_{1+k(m−1)} = (F_k + F_{k+2}) − (−1)ᵏ
F_{1+k(m−2)}/F_{1+k(m−1)} … ∴ Lt_{m→∞} F_{1+km}/F_{1+k(m−1)} = F_{k+1}((1+√5)/2) + F_k". In Volume 1's
numbering: `F_{k(m+1)}/F_{km}` tends to `F_k · G + F_{k−1}`, and that number is `Gᵏ`.

This is the formula `Gⁿ = F_n G + F_{n−1}` of Volume 1, §6.10 (5), reached here as a limit.

*Faithfulness: STATEMENT ONLY (the passage is not readable enough to follow). Proved from the previous
result and Volume 1's `GR_pow`.* -/
theorem tendsto_ratio_multiples {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun m : ℕ => (F (k * (m + 1)) : ℝ) / F (k * m)) atTop (𝓝 (F k * GR + F (k - 1))) := by
  rw [← GR_pow hk]
  have hmul : Tendsto (fun m : ℕ => k * m) atTop atTop :=
    tendsto_id.const_mul_atTop' (by omega : 0 < k)
  have h := (tendsto_ratio_c k).comp hmul
  refine h.congr fun m => ?_
  simp only [Function.comp]
  rw [show k * m + k = k * (m + 1) by ring]

/-! ## "Another important result" (lines 483–488) -/

/-- **Notebook line 485.** "F_P = 1 + ᴾ⁻²C₁ + ᴾ⁻³C₂ + … + 1 (Last element = 1, if P is odd …)", and line 487,
"1 + ᴾ⁻²C₁ + 1 = 1 + (P−2) + 1 = P": for odd `P ≥ 5`, the first two terms and the last term of the sum add up
to `P`, so `F_P = P + (ᴾ⁻³C₂ + ᴾ⁻⁴C₃ + …)`, the bracket being the terms in between.

*Faithfulness: FAITHFUL, DETAIL ADDED. Volume 1's `F_eq_sum_choose`, split as the notebook splits it; the
terms beyond the middle are zero.* -/
theorem F_odd_split (h : ℕ) (hh : 2 ≤ h) :
    F (2 * h + 1) = (2 * h + 1) + ∑ j ∈ Finset.Ico 2 h, (2 * h - j).choose j := by
  rw [F_eq_sum_choose]
  simp only [show ∀ j, 2 * h + 1 - 1 - j = 2 * h - j from fun j => by omega]
  -- the terms with j > h are zero
  have hzero : ∑ j ∈ Finset.Ico (h + 1) (2 * h + 1), (2 * h - j).choose j = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have := Finset.mem_Ico.mp hj
      exact Nat.choose_eq_zero_of_lt (by omega)
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (h + 1)) (by omega), hzero,
    add_zero, Finset.sum_Ico_succ_top (Nat.zero_le h),
    Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  -- first term 1, second term P − 2, last term 1
  simp only [Nat.reduceAdd, Nat.sub_zero, Nat.choose_zero_right, Nat.choose_one_right]
  rw [show 2 * h - h = h by omega, Nat.choose_self]
  omega

/-- **Notebook lines 484–488, "Another important result".** "We know, P = F((F_P)² − 1) … ∴ P = F(1 + ᴾ⁻²C₁
+ ᴾ⁻³C₂ + … + 1 ± 1) (∵ P = F(F_P ± 1)). But 1 + ᴾ⁻²C₁ + 1 = … = P ∴ P = F(ᴾ⁻³C₂ + … ± 1)": for a prime
`P ≥ 7`, written `P = 2h + 1`, `P` divides the middle of the sum plus or minus 1.

*Faithfulness: FAITHFUL. The notebook's steps; "we know" is Volume 1's Note to Theorem 2
(`prime_dvd_F_pm_one`), which there rests on Theorem 2 and here on the Corollary above.* -/
theorem another_important_result {h : ℕ} (hh : 3 ≤ h) (hP : (2 * h + 1).Prime) :
    ((2 * h + 1 : ℕ) : ℤ) ∣ (∑ j ∈ Finset.Ico 2 h, ((2 * h - j).choose j : ℤ)) - 1 ∨
      ((2 * h + 1 : ℕ) : ℤ) ∣ (∑ j ∈ Finset.Ico 2 h, ((2 * h - j).choose j : ℤ)) + 1 := by
  have hsplit := F_odd_split h (by omega)
  have hsplit' : (F (2 * h + 1) : ℤ)
      = ((2 * h + 1 : ℕ) : ℤ) + ∑ j ∈ Finset.Ico 2 h, ((2 * h - j).choose j : ℤ) := by
    rw [hsplit]
    push_cast
    ring
  have hFpos : 1 ≤ F (2 * h + 1) := F_pos (by omega)
  rcases prime_dvd_F_pm_one hP (by omega) (by omega) with h1 | h1
  · left
    have h1' : ((2 * h + 1 : ℕ) : ℤ) ∣ (F (2 * h + 1) : ℤ) - 1 := by
      have := Int.natCast_dvd_natCast.mpr h1
      rwa [Nat.cast_sub hFpos, Nat.cast_one] at this
    rw [hsplit'] at h1'
    have := (Int.dvd_add_right (dvd_refl ((2 * h + 1 : ℕ) : ℤ))).mp
      (by rwa [add_sub_assoc] at h1')
    exact this
  · right
    have h1' : ((2 * h + 1 : ℕ) : ℤ) ∣ (F (2 * h + 1) : ℤ) + 1 := by
      have := Int.natCast_dvd_natCast.mpr h1
      rwa [Nat.cast_add, Nat.cast_one] at this
    rw [hsplit'] at h1'
    exact (Int.dvd_add_right (dvd_refl ((2 * h + 1 : ℕ) : ℤ))).mp (by rwa [add_assoc] at h1')

/-- **Notebook line 488.** Without it the statement is false: for `P = 7` the middle of the sum is the single
term `⁴C₂ = 6`, and 7 does not divide 6 (it divides `6 + 1`).

*Faithfulness: CORRECTED (the `± 1` of line 488 has to stay; see `another_important_result`).* -/
theorem line_391_needs_pm_one :
    ∑ j ∈ Finset.Ico 2 3, (2 * 3 - j).choose j = 6 ∧ ¬ (7 ∣ 6) ∧ 7 ∣ 6 + 1 := by
  decide

end Rediscovery.V2.Fibonacci
