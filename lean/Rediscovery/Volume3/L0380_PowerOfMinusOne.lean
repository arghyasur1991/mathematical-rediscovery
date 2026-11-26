import Mathlib
import Rediscovery.Volume3.L0452_ModifiableEntityDefs

/-!
# Volume 3, lines 451–523: "Power of (−1)"

Notebook: `diary/volume_3/advanced_mathematics.md` lines 451–523. Scans: `diary3/page10.jpg` and `page11.jpg`.

The passage introduces the first "modifiable entity": the exponent `E` of a power of `−1`, which may be
changed in any way that leaves `(−1)^E` the same. It lists nine properties "that enable us to simplify E",
defines the "shortest positive value" `⟨E⟩_s`, writes `(−1)^n` with cosine and sine, and extends `⟨E⟩_s` to a
real exponent. In modern terms `⟨E⟩` is the class of `E` modulo 2 and the properties say that the class of a
sum, difference or product is determined by the classes of its terms (and that this fails for a quotient).

The definitions are in `L0452_ModifiableEntityDefs.lean`.

| Notebook | Meaning | Lean |
|---|---|---|
| `⟨E⟩ = ⟨E₁⟩` | `E` and `E₁` give the same power of `−1` | `SamePower E E₁` |
| `⟨⟨E₁⟩ + ⟨E₂⟩⟩` (a bracket inside a bracket) | the inner brackets may be replaced by any of their expressions | hypotheses `SamePower E₁ E₁'`, `SamePower E₂ E₂'`, conclusion about `E₁' + E₂'` |
| `⟨E⟩_s` | the shortest positive value, `0` or `1` | `pmShortest E`; `pmShortestReal E` for real `E` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `(−1)^E` for a real `E` | "a complex no.": the principal value | `(-1 : ℂ) ^ (E : ℂ)` |
-/

namespace Rediscovery.V3.PowerOfMinusOne

open Rediscovery.V3.Modifiable

/-! ## Properties (i)–(ix) of `⟨E⟩` (lines 455–481) -/

/-- **Notebook line 457, property (i).** "⟨E⟩ = ⟨E ± 2n⟩, where n ∈ Z."

*Faithfulness: STATEMENT ONLY. Listed without proof; immediate from the definition.* -/
theorem prop_i (E n : ℤ) : SamePower E (E + 2 * n) ∧ SamePower E (E - 2 * n) := by
  unfold SamePower SameBracket
  constructor
  · exact ⟨-n, by push_cast; ring⟩
  · exact ⟨n, by push_cast; ring⟩

/-- **Notebook line 459, property (ii).** On the page (`page10.jpg`): "ii) ⟨E⟩ =
⟨(2n+1)E⟩, where n ∈ Z = ⟨(E/(2n+1))⟩, if 2n+1 = F(E)": multiplying `E` by an odd number, or dividing it by
an odd factor, does not change `⟨E⟩`. The
derivation of lines 29–30 uses it ("∵ q is odd").

*Faithfulness: STATEMENT ONLY (no reason is given on the page).* -/
theorem prop_ii (E n m : ℤ) (h : (2 * m + 1) ∣ E) :
    SamePower E ((2 * n + 1) * E) ∧ SamePower E (E / (2 * m + 1)) ∧
      SamePower E ((2 * n + 1) * (E / (2 * m + 1))) := by
  obtain ⟨c, rfl⟩ := h
  have hne : (2 * m + 1 : ℤ) ≠ 0 := by omega
  rw [Int.mul_ediv_cancel_left c hne]
  unfold SamePower SameBracket
  refine ⟨⟨-(n * ((2 * m + 1) * c)), by push_cast; ring⟩, ⟨m * c, by push_cast; ring⟩,
    ⟨m * c - n * c, by push_cast; ring⟩⟩

/-- **Notebook line 462, property (iii).** "⟨E₁ ± E₂ ± … ± E_n⟩ = ⟨⟨E₁⟩ ± ⟨E₂⟩ ± … ⟨E_n⟩⟩": in a sum, each term
may be modified separately. Two terms.

*Faithfulness: STATEMENT ONLY (listed without proof).* -/
theorem prop_iii {E₁ E₁' E₂ E₂' : ℤ} (h₁ : SamePower E₁ E₁') (h₂ : SamePower E₂ E₂') :
    SamePower (E₁ + E₂) (E₁' + E₂') ∧ SamePower (E₁ - E₂) (E₁' - E₂') := by
  unfold SamePower SameBracket at *
  constructor
  · have : E₁ + E₂ - (E₁' + E₂') = (E₁ - E₁') + (E₂ - E₂') := by ring
    rw [this]
    exact dvd_add h₁ h₂
  · have : E₁ - E₂ - (E₁' - E₂') = (E₁ - E₁') - (E₂ - E₂') := by ring
    rw [this]
    exact dvd_sub h₁ h₂

/-- Property (iii) for any finite number of terms. -/
theorem prop_iii_sum {ι : Type*} (s : Finset ι) (E E' : ι → ℤ) (h : ∀ i ∈ s, SamePower (E i) (E' i)) :
    SamePower (∑ i ∈ s, E i) (∑ i ∈ s, E' i) := by
  unfold SamePower SameBracket at *
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum h

/-- **Notebook lines 464–465, property (iv).** "⟨E₁ + E₂⟩ = ⟨E₁ − E₂⟩ = ⟨⟨E₁⟩ − ⟨E₂⟩⟩ (∵ ⟨E₁ + E₂⟩ =
⟨E₁ + E₂ − 2E₂⟩ = ⟨E₁ − E₂⟩)": a sign inside the bracket does not matter.

*Faithfulness: FAITHFUL. The notebook's one-line reason, `E₁ + E₂ − 2E₂ = E₁ − E₂`, with property (i).* -/
theorem prop_iv (E₁ E₂ : ℤ) : SamePower (E₁ + E₂) (E₁ - E₂) := by
  -- ⟨E₁ + E₂⟩ = ⟨E₁ + E₂ − 2E₂⟩ by property (i)
  have h := (prop_i (E₁ + E₂) E₂).2
  -- and E₁ + E₂ − 2E₂ = E₁ − E₂
  rw [show E₁ + E₂ - 2 * E₂ = E₁ - E₂ by ring] at h
  exact h

/-- **Notebook line 467, property (v).** "⟨E₁/E₂⟩ ≠ ⟨E₁⟩/⟨E₂⟩, if E₂ = F(E₁)": a quotient may **not** be
modified term by term. Here `4/2` and `2/2`: numerators `4` and `2` are the same entity, the denominators
are equal, but the quotients `2` and `1` are not the same entity.

*Faithfulness: STATEMENT ONLY (the notebook gives no example).* -/
theorem prop_v : ∃ E₁ E₁' E₂ E₂' : ℤ, E₂ ∣ E₁ ∧ E₂' ∣ E₁' ∧ SamePower E₁ E₁' ∧ SamePower E₂ E₂' ∧
    ¬ SamePower (E₁ / E₂) (E₁' / E₂') := by
  refine ⟨4, 2, 2, 2, by norm_num, by norm_num, ?_, ?_, ?_⟩ <;>
    · unfold SamePower SameBracket
      norm_num

/-- **Notebook line 469, property (vi).** "⟨E₁E₂⟩ = ⟨⟨E₁⟩⟨E₂⟩⟩."

*Faithfulness: STATEMENT ONLY (listed without proof).* -/
theorem prop_vi {E₁ E₁' E₂ E₂' : ℤ} (h₁ : SamePower E₁ E₁') (h₂ : SamePower E₂ E₂') :
    SamePower (E₁ * E₂) (E₁' * E₂') := by
  unfold SamePower SameBracket at *
  have : E₁ * E₂ - E₁' * E₂' = (E₁ - E₁') * E₂ + E₁' * (E₂ - E₂') := by ring
  rw [this]
  exact dvd_add (Dvd.dvd.mul_right h₁ _) (Dvd.dvd.mul_left h₂ _)

/-- **Notebook line 471, property (vii).** "⟨E₁⟩ = ⟨−E₁⟩."

*Faithfulness: STATEMENT ONLY (listed without proof).* -/
theorem prop_vii (E : ℤ) : SamePower E (-E) := by
  unfold SamePower SameBracket
  exact ⟨E, by push_cast; ring⟩

/-- **Notebook lines 473–474, property (viii).** "⟨E₁E₂/E₃⟩ = ⟨⟨E₁/E₃⟩⟨E₂⟩⟩ if E₃ = F(E₁)": when the division
comes out exactly, the quotient `E₁/E₃` may be treated as one term.

*Faithfulness: STATEMENT ONLY (listed without proof); proved from property (vi).* -/
theorem prop_viii {E₁ E₂ E₃ A B : ℤ} (h : E₃ ∣ E₁) (hA : SamePower (E₁ / E₃) A) (hB : SamePower E₂ B) :
    SamePower (E₁ * E₂ / E₃) (A * B) := by
  have : E₁ * E₂ / E₃ = E₁ / E₃ * E₂ := by
    rw [mul_comm E₁ E₂, Int.mul_ediv_assoc _ h, mul_comm]
  rw [this]
  exact prop_vi hA hB

/-- **Notebook lines 478–481, property (ix).** "If ⟨E₁⟩ = ⟨E₂⟩ then E₂ ± E₁ is even and, if ⟨E₁⟩ ≠ ⟨E₂⟩, then
E₂ ± E₁ is odd."

*Faithfulness: STATEMENT ONLY (listed without proof).* -/
theorem prop_ix (E₁ E₂ : ℤ) :
    (SamePower E₁ E₂ → Even (E₂ + E₁) ∧ Even (E₂ - E₁)) ∧
      (¬ SamePower E₁ E₂ → Odd (E₂ + E₁) ∧ Odd (E₂ - E₁)) := by
  unfold SamePower SameBracket
  constructor
  · rintro ⟨c, hc⟩
    push_cast at hc
    exact ⟨⟨E₁ - c, by omega⟩, ⟨-c, by omega⟩⟩
  · intro h
    have hodd : ¬ (2 : ℤ) ∣ E₁ - E₂ := by exact_mod_cast h
    rw [Int.two_dvd_ne_zero] at hodd
    exact ⟨Int.odd_iff.mpr (by omega), Int.odd_iff.mpr (by omega)⟩

/-! ## The shortest positive value `⟨E⟩_s` (lines 483–490) -/

/-- **Notebook lines 483–486.** "It is obvious that ⟨E⟩_s can have one of the two values — 0 or 1. If E is
even, ⟨E⟩_s = 0; is odd, ⟨E⟩_s = 1. Thus an expression is even or odd can be expressed as ⟨E⟩_s = 0 or 1."

*Faithfulness: FAITHFUL ("obvious" in the notebook; it is the remainder on division by 2).* -/
theorem pmShortest_values (E : ℤ) :
    (pmShortest E = 0 ∨ pmShortest E = 1) ∧ (pmShortest E = 0 ↔ Even E) ∧ (pmShortest E = 1 ↔ Odd E) := by
  unfold pmShortest shortest
  refine ⟨by push_cast; omega, ?_, ?_⟩
  · rw [Int.even_iff]; push_cast; rfl
  · rw [Int.odd_iff]; push_cast; rfl

/-- **Notebook lines 487–488.** "Its properties are same as of ⟨E⟩ just that ⟨E₁/E₂⟩_s = ⟨E₁⟩_s / ⟨E₂⟩_s, if
⟨E₂⟩_s ≠ 0, i.e. E₂ is odd" (the division coming out exactly, as in property (v)).

*Faithfulness: STATEMENT ONLY (no proof in the notebook).* -/
theorem pmShortest_div {E₁ E₂ : ℤ} (h : E₂ ∣ E₁) (hodd : pmShortest E₂ ≠ 0) :
    pmShortest (E₁ / E₂) = pmShortest E₁ / pmShortest E₂ := by
  have h2 : pmShortest E₂ = 1 := by
    rcases (pmShortest_values E₂).1 with h0 | h1
    · exact absurd h0 hodd
    · exact h1
  have hE2 : E₂ % 2 = 1 := by
    have := h2
    unfold pmShortest shortest at this
    exact_mod_cast this
  rw [h2, Int.ediv_one]
  obtain ⟨c, rfl⟩ := h
  have hne : E₂ ≠ 0 := by rintro rfl; simp at hE2
  rw [Int.mul_ediv_cancel_left c hne]
  unfold pmShortest shortest
  push_cast
  rw [Int.mul_emod, hE2, one_mul, Int.emod_emod_of_dvd _ (dvd_refl _)]

/-! ## `(−1)^n` in terms of cosine and sine (lines 492–507) -/

/-- **Notebook lines 494–496.** "(−1)^n = i^{2n} = (cos π/2 + i sin π/2)^{2n} = cos nπ + i sin nπ … (i)."

*Faithfulness: FAITHFUL. The notebook's three steps: `i² = −1`, `i = cos π/2 + i sin π/2`, De Moivre.* -/
theorem neg_one_pow_eq_cos_add_sin (n : ℕ) :
    (-1 : ℂ) ^ n = Complex.I ^ (2 * n) ∧
      Complex.I ^ (2 * n) = (Complex.cos (Real.pi / 2) + Complex.sin (Real.pi / 2) * Complex.I) ^ (2 * n) ∧
      (Complex.cos (Real.pi / 2) + Complex.sin (Real.pi / 2) * Complex.I) ^ (2 * n)
        = Complex.cos (n * Real.pi) + Complex.sin (n * Real.pi) * Complex.I := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_mul, Complex.I_sq]
  · rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    simp
  · rw [Complex.cos_add_sin_mul_I_pow]
    have h : ((2 * n : ℕ) : ℂ) * ((Real.pi : ℂ) / 2) = (n : ℂ) * (Real.pi : ℂ) := by
      push_cast
      ring
    rw [h]

/-- **Notebook line 497.** "If n ∈ Z, sin nπ = 0 ∴ (−1)^n = cos nπ."

*Faithfulness: FAITHFUL (the library has both facts).* -/
theorem neg_one_zpow_eq_cos (n : ℤ) : Real.sin (n * Real.pi) = 0 ∧ (-1 : ℝ) ^ n = Real.cos (n * Real.pi) :=
  ⟨Real.sin_int_mul_pi n, (Real.cos_int_mul_pi n).symm⟩

/-- **Notebook lines 502–505.** "(−1)^{n₁+n₂} = cos (n₁+n₂)π ⇒ (−1)^{n₁} · (−1)^{n₂} = cos n₁π cos n₂π."

*Faithfulness: FAITHFUL.* -/
theorem cos_add_int (n₁ n₂ : ℤ) :
    Real.cos ((n₁ + n₂ : ℤ) * Real.pi) = Real.cos (n₁ * Real.pi) * Real.cos (n₂ * Real.pi) := by
  rw [Real.cos_int_mul_pi, Real.cos_int_mul_pi, Real.cos_int_mul_pi, zpow_add₀ (by norm_num)]

/-- **Notebook lines 506–507.** "For finite no. of expressions E₁, E₂, …, E_n we've (−1)^{E₁+E₂+…+E_n} =
(cos E₁π)(cos E₂π)…(cos E_nπ)."

*Faithfulness: FAITHFUL, DETAIL ADDED (the step from two expressions to any finite number is an
induction).* -/
theorem neg_one_zpow_sum {ι : Type*} (s : Finset ι) (E : ι → ℤ) :
    (-1 : ℝ) ^ (∑ i ∈ s, E i) = ∏ i ∈ s, Real.cos (E i * Real.pi) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ (by norm_num), ih, Real.cos_int_mul_pi]

/-! ## A real exponent (lines 509–523) -/

/-- The principal value of `(−1)^E` for a real `E`: `cos Eπ + i sin Eπ`. This is what the notebook means by
"(−1)^E is a complex no." -/
theorem neg_one_cpow (E : ℝ) :
    (-1 : ℂ) ^ (E : ℂ) = Complex.cos (E * Real.pi) + Complex.sin (E * Real.pi) * Complex.I := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one, ← Complex.exp_mul_I]
  congr 1
  ring

/-- **Notebook lines 516–517.** "Since (−1)^E = (−1)^s ⇒ (−1)^s = cos sπ + i sin sπ", where `s = ⟨E⟩_s`.

*Faithfulness: FAITHFUL, DETAIL ADDED (`E − s` is an even whole number, and `cos`, `sin` have period 2π).* -/
theorem neg_one_cpow_eq_shortest (E : ℝ) :
    (-1 : ℂ) ^ (E : ℂ) = (-1 : ℂ) ^ ((pmShortestReal E : ℝ) : ℂ) := by
  obtain ⟨n, hn⟩ := sameEntity_pmShortestReal E
  have hE : E = pmShortestReal E + n * 2 := by
    rw [zsmul_eq_mul] at hn
    linarith
  rw [neg_one_cpow, neg_one_cpow]
  conv_lhs => rw [hE]
  have h1 : (((pmShortestReal E + n * 2 : ℝ) : ℂ) * Real.pi)
      = (pmShortestReal E : ℂ) * Real.pi + n * (2 * Real.pi) := by
    push_cast
    ring
  rw [h1, Complex.cos_add_int_mul_two_pi, Complex.sin_add_int_mul_two_pi]

/-- **Notebook lines 511–514 and 518–520.** "⟨E⟩_s ∈ (−1, 1]. If I is odd, ⟨E⟩_s ∈ (−1, 0) ∪ {1}; I is even,
⟨E⟩_s ∈ [0, 1) … s is related to d as s = d, if I is even; = d − 1, if I is odd", where `E = I + d` with `I`
the integral part and `d` the decimal part.

For odd `I` the formula `s = d − 1` needs `d ≠ 0` (the notebook is speaking of an `E` that "has a decimal
part"); when `d = 0`, `s = 1`, which is the `{1}` of the notebook's interval.

*Faithfulness: FAITHFUL, DETAIL ADDED (the case `d = 0`, `I` odd, is separated).* -/
theorem pmShortestReal_formula (E : ℝ) :
    (Even ⌊E⌋ → pmShortestReal E = Int.fract E) ∧
      (Odd ⌊E⌋ → Int.fract E ≠ 0 → pmShortestReal E = Int.fract E - 1) ∧
      (Odd ⌊E⌋ → Int.fract E = 0 → pmShortestReal E = 1) := by
  have hfl : E = ⌊E⌋ + Int.fract E := (Int.floor_add_fract E).symm
  have h0 := Int.fract_nonneg E
  have h1 := Int.fract_lt_one E
  unfold pmShortestReal
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    rw [toIocMod_eq_iff]
    refine ⟨⟨by linarith, by linarith⟩, c, ?_⟩
    rw [zsmul_eq_mul]
    conv_lhs => rw [hfl, hc]
    push_cast
    ring
  · rintro ⟨c, hc⟩ hne
    rw [toIocMod_eq_iff]
    have hpos : 0 < Int.fract E := lt_of_le_of_ne h0 (Ne.symm hne)
    refine ⟨⟨by linarith, by linarith⟩, c + 1, ?_⟩
    rw [zsmul_eq_mul]
    conv_lhs => rw [hfl, hc]
    push_cast
    ring
  · rintro ⟨c, hc⟩ hz
    rw [toIocMod_eq_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, c, ?_⟩
    rw [zsmul_eq_mul]
    conv_lhs => rw [hfl, hc, hz]
    push_cast
    ring

/-- **Notebook lines 513–514.** The two intervals: "If I is odd, ⟨E⟩_s ∈ (−1, 0) ∪ {1}; I is even,
⟨E⟩_s ∈ [0, 1)."

*Faithfulness: FAITHFUL (from the formula above).* -/
theorem pmShortestReal_intervals (E : ℝ) :
    (Even ⌊E⌋ → pmShortestReal E ∈ Set.Ico (0 : ℝ) 1) ∧
      (Odd ⌊E⌋ → pmShortestReal E ∈ Set.Ioo (-1 : ℝ) 0 ∪ {1}) := by
  obtain ⟨he, ho, ho'⟩ := pmShortestReal_formula E
  have h0 := Int.fract_nonneg E
  have h1 := Int.fract_lt_one E
  constructor
  · intro h
    rw [he h]
    exact ⟨h0, h1⟩
  · intro h
    by_cases hz : Int.fract E = 0
    · right
      rw [ho' h hz]
      rfl
    · left
      rw [ho h hz]
      have hpos : 0 < Int.fract E := lt_of_le_of_ne h0 (Ne.symm hz)
      exact ⟨by linarith, by linarith⟩

/-- **Notebook lines 521–523.** "In terms of d and I, (−1)^E = (−1)^I (−1)^d = cos Iπ (cos dπ + i sin dπ)."

*Faithfulness: FAITHFUL, DETAIL ADDED (the addition formulas, with `sin Iπ = 0`).* -/
theorem neg_one_cpow_floor_fract (E : ℝ) :
    (-1 : ℂ) ^ (E : ℂ) = (Real.cos (⌊E⌋ * Real.pi) : ℂ)
      * (Complex.cos (((Int.fract E : ℝ) : ℂ) * Real.pi)
        + Complex.sin (((Int.fract E : ℝ) : ℂ) * Real.pi) * Complex.I) := by
  rw [neg_one_cpow]
  have hfl : (E : ℂ) * Real.pi = (⌊E⌋ : ℂ) * Real.pi + ((Int.fract E : ℝ) : ℂ) * Real.pi := by
    have : E = ⌊E⌋ + Int.fract E := (Int.floor_add_fract E).symm
    conv_lhs => rw [this]
    push_cast
    ring
  have hs : Complex.sin ((⌊E⌋ : ℂ) * Real.pi) = 0 := Complex.sin_int_mul_pi _
  rw [hfl, Complex.cos_add, Complex.sin_add, hs]
  push_cast
  ring

end Rediscovery.V3.PowerOfMinusOne
