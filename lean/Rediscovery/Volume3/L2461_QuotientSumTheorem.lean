import Mathlib
import Rediscovery.Volume3.L2297_Frequencies

/-!
# Volume 3, lines 2753–2861 and the left-hand page of `page65.jpg`: "A very important theorem" on sums of quotients; the mutual remainder series

Notebook: `diary/volume_3/advanced_mathematics.md` lines 2753–2861.

## What the passage does

**"A very important theorem"** (page 62: "If a, b ∈ N such that a < b"):

  `Σ_{i=1}^{k} ᵃⁱQ_b = kn − Σ_{i=1}^{n} ᵇⁱQ_a` … (i),  "where `n = ᵃᵏQ_b ⊕ 1`, `0 < k < b`"

(`⊕ 1` means "plus 0 or 1"; later the notebook finds `n = ᵃ⁽ᵏ⁺¹⁾Q_b`). In modern terms: the number of
lattice points in the `k × n` rectangle is the number below the line `ay = bx` plus the number above it. For
`a = q`, `b = P` odd primes, `k = (P−1)/2`, `n = (q−1)/2` it is the lemma on which Eisenstein's proof (1844)
of the law of quadratic reciprocity rests; the notebook has it for every `k`, by a proof of its own, through
the frequency distribution of the quotients (`L2297_Frequencies.lean`) and a summation by parts.

What is machine-checked:

* the theorem, for **every** `n` with `ᵃᵏQ_b ≤ n` and `bn < a(k+1)` (`very_important_theorem`); by computer
  these are exactly the `n` for which (i) holds. It needs `a` and `b` to have no common factor, which the
  page does not say (it is understood from the pages before, where `b` is a prime): without it (i) is false
  (`needs_coprime`).
* `n = ᵃᵏQ_b` always qualifies (`with_floor`); the notebook's `n = ᵃ⁽ᵏ⁺¹⁾Q_b` qualifies for `k < b − 1`
  (`notebook_form`) and **fails at `k = b − 1`**, which the statement "0 < k < b" includes (`fails_at_top`).
* the Corollary on sums of remainders, and "To find n in terms of k".
* the **mutual remainder series** (Euclid's algorithm written as a series) and the equations (i), (ii), …
  that reduce the sum for `(R₂, R₁)` to the sum for `(R₃, R₂)`, and so on (`chain_step`).

As stated, for any `k₁`, it is **false** (`formula_1_fails`). For `k₁ = (b−1)/2`, the case the notebook uses,
it was true in every case tried by computer (odd `b < 400`), but the page's derivation is then not valid as it
stands: see `two_errors_cancel`.

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `ᵃR_b`, `ᵃQ_b` | remainder and quotient of `a` on division by `b` | `a % b`, `a / b` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `f_m` | frequency of the quotient `m` among `ᵃⁱQ_b`, `1 ≤ i ≤ b − 1` | `freq a b m` (`L2297_Frequencies`) |
| `⟨(a,b)R⟩`: `R₁ = b`, `R₂ = a`, `R_{m+1} = ^{R_{m−1}}R_{R_m}` | the mutual remainder series | `R a b m` |
| `⟨(a,b)Q⟩`: `Q₁ = b`, `Q₂ = a`, `Q_{m+1} = ^{R_{m−1}}Q_{R_m}` | the mutual quotient series | `Qs a b m` |
| `k_m = ^{R_m(k_{m−1}+1)}Q_{R_{m−1}}` | | `kser a b k₁ m` |
| `S_m = Σ_{i=1}^{k_m} ^{R_{m+1} i}Q_{R_m}` | | `Sser a b k₁ m` |
| `⟨E⟩` | `E` up to even numbers | `E % 2` |
-/

namespace Rediscovery.V3.QuotSum2461

open Finset
open Rediscovery.V3.Freq2297

/-- `2(1 + 2 + … + k) = k(k+1)`. -/
theorem two_mul_sum_Icc (k : ℕ) : 2 * ∑ i ∈ Icc 1 k, i = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), mul_add, ih]
    ring

/-! ## The theorem (lines 2753–2787; pages 62, 63) -/

section theorem_

variable {a b : ℕ}

/-- **Notebook lines 2768–2771 (page 62).** "Now, ᵇⁿQ_a = f₀ + f₁ + … + f_{n−1} ∴ … Thus S = 0·f₀ + 1·f₁ + … +
(n−1) f_{n−1} + …, as ᵃⁱQ_b = a occurs f_a times": the quotients of the first `ᵇⁿQ_a` multiples of `a`, added
up by their values.

*Faithfulness: FAITHFUL, DETAIL ADDED.* -/
theorem sum_blocks (ha : 2 ≤ a) (hcop : Nat.Coprime a b) {n : ℕ} (hn : n < a) :
    ∑ i ∈ Icc 1 (b * n / a), a * i / b = ∑ j ∈ range n, j * freq a b j := by
  have hmaps : ∀ i ∈ Icc 1 (b * n / a), a * i / b ∈ range n := by
    intro i hi
    rw [← quot_lt_set ha hcop hn] at hi
    exact mem_range.mpr (mem_filter.mp hi).2
  rw [← sum_fiberwise_of_maps_to hmaps (fun i => a * i / b)]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_congr rfl fun i hi => (mem_filter.mp hi).2, sum_const, smul_eq_mul,
    fiber_card ha hcop hn (mem_range.mp hj), mul_comm]

/-- **Notebook lines 2767–2771 (page 62).** "Let k = ᵇⁿQ_a + m … + nm, as … ᵃⁱQ_b = n occurs m times": the
multiples after the first `ᵇⁿQ_a`, up to the `k`-th, all have quotient `n`.

*Faithfulness: FAITHFUL, DETAIL ADDED.* -/
theorem sum_tail {k n : ℕ} (ha0 : 0 < a) (hk2 : a * k < b * (n + 1)) :
    ∑ i ∈ Ioc (b * n / a) k, a * i / b = n * (k - b * n / a) := by
  have hterm : ∀ i ∈ Ioc (b * n / a) k, a * i / b = n := by
    intro i hi
    rw [mem_Ioc] at hi
    have h1 : b * n < a * (b * n / a + 1) := Nat.lt_mul_div_succ (b * n) ha0
    have h2 := Nat.mul_le_mul_left a (by omega : b * n / a + 1 ≤ i)
    have h3 := Nat.mul_le_mul_left a hi.2
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm n b]
      omega
    · rw [mul_comm (n + 1) b]
      omega
  rw [sum_congr rfl hterm, sum_const, Nat.card_Ioc, smul_eq_mul, mul_comm]

/-- **Notebook lines 2773–2782 (pages 62, 63).** "Now f_m = ᵇ⁽ᵐ⁺¹⁾Q_a − ᵇᵐQ_a ∴ S = 1(²ᵇQ_a − ᵇQ_a) + 2(³ᵇQ_a −
²ᵇQ_a) + … + (n−1)(ⁿᵇQ_a − ᵇ⁽ⁿ⁻¹⁾Q_a) + nm = (n−1)·ⁿᵇQ_a + nm − Σ_{i=0}^{n−1} ᵇⁱQ_a = n(ⁿᵇQ_a + m) − Σ_{i=0}^{n}
ᵇⁱQ_a": the summation by parts.

*Faithfulness: FAITHFUL, DETAIL ADDED ("…" made an induction on `n`).* -/
theorem summation_by_parts (ha : 2 ≤ a) (hcop : Nat.Coprime a b) :
    ∀ n, n < a → ∑ j ∈ range n, j * freq a b j + ∑ j ∈ Icc 1 n, b * j / a = n * (b * n / a) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have ihn := ih (by omega)
    have hf := freq_eq_sub ha hcop hn
    have hmono : b * n / a ≤ b * (n + 1) / a :=
      Nat.div_le_div_right (Nat.mul_le_mul_left b (Nat.le_succ n))
    rw [sum_range_succ, sum_Icc_succ_top (by omega), hf]
    generalize b * (n + 1) / a = B' at *
    generalize b * n / a = B at *
    have e1 : n * (B' - B) = n * B' - n * B := Nat.mul_sub n B' B
    have e2 : n * B ≤ n * B' := Nat.mul_le_mul_left n hmono
    have e3 : (n + 1) * B' = n * B' + B' := by ring
    omega

/-- **Notebook lines 2753–2755 and 2761–2787, "A very important theorem".** "If a, b ∈ N such that a < b,
Σ_{i=0}^{k} ᵃⁱQ_b = kn − Σ_{i=0}^{n} ᵇⁱQ_a …(i) where n = ᵃᵏQ_b ⊕ 1, 0 < k < b. Proof: … ∴ ᵇⁿQ_a ≤ k <
ᵇ⁽ⁿ⁺¹⁾Q_a. Let k = ᵇⁿQ_a + m … = nk − Σ_{i=0}^{n} ᵇⁱQ_a. Hence proved."

Written without subtraction: `Σ_{i=1}^{k} ᵃⁱQ_b + Σ_{i=1}^{n} ᵇⁱQ_a = kn`, for every `n` with `ᵃᵏQ_b ≤ n` and
`bn < a(k+1)`.

Classical: the lattice-point lemma of Eisenstein's proof of quadratic reciprocity (1844; Gauss's third
proof, 1808, has the same count), which is the case `k = (b−1)/2`, `n = (a−1)/2`. For general `k` it is a
standard exercise on the floor function; the notebook's proof, by counting how often each quotient occurs
and summing by parts, is its own.

*Faithfulness: CORRECTED. Two things are added to the statement on the page. (1) `a` and `b` must have no
common factor; the page says only "a, b ∈ N such that a < b" (in the pages before, `b` is a prime), and
without it (i) is false: `needs_coprime`. (2) The condition on `n` is made exact: the page has
"n = ᵃᵏQ_b ⊕ 1, 0 < k < b" and later `n = ᵃ⁽ᵏ⁺¹⁾Q_b`, which fails for `k = b − 1` (`fails_at_top`). The proof
is the page's: `sum_blocks`, `sum_tail`, `summation_by_parts`. `a < b` is not needed.* -/
theorem very_important_theorem {k n : ℕ} (ha0 : 0 < a) (hcop : Nat.Coprime a b) (hk : k < b)
    (hn1 : a * k / b ≤ n) (hn2 : b * n < a * (k + 1)) :
    ∑ i ∈ Icc 1 k, a * i / b + ∑ i ∈ Icc 1 n, b * i / a = k * n := by
  have hb0 : 0 < b := by omega
  -- n < a
  have hna : n < a := by
    have h1 : a * (k + 1) ≤ a * b := Nat.mul_le_mul_left a hk
    have h2 : b * n < b * a := by rw [mul_comm b a]; omega
    exact Nat.lt_of_mul_lt_mul_left h2
  rcases Nat.lt_or_ge a 2 with ha1 | ha
  · -- a = 1: then n = 0 and every quotient is 0
    have hn0 : n = 0 := by omega
    subst hn0
    have hz : ∀ i ∈ Icc 1 k, a * i / b = 0 := by
      intro i hi
      rw [mem_Icc] at hi
      have ha1' : a = 1 := by omega
      rw [ha1', one_mul]
      exact Nat.div_eq_of_lt (by omega)
    rw [sum_congr rfl hz]
    simp
  -- ᵇⁿQ_a ≤ k and ak < b(n+1): "ᵇⁿQ_a ≤ k < ᵇ⁽ⁿ⁺¹⁾Q_a"
  have hBk : b * n / a ≤ k := by
    have h1 : b * n / a < k + 1 := by
      rw [Nat.div_lt_iff_lt_mul ha0, mul_comm (k + 1) a]
      exact hn2
    omega
  have hk2 : a * k < b * (n + 1) := by
    have h1 : a * k / b < n + 1 := by omega
    rw [Nat.div_lt_iff_lt_mul hb0] at h1
    rw [mul_comm b (n + 1)]
    exact h1
  -- split the sum at ᵇⁿQ_a: "Let k = ᵇⁿQ_a + m"
  have hsplit : ∑ i ∈ Icc 1 k, a * i / b
      = ∑ i ∈ Icc 1 (b * n / a), a * i / b + ∑ i ∈ Ioc (b * n / a) k, a * i / b := by
    have h := sum_Ioc_consecutive (fun i => a * i / b) (Nat.zero_le (b * n / a)) hBk
    have e0 : ∀ c : ℕ, Icc 1 c = Ioc 0 c := fun c => by
      ext i
      simp only [mem_Icc, mem_Ioc]
      omega
    rw [e0, e0]
    exact h.symm
  have hparts := summation_by_parts ha hcop n hna
  rw [hsplit, sum_blocks ha hcop hna, sum_tail ha0 hk2]
  generalize b * n / a = B at *
  have e1 : n * (k - B) = n * k - n * B := Nat.mul_sub n k B
  have e2 : n * B ≤ n * k := Nat.mul_le_mul_left n hBk
  have e3 : k * n = n * k := mul_comm k n
  omega

/-- The theorem in the page's form, with a subtraction. -/
theorem very_important_theorem' {k n : ℕ} (ha0 : 0 < a) (hcop : Nat.Coprime a b) (hk : k < b)
    (hn1 : a * k / b ≤ n) (hn2 : b * n < a * (k + 1)) :
    ∑ i ∈ Icc 1 k, a * i / b = k * n - ∑ i ∈ Icc 1 n, b * i / a := by
  have h := very_important_theorem ha0 hcop hk hn1 hn2
  omega

/-- The theorem with `n = ᵃᵏQ_b`: valid for every `k < b`. This is the form in the textbooks. -/
theorem with_floor {k : ℕ} (ha0 : 0 < a) (hcop : Nat.Coprime a b) (hk : k < b) :
    ∑ i ∈ Icc 1 k, a * i / b + ∑ i ∈ Icc 1 (a * k / b), b * i / a = k * (a * k / b) := by
  refine very_important_theorem ha0 hcop hk le_rfl ?_
  have h1 : b * (a * k / b) ≤ a * k := Nat.mul_div_le (a * k) b
  have h2 : a * (k + 1) = a * k + a := by ring
  omega

/-- **Notebook lines 2806–2825, the result "n = ᵃ⁽ᵏ⁺¹⁾Q_b" put into the theorem.** Valid for `k < b − 1`.

*Faithfulness: CORRECTED (the page has `0 < k < b`; see `fails_at_top`).* -/
theorem notebook_form {k : ℕ} (ha0 : 0 < a) (hcop : Nat.Coprime a b) (hk : k + 1 < b) :
    ∑ i ∈ Icc 1 k, a * i / b + ∑ i ∈ Icc 1 (a * (k + 1) / b), b * i / a
      = k * (a * (k + 1) / b) := by
  have hb0 : 0 < b := by omega
  refine very_important_theorem ha0 hcop (by omega)
    (Nat.div_le_div_right (Nat.mul_le_mul_left a (Nat.le_succ k))) ?_
  -- b·⌊a(k+1)/b⌋ < a(k+1), because b is not a factor of a(k+1)
  have h1 : b * (a * (k + 1) / b) ≤ a * (k + 1) := Nat.mul_div_le _ b
  rcases Nat.lt_or_ge (b * (a * (k + 1) / b)) (a * (k + 1)) with h | h
  · exact h
  · exfalso
    have h2 : b ∣ a * (k + 1) := ⟨a * (k + 1) / b, by omega⟩
    have h3 : b ∣ k + 1 := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm h2
    exact absurd (Nat.le_of_dvd (by omega) h3) (by omega)

/-- **Notebook line 2755 and lines 2787–2788 (page 63).** "n = ᵃᵏQ_b ⊕ 1 ∴ ᵃᵏQ_b ≤ n ≤ ᵃᵏQ_b + 1": for
`a ≤ b`, the number `ᵃ⁽ᵏ⁺¹⁾Q_b` is `ᵃᵏQ_b` or `ᵃᵏQ_b + 1`. -/
theorem n_between (k : ℕ) (hb0 : 0 < b) (hab : a ≤ b) :
    a * k / b ≤ a * (k + 1) / b ∧ a * (k + 1) / b ≤ a * k / b + 1 := by
  constructor
  · exact Nat.div_le_div_right (Nat.mul_le_mul_left a (Nat.le_succ k))
  · have h1 : a * (k + 1) ≤ a * k + b := by
      have : a * (k + 1) = a * k + a := by ring
      omega
    calc a * (k + 1) / b ≤ (a * k + b) / b := Nat.div_le_div_right h1
      _ = a * k / b + 1 := Nat.add_div_right _ hb0

/-- **(i) is false when `a` and `b` have a common factor.** `a = 2`, `b = 4`, `k = 2`: both `ᵃᵏQ_b` and
`ᵃ⁽ᵏ⁺¹⁾Q_b` are 1; the left side is `(0 + 1) + 2 = 3`, the right side `2·1 = 2`. -/
theorem needs_coprime :
    2 * 2 / 4 = 1 ∧ 2 * (2 + 1) / 4 = 1 ∧
      ∑ i ∈ Icc 1 2, 2 * i / 4 + ∑ i ∈ Icc 1 1, 4 * i / 2 = 3 ∧ 2 * 1 = 2 := by
  decide

/-- **(i) with `n = ᵃ⁽ᵏ⁺¹⁾Q_b` is false at `k = b − 1`**, which "0 < k < b" allows. `a = 2`, `b = 3`, `k = 2`:
`n = 2`, the left side is `(0 + 1) + (1 + 3) = 5`, the right side `2·2 = 4`. With `n = ᵃᵏQ_b = 1` it holds:
`(0 + 1) + 1 = 2·1`. -/
theorem fails_at_top :
    2 * (2 + 1) / 3 = 2 ∧ ∑ i ∈ Icc 1 2, 2 * i / 3 + ∑ i ∈ Icc 1 2, 3 * i / 2 = 5 ∧
      2 * 2 / 3 = 1 ∧ ∑ i ∈ Icc 1 2, 2 * i / 3 + ∑ i ∈ Icc 1 1, 3 * i / 2 = 2 * 1 := by
  decide

/-- **"n = ᵃᵏQ_b ⊕ 1" is not enough.** The page passes from `ᵃᵏQ_b ≤ n ≤ ᵃᵏQ_b + 1` to "or ᵇⁿQ_a ≤ k < ᵇ⁽ⁿ⁺¹⁾Q_a.
This is the original condition" (lines 2788–2795). That does not follow: with `a = 1`, `b = 3`, `k = 1` the
value `n = ᵃᵏQ_b + 1 = 1` does not satisfy the condition (`ᵇⁿQ_a = 3 > k`), and (i) is false for it
(`0 + 3 ≠ 1·1`). The condition picks out one value, `n = ᵃ⁽ᵏ⁺¹⁾Q_b` (`original_condition_iff`). -/
theorem plus_one_not_always :
    1 * 1 / 3 = 0 ∧ ¬ (3 * 1 / 1 ≤ 1) ∧
      ∑ i ∈ Icc 1 1, 1 * i / 3 + ∑ i ∈ Icc 1 1, 3 * i / 1 ≠ 1 * 1 := by
  decide

/-! ## "This is the original condition"; "To find n in terms of k" (lines 2787–2825; page 63) -/

/-- **Notebook lines 2794–2795 and 2806–2825.** "or ᵇⁿQ_a ≤ k < ᵇ⁽ⁿ⁺¹⁾Q_a. This is the original condition
… Thus in both cases, n = ᵃ⁽ᵏ⁺¹⁾Q_b": for `k < b − 1`, the `n` that satisfies the condition of the proof is
`ᵃ⁽ᵏ⁺¹⁾Q_b`, and no other.

*Faithfulness: FAITHFUL, DETAIL ADDED. The page gets `n = ᵃ⁽ᵏ⁺¹⁾Q_b` by subtracting two instances of (i)
(`find_n_case_I`, `find_n_case_II`); that argument assumes that such an `n` exists and is unique, which is
what is proved directly here.* -/
theorem original_condition_iff {k n : ℕ} (ha0 : 0 < a) (hcop : Nat.Coprime a b) (hk : k + 1 < b) :
    (b * n / a ≤ k ∧ k < b * (n + 1) / a) ↔ n = a * (k + 1) / b := by
  have hb0 : 0 < b := by omega
  -- b is not a factor of a(k+1)
  have hnd : ¬ b ∣ a * (k + 1) := fun h2 =>
    absurd (Nat.le_of_dvd (by omega) (Nat.Coprime.dvd_of_dvd_mul_left hcop.symm h2)) (by omega)
  constructor
  · rintro ⟨h1, h2⟩
    -- bn < a(k+1) ≤ b(n+1)
    have h3 : b * n < a * (k + 1) := by
      have : b * n / a < k + 1 := by omega
      rw [Nat.div_lt_iff_lt_mul ha0] at this
      rw [mul_comm a (k + 1)]
      exact this
    have h4 : a * (k + 1) ≤ b * (n + 1) := by
      have : k + 1 ≤ b * (n + 1) / a := h2
      rw [Nat.le_div_iff_mul_le ha0] at this
      rw [mul_comm a (k + 1)]
      exact this
    have h5 : a * (k + 1) < b * (n + 1) := by
      rcases Nat.lt_or_ge (a * (k + 1)) (b * (n + 1)) with h | h
      · exact h
      · exact absurd ⟨n + 1, by omega⟩ hnd
    symm
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm n b]; exact h3.le
    · rw [mul_comm (n + 1) b]; exact h5
  · rintro rfl
    have h1 : b * (a * (k + 1) / b) ≤ a * (k + 1) := Nat.mul_div_le _ b
    have h2 : a * (k + 1) < b * (a * (k + 1) / b + 1) := Nat.lt_mul_div_succ _ hb0
    have h3 : b * (a * (k + 1) / b) < a * (k + 1) := by
      rcases Nat.lt_or_ge (b * (a * (k + 1) / b)) (a * (k + 1)) with h | h
      · exact h
      · exact absurd ⟨a * (k + 1) / b, by omega⟩ hnd
    constructor
    · have : b * (a * (k + 1) / b) / a < k + 1 := by
        rw [Nat.div_lt_iff_lt_mul ha0, mul_comm (k + 1) a]
        exact h3
      omega
    · have : k + 1 ≤ b * (a * (k + 1) / b + 1) / a := by
        rw [Nat.le_div_iff_mul_le ha0, mul_comm (k + 1) a]
        exact h2.le
      omega

/-- **Notebook lines 2808–2811, Case I.** "let f(k) = n and f(k+1) = n. Σ_{i=1}^{k} ᵃⁱQ_b + Σ_{i=1}^{n} ᵇⁱQ_a =
kn …(i) and Σ_{i=1}^{k+1} ᵃⁱQ_b + Σ_{i=1}^{n} ᵇⁱQ_a = (k+1)n …(ii) ∴ ᵃ⁽ᵏ⁺¹⁾Q_b = n (Subtracting (i) from (ii))."

*Faithfulness: FAITHFUL.* -/
theorem find_n_case_I {k n : ℕ}
    (h1 : ∑ i ∈ Icc 1 k, a * i / b + ∑ i ∈ Icc 1 n, b * i / a = k * n)
    (h2 : ∑ i ∈ Icc 1 (k + 1), a * i / b + ∑ i ∈ Icc 1 n, b * i / a = (k + 1) * n) :
    a * (k + 1) / b = n := by
  rw [sum_Icc_succ_top (by omega)] at h2
  have e : (k + 1) * n = k * n + n := by ring
  omega

/-- **Notebook lines 2813–2821, Case II.** "If f(k+1) = n + 1 … hence, obviously k < ᵇ⁽ⁿ⁺¹⁾Q_a ≤ k + 1 or,
ᵇ⁽ⁿ⁺¹⁾Q_a = k + 1. Now Σ_{i=1}^{k+1} ᵃⁱQ_b + Σ_{i=1}^{n+1} ᵇⁱQ_a = (n+1)(k+1) …(iii). Subtracting (i) from (iii),
we've ᵃ⁽ᵏ⁺¹⁾Q_b + ᵇ⁽ⁿ⁺¹⁾Q_a = k + 1 + n or n = ᵃ⁽ᵏ⁺¹⁾Q_b (∵ ᵇ⁽ⁿ⁺¹⁾Q_a = k + 1)."

*Faithfulness: FAITHFUL.* -/
theorem find_n_case_II {k n : ℕ}
    (h1 : ∑ i ∈ Icc 1 k, a * i / b + ∑ i ∈ Icc 1 n, b * i / a = k * n)
    (h3 : ∑ i ∈ Icc 1 (k + 1), a * i / b + ∑ i ∈ Icc 1 (n + 1), b * i / a = (n + 1) * (k + 1))
    (hB : b * (n + 1) / a = k + 1) : a * (k + 1) / b = n := by
  rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), hB] at h3
  have e : (n + 1) * (k + 1) = k * n + n + k + 1 := by ring
  omega

/-! ## The Corollary (lines 2802–2804; page 63) -/

/-- The quotient and the remainder of each multiple: `b·Σ ᵃⁱQ_b + Σ ᵃⁱR_b = a(1 + 2 + … + k)`. -/
theorem sum_quot_rem (a b k : ℕ) :
    b * ∑ i ∈ Icc 1 k, a * i / b + ∑ i ∈ Icc 1 k, a * i % b = a * ∑ i ∈ Icc 1 k, i := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => Nat.div_add_mod (a * i) b

/-- **Notebook lines 2802–2804, "Corollary" (page 63).** "a Σ_{i=1}^{k} ᵃⁱR_b + b Σ_{i=1}^{n} ᵇⁱR_a =
((ak − bn)² + a²k + b²n)/2. This can be obtained by multiplying both sides by ab and using the relation
a·ᵇⁱQ_a = bi − ᵇⁱR_a."

*Faithfulness: FAITHFUL (the page's two steps), for the `n` of the theorem.* -/
theorem corollary {k n : ℕ} (ha0 : 0 < a) (hcop : Nat.Coprime a b) (hk : k < b)
    (hn1 : a * k / b ≤ n) (hn2 : b * n < a * (k + 1)) :
    2 * ((a : ℤ) * ((∑ i ∈ Icc 1 k, a * i % b : ℕ) : ℤ) + b * ((∑ i ∈ Icc 1 n, b * i % a : ℕ) : ℤ))
      = ((a : ℤ) * k - b * n) ^ 2 + (a : ℤ) ^ 2 * k + (b : ℤ) ^ 2 * n := by
  have e1 := sum_quot_rem a b k
  have e2 := sum_quot_rem b a n
  have e3 := two_mul_sum_Icc k
  have e4 := two_mul_sum_Icc n
  have e5 := very_important_theorem ha0 hcop hk hn1 hn2
  generalize ∑ i ∈ Icc 1 k, a * i / b = SQ at *
  generalize ∑ i ∈ Icc 1 k, a * i % b = SR at *
  generalize ∑ i ∈ Icc 1 n, b * i / a = TQ at *
  generalize ∑ i ∈ Icc 1 n, b * i % a = TR at *
  generalize ∑ i ∈ Icc 1 k, i = Gk at *
  generalize ∑ i ∈ Icc 1 n, i = Gn at *
  have e1' : (b : ℤ) * SQ + SR = a * Gk := by exact_mod_cast e1
  have e2' : (a : ℤ) * TQ + TR = b * Gn := by exact_mod_cast e2
  have e3' : (2 : ℤ) * Gk = k * (k + 1) := by exact_mod_cast e3
  have e4' : (2 : ℤ) * Gn = n * (n + 1) := by exact_mod_cast e4
  have e5' : (SQ : ℤ) + TQ = k * n := by exact_mod_cast e5
  linear_combination (2 * (a : ℤ)) * e1' + (2 * (b : ℤ)) * e2' + (a : ℤ) ^ 2 * e3' + (b : ℤ) ^ 2 * e4'
    - (2 * (a : ℤ) * b) * e5'

end theorem_

/-! ## The mutual remainder series (lines 2829–2837; page 64, left) -/

/-- **Notebook lines 2829–2833 (page 64).** "⟨(a, b)R⟩ is called the mutual remainder series (M.R) such that
R₁ = b, R₂ = a and R_{m+1} = ^{R_{m−1}}R_{R_m}, if m ≥ 2 ∴ R₃ = ᵇR_a, R₄ = ᵃR_{(ᵇR_a)} and so on. Always a ≤ b."

Modern name: the sequence of remainders of Euclid's algorithm. -/
def R (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => b
  | 2 => a
  | (m + 3) => R a b (m + 1) % R a b (m + 2)

/-- **Notebook lines 2834–2835 (page 64).** "Mutual quotient series (M.Q) denoted by ⟨(a, b)Q⟩ is defined as
Q₁ = b, Q₂ = a and Q_{m+1} = ^{R_{m−1}}Q_{R_m}, m ≥ 2."

Modern name: the partial quotients of the continued fraction of `b/a`. -/
def Qs (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => b
  | 2 => a
  | (m + 3) => R a b (m + 1) / R a b (m + 2)

theorem R_succ (a b m : ℕ) : R a b (m + 3) = R a b (m + 1) % R a b (m + 2) := rfl

theorem Qs_succ (a b m : ℕ) : Qs a b (m + 3) = R a b (m + 1) / R a b (m + 2) := rfl

/-- An example: for `a = 5`, `b = 8` the series are `8, 5, 3, 2, 1, 0` and `8, 5, 1, 1, 1, 2`. -/
theorem example_five_eight :
    (R 5 8 1, R 5 8 2, R 5 8 3, R 5 8 4, R 5 8 5, R 5 8 6) = (8, 5, 3, 2, 1, 0) ∧
      (Qs 5 8 1, Qs 5 8 2, Qs 5 8 3, Qs 5 8 4, Qs 5 8 5, Qs 5 8 6) = (8, 5, 1, 1, 1, 2) := by
  decide

/-- **Notebook line 2836 (page 64).** "Thus R_m·Q_{m+1} + R_{m+1} = R_{m−1}."

*Faithfulness: FAITHFUL.* -/
theorem division (a b m : ℕ) :
    R a b (m + 2) * Qs a b (m + 3) + R a b (m + 3) = R a b (m + 1) := by
  rw [R_succ, Qs_succ]
  exact Nat.div_add_mod _ _

/-- Any two neighbouring terms have the same HCF as `a` and `b`: why the series finds the HCF. -/
theorem hcf_neighbours (a b : ℕ) : ∀ m, Nat.gcd (R a b (m + 1)) (R a b (m + 2)) = Nat.gcd b a := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show m + 1 + 2 = m + 3 from rfl, R_succ, show m + 1 + 1 = m + 2 from rfl, Nat.gcd_comm,
      ← Nat.gcd_rec, Nat.gcd_comm]
    exact ih

/-- **Notebook line 2837 (page 64).** "Obviously, M.R. series terminates after R_m becomes 0 … Thus no. of
terms in M-R series is n if R_n = HCF(a, b)": the term before the first `0` is the HCF.

Classical: Euclid, *Elements* VII.2.

*Faithfulness: FAITHFUL, DETAIL ADDED ("obviously": the HCF of neighbouring terms never changes).* -/
theorem last_term_is_hcf (a b m : ℕ) (h : R a b (m + 2) = 0) : R a b (m + 1) = Nat.gcd a b := by
  have h1 := hcf_neighbours a b m
  rw [h, Nat.gcd_zero_right] at h1
  rw [h1, Nat.gcd_comm]

/-- **Notebook line 2837 (page 64).** "after which it oscillates becoming 0 and HCF(a, b) again and again":
after a `0` the series reads `HCF, 0, HCF, 0, …`. This rests on the remainder of `x` on division by `0`
being `x`, which is also the convention of Lean.

*Faithfulness: FAITHFUL.* -/
theorem oscillates (a b m : ℕ) (h : R a b (m + 3) = 0) :
    R a b (m + 4) = R a b (m + 2) ∧ R a b (m + 5) = 0 := by
  have h4 : R a b (m + 4) = R a b (m + 2) := by
    rw [show m + 4 = (m + 1) + 3 from rfl, R_succ, show m + 1 + 2 = m + 3 from rfl, h, Nat.mod_zero]
  refine ⟨h4, ?_⟩
  rw [show m + 5 = (m + 2) + 3 from rfl, R_succ, show m + 2 + 1 = m + 3 from rfl, h, Nat.zero_mod]

/-- While the terms are not `0` they decrease, from `R₂` on: the series does stop. -/
theorem decreasing (a b m : ℕ) (h : 0 < R a b (m + 2)) : R a b (m + 3) < R a b (m + 2) := by
  rw [R_succ]
  exact Nat.mod_lt _ h

/-- **Notebook line 2837 (page 64).** "n ≥ 2, equality holds if a = F(b)": the series has just the two terms
`b, a` before the `0` exactly when `a` is a factor of `b`.

*Faithfulness: FAITHFUL.* -/
theorem two_terms_iff (a b : ℕ) : R a b 3 = 0 ↔ a ∣ b := by
  show b % a = 0 ↔ a ∣ b
  exact (Nat.dvd_iff_mod_eq_zero).symm

/-! ## The chain of equations (lines 2840–2861; page 64) -/

/-- **Notebook line 2851 (page 64).** "k_m = ^{R_m(k_{m−1}+1)}Q_{R_{m−1}}", starting from `k₁`. -/
def kser (a b k₁ : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => k₁
  | (m + 2) => R a b (m + 2) * (kser a b k₁ (m + 1) + 1) / R a b (m + 1)

/-- **Notebook line 2850 (page 64).** "Let S_m = Σ_{i=1}^{k_m} ^{R_{m+1} i}Q_{R_m}." -/
def Sser (a b k₁ m : ℕ) : ℕ := ∑ i ∈ Icc 1 (kser a b k₁ m), R a b (m + 1) * i / R a b m

/-- **Notebook line 2853 (page 64).** "(∵ ^{(Q₃R₂+R₃)i}Q_{R₂} = Q₃ i + ^{R₃ i}Q_{R₂})."

*Faithfulness: FAITHFUL.* -/
theorem quotient_split (a b i : ℕ) (ha0 : 0 < a) : b * i / a = b / a * i + b % a * i / a := by
  have h : b * i = a * (b / a * i) + b % a * i := by
    calc b * i = (a * (b / a) + b % a) * i := by rw [Nat.div_add_mod]
      _ = a * (b / a * i) + b % a * i := by ring
  rw [h, Nat.mul_add_div ha0]

/-- **Notebook lines 2844–2854, equation (i) (page 64).** "Now eqⁿ (i) becomes, Σ_{i=1}^{k₁} ^{R₂ i}Q_{R₁} +
Σ_{i=1}^{k₂} ^{(Q₃R₂+R₃)i}Q_{R₂} = k₁k₂ where k₂ = ᵃ⁽ᵏ¹⁺¹⁾Q_b … ⇒ S₁ + S₂ + Q₃·k₂(k₂+1)/2 = k₁k₂ …(i)."

For `a`, `b` with no common factor and `k + 1 < b`.

*Faithfulness: FAITHFUL, with the condition `k + 1 < b` that the theorem needs.* -/
theorem equation_i {a b k : ℕ} (ha0 : 0 < a) (hcop : Nat.Coprime a b) (hk : k + 1 < b) :
    ∑ i ∈ Icc 1 k, a * i / b + b / a * ∑ i ∈ Icc 1 (a * (k + 1) / b), i
      + ∑ i ∈ Icc 1 (a * (k + 1) / b), b % a * i / a = k * (a * (k + 1) / b) := by
  have h := notebook_form ha0 hcop hk
  rw [sum_congr rfl fun i _ => quotient_split a b i ha0, sum_add_distrib, ← mul_sum] at h
  omega

/-- **Notebook lines 2855–2860 (page 64).** "Similarly, we can write S₂ + S₃ + Q₄·k₃(k₃+1)/2 = k₂k₃ …(ii),
S₃ + S₄ + Q₅·k₄(k₄+1)/2 = k₃k₄ …(iii), …": the same equation at every stage of the series.

**It holds under a condition that the page does not state**: `k_m + 1 < R_m` (the theorem with
`n = ᵃ⁽ᵏ⁺¹⁾Q_b` fails at `k = b − 1`). The condition can fail further down the series even when it holds
at the start; see `two_errors_cancel`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the condition under which "similarly" is right).* -/
theorem chain_step {a b k₁ : ℕ} (hcop : Nat.Coprime a b) (m : ℕ) (hpos : 0 < R a b (m + 2))
    (hk : kser a b k₁ (m + 1) + 1 < R a b (m + 1)) :
    Sser a b k₁ (m + 1) + Qs a b (m + 3) * ∑ i ∈ Icc 1 (kser a b k₁ (m + 2)), i
      + Sser a b k₁ (m + 2) = kser a b k₁ (m + 1) * kser a b k₁ (m + 2) := by
  have hc : Nat.Coprime (R a b (m + 2)) (R a b (m + 1)) := by
    have h := hcf_neighbours a b m
    rw [Nat.gcd_comm] at h
    rw [Nat.Coprime, h]
    exact hcop.symm
  exact equation_i hpos hc hk

/-- In parity: if `Sᵢ + cᵢ + S_{i+1} = dᵢ` for `i = 0, …, N − 1`, then `S₀ + S_N` and `Σ (cᵢ + dᵢ)` are both
even or both odd.

*Faithfulness: FAITHFUL, DETAIL ADDED (the addition of the equations as an induction).* -/
theorem adding_all_the_equations (S c d : ℕ → ℕ) (N : ℕ) (h : ∀ i < N, S i + c i + S (i + 1) = d i) :
    (S 0 + S N) % 2 = (∑ i ∈ range N, (c i + d i)) % 2 := by
  induction N with
  | zero =>
    simp only [range_zero, sum_empty]
    omega
  | succ N ih =>
    have ihN := ih fun i hi => h i (by omega)
    have hN := h N (by omega)
    rw [sum_range_succ]
    omega

/-- True when `k_{n−1} < R_{n−1}`, which the page takes for granted ("i < R_{n−1}").

*Faithfulness: FAITHFUL, with the condition made explicit.* -/
theorem last_S_zero {a b k₁ m : ℕ} (h1 : R a b (m + 1) = 1) (hk : kser a b k₁ m < R a b m) :
    Sser a b k₁ m = 0 := by
  unfold Sser
  refine sum_eq_zero fun i hi => ?_
  rw [h1, one_mul]
  exact Nat.div_eq_of_lt (lt_of_le_of_lt (mem_Icc.mp hi).2 hk)

/-- Each term `½·k_{i+1}(Q_{i+2}(k_{i+1}+1) + 2kᵢ)` is written `Q_{i+2}·(1 + 2 + … + k_{i+1}) + kᵢ k_{i+1}`.

*Faithfulness: FAITHFUL to the page's derivation, **with its two unstated conditions as hypotheses**. They
do not always hold: see `formula_1_fails` and `two_errors_cancel`.* -/
theorem formula_1_conditional {a b k₁ : ℕ} (hcop : Nat.Coprime a b) (N : ℕ)
    (hpos : ∀ m < N, 0 < R a b (m + 2))
    (hk : ∀ m < N, kser a b k₁ (m + 1) + 1 < R a b (m + 1))
    (hlast : Sser a b k₁ (N + 1) = 0) :
    Sser a b k₁ 1 % 2
      = (∑ m ∈ range N, (Qs a b (m + 3) * ∑ i ∈ Icc 1 (kser a b k₁ (m + 2)), i
          + kser a b k₁ (m + 1) * kser a b k₁ (m + 2))) % 2 := by
  have h := adding_all_the_equations (fun i => Sser a b k₁ (i + 1))
    (fun i => Qs a b (i + 3) * ∑ j ∈ Icc 1 (kser a b k₁ (i + 2)), j)
    (fun i => kser a b k₁ (i + 1) * kser a b k₁ (i + 2)) N
    (fun i hi => chain_step hcop i (hpos i hi) (hk i hi))
  simp only [zero_add] at h
  rw [hlast, add_zero] at h
  exact h

/-- The right-hand side of formula ① for a series with `n` terms (`R_n = 1`): the sum over `i = 1, …, n − 2`. -/
def formula1RHS (a b k₁ n : ℕ) : ℕ :=
  ∑ m ∈ range (n - 2), (Qs a b (m + 3) * ∑ i ∈ Icc 1 (kser a b k₁ (m + 2)), i
    + kser a b k₁ (m + 1) * kser a b k₁ (m + 2))

/-- **Formula ① is false for general `k₁`.** `a = 5`, `b = 8`, `k₁ = 6` (so `k₁ + 1 < b`): the series is
`8, 5, 3, 2, 1` (`n = 5`), `k = 6, 4, 3, 2`; `Σ_{i=1}^{6} ⁵ⁱQ₈ = 0 + 1 + 1 + 2 + 3 + 3 = 10` is even, and the
right-hand side of ① is `61`, odd. (The third equation of the chain fails: `k₃ + 1 = 4 > R₃ = 3`.) -/
theorem formula_1_fails :
    R 5 8 5 = 1 ∧ Sser 5 8 6 1 = 10 ∧ formula1RHS 5 8 6 5 = 61 := by
  decide

/-- **The case the notebook uses, `k₁ = (b − 1)/2`: an example where the derivation is not valid although
formula ① comes out right.** `a = 8`, `b = 13`, `k₁ = 6`: the series is `13, 8, 5, 3, 2, 1` (`n = 6`),
`k = 6, 4, 3, 2, 2`. The last equation of the chain is false (`S₄ + S₅ + Q₆·k₅(k₅+1)/2 = 1 + 1 + 3 = 5`,
but `k₄k₅ = 4`), and `S₅ = 1`, not `0` (here `k₅ = 2 = R₅`, so "i < R_{n−1}" fails). The two errors are both
of one unit, so the parity of the result is unaffected: `S₁ = 10` and the right-hand side of ① is `68`.

For `k₁ = (b − 1)/2` formula ① was found true by computer for every odd `b < 400` and every `a < b` with
no common factor; it is not proved here. -/
theorem two_errors_cancel :
    R 8 13 6 = 1 ∧
      Sser 8 13 6 4 + Qs 8 13 6 * ∑ i ∈ Icc 1 (kser 8 13 6 5), i + Sser 8 13 6 5 = 5 ∧
      kser 8 13 6 4 * kser 8 13 6 5 = 4 ∧ Sser 8 13 6 5 = 1 ∧ kser 8 13 6 5 = R 8 13 5 ∧
      Sser 8 13 6 1 = 10 ∧ formula1RHS 8 13 6 6 = 68 := by
  decide

end Rediscovery.V3.QuotSum2461
