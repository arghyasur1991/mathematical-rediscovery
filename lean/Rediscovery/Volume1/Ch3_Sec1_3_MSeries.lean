import Rediscovery.Volume1.Ch1_Decimals

/-!
# Volume 1, Chapter 3, §3.1 to §3.3: relations with quotients; the M-series; frequencies

Diary: `diary/volume_1/math_research_diary.md` lines 746–905 (pages 22–27), written late January to early February
2005. (The diary numbers §3.1, §3.2 and §3.4; the part headed "Frequency Distribution" between them has
no number and is called §3.3 here.)

Diary notation used in this file:

| Diary | Meaning | Lean |
|---|---|---|
| `ᵃR_b` | remainder of `a` on division by `b` | `a % b` |
| `ᵃQ_b` | quotient of `a` on division by `b` | `a / b` |
| `R_n` (for fixed `m`, `P`) | `ᵐⁿR_P` | `Rn m P n` |
| `q` in `mⁿ = Pq + R_n` | the quotient of `mⁿ` by `P` | `m ^ n / P` |
| `c_n` | the `n`-th digit of the ORV of `P` in base `m`, i.e. of `1/P` written in base `m` | `cDigit m P n` |
| `M_n`, also `M_n^m` | the `n`-th element of the M-series: `ᵐⁿQ_P` | `M m P n` |
| `ᵐM_P`, the M-series | `M_1, M_2, …, M_(P−1)` | `MSeries m P` (a list) |
| `f_n` | the frequency of `n` in `ᵐM_P`: how many `k` from 1 to `P − 1` have `M_k = n` | `freq m P n` |
| `P` | a prime number | see below |

**In modern terms** the M-series of `m` with respect to `P` is the sequence `⌊mk/P⌋` for
`k = 1, …, P − 1`. Equivalently `M_k` is the first digit after the point of `k/P` written in base `m`
(`M_eq_first_digit`). The sequence is classical: its sum is the lattice-point count in Gauss's and
Eisenstein's proofs of quadratic reciprocity, and its pattern of repeated values is that of a
"mechanical" (Christoffel) word.

**Hypotheses.** The diary takes `P` prime and, from page 25 on, `m < P`. Nothing in this file needs
`P` prime: the results on digits need only `P > 0`, and the frequency results need only that `m` and
`P` are relatively prime (`Nat.Coprime m P`), which holds when `P` is prime and `m < P`. They are
stated that way, and so cover `m > P` too.

Pages 22–25 were not checked.
-/

namespace Rediscovery.V1.Ch3

open Rediscovery.V1.Ch2

/-! ## Definitions -/

/-- **Diary line 765 (page 22), the coefficients `c₁, c₂, …`.** "Let ORV = 10^(P−2)c₁ + 10^(P−3)c₂ + …
+ c_(P−1)" (written in base `m`): `c_n` is the `n`-th digit after the point of `1/P` in base `m`. This
is `baseDigit m 1 P n` of Chapter 1, that is, `⌊mⁿ/P⌋ mod m` (`cDigit_def`). -/
def cDigit (m P n : ℕ) : ℕ := Ch1.baseDigit m 1 P n

theorem cDigit_def (m P n : ℕ) : cDigit m P n = m ^ n / P % m := by
  unfold cDigit Ch1.baseDigit
  rw [one_mul]

/-- **Diary lines 796 and 852–854 (pages 24–25), the element `M_n`.** "Let nᵗʰ element of M-series be
termed M_n"; "∴ M_n = ᵐⁿQ_P": the quotient when `m·n` is divided by `P`. -/
def M (m P n : ℕ) : ℕ := m * n / P

/-- **Diary lines 791–792 and 810 (pages 23–24), the M-series `ᵐM_P`.** "M-series of m with respect to
P, is defined as a series in ascending order having elements from 0 to m−1 with total no. of elements
being P−1." The diary's sentence describes the series; what fixes it is `M_n = ᵐⁿQ_P`. Here: the list
`M_1, M_2, …, M_(P−1)`. That it has `P − 1` elements, is in ascending order, and has elements from 0
to `m − 1` are `mseries_length`, `mseries_ascending`, `mseries_lt`. -/
def MSeries (m P : ℕ) : List ℕ := (List.range (P - 1)).map fun i => M m P (i + 1)

/-- **Diary line 859 (page 26), the frequency `f_n`.** "Frequency of an element in ᵐM_P implies the no.
of times a particular no. from 0 to m−1 occurs in ᵐM_P." Here: the number of `k` from 1 to `P − 1`
with `M_k = n`. -/
def freq (m P n : ℕ) : ℕ := ((Finset.Icc 1 (P - 1)).filter fun k => M m P k = n).card

/-! ## §3.1 The quotient of `mⁿ` and the digits of the ORV (pages 22–23) -/

/-- **Diary lines 752–757 (page 22).** "mⁿ = Pq + R_n, where q is the quotient. ∴ q = (mⁿ − R_n)/P."

*Faithfulness: FAITHFUL. Division with remainder.* -/
theorem division (m P n : ℕ) : m ^ n = P * (m ^ n / P) + Rn m P n :=
  (Nat.div_add_mod (m ^ n) P).symm

/-- **Diary lines 776–781 (page 23).** "(mⁿ − R_n)/P = m·((m^(n−1) − R_(n−1))/P) + c_n": the quotient of
`mⁿ` is `m` times the quotient of `m^(n−1)`, plus the digit `c_n`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary gets this by splitting the sum of line 776
(`quotient_eq_digit_sum`). With `c_n` defined as a digit it is the long-division step of Chapter 1
(`base_long_division_step`): shifting the point one place brings in one more digit.* -/
theorem quotient_step {m : ℕ} (hm : 0 < m) (P n : ℕ) :
    m ^ (n + 1) / P = m * (m ^ n / P) + cDigit m P (n + 1) := by
  have h := Ch1.base_long_division_step hm 1 P n
  rw [one_mul, one_mul] at h
  exact h

/-- **Diary lines 762–770 and 776 (pages 22–23).** "Obviously q_m is a part of ORV from the beginning
and having no. of digits = n. … In base 10, q = m^(n−1)c₁ + m^(n−2)c₂ + … + m c_(n−1) + c_n."

In modern words: `⌊mⁿ/P⌋` is the whole number whose base-`m` digits are the first `n` digits of `1/P`.

*Faithfulness: FAITHFUL, DETAIL ADDED. "Obviously" is the remark that multiplying `1/P` by `mⁿ` moves
the point `n` places (line 762); made an induction on `n`, one digit at a time.* -/
theorem quotient_eq_digit_sum {m P : ℕ} (hm : 0 < m) (hP : 1 < P) (n : ℕ) :
    m ^ n / P = ∑ i ∈ Finset.range n, m ^ (n - 1 - i) * cDigit m P (i + 1) := by
  induction n with
  | zero => simp [Nat.div_eq_of_lt hP]
  | succ k ih =>
    rw [quotient_step hm P k, ih, Finset.sum_range_succ, Finset.mul_sum]
    have hlast : m ^ (k + 1 - 1 - k) * cDigit m P (k + 1) = cDigit m P (k + 1) := by
      rw [show k + 1 - 1 - k = 0 by omega, pow_zero, one_mul]
    rw [hlast]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [← mul_assoc, ← pow_succ']
    congr 2
    omega

/-- **Diary line 783 (page 23).** "Whence, c_n = (m R_(n−1) − R_n)/P = ᵐᴿ⁽ⁿ⁻¹⁾Q_P": the `n`-th digit is
the quotient when `m` times the previous remainder is divided by `P`.

In modern words: one step of long division.

*Faithfulness: FAITHFUL. From `mⁿ = Pq_n + R_n`, `m^(n−1) = Pq_(n−1) + R_(n−1)` and
`q_n = m q_(n−1) + c_n`, as the diary does.* -/
theorem cDigit_eq_quotient {m P : ℕ} (hm : 0 < m) (hP : 0 < P) (n : ℕ) :
    cDigit m P (n + 1) = m * Rn m P n / P := by
  -- q_(n+1) = m q_n + c_(n+1)
  have h1 := quotient_step hm P n
  -- m^(n+1) = m (P q_n + R_n) = P (m q_n) + m R_n, so q_(n+1) = m q_n + (m R_n) Q_P
  have h2 : m ^ (n + 1) / P = m * (m ^ n / P) + m * Rn m P n / P := by
    have hsplit : m ^ (n + 1) = P * (m * (m ^ n / P)) + m * Rn m P n := by
      calc m ^ (n + 1) = m * m ^ n := by rw [pow_succ, mul_comm]
        _ = m * (P * (m ^ n / P) + Rn m P n) := by rw [← division m P n]
        _ = P * (m * (m ^ n / P)) + m * Rn m P n := by ring
    rw [hsplit, Nat.mul_add_div hP]
  omega

/-- Helper. `R_(n+1)` is the remainder of `m·R_n` (§2.4 (1) with `y = 1`). -/
theorem Rn_succ (m P n : ℕ) : Rn m P (n + 1) = m * Rn m P n % P := by
  unfold Rn
  rw [pow_succ, mul_comm (m ^ n) m, Nat.mul_mod m (m ^ n) P, Nat.mul_mod m (m ^ n % P) P,
    Nat.mod_mod]

/-- **Diary line 783 (page 23), in the form used in §3.5 (lines 993–997).** "m R_(n−1) = P c_n +
ᵐᴿ⁽ⁿ⁻¹⁾R_P", and that remainder is `R_n`.

*Faithfulness: FAITHFUL. Division of `m R_(n−1)` by `P`.* -/
theorem mR_eq {m P : ℕ} (hm : 0 < m) (hP : 0 < P) (n : ℕ) :
    m * Rn m P n = P * cDigit m P (n + 1) + Rn m P (n + 1) := by
  rw [cDigit_eq_quotient hm hP n, Rn_succ]
  exact (Nat.div_add_mod _ P).symm

/-- **Diary line 785 (page 23).** "Here we can see that greater the value of R_(n−1), greater is c_n."
In terms of `M`: a greater index gives a greater (or equal) element.

*Faithfulness: FAITHFUL. `ᵐᵏQ_P` does not decrease when `k` grows.* -/
theorem M_mono (m P : ℕ) {k k' : ℕ} (h : k ≤ k') : M m P k ≤ M m P k' :=
  Nat.div_le_div_right (Nat.mul_le_mul_left m h)

/-- **Diary line 798 (page 24).** "Since every element of M-series corresponds to that element in the
R-series, we get c₁ = M_(R₀), c₂ = M_(R₁), … c_n = M_(R_(n−1))."

*Faithfulness: FAITHFUL. Line 783 (`cDigit_eq_quotient`) and the definition of `M`.* -/
theorem cDigit_eq_M {m P : ℕ} (hm : 0 < m) (hP : 0 < P) (n : ℕ) :
    cDigit m P (n + 1) = M m P (Rn m P n) :=
  cDigit_eq_quotient hm hP n

/-- **Diary lines 785–786 (page 23).** "Therefore, if we sort the R-series in ascending order … then the
coefficient (c) series c_(a₁+1), c_(a₂+1), … will also be in ascending order."

*Faithfulness: FAITHFUL. From the two results above.* -/
theorem cDigit_le_of_R_le {m P a b : ℕ} (hm : 0 < m) (hP : 0 < P) (h : Rn m P a ≤ Rn m P b) :
    cDigit m P (a + 1) ≤ cDigit m P (b + 1) := by
  rw [cDigit_eq_M hm hP, cDigit_eq_M hm hP]
  exact M_mono m P h

/-- **Diary line 792 (page 23).** "Every element of M-series < m": `M_k < m` for `k < P`.

*Faithfulness: STATEMENT ONLY. Stated without proof in the diary; `mk < mP` gives `ᵐᵏQ_P < m`.* -/
theorem M_lt {m P k : ℕ} (hm : 0 < m) (hk : k < P) : M m P k < m := by
  unfold M
  apply Nat.div_lt_of_lt_mul
  calc m * k < m * P := (Nat.mul_lt_mul_left hm).mpr hk
    _ = P * m := mul_comm m P

/-- **Diary line 801 (page 24).** "(mⁿ − R_n)/P = m^(n−1)M_(R₀) + m^(n−2)M_(R₁) + … + m M_(R_(n−2)) +
M_(R_(n−1))."

*Faithfulness: FAITHFUL. Line 776 with `c_i = M_(R_(i−1))`.* -/
theorem quotient_eq_M_sum {m P : ℕ} (hm : 0 < m) (hP : 1 < P) (n : ℕ) :
    m ^ n / P = ∑ i ∈ Finset.range n, m ^ (n - 1 - i) * M m P (Rn m P i) := by
  rw [quotient_eq_digit_sum hm hP n]
  apply Finset.sum_congr rfl
  intro i _
  rw [cDigit_eq_M hm (by omega : 0 < P)]

/-- **Diary lines 803–807 (page 24).** "Let RV of k/P in base m = 10⁻¹c_(k₁) + 10⁻²c_(k₂) + … In this
case R_(k₁) = k, R_(k₂) = ᵏᵐR_P, … Following similar logic, we get c_(k₁) = M_k, c_(k₂) = M_(R_(k₁)), …":
the digit of `k/P` in the `(j+1)`-th place is the element of the M-series whose index is the remainder
of `k·mʲ`.

In modern words: long division of `k` by `P` in base `m`; every digit is `⌊m·r/P⌋` for the current
remainder `r`.

*Faithfulness: FAITHFUL, DETAIL ADDED. "Following similar logic" is carried out: write
`k·mʲ = Pq + r`; then `k·m^(j+1) = P(mq) + mr`.* -/
theorem digit_of_fraction {m P : ℕ} (hm : 0 < m) (hP : 0 < P) (k j : ℕ) :
    k * m ^ (j + 1) / P % m = M m P (k * m ^ j % P) := by
  have hsplit : k * m ^ (j + 1) = P * (m * (k * m ^ j / P)) + m * (k * m ^ j % P) := by
    calc k * m ^ (j + 1) = m * (k * m ^ j) := by ring
      _ = m * (P * (k * m ^ j / P) + k * m ^ j % P) := by rw [Nat.div_add_mod]
      _ = P * (m * (k * m ^ j / P)) + m * (k * m ^ j % P) := by ring
  rw [hsplit, Nat.mul_add_div hP, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (M_lt hm (Nat.mod_lt _ hP))

/-- **Diary line 807 (page 24), "c_(k₁) = M_k".** What the M-series is, in one line: for `k < P`, `M_k`
is the first digit after the point of `k/P` written in base `m`.

*Faithfulness: FAITHFUL. The result above for the first place (`j = 0`).* -/
theorem M_eq_first_digit {m P k : ℕ} (hm : 0 < m) (hk : k < P) : M m P k = k * m / P % m := by
  have h := digit_of_fraction hm (by omega : 0 < P) k 0
  rw [zero_add, pow_one, pow_zero, mul_one, Nat.mod_eq_of_lt hk] at h
  exact h.symm

/-! ## §3.2 The M-series (pages 24–25) -/

/-- **Diary lines 792 and 810 (pages 23–24).** "Total no. of elements = P−1."

*Faithfulness: FAITHFUL. By the definition: one element for each index from 1 to `P − 1`.* -/
theorem mseries_length (m P : ℕ) : (MSeries m P).length = P - 1 := by
  simp [MSeries]

/-- Helper. The elements of the M-series are the `M_k` for `k` from 1 to `P − 1`. -/
theorem mem_mseries {m P x : ℕ} : x ∈ MSeries m P ↔ ∃ k, 1 ≤ k ∧ k ≤ P - 1 ∧ x = M m P k := by
  unfold MSeries
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have := List.mem_range.mp hi
    exact ⟨i + 1, by omega, by omega, rfl⟩
  · rintro ⟨k, hk1, hk, rfl⟩
    exact ⟨k - 1, List.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel hk1]⟩

/-- **Diary line 810 (page 24).** The M-series is "a series in ascending order".

*Faithfulness: FAITHFUL. Line 785 (`M_mono`).* -/
theorem mseries_ascending (m P : ℕ) : (MSeries m P).Pairwise (· ≤ ·) := by
  unfold MSeries
  exact List.Pairwise.map _
    (fun i j hij => M_mono m P (Nat.succ_le_succ (Nat.le_of_lt hij))) List.pairwise_lt_range

/-- **Diary line 810 (page 24).** The M-series has "elements from 0 to m−1".

*Faithfulness: FAITHFUL. Line 792 (`M_lt`).* -/
theorem mseries_lt {m P x : ℕ} (hm : 0 < m) (hx : x ∈ MSeries m P) : x < m := by
  obtain ⟨k, hk1, hk, rfl⟩ := mem_mseries.mp hx
  exact M_lt hm (by omega)

/-- **Diary line 811 (page 24), first half.** "We see that if m < P, all the nos. from 0 to m−1 come in
ᵐM_P at least once."

*Faithfulness: STATEMENT ONLY. "We see": no proof in the diary. Proved here: 0 is `M_1`; for
`1 ≤ n ≤ m − 1` the interval from `Pn` to `Pn + m` contains a multiple `mk` of `m`, and because
`m ≤ P` that `k` has `M_k = n`.* -/
theorem mseries_all_values {m P : ℕ} (hmP : m < P) {n : ℕ} (hn : n < m) : n ∈ MSeries m P := by
  have hm0 : 0 < m := by omega
  rw [mem_mseries]
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · -- n = 0 is the first element, M₁ = ᵐQ_P = 0
    exact ⟨1, le_refl 1, by omega, by unfold M; rw [mul_one, Nat.div_eq_of_lt hmP]⟩
  · -- the multiple m k of m with P n ≤ m k < P n + m
    have hdm := Nat.div_add_mod (P * n + (m - 1)) m
    have hlt := Nat.mod_lt (P * n + (m - 1)) hm0
    have h1 : P * n ≤ m * ((P * n + (m - 1)) / m) := by omega
    have h2 : m * ((P * n + (m - 1)) / m) < P * n + m := by omega
    refine ⟨(P * n + (m - 1)) / m, ?_, ?_, ?_⟩
    · -- k ≥ 1
      rcases Nat.eq_zero_or_pos ((P * n + (m - 1)) / m) with h0 | hpos
      · rw [h0, mul_zero] at h1
        have : 0 < P * n := Nat.mul_pos (by omega) hnpos
        omega
      · exact hpos
    · -- k ≤ P − 1
      by_contra hcon
      have hkP : P ≤ (P * n + (m - 1)) / m := by omega
      have h3 : m * P ≤ m * ((P * n + (m - 1)) / m) := Nat.mul_le_mul_left m hkP
      have h4 : P * (n + 1) ≤ P * m := Nat.mul_le_mul_left P hn
      have h5 : P * (n + 1) = P * n + P := by ring
      have h6 : m * P = P * m := mul_comm m P
      omega
    · -- M_k = n, because P n ≤ m k < P n + m ≤ P (n + 1)
      unfold M
      symm
      apply Nat.div_eq_of_lt_le
      · rw [mul_comm n P]
        exact h1
      · have h5 : (n + 1) * P = P * n + P := by ring
        omega

/-- **Diary line 811 (page 24), second half.** "But if m > P, some nos. must be absent in ᵐM_P."
(True for `m = P` as well.)

*Faithfulness: STATEMENT ONLY. No proof in the diary. Proved here by counting: there are `m` numbers
from 0 to `m − 1` and only `P − 1` elements.* -/
theorem mseries_missing {m P : ℕ} (hm : P ≤ m) (hm0 : 0 < m) : ∃ n, n < m ∧ n ∉ MSeries m P := by
  by_contra hcon
  push Not at hcon
  have hsub : Finset.range m ⊆ (MSeries m P).toFinset := by
    intro n hn
    exact List.mem_toFinset.mpr (hcon n (Finset.mem_range.mp hn))
  have h1 := Finset.card_le_card hsub
  have h2 := List.toFinset_card_le (MSeries m P)
  rw [Finset.card_range] at h1
  rw [mseries_length] at h2
  omega

/-- **Diary lines 812–815 (page 24).** "We know, c₁ = ᵐQ_P. Again R₀ = 1. ∴ M_(R₀) = M₁ = c₁ = ᵐQ_P.
Hence the 1st element of ᵐM_P = ᵐQ_P."

*Faithfulness: FAITHFUL. By the definition of `M`.* -/
theorem M_one (m P : ℕ) : M m P 1 = m / P := by
  unfold M
  rw [mul_one]

/-- **Diary lines 817–844 (pages 24–25).** "We can easily derive M-series for m > P … If ᵐR_P = r and
ᵐQ_P = q … then M_n^m = M_n^r + qn."

In modern words: `⌊(Pq + r)n/P⌋ = qn + ⌊rn/P⌋`.

*Faithfulness: FAITHFUL. The diary's computation, `((r + Pq)R − R′)/P = (rR − R′)/P + qR`, is written
at the index `R_(n−1)` and then, "since this equation is independent of R_n, we can substitute n for
R_(n−1)". Here it is done at the index `n` directly, which is what the last line asks for.* -/
theorem M_reduction {P : ℕ} (hP : 0 < P) (m n : ℕ) : M m P n = M (m % P) P n + m / P * n := by
  unfold M
  -- ∵ m = P q + r
  have hm : m * n = P * (m / P * n) + m % P * n := by
    calc m * n = (P * (m / P) + m % P) * n := by rw [Nat.div_add_mod]
      _ = P * (m / P * n) + m % P * n := by ring
  rw [hm, Nat.mul_add_div hP, add_comm]

/-- **Diary lines 847–848 (page 25).** "Again substituting m for r and m + Pq for m, we get
M_n^(m+Pq) = M_n^m + qn, where m < P." (`m < P` is not needed.)

*Faithfulness: FAITHFUL. The same computation.* -/
theorem M_add_mul {P : ℕ} (hP : 0 < P) (m q n : ℕ) : M (m + P * q) P n = M m P n + q * n := by
  unfold M
  have h : (m + P * q) * n = P * (q * n) + m * n := by ring
  rw [h, Nat.mul_add_div hP, add_comm]

/-! ## §3.3 Frequency distribution (pages 26–27) -/

/-- Helper. How often `n` occurs in the list `g 0, g 1, …, g (N−1)`. -/
theorem count_map_range (g : ℕ → ℕ) (n N : ℕ) :
    ((List.range N).map g).count n = ((Finset.range N).filter fun i => g i = n).card := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    by_cases h : g k = n
    · simp [h]
    · simp [h]

/-- **Diary line 859 (page 26).** The frequency `f_n` is "the no. of times a particular no. … occurs in
ᵐM_P": the number of occurrences of `n` in the list. (A bridge between the definition `freq` and the
diary's wording.) -/
theorem freq_eq_count (m P n : ℕ) : freq m P n = (MSeries m P).count n := by
  unfold MSeries freq
  rw [count_map_range]
  apply Finset.card_bij (fun k _ => k - 1)
  · intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
    have hk1' := Finset.mem_Icc.mp hk1
    rw [Finset.mem_filter, Finset.mem_range, Nat.sub_add_cancel hk1'.1]
    exact ⟨by omega, hk2⟩
  · intro k₁ hk₁ k₂ hk₂ h
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1).1
    have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₂).1).1
    omega
  · intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
    have hi1' := Finset.mem_range.mp hi1
    refine ⟨i + 1, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hi2⟩

/-- A check of the definitions on an example (the diary gives none): for `m = 5`, `P = 7` the
M-series is `0, 1, 2, 2, 3, 4`, and the frequencies of `0, 1, 2, 3, 4` are `1, 1, 2, 1, 1`. -/
theorem mseries_example :
    MSeries 5 7 = [0, 1, 2, 2, 3, 4] ∧
      (freq 5 7 0, freq 5 7 1, freq 5 7 2, freq 5 7 3, freq 5 7 4) = (1, 1, 2, 1, 1) := by
  decide

/-- **Diary line 860 (page 26).** "Thus, f₀ + f₁ + … + f_(m−1) = Total no. of elements = P−1."

*Faithfulness: FAITHFUL. Each of the `P − 1` elements is one of the numbers 0 to `m − 1` (`M_lt`), so
counting them by value counts each once.* -/
theorem freq_sum {m : ℕ} (hm : 0 < m) (P : ℕ) : ∑ n ∈ Finset.range m, freq m P n = P - 1 := by
  have hmaps : Set.MapsTo (M m P) ↑(Finset.Icc 1 (P - 1)) ↑(Finset.range m) := by
    intro k hk
    have hk' := Finset.mem_Icc.mp (Finset.mem_coe.mp hk)
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (M_lt hm (by omega)))
  have h := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Nat.card_Icc] at h
  unfold freq
  omega

/-- Helper. `M_k = n` says that `mk` lies from `Pn` up to, not including, `P(n+1)`. -/
theorem M_eq_iff {m P k n : ℕ} (hP : 0 < P) :
    M m P k = n ↔ P * n ≤ m * k ∧ m * k < P * (n + 1) := by
  unfold M
  rw [Nat.div_eq_iff hP]
  have h1 : P * (n + 1) = n * P + P := by ring
  have h2 : P * n = n * P := mul_comm P n
  constructor
  · rintro ⟨h3, h4⟩
    constructor <;> omega
  · rintro ⟨h3, h4⟩
    constructor <;> omega

/-- **Diary line 868 (page 26).** "∴ Pn < m k_r < P(n+1)", for an index `k` with `M_k = n`.

The strict `<` on the left needs that `P` is prime and is not a factor of `m`, the diary's standing
assumptions.

*Faithfulness: FAITHFUL, DETAIL ADDED. `n = ᵐᵏQ_P` gives `Pn ≤ mk < P(n+1)`; `mk = Pn` is impossible
because `P` is a factor of neither `m` nor `k`.* -/
theorem interval_strict {P m k n : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (hk0 : 0 < k) (hkP : k < P)
    (h : M m P k = n) : P * n < m * k ∧ m * k < P * (n + 1) := by
  obtain ⟨h1, h2⟩ := (M_eq_iff hP.pos).mp h
  refine ⟨lt_of_le_of_ne h1 ?_, h2⟩
  intro heq
  have hdvd : P ∣ m * k := ⟨n, heq.symm⟩
  rcases hP.dvd_mul.mp hdvd with h3 | h3
  · exact hm h3
  · exact Nat.not_dvd_of_pos_of_lt hk0 hkP h3

/-- Helper. The number of `k` from 1 to `P − 1` with `mk < Pn` is `ᴾⁿQ_m`, for `n < m`. (The
multiples of `m` below `Pn`; none of them equals `Pn`, because `m` and `P` are relatively prime.) -/
theorem count_below {m P n : ℕ} (hm : 0 < m) (hP : 0 < P) (hc : Nat.Coprime m P) (hn : n < m) :
    ((Finset.Icc 1 (P - 1)).filter fun k => m * k < P * n).card = P * n / m := by
  have hset : (Finset.Icc 1 (P - 1)).filter (fun k => m * k < P * n)
      = Finset.Icc 1 (P * n / m) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, -⟩, hlt⟩
      refine ⟨hk1, ?_⟩
      rw [Nat.le_div_iff_mul_le hm, mul_comm k m]
      exact hlt.le
    · rintro ⟨hk1, hk2⟩
      rw [Nat.le_div_iff_mul_le hm, mul_comm k m] at hk2
      -- k < P, because m k ≤ P n < P m
      have hkP : k < P := by
        by_contra hcon
        have h3 : m * P ≤ m * k := Nat.mul_le_mul_left m (Nat.le_of_not_lt hcon)
        have h4 : P * n < P * m := (Nat.mul_lt_mul_left hP).mpr hn
        have h5 : m * P = P * m := mul_comm m P
        omega
      refine ⟨⟨hk1, by omega⟩, lt_of_le_of_ne hk2 ?_⟩
      -- m k ≠ P n, because P is not a factor of k
      intro heq
      have hdvd : P ∣ m * k := ⟨n, heq⟩
      have hPk : P ∣ k := Nat.Coprime.dvd_of_dvd_mul_left hc.symm hdvd
      exact Nat.not_dvd_of_pos_of_lt (by omega) hkP hPk
  rw [hset, Nat.card_Icc, Nat.add_sub_cancel]

/-- Helper. Every `k` from 1 to `P − 1` has `mk < Pm`. -/
theorem count_all {m : ℕ} (hm : 0 < m) (P : ℕ) :
    ((Finset.Icc 1 (P - 1)).filter fun k => m * k < P * m).card = P - 1 := by
  rw [Finset.filter_true_of_mem, Nat.card_Icc]
  · omega
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    calc m * k < m * P := (Nat.mul_lt_mul_left hm).mpr (by omega)
      _ = P * m := mul_comm m P

/-- Helper. The elements equal to `n` are those below `P(n+1)` that are not below `Pn`. -/
theorem freq_add_count {m P : ℕ} (hP : 0 < P) (n : ℕ) :
    freq m P n + ((Finset.Icc 1 (P - 1)).filter fun k => m * k < P * n).card
      = ((Finset.Icc 1 (P - 1)).filter fun k => m * k < P * (n + 1)).card := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.Icc 1 (P - 1)).filter fun k => m * k < P * (n + 1)) (fun k => m * k < P * n)
  rw [Finset.filter_filter, Finset.filter_filter] at h
  have hle : P * n ≤ P * (n + 1) := Nat.mul_le_mul_left P (Nat.le_succ n)
  have e1 : (Finset.Icc 1 (P - 1)).filter (fun k => m * k < P * (n + 1) ∧ m * k < P * n)
      = (Finset.Icc 1 (P - 1)).filter (fun k => m * k < P * n) := by
    apply Finset.filter_congr
    intro k _
    exact ⟨fun h' => h'.2, fun h' => ⟨by omega, h'⟩⟩
  have e2 : (Finset.Icc 1 (P - 1)).filter (fun k => m * k < P * (n + 1) ∧ ¬ m * k < P * n)
      = (Finset.Icc 1 (P - 1)).filter (fun k => M m P k = n) := by
    apply Finset.filter_congr
    intro k _
    rw [M_eq_iff hP]
    exact ⟨fun h' => ⟨by omega, h'.1⟩, fun h' => ⟨h'.2, by omega⟩⟩
  rw [e1, e2] at h
  unfold freq
  omega

/-- Helper. For `m ≥ 2` relatively prime to `P`, the remainder `ᴾR_m` is not 0. -/
theorem mod_pos_of_coprime {m P : ℕ} (hm : 2 ≤ m) (hc : Nat.Coprime m P) : 0 < P % m := by
  rcases Nat.eq_zero_or_pos (P % m) with h0 | h
  · have h1 : m = 1 := Nat.Coprime.eq_one_of_dvd hc (Nat.dvd_of_mod_eq_zero h0)
    omega
  · exact h

/-- **Diary line 880 (page 26, as the scan has it).** "Now m − ᴾR_m = ᴾ⁽ᵐ⁻¹⁾R_m."

*Faithfulness: FAITHFUL, DETAIL ADDED. The two remainders add up to a multiple of `m` (the remainder
of `Pm`) lying strictly between 0 and `2m`; needs `ᴾR_m ≠ 0`.* -/
theorem mul_pred_mod {m P : ℕ} (hm : 0 < m) (ht : 0 < P % m) : P * (m - 1) % m = m - P % m := by
  have ht_lt : P % m < m := Nat.mod_lt _ hm
  have hs_lt : P * (m - 1) % m < m := Nat.mod_lt _ hm
  have hPm : P * (m - 1) + P = P * m := by
    obtain ⟨c, rfl⟩ : ∃ c, m = c + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  have h0 : (P * (m - 1) % m + P % m) % m = 0 := by
    rw [← Nat.add_mod, hPm, Nat.mul_mod_left]
  have hsum : P * (m - 1) % m + P % m = m :=
    Nat.eq_of_dvd_of_lt_two_mul (by omega) (Nat.dvd_of_mod_eq_zero h0) (by omega)
  omega

/-- **Diary lines 869–871 (page 26, as the scan has it), the frequency formula.** "Since the interval is
constant, i.e. P(n+1) − Pn = P, f_n = ᴾQ_m + k, where k = 0 when ᴾⁿR_m ≤ m − ᴾR_m and k = 1 when
ᴾⁿR_m > m − ᴾR_m."

In modern words: an interval of length `P` contains `⌊P/m⌋` or `⌊P/m⌋ + 1` multiples of `m`, and which
of the two is decided by where the interval starts.

**False for `m = 1`**, which "`m < P`" allows: then the M-series is `0, 0, …, 0` and `f₀ = P − 1`,
while the formula gives `ᴾQ_1 = P` (`freq_formula_fails_for_one`). The hypothesis `m ≥ 2` is added.
`P` prime and `m < P` are not needed; `m` relatively prime to `P` is enough.

*Faithfulness: CORRECTED. Hypothesis `m ≥ 2` added. The diary gives the reason (the constant interval)
and the result, not the count. The count is made here: the indices `k` with `mk < Pn` number `ᴾⁿQ_m`
(`count_below`), so `f_n = ᴾ⁽ⁿ⁺¹⁾Q_m − ᴾⁿQ_m`, except that the last element stops one short.* -/
theorem freq_formula {m P n : ℕ} (hm : 2 ≤ m) (hc : Nat.Coprime m P) (hn : n < m) :
    freq m P n = P / m + if m - P % m < P * n % m then 1 else 0 := by
  have hm0 : 0 < m := by omega
  have hP : 0 < P := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [Nat.coprime_zero_right] at hc
    omega)
  have ht_lt : P % m < m := Nat.mod_lt _ hm0
  have ht_pos : 0 < P % m := mod_pos_of_coprime hm hc
  have hs_lt : P * n % m < m := Nat.mod_lt _ hm0
  -- ᴾ⁽ⁿ⁺¹⁾Q_m = ᴾⁿQ_m + ᴾQ_m, plus 1 if the two remainders add up to m or more
  have hadd : P * (n + 1) / m
      = P * n / m + P / m + if m ≤ P * n % m + P % m then 1 else 0 := by
    rw [mul_add, mul_one]
    exact Nat.add_div hm0
  have hmod : P * (n + 1) % m = (P * n % m + P % m) % m := by
    rw [mul_add, mul_one, Nat.add_mod]
  have h1 := freq_add_count (m := m) hP n
  rw [count_below hm0 hP hc hn] at h1
  rcases Nat.lt_or_ge (n + 1) m with hlt | hge
  · -- n + 1 < m:  f_n = ᴾ⁽ⁿ⁺¹⁾Q_m − ᴾⁿQ_m
    rw [count_below hm0 hP hc hlt, hadd] at h1
    -- the two remainders do not add up to exactly m: otherwise m = F(P(n+1)), so m = F(n+1)
    have hne : P * n % m + P % m ≠ m := by
      intro heq
      have h0 : P * (n + 1) % m = 0 := by rw [hmod, heq, Nat.mod_self]
      have hdvd' : m ∣ n + 1 :=
        Nat.Coprime.dvd_of_dvd_mul_left hc (Nat.dvd_of_mod_eq_zero h0)
      have := Nat.le_of_dvd (by omega) hdvd'
      omega
    split_ifs at h1 ⊢ <;> omega
  · -- n + 1 = m, the last value: every index is below P m, and there are P − 1 of them
    have hnm : m = n + 1 := by omega
    subst hnm
    rw [count_all hm0] at h1
    rw [Nat.mul_div_cancel P hm0] at hadd
    have h0 : (P * n % (n + 1) + P % (n + 1)) % (n + 1) = 0 := by
      rw [← hmod, Nat.mul_mod_left]
    have hsum : P * n % (n + 1) + P % (n + 1) = n + 1 :=
      Nat.eq_of_dvd_of_lt_two_mul (by omega) (Nat.dvd_of_mod_eq_zero h0) (by omega)
    split_ifs at hadd ⊢ <;> omega

/-- The counterexample to the frequency formula for `m = 1` (with `P = 7`): `f₀ = 6`, and the formula
gives `⁷Q_1 + 0 = 7`. -/
theorem freq_formula_fails_for_one :
    freq 1 7 0 = 6 ∧ (7 / 1 + if 1 - 7 % 1 < 7 * 0 % 1 then 1 else 0) = 7 := by
  constructor
  · decide
  · decide

/-- **Diary line 875 (page 26).** "Hence no two frequencies can have a difference greater than 1."

In modern words: the values of `⌊mk/P⌋` are spread as evenly as possible; this is the "balanced"
property of mechanical (Sturmian, Christoffel) sequences.

*Faithfulness: FAITHFUL. From the formula: every frequency is `ᴾQ_m` or `ᴾQ_m + 1`. (For `m = 1`
there is only one frequency.)* -/
theorem freq_le_succ {m P n n' : ℕ} (hm : 0 < m) (hc : Nat.Coprime m P) (hn : n < m) (hn' : n' < m) :
    freq m P n ≤ freq m P n' + 1 := by
  rcases Nat.lt_or_ge m 2 with h1 | hm2
  · have h : n = n' := by omega
    rw [h]
    exact Nat.le_succ _
  · rw [freq_formula hm2 hc hn, freq_formula hm2 hc hn']
    split_ifs <;> omega

/-- Helper. A number below `2m` with remainder `r` is `r` or `r + m`. -/
theorem eq_or_eq_add_of_mod_eq {x m r : ℕ} (hx : x < m * 2) (h : x % m = r) : x = r ∨ x = r + m := by
  have hdm := Nat.div_add_mod x m
  have hq : x / m < 2 := Nat.div_lt_of_lt_mul hx
  rw [h] at hdm
  have hq' : x / m = 0 ∨ x / m = 1 :=
    Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hq)
  rcases hq' with h0 | h1
  · rw [h0, mul_zero, zero_add] at hdm
    exact Or.inl hdm.symm
  · rw [h1, mul_one] at hdm
    exact Or.inr (by omega)

/-- **Diary lines 876–898 (page 26, as the scan has it): `f_n = f_(m−1−n)`.** "We can prove that
f_n = f_(m−1−n). Proof: f_n = ᴾQ_m + 1 if ᴾⁿR_m > m − ᴾR_m. Now m − ᴾR_m = ᴾ⁽ᵐ⁻¹⁾R_m, and f_n = ᴾQ_m if
ᴾⁿR_m < ᴾ⁽ᵐ⁻¹⁾R_m. Again f_(m−n−1) = ᴾQ_m + 1 if ᴾ⁽ᵐ⁻ⁿ⁻¹⁾R_m > ᴾ⁽ᵐ⁻¹⁾R_m. Now ᴾⁿR_m + ᴾ⁽ᵐ⁻ⁿ⁻¹⁾R_m =
ᴾ⁽ᵐ⁻¹⁾R_m. Case I: if ᴾⁿR_m < ᴾ⁽ᵐ⁻¹⁾R_m, ᴾ⁽ᵐ⁻¹⁻ⁿ⁾R_m = ᴾ⁽ᵐ⁻¹⁾R_m − ᴾⁿR_m < ᴾ⁽ᵐ⁻¹⁾R_m, ∴ f_n = f_(m−n−1)
= ᴾQ_m. Case II: if ᴾⁿR_m > ᴾ⁽ᵐ⁻¹⁾R_m, ᴾ⁽ᵐ⁻¹⁻ⁿ⁾R_m = ᴾ⁽ᵐ⁻¹⁾R_m − ᴾⁿR_m + m (∵ L.H.S is positive)
> ᴾ⁽ᵐ⁻¹⁾R_m, ∴ f_n = f_(m−n−1) = ᴾQ_m + 1."

In modern words: the sequence of frequencies is a palindrome. (It also follows from
`⌊mk/P⌋ + ⌊m(P−k)/P⌋ = m − 1`; the diary's proof does not go that way.)

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's proof, case by case, from the frequency formula.
Made explicit: the diary's "ᴾⁿR_m + ᴾ⁽ᵐ⁻ⁿ⁻¹⁾R_m = ᴾ⁽ᵐ⁻¹⁾R_m" holds up to a multiple of `m`, so the sum
is `ᴾ⁽ᵐ⁻¹⁾R_m` or that plus `m`; and Case I must include equality (`n = m − 1`, paired with `n = 0`),
which the diary's two cases with `<` and `>` leave out. `m = 1` is trivial and is treated apart.* -/
theorem freq_symm {m P n : ℕ} (hm : 0 < m) (hc : Nat.Coprime m P) (hn : n < m) :
    freq m P n = freq m P (m - 1 - n) := by
  rcases Nat.lt_or_ge m 2 with h1 | hm2
  · have h : m - 1 - n = n := by omega
    rw [h]
  have hn' : m - 1 - n < m := by omega
  -- f_n = ᴾQ_m + 1 if ᴾⁿR_m > m − ᴾR_m, and ᴾQ_m otherwise; the same for f_(m−n−1)
  rw [freq_formula hm2 hc hn, freq_formula hm2 hc hn']
  have ht_lt : P % m < m := Nat.mod_lt _ hm
  have ht_pos : 0 < P % m := mod_pos_of_coprime hm2 hc
  have hs1 : P * n % m < m := Nat.mod_lt _ hm
  have hs2 : P * (m - 1 - n) % m < m := Nat.mod_lt _ hm
  -- now ᴾⁿR_m + ᴾ⁽ᵐ⁻ⁿ⁻¹⁾R_m = ᴾ⁽ᵐ⁻¹⁾R_m = m − ᴾR_m, up to a multiple of m
  have hsum : (P * n % m + P * (m - 1 - n) % m) % m = m - P % m := by
    rw [← Nat.add_mod, ← mul_add, show n + (m - 1 - n) = m - 1 by omega]
    exact mul_pred_mod hm ht_pos
  have hcases := eq_or_eq_add_of_mod_eq (by omega) hsum
  rcases Nat.lt_or_ge (m - P % m) (P * n % m) with hII | hI
  · -- Case II: ᴾⁿR_m > ᴾ⁽ᵐ⁻¹⁾R_m; then ᴾ⁽ᵐ⁻¹⁻ⁿ⁾R_m = ᴾ⁽ᵐ⁻¹⁾R_m − ᴾⁿR_m + m > ᴾ⁽ᵐ⁻¹⁾R_m
    have h3 : m - P % m < P * (m - 1 - n) % m := by omega
    simp only [hII, h3, ↓reduceIte]
  · -- Case I: ᴾⁿR_m ≤ ᴾ⁽ᵐ⁻¹⁾R_m; then ᴾ⁽ᵐ⁻¹⁻ⁿ⁾R_m = ᴾ⁽ᵐ⁻¹⁾R_m − ᴾⁿR_m ≤ ᴾ⁽ᵐ⁻¹⁾R_m
    have h3 : ¬ (m - P % m < P * (m - 1 - n) % m) := by omega
    simp only [Nat.not_lt.mpr hI, h3, ↓reduceIte]

end Rediscovery.V1.Ch3
