import Mathlib
import Rediscovery.Volume1.Ch5_Sec4_CaseII_HighestPower

/-!
# Volume 2, lines 3091–3182: "General case". The power of 2 in `⌊x` and in `ˣC_r`, read off the binary form

Notebook: `diary/volume_2/raw_research_notebook.md` lines 3091–3182 (photographs `page79.jpg`, `page80.jpg`;
printed dates 23–26 August of the year-2000 planner).

This continues "Power Factors" (lines 2997–3089). That section defines `ᵐE_P`, the exponent of the prime `P`
in `m` (`E_m` when `P = 2`), shows `E_{⌊x} = ˣQ_2 + ˣQ_4 + …` (its result (i); Volume 1, page 47), and
ends with the two special cases `x = 2^q` (`E_{⌊x} = x − 1`) and `x = 2^q + 1`. "General case" takes any
`x`, written as a sum of different powers of 2.

| Notebook | Meaning | Lean |
|---|---|---|
| `E_m` | the exponent of 2 in `m` ("Power Factors", line 3000) | `multiplicity 2 m` |
| `ˣQ_{2^k}` | quotient of `x` by `2^k` | `x / 2 ^ k` |
| `⌊x` | factorial | `x !` |
| `ˣC_r` | binomial coefficient | `x.choose r` |
| `x = 2^{q_1} + … + 2^{q_n}`, "`(q_1, …, q_n)` belongs to Set A" | the binary form of `x` | `binSum A`, `A : Finset ℕ` |
| `n`, `n_x` | "the no. of '1's in x being represented in binary form" | `A.card` when `x = binSum A`; `ones x` |
| `p_m = 0, p_{m−1} = 1, …, p_{m−k} = k` but `p_{m−k−1} > k + 1` | the binary form ends in exactly `k + 1` ones | `x = trail (k + 1) c` |

`multiplicity 2 m` is used directly, as Volume 1 does; no definition from the "Power Factors" file is needed.
One result of that section is re-proved here because the notebook cites it ("From (i)"): `sum_two_pow_quot`.

Imported from Volume 1: `legendre` (page 47), `E_{⌊a} = ᵃQ_P + ᵃQ_{P²} + …`.

On `page80.jpg` the place counted in the conditions for `n_{x+1}`, `n_{x+2}`, `n_{x+3}` is written with the
letter `n`, the same letter as the count `n_x`, and the Cor. is written for `⌊2^q + n`. Line 3177 reads "No.
of conditions for `n_{x+k}` are therefore q where `ᵏQ_{2^q} = 1`" (written small at the page edge; the
subscript may be `2^{q−1}`, which fits the counts 1, 2, 2 for `k = 1, 2, 3`); it is still not formalized.
-/

open scoped Nat
open Finset

namespace Rediscovery.V2.GeneralCase

open Rediscovery.V1.Ch5 (legendre)

/-! ## The binary form (lines 3093–3094) -/

/-- **Notebook line 3093.** "`x = 2^{q_1} + 2^{q_2} + … + 2^{q_n}`, such that `q_1 > q_2 > … > q_n ≥ 0`": the
number whose binary form has its ones in the places listed in `A`. -/
def binSum (A : Finset ℕ) : ℕ := ∑ q ∈ A, 2 ^ q

/-- **Notebook line 3094.** "(Remembering every no. can be expressed as such)".

*Faithfulness:* `STATEMENT ONLY`. The notebook recalls it without proof; taken from the library (the binary
digits of `x`). -/
theorem every_number (x : ℕ) : ∃ A : Finset ℕ, binSum A = x :=
  ⟨x.bitIndices.toFinset, Finset.sum_toFinset_bitIndices_two_pow x⟩

/-- The binary form is unique (library). Used for the count of line 3129. -/
theorem binSum_injective : Function.Injective binSum := Finset.geomSum_injective le_rfl

/-- A sum of different powers of 2, all below `2^m`, is below `2^m` (library). -/
theorem binSum_lt {A : Finset ℕ} {m : ℕ} (h : ∀ q ∈ A, q < m) : binSum A < 2 ^ m :=
  Nat.geomSum_lt le_rfl h

/-- **Notebook lines 3098–3099.** "`= ^{2^{q_1}+…+2^{q_n}}Q_2 + …` `= (^{2^{q_1}}Q_2 + … ) + (^{2^{q_2}}Q_2 + …) + …`
(∵ `^{2^{q_n}}Q_{2^{q_n+m}} = 0`, hence the other terms vanish)": the quotient of `x` by `2^k` is the sum of the
quotients of its terms, and the terms below `2^k` give 0.

The notebook splits the quotient of a sum into the sum of the quotients without comment. That is allowed here
because the terms below `2^k` add up to less than `2^k`.

*Faithfulness:* `FAITHFUL, DETAIL ADDED` (why the quotient may be split). -/
theorem binSum_div (A : Finset ℕ) (k : ℕ) :
    binSum A / 2 ^ k = ∑ q ∈ A.filter (k ≤ ·), 2 ^ (q - k) := by
  -- x = 2^k · (terms from 2^k up, divided by 2^k) + (terms below 2^k)
  have hsplit : binSum A
      = 2 ^ k * (∑ q ∈ A.filter (k ≤ ·), 2 ^ (q - k)) + binSum (A.filter (· < k)) := by
    unfold binSum
    rw [← Finset.sum_filter_add_sum_filter_not A (k ≤ ·), Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro q hq
      have := (Finset.mem_filter.mp hq).2
      rw [← pow_add]
      congr 1
      omega
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext q
      simp [not_le]
  -- the terms below 2^k add up to less than 2^k
  have hlow : binSum (A.filter (· < k)) < 2 ^ k :=
    binSum_lt (fun q hq => (Finset.mem_filter.mp hq).2)
  rw [hsplit, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlow, add_zero]

/-- The digit of `2^i` in `binSum A` is 1 exactly when `i ∈ A`. A bridge between the two ways of writing a
binary form (a set of places; the digits `x / 2^i % 2`). -/
theorem binSum_digit (A : Finset ℕ) (i : ℕ) : binSum A / 2 ^ i % 2 = if i ∈ A then 1 else 0 := by
  have hterm : ∀ q ∈ A.filter (i ≤ ·), 2 ^ (q - i) % 2 = if q = i then 1 else 0 := by
    intro q hq
    have hle := (Finset.mem_filter.mp hq).2
    split_ifs with h
    · subst h
      simp
    · have : q - i = (q - i - 1) + 1 := by omega
      rw [this, pow_succ, Nat.mul_mod_left]
  rw [binSum_div, Finset.sum_nat_mod, Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hi : i ∈ A <;> simp [hi]

/-! ## `E_{⌊x} = x − n` (lines 3098–3106; `page79.jpg`, left page) -/

/-- **"From (i)" (line 3101; "Power Factors", lines 3079–3089).**
"`E_{⌊x} = ^{2^q}Q_2 + ^{2^q}Q_4 + … + ^{2^q}Q_{2^q}` `= 2^{q−1} + 2^{q−2} + … + 1 = 2^q − 1`". This
duplicates a result of the "Power Factors" section, which the notebook cites here.

*Faithfulness:* `FAITHFUL, DETAIL ADDED` (the geometric sum by induction). -/
theorem sum_two_pow_quot (q : ℕ) : ∑ k ∈ Icc 1 q, 2 ^ (q - k) = 2 ^ q - 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero]
    have h : ∑ k ∈ Icc 1 q, 2 ^ (q + 1 - k) = 2 * ∑ k ∈ Icc 1 q, 2 ^ (q - k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have := (Finset.mem_Icc.mp hk).2
      rw [show q + 1 - k = (q - k) + 1 by omega, pow_succ, mul_comm]
    have hpos : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    rw [h, ih, pow_succ]
    omega

/-- **Notebook lines 3093–3104 (`page79.jpg`, left page).** "`E_{⌊x} = ˣQ_2 + ˣQ_4 + … + ˣQ_{2^{q_1}}`
`= (^{2^{q_1}}Q_2 + … + ^{2^{q_1}}Q_{2^{q_1}}) + (^{2^{q_2}}Q_2 + … + ^{2^{q_2}}Q_{2^{q_2}}) + … + (^{2^{q_n}}Q_2 + … + ^{2^{q_n}}Q_{2^{q_n}})`
`= 2^{q_1} − 1 + 2^{q_2} − 1 + … + 2^{q_n} − 1` (From (i)) `= (2^{q_1} + … + 2^{q_n}) − n` (∵ the total no. of
terms = n) `= x − n`. ∴ `E_{⌊x} = x − n` where n is the no. of '1's in x being represented in binary form."

This is **Legendre's formula for the prime 2** in its digit form (Legendre 1808): the power of 2 in `x!` is
`x` minus the number of ones in the binary form of `x`.

The Lean proof is the notebook's: the sum of quotients (Volume 1, page 47) is turned, term of `x` by term of
`x`, into the sum for a single power of 2, which is `2^q − 1`.

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The regrouping is an exchange of the order of summation. -/
theorem E_factorial (A : Finset ℕ) : multiplicity 2 (binSum A)! + A.card = binSum A := by
  -- a bound K for the places q_1 > … > q_n
  obtain ⟨K, hK⟩ : ∃ K, ∀ q ∈ A, q ≤ K := ⟨A.sup id, fun q hq => Finset.le_sup (f := id) hq⟩
  have hlt : binSum A < 2 ^ (K + 1) := binSum_lt (fun q hq => Nat.lt_succ_of_le (hK q hq))
  -- E_{⌊x} = ˣQ_2 + ˣQ_4 + …
  rw [legendre Nat.prime_two hlt]
  -- each quotient is the sum of the quotients of the terms of x
  have h1 : ∑ k ∈ Icc 1 K, binSum A / 2 ^ k
      = ∑ k ∈ Icc 1 K, ∑ q ∈ A, if k ≤ q then 2 ^ (q - k) else 0 := by
    apply Finset.sum_congr rfl
    intro k _
    rw [binSum_div, Finset.sum_filter]
  -- collect the quotients of each term 2^q: they add up to 2^q − 1, by (i)
  have h2 : ∀ q ∈ A, ∑ k ∈ Icc 1 K, (if k ≤ q then 2 ^ (q - k) else 0) = 2 ^ q - 1 := by
    intro q hq
    have hset : (Icc 1 K).filter (· ≤ q) = Icc 1 q := by
      ext k
      have := hK q hq
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [← Finset.sum_filter, hset, sum_two_pow_quot]
  rw [h1, Finset.sum_comm, Finset.sum_congr rfl h2]
  -- (2^{q_1} − 1) + … + (2^{q_n} − 1) = x − n
  unfold binSum
  rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  have : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  omega

/-- **The notebook's `n_x`** (lines 3104 and 3140): "the no. of '1's in x being represented in binary form",
as the sum of the binary digits of `x`. -/
def ones (x : ℕ) : ℕ := (Nat.digits 2 x).sum

/-- The two descriptions of `n` agree: the number of terms of the binary form is the sum of the binary digits.
A bridge; it uses the library's digit form of Legendre's formula next to `E_factorial`. (The notebook's own
link is line 3202, "Putting P = 2 …", formalized in `L2794_PrimeBase.lean`.) -/
theorem ones_binSum (A : Finset ℕ) : ones (binSum A) = A.card := by
  have h1 := E_factorial A
  have h2 := Nat.Prime.sub_one_mul_multiplicity_factorial (n := binSum A) Nat.prime_two
  have h3 := Nat.digit_sum_le 2 (binSum A)
  simp only [show 2 - 1 = 1 by rfl, one_mul] at h2
  unfold ones
  omega

/-- **Notebook line 3104, for a number `x` itself:** `E_{⌊x} = x − n_x`. -/
theorem E_factorial_ones (x : ℕ) : multiplicity 2 x ! + ones x = x := by
  obtain ⟨A, rfl⟩ := every_number x
  rw [ones_binSum]
  exact E_factorial A

/-! ## `E_{ˣC_r} = n_2 + n_3 − n_1` (lines 3107–3110) -/

/-- **Notebook lines 3107–3110 (`page79.jpg`).** "∴ `E_{ˣC_r} = E_{⌊x} − (E_{⌊r} + E_{⌊x−r})`
`= x − n_1 − (r − n_2 + x − r − n_3)` where `n_1, n_2, n_3` are no. of '1's in x, r and (x−r) resp. …
`E_{ˣC_r} = n_2 + n_3 − n_1`."

This is **Kummer's theorem for the prime 2** (Kummer 1852) in its digit-sum form: the power of 2 in `ˣC_r` is
the number of carries when `r` and `x − r` are added in binary.

*Faithfulness:* `FAITHFUL`. The law `E_{xy} = E_x + E_y` ("Power Factors", line 3031) applied to
`⌊x = ˣC_r · ⌊r · ⌊x−r`, then `E_factorial` three times. -/
theorem E_choose {A B C : Finset ℕ} (h : binSum B + binSum C = binSum A) :
    multiplicity 2 ((binSum A).choose (binSum B)) + A.card = B.card + C.card := by
  have := Fact.mk Nat.prime_two
  have hle : binSum B ≤ binSum A := by omega
  have hsub : binSum A - binSum B = binSum C := by omega
  -- ⌊x = ˣC_r · ⌊r · ⌊x−r
  have hfac := Nat.choose_mul_factorial_mul_factorial hle
  rw [hsub] at hfac
  -- E of a product is the sum of the E's
  have hm : multiplicity 2 (binSum A)! = multiplicity 2 ((binSum A).choose (binSum B))
      + multiplicity 2 (binSum B)! + multiplicity 2 (binSum C)! := by
    rw [← hfac, Nat.multiplicity_mul (mul_ne_zero (Nat.choose_pos hle).ne' (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _),
      Nat.multiplicity_mul (Nat.choose_pos hle).ne' (Nat.factorial_ne_zero _)]
  have hA := E_factorial A
  have hB := E_factorial B
  have hC := E_factorial C
  omega

/-- **Notebook line 3110, for numbers:** `E_{ˣC_r} + n_x = n_r + n_{x−r}`. -/
theorem E_choose_ones {x r : ℕ} (h : r ≤ x) :
    multiplicity 2 (x.choose r) + ones x = ones r + ones (x - r) := by
  obtain ⟨A, rfl⟩ := every_number x
  obtain ⟨B, rfl⟩ := every_number r
  obtain ⟨C, hC⟩ := every_number (binSum A - binSum B)
  rw [← hC, ones_binSum, ones_binSum, ones_binSum]
  exact E_choose (by omega)

/-! ## When `ˣC_r` is odd (lines 3111–3132) -/

/-- **Notebook lines 3116–3123 (`page79.jpg`, right page).** "In general let `x = 2^{q_1} + … + 2^{q_n}` … and
`(q_1, …, q_n)` belongs to Set A. Again let `r = 2^{p_1} + … + 2^{p_m}` … and `(p_1, …, p_m)` belongs to set B.
Then if `B ⊆ A`, `E_{ˣC_r} = 0` (∵ if `B ⊆ A`) `C ⊆ A` where `x − r = 2^{r_1} + … + 2^{r_a}` … and
`(r_1, …, r_a) ∈ C`."

The "if" half of **Lucas's theorem for the prime 2** (Lucas 1878).

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The notebook says `C ⊆ A`; what is used is that `C` is `A` without
`B`, so that `n_3 = n_1 − n_2`. -/
theorem E_choose_eq_zero_of_subset {A B : Finset ℕ} (h : B ⊆ A) :
    multiplicity 2 ((binSum A).choose (binSum B)) = 0 := by
  -- x − r is made of the terms of x that r does not have
  have hsum : binSum B + binSum (A \ B) = binSum A := by
    unfold binSum
    rw [add_comm]
    exact Finset.sum_sdiff h
  have hE := E_choose hsum
  have hcard := Finset.card_sdiff_add_card_eq_card h
  omega

/-- For a positive number, `E = 0` says "odd". -/
theorem multiplicity_two_eq_zero_iff {m : ℕ} (hm : 0 < m) : multiplicity 2 m = 0 ↔ ¬ 2 ∣ m :=
  multiplicity_eq_zero (Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, hm⟩)

/-- `binSum (range q) = 2^{q−1} + … + 2^0 = 2^q − 1` (line 3112). -/
theorem binSum_range (q : ℕ) : binSum (range q) = 2 ^ q - 1 := by
  unfold binSum
  rw [Nat.geomSum_eq le_rfl]
  simp

/-- **Notebook lines 3111–3115 (`page79.jpg`).** "Now if `x = 2^q − 1 = 2^{q−1} + … + 2^0` ∴ `n_1 = q`. Now r and
(x−r) must together contain all of the terms of x's formation and nothing more; `(n_2 + n_3)` will always be
equal to `n_1` ∴ `E_{ˣC_r} = 0` ∴ `ˣC_r` will be odd, where r is any no. ≤ x."

Every entry of row `2^q − 1` of Pascal's triangle is odd.

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The terms of `r` are among those of `x` because `r < 2^q`. -/
theorem choose_odd_of_all_ones (q : ℕ) {r : ℕ} (h : r ≤ 2 ^ q - 1) : ¬ 2 ∣ (2 ^ q - 1).choose r := by
  obtain ⟨B, rfl⟩ := every_number r
  rw [← binSum_range] at h ⊢
  -- every term of r is one of 2^{q−1}, …, 2^0
  have hB : B ⊆ range q := by
    intro p hp
    rw [Finset.mem_range]
    by_contra hge
    have h1 : 2 ^ q ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    have h2 : 2 ^ p ≤ binSum B := Finset.single_le_sum (f := fun q => 2 ^ q) (fun _ _ => Nat.zero_le _) hp
    have h3 : binSum (range q) < 2 ^ q := binSum_lt (fun i hi => Finset.mem_range.mp hi)
    omega
  exact (multiplicity_two_eq_zero_iff (Nat.choose_pos h)).mp (E_choose_eq_zero_of_subset hB)

/-- **Lucas's theorem, as a statement about digits** (library: `Choose.choose_modEq_prod_range_choose_nat`).
A prime `P` does not divide `ˣC_r` exactly when every digit of `r` in base `P` is at most the digit of `x` in
the same place. Not a notebook result; it fills the two places where the notebook asserts the "only if" half
(line 3124 for `P = 2`, line 3223 for any prime). -/
theorem not_dvd_choose_iff_digits {P : ℕ} (hP : P.Prime) (x r : ℕ) :
    ¬ P ∣ x.choose r ↔ ∀ i, r / P ^ i % P ≤ x / P ^ i % P := by
  have := Fact.mk hP
  -- a number of digits that is enough for both
  have hx : x < P ^ (x + r + 1) := lt_of_lt_of_le (Nat.lt_pow_self hP.one_lt)
    (Nat.pow_le_pow_right hP.pos (by omega))
  have hr : r < P ^ (x + r + 1) := lt_of_lt_of_le (Nat.lt_pow_self hP.one_lt)
    (Nat.pow_le_pow_right hP.pos (by omega))
  have hlucas := Choose.choose_modEq_prod_range_choose_nat (p := P) hx hr
  rw [hlucas.dvd_iff (dvd_refl P), Prime.dvd_finsetProd_iff hP.prime]
  -- a binomial coefficient of two digits is divisible by P only when it is 0
  have hdigit : ∀ a b : ℕ, a < P → (P ∣ a.choose b ↔ a < b) := by
    intro a b ha
    constructor
    · intro hdvd
      by_contra hba
      have hba' : b ≤ a := not_lt.mp hba
      have h1 : P ∣ a ! := by
        rw [← Nat.choose_mul_factorial_mul_factorial hba', mul_assoc]
        exact Dvd.dvd.mul_right hdvd _
      exact absurd (hP.dvd_factorial.mp h1) (by omega)
    · intro hab
      rw [Nat.choose_eq_zero_of_lt hab]
      exact dvd_zero P
  constructor
  · intro h i
    by_contra hlt
    by_cases hi : i < x + r + 1
    · exact h ⟨i, Finset.mem_range.mpr hi, (hdigit _ _ (Nat.mod_lt _ hP.pos)).mpr (not_le.mp hlt)⟩
    · have hx0 : x / P ^ i = 0 := Nat.div_eq_of_lt
        (lt_of_lt_of_le hx (Nat.pow_le_pow_right hP.pos (not_lt.mp hi)))
      have hr0 : r / P ^ i = 0 := Nat.div_eq_of_lt
        (lt_of_lt_of_le hr (Nat.pow_le_pow_right hP.pos (not_lt.mp hi)))
      rw [hx0, hr0] at hlt
      exact hlt le_rfl
  · rintro h ⟨i, _, hdvd⟩
    have := (hdigit _ _ (Nat.mod_lt _ hP.pos)).mp hdvd
    exact absurd (h i) (not_le.mpr this)

/-- **Notebook line 3124 (`page79.jpg`).** "But if some of the members of set B are not members of set A, then
`E_{ˣC_r} ≠ 0`." With lines 3116–3123: `ˣC_r` is odd exactly when `B ⊆ A`.

This is **Lucas's theorem for the prime 2** (Lucas 1878; in this form also Glaisher 1899).

*Faithfulness:* `STATEMENT ONLY`. The "if" half is the notebook's (`E_choose_eq_zero_of_subset`). For the
"only if" half the notebook gives no argument; it is taken from the library (Lucas's theorem). -/
theorem odd_choose_iff_subset (A B : Finset ℕ) :
    ¬ 2 ∣ (binSum A).choose (binSum B) ↔ B ⊆ A := by
  rw [not_dvd_choose_iff_digits Nat.prime_two]
  simp only [binSum_digit]
  constructor
  · intro h i hi
    have := h i
    by_contra hiA
    simp [hi, hiA] at this
  · intro h i
    by_cases hi : i ∈ B
    · simp [hi, h hi]
    · simp [hi]

/-- **Notebook lines 3126–3129 (`page79.jpg`).** "No. of 'r's ≤ x for which `ˣC_r` is odd or `E_{ˣC_r} = 0`. This
is surely equal to all the r, where `r = 2^{p_1} + … + 2^{p_m}` … and `B ⊆ A` where `B = (p_1, …, p_m)`.
∴ No. of r = `ⁿC_0 + ⁿC_1 + ⁿC_2 + ⁿC_3 + … + ⁿC_n = 2ⁿ`."

The number of odd entries in row `x` of Pascal's triangle is `2` to the number of ones in the binary form of
`x`. This is **Glaisher's theorem** (J. W. L. Glaisher, 1899).

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The notebook's count: the `r` in question are the sums over the
subsets `B` of `A`, and there are `2ⁿ` subsets. It rests on `odd_choose_iff_subset`, one half of which the
notebook only asserts. -/
theorem card_odd_choose (A : Finset ℕ) :
    ((range (binSum A + 1)).filter (fun r => ¬ 2 ∣ (binSum A).choose r)).card = 2 ^ A.card := by
  have hset : (range (binSum A + 1)).filter (fun r => ¬ 2 ∣ (binSum A).choose r)
      = A.powerset.image binSum := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨_, hodd⟩
      obtain ⟨B, rfl⟩ := every_number r
      exact ⟨B, (odd_choose_iff_subset A B).mp hodd, rfl⟩
    · rintro ⟨B, hB, rfl⟩
      exact ⟨Nat.lt_succ_of_le (Finset.sum_le_sum_of_subset hB), (odd_choose_iff_subset A B).mpr hB⟩
  rw [hset, Finset.card_image_of_injective _ binSum_injective, Finset.card_powerset]

/-- The same count for a number `x`: `2 ^ n_x` odd entries. -/
theorem card_odd_choose_ones (x : ℕ) :
    ((range (x + 1)).filter (fun r => ¬ 2 ∣ x.choose r)).card = 2 ^ ones x := by
  obtain ⟨A, rfl⟩ := every_number x
  rw [ones_binSum]
  exact card_odd_choose A

/-- **Notebook line 3132 (`page80.jpg`).** "If `x = 2^q`, then `n = 1`. ∴ No. of r for which `ˣC_r` is unique and
odd `= 2^0 = 1` which is when `r = 0`. Thus, when `x = 2^q`, `ˣC_r` is even if `0 < r < x`."

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The notebook counts (one odd entry up to symmetry, and `r = 0` is
one); here the same fact is read off the condition `B ⊆ A` with `A` the single place `q`. -/
theorem even_choose_two_pow {q r : ℕ} (h0 : 0 < r) (h1 : r < 2 ^ q) : 2 ∣ (2 ^ q).choose r := by
  obtain ⟨B, rfl⟩ := every_number r
  have hx : binSum {q} = 2 ^ q := by simp [binSum]
  by_contra hodd
  rw [← hx, odd_choose_iff_subset, Finset.subset_singleton_iff] at hodd
  rcases hodd with rfl | rfl
  · simp [binSum] at h0
  · rw [hx] at h1
    exact lt_irrefl _ h1

/-! ## The middle coefficient (lines 3133–3138) -/

/-- **Notebook lines 3133–3138 (`page80.jpg`).** "When x is even then `E_{ˣC_{x/2}} = 2n_2 − n_1`. But
`x = 2 × x/2 = 2 × (2^{p_1} + … + 2^{p_n})` (say) `= 2^{p_1+1} + … + 2^{p_n+1}` ∴ `n_1 = n_2`
∴ `E_{ˣC_{x/2}} = 2n_1 − n_1 = n_1 = n`."

The power of 2 in the middle binomial coefficient `C(2r, r)` is the number of ones in the binary form of `r`.
(A known consequence of Kummer's theorem.)

*Faithfulness:* `FAITHFUL`. -/
theorem E_central (B : Finset ℕ) :
    multiplicity 2 ((2 * binSum B).choose (binSum B)) = B.card := by
  -- 2 × (2^{p_1} + … + 2^{p_n}) = 2^{p_1+1} + … + 2^{p_n+1}
  have hdouble : binSum (B.image (· + 1)) = 2 * binSum B := by
    unfold binSum
    rw [Finset.sum_image (fun a _ b _ h => Nat.succ_injective h), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [pow_succ, mul_comm]
  -- ∴ n_1 = n_2
  have hcard : (B.image (· + 1)).card = B.card :=
    Finset.card_image_of_injective _ Nat.succ_injective
  have hE := E_choose (A := B.image (· + 1)) (B := B) (C := B) (by rw [hdouble]; ring)
  rw [hdouble] at hE
  omega

/-- The same for a number `r`: `E_{C(2r, r)} = n_r`. -/
theorem E_central_ones (r : ℕ) : multiplicity 2 ((2 * r).choose r) = ones r := by
  obtain ⟨B, rfl⟩ := every_number r
  rw [ones_binSum]
  exact E_central B

/-- **Notebook line 3130 (`page79.jpg`).** "But ∵ `ˣC_r = ˣC_{x−r}`, So for `ˣC_r` to be unique, No. of
`r = 2^{n−1}`": the odd entries come in pairs `r`, `x − r`, so there are `2^{n−1}` odd entries with `r` below
the middle (`x > 0`).

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. Not said in the notebook: `x` must not be 0, and the middle entry
(for even `x`) is never odd, which is `E_central`. -/
theorem card_odd_choose_half (x : ℕ) (hx : 0 < x) :
    2 * ((range (x + 1)).filter (fun r => 2 * r < x ∧ ¬ 2 ∣ x.choose r)).card = 2 ^ ones x := by
  rw [← card_odd_choose_ones x]
  -- the odd entries below the middle and above the middle
  set L := (range (x + 1)).filter (fun r => 2 * r < x ∧ ¬ 2 ∣ x.choose r) with hL
  set U := (range (x + 1)).filter (fun r => x < 2 * r ∧ ¬ 2 ∣ x.choose r) with hU
  -- the middle entry is even
  have hmid : ∀ r, 2 * r = x → 2 ∣ x.choose r := by
    intro r hr
    subst hr
    have hr0 : 0 < r := by omega
    have hones : 0 < ones r := by
      have h1 := E_factorial_ones r
      have := Fact.mk Nat.prime_two
      have h2 := multiplicity_factorial_lt_of_ne_zero 2 (n := r) (by omega)
      omega
    by_contra hodd
    have := (multiplicity_two_eq_zero_iff (Nat.choose_pos (by omega))).mpr hodd
    rw [E_central_ones] at this
    omega
  have hunion : (range (x + 1)).filter (fun r => ¬ 2 ∣ x.choose r) = L ∪ U := by
    ext r
    simp only [hL, hU, Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨hr, hodd⟩
      rcases lt_trichotomy (2 * r) x with h | h | h
      · exact Or.inl ⟨hr, h, hodd⟩
      · exact absurd (hmid r h) hodd
      · exact Or.inr ⟨hr, h, hodd⟩
    · rintro (⟨hr, _, hodd⟩ | ⟨hr, _, hodd⟩) <;> exact ⟨hr, hodd⟩
  have hdisj : Disjoint L U := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [hL, hU, Finset.mem_filter] at h1 h2
    omega
  -- r ↦ x − r pairs them: ˣC_r = ˣC_{x−r}
  have hcard : U.card = L.card := by
    apply Finset.card_nbij' (fun r => x - r) (fun r => x - r)
    · intro r hr
      simp only [hL, hU, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr ⊢
      refine ⟨by omega, by omega, ?_⟩
      rw [Nat.choose_symm (by omega)]
      exact hr.2.2
    · intro r hr
      simp only [hL, hU, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr ⊢
      refine ⟨by omega, by omega, ?_⟩
      rw [Nat.choose_symm (by omega)]
      exact hr.2.2
    · intro r hr
      simp only [hU, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
      show x - (x - r) = r
      omega
    · intro r hr
      simp only [hL, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
      show x - (x - r) = r
      omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard]
  ring

/-! ## `n_{x+1}` in terms of `n_x` (lines 3140–3157; `page80.jpg`, left page) -/

theorem ones_two_mul (m : ℕ) : ones (2 * m) = ones m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  · have h := Nat.digits_add 2 (by norm_num) 0 m (by norm_num) (Or.inr hm.ne')
    rw [zero_add] at h
    simp [ones, h]

theorem ones_two_mul_add_one (m : ℕ) : ones (2 * m + 1) = ones m + 1 := by
  have h := Nat.digits_add 2 (by norm_num) 1 m (by norm_num) (Or.inl one_ne_zero)
  rw [add_comm] at h
  unfold ones
  rw [h, List.sum_cons, add_comm]

/-- **Notebook line 3143 (`page80.jpg`).** "If `x = 2^m − 1`, `n_{x+1} = n_{2^m} = 1`, `n_x = m`."

*Faithfulness:* `FAITHFUL`. -/
theorem ones_two_pow (m : ℕ) : ones (2 ^ m) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, mul_comm, ones_two_mul, ih]

/-- Second half of line 3143: `n_x = m` for `x = 2^m − 1`. -/
theorem ones_two_pow_sub_one (m : ℕ) : ones (2 ^ m - 1) = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    rw [h, ones_two_mul_add_one, ih]

/-- A number whose binary form ends in exactly `k` ones: `c`, then a 0, then `k` ones. In the notebook's
words (line 3145, with `k` there one less): "`p_m = 0, p_{m−1} = 1, …`" up to the place `k − 1`, and the next
place is higher than `k`. -/
def trail (k c : ℕ) : ℕ := 2 ^ (k + 1) * c + (2 ^ k - 1)

theorem trail_zero (c : ℕ) : trail 0 c = 2 * c := by simp [trail]

theorem trail_succ (k c : ℕ) : trail (k + 1) c = 2 * trail k c + 1 := by
  have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  simp only [trail, pow_succ]
  ring_nf
  omega

/-- **Notebook lines 3144–3157 (`page80.jpg`, left page).** "If `x = 2^{p_1} + … + 2^{p_m}`, i.e., `n_x = m`, then
if `p_m = 0, p_{m−1} = 1, … p_{m−k} = k` but `p_{m−k−1} > k + 1` then `n_{x+1} = n_x − k`. Proof: If `p_m > 0`,
then `x + 1 = 2^{p_1} + … + 2^{p_m} + 2^0` … Hence `n_{x+1} = m + 1 = n_x + 1`. If `p_m = 0, p_{m−1} > 1`, then
`x + 1 = 2^{p_1} + … + 2^{p_{m−1}} + 2^1` … ∴ `n_{x+1} = n_x`. Similarly if `p_m = 0, p_{m−1} = 1, p_{m−2} > 2`
then `n_{x+1} = n_x − 1` and so on."

Adding 1 to a number whose binary form ends in exactly `j` ones changes the number of ones by `1 − j`. With
`j = k + 1` this is the notebook's `n_{x+1} = n_x − k`.

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The notebook does `j = 0, 1, 2` "and so on"; here that is an
induction on `j`. -/
theorem ones_succ (j c : ℕ) : ones (trail j c + 1) + j = ones (trail j c) + 1 := by
  induction j with
  | zero => rw [trail_zero, ones_two_mul_add_one, ones_two_mul]
  | succ j ih =>
    rw [trail_succ, show 2 * trail j c + 1 + 1 = 2 * (trail j c + 1) by ring, ones_two_mul,
      ones_two_mul_add_one]
    omega

/-- The notebook's three cases, as written on the page: `p_m > 0` (`n_{x+1} = n_x + 1`); `p_m = 0`,
`p_{m−1} > 1` (`n_{x+1} = n_x`); `p_m = 0`, `p_{m−1} = 1`, `p_{m−2} > 2` (`n_{x+1} = n_x − 1`). -/
theorem ones_succ_cases (c : ℕ) :
    ones (2 * c + 1) = ones (2 * c) + 1 ∧
    ones (4 * c + 1 + 1) = ones (4 * c + 1) ∧
    ones (8 * c + 3 + 1) + 1 = ones (8 * c + 3) := by
  have h0 := ones_succ 0 c
  have h1 := ones_succ 1 c
  have h2 := ones_succ 2 c
  simp only [trail] at h0 h1 h2
  norm_num at h0 h1 h2
  exact ⟨by omega, by omega, by omega⟩

/-- **Notebook lines 3145–3146 as on the page:** `n_{x+1} = n_x − k` when the binary form of `x` ends in exactly
`k + 1` ones. -/
theorem ones_succ_diary (k c : ℕ) : ones (trail (k + 1) c + 1) + k = ones (trail (k + 1) c) := by
  have := ones_succ (k + 1) c
  omega

/-! ## `n_{x+2}` and `n_{x+3}` (lines 3161–3177; `page80.jpg`, right page) -/

/-- **Notebook lines 3161–3163 (`page80.jpg`).** "To find `n_{x+2}`, we get two cond. (i) if `p_m = 0`,
`p_{m−1} = 1`, … `p_{m−k} = k`, `p_{m−k−1} > k + 1` then `n_{x+2} = n_x + 1 − k` (Can be easily proved as before
so not shown)."

*Faithfulness:* `STATEMENT ONLY`. No proof in the notebook; proved from `ones_succ`. -/
theorem ones_add_two_i (k c : ℕ) : ones (trail (k + 1) c + 2) + k = ones (trail (k + 1) c) + 1 := by
  have := ones_succ k c
  rw [trail_succ, show 2 * trail k c + 1 + 2 = 2 * (trail k c + 1) + 1 by ring, ones_two_mul_add_one,
    ones_two_mul_add_one]
  omega

/-- **Notebook lines 3164–3165 (`page80.jpg`).** "(ii) if `p_m = 1`, `p_{m−1} = 2`, … `p_{m−k} = k + 1`,
`p_{m−k−1} > k + 2` then `n_{x+2} = n_x + 2 − k`."

**False as written** (the page has exactly this): `x = 2` (`p_m = 1`, `k = 0`) gives `n_4 = 1`, not
`n_2 + 2 = 3`. -/
theorem ones_add_two_ii_as_written_false : ones (2 + 2) ≠ ones 2 + 2 - 0 := by decide

/-- **Line 3165 corrected:** under the condition of (ii), `n_{x+2} = n_x − k`.

*Faithfulness:* `CORRECTED`. -/
theorem ones_add_two_ii (k c : ℕ) : ones (2 * trail (k + 1) c + 2) + k = ones (2 * trail (k + 1) c) := by
  have := ones_succ (k + 1) c
  rw [show 2 * trail (k + 1) c + 2 = 2 * (trail (k + 1) c + 1) by ring, ones_two_mul, ones_two_mul]
  omega

/-- **Notebook lines 3169–3171 (`page80.jpg`).** "To find `n_{x+3}`, we again get two cond. (i) If `p_m = 0`,
`p_{m−1} = 2`, … `p_{m−k} = k + 1`, `p_{m−k−1} > k + 2` then `n_{x+2} = n_x − k`" (the page writes `n_{x+2}` for
`n_{x+3}`).

*Faithfulness:* `STATEMENT ONLY`. No proof in the notebook. -/
theorem ones_add_three_i (k c : ℕ) : ones (4 * trail k c + 1 + 3) + k = ones (4 * trail k c + 1) := by
  have := ones_succ k c
  rw [show 4 * trail k c + 1 + 3 = 2 * (2 * (trail k c + 1)) by ring,
    show 4 * trail k c + 1 = 2 * (2 * trail k c) + 1 by ring, ones_two_mul, ones_two_mul,
    ones_two_mul_add_one, ones_two_mul]
  omega

/-- **Notebook lines 3172–3173 (`page80.jpg`).** "(ii) If `p_m = 1`, `p_{m−1} = 2`, …, `p_{m−k} = k + 1`,
`p_{m−k−1} > k + 2`, then `n_{x+2} = n_x + 1 − k`" (again `n_{x+2}` for `n_{x+3}`).

*Faithfulness:* `STATEMENT ONLY`. No proof in the notebook. -/
theorem ones_add_three_ii (k c : ℕ) :
    ones (2 * trail (k + 1) c + 3) + k = ones (2 * trail (k + 1) c) + 1 := by
  have := ones_succ k c
  rw [trail_succ, show 2 * (2 * trail k c + 1) + 3 = 2 * (2 * (trail k c + 1)) + 1 by ring,
    ones_two_mul_add_one, ones_two_mul, ones_two_mul, ones_two_mul_add_one]
  omega

/-! ## `⌊2^q + k` (lines 3177–3182; `page80.jpg`, right page) -/

/-- **Notebook lines 3177–3182 (`page80.jpg`).** "Cor. `E_{⌊2^q+k} = ^{2^q+k}Q_2 + ^{2^q+k}Q_4 + …`
`= 2^{q−1} + 2^{q−2} + … + 1 + ᵏQ_2 + ᵏQ_4 + … = 2^q − 1 + E_{⌊k} = E_{⌊2^q} + E_{⌊k}` (If `k < 2^q`)
`= E_{⌊k ⌊2^q}` ∴ `E_{⌊2^q+k} = E_{⌊2^q ⌊k}`."

*Faithfulness:* `FAITHFUL`. Each quotient of `2^q + k` is the quotient of `2^q` plus the quotient of `k`. -/
theorem E_two_pow_add {q k : ℕ} (hk : k < 2 ^ q) :
    multiplicity 2 (2 ^ q + k)! = multiplicity 2 (2 ^ q)! + multiplicity 2 k ! := by
  have h2 : (2 : ℕ) ^ q < 2 ^ (q + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [legendre Nat.prime_two (show 2 ^ q + k < 2 ^ (q + 1) by rw [pow_succ]; omega),
    legendre Nat.prime_two h2, legendre Nat.prime_two (lt_trans hk h2), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := (Finset.mem_Icc.mp hi).2
  exact Nat.add_div_of_dvd_right (pow_dvd_pow 2 hi')

/-- **Notebook line 3182 (`page80.jpg`).** "or `E_{⌊2^q+k / (⌊2^q ⌊k)} = 0` ∴ `^{2^q+k}C_k` is odd for any
whole no. value of q and `k < 2^q`."

*Faithfulness:* `FAITHFUL`. -/
theorem choose_two_pow_add_odd {q k : ℕ} (hk : k < 2 ^ q) : ¬ 2 ∣ (2 ^ q + k).choose k := by
  have := Fact.mk Nat.prime_two
  have hle : k ≤ 2 ^ q + k := by omega
  have hfac := Nat.choose_mul_factorial_mul_factorial hle
  rw [Nat.add_sub_cancel] at hfac
  have hm : multiplicity 2 (2 ^ q + k)! = multiplicity 2 ((2 ^ q + k).choose k)
      + multiplicity 2 k ! + multiplicity 2 (2 ^ q)! := by
    rw [← hfac, Nat.multiplicity_mul (mul_ne_zero (Nat.choose_pos hle).ne' (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _),
      Nat.multiplicity_mul (Nat.choose_pos hle).ne' (Nat.factorial_ne_zero _)]
  have hE := E_two_pow_add hk
  exact (multiplicity_two_eq_zero_iff (Nat.choose_pos hle)).mp (by omega)

end Rediscovery.V2.GeneralCase
