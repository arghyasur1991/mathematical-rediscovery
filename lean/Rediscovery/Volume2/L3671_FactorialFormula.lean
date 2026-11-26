import Mathlib
import Rediscovery.Volume1.Ch5_Sec4_FactorialRemainders
import Rediscovery.Volume1.Ch4_Sec5_7_Tendencies
import Rediscovery.Volume2.L3212_ProbabilityFunction

/-!
# Volume 2, lines 4162–4234 and 4249–4262: "Very important formula with derivation" (the remainder of `⌊(a−2)` for composite `a`); the formula for `ᵇC_a`

Notebook: `diary/volume_2/raw_research_notebook.md`. "potential" in the heading of line 4166 is struck out.
Before the boxed sum of line 4180 the page has "∴ k = b − n(B) =": the sum is `n(B)`.

**Order of writing** (this part of the notebook runs from the back of the book to the front):

1. lines 4249–4262 (`page104.jpg` left, lower half): the statement, the remainders `R_1, …, R_b`;
2. lines 4216–4234 (`page103.jpg` right): `R_{b/2} = a − 1`, the product of the remainders, the number `k`
   for two primes;
3. lines 4190–4212 (`page103.jpg` left): `k` as a product over a union; the coprime tendency by
   probability; the formula;
4. lines 4162–4187 (`page102.jpg` right): three primes; "Formula for ᵇC_a (with accuracy)".

## What the passage does

Volume 1 (§5.3) proved Wilson's theorem, `⌊(P−2) R_P = 1` for a prime `P`, by writing the numbers
`1, …, P − 1` as the remainders of the powers of a number whose n-function is `P − 1`. Here the same
argument is run for **any** `a = P₁^{e₁} … Pₙ^{eₙ}`, with the numbers coprime to `a` in place of
`1, …, P − 1`: their product leaves remainder `a − 1`, and from that the part of `⌊(a−2)` that is free of
the primes of `a` is found.

In modern terms: Gauss's generalization of Wilson's theorem (Disquisitiones, art. 78): the product of the
units modulo `a` is `−1` **when `a` has a primitive root** (`a = 4`, `pᵏ`, `2pᵏ`) and `+1` otherwise. The
notebook takes for granted that some `m` has a full R-series (`C_a` remainders). That is false for most
composite `a` (for `a = 8` or `15` no such `m` exists), and then the result fails
(`product_coprime_eight`). With the assumption stated, the notebook's argument is complete except for one
step (`half_remainder`).

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `m → a ∈ P` | `m` and `a` are coprime | `Nat.Coprime m a` |
| `C_a` | coprime tendency of `a` (Euler's totient) | `C a` (Volume 1) |
| `R_n`, written `(n)` on page 103 | remainder of `mⁿ` on division by `a` | `Rn m a n = m ^ n % a` (Volume 1) |
| `ᵐN_a` | the n-function: the number of remainders in the R-series of `m` | — |
| `ᵐN_a = b = C_a` | the R-series of `m` has all `C_a` remainders | `FullSeries m a` |
| `⌊x` | factorial | `x !` |
| `k` (page 103 right) | product of the numbers from 1 to `a − 1` not coprime to `a` | `nonCoprimeProd a` |
| `A_r`, `B = A₁ ∪ … ∪ Aₙ` | multiples of `P_r`; their union | filters of `Finset.Icc` |
| `ᵇC_a` | how many of `1, …, b` are coprime to `a` | `partialC b a` (Volume 1) |
-/

open Finset Nat

namespace Rediscovery.V2.FactorialFormula

open Rediscovery.V1 Rediscovery.V1.Ch4 Rediscovery.V1.Ch5

/-! ## The remainders `R_1, …, R_b` (page 104 left) -/

/-- **Notebook lines 4254–4259 (page 104 left) and 3724 (page 103 right): "ᵐN_a = b" with `b = C_a`.** The
R-series of `m` with respect to `a` has `C_a` remainders: `m^{C_a}` leaves remainder 1 and no earlier power
does. In modern terms: `m` is a primitive root modulo `a`.

The notebook does not state this as a condition; it writes "the maximum no. of remainders R-series of m can
have is C_a. This ᵐS contains all nos. from 1 to a−1 such that all are coprime to a", as if the maximum
were always attained. -/
def FullSeries (m a : ℕ) : Prop := m ^ C a % a = 1 ∧ ∀ j, 0 < j → j < C a → m ^ j % a ≠ 1

variable {m a : ℕ}

/-- A number with a full R-series is coprime to `a`. -/
theorem coprime_of_fullSeries (ha : 2 < a) (h : FullSeries m a) : Nat.Coprime m a := by
  have hb : 0 < C a := C_pos (by omega)
  have hd1 : Nat.gcd m a ∣ m ^ C a := dvd_trans (Nat.gcd_dvd_left m a) (dvd_pow_self m hb.ne')
  have hd2 : Nat.gcd m a ∣ m ^ C a % a := (Nat.dvd_mod_iff (Nat.gcd_dvd_right m a)).mpr hd1
  rw [h.1] at hd2
  exact Nat.dvd_one.mp hd2

/-- A remainder of a power of a number coprime to `a` is coprime to `a`. -/
theorem coprime_pow_mod (hm : Nat.Coprime m a) (i : ℕ) : Nat.Coprime (m ^ i % a) a := by
  have h : Nat.Coprime a (m ^ i) := (Nat.Coprime.pow_left i hm).symm
  unfold Nat.Coprime at h ⊢
  rw [← Nat.gcd_rec]
  exact h

/-- **Notebook lines 4254–4258 (page 104 left).** "We know if m → a ∈ P, then maximum no. of remainders
R-series of m can have is C_a": the remainders of the powers of `m` are all coprime to `a` and below `a`,
so there are at most `C_a` of them.

*Faithfulness: STATEMENT ONLY ("we know": Volume 1, §2.9, where it is used for Euler's theorem).* -/
theorem remainders_le (ha : 1 < a) (hm : Nat.Coprime m a) (n : ℕ) :
    ((range n).image fun i => m ^ i % a).card ≤ C a := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact mem_coprimeSet.mpr ⟨Nat.mod_lt _ (by omega), coprime_pow_mod hm i⟩

/-- A repeated remainder forces an earlier power to leave remainder 1 (Volume 1, page 8, for a modulus
coprime to `m` in place of a prime). -/
theorem repeat_gives_one (ha : 1 < a) (hm : Nat.Coprime m a) {i j : ℕ} (hij : i < j)
    (h : m ^ j % a = m ^ i % a) : m ^ (j - i) % a = 1 := by
  have h1 : m ^ (j - i) * m ^ i ≡ 1 * m ^ i [MOD a] := by
    rw [← pow_add, Nat.sub_add_cancel hij.le, one_mul]
    exact h
  have hcop : Nat.Coprime a (m ^ i) := (Nat.Coprime.pow_left i hm).symm
  have h2 : m ^ (j - i) ≡ 1 [MOD a] := Nat.ModEq.cancel_right_of_coprime hcop h1
  rw [Nat.ModEq, Nat.mod_eq_of_lt ha] at h2
  exact h2

/-- For a full R-series, `mᵏ` leaves remainder 1 only when `C_a` is a factor of `k`. -/
theorem dvd_of_pow_mod_eq_one (ha : 2 < a) (h : FullSeries m a) {k : ℕ} (hk : m ^ k % a = 1) :
    C a ∣ k := by
  have hb : 0 < C a := C_pos (by omega)
  have hsplit : m ^ k % a = m ^ (k % C a) % a := by
    conv_lhs => rw [← Nat.div_add_mod k (C a), pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod, h.1, one_pow, Nat.mod_eq_of_lt (by omega : 1 < a), one_mul,
      Nat.mod_mod]
  rw [hsplit] at hk
  by_contra hnd
  have hpos : 0 < k % C a := Nat.pos_of_ne_zero fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
  exact h.2 _ hpos (Nat.mod_lt _ hb) hk

/-- **Notebook lines 4258–4259 (page 104 left).** "This ᵐS contains all nos. from 1 to a−1 such that all are
coprime to a. Again, let the remainders be R_1, R_2, …, R_b where b = C_a": for a full R-series, the
remainders `R_1, …, R_b` are exactly the numbers below `a` coprime to `a`, each once.

*Faithfulness: FAITHFUL, DETAIL ADDED (they are distinct, by the cancellation of Volume 1, page 8; `b`
distinct numbers among the `b` coprime ones are all of them).* -/
theorem remainders_eq_coprimeSet (ha : 2 < a) (h : FullSeries m a) :
    ((Icc 1 (C a)).image fun i => m ^ i % a) = coprimeSet a
      ∧ Set.InjOn (fun i => m ^ i % a) (Icc 1 (C a) : Finset ℕ) := by
  have hm := coprime_of_fullSeries ha h
  have hinj : Set.InjOn (fun i => m ^ i % a) (Icc 1 (C a) : Finset ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    simp only at hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact h.2 (j - i) (by omega) (by omega) (repeat_gives_one (by omega) hm hlt hij.symm)
    · exact h.2 (i - j) (by omega) (by omega) (repeat_gives_one (by omega) hm hlt hij)
  refine ⟨?_, hinj⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact mem_coprimeSet.mpr ⟨Nat.mod_lt _ (by omega), coprime_pow_mod hm i⟩
  · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Nat.add_sub_cancel]
    exact le_of_eq rfl

/-- **Notebook line 4260 (page 104 left).** "∴ (R_1 R_2 … R_b) R_a = R_{1+2+3+…+b} = R_{b(b+1)/2}": the
product of the numbers coprime to `a` leaves the remainder of `m^{1+2+…+b}`.

*Faithfulness: FAITHFUL (Volume 1's rule for a product of remainders, §2.4).* -/
theorem product_coprime_eq_Rn (ha : 2 < a) (h : FullSeries m a) :
    (∏ x ∈ coprimeSet a, x) % a = Rn m a (∑ i ∈ Icc 1 (C a), i) := by
  obtain ⟨himg, hinj⟩ := remainders_eq_coprimeSet ha h
  rw [← himg, Finset.prod_image hinj]
  exact prod_Rn m a (Icc 1 (C a))

/-- **Notebook line 4262 (page 104 left).** "Now b is even. ∴ (b(b+1)/2) R_b = b/2".

*Faithfulness: FAITHFUL.* -/
theorem half_exponent {b : ℕ} (hb : Even b) (hb0 : 0 < b) : b * (b + 1) / 2 % b = b / 2 := by
  obtain ⟨c, rfl⟩ := hb
  have e1 : (c + c) * (c + c + 1) / 2 = (c + c) * c + c := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    ring
  have e2 : (c + c) / 2 = c := by omega
  rw [e1, e2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-! ## `R_{b/2} = a − 1` and the product of the remainders (page 103 right) -/

/-- **Notebook line 4216 (page 103 right).** "Now R_{b/2} = a − 1 (∵ ᵐN_a = b ⇒ R_{b/2} = a − 1)".

**Gap in the notebook.** For a prime modulus Volume 1 has this (§2.4: `R² = 1` gives `R = 1` or `P − 1`).
For a composite `a` that reason fails: `R² ≡ 1` has other solutions (`3² ≡ 1 (mod 8)`). The step is still
true here, for another reason: `a − 1` is coprime to `a`, so it is itself one of the remainders, `R_j`; its
square leaves 1, so `C_a` divides `2j`; and `j = C_a` would make `a − 1 = 1`.

*Faithfulness: GAP FILLED (from the notebook's own facts: the remainders are all the coprime numbers).* -/
theorem half_remainder (ha : 2 < a) (h : FullSeries m a) : m ^ (C a / 2) % a = a - 1 := by
  obtain ⟨himg, _⟩ := remainders_eq_coprimeSet ha h
  have hb : 0 < C a := C_pos (by omega)
  obtain ⟨c, hc⟩ := C_even ha
  -- a − 1 is coprime to a, so it is some R_j
  have hmem : a - 1 ∈ coprimeSet a := by
    refine mem_coprimeSet.mpr ⟨by omega, ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
    simp
  rw [← himg] at hmem
  obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hmem
  rw [Finset.mem_Icc] at hj
  -- R_j² leaves remainder 1
  have hsq : m ^ (2 * j) % a = 1 := by
    rw [mul_comm, pow_mul, Nat.pow_mod, hjeq]
    have e : (a - 1) ^ 2 = a * (a - 2) + 1 := by
      obtain ⟨n, rfl⟩ : ∃ n, a = n + 2 := ⟨a - 2, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [show n + 2 - 1 = n + 1 by omega]
      ring
    rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hdvd := dvd_of_pow_mod_eq_one ha h hsq
  -- so j = b/2 or j = b
  obtain ⟨q, hq⟩ := hdvd
  have hq2 : q < 3 := by
    by_contra hcon
    have : C a * 3 ≤ C a * q := Nat.mul_le_mul_left _ (Nat.le_of_not_lt hcon)
    omega
  have hj2 : j = c ∨ j = C a := by
    interval_cases q
    · omega
    · left; omega
    · right; omega
  rcases hj2 with hjc | hjb
  · rw [show C a / 2 = c by omega, ← hjc]
    exact hjeq
  · exfalso
    rw [hjb, h.1] at hjeq
    omega

/-- **Notebook line 4220 (page 103 right).** "∴ (R_1 R_2 … R_b) = (a − 1)" (remainders written in
brackets): the product of the numbers below `a` coprime to `a` leaves remainder `a − 1`, **for an `a > 2`
that has a number with a full R-series**.

In modern terms: Gauss's generalization of Wilson's theorem, in the case where a primitive root exists.

*Faithfulness: CORRECTED (the condition `FullSeries m a` is added: see `product_coprime_eight`). With it the
proof is the notebook's: the three lines before this one.* -/
theorem product_coprime (ha : 2 < a) (h : FullSeries m a) : (∏ x ∈ coprimeSet a, x) % a = a - 1 := by
  have hb : 0 < C a := C_pos (by omega)
  have heven := C_even ha
  rw [product_coprime_eq_Rn ha h]
  unfold Rn
  have hsum : ∑ i ∈ Icc 1 (C a), i = C a * (C a + 1) / 2 := by
    have := sum_Icc_id_mul_two (C a)
    omega
  -- m^(b(b+1)/2) leaves the remainder of m^(b/2)
  have hred : ∀ k, m ^ k % a = m ^ (k % C a) % a := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k (C a), pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod, h.1, one_pow, Nat.mod_eq_of_lt (by omega : 1 < a), one_mul,
      Nat.mod_mod]
  rw [hsum, hred, half_exponent heven hb]
  exact half_remainder ha h

/-- **The condition is needed.** For `a = 8` the numbers coprime to 8 are `1, 3, 5, 7`; their product is
`105 = 8·13 + 1`, remainder 1, not `a − 1 = 7`. (No `m` has a full R-series for 8: every odd square leaves
remainder 1.) -/
theorem product_coprime_eight : (∏ x ∈ coprimeSet 8, x) % 8 = 1 := by decide

/-- For `a = 8` there is no number with a full R-series. -/
theorem no_fullSeries_eight (m : ℕ) : ¬ FullSeries m 8 := by
  rintro ⟨h1, h2⟩
  have hC : C 8 = 4 := by decide
  rw [hC] at h1 h2
  have h3 := h2 2 (by norm_num) (by norm_num)
  rw [Nat.pow_mod] at h1 h3
  have hlt : m % 8 < 8 := Nat.mod_lt _ (by norm_num)
  interval_cases m % 8 <;> simp_all

/-- **Notebook lines 4222–4224 (page 103 right).** "k is the product of all nos. from 1 to a−1 which are
not coprime to a." -/
def nonCoprimeProd (a : ℕ) : ℕ := ∏ x ∈ (Icc 1 (a - 1)).filter (fun x => ¬ Nat.Coprime x a), x

/-- The coprime set as a part of `1, …, a − 1` (for `a ≠ 1`). -/
theorem coprimeSet_eq_filter_Icc (ha : 1 < a) :
    coprimeSet a = (Icc 1 (a - 1)).filter fun x => Nat.Coprime x a := by
  rw [coprimeSet_eq_filter_Ioo (by omega)]
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc]
  omega

/-- **Notebook lines 4222–4223 (page 103 right).** "Now, R_1 to R_b contains all nos. from 1 to a−1 which are
coprime to a. ∴ Π(R_n) = ⌊(a−1)/k": `⌊(a−1)` is the product of the coprime numbers times `k`.

*Faithfulness: FAITHFUL.* -/
theorem factorial_split (ha : 1 < a) : (a - 1)! = (∏ x ∈ coprimeSet a, x) * nonCoprimeProd a := by
  rw [factorial_eq_prod, coprimeSet_eq_filter_Icc ha]
  exact (Finset.prod_filter_mul_prod_filter_not _ _ _).symm

/-! ## The formula (page 103 left) -/

/-- The product of the numbers coprime to `a` other than `a − 1`. -/
def coprimeProdBelow (a : ℕ) : ℕ := ∏ x ∈ (coprimeSet a).erase (a - 1), x

/-- `⌊(a−2) = (product of the coprime numbers below a − 1) · k`. -/
theorem factorial_sub_two_split (ha : 2 < a) : (a - 2)! = coprimeProdBelow a * nonCoprimeProd a := by
  have hmem : a - 1 ∈ coprimeSet a := by
    refine mem_coprimeSet.mpr ⟨by omega, ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
    simp
  have h1 := factorial_split (a := a) (by omega)
  rw [← Finset.mul_prod_erase _ _ hmem, show a - 1 = (a - 2) + 1 by omega, Nat.factorial_succ] at h1
  have h2 : (a - 2 + 1) * (a - 2)! = (a - 2 + 1) * (coprimeProdBelow a * nonCoprimeProd a) := by
    rw [h1, show a - 2 + 1 = a - 1 by omega]
    unfold coprimeProdBelow
    ring
  exact Nat.eq_of_mul_eq_mul_left (by omega) h2

/-- **Notebook lines 4203–4204 (page 103 left).** "Anyway, so (⌊(a−1)/(k·…)) = (a − 1) or (⌊(a−2)/(k·…)) R_a
= 1": the part of `⌊(a−2)` made of the numbers coprime to `a` leaves remainder 1. For a prime `a` this is
Volume 1's `⌊(P−2) R_P = 1`.

*Faithfulness: FAITHFUL (given the product of the coprime numbers; `a − 1` is cancelled, which is allowed
because it is coprime to `a`).* -/
theorem coprimeProdBelow_mod (ha : 2 < a) (h : FullSeries m a) : coprimeProdBelow a % a = 1 := by
  have hmem : a - 1 ∈ coprimeSet a := by
    refine mem_coprimeSet.mpr ⟨by omega, ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
    simp
  have hprod := product_coprime ha h
  rw [← Finset.mul_prod_erase _ _ hmem] at hprod
  have h1 : (a - 1) * coprimeProdBelow a ≡ (a - 1) * 1 [MOD a] := by
    unfold Nat.ModEq coprimeProdBelow
    rw [hprod, mul_one, Nat.mod_eq_of_lt (by omega)]
  have hcop : Nat.Coprime a (a - 1) := (mem_coprimeSet.mp hmem).2.symm
  have h2 := Nat.ModEq.cancel_left_of_coprime hcop h1
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < a)] at h2
  exact h2

/-- **Notebook lines 4249–4252 (page 104 left) and lines 4205–4212 (page 103 left), the "Very important
formula".** "If a = P₁^{e₁} · P₂^{e₂} … Pₙ^{eₙ} then to find (⌊(a−2)/k) R_a where for any 1 ≤ r ≤ n,
P_r ≠ F(⌊(a−2)/k) … ∵ R.H.S = 1, hence L.H.S must not have any multiples of P₁ to Pₙ ∴ (⌊(a−2)/k) R_a =
(Π(B_r)/k₁) R_a where for any 1 ≤ r ≤ n, P_r ≠ F(L.H.S), ≠ F(R.H.S)".

Read: divide out of `⌊(a−2)` all its factors `P₁, …, Pₙ`; what is left leaves the same remainder as the
product of the numbers not coprime to `a` with *their* factors `P₁, …, Pₙ` divided out. Here in the general
form: for **any** common divisor `d` (in particular the full part made of the primes of `a`),
`⌊(a−2)/d` and `k/d` leave the same remainder.

**Needs a number with a full R-series** (`formula_fails_eight`).

*Faithfulness: CORRECTED (the condition). Proof as in the notebook: `⌊(a−2) = u·k` with `u` leaving
remainder 1.* -/
theorem very_important_formula (ha : 2 < a) (h : FullSeries m a) {d : ℕ} (hd : d ∣ nonCoprimeProd a) :
    (a - 2)! / d % a = nonCoprimeProd a / d % a := by
  rw [factorial_sub_two_split ha, Nat.mul_div_assoc _ hd, Nat.mul_mod, coprimeProdBelow_mod ha h,
    one_mul, Nat.mod_mod]

/-- **The formula fails without the condition.** `a = 8`: `⌊6 = 720`, `k = 2·4·6 = 48`; dividing both by
their full power of 2, `16`: `45` leaves remainder 5 and `3` leaves remainder 3. -/
theorem formula_fails_eight :
    nonCoprimeProd 8 = 48 ∧ (8 - 2)! / 16 % 8 = 5 ∧ nonCoprimeProd 8 / 16 % 8 = 3 := by
  decide

/-! ## The number `k` for two primes (page 103 right) -/

/-- The product of the multiples of `p` among `1, …, a − 1`, when `p` divides `a`:
"(P₁ · 2P₁ … (a − P₁))" `= P₁^{a/P₁ − 1} ⌊(a/P₁ − 1)`. -/
theorem prod_multiples {p : ℕ} (hp : 0 < p) (hpa : p ∣ a) (ha : 0 < a) :
    ∏ x ∈ (Icc 1 (a - 1)).filter (fun x => p ∣ x), x = p ^ (a / p - 1) * (a / p - 1)! := by
  obtain ⟨q, rfl⟩ := hpa
  have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
  rw [Nat.mul_div_cancel_left q hp]
  have himg : (Icc 1 (p * q - 1)).filter (fun x => p ∣ x) = (Icc 1 (q - 1)).image fun j => p * j := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, j, rfl⟩
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · exact Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
      · have : p * j < p * q := by omega
        have := Nat.lt_of_mul_lt_mul_left this
        omega
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hp h1, ?_⟩, dvd_mul_right p j⟩
      have : p * j ≤ p * (q - 1) := Nat.mul_le_mul_left p h2
      have e : p * (q - 1) = p * q - p := Nat.mul_sub_one p q ▸ rfl
      omega
  rw [himg, Finset.prod_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hp hxy),
    Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
    ← factorial_eq_prod]

/-- **Notebook lines 4226–4229 (page 103 right).** "Now, we know, if n = 2, then
k = (P₁ · 2P₁ … (a − P₁))(P₂ · 2P₂ … (a − P₂))/(P₁P₂, 2P₁P₂, …, (a − P₁P₂))
= P₁^{a/P₁ − 1} P₂^{a/P₂ − 1} ⌊(a/P₁ − 1) ⌊(a/P₂ − 1) / [(P₁P₂)^{a/(P₁P₂) − 1} ⌊(a/(P₁P₂) − 1)]".
Multiplied out. `P₁`, `P₂` are the two different primes of `a`.

In modern terms: inclusion and exclusion for a product ("This is same as in set theory", line 4232).

*Faithfulness: FAITHFUL.* -/
theorem k_two_primes {P₁ P₂ : ℕ} (h1 : P₁.Prime) (h2 : P₂.Prime) (hne : P₁ ≠ P₂)
    (hfac : a.primeFactors = {P₁, P₂}) :
    nonCoprimeProd a * ((P₁ * P₂) ^ (a / (P₁ * P₂) - 1) * (a / (P₁ * P₂) - 1)!)
      = (P₁ ^ (a / P₁ - 1) * (a / P₁ - 1)!) * (P₂ ^ (a / P₂ - 1) * (a / P₂ - 1)!) := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hfac
    exact (Finset.insert_ne_empty _ _) hfac.symm
  have hP1 : P₁ ∣ a := (Nat.mem_primeFactors.mp (by rw [hfac]; simp)).2.1
  have hP2 : P₂ ∣ a := (Nat.mem_primeFactors.mp (by rw [hfac]; simp)).2.1
  have hcop : Nat.Coprime P₁ P₂ := (Nat.coprime_primes h1 h2).mpr hne
  have hP12 : P₁ * P₂ ∣ a := hcop.mul_dvd_of_dvd_of_dvd hP1 hP2
  -- not coprime to a: a multiple of P₁ or of P₂
  have hnot : ∀ x, ¬ Nat.Coprime x a ↔ (P₁ ∣ x ∨ P₂ ∣ x) := by
    intro x
    rw [Nat.Prime.not_coprime_iff_dvd]
    constructor
    · rintro ⟨p, hp, hpx, hpa⟩
      have hmem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩
      rw [hfac, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact Or.inl hpx
      · exact Or.inr hpx
    · rintro (h | h)
      · exact ⟨P₁, h1, h, hP1⟩
      · exact ⟨P₂, h2, h, hP2⟩
  have hunion : (Icc 1 (a - 1)).filter (fun x => ¬ Nat.Coprime x a)
      = (Icc 1 (a - 1)).filter (fun x => P₁ ∣ x) ∪ (Icc 1 (a - 1)).filter (fun x => P₂ ∣ x) := by
    rw [← Finset.filter_or]
    exact Finset.filter_congr fun x _ => hnot x
  have hinter : (Icc 1 (a - 1)).filter (fun x => P₁ ∣ x) ∩ (Icc 1 (a - 1)).filter (fun x => P₂ ∣ x)
      = (Icc 1 (a - 1)).filter (fun x => P₁ * P₂ ∣ x) := by
    rw [← Finset.filter_and]
    exact Finset.filter_congr fun x _ =>
      ⟨fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2,
        fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩⟩
  have hpos : 0 < a := Nat.pos_of_ne_zero ha0
  unfold nonCoprimeProd
  rw [hunion, ← prod_multiples (Nat.mul_pos h1.pos h2.pos) hP12 hpos, ← hinter,
    Finset.prod_union_inter, prod_multiples h1.pos hP1 hpos, prod_multiples h2.pos hP2 hpos]

/-! ## The coprime tendency by probability (page 103 left) -/

/-- **Notebook lines 4194–4201 (page 103 left).** "Obviously, P(B) = 1 − (1 − P(A₁))(1 − P(A₂)) … (1 − P(Aₙ));
n(B)/a = 1 − (1 − n(A₁)/a)(1 − n(A₂)/a) … (1 − n(Aₙ)/a); 1 − C_a/a = 1 − (1 − (a/P₁)/a)(1 − (a/P₂)/a) …
(1 − (a/Pₙ)/a) or C_a/a = ((P₁ − 1)/P₁)((P₂ − 1)/P₂) … ((Pₙ − 1)/Pₙ)".

The result is Euler's product for the totient, proved in Volume 1 (§4.4) by another route. Here it is
obtained from rule 2 of the "Probability Function" (line 3761), which needs the events "divisible by `P_r`"
to be independent; the notebook says "Obviously". They are independent, because the product of the primes
divides `a` (`divisibility_independent` shows it for two primes), but that is the whole content of the
proof and it is not given.

*Faithfulness: STATEMENT ONLY (Volume 1's own result, `CR_eq_prod_primeFactors`).* -/
theorem coprime_ratio (ha : a ≠ 0) :
    (C a : ℚ) / a = ∏ p ∈ a.primeFactors, (((p : ℚ) - 1) / p) := by
  have h := CR_eq_prod_primeFactors ha
  unfold CR at h
  rw [h]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp0 : (p : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  field_simp

/-- **Notebook lines 4166–4178.** "Let a = P₁^{e₁} P₂^{e₂} … Pₙ^{eₙ} and k = ᵇC_a … Let A_r = multiples of
P_r ≤ b … Now n(A_r) = [b/P_r]": the number of multiples of `P` among `1, …, b` is the whole part of `b/P`.

*Faithfulness: STATEMENT ONLY (library).* -/
theorem card_multiples_le (b p : ℕ) : ((Icc 1 b).filter fun x => p ∣ x).card = b / p := by
  have h := Nat.Ioc_filter_dvd_card_eq_div b p
  have e : Finset.Ioc 0 b = Icc 1 b := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [e] at h
  exact h

/-- **The independence the notebook takes as obvious**, for two primes: among `1, …, a`, when `P₁P₂`
divides `a`, the probability of "divisible by both" is the product of the two probabilities. -/
theorem divisibility_independent {P₁ P₂ : ℕ} (h1 : P₁.Prime) (h2 : P₂.Prime) (hne : P₁ ≠ P₂)
    (hdvd : P₁ * P₂ ∣ a) (ha : 0 < a) :
    Probability.Pf1 (fun x => P₁ ∣ x ∧ P₂ ∣ x) (Icc 1 a)
      = Probability.Pf1 (fun x => P₁ ∣ x) (Icc 1 a) * Probability.Pf1 (fun x => P₂ ∣ x) (Icc 1 a) := by
  have hcop : Nat.Coprime P₁ P₂ := (Nat.coprime_primes h1 h2).mpr hne
  have hboth : (Icc 1 a).filter (fun x => P₁ ∣ x ∧ P₂ ∣ x) = (Icc 1 a).filter (fun x => P₁ * P₂ ∣ x) :=
    Finset.filter_congr fun x _ =>
      ⟨fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2,
        fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩⟩
  unfold Probability.Pf1
  rw [hboth, card_multiples_le, card_multiples_le, card_multiples_le, Nat.card_Icc, Nat.add_sub_cancel]
  obtain ⟨q, rfl⟩ := hdvd
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · subst h0; simp at ha
    · exact h0
  rw [Nat.mul_div_cancel_left q (Nat.mul_pos h1.pos h2.pos),
    show P₁ * P₂ * q / P₁ = P₂ * q by rw [mul_assoc]; exact Nat.mul_div_cancel_left _ h1.pos,
    show P₁ * P₂ * q / P₂ = P₁ * q by
      rw [mul_comm P₁ P₂, mul_assoc]; exact Nat.mul_div_cancel_left _ h2.pos]
  have hP1 : (P₁ : ℚ) ≠ 0 := by exact_mod_cast h1.ne_zero
  have hP2 : (P₂ : ℚ) ≠ 0 := by exact_mod_cast h2.ne_zero
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  push_cast
  field_simp

/-! ## "Formula for ᵇC_a (with accuracy)" (lines 4166–4187; page 102 right) -/

/-- **Notebook lines 4176–4177.** "and B = A₁ ∪ A₂ ∪ … Aₙ. So n(B) = b − k": the numbers up to `b` that are
not coprime to `a` number `b − ᵇC_a`.

*Faithfulness: FAITHFUL.* -/
theorem card_not_coprime (b a : ℕ) :
    ((Icc 1 b).filter fun x => ¬ Nat.Coprime x a).card = b - partialC b a := by
  have h := Finset.card_filter_add_card_filter_not (s := Icc 1 b) (fun x => Nat.Coprime x a)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  unfold partialC
  omega

/-- **Notebook line 4180, for two primes.** "n(B) = Σ_{k=1}^{n} (Σ (−1)^{k−1} [b/(P_{m₁} P_{m₂} … P_{m_k})])":
for two primes, `n(B) = [b/P₁] + [b/P₂] − [b/(P₁P₂)]`.

In modern terms: the principle of inclusion and exclusion (da Silva 1854, Sylvester 1883), as Legendre used
it for counting.

*Faithfulness: FAITHFUL for `n = 2`. The general formula is not formalized (the library has it as
`Finset.inclusion_exclusion_card_biUnion`).* -/
theorem card_union_two_primes {P₁ P₂ : ℕ} (h1 : P₁.Prime) (h2 : P₂.Prime) (hne : P₁ ≠ P₂) (b : ℕ) :
    ((Icc 1 b).filter fun x => P₁ ∣ x ∨ P₂ ∣ x).card + b / (P₁ * P₂) = b / P₁ + b / P₂ := by
  have hcop : Nat.Coprime P₁ P₂ := (Nat.coprime_primes h1 h2).mpr hne
  have hinter : (Icc 1 b).filter (fun x => P₁ ∣ x) ∩ (Icc 1 b).filter (fun x => P₂ ∣ x)
      = (Icc 1 b).filter (fun x => P₁ * P₂ ∣ x) := by
    rw [← Finset.filter_and]
    exact Finset.filter_congr fun x _ =>
      ⟨fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2,
        fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩⟩
  have h := Finset.card_union_add_card_inter ((Icc 1 b).filter fun x => P₁ ∣ x)
    ((Icc 1 b).filter fun x => P₂ ∣ x)
  rw [hinter, ← Finset.filter_or, card_multiples_le, card_multiples_le, card_multiples_le] at h
  exact h

/-- **Notebook lines 4184–4187.** "If P₁P₂ … Pₙ = F(b) then, k = b(1 − 1/P₁)(1 − 1/P₂) … (1 − 1/Pₙ)": the
count `ᵇC_a` is exactly `b Π(1 − 1/P_r)` when `b` is a multiple of the product of the primes of `a`.

**This is the right condition.** Volume 1 (§4.5–4.7) claimed exactness for `b` a multiple of `a/HCF(a, C_a)`,
which is false (first failure at `a = 1155`); the formalization of Volume 1 replaced that condition by this
one. Here the notebook states it itself.

*Faithfulness: STATEMENT ONLY here (stated after the inclusion-exclusion sum, without the step). It is
Volume 1's `partialC_exact_of_prod_primes_dvd`.* -/
theorem partial_coprime_exact (ha : a ≠ 0) {b : ℕ} (h : (∏ p ∈ a.primeFactors, p) ∣ b) :
    (partialC b a : ℚ) = b * ∏ p ∈ a.primeFactors, (1 - 1 / (p : ℚ)) := by
  rw [partialC_exact_of_prod_primes_dvd ha h, partialEstimate, CR_eq_prod_primeFactors ha]

end Rediscovery.V2.FactorialFormula
