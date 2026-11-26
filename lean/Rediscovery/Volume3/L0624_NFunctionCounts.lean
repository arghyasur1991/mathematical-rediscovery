import Mathlib
import Rediscovery.Volume1.Defs
import Rediscovery.Volume1.Ch4_Sec3_4_CoprimeTendency
import Rediscovery.Volume1.Ch4_Sec5_7_Tendencies

/-!
# Volume 3, lines 726–774: how many numbers below `P` have an n-function dividing a given factor of `P − 1`;
and "Factor theorem on Complex no. system"

Notebook: `diary/volume_3/advanced_mathematics.md` lines 726–774: both pages of `diary3/page17.jpg`. On the
page the exponent of 2 is `n`, the sentence of line 732 is "Now we know that no. of m < P for ᵐN_P = n is
C_n", line 757 has "= F", and the factor theorem of line 774 has one arrow only.

"Not necessary" is written at the top of the page with an arrow, and a line is drawn round the working of
lines 726–763: it is the notebook's own remark on that working, which lines 765–768 replace by a shorter
argument. The passage stands between two parts of Chapter 2. It returns to the n-function of Volume 1 (`ᵐN_P`,
the least `n > 0` with `mⁿ` leaving remainder 1 on division by `P`; in modern terms the multiplicative order
of `m` modulo `P`) and counts:

* the numbers `m < P` with `ᵐN_P = F((P−1)/2)` are `(P−1)/2` in number, and so are the others;
* for a prime `P₁ = F(P−1)`: the numbers with `ᵐN_P = F((P−1)/P₁)` are `(P−1)/P₁` in number;
* in general, for `k = F(P−1)`: the numbers with `ᵐN_P = F(k)` are `k` in number.

In modern terms: the congruence `x^k ≡ 1 (mod P)` has exactly `k` solutions when `k` divides `P − 1`
(Lagrange 1770; Gauss, *Disquisitiones* art. 52–54). The first count is the statement that half of the
numbers below `P` are quadratic residues (Euler).

**What the passage takes for granted.** "Now we hold that no. of m < P for ᵐN_P = k is C_k" (line 732):
the number of `m` with a given n-function `k` is the coprime tendency (totient) of `k`. The notebook does
not prove this here; Volume 2 (lines 4715–4723) argues for it together with the existence of a number whose
n-function is `P − 1`, and that argument has a gap (see the Volume 2 file `L4128_PrimitiveRoot.lean`). Here
it is proved from the library (the non-zero residues modulo a prime form a cyclic group). **So this passage
does not close the Volume 1 gap** (the existence of a primitive root); it uses the same unproved fact.

| Notebook | Meaning | Lean |
|---|---|---|
| `ᵐN_P` | the n-function (Volume 1, §2.3) | `nFn m P` |
| `C_k` | the coprime tendency of `k` (Volume 1, Chapter 4): Euler's totient | `C k` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| "no. of m < P such that …" | | the size of `(Ico 1 P).filter …` |
-/

namespace Rediscovery.V3.NFunctionCounts

open Finset Rediscovery.V1 Rediscovery.V1.Ch4
open scoped Classical

/-- A number from `1` to `P − 1` has no factor in common with the prime `P`. -/
theorem coprime_of_mem {P m : ℕ} (hP : P.Prime) (hm : m ∈ Ico 1 P) : Nat.Coprime m P := by
  have h := mem_Ico.mp hm
  exact ((Nat.Prime.coprime_iff_not_dvd hP).mpr (Nat.not_dvd_of_pos_of_lt (by omega) h.2)).symm

theorem not_dvd_of_mem {P m : ℕ} (hm : m ∈ Ico 1 P) : ¬ P ∣ m := by
  have h := mem_Ico.mp hm
  exact Nat.not_dvd_of_pos_of_lt (by omega) h.2

/-- **Notebook line 732.** "Now we hold that no. of m < P for ᵐN_P = k is C_k" (for `k = F(P − 1)`).

Classical: Gauss, *Disquisitiones Arithmeticae* (1801), art. 52–54. It contains the existence of a
primitive root (`C_{P−1} > 0`).

*Faithfulness: STATEMENT ONLY. Taken as known in the notebook. Proved here from the library: the non-zero
residues modulo `P` form a cyclic group, and a cyclic group of order `n` has `φ(d)` elements of each order
`d` dividing `n`.* -/
theorem card_nFn_eq {P d : ℕ} (hP : P.Prime) (hd : d ∣ P - 1) :
    ((Ico 1 P).filter fun m => nFn m P = d).card = C d := by
  have := Fact.mk hP
  have hcard : d ∣ Fintype.card (ZMod P)ˣ := by rw [ZMod.card_units]; exact hd
  rw [C_eq_totient, ← IsCyclic.card_orderOf_eq_totient hcard]
  refine Finset.card_bij
    (fun m hm => ZMod.unitOfCoprime m (coprime_of_mem hP (mem_filter.mp hm).1)) ?_ ?_ ?_
  · intro m hm
    have hm' := mem_filter.mp hm
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [← orderOf_units, ZMod.coe_unitOfCoprime, ← nFn_eq_orderOf hP (not_dvd_of_mem hm'.1)]
    exact hm'.2
  · intro m hm m' hm' h
    have h1 := congrArg (fun u : (ZMod P)ˣ => (u : ZMod P)) h
    simp only [ZMod.coe_unitOfCoprime] at h1
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    have b := mem_Ico.mp (mem_filter.mp hm).1
    have b' := mem_Ico.mp (mem_filter.mp hm').1
    rwa [Nat.mod_eq_of_lt b.2, Nat.mod_eq_of_lt b'.2] at h1
  · intro u hu
    have hu' := (mem_filter.mp hu).2
    have hval : ((u : ZMod P).val : ZMod P) = (u : ZMod P) := ZMod.natCast_zmod_val _
    have hpos : 0 < (u : ZMod P).val := by
      rw [Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero]
      exact u.ne_zero
    have hmem : (u : ZMod P).val ∈ Ico 1 P := mem_Ico.mpr ⟨hpos, ZMod.val_lt _⟩
    have hord : nFn (u : ZMod P).val P = d := by
      rw [nFn_eq_orderOf hP (not_dvd_of_mem hmem), hval, orderOf_units]
      exact hu'
    refine ⟨(u : ZMod P).val, mem_filter.mpr ⟨hmem, hord⟩, ?_⟩
    ext
    rw [ZMod.coe_unitOfCoprime, hval]

/-- **Notebook lines 765–768, the general count.** "If k is any no. less than P such that k = F(P−1) then
N = no. of m < P such that ᵐN_P = F(k) [is] = k. Since in the R-series of m there are k nos. whose N-function
is a factor of k."

Classical: `x^k ≡ 1 (mod P)` has exactly `k` solutions when `k` divides `P − 1` (Lagrange; Gauss).

*Faithfulness: GAP FILLED. The notebook's one-line reason needs a number `m` whose R-series holds every
number below `P` (a primitive root), which is not proved in any volume. The proof here is the method the
notebook uses just above for `k = (P−1)/2`: sort the numbers by their n-function `d`, use the count `C_d` for
each `d` (line 732, `card_nFn_eq`), and add with "Σ C_{F_i} = a" (Volume 1, §4.6, `sum_C_factors`).* -/
theorem card_nFn_dvd {P k : ℕ} (hP : P.Prime) (hk : k ∣ P - 1) :
    ((Ico 1 P).filter fun m => nFn m P ∣ k).card = k := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    have := hP.two_le
    rw [zero_dvd_iff] at hk
    omega
  -- sort by the value d of the n-function, a factor of k
  have hmaps : ∀ m ∈ (Ico 1 P).filter (fun m => nFn m P ∣ k), nFn m P ∈ k.divisors := by
    intro m hm
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hm).2, hk0⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  -- each class has C_d members
  have hfib : ∀ d ∈ k.divisors,
      (((Ico 1 P).filter fun m => nFn m P ∣ k).filter fun m => nFn m P = d).card = C d := by
    intro d hd
    have hdk : d ∣ k := (Nat.mem_divisors.mp hd).1
    rw [← card_nFn_eq hP (dvd_trans hdk hk), filter_filter]
    congr 1
    refine filter_congr fun m _ => ?_
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h ▸ hdk, h⟩
  rw [sum_congr rfl hfib]
  -- Σ C_d over the factors d of k is k
  exact sum_C_factors k

/-! ## The case `k = (P−1)/2`, by the notebook's own computation (lines 726–748) -/

/-- **Notebook lines 729–732.** "If P − 1 = 2^k a, where a is odd, then basically if ᵐN_P = F(P−1) and
ᵐN_P ≠ F((P−1)/2) then 2^k = F(ᵐN_P); then also [if 2^k = F(N)] N ≠ F((P−1)/2), as 2^k ≠ F((P−1)/2)."

*Faithfulness: FAITHFUL, DETAIL ADDED (the notebook says "basically"; the first half is done by taking the
highest power of 2 out of `N`).* -/
theorem not_dvd_half_iff {M k a N : ℕ} (hk : 0 < k) (ha : Odd a) (hM : M = 2 ^ k * a) (hN : N ∣ M) :
    ¬ N ∣ M / 2 ↔ 2 ^ k ∣ N := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hhalf : M / 2 = 2 ^ j * a := by
    rw [hM, pow_succ, mul_assoc, mul_comm 2 a, ← mul_assoc]
    exact Nat.mul_div_cancel _ (by norm_num)
  rw [hhalf]
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hN0 : N ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at hN
    rw [hM] at hN
    exact absurd hN (by positivity)
  constructor
  · -- if 2^(j+1) is not a factor of N, then N is a factor of 2^j a
    intro h
    by_contra hnot
    apply h
    obtain ⟨i, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hN0
    have hi : i ≤ j := by
      by_contra hc
      exact hnot (Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) u)
    -- the odd part u is a factor of a
    have hua : u ∣ a := by
      have h1 : u ∣ 2 ^ (j + 1) * a := dvd_trans (Dvd.intro_left _ rfl) (hM ▸ hN)
      have hcop : Nat.Coprime u (2 ^ (j + 1)) :=
        Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hu)
      exact hcop.dvd_of_dvd_mul_left h1
    exact Nat.mul_dvd_mul (pow_dvd_pow 2 hi) hua
  · -- 2^(j+1) is a factor of N but not of 2^j a
    intro h hdvd
    have h1 : 2 ^ (j + 1) ∣ 2 ^ j * a := dvd_trans h hdvd
    rw [pow_succ] at h1
    have h2 : 2 ∣ a := (Nat.mul_dvd_mul_iff_left (by positivity)).mp h1
    exact (Nat.not_even_iff_odd.mpr ha) (even_iff_two_dvd.mpr h2)

/-- **Notebook lines 738–741.** "let i = 2^k b where b is odd. then C_i = C_{2^k b}. Since 2^k and b are
coprime to each other, therefore C_{2^k b} = C_{2^k} · C_b = 2^{k−1} C_b."

*Faithfulness: FAITHFUL (Volume 1, §4.4: `C_prime_pow_mul`).* -/
theorem C_two_pow_mul {k b : ℕ} (hk : 0 < k) (hb : Odd b) : C (2 ^ k * b) = 2 ^ (k - 1) * C b := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h2 : ¬ 2 ∣ b := fun h => (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr h)
  rw [C_prime_pow_mul Nat.prime_two h2 j, Nat.add_sub_cancel]
  ring

/-- **Notebook lines 742–745.** "∴ Σ C_i = 2^{k−1} Σ C_b where b = F(a) … Now we know, if a is any no. and
F_i are the factors of a then Σ C_{F_i} = a. ∴ Σ C_b = a."

*Faithfulness: FAITHFUL ("we know": Volume 1, §4.6, `sum_C_factors`).* -/
theorem sum_C_two_pow_mul {k a : ℕ} (hk : 0 < k) (ha : Odd a) :
    ∑ b ∈ a.divisors, C (2 ^ k * b) = 2 ^ (k - 1) * a := by
  have h : ∀ b ∈ a.divisors, C (2 ^ k * b) = 2 ^ (k - 1) * C b := fun b hb =>
    C_two_pow_mul hk (Odd.of_dvd_nat ha (Nat.mem_divisors.mp hb).1)
  rw [sum_congr rfl h, ← mul_sum, sum_C_factors]

/-- **Notebook line 736.** "∴ Required no. = Σ C_i where 2^k = F(i) and i = F(P−1)": the numbers `m < P`
whose n-function is a multiple of `2^k` are `Σ C_{2^k b}` in number, `b` running over the factors of `a`.

*Faithfulness: FAITHFUL, DETAIL ADDED (given line 732; the factors `i` of `2^k a` that are multiples of
`2^k` are the numbers `2^k b` with `b = F(a)`).* -/
theorem card_two_pow_dvd_nFn {P k a : ℕ} (hP : P.Prime) (ha : Odd a) (hPk : P - 1 = 2 ^ k * a) :
    ((Ico 1 P).filter fun m => 2 ^ k ∣ nFn m P).card = ∑ b ∈ a.divisors, C (2 ^ k * b) := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hmaps : ∀ m ∈ (Ico 1 P).filter (fun m => 2 ^ k ∣ nFn m P),
      nFn m P ∈ a.divisors.image (fun b => 2 ^ k * b) := by
    intro m hm
    obtain ⟨hm1, c, hc⟩ := mem_filter.mp hm
    have hdvd : nFn m P ∣ P - 1 := nFn_dvd_pred hP (not_dvd_of_mem hm1)
    rw [hc, hPk] at hdvd
    exact mem_image.mpr ⟨c, Nat.mem_divisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left (by positivity)).mp hdvd, ha0⟩, hc.symm⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps,
    sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left (by positivity) h)]
  refine sum_congr rfl fun b hb => ?_
  have hb' : 2 ^ k * b ∣ P - 1 := by
    rw [hPk]
    exact Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp hb).1
  rw [← card_nFn_eq hP hb', filter_filter]
  congr 1
  refine filter_congr fun m _ => ?_
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨h ▸ Dvd.intro _ rfl, h⟩

/-- **Notebook lines 746–748.** "∴ Reqd. no. of m < P such that ᵐN_P ≠ F((P−1)/2) is 2^{k−1} a. Therefore if
ᵐN_P = F((P−1)/2), no. of m is P − 1 − 2^{k−1} a = 2^{k−1} a. Thus both are equal in no."

*Faithfulness: FAITHFUL (the three results above, given line 732).* -/
theorem card_half {P k a : ℕ} (hP : P.Prime) (hk : 0 < k) (ha : Odd a) (hPk : P - 1 = 2 ^ k * a) :
    ((Ico 1 P).filter fun m => ¬ nFn m P ∣ (P - 1) / 2).card = 2 ^ (k - 1) * a ∧
      ((Ico 1 P).filter fun m => nFn m P ∣ (P - 1) / 2).card = 2 ^ (k - 1) * a := by
  have h1 : ((Ico 1 P).filter fun m => ¬ nFn m P ∣ (P - 1) / 2).card = 2 ^ (k - 1) * a := by
    rw [← sum_C_two_pow_mul hk ha, ← card_two_pow_dvd_nFn hP ha hPk]
    congr 1
    refine filter_congr fun m hm => ?_
    exact not_dvd_half_iff hk ha hPk (nFn_dvd_pred hP (not_dvd_of_mem hm))
  refine ⟨h1, ?_⟩
  have htot := card_filter_add_card_filter_not (s := Ico 1 P)
    (fun m => nFn m P ∣ (P - 1) / 2)
  have hk' : 2 ^ k = 2 * 2 ^ (k - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_comm]
  rw [h1, Nat.card_Ico] at htot
  have h2 : P - 1 = 2 * (2 ^ (k - 1) * a) := by rw [hPk, hk', mul_assoc]
  omega

/-- **Notebook lines 726–729 and 753.** "No. of m < P such that ᵐN_P = F((P−1)/2) is equal to (P−1)/2."

Classical (Euler): half of the numbers below an odd prime are quadratic residues.

*Faithfulness: FAITHFUL (from `card_half`; `P` an odd prime).* -/
theorem card_dvd_half {P : ℕ} (hP : P.Prime) (hodd : Odd P) :
    ((Ico 1 P).filter fun m => nFn m P ∣ (P - 1) / 2).card = (P - 1) / 2 := by
  have hP1 : P - 1 ≠ 0 := by have := hP.two_le; omega
  obtain ⟨k, a, ha, hka⟩ := Nat.exists_eq_two_pow_mul_odd hP1
  have hk : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero, one_mul] at hka
    obtain ⟨c, hc⟩ := hodd
    obtain ⟨c', hc'⟩ := ha
    omega
  rw [(card_half hP hk ha hka).2, hka]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ, mul_assoc, mul_comm 2 a, ← mul_assoc]
  exact (Nat.mul_div_cancel _ (by norm_num)).symm

/-! ## A prime factor `P₁` of `P − 1` (lines 755–763) -/

/-- **Notebook lines 759–763, the arithmetic.** "K = P − 1 − C_{P₁ⁿ} Σ C_{F_i} where F_i = F(a)
= P − 1 − a P₁^{n−1}(P₁ − 1) = P₁ⁿ a − a P₁^{n−1}(P₁ − 1) = P₁^{n−1} a = (P−1)/P₁."

*Faithfulness: FAITHFUL.* -/
theorem prime_factor_arithmetic {p n a : ℕ} (hp : p.Prime) (hn : 0 < n) :
    C (p ^ n) * ∑ F ∈ a.divisors, C F = a * p ^ (n - 1) * (p - 1) ∧
      p ^ n * a - a * p ^ (n - 1) * (p - 1) = p ^ (n - 1) * a ∧ p ^ n * a / p = p ^ (n - 1) * a := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, p = c + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  rw [Nat.add_sub_cancel, sum_C_factors, C_prime_pow hp j]
  refine ⟨by ring, ?_, ?_⟩
  · rw [hc, Nat.add_sub_cancel]
    have : (c + 1) ^ (j + 1) * a = a * (c + 1) ^ j * c + (c + 1) ^ j * a := by ring
    omega
  · rw [pow_succ, mul_assoc, mul_comm p a, ← mul_assoc]
    exact Nat.mul_div_cancel _ hp.pos

/-- **Notebook lines 755–763.** "let P₁ is another prime no. < P such that P₁ = F(P−1) … no. of m < P such
that N = ᵐN_P [= F((P−1)/P₁)] which we denote by K … = (P−1)/P₁."

*Faithfulness: STATEMENT ONLY. The notebook says "can be obtained in a similar way" and gives the
arithmetic (`prime_factor_arithmetic`); here it is read off from the general count `card_nFn_dvd`, as the
notebook itself remarks at line 765 ("very easily obtained otherwise").* -/
theorem card_dvd_prime_quotient {P p : ℕ} (hP : P.Prime) (hp : p ∣ P - 1) :
    ((Ico 1 P).filter fun m => nFn m P ∣ (P - 1) / p).card = (P - 1) / p :=
  card_nFn_dvd hP (Nat.div_dvd_of_dvd hp)

/-! ## "Factor theorem on Complex no. system" (lines 772–774) -/

/-- **Notebook lines 772–774.** On the page: "If (x, y) ∈ C then x = F(y) ⇒ |x| = F(|y|)", with one arrow;
the left head of a double arrow is blotted out. For complex whole numbers
(Gaussian integers): if `x` is a factor of `y` then `|x|²` is a factor of `|y|²`.

*Faithfulness: STATEMENT ONLY. The notebook gives no proof here. The converse, which the page does not
claim, is false (`complex_factor_converse_false`). The topic continues at line 774.* -/
theorem complex_factor_forward {x y : GaussianInt} (h : x ∣ y) : Zsqrtd.norm x ∣ Zsqrtd.norm y := by
  obtain ⟨c, rfl⟩ := h
  rw [Zsqrtd.norm_mul]
  exact Dvd.intro _ rfl

/-- The "⟸" half fails: `2 + i` and `2 − i` have the same modulus `√5`, but `2 + i` is not a factor of
`2 − i` (the quotient is `(3 − 4i)/5`). -/
theorem complex_factor_converse_false :
    ∃ x y : GaussianInt, Zsqrtd.norm x = Zsqrtd.norm y ∧ ¬ x ∣ y := by
  refine ⟨⟨2, 1⟩, ⟨2, -1⟩, by decide, ?_⟩
  rintro ⟨⟨c, d⟩, h⟩
  have h1 := congrArg Zsqrtd.re h
  have h2 := congrArg Zsqrtd.im h
  simp at h1 h2
  omega

end Rediscovery.V3.NFunctionCounts
