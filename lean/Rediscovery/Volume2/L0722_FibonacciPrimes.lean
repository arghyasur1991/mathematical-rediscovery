import Rediscovery.Volume1.Ch6_Sec8_PrimeRemainders

/-!
# Volume 2, lines 874–983: "Fibonacci Series (Contd)": leading prime factors, `P = F(F_{P±1})`, the number `k`

Notebook: `diary/volume_2/raw_research_notebook.md` lines 874–983.

Lines 886–892 read "if P is prime, P = F(F_P + 1) or = F(F_P − 1). Then if P = F(F_{P−1}), then P = F(F_{P−1}
+ F_P ± 1) = F(F_{P+1} ± 1) and if P = F(F_{P+1}), then P = F(F_{P+1} − F_P ∓ 1) = F(F_{P−1} ∓ 1). Now, we can
prove P = F(F_{P−1} + F_{P+1} − 1)".

This passage is the working behind Volume 1, Chapter 6, §6.6 (Theorems 1 and 2) and §6.8. Where a result is
the same as a Volume 1 result, the Volume 1 theorem is cited and not proved again. What is here and not in
Volume 1: the definition of the leading prime factor and the "LPF theorem", and the number `k`
(`1 − ³C₁ + ⁵C₂ − …`) with its pairing.

| Notebook | Meaning | Lean |
|---|---|---|
| `F_n` | Fibonacci number (`F_1 = F_2 = 1`) | `F n`, `Fz n` (Volume 1) |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| "P is the LPF of `F_a`" | `P` is a prime factor of `F_a` and of no `F_b` with `b` a proper factor of `a` | `IsLPF P a` |
| `ⁿC_r` | binomial coefficient | `Nat.choose n r` |
| `a R_P` | remainder of `a` on division by `P` (may be negative) | a residue in `ZMod P`, or `≡ [ZMOD P]` |
| `k` | `1 − ³C₁ + ⁵C₂ − … + (−1)^{(P−3)/2} ᴾ⁻²C_{(P−3)/2}` | `K ((P − 3) / 2)` |

An odd prime is written `P = 2h + 3`, so that `(P − 3)/2 = h`, `(P − 1)/2 = h + 1`, `(P + 1)/2 = h + 2`.
-/

namespace Rediscovery.V2.FibPrimes

open Finset Rediscovery.V1.Ch6

/-! ## The leading prime factor (lines 875–889) -/

/-- **Notebook lines 876–878.** "We know if P = F(F_a) and P ≠ F(F_b) where b = F(a) [b < a], then P is
called LPF of F_a": the prime `P` divides `F_a` and divides no `F_b` with `b` a proper factor of `a`. (First
defined at line 418 of the notebook.) In modern terms `P` is a *primitive prime factor* of `F_a`, and `a` is
the rank of apparition (entry point) of `P`. -/
def IsLPF (P a : ℕ) : Prop :=
  P.Prime ∧ 0 < a ∧ P ∣ F a ∧ ∀ b, 0 < b → b ∣ a → b < a → ¬ P ∣ F b

/-- **Notebook lines 878–879.** "But this also means that the lowest multiple of P which is a general
fibonacci no. is F_a": every `F_k` (`k > 0`) that is a multiple of `P` has index a multiple of `a`; so `a`
is the least such index.

**No proof in the notebook** ("this also means"). It is not immediate from the definition: one needs that the
indices `k` with `P = F(F_k)` are closed under taking the highest common factor, which is the classical
`F_{hcf(m,n)} = hcf(F_m, F_n)` (Lucas, 1876). That fact is not in Volume 1 or here; it is taken from the
library.

*Faithfulness: STATEMENT ONLY.* -/
theorem lpf_least {P a : ℕ} (h : IsLPF P a) {k : ℕ} (hPk : P ∣ F k) : a ∣ k := by
  obtain ⟨-, ha, hPa, hmin⟩ := h
  -- P divides hcf(F_a, F_k) = F_{hcf(a,k)}
  have hg : P ∣ F (Nat.gcd a k) := by
    rw [F_eq_fib, Nat.fib_gcd]
    exact Nat.dvd_gcd (by rwa [← F_eq_fib]) (by rwa [← F_eq_fib])
  have hgpos : 0 < Nat.gcd a k := Nat.gcd_pos_of_pos_left k ha
  have hga : Nat.gcd a k ∣ a := Nat.gcd_dvd_left a k
  by_contra hnot
  have hlt : Nat.gcd a k < a :=
    lt_of_le_of_ne (Nat.le_of_dvd ha hga) fun heq => hnot (heq ▸ Nat.gcd_dvd_right a k)
  exact hmin _ hgpos hga hlt hg

/-- **Notebook lines 879–880.** "And therefore P = F(F_R), where a = F(R)": `P` divides every `F_R` whose
index is a multiple of `a`.

*Faithfulness: FAITHFUL. It is `F_a = F(F_{am})`, the "important theorem" of Volume 1, §6.4.* -/
theorem lpf_dvd {P a : ℕ} (h : IsLPF P a) {R : ℕ} (haR : a ∣ R) : P ∣ F R := by
  obtain ⟨m, rfl⟩ := haR
  exact dvd_trans h.2.2.1 (F_dvd_F_mul a m)

/-- **Notebook lines 881–882, the "LPF theorem".** "Now the theorem states that if P is the LPF of F_a, then
a = F(P²−1) = F(P+1) or F(P−1)." (At line 423 it is "an important hypothesis", with "exceptions": the
exception is `P = 5`, whose `a` is 5.)

**No proof at this place.** With the facts now available it follows from Theorem 2 of Volume 1, §6.6
(`P = F(F_{P−1})` or `F(F_{P+1})`) and `lpf_least`. In modern terms: the rank of apparition of a prime
`P ≠ 5` divides `P − 1` or `P + 1` (Lucas).

*Faithfulness: STATEMENT ONLY.* -/
theorem lpf_theorem {P a : ℕ} (h : IsLPF P a) (h5 : P ≠ 5) : a ∣ P - 1 ∨ a ∣ P + 1 := by
  have hP := h.1
  by_cases h2 : P = 2
  · -- F_3 = 2
    subst h2
    exact Or.inr (lpf_least h (k := 3) (by decide))
  · rcases theorem_2 hP h2 h5 with h' | h'
    · exact Or.inl (lpf_least h h')
    · exact Or.inr (lpf_least h h')

/-- **Notebook line 882: "a = F(P² − 1)".**

*Faithfulness: FAITHFUL (`P² − 1 = (P − 1)(P + 1)`).* -/
theorem lpf_dvd_sq_sub_one {P a : ℕ} (h : IsLPF P a) (h5 : P ≠ 5) : a ∣ P ^ 2 - 1 := by
  have hpos := h.1.pos
  have e : P ^ 2 - 1 = (P - 1) * (P + 1) := by
    obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    exact Nat.sub_eq_of_eq_add (by ring)
  rw [e]
  rcases lpf_theorem h h5 with h' | h'
  · exact Dvd.dvd.mul_right h' _
  · exact Dvd.dvd.mul_left h' _

/-- **Notebook lines 883–889.** "But in that case, P = F(F_{P−1}) or F(F_{P+1}) = F(F_{P±1}). This is the
modified version of LPF theorem."

*Faithfulness: FAITHFUL (from the LPF theorem by `lpf_dvd`, as the notebook does).* -/
theorem lpf_modified {P a : ℕ} (h : IsLPF P a) (h5 : P ≠ 5) : P ∣ F (P - 1) ∨ P ∣ F (P + 1) := by
  rcases lpf_theorem h h5 with h' | h'
  · exact Or.inl (lpf_dvd h h')
  · exact Or.inr (lpf_dvd h h')

/-! ## `P = F(F_{P−1} + F_{P+1} − 1)` once more (lines 886–927) -/

/-- **Notebook lines 886–891.** What these lines say: "if P = F(F_{P−1}), then P = F(F_{P+1} − 1)".

*Faithfulness: STATEMENT ONLY. No reason is given in these lines; proved from Theorem 1 of Volume 1, §6.6.* -/
theorem prime_dvd_F_succ_sub_one {P : ℕ} (hP : P.Prime) (h : P ∣ F (P - 1)) : P ∣ F (P + 1) - 1 := by
  have h1 := theorem_1 hP
  rw [Nat.add_sub_assoc (F_pos (Nat.succ_pos P))] at h1
  exact (Nat.dvd_add_right h).mp h1

/-- **Notebook lines 890–891.** "and if P = F(F_{P+1}), then P = F(F_{P−1} − 1)".

*Faithfulness: STATEMENT ONLY (as the previous result).* -/
theorem prime_dvd_F_pred_sub_one {P : ℕ} (hP : P.Prime) (h : P ∣ F (P + 1)) : P ∣ F (P - 1) - 1 := by
  have h1 := theorem_1 hP
  have hpos : 1 ≤ F (P - 1) := F_pos (by have := hP.two_le; omega)
  rw [show F (P - 1) + F (P + 1) - 1 = (F (P - 1) - 1) + F (P + 1) by omega] at h1
  exact (Nat.dvd_add_left h).mp h1

/-- **Notebook lines 892–898: "Now, we can prove P = F(F_{P−1} + F_{P+1} − 1)".** The proof begun here
(`F_{P−1} + F_{P+1} − 1` written as a sum of brackets `ᴾ⁻ʳ⁻²C_r + ᴾ⁻ʳ⁻¹C_{r+1}`) is the proof of Theorem 1 of
Volume 1, Chapter 6, §6.6 (page 57–58 of Volume 1), which was formalized from the Volume 1 pages.

*Faithfulness: restatement. See `Rediscovery.V1.Ch6.theorem_1` (FAITHFUL, DETAIL ADDED there).* -/
theorem prime_dvd_sum_sub_one {P : ℕ} (hP : P.Prime) : P ∣ F (P - 1) + F (P + 1) - 1 :=
  theorem_1 hP

/-- **Notebook lines 919–927: "If P is composite, P ≠ F(F_{P−1} + F_{P+1} − 1)".** The same false converse as
in Volume 1, §6.6 (lines 1885–1897 there), with the same argument (one bracket of the sum is not a multiple
of `P`, so the sum is not). `705 = 3·5·47` is composite and divides `F_704 + F_706 − 1`.

*Faithfulness: CORRECTED (in Volume 1). See `Rediscovery.V1.Ch6.theorem_1_converse_false`.* -/
theorem composite_converse_false : ¬ Nat.Prime 705 ∧ 705 ∣ F (705 - 1) + F (705 + 1) - 1 :=
  theorem_1_converse_false

/-- **Notebook lines 926–927, as written, are false:** "If r+1 = F(P), then ᴾ⁻ʳ⁻²C_r isn't div by (r+1)
(can be proved but not needed to show here.)" `P = 18`, `r = 5`: `r + 1 = 6` is a factor of 18, and
`¹¹C₅ = 462 = 6 · 77`. (18 is the least `P` for which this fails.) The same step is in Volume 1, §6.6
(page 58), where its reason is given: "all the factors of the numerator … leave remainders from 1 to r";
a product of such numbers can still be a multiple of `r + 1` when `r + 1` is not prime.

*Faithfulness: CORRECTED (a counterexample; there is no true version to prove, and nothing depends on it
except the false converse above).* -/
theorem line_759_false : 6 ∣ 18 ∧ 6 ∣ (18 - 5 - 2).choose 5 := by decide

/-! ## The number `k` (lines 931–943, page 27 left) -/

/-- **Notebook line 941 (page 27).** "Now, if we denote k = 1 − ³C₁ + … + (−1)^{(P−3)/2} ᴾ⁻²C_{(P−3)/2}":
`K n = Σ_{j=0}^{n} (−1)^j · ²ʲ⁺¹C_j`, so that the notebook's `k` is `K ((P − 3)/2)`. -/
def K (n : ℕ) : ℤ := ∑ j ∈ range (n + 1), (-1) ^ j * ((2 * j + 1).choose j : ℤ)

theorem K_zero : K 0 = 1 := by simp [K]

theorem K_succ (n : ℕ) : K (n + 1) = K n + (-1) ^ (n + 1) * ((2 * (n + 1) + 1).choose (n + 1) : ℤ) := by
  rw [K, sum_range_succ, ← K]

/-- **Notebook line 931 (page 27).** "Now F_{P−1} = 1 + ᴾ⁻³C₁ + ᴾ⁻⁴C₂ + … + ^{(P−1)/2}C_{(P−3)/2}": the
"general formula for F_n" of Volume 1, §6.4, stopped at its last non-zero term.

*Faithfulness: FAITHFUL.* -/
theorem F_pred_expansion (h : ℕ) : F (2 * h + 2) = ∑ j ∈ range (h + 1), (2 * h + 1 - j).choose j := by
  -- the terms after the middle are zero
  have hzero : ∑ j ∈ range (h + 1), (2 * h + 2 - 1 - j).choose j
      = ∑ j ∈ range (2 * h + 2), (2 * h + 2 - 1 - j).choose j := by
    apply sum_subset (range_subset_range.mpr (by omega))
    intro j hj hnj
    rw [mem_range] at hj hnj
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [F_eq_sum_choose, ← hzero]
  exact sum_congr rfl fun j _ => by rw [show 2 * h + 2 - 1 - j = 2 * h + 1 - j by omega]

/-- **Notebook lines 933–935 (page 27).** "If P = F(F_{P−1}), then removing P from the expressions we get
P = F(1 − ³C₁ + ⁵C₂ − … (−1)^{(P−3)/2} ᴾ⁻²C_{(P−3)/2})." The computation behind it holds whether or not `P`
divides `F_{P−1}`: `F_{P−1}` and `k` leave the same remainder on division by `P`.

"Removing P" is the rule of Volume 1, Chapter 5 (page 46), `ᴾ⁻ⁿC_r R_P = (−1)^r ʳ⁺ⁿ⁻¹C_r R_P`: here
`ᴾ⁻²⁻ʲC_j` leaves the same remainder as `(−1)^j ²ʲ⁺¹C_j`.

*Faithfulness: FAITHFUL, DETAIL ADDED. Term by term, by the Chapter 5 rule (Volume 1's `choose_prime_sub`).* -/
theorem F_pred_zmod_K {h : ℕ} (hP : (2 * h + 3).Prime) :
    (F (2 * h + 2) : ZMod (2 * h + 3)) = (K h : ZMod (2 * h + 3)) := by
  rw [F_pred_expansion, K]
  push_cast
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have hc := choose_prime_sub hP (n := j + 2) (r := j) (by omega) (by omega)
  rw [show 2 * h + 3 - (j + 2) = 2 * h + 1 - j by omega, show j + (j + 2) - 1 = 2 * j + 1 by omega] at hc
  exact hc

/-- **Notebook lines 935–939 (page 27).** "Similarly, If P = F(F_{P+1}) ⇒ P = F(1 + ᴾ⁻¹C₁ + ᴾ⁻²C₂ + … +
^{(P+1)/2}C_{(P−1)/2}) = F(1 − ¹C₁ + ³C₂ − ⁵C₃ … + (−1)^{(P−1)/2} ᴾ⁻²C_{(P−1)/2}). But ¹C₁ = 1, ³C₂ = ³C₁,
⁵C₃ = ⁵C₂ and so on. ∴ P = F(1 − (1 − ³C₁ + ⁵C₂ − … (−1)^{(P−3)/2} ᴾ⁻²C_{(P−3)/2}))." So `F_{P+1}` leaves the
same remainder as `1 − k`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's three steps: expand, remove `P` (Chapter 5 rule),
use `²ⁱ⁺¹C_{i+1} = ²ⁱ⁺¹C_i`.* -/
theorem F_succ_zmod_K {h : ℕ} (hP : (2 * h + 3).Prime) :
    (F (2 * h + 4) : ZMod (2 * h + 3)) = 1 - (K h : ZMod (2 * h + 3)) := by
  -- F_{P+1} = 1 + ᴾ⁻¹C₁ + ᴾ⁻²C₂ + … + ^{(P+1)/2}C_{(P−1)/2}
  have hF : F (2 * h + 4) = ∑ i ∈ range (h + 1), (2 * h + 2 - i).choose (i + 1) + 1 := by
    have hzero : ∑ j ∈ range (h + 2), (2 * h + 4 - 1 - j).choose j
        = ∑ j ∈ range (2 * h + 4), (2 * h + 4 - 1 - j).choose j := by
      apply sum_subset (range_subset_range.mpr (by omega))
      intro j hj hnj
      rw [mem_range] at hj hnj
      exact Nat.choose_eq_zero_of_lt (by omega)
    rw [F_eq_sum_choose, ← hzero, sum_range_succ']
    simp only [Nat.sub_zero, Nat.choose_zero_right]
    congr 1
    exact sum_congr rfl fun i _ => by rw [show 2 * h + 4 - 1 - (i + 1) = 2 * h + 2 - i by omega]
  -- term by term: ᴾ⁻⁽ⁱ⁺¹⁾C_{i+1} leaves the remainder of −(−1)^i ²ⁱ⁺¹C_i
  have hterm : ∀ i ∈ range (h + 1), (((2 * h + 2 - i).choose (i + 1) : ℕ) : ZMod (2 * h + 3))
      = -((-1) ^ i * (((2 * i + 1).choose i : ℕ) : ZMod (2 * h + 3))) := by
    intro i hi
    have hi' := mem_range.mp hi
    have hc := choose_prime_sub hP (n := i + 1) (r := i + 1) (by omega) (by omega)
    rw [show 2 * h + 3 - (i + 1) = 2 * h + 2 - i by omega, show i + 1 + (i + 1) - 1 = 2 * i + 1 by omega,
      Nat.choose_symm_half] at hc
    rw [hc, pow_succ]
    ring
  rw [hF, K]
  push_cast
  rw [sum_congr rfl hterm, sum_neg_distrib]
  ring

/-- **Notebook line 942 (page 27).** "then if P = F(F_{P−1}) ⇒ P = F(k)". It holds both ways.

*Faithfulness: FAITHFUL.* -/
theorem prime_dvd_F_pred_iff_K {h : ℕ} (hP : (2 * h + 3).Prime) :
    2 * h + 3 ∣ F (2 * h + 2) ↔ ((2 * h + 3 : ℕ) : ℤ) ∣ K h := by
  rw [← ZMod.natCast_eq_zero_iff, F_pred_zmod_K hP, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- **Notebook line 943 (page 27).** "and if P = F(F_{P+1}) ⇒ P = F(k − 1)". It holds both ways.

*Faithfulness: FAITHFUL.* -/
theorem prime_dvd_F_succ_iff_K {h : ℕ} (hP : (2 * h + 3).Prime) :
    2 * h + 3 ∣ F (2 * h + 4) ↔ ((2 * h + 3 : ℕ) : ℤ) ∣ K h - 1 := by
  rw [← ZMod.natCast_eq_zero_iff, F_succ_zmod_K hP, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero, sub_eq_zero, eq_comm]

/-- Checks of the two rules: `P = 7`: `k = 1 − 3 + 10 = 8`, `F_6 = 8`, and 7 divides `k − 1` and `F_8 = 21`.
`P = 11`: `k = 1 − 3 + 10 − 35 + 126 = 99`, and 11 divides `k` and `F_10 = 55`. Not in the notebook. -/
theorem K_examples : K 2 = 8 ∧ (7 : ℤ) ∣ K 2 - 1 ∧ 7 ∣ F 8 ∧ K 4 = 99 ∧ (11 : ℤ) ∣ K 4 ∧ 11 ∣ F 10 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## Pairing the terms of `k` (lines 946–950, page 27 left) -/

/-- **Notebook lines 946–947 (page 27).** "We can prove that ⁴ʳ⁺¹C_{2r} − ⁴ʳ⁻¹C_{2r} = ((6r+1)/(4r)) (⁴ʳC_{2r−1})."
Written for `r = s + 1` and without the division.

*Faithfulness: STATEMENT ONLY. Asserted ("we can prove"); proved here from Pascal's rule and
`ⁿC_{k+1} (k+1) = ⁿC_k (n−k)`.* -/
theorem pair_identity (s : ℕ) :
    (4 * (s : ℤ) + 4) * (((4 * s + 5).choose (2 * s + 2) : ℤ) - ((4 * s + 3).choose (2 * s + 2) : ℤ))
      = (6 * (s : ℤ) + 7) * ((4 * s + 4).choose (2 * s + 1) : ℤ) := by
  have h1 := Nat.choose_succ_right_eq (4 * s + 4) (2 * s + 1)
  rw [show 4 * s + 4 - (2 * s + 1) = 2 * s + 3 by omega] at h1
  have h2 : (4 * s + 5).choose (2 * s + 2) = (4 * s + 4).choose (2 * s + 1) + (4 * s + 4).choose (2 * s + 2) :=
    Nat.choose_succ_succ _ _
  have h3 : (4 * s + 4).choose (2 * s + 2) = (4 * s + 3).choose (2 * s + 1) + (4 * s + 3).choose (2 * s + 2) :=
    Nat.choose_succ_succ _ _
  have h4 : (4 * s + 3).choose (2 * s + 2) = (4 * s + 3).choose (2 * s + 1) := by
    have h := Nat.choose_symm_half (2 * s + 1)
    rwa [show 2 * (2 * s + 1) + 1 = 4 * s + 3 by ring] at h
  zify at h1 h2 h3 h4
  linear_combination (4 * (s : ℤ) + 4) * h2 + (2 * (s : ℤ) + 2) * h3 - (2 * (s : ℤ) + 2) * h4 + h1

/-- **Notebook line 946 (page 27).** "Now, ⁵C₂ − ³C₁ = ⁵C₂ − ³C₂, ⁹C₄ − ⁷C₃ = ⁹C₄ − ⁷C₄, …,
⁴ʳ⁺¹C_{2r} − ⁴ʳ⁻¹C_{2r}": the terms of `k` after the first, taken two at a time. For an even number `2t` of
terms after the first:
`K (2t) = 1 + Σ_{r=1}^{t} (⁴ʳ⁺¹C_{2r} − ⁴ʳ⁻¹C_{2r})`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the pairing, by induction on the number of pairs).* -/
theorem K_pairs (t : ℕ) :
    K (2 * t) = 1 + ∑ s ∈ range t,
      (((4 * s + 5).choose (2 * s + 2) : ℤ) - ((4 * s + 3).choose (2 * s + 2) : ℤ)) := by
  induction t with
  | zero => simp [K]
  | succ t ih =>
    have h4 : (4 * t + 3).choose (2 * t + 2) = (4 * t + 3).choose (2 * t + 1) := by
      have h := Nat.choose_symm_half (2 * t + 1)
      rwa [show 2 * (2 * t + 1) + 1 = 4 * t + 3 by ring] at h
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, K_succ, K_succ, ih, sum_range_succ,
      show 2 * (2 * t + 1) + 1 = 4 * t + 3 by ring, show 2 * (2 * t + 1 + 1) + 1 = 4 * t + 5 by ring,
      show 2 * t + 1 + 1 = 2 * t + 2 by ring, h4]
    have e1 : (-1 : ℤ) ^ (2 * t + 1) = -1 := Odd.neg_one_pow ⟨t, rfl⟩
    have e2 : (-1 : ℤ) ^ (2 * t + 2) = 1 := Even.neg_one_pow ⟨t + 1, by ring⟩
    rw [e1, e2]
    ring

/-- **Notebook line 948 (page 27), the form with fractions:** "k = 1 + (7/4) ⁴C₁ + (13/8) ⁸C₃ + …", for an
even number of terms after the first: `K (2t) = 1 + Σ_{r=1}^{t} ((6r+1)/(4r)) ⁴ʳC_{2r−1}`.

*Faithfulness: FAITHFUL (`K_pairs` and `pair_identity`).* -/
theorem K_pairs_fractions (t : ℕ) :
    (K (2 * t) : ℚ) = 1 + ∑ s ∈ range t,
      (6 * (s : ℚ) + 7) / (4 * (s : ℚ) + 4) * ((4 * s + 4).choose (2 * s + 1) : ℚ) := by
  rw [K_pairs]
  push_cast
  congr 1
  refine sum_congr rfl fun s _ => ?_
  have h := pair_identity s
  have h' : (4 * (s : ℚ) + 4) * (((4 * s + 5).choose (2 * s + 2) : ℚ) - ((4 * s + 3).choose (2 * s + 2) : ℚ))
      = (6 * (s : ℚ) + 7) * ((4 * s + 4).choose (2 * s + 1) : ℚ) := by exact_mod_cast h
  have hne : (4 * (s : ℚ) + 4) ≠ 0 := by positivity
  field_simp
  linear_combination h'

/-- **Notebook line 948 (page 27), corrected.** "∴ k = 1 + (7/4) ⁴C₁ + (13/8) ⁸C₃ + … +
((3P−1)/(2(P−1))) ᴾ⁻¹C_{(P−3)/2}, if (P−1)/2 is even."

For `P = 4t + 1` the right side is `K (2t)`, which has one term more than `k = K (2t − 1)`: the term
`ᴾC_{(P−1)/2}`. So the two are **not equal** (`P = 13`: `k = −363`, the right side is `1353`). They differ by a
multiple of `P`, which is all the notebook's use of `k` needs.

*Faithfulness: CORRECTED. As an equation it is false; as a statement about remainders on division by `P` it
is true, and that is proved.* -/
theorem line_779_mod {t : ℕ} (ht : 1 ≤ t) (hP : (4 * t + 1).Prime) :
    ((K (2 * t) : ℤ) : ZMod (4 * t + 1)) = ((K (2 * t - 1) : ℤ) : ZMod (4 * t + 1)) := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  have hdvd : 4 * (u + 1) + 1 ∣ (4 * (u + 1) + 1).choose (2 * u + 2) :=
    hP.dvd_choose_self (by omega) (by omega)
  have h0 : (((4 * (u + 1) + 1).choose (2 * u + 2) : ℕ) : ZMod (4 * (u + 1) + 1)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [show 2 * (u + 1) = 2 * u + 1 + 1 by ring, K_succ, Nat.add_sub_cancel,
    show 2 * (2 * u + 1 + 1) + 1 = 4 * (u + 1) + 1 by ring, show 2 * u + 1 + 1 = 2 * u + 2 by ring]
  push_cast
  rw [h0, mul_zero, add_zero]

/-- The numbers for `P = 13` in the note above: `k = K 5 = −363`, the right side of line 948 is
`K 6 = 1353`; they are different, and their difference `1716 = ¹³C₆` is a multiple of 13. -/
theorem line_779_not_equal : K 5 = -363 ∧ K 6 = 1353 ∧ K 6 - K 5 = 13 * 132 := by
  refine ⟨by decide, by decide, by decide⟩

/-- **Notebook line 950 (page 27), as written, is false.** "k = 1 − ᴾ⁻²C_{(P−3)/2} + (7/4) ⁴C₁ + (13/8) ⁸C₃
+ … + ((3P−7)/(2(P−3))) ᴾ⁻³C_{(P−5)/2}." The last term shown, with `4r = P − 3`, belongs to a prime with
`(P−1)/2` odd; for such a prime the pairs use up every term and there is no separate `− ᴾ⁻²C_{(P−3)/2}`.
`P = 7`: the line gives `1 − ⁵C₂ + (7/4)·⁴C₁ = −2`, and `k = 8 = 1 + (7/4)·⁴C₁`.

(For `(P−1)/2` even the unpaired last term `− ᴾ⁻²C_{(P−3)/2}` is right, and then the last pair is
`((3P−13)/(2(P−5))) ᴾ⁻⁵C_{(P−7)/2}`.)

*Faithfulness: CORRECTED. A slip in the notebook (the page was checked).* -/
theorem line_780_as_written_false :
    (1 : ℚ) - ((5).choose 2 : ℚ) + 7 / 4 * ((4).choose 1 : ℚ) = -2 ∧ K 2 = 8 ∧
      (K 2 : ℚ) = 1 + 7 / 4 * ((4).choose 1 : ℚ) := by
  refine ⟨by norm_num [Nat.choose], by decide, ?_⟩
  rw [show K 2 = 8 by decide]
  norm_num [Nat.choose]

/-! ## The right-hand page of `page27.jpg` -/

/-- **Page 27, right-hand side, equation (i).** "Now if P = F(F_{P−1}), we have P = F(F_P − 1) ∴ F_P R_P = 1,
F_{P−1} R_P = 0 ⇒ (F_P − F_{P−1}) R_P = F_{P−2} R_P = 1 − 0 = 1 ⇒ (F_{P−1} − F_{P−2}) R_P = F_{P−3} R_P = 0 −
1 = −1 ⇒ … ⇒ F_{P−n} R_P = (−1)ⁿ F_{n−1}."

The same result, by the same backward steps, is equation (iii) of Volume 1, §6.8 (page 67 there).

*Faithfulness: restatement of `Rediscovery.V1.Ch6.rem_iii` (FAITHFUL there), in this page's form.* -/
theorem page27_i {P : ℕ} (hP : P.Prime) (h : P ∣ F (P - 1)) (n : ℤ) :
    Fz ((P : ℤ) - n) ≡ minusOnePow n * Fz (n - 1) [ZMOD P] := by
  have h1 := (rem_iii hP h n).neg
  have e : -(minusOnePow (n - 1) * Fz (n - 1)) = minusOnePow n * Fz (n - 1) := by
    rw [minusOnePow_pred]
    ring
  rw [neg_neg, e] at h1
  exact h1.symm

/-- **Page 27, right-hand side, equation (ii).** "If P = F(F_{P+1}), we have P = F(F_P + 1) ∴ F_P R_P = −1,
F_{P−1} R_P = 1, …, F_{P−n} R_P = (−1)^{n−1} F_{n+1}."

*Faithfulness: restatement of `Rediscovery.V1.Ch6.rem_ii`.* -/
theorem page27_ii {P : ℕ} (hP : P.Prime) (h : P ∣ F (P + 1)) (n : ℤ) :
    Fz ((P : ℤ) - n) ≡ minusOnePow (n - 1) * Fz (n + 1) [ZMOD P] :=
  (rem_ii hP h n).symm

/-- **Page 27, right-hand side.** "Now, if P − n = n − 1 ⇒ n = (P+1)/2. Then, from (i), P = F(F_{P−(P+1)/2} −
(−1)^{(P+1)/2} F_{(P+1)/2 − 1}) = F(F_{(P−1)/2} + (−1)^{(P−1)/2} F_{(P−1)/2}) = F(F_{(P−1)/2} (1 +
(−1)^{(P−1)/2}))." With `P = 2h + 3`: `(P−1)/2 = h + 1`.

*Faithfulness: FAITHFUL.* -/
theorem page27_mid_i {h : ℕ} (hP : (2 * h + 3).Prime) (hd : 2 * h + 3 ∣ F (2 * h + 3 - 1)) :
    ((2 * h + 3 : ℕ) : ℤ) ∣ (F (h + 1) : ℤ) * (1 + (-1) ^ (h + 1)) := by
  -- (i) with n = (P+1)/2 = h + 2
  have h1 := page27_i hP hd ((h + 2 : ℕ) : ℤ)
  rw [show ((2 * h + 3 : ℕ) : ℤ) - ((h + 2 : ℕ) : ℤ) = ((h + 1 : ℕ) : ℤ) by push_cast; ring,
    show ((h + 2 : ℕ) : ℤ) - 1 = ((h + 1 : ℕ) : ℤ) by push_cast; ring, minusOnePow_natCast,
    Fz_natCast] at h1
  have h2 := (Int.modEq_iff_dvd.mp h1.symm)
  rw [show (F (h + 1) : ℤ) * (1 + (-1) ^ (h + 1)) = (F (h + 1) : ℤ) - (-1) ^ (h + 2) * (F (h + 1) : ℤ) by
    ring]
  exact h2

/-- **Page 27, right-hand side.** "Similarly, If P − n = n + 1 ⇒ n = (P−1)/2. Then, from (ii), P =
F(F_{(P+1)/2} (1 + (−1)^{(P−1)/2}))." With `P = 2h + 3`: `(P+1)/2 = h + 2`.

*Faithfulness: FAITHFUL.* -/
theorem page27_mid_ii {h : ℕ} (hP : (2 * h + 3).Prime) (hd : 2 * h + 3 ∣ F (2 * h + 3 + 1)) :
    ((2 * h + 3 : ℕ) : ℤ) ∣ (F (h + 2) : ℤ) * (1 + (-1) ^ (h + 1)) := by
  -- (ii) with n = (P−1)/2 = h + 1
  have h1 := page27_ii hP hd ((h + 1 : ℕ) : ℤ)
  rw [show ((2 * h + 3 : ℕ) : ℤ) - ((h + 1 : ℕ) : ℤ) = ((h + 2 : ℕ) : ℤ) by push_cast; ring,
    show ((h + 1 : ℕ) : ℤ) - 1 = ((h : ℕ) : ℤ) by push_cast; ring,
    show ((h + 1 : ℕ) : ℤ) + 1 = ((h + 2 : ℕ) : ℤ) by push_cast; ring, minusOnePow_natCast,
    Fz_natCast] at h1
  have h2 := (Int.modEq_iff_dvd.mp h1.symm)
  rw [show (F (h + 2) : ℤ) * (1 + (-1) ^ (h + 1)) = (F (h + 2) : ℤ) - (-1) ^ h * (F (h + 2) : ℤ) by ring]
  exact h2

/-- **Notebook lines 980–983 (page 28), first half.** "It's clear, that if (P−1)/2 is even, i.e. 4 = F(P−1),
then P = F(F_{(P−1)/2}) or F(F_{(P+1)/2}) depending upon whether P = F(F_{P−1}) or P = F(F_{P+1})." The case
`P = F(F_{P−1})`.

The same result is the "special case" of Volume 1, §6.8 (`Rediscovery.V1.Ch6.prime_dvd_F_half`).

*Faithfulness: FAITHFUL, DETAIL ADDED (`P` odd, so the factor 2 can be dropped).* -/
theorem page28_half_pred {h : ℕ} (hP : (2 * h + 3).Prime) (heven : Even (h + 1))
    (hd : 2 * h + 3 ∣ F (2 * h + 3 - 1)) : 2 * h + 3 ∣ F (h + 1) := by
  have h1 := page27_mid_i hP hd
  rw [heven.neg_one_pow, show (F (h + 1) : ℤ) * (1 + 1) = ((F (h + 1) * 2 : ℕ) : ℤ) by push_cast; ring,
    Int.natCast_dvd_natCast] at h1
  exact (Nat.Coprime.dvd_mul_right (Nat.coprime_two_right.mpr ⟨h + 1, by ring⟩)).mp h1

/-- **Notebook lines 980–983 (page 28), second half:** the case `P = F(F_{P+1})`.

*Faithfulness: FAITHFUL, DETAIL ADDED.* -/
theorem page28_half_succ {h : ℕ} (hP : (2 * h + 3).Prime) (heven : Even (h + 1))
    (hd : 2 * h + 3 ∣ F (2 * h + 3 + 1)) : 2 * h + 3 ∣ F (h + 2) := by
  have h1 := page27_mid_ii hP hd
  rw [heven.neg_one_pow, show (F (h + 2) : ℤ) * (1 + 1) = ((F (h + 2) * 2 : ℕ) : ℤ) by push_cast; ring,
    Int.natCast_dvd_natCast] at h1
  exact (Nat.Coprime.dvd_mul_right (Nat.coprime_two_right.mpr ⟨h + 1, by ring⟩)).mp h1

end Rediscovery.V2.FibPrimes
