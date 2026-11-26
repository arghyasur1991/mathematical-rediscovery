import Rediscovery.Volume1.Ch6_Sec5_NegativeIndex

/-!
# Volume 1, Chapter 6, §6.6: relation with prime numbers (Theorems 1, 2 and 3)

Diary: `diary/volume_1/math_research_diary.md` lines 1858–2091 (pages 57–63).

| Diary | Meaning | Lean |
|---|---|---|
| `F_n` | Fibonacci number | `F n` (whole-number index), `Fz n` (integer index) |
| `a = F(b)` | `a` is a factor of `b` (not a Fibonacci number) | `a ∣ b` |
| `ᵃR_P`, `a R_P` | remainder of `a` on division by `P`; the diary lets it be negative ("1 − R", "−1", "±2") | a residue in `ZMod P`, or a congruence `a ≡ b [ZMOD P]` |
| `P` | a prime number | `P` with `hP : P.Prime` |
| `ⁿC_r` | binomial coefficient | `Nat.choose n r` |
| `⌊n` | factorial | `Nat.factorial n` |
| `c`, `C` | `F_{k−1} + F_{k+1}` | `cLucas k` |
| `C_a` | coprime tendency of `a` (Chapter 4): the modern Euler totient | `Nat.totient a` |

The diary works with remainders that may be negative. Here that is arithmetic modulo `P`: in the integers
mod `P` (`ZMod P`) for Theorem 2, and as congruences between integers (`≡ … [ZMOD P]`) for Theorem 3.
-/

namespace Rediscovery.V1.Ch6

/-! ## Theorem 1 (pages 57–58) -/

/-- **Diary lines 1876–1878 (page 58).** "ⁿC_r + ⁿ⁺¹C_{r+1} = ⌊n/(⌊r ⌊n−r) + ⌊n+1/(⌊r+1 ⌊n−r)
= … = ⁿC_r (n + r + 2)/(r + 1)." Stated without the division.

*Faithfulness: FAITHFUL. The diary's factorial manipulation is the library fact
`(n + 1) · ⁿC_r = (r + 1) · ⁿ⁺¹C_{r+1}`.* -/
theorem choose_pair (n r : ℕ) :
    (r + 1) * (n.choose r + (n + 1).choose (r + 1)) = (n + r + 2) * n.choose r := by
  have h : (n + 1) * n.choose r = (n + 1).choose (r + 1) * (r + 1) := Nat.add_one_mul_choose_eq n r
  calc (r + 1) * (n.choose r + (n + 1).choose (r + 1))
      = (r + 1) * n.choose r + (n + 1).choose (r + 1) * (r + 1) := by ring
    _ = (r + 1) * n.choose r + (n + 1) * n.choose r := by rw [h]
    _ = (n + r + 2) * n.choose r := by ring

/-- **Diary lines 1865–1872 (page 57).** "Let m = F_{P−1} + F_{P+1} − 1. Now, F_{P−1} = 1 + ᴾ⁻³C₁ + ᴾ⁻⁴C₂ + …
and F_{P+1} = 1 + ᴾ⁻¹C₁ + ᴾ⁻²C₂ + … ∴ m = (1 + ᴾ⁻¹C₁) + (ᴾ⁻³C₁ + ᴾ⁻²C₂) + …, rth term being of the form
ⁿC_r + ⁿ⁺¹C_{r+1}." Here `P = Q + 2`, and the `r`th bracket is `ᴾ⁻ʳ⁻²C_r + ᴾ⁻ʳ⁻¹C_{r+1}`, `r = 0, 1, …`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's regrouping, written out as an identity between sums. It
uses the "general formula for F_n" of §6.4 (`F_eq_sum_choose`), as the diary does.* -/
theorem sum_pairs (Q : ℕ) :
    F (Q + 1) + F (Q + 3) - 1
      = ∑ r ∈ Finset.range (Q + 1), ((Q - r).choose r + (Q + 1 - r).choose (r + 1)) := by
  -- F_{P−1} = Σ_r C(P−2−r, r)
  have h1 : F (Q + 1) = ∑ r ∈ Finset.range (Q + 1), (Q - r).choose r := by
    rw [F_eq_sum_choose]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.add_sub_cancel]
  -- F_{P+1} = 1 + Σ_r C(P−1−r, r+1): the leading 1, then the terms shifted by one place
  have h3 : F (Q + 3) = (∑ r ∈ Finset.range (Q + 1), (Q + 1 - r).choose (r + 1)) + 1 := by
    rw [F_eq_sum_choose, Finset.sum_range_succ', Finset.sum_range_succ]
    have hlast : (Q + 3 - 1 - (Q + 1 + 1)).choose (Q + 1 + 1) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    rw [hlast, add_zero, Nat.choose_zero_right]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [show Q + 3 - 1 - (j + 1) = Q + 1 - j by omega]
  rw [h1, h3, Finset.sum_add_distrib]
  omega

/-- **Theorem 1 (diary lines 1859–1896, pages 57–58).** "If P is a prime no., then
P = F(F_{P−1} + F_{P+1} − 1)." In modern terms `L_P ≡ 1 (mod P)` for the Lucas number `L_P` (Lucas, 1870s).

The diary's proof: write `m = F_{P−1} + F_{P+1} − 1` as a sum of brackets `ⁿC_r + ⁿ⁺¹C_{r+1}` with
`n = P − r − 2`; each bracket is `P/(r + 1) · ⁿC_r`. Then (page 58, from the scan): "Since this is a whole
no. ∴ r + 1 = F(ⁿC_r) as r + 1 ≠ F(P), P being prime. ∴ Each term of the R.H.S is a multiple of P."

What that step needs, and what is true, is that `r + 1` has no factor in common with `P`; that holds because
`r + 1 < P` and `P` is prime. (For the first bracket `r + 1 = 1`, which does divide `P`.)

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's argument; the detail added is why `r + 1` must divide
`ⁿC_r`. The diary's count of `(P − 1)/2` brackets assumes `P` odd; the sum here also covers `P = 2`.* -/
theorem theorem_1 {P : ℕ} (hP : P.Prime) : P ∣ F (P - 1) + F (P + 1) - 1 := by
  obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 2 := ⟨P - 2, by have := hP.two_le; omega⟩
  rw [show Q + 2 - 1 = Q + 1 from rfl, show Q + 2 + 1 = Q + 3 from rfl, sum_pairs]
  -- each bracket is a multiple of P
  refine Finset.dvd_sum fun r hr => ?_
  have hr' : r < Q + 1 := Finset.mem_range.mp hr
  -- (r + 1) · bracket = P · C(P−r−2, r): "rth term = P/(r+1) · ⁿC_r"
  have h := choose_pair (Q - r) r
  rw [show Q - r + r + 2 = Q + 2 by omega, show Q - r + 1 = Q + 1 - r by omega] at h
  -- "Since this is a whole no. ∴ r + 1 = F(ⁿC_r) as r + 1 ≠ F(P), P being prime"
  have hcop : Nat.Coprime (r + 1) (Q + 2) :=
    (Nat.coprime_of_lt_prime (Nat.succ_ne_zero r) (by omega) hP).symm
  have hdiv : r + 1 ∣ (Q - r).choose r := hcop.dvd_of_dvd_mul_left (Dvd.intro _ h)
  obtain ⟨t, ht⟩ := hdiv
  -- "∴ Each term of the R.H.S is a multiple of P": the bracket is P · t
  refine ⟨t, ?_⟩
  have h' : (r + 1) * ((Q - r).choose r + (Q + 1 - r).choose (r + 1)) = (r + 1) * ((Q + 2) * t) := by
    rw [h, ht]
    ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos r) h'

/-- **Diary lines 1885–1897 (page 58): the converse of Theorem 1 is false.** The diary goes on: "But if P is
not prime, there'll be atleast one r, 1 ≤ r ≤ (P−3)/2, such that r + 1 = F(P). Then let P = q(r+1) … All the
factors of the numerator are undivisible by (r+1) since they leaves remainders from 1 to r. Hence r + 1 ≠
F(ᴾ⁻ʳ⁻²C_r). But since r + 1 = F(P), P ≠ F(P · ⁿC_r/(r+1)). Hence, P ≠ F(F_{P+1} + F_{P−1} − 1), if P is not
prime."

Counterexample: `705 = 3 · 5 · 47` is not prime, and `705` divides `F_704 + F_706 − 1`. (The composite
numbers with this property are now called Bruckman–Lucas pseudoprimes; 705 is the smallest. The next are
2465, 2737, 3745, 4181.)

Where the diary's argument fails: it shows that one bracket of the sum is not a multiple of `P` and concludes
that the sum is not. A sum can be a multiple of `P` when a single term is not. (A smaller flaw: a product of
numbers none of which is a multiple of `r + 1` can still be a multiple of `r + 1` when `r + 1` is not prime.)

*Faithfulness: CORRECTED. The claim is false as written; what is true is Theorem 1 itself (`theorem_1`), the
"if P is prime" direction.* -/
theorem theorem_1_converse_false : ¬ Nat.Prime 705 ∧ 705 ∣ F (705 - 1) + F (705 + 1) - 1 := by
  refine ⟨by norm_num, ?_⟩
  rw [F_eq_fib, F_eq_fib]
  norm_num

/-! ## Theorem 2 (page 59) -/

/-- **Diary lines 1909–1911 (page 59).** "Let F_{P−1} R_P = R. ∴ F_{P+1} R_P = 1 − R
(∵ P = F[F_{P−1} + F_{P+1} − 1])."

*Faithfulness: FAITHFUL.* -/
theorem F_succ_prime_zmod {P : ℕ} (hP : P.Prime) :
    (F (P + 1) : ZMod P) = 1 - (F (P - 1) : ZMod P) := by
  have hdvd := theorem_1 hP
  have hpos : 1 ≤ F (P - 1) + F (P + 1) := le_add_left (F_pos (Nat.succ_pos P))
  have hz : ((F (P - 1) + F (P + 1) - 1 : ℕ) : ZMod P) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [Nat.cast_sub hpos, Nat.cast_add, Nat.cast_one] at hz
  linear_combination hz

/-- **Diary line 1913 (page 59).** "∴ F_P R_P = (F_{P+1} − F_{P−1}) R_P = 1 − 2R."

*Faithfulness: FAITHFUL.* -/
theorem F_prime_zmod {P : ℕ} (hP : P.Prime) :
    (F P : ZMod P) = 1 - 2 * (F (P - 1) : ZMod P) := by
  have hpos := hP.pos
  have hrule : F (P + 1) = F (P - 1) + F P := by
    have h := F_add_two (P - 1)
    rwa [show P - 1 + 2 = P + 1 by omega, show P - 1 + 1 = P by omega] at h
  have hcast : (F (P + 1) : ZMod P) = (F (P - 1) : ZMod P) + (F P : ZMod P) := by
    rw [hrule, Nat.cast_add]
  have h1 := F_succ_prime_zmod hP
  linear_combination h1 - hcast

/-- **Theorem 2 (diary lines 1906–1929, page 59), "very important theorem".** "If P is an odd prime no.,
P = F(F_{P−1}) or F(F_{P+1}). (P ≠ 5)." Known (Lucas, 1870s); the modern form is
`P ∣ F_{P − (5/P)}` with the Legendre symbol.

The diary's proof: let `R` be the remainder of `F_{P−1}`. By Theorem 1 the remainder of `F_{P+1}` is `1 − R`
and that of `F_P` is `1 − 2R`. Put these into `F_{P+1} F_{P−1} − F_P² = (−1)^P = −1`:
`R(1 − R) − (1 − 2R)² = −1`, so `5R(R − 1) = 0`. So either `P = 5`, or `R = 0`, or `R = 1`.

*Faithfulness: FAITHFUL. Line by line, with the remainders read in the integers mod `P`.* -/
theorem theorem_2 {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) (h5 : P ≠ 5) :
    P ∣ F (P - 1) ∨ P ∣ F (P + 1) := by
  have := Fact.mk hP
  -- "F_{P+1} R_P = 1 − R" and "F_P R_P = 1 − 2R"
  have h1 := F_succ_prime_zmod hP
  have h2 := F_prime_zmod hP
  -- "we have F_{P+1} F_{P−1} − (F_P)² = (−1)^P = −1 (∵ P is odd)"
  have hc : (F (P - 1) : ZMod P) * (F (P + 1) : ZMod P) - (F P : ZMod P) ^ 2 = -1 := by
    have hcz := cassini_nat hP.one_le
    rw [(hP.odd_of_ne_two hodd).neg_one_pow] at hcz
    have h := congrArg (Int.cast : ℤ → ZMod P) hcz
    push_cast at h
    exact h
  -- "Let F_{P−1} R_P = R"
  set R : ZMod P := (F (P - 1) : ZMod P) with hR
  -- "⇒ R(1 − R) − (1 − 2R)² = −1 ⇒ … ⇒ 5R(R − 1) = 0"
  rw [h1, h2] at hc
  have h5R : (5 : ZMod P) * R * (R - 1) = 0 := by linear_combination -hc
  -- "Either P = 5, or R = 0, 1"
  rcases mul_eq_zero.mp h5R with h | h
  · rcases mul_eq_zero.mp h with h | h
    · -- 5 is a multiple of P: P = 5, excluded
      exfalso
      have hdvd : P ∣ 5 := (ZMod.natCast_eq_zero_iff 5 P).mp (by exact_mod_cast h)
      exact h5 ((Nat.prime_dvd_prime_iff_eq hP (by norm_num)).mp hdvd)
    · -- R = 0: P = F(F_{P−1})
      exact Or.inl ((ZMod.natCast_eq_zero_iff _ _).mp h)
  · -- R = 1: the remainder of F_{P+1} is 1 − 1 = 0, P = F(F_{P+1})
    refine Or.inr ((ZMod.natCast_eq_zero_iff _ _).mp ?_)
    rw [h1]
    linear_combination -h

/-- Theorem 2 fails for `P = 5` (the diary's exception) and holds for `P = 2`, which the diary's proof
does not cover (it uses `(−1)^P = −1`): `F_4 = 3`, `F_6 = 8`, `F_5 = 5`, `F_3 = 2`. A numerical check, not
in the diary. -/
theorem theorem_2_small_cases : ¬ 5 ∣ F (5 - 1) ∧ ¬ 5 ∣ F (5 + 1) ∧ 5 ∣ F 5 ∧ 2 ∣ F (2 + 1) := by
  simp only [F_eq_fib]
  norm_num

/-- **Diary lines 1941–1945 (page 59), the Corr., first half.** "If P = F(F_{P−1}), F_{P−1} R_P = 0,
F_P R_P = 1 − 2·0 = 1." As a congruence.

No condition on `P` beyond being prime is needed.

*Faithfulness: FAITHFUL.* -/
theorem F_prime_modEq_one {P : ℕ} (hP : P.Prime) (h : P ∣ F (P - 1)) : (F P : ℤ) ≡ 1 [ZMOD P] := by
  have h0 : (F (P - 1) : ZMod P) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  have h2 := F_prime_zmod hP
  rw [h0, mul_zero, sub_zero] at h2
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  exact h2

/-- **Diary lines 1947–1949 (page 59), the Corr., second half.** "When P = F(F_{P+1}), F_{P−1} R_P = 1.
∴ F_P R_P = 1 − 2·1 = −1." As a congruence.

*Faithfulness: FAITHFUL.* -/
theorem F_prime_modEq_neg_one {P : ℕ} (hP : P.Prime) (h : P ∣ F (P + 1)) :
    (F P : ℤ) ≡ -1 [ZMOD P] := by
  have h0 : (F (P + 1) : ZMod P) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  have h1 := F_succ_prime_zmod hP
  have h2 := F_prime_zmod hP
  rw [h0] at h1
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  linear_combination h2 - 2 * h1

/-- **Diary line 1941 (page 59), the Corr. in the diary's notation:** "If P = F(F_{P±1}), then P = F(F_P ± 1)
⇒ F_P R_P = ∓1". Lower signs: if `P = F(F_{P−1})` then `P = F(F_P − 1)`.

*Faithfulness: FAITHFUL.* -/
theorem prime_dvd_F_sub_one {P : ℕ} (hP : P.Prime) (h : P ∣ F (P - 1)) : P ∣ F P - 1 := by
  have h1 := (F_prime_modEq_one hP h).symm
  rw [Int.modEq_iff_dvd] at h1
  have hpos : 1 ≤ F P := F_pos hP.pos
  have e : ((F P - 1 : ℕ) : ℤ) = (F P : ℤ) - 1 := by push_cast [Nat.cast_sub hpos]; ring
  exact Int.natCast_dvd_natCast.mp (e ▸ h1)

/-- **Diary line 1941 (page 59), the Corr. in the diary's notation,** upper signs: if `P = F(F_{P+1})`
then `P = F(F_P + 1)`.

*Faithfulness: FAITHFUL.* -/
theorem prime_dvd_F_add_one {P : ℕ} (hP : P.Prime) (h : P ∣ F (P + 1)) : P ∣ F P + 1 := by
  have h1 := (F_prime_modEq_neg_one hP h).symm
  rw [Int.modEq_iff_dvd] at h1
  have e : ((F P + 1 : ℕ) : ℤ) = (F P : ℤ) - -1 := by push_cast; ring
  exact Int.natCast_dvd_natCast.mp (e ▸ h1)

/-- **Diary lines 1931–1933 (page 59), the Note.** "F_P R_P = 1 − 2R = 1 − 2·0 or 1 − 2·1, i.e., 1 or −1.
∴ P = F(F_P ± 1)."

*Faithfulness: FAITHFUL.* -/
theorem prime_dvd_F_pm_one {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) (h5 : P ≠ 5) :
    P ∣ F P - 1 ∨ P ∣ F P + 1 := by
  rcases theorem_2 hP hodd h5 with h | h
  · exact Or.inl (prime_dvd_F_sub_one hP h)
  · exact Or.inr (prime_dvd_F_add_one hP h)

/-! ## "An important result" (pages 60–61) -/

/-- **Diary line 1955 (page 60).** The left side of the "important result":
`2^{m−1} + ²C₁ 2^{m−3} + ⁴C₂ 2^{m−5} + …`, the `j`th term (from `j = 0`) being `²ʲC_j · 2^{m−1−2j}`, for as
long as the power of 2 is a whole number.
-/
def centralSum (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range ((m + 1) / 2), (2 * j).choose j * 2 ^ (m - 1 - 2 * j)

/-- **Diary lines 1973–1974 (page 60).** "Again, multiplying (i) by 2": the sum for `2n + 2` is twice the
sum for `2n + 1`.

*Faithfulness: FAITHFUL.* -/
theorem centralSum_even_step (n : ℕ) : centralSum (2 * n + 2) = 2 * centralSum (2 * n + 1) := by
  unfold centralSum
  rw [show (2 * n + 2 + 1) / 2 = n + 1 by omega, show (2 * n + 1 + 1) / 2 = n + 1 by omega,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < n + 1 := Finset.mem_range.mp hj
  rw [show 2 * n + 2 - 1 - 2 * j = (2 * n + 1 - 1 - 2 * j) + 1 by omega, pow_succ]
  ring

/-- **Diary lines 1965–1971 (page 60).** "Multiplying by 4, we get … ∴ 2^{2n+2} + ²C₁ 2^{2n} + … +
²ⁿ⁺²C_{n+1} = …": the sum for `2n + 3` is four times the sum for `2n + 1`, plus one new term.

*Faithfulness: FAITHFUL.* -/
theorem centralSum_odd_step (n : ℕ) :
    centralSum (2 * n + 3) = 4 * centralSum (2 * n + 1) + (2 * n + 2).choose (n + 1) := by
  unfold centralSum
  rw [show (2 * n + 3 + 1) / 2 = n + 1 + 1 by omega, show (2 * n + 1 + 1) / 2 = n + 1 by omega,
    Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < n + 1 := Finset.mem_range.mp hj
    rw [show 2 * n + 3 - 1 - 2 * j = (2 * n + 1 - 1 - 2 * j) + 2 by omega, pow_add]
    ring
  · rw [show 2 * n + 3 - 1 - 2 * (n + 1) = 0 by omega, pow_zero, mul_one,
      show 2 * (n + 1) = 2 * n + 2 by ring]

/-- **Diary lines 1955 and 1958–1971 (page 60), the important result for odd `m = 2n + 1`.**
"2^{m−1} + ²C₁ 2^{m−3} + ⁴C₂ 2^{m−5} + … = m · ᵐ⁻¹C_{(m−1)/2} if m is odd."

The diary's proof (page 60, from the scan): "let's assume the result works for 2n + 1"; multiply by 4 and
add the new term `²ⁿ⁺²C_{n+1}`; the factorial computation `4(2n+1) ⌊2n/(⌊n ⌊n) = (2n+2) ²ⁿ⁺²C_{n+1}` gives
"if the result is true for 2n + 1, it is true for 2n + 3". It is true for `m = 1`.

*Faithfulness: FAITHFUL. The diary's induction; its factorial computation is the library fact
`Nat.succ_mul_centralBinom_succ`.* -/
theorem centralSum_odd (n : ℕ) : centralSum (2 * n + 1) = (2 * n + 1) * (2 * n).choose n := by
  induction n with
  | zero => simp [centralSum]
  | succ n ih =>
    -- 4(2n+1) C(2n, n) = (2n+2) C(2n+2, n+1)
    have key : (n + 1) * (2 * (n + 1)).choose (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n :=
      Nat.succ_mul_centralBinom_succ n
    rw [show 2 * (n + 1) = 2 * n + 2 by ring] at key ⊢
    rw [show 2 * n + 2 + 1 = 2 * n + 3 by ring, centralSum_odd_step, ih]
    calc 4 * ((2 * n + 1) * (2 * n).choose n) + (2 * n + 2).choose (n + 1)
        = 2 * (2 * (2 * n + 1) * (2 * n).choose n) + (2 * n + 2).choose (n + 1) := by ring
      _ = 2 * ((n + 1) * (2 * n + 2).choose (n + 1)) + (2 * n + 2).choose (n + 1) := by rw [key]
      _ = (2 * n + 3) * (2 * n + 2).choose (n + 1) := by ring

/-- **Diary lines 1956 and 1973–1977 (page 60), the important result for even `m = 2n + 2`.**
"… = (m/2) · ᵐC_{m/2} if m is even."

The diary's proof: multiply the odd case by 2, and `2(2n+1) ⌊2n/(⌊n ⌊n) = ((2n+2)/2) ²ⁿ⁺²C_{n+1}`.

*Faithfulness: FAITHFUL.* -/
theorem centralSum_even (n : ℕ) :
    centralSum (2 * n + 2) = (n + 1) * (2 * n + 2).choose (n + 1) := by
  have key : (n + 1) * (2 * (n + 1)).choose (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n :=
    Nat.succ_mul_centralBinom_succ n
  rw [show 2 * (n + 1) = 2 * n + 2 by ring] at key
  rw [centralSum_even_step, centralSum_odd, key]
  ring

/-- **Diary line 1989 (page 61).** "Thus, m = F(2^{m−1} + ²C₁ 2^{m−3} + …), m ∈ N."

For odd `m` this is read off the result. For even `m` the result is `(m/2) · ᵐC_{m/2}`, and the diary does not
say why that is a multiple of `m`: it is because `ᵐC_{m/2} = 2 · ᵐ⁻¹C_{m/2−1}`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The even case needs `(n+1) · ²ⁿ⁺²C_{n+1} = (2n+2) · ²ⁿ⁺¹C_n`.* -/
theorem dvd_centralSum {m : ℕ} (hm : 0 < m) : m ∣ centralSum m := by
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · -- m = 2n, n ≥ 1
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, centralSum_even]
    have h : (2 * n + 1 + 1) * (2 * n + 1).choose n = (2 * n + 1 + 1).choose (n + 1) * (n + 1) :=
      Nat.add_one_mul_choose_eq (2 * n + 1) n
    exact Dvd.intro ((2 * n + 1).choose n) (by rw [mul_comm (n + 1)]; exact h)
  · rw [centralSum_odd]
    exact Dvd.intro _ rfl

/-- **Diary lines 1522–1535 (Chapter 5, page 46), as used at line 1991.** "ᴾ⁻ⁿC_r R_P = (−1)^r ʳ⁺ⁿ⁻¹C_r R_P
if r ≤ P − n." Chapter 5 is outside this file, so the result is proved here from the library, in the
integers mod `P`: `⌊r · ᴾ⁻ⁿC_r = (P−n)(P−n−1)…(P−n−r+1)`, each factor `P − n − i` is `−(n + i)` mod `P`
("removing P's", as Chapter 5 says), and `⌊r` can be cancelled because `r < P`.

*Faithfulness: STATEMENT ONLY. An earlier result of the diary, cited at line 1991 without proof; proved here
from the library.* -/
theorem choose_prime_sub {P : ℕ} (hP : P.Prime) {n r : ℕ} (hn : 1 ≤ n) (h : r + n ≤ P) :
    ((P - n).choose r : ZMod P) = (-1) ^ r * ((r + n - 1).choose r : ZMod P) := by
  have := Fact.mk hP
  -- ⌊r is not a multiple of P
  have hr : (r.factorial : ZMod P) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hP.dvd_factorial]
    omega
  apply mul_left_cancel₀ hr
  -- ⌊r · C(P−n, r) = (P−n)(P−n−1)…(P−n−r+1)
  have hdesc : (r.factorial : ZMod P) * ((P - n).choose r : ZMod P)
      = ∏ i ∈ Finset.range r, ((P - n - i : ℕ) : ZMod P) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  -- ⌊r · C(r+n−1, r) = n(n+1)…(n+r−1)
  have hasc : (r.factorial : ZMod P) * ((r + n - 1).choose r : ZMod P)
      = ∏ i ∈ Finset.range r, ((n + i : ℕ) : ZMod P) := by
    rw [← Nat.cast_mul, show r + n - 1 = n + r - 1 by omega,
      ← Nat.ascFactorial_eq_factorial_mul_choose', Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
  -- P − n − i leaves the same remainder as −(n + i)
  have hterm : ∀ i ∈ Finset.range r, ((P - n - i : ℕ) : ZMod P) = -((n + i : ℕ) : ZMod P) := by
    intro i hi
    have hi' : i < r := Finset.mem_range.mp hi
    have hsum : P - n - i + (n + i) = P := by omega
    have hc : ((P - n - i + (n + i) : ℕ) : ZMod P) = 0 := by
      rw [hsum]
      exact ZMod.natCast_self P
    rw [Nat.cast_add] at hc
    exact eq_neg_of_add_eq_zero_left hc
  rw [hdesc, Finset.prod_congr rfl hterm, Finset.prod_neg, Finset.card_range, mul_left_comm, hasc]

/-- **Diary line 1991 (page 61).** "[Note: We have from chapter 5, ²ⁿC_n R_P = (−1)ⁿ ᴾ⁻ⁿ⁻¹C_n R_P. m =
F(2^{m−1} − ᵐ⁻²C₁ 2^{m−3} + ᵐ⁻³C₂ 2^{m−5} − …). This result shall be used soon to prove another important
theorem.]" Here for `m = P` prime, which is what the Chapter 5 formula needs and what Theorem 3 uses. The
alternating sum is `bracket 2 (−1) P`.

The diary's step: `²ʲC_j` and `(−1)^j ᴾ⁻¹⁻ʲC_j` leave the same remainder on division by `P`. So the sum of the
"important result", which is a multiple of `P`, leaves the same remainder as the alternating sum.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary gives only the note and the conclusion; the term-by-term
comparison is written out. (See `bracket_two_neg_one`: the alternating sum is in fact exactly `m`.)* -/
theorem prime_dvd_altSum {P : ℕ} (hP : P.Prime) : (P : ℤ) ∣ bracket 2 (-1) P := by
  have := Fact.mk hP
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  -- the sum of the important result is a multiple of P
  have h0 : ((centralSum P : ℕ) : ZMod P) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_centralSum hP.pos)
  refine Eq.trans ?_ h0
  rw [bracket, centralSum]
  push_cast
  -- the terms of the alternating sum beyond the middle are zero
  have hsub : Finset.range ((P + 1) / 2) ⊆ Finset.range P := by
    intro j hj
    rw [Finset.mem_range] at hj ⊢
    have := hP.two_le
    omega
  have hzero : ∀ j ∈ Finset.range P, j ∉ Finset.range ((P + 1) / 2) →
      (-1 : ZMod P) ^ j * ((P - 1 - j).choose j : ZMod P) * 2 ^ (P - 1 - 2 * j) = 0 := by
    intro j _ hj
    rw [Finset.mem_range, not_lt] at hj
    have hP2 := hP.two_le
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [← Finset.sum_subset hsub hzero]
  -- term by term: (−1)^j C(P−1−j, j) leaves the same remainder as C(2j, j)
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hch := choose_prime_sub hP (n := j + 1) (r := j) (by omega) (by omega)
  rw [show P - (j + 1) = P - 1 - j by omega, show j + (j + 1) - 1 = 2 * j by omega] at hch
  rw [hch, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

/-- **Not in the diary.** The alternating sum of line 1991 is not just a multiple of `m`: it is equal to
`m`, for every whole number `m`. (Both sides obey `x_{m+2} = 2 x_{m+1} − x_m`.) So the divisibility the
diary needs holds for a simpler reason than the one it gives, and for all `m`, not only primes. -/
theorem bracket_two_neg_one (m : ℕ) : bracket 2 (-1) m = m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m h0 h1 =>
    rw [bracket_rule, h0, h1]
    push_cast
    ring

/-! ## The Corr. of page 63 (used in Theorem 3, Case II) -/

/-- **Diary lines 2077–2078 (page 63).** "F_{k+1} R_a = b, F_k R_a = 0 … F_{k+2} R_a = b and so on …
F_{k+n} R_a = b F_n R_a": if `a` divides `F_k`, then from index `k` on the series repeats itself, multiplied
by `b`, as far as remainders on division by `a` go.

*Faithfulness: FAITHFUL, DETAIL ADDED. "And so on" is made an induction on `n`.* -/
theorem F_add_modEq {a b : ℤ} {k : ℕ} (hk : (F k : ℤ) ≡ 0 [ZMOD a])
    (hb : (F (k + 1) : ℤ) ≡ b [ZMOD a]) (n : ℕ) : (F (k + n) : ℤ) ≡ b * F n [ZMOD a] := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using hk
  | one => simpa using hb
  | more n h0 h1 =>
    have e : F (k + (n + 2)) = F (k + n) + F (k + (n + 1)) := F_add_two (k + n)
    rw [e, F_add_two n]
    push_cast
    rw [mul_add]
    exact h0.add h1

/-- **Diary lines 2074–2082 (page 63), the Corr.** "If F_k R_a = 0, F_{k−1} R_a = b then
F_{nk−1} R_a = bⁿ R_a." As a congruence, with `b` any integer (the diary uses it with `b = ±1`).

The diary's proof: `F_{k+n}` leaves the remainder of `b F_n`; so `F_{2k−1}` leaves that of `b F_{k−1}`, which
is `b²`; "similarly F_{3k−1} R_a = b³".

*Faithfulness: FAITHFUL, DETAIL ADDED. "Similarly" is made an induction on `n`.* -/
theorem corollary_powers {a b : ℤ} {k : ℕ} (hk0 : 1 ≤ k) (hk : (F k : ℤ) ≡ 0 [ZMOD a])
    (hb : (F (k - 1) : ℤ) ≡ b [ZMOD a]) {n : ℕ} (hn : 1 ≤ n) :
    (F (n * k - 1) : ℤ) ≡ b ^ n [ZMOD a] := by
  -- "F_{k+1} R_a = b": F_{k+1} = F_k + F_{k−1}
  have hb1 : (F (k + 1) : ℤ) ≡ b [ZMOD a] := by
    have e : F (k + 1) = F (k - 1) + F k := by
      have h := F_add_two (k - 1)
      rwa [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at h
    rw [e]
    push_cast
    simpa using hb.add hk
  induction n, hn using Nat.le_induction with
  | base => simpa using hb
  | succ n hn ih =>
    -- F_{(n+1)k − 1} = F_{k + (nk − 1)}, which leaves the remainder of b · F_{nk−1}, that is b · bⁿ
    have e : (n + 1) * k - 1 = k + (n * k - 1) := by
      have hpos : 1 ≤ n * k := Nat.mul_pos hn hk0
      rw [add_mul, one_mul]
      omega
    rw [e, pow_succ, mul_comm (b ^ n) b]
    exact (F_add_modEq hk hb1 (n * k - 1)).trans (ih.mul_left b)

/-- **Diary line 2047 (page 62), second half.** "… and F_{nk+1} R_P = (F_{k+1})ⁿ R_P": if `a` divides `F_k`
then `F_{nk+1}` leaves the remainder of `(F_{k+1})ⁿ`.

*Faithfulness: FAITHFUL, DETAIL ADDED. "In this way we can prove": the same induction as
`corollary_powers`.* -/
theorem corollary_powers_succ {a : ℤ} {k : ℕ} (hk : (F k : ℤ) ≡ 0 [ZMOD a]) (n : ℕ) :
    (F (n * k + 1) : ℤ) ≡ (F (k + 1) : ℤ) ^ n [ZMOD a] := by
  induction n with
  | zero => simp [Int.ModEq.refl]
  | succ n ih =>
    have e : (n + 1) * k + 1 = k + (n * k + 1) := by ring
    rw [e, pow_succ, mul_comm ((F (k + 1) : ℤ) ^ n)]
    exact (F_add_modEq hk (Int.ModEq.refl _) (n * k + 1)).trans (ih.mul_left _)

/-- **The Corr. of page 63 in the diary's own form,** with remainders of whole numbers: if
`F_k R_a = 0` and `F_{k−1} R_a = b` then `F_{nk−1} R_a = bⁿ R_a` (for `k ≥ 1`, `n ≥ 1`).

*Faithfulness: FAITHFUL. It is `corollary_powers` read with remainders.* -/
theorem corollary_powers_rem {a b k n : ℕ} (hk0 : 1 ≤ k) (hn : 1 ≤ n) (hk : F k % a = 0)
    (hb : F (k - 1) % a = b) : F (n * k - 1) % a = b ^ n % a := by
  have hk' : (F k : ℤ) ≡ 0 [ZMOD (a : ℤ)] :=
    (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hk)).modEq_zero_int
  have hb' : (F (k - 1) : ℤ) ≡ (b : ℤ) [ZMOD (a : ℤ)] := by
    rw [Int.natCast_modEq_iff, Nat.ModEq, ← hb, Nat.mod_mod]
  have h := corollary_powers hk0 hk' hb' hn
  have h' : (F (n * k - 1) : ℤ) ≡ ((b ^ n : ℕ) : ℤ) [ZMOD (a : ℤ)] := by
    push_cast
    exact h
  exact Int.natCast_modEq_iff.mp h'

/-! ## Theorem 3, Case II: powers of a prime (pages 61–62) -/

/-- **Diary lines 2027–2029 (page 62).** "∴ C R_P = ±2. Hence we need to prove that
P = F(2^{P−1} − ᴾ⁻²C₁ 2^{P−3} + …) (∵ P − 1, P − 3 are even)": in the bracket only even powers of `c` occur
(for odd `P`), so its remainder depends only on the remainder of `c²`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's remark in brackets, written out term by term.* -/
theorem bracket_modEq_of_sq {P : ℕ} (hodd : Odd P) {c d : ℤ} (e : ℤ)
    (h : c ^ 2 ≡ d ^ 2 [ZMOD P]) : bracket c e P ≡ bracket d e P [ZMOD P] := by
  unfold bracket
  refine Int.ModEq.sum fun j _ => ?_
  by_cases hj : 2 * j ≤ P - 1
  · -- the power P − 1 − 2j is even
    obtain ⟨t, ht⟩ : ∃ t, P - 1 - 2 * j = 2 * t := by
      obtain ⟨s, hs⟩ := hodd
      exact ⟨s - j, by omega⟩
    rw [ht, pow_mul, pow_mul]
    exact Int.ModEq.mul_left _ (h.pow t)
  · -- beyond the middle the binomial coefficient is zero
    have hz : ((P - 1 - j).choose j : ℤ) = 0 := by
      exact_mod_cast Nat.choose_eq_zero_of_lt (by omega)
    rw [hz, mul_zero, zero_mul, zero_mul]

/-- **Diary lines 2013–2039 and 2039–2053 (pages 61–62), the step of Case II.** If `P` is an odd prime, `K`
is even, `P = F(F_K)` and `F_{K−1} R_P = ±1`, then `P · F_K` is a factor of `F_{PK}`.

The diary's argument (page 61, from the scan): "F_{Pk} = F_k (c^{P−1} − ᴾ⁻²C₁ c^{P−3} + …) where
c = F_{k−1} + F_{k+1}" (formula (1) of §6.4 with the sign `(−1)^{k−1} = −1`). Now
`C R_P = (2F_{K−1} + F_K) R_P = 2F_{K−1} R_P = ±2`. The powers of `C` are even, so the bracket leaves the
remainder of `2^{P−1} − ᴾ⁻²C₁ 2^{P−3} + …`, "which is already proved" to be a multiple of `P`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary does this for `K = k` (lines 2013–2039) and again for
`K = P^{n−1} k` (lines 2039–2053); it is one statement here. Made explicit: the minus signs in the diary's
bracket need `K` even (true of `k = P ± 1` and of its multiples; the diary does not say it).* -/
theorem lifting {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) {K : ℕ} (hK0 : 1 ≤ K) (hKeven : Even K)
    (hK : (F K : ℤ) ≡ 0 [ZMOD P])
    (hpm : (F (K - 1) : ℤ) ≡ 1 [ZMOD P] ∨ (F (K - 1) : ℤ) ≡ -1 [ZMOD P]) :
    (P : ℤ) * (F K : ℤ) ∣ (F (P * K) : ℤ) := by
  -- "C R_P = (2F_{k−1} + F_k) R_P = 2F_{k−1} R_P = ±2", so C² leaves the remainder of 2²
  have hc : cLucas K = 2 * (F (K - 1) : ℤ) + (F K : ℤ) := by
    rw [cLucas_eq, show (K : ℤ) - 1 = ((K - 1 : ℕ) : ℤ) by omega, Fz_natCast, Fz_natCast]
  have hc' : cLucas K ≡ 2 * (F (K - 1) : ℤ) [ZMOD P] := by
    rw [hc]
    simpa using (Int.ModEq.refl (2 * (F (K - 1) : ℤ))).add hK
  have hc2 : cLucas K ^ 2 ≡ 2 ^ 2 [ZMOD P] := by
    rcases hpm with h | h
    · have h2 : cLucas K ≡ 2 [ZMOD P] := hc'.trans (by simpa using h.mul_left 2)
      exact h2.pow 2
    · have h2 : cLucas K ≡ -2 [ZMOD P] := hc'.trans (by simpa using h.mul_left 2)
      have h3 := h2.pow 2
      rwa [neg_sq] at h3
  -- K is even, so the sign (−1)^{K−1} is −1
  have he : minusOnePow ((K : ℤ) - 1) = -1 := by
    have hKz : Even (K : ℤ) := by exact_mod_cast hKeven
    exact minusOnePow_odd (hKz.sub_odd odd_one)
  -- formula (1) of §6.4 with m = P
  have hexp := F_mul_expansion (K : ℤ) P
  rw [he] at hexp
  -- the bracket leaves the remainder of 2^{P−1} − C(P−2,1) 2^{P−3} + …, a multiple of P
  have hbr : (P : ℤ) ∣ bracket (cLucas K) (-1) P := by
    have h1 := bracket_modEq_of_sq (hP.odd_of_ne_two hodd) (-1) hc2
    have h2 : bracket 2 (-1) P ≡ 0 [ZMOD P] := (prime_dvd_altSum hP).modEq_zero_int
    exact Int.modEq_zero_iff_dvd.mp (h1.trans h2)
  -- so P · F_K divides F_{PK}
  have hcast : (F (P * K) : ℤ) = Fz ((K : ℤ) * (P : ℤ)) := by
    rw [show (K : ℤ) * (P : ℤ) = ((P * K : ℕ) : ℤ) by push_cast; ring, Fz_natCast]
  rw [hcast, hexp, Fz_natCast, mul_comm (P : ℤ)]
  exact mul_dvd_mul_left _ hbr

/-- **Theorem 3, Case II (diary lines 2008–2056, pages 61–62).** "Now we shall prove that
Pⁿ = F(F_{P^{n−1} k}) where k = P ± 1 and P = F(F_k)." Here with `n + 1` in place of `n`, for an odd prime
`P` and an even `k ≥ 1` with `P = F(F_k)` and `F_{k−1} R_P = ±1` (true of `k = P ± 1`; see the next two
results).

The diary's proof: induction on `n`. If `Pⁿ = F(F_K)` for `K = P^{n−1} k`, then `F_{K−1}` leaves the
remainder `(F_{k−1})^{P^{n−1}} = ±1` (the Corr. of page 63), so the step above applies to `K`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's induction, using `lifting` for both its base step
(`n = 2`) and its inductive step.* -/
theorem prime_pow_dvd {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) {k : ℕ} (hk0 : 1 ≤ k) (hkeven : Even k)
    (hk : P ∣ F k)
    (hpm : (F (k - 1) : ℤ) ≡ 1 [ZMOD P] ∨ (F (k - 1) : ℤ) ≡ -1 [ZMOD P]) (n : ℕ) :
    P ^ (n + 1) ∣ F (P ^ n * k) := by
  have hkz : (F k : ℤ) ≡ 0 [ZMOD P] := (Int.natCast_dvd_natCast.mpr hk).modEq_zero_int
  induction n with
  | zero => simpa using hk
  | succ n ih =>
    have hN : 1 ≤ P ^ n := Nat.one_le_pow _ _ hP.pos
    have hK0 : 1 ≤ P ^ n * k := Nat.mul_pos hN hk0
    have hKeven : Even (P ^ n * k) := hkeven.mul_left _
    -- P = F(F_K)
    have hKz : (F (P ^ n * k) : ℤ) ≡ 0 [ZMOD P] := by
      have h : P ∣ F (P ^ n * k) := (dvd_pow_self P (Nat.succ_ne_zero n)).trans ih
      exact (Int.natCast_dvd_natCast.mpr h).modEq_zero_int
    -- "F_{nk−1} R_P = (F_{k−1})ⁿ R_P": the remainder of F_{K−1} is (±1)^{Pⁿ} = ±1
    have hKpm : (F (P ^ n * k - 1) : ℤ) ≡ 1 [ZMOD P] ∨ (F (P ^ n * k - 1) : ℤ) ≡ -1 [ZMOD P] := by
      rcases hpm with h | h
      · left
        simpa using corollary_powers hk0 hkz h hN
      · have h' := corollary_powers hk0 hkz h hN
        rcases neg_one_pow_eq_or ℤ (P ^ n) with h1 | h1
        · left; rwa [h1] at h'
        · right; rwa [h1] at h'
    -- the step: P · F_K divides F_{PK}
    have hlift := lifting hP hodd hK0 hKeven hKz hKpm
    have hz : (P : ℤ) ^ (n + 1 + 1) ∣ (F (P * (P ^ n * k)) : ℤ) := by
      have h1 : (P : ℤ) ^ (n + 1) ∣ (F (P ^ n * k) : ℤ) := by exact_mod_cast ih
      calc (P : ℤ) ^ (n + 1 + 1) = P * (P : ℤ) ^ (n + 1) := by ring
        _ ∣ P * (F (P ^ n * k) : ℤ) := mul_dvd_mul_left _ h1
        _ ∣ (F (P * (P ^ n * k)) : ℤ) := hlift
    rw [show P ^ (n + 1) * k = P * (P ^ n * k) by ring]
    exact_mod_cast hz

/-- **Case II with `k = P − 1` (diary lines 2010–2011, 2027).** If `P = F(F_{P−1})` then
`P^{n+1} = F(F_{Pⁿ(P−1)})`.

The remainder needed is that of `F_{k−1} = F_{P−2} = F_P − F_{P−1}`, which is `1 − 0 = 1` by the Corr. of
Theorem 2. (`P = 2` cannot occur: `F_1 = 1`.)

*Faithfulness: FAITHFUL, DETAIL ADDED.* -/
theorem prime_pow_dvd_pred {P : ℕ} (hP : P.Prime) (h : P ∣ F (P - 1)) (n : ℕ) :
    P ^ (n + 1) ∣ F (P ^ n * (P - 1)) := by
  have hodd : P ≠ 2 := by
    rintro rfl
    simp at h
  have h3 : 3 ≤ P := by
    have := hP.two_le
    omega
  refine prime_pow_dvd hP hodd (by omega) ?_ h ?_ n
  · -- P − 1 is even
    obtain ⟨s, hs⟩ := hP.odd_of_ne_two hodd
    exact ⟨s, by omega⟩
  · -- F_{P−2} = F_P − F_{P−1} leaves remainder 1
    left
    have hrule : F P = F (P - 1 - 1) + F (P - 1) := by
      have h' := F_add_two (P - 1 - 1)
      rwa [show P - 1 - 1 + 2 = P by omega, show P - 1 - 1 + 1 = P - 1 by omega] at h'
    have h1 := F_prime_modEq_one hP h
    have h0 : (F (P - 1) : ℤ) ≡ 0 [ZMOD P] := (Int.natCast_dvd_natCast.mpr h).modEq_zero_int
    rw [hrule] at h1
    push_cast at h1
    simpa using h1.sub h0

/-- **Case II with `k = P + 1` (diary lines 2010–2011, 2024).** If `P` is an odd prime and
`P = F(F_{P+1})` then `P^{n+1} = F(F_{Pⁿ(P+1)})`.

The remainder needed is that of `F_{k−1} = F_P`, which is `−1` by the Corr. of Theorem 2.

*Faithfulness: FAITHFUL, DETAIL ADDED.* -/
theorem prime_pow_dvd_succ {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) (h : P ∣ F (P + 1)) (n : ℕ) :
    P ^ (n + 1) ∣ F (P ^ n * (P + 1)) := by
  refine prime_pow_dvd hP hodd (by omega) ?_ h ?_ n
  · -- P + 1 is even
    obtain ⟨s, hs⟩ := hP.odd_of_ne_two hodd
    exact ⟨s + 1, by omega⟩
  · right
    rw [Nat.add_sub_cancel]
    exact F_prime_modEq_neg_one hP h

/-- **Diary lines 2087–2088 (page 63), the Note for `P = 2`.** "In proving the above theorem we have used
the fact that C R_P = ±2, but when P is 2, C R_2 = 0. Hence F_{Pⁿk} = F_{P^{n−1}k} (0) ⇒
P^{n+1} = F(F_{Pⁿk})." Here `k = 3` (`F_3 = 2`): `2^{n+1} = F(F_{2ⁿ·3})`.

*Faithfulness: FAITHFUL. `F_{2K} = C · F_K` (§6.4) and `C = 2F_{K−1} + F_K` is even when `F_K` is.* -/
theorem two_pow_dvd (n : ℕ) : 2 ^ (n + 1) ∣ F (2 ^ n * 3) := by
  induction n with
  | zero => norm_num [F_eq_fib]
  | succ n ih =>
    -- F_K is even
    have h2 : (2 : ℤ) ∣ (F (2 ^ n * 3) : ℤ) := by
      exact_mod_cast (dvd_pow_self 2 (Nat.succ_ne_zero n)).trans ih
    -- so C = 2F_{K−1} + F_K is even: "C R_2 = 0"
    have hc : (2 : ℤ) ∣ cLucas ((2 ^ n * 3 : ℕ) : ℤ) := by
      rw [cLucas_eq, Fz_natCast]
      exact dvd_add (dvd_mul_right 2 _) h2
    -- F_{2K} = C · F_K
    have hF : (F (2 * (2 ^ n * 3)) : ℤ) = cLucas ((2 ^ n * 3 : ℕ) : ℤ) * (F (2 ^ n * 3) : ℤ) := by
      have h := F_mul_two ((2 ^ n * 3 : ℕ) : ℤ)
      rw [show ((2 ^ n * 3 : ℕ) : ℤ) * 2 = ((2 * (2 ^ n * 3) : ℕ) : ℤ) by push_cast; ring,
        Fz_natCast, Fz_natCast] at h
      exact h
    have hz : (2 : ℤ) ^ (n + 1 + 1) ∣ (F (2 * (2 ^ n * 3)) : ℤ) := by
      rw [hF, pow_succ']
      exact mul_dvd_mul hc (by exact_mod_cast ih)
    rw [show 2 ^ (n + 1) * 3 = 2 * (2 ^ n * 3) by ring]
    exact_mod_cast hz

/-- **Not in the diary** (a consequence of formula (1) of §6.5): `c² = 5 F_k² + 4(−1)^k`, where
`c = F_{k−1} + F_{k+1}`. In modern terms `L_k² − 5F_k² = 4(−1)^k`. Used only to fill the gap at `P = 5`. -/
theorem cLucas_sq (k : ℤ) : cLucas k ^ 2 = 5 * Fz k ^ 2 + 4 * minusOnePow k := by
  have hc := cassini k
  rw [Fz_add_one k] at hc
  rw [cLucas_eq]
  linear_combination 4 * hc

/-- **Not in the diary.** `5 · F_K` is a factor of `F_{5K}`, for every `K`. By formula (1) of §6.4 with
`m = 5`, `F_{5K} = F_K (c⁴ + 3e c² + 1)` with `e = (−1)^{K−1}`, and `c² = 5F_K² − 4e` makes the bracket
`5(5F_K⁴ − 5e F_K² + 1)`. Used only to fill the gap at `P = 5`. -/
theorem five_mul_dvd (K : ℤ) : 5 * Fz K ∣ Fz (K * 5) := by
  have hexp := F_mul_expansion K 5
  push_cast at hexp
  have hb : bracket (cLucas K) (minusOnePow (K - 1)) 5
      = cLucas K ^ 4 + 3 * minusOnePow (K - 1) * cLucas K ^ 2 + minusOnePow (K - 1) ^ 2 := by
    -- the five terms: ⁴C₀ = 1, ³C₁ = 3, ²C₂ = 1, ¹C₃ = 0, ⁰C₄ = 0
    have h40 : Nat.choose 4 0 = 1 := by decide
    have h31 : Nat.choose 3 1 = 3 := by decide
    have h22 : Nat.choose 2 2 = 1 := by decide
    have h13 : Nat.choose 1 3 = 0 := by decide
    have h04 : Nat.choose 0 4 = 0 := by decide
    rw [bracket]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceMul, h40,
      h31, h22, h13, h04]
    push_cast
    ring
  have hsq := cLucas_sq K
  have hε : minusOnePow K * minusOnePow K = 1 := minusOnePow_mul_self K
  have hc4 : cLucas K ^ 4 = (5 * Fz K ^ 2 + 4 * minusOnePow K) ^ 2 := by
    rw [← hsq]
    ring
  have hval : bracket (cLucas K) (minusOnePow (K - 1)) 5
      = 5 * (5 * Fz K ^ 4 + 5 * minusOnePow K * Fz K ^ 2 + 1) := by
    rw [hb, minusOnePow_pred, hc4, hsq]
    linear_combination 5 * hε
  rw [hexp, hval]
  exact Dvd.intro (5 * Fz K ^ 4 + 5 * minusOnePow K * Fz K ^ 2 + 1) (by ring)

/-- **GAP IN THE DIARY: the prime 5.** Theorem 2 excludes `P = 5`, and indeed `5` divides neither `F_4 = 3`
nor `F_6 = 8`. But Case I of Theorem 3 says "It is already proved, a = F(F_{a±1})" for every prime `a`, and
Case II takes `k = P ± 1` with `P = F(F_k)`. For `P = 5` there is no such `k`, and the diary's step fails too
(`C R_5` is not `±2`). The theorem is still true for powers of 5, with `k = 5`: `5^{n+1} = F(F_{5^{n+1}})`.

*Faithfulness: GAP FILLED. Not the diary's argument. It uses the diary's formula (1) of §6.4 with `m = 5` and
its formula (1) of §6.5 (through `five_mul_dvd`).* -/
theorem five_pow_dvd (n : ℕ) : 5 ^ (n + 1) ∣ F (5 ^ (n + 1)) := by
  induction n with
  | zero => norm_num [F_eq_fib]
  | succ n ih =>
    have h := five_mul_dvd ((5 ^ (n + 1) : ℕ) : ℤ)
    rw [show ((5 ^ (n + 1) : ℕ) : ℤ) * 5 = ((5 ^ (n + 1 + 1) : ℕ) : ℤ) by push_cast; ring,
      Fz_natCast, Fz_natCast] at h
    have hz : (5 : ℤ) ^ (n + 1 + 1) ∣ (F (5 ^ (n + 1 + 1)) : ℤ) := by
      have h1 : (5 : ℤ) ^ (n + 1) ∣ (F (5 ^ (n + 1)) : ℤ) := by exact_mod_cast ih
      calc (5 : ℤ) ^ (n + 1 + 1) = 5 * (5 : ℤ) ^ (n + 1) := by ring
        _ ∣ 5 * (F (5 ^ (n + 1)) : ℤ) := mul_dvd_mul_left _ h1
        _ ∣ (F (5 ^ (n + 1 + 1)) : ℤ) := h
    exact_mod_cast hz

/-! ## Theorem 3 (pages 61–63) -/

/-- **Theorem 3, Cases I and II together (diary lines 2001–2056 and 2087–2088).** Every power `pⁿ`
(`n ≥ 1`) of a prime divides some `F_k` with `k > 0`.

- `p` odd, `p ≠ 5`: `k = p^{n−1}(p ± 1)`, by Theorem 2 and Case II (`prime_pow_dvd_pred`,
  `prime_pow_dvd_succ`).
- `p = 2`: `k = 2^{n−1} · 3`, by the diary's Note (`two_pow_dvd`).
- `p = 5`: `k = 5ⁿ`. The diary does not cover this case (`five_pow_dvd`).

*Faithfulness: GAP FILLED. The diary's proof for every prime except 5; the case `p = 5` is missing from the
diary and is filled here.* -/
theorem theorem_3_prime_pow {p n : ℕ} (hp : p.Prime) (hn : 0 < n) : ∃ k, 0 < k ∧ p ^ n ∣ F k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_cases h2 : p = 2
  · subst h2
    exact ⟨2 ^ m * 3, by positivity, two_pow_dvd m⟩
  by_cases h5 : p = 5
  · subst h5
    exact ⟨5 ^ (m + 1), by positivity, five_pow_dvd m⟩
  have hpos : 0 < p ^ m := Nat.pow_pos hp.pos
  have hp2 : 2 ≤ p := hp.two_le
  rcases theorem_2 hp h2 h5 with h | h
  · exact ⟨p ^ m * (p - 1), Nat.mul_pos hpos (by omega), prime_pow_dvd_pred hp h m⟩
  · exact ⟨p ^ m * (p + 1), Nat.mul_pos hpos (by omega), prime_pow_dvd_succ hp h2 h m⟩

/-- **Theorem 3 (diary lines 1995–2068, pages 61–63).** "If a be any no., prime or composite, then there
must be a no. k such that a = F(F_k)." Known: every whole number divides some Fibonacci number with positive
index (Lucas, 1870s; the least such index is now called the rank of apparition, or Fibonacci entry point).

As written the statement is trivially true with `k = 0`, since `F_0 = 0`; the diary's proof produces a `k > 0`,
and that is what is stated here.

The diary's Case III: "If a = P₁^{n₁} P₂^{n₂} … Obviously a = F(F_K)" with `K` the product of the indices
found for the prime powers. "Obviously" is: each prime power divides `F_K` because its own index divides `K`
(§6.4), and prime powers of different primes have no common factor.

*Faithfulness: GAP FILLED. Cases I–III follow the diary, with "obviously" in Case III written out. The gap
is the prime 5, in Cases I and II (see `five_pow_dvd`).* -/
theorem theorem_3 {a : ℕ} (ha : 0 < a) : ∃ k, 0 < k ∧ a ∣ F k := by
  induction a using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn => exact theorem_3_prime_pow hp hn
  | zero => exact absurd ha (lt_irrefl 0)
  | one => exact ⟨1, one_pos, one_dvd _⟩
  | coprime a b ha1 hb1 hab iha ihb =>
    obtain ⟨ka, hka, hda⟩ := iha (by omega)
    obtain ⟨kb, hkb, hdb⟩ := ihb (by omega)
    -- a = F(F_{ka}) = F(F_{ka·kb}) and b = F(F_{kb}) = F(F_{ka·kb}); a, b have no common factor
    refine ⟨ka * kb, Nat.mul_pos hka hkb, hab.mul_dvd_of_dvd_of_dvd ?_ ?_⟩
    · exact hda.trans (F_dvd_F_mul ka kb)
    · rw [mul_comm ka kb]
      exact hdb.trans (F_dvd_F_mul kb ka)

/-- **Diary lines 2069–2072 (page 63), the Note.** "If for all r, k_r = P_r − 1 then
[the index] = P₁^{n₁−1} … P_m^{n_m−1} (P₁ − 1) … (P_m − 1) = C_a. ∴ In that case, a = F(F_{C_a})." Here `C_a`
is the coprime tendency of Chapter 4, the modern Euler totient `φ(a)`: if every prime factor `p` of `a`
divides `F_{p−1}`, then `a` divides `F_{φ(a)}`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's remark, with the product formula for `C_a` taken from the
library's totient (`Nat.totient_prime_pow`, `Nat.totient_mul`); Chapter 4 is outside this file.* -/
theorem dvd_F_totient {a : ℕ} (h : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ F (p - 1)) :
    a ∣ F (Nat.totient a) := by
  induction a using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.totient_prime_pow hp hn, Nat.add_sub_cancel]
    exact prime_pow_dvd_pred hp (h p hp (dvd_pow_self p (Nat.succ_ne_zero m))) m
  | zero => simp
  | one => exact one_dvd _
  | coprime a b ha1 hb1 hab iha ihb =>
    have hda := iha fun p hp hpa => h p hp (hpa.mul_right b)
    have hdb := ihb fun p hp hpb => h p hp (hpb.mul_left a)
    rw [Nat.totient_mul hab]
    refine hab.mul_dvd_of_dvd_of_dvd ?_ ?_
    · exact hda.trans (F_dvd_F_mul _ _)
    · rw [mul_comm]
      exact hdb.trans (F_dvd_F_mul _ _)

end Rediscovery.V1.Ch6
