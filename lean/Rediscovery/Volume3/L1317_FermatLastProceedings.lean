import Rediscovery.Volume1.Ch2_Sec1_Theorem1

/-!
# Volume 3, lines 1503–1561: "Chapter 5. Fermat's last Theorem (My proceedings) (integers)"

Notebook: `diary/volume_3/advanced_mathematics.md` lines 1503–1561.

**Status of the statement.** Fermat's Last Theorem is true (Wiles, 1995). The notebook does not prove it.
The passage is headed "My proceedings" and ends "To be contd." (it is taken up again at lines 3083–3086 of
the same volume, in another file). **Nothing in this file states Fermat's Last Theorem as a theorem.** The
results below are the steps the notebook takes; each is a true statement about whole numbers `a`, `b`, `c`
*assumed* to satisfy `a^P + b^P = c^P`. By Wiles's theorem no such numbers exist with `abc ≠ 0` and `P ≥ 3`;
the proofs here do not use that.

**What the passage does.**

1. `P = F(a + b − c)` (equation (0), (1)), from Fermat's little theorem. Correct.
2. `c^P = (a + b)(k(a + b) + P b^{P−1})` (equation (2)). Correct.
3. `a`, `b`, `c` may be taken relatively prime. Correct.
4. `P = F(a + b)` gives `P = F(c)` (equation (3)). Correct.
5. **"Thus P = F(a+b) results in contradiction."** *Not shown.* What is shown is that `P = F(a + b)` and
   `P = F(c − a)` cannot both hold (`not_both`). The notebook then appeals to the symmetry of the equation
   under `(a, b, c) → (c, −a, b)`; that symmetry turns one of the two conditions into the other, it does
   not make both hold together. `P = F(a + b)` is the same as `P = F(c)` (`dvd_add_iff_dvd_c`), so the
   claim is that `P` cannot divide `c`: this is (one third of) the **second case** of Fermat's Last
   Theorem, which these methods do not reach. See `dvd_add_consistent_with_what_is_used`.
6. Under the assumption `P ≠ F(a + b)` (from here on an assumption, not a result): `a + b` and
   `c^P/(a + b)` are coprime (5); `a + b = m^P` with `m` and `c/m` coprime; `P = F(c/m − 1)` and
   `P = F(c − m)`. All correct. These are the relations of Barlow (1810) and Abel (1823) for the
   "first case" (names and dates from memory), with the congruence `c/m ≡ 1 (mod P)` added.

**Relation to Volume 2** (`diary/volume_2/raw_research_notebook.md` lines 732–804;
`Volume2/L0582_FermatLast.lean`, `Volume2/L0621_FermatLastAttempt.lean`). Volume 2 reaches the same relations
`a + b = c₁^m`, `(a^m + b^m)/(a + b) = c₂^m`. There the case in which the exponent divides the linear factor
was worked on (for `a^m − b^m = c^m`: `m(a − b) = p^m`, then a dead end), and for `a^m + b^m = c^m` the case
`m = F(a + b)` was *set aside* ("Lets m ≠ F(a+b)") after the correct remark that at most one of `a + b`,
`c − a`, `c − b` is a multiple of `m`. This chapter redoes the first-case part in the `Δ` notation of Volume
3, replaces the setting-aside by the unjustified "results in contradiction", and goes one step further:
`c/m ≡ 1` and `c ≡ m` modulo `P`. The definitions `quotPlus`, `factorization`, `remainder` and the proofs of
the Barlow relations are repeated here from Volume 2 (same statements, same proofs), so that this file stands
alone.

| Notebook | Meaning | Lean |
|---|---|---|
| `Δ(E)` (a triangle around `P`) | `E` up to multiples of `P` (Chapter 2 of this volume) | `Δ(x) = Δ(y)` is `(P : ℤ) ∣ x − y` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `a → b ∈ P` | `a` and `b` are coprime | `IsCoprime a b` |
| `P` | a prime number `> 2` | `hP : P.Prime`, `hodd : Odd P` |
| `a^{P−1} − a^{P−2}b + … + b^{P−1}` | the other factor of `a^P + b^P` | `quotPlus a b P` |

`a`, `b`, `c` are integers here (the notebook says "natural nos." in the text and "(integers)" in the
heading), so that `a + b − c` and `c − a` need no side conditions.
-/

namespace Rediscovery.V3.FermatLast

open Finset

/-- **Notebook line 1506.** "Let a, b, c be three natural nos. and P be a prime no. > 2 satisfying
a^P + b^P = c^P. We've to prove such triplets of a, b, c do not exist."

This is the proposition the chapter sets out to prove, for one exponent `P`. It is a *definition of a
statement*, not a theorem: the notebook does not prove it, and neither does this file. (It is true, by
Wiles 1995.) -/
def ToProve (P : ℕ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a ^ P + b ^ P ≠ c ^ P

/-! ## Equations (0) and (1): Fermat's little theorem (page 34 right) -/

/-- **Notebook line 1510: "(∵ Δ(a^P) = Δ(a))".** Fermat's little theorem in the form `P = F(x^P − x)`, for
natural numbers, from Theorem 1 of Volume 1 (Chapter 2, §2.1).

*Faithfulness: FAITHFUL. Cited from Volume 1 (whose own proof has the gap recorded there: the period
divides `P − 1`).* -/
theorem prime_dvd_pow_sub_self {P : ℕ} (hP : P.Prime) (x : ℕ) : P ∣ x ^ P - x := by
  by_cases hx : P ∣ x
  · exact Nat.dvd_sub (dvd_pow hx hP.ne_zero) hx
  · have h1 := Rediscovery.V1.Ch2.theorem_1 hP hx
    have e : x ^ P - x = x * (x ^ (P - 1) - 1) := by
      rw [Nat.mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hP.one_le]
    rw [e]
    exact Dvd.dvd.mul_left h1 x

/-- The same for integers (from the library, in the integers mod `P`). -/
theorem prime_dvd_pow_sub_self_int {P : ℕ} (hP : P.Prime) (x : ℤ) : (P : ℤ) ∣ x ^ P - x := by
  have := Fact.mk hP
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card, sub_self]

/-- **Notebook lines 1507–1510, equation (0).** "a^P + b^P = c^P ⇒ Δ(a^P + b^P) = Δ(c^P) ⇒ Δ(a+b) = Δ(c)
… (0) (∵ Δ(a^P) = Δ(a)) or, P = F(a+b−c)".

*Faithfulness: FAITHFUL. Fermat's little theorem for `a`, `b` and `c`.* -/
theorem eq_0 {P : ℕ} (hP : P.Prime) {a b c : ℤ} (h : a ^ P + b ^ P = c ^ P) : (P : ℤ) ∣ a + b - c := by
  have ha := prime_dvd_pow_sub_self_int hP a
  have hb := prime_dvd_pow_sub_self_int hP b
  have hc := prime_dvd_pow_sub_self_int hP c
  have h3 := dvd_sub (dvd_add ha hb) hc
  rw [show a ^ P - a + (b ^ P - b) - (c ^ P - c) = (a ^ P + b ^ P - c ^ P) - (a + b - c) by ring, h,
    sub_self, zero_sub] at h3
  exact (dvd_neg).mp h3

/-- **Notebook line 1511, equation (1).** "or, a+b = c + Pq … (1), q ∈ Z".

*Faithfulness: FAITHFUL.* -/
theorem eq_1 {P : ℕ} (hP : P.Prime) {a b c : ℤ} (h : a ^ P + b ^ P = c ^ P) :
    ∃ q : ℤ, a + b = c + P * q := by
  obtain ⟨q, hq⟩ := eq_0 hP h
  exact ⟨q, by linear_combination hq⟩

/-! ## Equation (2): the factorization and its remainder (page 34 right) -/

/-- **Notebook line 1513.** "a^{P−1} − a^{P−2}b + … + b^{P−1}", the other factor of `a^P + b^P`. -/
def quotPlus (a b : ℤ) (P : ℕ) : ℤ := ∑ i ∈ range P, a ^ i * (-b) ^ (P - 1 - i)

/-- **Notebook line 1513.** "Also, a^P + b^P = (a+b)(a^{P−1} − a^{P−2}b + … + b^{P−1})", for odd `P`.

*Faithfulness: STATEMENT ONLY (a standard factorization, used without proof; from the library's
`geom_sum₂_mul`).* -/
theorem factorization (a b : ℤ) {P : ℕ} (hodd : Odd P) : (a + b) * quotPlus a b P = a ^ P + b ^ P := by
  have h := geom_sum₂_mul a (-b) P
  rw [hodd.neg_pow] at h
  rw [quotPlus, mul_comm]
  linear_combination h

/-- **Notebook line 1514.** "We know if (a^{P−1} − a^{P−2}b + … + b^{P−1}) is divided by a+b, remainder
= P b^{P−1}".

The reason (not given; "We know" refers to Volume 2, line 796): modulo `a + b`, `a` is `−b`, so each of
the `P` terms `a^i (−b)^{P−1−i}` is `(−b)^{P−1} = b^{P−1}`.

*Faithfulness: STATEMENT ONLY. The notebook asserts the remainder.* -/
theorem remainder (a b : ℤ) {P : ℕ} (hodd : Odd P) : a + b ∣ quotPlus a b P - P * b ^ (P - 1) := by
  have heven : Even (P - 1) := by
    obtain ⟨t, rfl⟩ := hodd
    exact ⟨t, by omega⟩
  have hconst : (P : ℤ) * b ^ (P - 1) = ∑ i ∈ range P, (-b) ^ i * (-b) ^ (P - 1 - i) := by
    rw [sum_congr rfl fun i hi => by
      rw [← pow_add, show i + (P - 1 - i) = P - 1 by have := mem_range.mp hi; omega, heven.neg_pow]]
    simp
  rw [quotPlus, hconst, ← sum_sub_distrib]
  refine dvd_sum fun i _ => ?_
  rw [← sub_mul]
  have h := sub_dvd_pow_sub_pow a (-b) i
  rw [sub_neg_eq_add] at h
  exact Dvd.dvd.mul_right h _

/-- **Notebook line 1514, the second form: "= P b^{P−1} = P a^{P−1}".** The remainder can equally be
written with `a`: modulo `a + b`, `a^{P−1}` and `b^{P−1}` are the same, `P − 1` being even.

*Faithfulness: STATEMENT ONLY.* -/
theorem remainder' (a b : ℤ) {P : ℕ} (hodd : Odd P) : a + b ∣ quotPlus a b P - P * a ^ (P - 1) := by
  have heven : Even (P - 1) := by
    obtain ⟨t, rfl⟩ := hodd
    exact ⟨t, by omega⟩
  -- a^{P−1} − b^{P−1} = a^{P−1} − (−b)^{P−1} is a multiple of a − (−b)
  have h1 : a + b ∣ a ^ (P - 1) - b ^ (P - 1) := by
    have h := sub_dvd_pow_sub_pow a (-b) (P - 1)
    rwa [sub_neg_eq_add, heven.neg_pow] at h
  have h2 := dvd_sub (remainder a b hodd) (Dvd.dvd.mul_left h1 (P : ℤ))
  rwa [show quotPlus a b P - P * b ^ (P - 1) - P * (a ^ (P - 1) - b ^ (P - 1))
      = quotPlus a b P - P * a ^ (P - 1) by ring] at h2

/-- **Notebook line 1516, equation (2).** "∴ c^P = (a+b)(k(a+b) + P b^{P−1}) … (2), k ∈ Z".

*Faithfulness: FAITHFUL. The factorization, with the other factor written as quotient times `a + b` plus
remainder.* -/
theorem eq_2 {P : ℕ} (hodd : Odd P) {a b c : ℤ} (h : a ^ P + b ^ P = c ^ P) :
    ∃ k : ℤ, c ^ P = (a + b) * (k * (a + b) + P * b ^ (P - 1)) := by
  obtain ⟨k, hk⟩ := remainder a b hodd
  refine ⟨k, ?_⟩
  rw [← h, ← factorization a b hodd]
  linear_combination (a + b) * hk

/-! ## "We must assume that a, b and c are relatively prime" (page 34 right) -/

/-- **Notebook line 1518.** "if it had a common factor, that means both a and b have a common factor in
themselves and so does c and we'll get a new set of triplets upon division by that factor."

If `d ≠ 0` divides `a` and `b`, it divides `c`, and the quotients satisfy the same equation.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's remark; the detail added is why `d` divides `c`
(`d^P` divides `c^P`).* -/
theorem divide_by_common_factor {P : ℕ} (hP : P.Prime) {a b c d a' b' : ℤ} (hd : d ≠ 0)
    (ha : a = d * a') (hb : b = d * b') (h : a ^ P + b ^ P = c ^ P) :
    ∃ c' : ℤ, c = d * c' ∧ a' ^ P + b' ^ P = c' ^ P := by
  -- d^P divides a^P + b^P = c^P, so d divides c
  have h1 : d ^ P ∣ c ^ P := by
    rw [← h, ha, hb, mul_pow, mul_pow, ← mul_add]
    exact dvd_mul_right _ _
  obtain ⟨c', hc⟩ := (Int.pow_dvd_pow_iff hP.ne_zero).mp h1
  refine ⟨c', hc, ?_⟩
  -- cancel d^P
  have h2 : d ^ P * (a' ^ P + b' ^ P) = d ^ P * c' ^ P := by
    rw [mul_add, ← mul_pow, ← mul_pow, ← mul_pow, ← ha, ← hb, ← hc, h]
  exact mul_left_cancel₀ (pow_ne_zero P hd) h2

/-- **Notebook line 1518.** "Now (a+b) → b^{P−1} ∈ P, since if it had a common factor, that means both a
and b have a common factor".

*Faithfulness: FAITHFUL.* -/
theorem coprime_add_pow {a b : ℤ} (hcop : IsCoprime a b) (n : ℕ) : IsCoprime (a + b) (b ^ n) := by
  have h1 : IsCoprime (a + b) b :=
    IsCoprime.of_add_mul_left_left (z := -1) (by rw [show a + b + b * -1 = a by ring]; exact hcop)
  exact h1.pow_right

/-- **Notebook line 1519.** "Thus k(a+b) + P(b^{P−1}) is coprime to (a+b) if not P = F(a+b)".

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's argument; the detail added is that a number coprime
to the remainder is coprime to the dividend.* -/
theorem coprime_factors {P : ℕ} (hP : P.Prime) (hodd : Odd P) {a b : ℤ} (hcop : IsCoprime a b)
    (hnot : ¬ (P : ℤ) ∣ a + b) : IsCoprime (a + b) (quotPlus a b P) := by
  have hprime : Prime (P : ℤ) := Nat.prime_iff_prime_int.mp hP
  -- a + b is coprime to P
  have h2 : IsCoprime (a + b) (P : ℤ) := ((Prime.coprime_iff_not_dvd hprime).mpr hnot).symm
  -- so a + b is coprime to P b^{P−1}
  have h3 : IsCoprime (a + b) ((P : ℤ) * b ^ (P - 1)) := h2.mul_right (coprime_add_pow hcop _)
  -- and so to the other factor, which differs from P b^{P−1} by a multiple of a + b
  obtain ⟨t, ht⟩ := remainder a b hodd
  refine IsCoprime.of_add_mul_left_right (z := -t) ?_
  rwa [show quotPlus a b P + (a + b) * -t = (P : ℤ) * b ^ (P - 1) by linear_combination ht]

/-! ## Equation (3), equation (4) and the claimed contradiction (page 35 left) -/

/-- **Notebook lines 1519–1525, equation (3).** "Thus if Δ(a+b) = Δ(0), or, Δ(c) = Δ(0) (∵ Δ(a+b) = Δ(c))
or, P = F(c) … (3)".

*Faithfulness: FAITHFUL.* -/
theorem eq_3 {P : ℕ} (hP : P.Prime) {a b c : ℤ} (h : a ^ P + b ^ P = c ^ P) (hab : (P : ℤ) ∣ a + b) :
    (P : ℤ) ∣ c := by
  have h1 := dvd_sub hab (eq_0 hP h)
  rwa [show a + b - (a + b - c) = c by ring] at h1

/-- `P = F(c)` gives `P = F(a + b)`. So "`P` divides `a + b`" and "`P` divides `c`" are the same condition,
and the notebook's claim "P = F(a+b) results in contradiction" is the claim that `P` cannot divide `c`. -/
theorem dvd_add_iff_dvd_c {P : ℕ} (hP : P.Prime) {a b c : ℤ} (h : a ^ P + b ^ P = c ^ P) :
    (P : ℤ) ∣ a + b ↔ (P : ℤ) ∣ c := by
  refine ⟨eq_3 hP h, fun hc => ?_⟩
  have h1 := dvd_add (eq_0 hP h) hc
  rwa [show a + b - c + c = a + b by ring] at h1

/-- **Notebook lines 1527–1528, equation (4).** "Again, c^P − a^P = b^P or, (c−a)(k₁(c−a) + P a^{P−1})
= b^P … (4)".

*Faithfulness: FAITHFUL. Equation (2) for the pair `c`, `−a`.* -/
theorem eq_4 {P : ℕ} (hodd : Odd P) {a b c : ℤ} (h : a ^ P + b ^ P = c ^ P) :
    ∃ k₁ : ℤ, (c - a) * (k₁ * (c - a) + P * a ^ (P - 1)) = b ^ P := by
  have heven : Even (P - 1) := by
    obtain ⟨t, rfl⟩ := hodd
    exact ⟨t, by omega⟩
  have h' : c ^ P + (-a) ^ P = b ^ P := by rw [hodd.neg_pow]; linear_combination -h
  obtain ⟨k, hk⟩ := eq_2 hodd h'
  refine ⟨k, ?_⟩
  rw [heven.neg_pow] at hk
  rw [hk]
  ring

/-- **Notebook line 1528.** "Also Δ(c−a) = Δ(b)".

*Faithfulness: FAITHFUL (equation (0) rearranged).* -/
theorem delta_c_sub_a {P : ℕ} (hP : P.Prime) {a b c : ℤ} (h : a ^ P + b ^ P = c ^ P) :
    (P : ℤ) ∣ (c - a) - b := by
  have h1 := eq_0 hP h
  rw [show c - a - b = -(a + b - c) by ring]
  exact (dvd_neg).mpr h1

/-- **Notebook line 1528.** "if again Δ(c−a) = Δ(0) ⇒ Δ(b) = Δ(0)".

*Faithfulness: FAITHFUL.* -/
theorem dvd_b_of_dvd_c_sub_a {P : ℕ} (hP : P.Prime) {a b c : ℤ} (h : a ^ P + b ^ P = c ^ P)
    (hca : (P : ℤ) ∣ c - a) : (P : ℤ) ∣ b := by
  have h1 := dvd_sub hca (delta_c_sub_a hP h)
  rwa [show c - a - (c - a - b) = b by ring] at h1

/-- **Notebook lines 1528–1532: what the page actually proves.** "if again Δ(c−a) = Δ(0) ⇒ Δ(b) = Δ(0),
or both c and b and hence a has common factor as P which contradicts our assumption."

`P` cannot divide both `a + b` and `c − a` (for coprime `a`, `b`): the first gives `P = F(c)`, the second
`P = F(b)`, and then `P = F(a)`.

*Faithfulness: FAITHFUL. This is the contradiction the notebook derives; it needs both conditions.* -/
theorem not_both {P : ℕ} (hP : P.Prime) {a b c : ℤ} (h : a ^ P + b ^ P = c ^ P) (hcop : IsCoprime a b) :
    ¬ ((P : ℤ) ∣ a + b ∧ (P : ℤ) ∣ c - a) := by
  rintro ⟨hab, hca⟩
  have hprime : Prime (P : ℤ) := Nat.prime_iff_prime_int.mp hP
  have hb := dvd_b_of_dvd_c_sub_a hP h hca
  -- P = F(a + b) and P = F(b), so P = F(a)
  have ha : (P : ℤ) ∣ a := by
    have := dvd_sub hab hb
    rwa [show a + b - b = a by ring] at this
  exact hprime.not_isUnit (hcop.isUnit_of_dvd' ha hb)

/-- **Notebook line 1532.** "Also c^P − a^P = b^P takes the original form if a is replaced by −a": the
triple `(c, −a, b)` satisfies the same equation as `(a, b, c)`.

*Faithfulness: FAITHFUL.* -/
theorem symmetry {P : ℕ} (hodd : Odd P) {a b c : ℤ} (h : a ^ P + b ^ P = c ^ P) :
    c ^ P + (-a) ^ P = b ^ P := by
  rw [hodd.neg_pow]
  linear_combination -h

/-- **Notebook line 1536: "Thus P = F(a+b) results in contradiction." NOT SHOWN.**

The page proves `not_both`: `P = F(a + b)` *together with* `P = F(c − a)` is contradictory. The symmetry
`(a, b, c) → (c, −a, b)` carries the condition `P = F(a + b)` to the condition `P = F(c − a)`; so it shows
that the two cases are alike, not that they occur together. Nothing on the page excludes `P = F(a + b)`
alone, that is, `P = F(c)`.

The theorem below records that everything the notebook has used up to this line, the congruence (0) (even
modulo `P²`, and with `a^P + b^P` and `c^P` congruent modulo `P²`), relative primality, and the
implications (3) and "`P = F(c − a)` gives `P = F(b)`", is satisfied by `a = 1`, `b = 2`, `c = 3`, `P = 3`
with `P = F(a + b)`. So no contradiction can follow from those facts alone. (This is not a counterexample to
the claim itself: by Wiles's theorem the equation has no solutions at all. It shows that the argument does
not prove the claim.)

Not in the notebook; a remark. -/
theorem dvd_add_consistent_with_what_is_used :
    ((3 : ℤ) ∣ 1 + 2 - 3) ∧ ((3 : ℤ) ^ 2 ∣ (1 ^ 3 + 2 ^ 3) - 3 ^ 3) ∧ IsCoprime (1 : ℤ) 2
      ∧ IsCoprime (2 : ℤ) 3 ∧ ((3 : ℤ) ∣ 1 + 2) ∧ ((3 : ℤ) ∣ 3) ∧ ¬ ((3 : ℤ) ∣ 3 - 1) ∧ ¬ ((3 : ℤ) ∣ 2) := by
  refine ⟨by norm_num, by norm_num, isCoprime_one_left, ?_, by norm_num, by norm_num, by norm_num,
    by norm_num⟩
  exact ⟨-1, 1, by norm_num⟩

/-! ## From here on `P ≠ F(a + b)` is assumed (pages 35 left and right)

"Thus we can proceed by thinking P ≠ F(a+b)". In this file it is the hypothesis `hnot`; it is an
assumption (the "first case" for `c`), not something the notebook has proved. -/

/-- **Notebook line 1542, equation (5).** "∴ (a+b) → (c^P/(a+b)) ∈ P … (5)": `a + b` is coprime to the
other factor of `c^P`.

*Faithfulness: FAITHFUL, DETAIL ADDED (it is `coprime_factors`, with `c^P/(a+b)` named).* -/
theorem eq_5 {P : ℕ} (hP : P.Prime) (hodd : Odd P) {a b c : ℤ} (h : a ^ P + b ^ P = c ^ P)
    (hcop : IsCoprime a b) (hnot : ¬ (P : ℤ) ∣ a + b) :
    (a + b) * quotPlus a b P = c ^ P ∧ IsCoprime (a + b) (quotPlus a b P) :=
  ⟨by rw [factorization a b hodd, h], coprime_factors hP hodd hcop hnot⟩

/-- **Notebook lines 1544–1548.** "Thus if m = F(a+b) then, m ≠ F(c^P/(a+b)). But m^P = F(c^P). Thus
m^P = F(a+b)."

Read for a prime `m` (for a composite `m` the first line is not what coprimality gives): a prime factor
`m` of `a + b` divides `c`, so `m^P` divides `c^P = (a + b)·(c^P/(a+b))`; being coprime to the second
factor, `m^P` divides `a + b`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's three lines; the details added are that `m` divides
`c`, and that a number coprime to one factor of a product which it divides, divides the other.* -/
theorem prime_pow_dvd_add {P : ℕ} (hP : P.Prime) (hodd : Odd P) {a b c m : ℤ}
    (h : a ^ P + b ^ P = c ^ P) (hcop : IsCoprime a b) (hnot : ¬ (P : ℤ) ∣ a + b) (hm : Prime m)
    (hmab : m ∣ a + b) : ¬ m ∣ quotPlus a b P ∧ m ^ P ∣ c ^ P ∧ m ^ P ∣ a + b := by
  obtain ⟨hfac, hcf⟩ := eq_5 hP hodd h hcop hnot
  -- m ≠ F(c^P/(a+b))
  have h1 : ¬ m ∣ quotPlus a b P := fun hq => hm.not_isUnit (hcf.isUnit_of_dvd' hmab hq)
  -- m = F(c), so m^P = F(c^P)
  have h2 : m ∣ c := hm.dvd_of_dvd_pow (hfac ▸ Dvd.dvd.mul_right hmab _)
  have h3 : m ^ P ∣ c ^ P := pow_dvd_pow_of_dvd h2 P
  -- m^P is coprime to the other factor, so it divides a + b
  have h4 : IsCoprime (m ^ P) (quotPlus a b P) :=
    IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hm).mpr h1)
  refine ⟨h1, h3, ?_⟩
  rw [← hfac] at h3
  exact h4.dvd_of_dvd_mul_right h3

/-- **Notebook lines 1549–1551.** "Similarly we can argue for other factors of a+b. Thus a+b = m^P in
general such that (m → c/m) ∈ P."

For odd prime `P`, coprime `a`, `b` with `a^P + b^P = c^P` and `P` not a factor of `a + b`: `a + b` is a
`P`th power `m^P`, with `m` a factor of `c` coprime to `n = c/m`; and the other factor is `n^P`. These
are the same relations as Volume 2, line 804.

By Wiles's theorem the hypothesis `a^P + b^P = c^P` has, for `P ≥ 3`, only solutions with `abc = 0`; this
proof does not use that.

*Faithfulness: FAITHFUL, DETAIL ADDED. "Similarly … for other factors … in general" stands for: two coprime
numbers whose product is a `P`th power are `P`th powers. That is unique factorization; it is not spelled
out in the notebook and comes from the library here.* -/
theorem sum_is_pth_power {P : ℕ} (hP : P.Prime) (hodd : Odd P) {a b c : ℤ} (h : a ^ P + b ^ P = c ^ P)
    (hcop : IsCoprime a b) (hnot : ¬ (P : ℤ) ∣ a + b) :
    ∃ m n : ℤ, a + b = m ^ P ∧ quotPlus a b P = n ^ P ∧ c = m * n ∧ IsCoprime m n := by
  obtain ⟨hfac, hcf⟩ := eq_5 hP hodd h hcop hnot
  obtain ⟨⟨m, h1⟩, ⟨n, h2⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd hcf hodd hfac
  refine ⟨m, n, h1, h2, ?_, ?_⟩
  · -- c^P = (m n)^P and P is odd
    apply hodd.strictMono_pow.injective
    show c ^ P = (m * n) ^ P
    rw [mul_pow, ← h1, ← h2, hfac]
  · rw [h1, h2] at hcf
    exact (IsCoprime.pow_iff hP.pos hP.pos).mp hcf

/-- **Notebook lines 1556–1560 (page 35 right).** "But P = F(a+b−c) = F(m^P − m·(c/m)) =
F(m(m^{P−1} − c/m)) = F(c/m − 1) (∵ P ≠ F(m) and P = F(m^{P−1} − 1)) = F(c − m)."

With `a + b = m^P` and `c = m n`: `P` divides `n − 1` and `c − m`. Here the passage stops ("To be contd.").

*Faithfulness: FAITHFUL. Each step of the chain is a line of the proof.* -/
theorem final_congruences {P : ℕ} (hP : P.Prime) {a b c m n : ℤ} (h : a ^ P + b ^ P = c ^ P)
    (hnot : ¬ (P : ℤ) ∣ a + b) (hm : a + b = m ^ P) (hc : c = m * n) :
    (P : ℤ) ∣ n - 1 ∧ (P : ℤ) ∣ c - m := by
  have hprime : Prime (P : ℤ) := Nat.prime_iff_prime_int.mp hP
  -- P ≠ F(m), because P ≠ F(a + b) = F(m^P)
  have hPm : ¬ (P : ℤ) ∣ m := fun hdvd => hnot (hm ▸ dvd_pow hdvd hP.ne_zero)
  -- P = F(a + b − c) = F(m^P − m n) = F(m (m^{P−1} − n))
  have h1 : (P : ℤ) ∣ m * (m ^ (P - 1) - n) := by
    have h0 := eq_0 hP h
    rwa [hm, hc, show m ^ P - m * n = m * (m ^ (P - 1) - n) by
      rw [mul_sub, ← pow_succ', Nat.sub_add_cancel hP.one_le]] at h0
  -- so P = F(m^{P−1} − n)
  have h2 : (P : ℤ) ∣ m ^ (P - 1) - n := (hprime.dvd_or_dvd h1).resolve_left hPm
  -- P = F(m^{P−1} − 1): Fermat's little theorem, P ≠ F(m)
  have h3 : (P : ℤ) ∣ m ^ (P - 1) - 1 := by
    have h4 := prime_dvd_pow_sub_self_int hP m
    rw [show m ^ P - m = m * (m ^ (P - 1) - 1) by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hP.one_le]] at h4
    exact (hprime.dvd_or_dvd h4).resolve_left hPm
  -- hence P = F(c/m − 1) = F(n − 1)
  have h5 : (P : ℤ) ∣ n - 1 := by
    have := dvd_sub h3 h2
    rwa [show m ^ (P - 1) - 1 - (m ^ (P - 1) - n) = n - 1 by ring] at this
  -- and P = F(c − m) = F(m (n − 1))
  refine ⟨h5, ?_⟩
  rw [hc, show m * n - m = m * (n - 1) by ring]
  exact Dvd.dvd.mul_left h5 m

/-- **Where the chapter stands at "To be contd." (line 1561).** For an odd prime `P`, coprime `a`, `b`
with `a^P + b^P = c^P`, **and the unproved assumption that `P` does not divide `a + b`**: there are
coprime `m`, `n` with `a + b = m^P`, `c = m n`, `(a^P + b^P)/(a + b) = n^P`, `n ≡ 1` and `c ≡ m`
modulo `P`. No contradiction is reached.

Not a statement of the notebook; the results above put together. -/
theorem where_it_stops {P : ℕ} (hP : P.Prime) (hodd : Odd P) {a b c : ℤ} (h : a ^ P + b ^ P = c ^ P)
    (hcop : IsCoprime a b) (hnot : ¬ (P : ℤ) ∣ a + b) :
    ∃ m n : ℤ, a + b = m ^ P ∧ quotPlus a b P = n ^ P ∧ c = m * n ∧ IsCoprime m n
      ∧ (P : ℤ) ∣ n - 1 ∧ (P : ℤ) ∣ c - m := by
  obtain ⟨m, n, h1, h2, h3, h4⟩ := sum_is_pth_power hP hodd h hcop hnot
  obtain ⟨h5, h6⟩ := final_congruences hP h hnot h1 h3
  exact ⟨m, n, h1, h2, h3, h4, h5, h6⟩

end Rediscovery.V3.FermatLast
