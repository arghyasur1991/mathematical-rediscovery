import Rediscovery.Volume1.Ch2_Sec1_Theorem1

/-!
# Volume 2, lines 771–804: "Fermat's Last Theorem: my proceedings towards proof" (second half)

Notebook: `diary/volume_2/raw_research_notebook.md` lines 732–804. The passage begins at line 732; lines
732–770 belong to the file before this one. This file covers lines 771–804 and uses what lines 732–770 set
up.

**Status of the statement.** Fermat's Last Theorem is true (Wiles, 1995). The notebook does not prove it and
does not claim to: the passage is headed "My proceedings towards proof" and stops. Nothing here states
Fermat's Last Theorem. The results below are the elementary steps the notebook takes, each a true statement
about whole numbers `a`, `b`, `c` assumed to satisfy `aᵐ + bᵐ = cᵐ` or `aᵐ − bᵐ = cᵐ`. For `m ≥ 3` such
numbers exist only trivially (one of them is 0), by Wiles's theorem; the proofs here do not use that.

| Notebook | Meaning | Lean |
|---|---|---|
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `a → b ∈ P`, `a → b = P_r` | `a` and `b` are coprime | `IsCoprime a b` (integers) |
| `m` | the exponent, a prime number | `m` with `hm : m.Prime` |
| `(aᵐ + bᵐ)/(a + b)` | `a^{m−1} − a^{m−2}b + … + b^{m−1}` | `quotPlus a b m` |
| "dividing … by a + b, we get the remainder m b^{m−1}" | a congruence modulo `a + b` | `a + b ∣ quotPlus a b m − m * b ^ (m − 1)` |

`a`, `b`, `c` are integers here, so that `a − b`, `c − a` and `a + b − c` need no side conditions.
-/

namespace Rediscovery.V2.FermatLastAttempt

open Finset

/-! ## Fermat's little theorem, as the notebook uses it (line 773) -/

/-- **Notebook line 773: "(m = F(a^{m−1} − 1) = F(b^{m−1} − 1))".** This is Theorem 1 of Volume 1
(Chapter 2, §2.1), cited. In the form used below: `m` is a factor of `xᵐ − x` for every whole number `x`.

*Faithfulness: FAITHFUL. From Volume 1's `theorem_1` (whose own proof has the gap recorded there).* -/
theorem prime_dvd_pow_sub_self {m : ℕ} (hm : m.Prime) (x : ℕ) : m ∣ x ^ m - x := by
  by_cases hx : m ∣ x
  · exact Nat.dvd_sub (dvd_pow hx hm.ne_zero) hx
  · -- x^m − x = x (x^{m−1} − 1)
    have h1 := Rediscovery.V1.Ch2.theorem_1 hm hx
    have e : x ^ m - x = x * (x ^ (m - 1) - 1) := by
      rw [Nat.mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hm.one_le]
    rw [e]
    exact Dvd.dvd.mul_left h1 x

/-- The same for integers (from the library, in the integers mod `m`). -/
theorem prime_dvd_pow_sub_self_int {m : ℕ} (hm : m.Prime) (x : ℤ) : (m : ℤ) ∣ x ^ m - x := by
  have := Fact.mk hm
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card, sub_self]

/-! ## Lines 769–777: the case `m = F(a − b)`, a dead end -/

/-- **Notebook lines 769–773.** "∴ a^m − b^m = c^m ⇒ a^m − b^m − (a − b) = c^m − p^m/m ⇒ a(a^{m−1} − 1) −
b(b^{m−1} − 1) = c^m − p^m/m. Now, since m is prime, the L.H.S is divisible by m."

*Faithfulness: FAITHFUL. Fermat's little theorem for `a` and for `b`.* -/
theorem lhs_divisible {m : ℕ} (hm : m.Prime) (a b : ℤ) : (m : ℤ) ∣ (a ^ m - b ^ m) - (a - b) := by
  have h := dvd_sub (prime_dvd_pow_sub_self_int hm a) (prime_dvd_pow_sub_self_int hm b)
  rwa [show a ^ m - a - (b ^ m - b) = a ^ m - b ^ m - (a - b) by ring] at h

/-- **Notebook lines 775–777.** "∴ m = F(c^m − p^m/m) ⇒ m² = F(m c^m − p^m) ⇒ m² = F(p^m (m q^m − 1))
(∵ p^m q^m = c^m)", where lines 766–768 took `m(a − b) = p^m` and `c = pq`.

*Faithfulness: FAITHFUL, DETAIL ADDED.* -/
theorem m_sq_dvd {m : ℕ} (hm : m.Prime) {a b c p q : ℤ} (h : a ^ m - b ^ m = c ^ m)
    (hp : (m : ℤ) * (a - b) = p ^ m) (hc : c = p * q) :
    (m : ℤ) ^ 2 ∣ p ^ m * (m * q ^ m - 1) := by
  -- m = F(c^m − (a − b))
  obtain ⟨t, ht⟩ := lhs_divisible hm a b
  rw [h] at ht
  -- multiply by m: m c^m − p^m = m² t
  refine ⟨t, ?_⟩
  rw [hc, mul_pow] at ht
  linear_combination (m : ℤ) * ht + hp

/-- **Where the argument of lines 759–777 stops.** The last line, `m² = F(p^m (m q^m − 1))`, carries no
information: `m(a − b) = p^m` already makes `m` a factor of `p`, hence `m^m` a factor of `p^m`. No
contradiction is reached, and the notebook turns to `a^m + b^m = c^m` in the next line.

Not in the notebook; a remark. -/
theorem m_sq_dvd_is_trivial {m : ℕ} (hm : m.Prime) {a b p : ℤ} (hp : (m : ℤ) * (a - b) = p ^ m) :
    (m : ℤ) ∣ p ∧ (m : ℤ) ^ m ∣ p ^ m := by
  have h1 : (m : ℤ) ∣ p := Int.Prime.dvd_pow' hm (Dvd.intro _ hp)
  exact ⟨h1, pow_dvd_pow_of_dvd h1 m⟩

/-! ## Lines 779–792: which of `a + b`, `c − a`, `c − b` can be multiples of `m` -/

/-- **Notebook lines 779–780.** "Now, we know if m = F(a+b) ⇒ m = F(c). Then m = F(a+b−c)." In fact
`a + b − c` is a multiple of `m` whenever `aᵐ + bᵐ = cᵐ`, whether or not `m` divides `a + b`: by Fermat's
little theorem `aᵐ + bᵐ − cᵐ` and `a + b − c` leave the same remainder.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook states it in the case `m = F(a + b)`; the proof is the
one it uses in line 773.* -/
theorem m_dvd_sum_sub {m : ℕ} (hm : m.Prime) {a b c : ℤ} (h : a ^ m + b ^ m = c ^ m) :
    (m : ℤ) ∣ a + b - c := by
  have ha := prime_dvd_pow_sub_self_int hm a
  have hb := prime_dvd_pow_sub_self_int hm b
  have hc := prime_dvd_pow_sub_self_int hm c
  have h3 := dvd_sub (dvd_add ha hb) hc
  rw [show a ^ m - a + (b ^ m - b) - (c ^ m - c) = (a ^ m + b ^ m - c ^ m) - (a + b - c) by ring, h,
    sub_self, zero_sub] at h3
  exact (dvd_neg).mp h3

/-- **Notebook line 779.** "if m = F(a+b) ⇒ m = F(c)".

*Faithfulness: FAITHFUL.* -/
theorem m_dvd_c {m : ℕ} (hm : m.Prime) {a b c : ℤ} (h : a ^ m + b ^ m = c ^ m) (hab : (m : ℤ) ∣ a + b) :
    (m : ℤ) ∣ c := by
  have h1 := dvd_sub hab (m_dvd_sum_sub hm h)
  rwa [show a + b - (a + b - c) = c by ring] at h1

/-- **Notebook lines 781–787.** "(c−a) and (c−b) both are not divisible by m, since if they do, for e.g. if
m = F(c−a), then m = F(a+b−c + (c−a)) = F(b)."

*Faithfulness: FAITHFUL.* -/
theorem m_dvd_b_of_dvd {m : ℕ} (hm : m.Prime) {a b c : ℤ} (h : a ^ m + b ^ m = c ^ m)
    (hca : (m : ℤ) ∣ c - a) : (m : ℤ) ∣ b := by
  have h1 := dvd_add (m_dvd_sum_sub hm h) hca
  rwa [show a + b - c + (c - a) = b by ring] at h1

/-- **Notebook lines 788–790.** "Thus, of the expressions a+b, b−c, a−c only 1 can be divisible by m."
`a` and `b` are coprime (the standing assumption, line 756).

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook does the pair (`a + b`, `c − a`) and says "we can easily
prove"; the other two pairs are the same computation.* -/
theorem at_most_one {m : ℕ} (hm : m.Prime) {a b c : ℤ} (h : a ^ m + b ^ m = c ^ m) (hcop : IsCoprime a b) :
    ¬ ((m : ℤ) ∣ a + b ∧ (m : ℤ) ∣ c - a) ∧ ¬ ((m : ℤ) ∣ a + b ∧ (m : ℤ) ∣ c - b) ∧
      ¬ ((m : ℤ) ∣ c - a ∧ (m : ℤ) ∣ c - b) := by
  have hprime : Prime (m : ℤ) := Nat.prime_iff_prime_int.mp hm
  -- m cannot be a factor of both a and b
  have hnot : ¬ ((m : ℤ) ∣ a ∧ (m : ℤ) ∣ b) := fun ⟨h1, h2⟩ =>
    hprime.not_isUnit (hcop.isUnit_of_dvd' h1 h2)
  have hb_of : (m : ℤ) ∣ c - a → (m : ℤ) ∣ b := m_dvd_b_of_dvd hm h
  have ha_of : (m : ℤ) ∣ c - b → (m : ℤ) ∣ a := fun hcb => by
    have h1 := dvd_add (m_dvd_sum_sub hm h) hcb
    rwa [show a + b - c + (c - b) = a by ring] at h1
  refine ⟨fun ⟨h1, h2⟩ => hnot ⟨?_, hb_of h2⟩, fun ⟨h1, h2⟩ => hnot ⟨ha_of h2, ?_⟩,
    fun ⟨h1, h2⟩ => hnot ⟨ha_of h2, hb_of h1⟩⟩
  · -- m = F(a + b) and m = F(b), so m = F(a)
    have := dvd_sub h1 (hb_of h2)
    rwa [show a + b - b = a by ring] at this
  · have := dvd_sub h1 (ha_of h2)
    rwa [show a + b - a = b by ring] at this

/-! ## Lines 793–804: `a + b` and `(aᵐ + bᵐ)/(a + b)` are `m`th powers -/

/-- **Notebook line 795.** "a^{m−1} − a^{m−2}b + … + b^{m−1}", the other factor of `aᵐ + bᵐ`. -/
def quotPlus (a b : ℤ) (m : ℕ) : ℤ := ∑ i ∈ range m, a ^ i * (-b) ^ (m - 1 - i)

/-- **Notebook line 795.** "Now a^m + b^m = (a+b)(a^{m−1} − a^{m−2}b + … + b^{m−1})", for odd `m`.

*Faithfulness: STATEMENT ONLY (a standard factorization, used without proof; from the library's
`geom_sum₂_mul`).* -/
theorem factorization (a b : ℤ) {m : ℕ} (hodd : Odd m) : (a + b) * quotPlus a b m = a ^ m + b ^ m := by
  have h := geom_sum₂_mul a (-b) m
  rw [hodd.neg_pow] at h
  rw [quotPlus, mul_comm]
  linear_combination h

/-- **Notebook lines 796–797.** "Now, dividing a^{m−1} − a^{m−2}b + … + b^{m−1} by a+b, we get the remainder
m b^{m−1}."

The reason (not given in the notebook): modulo `a + b`, `a` is `−b`, so each of the `m` terms `a^i (−b)^{m−1−i}`
is `(−b)^{m−1} = b^{m−1}`.

*Faithfulness: STATEMENT ONLY. The notebook asserts the remainder.* -/
theorem remainder (a b : ℤ) {m : ℕ} (hodd : Odd m) : a + b ∣ quotPlus a b m - m * b ^ (m - 1) := by
  have heven : Even (m - 1) := by
    obtain ⟨t, rfl⟩ := hodd
    exact ⟨t, by omega⟩
  -- m b^{m−1} is the sum of m copies of (−b)^i (−b)^{m−1−i}
  have hconst : (m : ℤ) * b ^ (m - 1) = ∑ i ∈ range m, (-b) ^ i * (-b) ^ (m - 1 - i) := by
    rw [sum_congr rfl fun i hi => by
      rw [← pow_add, show i + (m - 1 - i) = m - 1 by have := mem_range.mp hi; omega, heven.neg_pow]]
    simp
  rw [quotPlus, hconst, ← sum_sub_distrib]
  refine dvd_sum fun i _ => ?_
  rw [← sub_mul]
  have h := sub_dvd_pow_sub_pow a (-b) i
  rw [sub_neg_eq_add] at h
  exact Dvd.dvd.mul_right h _

/-- **Notebook lines 798–803.** "∵ a and b are coprime to each other, (a+b) → m b^{m−1} ∈ P, except when
m = F(a+b). Let m ≠ F(a+b). ∴ (a+b) → (a^m+b^m)/(a+b) ∈ P."

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's argument; the detail added is that a number coprime
to the remainder is coprime to the dividend.* -/
theorem coprime_factors {m : ℕ} (hm : m.Prime) (hodd : Odd m) {a b : ℤ} (hcop : IsCoprime a b)
    (hnot : ¬ (m : ℤ) ∣ a + b) : IsCoprime (a + b) (quotPlus a b m) := by
  have hprime : Prime (m : ℤ) := Nat.prime_iff_prime_int.mp hm
  -- a + b is coprime to b
  have h1 : IsCoprime (a + b) b :=
    IsCoprime.of_add_mul_left_left (z := -1) (by rw [show a + b + b * -1 = a by ring]; exact hcop)
  -- a + b is coprime to m
  have h2 : IsCoprime (a + b) (m : ℤ) := ((Prime.coprime_iff_not_dvd hprime).mpr hnot).symm
  -- so a + b is coprime to m b^{m−1}
  have h3 : IsCoprime (a + b) ((m : ℤ) * b ^ (m - 1)) := h2.mul_right h1.pow_right
  -- and so to the other factor, which differs from m b^{m−1} by a multiple of a + b
  obtain ⟨t, ht⟩ := remainder a b hodd
  refine IsCoprime.of_add_mul_left_right (z := -t) ?_
  rwa [show quotPlus a b m + (a + b) * -t = (m : ℤ) * b ^ (m - 1) by linear_combination ht]

/-- **Notebook lines 793–804.** "Now let c = c₁c₂, where c₁ → c₂ ∈ P. a^m + b^m = c^m = c₁^m · c₂^m … Let
m ≠ F(a+b). ∴ (a+b) → (a^m+b^m)/(a+b) ∈ P. ∴ a+b = c₁^m, (a^m+b^m)/(a+b) = c₂^m."

These are the classical first relations for Fermat's equation in the "first case" (P. Barlow, 1810;
N. H. Abel, 1823; names and dates from memory). For odd prime `m` and coprime `a`, `b` with
`aᵐ + bᵐ = cᵐ` and `m` not a factor of `a + b`: `a + b` and the other factor are both `m`th powers, of two
coprime numbers whose product is `c`.

By Wiles's theorem the hypothesis `aᵐ + bᵐ = cᵐ` has, for `m ≥ 3`, only solutions with `abc = 0`; this proof
does not use that.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's steps; the last one ("two coprime numbers whose
product is an `m`th power are `m`th powers") is taken for granted there and comes from the library.* -/
theorem barlow_relations {m : ℕ} (hm : m.Prime) (hodd : Odd m) {a b c : ℤ} (h : a ^ m + b ^ m = c ^ m)
    (hcop : IsCoprime a b) (hnot : ¬ (m : ℤ) ∣ a + b) :
    ∃ c₁ c₂ : ℤ, a + b = c₁ ^ m ∧ quotPlus a b m = c₂ ^ m ∧ c = c₁ * c₂ ∧ IsCoprime c₁ c₂ := by
  have hfac : (a + b) * quotPlus a b m = c ^ m := by rw [factorization a b hodd, h]
  have hcf := coprime_factors hm hodd hcop hnot
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, h2⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd hcf hodd hfac
  refine ⟨c₁, c₂, h1, h2, ?_, ?_⟩
  · -- c^m = (c₁ c₂)^m and m is odd
    apply hodd.strictMono_pow.injective
    show c ^ m = (c₁ * c₂) ^ m
    rw [mul_pow, ← h1, ← h2, hfac]
  · rw [h1, h2] at hcf
    exact (IsCoprime.pow_iff hm.pos hm.pos).mp hcf

/-- **Notebook lines 790–792.** "The other two are non-divisible by m and hence are coprime to
(c^m−b^m)/(c−b) and (c^m−a^m)/(c−a) respectively." With `aᵐ = cᵐ − bᵐ = cᵐ + (−b)ᵐ`, this is
`coprime_factors` for the pair `c`, `−b`: if `m` is not a factor of `c − b`, and `c`, `b` are coprime, then
`c − b` is coprime to `(cᵐ − bᵐ)/(c − b)`.

*Faithfulness: FAITHFUL, DETAIL ADDED ("hence" is the remainder argument of lines 796–803 again).* -/
theorem coprime_factors_sub {m : ℕ} (hm : m.Prime) (hodd : Odd m) {c b : ℤ} (hcop : IsCoprime c b)
    (hnot : ¬ (m : ℤ) ∣ c - b) : IsCoprime (c - b) (quotPlus c (-b) m) := by
  have h := coprime_factors hm hodd (a := c) (b := -b) hcop.neg_right (by rwa [← sub_eq_add_neg])
  rwa [← sub_eq_add_neg] at h

/-- The other factor for the pair `c`, `−b` is `(cᵐ − bᵐ)/(c − b)`. -/
theorem factorization_sub (c b : ℤ) {m : ℕ} (hodd : Odd m) :
    (c - b) * quotPlus c (-b) m = c ^ m - b ^ m := by
  have h := factorization c (-b) hodd
  rw [hodd.neg_pow, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
  exact h

end Rediscovery.V2.FermatLastAttempt
