import Mathlib

/-!
# Volume 2, lines 732–804: "Fermat's Last Theorem … My proceedings towards proof"

Notebook: `diary/volume_2/raw_research_notebook.md` lines 732–804.

The notebook states Fermat's Last Theorem and sets out "my proceedings towards proof" for a prime exponent
`m`. No proof is claimed and none is reached. What is on these lines is a set of correct preparatory
facts, the ones that open every classical attack:

* `aᵐ − bᵐ = (a − b)(a^{m−1} + a^{m−2}b + … + b^{m−1})`, and the second factor leaves the remainder
  `m b^{m−1}` on division by `a − b`;
* so, for `a`, `b` relatively prime, the two factors have no common factor except possibly `m`;
* if `m` is not a factor of `a − b` (resp. `a + b`), both factors are `m`-th powers: `a + b = c₁ᵐ`,
  `(aᵐ + bᵐ)/(a + b) = c₂ᵐ`; if it is, then `m^{m−1}` is a factor of `a − b`, `m(a − b) = pᵐ` and
  `(aᵐ − bᵐ)/(m(a − b)) = qᵐ`;
* of `a + b`, `c − a`, `c − b` at most one is divisible by `m`.

These are known as the Barlow–Abel relations (Barlow 1810, Abel 1823). The passage between them
(lines 768–777), which uses Fermat's little theorem (Theorem 1 of Volume 1), ends in a divisibility that
is true for trivial reasons and leads nowhere.

Fermat's Last Theorem itself (Wiles 1995) is not formalized here; the library states it as the
proposition `FermatLastTheorem` and does not yet prove it.

| Notebook | Meaning | Lean |
|---|---|---|
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `a → b = P_r`, `a → b ∈ P` | `a` and `b` are relatively prime | `IsCoprime a b` |
| `a^{m−1} + a^{m−2}b + … + b^{m−1}` | the second factor of `aᵐ − bᵐ` | `Q a b m` |
| `a^{m−1} − a^{m−2}b + … + b^{m−1}` | the second factor of `aᵐ + bᵐ` (`m` odd) | `Q a (-b) m` |
-/

namespace Rediscovery.V2.FermatLast

open Finset

/-- **Notebook lines 733–736.** "It says that there can't be three such natural nos. a, b and c such that,
m being another natural no. > 2, aᵐ + bᵐ = cᵐ or aᵐ − bᵐ = cᵐ." The statement, as the library has it. It is
a definition here, not a theorem: nothing in this file proves it. -/
def statement : Prop := FermatLastTheorem

/-- **Notebook lines 738–739.** "Let aᵐ − bᵐ = cᵐ is possible, where m is a prime no. (all other nos. are
derived from prime nos.)": if the theorem holds for an exponent `m`, it holds for every multiple of `m`.

This reduces the theorem to prime exponents *and the exponent 4*: a power of 2 such as 4, 8, 16 is not a
multiple of an odd prime, and the theorem is false for the prime 2. The notebook does not mention the
exponent 4 (Fermat's own case).

*Faithfulness: STATEMENT ONLY. A remark in the notebook; taken from the library.* -/
theorem reduce_to_factor {m n : ℕ} (hmn : m ∣ n) (hm : FermatLastTheoremFor m) : FermatLastTheoremFor n :=
  hm.mono hmn

/-- The second factor of `aᵐ − bᵐ`: `a^{m−1} + a^{m−2}b + … + ab^{m−2} + b^{m−1}`. -/
def Q (a b : ℤ) (m : ℕ) : ℤ := ∑ i ∈ range m, a ^ i * b ^ (m - 1 - i)

/-- **Notebook line 740.** "⇒ (a − b)(a^{m−1} + a^{m−2}b + … + ab^{m−2} + b^{m−1})": the factorization of
`aᵐ − bᵐ`.

*Faithfulness: FAITHFUL.* -/
theorem factorization (a b : ℤ) (m : ℕ) : a ^ m - b ^ m = (a - b) * Q a b m := by
  rw [Q, mul_comm, (Commute.all a b).geom_sum₂_mul]

/-- **Notebook lines 749–750.** "if we divide (a^{m−1} + … + b^{m−1}) by (a − b) the remainder is
m b^{m−1}."

*Faithfulness: FAITHFUL, DETAIL ADDED (each of the `m` terms leaves the remainder `b^{m−1}`, because `a`
and `b` leave the same remainder).* -/
theorem remainder (a b : ℤ) (m : ℕ) : (a - b) ∣ Q a b m - m * b ^ (m - 1) := by
  have hab : a ≡ b [ZMOD (a - b)] := Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
  have hsum : Q a b m ≡ ∑ _i ∈ range m, b ^ (m - 1) [ZMOD (a - b)] := by
    rw [Q]
    refine Int.ModEq.sum fun i hi => ?_
    have h := (hab.pow i).mul_right (b ^ (m - 1 - i))
    rwa [← pow_add, show i + (m - 1 - i) = m - 1 by
      have := mem_range.mp hi
      omega] at h
  rw [Finset.sum_const, card_range, nsmul_eq_mul] at hsum
  exact Int.modEq_iff_dvd.mp hsum.symm

/-- **Notebook lines 744–758.** "let's assume some of the above factors are both the factor of (a − b) and
(aᵐ − bᵐ)/(a − b) … Then … m must be a factor of (a − b), since if b^{m−1} is not coprime [to] (a − b)
⇒ a, b [are not coprime], which contradicts an assumption that a, b and c are relatively prime. So rather
either m = F(a − b) or (a − b) → (aᵐ − bᵐ)/(a − b) = P_r."

*Faithfulness: FAITHFUL. The notebook's argument: a common factor would divide the remainder `m b^{m−1}`,
and it cannot divide `b`.* -/
theorem coprime_or_dvd {m : ℕ} (hm : m.Prime) {a b : ℤ} (hab : IsCoprime a b) :
    IsCoprime (a - b) (Q a b m) ∨ (m : ℤ) ∣ a - b := by
  by_cases hd : (m : ℤ) ∣ a - b
  · exact Or.inr hd
  · left
    -- a − b is prime to b, hence to b^{m−1}
    have h1 : IsCoprime (a - b) b := by
      have h := hab.add_mul_left_left (-1)
      rwa [show a + b * -1 = a - b by ring] at h
    have h2 : IsCoprime (a - b) (b ^ (m - 1)) := h1.pow_right
    -- and to m
    have hirr : Irreducible (m : ℤ) := (Nat.prime_iff_prime_int.mp hm).irreducible
    have h3 : IsCoprime (a - b) (m : ℤ) := (hirr.coprime_iff_not_dvd.mpr hd).symm
    have h4 : IsCoprime (a - b) ((m : ℤ) * b ^ (m - 1)) := h3.mul_right h2
    -- the second factor is m b^{m−1} plus a multiple of a − b
    obtain ⟨K, hK⟩ := remainder a b m
    have hQ : Q a b m = (m : ℤ) * b ^ (m - 1) + (a - b) * K := by linarith
    rw [hQ]
    exact h4.add_mul_left_right K

/-- **Notebook lines 793–804 (and 608).** "a + b and (aᵐ + bᵐ)/(a + b) [are relatively prime]
∴ a + b = c₁ᵐ, (aᵐ + bᵐ)/(a + b) = c₂ᵐ", in the form with a minus sign: if `aᵐ − bᵐ = cᵐ`, `a` and `b` are
relatively prime and the odd prime `m` is not a factor of `a − b`, then `a − b` and the second factor are
both `m`-th powers.

*Faithfulness: FAITHFUL, DETAIL ADDED. "Two relatively prime numbers whose product is an `m`-th power are
`m`-th powers" is used by the notebook without comment; it is taken from the library (for odd `m`, in the
integers).* -/
theorem both_powers {m : ℕ} (hm : m.Prime) (hodd : Odd m) {a b c : ℤ} (hab : IsCoprime a b)
    (hnd : ¬ (m : ℤ) ∣ a - b) (h : a ^ m - b ^ m = c ^ m) :
    (∃ c₁ : ℤ, a - b = c₁ ^ m) ∧ ∃ c₂ : ℤ, Q a b m = c₂ ^ m := by
  have hcop : IsCoprime (a - b) (Q a b m) := (coprime_or_dvd hm hab).resolve_right hnd
  exact Int.eq_pow_of_mul_eq_pow_odd hcop hodd (by rw [← factorization, h])

/-- **Notebook lines 794–804.** "aᵐ + bᵐ = (a + b)(a^{m−1} − a^{m−2}b + … + b^{m−1}). Now, dividing
a^{m−1} − a^{m−2}b + … + b^{m−1} by a + b, we get the remainder m b^{m−1}. ∵ a and b are coprime to each
other, (a + b) → m b^{m−1} ∈ P, except when m = F(a + b). Lets m ≠ F(a + b) ∴ (a + b) → (aᵐ + bᵐ)/(a + b) ∈ P
∴ a + b = c₁ᵐ, (aᵐ + bᵐ)/(a + b) = c₂ᵐ." The first of the Barlow–Abel relations.

*Faithfulness: FAITHFUL, DETAIL ADDED, as `both_powers` (it is that result with `−b` for `b`; `m` is odd).* -/
theorem barlow_relation {m : ℕ} (hm : m.Prime) (hodd : Odd m) {a b c : ℤ} (hab : IsCoprime a b)
    (hnd : ¬ (m : ℤ) ∣ a + b) (h : a ^ m + b ^ m = c ^ m) :
    a ^ m + b ^ m = (a + b) * Q a (-b) m ∧ (a + b) ∣ Q a (-b) m - m * b ^ (m - 1) ∧
      (∃ c₁ : ℤ, a + b = c₁ ^ m) ∧ ∃ c₂ : ℤ, Q a (-b) m = c₂ ^ m := by
  have hneg : a ^ m - (-b) ^ m = a ^ m + b ^ m := by
    rw [hodd.neg_pow]
    ring
  have heven : Even (m - 1) := by
    obtain ⟨t, ht⟩ := hodd
    exact ⟨t, by omega⟩
  have hfac := factorization a (-b) m
  rw [hneg, sub_neg_eq_add] at hfac
  have hrem := remainder a (-b) m
  rw [sub_neg_eq_add, heven.neg_pow] at hrem
  have hpow := both_powers hm hodd hab.neg_right (by rwa [sub_neg_eq_add]) (by rw [hneg, h])
  rw [sub_neg_eq_add] at hpow
  exact ⟨hfac, hrem, hpow.1, hpow.2⟩

/-- **Notebook lines 759–763.** "Now, since the remainder contains only one m, i.e. m¹ … m^{m−1} = F(a − b)
⇒ m^m = F(m(a − b))": when `m` is a factor of `a − b`, it is a factor `m − 1` times at least.

**GAP IN THE NOTEBOOK.** The reason given, that the remainder `m b^{m−1}` "contains only one m", is not a
proof that the second factor `(aᵐ − bᵐ)/(a − b)` contains exactly one factor `m`: a remainder on division by
`a − b` says nothing about the powers of `m` in the number unless `m²` divides `a − b`. The fact is true
(for an odd prime `m`): it is the "lifting the exponent" lemma. Then the number of factors `m` in
`cᵐ = (a − b) · (second factor)` is a multiple of `m` and is one more than the number in `a − b`.

*Faithfulness: GAP FILLED, from the library (`Int.emultiplicity_pow_sub_pow`, lifting the exponent).* -/
theorem pow_pred_dvd {m : ℕ} (hm : m.Prime) (hodd : Odd m) {a b c : ℤ} (hab : IsCoprime a b)
    (hd : (m : ℤ) ∣ a - b) (h : a ^ m - b ^ m = c ^ m) : (m : ℤ) ^ (m - 1) ∣ a - b := by
  have hP : Prime (m : ℤ) := Nat.prime_iff_prime_int.mp hm
  -- m is not a factor of a (else it would be a factor of b too)
  have hna : ¬ (m : ℤ) ∣ a := by
    intro ha
    have hb : (m : ℤ) ∣ b := by
      have h1 := dvd_sub ha hd
      rwa [show a - (a - b) = b by ring] at h1
    exact hP.not_isUnit (hab.isUnit_of_dvd' ha hb)
  -- the number of factors m in aᵐ − bᵐ is that in a − b, plus one
  have hlte := Int.emultiplicity_pow_sub_pow hm hodd hd hna m
  rw [h, emultiplicity_pow hP, hm.emultiplicity_self] at hlte
  -- m is a factor of c
  have hmc : (m : ℤ) ∣ c := by
    have h1 : (m : ℤ) ∣ c ^ m := by
      rw [← h, factorization]
      exact Dvd.dvd.mul_right hd _
    exact hP.dvd_of_dvd_pow h1
  have h1 : (1 : ℕ∞) ≤ emultiplicity (m : ℤ) c := by
    have h2 := le_emultiplicity_of_pow_dvd (k := 1) (by simpa using hmc)
    simpa using h2
  have h2 : (m : ℕ∞) ≤ emultiplicity (m : ℤ) (a - b) + 1 := by
    rw [← hlte]
    calc (m : ℕ∞) = m * 1 := by rw [mul_one]
      _ ≤ m * emultiplicity (m : ℤ) c := by gcongr
  apply pow_dvd_of_le_emultiplicity
  by_cases htop : emultiplicity (m : ℤ) (a - b) = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨v, hv⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hv] at h2 ⊢
    have h3 : m ≤ v + 1 := by exact_mod_cast h2
    exact_mod_cast (by omega : m - 1 ≤ v)

/-- **Notebook lines 764–767.** "Now since all other factors of (a − b) are rel. coprime to every factor of
(aᵐ − bᵐ)/(m(a − b)), we can assume m(a − b) = pᵐ and (aᵐ − bᵐ)/(m(a − b)) = qᵐ, such that pq = c and
p → q = P_r": the second of the Barlow–Abel relations, for the case that `m` is a factor of `a − b`
(and `a ≠ b`). Here the second factor `Q` is `m qᵐ`.

*Faithfulness: GAP FILLED. The notebook's statement rests on the second factor containing exactly one
factor `m`, the same unproved point as in `pow_pred_dvd`; it is again taken from the library's lifting the
exponent lemma. The rest (the two parts are relatively prime, so each is an `m`-th power) is the
notebook's argument.* -/
theorem second_case {m : ℕ} (hm : m.Prime) (hodd : Odd m) {a b c : ℤ} (hab : IsCoprime a b)
    (hd : (m : ℤ) ∣ a - b) (hne : a ≠ b) (h : a ^ m - b ^ m = c ^ m) :
    ∃ p q : ℤ, (m : ℤ) * (a - b) = p ^ m ∧ Q a b m = m * q ^ m ∧ p * q = c ∧ IsCoprime p q := by
  have hP : Prime (m : ℤ) := Nat.prime_iff_prime_int.mp hm
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne_zero
  have hna : ¬ (m : ℤ) ∣ a := by
    intro ha
    have hb : (m : ℤ) ∣ b := by
      have h1 := dvd_sub ha hd
      rwa [show a - (a - b) = b by ring] at h1
    exact hP.not_isUnit (hab.isUnit_of_dvd' ha hb)
  -- the second factor is m b^{m−1} plus a multiple of a − b, so m is a factor of it
  obtain ⟨K, hK⟩ := remainder a b m
  obtain ⟨d, hdd⟩ := hd
  have hQ : Q a b m = (m : ℤ) * (b ^ (m - 1) + d * K) := by
    have : Q a b m = (m : ℤ) * b ^ (m - 1) + (a - b) * K := by linarith
    rw [this, hdd]
    ring
  -- it contains the factor m only once (lifting the exponent)
  have hnQ' : ¬ (m : ℤ) ∣ b ^ (m - 1) + d * K := by
    intro hdiv
    have hlte := Int.emultiplicity_pow_sub_pow hm hodd ⟨d, hdd⟩ hna m
    rw [factorization, emultiplicity_mul hP, hm.emultiplicity_self] at hlte
    have hfin : emultiplicity (m : ℤ) (a - b) ≠ ⊤ := by
      rw [← finiteMultiplicity_iff_emultiplicity_ne_top, Int.finiteMultiplicity_iff]
      exact ⟨by simpa using hm.ne_one, sub_ne_zero.mpr hne⟩
    have h2 : (2 : ℕ∞) ≤ emultiplicity (m : ℤ) (Q a b m) := by
      have hsq : (m : ℤ) ^ 2 ∣ Q a b m := by
        rw [hQ, sq]
        exact mul_dvd_mul_left _ hdiv
      exact_mod_cast le_emultiplicity_of_pow_dvd hsq
    obtain ⟨v, hv⟩ := ENat.ne_top_iff_exists.mp hfin
    rw [← hv] at hlte
    have h3 : (v : ℕ∞) + 2 ≤ v + 1 := by
      rw [← hlte]
      gcongr
    have h4 : v + 2 ≤ v + 1 := by exact_mod_cast h3
    omega
  -- m(a − b) and the rest of the second factor are relatively prime
  have hirr : Irreducible (m : ℤ) := hP.irreducible
  have hc1 : IsCoprime (m : ℤ) (b ^ (m - 1) + d * K) := hirr.coprime_iff_not_dvd.mpr hnQ'
  have hab' : IsCoprime (a - b) b := by
    have h1 := hab.add_mul_left_left (-1)
    rwa [show a + b * -1 = a - b by ring] at h1
  have hc2 : IsCoprime d (b ^ (m - 1) + d * K) := by
    rw [hdd] at hab'
    exact (hab'.of_mul_left_right.pow_right).add_mul_left_right K
  have hcop : IsCoprime ((m : ℤ) * (a - b)) (b ^ (m - 1) + d * K) := by
    rw [hdd]
    exact hc1.mul_left (hc1.mul_left hc2)
  -- their product is cᵐ
  have hprod : (m : ℤ) * (a - b) * (b ^ (m - 1) + d * K) = c ^ m := by
    rw [← h, factorization, hQ]
    ring
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd hcop hodd hprod
  refine ⟨p, q, hp, by rw [hQ, hq], ?_, ?_⟩
  · -- (pq)ᵐ = cᵐ, and m is odd
    have hpq : (p * q) ^ m = c ^ m := by rw [mul_pow, ← hp, ← hq, hprod]
    exact hodd.pow_inj.mp hpq
  · -- "p → q = P_r"
    rw [hp, hq] at hcop
    exact (IsCoprime.pow_iff hm.pos hm.pos).mp hcop

/-- **Notebook lines 768–777: a computation with Fermat's little theorem.** "m(a − b) = pᵐ … ∴ aᵐ − bᵐ = cᵐ ⇒
aᵐ − bᵐ − (a − b) = cᵐ − pᵐ/m ⇒ a(a^{m−1} − 1) − b(b^{m−1} − 1) = cᵐ − pᵐ/m. Now, since m is prime, the L.H.S
is divisible by m (m = F(a^{m−1} − 1) = F(b^{m−1} − 1)) ∴ m = F(cᵐ − pᵐ/m) ⇒ m² = F(m cᵐ − pᵐ) ⇒ m² = F(pᵐ (m
qᵐ − 1)) (∵ pᵐqᵐ = cᵐ)." The step "m = F(a^{m−1} − 1)" is Theorem 1 of Volume 1 (Fermat's little theorem);
here it is used in the form `m = F(aᵐ − a)`, taken from the library, so that the case "m is a factor of a"
needs no separate treatment.

*Faithfulness: FAITHFUL. The notebook's steps.* -/
theorem little_theorem_step {m : ℕ} (hm : m.Prime) {a b c p q : ℤ} (h : a ^ m - b ^ m = c ^ m)
    (hp : (m : ℤ) * (a - b) = p ^ m) (hc : c = p * q) :
    (m : ℤ) ^ 2 ∣ p ^ m * (m * q ^ m - 1) := by
  have := Fact.mk hm
  -- "the L.H.S is divisible by m": m divides (aᵐ − a) − (bᵐ − b)
  have hflt : ∀ x : ℤ, (m : ℤ) ∣ x ^ m - x := by
    intro x
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card, sub_self]
  have h1 : (m : ℤ) ∣ c ^ m - (a - b) := by
    have h2 := dvd_sub (hflt a) (hflt b)
    rwa [show a ^ m - a - (b ^ m - b) = c ^ m - (a - b) by rw [← h]; ring] at h2
  -- "⇒ m² = F(m cᵐ − pᵐ)"
  have h3 : (m : ℤ) ^ 2 ∣ m * c ^ m - p ^ m := by
    obtain ⟨K, hK⟩ := h1
    exact ⟨K, by rw [← hp]; linear_combination (m : ℤ) * hK⟩
  -- "⇒ m² = F(pᵐ (m qᵐ − 1))  (∵ pᵐqᵐ = cᵐ)"
  rwa [show (m : ℤ) * c ^ m - p ^ m = p ^ m * (m * q ^ m - 1) by rw [hc, mul_pow]; ring] at h3

/-- **Why lines 768–777 lead nowhere** (not in the notebook). From `m(a − b) = pᵐ` alone, `m` is a factor of
`p`, so `mᵐ` is a factor of `pᵐ`, and `m²` is a factor of `pᵐ (m qᵐ − 1)` whatever `q` is. The divisibility
reached on line 777 holds for a trivial reason and puts no condition on `a`, `b`, `c`. -/
theorem little_theorem_step_is_trivial {m : ℕ} (hm : m.Prime) {a b p : ℤ}
    (hp : (m : ℤ) * (a - b) = p ^ m) (q : ℤ) : (m : ℤ) ^ 2 ∣ p ^ m * (m * q ^ m - 1) := by
  have hP : Prime (m : ℤ) := Nat.prime_iff_prime_int.mp hm
  have hmp : (m : ℤ) ∣ p := hP.dvd_of_dvd_pow ⟨a - b, hp.symm⟩
  have h2 : (m : ℤ) ^ 2 ∣ p ^ m :=
    (pow_dvd_pow_of_dvd hmp 2).trans (pow_dvd_pow p hm.two_le)
  exact Dvd.dvd.mul_right h2 _

/-- **Notebook lines 779–780.** "Now, we know if m = F(a + b) ⇒ m = F(c). Then m = F(a + b − c)."

*Faithfulness: FAITHFUL, DETAIL ADDED (`a + b` is a factor of `aᵐ + bᵐ = cᵐ` for odd `m`, so a prime factor
of `a + b` is a factor of `c`).* -/
theorem dvd_c_of_dvd_add {m : ℕ} (hm : m.Prime) (hodd : Odd m) {a b c : ℤ}
    (h : a ^ m + b ^ m = c ^ m) (hd : (m : ℤ) ∣ a + b) : (m : ℤ) ∣ c ∧ (m : ℤ) ∣ a + b - c := by
  have hP : Prime (m : ℤ) := Nat.prime_iff_prime_int.mp hm
  have h1 : (m : ℤ) ∣ c ^ m := by
    rw [← h]
    exact hd.trans (hodd.add_dvd_pow_add_pow a b)
  have h2 := hP.dvd_of_dvd_pow h1
  exact ⟨h2, dvd_sub hd h2⟩

/-- **Notebook lines 781–790.** "if m = F(c − a), then m = F(a + b − c + (c − a)) = F(b). Thus, of the
expressions a + b, b − c, a − c only 1 can be divisible by m": for `a`, `b`, `c` with `aᵐ + bᵐ = cᵐ` and
`a`, `b` relatively prime, at most one of `a + b`, `c − a`, `c − b` is divisible by the prime `m`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook treats `a + b` together with `c − a` (and, by
symmetry, with `c − b`); the pair `c − a`, `c − b` is added here (then `m` divides `bᵐ = cᵐ − aᵐ` and
`aᵐ = cᵐ − bᵐ`).* -/
theorem at_most_one {m : ℕ} (hm : m.Prime) (hodd : Odd m) {a b c : ℤ} (hab : IsCoprime a b)
    (h : a ^ m + b ^ m = c ^ m) :
    ¬ ((m : ℤ) ∣ a + b ∧ (m : ℤ) ∣ c - a) ∧ ¬ ((m : ℤ) ∣ a + b ∧ (m : ℤ) ∣ c - b) ∧
      ¬ ((m : ℤ) ∣ c - a ∧ (m : ℤ) ∣ c - b) := by
  have hP : Prime (m : ℤ) := Nat.prime_iff_prime_int.mp hm
  have hcontra : ∀ {x y : ℤ}, IsCoprime x y → (m : ℤ) ∣ x → (m : ℤ) ∣ y → False :=
    fun hxy hx hy => hP.not_isUnit (hxy.isUnit_of_dvd' hx hy)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    -- "m = F(a + b − c + (c − a)) = F(b)"
    have hb : (m : ℤ) ∣ b := by
      have h3 := dvd_add (dvd_c_of_dvd_add hm hodd h h1).2 h2
      rwa [show a + b - c + (c - a) = b by ring] at h3
    have ha : (m : ℤ) ∣ a := by
      have h3 := dvd_sub h1 hb
      rwa [show a + b - b = a by ring] at h3
    exact hcontra hab ha hb
  · rintro ⟨h1, h2⟩
    have ha : (m : ℤ) ∣ a := by
      have h3 := dvd_add (dvd_c_of_dvd_add hm hodd h h1).2 h2
      rwa [show a + b - c + (c - b) = a by ring] at h3
    have hb : (m : ℤ) ∣ b := by
      have h3 := dvd_sub h1 ha
      rwa [show a + b - a = b by ring] at h3
    exact hcontra hab ha hb
  · rintro ⟨h1, h2⟩
    have hb : (m : ℤ) ∣ b := by
      have h3 : (m : ℤ) ∣ b ^ m := by
        rw [show b ^ m = c ^ m - a ^ m by rw [← h]; ring]
        exact h1.trans (sub_dvd_pow_sub_pow c a m)
      exact hP.dvd_of_dvd_pow h3
    have ha : (m : ℤ) ∣ a := by
      have h3 : (m : ℤ) ∣ a ^ m := by
        rw [show a ^ m = c ^ m - b ^ m by rw [← h]; ring]
        exact h2.trans (sub_dvd_pow_sub_pow c b m)
      exact hP.dvd_of_dvd_pow h3
    exact hcontra hab ha hb

/-- **Notebook lines 790–792.** "The other two are non-divisible by m and hence are coprime to
(cᵐ − bᵐ)/(c − b) and (cᵐ − aᵐ)/(c − a) respectively": by the result of lines 744–758, applied to `c`, `a`
(and `c`, `b`).

*Faithfulness: FAITHFUL.* -/
theorem other_two_coprime {m : ℕ} (hm : m.Prime) {a c : ℤ} (hca : IsCoprime c a)
    (hnd : ¬ (m : ℤ) ∣ c - a) : IsCoprime (c - a) (Q c a m) :=
  (coprime_or_dvd hm hca).resolve_right hnd

end Rediscovery.V2.FermatLast
