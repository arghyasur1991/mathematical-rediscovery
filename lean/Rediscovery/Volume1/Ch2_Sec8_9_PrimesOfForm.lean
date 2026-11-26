import Rediscovery.Volume1.Ch2_Sec6_7_CompoundNFunction

/-!
# Volume 1, Chapter 2, §2.8 and §2.9: when `2ᵃ ± 1` is prime; the converse of Theorem 1

Diary: `diary/volume_1/math_research_diary.md` lines 639–740 (pages 19–21), written January 2005.

Diary notation used in this file:

| Diary | Meaning | Lean |
|---|---|---|
| `ᵃR_b` | remainder of `a` on division by `b` | `a % b` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `ᵐN_P`, "no. of digits in ORV of `P` in base `m`" | least `n > 0` with `ᵐⁿR_P = 1` | `nFn m P` |
| `C_P`, the coprime tendency of `P` | how many numbers below `P` are coprime to `P` (Euler's `φ(P)`) | `Ch4.C P` |
| `HCF(a, b)` | highest common factor | `Nat.gcd a b` |
| `2^(2ⁿ) + 1` | a Fermat number | `2 ^ 2 ^ n + 1` |
| `P` (in §2.9) | a number that need not be prime | `P` with `hP : 1 < P` |

In particular the Fermat numbers are written `2^(2ⁿ) + 1` on the page, and in the starred result the exponent
of the HCF is a new letter, written `p` here.

In §2.9 `P` is not prime, so the n-function is used for a modulus that need not be prime. The
definition (`nFn`) is the same; the facts about it that §2.3–§2.5 proved for a prime are proved again
below for any `P > 1` and `m` relatively prime to `P`.
-/

namespace Rediscovery.V1.Ch2

/-! ## §2.8 Case I: `2ᵃ + 1` (page 19) -/

/-- **Diary line 641 (page 19), corrected.** The diary: "if a has any prime factor other than 2, say k,
then 2ᵏ + 1 = F(2ᵃ + 1) and 3 = F(2ᵃ + 1)". **That is false** when `a` is even: `a = 6`, `k = 3` gives
`2³ + 1 = 9` and `2⁶ + 1 = 65`, and neither 9 nor 3 is a factor of 65 (`diary_factor_fails`). The factor
that always works is `2^(a/k) + 1`: here `2² + 1 = 5`, and `65 = 5 × 13`.

In modern words: `x + 1` divides `xᵏ + 1` for odd `k`, with `x = 2^(a/k)`.

*Faithfulness: CORRECTED. `2ᵏ + 1` is replaced by `2^(a/k) + 1`, and "`3 = F(2ᵃ + 1)`" is dropped. For
odd `a` the diary's two claims are true (`diary_factor_of_odd`).* -/
theorem two_pow_div_add_one_dvd {a k : ℕ} (hk : Odd k) (hka : k ∣ a) :
    2 ^ (a / k) + 1 ∣ 2 ^ a + 1 := by
  obtain ⟨j, rfl⟩ := hka
  rw [Nat.mul_div_cancel_left j hk.pos, mul_comm, pow_mul]
  -- x + 1 is a factor of xᵏ + 1 when k is odd
  simpa using Odd.nat_add_dvd_pow_add_pow (2 ^ j) 1 hk

/-- The counterexample to line 641 as written: `a = 6` has the prime factor `k = 3`, but neither
`2³ + 1 = 9` nor `3` is a factor of `2⁶ + 1 = 65`. -/
theorem diary_factor_fails : ¬ 2 ^ 3 + 1 ∣ 2 ^ 6 + 1 ∧ ¬ 3 ∣ 2 ^ 6 + 1 := by
  decide

/-- **Diary line 641 (page 19), where it is true.** For odd `a`, every factor `k` of `a` gives
`2ᵏ + 1 = F(2ᵃ + 1)`, and `3 = F(2ᵃ + 1)`.

*Faithfulness: STATEMENT ONLY. The diary says "we know"; proved here from `x + y = F(xⁿ + yⁿ)` for odd
`n`.* -/
theorem diary_factor_of_odd {a k : ℕ} (ha : Odd a) (hka : k ∣ a) :
    2 ^ k + 1 ∣ 2 ^ a + 1 ∧ 3 ∣ 2 ^ a + 1 := by
  constructor
  · obtain ⟨j, rfl⟩ := hka
    have hj : Odd j := (Nat.odd_mul.mp ha).2
    rw [pow_mul]
    simpa using Odd.nat_add_dvd_pow_add_pow (2 ^ k) 1 hj
  · simpa using Odd.nat_add_dvd_pow_add_pow 2 1 ha

/-- **Diary lines 640–648 (page 19), Case I.** "∴ a must not have any other prime factor other than 2.
∴ a must be of the form 2ⁿ. Hence for 2ᵃ + 1 to be prime, a = 2ⁿ, n ∈ W."

This is the classical necessary condition for a **Fermat prime** (Fermat, 1640). The diary states it as
a necessary condition, and says in the next line that it is not sufficient.

`a = 0` is an exception the diary does not mention: `2⁰ + 1 = 2` is prime and 0 is not a power of 2
(`fermat_exponent_zero`). The hypothesis `a ≠ 0` is added.

*Faithfulness: CORRECTED. The diary's argument (an odd prime factor `k` of `a` gives a proper factor of
`2ᵃ + 1`) is followed, with the corrected factor `2^(a/k) + 1` in place of the diary's `2ᵏ + 1`, and
with `a ≠ 0` added.* -/
theorem fermat_prime_exponent {a : ℕ} (ha : a ≠ 0) (hp : (2 ^ a + 1).Prime) : ∃ n, a = 2 ^ n := by
  -- either a is of the form 2ⁿ, or a has a prime factor k other than 2
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd a with h | ⟨k, hk, hka, hodd⟩
  · exact h
  · exfalso
    -- then 2^(a/k) + 1 = F(2ᵃ + 1)
    have hdvd : 2 ^ (a / k) + 1 ∣ 2 ^ a + 1 := two_pow_div_add_one_dvd hodd hka
    -- and it is neither 1 nor 2ᵃ + 1, so 2ᵃ + 1 is not prime
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
    · have : 0 < 2 ^ (a / k) := Nat.pow_pos (by norm_num)
      omega
    · have hpow : 2 ^ (a / k) = 2 ^ a := by omega
      have hak : a / k = a := Nat.pow_right_injective (le_refl 2) hpow
      have hlt : a / k < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) hk.one_lt
      omega

/-- The exception to Case I: `2⁰ + 1 = 2` is prime, and 0 is not of the form `2ⁿ`. -/
theorem fermat_exponent_zero : (2 ^ 0 + 1).Prime ∧ ¬ ∃ n, 0 = 2 ^ n := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨n, hn⟩
  have : 0 < 2 ^ n := Nat.pow_pos (by norm_num)
  omega

/-- **Diary line 652 (page 19).** "But the converse is not true, i.e. every no. of the form 2^(2ⁿ) + 1
is not prime" (meaning: not every such number is prime).

The diary gives no example. The first one is `2^(2⁵) + 1 = 4294967297 = 641 × 6700417` (Euler, 1732).

*Faithfulness: STATEMENT ONLY. No example or proof in the diary; proved here with Euler's factor 641.* -/
theorem fermat_converse_fails : ¬ (2 ^ 2 ^ 5 + 1).Prime := by
  intro h
  have h641 : 641 ∣ 2 ^ 2 ^ 5 + 1 := by norm_num
  rcases (Nat.dvd_prime h).mp h641 with h1 | h2
  · omega
  · norm_num at h2

/-! ## §2.8 Case II: `2ᵃ − 1` (page 19) -/

/-- **Diary line 655 (page 19).** "We know if a has any prime factor say k then 2ᵏ − 1 = F(2ᵃ − 1)."

*Faithfulness: FAITHFUL. It is line 250 of §2.1 (`pow_sub_one_dvd_of_dvd`) with `m = 2`; `k` need not
be prime.* -/
theorem two_pow_sub_one_dvd {a k : ℕ} (hka : k ∣ a) : 2 ^ k - 1 ∣ 2 ^ a - 1 :=
  pow_sub_one_dvd_of_dvd 2 hka

/-- **Diary lines 654–658 (page 19), Case II.** "∴ If k ≠ a, (2ᵃ − 1) is not prime. ∴ a must be a prime
number. Hence for 2ᵃ − 1 to be prime, a must be a prime no. The prime nos. of this form are known as
'Mersenne primes'."

The classical necessary condition for a **Mersenne prime** (known to Cataldi and Fermat; the name is the
diary's own word, so it was known to the writer from reading). Stated as a necessary condition; the
next line says it is not sufficient.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's argument: a prime factor `k` of `a` gives the factor
`2ᵏ − 1` of `2ᵃ − 1`, so `k = a`. Made explicit: `a = 0` and `a = 1` (which have no prime factor to
argue with) give 0 and 1, not primes; and `2ᵏ − 1` is neither 1 nor, unless `k = a`, the whole
number.* -/
theorem mersenne_prime_exponent {a : ℕ} (hp : (2 ^ a - 1).Prime) : a.Prime := by
  -- a is not 0 or 1: 2⁰ − 1 = 0 and 2¹ − 1 = 1 are not prime
  have ha2 : 2 ≤ a := by
    by_contra h
    have ha : a = 0 ∨ a = 1 := by omega
    rcases ha with rfl | rfl <;> norm_num at hp
  -- a has a prime factor, say k
  obtain ⟨k, hk, hka⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
  -- then 2ᵏ − 1 = F(2ᵃ − 1)
  have hdvd : 2 ^ k - 1 ∣ 2 ^ a - 1 := two_pow_sub_one_dvd hka
  have hk4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk.two_le
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
  · -- 2ᵏ − 1 is not 1
    omega
  · -- so 2ᵏ − 1 is the whole of 2ᵃ − 1, and k = a:  a is a prime number
    have h1a : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have hpow : 2 ^ k = 2 ^ a := by omega
    have hka' : k = a := Nat.pow_right_injective (le_refl 2) hpow
    rw [← hka']
    exact hk

/-- **Diary line 659 (page 19).** "Converse is not true, i.e. every no. of the form 2ᴾ − 1, where P is
prime, is not prime" (meaning: not every such number is prime).

The diary gives no example. The first one is `2¹¹ − 1 = 2047 = 23 × 89`.

*Faithfulness: STATEMENT ONLY. No example or proof in the diary; proved here by the factor 23.* -/
theorem mersenne_converse_fails : Nat.Prime 11 ∧ ¬ (2 ^ 11 - 1).Prime := by
  refine ⟨by norm_num, ?_⟩
  intro h
  have h23 : 23 ∣ 2 ^ 11 - 1 := by norm_num
  rcases (Nat.dvd_prime h).mp h23 with h1 | h2
  · omega
  · norm_num at h2

/-! ## §2.9 A number `P` that is not prime (pages 19–20)

The n-function for a modulus `P > 1` that need not be prime, with `m` relatively prime to `P`. -/

/-- **Diary line 664 (page 19).** "If m is relatively prime to P, remainder of any no. of power of m
will not be any of the multiples of the prime factors of P."

*Faithfulness: FAITHFUL. A power of `m` is relatively prime to `P`, and so is its remainder.* -/
theorem pow_mod_coprime {m P : ℕ} (h : Nat.Coprime m P) (n : ℕ) : Nat.Coprime (m ^ n % P) P := by
  rw [Nat.Coprime, ← Nat.gcd_rec]
  exact (Nat.Coprime.pow_left n h).symm

/-- **Diary lines 666–671 (pages 19–20).** "Hence no. of all possible remainders of m is equal to the
coprime tendency of P (C_P)": every remainder of a power of `m` lies in the coprime set of `P`, which
has `C_P` members.

*Faithfulness: FAITHFUL. From the line before, and the definition of `C_P` (§4.3).* -/
theorem pow_mod_mem_coprimeSet {m P : ℕ} (hP : 0 < P) (h : Nat.Coprime m P) (n : ℕ) :
    m ^ n % P ∈ Ch4.coprimeSet P :=
  Ch4.mem_coprimeSet.mpr ⟨Nat.mod_lt _ hP, pow_mod_coprime h n⟩

/-- **Diary line 674 (page 20, as the scan has it).** "∴ P = F(m^(C_P) − 1)."

This is **Euler's theorem** (Euler, 1763): `m^φ(P) ≡ 1 (mod P)` for `m` relatively prime to `P`.

**Gap in the diary**, the same as in Theorem 1: from "there are `C_P` possible remainders" the diary
concludes that the number of digits of the ORV is a factor of `C_P`. Counting shows only that the
remainders repeat within `C_P` steps, not that the period divides `C_P`.

*Faithfulness: GAP FILLED. From the library (Euler's theorem), with `C_P = φ(P)` from §4.3.* -/
theorem euler_theorem {m P : ℕ} (hP : 1 < P) (h : Nat.Coprime m P) : P ∣ m ^ Ch4.C P - 1 := by
  have h1 : m ^ Nat.totient P % P = 1 := by
    have := Nat.ModEq.pow_totient h
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hP] at this
  rw [Ch4.C_eq_totient]
  exact dvd_sub_one_of_mod_eq_one hP h1

/-- Helper. For `P > 1` and `m` relatively prime to `P` the n-function is positive and
`m ^ (ᵐN_P)` leaves remainder 1. (That some power leaves remainder 1 is Euler's theorem.) -/
theorem nFn_spec_of_coprime {m P : ℕ} (hP : 1 < P) (h : Nat.Coprime m P) :
    0 < nFn m P ∧ m ^ nFn m P % P = 1 := by
  have hne : {n : ℕ | 0 < n ∧ m ^ n % P = 1}.Nonempty := by
    refine ⟨Nat.totient P, Nat.totient_pos.mpr (by omega), ?_⟩
    have := Nat.ModEq.pow_totient h
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hP] at this
  exact Nat.sInf_mem hne

/-- Helper. If `ᵐN_P` is a factor of `e` then `mᵉ` leaves remainder 1 (any modulus `P > 1`). -/
theorem pow_mod_eq_one_of_nFn_dvd' {m P e : ℕ} (hP : 1 < P) (h1 : m ^ nFn m P % P = 1)
    (h : nFn m P ∣ e) : m ^ e % P = 1 := by
  obtain ⟨q, rfl⟩ := h
  rw [pow_mul, Nat.pow_mod, h1, one_pow, Nat.mod_eq_of_lt hP]

/-- Helper. The unstated principle of §2.5, for any modulus `P > 1`: if `mᵉ` leaves remainder 1 then
`ᵐN_P = F(e)`. The same proof (one division with remainder). -/
theorem nFn_dvd_of_pow_mod_eq_one' {m P e : ℕ} (hP : 1 < P) (h : Nat.Coprime m P)
    (he : m ^ e % P = 1) : nFn m P ∣ e := by
  obtain ⟨hpos, h1⟩ := nFn_spec_of_coprime hP h
  have hsplit : m ^ e = (m ^ nFn m P) ^ (e / nFn m P) * m ^ (e % nFn m P) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have hr : m ^ (e % nFn m P) % P = 1 := by
    rw [hsplit, Nat.mul_mod, Nat.pow_mod (m ^ nFn m P), h1, one_pow, Nat.mod_eq_of_lt hP, one_mul,
      Nat.mod_mod] at he
    exact he
  by_contra hnd
  have hpos' : 0 < e % nFn m P := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
  exact pow_mod_ne_one_of_lt_nFn hpos' (Nat.mod_lt _ hpos) hr

/-- **Diary line 672 (page 20, as the scan has it).** "∴ No. of digits in ORV of m = F(C_P)": the
n-function of `m` with respect to `P` is a factor of `C_P`.

In modern words: the order of `m` modulo `P` divides `φ(P)`.

*Faithfulness: GAP FILLED. The same gap as `euler_theorem`, from which it follows by the unstated
principle.* -/
theorem nFn_dvd_C {m P : ℕ} (hP : 1 < P) (h : Nat.Coprime m P) : nFn m P ∣ Ch4.C P :=
  nFn_dvd_of_pow_mod_eq_one' hP h
    (mod_eq_one_of_dvd_sub_one hP (Nat.pow_pos (Nat.pos_of_ne_zero (by
      rintro rfl
      rw [Nat.coprime_zero_left] at h
      omega))) (euler_theorem hP h))

/-- Helper. `P = F(m^(P−1) − 1)` exactly when `ᵐN_P = F(P − 1)`. -/
theorem dvd_pow_pred_sub_one_iff {m P : ℕ} (hP : 1 < P) (h : Nat.Coprime m P) :
    P ∣ m ^ (P - 1) - 1 ↔ nFn m P ∣ P - 1 := by
  have m_pos : 0 < m := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [Nat.coprime_zero_left] at h
    omega)
  constructor
  · intro hd
    exact nFn_dvd_of_pow_mod_eq_one' hP h (mod_eq_one_of_dvd_sub_one hP (Nat.pow_pos m_pos) hd)
  · intro hd
    exact dvd_sub_one_of_mod_eq_one hP
      (pow_mod_eq_one_of_nFn_dvd' hP (nFn_spec_of_coprime hP h).2 hd)

/-- **Diary line 674 (page 20).** "If P is to be F(m^(P−1) − 1) then either ᵐN_P = F(P−1−C_P) …"

It is in fact an equivalence: `P = F(m^(P−1) − 1)` exactly when `ᵐN_P = F(P − 1 − C_P)`.

*Faithfulness: STATEMENT ONLY. The diary asserts the condition without derivation. Proved here from
`ᵐN_P = F(C_P)` and the unstated principle.* -/
theorem dvd_pow_pred_sub_one_iff_first {m P : ℕ} (hP : 1 < P) (h : Nat.Coprime m P) :
    P ∣ m ^ (P - 1) - 1 ↔ nFn m P ∣ P - 1 - Ch4.C P := by
  have hC : nFn m P ∣ Ch4.C P := nFn_dvd_C hP h
  have hle : Ch4.C P ≤ P - 1 := by
    have := Nat.totient_lt P hP
    rw [Ch4.C_eq_totient]
    omega
  rw [dvd_pow_pred_sub_one_iff hP h]
  constructor
  · intro hd
    exact Nat.dvd_sub hd hC
  · intro hd
    have := Nat.dvd_add hd hC
    rwa [Nat.sub_add_cancel hle] at this

/-- **Diary line 675 (page 20, as the scan has it).** "… or, P = F(m^(HCF(C_P, P−1)) − 1)."

Again an equivalence, so the diary's "either … or" joins two conditions that hold or fail together.

*Faithfulness: STATEMENT ONLY. The diary asserts the condition without derivation. Proved here from
`ᵐN_P = F(C_P)` and the unstated principle.* -/
theorem dvd_pow_pred_sub_one_iff_second {m P : ℕ} (hP : 1 < P) (h : Nat.Coprime m P) :
    P ∣ m ^ (P - 1) - 1 ↔ P ∣ m ^ Nat.gcd (Ch4.C P) (P - 1) - 1 := by
  have hC : nFn m P ∣ Ch4.C P := nFn_dvd_C hP h
  have m_pos : 0 < m := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [Nat.coprime_zero_left] at h
    omega)
  rw [dvd_pow_pred_sub_one_iff hP h]
  constructor
  · intro hd
    exact dvd_sub_one_of_mod_eq_one hP
      (pow_mod_eq_one_of_nFn_dvd' hP (nFn_spec_of_coprime hP h).2 (Nat.dvd_gcd hC hd))
  · intro hd
    have h1 : nFn m P ∣ Nat.gcd (Ch4.C P) (P - 1) :=
      nFn_dvd_of_pow_mod_eq_one' hP h (mod_eq_one_of_dvd_sub_one hP (Nat.pow_pos m_pos) hd)
    exact h1.trans (Nat.gcd_dvd_right _ _)

/-- **Diary lines 661 and 676–678 (pages 19–20), the claim of §2.9.** "P being non-prime, P may not be
a factor of (m^(P−1) − 1)"; "∴ P ≠ F(m^(P−1) − 1) always if P is not prime" (meaning: not always).

The diary gives no example ("we shall later learn this is not always true, in fact very few times").
Two are checked here: `P = 9`, `m = 2`, and `P = 15`, `m = 2`. So the converse of Theorem 1 cannot be
proved by Theorem 1's method; but see `converse_fails`: the converse itself is false.

*Faithfulness: STATEMENT ONLY. A "may not" needs one example; the diary gives none.* -/
theorem composite_may_not_divide :
    (¬ Nat.Prime 9 ∧ Nat.Coprime 2 9 ∧ ¬ 9 ∣ 2 ^ (9 - 1) - 1) ∧
    (¬ Nat.Prime 15 ∧ Nat.Coprime 2 15 ∧ ¬ 15 ∣ 2 ^ (15 - 1) - 1) := by
  refine ⟨⟨by norm_num, by decide, by decide⟩, ⟨by norm_num, by decide, by decide⟩⟩

/-! ## §2.9 The two special cases (pages 20–21)

Both are true, and both are classical: every Fermat number and every Mersenne number with a prime
exponent divides `2^(P−1) − 1`. When such a number is not prime it is what is now called a
**pseudoprime to base 2** (a Fermat pseudoprime). The diary meets pseudoprimes here, as two infinite
families, without the name and without a numerical example. -/

/-- **Diary line 686 (page 20).** "2^(2^(2ⁿ)) − 1 = (2^(2^(2ⁿ−1)) + 1)(2^(2^(2ⁿ−2)) + 1) … (2^(2⁰) + 1)",
here for any exponent `N` in place of `2ⁿ`.

In modern words: `F₀F₁⋯F_(N−1) = F_N − 2` for the Fermat numbers (Goldbach, 1730).

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary writes the product down; it is the difference of two
squares, `x² − 1 = (x − 1)(x + 1)`, used `N` times (an induction).* -/
theorem two_pow_two_pow_sub_one (N : ℕ) :
    2 ^ 2 ^ N - 1 = ∏ i ∈ Finset.range N, (2 ^ 2 ^ i + 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    -- 2^(2^(k+1)) − 1 = (2^(2^k) − 1)(2^(2^k) + 1)
    obtain ⟨c, hc⟩ : ∃ c, 2 ^ 2 ^ k = c + 1 := ⟨2 ^ 2 ^ k - 1, by
      have : 1 ≤ 2 ^ 2 ^ k := Nat.one_le_two_pow
      omega⟩
    rw [pow_succ, pow_mul, hc, Nat.add_sub_cancel]
    have hsq : (c + 1) ^ 2 = c * (c + 1 + 1) + 1 := by ring
    rw [hsq, Nat.add_sub_cancel]

/-- **Diary lines 680–688 (page 20), special case (i).** "If P = 2^(2ⁿ) + 1, even if P is not prime,
P = F(2^(P−1) − 1). ∵ P − 1 = 2^(2ⁿ), 2^(P−1) − 1 = 2^(2^(2ⁿ)) − 1 = (…)(…)…(2^(2⁰) + 1). It consists as
one of the factors the no. 2^(2ⁿ) + 1."

In modern words: **every Fermat number is a prime or a pseudoprime to base 2** (classical).

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's argument; made explicit that the factor
`2^(2ⁿ) + 1` does occur in the product, because `n < 2ⁿ`.* -/
theorem fermat_number_dvd (n : ℕ) : 2 ^ 2 ^ n + 1 ∣ 2 ^ (2 ^ 2 ^ n + 1 - 1) - 1 := by
  -- P − 1 = 2^(2ⁿ), and 2^(2^(2ⁿ)) − 1 is the product
  rw [Nat.add_sub_cancel, two_pow_two_pow_sub_one]
  -- it has 2^(2ⁿ) + 1 as one of the factors, as n < 2ⁿ
  exact Finset.dvd_prod_of_mem (fun i => 2 ^ 2 ^ i + 1) (Finset.mem_range.mpr Nat.lt_two_pow_self)

/-- An instance the diary does not give: `2^(2⁵) + 1 = 4294967297` is not prime
(`fermat_converse_fails`) and divides `2^(P−1) − 1`. It is a pseudoprime to base 2. -/
theorem fermat_pseudoprime_example :
    ¬ (2 ^ 2 ^ 5 + 1).Prime ∧ 2 ^ 2 ^ 5 + 1 ∣ 2 ^ (2 ^ 2 ^ 5 + 1 - 1) - 1 :=
  ⟨fermat_converse_fails, fermat_number_dvd 5⟩

/-- **Diary lines 690–709, the starred result.** "If HCF(C_(2^(2ⁿ)+1), 2^(2ⁿ)) = 2ᵖ and p > 0 then 2^(2ⁿ) + 1
= F(2^(2ᵖ) − 1) ⟹ p > n."

Stated here as: the HCF is a power of two, `2ᵖ`; the Fermat number is a factor of `2^(2ᵖ) − 1`; and
`p > n`. (The condition `p > 0` follows.)

In modern words: the order of 2 modulo the Fermat number `Fₙ` is a power of two above `2ⁿ` (it is
`2^(n+1)`), so `2^(n+1)` divides `φ(Fₙ)`; see `two_pow_succ_dvd_C_fermat`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's steps in order: `Fₙ = F(2^(2^(2ⁿ)) − 1)` (special
case (i)); so `d`, the number of digits of the ORV of `Fₙ` in base 2, is `F(2^(2ⁿ))`; again
`d = F(C_Fₙ)`; so `d = F(Y)` for `Y` the HCF; so `Fₙ = F(2ᵈ − 1) ⟹ F(2^Y − 1)`; `Y = F(2^(2ⁿ))` is of
the form `2ᵖ`; and `p > n`, "otherwise 2^(2ᵖ) − 1 < 2^(2ⁿ) + 1 which is impossible". The step
`d = F(C_Fₙ)` is the gap of `nFn_dvd_C` (Euler's theorem, from the library); the steps `d = F(…)` are
the unstated principle.* -/
theorem fermat_number_star (n : ℕ) :
    ∃ p, Nat.gcd (Ch4.C (2 ^ 2 ^ n + 1)) (2 ^ 2 ^ n) = 2 ^ p ∧
      2 ^ 2 ^ n + 1 ∣ 2 ^ 2 ^ p - 1 ∧ n < p := by
  have hF1 : 1 < 2 ^ 2 ^ n + 1 := by
    have : 1 ≤ 2 ^ 2 ^ n := Nat.one_le_two_pow
    omega
  -- 2 is relatively prime to 2^(2ⁿ) + 1 (an odd number)
  have hcop : Nat.Coprime 2 (2 ^ 2 ^ n + 1) := by
    rw [Nat.coprime_two_left]
    exact Even.add_one (Nat.even_pow.mpr ⟨even_two, by positivity⟩)
  -- we know 2^(2ⁿ) + 1 = F(2^(2^(2ⁿ)) − 1)
  have h1 : 2 ^ 2 ^ 2 ^ n % (2 ^ 2 ^ n + 1) = 1 := by
    have h := fermat_number_dvd n
    rw [Nat.add_sub_cancel] at h
    exact mod_eq_one_of_dvd_sub_one hF1 (Nat.pow_pos (by norm_num)) h
  -- ∴ no. of digits in ORV of (2^(2ⁿ) + 1) in base 2 = d = F(2^(2ⁿ))
  have hd1 : nFn 2 (2 ^ 2 ^ n + 1) ∣ 2 ^ 2 ^ n := nFn_dvd_of_pow_mod_eq_one' hF1 hcop h1
  -- again, d = F(C)
  have hd2 : nFn 2 (2 ^ 2 ^ n + 1) ∣ Ch4.C (2 ^ 2 ^ n + 1) := nFn_dvd_C hF1 hcop
  -- ∴ d = F(HCF(C, 2^(2ⁿ)));  let R.H.S = Y
  have hd : nFn 2 (2 ^ 2 ^ n + 1) ∣ Nat.gcd (Ch4.C (2 ^ 2 ^ n + 1)) (2 ^ 2 ^ n) :=
    Nat.dvd_gcd hd2 hd1
  -- as Y = F(2^(2ⁿ)), it is of the form 2ᵖ
  obtain ⟨p, -, hp⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (Nat.gcd_dvd_right (Ch4.C (2 ^ 2 ^ n + 1)) (2 ^ 2 ^ n))
  -- ∴ 2^(2ⁿ) + 1 = F(2ᵈ − 1) ⟹ F(2^Y − 1) = F(2^(2ᵖ) − 1)
  have h2 : 2 ^ 2 ^ n + 1 ∣ 2 ^ 2 ^ p - 1 := by
    rw [hp] at hd
    exact dvd_sub_one_of_mod_eq_one hF1
      (pow_mod_eq_one_of_nFn_dvd' hF1 (nFn_spec_of_coprime hF1 hcop).2 hd)
  refine ⟨p, hp, h2, ?_⟩
  -- ⟹ p > n, otherwise 2^(2ᵖ) − 1 < 2^(2ⁿ) + 1, which is impossible
  by_contra hle
  have hpn : p ≤ n := Nat.le_of_not_lt hle
  have h3 : 2 ^ 2 ^ p ≤ 2 ^ 2 ^ n :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hpn)
  have h4 : 2 ≤ 2 ^ 2 ^ p := by
    have : 2 ^ 1 ≤ 2 ^ 2 ^ p := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    omega
  have h5 : 2 ^ 2 ^ n + 1 ≤ 2 ^ 2 ^ p - 1 := Nat.le_of_dvd (by omega) h2
  omega

/-- What the starred result amounts to: `C` of the Fermat number `2^(2ⁿ) + 1` is a multiple of
`2^(n+1)`. Not stated in the diary. -/
theorem two_pow_succ_dvd_C_fermat (n : ℕ) : 2 ^ (n + 1) ∣ Ch4.C (2 ^ 2 ^ n + 1) := by
  obtain ⟨p, hp, -, hnp⟩ := fermat_number_star n
  have h1 : 2 ^ (n + 1) ∣ 2 ^ p := pow_dvd_pow 2 hnp
  rw [← hp] at h1
  exact h1.trans (Nat.gcd_dvd_left _ _)

/-- **Diary lines 717–727, special case (2).** "If P = 2ᵃ − 1, P = F(2^(P−1) − 1) even if P is not prime. ∵ a
is prime, a = F(2^(a−1) − 1) ⟹ 2^(a−1) − 1 = aq (say). ∴ 2^(P−1) − 1 = 2^(2ᵃ−2) − 1 = 2^(2(2^(a−1)−1)) − 1 =
2^(2aq) − 1. ∴ 2ᵃ − 1 = F(2^(2aq) − 1). Hence P = F(2^(P−1) − 1)."

In modern words: **every Mersenne number with a prime exponent is a prime or a pseudoprime to base 2**
(classical).

**A small gap in the diary:** the step "a is prime, a = F(2^(a−1) − 1)" is Theorem 1 with `m = 2`, and
needs `a ≠ 2` (`2` is not a factor of `2¹ − 1 = 1`). For `a = 2` the statement is `3 = F(2² − 1)`,
which is true.

*Faithfulness: GAP FILLED. The diary's argument for every prime `a` other than 2; the case `a = 2`,
which the argument does not cover, is checked directly.* -/
theorem mersenne_number_dvd {a : ℕ} (ha : a.Prime) : 2 ^ a - 1 ∣ 2 ^ (2 ^ a - 1 - 1) - 1 := by
  by_cases h2 : a = 2
  · subst h2
    decide
  -- ∵ a is prime, a = F(2^(a−1) − 1)   (Theorem 1 with m = 2; needs a ≠ 2)
  have h2a : ¬ a ∣ 2 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq ha Nat.prime_two).mp h)
  -- ⟹ 2^(a−1) − 1 = a q (say)
  obtain ⟨q, hq⟩ : a ∣ 2 ^ (a - 1) - 1 := theorem_1 ha h2a
  -- P − 1 = 2ᵃ − 2 = 2 (2^(a−1) − 1) = 2 a q
  have hexp : 2 ^ a - 1 - 1 = a * (2 * q) := by
    have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by
      obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by have := ha.pos; omega⟩
      rw [Nat.add_sub_cancel, pow_succ, mul_comm]
    have h1 : 1 ≤ 2 ^ (a - 1) := Nat.one_le_two_pow
    calc 2 ^ a - 1 - 1 = 2 * (2 ^ (a - 1) - 1) := by omega
      _ = a * (2 * q) := by rw [hq]; ring
  -- ∴ 2^(P−1) − 1 = 2^(2aq) − 1, and 2ᵃ − 1 = F(2^(2aq) − 1)
  rw [hexp]
  exact pow_sub_one_dvd_of_dvd 2 (Dvd.intro _ rfl)

/-- An instance the diary does not give: `2¹¹ − 1 = 2047 = 23 × 89` is not prime
(`mersenne_converse_fails`) and divides `2^2046 − 1`. It is a pseudoprime to base 2. -/
theorem mersenne_pseudoprime_example :
    ¬ (2 ^ 11 - 1).Prime ∧ 2 ^ 11 - 1 ∣ 2 ^ (2 ^ 11 - 1 - 1) - 1 :=
  ⟨mersenne_converse_fails.2, mersenne_number_dvd mersenne_converse_fails.1⟩

set_option exponentiation.threshold 400 in
/-- A check outside the diary's two families: `341 = 11 × 31` is not prime and divides `2^(P−1) − 1`.
It is the smallest such number (Sarrus, 1819); that no smaller one exists was checked by computation
outside Lean and is not proved here. The diary does not know of it. -/
theorem pseudoprime_341 : 341 = 11 * 31 ∧ 341 ∣ 2 ^ (341 - 1) - 1 := by
  constructor <;> decide

/-- **Diary line 728 (page 21): "Hence, if m > 2, and P = F(m^(P−1) − 1), we can surely confirm that P
is a prime no."**

**This is false.** `P = 91 = 7 × 13` is a factor of `3⁹⁰ − 1`; `P = 15` is a factor of `4¹⁴ − 1`. The
diary found exceptions for `m = 2` and concluded there are none for larger `m`; nothing in §2.9 supports
that step. (Such `P` exist for every `m`; the numbers `561 = 3 × 11 × 17`, … work for every `m`
relatively prime to them.)

Not a formalization of the diary's statement, which has no correct form: these are the
counterexamples. -/
theorem converse_fails :
    (2 < 3 ∧ 91 = 7 * 13 ∧ 91 ∣ 3 ^ (91 - 1) - 1) ∧ (2 < 4 ∧ 15 = 3 * 5 ∧ 15 ∣ 4 ^ (15 - 1) - 1) := by
  refine ⟨⟨by norm_num, by norm_num, by decide⟩, ⟨by norm_num, by norm_num, by decide⟩⟩

/-! ## Recapitulation of Chapter 2 (page 21)

The five points restate results of §2.1 and §2.3. Points (4) and (5) are the definitions `nFn` and
`RSeries` (`Defs.lean`). -/

/-- **Diary line 733 (page 21), Recapitulation (1).** "If m < P, P ≠ F(mⁿ) and gives a remainder."

*Faithfulness: FAITHFUL. The opening of §2.1 (`pow_mod_ne_zero`).* -/
theorem recapitulation_1 {P m : ℕ} (hP : P.Prime) (hm0 : 0 < m) (hmP : m < P) (n : ℕ) :
    ¬ P ∣ m ^ n ∧ m ^ n % P ≠ 0 := by
  have hm : ¬ P ∣ m := Nat.not_dvd_of_pos_of_lt hm0 hmP
  exact ⟨fun h => hm (hP.dvd_of_dvd_pow h), pow_mod_ne_zero hP hm n⟩

/-- **Diary line 734 (page 21), Recapitulation (2).** "If P is a prime no. then P = F(m^(P−1) − 1)."

*Faithfulness: FAITHFUL. Theorem 1 (`theorem_1`), with its hypothesis `P ≠ F(m)`, which the
recapitulation leaves out.* -/
theorem recapitulation_2 {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) : P ∣ m ^ (P - 1) - 1 :=
  theorem_1 hP hm

/-- **Diary line 735 (page 21), Recapitulation (3).** "ORV of P in base m = F(P−1)": its number of
digits, `ᵐN_P`, is a factor of `P − 1`.

*Faithfulness: GAP FILLED. This is the step of Theorem 1 that the diary does not prove
(`least_period_dvd`), taken from the library there.* -/
theorem recapitulation_3 {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) : nFn m P ∣ P - 1 :=
  nFn_dvd_pred hP hm

/-- **Diary lines 736–737 (page 21), Recapitulation (4).** "If P = F(mⁿ − 1) and P ≠ F(mᵏ − 1), k < n
then n = ᵐN_P, called the n-function of m with respect to P."

*Faithfulness: FAITHFUL. The definition of §2.3, in the "is a factor of" form.* -/
theorem recapitulation_4 {P m n : ℕ} (hP : 1 < P) (hm : 0 < m) (hn : 0 < n) (h1 : P ∣ m ^ n - 1)
    (hmin : ∀ k, 0 < k → k < n → ¬ P ∣ m ^ k - 1) : n = nFn m P := by
  symm
  apply nFn_eq_of_min hn (mod_eq_one_of_dvd_sub_one hP (Nat.pow_pos hm) h1)
  intro k hk0 hk hk1
  exact hmin k hk0 hk (dvd_sub_one_of_mod_eq_one hP hk1)

end Rediscovery.V1.Ch2
