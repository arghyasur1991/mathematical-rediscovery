import Rediscovery.Volume1.Ch2_Sec3_4_RSeries

/-!
# Volume 1, Chapter 2, §2.5: theorems regarding the n-function

Diary: `diary/volume_1/math_research_diary.md` lines 405–508 (pages 12–15), written January 2005.

Diary notation used in this file (the definitions are in `Defs.lean`):

| Diary | Meaning | Lean |
|---|---|---|
| `ᵃR_b` | remainder of `a` on division by `b` | `a % b` |
| `ᵐN_P`, the n-function | least `n > 0` with `ᵐⁿR_P = 1` (the order of `m` mod `P`) | `nFn m P` |
| `ᵐS_P`, the R-series | `{R_1, …, R_n}`, `n = ᵐN_P` | `RSeries m P` |
| `a ∈ ᵇS_P` | `a` comes in the R-series of `b` | `a ∈ RSeries b P` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `HCF(a, b)`, `LCM(a, b)` | highest common factor, least common multiple | `Nat.gcd a b`, `Nat.lcm a b` |
| `P` | a prime number | `P` with `hP : P.Prime` |
-/

namespace Rediscovery.V1.Ch2

/-! ## The principle the section uses without saying so

Every proof in §2.5 uses this: *if `mᵉ` leaves remainder 1, then `ᵐN_P` is a factor of `e`.* The diary
never states or proves it; it writes "∴ n₂ = F(xn₁)" and "Obviously, n₂ = F(xn₁)". It is true, and the
proof is one division with remainder, given here in the diary's own terms. -/

/-- Helper. If `ᵐN_P` is a factor of `e` then `mᵉ` leaves remainder 1. ("ᵇ^(n₂)R_P = 1 ⇒
ᵇ^(xn₂)R_P = 1", diary line 414.) -/
theorem pow_mod_eq_one_of_nFn_dvd {P m e : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (h : nFn m P ∣ e) :
    m ^ e % P = 1 := by
  obtain ⟨q, rfl⟩ := h
  rw [pow_mul, Nat.pow_mod, pow_nFn_mod hP hm, one_pow, Nat.mod_eq_of_lt hP.one_lt]

/-- Helper. The remainders `R_1, R_2, …` repeat with period `ᵐN_P`: `mʲ` leaves the same remainder as
`m^(j mod n)`. (Write `j = nq + r`; then `mʲ = (mⁿ)^q · mʳ` and `mⁿ` leaves remainder 1.) -/
theorem pow_mod_mod_nFn {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (j : ℕ) :
    m ^ j % P = m ^ (j % nFn m P) % P := by
  have hsplit : m ^ j = (m ^ nFn m P) ^ (j / nFn m P) * m ^ (j % nFn m P) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [hsplit, Nat.mul_mod, Nat.pow_mod (m ^ nFn m P), pow_nFn_mod hP hm, one_pow,
    Nat.mod_eq_of_lt hP.one_lt, one_mul, Nat.mod_mod]

/-- **Used at diary lines 416, 418 and 436 (pages 12–13) without proof.** If `mᵉ` leaves remainder 1,
then `ᵐN_P = F(e)`.

In modern words: the order of an element divides every exponent that sends it to 1.

*Faithfulness: STATEMENT ONLY. The diary uses this as obvious and never states or proves it. Proved
here in the diary's own terms: write `e = nq + r` with `r < n`; then `mʳ` leaves remainder 1, so
`r = 0` by the definition of `ᵐN_P`.* -/
theorem nFn_dvd_of_pow_mod_eq_one {P m e : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (he : m ^ e % P = 1) :
    nFn m P ∣ e := by
  -- divide e by n: e = n q + r with r < n; m^r leaves the same remainder as m^e, which is 1
  have hr : m ^ (e % nFn m P) % P = 1 := by
    rw [← pow_mod_mod_nFn hP hm e]
    exact he
  -- r < n, so r = 0 by the definition of the n-function
  by_contra hnd
  have hpos : 0 < e % nFn m P := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
  exact pow_mod_ne_one_of_lt_nFn hpos (Nat.mod_lt _ (nFn_pos hP hm)) hr

/-- Helper. A number `a = ᵇˣR_P` in an R-series is not a multiple of `P`. -/
theorem not_dvd_pow_mod {P b : ℕ} (hP : P.Prime) (hb : ¬ P ∣ b) (x : ℕ) : ¬ P ∣ b ^ x % P :=
  fun h => pow_mod_ne_zero hP hb x (Nat.eq_zero_of_dvd_of_lt h (Nat.mod_lt _ hP.pos))

/-- Helper. If `a = ᵇˣR_P` then `aᵏ` and `b^(xk)` leave the same remainder (Corr (2) of §2.2). The
diary uses this as "ᵃ^(n₁)R_P = 1 ⇒ ᵇ^(xn₁)R_P = 1". -/
theorem pow_mod_pow (b x P k : ℕ) : (b ^ x % P) ^ k % P = b ^ (x * k) % P := by
  rw [← pow_remainder, pow_mul]

/-! ## (1) and (2): the n-function of a member of an R-series (pages 12–13) -/

/-- **Diary lines 410–418 (page 12), the proof of (1)** for `a = ᵇˣR_P`: `ᵃN_P = F(ᵇN_P)`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's lines in order. The step "∴ n₁ = F(n₂)" is the
unstated principle `nFn_dvd_of_pow_mod_eq_one`.* -/
theorem nFn_pow_dvd {P b : ℕ} (hP : P.Prime) (hb : ¬ P ∣ b) (x : ℕ) :
    nFn (b ^ x % P) P ∣ nFn b P := by
  have ha := not_dvd_pow_mod hP hb x
  -- a^(n₁) R_P = 1 ⇒ b^(x n₁) R_P = 1
  have h1 : b ^ (x * nFn (b ^ x % P) P) % P = 1 := by
    rw [← pow_mod_pow]
    exact pow_nFn_mod hP ha
  -- b^(n₂) R_P = 1 ⇒ b^(x n₂) R_P = 1
  have h2 : b ^ (x * nFn b P) % P = 1 := pow_mod_eq_one_of_nFn_dvd hP hb (Dvd.intro_left _ rfl)
  -- ∴ n₂ = F(x n₁)     (true; the conclusion does not need it)
  have _h3 : nFn b P ∣ x * nFn (b ^ x % P) P := nFn_dvd_of_pow_mod_eq_one hP hb h1
  -- ⇒ a^(n₂) R_P = 1
  have h4 : (b ^ x % P) ^ nFn b P % P = 1 := by
    rw [pow_mod_pow]
    exact h2
  -- ∴ n₁ = F(n₂)
  exact nFn_dvd_of_pow_mod_eq_one hP ha h4

/-- **Diary lines 407–422 (page 12), theorem (1) of §2.5.** "If a and b be two nos. < P and 'a' comes in
the R-series of 'b' (i.e. a ∈ ᵇS_P) then ᵃN_P ≤ ᵇN_P and ᵃN_P = F(ᵇN_P)."

In modern words: the order of an element of a cyclic group divides the order of a generator.

*Faithfulness: FAITHFUL, DETAIL ADDED. "Since a ∈ ᵇS_P, a = ᵇˣR_P", then the proof above; `≤` follows
from "is a factor of" because `ᵇN_P > 0`.* -/
theorem nFn_dvd_of_mem_rseries {P a b : ℕ} (hP : P.Prime) (hb : ¬ P ∣ b) (ha : a ∈ RSeries b P) :
    nFn a P ≤ nFn b P ∧ nFn a P ∣ nFn b P := by
  -- since a ∈ ᵇS_P, a = b^x R_P
  obtain ⟨x, -, -, rfl⟩ := mem_rseries.mp ha
  have hdvd : nFn (b ^ x % P) P ∣ nFn b P := nFn_pow_dvd hP hb x
  exact ⟨Nat.le_of_dvd (nFn_pos hP hb) hdvd, hdvd⟩

/-- **Diary lines 438–446 (page 13), the HCF step.** "Let HCF of n₂ and x be k. ∴ n₂ = kq₁, x = kq₂
where q₁ and q₂ are relatively prime. ∴ kq₁ = F(kq₂n₁) ⇒ q₁ = F(q₂n₁) ⇒ q₁ = F(n₁)."

*Faithfulness: FAITHFUL. The diary's lines in order.* -/
theorem div_hcf_dvd_of_dvd_mul {n₁ n₂ x : ℕ} (hn₂ : 0 < n₂) (h : n₂ ∣ x * n₁) :
    n₂ / Nat.gcd x n₂ ∣ n₁ := by
  -- let HCF of n₂ and x be k
  have k_pos : 0 < Nat.gcd x n₂ := Nat.gcd_pos_of_pos_right x hn₂
  -- ∴ n₂ = k q₁, x = k q₂
  obtain ⟨q₁, hq₁⟩ := Nat.gcd_dvd_right x n₂
  obtain ⟨q₂, hq₂⟩ := Nat.gcd_dvd_left x n₂
  -- where q₁ and q₂ are relatively prime
  have hcop : Nat.Coprime q₁ q₂ := by
    have hc := Nat.coprime_div_gcd_div_gcd k_pos
    rw [Nat.div_eq_of_eq_mul_right k_pos hq₂, Nat.div_eq_of_eq_mul_right k_pos hq₁] at hc
    exact hc.symm
  -- ∴ k q₁ = F(k q₂ n₁)
  have h3 : Nat.gcd x n₂ * q₁ ∣ Nat.gcd x n₂ * (q₂ * n₁) := by
    rw [← hq₁, ← mul_assoc, ← hq₂]
    exact h
  -- ⇒ q₁ = F(q₂ n₁)
  have h4 : q₁ ∣ q₂ * n₁ := Nat.dvd_of_mul_dvd_mul_left k_pos h3
  -- ⇒ q₁ = F(n₁)   (∵ q₁ and q₂ are relatively prime)
  have h5 : q₁ ∣ n₁ := hcop.dvd_of_dvd_mul_left h4
  rw [Nat.div_eq_of_eq_mul_right k_pos hq₁]
  exact h5

/-- Helper. `x · (n₂ / HCF(x, n₂))` is a multiple of `n₂`: it equals `(x / HCF) · n₂`. -/
theorem dvd_mul_div_hcf (x n₂ : ℕ) : n₂ ∣ x * (n₂ / Nat.gcd x n₂) := by
  obtain ⟨q₂, hq₂⟩ := Nat.gcd_dvd_left x n₂
  refine ⟨q₂, ?_⟩
  calc x * (n₂ / Nat.gcd x n₂) = Nat.gcd x n₂ * q₂ * (n₂ / Nat.gcd x n₂) := by rw [← hq₂]
    _ = Nat.gcd x n₂ * (n₂ / Nat.gcd x n₂) * q₂ := by ring
    _ = n₂ * q₂ := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right x n₂)]

/-- **Diary lines 428–458 (page 13), theorem (2) of §2.5.** "If a ∈ ᵇS_P, a = ᵇˣR_P, then
ᵃN_P = ᵇN_P / k, where k is the HCF of x and ᵇN_P" ; "∴ if a = ᵇˣR_P, then ᵃN_P = ᵇN_P / HCF(x, ᵇN_P)."

This is the classical formula for the order of a power, `ord(bˣ) = ord(b) / gcd(x, ord(b))`
(in Gauss, *Disquisitiones Arithmeticae*, 1801, for residues mod a prime).

It holds for every exponent `x`, not only `x < P`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's proof: `n₂ = F(xn₁)`, the HCF step, then "since n₁
is the smallest such no., n₁ = q₁". Made explicit: "obviously n₂ = F(xn₁)" is the unstated principle,
and "`n₁` is the smallest" needs that `q₁` itself works, i.e. `ᵃ^(q₁)R_P = 1`.* -/
theorem nFn_pow {P b : ℕ} (hP : P.Prime) (hb : ¬ P ∣ b) (x : ℕ) :
    nFn (b ^ x % P) P = nFn b P / Nat.gcd x (nFn b P) := by
  have ha := not_dvd_pow_mod hP hb x
  have n₂_pos := nFn_pos hP hb
  -- we need to find n₁ such that a^(n₁) R_P = b^(x n₁) R_P = 1
  have h1 : b ^ (x * nFn (b ^ x % P) P) % P = 1 := by
    rw [← pow_mod_pow]
    exact pow_nFn_mod hP ha
  -- obviously, n₂ = F(x n₁)
  have h2 : nFn b P ∣ x * nFn (b ^ x % P) P := nFn_dvd_of_pow_mod_eq_one hP hb h1
  -- the HCF step: q₁ = n₂ / k = F(n₁)
  have h3 : nFn b P / Nat.gcd x (nFn b P) ∣ nFn (b ^ x % P) P := div_hcf_dvd_of_dvd_mul n₂_pos h2
  -- q₁ is itself such a number: a^(q₁) R_P = b^(x q₁) R_P = 1, because x q₁ is a multiple of n₂
  have h4 : (b ^ x % P) ^ (nFn b P / Nat.gcd x (nFn b P)) % P = 1 := by
    rw [pow_mod_pow]
    exact pow_mod_eq_one_of_nFn_dvd hP hb (dvd_mul_div_hcf x (nFn b P))
  -- since n₁ is the smallest such number, n₁ = q₁ = n₂ / k
  have q₁_pos : 0 < nFn b P / Nat.gcd x (nFn b P) :=
    Nat.div_pos (Nat.gcd_le_right x n₂_pos) (Nat.gcd_pos_of_pos_right x n₂_pos)
  exact Nat.le_antisymm (nFn_le q₁_pos h4) (Nat.le_of_dvd (nFn_pos hP ha) h3)

/-- **Diary line 453 (page 13), the note.** "Clear enough, LCM(a, b) = ab / HCF(a, b)."

*Faithfulness: STATEMENT ONLY. The diary gives no proof. In Lean's library this formula is the
definition of `Nat.lcm`; that the number so defined is the least common multiple is the library's
`Nat.dvd_lcm_left`, `Nat.dvd_lcm_right` and `Nat.lcm_dvd`.* -/
theorem lcm_eq_mul_div_hcf (a b : ℕ) : Nat.lcm a b = a * b / Nat.gcd a b := rfl

/-! ## The note on `(P − m)ⁿ` (page 14) -/

/-- **Diary line 467 (page 14).** "(P−m)ⁿ = Pq + (−1)ⁿ mⁿ." Stated in the integers.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary writes the line down (it is the binomial expansion);
made an induction on `n`.* -/
theorem sub_pow_binomial_step (P m : ℤ) (n : ℕ) :
    ∃ q : ℤ, (P - m) ^ n = P * q + (-1) ^ n * m ^ n := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q * (P - m) + (-1) ^ k * m ^ k, ?_⟩
    rw [pow_succ, hq]
    ring

/-- **Diary lines 462–463 and 467–471 (page 14), the note, even case.** "If ᵐⁿR_P = r then
⁽ᴾ⁻ᵐ⁾ⁿR_P = r, if n is even."

Needs only `m ≤ P`; `P` need not be prime.

*Faithfulness: FAITHFUL. `(P−m)ⁿ = Pq + (−1)ⁿmⁿ = Pq + mⁿ` for even `n`, then drop the multiple of
`P`.* -/
theorem pow_sub_mod_even {P m n : ℕ} (hmP : m ≤ P) (hn : Even n) :
    (P - m) ^ n % P = m ^ n % P := by
  -- (P − m)^n = P q + (−1)^n m^n = P q + m^n
  obtain ⟨q, hq⟩ := sub_pow_binomial_step (P : ℤ) (m : ℤ) n
  rw [hn.neg_one_pow, one_mul] at hq
  have hcast : (((P - m) ^ n : ℕ) : ℤ) = (P : ℤ) * q + ((m ^ n : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hmP]
    exact hq
  -- ∴ the two remainders are equal
  have h : (((P - m) ^ n : ℕ) : ℤ) % (P : ℤ) = ((m ^ n : ℕ) : ℤ) % (P : ℤ) := by
    rw [hcast, Int.mul_add_emod_self_left]
  exact_mod_cast h

/-- **Diary lines 462–465 and 467–472 (page 14), the note, odd case.** "If ᵐⁿR_P = r then
⁽ᴾ⁻ᵐ⁾ⁿR_P = P − r, if n is odd."

Needs `m ≤ P` and `r ≠ 0` (for `r = 0` the remainder is 0, not `P`). In the diary `0 < m < P` and `P`
is prime, so `r ≠ 0`.

*Faithfulness: FAITHFUL, DETAIL ADDED. `(P−m)ⁿ = Pq − mⁿ` for odd `n`. The diary then writes
`(−1)ⁿ·ᵐⁿR_P = P − ᵐⁿR_P`; made explicit: the two remainders add up to a multiple of `P` lying strictly
between 0 and `2P`.* -/
theorem pow_sub_mod_odd {P m n : ℕ} (hP : 0 < P) (hmP : m ≤ P) (hn : Odd n) (hr : m ^ n % P ≠ 0) :
    (P - m) ^ n % P = P - m ^ n % P := by
  -- (P − m)^n = P q + (−1)^n m^n = P q − m^n
  obtain ⟨q, hq⟩ := sub_pow_binomial_step (P : ℤ) (m : ℤ) n
  rw [hn.neg_one_pow] at hq
  -- so P is a factor of (P − m)^n + m^n
  have hdvd : P ∣ (P - m) ^ n + m ^ n := by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨q, ?_⟩
    push_cast [Nat.cast_sub hmP]
    rw [hq]
    ring
  -- so P is a factor of the sum of the two remainders
  have hsum : P ∣ (P - m) ^ n % P + m ^ n % P := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd hdvd
  -- that sum is strictly between 0 and 2P, so it is P
  have h1 : (P - m) ^ n % P < P := Nat.mod_lt _ hP
  have h2 : m ^ n % P < P := Nat.mod_lt _ hP
  have h3 : (P - m) ^ n % P + m ^ n % P = P :=
    Nat.eq_of_dvd_of_lt_two_mul (by omega) hsum (by omega)
  omega

/-! ## (3): the n-function of `P − m` (pages 14–15)

**Diary lines 474–480.** "ᵐN_P = n₁ and ⁽ᴾ⁻ᵐ⁾N_P = n₂, then n₂ = 2n₁, when n₁ is odd; n₂ = n₁/2, when
n₁/2 is odd; n₂ = n₁, when n₁/2 is even." In modern words: the order of `−m` mod `P` in terms of the
order of `m`. The three cases are the three theorems `nFn_sub_of_odd`, `nFn_sub_of_half_odd`,
`nFn_sub_of_half_even`.

**The diary's proof has the same gap in each case.** It computes one remainder,
`⁽ᴾ⁻ᵐ⁾ʰR_P = P − 1` (cases 1 and 3) or `= 1` (case 2), and concludes at once:

* cases 1 and 3: "but ⁽ᴾ⁻ᵐ⁾^(n₂/2)R_P = P − 1, ∴ h = n₂/2". This matches exponents that give the same
  remainder. Equal remainders only give `h ≡ n₂/2` modulo `n₂`, and the line also assumes `n₂` is even.
  What the computation proves is: `n₂` is a factor of `2h` but not of `h`.
* case 2: "⁽ᴾ⁻ᵐ⁾^(n₁/2)R_P = 1, ∴ n₂ = n₁/2". This proves `n₂ = F(n₁/2)`, not that no smaller exponent
  works.

In each case the missing half is a bound in the other direction, and it comes from the diary's own
tools applied the other way round: `m = P − (P − m)`, so `m^(2n₂)` leaves the same remainder as
`(P − m)^(2n₂)`, which is 1, hence `n₁ = F(2n₂)`. -/

/-- Helper (not in the diary). `n₁ = F(2n₂)`: the bound the diary's proof of (3) is missing. -/
theorem nFn_dvd_two_mul_nFn_sub {P m : ℕ} (hP : P.Prime) (hm0 : 0 < m) (hmP : m < P) :
    nFn m P ∣ 2 * nFn (P - m) P := by
  have hm : ¬ P ∣ m := Nat.not_dvd_of_pos_of_lt hm0 hmP
  have hm' : ¬ P ∣ P - m := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  apply nFn_dvd_of_pow_mod_eq_one hP hm
  -- m^(2n₂) and (P − m)^(2n₂) leave the same remainder (even exponent), and that remainder is 1
  rw [← pow_sub_mod_even hmP.le (even_two_mul _)]
  exact pow_mod_eq_one_of_nFn_dvd hP hm' (Dvd.intro_left _ rfl)

/-- Helper (not in the diary). `n₂ = F(2n₁)`, the same with `m` and `P − m` exchanged. -/
theorem nFn_sub_dvd_two_mul_nFn {P m : ℕ} (hP : P.Prime) (hm0 : 0 < m) (hmP : m < P) :
    nFn (P - m) P ∣ 2 * nFn m P := by
  have hm : ¬ P ∣ m := Nat.not_dvd_of_pos_of_lt hm0 hmP
  have hm' : ¬ P ∣ P - m := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  apply nFn_dvd_of_pow_mod_eq_one hP hm'
  rw [pow_sub_mod_even hmP.le (even_two_mul _)]
  exact pow_mod_eq_one_of_nFn_dvd hP hm (Dvd.intro_left _ rfl)

/-- Helper (not in the diary). When `n₁` is even, `n₁/2 = F(n₂)` (from `n₁ = F(2n₂)`). -/
theorem half_nFn_dvd_nFn_sub {P m : ℕ} (hP : P.Prime) (hm0 : 0 < m) (hmP : m < P)
    (heven : Even (nFn m P)) : nFn m P / 2 ∣ nFn (P - m) P := by
  have h := nFn_dvd_two_mul_nFn_sub hP hm0 hmP
  obtain ⟨c, hc⟩ := heven
  have hhalf : nFn m P / 2 = c := by omega
  rw [hhalf]
  rw [hc, ← two_mul] at h
  exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h

/-- **Diary lines 474–475 and 482–503 (page 14), theorem (3), first case.** "n₂ = 2n₁, when n₁ is odd."

In modern words: if `m` has odd order `n₁` mod an odd prime, then `−m` has order `2n₁`.

**False for `P = 2`** (then `m = 1 = P − m`, `n₁ = n₂ = 1`): the hypothesis `P ≠ 2` is added. The
diary's step "= P − 1", which is to be different from 1, needs it.

*Faithfulness: CORRECTED. Hypothesis `P ≠ 2` added. The diary's computation
`⁽ᴾ⁻ᵐ⁾^(n₁)R_P = P − ᵐ^(n₁)R_P = P − 1` is followed; its last step "but ⁽ᴾ⁻ᵐ⁾^(n₂/2)R_P = P − 1,
∴ n₁ = n₂/2" is a gap (see the section note) and is replaced by: `n₂` is not a factor of `n₁`,
`n₂ = F(2n₁)`, and `n₁ = F(n₂)` because `n₁ = F(2n₂)` with `n₁` odd.* -/
theorem nFn_sub_of_odd {P m : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (hm0 : 0 < m) (hmP : m < P)
    (hodd : Odd (nFn m P)) : nFn (P - m) P = 2 * nFn m P := by
  have hm : ¬ P ∣ m := Nat.not_dvd_of_pos_of_lt hm0 hmP
  have hm' : ¬ P ∣ P - m := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have n₁_pos := nFn_pos hP hm
  have n₂_pos := nFn_pos hP hm'
  have hP2le := hP.two_le
  -- (P − m)^(n₁) R_P = P − m^(n₁) R_P = P − 1      (∵ m^(n₁) R_P = 1)
  have h1 : (P - m) ^ nFn m P % P = P - 1 := by
    rw [pow_sub_mod_odd hP.pos hmP.le hodd (by rw [pow_nFn_mod hP hm]; norm_num),
      pow_nFn_mod hP hm]
  -- from here the diary's last step is replaced.
  -- (a) n₂ is not a factor of n₁: otherwise (P − m)^(n₁) would leave remainder 1, and P − 1 ≠ 1
  have h2 : ¬ nFn (P - m) P ∣ nFn m P := by
    intro hd
    have h := pow_mod_eq_one_of_nFn_dvd hP hm' hd
    omega
  -- (b) n₂ = F(2 n₁)
  have h3 : nFn (P - m) P ∣ 2 * nFn m P := nFn_sub_dvd_two_mul_nFn hP hm0 hmP
  -- (c) n₁ = F(2 n₂) and n₁ is odd, so n₁ = F(n₂)
  have h4 : nFn m P ∣ nFn (P - m) P :=
    (Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left (nFn_dvd_two_mul_nFn_sub hP hm0 hmP)
  -- so n₂ = n₁ t where t = F(2) and t ≠ 1: t = 2
  obtain ⟨t, ht⟩ := h4
  rw [ht] at h2 h3 n₂_pos ⊢
  have ht2 : t ∣ 2 := Nat.dvd_of_mul_dvd_mul_left n₁_pos (by rwa [mul_comm 2] at h3)
  have ht_le : t ≤ 2 := Nat.le_of_dvd (by norm_num) ht2
  interval_cases t
  · simp at n₂_pos
  · exact absurd (by simp) h2
  · exact Nat.mul_comm _ _

/-- The counterexample to the first case as written: for `P = 2`, `m = 1` both n-functions are 1. -/
theorem nFn_sub_counterexample : nFn (2 - 1) 2 ≠ 2 * nFn 1 2 := by
  have h : nFn 1 2 = 1 := nFn_eq_of_min (by norm_num) (by norm_num) (fun k hk0 hk => by omega)
  norm_num [h]

/-- **Diary lines 479 and 491–496 (page 14), theorem (3), second case.** "n₂ = n₁/2, when n₁/2 is odd."

In modern words: if the order `n₁` of `m` is twice an odd number, then `−m` has order `n₁/2`.

*Faithfulness: GAP FILLED. The diary's computation is followed: `ᵐ^(n₁/2)R_P = P − 1` (from §2.4), so
`⁽ᴾ⁻ᵐ⁾^(n₁/2)R_P = P − (P − 1) = 1`. That shows only `n₂ = F(n₁/2)`; the diary concludes
`n₂ = n₁/2` without showing that no smaller exponent works. Filled from the diary's own results:
`n₁ = F(2n₂)` gives `n₁/2 = F(n₂)`.* -/
theorem nFn_sub_of_half_odd {P m : ℕ} (hP : P.Prime) (hm0 : 0 < m) (hmP : m < P)
    (heven : Even (nFn m P)) (hhalf : Odd (nFn m P / 2)) : nFn (P - m) P = nFn m P / 2 := by
  have hm : ¬ P ∣ m := Nat.not_dvd_of_pos_of_lt hm0 hmP
  have hm' : ¬ P ∣ P - m := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hP2le := hP.two_le
  -- if n₁ is even, m^(n₁/2) R_P = P − 1
  have h1 : m ^ (nFn m P / 2) % P = P - 1 := R_half hP hm heven
  -- if n₁/2 is odd, (P − m)^(n₁/2) R_P = P − (P − 1) = 1
  have h2 : (P - m) ^ (nFn m P / 2) % P = 1 := by
    rw [pow_sub_mod_odd hP.pos hmP.le hhalf (by rw [h1]; omega), h1]
    omega
  -- so n₂ = F(n₁/2); this is as far as the diary's argument goes
  have h3 : nFn (P - m) P ∣ nFn m P / 2 := nFn_dvd_of_pow_mod_eq_one hP hm' h2
  -- the missing half: n₁/2 = F(n₂)
  have h4 : nFn m P / 2 ∣ nFn (P - m) P := half_nFn_dvd_nFn_sub hP hm0 hmP heven
  exact Nat.dvd_antisymm h3 h4

/-- **Diary lines 480 and 503–505 (page 15), theorem (3), third case.** "n₂ = n₁, when n₁/2 is even."

In modern words: if the order of `m` is a multiple of 4, then `−m` has the same order.

*Faithfulness: GAP FILLED. The diary's computation is followed:
`⁽ᴾ⁻ᵐ⁾^(n₁/2)R_P = ᵐ^(n₁/2)R_P = P − 1`. Its last step, "but ⁽ᴾ⁻ᵐ⁾^(n₂/2)R_P = P − 1, ∴ n₂ = n₁", is
a gap (see the section note). Filled from the diary's own results: `n₂` is not a factor of `n₁/2`,
`n₂ = F(n₁)` because `(P − m)^(n₁)` and `m^(n₁)` leave the same remainder, and `n₁/2 = F(n₂)`.* -/
theorem nFn_sub_of_half_even {P m : ℕ} (hP : P.Prime) (hm0 : 0 < m) (hmP : m < P)
    (heven : Even (nFn m P)) (hhalf : Even (nFn m P / 2)) : nFn (P - m) P = nFn m P := by
  have hm : ¬ P ∣ m := Nat.not_dvd_of_pos_of_lt hm0 hmP
  have hm' : ¬ P ∣ P - m := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have n₁_pos := nFn_pos hP hm
  have n₂_pos := nFn_pos hP hm'
  -- P ≠ 2 here, because n₁ ≤ P − 1 is even and positive
  have hP3 : 3 ≤ P := by
    have hle := nFn_le_pred hP hm
    obtain ⟨c, hc⟩ := heven
    omega
  -- m^(n₁/2) R_P = P − 1; if n₁/2 is even, (P − m)^(n₁/2) R_P = m^(n₁/2) R_P = P − 1
  have h1 : m ^ (nFn m P / 2) % P = P - 1 := R_half hP hm heven
  have h2 : (P - m) ^ (nFn m P / 2) % P = P - 1 := by
    rw [pow_sub_mod_even hmP.le hhalf, h1]
  -- from here the diary's last step is replaced.
  -- (a) n₂ is not a factor of n₁/2, because P − 1 ≠ 1
  have h3 : ¬ nFn (P - m) P ∣ nFn m P / 2 := by
    intro hd
    have h := pow_mod_eq_one_of_nFn_dvd hP hm' hd
    omega
  -- (b) n₂ = F(n₁): (P − m)^(n₁) R_P = m^(n₁) R_P = 1, as n₁ is even
  have h4 : nFn (P - m) P ∣ nFn m P := by
    apply nFn_dvd_of_pow_mod_eq_one hP hm'
    rw [pow_sub_mod_even hmP.le heven]
    exact pow_nFn_mod hP hm
  -- (c) n₁/2 = F(n₂)
  have h5 : nFn m P / 2 ∣ nFn (P - m) P := half_nFn_dvd_nFn_sub hP hm0 hmP heven
  -- so n₂ = (n₁/2) t where t = F(2) and t ≠ 1: t = 2
  obtain ⟨c, hc⟩ := heven
  have hhalf' : nFn m P / 2 = c := by omega
  rw [hhalf'] at h3 h5
  obtain ⟨t, ht⟩ := h5
  rw [ht, hc] at h4
  rw [ht] at h3 n₂_pos
  rw [ht, hc]
  have ht2 : t ∣ 2 :=
    Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < c) (by rwa [← two_mul, mul_comm 2 c] at h4)
  have ht_le : t ≤ 2 := Nat.le_of_dvd (by norm_num) ht2
  interval_cases t
  · simp at n₂_pos
  · exact absurd (by simp) h3
  · ring

end Rediscovery.V1.Ch2
