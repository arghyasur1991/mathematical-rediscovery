import Rediscovery.Volume1.Ch2_Sec5_NFunction
import Rediscovery.Volume1.Ch4_Sec3_4_CoprimeTendency

/-!
# Volume 1, Chapter 2, §2.6 and §2.7: the compound n-function; "Theorems"

Diary: `diary/volume_1/math_research_diary.md` lines 510–633 (pages 15–18), written January 2005.

Diary notation used in this file:

| Diary | Meaning | Lean |
|---|---|---|
| `ᵃR_b` | remainder of `a` on division by `b` | `a % b` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `ᵐN_P`, the n-function | least `n > 0` with `ᵐⁿR_P = 1` (the order of `m` mod `P`) | `nFn m P` |
| `ᵐS_P`, the R-series | `{R_1, …, R_n}`, `n = ᵐN_P` | `RSeries m P` |
| `⁽ᵃ'ᵇ⁾N_P`, the compound n-function | least `n > 0` with `P = F(aⁿ − bⁿ)` | `cnFn a b P` |
| `HCF(a, b)` | highest common factor | `Nat.gcd a b` |
| `\|k₁ − k₂\|`, "whichever will be greater" | the difference, larger minus smaller | `max k₁ k₂ - min k₁ k₂` |
| `C_n`, the coprime tendency of `n` | how many numbers below `n` are coprime to `n` (Euler's `φ(n)`) | `Ch4.C n` |
| "ORV of `P` in base `m`" (§2.7) | its number of digits, which is `ᵐN_P` | `nFn m P` |
| `P` | a prime number | `P` with `hP : P.Prime` |

**In modern terms** the compound n-function `⁽ᵃ'ᵇ⁾N_P` is the multiplicative order of `a/b` modulo `P`
(`cnFn_eq_orderOf`). The three "cases" of its determination are the formula
`ord(rˣ) = ord(r) / gcd(x, ord(r))` applied to `a/b = r^(k₁ − k₂)`; in Case III `r` is a primitive root and
`k₁`, `k₂` are what are now called the indices (discrete logarithms) of `a` and `b`.

`P = F(aⁿ − bⁿ)` is written here as `a ^ n % P = b ^ n % P`, so that it does not matter which of `aⁿ`,
`bⁿ` is the larger (`dvd_pow_sub_pow_iff` says the two forms agree).

Pages 15–17 were not.
-/

namespace Rediscovery.V1.Ch2

/-! ## Small facts used below -/

/-- Helper. Theorem 1 as a remainder: `ᵐ^(P−1)R_P = 1`. -/
theorem pow_pred_mod {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) : m ^ (P - 1) % P = 1 := by
  have h := corollary_1 hP hm 0 1
  rwa [zero_add, one_mul, pow_zero, Nat.mod_eq_of_lt hP.one_lt] at h

/-- Helper. `P = F(x − 1)` says that `x` leaves remainder 1. -/
theorem mod_eq_one_of_dvd_sub_one {P x : ℕ} (hP : 1 < P) (hx : 0 < x) (h : P ∣ x - 1) : x % P = 1 := by
  have h1 : 1 ≡ x [MOD P] := (Nat.modEq_iff_dvd' hx).mpr h
  rw [Nat.ModEq, Nat.mod_eq_of_lt hP] at h1
  exact h1.symm

/-- Helper. If `x` leaves remainder 1 then `P = F(x − 1)`. -/
theorem dvd_sub_one_of_mod_eq_one {P x : ℕ} (hP : 1 < P) (h : x % P = 1) : P ∣ x - 1 :=
  Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (by rw [h, Nat.mod_eq_of_lt hP]))

/-! ## §2.6 The definition (page 15) -/

/-- **Diary lines 511–513 (page 15), the compound n-function `⁽ᵃ'ᵇ⁾N_P`.** "In the context of a prime no.
P, compound n-function of two nos. (a, b) < P is such that P = F(aⁿ − bⁿ) and for any no. k < n,
P ≠ F(aᵏ − bᵏ)." Defined as the least such `n > 0`; it is `0` if there is none.

In modern terms: the multiplicative order of `a/b` modulo `P` (`cnFn_eq_orderOf`). -/
noncomputable def cnFn (a b P : ℕ) : ℕ := sInf {n : ℕ | 0 < n ∧ a ^ n % P = b ^ n % P}

/-- Helper. The condition `a ^ n % P = b ^ n % P` is the diary's `P = F(aⁿ − bⁿ)`, read in the integers
so that the difference may have either sign. -/
theorem dvd_pow_sub_pow_iff (a b P n : ℕ) :
    (P : ℤ) ∣ (a : ℤ) ^ n - (b : ℤ) ^ n ↔ a ^ n % P = b ^ n % P := by
  have h : b ^ n ≡ a ^ n [MOD P] ↔ (P : ℤ) ∣ ((a ^ n : ℕ) : ℤ) - ((b ^ n : ℕ) : ℤ) :=
    Nat.modEq_iff_dvd
  rw [Nat.cast_pow, Nat.cast_pow] at h
  rw [← h]
  exact ⟨fun h' => h'.symm, fun h' => h'.symm⟩

/-- **Diary lines 515–520 (page 15).** "We know, P = F(a^(P−1) − 1) and P = F(b^(P−1) − 1).
∴ P = F(a^(P−1) − 1 − (b^(P−1) − 1)). ∴ P = F(a^(P−1) − b^(P−1))."

*Faithfulness: FAITHFUL. Theorem 1 for `a` and for `b`; both powers leave remainder 1.* -/
theorem pow_pred_mod_eq {P a b : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) (hb : ¬ P ∣ b) :
    a ^ (P - 1) % P = b ^ (P - 1) % P := by
  rw [pow_pred_mod hP ha, pow_pred_mod hP hb]

theorem cnFn_set_nonempty {P a b : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) (hb : ¬ P ∣ b) :
    {n : ℕ | 0 < n ∧ a ^ n % P = b ^ n % P}.Nonempty :=
  ⟨P - 1, by have := hP.two_le; omega, pow_pred_mod_eq hP ha hb⟩

/-- The compound n-function is positive. -/
theorem cnFn_pos {P a b : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) (hb : ¬ P ∣ b) : 0 < cnFn a b P :=
  (Nat.sInf_mem (cnFn_set_nonempty hP ha hb)).1

/-- `P = F(aⁿ − bⁿ)` for `n = ⁽ᵃ'ᵇ⁾N_P`. -/
theorem pow_cnFn_mod {P a b : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) (hb : ¬ P ∣ b) :
    a ^ cnFn a b P % P = b ^ cnFn a b P % P :=
  (Nat.sInf_mem (cnFn_set_nonempty hP ha hb)).2

/-- "For any no. k < n, P ≠ F(aᵏ − bᵏ)." -/
theorem pow_mod_ne_of_lt_cnFn {a b P k : ℕ} (hk0 : 0 < k) (hk : k < cnFn a b P) :
    a ^ k % P ≠ b ^ k % P :=
  fun h => Nat.notMem_of_lt_sInf hk ⟨hk0, h⟩

/-- The compound n-function is at most any positive exponent that works. -/
theorem cnFn_le {a b P k : ℕ} (hk0 : 0 < k) (hk : a ^ k % P = b ^ k % P) : cnFn a b P ≤ k :=
  Nat.sInf_le ⟨hk0, hk⟩

/-- **Used at diary lines 522 and 548 (pages 15–16) without proof.** If `P = F(aᵉ − bᵉ)` then
`⁽ᵃ'ᵇ⁾N_P = F(e)`.

In modern words: the order of `a/b` divides every exponent that sends it to 1.

*Faithfulness: STATEMENT ONLY. The diary passes from `P = F(a^(P−1) − b^(P−1))` straight to
`⁽ᵃ'ᵇ⁾N_P = F(P−1)`; the principle is never stated. Proved here in the diary's own terms: write
`e = nq + r` with `r < n`; then `aᵉ = (aⁿ)^q·aʳ` and `bᵉ = (bⁿ)^q·bʳ`, the factor `(bⁿ)^q` can be
cancelled (the cancellation of page 8), so `P = F(aʳ − bʳ)`, and `r = 0` by the definition.* -/
theorem cnFn_dvd_of_pow_mod_eq {P a b e : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) (hb : ¬ P ∣ b)
    (he : a ^ e % P = b ^ e % P) : cnFn a b P ∣ e := by
  have hn : a ^ cnFn a b P ≡ b ^ cnFn a b P [MOD P] := pow_cnFn_mod hP ha hb
  -- e = n q + r
  have ha_split : a ^ e = (a ^ cnFn a b P) ^ (e / cnFn a b P) * a ^ (e % cnFn a b P) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have hb_split : b ^ e = (b ^ cnFn a b P) ^ (e / cnFn a b P) * b ^ (e % cnFn a b P) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  -- (bⁿ)^q · aʳ and (bⁿ)^q · bʳ leave the same remainder
  have h2 : (b ^ cnFn a b P) ^ (e / cnFn a b P) * a ^ (e % cnFn a b P)
      ≡ (b ^ cnFn a b P) ^ (e / cnFn a b P) * b ^ (e % cnFn a b P) [MOD P] := by
    have h3 : (b ^ cnFn a b P) ^ (e / cnFn a b P) * a ^ (e % cnFn a b P) ≡ a ^ e [MOD P] := by
      rw [ha_split]
      exact ((hn.pow _).symm).mul_right _
    have h4 : a ^ e ≡ b ^ e [MOD P] := he
    rw [hb_split] at h4
    exact h3.trans h4
  -- cancel (bⁿ)^q, which has no factor in common with P
  have hcop : Nat.Coprime P ((b ^ cnFn a b P) ^ (e / cnFn a b P)) :=
    Nat.Coprime.pow_right _ (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hP).mpr hb))
  have hr : a ^ (e % cnFn a b P) % P = b ^ (e % cnFn a b P) % P :=
    Nat.ModEq.cancel_left_of_coprime hcop h2
  -- r < n, so r = 0 by the definition
  by_contra hnd
  have hpos : 0 < e % cnFn a b P := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
  exact pow_mod_ne_of_lt_cnFn hpos (Nat.mod_lt _ (cnFn_pos hP ha hb)) hr

/-- **Diary line 522 (page 15).** "∴ ⁽ᵃ'ᵇ⁾N_P = F(P−1)."

In modern words: the order of `a/b` modulo `P` divides `P − 1`.

*Faithfulness: FAITHFUL, DETAIL ADDED. From `P = F(a^(P−1) − b^(P−1))`, by the unstated principle
`cnFn_dvd_of_pow_mod_eq`. It rests on Theorem 1.* -/
theorem cnFn_dvd_pred {P a b : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) (hb : ¬ P ∣ b) :
    cnFn a b P ∣ P - 1 :=
  cnFn_dvd_of_pow_mod_eq hP ha hb (pow_pred_mod_eq hP ha hb)

/-! ### What the compound n-function is in modern terms -/

/-- Helper. `P = F(aⁿ − bⁿ)`, said in the integers mod `P`. -/
theorem zmod_pow_eq_pow_iff (P a b n : ℕ) :
    (a : ZMod P) ^ n = (b : ZMod P) ^ n ↔ a ^ n % P = b ^ n % P := by
  have h : ((a ^ n : ℕ) : ZMod P) = ((b ^ n : ℕ) : ZMod P) ↔ a ^ n % P = b ^ n % P :=
    ZMod.natCast_eq_natCast_iff' _ _ _
  simpa using h

/-- **The compound n-function is the multiplicative order of `a/b` in the integers mod `P`.** A bridge
to the library; not in the diary. -/
theorem cnFn_eq_orderOf {P a b : ℕ} [hPf : Fact P.Prime] (ha : ¬ P ∣ a) (hb : ¬ P ∣ b) :
    cnFn a b P = orderOf ((a : ZMod P) / (b : ZMod P)) := by
  have hP := hPf.out
  have hb0 : (b : ZMod P) ≠ 0 := fun h => hb ((ZMod.natCast_eq_zero_iff b P).mp h)
  have key : ∀ k, ((a : ZMod P) / (b : ZMod P)) ^ k = 1 ↔ a ^ k % P = b ^ k % P := by
    intro k
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero k hb0)]
    exact zmod_pow_eq_pow_iff P a b k
  symm
  rw [orderOf_eq_iff (cnFn_pos hP ha hb)]
  exact ⟨(key _).mpr (pow_cnFn_mod hP ha hb),
    fun k hk hk0 hk1 => pow_mod_ne_of_lt_cnFn hk0 hk ((key k).mp hk1)⟩

/-- The n-function is the compound n-function with `b = 1`. Not stated in the diary; it shows that the
new notion extends the old one. -/
theorem cnFn_one_right {P : ℕ} (hP : P.Prime) (a : ℕ) : cnFn a 1 P = nFn a P := by
  unfold cnFn nFn
  simp only [one_pow, Nat.mod_eq_of_lt hP.one_lt]

/-- Helper. The compound n-function does not depend on the order of `a` and `b`. -/
theorem cnFn_comm (a b P : ℕ) : cnFn a b P = cnFn b a P := by
  unfold cnFn
  congr 1
  ext n
  exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩

/-- Helper. Only the remainder of `a` matters. -/
theorem cnFn_mod_left (a b P : ℕ) : cnFn (a % P) b P = cnFn a b P := by
  unfold cnFn
  congr 1
  ext n
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← Nat.pow_mod]

/-- Helper. Only the remainder of `b` matters. -/
theorem cnFn_mod_right (a b P : ℕ) : cnFn a (b % P) P = cnFn a b P := by
  rw [cnFn_comm, cnFn_mod_left, cnFn_comm]

/-! ### `b` is not unique (page 15) -/

/-- **Diary lines 525–526 (page 15).** "If a and ⁽ᵃ'ᵇ⁾N_P = n (say) is given, b is not unique. As if
P = F(aⁿ − bⁿ), P = F(aⁿ − (b + Pq)ⁿ)."

*Faithfulness: FAITHFUL. Proposition ★ of §2.1 (`star`): `b` and `b + Pq` have equal remainders in every
power.* -/
theorem b_not_unique_add {a b P n : ℕ} (q : ℕ) (h : a ^ n % P = b ^ n % P) :
    a ^ n % P = (b + P * q) ^ n % P := by
  rw [← star b P q n]
  exact h

/-- **Diary lines 525–526 (page 15), the `−` sign.** "P = F(aⁿ − (b − Pq)ⁿ)", when `Pq ≤ b`.

*Faithfulness: FAITHFUL. Proposition ★ again, for `b − Pq`.* -/
theorem b_not_unique_sub {a b P n : ℕ} (q : ℕ) (hq : P * q ≤ b) (h : a ^ n % P = b ^ n % P) :
    a ^ n % P = (b - P * q) ^ n % P := by
  rw [star (b - P * q) P q n, Nat.sub_add_cancel hq]
  exact h

/-- **Diary lines 524–526 (page 15).** So `b` and `b + Pq` have the same compound n-function with `a`.

*Faithfulness: FAITHFUL. The set of exponents that work is the same for `b` and for `b + Pq`.* -/
theorem cnFn_add_mul (a b P q : ℕ) : cnFn a (b + P * q) P = cnFn a b P := by
  unfold cnFn
  congr 1
  ext n
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← star b P q n]

/-! ## Determination of `⁽ᵃ'ᵇ⁾N_P` (pages 15–17)

The diary treats three cases. The computation is the same in all three, and the diary says so ("the
formula will need substitution of n₁ in place of (P−1), rest being similar"). It is done once here, in
the form of Case III (two powers `r^(k₁)`, `r^(k₂)` of one number `r`), and the three cases are read off.
-/

/-- **Diary lines 563–566 (page 16), and lines 540–543 for `r = a`.** "P = F(aⁿ − bⁿ) = F(r^(nk₁) − r^(nk₂))
= F(r^(nk₂)(r^(n(k₁−k₂)) − 1)) = F(r^(n|k₁−k₂|) − 1)", for `a = r^(k₁)R_P`, `b = r^(k₂)R_P`. Written
with `k₁ = k₂ + z`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's chain; the last step drops the factor `r^(nk₂)`,
which is allowed because `P` is prime and is not a factor of `r` (the cancellation of page 8).* -/
theorem pow_pow_mod_eq_iff {P r : ℕ} (hP : P.Prime) (hr : ¬ P ∣ r) (k₂ z e : ℕ) :
    (r ^ (k₂ + z) % P) ^ e % P = (r ^ k₂ % P) ^ e % P ↔ r ^ (z * e) % P = 1 := by
  rw [pow_mod_pow, pow_mod_pow]
  -- r^((k₂+z)e) = r^(k₂e) · r^(ze)
  have hsplit : r ^ ((k₂ + z) * e) = r ^ (k₂ * e) * r ^ (z * e) := by rw [← pow_add, add_mul]
  have hcop : Nat.Coprime P (r ^ (k₂ * e)) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hP).mpr hr)
  constructor
  · intro h
    have h1 : r ^ (k₂ * e) * r ^ (z * e) ≡ r ^ (k₂ * e) * 1 [MOD P] := by
      rw [← hsplit, mul_one]
      exact h
    have h2 : r ^ (z * e) ≡ 1 [MOD P] := Nat.ModEq.cancel_left_of_coprime hcop h1
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hP.one_lt] at h2
  · intro h
    rw [hsplit, Nat.mul_mod, h, mul_one, Nat.mod_mod]

/-- **Diary lines 563–575 (pages 16–17), the computation common to the three cases.** If
`a = r^(k₁)R_P` and `b = r^(k₂)R_P` with `k₁ ≥ k₂`, and `ʳN_P = n₁`, then
`⁽ᵃ'ᵇ⁾N_P = n₁ / HCF(k₁ − k₂, n₁)`.

In modern words: `ord(r^(k₁−k₂)) = ord(r) / gcd(k₁ − k₂, ord(r))`, for `a/b = r^(k₁−k₂)`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's steps: `P = F(r^(n(k₁−k₂)) − 1)`, so
`n₁ = F(n(k₁−k₂))`, so `n = n₁ / HCF(k₁−k₂, n₁)` "as proved when finding ᵃN_P" (§2.5 (2), the HCF step
`div_hcf_dvd_of_dvd_mul`). Made explicit, as in §2.5 (2): "`n₁ = F(…)`" is the unstated principle
`nFn_dvd_of_pow_mod_eq_one`, and that `n₁ / HCF` itself is an exponent that works.* -/
theorem cnFn_pow_pow {P r : ℕ} (hP : P.Prime) (hr : ¬ P ∣ r) {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) :
    cnFn (r ^ k₁ % P) (r ^ k₂ % P) P = nFn r P / Nat.gcd (k₁ - k₂) (nFn r P) := by
  -- let k₁ − k₂ = z
  obtain ⟨z, rfl⟩ : ∃ z, k₁ = k₂ + z := ⟨k₁ - k₂, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have ha := not_dvd_pow_mod hP hr (k₂ + z)
  have hb := not_dvd_pow_mod hP hr k₂
  have n₁_pos := nFn_pos hP hr
  -- P = F(aⁿ − bⁿ) = F(r^(n(k₁−k₂)) − 1)
  have h1 : r ^ (z * cnFn (r ^ (k₂ + z) % P) (r ^ k₂ % P) P) % P = 1 :=
    (pow_pow_mod_eq_iff hP hr k₂ z _).mp (pow_cnFn_mod hP ha hb)
  -- ∴ n₁ = F(n (k₁ − k₂))
  have h2 : nFn r P ∣ z * cnFn (r ^ (k₂ + z) % P) (r ^ k₂ % P) P :=
    nFn_dvd_of_pow_mod_eq_one hP hr h1
  -- the HCF step of §2.5 (2): n₁ / HCF(k₁ − k₂, n₁) = F(n)
  have h3 : nFn r P / Nat.gcd z (nFn r P) ∣ cnFn (r ^ (k₂ + z) % P) (r ^ k₂ % P) P :=
    div_hcf_dvd_of_dvd_mul n₁_pos h2
  -- n₁ / HCF is itself an exponent that works, because (k₁ − k₂) · n₁ / HCF is a multiple of n₁
  have h4 : (r ^ (k₂ + z) % P) ^ (nFn r P / Nat.gcd z (nFn r P)) % P
      = (r ^ k₂ % P) ^ (nFn r P / Nat.gcd z (nFn r P)) % P :=
    (pow_pow_mod_eq_iff hP hr k₂ z _).mpr
      (pow_mod_eq_one_of_nFn_dvd hP hr (dvd_mul_div_hcf z (nFn r P)))
  -- n is the smallest such number, so n = n₁ / HCF
  have q₁_pos : 0 < nFn r P / Nat.gcd z (nFn r P) :=
    Nat.div_pos (Nat.gcd_le_right z n₁_pos) (Nat.gcd_pos_of_pos_right z n₁_pos)
  exact Nat.le_antisymm (cnFn_le q₁_pos h4) (Nat.le_of_dvd (cnFn_pos hP ha hb) h3)

/-- **Diary lines 532–535 (page 15), Case I, first line.** "When ᵃN_P = P−1. ∴ b ∈ ᵃS_P."

*Faithfulness: FAITHFUL. Line 297 of §2.3 (`rseries_full`): when `ᵃN_P = P − 1` the R-series of `a`
contains every number from 1 to `P − 1`.* -/
theorem caseI_mem {P a b : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) (hprim : nFn a P = P - 1)
    (hb1 : 1 ≤ b) (hb : b ≤ P - 1) : b ∈ RSeries a P :=
  ((rseries_full hP ha hprim).2 b).mpr ⟨hb1, hb⟩

/-- **Diary lines 551–555 (page 16), Case II.** "When ᵃN_P ≠ P−1 but b ∈ ᵃS_P. Let b = ᵃᵏR_P,
ᵃN_P = n₁ and ⁽ᵃ'ᵇ⁾N_P = n. … ∴ n = n₁ / HCF(k−1, n₁)."

In modern words: `ord(a / aᵏ) = ord(a) / gcd(k − 1, ord(a))`.

`k ≥ 1` is needed for `k − 1` to make sense; in the diary `b = R_k` is a term of the R-series, so
`1 ≤ k ≤ n₁`. The condition `ᵃN_P ≠ P − 1` plays no part.

*Faithfulness: FAITHFUL, DETAIL ADDED. The common computation `cnFn_pow_pow` with `r = a`, `k₁ = k`,
`k₂ = 1` (the diary's "rest being similar").* -/
theorem caseII {P a k : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) (hk : 1 ≤ k) :
    cnFn a (a ^ k % P) P = nFn a P / Nat.gcd (k - 1) (nFn a P) := by
  have h := cnFn_pow_pow hP ha hk
  rw [pow_one, cnFn_mod_right, cnFn_comm] at h
  exact h

/-- **Diary lines 532–549 (pages 15–16), Case I.** "When ᵃN_P = P−1 … let b = ᵃᵏR_P and ⁽ᵃ'ᵇ⁾N_P = n.
∴ P = F(aⁿ − bⁿ) = F(aⁿ − a^(kn)) = F(aⁿ(a^(n(k−1)) − 1)) …(i). ∵ ᵃN_P = P−1, we have
P = F(a^(P−1) − 1) …(ii). From (i) and (ii) we get P−1 = F(n(k−1)) ⟹ n = (P−1) / HCF(k−1, P−1)
(as proved when finding ᵃN_P)."

*Faithfulness: FAITHFUL, DETAIL ADDED. Case II with `n₁ = P − 1`; the diary's own lines for this case
are the common computation `cnFn_pow_pow` with `r = a`.* -/
theorem caseI {P a k : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) (hprim : nFn a P = P - 1) (hk : 1 ≤ k) :
    cnFn a (a ^ k % P) P = (P - 1) / Nat.gcd (k - 1) (P - 1) := by
  rw [caseII hP ha hk, hprim]

/-- **Used at diary line 558 (page 16) without proof: "let us take another no. say r < P such that
ʳN_P = P−1".** For every prime `P` there is such an `r`.

This is the **existence of a primitive root** modulo a prime (conjectured by Lambert and Euler; first
complete proof by Gauss, *Disquisitiones Arithmeticae*, 1801, art. 54–55).

*Faithfulness: GAP FILLED. The diary takes `r` without saying why one exists, and nothing earlier in the
diary gives one. Filled from the library: the non-zero residues modulo a prime form a cyclic group.* -/
theorem exists_primitive_root {P : ℕ} (hP : P.Prime) : ∃ r, 0 < r ∧ r < P ∧ nFn r P = P - 1 := by
  have := Fact.mk hP
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod P)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  have hg0 : ((g : (ZMod P)ˣ) : ZMod P) ≠ 0 := g.ne_zero
  have hcast : (((g : ZMod P).val : ℕ) : ZMod P) = (g : ZMod P) := ZMod.natCast_zmod_val _
  have hval_ne : (g : ZMod P).val ≠ 0 := fun h0 => hg0 ((ZMod.val_eq_zero _).mp h0)
  have hval_lt : (g : ZMod P).val < P := ZMod.val_lt _
  have hnd : ¬ P ∣ (g : ZMod P).val :=
    Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hval_ne) hval_lt
  refine ⟨(g : ZMod P).val, Nat.pos_of_ne_zero hval_ne, hval_lt, ?_⟩
  rw [nFn_eq_orderOf hP hnd, hcast, orderOf_units, hg]

/-- **Diary lines 557–575 (pages 16–17), Case III, the computation.** "Let a = r^(k₁)R_P,
b = r^(k₂)R_P, ⁽ᵃ'ᵇ⁾N_P = n. ∴ P = F(aⁿ − bⁿ) = F(r^(nk₁) − r^(nk₂)) = F(r^(nk₂)(r^(n(k₁−k₂)) − 1))
= F(r^(n|k₁−k₂|) − 1). But P = F(r^(P−1) − 1). ∴ P−1 = F(n|k₁−k₂|) (|k₁−k₂| means whichever will be
greater). ∴ n = (P−1) / HCF(|k₁−k₂|, P−1)."

In modern words: with `r` a primitive root and `k₁`, `k₂` the indices (discrete logarithms) of `a`, `b`,
the order of `a/b` is `(P − 1) / gcd(k₁ − k₂, P − 1)`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The common computation `cnFn_pow_pow` with `ʳN_P = P − 1`;
"whichever will be greater" is handled by exchanging `a` and `b`. That such an `r` exists is assumed by
the diary (`exists_primitive_root`).* -/
theorem caseIII {P r : ℕ} (hP : P.Prime) (hr : ¬ P ∣ r) (hprim : nFn r P = P - 1) (k₁ k₂ : ℕ) :
    cnFn (r ^ k₁ % P) (r ^ k₂ % P) P = (P - 1) / Nat.gcd (max k₁ k₂ - min k₁ k₂) (P - 1) := by
  rcases le_total k₂ k₁ with h | h
  · rw [max_eq_left h, min_eq_right h, cnFn_pow_pow hP hr h, hprim]
  · rw [max_eq_right h, min_eq_left h, cnFn_comm, cnFn_pow_pow hP hr h, hprim]

/-- **Diary lines 557–575 (pages 16–17), Case III in full.** For any `a`, `b` from 1 to `P − 1`, and
`r` with `ʳN_P = P − 1`: "∴ (a, b) ∈ ʳS_P", so `a = r^(k₁)R_P`, `b = r^(k₂)R_P` for some `k₁`, `k₂`, and
`⁽ᵃ'ᵇ⁾N_P = (P−1) / HCF(|k₁−k₂|, P−1)`. "When r, |k₁−k₂| are known n can be evaluated."

The diary states Case III for `b ∉ ᵃS_P`; the formula holds for every `a`, `b`, so that condition is
left out.

*Faithfulness: FAITHFUL, DETAIL ADDED. `(a, b) ∈ ʳS_P` is line 297 of §2.3 (`rseries_full`); then the
computation above.* -/
theorem caseIII_full {P r a b : ℕ} (hP : P.Prime) (hr : ¬ P ∣ r) (hprim : nFn r P = P - 1)
    (ha1 : 1 ≤ a) (ha : a ≤ P - 1) (hb1 : 1 ≤ b) (hb : b ≤ P - 1) :
    ∃ k₁ k₂, a = r ^ k₁ % P ∧ b = r ^ k₂ % P ∧
      cnFn a b P = (P - 1) / Nat.gcd (max k₁ k₂ - min k₁ k₂) (P - 1) := by
  -- ∴ (a, b) ∈ ʳS_P
  obtain ⟨k₁, -, -, rfl⟩ := mem_rseries.mp (caseI_mem hP hr hprim ha1 ha)
  obtain ⟨k₂, -, -, rfl⟩ := mem_rseries.mp (caseI_mem hP hr hprim hb1 hb)
  exact ⟨k₁, k₂, rfl, rfl, caseIII hP hr hprim k₁ k₂⟩

/-! ### The note: how many `b` for given `a` and `n` (page 17) -/

/-- **Diary lines 585–590 (page 17).** "∴ n = (P−1) / HCF(|k₁−k|, P−1) ⟹ HCF(|k₁−k|, P−1) = (P−1)/n.
… Multiplying by n/(P−1), we get HCF(n|k₁−k|/(P−1), n) = 1." Written with `N` for `P − 1` and `x` for
`|k₁ − k|`.

*Faithfulness: FAITHFUL, DETAIL ADDED. "Multiplying by n/(P−1)" is the rule
`HCF(dx′, dn) = d·HCF(x′, n)` with `d = (P−1)/n`, and uses that `d` is a factor of `x`.* -/
theorem hcf_condition {N n x : ℕ} (hN : 0 < N) (hn : n ∣ N) (h : Nat.gcd x N = N / n) :
    Nat.gcd (n * x / N) n = 1 := by
  -- N = n d, so (P−1)/n = d
  obtain ⟨d, rfl⟩ := hn
  have n_pos : 0 < n := Nat.pos_of_mul_pos_right hN
  have d_pos : 0 < d := Nat.pos_of_mul_pos_left hN
  rw [Nat.mul_div_cancel_left d n_pos] at h
  -- d = HCF(x, N) is a factor of x: x = d x′
  obtain ⟨x', rfl⟩ : d ∣ x := h ▸ Nat.gcd_dvd_left x (n * d)
  -- n x / N = x′
  have hx : n * (d * x') / (n * d) = x' := by
    rw [← mul_assoc, Nat.mul_div_cancel_left x' (Nat.mul_pos n_pos d_pos)]
  rw [hx]
  -- HCF(d x′, d n) = d · HCF(x′, n) = d
  rw [mul_comm n d, Nat.gcd_mul_left] at h
  exact Nat.eq_of_mul_eq_mul_left d_pos (by rw [h, mul_one])

/-- **Diary lines 579–591 (page 17), the note.** "It can be seen that 'b' is not unique for a no. of
'k's satisfy the condition. … ∴ No. of such 'k' and consequently the no. of 'b's for given a and n is
definitely C_n where C_n denotes no. of relatively prime nos. before n and is called Coprime Tendency
of n."

In modern words: for `n` a factor of `P − 1`, exactly `φ(n)` of the residues `b = 1, …, P − 1` make
`a/b` an element of order `n`. This is the count of elements of order `n` in a cyclic group
(Gauss, *Disquisitiones Arithmeticae*, 1801, art. 52–54).

The diary needs `n = F(P − 1)` (otherwise there is no such `b`) and does not say so.

*Faithfulness: STATEMENT ONLY. The diary reduces the question to counting the `k` with
`HCF(n|k₁−k|/(P−1), n) = 1` (`hcf_condition`) and then says the number "is definitely C_n" without
counting. Proved here by other means, from the library: `b ↦ a/b` matches the numbers `1, …, P − 1`
with the non-zero residues, which form a cyclic group of `P − 1` elements, and such a group has
`φ(n)` elements of order `n`.* -/
theorem card_b_eq_C {P a n : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) (hn : n ∣ P - 1) :
    ((Finset.Icc 1 (P - 1)).filter fun b => cnFn a b P = n).card = Ch4.C n := by
  have := Fact.mk hP
  have hcard : n ∣ Fintype.card (ZMod P)ˣ := by rw [ZMod.card_units]; exact hn
  rw [Ch4.C_eq_totient, ← IsCyclic.card_orderOf_eq_totient hcard]
  have ha0 : (a : ZMod P) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff a P).mp h)
  have hP2 := hP.two_le
  -- a number b from 1 to P − 1 is not a multiple of P
  have hnd : ∀ b ∈ (Finset.Icc 1 (P - 1)).filter (fun b => cnFn a b P = n), ¬ P ∣ b := by
    intro b hb
    have hb' := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hb0 : ∀ b ∈ (Finset.Icc 1 (P - 1)).filter (fun b => cnFn a b P = n), (b : ZMod P) ≠ 0 :=
    fun b hb h => hnd b hb ((ZMod.natCast_eq_zero_iff b P).mp h)
  refine Finset.card_bij
    (fun b hb => Units.mk0 ((a : ZMod P) / (b : ZMod P)) (div_ne_zero ha0 (hb0 b hb))) ?_ ?_ ?_
  · -- a/b has order n
    intro b hb
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← orderOf_units, Units.val_mk0, ← cnFn_eq_orderOf ha (hnd b hb)]
    exact (Finset.mem_filter.mp hb).2
  · -- different b give different a/b
    intro b₁ hb₁ b₂ hb₂ h
    have h' : (a : ZMod P) / (b₁ : ZMod P) = (a : ZMod P) / (b₂ : ZMod P) := by
      have := congrArg (fun u : (ZMod P)ˣ => (u : ZMod P)) h
      simpa using this
    rw [div_eq_div_iff (hb0 b₁ hb₁) (hb0 b₂ hb₂)] at h'
    have h'' : (b₂ : ZMod P) = (b₁ : ZMod P) := mul_left_cancel₀ ha0 h'
    have hmod := (ZMod.natCast_eq_natCast_iff' b₂ b₁ P).mp h''
    have hb₁' := Finset.mem_Icc.mp (Finset.mem_filter.mp hb₁).1
    have hb₂' := Finset.mem_Icc.mp (Finset.mem_filter.mp hb₂).1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    exact hmod.symm
  · -- every residue of order n is a/b for some b
    intro u hu
    have hu' : orderOf u = n := (Finset.mem_filter.mp hu).2
    have hx0 : (a : ZMod P) / (u : ZMod P) ≠ 0 := div_ne_zero ha0 u.ne_zero
    have hcast : ((((a : ZMod P) / (u : ZMod P)).val : ℕ) : ZMod P) = (a : ZMod P) / (u : ZMod P) :=
      ZMod.natCast_zmod_val _
    have hval_ne : ((a : ZMod P) / (u : ZMod P)).val ≠ 0 :=
      fun h0 => hx0 ((ZMod.val_eq_zero _).mp h0)
    have hval_lt : ((a : ZMod P) / (u : ZMod P)).val < P := ZMod.val_lt _
    have hndb : ¬ P ∣ ((a : ZMod P) / (u : ZMod P)).val :=
      Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hval_ne) hval_lt
    have hquot : (a : ZMod P) / ((((a : ZMod P) / (u : ZMod P)).val : ℕ) : ZMod P) = (u : ZMod P) := by
      rw [hcast, div_div_cancel₀ ha0]
    have hmem : ((a : ZMod P) / (u : ZMod P)).val
        ∈ (Finset.Icc 1 (P - 1)).filter (fun b => cnFn a b P = n) := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [cnFn_eq_orderOf ha hndb, hquot, orderOf_units, hu']
    exact ⟨_, hmem, Units.ext hquot⟩

/-- **Diary lines 593–594 (page 17).** "For given a, different values of n gives entirely different
sets of b."

*Faithfulness: FAITHFUL. This holds because `⁽ᵃ'ᵇ⁾N_P` has one value for given `a`, `b` (line 524:
"If a and b is given, the value of ⁽ᵃ'ᵇ⁾N_P is fixed"). The diary's stated reason, "if
P = F(a^(n₁) − b^(n₁)) then P ≠ F(a^(n₂) − b^(n₂)) unless n₁ = n₂", is false as it stands
(`reason_as_written_fails`); it is true of the least exponents.* -/
theorem sets_of_b_disjoint (a P : ℕ) {n₁ n₂ : ℕ} (h : n₁ ≠ n₂) :
    Disjoint ((Finset.Icc 1 (P - 1)).filter fun b => cnFn a b P = n₁)
      ((Finset.Icc 1 (P - 1)).filter fun b => cnFn a b P = n₂) := by
  rw [Finset.disjoint_filter]
  intro b _ h₁ h₂
  exact h (h₁.symm.trans h₂)

/-- A check on line 593 as written: `7 = F(2³ − 1³)` and also `7 = F(2⁶ − 1⁶)`, with `3 ≠ 6`. -/
theorem reason_as_written_fails : 7 ∣ 2 ^ 3 - 1 ^ 3 ∧ 7 ∣ 2 ^ 6 - 1 ^ 6 := by
  constructor <;> decide

/-! ## §2.7 Theorems (page 18) -/

/-- **Diary lines 608–609 (page 18).** "As a is prime, factors of 2a are 1, 2, a, 2a."

*Faithfulness: STATEMENT ONLY. The diary states it; proved here from "a factor of a product is a
product of factors".* -/
theorem factors_two_mul_prime {a d : ℕ} (ha : a.Prime) (hd : d ∣ 2 * a) :
    d = 1 ∨ d = 2 ∨ d = a ∨ d = 2 * a := by
  obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.mp hd
  rcases (Nat.dvd_prime Nat.prime_two).mp hy with rfl | rfl <;>
    rcases (Nat.dvd_prime ha).mp hz with rfl | rfl <;> simp

/-- **Diary lines 601–615 (page 18), theorem (1) of §2.7.** "If (a, P) are two prime nos,
P = F(m^(2a) − 1) and P ≠ F(m² − 1) then a = F(P−1)."

In modern words: if a prime `P` divides `m^(2a) − 1` but not `m² − 1`, with `a` prime, then
`P ≡ 1 (mod a)`. Classical: it is how Fermat (1640) and Euler restricted the possible prime factors of
`2^a − 1` and `2^a + 1` to the form `ka + 1`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's steps: the number of digits `d` of the ORV of `P` in
base `m` (that is, `ᵐN_P`) is a factor of `2a`, and of `P − 1`; the factors of `2a` are `1, 2, a, 2a`;
`d` is not 1 or 2 because `P ≠ F(m² − 1)`; so `d` is `a` or `2a`, and in both cases `a = F(P − 1)`.
"`d = F(2a)`" is the unstated principle `nFn_dvd_of_pow_mod_eq_one`, and "`d = F(P − 1)`" rests on
Theorem 1.* -/
theorem theorem_2_7 {P a m : ℕ} (hP : P.Prime) (ha : a.Prime) (hm : 0 < m)
    (h1 : P ∣ m ^ (2 * a) - 1) (h2 : ¬ P ∣ m ^ 2 - 1) : a ∣ P - 1 := by
  -- we're given P = F(m^(2a) − 1)
  have hpow : m ^ (2 * a) % P = 1 := mod_eq_one_of_dvd_sub_one hP.one_lt (Nat.pow_pos hm) h1
  -- so P is not a factor of m
  have hPm : ¬ P ∣ m := by
    intro hd
    have h0 : m ^ (2 * a) % P = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_pow hd (by have := ha.pos; omega))
    omega
  -- in base m, no. of digits in m^(2a) − 1 is 2a;  ∴ ORV of P in base m is F(2a)
  have hd : nFn m P ∣ 2 * a := nFn_dvd_of_pow_mod_eq_one hP hPm hpow
  -- now ORV of P = F(P − 1)  (∵ P is prime)
  have hd' : nFn m P ∣ P - 1 := nFn_dvd_pred hP hPm
  -- again as a is prime, factors of 2a are 1, 2, a, 2a
  rcases factors_two_mul_prime ha hd with h | h | h | h
  · -- ORV of m − 1 is 1: then P = F(m − 1), so P = F(m² − 1)
    exfalso
    apply h2
    have hsq : m ^ 2 % P = 1 := pow_mod_eq_one_of_nFn_dvd hP hPm (by rw [h]; exact one_dvd 2)
    exact dvd_sub_one_of_mod_eq_one hP.one_lt hsq
  · -- ORV of m + 1 is 2: then P = F(m² − 1)
    exfalso
    apply h2
    have hsq : m ^ 2 % P = 1 := pow_mod_eq_one_of_nFn_dvd hP hPm (by rw [h])
    exact dvd_sub_one_of_mod_eq_one hP.one_lt hsq
  · -- ORV of P is a:  a = F(P − 1)
    rw [← h]
    exact hd'
  · -- ORV of P is 2a:  2a = F(P − 1), and so a = F(P − 1)
    rw [h] at hd'
    exact (Dvd.intro_left 2 rfl).trans hd'

/-- **Diary lines 618–633 (page 18), Corollary (1).** "If P = F(m^(2a) − 1) and P = F(m^(2b) − 1),
(P, b) are prime, b = F(a) but b ≠ a, then a ≠ F(P−1) always." The proof ends: "But b = F(HCF(a, P−1)).
∴ a and P−1 are not relatively prime."

What the proof establishes, and what is stated here, is: `m^(2b) − 1 = F(m^(2a) − 1)` (so the first
hypothesis follows from the second), `b = F(HCF(a, P − 1))`, and `a` and `P − 1` are not relatively
prime. "a ≠ F(P−1) always" is read as "`a` is not always a factor of `P − 1`" (the proof says "a may not
be F(P−1)"; the same turn of phrase is in §2.9). Both happen: see `corollary_2_7_examples`.

**The hypothesis `P ≠ F(m² − 1)` of theorem (1) is missing from the corollary**, and without it the
conclusion is false: `P = 3`, `m = 2`, `b = 5`, `a = 15` (`corollary_2_7_needs_hypothesis`). The
condition `b ≠ a` is not needed.

*Faithfulness: CORRECTED. The hypothesis `P ≠ F(m² − 1)` is added; the proof then follows the diary:
`b = F(a) ⟹ 2b = F(2a)`, so `m^(2b) − 1 = F(m^(2a) − 1)`; by theorem (1), `b = F(P − 1)`; and
`b = F(a)`.* -/
theorem corollary_2_7 {P a b m : ℕ} (hP : P.Prime) (hb : b.Prime) (hm : 0 < m)
    (h1 : P ∣ m ^ (2 * b) - 1) (h2 : ¬ P ∣ m ^ 2 - 1) (hba : b ∣ a) :
    P ∣ m ^ (2 * a) - 1 ∧ b ∣ Nat.gcd a (P - 1) ∧ ¬ Nat.Coprime a (P - 1) := by
  -- ∵ b = F(a) ⟹ 2b = F(2a)  ∴ m^(2b) − 1 = F(m^(2a) − 1)
  have h3 : m ^ (2 * b) - 1 ∣ m ^ (2 * a) - 1 := pow_sub_one_dvd_of_dvd m (Nat.mul_dvd_mul_left 2 hba)
  -- as (P, b) are prime, if P = F(m^(2b) − 1) then b = F(P − 1)
  have h4 : b ∣ P - 1 := theorem_2_7 hP hb hm h1 h2
  -- but b = F(a);  so b = F(HCF(a, P − 1))
  have h5 : b ∣ Nat.gcd a (P - 1) := Nat.dvd_gcd hba h4
  refine ⟨h1.trans h3, h5, ?_⟩
  -- ∴ a and P − 1 are not relatively prime
  intro hcop
  rw [Nat.Coprime] at hcop
  rw [hcop] at h5
  exact hb.one_lt.ne' (Nat.dvd_one.mp h5)

/-- Two checks on Corollary (1), with `P = 7`, `m = 2`, `b = 3`. For `a = 9` the hypotheses hold and `a`
is not a factor of `P − 1 = 6` ("a may not be F(P−1)"). For `a = 6` they hold and `a` is a factor of
`P − 1`, so "a ≠ F(P−1) always" cannot mean "never". -/
theorem corollary_2_7_examples :
    (7 ∣ 2 ^ (2 * 9) - 1 ∧ 7 ∣ 2 ^ (2 * 3) - 1 ∧ 3 ∣ 9 ∧ ¬ 9 ∣ 7 - 1) ∧
    (7 ∣ 2 ^ (2 * 6) - 1 ∧ 7 ∣ 2 ^ (2 * 3) - 1 ∧ 3 ∣ 6 ∧ 3 ≠ 6 ∧ 6 ∣ 7 - 1) := by
  decide

/-- The counterexample to Corollary (1) without the hypothesis `P ≠ F(m² − 1)`: `P = 3`, `m = 2`,
`b = 5`, `a = 15`. All the stated hypotheses hold, `3 = F(2² − 1)`, and `a = 15` and `P − 1 = 2` are
relatively prime. -/
theorem corollary_2_7_needs_hypothesis :
    3 ∣ 2 ^ (2 * 15) - 1 ∧ 3 ∣ 2 ^ (2 * 5) - 1 ∧ 5 ∣ 15 ∧ 5 ≠ 15 ∧ 3 ∣ 2 ^ 2 - 1 ∧
      Nat.Coprime 15 (3 - 1) := by
  decide

end Rediscovery.V1.Ch2
