import Mathlib

/-!
# Volume 1, Chapter 4, §4.1–4.2: coprime numbers and their properties

Diary: `diary/volume_1/math_research_diary.md` lines 1047–1090 (pages 31–32), written early 2005.

Diary notation used in this file:

| Diary | Meaning | Lean |
|---|---|---|
| `a → b ∈ Prime` | `a` and `b` are coprime: no common factor except 1 | `Nat.Coprime a b` |
| `HCF(a, b)` | highest common factor | `Nat.gcd a b` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `a ≠ F(b)` | `a` is not a factor of `b` | `¬ a ∣ b` |
| `P` | a prime number | `P` with `hP : P.Prime` |

The diary's numbers are whole numbers. Its `a − m` is read with `m ≤ a`, because subtraction of natural
numbers in Lean stops at 0. Two boundary conventions are made explicit: "the nos. less than P" in §4.2 (4)
are the numbers `1, …, P − 1` (0 is not counted), and a prime is greater than 1.

Each result names the diary lines it follows and says how faithful the Lean proof is.
-/

namespace Rediscovery.V1.Ch4

/-! ## §4.1 The definition (page 31) -/

/-- **Diary lines 1051–1052, §4.1.** "A pair of numbers such that there exists no common factor between them
(except 1) are called co-prime … This also implies that HCF(a, b) = 1."

The library defines `Nat.Coprime a b` as `Nat.gcd a b = 1`. This bridge shows that it is the diary's
definition: the only common factor is 1.

*Faithfulness: STATEMENT ONLY. A definition; the equivalence of the diary's wording with `HCF = 1` is proved
from the library.* -/
theorem coprime_iff_no_common_factor (a b : ℕ) :
    Nat.Coprime a b ↔ ∀ k, k ∣ a → k ∣ b → k = 1 := by
  constructor
  · intro h k hka hkb
    have hk : k ∣ Nat.gcd a b := Nat.dvd_gcd hka hkb
    rw [h] at hk
    exact Nat.dvd_one.mp hk
  · intro h
    exact h _ (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)

/-- The form of the definition that the proof of §4.2 (1) works with: `x` is coprime to `a` exactly when no
factor `k ≠ 1` of `a` is a factor of `x`. -/
theorem coprime_iff_no_factor_divides (x a : ℕ) :
    Nat.Coprime x a ↔ ∀ k, k ∣ a → k ≠ 1 → ¬ k ∣ x := by
  rw [coprime_iff_no_common_factor]
  constructor
  · intro h k hka hk1 hkx
    exact hk1 (h k hkx hka)
  · intro h k hkx hka
    by_contra hk1
    exact h k hka hk1 hkx

/-! ## §4.2 Properties (pages 31–32) -/

/-- **Diary lines 1056–1069, §4.2 (1), the `+` case.** "Let a be any no. and m be another no. such that
m → a ∈ Prime. Then a ± m → a ∈ Prime." This is `gcd(a + m, a) = gcd(m, a)`, a step of Euclid's algorithm.

The diary: let `k` be a factor of `a`, `k ≠ 1`; then `k` is not a factor of `m`; so `k` is not a factor of
`a + m`, "∵ sum of a multiple and a non-multiple is a non-multiple"; this holds for every factor of `a`
except 1.

*Faithfulness: FAITHFUL. Each line of the diary's proof is one line here.* -/
theorem coprime_add_of_coprime {a m : ℕ} (h : Nat.Coprime m a) : Nat.Coprime (a + m) a := by
  rw [coprime_iff_no_factor_divides] at h ⊢
  -- "Let k = F(a), k ≠ 1"
  intro k hka hk1 hkam
  -- "∴ k ≠ F(m)"
  have hkm : ¬ k ∣ m := h k hka hk1
  -- "∴ k ≠ F(a + m): sum of a multiple and a non-multiple is a non-multiple"
  exact hkm ((Nat.dvd_add_right hka).mp hkam)

/-- **Diary lines 1056–1069, §4.2 (1), the `−` case**, read with `m ≤ a`.

*Faithfulness: FAITHFUL. The same three lines as the `+` case, with "difference" for "sum".* -/
theorem coprime_sub_of_coprime {a m : ℕ} (h : Nat.Coprime m a) (hm : m ≤ a) :
    Nat.Coprime (a - m) a := by
  rw [coprime_iff_no_factor_divides] at h ⊢
  intro k hka hk1 hkam
  have hkm : ¬ k ∣ m := h k hka hk1
  -- if k divided both a and a − m it would divide their difference, which is m
  have hm' : m = a - (a - m) := by omega
  rw [hm'] at hkm
  exact hkm (Nat.dvd_sub hka hkam)

/-- **Diary line 1071, corollary of §4.2 (1), the `+` case.** "If m → a ∈ Prime, (m ± na) → a ∈ Prime.
Proof similar."

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary says only "similar"; the same argument is written out, with
`n·a` in place of `a` as the multiple.* -/
theorem coprime_add_mul_of_coprime {a m : ℕ} (n : ℕ) (h : Nat.Coprime m a) :
    Nat.Coprime (m + n * a) a := by
  rw [coprime_iff_no_factor_divides] at h ⊢
  intro k hka hk1 hk
  have hkm : ¬ k ∣ m := h k hka hk1
  -- k is a factor of a, so of n·a; a non-multiple plus a multiple is a non-multiple
  have hkna : k ∣ n * a := Dvd.dvd.mul_left hka n
  exact hkm ((Nat.dvd_add_left hkna).mp hk)

/-- **Diary line 1071, corollary of §4.2 (1), the `−` case**, read with `n·a ≤ m`.

*Faithfulness: FAITHFUL, DETAIL ADDED. As for the `+` case.* -/
theorem coprime_sub_mul_of_coprime {a m : ℕ} (n : ℕ) (h : Nat.Coprime m a) (hn : n * a ≤ m) :
    Nat.Coprime (m - n * a) a := by
  rw [coprime_iff_no_factor_divides] at h ⊢
  intro k hka hk1 hk
  have hkm : ¬ k ∣ m := h k hka hk1
  have hkna : k ∣ n * a := Dvd.dvd.mul_left hka n
  -- m = (m − n·a) + n·a would be a sum of two multiples of k
  have hm' : m = (m - n * a) + n * a := by omega
  rw [hm'] at hkm
  exact hkm (Nat.dvd_add hk hkna)

/-- **Diary lines 1076–1079, §4.2 (2).** "If HCF(a, b) = k, then a/k → b/k ∈ Prime. Since k is the highest
common factor of a, b, hence a/k and b/k have no factor other than 1 common."

The diary gives the reason in one sentence. Written out: if `d` is a common factor of `a/k` and `b/k`, then
`d·k` is a common factor of `a` and `b`; `k` is the highest, so `d·k ≤ k`, so `d = 1`.

The hypothesis `0 < k` says that `a` and `b` are not both 0; the diary takes it for granted (`HCF(0, 0)` has
no meaning there).

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's reason, with the step "`d·k` is a common factor, so
`d·k ≤ k`" made explicit.* -/
theorem coprime_div_hcf {a b k : ℕ} (hk : Nat.gcd a b = k) (hpos : 0 < k) :
    Nat.Coprime (a / k) (b / k) := by
  rw [coprime_iff_no_common_factor]
  intro d hda hdb
  have hka : k ∣ a := hk ▸ Nat.gcd_dvd_left a b
  have hkb : k ∣ b := hk ▸ Nat.gcd_dvd_right a b
  -- d·k is a common factor of a and b
  have h1 : d * k ∣ a := by
    have h := Nat.mul_dvd_mul_right hda k
    rwa [Nat.div_mul_cancel hka] at h
  have h2 : d * k ∣ b := by
    have h := Nat.mul_dvd_mul_right hdb k
    rwa [Nat.div_mul_cancel hkb] at h
  -- k is the highest common factor, so d·k is at most k
  have h3 : d * k ∣ k := by
    have h := Nat.dvd_gcd h1 h2
    rwa [hk] at h
  have h4 : d * k ≤ 1 * k := by
    rw [one_mul]
    exact Nat.le_of_dvd hpos h3
  have h5 : d ≤ 1 := Nat.le_of_mul_le_mul_right h4 hpos
  -- and d is not 0, because d·k divides k > 0
  have h6 : d ≠ 0 := by
    rintro rfl
    rw [zero_mul, zero_dvd_iff] at h3
    omega
  omega

/-- **Diary line 1083, §4.2 (3), first part.** "a being any no., 1 → a ∈ Prime, since 1 is the only common
factor between them."

*Faithfulness: FAITHFUL. A common factor of 1 and `a` is a factor of 1, so it is 1.* -/
theorem one_coprime (a : ℕ) : Nat.Coprime 1 a := by
  rw [coprime_iff_no_common_factor]
  intro k hk1 _
  exact Nat.dvd_one.mp hk1

/-- **Diary line 1057, §4.2 (3), second part.** "(a + 1) → a ∈ Prime": consecutive numbers are coprime.

The diary states it without a reason, directly under `1 → a ∈ Prime`; it is property (1) with `m = 1`, and
that is how it is proved here.

*Faithfulness: STATEMENT ONLY. No proof in the diary; obtained from the diary's own property (1).* -/
theorem succ_coprime (a : ℕ) : Nat.Coprime (a + 1) a :=
  coprime_add_of_coprime (one_coprime a)

/-- **Diary line 1086, §4.2 (4), first sentence.** "If for a number P, all the nos. less than P are coprime
to P, then P is called a prime number. This is also a definition of Prime no."

Two conventions are needed for this to be a definition of the primes, and the diary uses both elsewhere:
`P > 1` (the condition is empty for `P = 1`, and §4.8 says "1 is not a prime no."), and "the nos. less than
P" start at 1 (0 is coprime to nothing but 1).

*Faithfulness: STATEMENT ONLY. The diary gives it as a definition, without proof; it is proved equivalent to
the library's `Nat.Prime`.* -/
theorem prime_iff_all_smaller_coprime {P : ℕ} (hP : 1 < P) :
    P.Prime ↔ ∀ n, 0 < n → n < P → Nat.Coprime n P := by
  constructor
  · intro hprime n hn0 hnP
    exact ((Nat.Prime.coprime_iff_not_dvd hprime).mpr (Nat.not_dvd_of_pos_of_lt hn0 hnP)).symm
  · intro h
    rw [Nat.prime_def_lt]
    refine ⟨hP, fun m hmP hmdvd => ?_⟩
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; rw [zero_dvd_iff] at hmdvd; omega)
    exact Nat.Coprime.eq_one_of_dvd (h m hm0 hmP) hmdvd

/-- **Diary line 1090, §4.2 (4), second sentence.** "Also, P is coprime to all other nos. except its
multiples."

The diary gives no proof. One is assembled here from the diary's own results: if `P` is not a factor of `n`,
the remainder `r` of `n` on division by `P` is one of `1, …, P − 1`, so it is coprime to `P` by the first
sentence; and `n = r + q·P` is then coprime to `P` by the corollary of property (1).

*Faithfulness: STATEMENT ONLY. No proof in the diary; proved from §4.2 (4) and the corollary of §4.2 (1).* -/
theorem prime_coprime_iff_not_multiple {P : ℕ} (hP : P.Prime) (n : ℕ) :
    Nat.Coprime n P ↔ ¬ P ∣ n := by
  constructor
  · -- a multiple of P has the common factor P with P
    intro h hPn
    exact hP.one_lt.ne' ((coprime_iff_no_common_factor n P).mp h P hPn dvd_rfl)
  · intro hPn
    -- the remainder r of n is one of 1, …, P − 1
    have hr0 : 0 < n % P := Nat.pos_of_ne_zero (fun h0 => hPn (Nat.dvd_of_mod_eq_zero h0))
    have hrP : n % P < P := Nat.mod_lt n hP.pos
    -- so r is coprime to P
    have hr : Nat.Coprime (n % P) P := (prime_iff_all_smaller_coprime hP.one_lt).mp hP _ hr0 hrP
    -- and n = r + q·P
    have hn : n = n % P + (n / P) * P := by
      rw [mul_comm]
      exact (Nat.mod_add_div n P).symm
    rw [hn]
    exact coprime_add_mul_of_coprime (n / P) hr

end Rediscovery.V1.Ch4
