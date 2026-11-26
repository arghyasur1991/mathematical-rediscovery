import Rediscovery.Volume1.Ch4_Sec1_2_Coprime

/-!
# Volume 1, Chapter 4, §4.3–4.4: the coprime tendency `C_a` (Euler's totient function)

Diary: `diary/volume_1/math_research_diary.md` lines 1092–1176 (pages 32–34), written early 2005. Page 34 was
checked against the scan.

Diary notation used in this file:

| Diary | Meaning | Lean |
|---|---|---|
| `a → b ∈ Prime` | `a` and `b` are coprime | `Nat.Coprime a b` |
| `aC`, "the coprime set of a" | the numbers less than `a` that are coprime to `a` | `coprimeSet a` |
| `C_a`, "the coprime tendency of a" | the number of elements of `aC` | `C a` |
| `C_a / a`, "R.P.T." or "C.R.[a]" | relative coprime tendency, coprime ratio | `CR a` (a rational number) |
| "P.P.T." | percentage coprime tendency, `(C_a / a) × 100` | `PPT a` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `P`, `P₁`, `P₂` | prime numbers | `P` with `hP : P.Prime` |

**`C_a` is Euler's totient function `φ(a)`** (`C_eq_totient`). The diary found it independently and derives
Euler's product formula for it in the corollaries of §4.4 (3).

**The definition at `a = 1`.** The diary counts "nos. less than a". It uses `C_1 = 1` (lines 1150 and 1197),
which is also `φ(1) = 1`. That value comes out of the definition only if 0 is allowed as a "no. less than 1"
(0 is coprime to 1). So the coprime set is defined here with the whole numbers `0 ≤ n < a`; for every `a ≠ 1`
this is the same as counting `1 ≤ n < a` (`coprimeSet_eq_filter_Ioo`), and for `a = 1` the count from 1 would
be 0 (`card_positive_below_one`).

Each result names the diary lines it follows and says how faithful the Lean proof is.
-/

namespace Rediscovery.V1.Ch4

/-! ## §4.3 The definition (page 32) -/

/-- **Diary line 1093, §4.3, the coprime set `aC`.** "All those nos. less than a which are relatively prime
to a constitutes a set aC." Here: the whole numbers `n < a` that are coprime to `a`. -/
def coprimeSet (a : ℕ) : Finset ℕ := (Finset.range a).filter fun n => Nat.Coprime n a

/-- **Diary line 1093, §4.3, the coprime tendency `C_a`.** "Cardinal number of aC is known as the 'Coprime
Tendency' of a and is denoted by C_a." This is Euler's totient function `φ(a)` (`C_eq_totient`). -/
def C (a : ℕ) : ℕ := (coprimeSet a).card

theorem mem_coprimeSet {a n : ℕ} : n ∈ coprimeSet a ↔ n < a ∧ Nat.Coprime n a := by
  simp [coprimeSet]

/-- **The coprime tendency is Euler's totient function** (Euler 1763; the name "totient" is Sylvester's,
1879). The library's `Nat.totient a` counts the `n < a` with `a` coprime to `n`, which is the diary's
definition word for word. -/
theorem C_eq_totient (a : ℕ) : C a = Nat.totient a := by
  rw [Nat.totient_eq_card_coprime]
  unfold C coprimeSet
  congr 1
  ext n
  simp [Nat.coprime_comm]

/-- `C_0 = 0`: there is no number less than 0. -/
theorem C_zero : C 0 = 0 := by decide

/-- **Diary lines 1150 and 1197 use `C_1 = 1`.** With the whole numbers `0 ≤ n < a` it holds: the coprime set
of 1 is `{0}`. -/
theorem C_one : C 1 = 1 := by decide

/-- If "the nos. less than 1" are taken to start at 1, there are none, and the count is 0, not the `C_1 = 1`
that the diary uses. This is the one place where the wording of the definition matters. -/
theorem card_positive_below_one :
    ((Finset.Ioo 0 1).filter fun n => Nat.Coprime n 1).card = 0 := by decide

/-- 0 is in the coprime set of `a` only for `a = 1`. -/
theorem pos_of_mem_coprimeSet {a n : ℕ} (ha : a ≠ 1) (hn : n ∈ coprimeSet a) : 0 < n := by
  rw [mem_coprimeSet] at hn
  refine Nat.pos_of_ne_zero ?_
  rintro rfl
  exact ha ((Nat.coprime_zero_left a).mp hn.2)

/-- For `a ≠ 1` the coprime set is the set of numbers `1 ≤ n < a` coprime to `a`: the two readings of "nos.
less than a" agree. -/
theorem coprimeSet_eq_filter_Ioo {a : ℕ} (ha : a ≠ 1) :
    coprimeSet a = (Finset.Ioo 0 a).filter fun n => Nat.Coprime n a := by
  ext n
  rw [Finset.mem_filter, Finset.mem_Ioo]
  constructor
  · intro hn
    exact ⟨⟨pos_of_mem_coprimeSet ha hn, (mem_coprimeSet.mp hn).1⟩, (mem_coprimeSet.mp hn).2⟩
  · rintro ⟨⟨_, hlt⟩, hc⟩
    exact mem_coprimeSet.mpr ⟨hlt, hc⟩

/-- The usual modern count, over `1 ≤ n ≤ a`, gives the same number for every `a`. (Used in §4.5–4.8, where
the diary counts numbers "less than or equal to" a bound.) -/
theorem C_eq_card_Icc (a : ℕ) : C a = ((Finset.Icc 1 a).filter fun n => Nat.Coprime n a).card := by
  rw [C_eq_totient, ← Nat.filter_coprime_Ico_eq_totient a 1]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, Nat.coprime_comm]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, by omega⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, by omega⟩, h3⟩

/-! ## §4.4 Properties of the coprime tendency (pages 32–34) -/

/-- A finite set of numbers with a pairing `g` (`g (g n) = n`, `g n` in the set) that pairs no element with
itself has an even number of elements. This is the counting step of §4.4 (1): "every element of set C has a
pair". -/
theorem even_card_of_pairing (s : Finset ℕ) (g : ℕ → ℕ) (hmem : ∀ n ∈ s, g n ∈ s)
    (hinv : ∀ n ∈ s, g (g n) = n) (hne : ∀ n ∈ s, g n ≠ n) : Even s.card := by
  have h : ∑ _n ∈ s, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun n _ => g n) (fun _ _ => by decide) (fun n hn _ => hne n hn)
      (fun n hn => hmem n hn) (fun n hn => hinv n hn)
  rw [Finset.sum_const, nsmul_one] at h
  exact ZMod.natCast_eq_zero_iff_even.mp h

/-- **Diary lines 1098–1108, §4.4 (1).** "For (a > 2), C_a is always even. Proof: Let n ∈ aC. ∴ (a − n) ∈ aC.
Hence, if a > 2, every element of set C has a pair. ∴ Total no. of elements = C_a is even, since a/2 ∉ C, if
a > 2." A known property of the totient.

The diary's steps: (i) `a − n` is in the coprime set when `n` is, which is §4.2 (1); (ii) no element is its
own partner, because that would be `n = a/2`, and `a/2` is a factor of `a` greater than 1 when `a > 2`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's pairing argument; the reason for "a/2 ∉ C" and the step
from "every element has a different partner" to "the number is even" are written out.* -/
theorem C_even {a : ℕ} (ha : 2 < a) : Even (C a) := by
  apply even_card_of_pairing (coprimeSet a) (fun n => a - n)
  · -- "Let n ∈ aC. ∴ (a − n) ∈ aC"
    intro n hn
    have hpos := pos_of_mem_coprimeSet (by omega) hn
    rw [mem_coprimeSet] at hn ⊢
    exact ⟨by omega, coprime_sub_of_coprime hn.2 hn.1.le⟩
  · -- the partner of the partner is n again
    intro n hn
    have hlt := (mem_coprimeSet.mp hn).1
    show a - (a - n) = n
    omega
  · -- "a/2 ∉ C, if a > 2": if a − n = n then a = 2n, so n is a common factor of n and a, so n = 1, a = 2
    intro n hn hfix
    have hlt := (mem_coprimeSet.mp hn).1
    have ha2 : a = n * 2 := by
      have : a - n = n := hfix
      omega
    have hn1 : n = 1 :=
      (coprime_iff_no_common_factor n a).mp (mem_coprimeSet.mp hn).2 n dvd_rfl ⟨2, ha2⟩
    omega

/-- **Diary lines 1110–1113, §4.4 (2).** "If P is prime, C_P = P − 1. Since, all nos. less than P ∈ C."

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's one-line reason (§4.2 (4)); the count of `1, …, P − 1` is
written out.* -/
theorem C_prime {P : ℕ} (hP : P.Prime) : C P = P - 1 := by
  -- "all nos. less than P ∈ C": the coprime set is {1, …, P − 1}
  have hset : coprimeSet P = Finset.Ioo 0 P := by
    ext n
    rw [Finset.mem_Ioo]
    constructor
    · intro hn
      exact ⟨pos_of_mem_coprimeSet hP.one_lt.ne' hn, (mem_coprimeSet.mp hn).1⟩
    · rintro ⟨h0, hlt⟩
      exact mem_coprimeSet.mpr ⟨hlt, (prime_iff_all_smaller_coprime hP.one_lt).mp hP n h0 hlt⟩
  rw [C, hset, Nat.card_Ioo]
  omega

/-- **Diary lines 1127–1130, the counting step of §4.4 (3).** "If m ∈ aC, (m, m + a, m + 2a, …, m + (P−1)a)
… constitutes P terms. ∴ For each element of aC, there are P elements": the numbers below `P·a` that are
coprime to `a` number `P · C_a`. (Both cases of §4.4 (3) start from this count, "Pn". `P` need not be prime.)

Each `x < P·a` is written once as `m + q·a` with `m < a`, `q < P`; and `x` is coprime to `a` exactly when `m`
is, by the corollary of §4.2 (1).

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary lists the `P` numbers for each `m`; that every `x` arises
exactly once (`m` the remainder, `q` the quotient) is implicit there and explicit here.* -/
theorem card_coprime_below_mul (P a : ℕ) :
    ((Finset.range (P * a)).filter fun x => Nat.Coprime x a).card = P * C a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [C_zero]
  have hcard : ((Finset.range (P * a)).filter fun x => Nat.Coprime x a).card
      = (coprimeSet a ×ˢ Finset.range P).card := by
    apply Finset.card_nbij' (fun x => (x % a, x / a)) (fun mq => mq.1 + mq.2 * a)
    · -- x ↦ (remainder, quotient)
      intro x hx
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
      refine ⟨mem_coprimeSet.mpr ⟨Nat.mod_lt x ha, ?_⟩, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hx.1)⟩
      -- the remainder is x − q·a, coprime to a by the corollary of §4.2 (1)
      have hmod : x % a = x - (x / a) * a := by
        have := Nat.mod_add_div' x a
        omega
      show Nat.Coprime (x % a) a
      rw [hmod]
      exact coprime_sub_mul_of_coprime (x / a) hx.2 (Nat.div_mul_le_self x a)
    · -- (m, q) ↦ m + q·a
      rintro ⟨m, q⟩ hmq
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hmq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      obtain ⟨hm, hq⟩ := hmq
      rw [mem_coprimeSet] at hm
      refine ⟨?_, coprime_add_mul_of_coprime q hm.2⟩
      calc m + q * a < a + q * a := by omega
        _ = (q + 1) * a := by ring
        _ ≤ P * a := Nat.mul_le_mul_right a hq
    · intro x _
      exact Nat.mod_add_div' x a
    · rintro ⟨m, q⟩ hmq
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hmq
      have hm := (mem_coprimeSet.mp hmq.1).1
      simp only [Prod.mk.injEq]
      constructor
      · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
      · rw [Nat.add_mul_div_right _ _ ha, Nat.div_eq_of_lt hm, zero_add]
  rw [hcard, Finset.card_product, Finset.card_range, mul_comm]
  rfl

/-- **Diary lines 1119–1130, §4.4 (3), Case I.** "If C_a = n, P being a prime no., C_(Pa) = Pn, if P = F(a).
… Prime factors of Pa are equal to that of a. Hence all those nos. which are coprime to a are also coprime
to Pa and no other." A known property of the totient.

The proof does not use that `P` is prime, only that `P` is a factor of `a`; the statement is kept that
general. (The diary obtains this general form later, as special case (2) of the theorem of §4.5.)

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's two steps: coprime to `Pa` is the same as coprime to `a`;
then the count `P · C_a` of `card_coprime_below_mul`.* -/
theorem C_mul_of_dvd {P a : ℕ} (h : P ∣ a) : C (P * a) = P * C a := by
  rw [← card_coprime_below_mul P a]
  unfold C coprimeSet
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro _
  -- "all those nos. which are coprime to a are also coprime to Pa and no other"
  constructor
  · intro hx
    exact (Nat.coprime_mul_iff_right.mp hx).2
  · intro hx
    exact Nat.coprime_mul_iff_right.mpr ⟨Nat.Coprime.coprime_dvd_right h hx, hx⟩

/-- **Diary lines 1132–1143, §4.4 (3), Case II.** "C_(Pa) = n(P − 1), if P ≠ F(a). … C_(Pa) must be less
than Pn by the no. of multiples of P which are coprime to a but not coprime to Pa. … let all the elements of
aC be 1, c₂, …, cₙ. ∴ (P, Pc₂, …, Pcₙ) → a ∈ Prime but (P, Pc₂, …, Pcₙ) ∉ PaC, which constitutes n elements
… ∴ C_(Pa) = Pn − n = n(P − 1)." A known property of the totient.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's argument. It shows that the `n` numbers `P·c` are coprime
to `a` and not to `Pa`; that they are all such numbers below `Pa` (every multiple `P·c` coprime to `a` has
`c` coprime to `a`) is implicit there and explicit here.* -/
theorem C_mul_prime_of_not_dvd {P a : ℕ} (hP : P.Prime) (h : ¬ P ∣ a) :
    C (P * a) = P * C a - C a := by
  -- "since P ≠ F(a), P → a ∈ Prime"
  have hPa : Nat.Coprime P a := ((prime_coprime_iff_not_multiple hP a).mpr h).symm
  -- the P·n numbers below P·a that are coprime to a
  set S := (Finset.range (P * a)).filter fun x => Nat.Coprime x a with hS
  have hScard : S.card = P * C a := card_coprime_below_mul P a
  -- those of them that are not multiples of P are exactly the coprime set of P·a
  have hnot : (S.filter fun x => ¬ P ∣ x) = coprimeSet (P * a) := by
    ext x
    simp only [hS, coprimeSet, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨hlt, hxa⟩, hPx⟩
      exact ⟨hlt, Nat.coprime_mul_iff_right.mpr ⟨(prime_coprime_iff_not_multiple hP x).mpr hPx, hxa⟩⟩
    · rintro ⟨hlt, hx⟩
      obtain ⟨hxP, hxa⟩ := Nat.coprime_mul_iff_right.mp hx
      exact ⟨⟨hlt, hxa⟩, (prime_coprime_iff_not_multiple hP x).mp hxP⟩
  -- those that are multiples of P are exactly P, P·c₂, …, P·cₙ
  have hmult : (S.filter fun x => P ∣ x) = (coprimeSet a).image fun c => P * c := by
    ext x
    simp only [hS, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨⟨hlt, hxa⟩, c, rfl⟩
      exact ⟨c, mem_coprimeSet.mpr ⟨Nat.lt_of_mul_lt_mul_left hlt, Nat.Coprime.coprime_mul_left hxa⟩, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      rw [mem_coprimeSet] at hc
      exact ⟨⟨Nat.mul_lt_mul_of_pos_left hc.1 hP.pos, Nat.Coprime.mul_left hPa hc.2⟩, dvd_mul_right P c⟩
  -- "which constitutes n elements"
  have hmultcard : (S.filter fun x => P ∣ x).card = C a := by
    rw [hmult, Finset.card_image_of_injective _ (fun c d hcd => Nat.eq_of_mul_eq_mul_left hP.pos hcd)]
    rfl
  -- "∴ C_(Pa) = Pn − n"
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun x => P ∣ x)
  rw [hmultcard, hnot, hScard] at hsplit
  have hC : (coprimeSet (P * a)).card = C (P * a) := rfl
  omega

/-- §4.4 (3), Case II, in the diary's final form `n(P − 1)`. -/
theorem C_mul_prime_of_not_dvd' {P a : ℕ} (hP : P.Prime) (h : ¬ P ∣ a) :
    C (P * a) = C a * (P - 1) := by
  rw [C_mul_prime_of_not_dvd hP h, Nat.mul_sub_one, mul_comm]

/-! ### Corollaries of §4.4 (3) (page 34) -/

/-- **Diary line 1150.** "Corr. C_P = C_(1·P) = C_1 (P − 1) = P − 1 (∵ P ≠ F(1))": the second derivation of
`C_P`, from §4.4 (3) with `a = 1`. It needs `C_1 = 1`.

*Faithfulness: FAITHFUL.* -/
theorem C_prime_from_C_one {P : ℕ} (hP : P.Prime) : C P = P - 1 := by
  have h := C_mul_prime_of_not_dvd' hP (a := 1) (Nat.Prime.not_dvd_one hP)
  rwa [mul_one, C_one, one_mul] at h

/-- **Diary line 1151.** "⇒ C_(P²) = C_(P·P) = P·C_P = P(P − 1) (∵ P = F(P))."

*Faithfulness: FAITHFUL.* -/
theorem C_prime_sq {P : ℕ} (hP : P.Prime) : C (P ^ 2) = P * (P - 1) := by
  rw [pow_two, C_mul_of_dvd dvd_rfl, C_prime hP]

/-- **Diary line 1151.** "⇒ C_(Pⁿ) = Pⁿ⁻¹(P − 1)", for `n ≥ 1`; written here with `n + 1` for `n`. The totient
of a prime power.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's "in this way" is an induction: each further factor `P` is
Case I of §4.4 (3).* -/
theorem C_prime_pow {P : ℕ} (hP : P.Prime) (n : ℕ) : C (P ^ (n + 1)) = P ^ n * (P - 1) := by
  induction n with
  | zero => simpa using C_prime hP
  | succ k ih =>
    rw [pow_succ' P (k + 1), C_mul_of_dvd (dvd_pow_self P (Nat.succ_ne_zero k)), ih]
    ring

/-- **Diary line 1157.** "If P₁ and P₂ be prime nos., C_(P₁P₂) = (P₂ − 1)·C_(P₁) = (P₂ − 1)(P₁ − 1) (∵ P₂ ≠
F(P₁))." Two different primes; that is what "P₂ ≠ F(P₁)" says.

*Faithfulness: FAITHFUL. Case II of §4.4 (3) for `P₂`, then `C_(P₁) = P₁ − 1`.* -/
theorem C_two_primes {P₁ P₂ : ℕ} (h₁ : P₁.Prime) (h₂ : P₂.Prime) (hne : P₁ ≠ P₂) :
    C (P₁ * P₂) = (P₂ - 1) * (P₁ - 1) := by
  have hnd : ¬ P₂ ∣ P₁ := fun hd => hne ((Nat.prime_dvd_prime_iff_eq h₂ h₁).mp hd).symm
  rw [mul_comm P₁ P₂, C_mul_prime_of_not_dvd' h₂ hnd, C_prime h₁, mul_comm]

/-- The step used again and again in the corollaries: multiplying `a` by a power `P^(e+1)` of a prime that
is not a factor of `a` multiplies `C_a` by `P^e (P − 1)`. Case II of §4.4 (3) once, then Case I `e` times. -/
theorem C_prime_pow_mul {P a : ℕ} (hP : P.Prime) (h : ¬ P ∣ a) (e : ℕ) :
    C (P ^ (e + 1) * a) = P ^ e * (P - 1) * C a := by
  induction e with
  | zero =>
    rw [zero_add, pow_one, pow_zero, one_mul, C_mul_prime_of_not_dvd' hP h, mul_comm]
  | succ k ih =>
    have hdvd : P ∣ P ^ (k + 1) * a := Dvd.dvd.mul_right (dvd_pow_self P (Nat.succ_ne_zero k)) a
    rw [pow_succ' P (k + 1), mul_assoc, C_mul_of_dvd hdvd, ih]
    ring

/-- **Diary line 1157, as the page scan has it.** "Again if P₁ and P₂ be prime nos.,
C_(P₁^e₁ P₂) = (P₂ − 1)·C_(P₁^e₁) = P₁^(e₁−1) (P₁ − 1)(P₂ − 1)", for two different primes and `e₁ ≥ 1`.

*Faithfulness: FAITHFUL. Case II of §4.4 (3) for `P₂`, which is not a factor of `P₁^e₁`; then the
prime-power formula.* -/
theorem C_prime_pow_mul_prime {P₁ P₂ e₁ : ℕ} (h₁ : P₁.Prime) (h₂ : P₂.Prime) (hne : P₁ ≠ P₂)
    (he₁ : 0 < e₁) : C (P₁ ^ e₁ * P₂) = P₁ ^ (e₁ - 1) * (P₁ - 1) * (P₂ - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he₁.ne'
  have hnd : ¬ P₂ ∣ P₁ ^ (k + 1) := fun hd =>
    hne ((Nat.prime_dvd_prime_iff_eq h₂ h₁).mp (h₂.dvd_of_dvd_pow hd)).symm
  -- "C_(P₁^e₁ P₂) = (P₂ − 1)·C_(P₁^e₁)"
  have hstep : C (P₁ ^ (k + 1) * P₂) = (P₂ - 1) * C (P₁ ^ (k + 1)) := by
    rw [mul_comm (P₁ ^ (k + 1)) P₂, C_mul_prime_of_not_dvd' h₂ hnd, mul_comm]
  -- "= P₁^(e₁−1) (P₁ − 1)(P₂ − 1)"
  rw [Nat.succ_eq_add_one, hstep, C_prime_pow h₁, Nat.add_sub_cancel]
  ring

/-- **Diary line 1158.** "and similarly, C_(P₁^e₁ P₂^e₂) = P₁^(e₁−1) P₂^(e₂−1) (P₁ − 1)(P₂ − 1)", for two
different primes and `e₁, e₂ ≥ 1`.

*Faithfulness: FAITHFUL, DETAIL ADDED. "Similarly" is written out: the prime-power formula for `P₂`, then
`C_prime_pow_mul` for `P₁`.* -/
theorem C_two_prime_powers {P₁ P₂ e₁ e₂ : ℕ} (h₁ : P₁.Prime) (h₂ : P₂.Prime) (hne : P₁ ≠ P₂)
    (he₁ : 0 < e₁) (he₂ : 0 < e₂) :
    C (P₁ ^ e₁ * P₂ ^ e₂) = P₁ ^ (e₁ - 1) * P₂ ^ (e₂ - 1) * (P₁ - 1) * (P₂ - 1) := by
  obtain ⟨k₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he₁.ne'
  obtain ⟨k₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he₂.ne'
  have hnd : ¬ P₁ ∣ P₂ ^ (k₂ + 1) := fun hd =>
    hne ((Nat.prime_dvd_prime_iff_eq h₁ h₂).mp (h₁.dvd_of_dvd_pow hd))
  rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, C_prime_pow_mul h₁ hnd, C_prime_pow h₂]
  simp only [Nat.add_sub_cancel]
  ring

/-- **Diary lines 1160–1163, the general formula.** "More generally, if a = P₁^e₁ P₂^e₂ … Pₙ^eₙ, where
(P₁, P₂, …, Pₙ) are different prime nos., then C_a = P₁^(e₁−1) P₂^(e₂−1) … Pₙ^(eₙ−1) (P₁−1)(P₂−1)…(Pₙ−1)."
This is **Euler's formula for the totient** (Euler 1763).

The different primes are a finite set `s`; `e p ≥ 1` is the exponent of `p`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's "more generally" is an induction on the number of primes,
one prime power at a time by `C_prime_pow_mul`, exactly as in the two-prime case.* -/
theorem C_prod_prime_powers (s : Finset ℕ) (e : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime)
    (he : ∀ p ∈ s, 0 < e p) :
    C (∏ p ∈ s, p ^ e p) = ∏ p ∈ s, p ^ (e p - 1) * (p - 1) := by
  induction s using Finset.induction_on with
  | empty => simpa using C_one
  | insert q s hq ih =>
    have hqprime : q.Prime := hs q (Finset.mem_insert_self q s)
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have he' : ∀ p ∈ s, 0 < e p := fun p hp => he p (Finset.mem_insert_of_mem hp)
    -- the new prime q is not a factor of the product over the other primes
    have hnd : ¬ q ∣ ∏ p ∈ s, p ^ e p := by
      intro hd
      obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hqprime.prime _).mp hd
      have hqp' : q = p := (Nat.prime_dvd_prime_iff_eq hqprime (hs' p hp)).mp (hqprime.dvd_of_dvd_pow hqp)
      exact hq (hqp' ▸ hp)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (he q (Finset.mem_insert_self q s)).ne'
    rw [Finset.prod_insert hq, Finset.prod_insert hq, hk, Nat.succ_eq_add_one,
      C_prime_pow_mul hqprime hnd, ih hs' he', Nat.add_sub_cancel]

/-- **Diary lines 1164–1166.** "= P₁^e₁ P₂^e₂ … Pₙ^eₙ ((P₁−1)/P₁)((P₂−1)/P₂)…((Pₙ−1)/Pₙ) = a (1 − 1/P₁)(1 −
1/P₂) … (1 − 1/Pₙ). This is the formula for C_a when the prime factors of a are known." **Euler's product
formula**, as an equation between rational numbers.

*Faithfulness: FAITHFUL. The diary's rewriting of each factor `P^(e−1) (P − 1)` as `P^e (1 − 1/P)`.* -/
theorem C_prod_prime_powers_rat (s : Finset ℕ) (e : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime)
    (he : ∀ p ∈ s, 0 < e p) :
    (C (∏ p ∈ s, p ^ e p) : ℚ) = (∏ p ∈ s, (p : ℚ) ^ e p) * ∏ p ∈ s, (1 - 1 / (p : ℚ)) := by
  rw [C_prod_prime_powers s e hs he, ← Finset.prod_mul_distrib, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro p hp
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hs p hp).ne_zero
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (he p hp).ne'
  rw [hk, Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (hs p hp).one_lt.le, Nat.cast_one, pow_succ]
  field_simp

/-- **Diary line 1165, the formula in terms of `a` itself:** `C_a = a (1 − 1/P₁)(1 − 1/P₂) … (1 − 1/Pₙ)`,
the product over the prime factors of `a`. The step from the previous form is the factorization of `a` into
prime powers, which the diary takes as known (taken from the library here).

*Faithfulness: FAITHFUL. The previous result, applied to the prime factorization of `a`.* -/
theorem C_eq_mul_prod_primeFactors {a : ℕ} (ha : a ≠ 0) :
    (C a : ℚ) = a * ∏ p ∈ a.primeFactors, (1 - 1 / (p : ℚ)) := by
  have hfact : ∏ p ∈ a.primeFactors, p ^ a.factorization p = a :=
    (Nat.prod_primeFactors_pow_factorization ha).symm
  have h := C_prod_prime_powers_rat a.primeFactors a.factorization
    (fun p hp => (Nat.mem_primeFactors.mp hp).1)
    (fun p hp => Nat.Prime.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).1 ha
      (Nat.mem_primeFactors.mp hp).2.1)
  have hcast : (∏ p ∈ a.primeFactors, (p : ℚ) ^ a.factorization p) = (a : ℚ) := by
    have := congrArg (fun n : ℕ => (n : ℚ)) hfact
    push_cast at this
    exact this
  rw [hfact, hcast] at h
  exact h

/-! ## §4.4 (second section of that number): relative and percentage coprime tendency (page 34) -/

/-- **Diary line 1172.** "The ratio C_a/a is known as the relative coprime Tendency of a or R.P.T of a or
coprime ratio (C.R.) of a." A rational number. -/
def CR (a : ℕ) : ℚ := (C a : ℚ) / a

/-- **Diary lines 1173–1174.** "Percentage Coprime Tendency (P.P.T) of a = (C_a/a) × 100". -/
def PPT (a : ℕ) : ℚ := CR a * 100

/-- The coprime ratio is the product of `1 − 1/P` over the prime factors `P` of `a`. -/
theorem CR_eq_prod_primeFactors {a : ℕ} (ha : a ≠ 0) :
    CR a = ∏ p ∈ a.primeFactors, (1 - 1 / (p : ℚ)) := by
  have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  rw [CR, C_eq_mul_prod_primeFactors ha]
  field_simp

/-- **Diary line 1176.** "As can be seen from the formula, R.P.T or P.P.T of a depends only on the Prime
factors of a and not on their exponents in a. Hence two nos. having their prime factors equal but differing
in their powers have equal R.P.T and P.P.T."

*Faithfulness: FAITHFUL. Read off from the product formula, as in the diary.* -/
theorem CR_eq_of_same_prime_factors {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a.primeFactors = b.primeFactors) : CR a = CR b := by
  rw [CR_eq_prod_primeFactors ha, CR_eq_prod_primeFactors hb, h]

/-- The same for the percentage. -/
theorem PPT_eq_of_same_prime_factors {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a.primeFactors = b.primeFactors) : PPT a = PPT b := by
  rw [PPT, PPT, CR_eq_of_same_prime_factors ha hb h]

/-- **Diary line 1176, the example.** "6 and 12 and 18 have equal R.P.T = 0.33 and P.P.T = 33.33%." The
exact values are `1/3` and `100/3`; the diary's decimals are these, rounded down.

*Faithfulness: FAITHFUL. A computation: `C_6 = 2`, `C_12 = 4`, `C_18 = 6`.* -/
theorem CR_six_twelve_eighteen : CR 6 = 1 / 3 ∧ CR 12 = 1 / 3 ∧ CR 18 = 1 / 3 := by
  have h6 : C 6 = 2 := by decide
  have h12 : C 12 = 4 := by decide
  have h18 : C 18 = 6 := by decide
  simp only [CR, h6, h12, h18]
  norm_num

theorem PPT_six_twelve_eighteen : PPT 6 = 100 / 3 ∧ PPT 12 = 100 / 3 ∧ PPT 18 = 100 / 3 := by
  obtain ⟨h6, h12, h18⟩ := CR_six_twelve_eighteen
  simp only [PPT, h6, h12, h18]
  norm_num

end Rediscovery.V1.Ch4
