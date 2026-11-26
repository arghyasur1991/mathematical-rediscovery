import Rediscovery.Volume1.Ch4_Sec3_4_CoprimeTendency

/-!
# Volume 1, Chapter 4, §4.5–4.7: the theorem `C_ab = k·C_a·C_b / C_k`; partial, common and factor tendencies

Diary: `diary/volume_1/math_research_diary.md` lines 1182–1251 (pages 35–37), written early 2005. Pages 35–37
were checked against the scans.

Diary notation used in this file:

| Diary | Meaning | Lean |
|---|---|---|
| `C_a` | coprime tendency of `a` (Euler's totient) | `C a` |
| `C.R.[a]`, R.P.T. | coprime ratio `C_a / a` | `CR a` |
| `HCF(a, b)`, `k` | highest common factor | `Nat.gcd a b` |
| `ᵦC_a` (§4.6; `b` written low on the page) | partial coprime tendency: the numbers `≤ b` coprime to `a` | `partialC b a` |
| `C_(a,b)` | common coprime tendency: the numbers up to `a` coprime to both `a` and `b` | `commonC a b` |
| `ᵇC_a` (§4.7; `b` written high on the page) | factor tendency: the numbers `≤ a` whose HCF with `a` is `b` | `factorTendency b a` |
| `F₁, …, Fₙ` | the factors of `a` | `a.divisors` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |

Section numbers. On the page its heading number is partly hidden by a pen and ends in 6: it is §4.6, and it is
called §4.6 here. §4.4 and §4.7 are each used twice in the diary itself; the diary's numbers are kept.

Equations with the diary's fractions are stated in the rational numbers `ℚ`; each also has a form in whole
numbers without division.

Each result names the diary lines it follows and says how faithful the Lean proof is.
-/

namespace Rediscovery.V1.Ch4

/-- `C_a` is not 0 for `a ≥ 1`: the number 1 is always counted. Needed to divide by `C_k`. -/
theorem C_pos {a : ℕ} (ha : 0 < a) : 0 < C a := by
  rw [C_eq_card_Icc]
  exact Finset.card_pos.mpr
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ha⟩, one_coprime a⟩⟩

/-! ## §4.5 The theorem (page 35) -/

/-- **Diary lines 1182–1194, §4.5 Theorem.** "C_ab = k·C_a·C_b / C_k, where k = HCF(a, b)." In the library
this is `Nat.totient_gcd_mul_totient_mul`; it is a standard identity for Euler's totient.

The diary's proof, from the product formula of §4.4: the product of `1 − 1/P` over the primes of `k`, which
is `C_k / k`, "is a part of both C_a and C_b and also C_ab". Write `C_a = a (C_k/k) q₁` and
`C_b = b (C_k/k) q₂`, where `q₁`, `q₂` are the products over the remaining primes of `a` and of `b`. Then
`C_ab = ab (C_k/k) q₁ q₂ = ab (C_k/k)² q₁ q₂ / (C_k/k) = k C_a C_b / C_k`.

What the diary leaves unsaid is why `C_ab` is `ab (C_k/k) q₁ q₂`: the primes of `ab` are those of `a`
together with those of `b`, and the primes of `k` are exactly the ones counted twice. Both facts are taken
from the library.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's `q₁`, `q₂` and its three equations, in the same order; the
bookkeeping of which primes belong to `a`, `b`, `k` and `ab` is made explicit.* -/
theorem theorem_4_5_rat {a b k : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hk : Nat.gcd a b = k) :
    (C (a * b) : ℚ) = (k : ℚ) * C a * C b / C k := by
  have hk0 : k ≠ 0 := hk ▸ Nat.gcd_ne_zero_left ha
  have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  have hCk0 : (C k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (C_pos (Nat.pos_of_ne_zero hk0)).ne'
  -- the primes of k are the common primes of a and b
  have hkpf : k.primeFactors = a.primeFactors ∩ b.primeFactors := hk ▸ Nat.primeFactors_gcd ha hb
  have hka : k.primeFactors ⊆ a.primeFactors := hkpf ▸ Finset.inter_subset_left
  have hkb : k.primeFactors ⊆ b.primeFactors := hkpf ▸ Finset.inter_subset_right
  -- "C_k / k = (1 − 1/P₁)(1 − 1/P₂)…(1 − 1/P_r)"
  have hCk : (C k : ℚ) / k = ∏ p ∈ k.primeFactors, (1 - 1 / (p : ℚ)) := CR_eq_prod_primeFactors hk0
  -- "Let C_a = a (C_k/k) q₁, and C_b = b (C_k/k) q₂"
  obtain ⟨q₁, hq₁⟩ : ∃ q₁ : ℚ, q₁ = ∏ p ∈ a.primeFactors \ k.primeFactors, (1 - 1 / (p : ℚ)) := ⟨_, rfl⟩
  obtain ⟨q₂, hq₂⟩ : ∃ q₂ : ℚ, q₂ = ∏ p ∈ b.primeFactors \ k.primeFactors, (1 - 1 / (p : ℚ)) := ⟨_, rfl⟩
  have hCa : (C a : ℚ) = a * ((C k : ℚ) / k) * q₁ := by
    rw [C_eq_mul_prod_primeFactors ha, hCk, hq₁, mul_assoc,
      mul_comm (∏ p ∈ k.primeFactors, (1 - 1 / (p : ℚ))), Finset.prod_sdiff hka]
  have hCb : (C b : ℚ) = b * ((C k : ℚ) / k) * q₂ := by
    rw [C_eq_mul_prod_primeFactors hb, hCk, hq₂, mul_assoc,
      mul_comm (∏ p ∈ k.primeFactors, (1 - 1 / (p : ℚ))), Finset.prod_sdiff hkb]
  -- "C_ab = ab (1 − 1/P₁)…(1 − 1/Pₙ), which comprises C_k/k …": C_ab = ab (C_k/k) q₁ q₂
  have hCab : (C (a * b) : ℚ) = a * b * ((C k : ℚ) / k) * q₁ * q₂ := by
    -- the primes of ab: those of a, and those of b that are not primes of k
    have hunion : (a * b).primeFactors = a.primeFactors ∪ (b.primeFactors \ k.primeFactors) := by
      rw [Nat.primeFactors_mul ha hb, hkpf]
      ext p
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hdisj : Disjoint a.primeFactors (b.primeFactors \ k.primeFactors) := by
      rw [hkpf, Finset.disjoint_left]
      intro p hpa hp
      rw [Finset.mem_sdiff, Finset.mem_inter] at hp
      exact hp.2 ⟨hpa, hp.1⟩
    rw [C_eq_mul_prod_primeFactors (mul_ne_zero ha hb), hunion, Finset.prod_union hdisj,
      ← Finset.prod_sdiff hka, hCk, ← hq₁, ← hq₂, Nat.cast_mul]
    ring
  -- "= ab (C_k/k)² q₁ q₂ / (C_k/k) = k C_a C_b / C_k"
  rw [hCab, hCa, hCb]
  field_simp

/-- **§4.5 Theorem in whole numbers:** `C_k · C_ab = k · C_a · C_b`, with `k = HCF(a, b)`. No division, and
true for all `a`, `b` including 0.

*Faithfulness: FAITHFUL, DETAIL ADDED. The previous result, cleared of the fraction.* -/
theorem theorem_4_5 (a b : ℕ) : C (Nat.gcd a b) * C (a * b) = Nat.gcd a b * C a * C b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [C_zero]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [C_zero]
  have hCk0 : (C (Nat.gcd a b) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (C_pos (Nat.gcd_pos_of_pos_left b ha)).ne'
  have h : (C (Nat.gcd a b) : ℚ) * C (a * b) = Nat.gcd a b * C a * C b := by
    rw [theorem_4_5_rat ha.ne' hb.ne' rfl]
    field_simp
  exact_mod_cast h

/-- **Diary lines 1196–1197, special case (1).** "If a → b ∈ Prime, then C_ab = 1·C_a·C_b / C_1 = C_a C_b."
The totient is multiplicative (Euler). It uses `C_1 = 1`.

*Faithfulness: FAITHFUL. The theorem with `k = 1`.* -/
theorem C_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) : C (a * b) = C a * C b := by
  have h45 := theorem_4_5 a b
  rw [Nat.Coprime.gcd_eq_one h, C_one, one_mul, one_mul] at h45
  exact h45

/-- **Diary line 1198, special case (2).** "If a = F(b), k = a ∴ C_ab = a·C_a·C_b / C_a = a·C_b."

*Faithfulness: FAITHFUL. The theorem with `k = a`, and `C_a` cancelled.* -/
theorem C_mul_of_factor {a b : ℕ} (h : a ∣ b) : C (a * b) = a * C b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [C_zero]
  have h45 := theorem_4_5 a b
  -- "k = a"
  rw [Nat.gcd_eq_left h] at h45
  -- cancel C_a
  have hcancel : C a * C (a * b) = C a * (a * C b) := by
    rw [h45]
    ring
  exact Nat.eq_of_mul_eq_mul_left (C_pos ha) hcancel

/-- **Diary lines 1200–1202, special case (3), three numbers.** "If a, b and c are coprime to each of the
other then ab → c ∈ Prime. ∴ C_abc = C_ab·C_c = C_a·C_b·C_c."

*Faithfulness: FAITHFUL. The diary's two steps; that `ab` is coprime to `c` is taken from the library, as
the diary takes it for granted.* -/
theorem C_mul_three {a b c : ℕ} (hab : Nat.Coprime a b) (hac : Nat.Coprime a c)
    (hbc : Nat.Coprime b c) : C (a * b * c) = C a * C b * C c := by
  -- "ab → c ∈ Prime"
  have habc : Nat.Coprime (a * b) c := Nat.Coprime.mul_left hac hbc
  -- "C_abc = C_ab · C_c = C_a · C_b · C_c"
  rw [C_mul_of_coprime habc, C_mul_of_coprime hab]

/-- **Diary line 1203, special case (3), any number of factors.** "Similarly, if n₁, n₂, …, n_m are coprime
to each of the other then C_(n₁n₂…n_m) = C_(n₁)·C_(n₂)…C_(n_m)."

*Faithfulness: FAITHFUL, DETAIL ADDED. "Similarly" is an induction on the number of factors, each step being
special case (1).* -/
theorem C_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι) (n : ι → ℕ)
    (h : (s : Set ι).Pairwise fun i j => Nat.Coprime (n i) (n j)) :
    C (∏ i ∈ s, n i) = ∏ i ∈ s, C (n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using C_one
  | insert i s hi ih =>
    -- the new factor is coprime to the product of the others
    have hcop : Nat.Coprime (n i) (∏ j ∈ s, n j) := by
      rw [Nat.coprime_prod_right_iff]
      intro j hj
      exact h (Finset.mem_coe.mpr (Finset.mem_insert_self i s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) (by rintro rfl; exact hi hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, C_mul_of_coprime hcop,
      ih (h.mono (Finset.coe_subset.mpr (Finset.subset_insert i s)))]

/-! ## §4.6 Partial coprime tendency (page 36) -/

/-- **Diary line 1208, the partial coprime tendency `ᵦC_a`.** "For b ≤ a, number of coprime nos. of a less
than or equal to b is termed as partial Coprime tendency of a and is denoted as ᵦC_a." The definition makes
sense for every `b`, and is used with `b > a` in §4.8. In sieve theory this count is Legendre's `Φ`. -/
def partialC (b a : ℕ) : ℕ := ((Finset.Icc 1 b).filter fun n => Nat.Coprime n a).card

/-- With `b = a` the partial coprime tendency is the coprime tendency. -/
theorem partialC_self (a : ℕ) : partialC a a = C a := (C_eq_card_Icc a).symm

/-- **Diary lines 1209–1212, the estimate.** "The proposition states that ᵦC_a ∝ b (almost) ∴ ᵦC_a / b ≈
C_a / a … ⇒ ᵦC_a = b (C_a / a) = b·C.R.[a]." The right-hand side as a rational number. The diary's "=" here
is "≈": it is an estimate, in general not a whole number. -/
def partialEstimate (b a : ℕ) : ℚ := b * CR a

/-- Over whole periods the estimate is exact: among the numbers `1, …, q·a` exactly `q·C_a` are coprime to
`a`. This is the count of §4.4 (3) (`card_coprime_below_mul`), moved from `0, …, qa − 1` to `1, …, qa`. -/
theorem partialC_mul (q a : ℕ) : partialC (q * a) a = q * C a := by
  rw [← card_coprime_below_mul q a]
  -- "coprime to a" repeats with period q·a (corollary of §4.2 (1))
  have hper : Function.Periodic (fun n => Nat.Coprime n a) (q * a) := fun n =>
    propext (Nat.coprime_add_mul_right_left n a q)
  have h1 := Nat.filter_Ico_card_eq_of_periodic 1 (q * a) (fun n => Nat.Coprime n a) hper
  rw [Nat.count_eq_card_filter_range] at h1
  have hIcc : Finset.Icc 1 (q * a) = Finset.Ico 1 (1 + q * a) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  unfold partialC
  rw [hIcc, h1]

/-- **Diary lines 1214–1215, the part that is true.** "If a = F(b·C_a) … i.e., when b = a / HCF(a, C_a), [the
estimate] is a whole no. and is equal to C_a / HCF(a, C_a)." For this `b` the estimate `b·C_a/a` is the whole
number `C_a / HCF(a, C_a)`. This is arithmetic only; it says nothing yet about the true count `ᵦC_a`.

*Faithfulness: FAITHFUL. Direct computation.* -/
theorem partialEstimate_whole {a : ℕ} (ha : a ≠ 0) :
    partialEstimate (a / Nat.gcd a (C a)) a = ((C a / Nat.gcd a (C a) : ℕ) : ℚ) := by
  have hga : Nat.gcd a (C a) ∣ a := Nat.gcd_dvd_left a (C a)
  have hgC : Nat.gcd a (C a) ∣ C a := Nat.gcd_dvd_right a (C a)
  have hgQ : (Nat.gcd a (C a) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.gcd_ne_zero_left ha)
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  rw [partialEstimate, CR, Nat.cast_div hga hgQ, Nat.cast_div hgC hgQ]
  field_simp

/-- **Diary lines 1214–1215: the claim is false as stated.** The diary concludes that at
`b = a / HCF(a, C_a)` the true count `ᵦC_a` *is* the whole number `C_a / HCF(a, C_a)` ("completely
proportional"). The step from "the estimate is a whole number" to "the estimate is exact" does not follow.

Counterexample, the smallest: `a = 1155 = 3·5·7·11`. `C_a = 480`, `HCF(1155, 480) = 15`, `b = 77`, and the
estimate is `480/15 = 32`; but 33 of the numbers `1, …, 77` are coprime to 1155. (The claim is true for every
`a < 1155`: checked by computer, not in Lean.) -/
theorem partialC_whole_estimate_not_exact :
    C 1155 = 480 ∧ Nat.gcd 1155 480 = 15 ∧ 1155 / 15 = 77 ∧ 480 / 15 = 32 ∧ partialC 77 1155 = 33 := by
  have hC : C 1155 = 480 := by
    have h1155 : (1155 : ℕ) = 3 * (5 * (7 * 11)) := by norm_num
    rw [h1155, C_mul_of_coprime (by decide), C_mul_of_coprime (by decide),
      C_mul_of_coprime (by decide), C_prime (by norm_num), C_prime (by norm_num),
      C_prime (by norm_num), C_prime (by norm_num)]
  exact ⟨hC, by decide, by decide, by decide, by decide⟩

/-- **Diary lines 1216–1217: the claim of equal blocks is false as stated.** "Hence in the range
q·a/HCF(a, C_a) and a(q+1)/HCF(a, C_a) (q ∈ W) ᵦC_a is equal and uniform for every q."

Counterexample, the smallest: `a = 609 = 3·7·29`, `C_a = 336`, `HCF = 21`, block length `29`, 16 expected in
each block. The first block `1, …, 29` has 16, but the first two blocks `1, …, 58` have 31, not 32. -/
theorem partialC_blocks_not_uniform :
    C 609 = 336 ∧ Nat.gcd 609 336 = 21 ∧ 609 / 21 = 29 ∧ 336 / 21 = 16 ∧
      partialC 29 609 = 16 ∧ partialC 58 609 = 31 := by
  have hC : C 609 = 336 := by
    have h609 : (609 : ℕ) = 3 * (7 * 29) := by norm_num
    rw [h609, C_mul_of_coprime (by decide), C_mul_of_coprime (by decide), C_prime (by norm_num),
      C_prime (by norm_num), C_prime (by norm_num)]
  exact ⟨hC, by decide, by decide, by decide, by decide, by decide⟩

/-- A number is coprime to `a` exactly when it is coprime to the product of the different primes of `a`.
(The fact behind the diary's remark in §4.4 that the coprime ratio "depends only on the prime factors".) -/
theorem coprime_iff_coprime_prod_primeFactors {a : ℕ} (ha : a ≠ 0) (n : ℕ) :
    Nat.Coprime n a ↔ Nat.Coprime n (∏ p ∈ a.primeFactors, p) := by
  constructor
  · intro h
    exact Nat.Coprime.coprime_dvd_right (Nat.prod_primeFactors_dvd a) h
  · intro h
    by_contra hnot
    obtain ⟨p, hp, hpn, hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hps : p ∣ ∏ p ∈ a.primeFactors, p :=
      Finset.dvd_prod_of_mem (fun p => p) (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha⟩)
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpn, hps⟩ h

/-- **Diary lines 1214–1217, corrected.** `ᵦC_a = b·C_a / a` exactly whenever `b` is a multiple of the product
of the different primes of `a`. So the blocks on which the partial coprime tendency is "equal and uniform"
have that product as their length, not `a / HCF(a, C_a)`.

The proof uses the diary's own results: coprime to `a` is the same as coprime to the product `s` of its
primes; over `q` whole periods of `s` the count is `q·C_s` (§4.4 (3)); and `C_s / s = C_a / a` (§4.4, the
coprime ratio depends only on the primes).

*Faithfulness: CORRECTED. The diary's condition `b = a / HCF(a, C_a)` (and its multiples) is replaced by
"`b` is a multiple of the product of the primes of `a`"; counterexamples to the diary's condition are
`partialC_whole_estimate_not_exact` and `partialC_blocks_not_uniform`.* -/
theorem partialC_exact_of_prod_primes_dvd {a b : ℕ} (ha : a ≠ 0)
    (h : (∏ p ∈ a.primeFactors, p) ∣ b) : (partialC b a : ℚ) = partialEstimate b a := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ∏ p ∈ a.primeFactors, p := ⟨_, rfl⟩
  rw [← hs] at h
  have hs0 : s ≠ 0 := by
    rw [hs]
    exact Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  obtain ⟨q, rfl⟩ := h
  -- coprime to a is the same as coprime to s
  have h1 : partialC (s * q) a = partialC (s * q) s := by
    unfold partialC
    congr 1
    apply Finset.filter_congr
    intro n _
    rw [hs]
    exact coprime_iff_coprime_prod_primeFactors ha n
  -- q whole periods of s
  have h2 : partialC (s * q) s = q * C s := by
    rw [mul_comm]
    exact partialC_mul q s
  -- the coprime ratio depends only on the primes
  have h3 : CR s = CR a := by
    apply CR_eq_of_same_prime_factors hs0 ha
    rw [hs]
    exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors hp
  have hsQ : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs0
  rw [partialEstimate, h1, h2, ← h3, CR]
  push_cast
  field_simp

/-! ## §4.7 Common coprime tendency (pages 36–37) -/

/-- **Diary line 1224, the common coprime tendency `C_(a,b)`.** "If a ≥ b, then no. of coprime nos of both a
and b less than a is called the Common Coprime Tendency of a and b." Counted here over `1, …, a`; for `a > 1`
the number `a` itself is not coprime to `a`, so this is the diary's count. -/
def commonC (a b : ℕ) : ℕ :=
  ((Finset.Icc 1 a).filter fun n => Nat.Coprime n a ∧ Nat.Coprime n b).card

/-- **Diary line 1230.** "Now, when a no. is coprime to both a and b, it is also coprime to ab."

*Faithfulness: STATEMENT ONLY. No proof in the diary; this is the library's `Nat.Coprime.mul_right`.* -/
theorem coprime_mul_of_coprime_both {n a b : ℕ} (ha : Nat.Coprime n a) (hb : Nat.Coprime n b) :
    Nat.Coprime n (a * b) := Nat.Coprime.mul_right ha hb

/-- **Diary lines 1232–1233, first equality.** "∴ C_(a,b) = partial coprime tendency of ab before a."
Exact. The hypothesis `a ≥ b` is not needed.

*Faithfulness: FAITHFUL. Coprime to both `a` and `b` is the same as coprime to `ab`.* -/
theorem commonC_eq_partialC (a b : ℕ) : commonC a b = partialC a (a * b) := by
  unfold commonC partialC
  congr 1
  apply Finset.filter_congr
  intro n _
  exact Nat.coprime_mul_iff_right.symm

/-- **Diary line 1237, the note, as algebra.** The estimate of line 1233, "a·C.R.[ab]", written out with the
theorem of §4.5: "a·C.R.[ab] = a·C_ab/(ab) = k·C_a·C_b / (b·C_k), k = HCF(a, b)". An exact identity between
the two expressions.

*Faithfulness: FAITHFUL. Substitution of §4.5.* -/
theorem common_estimate_formula {a b k : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hk : Nat.gcd a b = k) :
    (a : ℚ) * CR (a * b) = k * C a * C b / (b * C k) := by
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hk0 : k ≠ 0 := hk ▸ Nat.gcd_ne_zero_left ha
  have hCk0 : (C k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (C_pos (Nat.pos_of_ne_zero hk0)).ne'
  rw [CR, theorem_4_5_rat ha hb hk]
  push_cast
  field_simp

/-- **Diary line 1233, second equality: an estimate, not an equation.** "… = a·C.R.[ab]." The last step is
the "almost proportional" rule of §4.6, so it is only approximate. Example: `a = 5`,
`b = 3`. The numbers up to 5 coprime to both are 1, 2, 4, so `C_(5,3) = 3`; the formula gives
`5·C_15/15 = 8/3`. -/
theorem commonC_estimate_not_exact : commonC 5 3 = 3 ∧ (5 : ℚ) * CR (5 * 3) = 8 / 3 := by
  have h15 : C (5 * 3) = 8 := by decide
  refine ⟨by decide, ?_⟩
  rw [CR, h15]
  norm_num

/-! ## §4.7 (second section of that number) Factor tendency (page 37) -/

/-- **Diary lines 1240–1244, the factor tendency.** "Numbers less than a, such that their H.C.F with a = b,
where b = F(a) … no. of such numbers … is known as Factor tendency. Denoted as ᵇC_a." Counted over
`1, …, a`, as the diary does two lines later ("total no. of numbers ≤ a"); the number `a` itself belongs to
the factor `b = a`. -/
def factorTendency (b a : ℕ) : ℕ := ((Finset.Icc 1 a).filter fun n => Nat.gcd n a = b).card

/-- **Diary lines 1241–1246.** "If n is such a no. then HCF(n, a) = b. ∴ HCF(n/b, a/b) = 1. Hence, no. of
such numbers = C_(a/b) … ∴ ᵇC_a = C_(a/b)." In the library: `Nat.totient_div_of_dvd`.

The diary's step `HCF(n/b, a/b) = 1` is §4.2 (2). The numbers `n` with `HCF(n, a) = b` correspond to the
numbers `m = n/b` up to `a/b` coprime to `a/b`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary shows that `n ↦ n/b` lands in the coprime set of `a/b`;
that every `m` coprime to `a/b` comes from exactly one such `n = b·m` is implicit there and explicit
here.* -/
theorem factorTendency_eq {a b : ℕ} (ha : 0 < a) (hb : b ∣ a) : factorTendency b a = C (a / b) := by
  have hb0 : 0 < b := Nat.pos_of_dvd_of_pos hb ha
  rw [C_eq_card_Icc]
  unfold factorTendency
  apply Finset.card_nbij' (fun n => n / b) (fun m => b * m)
  · -- n ↦ n/b
    intro n hn
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    obtain ⟨⟨h1, h2⟩, hg⟩ := hn
    have hbn : b ∣ n := hg ▸ Nat.gcd_dvd_left n a
    refine ⟨⟨Nat.div_pos (Nat.le_of_dvd h1 hbn) hb0, Nat.div_le_div_right h2⟩, ?_⟩
    -- "HCF(n, a) = b ∴ HCF(n/b, a/b) = 1", which is §4.2 (2)
    exact coprime_div_hcf hg hb0
  · -- m ↦ b·m
    intro m hm
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    obtain ⟨⟨h1, h2⟩, hc⟩ := hm
    refine ⟨⟨Nat.mul_pos hb0 h1, ?_⟩, ?_⟩
    · calc b * m ≤ b * (a / b) := Nat.mul_le_mul_left b h2
        _ = a := Nat.mul_div_cancel' hb
    · -- HCF(b·m, a) = HCF(b·m, b·(a/b)) = b·HCF(m, a/b) = b
      have hgcd : Nat.gcd (b * m) (b * (a / b)) = b * Nat.gcd m (a / b) := Nat.gcd_mul_left b m (a / b)
      rw [Nat.mul_div_cancel' hb, Nat.Coprime.gcd_eq_one hc, mul_one] at hgcd
      exact hgcd
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_filter] at hn
    exact Nat.mul_div_cancel' (hn.2 ▸ Nat.gcd_dvd_left n a)
  · intro m _
    exact Nat.mul_div_cancel_left m hb0

/-- **Diary lines 1247–1251.** "Since a/b = F(a), we can write them as F_k. Let total no. of factors of a be
n. C_(F₁) + C_(F₂) + … + C_(Fₙ) = Total no. of numbers ≤ a = a. Hence Sum of coprime tendencies of all the
factors of a is equal to a. This is a very important result."

This is **Gauss's identity `∑_{d ∣ a} φ(d) = a`** (Gauss, *Disquisitiones Arithmeticae*, 1801, art. 39). The
diary's proof is the classical one: sort the numbers `1, …, a` by their HCF with `a`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's argument; "each number up to `a` has its HCF with `a` equal
to exactly one factor of `a`" is implicit there and explicit here.* -/
theorem sum_C_factors (a : ℕ) : ∑ d ∈ a.divisors, C d = a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  -- every number 1, …, a has its HCF with a equal to exactly one factor b of a
  have hfib : (Finset.Icc 1 a).card
      = ∑ b ∈ a.divisors, ((Finset.Icc 1 a).filter fun n => Nat.gcd n a = b).card :=
    Finset.card_eq_sum_card_fiberwise fun n _ =>
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n a, ha.ne'⟩
  -- the numbers with HCF b number C_(a/b)
  have hstep : ∑ b ∈ a.divisors, ((Finset.Icc 1 a).filter fun n => Nat.gcd n a = b).card
      = ∑ b ∈ a.divisors, C (a / b) :=
    Finset.sum_congr rfl fun b hb => factorTendency_eq ha (Nat.dvd_of_mem_divisors hb)
  -- "since a/b = F(a), we can write them as F_k": a/b runs over the factors of a as b does
  have hreindex : ∑ b ∈ a.divisors, C (a / b) = ∑ d ∈ a.divisors, C d := Nat.sum_div_divisors a C
  -- "= total no. of numbers ≤ a = a"
  have hcard : (Finset.Icc 1 a).card = a := by simp
  rw [← hreindex, ← hstep, ← hfib, hcard]

end Rediscovery.V1.Ch4
