import Mathlib
import Rediscovery.Volume1.Defs
import Rediscovery.Volume3.L2885_QuotientProgression

/-!
# Volume 3, lines 3435–3535 and 3566–3599: quotients and remainders of `m^(Pᵃ·n)` by `P^(a+1)`; the n-function of a prime power

Notebook: `diary/volume_3/advanced_mathematics.md`.

1. Lines 3435–3462, "Theorem": `(m^(Pᵃ(P−1)) − 1)/P^(a+1)` leaves the same remainder on division by `P` for every
   `a`. In modern words: the Fermat quotient of `m` can be read off at every level `P^(a+1)`.
2. Lines 3476–3492, "To prove if `S = ^{Pᵃ}C_r·P^r` then if `r > 1`, `P > 2`, then `ˢE_P > a + 1`": the lemma
   that the theorem's "`+ P(…)`" needs. It is where `P > 2` enters; the theorem is false for `P = 2`.
3. Lines 3464–3472, 3499–3535, "Note": the same for `mⁿ` in place of `m^(P−1)`, with remainders `r₁`, `r₂`. Three
   congruences (1), (2), (3) and the conclusion that the remainders of `m^(Pᵃn)` by `P^(a+1)`, for different
   `a > 0`, differ by a multiple of `P²`.
4. Lines 3566–3574, Note 2: the theorem for a composite modulus `a` (true for odd `a`; false for even `a`).
5. Lines 3584–3599, "Theorem: If `ᵐN_p = n`, then `ᵐN_{pᵃ} = p^(a−1)·n`, if `p² ≠ F(mⁿ − 1)`" (true for odd `p`;
   false for `p = 2`).

Everything in items 1–3 is correct on the page for an odd prime `P`. The derivations are followed line by
line; what is added each time is the remainder term of a binomial expansion, which the notebook writes as
"`+ …`" or drops.

| Notebook | Meaning | Lean |
|---|---|---|
| `△_P(x) = △_P(y)`, `x ≡ y (mod P)` | the same remainder on division by `P` | `x ≡ y [ZMOD P]` |
| `(X − r)/M = q` | `X = r + M·q` | written as that equation |
| `ⁿC_r` | binomial coefficient | `n.choose r` |
| `ˢE_P` | the exponent of `P` in `S` | (`P ^ e ∣ S`) |
| `ᵐN_a` | n-function: least `n > 0` with `mⁿ` leaving 1 on division by `a` (Volume 1) | `Rediscovery.V1.nFn m a` |
| `C_a` | coprime tendency of `a` (Volume 1, Ch. 4): Euler's totient | `Nat.totient a` |
-/

namespace Rediscovery.V3.PrimePowerQuotient3045

open Rediscovery.V1 Rediscovery.V3.QuotientAP2885

/-! ## The lemma on `^{Pᵃ}C_r·P^r` (lines 3476–3492; `page78.jpg`, left) -/

theorem two_mul_add_one_le_three_pow (v : ℕ) : 2 * v + 1 ≤ 3 ^ v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ]
    omega

/-- **Notebook lines 3476–3492.** "To prove if `S = ^{Pᵃ}C_r·P^r` then if `r > 1`, `P > 2`, then
`ˢE_P > a + 1`. Proof: Let `ˢE_P = E`. We've `ˢE_P = ^{(^{Pᵃ}C_r)}E_P + r = k + r` (say). Now when `r = 1`,
`k = a` ∴ `E = a + 1`. If `r > 1`, but `r < P`, `k = a` ∴ `E = k + r > a + 1`. When `r = P`, `k = a − 1`,
`E = a − 1 + P > a + 1` (∵ `P > 2`). In a similar way till `r < P²`, `k = a − 1`. When `P² ≤ r < P³`,
`E = a − 2 + r > a + 1` (and so on). Thus we see, rate of increase of `r` is much more than the rate of
decrease in `k`. Also when `r = Pᵃ`, `k = 0` ⇒ `E = 0 + Pᵃ > a + 1` (∵ `P > 2`) ∴ If `r > 1`, `P > 2`,
`E > a + 1`."

The values of `k` are those of Kummer's theorem, which Volume 2 proves (lines 3268–3508): the exponent of `P`
in `^{Pᵃ}C_r` is `a` less the exponent of `P` in `r`. That is taken here from the library; the rest is the
notebook's comparison `r − (exponent of P in r) ≥ 2`.

*Faithfulness: FAITHFUL, DETAIL ADDED ("and so on" and "rate of increase" are made the inequality
`v + 2 ≤ P^v ≤ r` for `v ≥ 1`).* -/
theorem S_r {P : ℕ} (hP : P.Prime) (hP2 : 2 < P) (a : ℕ) {r : ℕ} (hr : 1 < r) :
    P ^ (a + 2) ∣ (P ^ a).choose r * P ^ r := by
  rcases Nat.lt_or_ge (P ^ a) r with hlt | hle
  · rw [Nat.choose_eq_zero_of_lt hlt, zero_mul]
    exact dvd_zero _
  · -- k = a − v, where P^v is the power of P in r
    have hk := hP.emultiplicity_choose_prime_pow hle (by omega : r ≠ 0)
    have hdvd : P ^ (a - multiplicity P r) ∣ (P ^ a).choose r :=
      pow_dvd_of_le_emultiplicity (le_of_eq hk.symm)
    have hv : P ^ multiplicity P r ∣ r := pow_multiplicity_dvd P r
    have hvr : P ^ multiplicity P r ≤ r := Nat.le_of_dvd (by omega) hv
    -- the power of P in r is at most a
    have hva : multiplicity P r ≤ a := (Nat.pow_le_pow_iff_right hP.one_lt).mp (hvr.trans hle)
    -- "rate of increase of r is much more than the rate of decrease in k"
    have hgrow : multiplicity P r + 2 ≤ r := by
      rcases Nat.eq_zero_or_pos (multiplicity P r) with h0 | hpos
      · omega
      · have h3 : 3 ^ multiplicity P r ≤ P ^ multiplicity P r := Nat.pow_le_pow_left (by omega) _
        have h4 := two_mul_add_one_le_three_pow (multiplicity P r)
        omega
    -- E = k + r ≥ a + 2
    have h5 : P ^ (a + 2) ∣ P ^ (a - multiplicity P r) * P ^ r := by
      rw [← pow_add]
      exact pow_dvd_pow P (by omega)
    exact h5.trans (Nat.mul_dvd_mul_right hdvd _)

/-! ## Two expansions -/

/-- The binomial expansion to the first order, with the rest collected: `(u + w)^(k+1) = u^(k+1) +
(k+1)·uᵏ·w + w²·s`. The notebook uses it at line 3512 (for the power `P − 1`) and on `page78.jpg`. -/
theorem first_order (u w : ℤ) (k : ℕ) :
    ∃ s : ℤ, (u + w) ^ (k + 1) = u ^ (k + 1) + (k + 1) * u ^ k * w + w ^ 2 * s := by
  induction k with
  | zero => exact ⟨0, by ring⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨(k + 1) * u ^ k + s * (u + w), ?_⟩
    rw [pow_succ, hs]
    push_cast
    ring

/-- The same with `u = 1`, for any exponent: `(1 + w)ᵏ = 1 + k·w + w²·s`. -/
theorem first_order_one (w : ℤ) (k : ℕ) : ∃ s : ℤ, (1 + w) ^ k = 1 + k * w + w ^ 2 * s := by
  rcases k with _ | k
  · exact ⟨0, by simp⟩
  · obtain ⟨s, hs⟩ := first_order 1 w k
    exact ⟨s, by rw [hs]; push_cast; ring⟩

/-- **Notebook lines 3453–3454 and 3467–3468.** "`(1 + Pq)^(Pᵃ) − 1 = Pᵃ·Pq + ^{Pᵃ}C₂ (Pq)² + …`", and in the
Note "`(r₁ + Pq₁)^(Pᵃ) = r₁^(Pᵃ) + P^(a+1) q₁ r₁^(Pᵃ−1) [+ …]`": the binomial expansion of a `Pᵃ`-th power, in
which every term after the second is a multiple of `P^(a+2)`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook writes "`+ …`" and, in the theorem, "`+ P(…)`"; that the
dots are a multiple of `P^(a+2)` is the lemma `S_r`, which the notebook proves for this purpose.* -/
theorem pow_prime_pow_expand {P : ℕ} (hP : P.Prime) (hP2 : 2 < P) (a : ℕ) (u v : ℤ) :
    ∃ t : ℤ, (u + P * v) ^ (P ^ a) =
      u ^ (P ^ a) + (P : ℤ) ^ (a + 1) * u ^ (P ^ a - 1) * v + (P : ℤ) ^ (a + 2) * t := by
  obtain ⟨M, hM⟩ : ∃ M, P ^ a = M + 1 := ⟨P ^ a - 1, by have : 0 < P ^ a := Nat.pow_pos hP.pos; omega⟩
  have hMc : ((M : ℤ) + 1) = (P : ℤ) ^ a := by exact_mod_cast hM.symm
  -- the terms with r ≥ 2 are multiples of P^(a+2)
  have htail : (P : ℤ) ^ (a + 2) ∣ ∑ r ∈ Finset.range M,
      ((P : ℤ) * v) ^ (r + 1 + 1) * u ^ (M + 1 - (r + 1 + 1)) * ((M + 1).choose (r + 1 + 1) : ℤ) := by
    apply Finset.dvd_sum
    intro r _
    have h1 : P ^ (a + 2) ∣ (P ^ a).choose (r + 1 + 1) * P ^ (r + 1 + 1) := S_r hP hP2 a (by omega)
    rw [hM] at h1
    have h2 : ((P ^ (a + 2) : ℕ) : ℤ) ∣ (((M + 1).choose (r + 1 + 1) * P ^ (r + 1 + 1) : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr h1
    push_cast at h2
    have e : ((P : ℤ) * v) ^ (r + 1 + 1) * u ^ (M + 1 - (r + 1 + 1)) * ((M + 1).choose (r + 1 + 1) : ℤ) =
        (((M + 1).choose (r + 1 + 1) : ℤ) * (P : ℤ) ^ (r + 1 + 1)) *
          (v ^ (r + 1 + 1) * u ^ (M + 1 - (r + 1 + 1))) := by
      rw [mul_pow]
      ring
    rw [e]
    exact Dvd.dvd.mul_right h2 _
  obtain ⟨t, ht⟩ := htail
  refine ⟨t, ?_⟩
  have hsum := add_pow ((P : ℤ) * v) u (M + 1)
  rw [Finset.sum_range_succ', Finset.sum_range_succ', ht] at hsum
  simp only [zero_add, pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one,
    mul_one, one_mul, Nat.sub_zero, Nat.add_sub_cancel] at hsum
  rw [hM, add_comm u, hsum, Nat.add_sub_cancel]
  push_cast
  rw [pow_succ (P : ℤ) a, ← hMc]
  ring

/-! ## The Theorem (lines 3435–3462; `page77.jpg`) -/

/-- **Notebook lines 3435–3456.** "let `(m^(P−1) − 1)/P = q` ∴ `△((m^(Pᵃ(P−1)) − 1)/P^(a+1)) =
△(((m^(P−1))^(Pᵃ) − 1)/P^(a+1)) = △(((1 + Pq)^(Pᵃ) − 1)/P^(a+1)) = △((P^(a+1) q + ^{Pᵃ}C₂ (Pq)² + …)/P^(a+1)) =
△(q + P(…)) = △(q)`": if `x = 1 + Pq`, then `x^(Pᵃ) = 1 + P^(a+1)(q + P·t)`.

*Faithfulness: FAITHFUL, DETAIL ADDED (see `pow_prime_pow_expand`).* -/
theorem quotient_lift {P : ℕ} (hP : P.Prime) (hP2 : 2 < P) {x q : ℤ} (h : x = 1 + P * q) (a : ℕ) :
    ∃ t : ℤ, x ^ (P ^ a) = 1 + (P : ℤ) ^ (a + 1) * (q + P * t) := by
  obtain ⟨t, ht⟩ := pow_prime_pow_expand hP hP2 a 1 q
  refine ⟨t, ?_⟩
  rw [h, ht]
  simp only [one_pow, mul_one]
  ring

/-- **Notebook lines 3435–3462, the Theorem.** "`△_P((m^(Pᵃ(P−1)) − 1)/P^(a+1)) = △_P((m^(Pᵇ(P−1)) − 1)/P^(b+1))`":
both are `△_P(q)`, `q = (m^(P−1) − 1)/P`. Here with the quotients named: `Qa`, `Qb`.

Classical: the Fermat quotient is stable under `m ↦ m^(Pᵃ)` at the level `P^(a+1)`; equivalently
`m^(Pᵃ(P−1)) ≡ 1 + P^(a+1) q (mod P^(a+2))`. Standard in the theory of `p`-adic numbers; not checked for an
earliest source.

*Faithfulness: CORRECTED. The statement carries no condition, and it is false for `P = 2`
(`theorem_false_for_two`). The notebook's own lemma for the proof (line 3477) has "`P > 2`"; with that
condition the notebook's proof is complete.* -/
theorem theorem_3046 {P : ℕ} (hP : P.Prime) (hP2 : 2 < P) {m q : ℤ} (h : m ^ (P - 1) = 1 + P * q)
    (a b : ℕ) {Qa Qb : ℤ} (ha : m ^ (P ^ a * (P - 1)) = 1 + (P : ℤ) ^ (a + 1) * Qa)
    (hb : m ^ (P ^ b * (P - 1)) = 1 + (P : ℤ) ^ (b + 1) * Qb) : Qa ≡ Qb [ZMOD P] := by
  have key : ∀ (c : ℕ) (Q : ℤ), m ^ (P ^ c * (P - 1)) = 1 + (P : ℤ) ^ (c + 1) * Q → Q ≡ q [ZMOD P] := by
    intro c Q hc
    obtain ⟨t, ht⟩ := quotient_lift hP hP2 h c
    rw [mul_comm, pow_mul, ht] at hc
    have hP0 : (P : ℤ) ^ (c + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hP.ne_zero)
    have e : q + P * t = Q := mul_left_cancel₀ hP0 (by linarith)
    rw [← e]
    exact Int.modEq_iff_dvd.mpr ⟨-t, by ring⟩
  exact (key a Qa ha).trans (key b Qb hb).symm

/-- The Theorem in the notebook's form, with the divisions carried out, for `P` not a factor of `m`. -/
theorem theorem_3046_div {P : ℕ} (hP : P.Prime) (hP2 : 2 < P) {m : ℤ} (hm : ¬ (P : ℤ) ∣ m) (a b : ℕ) :
    (m ^ (P ^ a * (P - 1)) - 1) / (P : ℤ) ^ (a + 1) ≡
      (m ^ (P ^ b * (P - 1)) - 1) / (P : ℤ) ^ (b + 1) [ZMOD P] := by
  -- Volume 1, Theorem 1: P = F(m^(P−1) − 1)
  have hcop : IsCoprime m (P : ℤ) :=
    ((Nat.prime_iff_prime_int.mp hP).coprime_iff_not_dvd.mpr hm).symm
  have hF := Int.ModEq.pow_card_sub_one_eq_one hP hcop
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hF
  have h : m ^ (P - 1) = 1 + P * (-c) := by linarith
  have key : ∀ d : ℕ, ∃ Q : ℤ, m ^ (P ^ d * (P - 1)) = 1 + (P : ℤ) ^ (d + 1) * Q ∧
      (m ^ (P ^ d * (P - 1)) - 1) / (P : ℤ) ^ (d + 1) = Q := by
    intro d
    obtain ⟨t, ht⟩ := quotient_lift hP hP2 h d
    have hP0 : (P : ℤ) ^ (d + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hP.ne_zero)
    refine ⟨-c + P * t, by rw [mul_comm, pow_mul, ht], ?_⟩
    rw [mul_comm, pow_mul, ht, add_sub_cancel_left, Int.mul_ediv_cancel_left _ hP0]
  obtain ⟨Qa, ha, ha'⟩ := key a
  obtain ⟨Qb, hb, hb'⟩ := key b
  rw [ha', hb']
  exact theorem_3046 hP hP2 h a b ha hb

/-- **The Theorem is false for `P = 2`**: `m = 3`, `a = 1`, `b = 0`. `(3² − 1)/4 = 2` and `(3 − 1)/2 = 1` leave
different remainders on division by 2. -/
theorem theorem_false_for_two :
    ¬ ((3 : ℤ) ^ (2 ^ 1 * (2 - 1)) - 1) / 2 ^ (1 + 1) ≡ ((3 : ℤ) ^ (2 ^ 0 * (2 - 1)) - 1) / 2 ^ (0 + 1) [ZMOD 2] := by
  decide

/-! ## The Note (lines 3464–3472, 3499–3535; `page77.jpg` right, `page78.jpg`, `page79.jpg` left)

The set-up of the Note (lines 3464–3466): "let `(mⁿ − r₁)/P = q₁` and let `(m^(Pᵃn) − r₂)/P^(a+1) = q` and
`r₂ = r₁ + Pq₂`". As equations: `mⁿ = r₁ + Pq₁`, `m^(Pᵃn) = r₂ + P^(a+1) q`, `r₂ = r₁ + Pq₂`. In the notebook `r₁`
and `r₂` are the remainders of `mⁿ` by `P` and of `m^(Pᵃn)` by `P^(a+1)`; only the three equations are used. -/

/-- `r^(Pᵃ − 1)` leaves remainder 1 on division by `P` (Volume 1, Theorem 1, with `P − 1 = F(Pᵃ − 1)`). The
notebook uses it silently at lines 3470–3472, where `r₁^(Pᵃ−1)` and `r₂^(Pᵃ−1)` are replaced by 1. -/
theorem pow_pred_prime_pow {P : ℕ} (hP : P.Prime) {r : ℤ} (hr : ¬ (P : ℤ) ∣ r) (a : ℕ) :
    ∃ c : ℤ, r ^ (P ^ a - 1) = 1 + P * c := by
  have hcop : IsCoprime r (P : ℤ) :=
    ((Nat.prime_iff_prime_int.mp hP).coprime_iff_not_dvd.mpr hr).symm
  have hF := Int.ModEq.pow_card_sub_one_eq_one hP hcop
  obtain ⟨d, hd⟩ := Nat.sub_one_dvd_pow_sub_one P a
  have h2 : r ^ (P ^ a - 1) ≡ 1 [ZMOD P] := by
    rw [hd, pow_mul]
    simpa using hF.pow d
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp h2
  exact ⟨-c, by linarith⟩

/-- **Notebook lines 3467–3472** (`page77.jpg`, right). "∴ `△(q) = △[((r₁ + Pq₁)^(Pᵃ) − r₂)/P^(a+1)] =
△[(r₁^(Pᵃ) + P^(a+1) q₁ r₁^(Pᵃ−1) − r₂)/P^(a+1)] = △[r₁^(Pᵃ−1) q₁ + ((r₂ − Pq₂)^(Pᵃ) − r₂)/P^(a+1)] =
△[q₁ + (r₂^(Pᵃ) − r₂ − P^(a+1) q₂ r₂^(Pᵃ−1))/P^(a+1)] = △[q₁ − q₂ + r₂·(r₂^(Pᵃ−1) − 1)/P^(a+1)] =
△[q₁ − q₂ + r₁·(r₂^(Pᵃ−1) − 1)/P^(a+1)]`." Here `W′ = (r₂^(Pᵃ−1) − 1)/P^(a+1)`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The two binomial expansions are the notebook's; their remainder terms
(multiples of `P^(a+2)`), and `r^(Pᵃ−1) ≡ 1`, are made explicit.* -/
theorem note_first_form {P : ℕ} (hP : P.Prime) (hP2 : 2 < P) {m r₁ q₁ r₂ q q₂ W' : ℤ} {n a : ℕ}
    (hr : ¬ (P : ℤ) ∣ r₁) (h1 : m ^ n = r₁ + P * q₁)
    (h2 : m ^ (P ^ a * n) = r₂ + (P : ℤ) ^ (a + 1) * q) (h3 : r₂ = r₁ + P * q₂)
    (hW' : r₂ ^ (P ^ a - 1) = 1 + (P : ℤ) ^ (a + 1) * W') : q ≡ q₁ - q₂ + r₁ * W' [ZMOD P] := by
  -- (r₁ + Pq₁)^(Pᵃ) = r₁^(Pᵃ) + P^(a+1) q₁ r₁^(Pᵃ−1) + …
  obtain ⟨t₁, e₁⟩ := pow_prime_pow_expand hP hP2 a r₁ q₁
  -- (r₂ − Pq₂)^(Pᵃ) = r₂^(Pᵃ) − P^(a+1) q₂ r₂^(Pᵃ−1) + …
  obtain ⟨t₂, e₂⟩ := pow_prime_pow_expand hP hP2 a r₂ (-q₂)
  obtain ⟨c₁, hc₁⟩ := pow_pred_prime_pow hP hr a
  have hx : m ^ (P ^ a * n) = (r₁ + P * q₁) ^ (P ^ a) := by rw [← h1, ← pow_mul, mul_comm]
  have hr1 : r₂ + (P : ℤ) * -q₂ = r₁ := by rw [h3]; ring
  rw [hr1] at e₂
  have hN : P ^ a = (P ^ a - 1) + 1 := by have : 0 < P ^ a := Nat.pow_pos hP.pos; omega
  have hpow : r₂ ^ (P ^ a) = r₂ * r₂ ^ (P ^ a - 1) := by
    conv_lhs => rw [hN, pow_succ]
    ring
  have hP0 : (P : ℤ) ^ (a + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hP.ne_zero)
  have key : (P : ℤ) ^ (a + 1) * q = (P : ℤ) ^ (a + 1) *
      (q₁ - q₂ + r₁ * W' + P * (q₂ * W' - (P : ℤ) ^ a * W' * q₂ + t₁ + t₂ + c₁ * q₁)) := by
    linear_combination -h2 + hx + e₁ + e₂ + hpow + (r₂ - (P : ℤ) ^ (a + 1) * q₂) * hW' +
      (P : ℤ) ^ (a + 1) * q₁ * hc₁ + (P : ℤ) ^ (a + 1) * W' * h3
  rw [mul_left_cancel₀ hP0 key]
  exact Int.modEq_iff_dvd.mpr
    ⟨-(q₂ * W' - (P : ℤ) ^ a * W' * q₂ + t₁ + t₂ + c₁ * q₁), by ring⟩

/-- **Notebook lines 3499–3504, equation (1)** (`page78.jpg`: foot of the left page, head of the right).
"Now, `△_{P^(a+1)}(r₂^(P−1) − 1) = △_{P^(a+1)}(m^(Pᵃ(P−1)n) − 1) = △_{P^(a+1)}()` ∴ `(r₂^(Pᵃ−1) − 1)/P^(a+1) ≡
((r₂^(P−1) − 1)/P^(a+1))·(P^(a−1) + … + 1) mod (P^(a+1))` ∴ mod `P`, LHS `≡ (r₂^(P−1) − 1)/P^(a+1)` ∴
`q ≡ (q₁ − q₂ + r₁·(r₂^(P−1) − 1)/P^(a+1)) (mod P)` … (1)." Here `W = (r₂^(P−1) − 1)/P^(a+1)`.

It needs `a ≥ 1` (for `a = 0` the factor `P^(a−1) + … + 1` is not there), which the notebook has at its
conclusion ("if `a, b > 0`").

*Faithfulness: FAITHFUL, DETAIL ADDED (`d = P^(a−1) + … + 1` enters as the quotient `(Pᵃ − 1)/(P − 1)`; that
`d ≡ 1 (mod P)` is written out).* -/
theorem note_eq_1 {P : ℕ} (hP : P.Prime) (hP2 : 2 < P) {m r₁ q₁ r₂ q q₂ W : ℤ} {n a : ℕ} (ha : 1 ≤ a)
    (hr : ¬ (P : ℤ) ∣ r₁) (h1 : m ^ n = r₁ + P * q₁)
    (h2 : m ^ (P ^ a * n) = r₂ + (P : ℤ) ^ (a + 1) * q) (h3 : r₂ = r₁ + P * q₂)
    (hW : r₂ ^ (P - 1) = 1 + (P : ℤ) ^ (a + 1) * W) : q ≡ q₁ - q₂ + r₁ * W [ZMOD P] := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  -- Pᵃ − 1 = (P − 1)·d
  obtain ⟨d, hd⟩ := Nat.sub_one_dvd_pow_sub_one P (a' + 1)
  -- r₂^(Pᵃ−1) = (r₂^(P−1))^d = (1 + P^(a+1) W)^d
  obtain ⟨s, hs⟩ := first_order_one ((P : ℤ) ^ (a' + 1 + 1) * W) d
  have hW' : r₂ ^ (P ^ (a' + 1) - 1) =
      1 + (P : ℤ) ^ (a' + 1 + 1) * (d * W + (P : ℤ) ^ (a' + 1 + 1) * W ^ 2 * s) := by
    rw [hd, pow_mul, hW, hs]
    ring
  have h := note_first_form hP hP2 hr h1 h2 h3 hW'
  -- d = P^(a−1) + … + 1 ≡ 1 (mod P)
  have hd1 : (d : ℤ) = 1 + P * (d - (P : ℤ) ^ a') := by
    have h1' : ((P ^ (a' + 1) - 1 : ℕ) : ℤ) = (((P - 1) * d : ℕ) : ℤ) := by rw [hd]
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hP.pos), Nat.cast_mul, Nat.cast_sub hP.one_lt.le] at h1'
    push_cast at h1'
    linear_combination h1'
  refine h.trans (Int.modEq_iff_dvd.mpr
    ⟨-(r₁ * ((d - (P : ℤ) ^ a') * W + (P : ℤ) ^ (a' + 1) * W ^ 2 * s)), ?_⟩)
  have e : q₁ - q₂ + r₁ * W - (q₁ - q₂ + r₁ * (d * W + (P : ℤ) ^ (a' + 1 + 1) * W ^ 2 * s)) =
      -(r₁ * (((d : ℤ) - 1) * W + (P : ℤ) ^ (a' + 1 + 1) * W ^ 2 * s)) := by ring
  rw [e]
  have e2 : (d : ℤ) - 1 = P * (d - (P : ℤ) ^ a') := by linarith
  rw [e2]
  ring

/-- **Notebook line 3507, the special case.** "When `n = P − 1`, `r₁ = r₂ = 1`, `q₂ = 0` ∴ `q ≡ (q₁) mod P`, as
obtained earlier": equation (1) gives the Theorem back.

*Faithfulness: FAITHFUL.* -/
theorem note_special_case {P : ℕ} (hP : P.Prime) (hP2 : 2 < P) {m q₁ q : ℤ} {a : ℕ} (ha : 1 ≤ a)
    (h1 : m ^ (P - 1) = 1 + P * q₁) (h2 : m ^ (P ^ a * (P - 1)) = 1 + (P : ℤ) ^ (a + 1) * q) :
    q ≡ q₁ [ZMOD P] := by
  have hr : ¬ (P : ℤ) ∣ 1 := by
    intro h
    have := Int.eq_one_of_dvd_one (by positivity) h
    have : P = 1 := by exact_mod_cast this
    exact hP.one_lt.ne' this
  have h := note_eq_1 hP hP2 (q₂ := 0) (W := 0) ha hr h1 h2 (by ring) (by simp)
  simpa using h

theorem zmod_cast_of_eq {P : ℕ} {x y z : ℤ} (h : x = y + P * z) : (x : ZMod P) = (y : ZMod P) := by
  rw [h]
  push_cast
  rw [ZMod.natCast_self, zero_mul, add_zero]

/-- **Notebook lines 3509–3520, equation (2)** (`page78.jpg`, right). "Now, `r₂ = m^(Pᵃn) − P^(a+1) q` ∴
`q ≡ [q₁ − q₂ + r₁·((m^(Pᵃn) − P^(a+1) q)^(P−1) − 1)/P^(a+1)]` … ⇒
`q ≡ q₁ − q₂ + r₁·(m^(Pᵃ(P−1)n) − (P−1)P^(a+1) q·m^(Pᵃn(P−2)) − 1)/P^(a+1) ≡
q₁ − q₂ + r₁·(m^(Pᵃ(P−1)n) − 1)/P^(a+1) + r₁ q m^(Pᵃn(P−2)) ≡ q₁ − q₂ + r₁nQ + r₁ q m^(Pᵃn(P−2))` (where
`Q = (m^(P−1) − 1)/P`) `≡ q₁ − q₂ + r₁nQ + r₁ q·r₁^(P−2)` (∵ `m^(Pᵃn) ≡ mⁿ ≡ r₁`) ⇒ `q₂ ≡ q₁ + r₁nQ` — (2)."

`q₂`, the second digit of the remainder `r₂` in the scale of `P`, is fixed by `mⁿ` and the Fermat quotient
`Q` of `m`, whatever `a ≥ 1` is. (Three lines between, struck out on the page, try to divide by `m − r₁`,
which is a multiple of `P`; the notebook abandons them.)

*Faithfulness: FAITHFUL, DETAIL ADDED. The steps are the notebook's: expand `(M − P^(a+1) q)^(P−1)` to the
first order; `(M^(P−1) − 1)/P^(a+1) ≡ nQ` by the Theorem and the rule for multiples; `r₁·M^(P−2) ≡ M^(P−1) ≡ 1`.
The final cancellation is done in the integers modulo `P`.* -/
theorem note_eq_2 {P : ℕ} (hP : P.Prime) (hP2 : 2 < P) {m r₁ q₁ r₂ q q₂ Q : ℤ} {n a : ℕ} (ha : 1 ≤ a)
    (hr : ¬ (P : ℤ) ∣ r₁) (h1 : m ^ n = r₁ + P * q₁)
    (h2 : m ^ (P ^ a * n) = r₂ + (P : ℤ) ^ (a + 1) * q) (h3 : r₂ = r₁ + P * q₂)
    (hQ : m ^ (P - 1) = 1 + P * Q) : q₂ ≡ q₁ + r₁ * n * Q [ZMOD P] := by
  obtain ⟨k, hk⟩ : ∃ k, P = k + 2 := ⟨P - 2, by omega⟩
  have hk1 : P - 1 = k + 1 := by omega
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = m ^ (P ^ a * n) := ⟨_, rfl⟩
  -- (M^(P−1) − 1)/P^(a+1) ≡ nQ: the Theorem, then the first-order expansion of an n-th power
  obtain ⟨t, ht⟩ := quotient_lift hP hP2 hQ a
  obtain ⟨s', hs'⟩ := first_order_one ((P : ℤ) ^ (a + 1) * (Q + P * t)) n
  have hMpow : M ^ (k + 1) =
      1 + (P : ℤ) ^ (a + 1) * (n * (Q + P * t) + (P : ℤ) ^ (a + 1) * (Q + P * t) ^ 2 * s') := by
    have e : M ^ (k + 1) = ((m ^ (P - 1)) ^ (P ^ a)) ^ n := by
      rw [← hk1, hM, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [e, ht, hs']
    ring
  -- r₂ = M − P^(a+1) q, raised to the power P − 1
  have hr2 : M + -((P : ℤ) ^ (a + 1) * q) = r₂ := by rw [hM, h2]; ring
  obtain ⟨s, hs⟩ := first_order M (-((P : ℤ) ^ (a + 1) * q)) k
  rw [hr2] at hs
  obtain ⟨W, hW⟩ : ∃ W : ℤ, W = n * (Q + P * t) + (P : ℤ) ^ (a + 1) * (Q + P * t) ^ 2 * s' -
      (k + 1) * M ^ k * q + (P : ℤ) ^ (a + 1) * q ^ 2 * s := ⟨_, rfl⟩
  have hW1 : r₂ ^ (P - 1) = 1 + (P : ℤ) ^ (a + 1) * W := by
    rw [hk1, hs, hMpow, hW]
    ring
  -- equation (1)
  have h_1 := note_eq_1 hP hP2 ha hr h1 h2 h3 hW1
  -- the rest in the integers modulo P
  have := Fact.mk hP
  have F2 : (q : ZMod P) = ((q₁ - q₂ + r₁ * W : ℤ) : ZMod P) :=
    (ZMod.intCast_eq_intCast_iff _ _ P).mpr h_1
  have FW : (W : ZMod P) = ((n * Q - (k + 1) * M ^ k * q : ℤ) : ZMod P) :=
    zmod_cast_of_eq (z := n * t + (P : ℤ) ^ a * (Q + P * t) ^ 2 * s' + (P : ℤ) ^ a * q ^ 2 * s)
      (by rw [hW]; ring)
  have FM : (M : ZMod P) = (r₁ : ZMod P) :=
    zmod_cast_of_eq (z := q₂ + (P : ℤ) ^ a * q) (by rw [hM, h2, h3]; ring)
  have FM1 : ((M ^ (k + 1) : ℤ) : ZMod P) = ((1 : ℤ) : ZMod P) :=
    zmod_cast_of_eq
      (z := (P : ℤ) ^ a * (n * (Q + P * t) + (P : ℤ) ^ (a + 1) * (Q + P * t) ^ 2 * s'))
      (by rw [hMpow]; ring)
  have Fk : (((k : ℤ) + 2 : ℤ) : ZMod P) = ((0 : ℤ) : ZMod P) :=
    zmod_cast_of_eq (z := 1) (by
      have : (P : ℤ) = k + 2 := by exact_mod_cast hk
      linarith)
  push_cast at F2 FW FM1 Fk
  rw [FW] at F2
  -- r₁·M^(P−2) = M^(P−1) = 1
  have F5 : (r₁ : ZMod P) * (M : ZMod P) ^ k = 1 := by rw [← FM, ← pow_succ', FM1]
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  linear_combination F2 - (r₁ : ZMod P) * (M : ZMod P) ^ k * (q : ZMod P) * Fk + (q : ZMod P) * F5

/-- **Notebook lines 3521–3522, equation (3).** "Putting value of `q₂` in (1), `q ≡ r₁·((r₂^(P−1) − 1)/P^(a+1) −
nQ)` … (3)."

*Faithfulness: FAITHFUL.* -/
theorem note_eq_3 {P : ℕ} (hP : P.Prime) (hP2 : 2 < P) {m r₁ q₁ r₂ q q₂ Q W : ℤ} {n a : ℕ} (ha : 1 ≤ a)
    (hr : ¬ (P : ℤ) ∣ r₁) (h1 : m ^ n = r₁ + P * q₁)
    (h2 : m ^ (P ^ a * n) = r₂ + (P : ℤ) ^ (a + 1) * q) (h3 : r₂ = r₁ + P * q₂)
    (hQ : m ^ (P - 1) = 1 + P * Q) (hW : r₂ ^ (P - 1) = 1 + (P : ℤ) ^ (a + 1) * W) :
    q ≡ r₁ * (W - n * Q) [ZMOD P] := by
  have e1 := note_eq_1 hP hP2 ha hr h1 h2 h3 hW
  have e2 := note_eq_2 hP hP2 ha hr h1 h2 h3 hQ
  have e3 := e1.trans (((Int.ModEq.refl q₁).sub e2).add_right (r₁ * W))
  have e : q₁ - (q₁ + r₁ * n * Q) + r₁ * W = r₁ * (W - n * Q) := by ring
  rw [e] at e3
  exact e3

/-- **Notebook lines 3526–3535, the conclusion** (`page79.jpg`, left). "Now again let `(m^(Pᵇn) − r₃)/P^(b+1) = q`
and `r₃ = r₁ + Pq₃`. Then again `△_P(q₃) = △_P(q₁ + r₁nQ) = △_P(q₂)` ∴ `△_{P²}(Pq₃) = △_{P²}(Pq₂)` ⇒
`△_{P²}(r₁ + Pq₃) = △_{P²}(r₁ + Pq₂)` ⇒ `△_{P²}(r₂) = △_{P²}(r₃)` ⇒ `P² = F(r₂ − r₃)`."

*Faithfulness: FAITHFUL (equation (2) for `a` and for `b` has the same right-hand side).* -/
theorem note_conclusion {P : ℕ} (hP : P.Prime) (hP2 : 2 < P) {m r₁ q₁ r₂ q q₂ r₃ q' q₃ : ℤ}
    {n a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : ¬ (P : ℤ) ∣ m) (h1 : m ^ n = r₁ + P * q₁)
    (h2 : m ^ (P ^ a * n) = r₂ + (P : ℤ) ^ (a + 1) * q) (h3 : r₂ = r₁ + P * q₂)
    (h2' : m ^ (P ^ b * n) = r₃ + (P : ℤ) ^ (b + 1) * q') (h3' : r₃ = r₁ + P * q₃) :
    q₃ ≡ q₂ [ZMOD P] ∧ (P : ℤ) ^ 2 ∣ r₂ - r₃ := by
  have hPp := Nat.prime_iff_prime_int.mp hP
  have hr : ¬ (P : ℤ) ∣ r₁ := by
    intro hd
    have h : (P : ℤ) ∣ m ^ n := by
      rw [h1]
      exact dvd_add hd (dvd_mul_right _ _)
    exact hm (hPp.dvd_of_dvd_pow h)
  -- the Fermat quotient Q of m
  have hcop : IsCoprime m (P : ℤ) := (hPp.coprime_iff_not_dvd.mpr hm).symm
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp (Int.ModEq.pow_card_sub_one_eq_one hP hcop)
  have hQ : m ^ (P - 1) = 1 + P * (-c) := by linarith
  have e2 := note_eq_2 hP hP2 ha hr h1 h2 h3 hQ
  have e3 := note_eq_2 hP hP2 hb hr h1 h2' h3' hQ
  have e : q₃ ≡ q₂ [ZMOD P] := e3.trans e2.symm
  refine ⟨e, ?_⟩
  obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp e
  exact ⟨d, by rw [h3, h3']; linear_combination (P : ℤ) * hd⟩

/-- **Notebook lines 3534–3535, the conclusion in the notebook's words.** "Thus we conclude that if `a, b > 0`
then `(^{m^(Pᵃn)}R_{P^(a+1)} − ^{m^(Pᵇn)}R_{P^(b+1)})` is divisible by `P²`": the remainders of `m^(Pᵃn)` on
division by `P^(a+1)`, for different `a ≥ 1`, agree in their last two digits in the scale of `P`.

True, and it has a two-line proof that the notebook does not take: both remainders are congruent modulo `P²`
to `m^(Pn)`, because `x^(P(P−1)) ≡ 1 (mod P²)` (Euler's theorem). The notebook's route through (1) and (2) gives
more: the value of the second digit, `q₂ ≡ q₁ + r₁nQ`.

*Faithfulness: FAITHFUL (from `note_conclusion`, with the remainders and quotients put in).* -/
theorem note_conclusion_remainders {P m n a b : ℕ} (hP : P.Prime) (hP2 : 2 < P) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hm : ¬ P ∣ m) :
    (P : ℤ) ^ 2 ∣ ((m ^ (P ^ a * n) % P ^ (a + 1) : ℕ) : ℤ) - ((m ^ (P ^ b * n) % P ^ (b + 1) : ℕ) : ℤ) := by
  have := Fact.mk hP
  have E1 : (m : ℤ) ^ n = ((m ^ n % P : ℕ) : ℤ) + (P : ℤ) * ((m ^ n / P : ℕ) : ℤ) := by
    have e : m ^ n = m ^ n % P + P * (m ^ n / P) := by
      have := Nat.div_add_mod (m ^ n) P
      omega
    exact_mod_cast e
  have E2 : ∀ c : ℕ, (m : ℤ) ^ (P ^ c * n) = ((m ^ (P ^ c * n) % P ^ (c + 1) : ℕ) : ℤ) +
      (P : ℤ) ^ (c + 1) * ((m ^ (P ^ c * n) / P ^ (c + 1) : ℕ) : ℤ) := by
    intro c
    have e : m ^ (P ^ c * n) = m ^ (P ^ c * n) % P ^ (c + 1) + P ^ (c + 1) * (m ^ (P ^ c * n) / P ^ (c + 1)) := by
      have := Nat.div_add_mod (m ^ (P ^ c * n)) (P ^ (c + 1))
      omega
    exact_mod_cast e
  -- r₂ = r₁ + P q₂: both remainders are those of mⁿ on division by P
  have E3 : ∀ c : ℕ, ∃ q₂ : ℤ, ((m ^ (P ^ c * n) % P ^ (c + 1) : ℕ) : ℤ) =
      ((m ^ n % P : ℕ) : ℤ) + (P : ℤ) * q₂ := by
    intro c
    have a1 : (((m : ℤ) ^ (P ^ c * n) : ℤ) : ZMod P) = (((m ^ (P ^ c * n) % P ^ (c + 1) : ℕ) : ℤ) : ZMod P) :=
      zmod_cast_of_eq (z := (P : ℤ) ^ c * ((m ^ (P ^ c * n) / P ^ (c + 1) : ℕ) : ℤ)) (by rw [E2 c]; ring)
    have a2 : (((m : ℤ) ^ n : ℤ) : ZMod P) = (((m ^ n % P : ℕ) : ℤ) : ZMod P) := zmod_cast_of_eq E1
    have h : (((m ^ (P ^ c * n) % P ^ (c + 1) : ℕ) : ℤ) : ZMod P) = (((m ^ n % P : ℕ) : ℤ) : ZMod P) := by
      rw [← a1, ← a2]
      push_cast
      rw [mul_comm, pow_mul, ZMod.pow_card_pow]
    obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ P).mp h)
    exact ⟨-d, by linarith⟩
  obtain ⟨q₂, h3⟩ := E3 a
  obtain ⟨q₃, h3'⟩ := E3 b
  have hm' : ¬ (P : ℤ) ∣ (m : ℤ) := by exact_mod_cast hm
  exact (note_conclusion hP hP2 ha hb hm' E1 (E2 a) h3 (E2 b) h3').2

/-- A check of the conclusion on numbers: `P = 3`, `m = 2`, `n = 1`, `a = 1`, `b = 2`. `2³ = 8` leaves `8` on
division by 9; `2⁹ = 512` leaves `26` on division by 27; and `26 − 8 = 18` is a multiple of 9. -/
example : 2 ^ (3 ^ 1 * 1) % 3 ^ 2 = 8 ∧ 2 ^ (3 ^ 2 * 1) % 3 ^ 3 = 26 ∧ (3 ^ 2 ∣ 26 - 8) := by decide

/-! ## Note 2: a composite modulus (lines 3566–3574; `page79.jpg`, right) -/

/-- **Notebook line 3566.** "Also `C_{aⁿ} = a^(n−1)·C_a`": the coprime tendency (Euler's totient) of a power.

*Faithfulness: STATEMENT ONLY (stated without proof). Proved from the library's
`φ(gcd(x, y))·φ(xy) = φ(x)·φ(y)·gcd(x, y)`.* -/
theorem coprime_tendency_pow (a n : ℕ) (hn : 1 ≤ n) : (a ^ n).totient = a ^ (n - 1) * a.totient := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · have h := Nat.totient_gcd_mul_totient_mul (a ^ (k + 1)) a
      have hg : Nat.gcd (a ^ (k + 1)) a = a := Nat.gcd_eq_right (dvd_pow_self a (by omega))
      rw [hg, ih (by omega)] at h
      have hpos : 0 < a.totient := Nat.totient_pos.mpr ha
      have h' : a.totient * (a ^ (k + 1) * a).totient = a.totient * (a ^ (k + 1) * a.totient) := by
        rw [h]
        ring
      rw [pow_succ a (k + 1)]
      exact Nat.eq_of_mul_eq_mul_left hpos h'

/-- The binomial expansion to the second order: `(1 + w)ᵏ = 1 + k·w + ᵏC₂·w² + w³·s`. -/
theorem second_order (w : ℤ) (k : ℕ) :
    ∃ s : ℤ, (1 + w) ^ k = 1 + k * w + (k.choose 2 : ℤ) * w ^ 2 + w ^ 3 * s := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨(k.choose 2 : ℤ) + s + w * s, ?_⟩
    have hc : ((k + 1).choose 2 : ℤ) = (k.choose 2 : ℤ) + k := by
      rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]
      push_cast
      ring
    rw [pow_succ, hs, hc]
    push_cast
    ring

/-- **Notebook lines 3571–3573.** "let `(m^(a^(n−1)·C_a) − 1)/aⁿ = q₁` and `(m^(C_a) − 1)/a = q₀` ∴
`q₁ = ((1 + aq₀)^(a^(n−1)) − 1)/aⁿ` ∴ `q₁ (mod a) ≡ aⁿq₀/aⁿ ≡ q₀`": if `x = 1 + aq₀` then
`x^(aⁿ) = 1 + a^(n+1)(q₀ + a·t)`, for an odd modulus `a`.

*Faithfulness: FAITHFUL, DETAIL ADDED for odd `a`. The notebook keeps only the first-order term of the
binomial expansion. The second-order term `ᵃC₂·(…)²` is a multiple of the next power of `a` only when `a` is odd;
the proof here goes up one power of `a` at a time, where that can be seen.* -/
theorem odd_modulus_lift {a : ℕ} (ha : Odd a) {x q₀ : ℤ} (h : x = 1 + a * q₀) (n : ℕ) :
    ∃ t : ℤ, x ^ (a ^ n) = 1 + (a : ℤ) ^ (n + 1) * (q₀ + a * t) := by
  obtain ⟨j, hj⟩ := ha
  have hc2 : a.choose 2 = a * j := by
    rw [Nat.choose_two_right]
    have e : a - 1 = 2 * j := by omega
    rw [e, show a * (2 * j) = a * j * 2 by ring, Nat.mul_div_cancel _ (by norm_num)]
  have hc : (a.choose 2 : ℤ) = a * j := by exact_mod_cast hc2
  induction n with
  | zero => exact ⟨0, by rw [pow_zero, pow_one, h]; ring⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨s, hs⟩ := second_order ((a : ℤ) ^ (n + 1) * (q₀ + a * t)) a
    refine ⟨t + j * (a : ℤ) ^ n * (q₀ + a * t) ^ 2 + (a : ℤ) ^ (2 * n) * (q₀ + a * t) ^ 3 * s, ?_⟩
    rw [pow_succ, pow_mul, ht, hs, hc]
    ring

/-- **Notebook lines 3566–3574, Note 2, corrected.** "We've `(m^(a^(n−1)·C_a) − 1)/aⁿ ≡ (m^(C_a) − 1)/a (mod a)`
∀ `m ∈ N`", here for any exponent `c` with `a = F(mᶜ − 1)` in place of `C_a`, and for **odd** `a`.

*Faithfulness: CORRECTED. As written (any `a`) the statement is false: `note_2_false_for_even`.* -/
theorem note_2 {a : ℕ} (ha : Odd a) {m q₀ : ℤ} {c : ℕ} (h : m ^ c = 1 + a * q₀) (n : ℕ) (hn : 1 ≤ n) :
    (m ^ (a ^ (n - 1) * c) - 1) / (a : ℤ) ^ n ≡ (m ^ c - 1) / (a : ℤ) [ZMOD a] := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨t, ht⟩ := odd_modulus_lift ha h n'
  have ha0 : (a : ℤ) ≠ 0 := by
    have := ha.pos
    exact_mod_cast this.ne'
  rw [Nat.add_sub_cancel, mul_comm (a ^ n') c, pow_mul, ht, h, add_sub_cancel_left, add_sub_cancel_left,
    Int.mul_ediv_cancel_left _ (pow_ne_zero _ ha0), Int.mul_ediv_cancel_left _ ha0]
  exact Int.modEq_iff_dvd.mpr ⟨-t, by ring⟩

/-- Note 2 in the notebook's form, with the coprime tendency `C_a` as the exponent, for `m` coprime to an odd
`a` (Euler's theorem, Volume 1 §2.9, gives `a = F(m^(C_a) − 1)`). -/
theorem note_2_totient {a m : ℕ} (ha : Odd a) (hm : Nat.Coprime m a) (n : ℕ) (hn : 1 ≤ n) :
    ((m : ℤ) ^ (a ^ (n - 1) * a.totient) - 1) / (a : ℤ) ^ n ≡
      ((m : ℤ) ^ a.totient - 1) / (a : ℤ) [ZMOD a] := by
  have h := Int.natCast_modEq_iff.mpr (Nat.ModEq.pow_totient hm)
  push_cast at h
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp h
  exact note_2 ha (q₀ := -c) (by linarith) n hn

/-- **Note 2 is false for an even modulus**: `a = 2`, `m = 3`, `n = 2` (`C₂ = 1`). `(3² − 1)/4 = 2` and
`(3 − 1)/2 = 1`. -/
theorem note_2_false_for_even :
    ¬ ((3 : ℤ) ^ (2 ^ (2 - 1) * 1) - 1) / (2 : ℤ) ^ 2 ≡ ((3 : ℤ) ^ 1 - 1) / (2 : ℤ) [ZMOD 2] := by
  decide

/-! ## The n-function of a prime power (lines 3584–3599; `page80.jpg`) -/

theorem mod_eq_one_iff {M : ℕ} (hM : 1 < M) (m k : ℕ) :
    m ^ k % M = 1 ↔ (M : ℤ) ∣ (m : ℤ) ^ k - 1 := by
  have h1 : m ^ k % M = 1 ↔ m ^ k ≡ 1 [MOD M] := by rw [Nat.ModEq, Nat.mod_eq_of_lt hM]
  rw [h1, ← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
  push_cast
  rw [← dvd_neg, neg_sub]

/-- The n-function is `c` when `mᶜ` leaves remainder 1 and every exponent with that property is a multiple
of `c`. -/
theorem nFn_eq {m M c : ℕ} (hc0 : 0 < c) (hc : m ^ c % M = 1) (hmin : ∀ k, m ^ k % M = 1 → c ∣ k) :
    nFn m M = c := by
  apply le_antisymm (nFn_le hc0 hc)
  have hmem := Nat.sInf_mem (s := {n : ℕ | 0 < n ∧ m ^ n % M = 1}) ⟨c, hc0, hc⟩
  exact Nat.le_of_dvd hmem.1 (hmin _ hmem.2)

/-- **Notebook lines 3584–3599, the Theorem, corrected.** "If `ᵐN_p = n`, then `ᵐN_{pᵃ} = p^(a−1)·n`, if
`p² ≠ F(mⁿ − 1)`", for an **odd** prime `p`.

The notebook's proof, by induction on `a`: "Lets assume `P(b)` is true … `ᵐN_{pᵇ} = p^(b−1) n = c` (say). Also let
`pᵇ = Q` and `(mᶜ − 1)/Q = q`. Then `(m^(kc) − 1)/Q ≡ kq (mod P)`. Now for `m^(kc) − 1` to be divisible by `PQ`,
[`kq` must be divisible by `P`] ∴ either `P | q` or `P | k`. `P | q` ⇒ `P² = F(mⁿ − 1)`, and `P | k` is satisfied
when `k = P` ∴ `ᵐN_{PQ} = Pc = pᵇ·n`."

Classical: the order of `m` modulo `pᵃ` (Gauss, *Disquisitiones*, for primitive roots; in general a standard
lemma, now usually derived from "lifting the exponent").

Two things are supplied. (a) That the n-function of `m` modulo `PQ` is a multiple of `c` at all: an exponent
that gives remainder 1 on division by `PQ` gives 1 on division by `Q`. (b) "`P | q` ⇒ `P² = F(mⁿ − 1)`": this is
the notebook's own Theorem of line 3444, applied to `mⁿ` (`quotient_lift`); it is where `p` must be odd.
"`(m^(kc) − 1)/Q ≡ kq`" is the rule of lines 3271–3279 (`multiple_rule`).

*Faithfulness: CORRECTED. For `p = 2` the statement is false (`theorem_3163_false_for_two`). With `p` odd, the
proof follows the notebook's induction.* -/
theorem theorem_3163 {p m : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hm : ¬ p ∣ m)
    (hsq : ¬ p ^ 2 ∣ m ^ nFn m p - 1) (a : ℕ) (ha : 1 ≤ a) :
    nFn m (p ^ a) = p ^ (a - 1) * nFn m p := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hn0 : 0 < nFn m p := nFn_pos hp hm
  have hn1 : m ^ nFn m p % p = 1 := pow_nFn_mod hp hm
  have hPp := Nat.prime_iff_prime_int.mp hp
  -- mⁿ = 1 + p q₁, and p does not divide q₁
  obtain ⟨q₁, hq₁⟩ := (mod_eq_one_iff hp.one_lt m _).mp hn1
  have hx : (m : ℤ) ^ nFn m p = 1 + p * q₁ := by linarith
  have hpq : ¬ (p : ℤ) ∣ q₁ := by
    rintro ⟨e, he⟩
    apply hsq
    have h1 : (p : ℤ) ^ 2 ∣ (m : ℤ) ^ nFn m p - 1 := ⟨e, by rw [hq₁, he]; ring⟩
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => hm (h0 ▸ dvd_zero p)
    have h2 : ((m ^ nFn m p - 1 : ℕ) : ℤ) = (m : ℤ) ^ nFn m p - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hm0)]
      push_cast
      ring
    rw [← h2] at h1
    exact_mod_cast h1
  -- "P | q ⇒ P² = F(mⁿ − 1)", read the other way: at every level the quotient is not a multiple of p
  have lvl : ∀ c : ℕ, ∃ q : ℤ,
      (m : ℤ) ^ (p ^ c * nFn m p) = 1 + (p : ℤ) ^ (c + 1) * q ∧ ¬ (p : ℤ) ∣ q := by
    intro c
    obtain ⟨t, ht⟩ := quotient_lift hp hp2 hx c
    refine ⟨q₁ + p * t, by rw [mul_comm, pow_mul, ht], ?_⟩
    intro hd
    exact hpq ((dvd_add_left (dvd_mul_right _ _)).mp hd)
  -- the induction: an exponent that gives remainder 1 on division by p^(c+1) is a multiple of p^c·n
  have mult : ∀ c : ℕ, ∀ k : ℕ, m ^ k % p ^ (c + 1) = 1 → p ^ c * nFn m p ∣ k := by
    intro c
    induction c with
    | zero =>
      intro k hk
      rw [zero_add, pow_one] at hk
      rw [pow_zero, one_mul, nFn_eq_orderOf hp hm]
      exact orderOf_dvd_of_pow_eq_one ((Ch2.zmod_pow_eq_one_iff hp m k).mpr hk)
    | succ c ih =>
      intro k hk
      have hM : 1 < p ^ (c + 1 + 1) := Nat.one_lt_pow (by omega) hp.one_lt
      have hM' : 1 < p ^ (c + 1) := Nat.one_lt_pow (by omega) hp.one_lt
      have hdvd := (mod_eq_one_iff hM m k).mp hk
      -- (a) remainder 1 on division by Q as well, so k = c·k'
      have hk' : m ^ k % p ^ (c + 1) = 1 := by
        apply (mod_eq_one_iff hM' m k).mpr
        refine dvd_trans ?_ hdvd
        push_cast
        exact pow_dvd_pow _ (by omega)
      obtain ⟨k', rfl⟩ := ih k hk'
      -- (m^(k'c) − 1)/Q ≡ k'q
      obtain ⟨q, hq, hqp⟩ := lvl c
      obtain ⟨Q, hQ, hQk⟩ := multiple_rule hq k'
      -- for m^(k'c) − 1 to be divisible by PQ, P must divide the quotient
      have h3 : (p : ℤ) ∣ Q := by
        rw [mul_comm (p ^ c * nFn m p) k', hQ, add_sub_cancel_left] at hdvd
        push_cast at hdvd
        rw [pow_succ (p : ℤ) (c + 1)] at hdvd
        exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))).mp hdvd
      have h4 : Q ≡ k' * q [ZMOD p] := Int.ModEq.of_dvd ⟨(p : ℤ) ^ c, by ring⟩ hQk
      have h5 : (p : ℤ) ∣ k' * q := by
        have h6 := dvd_add (Int.modEq_iff_dvd.mp h4) h3
        rwa [sub_add_cancel] at h6
      -- "either P | q or P | k"; the first is excluded
      have h7 : p ∣ k' := by
        rcases hPp.dvd_or_dvd h5 with h8 | h8
        · exact_mod_cast h8
        · exact absurd h8 hqp
      obtain ⟨k'', rfl⟩ := h7
      exact ⟨k'', by rw [pow_succ]; ring⟩
  obtain ⟨q, hq, -⟩ := lvl a'
  apply nFn_eq (Nat.mul_pos (Nat.pow_pos hp.pos) hn0)
  · exact (mod_eq_one_iff (Nat.one_lt_pow (by omega) hp.one_lt) m _).mpr
      ⟨q, by rw [hq]; push_cast; ring⟩
  · exact mult a'

/-- **The Theorem of line 3574 is false for `p = 2`.** `m = 3`: `³N₂ = 1`, and `2² ≠ F(3¹ − 1)`; but `³N₈ = 2`
(`3² = 9`), not `2^(3−1)·1 = 4`. -/
theorem theorem_3163_false_for_two :
    nFn 3 2 = 1 ∧ ¬ (2 ^ 2 ∣ 3 ^ 1 - 1) ∧ nFn 3 (2 ^ 3) = 2 ∧ 2 ≠ 2 ^ (3 - 1) * 1 := by
  refine ⟨nFn_eq (by norm_num) (by norm_num) fun k _ => one_dvd k, by decide, ?_, by decide⟩
  apply nFn_eq (by norm_num) (by norm_num)
  intro k hk
  by_contra h
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
  have h3 : 3 ^ (2 * j + 1) % 2 ^ 3 = 3 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  omega

/-- A check of the Theorem on numbers: `p = 3`, `m = 2`. `²N₃ = 2`, `9 ≠ F(2² − 1)`, and `²N₉ = 6 = 3·2`:
the powers of 2 on division by 9 leave `2, 4, 8, 7, 5, 1`. -/
example : 2 ^ 6 % 9 = 1 ∧ 2 ^ 1 % 9 ≠ 1 ∧ 2 ^ 2 % 9 ≠ 1 ∧ 2 ^ 3 % 9 ≠ 1 := by decide

end Rediscovery.V3.PrimePowerQuotient3045
