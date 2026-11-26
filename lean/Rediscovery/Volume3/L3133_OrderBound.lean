import Mathlib
import Rediscovery.Volume1.Defs

/-!
# Volume 3, lines 3537–3560: "for every coprime no. `m < a`, `ᵐN_a ≤ C_a/2`"

Notebook: `diary/volume_3/advanced_mathematics.md` lines 3537–3560. Scan `diary3/page79.jpg` (Friday 2 /
Saturday 3 July 1999), read. The statement on the page is

> ☆ If `a = 2ᵏ·P₁^(e₁)·P₂^(e₂)…Pₙ^(eₙ)`, where `n > 1`, `1 ≥ k ≥ 0`, `(e₁, e₂, …, eₙ) > 0` and `P₁, P₂, …, Pₙ` are
> distinct prime nos. other than 1, then for every coprime no. `m < a`, `ᵐN_a ≤ C_a/2`.

In modern words: if `a` has two different odd prime factors, no number has the largest conceivable order
`φ(a)` modulo `a`, so there is **no primitive root** modulo `a` (Gauss, *Disquisitiones* art. 92).

The proof: `mⁿ` leaves remainder 1 on division by each `Pᵢ^(eᵢ)` when `n` is a multiple of
`Pᵢ^(eᵢ−1)(Pᵢ − 1)`, so `ᵐN_a ≤ LCM[P₁^(e₁−1)(P₁−1), …]`; "since 2 is obviously a common factor of all terms …
HCF ≥ 2, we've `LCM = C_a/HCF ≤ C_a/2`". The proof is right when every `Pᵢ` is odd, which the added `2ᵏ`
suggests is meant. But the page also says "(note that if `P_r` is 2, `P_r^(e_r)` is even)", allowing 2 among
the `Pᵢ`; the term for `P_r = 2` is `2^(e_r−1)`, which is odd when `e_r = 1`. With `P₁ = 2`, `e₁ = 1`,
`k = 0`, `n = 2` the statement is false: `a = 6`, `m = 5` (`not_for_twice_a_prime_power`).

| Notebook | Meaning | Lean |
|---|---|---|
| `ᵐN_a` | n-function: least `n > 0` with `mⁿ` leaving 1 on division by `a` | `Rediscovery.V1.nFn m a` |
| `C_a` | coprime tendency (Volume 1, Ch. 4): Euler's totient | `Nat.totient a` |
-/

namespace Rediscovery.V3.OrderBound3133

open Rediscovery.V1

/-- **Notebook lines 3542–3548.** "`mⁿ − 1 | P₁^(e₁), P₂^(e₂), …` ⇒ `n | P₁^(e₁−1)(P₁−1), …` ⇒
`n | LCM[P₁^(e₁−1)(P₁−1), …, Pₙ^(eₙ−1)(Pₙ−1)]`" (the strokes are the notebook's, written with the multiple on the
left): for two coprime factors `u`, `v`, the power `m^LCM(C_u, C_v)` leaves remainder 1 on division by `uv`.

*Faithfulness: FAITHFUL (for two factors; Euler's theorem for each factor, as in the notebook).* -/
theorem pow_lcm_modEq_one {u v m : ℕ} (huv : Nat.Coprime u v) (hm : Nat.Coprime m (u * v)) :
    m ^ Nat.lcm u.totient v.totient ≡ 1 [MOD u * v] := by
  have hmu : Nat.Coprime m u := Nat.Coprime.coprime_mul_right_right hm
  have hmv : Nat.Coprime m v := Nat.Coprime.coprime_mul_left_right hm
  rw [← Nat.modEq_and_modEq_iff_modEq_mul huv]
  constructor
  · obtain ⟨c, hc⟩ := Nat.dvd_lcm_left u.totient v.totient
    rw [hc, pow_mul]
    simpa using (Nat.ModEq.pow_totient hmu).pow c
  · obtain ⟨c, hc⟩ := Nat.dvd_lcm_right u.totient v.totient
    rw [hc, pow_mul]
    simpa using (Nat.ModEq.pow_totient hmv).pow c

/-- **Notebook lines 3554–3558.** "Now since 2 is obviously a common factor of all terms in RHS …, hence
RHS `≤ P₁^(e₁−1)(P₁−1)·P₂^(e₂−1)(P₂−1)… = C_a`. Since HCF ≥ 2, we've `LCM = C_a/HCF ≤ C_a/2`": when both `C_u` and
`C_v` are even (that is, `u, v > 2`), their least common multiple is at most half their product.

*Faithfulness: FAITHFUL.* -/
theorem lcm_le_half {u v : ℕ} (huv : Nat.Coprime u v) (hu : 2 < u) (hv : 2 < v) :
    Nat.lcm u.totient v.totient ≤ (u * v).totient / 2 := by
  have h2 : 2 ∣ Nat.gcd u.totient v.totient :=
    Nat.dvd_gcd (Nat.totient_even hu).two_dvd (Nat.totient_even hv).two_dvd
  have hpos : 0 < Nat.gcd u.totient v.totient :=
    Nat.gcd_pos_of_pos_left _ (Nat.totient_pos.mpr (by omega))
  have hge : 2 ≤ Nat.gcd u.totient v.totient := Nat.le_of_dvd hpos h2
  have hmul : Nat.gcd u.totient v.totient * Nat.lcm u.totient v.totient = u.totient * v.totient :=
    Nat.gcd_mul_lcm _ _
  rw [Nat.totient_mul huv, Nat.le_div_iff_mul_le (by norm_num), ← hmul, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ hge

/-- **Notebook lines 3537–3560, for two coprime factors each greater than 2.** "∴ `ᵐN_a ≤ C_a/2`. Hence proved."

*Faithfulness: FAITHFUL (the notebook's argument, with the `n` prime powers gathered into two coprime
factors `u`, `v`).* -/
theorem nFn_le_half_totient {u v m : ℕ} (huv : Nat.Coprime u v) (hu : 2 < u) (hv : 2 < v)
    (hm : Nat.Coprime m (u * v)) : nFn m (u * v) ≤ (u * v).totient / 2 := by
  have h1 := pow_lcm_modEq_one huv hm
  have huv1 : 1 < u * v := by nlinarith
  have hlpos : 0 < Nat.lcm u.totient v.totient :=
    Nat.lcm_pos (Nat.totient_pos.mpr (by omega)) (Nat.totient_pos.mpr (by omega))
  have h2 : m ^ Nat.lcm u.totient v.totient % (u * v) = 1 := by
    rw [h1, Nat.mod_eq_of_lt huv1]
  exact (nFn_le hlpos h2).trans (lcm_le_half huv hu hv)

/-- **Notebook lines 3537–3538, the statement**, read with the `Pᵢ` odd: if `a` has two different odd prime
factors (and any power of 2), then `ᵐN_a ≤ C_a/2` for every `m` coprime to `a`. No primitive root modulo such
an `a` (Gauss 1801).

*Faithfulness: CORRECTED. True as stated here. As worded on the page, with 2 allowed among the `Pᵢ`, it is
false for `a = 2·pᵉ`: `not_for_twice_a_prime_power`.* -/
theorem theorem_3133 {a m p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (h12 : p₁ ≠ p₂) (ho₁ : p₁ ≠ 2)
    (ho₂ : p₂ ≠ 2) (h₁ : p₁ ∣ a) (h₂ : p₂ ∣ a) (ha : a ≠ 0) (hm : Nat.Coprime m a) :
    nFn m a ≤ a.totient / 2 := by
  -- u = the power of p₁ in a, v = the rest
  have hfac : p₁ ^ a.factorization p₁ * (a / p₁ ^ a.factorization p₁) = a :=
    Nat.ordProj_mul_ordCompl_eq_self a p₁
  have hk : 0 < a.factorization p₁ := hp₁.factorization_pos_of_dvd ha h₁
  have hcop : Nat.Coprime (p₁ ^ a.factorization p₁) (a / p₁ ^ a.factorization p₁) :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp₁ ha)
  have hp₁3 : 3 ≤ p₁ := by
    have := hp₁.two_le
    omega
  have hp₂3 : 3 ≤ p₂ := by
    have := hp₂.two_le
    omega
  have hu : 2 < p₁ ^ a.factorization p₁ := by
    have : p₁ ^ 1 ≤ p₁ ^ a.factorization p₁ := Nat.pow_le_pow_right hp₁.pos hk
    rw [pow_one] at this
    omega
  have hv : 2 < a / p₁ ^ a.factorization p₁ := by
    have hd : p₂ ∣ a / p₁ ^ a.factorization p₁ := by
      rw [← hfac] at h₂
      rcases (Nat.Prime.dvd_mul hp₂).mp h₂ with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp (hp₂.dvd_of_dvd_pow h)) (Ne.symm h12)
      · exact h
    have hpos : 0 < a / p₁ ^ a.factorization p₁ := by
      rcases Nat.eq_zero_or_pos (a / p₁ ^ a.factorization p₁) with h0 | h0
      · rw [h0, mul_zero] at hfac
        exact absurd hfac.symm ha
      · exact h0
    have := Nat.le_of_dvd hpos hd
    omega
  have h := nFn_le_half_totient (m := m) hcop hu hv (by rw [hfac]; exact hm)
  rwa [hfac] at h

/-- **The statement is false for `a = 2·pᵉ`** (which the wording on the page allows: `k = 0`, `P₁ = 2`, `e₁ = 1`,
`P₂ = p`, `n = 2`). `a = 6`, `m = 5`: `C₆ = 2`, and `⁵N₆ = 2 > 1`. (5 is a primitive root modulo 6.) -/
theorem not_for_twice_a_prime_power :
    Nat.Coprime 5 6 ∧ Nat.totient 6 = 2 ∧ nFn 5 6 = 2 ∧ ¬ (nFn 5 6 ≤ Nat.totient 6 / 2) := by
  have h6 : Nat.totient 6 = 2 := by decide
  have hn : nFn 5 6 = 2 := by
    apply le_antisymm (nFn_le (by norm_num) (by norm_num))
    have hmem := Nat.sInf_mem (s := {n : ℕ | 0 < n ∧ 5 ^ n % 6 = 1}) ⟨2, by norm_num, by norm_num⟩
    have h0 : 0 < nFn 5 6 := hmem.1
    have h1 : 5 ^ nFn 5 6 % 6 = 1 := hmem.2
    by_contra hlt
    have h1' : nFn 5 6 = 1 := by omega
    rw [h1'] at h1
    norm_num at h1
  refine ⟨by decide, h6, hn, ?_⟩
  rw [hn, h6]
  decide

/-- A check on numbers: `a = 15 = 3·5`, `C₁₅ = 8`, and every `m` coprime to 15 has `m⁴` leaving 1. -/
example : ∀ m ∈ [1, 2, 4, 7, 8, 11, 13, 14], m ^ 4 % 15 = 1 := by decide

end Rediscovery.V3.OrderBound3133
