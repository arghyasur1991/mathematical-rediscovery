import Mathlib
import Rediscovery.Volume1.Defs

/-!
# Volume 3, lines 5751–5805: "Theorem (n-function)", the n-function of a product; "Lemma 1"

Notebook: `diary/volume_3/advanced_mathematics.md` lines 5751–5805.

## What the passage does

The n-function `ᵐN_P` of Volume 1 (the least `n > 0` with `mⁿ` leaving remainder 1 on division by `P`; now
called the multiplicative order of `m` modulo `P`) is taken up for the last time.

* **"Theorem (n-function)": "If m₁, m₂ < P and ᵐ¹N_P = n₁, ᵐ²N_P = n₂, then ⁽ᵐ¹ᵐ²⁾N_P = l, where l = LCM(n₁,
  n₂)".** On the page a box at the head of the proof says **"Incomplete proof"**. The statement is **false**:
  `P = 7`, `m₁ = 2`, `m₂ = 4` have `n₁ = n₂ = 3`, and `m₁m₂ = 8` leaves remainder 1
  (`theorem_as_stated_false`).
* The proof writes `⁽ᵐ¹ᵐ²⁾N_P = l/t` and sets out to show `t = 1` in three cases, `t = F(g)`, `t = F(k₁)`,
  `t = F(k₂)`, where `g = HCF(n₁, n₂)`, `n₁ = gk₁`, `n₂ = gk₂`. Cases 2 and 3 are proved, correctly. Case 1
  breaks off. So what the page establishes is: **`t` is a factor of `g`** (`cofactor_dvd_hcf`), and in
  particular the theorem **when `n₁` and `n₂` have no common factor** (`theorem_coprime`).
* **"Lemma 1": "If ᵐN_P = n, and m^{n₂} ≡ 1 (mod P), then n = F(n₂)"**, proved by dividing `n₂` by `n`.
  Complete and correct (`lemma_1`).

Classical names: Lemma 1 is the basic property of the order of an element (Gauss, *Disquisitiones* art.
48). The coprime case of the theorem is the standard lemma "the order of a product of two commuting
elements of coprime orders is the product of the orders"; `l/g ∣ ⁽ᵐ¹ᵐ²⁾N_P ∣ l` is the general fact.

## Relation to the gaps of Volume 1

Volume 1 uses, without proof, (a) that `ᵐN_P` is a factor of `P − 1` and (b) that some `m` has
`ᵐN_P = P − 1`. Lemma 1 gives (a) at once from Fermat's little theorem (take `n₂ = P − 1`), but Volume 1's
proof of Fermat's little theorem itself rests on (a), and these pages do not prove it another way; so (a)
is not closed here. Volume 2 (line 4726, "HCF theorem") has the same lemma by a longer route. The coprime
case of the theorem is the lemma from which (b) is usually proved; the notebook does not use it for that.

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `ᵐN_P` | the n-function | `nFn m P` (`Rediscovery.V1`) |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `x ≡ 1 (mod P)` | (the notation of the last pages of this volume) | `x % P = 1` |
| `g`, `k₁`, `k₂`, `l` | `HCF(n₁,n₂)`, `n₁/g`, `n₂/g`, `LCM(n₁,n₂) = gk₁k₂` | `Nat.gcd`, …, `Nat.lcm` |
| `t` | `l` divided by the n-function of the product | `t` with `Nat.lcm n₁ n₂ = N * t` |
-/

namespace Rediscovery.V3.OrderProduct5082

open Rediscovery.V1

/-- If some number leaves remainder 1 on division by `P`, then so does 1 (that is, `P ≠ 1`). -/
theorem one_mod_of {x P : ℕ} (h : x % P = 1) : 1 % P = 1 := by
  rw [Nat.one_mod_eq_one]
  rintro rfl
  rw [Nat.mod_one] at h
  omega

/-- "`(mᵃ)ᵇ ≡ 1`" when `mᵃ ≡ 1`. -/
theorem pow_mul_mod_one {m a P : ℕ} (h : m ^ a % P = 1) (b : ℕ) : m ^ (a * b) % P = 1 := by
  rw [pow_mul, Nat.pow_mod, h, one_pow, one_mod_of h]

/-- A number with the defining properties of the n-function is the n-function. -/
theorem nFn_eq_of {m P n : ℕ} (hn0 : 0 < n) (hn : m ^ n % P = 1)
    (hmin : ∀ k, 0 < k → k < n → m ^ k % P ≠ 1) : nFn m P = n := by
  apply le_antisymm (nFn_le hn0 hn)
  by_contra hlt
  have hlt' : nFn m P < n := lt_of_not_ge hlt
  have hmem := Nat.sInf_mem (⟨n, hn0, hn⟩ : {k : ℕ | 0 < k ∧ m ^ k % P = 1}.Nonempty)
  exact hmin _ hmem.1 hlt' hmem.2

/-! ## Lemma 1 (lines 5796–5805; page 132, left) -/

/-- **Notebook lines 5796–5805, "Lemma 1"** (written over a struck-out "Side theorem"). "If ᵐN_P = n, and
m^{n₂} ≡ 1 (mod P), then n = F(n₂). Proof: ᵐN_P = n ⟹ mⁿ ≡ 1 (mod P). Also, m^{n₂} ≡ 1 (mod P). Let
n₂ = nq + r, where r < n ∴ m^{n₂} ≡ (m^{nq})·mʳ ≡ (mⁿ)^q·mʳ ≡ mʳ (mod P). ∵ r < n and n = ᵐN_P, by defⁿ, r = 0
∴ n₂ = nq ⟹ n = F(n₂)."

Stated for any `n` with the defining properties of `ᵐN_P`; `P` need not be prime.

*Faithfulness: FAITHFUL.* -/
theorem lemma_1_general {P m n n₂ : ℕ} (hn0 : 0 < n) (hn : m ^ n % P = 1)
    (hmin : ∀ k, 0 < k → k < n → m ^ k % P ≠ 1) (h2 : m ^ n₂ % P = 1) : n ∣ n₂ := by
  -- Let n₂ = nq + r, where r < n
  have hdiv := Nat.div_add_mod n₂ n
  have hr : n₂ % n < n := Nat.mod_lt _ hn0
  -- m^{n₂} ≡ (mⁿ)^q · mʳ ≡ mʳ
  have h3 : m ^ (n * (n₂ / n) + n₂ % n) % P = m ^ (n₂ % n) % P := by
    rw [pow_add, Nat.mul_mod, pow_mul_mod_one hn, one_mul, Nat.mod_mod]
  rw [hdiv] at h3
  -- ∵ r < n and n = ᵐN_P, by definition r = 0
  have hr0 : n₂ % n = 0 := by
    by_contra hne
    exact hmin _ (Nat.pos_of_ne_zero hne) hr (by rw [← h3]; exact h2)
  exact Nat.dvd_of_mod_eq_zero hr0

/-- **Lemma 1 for the n-function of Volume 1.**

*Faithfulness: FAITHFUL.* -/
theorem lemma_1 {P m n₂ : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (h2 : m ^ n₂ % P = 1) : nFn m P ∣ n₂ :=
  lemma_1_general (nFn_pos hP hm) (pow_nFn_mod hP hm)
    (fun _ hk0 hk => pow_mod_ne_one_of_lt_nFn hk0 hk) h2

/-! ## The theorem: what the page proves (lines 5751–5792; page 131) -/

/-- **Notebook lines 5756–5761.** "Let HCF(n₁, n₂) = g. Then, n₁ = gk₁, n₂ = gk₂, and l = gk₁k₂ ∴ (m₁m₂)^l =
m₁^l·m₂^l = (m₁^{gk₁})^{k₂}·(m₂^{gk₂})^{k₁} = (m₁^{n₁})^{k₂}·(m₂^{n₂})^{k₁} ≡ 1 mod P".

*Faithfulness: FAITHFUL.* -/
theorem pow_lcm_mod {P m₁ m₂ n₁ n₂ : ℕ} (h1 : m₁ ^ n₁ % P = 1) (h2 : m₂ ^ n₂ % P = 1) :
    (m₁ * m₂) ^ Nat.lcm n₁ n₂ % P = 1 := by
  obtain ⟨a, ha⟩ := Nat.dvd_lcm_left n₁ n₂
  obtain ⟨b, hb⟩ := Nat.dvd_lcm_right n₁ n₂
  have e1 : m₁ ^ Nat.lcm n₁ n₂ % P = 1 := by rw [ha]; exact pow_mul_mod_one h1 a
  have e2 : m₂ ^ Nat.lcm n₁ n₂ % P = 1 := by rw [hb]; exact pow_mul_mod_one h2 b
  rw [mul_pow, Nat.mul_mod, e1, e2, one_mul, one_mod_of h1]

/-- **Notebook line 5762.** "∴ ᵐ¹ᵐ²N_P = F(l), by definition."

*Faithfulness: FAITHFUL, DETAIL ADDED. "By definition" is Lemma 1, which the notebook writes down on the
next page.* -/
theorem nFn_mul_dvd_lcm {P m₁ m₂ : ℕ} (hP : P.Prime) (hm₁ : ¬ P ∣ m₁) (hm₂ : ¬ P ∣ m₂) :
    nFn (m₁ * m₂) P ∣ Nat.lcm (nFn m₁ P) (nFn m₂ P) :=
  lemma_1 hP (hP.not_dvd_mul hm₁ hm₂) (pow_lcm_mod (pow_nFn_mod hP hm₁) (pow_nFn_mod hP hm₂))

/-- **Notebook lines 5775–5786, Case 2.** "First, lets consider (2) ⟹ t = F(k₁) ⟹ k₁ = tq₁ ⟹ q₁ = k₁/t ∴
(m₁m₂)ⁿ = m₁ⁿ m₂ⁿ = (m₁^{l/t})(m₂^{l/t}) = (m₁^{gk₁k₂/t})(m₂^{gk₁k₂/t}) = (m₁ⁿ)·(m₂^{gk₂})^{q₁} ≡ m₁ⁿ (mod P).
Now, since n = (gk₁)(k₂/t) where gk₁ = n₁ = ᵐ¹N_P and k₂/t ∉ N (if t ≠ 1), m₁ⁿ ≢ 1 (mod P) (By lemma 1) ∴ Case
2 proved."

Here `d` is any common factor of `k₁` other than 1 (the page's `t`), and `n = g q₁ k₂`.

*Faithfulness: FAITHFUL, DETAIL ADDED. "k₂/t ∉ N" needs `k₁` and `k₂` to have no common factor, which holds
because `g` is the HCF; the page does not say so.* -/
theorem case_2 {P m₁ m₂ g k₁ k₂ d q₁ : ℕ} (hP : P.Prime) (hm₁ : ¬ P ∣ m₁) (hm₂ : ¬ P ∣ m₂)
    (h₁ : nFn m₁ P = g * k₁) (h₂ : nFn m₂ P = g * k₂) (hcop : Nat.Coprime k₁ k₂)
    (hd : k₁ = d * q₁) (hd1 : d ≠ 1) : (m₁ * m₂) ^ (g * q₁ * k₂) % P ≠ 1 := by
  intro hone
  -- m₂ⁿ = (m₂^{gk₂})^{q₁} ≡ 1
  have e2 : m₂ ^ (g * q₁ * k₂) % P = 1 := by
    rw [show g * q₁ * k₂ = g * k₂ * q₁ by ring, ← h₂]
    exact pow_mul_mod_one (pow_nFn_mod hP hm₂) q₁
  -- so (m₁m₂)ⁿ ≡ m₁ⁿ
  have e1 : m₁ ^ (g * q₁ * k₂) % P = 1 := by
    rw [mul_pow, Nat.mul_mod, e2, mul_one, Nat.mod_mod] at hone
    exact hone
  -- by Lemma 1, n₁ = gk₁ would be a factor of n = g q₁ k₂
  have hdvd := lemma_1 hP hm₁ e1
  have hpos := nFn_pos hP hm₁
  rw [h₁, hd] at hdvd hpos
  have hgq : 0 < g * q₁ := by
    rcases Nat.eq_zero_or_pos (g * q₁) with h0 | h0
    · rw [show g * (d * q₁) = d * (g * q₁) by ring, h0] at hpos
      omega
    · exact h0
  -- that is, t would be a factor of k₂
  have hdk₂ : d ∣ k₂ := by
    have h' : d * (g * q₁) ∣ k₂ * (g * q₁) := by
      rw [show d * (g * q₁) = g * (d * q₁) by ring, show k₂ * (g * q₁) = g * q₁ * k₂ by ring]
      exact hdvd
    exact Nat.dvd_of_mul_dvd_mul_right hgq h'
  exact hd1 (Nat.eq_one_of_dvd_coprimes hcop (Dvd.intro _ hd.symm) hdk₂)

/-- **Notebook line 5787: "Similarly, Case 3 can be proved."**

*Faithfulness: FAITHFUL (Case 2 with `m₁` and `m₂` exchanged).* -/
theorem case_3 {P m₁ m₂ g k₁ k₂ d q₂ : ℕ} (hP : P.Prime) (hm₁ : ¬ P ∣ m₁) (hm₂ : ¬ P ∣ m₂)
    (h₁ : nFn m₁ P = g * k₁) (h₂ : nFn m₂ P = g * k₂) (hcop : Nat.Coprime k₁ k₂)
    (hd : k₂ = d * q₂) (hd1 : d ≠ 1) : (m₁ * m₂) ^ (g * q₂ * k₁) % P ≠ 1 := by
  rw [mul_comm m₁ m₂]
  exact case_2 hP hm₂ hm₁ h₂ h₁ hcop.symm hd hd1

/-- The numbers of the proof: `n₁ = gk₁`, `n₂ = gk₂`, `l = gk₁k₂`, with `k₁`, `k₂` having no common
factor. -/
theorem hcf_decomposition {n₁ n₂ : ℕ} (h1 : 0 < n₁) :
    n₁ = Nat.gcd n₁ n₂ * (n₁ / Nat.gcd n₁ n₂) ∧ n₂ = Nat.gcd n₁ n₂ * (n₂ / Nat.gcd n₁ n₂) ∧
      Nat.Coprime (n₁ / Nat.gcd n₁ n₂) (n₂ / Nat.gcd n₁ n₂) ∧
      Nat.lcm n₁ n₂ = Nat.gcd n₁ n₂ * (n₁ / Nat.gcd n₁ n₂) * (n₂ / Nat.gcd n₁ n₂) := by
  have hg : 0 < Nat.gcd n₁ n₂ := Nat.gcd_pos_of_pos_left _ h1
  obtain ⟨k₁, hk₁⟩ := Nat.gcd_dvd_left n₁ n₂
  obtain ⟨k₂, hk₂⟩ := Nat.gcd_dvd_right n₁ n₂
  have d1 : n₁ / Nat.gcd n₁ n₂ = k₁ := Nat.div_eq_of_eq_mul_right hg hk₁
  have d2 : n₂ / Nat.gcd n₁ n₂ = k₂ := Nat.div_eq_of_eq_mul_right hg hk₂
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  have h := Nat.gcd_mul_lcm n₁ n₂
  rw [d1, d2] at hcop ⊢
  refine ⟨hk₁, hk₂, hcop, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hg
  generalize Nat.gcd n₁ n₂ = g at *
  rw [h]
  conv_lhs => rw [hk₁, hk₂]
  ring

/-- **What Cases 2 and 3 establish: `t` has no factor in common with `k₁` or with `k₂`.** If
`l = ⁽ᵐ¹ᵐ²⁾N_P · t`, a common factor `d ≠ 1` of `t` and `k₁` would give `(m₁m₂)^{l/d} ≡ 1`, against Case 2.

*Faithfulness: FAITHFUL, DETAIL ADDED. The page's three "possibilities" `t = F(g)`, `t = F(k₁)`, `t = F(k₂)`
do not exhaust the factors of `gk₁k₂` (`t = 6`, `k₁ = 2`, `k₂ = 3`). Its Case 2 argument works unchanged for
a common factor of `t` and `k₁`, and that is how it is used here.* -/
theorem cofactor_coprime {P m₁ m₂ t : ℕ} (hP : P.Prime) (hm₁ : ¬ P ∣ m₁) (hm₂ : ¬ P ∣ m₂)
    (ht : Nat.lcm (nFn m₁ P) (nFn m₂ P) = nFn (m₁ * m₂) P * t) :
    Nat.Coprime t (nFn m₁ P / Nat.gcd (nFn m₁ P) (nFn m₂ P)) ∧
      Nat.Coprime t (nFn m₂ P / Nat.gcd (nFn m₁ P) (nFn m₂ P)) := by
  obtain ⟨e1, e2, hcop, hl⟩ := hcf_decomposition (n₂ := nFn m₂ P) (nFn_pos hP hm₁)
  have hm : ¬ P ∣ m₁ * m₂ := hP.not_dvd_mul hm₁ hm₂
  have hN := pow_nFn_mod hP hm
  generalize Nat.gcd (nFn m₁ P) (nFn m₂ P) = g at *
  generalize nFn m₁ P / g = k₁ at *
  generalize nFn m₂ P / g = k₂ at *
  rw [hl] at ht
  constructor
  · -- a common factor d of t and k₁
    by_contra hnc
    have hd1 : Nat.gcd t k₁ ≠ 1 := hnc
    obtain ⟨s, hs⟩ := Nat.gcd_dvd_left t k₁
    obtain ⟨q₁, hq₁⟩ := Nat.gcd_dvd_right t k₁
    have hdpos : 0 < Nat.gcd t k₁ := by
      rcases Nat.eq_zero_or_pos (Nat.gcd t k₁) with h0 | h0
      · have hk₁ : k₁ = 0 := by rw [hq₁, h0, zero_mul]
        have := nFn_pos hP hm₁
        rw [e1, hk₁, mul_zero] at this
        omega
      · exact h0
    -- l/d = N·(t/d)
    have hexp : g * q₁ * k₂ = nFn (m₁ * m₂) P * s := by
      apply Nat.eq_of_mul_eq_mul_left hdpos
      calc Nat.gcd t k₁ * (g * q₁ * k₂) = g * (Nat.gcd t k₁ * q₁) * k₂ := by ring
        _ = g * k₁ * k₂ := by rw [← hq₁]
        _ = nFn (m₁ * m₂) P * t := ht
        _ = nFn (m₁ * m₂) P * (Nat.gcd t k₁ * s) := by rw [← hs]
        _ = Nat.gcd t k₁ * (nFn (m₁ * m₂) P * s) := by ring
    refine case_2 hP hm₁ hm₂ e1 e2 hcop hq₁ hd1 ?_
    rw [hexp]
    exact pow_mul_mod_one hN s
  · by_contra hnc
    have hd1 : Nat.gcd t k₂ ≠ 1 := hnc
    obtain ⟨s, hs⟩ := Nat.gcd_dvd_left t k₂
    obtain ⟨q₂, hq₂⟩ := Nat.gcd_dvd_right t k₂
    have hdpos : 0 < Nat.gcd t k₂ := by
      rcases Nat.eq_zero_or_pos (Nat.gcd t k₂) with h0 | h0
      · have hk₂ : k₂ = 0 := by rw [hq₂, h0, zero_mul]
        have := nFn_pos hP hm₂
        rw [e2, hk₂, mul_zero] at this
        omega
      · exact h0
    have hexp : g * q₂ * k₁ = nFn (m₁ * m₂) P * s := by
      apply Nat.eq_of_mul_eq_mul_left hdpos
      calc Nat.gcd t k₂ * (g * q₂ * k₁) = g * k₁ * (Nat.gcd t k₂ * q₂) := by ring
        _ = g * k₁ * k₂ := by rw [← hq₂]
        _ = nFn (m₁ * m₂) P * t := ht
        _ = nFn (m₁ * m₂) P * (Nat.gcd t k₂ * s) := by rw [← hs]
        _ = Nat.gcd t k₂ * (nFn (m₁ * m₂) P * s) := by ring
    refine case_3 hP hm₁ hm₂ e1 e2 hcop hq₂ hd1 ?_
    rw [hexp]
    exact pow_mul_mod_one hN s

/-- **Notebook line 5788: "That leaves us with Case 1. t = F(g)".** After Cases 2 and 3, the n-function of
the product is `l/t` with `t` a factor of `g = HCF(n₁, n₂)`.

Classical: `LCM/HCF ∣ ord(m₁m₂) ∣ LCM`.

*Faithfulness: FAITHFUL, DETAIL ADDED (see `cofactor_coprime`). This is as far as the page's proof goes.* -/
theorem cofactor_dvd_hcf {P m₁ m₂ t : ℕ} (hP : P.Prime) (hm₁ : ¬ P ∣ m₁) (hm₂ : ¬ P ∣ m₂)
    (ht : Nat.lcm (nFn m₁ P) (nFn m₂ P) = nFn (m₁ * m₂) P * t) :
    t ∣ Nat.gcd (nFn m₁ P) (nFn m₂ P) := by
  obtain ⟨c1, c2⟩ := cofactor_coprime hP hm₁ hm₂ ht
  obtain ⟨-, -, -, hl⟩ := hcf_decomposition (n₂ := nFn m₂ P) (nFn_pos hP hm₁)
  have hdvd : t ∣ Nat.gcd (nFn m₁ P) (nFn m₂ P) * (nFn m₁ P / Nat.gcd (nFn m₁ P) (nFn m₂ P))
      * (nFn m₂ P / Nat.gcd (nFn m₁ P) (nFn m₂ P)) := by
    rw [← hl, ht]
    exact Dvd.intro_left _ rfl
  exact c1.dvd_of_dvd_mul_right (c2.dvd_of_dvd_mul_right hdvd)

/-- **Notebook lines 5789–5792, Case 1 as far as it goes.** "Let g = tq ∴ (m₁m₂)ⁿ = (m₁^{qk₁k₂})(m₂^{qk₁k₂}) where
m₁^{qk₁k₂} ≢ 1 mod P, m₂^{qk₁k₂} ≢ 1 mod P." Both statements are true (for `t ≠ 1`). The proof stops here: from
two factors that are not `≡ 1` nothing follows about the product, and in `theorem_as_stated_false` the
product is `≡ 1`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the page gives no reason; it is Lemma 1 again, with `t` prime to
`k₂` and to `k₁`).* -/
theorem case_1_factors {P m₁ m₂ t q : ℕ} (hP : P.Prime) (hm₁ : ¬ P ∣ m₁) (hm₂ : ¬ P ∣ m₂)
    (ht : Nat.lcm (nFn m₁ P) (nFn m₂ P) = nFn (m₁ * m₂) P * t) (ht1 : t ≠ 1)
    (hg : Nat.gcd (nFn m₁ P) (nFn m₂ P) = t * q) :
    m₁ ^ (q * (nFn m₁ P / Nat.gcd (nFn m₁ P) (nFn m₂ P)) * (nFn m₂ P / Nat.gcd (nFn m₁ P) (nFn m₂ P))) % P ≠ 1
      ∧ m₂ ^ (q * (nFn m₁ P / Nat.gcd (nFn m₁ P) (nFn m₂ P))
        * (nFn m₂ P / Nat.gcd (nFn m₁ P) (nFn m₂ P))) % P ≠ 1 := by
  obtain ⟨c1, c2⟩ := cofactor_coprime hP hm₁ hm₂ ht
  obtain ⟨e1, e2, -, -⟩ := hcf_decomposition (n₂ := nFn m₂ P) (nFn_pos hP hm₁)
  have hpos₁ := nFn_pos hP hm₁
  have hpos₂ := nFn_pos hP hm₂
  generalize nFn m₁ P / Nat.gcd (nFn m₁ P) (nFn m₂ P) = k₁ at *
  generalize nFn m₂ P / Nat.gcd (nFn m₁ P) (nFn m₂ P) = k₂ at *
  rw [hg] at e1 e2
  constructor
  · intro h
    have hdvd := lemma_1 hP hm₁ h
    rw [e1] at hdvd hpos₁
    -- t q k₁ ∣ q k₁ k₂, so t ∣ k₂
    have hqk : 0 < q * k₁ := by
      rcases Nat.eq_zero_or_pos (q * k₁) with h0 | h0
      · rw [show t * q * k₁ = t * (q * k₁) by ring, h0] at hpos₁
        omega
      · exact h0
    have h' : t * (q * k₁) ∣ k₂ * (q * k₁) := by
      rw [show t * (q * k₁) = t * q * k₁ by ring, show k₂ * (q * k₁) = q * k₁ * k₂ by ring]
      exact hdvd
    have htk : t ∣ k₂ := Nat.dvd_of_mul_dvd_mul_right hqk h'
    exact ht1 (Nat.eq_one_of_dvd_coprimes c2 dvd_rfl htk)
  · intro h
    have hdvd := lemma_1 hP hm₂ h
    rw [e2] at hdvd hpos₂
    have hqk : 0 < q * k₂ := by
      rcases Nat.eq_zero_or_pos (q * k₂) with h0 | h0
      · rw [show t * q * k₂ = t * (q * k₂) by ring, h0] at hpos₂
        omega
      · exact h0
    have h' : t * (q * k₂) ∣ k₁ * (q * k₂) := by
      rw [show t * (q * k₂) = t * q * k₂ by ring, show k₁ * (q * k₂) = q * k₁ * k₂ by ring]
      exact hdvd
    have htk : t ∣ k₁ := Nat.dvd_of_mul_dvd_mul_right hqk h'
    exact ht1 (Nat.eq_one_of_dvd_coprimes c1 dvd_rfl htk)

/-! ## The theorem: corrected, and the counterexample -/

/-- **"Theorem (n-function)", lines 5751–5752, corrected: true when `n₁` and `n₂` have no common factor.**
Then `g = 1`, Case 1 does not arise, and `⁽ᵐ¹ᵐ²⁾N_P = n₁n₂ = LCM(n₁, n₂)`.

Classical: the order of a product of two elements of coprime orders.

*Faithfulness: CORRECTED. The statement as written is false (`theorem_as_stated_false`). With
`HCF(n₁, n₂) = 1` it is proved by the page's own argument: `(m₁m₂)^l ≡ 1`, Lemma 1, Cases 2 and 3.* -/
theorem theorem_coprime {P m₁ m₂ : ℕ} (hP : P.Prime) (hm₁ : ¬ P ∣ m₁) (hm₂ : ¬ P ∣ m₂)
    (hcop : Nat.Coprime (nFn m₁ P) (nFn m₂ P)) :
    nFn (m₁ * m₂) P = Nat.lcm (nFn m₁ P) (nFn m₂ P) ∧ nFn (m₁ * m₂) P = nFn m₁ P * nFn m₂ P := by
  obtain ⟨t, ht⟩ := nFn_mul_dvd_lcm hP hm₁ hm₂
  have htg := cofactor_dvd_hcf hP hm₁ hm₂ ht
  rw [hcop.gcd_eq_one, Nat.dvd_one] at htg
  rw [htg, mul_one] at ht
  exact ⟨ht.symm, by rw [← ht, hcop.lcm_eq_mul]⟩

/-- **The theorem as stated is false.** `P = 7`: `²N₇ = 3` (`2, 4, 1`), `⁴N₇ = 3` (`4, 2, 1`), and
`2·4 = 8` leaves remainder 1, so `⁽²·⁴⁾N₇ = 1`, not `LCM(3, 3) = 3`. Here `g = 3`, `k₁ = k₂ = 1`, `t = 3`:
Case 1, the one the page could not finish. (The notebook marks the proof "Incomplete proof".) -/
theorem theorem_as_stated_false :
    Nat.Prime 7 ∧ nFn 2 7 = 3 ∧ nFn 4 7 = 3 ∧ nFn (2 * 4) 7 = 1 ∧ Nat.lcm 3 3 = 3 := by
  refine ⟨by norm_num, ?_, ?_, ?_, by norm_num⟩
  · refine nFn_eq_of (by norm_num) (by norm_num) fun k hk0 hk => ?_
    interval_cases k <;> norm_num
  · refine nFn_eq_of (by norm_num) (by norm_num) fun k hk0 hk => ?_
    interval_cases k <;> norm_num
  · exact nFn_eq_of (by norm_num) (by norm_num) fun k hk0 hk => by omega

/-- The n-function is the multiplicative order, so the corrected theorem is the library's
`Commute.orderOf_mul_eq_mul_orderOf_of_coprime`. A check against the library; not used above. -/
theorem theorem_coprime_library {P m₁ m₂ : ℕ} (hP : P.Prime) (hm₁ : ¬ P ∣ m₁) (hm₂ : ¬ P ∣ m₂)
    (hcop : Nat.Coprime (nFn m₁ P) (nFn m₂ P)) :
    orderOf ((m₁ : ZMod P) * (m₂ : ZMod P)) = orderOf (m₁ : ZMod P) * orderOf (m₂ : ZMod P) := by
  rw [nFn_eq_orderOf hP hm₁, nFn_eq_orderOf hP hm₂] at hcop
  exact (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime hcop

end Rediscovery.V3.OrderProduct5082
