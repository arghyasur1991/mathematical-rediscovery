import Mathlib

/-!
# Volume 3, lines 3177–3191: "Theorem (Not mine but proof is mine)": the sum over the factors of a multiplicative function

Notebook: `diary/volume_3/advanced_mathematics.md` lines 3177–3191. Scan `diary3/page71.jpg` (Monday 14 /
Tuesday 15 June 1999), read.

The notebook marks the statement as a known theorem and the proof as its own. The statement is the standard
one: if `f` is multiplicative, so is `F(n) = Σ_{d | n} f(d)` (in modern terms, the Dirichlet product of a
multiplicative function with the constant 1).

A footnote at the head of the left-hand page, belongs to the hypothesis `f(mn) = f(m) f(n)*`: "\* m, n must be
coprime to satisfy the condition."

| Notebook | Lean |
|---|---|
| `Σ_{d \| n} f(d)` | `∑ d ∈ n.divisors, f d` |
| "`m, n` relatively prime" | `Nat.Coprime m n` |
-/

namespace Rediscovery.V3.DivisorSum2827

open Finset

/-- **Notebook lines 3177–3191.** "Theorem (Not mine but proof is mine). If `f(n)` is a function of `n ∈ N`,
such that `f(mn) = f(m) f(n)`\*, i.e. `f` is a multiplicative function, then `F(n) = Σ_{d|n} f(d)` is also
multiplicative."

The notebook's proof: "Let `m, n` be two relatively prime nos. …
`F(m) F(n) = Σ_{d|m} f(d) Σ_{d|n} f(d) = Σ_{d₁|m, d₂|n} f(d₁) f(d₂) = Σ_{d₁|m, d₂|n} f(d₁ d₂)` (∵
`f(x) f(y) = f(xy)`). Now `d₁ | m`, `d₂ | n` ⇒ `d₁ d₂ | mn`. Since all possible combinations of `d₁, d₂` are
present in summation, `d₁ d₂` explores all the factors of `mn`. If `d = d₁ d₂`, then RHS
`= Σ_{d|mn} f(d) = F(mn)`."

*Faithfulness: FAITHFUL, DETAIL ADDED. Two things are left unsaid on the page and are supplied: `d₁` and `d₂`
are coprime (so that `f(d₁) f(d₂) = f(d₁ d₂)` may be used), and each factor of `mn` arises from exactly one
pair (so that no term is counted twice).* -/
theorem divisor_sum_multiplicative {R : Type*} [CommSemiring R] (f : ℕ → R)
    (hf : ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) {m n : ℕ} (hmn : Nat.Coprime m n) :
    (∑ d ∈ m.divisors, f d) * (∑ d ∈ n.divisors, f d) = ∑ d ∈ (m * n).divisors, f d := by
  -- F(m) F(n) = Σ_{d₁|m} Σ_{d₂|n} f(d₁) f(d₂)
  rw [Finset.sum_mul_sum]
  -- = Σ f(d₁ d₂), because a factor of m and a factor of n are coprime
  have h1 : ∀ d₁ ∈ m.divisors, ∀ d₂ ∈ n.divisors, f d₁ * f d₂ = f (d₁ * d₂) := by
    intro d₁ h₁ d₂ h₂
    exact (hf d₁ d₂ (Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors h₁)
      (Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors h₂) hmn))).symm
  rw [Finset.sum_congr rfl fun d₁ h₁ => Finset.sum_congr rfl fun d₂ h₂ => h1 d₁ h₁ d₂ h₂]
  -- "d₁ d₂ explores all the factors of mn", each exactly once
  rw [← Finset.sum_product', Nat.divisors_mul, Finset.mul_def,
    Finset.sum_image hmn.mul_injOn_divisors]

/-- An instance: the sum of the factors, which Volume 2 computes (lines 3514–3528), is multiplicative. -/
theorem sum_of_factors_multiplicative {m n : ℕ} (hmn : Nat.Coprime m n) :
    (∑ d ∈ m.divisors, d) * (∑ d ∈ n.divisors, d) = ∑ d ∈ (m * n).divisors, d :=
  divisor_sum_multiplicative (fun d => d) (fun _ _ _ => rfl) hmn

/-- The footnote is needed in the conclusion too: for `m = n = 2` (not coprime) and `f = 1`,
`F(2)·F(2) = 4` but `F(4) = 3`. -/
example : (∑ _d ∈ (2 : ℕ).divisors, 1) * (∑ _d ∈ (2 : ℕ).divisors, 1) ≠ ∑ _d ∈ (2 * 2 : ℕ).divisors, 1 := by
  decide

end Rediscovery.V3.DivisorSum2827
