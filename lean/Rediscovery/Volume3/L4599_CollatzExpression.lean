import Mathlib

/-!
# Volume 3, lines 5185–5207: "Ch-14 contd.", a second expression for the terms of the `3a + 1` sequence

Notebook: `diary/volume_3/advanced_mathematics.md` lines 5185–5207.

## What the passage does

Chapter 14 (lines 4807–4888, another file) states the "Proposition (Unsolved)" that the rule `a → a/2`
(`a` even), `a → 3a + 1` (`a` odd) always reaches 1. **That proposition is the Collatz conjecture (1937),
an open problem; it is not stated as a theorem here, and nothing below depends on it.** The earlier pages
wrote the sequence from odd term to odd term. Here every step is one term:

  `T₁ = a`, `T_n = (3T_{n−1} + 1)/2` if `T_{n−1}` is odd, `T_{n−1}/2` if `T_{n−1}` is even,

and with `f_{n−1} = ^{T_{n−1}}R₂` (1 for odd, 0 for even, a Boolean function in the sense of Chapter 15) the
two cases become one formula, `T_n = T_{n−1}(f_{n−1} + 1/2) + f_{n−1}/2`. Unrolled:

  `T_n = (a·3^m + f₁·3^{m₁} + f₂·2·3^{m₂} + … + f_{n−1}·2^{n−2}·3^{m_{n−1}}) / 2^{n−1}`,

where `m_k` is the number of odd terms after `T_k` and `m ≥ m₁ ≥ … ≥ m_{n−1} = 0`. All of this is correct, and
exact. The passage ends "To be contd." and draws no conclusion from the formula.

## Notation

Indices here start at 0: the notebook's `T₁, T₂, …` are `T a 0, T a 1, …`, and its `f_k` is `f a (k − 1)`.

| Notebook | Meaning | Lean |
|---|---|---|
| `T_n` | the sequence | `T a n` (a natural number) |
| `f_n = ^{T_n}R₂` | remainder of `T_n` on division by 2 | `f a n` |
| `m_k` | "the no. of odd terms" from a given place on | `oddCount a k n` (odd terms among `T a k, …, T a (n−1)`) |
-/

namespace Rediscovery.V3.Collatz4599

open Finset

/-- **Notebook lines 5188–5190.** One step: `(3t + 1)/2` if `t` is odd, `t/2` if `t` is even. -/
def step (t : ℕ) : ℕ := if t % 2 = 1 then (3 * t + 1) / 2 else t / 2

/-- **Notebook line 5188.** "Here T₁ = a, and T_n = (3T_{n−1}+1)/2 if ^{T_{n−1}}R₂ = 1; T_{n−1}/2, if
^{T_{n−1}}R₂ = 0." -/
def T (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n + 1 => step (T a n)

/-- **Notebook line 5192.** "where f_{n−1} = ^{T_{n−1}}R₂". -/
def f (a n : ℕ) : ℕ := T a n % 2

/-- `m_k`, the number of odd terms among `T a k, …, T a (n − 1)`. -/
def oddCount (a k n : ℕ) : ℕ := #{i ∈ Ico k n | T a i % 2 = 1}

/-- **Notebook lines 5191–5192.** "= f_{n−1}((3T_{n−1}+1)/2) + (1 − f_{n−1})(T_{n−1}/2) where f_{n−1} =
^{T_{n−1}}R₂ = T_{n−1}(f_{n−1} + 1/2) + f_{n−1}/2".

*Faithfulness: FAITHFUL.* -/
theorem step_formula (t : ℕ) :
    (step t : ℚ) = (t % 2 : ℕ) * ((3 * t + 1) / 2) + (1 - (t % 2 : ℕ)) * (t / 2) ∧
      (step t : ℚ) = t * ((t % 2 : ℕ) + 1 / 2) + (t % 2 : ℕ) / 2 := by
  unfold step
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · obtain ⟨c, rfl⟩ : ∃ c, t = 2 * c := ⟨t / 2, by omega⟩
    simp only [h]
    rw [show 2 * c / 2 = c by omega]
    push_cast
    constructor <;> ring
  · obtain ⟨c, rfl⟩ : ∃ c, t = 2 * c + 1 := ⟨t / 2, by omega⟩
    simp only [h, ↓reduceIte]
    rw [show (3 * (2 * c + 1) + 1) / 2 = 3 * c + 2 by omega]
    push_cast
    constructor <;> ring

/-- The recurrence in the notebook's one-line form. -/
theorem T_succ (a n : ℕ) : (T a (n + 1) : ℚ) = T a n * (f a n + 1 / 2) + f a n / 2 :=
  (step_formula (T a n)).2

/-- **Notebook lines 5194–5196.** "By induction we can prove that T_n = T₁(f₁ + 1/2)(f₂ + 1/2)…(f_{n−1} + 1/2)
+ f_{n−1}/2 + (f_{n−2}/2)(f_{n−1} + 1/2) + … + (f₁/2)(f₂ + 1/2)…(f_{n−1} + 1/2)."

*Faithfulness: FAITHFUL (the induction is carried out).* -/
theorem unrolled (a n : ℕ) :
    (T a n : ℚ) = a * ∏ i ∈ range n, ((f a i : ℚ) + 1 / 2)
      + ∑ k ∈ range n, (f a k : ℚ) / 2 * ∏ i ∈ Ico (k + 1) n, ((f a i : ℚ) + 1 / 2) := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    rw [T_succ, ih, prod_range_succ, sum_range_succ, Ico_self, prod_empty, add_mul, sum_mul]
    have e : ∀ k ∈ range n, (f a k : ℚ) / 2 * ∏ i ∈ Ico (k + 1) (n + 1), ((f a i : ℚ) + 1 / 2)
        = (f a k : ℚ) / 2 * (∏ i ∈ Ico (k + 1) n, ((f a i : ℚ) + 1 / 2)) * ((f a n : ℚ) + 1 / 2) := by
      intro k hk
      have hk' := mem_range.mp hk
      rw [prod_Ico_succ_top (by omega), mul_assoc]
    rw [sum_congr rfl e]
    ring

/-- **Notebook lines 5197–5198.** "Now, since f₁ = f₂ = … f_{n−1} = 1 or 0 ∴ Π_{i=k}^{n−1}(f_i + 1/2) =
3^{m_k}/2^{n−k}, where m_k ≤ n − k".

*Faithfulness: FAITHFUL, DETAIL ADDED (each factor is `3/2` or `1/2`).* -/
theorem prod_factor (a k n : ℕ) :
    ∏ i ∈ Ico k n, ((f a i : ℚ) + 1 / 2) = 3 ^ oddCount a k n / 2 ^ (n - k) := by
  have e : ∀ i ∈ Ico k n, ((f a i : ℚ) + 1 / 2) = (if T a i % 2 = 1 then 3 else 1) / 2 := by
    intro i _
    unfold f
    rcases Nat.mod_two_eq_zero_or_one (T a i) with h | h <;> rw [h] <;> norm_num
  rw [prod_congr rfl e, prod_div_distrib, prod_const, Nat.card_Ico, prod_ite, prod_const, prod_const_one,
    mul_one]
  rfl

/-- "where m_k ≤ n − k". -/
theorem oddCount_le (a k n : ℕ) : oddCount a k n ≤ n - k := by
  unfold oddCount
  calc #{i ∈ Ico k n | T a i % 2 = 1} ≤ #(Ico k n) := card_filter_le _ _
    _ = n - k := Nat.card_Ico k n

/-- **Notebook line 5205.** "Such that, m ≥ m₁ ≥ … ≥ m_{n−1} = 0."

*Faithfulness: FAITHFUL.* -/
theorem oddCount_antitone (a n : ℕ) {j k : ℕ} (h : j ≤ k) : oddCount a k n ≤ oddCount a j n ∧ oddCount a n n = 0 := by
  constructor
  · exact card_le_card (filter_subset_filter _ (Ico_subset_Ico_left h))
  · simp [oddCount]

/-- **Notebook lines 5203–5206.** "∴ T_n = T₁·3^m/2^{n−1} + f₁·3^{m₁}/2^{n−1} + f₂·3^{m₂}/2^{n−2} + … +
f_{n−1}·3^{m_{n−1}}/2 … = (a·3^m + f₁·3^{m₁} + f₂·2·3^{m₂} + … + f_{n−1}·2^{n−2}·3^{m_{n−1}}) / 2^{n−1}."

Stated without the division, in whole numbers: `2ⁿ·T a n = a·3^m + Σ_k f_k·2ᵏ·3^{m_k}`, with `m` the number of
odd terms among the first `n` and `m_k` the number after the `k`-th.

*Faithfulness: FAITHFUL.* -/
theorem closed_form (a n : ℕ) :
    2 ^ n * T a n = a * 3 ^ oddCount a 0 n
      + ∑ k ∈ range n, f a k * 2 ^ k * 3 ^ oddCount a (k + 1) n := by
  have h := unrolled a n
  rw [range_eq_Ico, prod_factor a 0 n, ← range_eq_Ico, Nat.sub_zero] at h
  have e : ∀ k ∈ range n, (f a k : ℚ) / 2 * ∏ i ∈ Ico (k + 1) n, ((f a i : ℚ) + 1 / 2)
      = ((f a k * 2 ^ k * 3 ^ oddCount a (k + 1) n : ℕ) : ℚ) / 2 ^ n := by
    intro k hk
    have hk' := mem_range.mp hk
    rw [prod_factor a (k + 1) n]
    have hp : (2 : ℚ) ^ n = 2 ^ k * 2 * 2 ^ (n - (k + 1)) := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    rw [hp]
    push_cast
    field_simp
  rw [sum_congr rfl e, ← sum_div, ← mul_div_assoc, ← add_div] at h
  have h2 : (2 : ℚ) ^ n * T a n = a * 3 ^ oddCount a 0 n
      + ∑ k ∈ range n, ((f a k * 2 ^ k * 3 ^ oddCount a (k + 1) n : ℕ) : ℚ) := by
    rw [h]
    field_simp
  exact_mod_cast h2

/-- A check of the closed form: `a = 7` gives `7, 11, 17, 26, 13`; after four steps three terms are odd,
and `2⁴·13 = 7·3³ + 3² + 2·3 + 4`. -/
theorem example_seven : T 7 4 = 13 ∧ 2 ^ 4 * 13 = 7 * 3 ^ 3 + 1 * 3 ^ 2 + 2 * 3 ^ 1 + 4 * 3 ^ 0 := by
  refine ⟨by decide, by norm_num⟩

end Rediscovery.V3.Collatz4599
