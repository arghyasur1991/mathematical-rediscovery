import Mathlib

/-!
# Volume 3, lines 5646–5679: "Chapter-16. A specific problem", finding balls of a different weight with a balance

Notebook: `diary/volume_3/advanced_mathematics.md` lines 5646–5679.

## What the passage does

"Suppose there n physically indistinguishable balls, out of which m₁ balls each have weight W₁ and m₂
balls have weight W₂, such that W₁ > W₂. n = m₁ + m₂. You are given a physical balance and nothing else. How
many minimum no. of weighing is needed to separate the balls in different weight groups, assuming worst
case scenario? We will denote t(n, m₁) as the no. of weighing required."

Three statements: I. `t(n, m₁) = t(n, m₂)`; II. `t(n, 1) = [log₂ n]`, "as can be proved by induction";
III. `t(n, 0) = t(n, n) = 0`.

The proof of II describes a procedure, **halving**: put half of the balls on each pan (leaving one out if
their number is odd), keep the heavier half, repeat. The induction shows, correctly, that this procedure
takes `[log₂ n]` weighings in the worst case (`halving_eq_log`). It does **not** show that no procedure
does better, and that is false: a weighing has three outcomes, so dividing into three groups finds the
heavy ball among `n` in `⌈log₃ n⌉` weighings. For `n = 8`: `[log₂ 8] = 3`, and two weighings suffice (3
against 3, then 1 against 1). So II is right as a count for the halving procedure, and wrong as "minimum
no. of weighing" from `n = 8` on (`minimum_is_log_three`, `eight`).

## The model used for "a procedure"

`Solvable k n`: the one heavy ball can be found among `n` candidates in at most `k` weighings, where a
weighing puts `a` candidates on each pan: the heavy ball is then among the `a` on the left, the `a` on the
right, or the `n − 2a` left out. (Weighing unequal numbers, or adding balls known to be light, gives no
more.) The halving procedure is the choice `a = [n/2]`.

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `[log₂ n]` | whole part of the logarithm | `Nat.log 2 n` |
| `t(n, 1)` as computed by the proof | weighings used by halving | `halving n` |
| `t(n, 1)` as defined ("minimum") | least `k` with `Solvable k n` | `Solvable k n ↔ n ≤ 3 ^ k` |
-/

namespace Rediscovery.V3.Weighing5001

/-- **Notebook lines 5658–5674, the procedure of the proof.** "For n = 2m, we will divide the balls into
two equal parts of m each … The part which weighs more has the ball with weight W₁. This contributes to 1
weighing. Then we will find the defective ball in t(m, 1) steps … for n = 2m + 1, we will take out one ball
and continue the first step for remaining 2m balls." The number of weighings it uses in the worst case. -/
def halving (n : ℕ) : ℕ := if n ≤ 1 then 0 else 1 + halving (n / 2)
decreasing_by omega

theorem halving_of_le_one {n : ℕ} (h : n ≤ 1) : halving n = 0 := by
  rw [halving]
  simp only [h, ↓reduceIte]

theorem halving_of_one_lt {n : ℕ} (h : 1 < n) : halving n = 1 + halving (n / 2) := by
  have h' : ¬ n ≤ 1 := by omega
  rw [halving]
  simp only [h', ↓reduceIte]

/-- **Notebook lines 5666–5669.** "Now, t(m, 1) = [log₂ m] ∴ t(2m, 1) = 1 + [log₂ m] = [1 + log₂ m] = [log₂
2m]".

*Faithfulness: FAITHFUL.* -/
theorem log_two_mul {m : ℕ} (hm : 1 ≤ m) : Nat.log 2 (2 * m) = 1 + Nat.log 2 m := by
  rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega), add_comm]

/-- **Notebook line 5675.** "Now for m ≥ 1, [log₂ (2m+1)] = [log₂ 2m]".

*Faithfulness: FAITHFUL, DETAIL ADDED (stated without reason: `2m + 1` is not a power of 2).* -/
theorem log_two_mul_add_one {m : ℕ} (hm : 1 ≤ m) : Nat.log 2 (2 * m + 1) = Nat.log 2 (2 * m) := by
  rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega : 2 ≤ 2 * m + 1),
    Nat.log_of_one_lt_of_le (by norm_num) (by omega : 2 ≤ 2 * m)]
  congr 2
  omega

/-- **Notebook lines 5652–5678, statement II as the proof establishes it.** "t(n, 1) = [log₂ n], as can be
proved by induction. Proof: For n = 1, this is trivial. Let the result be true for n = m. Then, for n = 2m
… Hence it is also true for n = 2m. Now, for n = 2m + 1 … Hence, the result is true for n = 2m + 1 also.
Since it is true for 1, it is also true for 2, 3 and hence for 4, 5, 6, 7 and so on."

The halving procedure uses `[log₂ n]` weighings.

*Faithfulness: FAITHFUL (the notebook's induction, from `m` to `2m` and `2m + 1`), as a statement about the
procedure. As a statement about the least number of weighings it is `CORRECTED` below.* -/
theorem halving_eq_log (n : ℕ) (hn : 1 ≤ n) : halving n = Nat.log 2 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge 1 n with h | h
    · -- n = 2m or n = 2m + 1 with m ≥ 1
      obtain ⟨m, hm⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
      have hm1 : 1 ≤ m := by omega
      have hdiv : n / 2 = m := by omega
      rw [halving_of_one_lt h, hdiv, ih m (by omega) hm1]
      rcases hm with rfl | rfl
      · rw [log_two_mul hm1]
      · rw [log_two_mul_add_one hm1, log_two_mul hm1]
    · have h1 : n = 1 := by omega
      subst h1
      rw [halving_of_le_one le_rfl, Nat.log_one_right]

/-! ## Is it the minimum? -/

/-- The heavy ball can be found among `n` candidates in at most `k` weighings (see the header). -/
inductive Solvable : ℕ → ℕ → Prop
  | done (k n : ℕ) (h : n ≤ 1) : Solvable k n
  | weigh (k n a : ℕ) (ha : 2 * a ≤ n) (h1 : Solvable k a) (h2 : Solvable k (n - 2 * a)) :
      Solvable (k + 1) n

/-- More weighings allowed is no harm. -/
theorem Solvable.mono {k n : ℕ} (h : Solvable k n) : ∀ {k' : ℕ}, k ≤ k' → Solvable k' n := by
  induction h with
  | done k n h => exact fun _ => Solvable.done _ n h
  | weigh k n a ha _ _ ih1 ih2 =>
    intro k' hk
    obtain ⟨j, rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
    exact Solvable.weigh j n a ha (ih1 (by omega)) (ih2 (by omega))

/-- The notebook's halving procedure is a procedure in this sense. -/
theorem halving_solvable (n : ℕ) : Solvable (halving n) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge 1 n with h | h
    · rw [halving_of_one_lt h, add_comm]
      exact Solvable.weigh _ n (n / 2) (by omega) (ih (n / 2) (by omega))
        (Solvable.done _ _ (by omega))
    · exact Solvable.done _ n h

/-- Each weighing has three outcomes: `k` weighings cannot tell more than `3ᵏ` candidates apart. -/
theorem Solvable.le_pow {k n : ℕ} (h : Solvable k n) : n ≤ 3 ^ k := by
  induction h with
  | done k n h => exact h.trans (Nat.one_le_pow _ _ (by norm_num))
  | weigh k n a ha _ _ ih1 ih2 =>
    rw [pow_succ]
    omega

/-- Dividing into three nearly equal groups: `3ᵏ` candidates can be handled in `k` weighings. -/
theorem solvable_of_le_pow : ∀ (k n : ℕ), n ≤ 3 ^ k → Solvable k n := by
  intro k
  induction k with
  | zero => exact fun n h => Solvable.done 0 n (by simpa using h)
  | succ k ih =>
    intro n h
    rw [pow_succ] at h
    exact Solvable.weigh k n ((n + 1) / 3) (by omega) (ih _ (by omega)) (ih _ (by omega))

/-- **Statement II, corrected.** The least number of weighings that finds one heavy ball among `n` is the
least `k` with `n ≤ 3ᵏ`, that is `⌈log₃ n⌉`, not `[log₂ n]`.

Classical: the counterfeit-coin problem with a known heavier coin.

*Faithfulness: CORRECTED.* -/
theorem minimum_is_log_three (k n : ℕ) : Solvable k n ↔ n ≤ 3 ^ k :=
  ⟨Solvable.le_pow, solvable_of_le_pow k n⟩

/-- **The first `n` at which statement II fails as a minimum: `n = 8`.** Halving takes `[log₂ 8] = 3`
weighings; two are enough (3 against 3; then 1 against 1 among three, or among the two left out); one is
not. For `n ≤ 7` the two counts agree. -/
theorem eight : halving 8 = 3 ∧ Nat.log 2 8 = 3 ∧ Solvable 2 8 ∧ ¬ Solvable 1 8 := by
  refine ⟨?_, ?_, (minimum_is_log_three 2 8).mpr (by norm_num), fun h => ?_⟩
  · rw [halving_eq_log 8 (by norm_num)]
    exact Nat.log_pow (by norm_num) 3
  · exact Nat.log_pow (by norm_num) 3
  · have := h.le_pow
    omega

/-- For `n ≤ 7` halving is as good as any procedure. -/
theorem halving_optimal_up_to_seven {n : ℕ} (h1 : 1 ≤ n) (h7 : n ≤ 7) {k : ℕ} (hk : Solvable k n) :
    halving n ≤ k := by
  have hle := hk.le_pow
  rw [halving_eq_log n h1]
  have ha : Nat.log 2 n < 3 := Nat.log_lt_of_lt_pow (by omega) (by norm_num; omega)
  rcases k with _ | _ | k
  · have h1' : n ≤ 1 := by simpa using hle
    have : Nat.log 2 n < 1 := Nat.log_lt_of_lt_pow (by omega) (by norm_num; omega)
    omega
  · have h3 : n ≤ 3 := by simpa using hle
    have : Nat.log 2 n < 2 := Nat.log_lt_of_lt_pow (by omega) (by norm_num; omega)
    omega
  · omega

/-- **Notebook line 5679, statement III.** "t(n, 0) = t(n, n) = 0, as is obvious": with no ball, or one
candidate, nothing is to be found. (In the model only the case of one heavy ball is represented.) -/
theorem no_weighing_needed : Solvable 0 0 ∧ Solvable 0 1 :=
  ⟨Solvable.done 0 0 (by norm_num), Solvable.done 0 1 le_rfl⟩

end Rediscovery.V3.Weighing5001
