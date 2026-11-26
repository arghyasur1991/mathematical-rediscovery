import Mathlib

/-!
# Volume 3, lines 2492–2571: a sum over pairs of binomial coefficients

Notebook: `diary/volume_3/advanced_mathematics.md` lines 2492–2571 (`diary3/page57.jpg`, `page58.jpg`:
Wednesday 12 to Saturday 15 May 1999). No statement of this file changed.

## What the passage does

"If `S = Σ Σ_{0 ≤ i < j ≤ n} (i + j) f(Cᵢ, Cⱼ)`, where `Cᵢ = ⁿCᵢ` and `f` is a homogenous eqⁿ, i.e. interchange
of i and j doesn't affect the function, then `S = n Σ Σ_{0 ≤ i < j ≤ n} f(Cᵢ, Cⱼ)`."

Two proofs. The first splits the pairs into those with `i + j = n` (sum `S₁`) and the rest (`S₂`), and in
`S₂` joins the pair `(i, j)` with `(i′, j′) = (n − j, n − i)`. The "Shorter proof" applies the same
substitution to the whole sum and adds the two forms of `S`. Both are correct. This is a standard exercise
on binomial coefficients (the reflection `r ↦ n − r`); the notebook has it for an arbitrary symmetric `f`.

The **Corollary** (`(i + j)ᵐ` in place of `i + j`, giving `nᵐ`) is false for `m ≥ 2` (`corollary_false`:
`n = 2`, `m = 2`, `f = 1` gives `14`, not `12`). **It is crossed out on the page** (four slanting strokes over
its two lines): the notebook withdrew it.

On the right-hand page of `page57.jpg` three lines of an abandoned start ("Now, consider the following two
cases — Case I: ⁿ⁺¹C₂ is even …") are crossed out as well.

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `Σ Σ_{0 ≤ i < j ≤ n}` | sum over the pairs `i < j` from `0, …, n` | `∑ p ∈ pairs n`, with `p = (i, j)` |
| `Cᵢ = ⁿCᵢ` | binomial coefficient | `n.choose i` |
| "f is homogenous" | `f(a, b) = f(b, a)` (symmetric) | `hf : ∀ a b, f a b = f b a` |
| `i′ = n − j`, `j′ = n − i` | the reflected pair | `(n - p.2, n - p.1)` |
-/

namespace Rediscovery.V3.PairSum2214

open Finset

/-- The pairs `(i, j)` with `0 ≤ i < j ≤ n`: "all possible combinations of i and j taken two at a time
without repetition" (line 2497). -/
def pairs (n : ℕ) : Finset (ℕ × ℕ) := (range (n + 1) ×ˢ range (n + 1)).filter fun p => p.1 < p.2

theorem mem_pairs {n : ℕ} {p : ℕ × ℕ} : p ∈ pairs n ↔ p.1 < p.2 ∧ p.2 ≤ n := by
  simp only [pairs, mem_filter, mem_product, mem_range]
  omega

/-- **Notebook lines 2502–2507.** "For i = 0, j = 1, 2, … n; = 1, j = 2, 3, … n; …; = n − 1, j = n. Thus all
possible combination is done. No. of all possible combinations = ⁿ⁺¹C₂."

*Faithfulness: FAITHFUL, DETAIL ADDED (the count `n + (n−1) + … + 1` is summed).* -/
theorem card_pairs (n : ℕ) : (pairs n).card = (n + 1).choose 2 := by
  have h1 : (pairs n).card = ∑ i ∈ range (n + 1), (n - i) := by
    rw [pairs, card_filter, sum_product]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [← card_filter]
    have : (range (n + 1)).filter (fun j => i < j) = Ioc i n := by
      ext j
      simp only [mem_filter, mem_range, mem_Ioc]
      omega
    rw [this, Nat.card_Ioc]
  have h2 : ∑ i ∈ range (n + 1), (n - i) = ∑ i ∈ range (n + 1), i := by
    have := sum_range_reflect (fun i => i) (n + 1)
    simpa using this
  rw [h1, h2, sum_range_id, Nat.choose_two_right]

/-- The reflection `(i, j) ↦ (n − j, n − i)` maps pairs to pairs: "obviously i′ < j′ (∵ j > i)". -/
theorem reflect_mem {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ pairs n) : (n - p.2, n - p.1) ∈ pairs n := by
  rw [mem_pairs] at hp ⊢
  simp only
  omega

/-- **Notebook lines 2563–2565.** "(Σ aᵢ = Σ a_{n−i} and if i < j, n − j < n − i)": a sum over a family of
pairs that is closed under the reflection may be taken over the reflected pairs. -/
theorem sum_reflect (n : ℕ) (g : ℕ × ℕ → ℝ) (q : ℕ × ℕ → Prop) [DecidablePred q]
    (hq : ∀ p ∈ pairs n, q (n - p.2, n - p.1) ↔ q p) :
    ∑ p ∈ (pairs n).filter q, g p = ∑ p ∈ (pairs n).filter q, g (n - p.2, n - p.1) := by
  refine sum_nbij' (fun p => (n - p.2, n - p.1)) (fun p => (n - p.2, n - p.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_filter] at hp ⊢
    exact ⟨reflect_mem hp.1, (hq p hp.1).mpr hp.2⟩
  · intro p hp
    rw [mem_filter] at hp ⊢
    exact ⟨reflect_mem hp.1, (hq p hp.1).mpr hp.2⟩
  · intro p hp
    have := mem_pairs.mp (mem_filter.mp hp).1
    ext <;> simp only <;> omega
  · intro p hp
    have := mem_pairs.mp (mem_filter.mp hp).1
    ext <;> simp only <;> omega
  · intro p hp
    have := mem_pairs.mp (mem_filter.mp hp).1
    congr 1
    ext <;> simp only <;> omega

/-- **Notebook lines 2533–2537, (ii).** "(i′ + j′) f(C_{i′}, C_{j′}) = (2n − i − j) f(C_{n−j}, C_{n−i}) =
(2n − i − j) f(Cᵢ, Cⱼ) (∵ C_{n−r} = C_r and f is homogenous) ∴ (i + j) f(Cᵢ, Cⱼ) + (i′ + j′) f(C_{i′}, C_{j′}) =
2n f(Cᵢ, Cⱼ)."

*Faithfulness: FAITHFUL.* -/
theorem reflected_term {n : ℕ} (f : ℕ → ℕ → ℝ) (hf : ∀ a b, f a b = f b a) {p : ℕ × ℕ}
    (hp : p ∈ pairs n) :
    (((n - p.2) + (n - p.1) : ℕ) : ℝ) * f (n.choose (n - p.2)) (n.choose (n - p.1))
      = (2 * (n : ℝ) - ((p.1 + p.2 : ℕ) : ℝ)) * f (n.choose p.1) (n.choose p.2) := by
  have h := mem_pairs.mp hp
  rw [Nat.choose_symm (by omega : p.2 ≤ n), Nat.choose_symm (by omega : p.1 ≤ n), hf]
  congr 1
  have h1 : (n - p.2) + (n - p.1) + (p.1 + p.2) = 2 * n := by omega
  have h2 : (((n - p.2) + (n - p.1) : ℕ) : ℝ) + ((p.1 + p.2 : ℕ) : ℝ) = 2 * (n : ℝ) := by
    exact_mod_cast h1
  linarith

/-- The theorem for any family of pairs closed under the reflection. Both of the notebook's proofs are
this, for the whole set of pairs ("Shorter proof") and for the pairs with `i + j ≠ n` (first proof, `S₂`). -/
theorem pair_sum_filter (n : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ a b, f a b = f b a) (q : ℕ × ℕ → Prop)
    [DecidablePred q] (hq : ∀ p ∈ pairs n, q (n - p.2, n - p.1) ↔ q p) :
    ∑ p ∈ (pairs n).filter q, ((p.1 + p.2 : ℕ) : ℝ) * f (n.choose p.1) (n.choose p.2)
      = n * ∑ p ∈ (pairs n).filter q, f (n.choose p.1) (n.choose p.2) := by
  -- (1): S as given.  (2): S with (i, j) replaced by (n − j, n − i)
  have h2 : ∑ p ∈ (pairs n).filter q, ((p.1 + p.2 : ℕ) : ℝ) * f (n.choose p.1) (n.choose p.2)
      = ∑ p ∈ (pairs n).filter q,
          (2 * (n : ℝ) - ((p.1 + p.2 : ℕ) : ℝ)) * f (n.choose p.1) (n.choose p.2) := by
    rw [sum_reflect n (fun p => ((p.1 + p.2 : ℕ) : ℝ) * f (n.choose p.1) (n.choose p.2)) q hq]
    exact sum_congr rfl fun p hp => reflected_term f hf (mem_filter.mp hp).1
  -- adding (1) and (2): 2S = 2n Σ f
  have h3 : ∑ p ∈ (pairs n).filter q, ((p.1 + p.2 : ℕ) : ℝ) * f (n.choose p.1) (n.choose p.2)
      + ∑ p ∈ (pairs n).filter q,
          (2 * (n : ℝ) - ((p.1 + p.2 : ℕ) : ℝ)) * f (n.choose p.1) (n.choose p.2)
      = 2 * (n * ∑ p ∈ (pairs n).filter q, f (n.choose p.1) (n.choose p.2)) := by
    rw [← sum_add_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    ring
  linarith

/-- **Notebook lines 2492–2495, the theorem; lines 2561–2570, "Shorter proof".** "S = Σ Σ (i + j) f(Cᵢ, Cⱼ)
…(1) = Σ Σ (n − i + n − j) f(C_{n−j}, C_{n−i}) = Σ Σ (2n − (i + j)) f(Cᵢ, Cⱼ) …(2) … Adding (1) and (2), we
get 2S = 2n Σ Σ f(Cᵢ, Cⱼ) ⇒ S = n Σ Σ f(Cᵢ, Cⱼ). Hence the result."

*Faithfulness: FAITHFUL (the shorter proof, step for step).* -/
theorem pair_sum (n : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ a b, f a b = f b a) :
    ∑ p ∈ pairs n, ((p.1 + p.2 : ℕ) : ℝ) * f (n.choose p.1) (n.choose p.2)
      = n * ∑ p ∈ pairs n, f (n.choose p.1) (n.choose p.2) := by
  have h := pair_sum_filter n f hf (fun _ => True) (fun _ _ => Iff.rfl)
  simpa using h

/-- **Notebook lines 2515–2519, first proof, `S₁`.** "S₁ corresponds to Σ (i + j) f(Cᵢ, Cⱼ) where i + j = n
∴ S₁ = n Σ_{i+j=n} f(Cᵢ, Cⱼ)."

*Faithfulness: FAITHFUL.* -/
theorem S1 (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ p ∈ (pairs n).filter (fun p => p.1 + p.2 = n),
        ((p.1 + p.2 : ℕ) : ℝ) * f (n.choose p.1) (n.choose p.2)
      = n * ∑ p ∈ (pairs n).filter (fun p => p.1 + p.2 = n), f (n.choose p.1) (n.choose p.2) := by
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [(mem_filter.mp hp).2]

/-- **Notebook lines 2521–2548, first proof, `S₂`.** "Now, consider i′ = n − j, j′ = n − i … To the
combination i and j there exists another pair i′, j′ … Since all these pairs of i, j, i′, j′ constitute S₂
… S₂ = n Σ Σ_{i+j≠n} f(Cᵢ, Cⱼ)."

*Faithfulness: FAITHFUL, DETAIL ADDED (the pairing is done as a substitution in the sum over the pairs
with `i + j ≠ n`, which is the same set after reflection).* -/
theorem S2 (n : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ a b, f a b = f b a) :
    ∑ p ∈ (pairs n).filter (fun p => p.1 + p.2 ≠ n),
        ((p.1 + p.2 : ℕ) : ℝ) * f (n.choose p.1) (n.choose p.2)
      = n * ∑ p ∈ (pairs n).filter (fun p => p.1 + p.2 ≠ n), f (n.choose p.1) (n.choose p.2) := by
  refine pair_sum_filter n f hf (fun p => p.1 + p.2 ≠ n) fun p hp => ?_
  have := mem_pairs.mp hp
  simp only
  omega

/-- **Notebook lines 2525–2532.** "obviously i′ < j′ (∵ j > i). Also i′ ≠ i, j′ ≠ j ∴ To the combination i and
j there exists another pair i′, j′ such that i′ + j = j′ + i = n": in `S₂` the reflected pair is a different
pair. -/
theorem reflected_ne {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ pairs n) (hne : p.1 + p.2 ≠ n) :
    n - p.2 ≠ p.1 ∧ n - p.1 ≠ p.2 := by
  have := mem_pairs.mp hp
  omega

/-- **Notebook lines 2517, 2554–2555, first proof, the end.** "∴ S = S₁ + S₂ = n(Σ Σ_{0 ≤ i < j ≤ n}
f(Cᵢ, Cⱼ)). Hence, proved."

*Faithfulness: FAITHFUL (the first proof: `S = S₁ + S₂`, with `S1` and `S2`).* -/
theorem pair_sum_first_proof (n : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ a b, f a b = f b a) :
    ∑ p ∈ pairs n, ((p.1 + p.2 : ℕ) : ℝ) * f (n.choose p.1) (n.choose p.2)
      = n * ∑ p ∈ pairs n, f (n.choose p.1) (n.choose p.2) := by
  rw [← sum_filter_add_sum_filter_not (pairs n) (fun p => p.1 + p.2 = n),
    ← sum_filter_add_sum_filter_not (pairs n) (fun p => p.1 + p.2 = n)
      (fun p => f (n.choose p.1) (n.choose p.2)), mul_add, S1 n f]
  congr 1
  exact S2 n f hf

/-- An instance (not on the page): `f(a, b) = ab`, `n = 3`. The pairs give
`1·3 + 2·3 + 3·1 + 3·9 + 4·3 + 5·3 = 66 = 3·(3 + 3 + 1 + 9 + 3 + 3)`. -/
theorem example_three :
    ∑ p ∈ pairs 3, (p.1 + p.2) * (Nat.choose 3 p.1 * Nat.choose 3 p.2) = 66 ∧
      ∑ p ∈ pairs 3, Nat.choose 3 p.1 * Nat.choose 3 p.2 = 22 := by
  decide

/-- **Notebook lines 2558–2559, "Corollary", crossed out on the page.** "If S = Σ Σ (i + j)ᵐ f(Cᵢ, Cⱼ) then
S = nᵐ Σ Σ f(Cᵢ, Cⱼ)."

**False** for `m ≥ 2`. With `n = 2`, `m = 2`, `f = 1`: the pairs are `(0,1), (0,2), (1,2)`, the left side is
`1 + 4 + 9 = 14` and the right side is `2²·3 = 12`. (The reflection sends `(i + j)ᵐ` to `(2n − i − j)ᵐ`, and
`sᵐ + (2n − s)ᵐ = 2nᵐ` only for `m ≤ 1`.) -/
theorem corollary_false :
    ∑ p ∈ pairs 2, (p.1 + p.2) ^ 2 = 14 ∧ 2 ^ 2 * ∑ _p ∈ pairs 2, 1 = 12 := by
  decide

end Rediscovery.V3.PairSum2214
