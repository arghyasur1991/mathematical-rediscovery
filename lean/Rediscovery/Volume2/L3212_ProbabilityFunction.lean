import Mathlib
import Rediscovery.Volume1.Ch4_Sec8_9_PrimeCapacity
import Rediscovery.Volume2.L1910_RelationalDefs

/-!
# Volume 2, lines 3666–3895: "Probability Function (Sequel of cond. fⁿ)"

Notebook: `diary/volume_2/raw_research_notebook.md` lines 3666–3895. This is the last topic of the part of the
notebook that was written front to back.

The note of line 3780 reads "`P(x ∈ Q) = Σ_{n=0}^{∞} P(x·(10ⁿ − 1) ∈ Z)`" (with "`P(x ∈ R) =`" struck out); it
is a heuristic and is not formalized.

## What the "probability function" is

For a relation `R` and finite sets `A`, `B`, the notebook defines

`(R_f)_{A×B} = n((A × B) ∩ R) / (n(A) · n(B))`:

the fraction of the pairs `(x, y)`, `x ∈ A`, `y ∈ B`, that are related. In modern terms it is the
probability of `R` under the uniform distribution on `A × B` (classical, or Laplace, probability); with one
set, `(R_f)_A = n(A ∩ R)/n(A)`; for an infinite set of whole numbers, the limit of that ratio (natural
density).

Why "sequel of conditional functions": when `A` and `B` have one element each, the value is `1` if the two
are related and `0` if not. The notebook calls this the *determinant function* again, the name it gave in
"Relations / Conditions" (line 2275) to the number that turns a condition into arithmetic. **The convention
is reversed here**: at line 2364 the determinant function is `0` for a true relation and `1` for a false
one; here it is `1` for true (`Pf_singleton_eq_one_sub`). With it the conditional `A ? n : m` is the
"probability equation" `m + P(A)·(n − m)` (`probability_equation_is_conditional`), and a count is a sum of
determinant functions ("a very important formula", line 3894).

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `x R y`, `R = {(x, y) : x R y}` | a relation | `R : α → β → Prop` |
| `n(A)` | number of elements of `A` | `A.card` |
| `(R_f)_{A×B}`, also `R_f`, `f_R`, `P(R)` | the probability function | `Pf R A B` |
| `(R_f)_A`, `P(A) = n(A)/n(S)` | the same with one set | `Pf1 R A` |
| `(x R y)_f`, `(x ∈ B)_f` | determinant function: the case of one-element sets | `Pf R {x} {y}`, `Pf1 (· ∈ B) {x}` |
| `R₁ ∪ R₂`, `R₁ ‖ R₂` | either relation holds | `fun x y => R₁ x y ∨ R₂ x y` |
| `R₁ && R₂` | both hold | `fun x y => R₁ x y ∧ R₂ x y` |
| `Rᶜ`, `R̄` | the complementary relation | `fun x y => ¬ R x y` |
| `C_n` | coprime tendency (Volume 1, Chapter 4): Euler's totient | `Rediscovery.V1.Ch4.C n` |
| `P_n` | prime tendency (prime capacity) of `n`: the number of primes up to `n` | `Rediscovery.V1.Ch4.primeCapacity n` |
| `a % b` | remainder; the notebook takes `x % 0 = x` (line 3876) | `a % b` (the same convention) |

The values are rational numbers (`ℚ`); a ratio with denominator `0` is `0` in Lean, which is why a few
results below need no "non-empty" condition.
-/

open Finset Filter Topology

namespace Rediscovery.V2.Probability

/-! ## The definition (lines 3669–3679) -/

section Defs

variable {α β : Type*}

/-- **Notebook lines 3675–3679.** "we shall define the probability function (R_f)_{A×B} such that this fⁿ is
the probability of the members of set A to be related in R with the members of set B … Mathematically,
(R_f)_{A×B} = n((A × B) ∩ R)/n(A × B) = n((A × B) ∩ R)/(n(A) · n(B))". -/
def Pf (R : α → β → Prop) [∀ x y, Decidable (R x y)] (A : Finset α) (B : Finset β) : ℚ :=
  (((A ×ˢ B).filter fun p => R p.1 p.2).card : ℚ) / ((A.card : ℚ) * B.card)

/-- **Notebook lines 3699–3701.** "Sometimes when set B is absent, R is not a relation set but a single
member set then (R_f)_A is defined as the probability of the members of set A to be a member of R.
Obviously, (R_f)_A = n(A ∩ R)/n(A)". -/
def Pf1 (R : α → Prop) [DecidablePred R] (A : Finset α) : ℚ := ((A.filter R).card : ℚ) / A.card

variable (R : α → β → Prop) [∀ x y, Decidable (R x y)] (A : Finset α) (B : Finset β)

/-- The value is fixed by the number of related pairs. -/
theorem Pf_eq_of_card {k : ℕ} (h : ((A ×ˢ B).filter fun p => R p.1 p.2).card = k) :
    Pf R A B = (k : ℚ) / ((A.card : ℚ) * B.card) := by
  unfold Pf
  rw [h]

/-- Relations that agree on `A × B` have the same probability function. -/
theorem Pf_congr {R' : α → β → Prop} [∀ x y, Decidable (R' x y)]
    (h : ∀ x ∈ A, ∀ y ∈ B, (R x y ↔ R' x y)) : Pf R A B = Pf R' A B := by
  unfold Pf
  congr 3
  exact Finset.filter_congr fun p hp => h p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2

/-- **Notebook lines 3681–3689, "Special case".** "If n(A) = n(B) = 1, ∴ A and B has only one element each,
say x and y respectively. ∴ A × B = {(x, y)} ∴ (A × B) ∩ R = {(x, y)} if x R y, else (A × B) ∩ R = φ.
∴ n((A × B) ∩ R) = 0 or 1 ∴ (R_f)_{(x,y)} = 0 if x R̸ y; = 1, if x R y. This is when the probability function
is called determinant function f."

*Faithfulness: FAITHFUL.* -/
theorem Pf_singleton (x : α) (y : β) : Pf R {x} {y} = if R x y then 1 else 0 := by
  unfold Pf
  rw [Finset.singleton_product_singleton, Finset.filter_singleton]
  by_cases h : R x y <;> simp [h]

/-- **The convention has changed.** In "Relations / Conditions" (line 2364: "R_f = 0 corresponds to truth
value and R_f = 1 corr. to false value") the determinant function of a true relation is `0`. Here it is
`1`. The two are complements of each other. The notebook does not remark on the change. -/
theorem Pf_singleton_eq_one_sub (x : α) (y : β) :
    Pf R {x} {y} = 1 - (Rediscovery.V2.Relational.Rf (R x y) : ℚ) := by
  rw [Pf_singleton]
  by_cases h : R x y
  · rw [ite_eq_left h, Rediscovery.V2.Relational.Rf_of_true h, sub_zero]
  · rw [ite_eq_right h, Rediscovery.V2.Relational.Rf_of_false h, sub_self]

/-- **Notebook line 3695.** "It is obvious that 0 ≤ f ≤ 1": the lower bound.

*Faithfulness: STATEMENT ONLY ("obvious").* -/
theorem Pf_nonneg : 0 ≤ Pf R A B := by
  unfold Pf
  positivity

/-- **Notebook line 3695.** "It is obvious that 0 ≤ f ≤ 1": the upper bound (the related pairs are among
the `n(A) · n(B)` pairs).

*Faithfulness: STATEMENT ONLY ("obvious").* -/
theorem Pf_le_one : Pf R A B ≤ 1 := by
  unfold Pf
  apply div_le_one_of_le₀ _ (by positivity)
  have h := (Finset.card_filter_le (A ×ˢ B) fun p => R p.1 p.2).trans_eq (Finset.card_product A B)
  exact_mod_cast h

/-- **Notebook line 3696.** "f = 0 when no element of A can be related in R with any element of B." (And
only then.)

*Faithfulness: STATEMENT ONLY.* -/
theorem Pf_eq_zero_iff : Pf R A B = 0 ↔ ∀ x ∈ A, ∀ y ∈ B, ¬ R x y := by
  unfold Pf
  constructor
  · intro h x hx y hy hR
    have hmem : (x, y) ∈ (A ×ˢ B).filter fun p => R p.1 p.2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hR⟩
    have h1 : 0 < ((A ×ˢ B).filter fun p => R p.1 p.2).card := Finset.card_pos.mpr ⟨_, hmem⟩
    have h2 : 0 < A.card := Finset.card_pos.mpr ⟨x, hx⟩
    have h3 : 0 < B.card := Finset.card_pos.mpr ⟨y, hy⟩
    have : (0 : ℚ) < (((A ×ˢ B).filter fun p => R p.1 p.2).card : ℚ) / ((A.card : ℚ) * B.card) := by
      positivity
    exact this.ne' h
  · intro h
    have : (A ×ˢ B).filter (fun p => R p.1 p.2) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun p hp =>
        h p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
    rw [this]
    simp

/-- **Notebook line 3697.** "f = 1, when all elements of A can be related in R with all elements of B." (And
only then; `A` and `B` not empty.)

*Faithfulness: STATEMENT ONLY.* -/
theorem Pf_eq_one_iff (hA : A.Nonempty) (hB : B.Nonempty) :
    Pf R A B = 1 ↔ ∀ x ∈ A, ∀ y ∈ B, R x y := by
  unfold Pf
  have hden : ((A.card : ℚ) * B.card) ≠ 0 := by
    have h2 := Finset.card_pos.mpr hA
    have h3 := Finset.card_pos.mpr hB
    positivity
  rw [div_eq_one_iff_eq hden]
  have hcard : ((A.card : ℚ) * B.card) = ((A ×ˢ B).card : ℚ) := by
    rw [Finset.card_product]
    push_cast
    rfl
  rw [hcard, Nat.cast_inj, Finset.card_filter_eq_iff]
  constructor
  · intro h x hx y hy
    exact h (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)
  · intro h p hp
    exact h p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2

/-- **Notebook line 3698.** "In all other cases, 0 < f < 1."

*Faithfulness: STATEMENT ONLY.* -/
theorem Pf_strictly_between (hA : A.Nonempty) (hB : B.Nonempty) (h1 : ∃ x ∈ A, ∃ y ∈ B, R x y)
    (h2 : ∃ x ∈ A, ∃ y ∈ B, ¬ R x y) : 0 < Pf R A B ∧ Pf R A B < 1 := by
  constructor
  · refine lt_of_le_of_ne (Pf_nonneg R A B) fun h => ?_
    obtain ⟨x, hx, y, hy, hR⟩ := h1
    exact (Pf_eq_zero_iff R A B).mp h.symm x hx y hy hR
  · refine lt_of_le_of_ne (Pf_le_one R A B) fun h => ?_
    obtain ⟨x, hx, y, hy, hR⟩ := h2
    exact hR ((Pf_eq_one_iff R A B hA hB).mp h x hx y hy)

end Defs

/-! ## Infinite sets: the limit (lines 3702–3719) -/

/-- The number of even whole numbers below `x` is `⌈x/2⌉`. -/
theorem card_even_range (x : ℕ) : ((range x).filter Even).card = (x + 1) / 2 := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : Even x
    · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp), ih]
      obtain ⟨k, rfl⟩ := h
      omega
    · rw [ite_eq_right h, ih]
      obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp h
      omega

/-- **Notebook lines 3709–3717.** "for e.g. if R = {x : x ∈ W, x is even} and A = {x : x ∈ W} … (R_f)_A can
be obtained by letting n(A) = x ⇒ Obviously, in x elements, no. of even nos. = x/2 ∴ n(A ∩ R) = x/2 when
n(A) = x": exact when `x` is even.

*Faithfulness: FAITHFUL for even `x` (for odd `x` the count is `(x+1)/2`, which does not change the
limit).* -/
theorem even_half (m : ℕ) (hm : 0 < m) : Pf1 Even (range (2 * m)) = 1 / 2 := by
  unfold Pf1
  rw [card_even_range, Finset.card_range, show (2 * m + 1) / 2 = m by omega]
  have : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

/-- **Notebook lines 3707–3719.** "Cases, R_f ≠ 0 and can be determined by taking the limit of n(A ∩ R)/n(A)
when n(A) → ∞. Mathematically, (R_f)_A = lt_{n(A)→∞} n(A ∩ R)/n(A) … ∴ (R_f)_A = lt_{x→∞} (x/2)/x =
lt_{x→∞} 1/2 = 1/2 = 0.5". In modern terms: the natural density of the even numbers is `1/2`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the count for odd `x` is `(x+1)/2`; the limit is taken over all
`x`).* -/
theorem even_density : Tendsto (fun x : ℕ => ((Pf1 Even (range x) : ℚ) : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hupper : Tendsto (fun x : ℕ => (1 / 2 : ℝ) + (1 / 2) / (x : ℝ)) atTop (𝓝 (1 / 2 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 / 2))
  rw [add_zero] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with x hx
    unfold Pf1
    rw [card_even_range, Finset.card_range]
    have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
    have h2 : (x : ℝ) ≤ 2 * (((x + 1) / 2 : ℕ) : ℝ) := by
      have : x ≤ 2 * ((x + 1) / 2) := by omega
      exact_mod_cast this
    push_cast
    rw [le_div_iff₀ hxpos]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with x hx
    unfold Pf1
    rw [card_even_range, Finset.card_range]
    have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
    have h2 : 2 * (((x + 1) / 2 : ℕ) : ℝ) ≤ (x : ℝ) + 1 := by
      have : 2 * ((x + 1) / 2) ≤ x + 1 := by omega
      exact_mod_cast this
    push_cast
    rw [div_le_iff₀ hxpos]
    have : ((1 / 2 : ℝ) + 1 / 2 / (x : ℝ)) * x = x / 2 + 1 / 2 := by
      field_simp
    linarith

/-! ## Properties (lines 3721–3767) -/

section Properties

variable {α β : Type*} (A : Finset α) (B : Finset β)

/-- **Notebook lines 3724–3726, property 1.** "If R = R₁ ∪ R₂, (R_f)_C = n(C ∩ (R₁ ∪ R₂))/n(C) =
[n(C ∩ R₁) + n(C ∩ R₂) − n(C ∩ R₁ ∩ R₂)]/n(C)".

*Faithfulness: FAITHFUL.* -/
theorem property_1 (R₁ R₂ : α → β → Prop) [∀ x y, Decidable (R₁ x y)] [∀ x y, Decidable (R₂ x y)] :
    Pf (fun x y => R₁ x y ∨ R₂ x y) A B
      = Pf R₁ A B + Pf R₂ A B - Pf (fun x y => R₁ x y ∧ R₂ x y) A B := by
  classical
  unfold Pf
  rw [← add_div, ← sub_div]
  congr 1
  have h := Finset.card_union_add_card_inter ((A ×ˢ B).filter fun p => R₁ p.1 p.2)
    ((A ×ˢ B).filter fun p => R₂ p.1 p.2)
  rw [← Finset.filter_or, ← Finset.filter_and] at h
  have h' := congrArg (fun n : ℕ => (n : ℚ)) h
  push_cast at h'
  linarith

/-- **Notebook lines 3729–3732, property 2.** "If R = R₁ ∪ R₂ ∪ … ∪ Rₙ and R₁, R₂, …, Rₙ are mutually
exclusive, then (R_f)_C = [n(C ∩ R₁) + … + n(C ∩ Rₙ)]/n(C) = (R₁f)_C + (R₂f)_C + … + (Rₙf)_C".

*Faithfulness: FAITHFUL.* -/
theorem property_2 {ι : Type*} [DecidableEq α] [DecidableEq β] (s : Finset ι)
    (R : ι → α → β → Prop) [∀ i x y, Decidable (R i x y)]
    (hexcl : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x y, ¬ (R i x y ∧ R j x y)) :
    Pf (fun x y => ∃ i ∈ s, R i x y) A B = ∑ i ∈ s, Pf (R i) A B := by
  unfold Pf
  rw [← Finset.sum_div]
  congr 1
  have hbi : ((A ×ˢ B).filter fun p => ∃ i ∈ s, R i p.1 p.2)
      = s.biUnion fun i => (A ×ˢ B).filter fun p => R i p.1 p.2 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hp, i, hi, hR⟩
      exact ⟨i, hi, hp, hR⟩
    · rintro ⟨i, hi, hp, hR⟩
      exact ⟨hp, i, hi, hR⟩
  rw [hbi, Finset.card_biUnion]
  · push_cast
    rfl
  · intro i hi j hj hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact hexcl i hi j hj hij p.1 p.2 ⟨(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2⟩

/-- **Notebook lines 3734–3736, the corollary.** "Corr: If R₁ ∪ R₂ … ∪ Rₙ = R_u then (Σ R_if)_C = 1 or
n(C ∩ R₁) + n(C ∩ R₂) + … + n(C ∩ Rₙ) = n(C)": mutually exclusive relations that together always hold have
probability functions adding up to 1.

*Faithfulness: FAITHFUL (property 2 with the universal relation, whose value is 1).* -/
theorem property_2_corollary {ι : Type*} [DecidableEq α] [DecidableEq β] (s : Finset ι)
    (R : ι → α → β → Prop) [∀ i x y, Decidable (R i x y)] (hA : A.Nonempty) (hB : B.Nonempty)
    (hexcl : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x y, ¬ (R i x y ∧ R j x y))
    (hall : ∀ x ∈ A, ∀ y ∈ B, ∃ i ∈ s, R i x y) : ∑ i ∈ s, Pf (R i) A B = 1 := by
  rw [← property_2 A B s R hexcl]
  exact (Pf_eq_one_iff _ A B hA hB).mpr hall

/-- **Notebook lines 3738–3748, the example.** "let R₁ = {(x, y) : x = y}, R₂ = {(x, y) : x > y},
R₃ = {(x, y) : x < y} … let A = {1, 2, 3, 4, 5}, B = {2, 4, 6, 8, 10} ∴ (R₁f)_C = 2/25 = 0.08,
(R₂f)_C = 4/25 = 0.16, (R₃f)_C = 19/25 = 0.76. Obviously (R₁f)_C + (R₂f)_C + (R₃f)_C = 1 = (R_u)_f".

*Faithfulness: FAITHFUL (counted).* -/
theorem example_values :
    Pf (fun x y : ℕ => x = y) {1, 2, 3, 4, 5} {2, 4, 6, 8, 10} = 2 / 25
      ∧ Pf (fun x y : ℕ => x > y) {1, 2, 3, 4, 5} {2, 4, 6, 8, 10} = 4 / 25
      ∧ Pf (fun x y : ℕ => x < y) {1, 2, 3, 4, 5} {2, 4, 6, 8, 10} = 19 / 25 := by
  have hA : (({1, 2, 3, 4, 5} : Finset ℕ).card : ℚ) = 5 := by norm_num
  have hB : (({2, 4, 6, 8, 10} : Finset ℕ).card : ℚ) = 5 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [Pf_eq_of_card _ _ _ (k := 2) (by decide), hA, hB]
    norm_num
  · rw [Pf_eq_of_card _ _ _ (k := 4) (by decide), hA, hB]
    norm_num
  · rw [Pf_eq_of_card _ _ _ (k := 19) (by decide), hA, hB]
    norm_num

variable (R : α → β → Prop) [∀ x y, Decidable (R x y)]

/-- **Notebook lines 3752–3753.** "(R_f)_{A×B} can be obtained using determinant function considering one
element each from the sets A and B. Mathematically, (R_f)_{A×B} = n((A × B) ∩ R)/(n(A) · n(B)) =
[Σ_{i=1}^{n(A)} Σ_{j=1}^{n(B)} (A_i R B_j)_f]/(n(A) · n(B))".

*Faithfulness: FAITHFUL.* -/
theorem Pf_eq_sum_determinant :
    Pf R A B = (∑ x ∈ A, ∑ y ∈ B, Pf R {x} {y}) / ((A.card : ℚ) * B.card) := by
  have h : (((A ×ˢ B).filter fun p => R p.1 p.2).card : ℚ) = ∑ x ∈ A, ∑ y ∈ B, Pf R {x} {y} := by
    rw [Finset.natCast_card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => (Pf_singleton R x y).symm
  unfold Pf at h ⊢
  rw [h]

/-- **Notebook lines 3755–3756.** "Note: R̄ ⊆ A × B ∴ P(R) = n(R)/(n(A) · n(B))": for a relation given as a
set of pairs inside `A × B`.

*Faithfulness: FAITHFUL.* -/
theorem Pf_of_subset [DecidableEq α] [DecidableEq β] (S : Finset (α × β)) (h : S ⊆ A ×ˢ B) :
    Pf (fun x y => (x, y) ∈ S) A B = (S.card : ℚ) / ((A.card : ℚ) * B.card) := by
  unfold Pf
  congr 2
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr h]

/-- **Notebook line 3765, rule 3.** "P(R₁ᶜ) = 1 − P(R₁)" (`A`, `B` not empty).

*Faithfulness: STATEMENT ONLY (listed without proof).* -/
theorem rule_3 (hA : A.Nonempty) (hB : B.Nonempty) : Pf (fun x y => ¬ R x y) A B = 1 - Pf R A B := by
  unfold Pf
  have hden : ((A.card : ℚ) * B.card) ≠ 0 := by
    have h2 := Finset.card_pos.mpr hA
    have h3 := Finset.card_pos.mpr hB
    positivity
  have h := Finset.card_filter_add_card_filter_not (s := A ×ˢ B) (fun p => R p.1 p.2)
  rw [Finset.card_product] at h
  have h' := congrArg (fun n : ℕ => (n : ℚ)) h
  push_cast at h'
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hden]
  linarith

/-- **Notebook line 3767, rule 4.** "P((R₁ ‖ … ‖ Rₙ)ᶜ) = P(R₁ᶜ && … && Rₙᶜ)" (De Morgan's law for
relations).

*Faithfulness: STATEMENT ONLY (listed without proof).* -/
theorem rule_4 {ι : Type*} (s : Finset ι) (R : ι → α → β → Prop) [∀ i x y, Decidable (R i x y)] :
    Pf (fun x y => ¬ ∃ i ∈ s, R i x y) A B = Pf (fun x y => ∀ i ∈ s, ¬ R i x y) A B :=
  Pf_congr _ A B fun x _ y _ => by
    constructor
    · intro h i hi hR
      exact h ⟨i, hi, hR⟩
    · rintro h ⟨i, hi, hR⟩
      exact h i hi hR

/-- **Notebook lines 3758–3759, rule 1.** "P(R₁ && R₂ && … && Rₙ) where R₁, …, Rₙ are mutually independent
events = P(R₁) · … · P(Rₙ)". For two relations this is the definition of independence, recorded here as a
definition; `independent_of_separate` shows a case in which it holds. -/
def Independent (R₁ R₂ : α → β → Prop) [∀ x y, Decidable (R₁ x y)] [∀ x y, Decidable (R₂ x y)]
    (A : Finset α) (B : Finset β) : Prop :=
  Pf (fun x y => R₁ x y ∧ R₂ x y) A B = Pf R₁ A B * Pf R₂ A B

/-- A condition on `x` alone and a condition on `y` alone: the probability that both hold is the product.
(Not in the notebook; the simplest case in which rule 1 holds.) -/
theorem independent_of_separate (S : α → Prop) (T : β → Prop) [DecidablePred S] [DecidablePred T] :
    Pf (fun x y => S x ∧ T y) A B = Pf1 S A * Pf1 T B := by
  unfold Pf Pf1
  rw [Finset.filter_product, Finset.card_product]
  push_cast
  rw [mul_div_mul_comm]

/-- **Notebook line 3761, rule 2, for two relations.** "P(R₁ ‖ R₂ ‖ … ‖ Rₙ) = 1 − (1 − P(R₁))(1 − P(R₂)) …
(1 − P(Rₙ))", for two independent relations. The notebook states the independence only for rule 1; without
it rule 2 is false (`rule_2_needs_independence`).

*Faithfulness: STATEMENT ONLY (the notebook lists the rule without derivation; the condition is added;
proved from property 1 and rule 1).* -/
theorem rule_2_two (R₁ R₂ : α → β → Prop) [∀ x y, Decidable (R₁ x y)] [∀ x y, Decidable (R₂ x y)]
    (h : Independent R₁ R₂ A B) :
    Pf (fun x y => R₁ x y ∨ R₂ x y) A B = 1 - (1 - Pf R₁ A B) * (1 - Pf R₂ A B) := by
  rw [property_1, h]
  ring

/-- **Notebook line 3761, rule 2, for any number of relations.** The route the list of rules suggests:
by rule 3 pass to the complement, by rule 4 that is "none of them holds", by rule 1 (for the complementary
relations, which must be independent) that is a product, by rule 3 again each factor is `1 − P(Rᵢ)`.

*Faithfulness: STATEMENT ONLY (the notebook gives the rule without derivation; the independence condition
is stated here).* -/
theorem rule_2 {ι : Type*} (s : Finset ι) (R : ι → α → β → Prop) [∀ i x y, Decidable (R i x y)]
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hind : Pf (fun x y => ∀ i ∈ s, ¬ R i x y) A B = ∏ i ∈ s, Pf (fun x y => ¬ R i x y) A B) :
    Pf (fun x y => ∃ i ∈ s, R i x y) A B = 1 - ∏ i ∈ s, (1 - Pf (R i) A B) := by
  have h3 := rule_3 A B (fun x y => ∃ i ∈ s, R i x y) hA hB
  rw [rule_4, hind] at h3
  rw [Finset.prod_congr rfl (fun i _ => rule_3 A B (R i) hA hB)] at h3
  linarith

end Properties

/-- **Rule 2 needs independence.** Take `A = {0, 1}`, `B = {0}` and `R₁ = R₂ =` "`x = 0`". Then
`P(R₁) = P(R₂) = P(R₁ ‖ R₂) = 1/2`, but `1 − (1 − 1/2)(1 − 1/2) = 3/4`. -/
theorem rule_2_needs_independence :
    Pf (fun x _ : ℕ => x = 0 ∨ x = 0) {0, 1} {0}
      ≠ 1 - (1 - Pf (fun x _ : ℕ => x = 0) {0, 1} {0}) * (1 - Pf (fun x _ : ℕ => x = 0) {0, 1} {0}) := by
  rw [Pf_eq_of_card _ _ _ (k := 1) (by decide), Pf_eq_of_card _ _ _ (k := 1) (by decide)]
  norm_num

/-! ## The probability equation (lines 3769–3806) -/

/-- **Notebook lines 3769–3776.** "Now consider the equation: k = a + P(R) · (b − a) … If P(R) is 0, i.e.
R = φ, k = a. and if P(R) = 1, i.e. R ⊇ A × B, k = b."

*Faithfulness: FAITHFUL.* -/
theorem probability_equation_ends (a b : ℚ) : a + 0 * (b - a) = a ∧ a + 1 * (b - a) = b := by
  constructor <;> ring

/-- **Notebook lines 3777–3778.** "In values of P(R) in (0, 1), k ∈ (a, b) if a < b and k ∈ (b, a) if
a > b. Thus a and b are the extreme possible values of k and the interval [a, b] or [b, a] is called the
general range interval of k."

*Faithfulness: STATEMENT ONLY (stated without proof; one line each way).* -/
theorem probability_equation_between {a b p : ℚ} (h0 : 0 < p) (h1 : p < 1) :
    (a < b → a < a + p * (b - a) ∧ a + p * (b - a) < b)
      ∧ (b < a → b < a + p * (b - a) ∧ a + p * (b - a) < a) := by
  refine ⟨fun h => ⟨by nlinarith, by nlinarith⟩, fun h => ⟨by nlinarith, by nlinarith⟩⟩

/-- **Notebook lines 3784–3800.** "let S contain only 1 element but the element is not a constant but a
variable … S = {x} … Let the A be defined as 'x belongs to B' … P(A) = n(B ∩ S)/n(S) … = n(B ∩ {x}) =
(x ∈ B)_f = 0 or 1. Thus for an elementary variable sample space P(A) is same as the determinant function
of B".

*Faithfulness: FAITHFUL.* -/
theorem Pf1_singleton {α : Type*} (R : α → Prop) [DecidablePred R] (x : α) :
    Pf1 R {x} = if R x then 1 else 0 := by
  unfold Pf1
  rw [Finset.filter_singleton]
  by_cases h : R x <;> simp [h]

/-- The complement, with one set: `P(Aᶜ) = 1 − P(A)`. -/
theorem Pf1_not {α : Type*} (R : α → Prop) [DecidablePred R] {A : Finset α} (hA : A.Nonempty) :
    Pf1 (fun x => ¬ R x) A = 1 - Pf1 R A := by
  unfold Pf1
  have hden : (A.card : ℚ) ≠ 0 := by
    have := Finset.card_pos.mpr hA
    positivity
  have h := Finset.card_filter_add_card_filter_not (s := A) R
  have h' := congrArg (fun n : ℕ => (n : ℚ)) h
  push_cast at h'
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hden]
  linarith

/-- **Notebook lines 3803–3806.** "∴ f(A) = m + P(A) · (n − m) … (i) (is called a probability eqⁿ)
= m(1 − P(A)) + n P(A) = m P(Aᶜ) + n P(A) = m P(Ā) + n P(A)".

*Faithfulness: FAITHFUL.* -/
theorem probability_equation_forms {α : Type*} (R : α → Prop) [DecidablePred R] {A : Finset α}
    (hA : A.Nonempty) (m n : ℚ) :
    m + Pf1 R A * (n - m) = m * (1 - Pf1 R A) + n * Pf1 R A
      ∧ m + Pf1 R A * (n - m) = m * Pf1 (fun x => ¬ R x) A + n * Pf1 R A := by
  rw [Pf1_not R hA]
  constructor <;> ring

/-- **The probability equation of one variable element is the conditional of the earlier chapter.** With
`S = {x}`: `m + P(A)(n − m)` is `n` if `x ∈ B` and `m` if not, that is, `(x ∈ B) ? n : m` in the notation
of "Relations / Conditions". This is the sense of the heading "(Sequel of cond. fⁿ)". (Not stated in this
form by the notebook.) -/
theorem probability_equation_is_conditional {α : Type*} [DecidableEq α] (B : Finset α) (x : α)
    (m n : ℚ) : m + Pf1 (· ∈ B) {x} * (n - m) = if x ∈ B then n else m := by
  rw [Pf1_singleton]
  by_cases h : x ∈ B <;> simp [h]

/-! ## Illustrations with the coprime tendency and the prime tendency (lines 3820–3840) -/

open Rediscovery.V1.Ch4 in
/-- **Notebook lines 3821–3824, 3829.** "We know coprime tendency of n is no. of relatively prime nos. of n
less than n. Now if S is a set of all natural nos. from 1 to n and A is an event such that 'HCF of x and n
is 1', x ∈ S, then obviously, C_n = n(A) = (n(A)/n(S)) · n(S) = P(A) · n (∵ n(S) = n) … This is of the form
k = m P(A) + n P(Aᶜ) where k = C_n, m = n and n = 0."

*Faithfulness: FAITHFUL.* -/
theorem coprime_tendency_eq (n : ℕ) (hn : 0 < n) :
    (C n : ℚ) = Pf1 (fun x => Nat.Coprime x n) (Icc 1 n) * n := by
  unfold Pf1
  rw [C_eq_card_Icc, Nat.card_Icc, Nat.add_sub_cancel]
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- For `n ≥ 3`: of the numbers `1, …, n`, the two numbers `1` and `n − 1` are coprime to `n`, `n` is not,
and the rest are `2, …, n − 2`. -/
theorem card_coprime_split (n : ℕ) (hn : 3 ≤ n) :
    ((Icc 1 n).filter fun x => Nat.Coprime x n).card
      = 2 + ((Icc 2 (n - 2)).filter fun x => Nat.Coprime x n).card := by
  have hset : Icc 1 n = insert 1 (insert (n - 1) (insert n (Icc 2 (n - 2)))) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1 : Nat.Coprime 1 n := Nat.coprime_one_left n
  have h2 : Nat.Coprime (n - 1) n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp
  have h3 : ¬ Nat.Coprime n n := by
    rw [Nat.coprime_self]
    omega
  rw [hset, Finset.filter_insert, ite_eq_left h1, Finset.filter_insert, ite_eq_left h2, Finset.filter_insert,
    ite_eq_right h3, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
  · omega
  · simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    omega

open Rediscovery.V1.Ch4 in
/-- **Notebook lines 3830–3831.** "Again since we know, 1 and n−1 are always coprime to n, hence if we define
S as the set of natural nos. from 2 to n−2, then C_n = 2 + P(A)(n − 3)". For `n ≥ 3` (for `n = 2` the
numbers `1` and `n − 1` are the same number).

*Faithfulness: FAITHFUL, DETAIL ADDED (the condition `n ≥ 3`).* -/
theorem coprime_tendency_eq_two_add (n : ℕ) (hn : 3 ≤ n) :
    (C n : ℚ) = 2 + Pf1 (fun x => Nat.Coprime x n) (Icc 2 (n - 2)) * (n - 3) := by
  unfold Pf1
  rw [C_eq_card_Icc, card_coprime_split n hn, Nat.card_Icc, show n - 2 + 1 - 2 = n - 3 by omega]
  push_cast
  rcases Nat.eq_or_lt_of_le hn with h | h
  · subst h
    simp
  · have h3 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by
      rw [Nat.cast_sub hn]
      norm_num
    have hne : (n : ℚ) - 3 ≠ 0 := by
      have : (3 : ℚ) < n := by exact_mod_cast h
      linarith
    rw [h3]
    field_simp

open Rediscovery.V1.Ch4 in
/-- **Another form of line 3831**. From `C_n = 2 + P(A)(n − 3)`:
`C_n = 2 (P(A) + P(Aᶜ)) + P(A)(n − 3) = 2 P(Aᶜ) + (n − 1) P(A)`, the form `k = m P(A) + n P(Aᶜ)` with
`m = n − 1` and `n = 2`. For `n ≥ 4` (so that `S` is not empty). The notebook's own line is
`coprime_tendency_form_page`.

*Faithfulness: not a diary result.* -/
theorem coprime_tendency_form (n : ℕ) (hn : 4 ≤ n) :
    (C n : ℚ) = 2 * Pf1 (fun x => ¬ Nat.Coprime x n) (Icc 2 (n - 2))
      + (n - 1) * Pf1 (fun x => Nat.Coprime x n) (Icc 2 (n - 2)) := by
  have hne : (Icc 2 (n - 2)).Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_refl 2, by omega⟩⟩
  rw [coprime_tendency_eq_two_add n (by omega), Pf1_not _ hne]
  ring

open Rediscovery.V1.Ch4 in
/-- **Notebook lines 3832–3833 as the page has them.** "or `C_n + 1 = 3 P(Aᶜ) + n · P(A)`. Here `k = C_n + 1`,
`m = n`, `n = 3`."

One more than the line before, `C_n = 2 + P(A)(n − 3)`: `C_n + 1 = 3 (1 − P(A)) + n P(A)`.

*Faithfulness: FAITHFUL.* -/
theorem coprime_tendency_form_page (n : ℕ) (hn : 4 ≤ n) :
    (C n : ℚ) + 1 = 3 * Pf1 (fun x => ¬ Nat.Coprime x n) (Icc 2 (n - 2))
      + n * Pf1 (fun x => Nat.Coprime x n) (Icc 2 (n - 2)) := by
  have hne : (Icc 2 (n - 2)).Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_refl 2, by omega⟩⟩
  rw [coprime_tendency_eq_two_add n (by omega), Pf1_not _ hne]
  ring

open Rediscovery.V1.Ch4 in
open Rediscovery.V1.Ch4 in
/-- **Notebook lines 3837–3840.** "Similarly Prime tendency of n can be given by P_n = P(P ∩ S) · n where P
is the set of prime nos. and S is the set of natural nos. from 1 to n."

*Faithfulness: FAITHFUL.* -/
theorem prime_tendency_eq (n : ℕ) (hn : 0 < n) :
    (primeCapacity n : ℚ) = Pf1 Nat.Prime (Icc 1 n) * n := by
  unfold Pf1 primeCapacity
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-! ## The set of remainders: Euclid's algorithm as a "variable set" (lines 3858–3891) -/

/-- **Notebook lines 3859–3867.** "Consider the set A such that A = {0, A₁, A₂, …, Aₙ} … Here dependency fⁿ
(D_f) of A_m, m ≥ 2 is A_m = A_{m−2} % A_{m−1} … (i)": the sequence of remainders of Euclid's algorithm.
`E a b m` is the notebook's `A_{m+1}` with `A₁ = a`, `A₂ = b`. -/
def E (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | (m + 2) => E a b m % E a b (m + 1)

@[simp] theorem E_zero (a b : ℕ) : E a b 0 = a := rfl
@[simp] theorem E_one (a b : ℕ) : E a b 1 = b := rfl
theorem E_add_two (a b m : ℕ) : E a b (m + 2) = E a b m % E a b (m + 1) := rfl

/-- **Notebook lines 3870–3878.** "Now let's take a particular case A₁ = 21, A₂ = 12 … ∴ A₃ = A₁ % A₂ = 9,
A₄ = A₂ % A₃ = 3, A₅ = A₃ % A₄ = 0. But 0 is already been included in A. … Also, A₆ = A₈ = … = A_{2m} = 3 and
A₇ = A₉ = … = A_{2m+1} = 0 which are already present. ∴ A = {0, 21, 12, 9, 3}".

Note `A₆ = A₄ % A₅ = 3 % 0 = 3`: the notebook takes the remainder on division by `0` to be the number
itself, which is also Lean's convention.

*Faithfulness: FAITHFUL (computed).* -/
theorem example_21_12 :
    E 21 12 2 = 9 ∧ E 21 12 3 = 3 ∧ E 21 12 4 = 0 ∧ E 21 12 5 = 3 ∧ E 21 12 6 = 0 ∧ E 21 12 7 = 3
      ∧ E 21 12 8 = 0 := by
  decide

/-- The highest common factor of two consecutive terms never changes. -/
theorem gcd_E (a b : ℕ) (m : ℕ) : Nat.gcd (E a b m) (E a b (m + 1)) = Nat.gcd a b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [E_add_two, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
    exact ih

/-- The terms decrease until one of them is `0`. -/
theorem exists_E_eq_zero (a b : ℕ) : ∃ m, E a b (m + 1) = 0 := by
  have key : ∀ k m, E a b (m + 1) ≤ k → ∃ j, E a b (j + 1) = 0 := by
    intro k
    induction k with
    | zero =>
      intro m hm
      exact ⟨m, Nat.le_zero.mp hm⟩
    | succ k ih =>
      intro m hm
      by_cases h0 : E a b (m + 1) = 0
      · exact ⟨m, h0⟩
      · have hlt : E a b (m + 2) < E a b (m + 1) := by
          rw [E_add_two]
          exact Nat.mod_lt _ (Nat.pos_of_ne_zero h0)
        have hsame : E a b (m + 1 + 1) = E a b (m + 2) := rfl
        exact ih (m + 1) (by omega)
  exact key (E a b 1) 0 le_rfl

/-- **Notebook line 3879.** "We can easily see that every time A_{d_A} is the HCF of A₁ and A₂": the last
term before the `0` is the highest common factor. In modern terms: Euclid's algorithm (Elements VII.2).

*Faithfulness: STATEMENT ONLY ("we can easily see", from the one example). Proved from
`HCF(x, y) = HCF(y % x, x)` (library).* -/
theorem last_term_is_hcf (a b : ℕ) : ∃ m, E a b (m + 1) = 0 ∧ E a b m = Nat.gcd a b := by
  obtain ⟨m, hm⟩ := exists_E_eq_zero a b
  refine ⟨m, hm, ?_⟩
  have h := gcd_E a b m
  rwa [hm, Nat.gcd_zero_right] at h

/-- **Notebook lines 3876–3877.** "Also, A₆ = A₈ = … = A_{2m} = 3 and A₇ = A₉ = … = A_{2m+1} = 0 which are
already present": after the first `0` the sequence repeats the highest common factor and `0` for ever.

*Faithfulness: FAITHFUL, DETAIL ADDED (for any start, by induction).* -/
theorem E_after_zero (a b m : ℕ) (hm : E a b (m + 1) = 0) (j : ℕ) :
    E a b (m + 2 * j) = E a b m ∧ E a b (m + 2 * j + 1) = 0 := by
  induction j with
  | zero => exact ⟨rfl, hm⟩
  | succ j ih =>
    have h1 : E a b (m + 2 * (j + 1)) = E a b m := by
      rw [show m + 2 * (j + 1) = (m + 2 * j) + 2 by ring, E_add_two, ih.2, Nat.mod_zero, ih.1]
    have h2 : E a b (m + 2 * (j + 1) + 1) = 0 := by
      rw [show m + 2 * (j + 1) + 1 = (m + 2 * j + 1) + 2 by ring, E_add_two, ih.2, Nat.zero_mod]
    exact ⟨h1, h2⟩

/-- **Notebook lines 3882–3891.** "A probability eqⁿ can also be generated in respect to this set. HCF(A₁, A₂)
= P(B) · n(A) · Aₙ … (i), where n = n(A) − 1 and B = {0}. Obviously, B ⊆ A and P(B) = n(B)/n(A) = 1/n(A). ∴
P(B) · n(A) = 1 ∴ HCF(A₁, A₂) = Aₙ which we saw earlier."

*Faithfulness: FAITHFUL.* -/
theorem probability_of_zero (A : Finset ℕ) (h0 : 0 ∈ A) : Pf1 (· ∈ ({0} : Finset ℕ)) A * A.card = 1 := by
  unfold Pf1
  have hfilter : A.filter (· ∈ ({0} : Finset ℕ)) = {0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨h0, rfl⟩
  have hpos : (A.card : ℚ) ≠ 0 := by
    have := Finset.card_pos.mpr ⟨0, h0⟩
    positivity
  rw [hfilter, Finset.card_singleton, Nat.cast_one, one_div_mul_cancel hpos]

/-! ## "A very important formula" (lines 3893–3895; page 96 left) -/

/-- **Notebook lines 3893–3894.** "A very important formula.
1) n(A ∩ B) = Σ_{i=1}^{n(A)} (A_i ∈ B)_f": the number of elements of `A` that lie in `B` is the sum of the
determinant functions.

In modern terms: a count is the sum of an indicator function (the Iverson bracket).

*Faithfulness: FAITHFUL.* -/
theorem very_important_formula {α : Type*} [DecidableEq α] (A B : Finset α) :
    ((A ∩ B).card : ℚ) = ∑ x ∈ A, Pf1 (· ∈ B) {x} := by
  rw [← Finset.filter_mem_eq_inter, Finset.natCast_card_filter]
  exact Finset.sum_congr rfl fun x _ => (Pf1_singleton _ x).symm

/-- **Notebook line 3895 (page 96 left).** "∴ P(A) = n(B ∩ S)/n(S) = [Σ_{i=1}^{n(S)} (S_i ∈ B)_f]/n(S)".

*Faithfulness: FAITHFUL.* -/
theorem very_important_formula_P {α : Type*} [DecidableEq α] (S B : Finset α) :
    Pf1 (· ∈ B) S = (∑ x ∈ S, Pf1 (· ∈ B) {x}) / S.card := by
  rw [← very_important_formula, ← Finset.filter_mem_eq_inter]
  rfl

end Rediscovery.V2.Probability
