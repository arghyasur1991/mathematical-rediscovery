import Mathlib
import Rediscovery.Volume2.L0843_PartitionFunction

/-!
# Volume 3, lines 3703–3843: "Chapter − 11. Partition function"

Notebook: `diary/volume_3/advanced_mathematics.md` lines 3703–3843.

The chapter opens: "In the previous diary only, this chapter is included. Here is a Systematic approach from
the beginning." The previous diary is Volume 2, lines 1063–1143 (`Volume2/L0843_PartitionFunction.lean`), which
this file imports: the partition function `P` and the count `ⁿf_i` are the same there and here.

**What this chapter adds to Volume 2:** the count `ⁿg_i` by the number of terms and Theorem 2 (`ⁿg_i = ⁿf_i`);
the recurrence `ⁿf_i = ⁿ⁻¹f_{i−1} + ⁿ⁻ⁱf_i` and `P(n) = P(n−1) + Σ ⁿ⁻ⁱf_i`; the "other definition" by the
equation `Σ i·x_i = n`; and the generating function (Theorem 4). **What it repeats:** the definitions, Theorem 1
(Volume 2's "very important theorem") and Theorem 3 (Volume 2's Corollary, now with the right condition).
**What it drops:** Volume 2's closed forms for `ⁿf_2` and `ⁿf_3` (the second was wrong at `n = 10, 13, 22, …`);
they are not taken up again, so that error is neither repeated nor repaired.

| Notebook | Meaning | Lean |
|---|---|---|
| `P(n)` | the partition function: the number of ways of dividing `n` into parts | `P n` (Volume 2) |
| `E(n)` | the set of all the expressions of partition of `n` | `E n`: all of `Nat.Partition n` |
| `φ(A)` | the number of elements of the set `A` (the notebook's `n(A)`, renamed) | `Finset.card` |
| `ⁿf_i` | the number of expressions "involving 1, 2, …, i only" that contain an `i`: largest part `i` | `f n i` (Volume 2) |
| `ⁿg_i` | the number of expressions "having i elements": exactly `i` parts | `g n i` |
| `Σ_{i=1}^{n} i·x_i = n`, `n ≥ x_i ≥ 0` | the equation of the "other definition" | `sols k b m`: solutions of `Σ_{j=1}^{k} j·x_j = m` with `0 ≤ x_j ≤ b` |
| `M(x, n)` | `Π_{i=1}^{n} (x^{i(n+1)} − 1)/(x^i − 1) = Π_{i=1}^{n} (1 + x^i + x^{2i} + … + x^{ni})` | `M n`, and `Mgen k b` for `k` factors cut off at `x^{bi}` |

A partition is the library's `Nat.Partition n`: a multiset of positive whole numbers with sum `n`.

Volume 2's file uses the letter `g` for something else (the partitions with no part above `m`, a helper that
the notebook does not name). It is written `V2.Partitions.g` here; `g` alone is this chapter's `ⁿg_i`.
-/

namespace Rediscovery.V3.Partition3277

open Finset
open Rediscovery.V2.Partitions (P f partsMax partsLe)

/-! ## Definitions and examples (lines 3705–3740) -/

/-- **Notebook lines 3722–3724.** "All the expressions of partition of n constitute a set E(n) … Thus
n(E(n)) = P(n)." -/
abbrev E (n : ℕ) : Finset (Nat.Partition n) := Finset.univ

/-- **Notebook line 3724.** "Thus n(E(n)) = P(n)."

*Faithfulness: FAITHFUL (it is the definition).* -/
theorem card_E (n : ℕ) : (E n).card = P n := Finset.card_univ

/-- The set `f_i` of lines 3738–3739: the expressions "having i elements". -/
def partsCard (n i : ℕ) : Finset (Nat.Partition n) := univ.filter fun p => Multiset.card p.parts = i

/-- **Notebook lines 3738–3739.** "Let E(n) will be divided into n parts such that f_i contains expressions
having i elements. Then φ(f_i) is denoted ⁿg_i": the number of partitions of `n` into exactly `i` parts. -/
def g (n i : ℕ) : ℕ := (partsCard n i).card

/-- A partition of `n` has at most `n` terms. -/
theorem card_parts_le {n : ℕ} (p : Nat.Partition n) : Multiset.card p.parts ≤ n := by
  have h : ∀ s : Multiset ℕ, (∀ x ∈ s, 0 < x) → Multiset.card s ≤ s.sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      intro hs
      have ha := hs a (Multiset.mem_cons_self a s)
      have := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
      simp only [Multiset.card_cons, Multiset.sum_cons]
      omega
  have := h p.parts fun x hx => p.parts_pos hx
  rwa [p.parts_sum] at this

/-- A partition of a positive number has at least one term. -/
theorem card_parts_pos {n : ℕ} (hn : 1 ≤ n) (p : Nat.Partition n) : 1 ≤ Multiset.card p.parts := by
  rw [Nat.one_le_iff_ne_zero, Ne, Multiset.card_eq_zero]
  intro h0
  have hs := p.parts_sum
  rw [h0, Multiset.sum_zero] at hs
  omega

/-- **Notebook line 3736.** "Obviously, P(n) = Σ_{i=1}^{n} ⁿf_i." Volume 2, line 1086.

*Faithfulness: FAITHFUL (Volume 2's `P_eq_sum`).* -/
theorem P_eq_sum_f {n : ℕ} (hn : 1 ≤ n) : P n = ∑ i ∈ Icc 1 n, f n i :=
  Rediscovery.V2.Partitions.P_eq_sum hn

/-- **Notebook line 3740.** "Here also, P(n) = Σ_{i=1}^{n} ⁿg_i": every partition of `n ≥ 1` has some number
of terms between 1 and `n`.

*Faithfulness: FAITHFUL, DETAIL ADDED (why the number of terms lies between 1 and `n`).* -/
theorem P_eq_sum_g {n : ℕ} (hn : 1 ≤ n) : P n = ∑ i ∈ Icc 1 n, g n i := by
  unfold P g partsCard
  rw [← Finset.card_univ]
  exact Finset.card_eq_sum_card_fiberwise fun p _ =>
    mem_Icc.mpr ⟨card_parts_pos hn p, card_parts_le p⟩

/-- **Notebook lines 3708–3717, the examples.** "1 = 1 ⇒ P(1) = 1; 2 = 1+1 = 2 ⇒ P(2) = 2; 5 = 1+1+1+1+1 =
1+1+1+2 = 1+2+2 = 1+1+3 = 3+2 = 1+4 = 5 ∴ P(5) = 7."

*Faithfulness: FAITHFUL (the seven expressions of 5 are counted through `⁵f_1, …, ⁵f_5 = 1, 2, 2, 1, 1`).* -/
theorem P_examples : P 1 = 1 ∧ P 2 = 2 ∧ P 5 = 7 := by
  refine ⟨Rediscovery.V2.Partitions.P_small.1, Rediscovery.V2.Partitions.P_small.2.1, ?_⟩
  have h4 : f 5 4 = P 1 := Rediscovery.V2.Partitions.corollary (by norm_num) (by norm_num) (by norm_num)
  rw [P_eq_sum_f (by norm_num), show Icc 1 5 = {1, 2, 3, 4, 5} by decide, sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_pair (by norm_num),
    Rediscovery.V2.Partitions.f_one (by norm_num), Rediscovery.V2.Partitions.f_two,
    Rediscovery.V2.Partitions.f_three, h4, Rediscovery.V2.Partitions.P_small.1,
    Rediscovery.V2.Partitions.f_self (by norm_num)]
  decide

/-- Every number from 1 to `n` is the largest part of some partition of `n`. -/
theorem f_pos {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) : 1 ≤ f n i := by
  rw [Rediscovery.V2.Partitions.f_eq_g hi hin]
  rcases Nat.eq_zero_or_pos (n - i) with h0 | hpos
  · rw [h0, Rediscovery.V2.Partitions.g_zero]
  · rw [Rediscovery.V2.Partitions.g_eq_sum_f hpos]
    calc 1 = f (n - i) 1 := (Rediscovery.V2.Partitions.f_one hpos).symm
      _ ≤ ∑ j ∈ Icc 1 i, f (n - i) j :=
        single_le_sum (f := fun j => f (n - i) j) (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨le_rfl, hi⟩)

/-- **Notebook line 3718, the Remark, CORRECTED.** "Although for above examples P(n) = n, for n ≥ 5,
P(n) ≠ n." `P(n) = n` holds for `n = 1, 2, 3` only: `P(4) = 5` already, and `P(n) > n` from 4 on. (The
example `P(5) = 7` given just above is itself not one with `P(n) = n`.) The bound "n ≥ 5" should be "n ≥ 4".

*Faithfulness: CORRECTED (the remark is true as far as it goes; the threshold is 4, not 5). No proof in the
notebook; here: each of `ⁿf_1, …, ⁿf_n` is at least 1 and `ⁿf_2 = ⌊n/2⌋ ≥ 2`.* -/
theorem remark {n : ℕ} (hn : 4 ≤ n) : n < P n := by
  rw [P_eq_sum_f (by omega)]
  have h2 : (2 : ℕ) ∈ Icc 1 n := mem_Icc.mpr ⟨by norm_num, by omega⟩
  rw [← add_sum_erase _ _ h2, Rediscovery.V2.Partitions.f_two]
  have hrest : ((Icc 1 n).erase 2).card ≤ ∑ i ∈ (Icc 1 n).erase 2, f n i := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun i hi => f_pos (mem_Icc.mp (mem_of_mem_erase hi)).1 (mem_Icc.mp (mem_of_mem_erase hi)).2
  rw [card_erase_of_mem h2, Nat.card_Icc] at hrest
  omega

/-- The Remark's examples: `P(3) = 3` and `P(4) = 5`. -/
theorem remark_small : P 3 = 3 ∧ P 4 = 5 :=
  ⟨Rediscovery.V2.Partitions.P_small.2.2.1, Rediscovery.V2.Partitions.P_small.2.2.2⟩

/-! ## Theorem 1 (lines 3744–3753, `page84.jpg`) -/

/-- **Notebook lines 3744–3753, Theorem 1:** "ⁿf_i = Σ_{j=1}^{i} ⁿ⁻ⁱf_j. Proof: Let e_i is the required subset
of E(n) such that φ(e_i) = ⁿf_i. Now in each element of e_i, there's atleast one i (if there's no i, it would
be element of e_k, k < i). If one i is removed, the expressions will be a part of E(n−i) with every expression
having 1, 2, …, i as its constituents. Since no k > i is involved, the set is a union of e₁′ ∪ e₂′ ∪ … e_i′
where e_j′ ⊂ E(n−i). Then φ(e_i) = ⁿ⁻ⁱf_1 + ⁿ⁻ⁱf_2 + … + ⁿ⁻ⁱf_i."

The same theorem, with the same proof, as Volume 2's "very important theorem (1)" (lines 1087–1106). Like
there, it needs `i < n`: see `theorem_1_fails_at_n`.

*Faithfulness: FAITHFUL, DETAIL ADDED (Volume 2's `theorem_1`: removing one `i` is one-to-one and onto).* -/
theorem theorem_1 {n i : ℕ} (hi : 0 < i) (hin : i < n) : f n i = ∑ j ∈ Icc 1 i, f (n - i) j :=
  Rediscovery.V2.Partitions.theorem_1 hi hin

/-- **Theorem 1 at `i = n`.** `ⁿf_n = 1` and the right side is `0`: the formula as stated fails when `i = n`.
The notebook treats this case separately where it matters (line 3772, "ⁿg_n = ⁿf_n = 1").

*Faithfulness: CORRECTED (the condition `i < n` is missing from the statement, as in Volume 2).* -/
theorem theorem_1_fails_at_n {n : ℕ} (hn : 1 ≤ n) : f n n = 1 ∧ ∑ j ∈ Icc 1 n, f (n - n) j = 0 :=
  Rediscovery.V2.Partitions.theorem_1_at_n_eq_m hn

/-! ## Theorem 2 (lines 3755–3781, `page84.jpg`): `ⁿg_i = ⁿf_i` -/

/-- Taking away the zeros does not change a sum. -/
theorem sum_filter_pos (s : Multiset ℕ) : (s.filter (0 < ·)).sum = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : 0 < a
    · rw [Multiset.filter_cons_of_pos _ ha, Multiset.sum_cons, Multiset.sum_cons, ih]
    · rw [Multiset.filter_cons_of_neg _ ha, Multiset.sum_cons, ih]
      omega

/-- Subtracting 1 from each of the positive numbers of a list lowers the sum by the number of terms. -/
theorem sum_map_pred (s : Multiset ℕ) (h : ∀ x ∈ s, 0 < x) :
    (s.map (· - 1)).sum + Multiset.card s = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self a s)
    have := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    omega

/-- Adding 1 to each number of a list raises the sum by the number of terms. -/
theorem sum_map_succ (s : Multiset ℕ) : (s.map (· + 1)).sum = s.sum + Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]
    omega

/-- **Notebook lines 3757–3759.** "If 1 is subtracted from each constituent then no. of terms in each
element will decrease by no. of 1 present. Also the resulting element is a part of E(n−i)": the map on an
expression with `i` terms. -/
def lower {n i : ℕ} (p : Nat.Partition n) (h : Multiset.card p.parts = i) : Nat.Partition (n - i) where
  parts := (p.parts.map (· - 1)).filter (0 < ·)
  parts_pos := fun hx => (Multiset.mem_filter.mp hx).2
  parts_sum := by
    rw [sum_filter_pos]
    have := sum_map_pred p.parts fun x hx => p.parts_pos hx
    rw [p.parts_sum, h] at this
    omega

/-- The way back: add 1 to each term and fill up with 1s to `i` terms. -/
def raise {n i : ℕ} (hin : i ≤ n) (q : Nat.Partition (n - i)) (h : Multiset.card q.parts ≤ i) :
    Nat.Partition n where
  parts := q.parts.map (· + 1) + Multiset.replicate (i - Multiset.card q.parts) 1
  parts_pos := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx
      omega
    · rw [Multiset.eq_of_mem_replicate hx]
      exact Nat.one_pos
  parts_sum := by
    rw [Multiset.sum_add, sum_map_succ, Multiset.sum_replicate, q.parts_sum, smul_eq_mul, mul_one]
    omega

/-- The partitions of `N` with at most `i` terms. -/
def partsCardLe (N i : ℕ) : Finset (Nat.Partition N) := univ.filter fun p => Multiset.card p.parts ≤ i

theorem lower_raise {n i : ℕ} (hin : i ≤ n) (q : Nat.Partition (n - i)) (h : Multiset.card q.parts ≤ i)
    (h' : Multiset.card (raise hin q h).parts = i) : lower (raise hin q h) h' = q := by
  apply Nat.Partition.ext
  show ((q.parts.map (· + 1) + Multiset.replicate (i - Multiset.card q.parts) 1).map (· - 1)).filter (0 < ·)
    = q.parts
  rw [Multiset.map_add, Multiset.filter_add, Multiset.map_map, Multiset.map_replicate]
  have h1 : q.parts.map ((· - 1) ∘ (· + 1)) = q.parts := by
    conv_rhs => rw [← Multiset.map_id q.parts]
    exact Multiset.map_congr rfl fun x _ => by simp
  have h2 : (Multiset.replicate (i - Multiset.card q.parts) (1 - 1)).filter (0 < ·) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro a ha
    rw [Multiset.eq_of_mem_replicate ha]
    norm_num
  rw [h1, h2, add_zero, Multiset.filter_eq_self]
  exact fun a ha => q.parts_pos ha

theorem raise_lower {n i : ℕ} (hin : i ≤ n) (p : Nat.Partition n) (h : Multiset.card p.parts = i)
    (h' : Multiset.card (lower p h).parts ≤ i) : raise hin (lower p h) h' = p := by
  apply Nat.Partition.ext
  show ((p.parts.map (· - 1)).filter (0 < ·)).map (· + 1)
      + Multiset.replicate (i - Multiset.card ((p.parts.map (· - 1)).filter (0 < ·))) 1 = p.parts
  rw [Multiset.filter_map, Multiset.map_map]
  -- the terms above 1 come back unchanged
  have h1 : (p.parts.filter ((0 < ·) ∘ (· - 1))).map ((· + 1) ∘ (· - 1))
      = p.parts.filter ((0 < ·) ∘ (· - 1)) := by
    conv_rhs => rw [← Multiset.map_id (p.parts.filter ((0 < ·) ∘ (· - 1)))]
    refine Multiset.map_congr rfl fun x hx => ?_
    have := (Multiset.mem_filter.mp hx).2
    simp only [Function.comp_apply] at this ⊢
    simp only [id]
    omega
  -- the other terms are 1s
  have h2 : p.parts.filter (fun a => ¬ ((0 < ·) ∘ (· - 1)) a)
      = Multiset.replicate (Multiset.card (p.parts.filter fun a => ¬ ((0 < ·) ∘ (· - 1)) a)) 1 := by
    rw [Multiset.eq_replicate_card]
    intro b hb
    have hb' := Multiset.mem_filter.mp hb
    have := p.parts_pos hb'.1
    have := hb'.2
    simp only [Function.comp_apply] at this
    omega
  have hcard : Multiset.card (p.parts.filter ((0 < ·) ∘ (· - 1)))
      + Multiset.card (p.parts.filter fun a => ¬ ((0 < ·) ∘ (· - 1)) a) = i := by
    rw [← Multiset.card_add, Multiset.filter_add_not, h]
  rw [h1, Multiset.card_map,
    show i - Multiset.card (p.parts.filter ((0 < ·) ∘ (· - 1)))
      = Multiset.card (p.parts.filter fun a => ¬ ((0 < ·) ∘ (· - 1)) a) by omega, ← h2,
    Multiset.filter_add_not]

/-- **Notebook lines 3757–3768 (`page84.jpg`).** "If 1 is subtracted from each constituent then no. of terms
in each element will decrease by no. of 1 present. Also the resulting element is a part of E(n−i). Since no.
of terms vary from i to 1 in the resulting expressions …": subtracting 1 from each term is a one-to-one
correspondence between the partitions of `n` into exactly `i` terms and the partitions of `n − i` into at
most `i` terms.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook describes the map; that it is one-to-one and onto (add 1
to each term and fill up with 1s) is made explicit.* -/
theorem g_eq_card_le {n i : ℕ} (hin : i ≤ n) : g n i = (partsCardLe (n - i) i).card := by
  unfold g partsCard partsCardLe
  refine card_bij' (fun p hp => lower p (mem_filter.mp hp).2)
    (fun q hq => raise hin q (mem_filter.mp hq).2) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    show Multiset.card ((p.parts.map (· - 1)).filter (0 < ·)) ≤ i
    calc Multiset.card ((p.parts.map (· - 1)).filter (0 < ·))
        ≤ Multiset.card (p.parts.map (· - 1)) := Multiset.card_le_card (Multiset.filter_le _ _)
      _ = i := by rw [Multiset.card_map, (mem_filter.mp hp).2]
  · intro q hq
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    show Multiset.card (q.parts.map (· + 1) + Multiset.replicate (i - Multiset.card q.parts) 1) = i
    rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
    have := (mem_filter.mp hq).2
    omega
  · intro p hp
    exact raise_lower hin p _ _
  · intro q hq
    exact lower_raise hin q _ _

/-- The partitions of `N ≥ 1` with at most `i` terms, sorted by their number of terms. -/
theorem card_le_eq_sum_g {N : ℕ} (hN : 1 ≤ N) (i : ℕ) : (partsCardLe N i).card = ∑ j ∈ Icc 1 i, g N j := by
  unfold partsCardLe g partsCard
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Nat.Partition N => Multiset.card p.parts)
    (t := Icc 1 i) fun p hp => mem_Icc.mpr ⟨card_parts_pos hN p, (mem_filter.mp hp).2⟩]
  refine sum_congr rfl fun j hj => ?_
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨h ▸ (mem_Icc.mp hj).2, h⟩

/-- **Notebook line 3770 (`page84.jpg`).** "φ(f_i) = ⁿ⁻ⁱg_1 + ⁿ⁻ⁱg_2 + … + ⁿ⁻ⁱg_i; ⁿg_i = Σ_{j=1}^{i}
ⁿ⁻ⁱg_j": the counts by number of terms obey the same rule as the counts by largest part (Theorem 1). Like
Theorem 1, for `i < n`.

*Faithfulness: FAITHFUL, DETAIL ADDED.* -/
theorem g_rule {n i : ℕ} (hin : i < n) : g n i = ∑ j ∈ Icc 1 i, g (n - i) j := by
  rw [g_eq_card_le hin.le, card_le_eq_sum_g (by omega)]

/-- **Notebook line 3773.** "ⁿg_{n+k} = ⁿf_{n+k} = 0", for `g`: no partition of `n` has more than `n` terms. -/
theorem g_zero_of_lt {n i : ℕ} (h : n < i) : g n i = 0 := by
  unfold g partsCard
  rw [card_eq_zero, filter_eq_empty_iff]
  intro p _ hp
  have := card_parts_le p
  omega

/-- **Notebook lines 3771–3772.** "ⁿg_n = … = 1" (the expression `1 + 1 + … + 1`). -/
theorem g_self {n : ℕ} : g n n = 1 := by
  rw [g_eq_card_le le_rfl, Nat.sub_self]
  unfold partsCardLe
  rw [filter_true_of_mem, card_univ, Fintype.card_unique]
  intro p _
  have := card_parts_le p
  omega

/-- **Notebook line 3771.** "Now ⁿg_1 = ⁿf_1 = 1 → (Corresponding expressions are n = n and
n = 1+1+1+…+1)", for `g`.

*Faithfulness: FAITHFUL, DETAIL ADDED (from the rule, by induction; the notebook points to the one
expression, `n = n`).* -/
theorem g_one {n : ℕ} (hn : 1 ≤ n) : g n 1 = 1 := by
  induction n, hn using Nat.le_induction with
  | base => exact g_self
  | succ n hn ih =>
    rw [g_rule (by omega), Icc_self, sum_singleton, Nat.add_sub_cancel]
    exact ih

/-- **Notebook lines 3755 and 3774–3781, Theorem 2:** "ⁿg_i = ⁿf_i ∀ i ∈ [1, n] … By induction it can be
proved that ⁿg_i = ⁿf_i ∀ i ∈ [1, n]. At first for n = 2, it is true. Then for n = 3, RHS are same for both.
Then for n = m it is true. Finally, for m+1, for all i = 1 to m, RHS are same (∵ n − i ≤ m). Hence for m+1,
it is true."

The number of partitions of `n` into exactly `i` parts equals the number of partitions of `n` with largest
part `i`. The classical proof turns the diagram of dots on its side (conjugation; in the library
`Nat.Partition.conjugate`). The notebook's proof is different: both counts obey the same rule
(`theorem_1`, `g_rule`) with the same values at `i = n` and beyond, so they agree by induction on `n`.

*Faithfulness: FAITHFUL. The induction is the notebook's: for `i < n` the right sides are the same by the
earlier cases; `i = n` gives 1 for both; `i > n` gives 0 for both. (It holds for every `i ≥ 1`, not only
`i ≤ n`.)* -/
theorem theorem_2 (n : ℕ) : ∀ i, 1 ≤ i → g n i = f n i := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hi
    rcases Nat.lt_trichotomy i n with hlt | rfl | hgt
    · -- "for all i = 1 to m, RHS are same (∵ n − i ≤ m)"
      rw [g_rule hlt, theorem_1 hi hlt]
      exact sum_congr rfl fun j hj => ih (n - i) (by omega) j (mem_Icc.mp hj).1
    · -- "ⁿg_n = ⁿf_n = 1"
      rw [g_self, Rediscovery.V2.Partitions.f_self hi]
    · -- "ⁿg_{n+k} = ⁿf_{n+k} = 0"
      rw [g_zero_of_lt hgt, Rediscovery.V2.Partitions.f_zero_of_lt hgt]

/-- Theorem 2 in the library's terms: the partitions of `n` with exactly `i` parts are as many as those
with largest part `i`. (A bridge; the library's own route would be conjugation of Young diagrams.) -/
theorem theorem_2_library {n i : ℕ} (hi : 1 ≤ i) :
    (univ.filter fun p : Nat.Partition n => Multiset.card p.parts = i).card
      = (univ.filter fun p : Nat.Partition n => i ∈ p.parts ∧ ∀ j ∈ p.parts, j ≤ i).card :=
  theorem_2 n i hi

/-! ## Theorem 3 (lines 3787–3794, `page84.jpg`) -/

/-- **Notebook lines 3787–3794, Theorem 3:** "If i ≥ [n/2]*, then ⁿf_i = P(n−i). (* i ≥ n/2 if n is even,
i > (n−1)/2 if n is odd.) Proof: If i ≥ [n/2] ⇒ n − i ≤ i. Now ⁿf_i = ⁿ⁻ⁱf_1 + ⁿ⁻ⁱf_2 + … + ⁿ⁻ⁱf_i. Since
n − i ≤ i and ᵃf_b = 0 when b > a, ∴ ⁿf_i = ⁿ⁻ⁱf_1 + ⁿ⁻ⁱf_2 + … + ⁿ⁻ⁱf_{n−i} = P(n−i)."

The footnote makes `[n/2]*` the half rounded up, so the condition is `n ≤ 2i`. Volume 2's Corollary had the
weaker wording "ⁿQ_m = 1, or n = 2m"; this is the same result with the condition stated properly. Here for
`i < n` (where Theorem 1 applies).

*Faithfulness: FAITHFUL (Theorem 1, then the terms after `ⁿ⁻ⁱf_{n−i}` are zero).* -/
theorem theorem_3 {n i : ℕ} (hi : 0 < i) (hin : i < n) (h : n ≤ 2 * i) : f n i = P (n - i) := by
  rw [theorem_1 hi hin, P_eq_sum_f (by omega)]
  symm
  apply sum_subset (Icc_subset_Icc le_rfl (by omega))
  intro j hj hnj
  rw [mem_Icc] at hj hnj
  exact Rediscovery.V2.Partitions.f_zero_of_lt (by omega)

/-- Theorem 3 at `i = n`: `ⁿf_n = 1 = P(0)`, if the empty sum is counted as the one partition of 0. The
notebook defines `P` for natural numbers only. -/
theorem theorem_3_at_n {n : ℕ} (hn : 1 ≤ n) : f n n = P (n - n) :=
  Rediscovery.V2.Partitions.corollary_at_n_eq_m hn

/-- **Theorem 3 needs the half rounded up.** With `[n/2]` read as the whole part of `n/2` the statement
fails for odd `n`: `n = 3`, `i = 1 = [3/2]`: `³f_1 = 1`, `P(2) = 2`. The footnote on the page excludes
this. -/
theorem theorem_3_floor_fails : f 3 1 = 1 ∧ P (3 - 1) = 2 :=
  ⟨Rediscovery.V2.Partitions.f_one (by norm_num), Rediscovery.V2.Partitions.P_small.2.1⟩

/-! ## The second rule and `P(n) = P(n−1) + Σ ⁿ⁻ⁱf_i` (lines 3800–3806, `page85.jpg`) -/

/-- **Notebook line 3803.** "Now, ⁿf_0 = 0 as there's no element which have zero nos. in the expression." -/
theorem f_zero_right (n : ℕ) : f n 0 = 0 := by
  unfold f partsMax
  rw [card_eq_zero, filter_eq_empty_iff]
  intro p _ hp
  exact absurd (p.parts_pos hp.1) (lt_irrefl 0)

/-- **Notebook lines 3800–3802 (`page85.jpg`).** "Now, ⁿf_i = Σ_{j=1}^{i} ⁿ⁻ⁱf_j. Also ⁿ⁻¹f_{i−1} =
Σ_{j=1}^{i−1} ⁿ⁻ⁱf_j ∴ ⁿf_i − ⁿ⁻¹f_{i−1} = ⁿ⁻ⁱf_i or, ⁿf_i = ⁿ⁻¹f_{i−1} + ⁿ⁻ⁱf_i."

The standard recurrence for partitions by largest part (or, by Theorem 2, by number of parts):
`p(n, k) = p(n−1, k−1) + p(n−k, k)`. Not in Volume 2.

*Faithfulness: FAITHFUL (Theorem 1 twice and a subtraction), for `1 ≤ i < n`. For `i = 1` the second use of
Theorem 1 is replaced by `ⁿ⁻¹f_0 = 0`.* -/
theorem second_rule {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) : f n i = f (n - 1) (i - 1) + f (n - i) i := by
  rcases eq_or_lt_of_le hi with rfl | h1
  · rw [Nat.sub_self, f_zero_right, zero_add, Rediscovery.V2.Partitions.f_one (by omega),
      Rediscovery.V2.Partitions.f_one (by omega)]
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [theorem_1 (by omega) hin, Nat.add_sub_cancel, theorem_1 (show 0 < k by omega) (by omega),
      show n - 1 - k = n - (k + 1) by omega, sum_Icc_succ_top (by omega)]

/-- The second rule at `i = n ≥ 2`: `ⁿf_n = 1 = ⁿ⁻¹f_{n−1} + ⁰f_n = 1 + 0`. (At `n = i = 1` it fails:
`¹f_1 = 1`, and `⁰f_0 + ⁰f_1 = 0`.) -/
theorem second_rule_at_n {n : ℕ} (hn : 2 ≤ n) : f n n = f (n - 1) (n - 1) + f (n - n) n := by
  rw [Rediscovery.V2.Partitions.f_self (by omega), Rediscovery.V2.Partitions.f_self (by omega),
    Nat.sub_self, Rediscovery.V2.Partitions.f_zero_of_lt (by omega)]

/-- **Notebook lines 3804–3806 (`page85.jpg`).** "Hence we can write Σ_{i=1}^{n} ⁿf_i = Σ_{i=1}^{n} ⁿ⁻¹f_{i−1}
+ Σ_{i=1}^{n} ⁿ⁻ⁱf_i or, P(n) = P(n−1) + Σ_{i=1}^{n} ⁿ⁻ⁱf_i."

So `P(n) − P(n−1)` is the number of partitions of `n` whose two largest parts are equal (by Theorem 2: with
no part equal to 1). Not in Volume 2.

*Faithfulness: FAITHFUL, for `n ≥ 2` (the second rule summed over `i`; the first sum is `P(n−1)` because
`ⁿ⁻¹f_0 = 0`).* -/
theorem P_step {n : ℕ} (hn : 2 ≤ n) : P n = P (n - 1) + ∑ i ∈ Icc 1 n, f (n - i) i := by
  have hrule : ∀ i ∈ Icc 1 n, f n i = f (n - 1) (i - 1) + f (n - i) i := by
    intro i hi
    rw [mem_Icc] at hi
    rcases eq_or_lt_of_le hi.2 with rfl | hlt
    · exact second_rule_at_n hn
    · exact second_rule hi.1 hlt
  rw [P_eq_sum_f (by omega), sum_congr rfl hrule, sum_add_distrib]
  congr 1
  -- Σ_{i=1}^{n} ⁿ⁻¹f_{i−1} = ⁿ⁻¹f_0 + Σ_{j=1}^{n−1} ⁿ⁻¹f_j = P(n−1)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, P_eq_sum_f (by omega)]
  rw [← Finset.sum_image (s := Icc 1 (k + 1)) (g := fun i => i - 1) (f := fun j => f k j)
    (by intro a ha b hb hab; rw [mem_coe, mem_Icc] at ha hb; simp only at hab; omega)]
  have himg : (Icc 1 (k + 1)).image (fun i => i - 1) = insert 0 (Icc 1 k) := by
    ext j
    simp only [mem_image, mem_Icc, mem_insert]
    constructor
    · rintro ⟨a, ha, rfl⟩
      omega
    · intro hj
      exact ⟨j + 1, by omega, by omega⟩
  rw [himg, sum_insert (by simp), f_zero_right, zero_add]

/-- `P_step` at `n = 1`: `P(1) = 1 = P(0) + ⁰f_1 = 1 + 0`, if `P(0) = 1`. -/
theorem P_step_one : P 1 = P 0 + ∑ i ∈ Icc 1 1, f (1 - i) i := by
  rw [Rediscovery.V2.Partitions.P_small.1, Rediscovery.V2.Partitions.P_zero, Icc_self, sum_singleton,
    Nat.sub_self, Rediscovery.V2.Partitions.f_zero_of_lt (by norm_num)]

/-! ## "Another definition of Partition function" (lines 3808–3811, `page85.jpg`) -/

/-- **Notebook line 3809.** "the no. of whole no. solution of the equation Σ_{i=1}^{n} i·x_i = n, where
x_1, x_2, … x_n are the variables such that x_i ∈ W, n ≥ x_i ≥ 0": here in general, the solutions of
`Σ_{j=1}^{k} j·x_j = m` with `0 ≤ x_j ≤ b`. (`x j` stands for the notebook's `x_{j+1}`.) -/
def sols (k b m : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k => range (b + 1)).filter fun x => ∑ j : Fin k, ((j : ℕ) + 1) * x j = m

/-- The partitions of `m` with no part above `k` and no part used more than `b` times. -/
def bounded (k b m : ℕ) : Finset (Nat.Partition m) :=
  univ.filter fun p => ∀ i ∈ p.parts, i ≤ k ∧ Multiset.count i p.parts ≤ b

/-- **Notebook line 3810 (`page85.jpg`).** "This definition is derived from the fact that when n is
partitioned, all nos. from 1 to n are present in the expression, say x_i times, where n ≥ x_i ≥ 0. Thus, no.
of all solutions of x_i, 1 ≤ i ≤ n gives the partition function": a partition is the same thing as the list
of how many times each number occurs in it.

In general form: the solutions of `Σ_{j=1}^{k} j·x_j = m` with `0 ≤ x_j ≤ b` are as many as the partitions of
`m` with no part above `k` and no part used more than `b` times.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's correspondence (`x_i` = the number of times `i` is
present); that it is one-to-one and onto is made explicit.* -/
theorem card_sols (k b m : ℕ) : (sols k b m).card = (bounded k b m).card := by
  symm
  unfold sols bounded
  refine card_bij (fun p _ => fun j : Fin k => Multiset.count ((j : ℕ) + 1) p.parts) ?_ ?_ ?_
  · -- the counts are a solution
    intro p hp
    have hp' := (mem_filter.mp hp).2
    rw [mem_filter, Fintype.mem_piFinset]
    constructor
    · intro j
      rw [mem_range]
      by_cases hj : (j : ℕ) + 1 ∈ p.parts
      · have := (hp' _ hj).2
        omega
      · rw [Multiset.count_eq_zero_of_notMem hj]
        omega
    · have hsub : p.parts.toFinset ⊆ (univ : Finset (Fin k)).image (fun j : Fin k => (j : ℕ) + 1) := by
        intro a ha
        rw [Multiset.mem_toFinset] at ha
        have h1 := p.parts_pos ha
        have h2 := (hp' a ha).1
        exact mem_image.mpr ⟨⟨a - 1, by omega⟩, mem_univ _, by simp only; omega⟩
      have hsum := Finset.sum_multiset_count_of_subset p.parts _ hsub
      rw [p.parts_sum, sum_image (by intro a _ b _ hab; exact Fin.ext (by simpa using hab))] at hsum
      refine Eq.trans ?_ hsum.symm
      exact sum_congr rfl fun j _ => by rw [smul_eq_mul, mul_comm]
  · -- different partitions have different counts
    intro p hp q hq hpq
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    apply Nat.Partition.ext
    ext a
    by_cases ha : 1 ≤ a ∧ a ≤ k
    · have := congrFun hpq ⟨a - 1, by omega⟩
      simp only at this
      rwa [show a - 1 + 1 = a by omega] at this
    · have h1 : a ∉ p.parts := fun h => ha ⟨p.parts_pos h, (hp' a h).1⟩
      have h2 : a ∉ q.parts := fun h => ha ⟨q.parts_pos h, (hq' a h).1⟩
      rw [Multiset.count_eq_zero_of_notMem h1, Multiset.count_eq_zero_of_notMem h2]
  · -- every solution comes from a partition: take `x_j` copies of `j`
    intro x hx
    rw [mem_filter, Fintype.mem_piFinset] at hx
    have hcount : ∀ a, Multiset.count a (∑ j : Fin k, Multiset.replicate (x j) ((j : ℕ) + 1))
        = ∑ j : Fin k, if (j : ℕ) + 1 = a then x j else 0 := by
      intro a
      rw [Multiset.count_sum']
      exact sum_congr rfl fun j _ => Multiset.count_replicate _ _ _
    have hcount' : ∀ j₀ : Fin k,
        Multiset.count ((j₀ : ℕ) + 1) (∑ j : Fin k, Multiset.replicate (x j) ((j : ℕ) + 1)) = x j₀ := by
      intro j₀
      rw [hcount, sum_eq_single j₀]
      · simp
      · intro j _ hj
        rw [ite_eq_right_iff]
        intro h
        exact absurd (Fin.ext (by omega)) hj
      · intro h
        exact absurd (mem_univ _) h
    refine ⟨⟨∑ j : Fin k, Multiset.replicate (x j) ((j : ℕ) + 1), ?_, ?_⟩, ?_, ?_⟩
    · intro a ha
      obtain ⟨j, -, hj⟩ := Multiset.mem_sum.mp ha
      rw [Multiset.eq_of_mem_replicate hj]
      omega
    · rw [← Multiset.coe_sumAddMonoidHom, map_sum, ← hx.2]
      refine sum_congr rfl fun j _ => ?_
      rw [Multiset.coe_sumAddMonoidHom, Multiset.sum_replicate, smul_eq_mul, mul_comm]
    · rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      intro a ha
      have ha' : a ∈ ∑ j : Fin k, Multiset.replicate (x j) ((j : ℕ) + 1) := ha
      obtain ⟨j, -, hj⟩ := Multiset.mem_sum.mp ha'
      have haj := Multiset.eq_of_mem_replicate hj
      subst haj
      refine ⟨by have := j.isLt; omega, ?_⟩
      show Multiset.count ((j : ℕ) + 1) (∑ j : Fin k, Multiset.replicate (x j) ((j : ℕ) + 1)) ≤ b
      rw [hcount' j]
      have := mem_range.mp (hx.1 j)
      omega
    · funext j₀
      exact hcount' j₀

/-- When neither bound bites (`m ≤ k`, `m ≤ b`), every partition of `m` is counted. -/
theorem bounded_eq_univ {k b m : ℕ} (hk : m ≤ k) (hb : m ≤ b) : bounded k b m = univ := by
  unfold bounded
  rw [filter_true_of_mem]
  intro p _ i hi
  refine ⟨(Nat.Partition.le_of_mem_parts hi).trans hk, ?_⟩
  exact ((Multiset.count_le_card i p.parts).trans (card_parts_le p)).trans hb

/-- **Notebook lines 3808–3810, "Another definition of Partition function P(n)":** "Partition function P(n)
of a natural no. n is defined as the no. of whole no. solution of the equation Σ_{i=1}^{n} i·x_i = n, where
x_1, x_2, … x_n are the variables such that x_i ∈ W, n ≥ x_i ≥ 0."

*Faithfulness: FAITHFUL, DETAIL ADDED (`card_sols`).* -/
theorem another_definition (n : ℕ) : P n = (sols n n n).card := by
  rw [card_sols, bounded_eq_univ le_rfl le_rfl]
  rfl

/-- The partitions of `m` with no part above `k`, when the bound on repetitions does not bite. -/
theorem bounded_eq_partsLe {k b m : ℕ} (hb : m ≤ b) : bounded k b m = partsLe m k := by
  unfold bounded partsLe
  refine filter_congr fun p _ => ?_
  constructor
  · exact fun h i hi => (h i hi).1
  · exact fun h i hi =>
      ⟨h i hi, ((Multiset.count_le_card i p.parts).trans (card_parts_le p)).trans hb⟩

/-- **Notebook line 3811, the Note, CORRECTED.** "Note: Similarly, ⁿf_i is the no. of solutions of eqⁿ
Σ_{j=1}^{i} j·x_j = n."

Not so: that equation counts the partitions of `n` with no part *above* `i`, whether or not `i` itself
occurs. That number is `ⁿf_1 + ⁿf_2 + … + ⁿf_i`, which by Theorem 1 is `ⁿ⁺ⁱf_i`. (`ⁿf_i` is the number of
solutions with `x_i ≥ 1`.) First failure: `n = 2`, `i = 2` (`note_fails`).

*Faithfulness: CORRECTED (the page was checked: the slip is the notebook's). The error is carried into
the second half of Theorem 4.* -/
theorem note_corrected {n i : ℕ} (hi : 1 ≤ i) : (sols i n n).card = f (n + i) i := by
  rw [card_sols, bounded_eq_partsLe le_rfl, Rediscovery.V2.Partitions.f_eq_g hi (by omega),
    Nat.add_sub_cancel]
  rfl

/-- The same number as a sum: `ⁿf_1 + … + ⁿf_i`, for `n ≥ 1`. -/
theorem note_corrected_sum {n i : ℕ} (hn : 1 ≤ n) : (sols i n n).card = ∑ j ∈ Icc 1 i, f n j := by
  rw [card_sols, bounded_eq_partsLe le_rfl, ← Rediscovery.V2.Partitions.g_eq_sum_f hn]
  rfl

/-- **The Note as written fails at `n = 2`, `i = 2`:** `x_1 + 2x_2 = 2` has the two solutions `(2, 0)`,
`(0, 1)`, and `²f_2 = 1`. -/
theorem note_fails : (sols 2 2 2).card = 2 ∧ f 2 2 = 1 := by
  refine ⟨?_, Rediscovery.V2.Partitions.f_self (by norm_num)⟩
  rw [note_corrected_sum (by norm_num), show Icc 1 2 = {1, 2} by decide, sum_pair (by norm_num),
    Rediscovery.V2.Partitions.f_one (by norm_num), Rediscovery.V2.Partitions.f_self (by norm_num)]

/-! ## The generating function and Theorem 4 (lines 3818–3843, `page85.jpg`, `page86.jpg`) -/

open Polynomial in
/-- `Π_{i=1}^{k} (1 + x^i + x^{2i} + … + x^{bi})`, a polynomial with whole-number coefficients. The factor
for `j : Fin k` is the notebook's factor `i = j + 1`. -/
noncomputable def Mgen (k b : ℕ) : Polynomial ℤ :=
  ∏ j : Fin k, ∑ t ∈ range (b + 1), (X : Polynomial ℤ) ^ (((j : ℕ) + 1) * t)

/-- **Notebook lines 3819–3821.** `M(x, n) = Π_{i=1}^{n} (1 + x^i + x^{2i} + … + x^{ni})`. -/
noncomputable def M (n : ℕ) : Polynomial ℤ := Mgen n n

open Polynomial in
/-- **Notebook lines 3819–3820.** "Π_{i=1}^{n} (1 + x^i + x^{2i} + … + x^{ni}) = Π_{i=1}^{n}
((x^i)^{n+1} − 1)/(x^i − 1)": each factor is a geometric progression.

*Faithfulness: FAITHFUL (the sum of a G.P., written without division).* -/
theorem factor_closed_form (i n : ℕ) :
    ((X : Polynomial ℤ) ^ i - 1) * ∑ t ∈ range (n + 1), (X : Polynomial ℤ) ^ (i * t)
      = (X : Polynomial ℤ) ^ (i * (n + 1)) - 1 := by
  simp only [pow_mul]
  exact mul_geom_sum _ _

open Polynomial in
/-- **Notebook lines 3818–3819 and 3826–3828 (`page85.jpg`).** "Now no. of solutions of Σ_{i=1}^{n} i·x_i = n
= Coefficient of xⁿ in Π_{i=1}^{n} (1 + x^i + x^{2i} + … + x^{ni})"; "Coefficient of x^m in expansion of
M(x, n) is equal to the no. of solution of eqⁿ …": multiplying out, each term is a choice of one power
`x^{i·x_i}` from each factor.

*Faithfulness: FAITHFUL, DETAIL ADDED (the multiplying out is the library's rule for a product of sums).* -/
theorem coeff_Mgen (k b m : ℕ) : (Mgen k b).coeff m = ((sols k b m).card : ℤ) := by
  unfold Mgen sols
  rw [Finset.prod_univ_sum, Polynomial.finsetSum_coeff]
  simp only [Finset.prod_pow_eq_pow_sum, Polynomial.coeff_X_pow]
  rw [Finset.sum_boole]
  congr 2
  ext x
  simp only [mem_filter]
  exact and_congr_right fun _ => eq_comm

/-- **Notebook lines 3821 and 3829, Theorem 4, first half:** "Coefficient of x^m, m ≤ n in the expansion of
M(x, n) = Π_{i=1}^{n} ((x^{i(n+1)} − 1)/(x^i − 1)) is P(m)."

*Faithfulness: FAITHFUL (the coefficient is the number of solutions; for `m ≤ n` that is `P(m)` by the
"other definition").* -/
theorem theorem_4_le {n m : ℕ} (h : m ≤ n) : (M n).coeff m = (P m : ℤ) := by
  unfold M
  rw [coeff_Mgen, card_sols, bounded_eq_univ h h]
  rfl

/-- What the coefficient of `x^m` in `M(x, n)` is for every `m`: the number of partitions of `m` with no
part above `n` and no part used more than `n` times. -/
theorem coeff_M (n m : ℕ) : (M n).coeff m = ((bounded n n m).card : ℤ) := by
  unfold M
  rw [coeff_Mgen, card_sols]

/-- **Notebook lines 3822 and 3830, Theorem 4, second half, as written: false.** "and coefficient of x^m,
m > n, in M(x, n) is ᵐf_n." First failure: `n = 1`, `m = 2`: `M(x, 1) = 1 + x` has no `x²`, and `²f_1 = 1`.
(Checked by computer for `n ≤ 8`, `m ≤ 25`: it holds only at `(n, m) = (2, 3), (2, 4), (3, 8)`.)

Two things go wrong. The Note of line 3811 takes the number of solutions of `Σ_{i=1}^{n} i·x_i = m` for
`ᵐf_n` (it is `ᵐ⁺ⁿf_n`). And for `m > n` the cut-off of each factor at `x^{ni}` matters: `M(x, n)` leaves out
the partitions that use some part more than `n` times.

*Faithfulness: CORRECTED (`coeff_M` for the polynomial as defined; `theorem_4_full` for the product without
cut-off).* -/
theorem theorem_4_gt_false : (M 1).coeff 2 = 0 ∧ f 2 1 = 1 := by
  refine ⟨?_, Rediscovery.V2.Partitions.f_one (by norm_num)⟩
  unfold M Mgen
  simp [Finset.sum_range_succ, Polynomial.coeff_X, Polynomial.coeff_one]

/-- **Theorem 4, second half, corrected.** In `Π_{i=1}^{n} (1 + x^i + x^{2i} + …)`, with the factors not cut
off (here: cut off at any `b ≥ m`, which does not affect the coefficient of `x^m`), the coefficient of
`x^m` is `ᵐ⁺ⁿf_n = ᵐf_1 + ᵐf_2 + … + ᵐf_n`, for every `m`: the number of partitions of `m` with no part above
`n`. Equivalently, it is the coefficient of `x^m` in `1/((1−x)(1−x²)…(1−xⁿ))`.

*Faithfulness: CORRECTED.* -/
theorem theorem_4_full {n m b : ℕ} (hn : 1 ≤ n) (hb : m ≤ b) : (Mgen n b).coeff m = (f (m + n) n : ℤ) := by
  rw [coeff_Mgen, card_sols, bounded_eq_partsLe hb, Rediscovery.V2.Partitions.f_eq_g hn (by omega),
    Nat.add_sub_cancel]
  rfl

/-- The first half of Theorem 4 for the product without cut-off: for `m ≤ n` the coefficient of `x^m` is
`P(m)`. -/
theorem theorem_4_full_le {n m b : ℕ} (hmn : m ≤ n) (hb : m ≤ b) : (Mgen n b).coeff m = (P m : ℤ) := by
  rw [coeff_Mgen, card_sols, bounded_eq_univ hmn hb]
  rfl

open Polynomial in
/-- **Notebook lines 3832–3833, the Note, CORRECTED.** "When n → ∞, m ≤ n ∀ m ∈ N ∴ lt_{n→∞} M(x, n) =
lt_{n→∞} Σ_{i=1}^{n} P(i)·x^i": up to `xⁿ`, `M(x, n)` and `Σ_{i=0}^{n} P(i)·x^i` have the same coefficients.

The sum has to start at `i = 0` with `P(0) = 1`: the constant term of `M(x, n)` is 1. As written (from
`i = 1`) the two sides differ by 1.

*Faithfulness: CORRECTED (the constant term). The limit itself is stated coefficient by coefficient; as a
limit of formal power series it is `euler_product` below.* -/
theorem note_limit {n m : ℕ} (h : m ≤ n) :
    (M n).coeff m = (∑ i ∈ range (n + 1), (P i : Polynomial ℤ) * X ^ i).coeff m := by
  rw [theorem_4_le h, Polynomial.finsetSum_coeff]
  rw [sum_eq_single m]
  · rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp
  · intro i _ hi
    rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [Ne.symm hi]
  · intro hm
    exact absurd (mem_range.mpr (by omega)) hm

/-- The constant term of `M(x, n)` is 1, and `P(0) = 1` (the empty sum). -/
theorem coeff_M_zero (n : ℕ) : (M n).coeff 0 = 1 := by
  rw [theorem_4_le (Nat.zero_le n), Rediscovery.V2.Partitions.P_zero]
  rfl

open PowerSeries PowerSeries.WithPiTopology in
/-- **Notebook lines 3839–3843 (`page86.jpg`).** "Now, lt_{n→∞} M(x, n) = lt_{n→∞} 1/((1−x)(1−x²)…(1−xⁿ)) if
|x| < 1 (M(x, n) = (1 + x + x² + …)(1 + x² + x⁴ + …)… = (1/(1−x))(1/(1−x²))…(1/(1−xⁿ)) if |x| < 1) ∴
Coefficient of x^m in lt_{n→∞} 1/((1−x)(1−x²)…(1−xⁿ)) = P(m)."

**Euler's generating function for the partition function** (Euler 1748): `Σ P(m)·x^m = Π_{i≥1} 1/(1 − x^i)`.
Here as an identity of formal power series: the product of the series `1 + x^i + x^{2i} + …` over all
`i ≥ 1` is the series with coefficients `P(m)`.

*Faithfulness: STATEMENT ONLY. The notebook's reason is Theorem 4 with `n → ∞`, which is `theorem_4_full_le`
above (machine-checked from the notebook's argument, coefficient by coefficient). This statement, with
the infinite product as a limit, is the library's. The convergence for real `|x| < 1` is not formalized.* -/
theorem euler_product :
    HasProd (fun i : ℕ => ∑' t : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * t))
      (PowerSeries.mk fun m => (P m : ℤ)) := by
  have h := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ (fun _ => True)
  have hP : ∀ m, (Nat.Partition.restricted m fun _ => True).card = P m := by
    intro m
    unfold Nat.Partition.restricted P
    rw [filter_true_of_mem (fun _ _ _ _ => trivial), card_univ]
  simpa [hP] using h

open PowerSeries PowerSeries.WithPiTopology in
/-- **Notebook line 3841.** "(1 + x^i + x^{2i} + …) = 1/(1 − x^i)": each factor of Euler's product is the
reciprocal of `1 − x^i`, as formal power series.

*Faithfulness: STATEMENT ONLY (the sum of an infinite G.P.; library).* -/
theorem factor_inverse (i : ℕ) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1)) * ∑' t : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * t)
      = 1 := by
  simp only [pow_mul]
  exact one_sub_mul_tsum_pow_of_constantCoeff_eq_zero (by simp)

end Rediscovery.V3.Partition3277
