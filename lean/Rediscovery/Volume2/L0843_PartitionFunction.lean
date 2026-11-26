import Mathlib

/-!
# Volume 2, lines 1063–1143: "Partition function"

Notebook: `diary/volume_2/raw_research_notebook.md` lines 1063–1143.

The left-hand page of `page32.jpg` has a "General form of ⁿf_m", a second corollary and a formula for `P_n`;
they are not formalized here.

The notebook counts the ways of writing `n` as a sum of natural numbers (order not counted), splits them by
their largest part, and finds the recurrence for the split counts.

| Notebook | Meaning | Lean |
|---|---|---|
| `P_n` | "partition function of n": the number of partitions of `n` | `P n` |
| `ⁿf_m` | number of partition expressions of `n` in the `m`th part: those that "contain only m, m−1, …, 1" and at least one `m` (largest part `m`) | `f n m` |
| `ᵃQ_b`, `ᵃR_b` | quotient and remainder of `a` on division by `b` (Volume 1) | `a / b`, `a % b` |
| (not named in the notebook) | number of partitions of `n` with no part above `m` | `g n m` |

A partition is the library's `Nat.Partition n`: a multiset of positive whole numbers with sum `n`.
-/

namespace Rediscovery.V2.Partitions

open Finset

/-! ## Definitions (lines 1064–1086) -/

/-- **Notebook lines 1064–1067.** "If a no. n can be written as a sum of certain natural nos. in m different
ways, then m is called the partition function of n. It is written as m = P_n." The modern `p(n)`. -/
def P (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- The partitions of `n` with largest part `m`: the `m`th "part" of lines 1075–1083. -/
def partsMax (n m : ℕ) : Finset (Nat.Partition n) :=
  univ.filter fun p => m ∈ p.parts ∧ ∀ i ∈ p.parts, i ≤ m

/-- **Notebook lines 1075–1085.** "Now lets divide all the partition expressions of n into parts such that
the expressions in the first part contain only 1s, the second contains only 1 and 2, third contains 1, 2 and
3 and so on … lets denote the no. of exp. in each part by ⁿf_1, ⁿf_2, … ⁿf_n."

As the proof of the theorem shows ("contain only m, m−1, …, 1 … at least 1 expression … which contains only
1 'm'"), the `m`th part is the partitions whose largest part is `m`; smaller numbers need not all occur. -/
def f (n m : ℕ) : ℕ := (partsMax n m).card

/-- The partitions of `n` with no part above `m`. -/
def partsLe (n m : ℕ) : Finset (Nat.Partition n) := univ.filter fun p => ∀ i ∈ p.parts, i ≤ m

/-- The number of partitions of `n` with no part above `m`. Not named in the notebook; it is what the right
side of the theorem counts. -/
def g (n m : ℕ) : ℕ := (partsLe n m).card

/-! ## The theorem (lines 1087–1106, pages 30–31) -/

/-- **Notebook lines 1094–1102 (page 31), the heart of the proof.** "If we subtract m from that expression
we'll get an expression without m which belongs to a part of (n−m). Similarly if we subtract m from each exp.
of that part, all the exp. will be a part of n−m": taking one `m` away is a one-to-one correspondence between
the partitions of `n` with largest part `m` and the partitions of `n − m` with no part above `m`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook describes the map; here it is shown to be one-to-one and
onto (put the `m` back).* -/
theorem f_eq_g {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) : f n m = g (n - m) m := by
  unfold f g partsMax partsLe
  refine card_bij
    (fun p hp => ⟨p.parts.erase m, fun hi => p.parts_pos (Multiset.mem_of_mem_erase hi), by
      have h := Multiset.sum_erase (mem_filter.mp hp).2.1
      rw [p.parts_sum] at h
      omega⟩) ?_ ?_ ?_
  · intro p hp
    rw [mem_filter]
    exact ⟨mem_univ _, fun i hi => (mem_filter.mp hp).2.2 i (Multiset.mem_of_mem_erase hi)⟩
  · intro p₁ hp₁ p₂ hp₂ h
    have h' : p₁.parts.erase m = p₂.parts.erase m := congrArg Nat.Partition.parts h
    apply Nat.Partition.ext
    rw [← Multiset.cons_erase (mem_filter.mp hp₁).2.1, ← Multiset.cons_erase (mem_filter.mp hp₂).2.1, h']
  · intro q hq
    refine ⟨⟨m ::ₘ q.parts, ?_, ?_⟩, ?_, ?_⟩
    · intro i hi
      rcases Multiset.mem_cons.mp hi with rfl | hi
      · exact hm
      · exact q.parts_pos hi
    · rw [Multiset.sum_cons, q.parts_sum]
      omega
    · rw [mem_filter]
      refine ⟨mem_univ _, Multiset.mem_cons_self _ _, fun i hi => ?_⟩
      rcases Multiset.mem_cons.mp hi with rfl | hi
      · exact le_rfl
      · exact (mem_filter.mp hq).2 i hi
    · apply Nat.Partition.ext
      exact Multiset.erase_cons_head _ _

/-- **Notebook lines 1102–1105 (page 31).** "Since, some of these expressions do not contain m but all other
nos. less than m, we can say it is equal to ⁿ⁻ᵐf_1 + ⁿ⁻ᵐf_2 + … + ⁿ⁻ᵐf_m": the partitions of `N ≥ 1` with no
part above `m`, sorted by their largest part.

*Faithfulness: FAITHFUL, DETAIL ADDED (every partition of a positive number has a largest part, and only
one).* -/
theorem g_eq_sum_f {N : ℕ} (hN : 1 ≤ N) (m : ℕ) : g N m = ∑ j ∈ Icc 1 m, f N j := by
  unfold g f
  rw [← card_biUnion]
  · congr 1
    ext p
    simp only [partsLe, partsMax, mem_filter, mem_univ, true_and, mem_biUnion, mem_Icc]
    constructor
    · intro hp
      -- the largest part of p
      have hne : p.parts.toFinset.Nonempty := by
        rw [Multiset.toFinset_nonempty]
        intro h0
        have hs := p.parts_sum
        rw [h0, Multiset.sum_zero] at hs
        omega
      obtain ⟨x, hx, hmax⟩ := exists_max_image p.parts.toFinset id hne
      rw [Multiset.mem_toFinset] at hx
      exact ⟨x, ⟨p.parts_pos hx, hp x hx⟩, hx, fun i hi => hmax i (Multiset.mem_toFinset.mpr hi)⟩
    · rintro ⟨j, ⟨-, hjm⟩, -, hle⟩ i hi
      exact (hle i hi).trans hjm
  · intro j _ j' _ hne
    show Disjoint (partsMax N j) (partsMax N j')
    rw [disjoint_left]
    intro p hp hp'
    simp only [partsMax, mem_filter, mem_univ, true_and] at hp hp'
    exact hne (le_antisymm (hp'.2 j hp.1) (hp.2 j' hp'.1))

/-- **Notebook lines 1087–1106, "A very important theorem": (1) ⁿf_m = ⁿ⁻ᵐf_m + ⁿ⁻ᵐf_{m−1} + … + ⁿ⁻ᵐf_1.**
The number of partitions of `n` with largest part `m` is the number of partitions of `n − m` with largest part
at most `m`. This is the standard recurrence for partitions by largest part (Euler).

The notebook does not say so, but it needs `m < n`: see `theorem_1_at_n_eq_m`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's proof: remove one `m` (`f_eq_g`), then sort what is
left by largest part (`g_eq_sum_f`).* -/
theorem theorem_1 {n m : ℕ} (hm : 0 < m) (hmn : m < n) : f n m = ∑ j ∈ Icc 1 m, f (n - m) j := by
  rw [f_eq_g hm hmn.le, g_eq_sum_f (by omega)]

/-- A number above `n` is not the largest part of any partition of `n`: `ⁿf_m = 0` for `m > n`. The
notebook's "n − m < m or ⁿ⁻ᵐf_m = 0" (line 1111). -/
theorem f_zero_of_lt {n m : ℕ} (h : n < m) : f n m = 0 := by
  unfold f partsMax
  rw [card_eq_zero, filter_eq_empty_iff]
  intro p _ hp
  have h1 := Multiset.le_sum_of_mem hp.1
  rw [p.parts_sum] at h1
  omega

/-- There is one partition of 0 (the empty one), and it has no part above `m`. -/
theorem g_zero (m : ℕ) : g 0 m = 1 := by
  unfold g partsLe
  rw [filter_true_of_mem, card_univ, Fintype.card_unique]
  intro p _ i hi
  have h1 := Multiset.le_sum_of_mem hi
  rw [p.parts_sum] at h1
  have h2 := p.parts_pos hi
  omega

/-- **Notebook lines 1083–1084.** "Obviously there will be n parts, 1st and last of which contains only 1
expression": the last one, `ⁿf_n = 1` (the expression `n` itself).

*Faithfulness: STATEMENT ONLY ("obviously").* -/
theorem f_self {n : ℕ} (hn : 1 ≤ n) : f n n = 1 := by
  rw [f_eq_g hn le_rfl, Nat.sub_self, g_zero]

/-- **The theorem at `m = n` (not covered by the notebook's statement).** `ⁿf_n = 1`, but the right side
`⁰f_n + … + ⁰f_1` is 0: the formula as written fails when `m = n`. It holds for `m < n` (`theorem_1`), which
is where the notebook's proof applies ("we'll get an expression … which belongs to a part of (n−m)" supposes
`n − m ≥ 1`). When the notebook uses the theorem with `m = n` (lines 1122–1123, the last step of
`ⁿf_2 = ⁿ⁻²f_2 + 1`) it writes the missing term as `1`, which is right.

*Faithfulness: CORRECTED (a condition `m < n` is missing in the statement).* -/
theorem theorem_1_at_n_eq_m {n : ℕ} (hn : 1 ≤ n) : f n n = 1 ∧ ∑ j ∈ Icc 1 n, f (n - n) j = 0 := by
  refine ⟨f_self hn, sum_eq_zero fun j hj => ?_⟩
  rw [Nat.sub_self]
  exact f_zero_of_lt (by have := (mem_Icc.mp hj).1; omega)

/-- **Notebook line 1121: "We know ⁿf_1 = 1"**, the first part (only 1s).

*Faithfulness: FAITHFUL, DETAIL ADDED (from the theorem, by induction; the notebook says "obviously").* -/
theorem f_one {n : ℕ} (hn : 1 ≤ n) : f n 1 = 1 := by
  induction n, hn using Nat.le_induction with
  | base => exact f_self le_rfl
  | succ n hn ih =>
    rw [theorem_1 (by norm_num) (by omega), Icc_self, sum_singleton, Nat.add_sub_cancel]
    exact ih

/-- When `N ≤ m`, no partition of `N` has a part above `m`. -/
theorem g_of_le {N m : ℕ} (h : N ≤ m) : g N m = P N := by
  unfold g partsLe P
  rw [filter_true_of_mem, card_univ]
  intro p _ i hi
  have h1 := Multiset.le_sum_of_mem hi
  rw [p.parts_sum] at h1
  omega

/-- **Notebook line 1086.** "∴ P_n = ⁿf_1 + ⁿf_2 + … + ⁿf_n".

*Faithfulness: FAITHFUL.* -/
theorem P_eq_sum {n : ℕ} (hn : 1 ≤ n) : P n = ∑ m ∈ Icc 1 n, f n m := by
  rw [← g_eq_sum_f hn, g_of_le le_rfl]

theorem P_zero : P 0 = 1 := Fintype.card_unique

/-- **Notebook lines 1107–1116 (page 31), the Corollary.** "If ⁿQ_m = 1, or n = 2m then ⁿf_m = P_{n−m}. Proof:
We know ⁿf_m = ⁿ⁻ᵐf_1 + ⁿ⁻ᵐf_2 + … + ⁿ⁻ᵐf_m. Now if ⁿQ_m = 1, or n = 2m, n−m ≤ m … ∴ ⁿf_m = ⁿ⁻ᵐf_1 + ⁿ⁻ᵐf_2 +
… + ⁿ⁻ᵐf_{n−m} = P_{n−m}." The condition says `m ≤ n ≤ 2m`. Here for `m < n ≤ 2m`.

*Faithfulness: FAITHFUL. The notebook's proof: the terms after `ⁿ⁻ᵐf_{n−m}` are zero.* -/
theorem corollary {n m : ℕ} (hm : 0 < m) (hmn : m < n) (h2 : n ≤ 2 * m) : f n m = P (n - m) := by
  rw [theorem_1 hm hmn, P_eq_sum (by omega)]
  symm
  apply sum_subset (Icc_subset_Icc le_rfl (by omega))
  intro j hj hnj
  rw [mem_Icc] at hj hnj
  exact f_zero_of_lt (by omega)

/-- The Corollary at `n = m` (the other case of `ⁿQ_m = 1`): `ⁿf_n = 1 = P_0`, counting the empty sum as the
one partition of 0. -/
theorem corollary_at_n_eq_m {n : ℕ} (hn : 1 ≤ n) : f n n = P (n - n) := by
  rw [f_self hn, Nat.sub_self, P_zero]

/-- **Notebook lines 1117–1118 (page 31).** "Now, P_n = ⁿf_1 + ⁿf_2 + … + ⁿf_n = ⁿf_1 + (ⁿ⁻²f_2 + ⁿ⁻²f_1) +
(ⁿ⁻³f_3 + ⁿ⁻³f_2 + ⁿ⁻³f_1) + … + (^{(n+1)/2}f_{(n−1)/2} + … + ^{(n+1)/2}f_1 …": the theorem put into each
term. On the page the line breaks off there.

In full: every term but the last, `ⁿf_n = 1`, is replaced by the theorem.

*Faithfulness: FAITHFUL, DETAIL ADDED (the expansion carried to the end).* -/
theorem P_expanded (k : ℕ) :
    P (k + 1) = 1 + ∑ m ∈ Icc 1 k, ∑ j ∈ Icc 1 m, f (k + 1 - m) j := by
  rw [P_eq_sum (by omega), sum_Icc_succ_top (by omega), f_self (by omega), add_comm]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  rw [mem_Icc] at hm
  exact theorem_1 (by omega) (by omega)

/-- **Notebook lines 1070–1074.** "by putting 1 before each natural partition expression of n−1, we get a
partition exp. of n, i.e. if we add 1 to 5 = 1+3+2, we get 6 = 1+1+3+2." Different expressions give different
ones, so `P_{n} ≤ P_{n+1}`.

*Faithfulness: FAITHFUL (the map is the notebook's; the inequality is its consequence, not stated there).* -/
theorem P_mono (n : ℕ) : P n ≤ P (n + 1) := by
  unfold P
  refine Fintype.card_le_of_injective
    (fun p : Nat.Partition n => (⟨1 ::ₘ p.parts, fun {i} hi => by
      rcases Multiset.mem_cons.mp hi with rfl | hi
      · exact Nat.one_pos
      · exact p.parts_pos hi, by rw [Multiset.sum_cons, p.parts_sum, add_comm]⟩ : Nat.Partition (n + 1))) ?_
  intro p q h
  have h' : (1 ::ₘ p.parts) = 1 ::ₘ q.parts := congrArg Nat.Partition.parts h
  exact Nat.Partition.ext ((Multiset.cons_inj_right 1).mp h')

/-! ## Calculating `ⁿf_m` (lines 1120–1143, page 31) -/

/-- **Notebook line 1122.** "Now ⁿf_2 = ⁿ⁻²f_2 + 1", for `n ≥ 2`. (For `n = 2` the `1` is `²f_2` itself; for
`n > 2` it is `ⁿ⁻²f_1`.)

*Faithfulness: FAITHFUL.* -/
theorem f_two_step {n : ℕ} (hn : 2 ≤ n) : f n 2 = f (n - 2) 2 + 1 := by
  rcases eq_or_lt_of_le hn with rfl | h
  · rw [f_self (by norm_num), Nat.sub_self, f_zero_of_lt (by norm_num)]
  · rw [theorem_1 (by norm_num) h, show Icc 1 2 = {1, 2} by decide, sum_pair (by norm_num),
      f_one (by omega), add_comm]

/-- **Notebook lines 1121–1128 (page 31).** "Now ⁿf_2 = ⁿ⁻²f_2 + 1 = ⁿ⁻⁴f_2 + 2 (ⁿ⁻²f_2 = ⁿ⁻⁴f_2 + 1) … =
^{ⁿR_2}f_2 + ⁿQ_2. Now ⁿR_2 = either 0 or 1 but in both cases ^{ⁿR_2}f_2 = 0. ∴ ⁿf_2 = ⁿQ_2": the number of
partitions of `n` with largest part 2 is the quotient of `n` by 2.

*Faithfulness: FAITHFUL, DETAIL ADDED (the repeated step is an induction).* -/
theorem f_two (n : ℕ) : f n 2 = n / 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · rw [f_zero_of_lt h]
      omega
    · rw [f_two_step h, ih (n - 2) (by omega)]
      omega

/-- **Notebook line 1129.** "Similarly, ⁿf_3 = ⁿ⁻³f_3 + ⁿ⁻³f_2 + 1", for `n ≥ 3`.

*Faithfulness: FAITHFUL.* -/
theorem f_three_step {n : ℕ} (hn : 3 ≤ n) : f n 3 = f (n - 3) 3 + f (n - 3) 2 + 1 := by
  rcases eq_or_lt_of_le hn with rfl | h
  · rw [f_self (by norm_num), Nat.sub_self, f_zero_of_lt (by norm_num), f_zero_of_lt (by norm_num)]
  · rw [theorem_1 (by norm_num) h, show Icc 1 3 = {1, 2, 3} by decide,
      sum_insert (by decide), sum_pair (by norm_num), f_one (by omega)]
    ring

/-- **Notebook lines 1129–1134 (page 31).** "= ⁿ⁻⁶f_3 + ⁿ⁻⁶f_2 + ⁿ⁻³f_2 + 2 = ^{ⁿR_3}f_3 + ^{ⁿR_3}f_2 +
^{ⁿR_3+3}f_2 + … + ⁿ⁻³f_2 + ⁿQ_3. But ^{ⁿR_3}f_3 = 0. ∴ ⁿf_3 = ⁿQ_3 + ^{ⁿR_3}Q_2 + ^{ⁿR_3+3}Q_2 + … + ⁿ⁻³Q_2":
the number of partitions of `n` with largest part 3 is
`⌊n/3⌋ + ⌊(n−3)/2⌋ + ⌊(n−6)/2⌋ + … ` (the terms `⌊(n − 3t)/2⌋` for `t = 1, …, ⌊n/3⌋`).

*Faithfulness: FAITHFUL, DETAIL ADDED (induction for the repeated step).* -/
theorem f_three (n : ℕ) : f n 3 = n / 3 + ∑ t ∈ range (n / 3), (n - 3 * (t + 1)) / 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 3 with h | h
    · rw [f_zero_of_lt h, Nat.div_eq_of_lt h]
      simp
    · have hq : n / 3 = (n - 3) / 3 + 1 := by omega
      rw [f_three_step h, ih (n - 3) (by omega), f_two, hq, sum_range_succ']
      have hterm : ∀ t ∈ range ((n - 3) / 3), (n - 3 - 3 * (t + 1)) / 2 = (n - 3 * (t + 1 + 1)) / 2 :=
        fun t _ => by rw [show n - 3 - 3 * (t + 1) = n - 3 * (t + 1 + 1) by omega]
      rw [sum_congr rfl hterm]
      omega

/-- The sum form of `ⁿf_3`, as a function of `n`. -/
def f3Sum (n : ℕ) : ℕ := n / 3 + ∑ t ∈ range (n / 3), (n - 3 * (t + 1)) / 2

/-- **Notebook lines 1135–1136 (page 31), the closed form as written:** "On further simplification, we get
ⁿf_3 = ⁿQ_3 + ^{ⁿR_3 + (ⁿR_3+3) + … + (n−3)}Q_2 − ^{(ⁿQ_3 − ⁿR_2)}Q_4 = ⁿQ_3 + ^{ⁿQ_3 (n + ⁿR_3 − 3)/2}Q_2 −
^{(ⁿQ_3 − ⁿR_2)}Q_4". In ordinary notation, with `Q = ⌊n/3⌋`:
`Q + ⌊(Q(n + (n mod 3) − 3)/2)/2⌋ − ⌊(Q − (n mod 2))/4⌋`. -/
def f3Diary (n : ℕ) : ℕ := n / 3 + (n / 3 * (n + n % 3 - 3) / 2) / 2 - (n / 3 - n % 2) / 4

/-- The closed form with the last term corrected: `⌊(Q + 1 − (n mod 2))/4⌋` in place of
`⌊(Q − (n mod 2))/4⌋`. -/
def f3Corrected (n : ℕ) : ℕ := n / 3 + (n / 3 * (n + n % 3 - 3) / 2) / 2 - (n / 3 + 1 - n % 2) / 4

/-- **The closed form of line 1136 is wrong for `n = 10`:** it gives 9, and `¹⁰f_3 = 8`. (It is wrong
exactly when `⌊n/3⌋ − (n mod 2)` leaves remainder 3 on division by 4: `n = 10, 13, 22, 25, 34, 37, …`.)

The idea of the simplification is right: the sum of the numbers `n − 3t` is `Q(n + R − 3)/2`, and halving
each one separately loses 1/2 for each odd one. The number of odd ones is `⌊(Q + 1 − (n mod 2))/2⌋`; the
notebook's correction term corresponds to `⌊(Q − (n mod 2))/2⌋`.

*Faithfulness: CORRECTED. A slip in the notebook (the page was checked).* -/
theorem f3_closed_form_false : f 10 3 = 8 ∧ f3Diary 10 = 9 := by
  refine ⟨?_, by decide⟩
  rw [f_three]
  decide

/-- **The corrected closed form** agrees with the sum form for every `n` below 120. (Checked outside Lean,
by a Python script, for every `n` below 5000; a general proof was not written. The value is also the
nearest whole number to `n²/12`, a classical formula.)

*Faithfulness: CORRECTED (checked on a range, not proved in general).* -/
theorem f3_corrected_checked : ∀ n < 120, f3Sum n = f3Corrected n := by
  decide

/-- **Notebook lines 1068–1069, the examples.** "for eg. P_1 = 1, P_2 = 2 (1+1, 2), P_4 = 5".
Also `P_3 = 3` (3, 2+1, 1+1+1).

*Faithfulness: FAITHFUL.* -/
theorem P_small : P 1 = 1 ∧ P 2 = 2 ∧ P 3 = 3 ∧ P 4 = 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [P_eq_sum le_rfl, Icc_self, sum_singleton, f_self le_rfl]
  · rw [P_eq_sum (by norm_num), show Icc 1 2 = {1, 2} by decide, sum_pair (by norm_num),
      f_one (by norm_num), f_self (by norm_num)]
  · rw [P_eq_sum (by norm_num), show Icc 1 3 = {1, 2, 3} by decide, sum_insert (by decide),
      sum_pair (by norm_num), f_one (by norm_num), f_two, f_self (by norm_num)]
    decide
  · rw [P_eq_sum (by norm_num), show Icc 1 4 = {1, 2, 3, 4} by decide, sum_insert (by decide),
      sum_insert (by decide), sum_pair (by norm_num), f_one (by norm_num), f_two, f_three,
      f_self (by norm_num)]
    decide

end Rediscovery.V2.Partitions
