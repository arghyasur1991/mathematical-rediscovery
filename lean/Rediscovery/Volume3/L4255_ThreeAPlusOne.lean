import Mathlib
import Rediscovery.Volume2.L1114_ThreeAPlusOne

/-!
# Volume 3, lines 4807–4888: "Proposition (Unsolved)", the `3a + 1` problem again

Notebook: `diary/volume_3/advanced_mathematics.md` lines 4807–4888. Scans: `diary3/page109.jpg` and
`page110.jpg` (Monday 13 / Tuesday 14 September; read).

**The statement is the Collatz conjecture, which is open.** The notebook says so: the heading is "Ch-14", then
"Proposition (Unsolved)" after a struck-out "Theorem", and "The proof is yet not done. But I've proceeded (I
think) in doing the proof. Here is my progress." It is not stated as a theorem here (Volume 2's
`ImportantTheoremUnproved`, lines 1400–1406 of that volume, is the same proposition).

What the "progress" consists of, and its status:

1. The closed form `T_n = (3ⁿa + 3^{n−1} + 3^{n−2}·2^{M₁} + … + 2^{M_{n−1}})/2^{M_n}` for the odd numbers met on
   the way. Correct; it is the "general step" of Volume 2 (`run_formula` there).
2. With `m = Max(m₁, …, m_n)`: an upper bound for `T_n` by a geometric sum. Correct with `≤` (the page has `<`).
3. If every halving is single (`m = 1`), `T_n = (3ⁿa + 3ⁿ − 2ⁿ)/2ⁿ`, which is not a whole number once
   `2ⁿ > a + 1`; "Thus m > 1". Correct.
4. The bound rewritten as `2^{mn − M_n}[1 + (3/2ᵐ)ⁿ k]`, and the remark that the bracket tends to 1. Correct for
   a fixed `m`; in the argument `m` is the largest of the first `n` exponents and depends on `n`.
5. They do not hold: `M_n ≤ mn`, with equality only if every exponent is the largest one, so the bound
   `2^{mn − M_n}` is at least 1 and says nothing about `T_n`. The page ends "To be contd."

So nothing here bears on the conjecture; what is proved is a true but weak inequality.

| Notebook | Meaning | Lean (Volume 2's names) |
|---|---|---|
| `T₀ = a`, `T_n = (3T_{n−1} + 1)/2^{m_n}`, all odd | the odd numbers on the way | `y i`, with `IsRun y d n` |
| `m₁, m₂, …` | the numbers of halvings | `d 0, d 1, …` (`m_{i+1} = d i`) |
| `M_n = m₁ + … + m_n` | | `expSum d n` |
| `m = Max(m₁, …, m_n)` | any bound for the first `n` exponents | `m` with `∀ i < n, d i ≤ m` |
-/

namespace Rediscovery.V3.Proposition3a1

open Finset Filter Topology
open Rediscovery.V2.ThreeAPlusOne

/-! ## The proposition and the closed form (lines 4807–4857) -/

/-- **Notebook lines 4807–4822 and 4842–4845, "Proposition (Unsolved)".** "Take a no. a. Then follow the
following algorithm. Step 1. If a is even, then a = a/2ⁿ such that a is odd now. Step 2: If a is odd,
a = 3a + 1. Step 3: If a is 1, terminate else, go back to Step 1. The proposition states that no. of steps
required to terminate the algorithm is finite for any given no. a, i.e. we will always reach 1 by following
the algorithm"; and, in the notation of the sequence `T`: "T_n = 1 for a finite n & for any given T₀ = a".

**Open** (the Collatz conjecture, 1937). A proposition, not a theorem: nothing below uses it.

(As the steps are literally ordered, the test "if a is 1" comes straight after `a = 3a + 1`, which is never
1; the test is meant to follow Step 1. Line 4844 has the intended meaning. The order is the page's.) -/
def PropositionUnsolved : Prop :=
  ∀ a : ℕ, Odd a → ∃ (y d : ℕ → ℕ) (n : ℕ), y 0 = a ∧ IsRun y d n ∧ (∀ i ≤ n, Odd (y i)) ∧ y n = 1

/-- **Notebook lines 4831–4855 (4302 on the scan).** "We can assume that a is odd … T₀ = a,
T₁ = (3a+1)/2^{m₁}, T₂ = (3T₁+1)/2^{m₂} and T_n = (3T_{n−1}+1)/2^{m_n} where T_i is odd integer … We also define a
sequence M₁, M₂, … M_n such that M₁ = m₁, M₂ = m₁ + m₂, … Then, we'll find that
T_n = (3ⁿa + 3^{n−1} + 3^{n−2}·2^{M₁} + … + 2^{M_{n−1}})/2^{M_n}. We can prove it using Mathematical Induction."

Multiplied out, in whole numbers. Volume 2 has the same formula for a run that ends at 1 (its equation
(i)); here the run need not end.

*Faithfulness: FAITHFUL, DETAIL ADDED (the induction, which the notebook announces and does not write out,
is Volume 2's `run_formula`).* -/
theorem closed_form {y d : ℕ → ℕ} {n : ℕ} (hrun : IsRun y d n) :
    3 ^ n * y 0 + ∑ j ∈ range n, 3 ^ (n - 1 - j) * 2 ^ expSum d j = 2 ^ expSum d n * y n :=
  run_formula hrun

/-! ## The bound with `m = Max(m₁, …, m_n)` (lines 4858–4860, 4874–4875; `page110.jpg`) -/

/-- `M_j ≤ m·j` when every exponent is at most `m`. -/
theorem expSum_le {d : ℕ → ℕ} {m n : ℕ} (hm : ∀ i < n, d i ≤ m) : ∀ j ≤ n, expSum d j ≤ m * j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    rw [expSum_succ, Nat.mul_succ]
    exact Nat.add_le_add (ih (by omega)) (hm j (by omega))

/-- **Notebook lines 4858–4859 (scan).** "Let m = Max(m₁, m₂, …, m_n)
∴ T_n < (3ⁿa + 3^{n−1} + 2ᵐ·3^{n−2} + … + 2^{m(n−1)})/2^{M_n}", multiplied out, with `≤`.

*Faithfulness: CORRECTED (`≤` for `<`: `bound_not_strict`).* -/
theorem bound_by_max {y d : ℕ → ℕ} {n m : ℕ} (hrun : IsRun y d n) (hm : ∀ i < n, d i ≤ m) :
    2 ^ expSum d n * y n ≤ 3 ^ n * y 0 + ∑ j ∈ range n, 3 ^ (n - 1 - j) * (2 ^ m) ^ j := by
  rw [← closed_form hrun]
  apply Nat.add_le_add_left
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j < n := mem_range.mp hj
  rw [← pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (expSum_le hm j hj'.le))

/-- The page's strict `<` fails when all the exponents are equal. For `a = 1`: `3·1 + 1 = 2²·1`, one step,
`m = 2`: both sides are `4`. -/
theorem bound_not_strict :
    IsRun (fun _ => 1) (fun _ => 2) 1 ∧
    ¬ (2 ^ expSum (fun _ => 2) 1 * 1 < 3 ^ 1 * 1 + ∑ j ∈ range 1, 3 ^ (1 - 1 - j) * (2 ^ 2) ^ j) := by
  refine ⟨fun i _ => by norm_num, ?_⟩
  simp [expSum]

/-- **Notebook line 4860 (scan).** "T_n < (3ⁿa + (2^{mn} − 3ⁿ)/(2ᵐ − 3))/2^{M_n} if m > 1": the geometric sum
`3^{n−1} + 2ᵐ·3^{n−2} + … + 2^{m(n−1)} = (2^{mn} − 3ⁿ)/(2ᵐ − 3)`, multiplied out, in the integers (`2ᵐ − 3 ≥ 1`
when `m ≥ 2`).

*Faithfulness: FAITHFUL, DETAIL ADDED (sum of a geometric progression; `≤` as above).* -/
theorem bound_geometric {y d : ℕ → ℕ} {n m : ℕ} (hrun : IsRun y d n) (hm : ∀ i < n, d i ≤ m)
    (hm2 : 2 ≤ m) :
    ((2 : ℤ) ^ m - 3) * (2 ^ expSum d n * y n) ≤ 3 ^ n * y 0 * (2 ^ m - 3) + (2 ^ (m * n) - 3 ^ n) := by
  have h := bound_by_max hrun hm
  have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ m - 3 := by
    have : (2 : ℤ) ^ 2 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm2
    linarith
  have hgeo : (∑ j ∈ range n, (3 : ℤ) ^ (n - 1 - j) * (2 ^ m) ^ j) * (2 ^ m - 3) = 2 ^ (m * n) - 3 ^ n := by
    have := geom_sum₂_mul ((2 : ℤ) ^ m) 3 n
    rw [← pow_mul] at this
    rw [← this]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hZ : ((2 ^ expSum d n * y n : ℕ) : ℤ)
      ≤ ((3 ^ n * y 0 + ∑ j ∈ range n, 3 ^ (n - 1 - j) * (2 ^ m) ^ j : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at hZ
  calc ((2 : ℤ) ^ m - 3) * (2 ^ expSum d n * y n)
      ≤ ((2 : ℤ) ^ m - 3) * (3 ^ n * y 0 + ∑ j ∈ range n, 3 ^ (n - 1 - j) * (2 ^ m) ^ j) :=
        mul_le_mul_of_nonneg_left hZ hpos
    _ = 3 ^ n * y 0 * (2 ^ m - 3) + (2 ^ (m * n) - 3 ^ n) := by rw [← hgeo]; ring

/-- **Notebook lines 4874–4875 (scan).** "∴ T_n < (3ⁿa(2ᵐ − 3) + 2^{mn} − 3ⁿ)/(2^{M_n}(2ᵐ − 3))
< (3ⁿ[a(2ᵐ − 3) − 1] + 2^{mn})/2^{M_n}": the factor `2ᵐ − 3 ≥ 1` in the denominator is dropped.

*Faithfulness: FAITHFUL (with `≤`; the second step is an equality when `m = 2`).* -/
theorem bound_final {y d : ℕ → ℕ} {n m : ℕ} (hrun : IsRun y d n) (hm : ∀ i < n, d i ≤ m)
    (hm2 : 2 ≤ m) :
    (2 ^ expSum d n * y n : ℤ) ≤ 3 ^ n * ((y 0 : ℤ) * (2 ^ m - 3) - 1) + 2 ^ (m * n) := by
  have h := bound_geometric hrun hm hm2
  have hc : (1 : ℤ) ≤ (2 : ℤ) ^ m - 3 := by
    have : (2 : ℤ) ^ 2 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm2
    linarith
  have hL : (0 : ℤ) ≤ 2 ^ expSum d n * y n := by positivity
  nlinarith

/-! ## The case `m = 1` (lines 4864–4869) -/

/-- **Notebook line 4864 (scan).** "and T_n = (3ⁿa + 3ⁿ − 2ⁿ)/2ⁿ, if m = 1": when every halving is single,
`2ⁿ(T_n + 1) = 3ⁿ(a + 1)`.

*Faithfulness: FAITHFUL (the closed form with `M_j = j`, and the geometric sum).* -/
theorem all_single {y d : ℕ → ℕ} {n : ℕ} (hrun : IsRun y d n) (h1 : ∀ i < n, d i = 1) :
    2 ^ n * (y n + 1) = 3 ^ n * (y 0 + 1) := by
  have hexp : ∀ j ≤ n, expSum d j = j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [expSum_succ, ih (by omega), h1 j (by omega)]
  have h := closed_form hrun
  rw [hexp n le_rfl] at h
  have hsum : ∑ j ∈ range n, 3 ^ (n - 1 - j) * 2 ^ expSum d j + 2 ^ n = 3 ^ n := by
    have e : ∑ j ∈ range n, 3 ^ (n - 1 - j) * 2 ^ expSum d j = ∑ j ∈ range n, 2 ^ j * 3 ^ (n - 1 - j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hexp j (mem_range.mp hj).le, mul_comm]
    rw [e]
    have hg := geom_sum₂_mul (2 : ℤ) 3 n
    have hz : ((∑ j ∈ range n, 2 ^ j * 3 ^ (n - 1 - j) + 2 ^ n : ℕ) : ℤ) = ((3 ^ n : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast hz
  nlinarith [hsum, h]

/-- **Notebook lines 4865–4869 (scan).** "In the last case we see that T_n is not an integer if 2ⁿ ≠ F(a + 1)
which must be true for sufficiently large n. Thus m > 1": once `2ⁿ > a + 1`, the first `n` halvings cannot all
be single.

*Faithfulness: FAITHFUL, DETAIL ADDED (`2ⁿ` and `3ⁿ` have no common factor, so `2ⁿ` is a factor of `a + 1`).* -/
theorem not_all_single {y d : ℕ → ℕ} {n : ℕ} (hrun : IsRun y d n) (hbig : y 0 + 1 < 2 ^ n) :
    ¬ ∀ i < n, d i = 1 := by
  intro h1
  have h := all_single hrun h1
  have hdvd : 2 ^ n ∣ 3 ^ n * (y 0 + 1) := ⟨y n + 1, h.symm⟩
  have hco : Nat.Coprime (2 ^ n) (3 ^ n) := Nat.Coprime.pow n n (by norm_num)
  have hdvd2 : 2 ^ n ∣ y 0 + 1 := hco.dvd_of_dvd_mul_left hdvd
  have := Nat.le_of_dvd (Nat.succ_pos _) hdvd2
  omega

/-! ## The limit (lines 4876–4887) -/

/-- **Notebook lines 4876–4882 (scan).** "Now, Lt_{n→∞}[RHS] = Lt 2^{(mn − M_n)}·[1 + (3/2ᵐ)ⁿ k] where
k = a(2ᵐ − 3) − 1 = constant": the algebra of the rewriting.

*Faithfulness: FAITHFUL.* -/
theorem rewriting {m n M : ℕ} (hM : M ≤ m * n) (k : ℝ) :
    ((3 : ℝ) ^ n * k + 2 ^ (m * n)) / 2 ^ M = 2 ^ (m * n - M) * (1 + (3 / 2 ^ m) ^ n * k) := by
  have h2 : (2 : ℝ) ^ (m * n) = 2 ^ (m * n - M) * 2 ^ M := by
    rw [← pow_add]
    congr 1
    omega
  have hM0 : (2 : ℝ) ^ M ≠ 0 := by positivity
  have hmn : ((2 : ℝ) ^ m) ^ n = 2 ^ (m * n) := by rw [← pow_mul]
  rw [div_pow, hmn, h2]
  field_simp
  ring

/-- **Notebook line 4882 (scan).** "= Lt 2^{(mn − M_n)}·1": for a fixed `m ≥ 2` and a fixed `k`, the factor
`1 + (3/2ᵐ)ⁿ k` tends to 1.

In the notebook's argument `m` is the largest of `m₁, …, m_n` and `k` contains `m`, so neither is fixed as
`n` grows; the statement proved here is the one with `m` and `k` constant.

*Faithfulness: FAITHFUL, DETAIL ADDED (`3/2ᵐ < 1`).* -/
theorem bracket_tends_to_one {m : ℕ} (hm : 2 ≤ m) (k : ℝ) :
    Tendsto (fun n : ℕ => 1 + ((3 : ℝ) / 2 ^ m) ^ n * k) atTop (𝓝 1) := by
  have hlt : (3 : ℝ) / 2 ^ m < 1 := by
    rw [div_lt_one (by positivity)]
    have : (2 : ℝ) ^ 2 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
    linarith
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 3 / 2 ^ m) hlt
  have h2 := (h.mul_const k).const_add 1
  simpa using h2

/-- **Why the struck-out step (lines 4884–4887) cannot be repaired.** "Now, as n → ∞, M_n → mn": the exponent
`mn − M_n` of the bound is never negative, so the bound `2^{mn − M_n}` is at least 1 for every run; it is 1
only when every one of the first `n` exponents equals `m`. The bound therefore never forces `T_n` down
to 1. (Not a statement of the notebook: the lines are struck out on the page.) -/
theorem bound_at_least_one {d : ℕ → ℕ} {m n : ℕ} (hm : ∀ i < n, d i ≤ m) :
    1 ≤ 2 ^ (m * n - expSum d n) ∧ expSum d n ≤ m * n :=
  ⟨Nat.one_le_two_pow, expSum_le hm n le_rfl⟩

/-- An instance: `a = 7`. The odd numbers are `7, 11, 17, 13, 5, 1`, the halvings `1, 1, 2, 3, 4`; so `m = 4`,
`M₅ = 11`, and the bound `2^{mn − M_n}` is `2⁹ = 512`, while `T₅ = 1`. -/
example :
    IsRun (fun i => [7, 11, 17, 13, 5, 1].getD i 1) (fun i => [1, 1, 2, 3, 4].getD i 2) 5 ∧
    expSum (fun i => [1, 1, 2, 3, 4].getD i 2) 5 = 11 := by
  refine ⟨?_, by decide⟩
  intro i hi
  interval_cases i <;> decide

end Rediscovery.V3.Proposition3a1
