import Mathlib
import Rediscovery.Volume1.Ch5_Sec4_CaseII_HighestPower
import Rediscovery.Volume2.L2201_Loops

/-!
# Volume 2, lines 2595–2808: the notebook's loops, one by one

Notebook: `diary/volume_2/raw_research_notebook.md`. The examples of the while loop and the for loop that
follow the general expression (iv) of `L2201_Loops.lean`:

| Lines | Page | Loop | Lean |
|---|---|---|---|
| 2595–2604 | 66, 67 | Example (1): `HCF(a, b)` by repeated division | `hcf_expression` |
| 2607–2612 | 67 | Example (2): `e` as the value of an infinite loop | `e_loop`, `e_series` |
| 2663–2669 | 68 | Illustration 4: the power of `P` in `x!` | `legendre_loop` |
| 2671–2674 | 68 | Illustration 5: is `x` prime? | `primeTest_eq` |
| 2678–2681 | 68 | Illustration 6: is `x` a perfect number? | `perfTest_eq` |
| 2693–2696 | 69 | Illustration 8: `x!` | `factorial_loop` |
| 2698–2703 | 69 | Illustration 9: is `x` a palindrome? | `palTest_eq` |
| 2768, 2736–2745 | 70 | "A very important illustration of for loop": `n` numbers in descending order | `sortK_descPos` |
| 2796–2808 | 71 | `HCF(a₁, …, a_n)`: a for loop around a while loop | `hcf_many` |
| 2810–2813 | 72 | `LCM(a₁, …, a_n)` | `lcm_eq_prod_div_gcd` |

In each example the notebook's sequences are *defined by its own recursion* (with the determinant functions
`(…)_f` as written), and the theorem says what the sum computes and for which inputs.

## Notation

| Notebook | Lean |
|---|---|
| `ᵇR_a` (remainder of `b` on division by `a`) | `b % a` |
| `[x/y]` (whole quotient) | `x / y` on `ℕ` or `ℤ` |
| `⌊x` (factorial) | `x.factorial` |
| `(R)_f` (determinant function: `0` if `R` is true, `1` if false) | `Rf R` |
| `g\|x\|` | `g \|x\|` |
| `Σ_{n=0}^{∞}` with finitely many non-zero terms | `∑ᶠ n, …` |
-/

namespace Rediscovery.V2.Relational

open Finset

/-! ## Two helpers -/

/-- A series whose terms are `0` from the `N`th on: its sum over all `n` is the sum of the first `N`
terms. This is how every `Σ_{n=0}^{∞}` of the notebook's stopping loops is read. -/
theorem finsum_eq_sum_range {M : Type*} [AddCommMonoid M] (u : ℕ → M) {N : ℕ}
    (h : ∀ n, N ≤ n → u n = 0) : ∑ᶠ n, u n = ∑ n ∈ range N, u n := by
  apply finsum_eq_sum_of_support_subset
  intro n hn
  rw [coe_range, Set.mem_Iio]
  by_contra hlt
  exact hn (h n (not_lt.mp hlt))

section

variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] [Div α] [MulDivCancelClass α]

/-- **Notebook line 2598 (page 66).** "Here the condition is `ᵇR_a != 0` ∴ `f_n = g(|ᵇⁿR_{aₙ}|)`".

The loop function of the relation `x != 0` is `g|x|`: by Summary 14.6 (line 2543),
`(x != 0)_f = 1 − g(|x − 0|)`, and `f = 1 − (x != 0)_f`.

*Faithfulness: FAITHFUL.* -/
theorem Lf_ne_zero_eq (x : α) : (Lf (x ≠ 0) : α) = g |x| := by
  rw [Lf, Rf_ne_second_form, sub_zero, sub_sub_cancel]

end

/-- The loop function of "not `Q`" is the determinant function of `Q`: `1 − (1 − Q_f) = Q_f`. So for a
loop `while (not Q)`, the notebook's `f_n` is `(Q)_f` itself, as in illustrations 4, 5, 6, 8 and 9. -/
theorem Lf_not {α : Type*} [CommRing α] (Q : Prop) : (Lf (¬Q) : α) = Rf Q := by
  by_cases h : Q
  · rw [Lf_of_false (not_not.mpr h), Rf_of_true h]
  · rw [Lf_of_true h, Rf_of_false h]

/-! ## Example (1): `HCF(a, b)` (lines 2595–2604, pages 66–67) -/

/-- The condition of the HCF loop on the state `(a, b)`: "`ᵇR_a != 0`". -/
def hcfCond (s : ℤ × ℤ) : Prop := s.2 % s.1 ≠ 0

/-- The update of the HCF loop: "`φ(a_n) = ᵇⁿR_{aₙ}`, `Φ(b_n) = a_n`. Since after each execution, a is
substituted by `ᵇR_a` and b by a" (line 2601). -/
def hcfStep (s : ℤ × ℤ) : ℤ × ℤ := (s.2 % s.1, s.1)

/-- **Notebook lines 2595–2602 (pages 66–67).** The state `(a_n, b_n)` of the HCF loop, by (iii) and (i)
with `f_n = g(|ᵇⁿR_{aₙ}|)`:
`a_{n+1} = a_n + g(|b_n % a_n|)·(b_n % a_n − a_n)`, `b_{n+1} = b_n + g(|b_n % a_n|)·(a_n − b_n)`. -/
def hcfSeq (a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (a, b)
  | n + 1 =>
    ((hcfSeq a b n).1 + g |(hcfSeq a b n).2 % (hcfSeq a b n).1| *
        ((hcfSeq a b n).2 % (hcfSeq a b n).1 - (hcfSeq a b n).1),
     (hcfSeq a b n).2 + g |(hcfSeq a b n).2 % (hcfSeq a b n).1| *
        ((hcfSeq a b n).1 - (hcfSeq a b n).2))

/-- `a_n` of the HCF loop. -/
def hcfA (a b : ℤ) (n : ℕ) : ℤ := (hcfSeq a b n).1

/-- `b_n` of the HCF loop. -/
def hcfB (a b : ℤ) (n : ℕ) : ℤ := (hcfSeq a b n).2

/-- **Notebook line 2604 (page 67).** "∴ The mathematical expression will be
`HCF(a, b) = a + Σ_{n=0}^{∞} g(|ᵇⁿR_{aₙ}|)·(ᵇⁿR_{aₙ} − a_n)` (from (iv))". The right-hand side, as a
definition. -/
noncomputable def hcfExpr (a b : ℤ) : ℤ :=
  a + ∑ᶠ n, g |hcfB a b n % hcfA a b n| * (hcfB a b n % hcfA a b n - hcfA a b n)

/-- The notebook's sequences `a_n, b_n` are the general recursion (i)–(iii) of `L2201_Loops.lean` for the
loop `while (b % a != 0) { (a, b) := (b % a, a) }`. -/
theorem hcfSeq_eq_loopSeq (a b : ℤ) (n : ℕ) :
    hcfSeq a b n = loopSeq ℤ hcfCond hcfStep (a, b) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hL : (Lf (hcfCond (hcfSeq a b n)) : ℤ) = g |(hcfSeq a b n).2 % (hcfSeq a b n).1| :=
      Lf_ne_zero_eq _
    rw [loopSeq_succ, ← ih, passExpr, hL]
    rfl

/-- **Notebook lines 2595–2602.** The sequences are the Euclidean algorithm run for at most `n` divisions:
"divide b by a. Then if the remainder r is non-zero, a is substituted by r and b by a. The division process
is continued until remainder becomes zero."

*Faithfulness: FAITHFUL, DETAIL ADDED (the general theorem `loopSeq_eq_whileFuel`).* -/
theorem hcfSeq_eq_whileFuel (a b : ℤ) (n : ℕ) :
    hcfSeq a b n = whileFuel hcfCond hcfStep n (a, b) := by
  rw [hcfSeq_eq_loopSeq, loopSeq_eq_whileFuel]

/-- The partial sums of the notebook's expression are the `a_n`. -/
theorem hcf_sum (a b : ℤ) (N : ℕ) :
    a + ∑ n ∈ range N, g |hcfB a b n % hcfA a b n| * (hcfB a b n % hcfA a b n - hcfA a b n)
      = hcfA a b N := by
  induction N with
  | zero => simp [hcfA, hcfSeq]
  | succ N ih => rw [sum_range_succ, ← add_assoc, ih]; rfl

/-- **Notebook line 2595 (page 66).** "The division process is continued until remainder becomes zero. In
that instant, the value of a is the HCF of initial a, b."

After at least `a` passes, `a_N` is the HCF. This is Euclid's algorithm (*Elements* VII.2).

*Faithfulness: GAP FILLED. The notebook takes for granted (a) that the division process stops and (b) that
the last divisor is the HCF. Both are filled here from the library: (a) the remainder is smaller than the
divisor, so `a_n` falls until the loop stops, within `a` passes; (b) `HCF(b % a, a) = HCF(a, b)` at every
step.* -/
theorem hcfA_eq_gcd {a : ℤ} (ha : 0 < a) (b : ℤ) {N : ℕ} (hN : a.toNat ≤ N) :
    hcfA a b N = Int.gcd a b ∧ hcfB a b N % hcfA a b N = 0 := by
  -- the loop invariant: the divisor is positive and the HCF of the pair has not changed
  have hinv : ∀ s : ℤ × ℤ, (0 < s.1 ∧ Int.gcd s.1 s.2 = Int.gcd a b) → hcfCond s →
      (0 < (hcfStep s).1 ∧ Int.gcd (hcfStep s).1 (hcfStep s).2 = Int.gcd a b) := by
    rintro ⟨x, y⟩ ⟨hx, hg⟩ hC
    refine ⟨lt_of_le_of_ne (Int.emod_nonneg y hx.ne') (Ne.symm hC), ?_⟩
    show Int.gcd (y % x) x = Int.gcd a b
    rw [← hg, Int.emod_def, Int.gcd_sub_mul_left_left, Int.gcd_comm]
  -- the divisor falls at every division
  have hmeas : ∀ s : ℤ × ℤ, (0 < s.1 ∧ Int.gcd s.1 s.2 = Int.gcd a b) → hcfCond s →
      (hcfStep s).1.toNat < s.1.toNat := by
    rintro ⟨x, y⟩ ⟨hx, _⟩ _
    have h1 : y % x < x := Int.emod_lt_of_pos y hx
    have h2 : 0 ≤ y % x := Int.emod_nonneg y hx.ne'
    show (y % x).toNat < x.toNat
    omega
  have h0 : 0 < ((a, b) : ℤ × ℤ).1 ∧ Int.gcd ((a, b) : ℤ × ℤ).1 ((a, b) : ℤ × ℤ).2 = Int.gcd a b :=
    ⟨ha, rfl⟩
  -- so the loop has stopped after a passes
  have hstop : ¬ hcfCond (loopSeq ℤ hcfCond hcfStep (a, b) a.toNat) :=
    loopSeq_halted_of_measure ℤ (fun s : ℤ × ℤ => s.1.toNat) h0 hinv hmeas
  obtain ⟨hx, hg⟩ := loopSeq_invariant ℤ (C := hcfCond) (step := hcfStep) h0 hinv a.toNat
  have hrem : (loopSeq ℤ hcfCond hcfStep (a, b) a.toNat).2 %
      (loopSeq ℤ hcfCond hcfStep (a, b) a.toNat).1 = 0 := not_not.mp hstop
  have hdvd := Int.dvd_of_emod_eq_zero hrem
  have hEq : hcfSeq a b N = loopSeq ℤ hcfCond hcfStep (a, b) a.toNat := by
    rw [hcfSeq_eq_loopSeq, loopSeq_const_of_false ℤ hstop hN]
  unfold hcfA hcfB
  rw [hEq]
  exact ⟨by rw [← hg, Int.gcd_eq_left hx.le hdvd], hrem⟩

/-- **Notebook line 2604 (page 67), Example (1).**
`HCF(a, b) = a + Σ_{n=0}^{∞} g(|ᵇⁿR_{aₙ}|)·(ᵇⁿR_{aₙ} − a_n)`.

True for every whole number `a > 0` and every integer `b`. The sum has at most `a` non-zero terms.
(For `a = 0` the first division is by zero. The notebook does not state `a > 0`; "divide b by a" assumes
it.)

*Faithfulness: FAITHFUL, DETAIL ADDED. "From (iv)": the partial sums are the `a_n` (`hcf_sum`), and the
`a_n` end at the HCF (`hcfA_eq_gcd`, which fills the two steps the notebook takes for granted).* -/
theorem hcf_expression {a : ℤ} (ha : 0 < a) (b : ℤ) :
    (∀ N, a.toNat ≤ N →
      a + ∑ n ∈ range N, g |hcfB a b n % hcfA a b n| * (hcfB a b n % hcfA a b n - hcfA a b n)
        = Int.gcd a b) ∧
    hcfExpr a b = Int.gcd a b := by
  have hfin : ∀ N, a.toNat ≤ N →
      a + ∑ n ∈ range N, g |hcfB a b n % hcfA a b n| * (hcfB a b n % hcfA a b n - hcfA a b n)
        = Int.gcd a b := fun N hN => by rw [hcf_sum, (hcfA_eq_gcd ha b hN).1]
  refine ⟨hfin, ?_⟩
  have hzero : ∀ n, a.toNat ≤ n →
      g |hcfB a b n % hcfA a b n| * (hcfB a b n % hcfA a b n - hcfA a b n) = 0 := by
    intro n hn
    rw [(hcfA_eq_gcd ha b hn).2, abs_zero, g_zero, zero_mul]
  rw [hcfExpr, finsum_eq_sum_range _ hzero, hfin _ le_rfl]

/-- The expression and the program: the notebook's value is the first component of the state in which
`while (b % a != 0) { (a, b) := (b % a, a) }` stops. -/
theorem hcfExpr_eq_whileLoop {a : ℤ} (ha : 0 < a) (b : ℤ) :
    hcfExpr a b = (whileLoop hcfCond hcfStep (a, b)).1 := by
  have h := hcfA_eq_gcd ha b (le_refl a.toNat)
  have hstop : ¬ hcfCond (loopSeq ℤ hcfCond hcfStep (a, b) a.toNat) := by
    rw [← hcfSeq_eq_loopSeq]; exact not_not.mpr h.2
  rw [(hcf_expression ha b).2, ← h.1, (whileLoop_eq_loopSeq ℤ hstop).2, ← hcfSeq_eq_loopSeq]
  rfl

/-- A check by direct computation: `HCF(12, 18)`. The states are `(12, 18)`, `(6, 12)`, `(6, 12)`, …; the
terms of the sum are `−6, 0, 0, …`; and `12 − 6 = 6`. Also `HCF(21, 6) = 3` in three divisions. -/
theorem hcf_examples :
    hcfSeq 12 18 1 = (6, 12) ∧ hcfSeq 12 18 2 = (6, 12) ∧ hcfSeq 12 18 5 = (6, 12) ∧
    hcfSeq 21 6 1 = (6, 21) ∧ hcfSeq 21 6 2 = (3, 6) ∧ hcfSeq 21 6 3 = (3, 6) := by
  decide

/-! ## Example (2): `e` as the value of an infinite loop (lines 2607–2612, page 67) -/

/-- **Notebook lines 2607–2610 (page 67).** "e can be considered as a value returned by an infinite loop.
Hence the condition must remain same throughout and be true. For that `f_n` will be always 1 for all values
of n. `φ(a_n) = a_n + 1/n!`, where `a = 0`."

After `N` passes the value is the `N`th partial sum of the series.

*Faithfulness: FAITHFUL.* -/
theorem e_loop (N : ℕ) :
    forSeq (fun n (a : ℝ) => a + 1 / (n.factorial : ℝ)) 0 N = ∑ n ∈ range N, 1 / (n.factorial : ℝ) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [sum_range_succ, ← ih]; rfl

/-- **Notebook lines 2608 and 2612 (page 67).** "We know, `e = 1 + 1/1! + 1/2! + … ∞`" and "∴ Mathematical
exp. is `e = Σ_{n=0}^{∞} 1/n!`".

*Faithfulness: STATEMENT ONLY. The notebook quotes the series for `e` ("We know"); the convergence is
taken from the library.* -/
theorem e_series : HasSum (fun n : ℕ => 1 / (n.factorial : ℝ)) (Real.exp 1) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  simp only [one_pow] at h
  rw [Real.exp_eq_exp_ℝ]
  exact h

/-- The value of the infinite loop: the values `a_N` after `N` passes tend to `e`. This is the notebook's
"`f = φ(a_∞)`" (line 2592) for this loop. -/
theorem e_loop_tendsto :
    Filter.Tendsto (fun N => forSeq (fun n (a : ℝ) => a + 1 / (n.factorial : ℝ)) 0 N) Filter.atTop
      (nhds (Real.exp 1)) := by
  have h := e_series.tendsto_sum_nat
  simp only [← e_loop] at h
  exact h

/-! ## Illustration 4: the power of `P` in `x!` (lines 2663–2669, page 68) -/

/-- A sum over `1, …, N` as a sum over the passes `n = 0, …, N − 1`. -/
theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ i ∈ Icc 1 N, f i = ∑ n ∈ range N, f (n + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)), ih, sum_range_succ]

/-- **Notebook lines 2664–2669 (page 68).** "`Φ(k_n) = k_n + f_n`, `k₀ = 1`, `f_n = (P^{k_n} > x)_f`": the
exponent `k_n` reached after `n` passes. It goes up by one as long as `P^{k_n} ≤ x`. -/
noncomputable def expK (P x : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => expK P x n + Rf (P ^ expK P x n > x)

/-- One pass of the exponent loop as a conditional statement: `while (P^k <= x) k := k + 1`. -/
theorem expK_succ (P x n : ℕ) :
    expK P x (n + 1) = if P ^ expK P x n ≤ x then expK P x n + 1 else expK P x n := by
  show expK P x n + Rf (P ^ expK P x n > x) = _
  by_cases h : P ^ expK P x n ≤ x
  · rw [ite_eq_left h, Rf_of_false (not_lt.mpr h)]
  · rw [ite_eq_right h, Rf_of_true (not_le.mp h), add_zero]

/-- While `Pⁿ ≤ x` the exponent after `n` passes is `n + 1`. -/
theorem expK_eq {P x : ℕ} (hP : 0 < P) (n : ℕ) (h : n = 0 ∨ P ^ n ≤ x) : expK P x n = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hle : P ^ (n + 1) ≤ x := h.resolve_left (Nat.succ_ne_zero n)
    have hle' : P ^ n ≤ x := le_trans (Nat.pow_le_pow_right hP (Nat.le_succ n)) hle
    have hk := ih (Or.inr hle')
    show expK P x n + Rf (P ^ expK P x n > x) = n + 1 + 1
    rw [hk, Rf_of_false (not_lt.mpr hle)]

/-- The `n`th term of the notebook's sum is `[x/P^{n+1}]`: where the factor `(P^{k_n} > x)_f` is `0`, the
quotient is `0` too. -/
theorem legendre_term {P x : ℕ} (hP : 0 < P) (n : ℕ) :
    Rf (P ^ expK P x n > x) * (x / P ^ (n + 1)) = x / P ^ (n + 1) := by
  by_cases h : P ^ (n + 1) ≤ x
  · have hle' : P ^ n ≤ x := le_trans (Nat.pow_le_pow_right hP (Nat.le_succ n)) h
    rw [expK_eq hP n (Or.inr hle'), Rf_of_false (not_lt.mpr h), one_mul]
  · rw [Nat.div_eq_of_lt (not_le.mp h), mul_zero]

/-- **Notebook lines 2663–2669 (page 68), illustration 4.**
`ᴾE_{⌊x} = Σ_{n=0}^{∞} (P^{k_n} > x)_f·[x/P^{n+1}]`, "Here `φ(a_n) = a_n + [x/P^{n+1}]`, `a₀ = 0`;
`Φ(k_n) = k_n + f_n`, `k₀ = 1`; `f_n = (P^{k_n} > x)_f`."

The power of the prime `P` in `x!`, written as the loop
`k := 1; a := 0; while (P^k <= x) { a := a + [x/P^k]; k := k + 1 }`. This is Legendre's formula (1808), which
Volume 1 proves on page 47 (`V1.Ch5.legendre`); it is used here.

*Faithfulness: STATEMENT ONLY. The notebook gives the expression "without proof". Proved from Volume 1's
theorem: while the loop runs `k_n = n + 1`, and after it stops the quotients are `0`.* -/
theorem legendre_loop {P : ℕ} (hP : P.Prime) (x : ℕ) :
    multiplicity P x.factorial = ∑ᶠ n, Rf (P ^ expK P x n > x) * (x / P ^ (n + 1)) := by
  have hx : x < P ^ (x + 1) :=
    (Nat.lt_pow_self hP.one_lt).trans_le (Nat.pow_le_pow_right hP.pos (Nat.le_succ x))
  have hzero : ∀ n, x ≤ n → Rf (P ^ expK P x n > x) * (x / P ^ (n + 1)) = 0 := by
    intro n hn
    rw [legendre_term hP.pos]
    exact Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right hP.pos (Nat.succ_le_succ hn)))
  rw [finsum_eq_sum_range _ hzero, Rediscovery.V1.Ch5.legendre hP hx, sum_Icc_one_eq_sum_range]
  exact (sum_congr rfl fun n _ => legendre_term hP.pos n).symm

/-! ## Illustration 5: is `x` prime? (lines 2671–2674, page 68) -/

/-- **Notebook line 2674 (page 68).** "`q_{n+1} = q_n + (x % q_n == 0)_f`, `q = 2`": the trial divisor
after `n` passes. It goes up by one until it divides `x`. -/
noncomputable def primeQ (x : ℕ) : ℕ → ℕ
  | 0 => 2
  | n + 1 => primeQ x n + Rf (x % primeQ x n = 0)

/-- One pass as a conditional statement: `while (x % q != 0) q := q + 1`. -/
theorem primeQ_succ (x n : ℕ) :
    primeQ x (n + 1) = if x % primeQ x n = 0 then primeQ x n else primeQ x n + 1 := by
  show primeQ x n + Rf (x % primeQ x n = 0) = _
  by_cases h : x % primeQ x n = 0
  · rw [ite_eq_left h, Rf_of_true h, add_zero]
  · rw [ite_eq_right h, Rf_of_false h]

/-- The trial divisor after `n` passes is `n + 2`, until it reaches the least factor of `x` greater
than 1 (`x.minFac`), where it stays. -/
theorem primeQ_eq {x : ℕ} (hx : 2 ≤ x) (n : ℕ) : primeQ x n = min (n + 2) x.minFac := by
  have hm2 : 2 ≤ x.minFac := (Nat.minFac_prime (by omega)).two_le
  induction n with
  | zero => show 2 = min (0 + 2) x.minFac; omega
  | succ n ih =>
    show primeQ x n + Rf (x % primeQ x n = 0) = min (n + 1 + 2) x.minFac
    rw [ih]
    by_cases hlt : n + 2 < x.minFac
    · have hq : min (n + 2) x.minFac = n + 2 := by omega
      have hnd : ¬ x % (n + 2) = 0 := fun h0 => by
        have := Nat.minFac_le_of_dvd (by omega : 2 ≤ n + 2) (Nat.dvd_of_mod_eq_zero h0)
        omega
      rw [hq, Rf_of_false hnd]; omega
    · have hq : min (n + 2) x.minFac = x.minFac := by omega
      rw [hq, Rf_of_true (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x))]; omega

/-- **Notebook line 2673 (page 68).** The sum inside `f₁`: `Σ_{n=0}^{∞} (x % q_n == 0)_f`, the number of
passes the loop makes. -/
noncomputable def primeCount (x : ℕ) : ℕ := ∑ᶠ n, Rf (x % primeQ x n = 0)

/-- The number of passes is the least factor of `x` greater than 1, less 2. -/
theorem primeCount_eq {x : ℕ} (hx : 2 ≤ x) : primeCount x + 2 = x.minFac := by
  have hmle : x.minFac ≤ x := Nat.minFac_le (by omega)
  have hzero : ∀ n, x ≤ n → Rf (x % primeQ x n = 0) = 0 := by
    intro n hn
    have hq : primeQ x n = x.minFac := by rw [primeQ_eq hx]; omega
    rw [hq, Rf_of_true (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x))]
  have hsum : ∀ N, 2 + ∑ n ∈ range N, Rf (x % primeQ x n = 0) = primeQ x N := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih => rw [sum_range_succ, ← add_assoc, ih]; rfl
  have h := hsum x
  rw [primeQ_eq hx] at h
  rw [primeCount, finsum_eq_sum_range _ hzero]
  omega

/-- **Notebook lines 2671–2673 (page 68), illustration 5.** "To check whether x is prime or not. Return 1
as truth value and 0 as false value. `f(x) = 1 − f₁` where
`f₁ = ((Σ_{n=0}^{∞} (x % q_n == 0)_f) == (x − 2))_f`". -/
noncomputable def primeTest (x : ℕ) : ℕ := 1 - Rf (primeCount x = x - 2)

/-- **Notebook lines 2671–2674 (page 68), illustration 5.** The expression returns `1` for a prime and `0`
for a composite number: the loop counts up from 2 to the least factor of `x`, and `x` is prime exactly when
that takes `x − 2` passes.

True for `x ≥ 2`. **For `x = 1` the loop never stops** (no `q ≥ 2` divides 1), every term of the sum is 1,
and the expression has no value; the notebook does not exclude it.

*Faithfulness: STATEMENT ONLY. Given "without proof"; proved from the least factor (`Nat.minFac`).* -/
theorem primeTest_eq {x : ℕ} (hx : 2 ≤ x) :
    (x.Prime → primeTest x = 1) ∧ (¬ x.Prime → primeTest x = 0) := by
  have hc := primeCount_eq hx
  have hm2 : 2 ≤ x.minFac := (Nat.minFac_prime (by omega)).two_le
  constructor
  · intro hp
    have h : primeCount x = x - 2 := by rw [hp.minFac_eq] at hc; omega
    rw [primeTest, Rf_of_true h, Nat.sub_zero]
  · intro hnp
    have h : ¬ primeCount x = x - 2 := fun h =>
      hnp (Nat.prime_def_minFac.mpr ⟨hx, by omega⟩)
    rw [primeTest, Rf_of_false h, Nat.sub_self]

/-- For `x = 1` every term of the sum is `1`: the loop does not stop. -/
theorem primeTest_one_diverges (n : ℕ) : Rf (1 % primeQ 1 n = 0) = (1 : ℕ) ∧ primeQ 1 n = n + 2 := by
  induction n with
  | zero => exact ⟨Rf_of_false (by decide), rfl⟩
  | succ n ih =>
    have hq : primeQ 1 (n + 1) = n + 1 + 2 := by
      show primeQ 1 n + Rf (1 % primeQ 1 n = 0) = n + 1 + 2
      rw [ih.1, ih.2]
    refine ⟨?_, hq⟩
    rw [hq, Rf_of_false]
    rw [Nat.mod_eq_of_lt (by omega)]
    exact one_ne_zero

/-! ## Illustration 6: is `x` a perfect number? (lines 2678–2681, page 68) -/

/-- **Notebook line 2681 (page 68).** "`q_{n+1} = q_n + (q_n >= x)_f`, `q = 1`": the trial divisor, going
up by one until it reaches `x`. -/
noncomputable def perfQ (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => perfQ x n + Rf (perfQ x n ≥ x)

/-- The trial divisor after `n` passes is `n + 1`, until it reaches `x`. -/
theorem perfQ_eq {x : ℕ} (hx : 1 ≤ x) (n : ℕ) : perfQ x n = min (n + 1) x := by
  induction n with
  | zero => show 1 = min (0 + 1) x; omega
  | succ n ih =>
    show perfQ x n + Rf (perfQ x n ≥ x) = min (n + 1 + 1) x
    rw [ih]
    by_cases hlt : n + 1 < x
    · have hq : min (n + 1) x = n + 1 := by omega
      rw [hq, Rf_of_false (not_le.mpr hlt)]; omega
    · have hq : min (n + 1) x = x := by omega
      rw [hq, Rf_of_true (le_refl x)]; omega

/-- **Notebook line 2680 (page 68).** "where `f = Σ_{n=0}^{∞} (q_n >= x)_f (x % q_n != 0)_f · q_n`": the sum
of the divisors of `x` that are less than `x`. -/
noncomputable def perfSum (x : ℕ) : ℕ :=
  ∑ᶠ n, Rf (perfQ x n ≥ x) * Rf (x % perfQ x n ≠ 0) * perfQ x n

/-- The `n`th term: the divisor `n + 1` if it is less than `x` and divides `x`, otherwise `0`. -/
theorem perf_term {x : ℕ} (hx : 1 ≤ x) (n : ℕ) :
    Rf (perfQ x n ≥ x) * Rf (x % perfQ x n ≠ 0) * perfQ x n
      = if n + 1 < x ∧ (n + 1) ∣ x then n + 1 else 0 := by
  rw [perfQ_eq hx]
  by_cases hlt : n + 1 < x
  · have hq : min (n + 1) x = n + 1 := by omega
    rw [hq, Rf_of_false (not_le.mpr hlt), one_mul]
    by_cases hd : (n + 1) ∣ x
    · rw [ite_eq_left ⟨hlt, hd⟩, Rf_of_false (not_not.mpr (Nat.mod_eq_zero_of_dvd hd)), one_mul]
    · rw [ite_eq_right (fun h => hd h.2),
        Rf_of_true (fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)), zero_mul]
  · have hq : min (n + 1) x = x := by omega
    rw [hq, Rf_of_true (le_refl x), zero_mul, zero_mul, ite_eq_right (fun h => hlt h.1)]

/-- The sum of the loop is the sum of the proper divisors of `x`. -/
theorem perfSum_eq {x : ℕ} (hx : 1 ≤ x) : perfSum x = ∑ d ∈ x.properDivisors, d := by
  have hzero : ∀ n, x ≤ n → Rf (perfQ x n ≥ x) * Rf (x % perfQ x n ≠ 0) * perfQ x n = 0 := by
    intro n hn
    rw [perf_term hx, ite_eq_right (fun h => by omega)]
  rw [perfSum, finsum_eq_sum_range _ hzero, sum_congr rfl (fun n _ => perf_term hx n),
    ← sum_Icc_one_eq_sum_range (fun d => if d < x ∧ d ∣ x then d else 0) x, ← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext d
  rw [mem_filter, mem_Icc, Nat.mem_properDivisors]
  constructor
  · rintro ⟨_, hlt, hd⟩; exact ⟨hd, hlt⟩
  · rintro ⟨hd, hlt⟩
    have hd0 : d ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hd; omega
    exact ⟨⟨by omega, by omega⟩, hlt, hd⟩

/-- **Notebook lines 2678–2679 (page 68), illustration 6.** "To check whether x is perfect no. or not.
`f(x) = 1 − (f == x)_f`". -/
noncomputable def perfTest (x : ℕ) : ℕ := 1 - Rf (perfSum x = x)

/-- **Notebook lines 2678–2681 (page 68), illustration 6.** The expression returns `1` for a perfect number
(a number equal to the sum of its smaller divisors) and `0` otherwise. True for `x ≥ 1`. (For `x = 0` the
loop makes no pass, the sum is `0 = x`, and the expression returns 1.)

*Faithfulness: STATEMENT ONLY. Given "without proof".* -/
theorem perfTest_eq {x : ℕ} (hx : 1 ≤ x) :
    (x.Perfect → perfTest x = 1) ∧ (¬ x.Perfect → perfTest x = 0) := by
  have hs := perfSum_eq hx
  have hiff := Nat.perfect_iff_sum_properDivisors (n := x) (by omega)
  constructor
  · intro hp
    rw [perfTest, Rf_of_true (by rw [hs]; exact hiff.mp hp), Nat.sub_zero]
  · intro hnp
    rw [perfTest, Rf_of_false (fun h => hnp (hiff.mpr (by rw [← hs]; exact h))), Nat.sub_self]

/-- Checks: 6 and 28 are perfect, 12 is not; 7 is prime, 9 is not. -/
theorem prime_perfect_examples :
    perfTest 6 = 1 ∧ perfTest 28 = 1 ∧ perfTest 12 = 0 ∧ primeTest 7 = 1 ∧ primeTest 9 = 0 := by
  have h6 : Nat.Perfect 6 := (Nat.perfect_iff_sum_properDivisors (by norm_num)).mpr (by decide)
  have h28 : Nat.Perfect 28 := (Nat.perfect_iff_sum_properDivisors (by norm_num)).mpr (by decide)
  have h12 : ¬ Nat.Perfect 12 := fun h =>
    absurd ((Nat.perfect_iff_sum_properDivisors (by norm_num)).mp h) (by decide)
  exact ⟨(perfTest_eq (by norm_num)).1 h6, (perfTest_eq (by norm_num)).1 h28,
    (perfTest_eq (by norm_num)).2 h12, (primeTest_eq (by norm_num)).1 (by norm_num),
    (primeTest_eq (by norm_num)).2 (by norm_num)⟩

/-! ## Illustration 8: the factorial (lines 2693–2696, page 69) -/

/-- **Notebook line 2695 (page 69).** "`q_{n+1} = q_n + f_n`, `q = 1`", with `f_n = (q_n > x)_f`: the
counter, going up by one while it is at most `x`. -/
noncomputable def factQ (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => factQ x n + Rf (factQ x n > x)

/-- **Notebook line 2696 (page 69).** "`a_{n+1} = a_n + f_n·a_n(q_n − 1)`, `a = 1`": the running product.
(While `f_n = 1` this is `a_{n+1} = a_n·q_n`.) -/
noncomputable def factA (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => factA x n + Rf (factQ x n > x) * factA x n * (factQ x n - 1)

/-- The counter after `n` passes. -/
theorem factQ_eq (x n : ℕ) : factQ x n = min n x + 1 := by
  induction n with
  | zero => show 1 = min 0 x + 1; omega
  | succ n ih =>
    show factQ x n + Rf (factQ x n > x) = min (n + 1) x + 1
    rw [ih]
    by_cases hlt : n < x
    · have hq : min n x = n := by omega
      rw [hq, Rf_of_false (by omega)]; omega
    · have hq : min n x = x := by omega
      rw [hq, Rf_of_true (by omega)]; omega

/-- The running product after `n` passes is the factorial of `n`, until `n` reaches `x`. -/
theorem factA_eq (x n : ℕ) : factA x n = (min n x).factorial := by
  induction n with
  | zero => show 1 = (min 0 x).factorial; rw [Nat.zero_min]; rfl
  | succ n ih =>
    show factA x n + Rf (factQ x n > x) * factA x n * (factQ x n - 1) = (min (n + 1) x).factorial
    rw [ih, factQ_eq]
    by_cases hlt : n < x
    · have hq : min n x = n := by omega
      have hq' : min (n + 1) x = n + 1 := by omega
      rw [hq, hq', Rf_of_false (by omega), one_mul, Nat.add_sub_cancel, Nat.factorial_succ]
      ring
    · have hq : min n x = x := by omega
      have hq' : min (n + 1) x = x := by omega
      rw [hq, hq', Rf_of_true (by omega), zero_mul, zero_mul, add_zero]

/-- One pass of the factorial loop as a conditional statement:
`while (q <= x) { a := a·q; q := q + 1 }`. -/
theorem fact_pass (x n : ℕ) :
    (factA x (n + 1), factQ x (n + 1))
      = if factQ x n ≤ x then (factA x n * factQ x n, factQ x n + 1) else (factA x n, factQ x n) := by
  have hq1 : 1 ≤ factQ x n := by rw [factQ_eq]; omega
  show (factA x n + Rf (factQ x n > x) * factA x n * (factQ x n - 1),
    factQ x n + Rf (factQ x n > x)) = _
  by_cases h : factQ x n ≤ x
  · rw [ite_eq_left h, Rf_of_false (not_lt.mpr h), one_mul]
    congr 1
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hq1
    rw [hc, Nat.add_sub_cancel_left]; ring
  · rw [ite_eq_right h, Rf_of_true (not_le.mp h), zero_mul, zero_mul, add_zero, add_zero]

/-- **Notebook lines 2693–2696 (page 69), illustration 8.**
`⌊x = 1 + Σ_{n=0}^{∞} f_n·a_n(q_n − 1)` where `f_n = (q_n > x)_f`, `q_{n+1} = q_n + f_n`, `q = 1`,
`a_{n+1} = a_n + f_n·a_n(q_n − 1)`, `a = 1`.

It is (iv) for the loop `a := 1; q := 1; while (q <= x) { a := a·q; q := q + 1 }`, with
`φ(a_n) − a_n = a_n·q_n − a_n = a_n(q_n − 1)`. True for every whole number `x` (`0! = 1` included).

*Faithfulness: STATEMENT ONLY. Given "without proof"; proved by finding `q_n` and `a_n` in closed form.* -/
theorem factorial_loop (x : ℕ) :
    1 + ∑ᶠ n, Rf (factQ x n > x) * factA x n * (factQ x n - 1) = x.factorial := by
  have hzero : ∀ n, x ≤ n → Rf (factQ x n > x) * factA x n * (factQ x n - 1) = 0 := by
    intro n hn
    rw [factQ_eq, Rf_of_true (by omega), zero_mul, zero_mul]
  have hsum : ∀ N, 1 + ∑ n ∈ range N, Rf (factQ x n > x) * factA x n * (factQ x n - 1)
      = factA x N := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih => rw [sum_range_succ, ← add_assoc, ih]; rfl
  rw [finsum_eq_sum_range _ hzero, hsum, factA_eq, Nat.min_self]

/-! ## Illustration 9: is `x` a palindrome? (lines 2698–2703, page 69) -/

/-- The condition of the reversing loop on the state `(a, p)`: the loop goes on while `p <= 0` is false. -/
def revCond (s : ℤ × ℤ) : Prop := ¬ s.2 ≤ 0

/-- The update of the reversing loop: `a := 10a + ᵖR₁₀`, `p := [p/10]` (the last digit of `p` is moved to
the end of `a`). -/
def revStep (s : ℤ × ℤ) : ℤ × ℤ := (10 * s.1 + s.2 % 10, s.2 / 10)

/-- **Notebook lines 2701–2703 (page 69).** The state `(a_n, p_n)` by (iii) and (i) with
`f_n = (p_n <= 0)_f`, `φ(a_n) − a_n = 9a_n + ᵖⁿR₁₀`, `Φ(p_n) = [p_n/10]`, `p = x`, `a = 0`. -/
noncomputable def revSeq (x : ℤ) : ℕ → ℤ × ℤ
  | 0 => (0, x)
  | n + 1 =>
    ((revSeq x n).1 + Rf ((revSeq x n).2 ≤ 0) * (9 * (revSeq x n).1 + (revSeq x n).2 % 10),
     (revSeq x n).2 + Rf ((revSeq x n).2 ≤ 0) * ((revSeq x n).2 / 10 - (revSeq x n).2))

/-- The notebook's sequences are the general recursion of `L2201_Loops.lean` for the loop
`while (p > 0) { a := 10a + p % 10; p := p / 10 }`. -/
theorem revSeq_eq_loopSeq (x : ℤ) (n : ℕ) : revSeq x n = loopSeq ℤ revCond revStep (0, x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hL : (Lf (revCond (revSeq x n)) : ℤ) = Rf ((revSeq x n).2 ≤ 0) := Lf_not _
    rw [loopSeq_succ, ← ih, passExpr, hL]
    apply Prod.ext
    · show (revSeq x n).1 + Rf ((revSeq x n).2 ≤ 0) * (9 * (revSeq x n).1 + (revSeq x n).2 % 10)
        = (revSeq x n).1 + Rf ((revSeq x n).2 ≤ 0) *
            (10 * (revSeq x n).1 + (revSeq x n).2 % 10 - (revSeq x n).1)
      ring
    · rfl

/-- The whole number `p` with its decimal digits in the reverse order. -/
def revNat (p : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 p).reverse

/-- What the reversing loop returns from the state `(a, p)`, given enough passes: the digits of `a`
followed by the digits of `p` reversed. -/
theorem rev_whileFuel : ∀ (N a p : ℕ), p ≤ N →
    whileFuel revCond revStep N ((a : ℤ), (p : ℤ))
      = (((a * 10 ^ (Nat.digits 10 p).length + revNat p : ℕ) : ℤ), 0) := by
  intro N
  induction N with
  | zero =>
    intro a p hp
    have hp0 : p = 0 := by omega
    subst hp0
    simp [revNat]
  | succ N ih =>
    intro a p hp
    by_cases hp0 : p = 0
    · subst hp0
      rw [whileFuel_succ_of_false (by simp [revCond])]
      simp [revNat]
    · have hpos : 0 < p := Nat.pos_of_ne_zero hp0
      have hC : revCond ((a : ℤ), (p : ℤ)) := by
        show ¬ (p : ℤ) ≤ 0
        omega
      have hstep : revStep ((a : ℤ), (p : ℤ)) = (((10 * a + p % 10 : ℕ) : ℤ), ((p / 10 : ℕ) : ℤ)) := by
        show ((10 : ℤ) * a + (p : ℤ) % 10, (p : ℤ) / 10) = _
        push_cast
        rfl
      rw [whileFuel_succ_of_true hC, hstep, ih _ _ (by omega)]
      unfold revNat
      rw [Nat.digits_def' (by norm_num : 1 < 10) hpos, List.reverse_cons, Nat.ofDigits_append,
        Nat.ofDigits_singleton, List.length_reverse, List.length_cons]
      congr 1
      push_cast
      ring

/-- After at least `x` passes the reversing loop has stopped (`p = 0`) and `a` is `x` reversed. -/
theorem revSeq_eq (x : ℕ) {N : ℕ} (hN : x ≤ N) :
    revSeq (x : ℤ) N = (((revNat x : ℕ) : ℤ), (0 : ℤ)) := by
  have h := rev_whileFuel N 0 x hN
  rw [Nat.cast_zero, zero_mul, zero_add] at h
  rw [revSeq_eq_loopSeq, loopSeq_eq_whileFuel]
  exact h

/-- **Notebook line 2701 (page 69).** "`f = Σ_{n=0}^{∞} (p_n <= 0)_f·(9a_n + ᵖⁿR₁₀)`": the value of the
reversing loop, by (iv) with `a = 0`. -/
noncomputable def revSum (x : ℤ) : ℤ :=
  ∑ᶠ n, Rf ((revSeq x n).2 ≤ 0) * (9 * (revSeq x n).1 + (revSeq x n).2 % 10)

/-- The sum of the reversing loop is the number with its digits reversed. -/
theorem revSum_eq (x : ℕ) : revSum (x : ℤ) = revNat x := by
  have hzero : ∀ n, x ≤ n →
      Rf ((revSeq (x : ℤ) n).2 ≤ 0) * (9 * (revSeq (x : ℤ) n).1 + (revSeq (x : ℤ) n).2 % 10) = 0 := by
    intro n hn
    rw [revSeq_eq x hn, Rf_of_true (le_refl (0 : ℤ)), zero_mul]
  have hsum : ∀ N, 0 + ∑ n ∈ range N,
      Rf ((revSeq (x : ℤ) n).2 ≤ 0) * (9 * (revSeq (x : ℤ) n).1 + (revSeq (x : ℤ) n).2 % 10)
        = (revSeq (x : ℤ) N).1 := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih => rw [sum_range_succ, ← add_assoc, ih]; rfl
  have h := hsum x
  rw [zero_add, revSeq_eq x le_rfl] at h
  rw [revSum, finsum_eq_sum_range _ hzero, h]

/-- **Notebook lines 2698–2699 (page 69), illustration 9.** "To check whether a no. is pallindrome or not.
`f(x) = 1 − (f == x)_f`". -/
noncomputable def palTest (x : ℤ) : ℤ := 1 - Rf (revSum x = x)

/-- **Notebook lines 2698–2703 (page 69), illustration 9.** The expression returns `1` when the whole
number `x` is equal to itself with the digits reversed, and `0` otherwise. True for every whole number
`x ≥ 0`.

*Faithfulness: STATEMENT ONLY. Given "without proof"; proved by finding what the loop
`while (p > 0) { a := 10a + p % 10; p := p / 10 }` returns.* -/
theorem palTest_eq (x : ℕ) :
    (revNat x = x → palTest (x : ℤ) = 1) ∧ (revNat x ≠ x → palTest (x : ℤ) = 0) := by
  constructor
  · intro h
    rw [palTest, revSum_eq, h, Rf_of_true rfl, sub_zero]
  · intro h
    rw [palTest, revSum_eq, Rf_of_false (fun h' => h (by exact_mod_cast h')), sub_self]

/-- "Equal to itself reversed" is the same as "the list of digits reads the same both ways". -/
theorem revNat_eq_iff (x : ℕ) : revNat x = x ↔ (Nat.digits 10 x).Palindrome := by
  rw [List.Palindrome.iff_reverse_eq]
  constructor
  · intro h
    apply Nat.ofDigits_inj_of_len_eq (by norm_num : 1 < 10) (List.length_reverse)
    · intro l hl
      exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hl)
    · intro l hl
      exact Nat.digits_lt_base (by norm_num) hl
    · rw [Nat.ofDigits_digits]; exact h
  · intro h
    rw [revNat, h, Nat.ofDigits_digits]

/-- Checks: 12321 is a palindrome, 1231 is not; 120 reversed is 21. -/
theorem palindrome_examples :
    palTest 12321 = 1 ∧ palTest 1231 = 0 ∧ revNat 120 = 21 := by
  have h1 : revNat 12321 = 12321 := by norm_num [revNat, Nat.ofDigits]
  have h2 : revNat 1231 ≠ 1231 := by norm_num [revNat, Nat.ofDigits]
  have h3 : revNat 120 = 21 := by norm_num [revNat, Nat.ofDigits]
  exact ⟨by exact_mod_cast (palTest_eq 12321).1 h1, by exact_mod_cast (palTest_eq 1231).2 h2, h3⟩

/-! ## "A very important illustration of for loop": sorting (lines 2768, 2736–2745, page 70) -/

section Sorting

variable {α : Type*} [LinearOrder α] {ι : Type*} [Fintype ι]

/-- **Notebook line 2742 (page 70), the inner for loop.** `Σ_{i=1}^{n} (a_x > a_i)_f`: with the
determinant function `0` for "true", this counts the `i` for which `a_x > a_i` is *false*, that is, the
numbers that are not smaller than `a_x` (`a_x` itself among them). -/
noncomputable def descPos (a : ι → α) (x : ι) : ℕ := ∑ i, Rf (a x > a i)

/-- **Notebook line 2742 (page 70), the outer for loop.**
`k_m = Σ_{x=1}^{n} a_x·[(Σ_{i=1}^{n} (a_x > a_i)_f) != m]_f`. -/
noncomputable def sortK [CommRing α] (a : ι → α) (m : ℕ) : α := ∑ x, a x * Rf (descPos a x ≠ m)

open Classical in
/-- The inner sum is the number of `i` with `a_i ≥ a_x`. -/
theorem descPos_eq_card (a : ι → α) (x : ι) :
    descPos a x = (univ.filter (fun i => a x ≤ a i)).card := by
  rw [descPos, card_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : a x ≤ a i
  · rw [ite_eq_left h, Rf_of_false (not_lt.mpr h)]
  · rw [ite_eq_right h, Rf_of_true (not_le.mp h)]

/-- **Notebook line 2745 (page 70).** "Again this no. will be equal to the position of `a_x` when arranged
in decending order": a larger number has a smaller count. -/
theorem descPos_lt_iff (a : ι → α) (x y : ι) : descPos a x < descPos a y ↔ a y < a x := by
  classical
  rw [descPos_eq_card, descPos_eq_card]
  constructor
  · intro h
    by_contra hnot
    have hle : a x ≤ a y := not_lt.mp hnot
    have hsub : univ.filter (fun i => a y ≤ a i) ⊆ univ.filter (fun i => a x ≤ a i) := by
      intro i hi
      rw [mem_filter] at hi ⊢
      exact ⟨hi.1, le_trans hle hi.2⟩
    exact absurd (card_le_card hsub) (not_le.mpr h)
  · intro h
    apply card_lt_card
    have hsub : univ.filter (fun i => a x ≤ a i) ⊆ univ.filter (fun i => a y ≤ a i) := by
      intro i hi
      rw [mem_filter] at hi ⊢
      exact ⟨hi.1, le_trans h.le hi.2⟩
    rw [ssubset_iff_of_subset hsub]
    exact ⟨y, mem_filter.mpr ⟨mem_univ y, le_refl _⟩,
      fun hy => absurd (mem_filter.mp hy).2 (not_le.mpr h)⟩

/-- For different numbers the positions are different. -/
theorem descPos_injective {a : ι → α} (ha : Function.Injective a) :
    Function.Injective (descPos a) := by
  intro x y hxy
  apply ha
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := (descPos_lt_iff a y x).mpr h
    omega
  · have := (descPos_lt_iff a x y).mpr h
    omega

/-- The position is at least 1 (the number itself is counted). -/
theorem descPos_pos (a : ι → α) (x : ι) : 1 ≤ descPos a x := by
  classical
  rw [descPos_eq_card]
  exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, le_refl _⟩⟩

/-- The position is at most the number of numbers. -/
theorem descPos_le (a : ι → α) (x : ι) : descPos a x ≤ Fintype.card ι := by
  classical
  rw [descPos_eq_card]
  exact card_le_univ _

/-- For `n` different numbers every position `1, …, n` is taken. -/
theorem descPos_surj {a : ι → α} (ha : Function.Injective a) {m : ℕ} (h1 : 1 ≤ m)
    (hm : m ≤ Fintype.card ι) : ∃ x, descPos a x = m := by
  classical
  have hsub : univ.image (descPos a) ⊆ Icc 1 (Fintype.card ι) := by
    intro k hk
    obtain ⟨x, _, rfl⟩ := mem_image.mp hk
    exact mem_Icc.mpr ⟨descPos_pos a x, descPos_le a x⟩
  have hcard : (Icc 1 (Fintype.card ι)).card ≤ (univ.image (descPos a)).card := by
    rw [card_image_of_injective _ (descPos_injective ha), Nat.card_Icc, card_univ]
    omega
  have heq := eq_of_subset_of_card_le hsub hcard
  have hmem : m ∈ univ.image (descPos a) := by rw [heq]; exact mem_Icc.mpr ⟨h1, hm⟩
  obtain ⟨x, _, hx⟩ := mem_image.mp hmem
  exact ⟨x, hx⟩

/-- **Notebook lines 2738–2745 (page 70), "A very important illustration of for loop".** "If
`a₁, a₂, …, a_n` be n nos., and `k₁, k₂, …, k_n` be those nos. arranged in decending order then,
`k_m = Σ_{x=1}^{n} a_x·[(Σ_{i=1}^{n} (a_x > a_i)_f) != m]_f`."

For `n` **different** numbers, `k_m` is the number that stands in position `m` of the descending order:
`k` at the position of `a_x` is `a_x`. With `descPos_lt_iff` (larger number, earlier position) and
`descPos_surj` (every position `1, …, n` is taken) this says `k₁ > k₂ > … > k_n` are the given numbers.

In modern terms this is sorting by counting ("rank sort"): each number is placed by the count of numbers
not below it.

*Faithfulness: CORRECTED. The condition that the numbers are different is added: the notebook does not state
it, and with two equal numbers the formula fails (`sortK_ties`). The proof is the notebook's Explanation: the
inner sum is the position of `a_x`; "if `Σf != m`, `(Σf != m)_f = 0` and nothing will be added in outer for
loop, otherwise `a_x` will be added ∴ `k_m = a_x`".* -/
theorem sortK_descPos [CommRing α] {a : ι → α} (ha : Function.Injective a) (x : ι) :
    sortK a (descPos a x) = a x := by
  rw [sortK, sum_eq_single x]
  · -- the term of a_x itself: (Σf != m)_f = 1
    rw [Rf_of_false (not_not.mpr rfl), mul_one]
  · -- every other number has another position: nothing is added
    intro y _ hy
    rw [Rf_of_true (fun h => hy (descPos_injective ha h)), mul_zero]
  · intro h
    exact absurd (mem_univ x) h

/-- `k₁ > k₂ > …`: an earlier position holds a larger number. -/
theorem sortK_strictAnti [CommRing α] {a : ι → α} (ha : Function.Injective a) {x y : ι}
    (h : descPos a x < descPos a y) : sortK a (descPos a y) < sortK a (descPos a x) := by
  rw [sortK_descPos ha, sortK_descPos ha]
  exact (descPos_lt_iff a x y).mp h

end Sorting

/-- **The condition the notebook leaves out.** With two equal numbers the formula does not give the sorted
list: for the numbers `1, 1` both have "position" 2, so `k₂ = 1 + 1 = 2` and `k₁ = 0`. -/
theorem sortK_ties :
    sortK (fun _ : Fin 2 => (1 : ℤ)) 1 = 0 ∧ sortK (fun _ : Fin 2 => (1 : ℤ)) 2 = 2 := by
  have hd : ∀ x : Fin 2, descPos (fun _ : Fin 2 => (1 : ℤ)) x = 2 := by
    intro x
    simp [descPos, (Rf_of_false not_false : (Rf False : ℕ) = 1)]
  constructor
  · simp [sortK, hd, (Rf_of_true trivial : (Rf True : ℤ) = 0)]
  · simp [sortK, hd, (Rf_of_false not_false : (Rf False : ℤ) = 1)]

section SortAscending

variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] {ι : Type*} [Fintype ι]

/-- **Notebook line 2768 (page 70), Note.** The inner sum for ascending order: `Σ_{i=1}^{n} (a_x < a_i)_f`,
the number of `i` with `a_i ≤ a_x`. -/
noncomputable def ascPos (a : ι → α) (x : ι) : ℕ := ∑ i, Rf (a x < a i)

/-- **Notebook line 2768 (page 70), Note.** "If `a₁ … a_n` be arranged in ascending order,
`k_m = Σ_{x=1}^{n} a_x·[(Σ_{i=1}^{n} (a_x < a_i)_f) != m]_f`". -/
noncomputable def sortKasc (a : ι → α) (m : ℕ) : α := ∑ x, a x * Rf (ascPos a x ≠ m)

/-- Ascending order of the `a` is descending order of the `−a`. -/
theorem ascPos_eq_descPos_neg (a : ι → α) (x : ι) : ascPos a x = descPos (fun i => -a i) x := by
  unfold ascPos descPos
  apply sum_congr rfl
  intro i _
  exact Rf_congr (by rw [gt_iff_lt, neg_lt_neg_iff])

/-- A smaller number has an earlier position in ascending order. -/
theorem ascPos_lt_iff (a : ι → α) (x y : ι) : ascPos a x < ascPos a y ↔ a x < a y := by
  rw [ascPos_eq_descPos_neg, ascPos_eq_descPos_neg, descPos_lt_iff, neg_lt_neg_iff]

/-- **Notebook line 2768 (page 70), Note.** For `n` different numbers, `k_m` of the Note is the number in
position `m` of the ascending order.

*Faithfulness: CORRECTED. As for the descending order, the numbers must be different. The Note gives the
formula without a reason; it is the descending formula applied to the numbers `−a_x`.* -/
theorem sortKasc_ascPos {a : ι → α} (ha : Function.Injective a) (x : ι) :
    sortKasc a (ascPos a x) = a x := by
  have hneg : Function.Injective (fun i => -a i) := fun i j h => ha (neg_injective h)
  have h := sortK_descPos hneg x
  rw [← ascPos_eq_descPos_neg] at h
  have hsum : sortK (fun i => -a i) (ascPos a x) = -sortKasc a (ascPos a x) := by
    unfold sortK sortKasc
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro y _
    rw [← ascPos_eq_descPos_neg, neg_mul]
  rw [hsum] at h
  exact neg_injective h

end SortAscending

/-! ## `HCF(a₁, …, a_n)`: a for loop around a while loop (lines 2796–2808, page 71) -/

/-- **Notebook lines 2799–2806 (page 71).** "`φ(x_m) = S_m`, `x₁ = a₁`, `S₀ = a₁`, `Φ(y_m) = a_{m+1}`, …
`S_m = x_m + Σ_{i=0}^{∞} g|ʸR_x|(ʸR_x − x)`" (the inner sum running over the while loop that starts from
`x = x_m = S_{m−1}`, `y = y_m = a_{m+1}`): `S_m` is the expression of Example (1) for the pair
`(S_{m−1}, a_{m+1})`.

The numbers are indexed from 0 here: `a 0` is the notebook's `a₁`. -/
noncomputable def hcfS (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => a 0
  | m + 1 => hcfExpr (hcfS a m) (a (m + 1))

/-- `S_m` is the HCF of `a₁, …, a_{m+1}`, and is positive (so that the next while loop can divide by it). -/
theorem hcfS_eq (a : ℕ → ℤ) (h0 : 0 < a 0) (m : ℕ) :
    0 < hcfS a m ∧ hcfS a m = (range (m + 1)).gcd a := by
  induction m with
  | zero =>
    refine ⟨h0, ?_⟩
    show a 0 = (range (0 + 1)).gcd a
    rw [zero_add, range_one, gcd_singleton]
    exact (Int.normalize_of_nonneg h0.le).symm
  | succ m ih =>
    obtain ⟨hpos, heq⟩ := ih
    have hS : hcfS a (m + 1) = Int.gcd (hcfS a m) (a (m + 1)) := (hcf_expression hpos _).2
    refine ⟨?_, ?_⟩
    · rw [hS]
      exact_mod_cast Int.gcd_pos_of_ne_zero_left _ hpos.ne'
    · rw [hS, Finset.range_add_one, Finset.gcd_insert, ← heq, Int.coe_gcd, gcd_comm]

/-- **Notebook lines 2796–2808 (page 71).**
`HCF(a₁, …, a_n) = a₁ + Σ_{m=1}^{n−1} [x_m + Σ_{i=0}^{∞} g|ʸR_x|(ʸR_x − x) − S_{m−1}]
= a₁ + Σ_{m=1}^{n−1} (S_m − S_{m−1})`. "This example illustrates the combination of for and while loops."

A for loop over the numbers (the outer sum, in the form of line 2730) whose body is the while loop of
Example (1). True when `a₁ > 0`; the other numbers may be any integers. Here `k = n − 1` is the number of
passes of the for loop.

*Faithfulness: FAITHFUL, DETAIL ADDED. The outer sum telescopes to `S_{n−1}`; that `S_m` is the HCF of the
first `m + 1` numbers is `HCF(HCF(a₁, …, a_m), a_{m+1}) = HCF(a₁, …, a_{m+1})`, which the notebook does not
state. On the page the inner loop variables carry the suffix `mn` although the inner sum runs over `i`.* -/
theorem hcf_many (a : ℕ → ℤ) (h0 : 0 < a 0) (k : ℕ) :
    a 0 + ∑ m ∈ range k, (hcfS a (m + 1) - hcfS a m) = (range (k + 1)).gcd a := by
  rw [sum_range_sub, (hcfS_eq a h0 k).2]
  show a 0 + ((range (k + 1)).gcd a - a 0) = _
  ring

/-- A check: `HCF(12, 18, 8) = 2`, by the for loop: `S₀ = 12`, `S₁ = 6`, `S₂ = 2`. -/
theorem hcf_many_example :
    hcfS (fun i => if i = 0 then 12 else if i = 1 then 18 else 8) 2 = 2 := by
  have h1 : hcfS (fun i => if i = 0 then 12 else if i = 1 then 18 else 8) 1 = 6 := by
    show hcfExpr 12 18 = 6
    rw [(hcf_expression (by norm_num) 18).2]; rfl
  show hcfExpr (hcfS (fun i => if i = 0 then 12 else if i = 1 then 18 else 8) 1) 8 = 2
  rw [h1, (hcf_expression (by norm_num) 8).2]; rfl

/-! ## `LCM(a₁, …, a_n)` (lines 2810–2813; page 72) -/

/-- **Notebook lines 2810–2811.** "2) `LCM(a₁, …, a_n) = m / HCF(m/a₁, m/a₂, …, m/a_n)` where `m = a₁a₂…a_n`".
For `n = 2` it is `LCM(a, b) = ab/HCF(b, a)`.

The notebook then writes the HCF in the denominator as the for loop of the last result (line 2812:
"`= m / (m/a₁ + Σ_{k=1}^{n−1} S_k − S_{k−1})` where all variables are as in above").

*Faithfulness: STATEMENT ONLY. No proof in the notebook. It is the number form of De Morgan's law in the
"Analogy" of lines 2120–2125 (`M/LCM(a, b) = HCF(M/a, M/b)`), for `n` numbers and `M = m`.* -/
theorem lcm_eq_prod_div_gcd {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (a : ι → ℕ)
    (ha : ∀ i ∈ s, 0 < a i) :
    s.lcm a = (∏ i ∈ s, a i) / s.gcd (fun i => (∏ j ∈ s, a j) / a i) := by
  have hmpos : 0 < ∏ i ∈ s, a i := prod_pos ha
  have hdvd : ∀ i ∈ s, a i ∣ ∏ j ∈ s, a j := fun i hi => dvd_prod_of_mem a hi
  have hL : s.lcm a ∣ ∏ i ∈ s, a i := Finset.lcm_dvd hdvd
  obtain ⟨i₀, hi₀⟩ := hs
  have hGm : s.gcd (fun i => (∏ j ∈ s, a j) / a i) ∣ ∏ i ∈ s, a i :=
    (Finset.gcd_dvd hi₀).trans (Nat.div_dvd_of_dvd (hdvd i₀ hi₀))
  -- LCM · G divides m
  have h1 : s.gcd (fun i => (∏ j ∈ s, a j) / a i) * s.lcm a ∣ ∏ i ∈ s, a i := by
    rw [← Nat.dvd_div_iff_mul_dvd hGm]
    apply Finset.lcm_dvd
    intro i hi
    rw [Nat.dvd_div_iff_mul_dvd hGm, mul_comm, ← Nat.dvd_div_iff_mul_dvd (hdvd i hi)]
    exact Finset.gcd_dvd hi
  -- m divides LCM · G
  have h2 : ∏ i ∈ s, a i ∣ s.gcd (fun i => (∏ j ∈ s, a j) / a i) * s.lcm a := by
    have hq : (∏ i ∈ s, a i) / s.lcm a ∣ s.gcd (fun i => (∏ j ∈ s, a j) / a i) := by
      apply Finset.dvd_gcd
      intro i hi
      rw [Nat.dvd_div_iff_mul_dvd (hdvd i hi)]
      calc a i * ((∏ i ∈ s, a i) / s.lcm a) ∣ s.lcm a * ((∏ i ∈ s, a i) / s.lcm a) :=
            Nat.mul_dvd_mul_right (Finset.dvd_lcm hi) _
        _ = ∏ i ∈ s, a i := Nat.mul_div_cancel' hL
    calc ∏ i ∈ s, a i = (∏ i ∈ s, a i) / s.lcm a * s.lcm a := (Nat.div_mul_cancel hL).symm
      _ ∣ s.gcd (fun i => (∏ j ∈ s, a j) / a i) * s.lcm a := Nat.mul_dvd_mul_right hq _
  have hLG := Nat.dvd_antisymm h1 h2
  have hGpos : 0 < s.gcd (fun i => (∏ j ∈ s, a j) / a i) := Nat.pos_of_dvd_of_pos hGm hmpos
  exact (Nat.div_eq_of_eq_mul_left hGpos (hLG.symm.trans (mul_comm _ _))).symm

/-- A check: `LCM(4, 6, 10) = 60 = 240/HCF(60, 40, 24)`. -/
theorem lcm_example : Nat.lcm (Nat.lcm 4 6) 10 = 60 ∧ 4 * 6 * 10 / Nat.gcd (Nat.gcd 60 40) 24 = 60 := by
  decide

end Rediscovery.V2.Relational
