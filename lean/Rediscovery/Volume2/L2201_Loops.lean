import Mathlib
import Rediscovery.Volume2.L1924_Relations

/-!
# Volume 2, lines 2546–2593 and 2729–2734: loops written as arithmetic

Notebook: `diary/volume_2/raw_research_notebook.md`, the sections "LOOP" (line 2546) and "Mathematical
expression for While loop" (line 2566, up to the first Example at line 2595), and the passage on the for loop
(lines 2729–2734). The examples are in `L2248_LoopExamples.lean`.

Everything in this file is from the pages.

## What the notebook does

A while loop "(While) pRq ? Continue : end" keeps a value `a` and two variables `p`, `q` of a relation `R`.
Each pass replaces `a, p, q` by `φ(a), Φ(p), δ(q)` (the "update functions") as long as `p R q` holds. With
`f_n = 1 − (p_n R q_n)_f` (so `f_n = 1` while the relation holds, `0` once it fails) the notebook writes

* `p_{n+1} = p_n + f_n(Φ(p_n) − p_n)` … (i)
* `q_{n+1} = q_n + f_n(δ(q_n) − q_n)` … (ii)
* `a_{n+1} = a_n + f_n(φ(a_n) − a_n)` … (iii)
* `f = a + Σ_{n=0}^{∞} f_n(φ(a_n) − a_n)` … (iv), "the generalised eqⁿ of while loop".

This file states these as definitions and proves that they compute what the program computes:

* one pass of (i)–(iii) is `if p R q then (φ a, Φ p, δ q) else (a, p, q)` (`passExpr_eq`);
* the sequence after `n` passes is the while loop run with at most `n` passes (`loopSeq_eq_whileFuel`);
* once the relation fails the sequence is constant (`loopSeq_const_of_false`), and when the loop stops at
  all, (iv) equals the value the while loop returns (`while_expression`, `WhileData.expression_iv`).

**The condition the notebook does not state in (iv):** the loop must stop (`Halts`). The notebook says so
in words before the derivation ("lets consider either a or b or both are changing after each execution so
that the loop isn't infinite"); for a loop that never stops, (iv) is an infinite series and has a value only
if the `a_n` converge (the notebook's "generalised eqⁿ of infinite series", line 2593).

**More general than the notebook's wording.** The notebook's general form has three variables, each with an
update function of that variable alone. Its own examples (HCF, factorial, palindrome) update a variable
from *several* variables (`φ(a_n) = ᵇⁿR_{aₙ}`). So the theory is stated first for any state `s` with any
update `step`, in the notebook's arithmetic form `s + f·(step(s) − s)`; the three-variable form
(`WhileData`) is the special case.

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `(While) pRq ? Continue : end` | the while loop | `whileLoop C step s₀` (its value), `whileFuel C step n s₀` (at most `n` passes) |
| `f_n = 1 − (p_n R q_n)_f` | `1` while the relation holds, `0` when it fails | `Lf (R p q)`, `W.fSeq n` |
| `φ(), Φ(), δ()` | update functions of `a`, `p`, `q` | `W.φ`, `W.Φ`, `W.δ` |
| `a_n, p_n, q_n` | values after `n` executions | `W.aSeq n`, `W.pSeq n`, `W.qSeq n` |
| `Σ_{n=0}^{∞}` (finitely many non-zero terms) | | `∑ᶠ n, …` |
| for loop, `f = a + Σ_{n=0}^{m} φ(a_n) − a_n` | | `forSeq φ a` |
-/

namespace Rediscovery.V2.Relational

/-! ## The loop function `f_n = 1 − (p_n R q_n)_f` (lines 2562–2564, page 65) -/

section LoopFunction

variable {α : Type*} [CommRing α]

/-- **Notebook lines 2563–2564 (page 65) and 2241 (page 66).** "where `f_n = 1 − (p_n R q_n)_f` …
`f_n = 0`, if R is false else `f_n = 1`."

The determinant function `R_f` is `0` for a true relation; the loop needs the opposite, so the notebook takes
`1 − R_f`. -/
noncomputable def Lf (R : Prop) : α := 1 - Rf R

/-- `f = 1` when the relation holds. -/
theorem Lf_of_true {R : Prop} (h : R) : (Lf R : α) = 1 := by rw [Lf, Rf_of_true h, sub_zero]

/-- `f = 0` when the relation is false. -/
theorem Lf_of_false {R : Prop} (h : ¬R) : (Lf R : α) = 0 := by rw [Lf, Rf_of_false h, sub_self]

/-- `f_n` is the determinant function of the complement relation. -/
theorem Lf_eq_Rf_not (R : Prop) : (Lf R : α) = Rf (¬R) := by
  by_cases h : R
  · rw [Lf_of_true h, Rf_of_false (not_not.mpr h)]
  · rw [Lf_of_false h, Rf_of_true h]

/-- **Notebook line 2586 (page 66).** "(∵ `f_n² = f_n`)".

*Faithfulness: FAITHFUL. From `f_n = 0` or `1`.* -/
theorem Lf_sq (R : Prop) : (Lf R : α) ^ 2 = Lf R := by
  by_cases h : R
  · rw [Lf_of_true h, one_pow]
  · rw [Lf_of_false h]; ring

/-- `f = 0` exactly when the relation is false (in a number system where `0 ≠ 1`). -/
theorem Lf_eq_zero_iff [Nontrivial α] (R : Prop) : (Lf R : α) = 0 ↔ ¬R := by
  by_cases h : R
  · rw [Lf_of_true h]; exact ⟨fun h1 => absurd h1 one_ne_zero, fun hR => absurd h hR⟩
  · rw [Lf_of_false h]; exact ⟨fun _ => h, fun _ => rfl⟩

/-- **Notebook lines 2561–2563 (page 65).** "Hence f can be written as, after n execution,
`f = p_n R q_n ? φ(a_n) : a_n = a_n + (φ(a_n) − a_n)·f_n`, where `f_n = 1 − (p_n R q_n)_f` … (i)".

*Faithfulness: FAITHFUL. The one-line rule of line 2278, `R ? c : d = c + (d − c)·R_f`, with `c = φ(a_n)`,
`d = a_n`, rewritten with `f_n = 1 − R_f`.* -/
theorem while_one_line (R : Prop) [Decidable R] (a a' : α) :
    (if R then a' else a) = a + (a' - a) * Lf R := by
  rw [one_line R a' a, Lf]
  ring

end LoopFunction

/-! ## One pass, and the sequence of states, for a general state (lines 2569–2577, page 66)

`σ` is the type of the state (for the notebook's three variables, `σ = α × α × α`); `C s` says that the
relation holds in the state `s`; `step s` is the state after the update functions are applied. -/

section General

variable (α : Type*) {σ : Type*} [CommRing α] [AddCommGroup σ] [Module α σ]
variable (C : σ → Prop) (step : σ → σ)

/-- **Notebook lines 2571–2575 (page 66), equations (i), (ii), (iii) at once.** One pass of the loop in the
notebook's arithmetic form: `s + f·(step(s) − s)` with `f = 1 − (C s)_f`. For the three variables this
reads `p + f(Φ(p) − p)`, `q + f(δ(q) − q)`, `a + f(φ(a) − a)`. -/
noncomputable def passExpr (s : σ) : σ := s + (Lf (C s) : α) • (step s - s)

/-- **Notebook lines 2570 and 2574 (page 66).** "if once the relation becomes false, the loop terminates.
Hence if after nth execution, `p_n R q_n` is false, p and q must not be further updated … a should also not
be updated."

So the arithmetic form of one pass is the conditional statement `if C s then step s else s`.

*Faithfulness: FAITHFUL. The two cases `f = 1` and `f = 0`.* -/
theorem passExpr_eq (s : σ) [Decidable (C s)] :
    passExpr α C step s = if C s then step s else s := by
  unfold passExpr
  by_cases h : C s
  · -- the relation holds: f = 1, the variables are updated
    rw [ite_eq_left h, Lf_of_true h, one_smul, add_sub_cancel]
  · -- the relation is false: f = 0, nothing is updated
    rw [ite_eq_right h, Lf_of_false h, zero_smul, add_zero]

/-- **Notebook line 2559 (page 65).** "let after n execution, values of a, p, q has changed to
`a_n, p_n, q_n`": the state after `n` passes, by the notebook's recursion (i)–(iii). -/
noncomputable def loopSeq (s₀ : σ) : ℕ → σ
  | 0 => s₀
  | n + 1 => passExpr α C step (loopSeq s₀ n)

@[simp] theorem loopSeq_zero (s₀ : σ) : loopSeq α C step s₀ 0 = s₀ := rfl

theorem loopSeq_succ (s₀ : σ) (n : ℕ) :
    loopSeq α C step s₀ (n + 1) = passExpr α C step (loopSeq α C step s₀ n) := rfl

/-! ### The same loop as an ordinary program -/

open Classical in
/-- One pass of the loop as a program: `if C s then step s else s`. -/
noncomputable def pass (s : σ) : σ := if C s then step s else s

open Classical in
/-- The while loop `while C s do s := step s`, allowed at most `n` passes ("fuel" `n`). An ordinary
recursive function. -/
noncomputable def whileFuel : ℕ → σ → σ
  | 0, s => s
  | n + 1, s => if C s then whileFuel n (step s) else s

/-- The loop stops: after some number of updates the relation is false. -/
def Halts (s₀ : σ) : Prop := ∃ n, ¬ C (step^[n] s₀)

open Classical in
/-- The value the while loop returns: the first state `step^[n] s₀` in which the relation is false.
(If the loop never stops, this is set to `s₀`; no theorem below uses that case.) -/
noncomputable def whileLoop (s₀ : σ) : σ :=
  if h : Halts C step s₀ then step^[Nat.find h] s₀ else s₀

variable {C step}

omit [AddCommGroup σ] in
theorem pass_of_true {s : σ} (h : C s) : pass C step s = step s := by
  classical exact ite_eq_left h

omit [AddCommGroup σ] in
theorem pass_of_false {s : σ} (h : ¬ C s) : pass C step s = s := by
  classical exact ite_eq_right h

omit [AddCommGroup σ] in
@[simp] theorem whileFuel_zero (s : σ) : whileFuel C step 0 s = s := rfl

omit [AddCommGroup σ] in
/-- With fuel left and the relation true, the loop makes one update and goes on. -/
theorem whileFuel_succ_of_true {s : σ} (h : C s) (n : ℕ) :
    whileFuel C step (n + 1) s = whileFuel C step n (step s) := by
  classical exact ite_eq_left h

omit [AddCommGroup σ] in
/-- With the relation false, the loop returns the state as it is. -/
theorem whileFuel_succ_of_false {s : σ} (h : ¬ C s) (n : ℕ) : whileFuel C step (n + 1) s = s := by
  classical exact ite_eq_right h

theorem passExpr_eq_pass (s : σ) : passExpr α C step s = pass C step s := by
  classical exact passExpr_eq α C step s

/-- The notebook's sequence is the conditional pass repeated `n` times. -/
theorem loopSeq_eq_iterate_pass (s₀ : σ) (n : ℕ) :
    loopSeq α C step s₀ n = (pass C step)^[n] s₀ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih, loopSeq_succ, passExpr_eq_pass]

omit [AddCommGroup σ] in
theorem whileFuel_eq_iterate_pass (n : ℕ) (s : σ) :
    whileFuel C step n s = (pass C step)^[n] s := by
  classical
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : C s
    · rw [pass_of_true h, ← ih]; exact ite_eq_left h
    · rw [pass_of_false h, Function.iterate_fixed (pass_of_false h) n]; exact ite_eq_right h

/-- **The notebook's equations (i)–(iii) compute the while loop.** The state after `n` passes of the
arithmetic recursion is the state of the program `while C s do s := step s` after at most `n` passes.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook derives (i)–(iii) from "the variables must not be
further updated once the relation is false" (`passExpr_eq`); the detail added is the induction on the
number of passes.* -/
theorem loopSeq_eq_whileFuel (s₀ : σ) (n : ℕ) :
    loopSeq α C step s₀ n = whileFuel C step n s₀ := by
  rw [loopSeq_eq_iterate_pass, whileFuel_eq_iterate_pass]

theorem loopSeq_succ_of_true {s₀ : σ} {n : ℕ} (h : C (loopSeq α C step s₀ n)) :
    loopSeq α C step s₀ (n + 1) = step (loopSeq α C step s₀ n) := by
  rw [loopSeq_succ, passExpr_eq_pass, pass_of_true h]

theorem loopSeq_succ_of_false {s₀ : σ} {n : ℕ} (h : ¬ C (loopSeq α C step s₀ n)) :
    loopSeq α C step s₀ (n + 1) = loopSeq α C step s₀ n := by
  rw [loopSeq_succ, passExpr_eq_pass, pass_of_false h]

/-- **Notebook line 2580 (page 66).** "But if `f_n = 0`, so is `f_{n+1}, f_{n+2}, …` and f gets a constant
value … i.e. the loop is said to be terminated."

Once the relation is false after `n` passes, the state never changes again.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's reason is (i), (ii): with `f_n = 0`, `p` and `q` are
not updated, so the relation stays false. The induction is the detail added.* -/
theorem loopSeq_const_of_false {s₀ : σ} {n : ℕ} (h : ¬ C (loopSeq α C step s₀ n)) {m : ℕ}
    (hm : n ≤ m) : loopSeq α C step s₀ m = loopSeq α C step s₀ n := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    have h' : ¬ C (loopSeq α C step s₀ m) := by rw [ih]; exact h
    rw [loopSeq_succ_of_false α h', ih]

/-- The same in terms of `f_n`: if `f_n = 0` then `f_m = 0` for every `m ≥ n`. -/
theorem Lf_loopSeq_eq_zero [Nontrivial α] {s₀ : σ} {n : ℕ}
    (h : (Lf (C (loopSeq α C step s₀ n)) : α) = 0) {m : ℕ} (hm : n ≤ m) :
    (Lf (C (loopSeq α C step s₀ m)) : α) = 0 := by
  rw [Lf_eq_zero_iff] at h ⊢
  rw [loopSeq_const_of_false α h hm]
  exact h

/-- **Notebook line 2579 (page 66).** "Until `f_n` becomes 0, i.e. Relation becomes false, `f = a_n` after
n executions": while the relation has held at every check so far, the state is the update applied `n`
times. -/
theorem loopSeq_eq_iterate {s₀ : σ} {n : ℕ} (h : ∀ k < n, C (step^[k] s₀)) :
    loopSeq α C step s₀ n = step^[n] s₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih' := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have hC : C (loopSeq α C step s₀ n) := by rw [ih']; exact h n (Nat.lt_succ_self n)
    rw [loopSeq_succ_of_true α hC, ih', Function.iterate_succ_apply']

/-- After `n` passes the state is the update applied some `j ≤ n` times, the relation having held at each
of the first `j` checks. -/
theorem loopSeq_exists_iterate (s₀ : σ) (n : ℕ) :
    ∃ j ≤ n, loopSeq α C step s₀ n = step^[j] s₀ ∧ ∀ k < j, C (step^[k] s₀) := by
  induction n with
  | zero => exact ⟨0, le_rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ n ih =>
    obtain ⟨j, hj, hjeq, hjall⟩ := ih
    by_cases hC : C (loopSeq α C step s₀ n)
    · refine ⟨j + 1, Nat.succ_le_succ hj, ?_, ?_⟩
      · rw [loopSeq_succ_of_true α hC, hjeq, Function.iterate_succ_apply']
      · intro k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
        · exact hjall k h
        · rw [h, ← hjeq]; exact hC
    · exact ⟨j, Nat.le_succ_of_le hj, by rw [loopSeq_succ_of_false α hC, hjeq], hjall⟩

/-- If the relation is false after `n` passes of the notebook's recursion, the loop stops, and the state
reached is the value the while loop returns. -/
theorem whileLoop_eq_loopSeq {s₀ : σ} {n : ℕ} (h : ¬ C (loopSeq α C step s₀ n)) :
    Halts C step s₀ ∧ whileLoop C step s₀ = loopSeq α C step s₀ n := by
  classical
  obtain ⟨j, _, hjeq, hjall⟩ := loopSeq_exists_iterate α (C := C) (step := step) s₀ n
  have hnC : ¬ C (step^[j] s₀) := by rw [← hjeq]; exact h
  have hH : Halts C step s₀ := ⟨j, hnC⟩
  have hfind : Nat.find hH = j :=
    (Nat.find_eq_iff hH).mpr ⟨hnC, fun k hk => not_not.mpr (hjall k hk)⟩
  refine ⟨hH, ?_⟩
  rw [whileLoop, dite_eq_left hH, hfind, hjeq]

omit [AddCommGroup σ] in
/-- When the loop stops, the relation is false in the state it returns. -/
theorem not_C_whileLoop {s₀ : σ} (h : Halts C step s₀) : ¬ C (whileLoop C step s₀) := by
  classical
  rw [whileLoop, dite_eq_left h]
  exact Nat.find_spec h

/-- When the loop stops, the notebook's sequence is, from some pass on, the value the loop returns. -/
theorem loopSeq_eventually_eq {s₀ : σ} (h : Halts C step s₀) :
    ∃ m, ∀ n, m ≤ n → loopSeq α C step s₀ n = whileLoop C step s₀ := by
  classical
  have hall : ∀ k < Nat.find h, C (step^[k] s₀) := fun k hk => not_not.mp (Nat.find_min h hk)
  have hm : loopSeq α C step s₀ (Nat.find h) = step^[Nat.find h] s₀ := loopSeq_eq_iterate α hall
  have hw : whileLoop C step s₀ = step^[Nat.find h] s₀ := by rw [whileLoop, dite_eq_left h]
  refine ⟨Nat.find h, fun n hn => ?_⟩
  have hnC : ¬ C (loopSeq α C step s₀ (Nat.find h)) := by rw [hm]; exact Nat.find_spec h
  rw [loopSeq_const_of_false α hnC hn, hm, hw]

/-- A property that holds at the start and is kept by every update made while the relation holds, holds
after any number of passes (a loop invariant). Used for the examples. -/
theorem loopSeq_invariant {I : σ → Prop} {s₀ : σ} (h0 : I s₀)
    (hstep : ∀ s, I s → C s → I (step s)) (n : ℕ) : I (loopSeq α C step s₀ n) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    by_cases hC : C (loopSeq α C step s₀ n)
    · rw [loopSeq_succ_of_true α hC]; exact hstep _ ih hC
    · rw [loopSeq_succ_of_false α hC]; exact ih

/-- A sufficient condition for the loop to stop, with a bound on the number of passes: a whole number
`μ(s)` that every update (made while the relation holds) makes smaller. Then the relation is false after
`μ(s₀)` passes. Used for the examples; the notebook has no general statement about termination. -/
theorem loopSeq_halted_of_measure (μ : σ → ℕ) {I : σ → Prop} {s₀ : σ} (h0 : I s₀)
    (hI : ∀ s, I s → C s → I (step s)) (hμ : ∀ s, I s → C s → μ (step s) < μ s) :
    ¬ C (loopSeq α C step s₀ (μ s₀)) := by
  have key : ∀ n, ¬ C (loopSeq α C step s₀ n) ∨ μ (loopSeq α C step s₀ n) + n ≤ μ s₀ := by
    intro n
    induction n with
    | zero => exact Or.inr le_rfl
    | succ n ih =>
      by_cases hC : C (loopSeq α C step s₀ n)
      · right
        have hle := ih.resolve_left (not_not.mpr hC)
        have hlt := hμ _ (loopSeq_invariant α h0 hI n) hC
        rw [loopSeq_succ_of_true α hC]
        omega
      · left
        rw [loopSeq_succ_of_false α hC]; exact hC
  rcases key (μ s₀) with h | h
  · exact h
  · intro hC
    have hlt := hμ _ (loopSeq_invariant α h0 hI (μ s₀)) hC
    omega

/-! ## The mathematical expression for the while loop (lines 2576–2590, page 66) -/

/-- **Notebook lines 2578–2579 (page 66).** "∴ `f = a + f₀(a₁ − a) + f₁(a₂ − a₁) + …` Until `f_n` becomes
0, i.e. Relation becomes false, `f = a_n` after n executions."

The sum up to the `N`th pass is the state after `N` passes.

*Faithfulness: FAITHFUL, DETAIL ADDED. The sum telescopes, because `f_n(a_{n+1} − a_n) = a_{n+1} − a_n`:
by (iii) the difference already has the factor `f_n`, and `f_n² = f_n` (the notebook's next step).* -/
theorem sum_loopSeq_diff (s₀ : σ) (N : ℕ) :
    s₀ + ∑ n ∈ Finset.range N, (Lf (C (loopSeq α C step s₀ n)) : α) •
      (loopSeq α C step s₀ (n + 1) - loopSeq α C step s₀ n) = loopSeq α C step s₀ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    by_cases hC : C (loopSeq α C step s₀ N)
    · rw [Lf_of_true hC, one_smul, add_sub_cancel]
    · rw [Lf_of_false hC, zero_smul, add_zero, loopSeq_succ_of_false α hC]

/-- **Notebook lines 2584–2587 (page 66), equation (iv) with a finite upper limit.** "Now, [from (iii)]
`a_n − a_{n−1} = f_{n−1}(φ(a_{n−1}) − a_{n−1})` ∴ `f = a + f₀²(φ(a) − a) + f₁²(φ(a₁) − a₁) + …`
(∵ `f_n² = f_n`) `= a + Σ f_n(φ(a_n) − a_n)`."

*Faithfulness: FAITHFUL. Each term is `a_{n+1} − a_n` by (iii), and the sum telescopes.* -/
theorem sum_loopSeq (s₀ : σ) (N : ℕ) :
    s₀ + ∑ n ∈ Finset.range N, (Lf (C (loopSeq α C step s₀ n)) : α) •
      (step (loopSeq α C step s₀ n) - loopSeq α C step s₀ n) = loopSeq α C step s₀ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; rfl

/-- **Notebook lines 2585–2590 (page 66, boxed), equation (iv): "the generalised eqⁿ of while loop".**
`f = a + Σ_{n=0}^{∞} f_n(φ(a_n) − a_n)`, where `f_n = 1 − (p_n R q_n)_f` and `p_n, q_n, a_n` are given by
(i), (ii), (iii).

When the loop stops, the infinite sum has only finitely many non-zero terms and (iv) is the value the
while loop returns.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's argument: the partial sums are the `a_n`
(`sum_loopSeq`), and after the relation fails every `f_n` is `0` (`loopSeq_const_of_false`). The detail
added is the hypothesis that the loop stops, which the notebook assumes in words (line 2552) and does not
repeat here.* -/
theorem while_expression {s₀ : σ} (h : Halts C step s₀) :
    s₀ + ∑ᶠ n, (Lf (C (loopSeq α C step s₀ n)) : α) •
      (step (loopSeq α C step s₀ n) - loopSeq α C step s₀ n) = whileLoop C step s₀ := by
  obtain ⟨m, hm⟩ := loopSeq_eventually_eq α h
  have hsupp : Function.support (fun n => (Lf (C (loopSeq α C step s₀ n)) : α) •
      (step (loopSeq α C step s₀ n) - loopSeq α C step s₀ n)) ⊆ ↑(Finset.range m) := by
    intro n hn
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    apply hn
    have hnC : ¬ C (loopSeq α C step s₀ n) := by
      rw [hm n (not_lt.mp hlt)]; exact not_C_whileLoop h
    show (Lf (C (loopSeq α C step s₀ n)) : α) • _ = 0
    rw [Lf_of_false hnC, zero_smul]
  rw [finsum_eq_sum_of_support_subset _ hsupp, sum_loopSeq, hm m le_rfl]

/-- (iv) again, for use in the examples: if the relation is false after `N` passes, the sum to any
`M ≥ N` and the infinite sum are both the value the while loop returns, `loopSeq … N`. -/
theorem while_expression_of_false {s₀ : σ} {N : ℕ} (h : ¬ C (loopSeq α C step s₀ N)) :
    (∀ M, N ≤ M → s₀ + ∑ n ∈ Finset.range M, (Lf (C (loopSeq α C step s₀ n)) : α) •
      (step (loopSeq α C step s₀ n) - loopSeq α C step s₀ n) = loopSeq α C step s₀ N) ∧
    s₀ + ∑ᶠ n, (Lf (C (loopSeq α C step s₀ n)) : α) •
      (step (loopSeq α C step s₀ n) - loopSeq α C step s₀ n) = loopSeq α C step s₀ N := by
  obtain ⟨hH, hw⟩ := whileLoop_eq_loopSeq α h
  refine ⟨fun M hM => ?_, ?_⟩
  · rw [sum_loopSeq, loopSeq_const_of_false α h hM]
  · rw [while_expression α hH, hw]

end General

/-! ## The notebook's three variables `a`, `p`, `q` (lines 2555–2593, pages 65–66) -/

/-- **Notebook lines 2558–2559 (page 65).** "Let a be some initial value of the function and `pRq` be the
original relation. Again let after n execution, values of a, p, q has changed to `a_n, p_n, q_n` resp.
where successive changes are determined by the update functions `φ()`, `Φ()` and `δ()` respectively."

The data of a while loop in the notebook's general form. -/
structure WhileData (α : Type*) where
  /-- the relation `R` that is checked before each execution -/
  R : α → α → Prop
  /-- the update function of the value `a` -/
  φ : α → α
  /-- the update function of `p` -/
  Φ : α → α
  /-- the update function of `q` -/
  δ : α → α
  /-- the initial value of the function -/
  a : α
  /-- the initial left side of the relation -/
  p : α
  /-- the initial right side of the relation -/
  q : α

namespace WhileData

variable {α : Type*} [CommRing α] (W : WhileData α)

/-- The relation as a condition on the state `(a, p, q)`. -/
def cond : α × α × α → Prop := fun s => W.R s.2.1 s.2.2

/-- The three update functions applied together. -/
def update : α × α × α → α × α × α := fun s => (W.φ s.1, W.Φ s.2.1, W.δ s.2.2)

/-- The state `(a_n, p_n, q_n)` after `n` executions, by the notebook's (i), (ii), (iii). -/
noncomputable def state (n : ℕ) : α × α × α := loopSeq α W.cond W.update (W.a, W.p, W.q) n

/-- `a_n`: the value after `n` executions. -/
noncomputable def aSeq (n : ℕ) : α := (W.state n).1

/-- `p_n`. -/
noncomputable def pSeq (n : ℕ) : α := (W.state n).2.1

/-- `q_n`. -/
noncomputable def qSeq (n : ℕ) : α := (W.state n).2.2

/-- `f_n = 1 − (p_n R q_n)_f`. -/
noncomputable def fSeq (n : ℕ) : α := Lf (W.R (W.pSeq n) (W.qSeq n))

@[simp] theorem aSeq_zero : W.aSeq 0 = W.a := rfl
@[simp] theorem pSeq_zero : W.pSeq 0 = W.p := rfl
@[simp] theorem qSeq_zero : W.qSeq 0 = W.q := rfl

/-- **Notebook line 2571 (page 66), equation (i).** `p_{n+1} = p_n + f_n(Φ(p_n) − p_n)`.

*Faithfulness: FAITHFUL (it is the definition).* -/
theorem pSeq_succ (n : ℕ) : W.pSeq (n + 1) = W.pSeq n + W.fSeq n * (W.Φ (W.pSeq n) - W.pSeq n) := rfl

/-- **Notebook line 2572 (page 66), equation (ii).** `q_{n+1} = q_n + f_n(δ(q_n) − q_n)`.

*Faithfulness: FAITHFUL (it is the definition).* -/
theorem qSeq_succ (n : ℕ) : W.qSeq (n + 1) = W.qSeq n + W.fSeq n * (W.δ (W.qSeq n) - W.qSeq n) := rfl

/-- **Notebook line 2575 (page 66), equation (iii).** `a_{n+1} = a_n + f_n(φ(a_n) − a_n)`.

*Faithfulness: FAITHFUL (it is the definition).* -/
theorem aSeq_succ (n : ℕ) : W.aSeq (n + 1) = W.aSeq n + W.fSeq n * (W.φ (W.aSeq n) - W.aSeq n) := rfl

/-- **Notebook line 2569 (page 66).** "According to (i) in prev. article, at the first execution,
`f = a + f₀(φ(a) − a)`."

*Faithfulness: FAITHFUL.* -/
theorem aSeq_one : W.aSeq 1 = W.a + W.fSeq 0 * (W.φ W.a - W.a) := rfl

/-- **Notebook line 2584 (page 66).** "Now, [from (iii)] `a_n − a_{n−1} = f_{n−1}(φ(a_{n−1}) − a_{n−1})`."

*Faithfulness: FAITHFUL.* -/
theorem aSeq_sub (n : ℕ) : W.aSeq (n + 1) - W.aSeq n = W.fSeq n * (W.φ (W.aSeq n) - W.aSeq n) := by
  rw [aSeq_succ]; ring

/-- **Notebook lines 2555–2577.** The notebook's three sequences are the states of the program
`while (p R q) { a := φ(a); p := Φ(p); q := δ(q) }` run for at most `n` passes.

*Faithfulness: FAITHFUL, DETAIL ADDED (see `loopSeq_eq_whileFuel`).* -/
theorem state_eq_whileFuel (n : ℕ) :
    (W.aSeq n, W.pSeq n, W.qSeq n) = whileFuel W.cond W.update n (W.a, W.p, W.q) :=
  loopSeq_eq_whileFuel α _ n

/-- **Notebook line 2580 (page 66).** "But if `f_n = 0`, so is `f_{n+1}, f_{n+2}, …` and f gets a constant
value": if the relation is false after `n` executions, then `a`, `p`, `q` keep their values.

*Faithfulness: FAITHFUL, DETAIL ADDED (see `loopSeq_const_of_false`).* The notebook calls the constant value
`a_{n−1}`; by this theorem it is `a_n`. -/
theorem const_of_false {n : ℕ} (h : ¬ W.R (W.pSeq n) (W.qSeq n)) {m : ℕ} (hm : n ≤ m) :
    W.aSeq m = W.aSeq n ∧ W.pSeq m = W.pSeq n ∧ W.qSeq m = W.qSeq n := by
  have hs : W.state m = W.state n := loopSeq_const_of_false α (C := W.cond) h hm
  exact ⟨congrArg (fun s => s.1) hs, congrArg (fun s => s.2.1) hs, congrArg (fun s => s.2.2) hs⟩

/-- **Notebook line 2580, in the notebook's symbols.** "if `f_n = 0`, so is `f_{n+1}, f_{n+2}, …`". -/
theorem fSeq_eq_zero_of_le [Nontrivial α] {n : ℕ} (h : W.fSeq n = 0) {m : ℕ} (hm : n ≤ m) :
    W.fSeq m = 0 := by
  have hn : ¬ W.R (W.pSeq n) (W.qSeq n) := (Lf_eq_zero_iff _).mp h
  obtain ⟨_, hp, hq⟩ := W.const_of_false hn hm
  rw [fSeq, hp, hq]
  exact h

/-- **Notebook lines 2578–2579 (page 66).** `f = a + f₀(a₁ − a) + f₁(a₂ − a₁) + …`, and "`f = a_n` after n
executions".

*Faithfulness: FAITHFUL, DETAIL ADDED (see `sum_loopSeq_diff`).* -/
theorem sum_diff (N : ℕ) :
    W.a + ∑ n ∈ Finset.range N, W.fSeq n * (W.aSeq (n + 1) - W.aSeq n) = W.aSeq N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, aSeq_sub, ← mul_assoc, ← pow_two]
    -- f_N² = f_N
    rw [fSeq, Lf_sq, ← fSeq, aSeq_succ]

/-- **Notebook lines 2585–2587 (page 66), equation (iv) up to the `N`th term.**
`a + Σ_{n<N} f_n(φ(a_n) − a_n) = a_N`.

*Faithfulness: FAITHFUL.* -/
theorem sum_iv (N : ℕ) :
    W.a + ∑ n ∈ Finset.range N, W.fSeq n * (W.φ (W.aSeq n) - W.aSeq n) = W.aSeq N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ← add_assoc, ih, aSeq_succ]

/-- **Notebook lines 2585–2590 (page 66, boxed), equation (iv): "This is the generalised eqⁿ of while
loop."** `f = a + Σ_{n=0}^{∞} f_n(φ(a_n) − a_n)` where `f_n = 1 − (p_n R q_n)_f`, (i), (ii), (iii).

If the relation is false after `N` executions (so the loop has stopped), the infinite sum has finitely
many non-zero terms, and (iv) is the value `a_N` with which the while loop ends.

*Faithfulness: FAITHFUL, DETAIL ADDED. The condition that the loop stops is the notebook's, from
line 2552; it is not repeated at (iv).* -/
theorem expression_iv {N : ℕ} (h : ¬ W.R (W.pSeq N) (W.qSeq N)) :
    W.a + ∑ᶠ n, W.fSeq n * (W.φ (W.aSeq n) - W.aSeq n) = W.aSeq N := by
  have hsupp : Function.support (fun n => W.fSeq n * (W.φ (W.aSeq n) - W.aSeq n)) ⊆
      ↑(Finset.range N) := by
    intro n hn
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    apply hn
    obtain ⟨_, hp, hq⟩ := W.const_of_false h (not_lt.mp hlt)
    show W.fSeq n * _ = 0
    rw [fSeq, hp, hq, Lf_of_false h, zero_mul]
  rw [finsum_eq_sum_of_support_subset _ hsupp, sum_iv]

/-- (iv) and the program: when the relation is false after `N` executions, the value of (iv) is the first
component of the state in which the program `while (p R q) { … }` stops. -/
theorem expression_iv_eq_whileLoop {N : ℕ} (h : ¬ W.R (W.pSeq N) (W.qSeq N)) :
    W.a + ∑ᶠ n, W.fSeq n * (W.φ (W.aSeq n) - W.aSeq n)
      = (whileLoop W.cond W.update (W.a, W.p, W.q)).1 := by
  rw [W.expression_iv h, (whileLoop_eq_loopSeq α (C := W.cond) (step := W.update) h).2]
  rfl

/-! ### The infinite loop (lines 2552, 2591–2593) -/

/-- **Notebook lines 2552 and 2591 (pages 65, 66).** "if a and b remain constant after every execution,
`aR_b` will be satisfied everytime if not never. In that case, the execution will go on forever and such
loops are known as infinite loops", and "If `Φ()` and `δ()` are constant functions, then `f_n = 1` for all
values of n if `f₀ = 1`."

Read as: `Φ` and `δ` leave `p` and `q` unchanged. (Taken literally, a *constant function* `Φ(x) = c`
changes `p` to `c` at the first pass, and then `f₁` depends on `c`, not on `f₀`.)

*Faithfulness: FAITHFUL, DETAIL ADDED (the induction on `n`).* -/
theorem infinite_loop (hΦ : ∀ x, W.Φ x = x) (hδ : ∀ x, W.δ x = x) (h0 : W.R W.p W.q) (n : ℕ) :
    W.pSeq n = W.p ∧ W.qSeq n = W.q ∧ W.fSeq n = 1 := by
  induction n with
  | zero => exact ⟨rfl, rfl, Lf_of_true h0⟩
  | succ n ih =>
    obtain ⟨hp, hq, _⟩ := ih
    have hp' : W.pSeq (n + 1) = W.p := by rw [pSeq_succ, hΦ, sub_self, mul_zero, add_zero, hp]
    have hq' : W.qSeq (n + 1) = W.q := by rw [qSeq_succ, hδ, sub_self, mul_zero, add_zero, hq]
    refine ⟨hp', hq', ?_⟩
    rw [fSeq, hp', hq']
    exact Lf_of_true h0

/-- **Notebook line 2592 (page 66).** "∴ `f = φ(a_∞)`, where `a_n = φ(a_{n−1})`. This is the generalised
eqⁿ of infinite series."

In an infinite loop `a_n` is `φ` applied `n` times to `a`, and the partial sums of (iv) are these `a_n`
(`sum_iv`). So (iv) has a value exactly when the `a_n` converge, and the value is their limit: the
notebook's `a_∞`.

*Faithfulness: FAITHFUL, DETAIL ADDED. `a_n = φ(a_{n−1})` by induction on `n`. "`f = φ(a_∞)`" cannot be
stated without saying what `a_∞` is; with `a_∞ = lim a_n` it is `sum_iv`.* -/
theorem infinite_loop_aSeq (hΦ : ∀ x, W.Φ x = x) (hδ : ∀ x, W.δ x = x) (h0 : W.R W.p W.q) (n : ℕ) :
    W.aSeq n = W.φ^[n] W.a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [aSeq_succ, (W.infinite_loop hΦ hδ h0 n).2.2, one_mul, add_sub_cancel, ih,
      Function.iterate_succ_apply']

end WhileData

/-! ## The for loop (lines 2729–2734, page 70) -/

section ForLoop

variable {α : Type*} [AddCommGroup α]

/-- **Notebook lines 2729–2730 (page 70).** "Sometimes, it may be that it is known for how many times, the
loop will iterate. For that case, the loop may [be treated as] an infinite loop with no conditional
function."

A loop with a known number of passes: `a_{n+1} = φ(a_n)`, every `f_n = 1`. The update may use the pass
number `n`, as in the notebook's example `φ(a_n) = a_n + n`. -/
def forSeq (φ : ℕ → α → α) (a : α) : ℕ → α
  | 0 => a
  | n + 1 => φ n (forSeq φ a n)

/-- **Notebook line 2730 (page 70).** "In that case, f(n) is such that
`f(n) = a + Σ_{n=0}^{m} φ(a_n) − a_n`": the value after the passes `n = 0, 1, …, m`.

*Faithfulness: FAITHFUL, DETAIL ADDED. It is (iv) with every `f_n = 1` and a finite upper limit; the sum
telescopes.* -/
theorem for_expression (φ : ℕ → α → α) (a : α) (m : ℕ) :
    a + ∑ n ∈ Finset.range (m + 1), (φ n (forSeq φ a n) - forSeq φ a n) = forSeq φ a (m + 1) := by
  induction m with
  | zero => simp [forSeq]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, add_sub_cancel]
    rfl

omit [AddCommGroup α] in
/-- The for loop as an ordinary program: the passes `0, 1, …, m − 1` applied in turn (a left fold over
the list `[0, …, m − 1]`). -/
theorem forSeq_eq_foldl (φ : ℕ → α → α) (a : α) (m : ℕ) :
    forSeq φ a m = (List.range m).foldl (fun acc n => φ n acc) a := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.foldl_append, ← ih]; rfl

end ForLoop

/-- **Notebook lines 2732–2734 (page 70).** "For eg. Sum of first n natural nos. `= Σ_{n=1}^{m} n`. Here
`a = 0`, `φ(a_n) = a_n + n`."

*Faithfulness: FAITHFUL. The closed form `m(m + 1)/2` is not in the notebook here; it is added as a check
(Volume 1 has it).* -/
theorem sum_first_naturals (m : ℕ) :
    forSeq (fun n (a : ℤ) => a + n) 0 (m + 1) = ∑ n ∈ Finset.Icc 1 m, (n : ℤ) ∧
    2 * forSeq (fun n (a : ℤ) => a + n) 0 (m + 1) = m * (m + 1) := by
  have h : ∀ k : ℕ, forSeq (fun n (a : ℤ) => a + n) 0 k = ∑ n ∈ Finset.range k, (n : ℤ) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Finset.sum_range_succ, ← ih]; rfl
  constructor
  · rw [h, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
    simp only [Nat.cast_zero, zero_add]
    rfl
  · rw [h]
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

end Rediscovery.V2.Relational
