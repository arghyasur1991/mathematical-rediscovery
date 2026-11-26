import Mathlib

/-!
# Volume 3, lines 3239–3254: "To prove if `f(a) = f′(a) = f″(a) = … = f⁽ⁿ⁾(a) = 0` where `n → ∞`, then `f(x) = 0`"

Notebook: `diary/volume_3/advanced_mathematics.md` lines 3239–3254. Scans `diary3/page72.jpg` and `page73.jpg`
(left-hand page, Friday 18 June; read).

**The statement is false.** A function can have every derivative equal to 0 at a point without being 0
elsewhere: the classical example is `e^(−1/x)` for `x > 0`, continued by `0` for `x ≤ 0` (Cauchy, 1823). The
statement is true for functions given by a convergent power series around `a` (analytic functions), which is
what the Taylor series quoted in Volume 2 (lines 5286–5289) silently assumes.

**The notebook's argument** (lines 3239–3254): `g(x) = log f(x)` is not continuous at `a`, "hence
`lt_{x→a} d/dx (log f(x))` is undefined. But if `l` is the above limit, we've
`l = lt f′(x)/f(x) = lt f″(x)/f′(x) = … = lt f⁽ⁿ⁾(x)/f⁽ⁿ⁻¹⁾(x)` by L'Hospital's theorem … But since `l` is
undefined, there exists a no. `n ∈ N` such that `f⁽ⁿ⁾(a) ≠ 0`. This contradicts our assumption." It fails in
two places. L'Hôpital's rule passes from the limit of `f⁽ⁿ⁾/f⁽ⁿ⁻¹⁾` to the limit of `f′/f` only when the
former exists, so the chain of equalities is not available "in the limit `n → ∞`"; and a limit being undefined
(here: infinite) does not produce a derivative that is not zero. For the example below, `f′(x)/f(x) = 1/x²`
for `x > 0`, which has no finite limit at `0`, and all the derivatives at `0` are `0`.

Nothing of the notebook's argument is formalized. The counterexample is.
-/

namespace Rediscovery.V3.FlatFunction2871

open Filter Topology

/-- Every derivative of the library's function `expNegInvGlue` (`e^(−1/x)` for `x > 0`, and `0` for `x ≤ 0`)
is `0` at `0`. The function is `0` to the left of `0`, so its derivatives are `0` there; they are continuous,
so they are `0` at `0` as well. -/
theorem iteratedDeriv_expNegInvGlue_zero (n : ℕ) : iteratedDeriv n expNegInvGlue 0 = 0 := by
  have hc : Continuous (iteratedDeriv n expNegInvGlue) :=
    (expNegInvGlue.contDiff (n := (n : ℕ∞))).continuous_iteratedDeriv n le_rfl
  have hneg : ∀ x ∈ Set.Iio (0 : ℝ), iteratedDeriv n expNegInvGlue x = 0 := by
    intro x hx
    have heq : expNegInvGlue =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact expNegInvGlue.zero_of_nonpos (le_of_lt hy)
    rw [heq.iteratedDeriv_eq n]
    simp
  have hclosed : IsClosed {x : ℝ | iteratedDeriv n expNegInvGlue x = 0} := isClosed_eq hc continuous_const
  have hsub : closure (Set.Iio (0 : ℝ)) ⊆ {x : ℝ | iteratedDeriv n expNegInvGlue x = 0} :=
    hclosed.closure_subset_iff.mpr hneg
  have h0 : (0 : ℝ) ∈ closure (Set.Iio (0 : ℝ)) := by
    rw [closure_Iio]
    exact Set.self_mem_Iic
  exact hsub h0

/-- **Notebook line 3230 is false.** There is a function with derivatives of every order, all of them `0` at
`a = 0`, which is not `0` at `x = 1`.

*Faithfulness: NOT FORMALIZED as a theorem (the statement is false); this is the machine-checked
counterexample.* -/
theorem all_derivatives_zero_does_not_force_zero :
    ∃ f : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n f) ∧ (∀ n : ℕ, iteratedDeriv n f 0 = 0) ∧ f 1 ≠ 0 :=
  ⟨expNegInvGlue, fun _ => expNegInvGlue.contDiff, iteratedDeriv_expNegInvGlue_zero,
    (expNegInvGlue.pos_of_pos one_pos).ne'⟩

end Rediscovery.V3.FlatFunction2871
