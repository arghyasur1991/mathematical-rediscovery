import Mathlib

/-!
# Volume 2, lines 3995–4155: series in which each term depends on the `r` terms before it

Notebook: `diary/volume_2/raw_research_notebook.md` lines 3995–3997 and 4012–4155.

**Order of writing**:

1. lines 4123–4155: the series `T_n = a₁T_{n−1} + … + a_rT_{n−r}`, the form `T_n = b₁k₁ⁿ + … + b_rk_rⁿ`,
   equation (i), the equation for the `k`;
2. lines 4095–4121: the `a` in terms of the `k`; "degree of dependency"; the limit of `T_n/T_{n−1}` posed;
3. lines 4064–4091: the limit, by L'Hospital's theorem;
4. lines 4046–4061: an extra `f(n)` added to each term;
5. lines 4028–4042: the condition for an A.P.; the condition for a G.P. begun;
6. lines 4012–4026: the condition for a G.P.;
7. lines 3995–3997: the G.P. verified.

## In modern terms

A linear recurrence of order `r` with constant coefficients; its characteristic equation
`k^r = a₁k^{r−1} + … + a_r`; the general solution as a combination of the `n`-th powers of the roots;
Vieta's formulas; the dominant root as the limit of the ratio of consecutive terms. It generalizes
Volume 1, Chapter 7 (order 2, the "bidependent series") to any order; the notebook calls `r` the "degree
of dependency".

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `a₁, …, a_r` | the coefficients of the rule | `a : Fin r → K`, with `a j` for `a_{j+1}` |
| `k₁, …, k_r`; `b₁, …, b_r` | the constants of the general form | `k b : Fin r → K` |
| `T_n = Σ b_m k_mⁿ` | the general form | `T b k n` |
| `T_n = a₁T_{n−1} + … + a_rT_{n−r}` for `n > r` | the rule | `Rule a U` |
| `a_r + a_{r−1}k + … + a₁k^{r−1} − k^r = 0` | the equation for `k` | `IsRoot a x` |
| `a = I(b)` | "`a` is independent of `b`" (line 4019) | — |
-/

open Finset Filter Topology

namespace Rediscovery.V2.Recurrences

section General

variable {K : Type*} [Field K] {r : ℕ}

/-- **Notebook lines 4128–4132.** "then T_n can be expressed in a general way as,
T_n = b₁k₁ⁿ + b₂k₂ⁿ + b₃k₃ⁿ + … + b_rk_rⁿ where (b₁, b₂, … b_r, k₁, k₂, … k_r) all are constants for the
series". -/
def T (b k : Fin r → K) (n : ℕ) : K := ∑ m, b m * k m ^ n

/-- **Notebook lines 4123–4127.** "If T_n a series, T_n is the nᵗʰ term and T_n = a₁T_{n−1} + a₂T_{n−2} +
… + a_rT_{n−r} for all n > r". Written with `n + r` for `n`, so that it starts at the first term the rule
can give. -/
def Rule (a : Fin r → K) (U : ℕ → K) : Prop :=
  ∀ n, U (n + r) = ∑ j : Fin r, a j * U (n + r - 1 - (j : ℕ))

/-- **Notebook lines 4153–4155.** "a_r + a_{r−1}k_m + … + a₁k_m^{r−1} − k_m^r = 0": the equation for `k`
(the characteristic equation), as `k^r = a₁k^{r−1} + … + a_r`. -/
def IsRoot (a : Fin r → K) (x : K) : Prop := x ^ r = ∑ j : Fin r, a j * x ^ (r - 1 - (j : ℕ))

/-- **Notebook lines 4140–4150, equation (i).** "Now T_n = Σ b_m k_mⁿ. Again, T_n = Σ a_m T_{n−m} ∴ Σ b_m k_mⁿ
= a₁ Σ b_m k_m^{n−1} + a₂ Σ b_m k_m^{n−2} + … + a_r Σ b_m k_m^{n−r} ∴ Σ_{m=1}^{r} k_m^{n−r}(a_r + a_{r−1}k_m +
… + a₁k_m^{r−1} − k_m^r) = 0 … (i)". As an identity, before anything is assumed: the amount by which `T` fails
the rule is the sum of line (i).

*Faithfulness: FAITHFUL.* -/
theorem equation_i (a b k : Fin r → K) (n : ℕ) :
    ∑ j : Fin r, a j * T b k (n + r - 1 - (j : ℕ)) - T b k (n + r)
      = ∑ m : Fin r, b m * k m ^ n * (∑ j : Fin r, a j * k m ^ (r - 1 - (j : ℕ)) - k m ^ r) := by
  unfold T
  have h1 : ∑ j : Fin r, a j * ∑ m : Fin r, b m * k m ^ (n + r - 1 - (j : ℕ))
      = ∑ m : Fin r, b m * k m ^ n * ∑ j : Fin r, a j * k m ^ (r - 1 - (j : ℕ)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
    have hj : n + r - 1 - (j : ℕ) = n + (r - 1 - (j : ℕ)) := by
      have := j.isLt
      omega
    rw [hj, pow_add]
    ring
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pow_add]
  ring

/-- **The form `Σ b_m k_mⁿ` obeys the rule when every `k_m` satisfies the equation for `k`.** This is the
direction that makes the general form a solution; the notebook goes the other way (next theorem).

*Faithfulness: FAITHFUL (equation (i), read from right to left).* -/
theorem rule_of_roots {a k : Fin r → K} (b : Fin r → K) (hroot : ∀ m, IsRoot a (k m)) :
    Rule a (T b k) := by
  intro n
  have h := equation_i a b k n
  have hz : ∑ m : Fin r, b m * k m ^ n * (∑ j : Fin r, a j * k m ^ (r - 1 - (j : ℕ)) - k m ^ r) = 0 :=
    Finset.sum_eq_zero fun m _ => by rw [← hroot m, sub_self, mul_zero]
  rw [hz] at h
  linear_combination -h

/-- A combination of the powers of distinct numbers that vanishes for the exponents `0, 1, …, r − 1` has
all its coefficients zero (the Vandermonde determinant; library). The fact the notebook's "must have" and
"it must be that" rest on. -/
theorem coeff_eq_zero {k : Fin r → K} (hk : Function.Injective k) (c : Fin r → K)
    (h : ∀ j : Fin r, ∑ m, c m * k m ^ (j : ℕ) = 0) : c = 0 := by
  apply Matrix.eq_zero_of_vecMul_eq_zero (M := Matrix.vandermonde k)
    (Matrix.det_vandermonde_ne_zero_iff.mpr hk)
  funext j
  simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
  exact h j

/-- **Notebook lines 4153–4155.** "Since (i) is an identity and independent of n, we must have
a_r + a_{r−1}k_m + … + a₁k_m^{r−1} − k_m^r = 0": if the form `Σ b_m k_mⁿ` obeys the rule, every `k_m` is a
root of the equation, **provided the `k_m` are distinct and no `b_m` is zero**.

**Gap in the notebook.** "Must have" needs that a sum `Σ c_m k_mⁿ` can vanish for all `n` only when every
`c_m` is zero. That is true for distinct `k_m` and is not argued. Without the two conditions the conclusion
fails: with `b_m = 0` the number `k_m` is arbitrary.

*Faithfulness: GAP FILLED (from the Vandermonde determinant, library).* -/
theorem roots_of_rule {a b k : Fin r → K} (hk : Function.Injective k) (hb : ∀ m, b m ≠ 0)
    (hrule : Rule a (T b k)) (m : Fin r) : IsRoot a (k m) := by
  have hc : (fun m => b m * (∑ j : Fin r, a j * k m ^ (r - 1 - (j : ℕ)) - k m ^ r)) = 0 := by
    apply coeff_eq_zero hk
    intro j
    have h := equation_i a b k (j : ℕ)
    rw [hrule (j : ℕ), sub_self] at h
    rw [h]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hm := congrFun hc m
  simp only [Pi.zero_apply] at hm
  have := (mul_eq_zero.mp hm).resolve_left (hb m)
  unfold IsRoot
  linear_combination -this

/-- **Notebook line 4113.** "The values b₁, b₂, … b_r determines the first r terms of the series. Since b's
are r in no., r terms are required to know … definite values of b's and hence the whole series": for
distinct `k_m`, two sets of `b` that give the same first `r` terms are the same.

*Faithfulness: STATEMENT ONLY (asserted by counting unknowns; proved from the Vandermonde determinant).* -/
theorem b_determined {k : Fin r → K} (hk : Function.Injective k) {b b' : Fin r → K}
    (h : ∀ j : Fin r, T b k (j : ℕ) = T b' k (j : ℕ)) : b = b' := by
  have hc : (fun m => b m - b' m) = 0 := by
    apply coeff_eq_zero hk
    intro j
    have hj := h j
    unfold T at hj
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hj, sub_self]
  funext m
  have := congrFun hc m
  simp only [Pi.zero_apply] at this
  linear_combination this

/-- **Notebook lines 4128–4132, the main claim, CORRECTED.** "then T_n can be expressed in a general way as,
T_n = b₁k₁ⁿ + b₂k₂ⁿ + … + b_rk_rⁿ": every series that obeys the rule is of this form, **when the equation
for `k` has `r` distinct roots** `k₁, …, k_r`. The notebook states it without the condition and without
proof; with a repeated root it is false (`general_form_fails_for_repeated_root`).

In modern terms: the solution space of a linear recurrence with a separable characteristic polynomial is
spanned by the geometric sequences of its roots.

*Faithfulness: CORRECTED (condition added). The proof is not in the notebook: choose the `b` to fit the
first `r` terms (Vandermonde, library), then both sides obey the same rule (`rule_of_roots`).* -/
theorem general_form {a k : Fin r → K} (hk : Function.Injective k) (hroot : ∀ m, IsRoot a (k m))
    {U : ℕ → K} (hU : Rule a U) : ∃ b : Fin r → K, ∀ n, U n = T b k n := by
  have hdet : IsUnit (Matrix.vandermonde k).det :=
    (Matrix.det_vandermonde_ne_zero_iff.mpr hk).isUnit
  -- choose b to fit the first r terms
  refine ⟨Matrix.vecMul (fun j : Fin r => U (j : ℕ)) (Matrix.vandermonde k)⁻¹, ?_⟩
  set b := Matrix.vecMul (fun j : Fin r => U (j : ℕ)) (Matrix.vandermonde k)⁻¹ with hbdef
  have hfit : Matrix.vecMul b (Matrix.vandermonde k) = fun j : Fin r => U (j : ℕ) := by
    rw [hbdef, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one]
  have hfirst : ∀ j : Fin r, U (j : ℕ) = T b k (j : ℕ) := by
    intro j
    have := congrFun hfit j
    simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply] at this
    unfold T
    exact this.symm
  have hT := rule_of_roots b hroot
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n r with hlt | hge
    · exact hfirst ⟨n, hlt⟩
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + r := ⟨n - r, by omega⟩
      rw [hU n', hT n']
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ih (n' + r - 1 - (j : ℕ)) (by have := j.isLt; omega)]

/-- **Notebook line 4150–4155 for all `n`, as a corollary:** for distinct `k_m` a sum `Σ c_m k_mⁿ` that
vanishes for every `n` has all `c_m = 0`. -/
theorem coeff_eq_zero_of_forall {k : Fin r → K} (hk : Function.Injective k) (c : Fin r → K)
    (h : ∀ n : ℕ, ∑ m, c m * k m ^ n = 0) : c = 0 :=
  coeff_eq_zero hk c fun j => h j

/-! ## The condition for a G.P. (lines 4036–4042, 4012–4026, 3995–3997) -/

/-- **Notebook lines 3995–3997.** "We can easily verify that in this case T_n/T_{n−1} = Σ b_m kⁿ/Σ b_m k^{n−1}
= k ∴ ⟨T_n⟩ is a Geometric progression with common ratio k and first term Σ b_m."

*Faithfulness: FAITHFUL.* -/
theorem gp_of_equal (b : Fin r → K) {k : Fin r → K} {κ : K} (h : ∀ m, k m = κ) (n : ℕ) :
    T b k n = (∑ m, b m) * κ ^ n ∧ T b k (n + 1) = κ * T b k n := by
  have h1 : ∀ n, T b k n = (∑ m, b m) * κ ^ n := by
    intro n
    unfold T
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by rw [h m]
  refine ⟨h1 n, ?_⟩
  rw [h1, h1, pow_succ]
  ring

/-- **Notebook lines 4016–4021, the algebra.** "Σ_m (b_m k_m^{n−1} Σ_a c_a k_aⁿ) − Σ_m (b_m k_mⁿ Σ_a c_a
k_a^{n−1}) … ⇒ Σ_m (b_m k_m^{n−1}(Σ_a c_a k_aⁿ − k_m Σ_a c_a k_a^{n−1})) ⇒ Σ_m (b_m k_m^{n−1}(Σ_a c_a
k_a^{n−1} (k_a − k_m))) = 0", where `c_a = b_a ln k_a` comes from differentiating `k_aⁿ` with respect to `n`.

*Faithfulness: FAITHFUL (the regrouping; the differentiation with respect to `n` is not formalized).* -/
theorem gp_condition_rewrite (b c k : Fin r → K) (n : ℕ) :
    (∑ m, b m * k m ^ n) * (∑ a, c a * k a ^ (n + 1)) - (∑ m, b m * k m ^ (n + 1)) * (∑ a, c a * k a ^ n)
      = ∑ m, b m * k m ^ n * ∑ a, c a * k a ^ n * (k a - k m) := by
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **Notebook lines 4022–4026.** "For this to be true it must be that k_a = k_m. Since a = I(m), it follows
that k₁ = k₂ = k₃ = … = k_r = k (say)": a form `Σ b_m k_mⁿ` with distinct `k_m` and no `b_m = 0` that is a
G.P. with ratio `c` has every `k_m = c`; so it has only one term.

**Gap in the notebook.** "It must be" is asserted. The double sum of line 4021 can vanish in other ways as
it stands; what forces the conclusion is again the independence of the sequences `k_mⁿ`.

*Faithfulness: GAP FILLED. Proved from `T_n = c T_{n−1}` itself and the Vandermonde determinant, not from
the differentiated condition.* -/
theorem gp_forces_one_ratio {b k : Fin r → K} (hk : Function.Injective k) (hb : ∀ m, b m ≠ 0) {c : K}
    (h : ∀ n, T b k (n + 1) = c * T b k n) (m : Fin r) : k m = c := by
  have hc : (fun m => b m * (k m - c)) = 0 := by
    apply coeff_eq_zero_of_forall hk
    intro n
    have hn := h n
    unfold T at hn
    have : ∑ m, b m * (k m - c) * k m ^ n
        = ∑ m, b m * k m ^ (n + 1) - c * ∑ m, b m * k m ^ n := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [pow_succ]; ring
    rw [this, hn, sub_self]
  have hm := congrFun hc m
  simp only [Pi.zero_apply] at hm
  have := (mul_eq_zero.mp hm).resolve_left (hb m)
  linear_combination this

/-! ## An extra `f(n)` (lines 4046–4061) and the condition for an A.P. (lines 4028–4034) -/

/-- **Notebook lines 4046–4055, for order 1, CORRECTED.** "If the series an additional f(n) is added to each
term, i.e. T_n = Σ a_m T_{n−m} + f(n). Then T_n = Σ b_m k_mⁿ + R_n where R_n = f(n)T₁ + f(n−1)T₂ + … + f(1)T_n
= Σ_{m=1}^{n} T_m f(n+1−m) = Σ_{m=1}^{n} f(n+1−m) Σ_a b_a k_a^m".

As written, the series multiplying `f` is `Σ b_a k_a^m` with the *same* `b` as the first part. That is right
only when that series starts `0, …, 0, 1` (the unit series); in general it is false. Volume 1, §7.4.4 has the
correct form for order 2, with the series `F_n/b` that starts `0, 1`. For order 1 (`T_n = k T_{n−1} + f(n)`)
the correct statement is `T_n = T₀kⁿ + f(n) + f(n−1)k + … + f(1)k^{n−1}`.

*Faithfulness: CORRECTED (the line is on `page100.jpg` as quoted).* -/
theorem extra_f_order_one (κ : K) (f U : ℕ → K) (hU : ∀ n, U (n + 1) = κ * U n + f (n + 1)) (n : ℕ) :
    U n = U 0 * κ ^ n + ∑ i ∈ range n, f (n - i) * κ ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hU n, ih, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, Nat.sub_zero]
    have : ∑ i ∈ range n, f (n + 1 - (i + 1)) * κ ^ (i + 1) = κ * ∑ i ∈ range n, f (n - i) * κ ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Nat.add_sub_add_right, pow_succ]
        ring
    rw [this, pow_succ]
    ring

/-- **Notebook lines 4056–4061.** "If f(n) = a = Constant then T_n = Σ b_m k_mⁿ + Σ_{m=1}^{n} a Σ_p b_p k_p^m
∴ T_n − T_{n−1} = Σ b_m k_mⁿ − Σ b_m k_m^{n−1} + a Σ_p b_p k_pⁿ = Σ b_m k_m^{n−1}(k_m − 1) + a Σ_p b_p k_pⁿ
= Σ b_m k_m^{n−1}(k_m(1 + a) − 1)".

*Faithfulness: FAITHFUL for the algebra. The expression it starts from is the formula of line 4055, which is
not the solution of the modified rule in general (see `extra_f_order_one`).* -/
theorem constant_f_difference (b k : Fin r → K) (a : K) (n : ℕ) :
    (T b k (n + 1) + a * ∑ m ∈ Finset.Icc 1 (n + 1), T b k m) - (T b k n + a * ∑ m ∈ Finset.Icc 1 n, T b k m)
      = ∑ m, b m * k m ^ n * (k m * (1 + a) - 1) := by
  rw [Finset.sum_Icc_succ_top (by omega)]
  unfold T
  have : ∑ m, b m * k m ^ n * (k m * (1 + a) - 1)
      = (∑ m, b m * k m ^ (n + 1)) - (∑ m, b m * k m ^ n) + a * ∑ m, b m * k m ^ (n + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [pow_succ]; ring
  rw [this]
  ring

/-- **Notebook lines 4028–4034.** "If ⟨T_n⟩ is an A.P., RHS must be constant ≠ 0 ∴ k_m = 1 or 0 (all k's
shouldn't be 0) then T_n − T_{n−1} = Σ b_m k_m a = d (a constant). Thus, T_n = T₀ + nd = Σ b_m + n a Σ b_m k_m
= C + nd": when every `k_m` is `0` or `1`, the difference of line 4061 is the constant `a Σ b_m k_m` (from
the second difference on).

*Faithfulness: FAITHFUL for the direction proved ("if every k_m is 0 or 1 then the difference is constant").
The converse ("must be") is asserted by the notebook and not formalized.* -/
theorem ap_difference (b : Fin r → K) {k : Fin r → K} (h01 : ∀ m, k m = 0 ∨ k m = 1) (a : K) (n : ℕ) :
    ∑ m, b m * k m ^ (n + 1) * (k m * (1 + a) - 1) = a * ∑ m, b m * k m := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rcases h01 m with h | h
  · rw [h, zero_pow (Nat.succ_ne_zero n)]
    ring
  · rw [h, one_pow]
    ring

end General

/-- **The general form fails for a repeated root.** The series `0, 1, 2, 3, …` obeys
`T_n = 2T_{n−1} − T_{n−2}`, whose equation `k² = 2k − 1` has the one root `k = 1` twice; and `n` is not of
the form `b₁·1ⁿ + b₂·1ⁿ`. (The general term then needs `n·kⁿ`.) -/
theorem general_form_fails_for_repeated_root :
    (∀ n : ℕ, ((n + 2 : ℕ) : ℚ) = 2 * ((n + 1 : ℕ) : ℚ) + -1 * (n : ℚ))
      ∧ ¬ ∃ b₁ b₂ k₁ k₂ : ℚ, k₁ ^ 2 = 2 * k₁ + -1 ∧ k₂ ^ 2 = 2 * k₂ + -1
          ∧ ∀ n : ℕ, (n : ℚ) = b₁ * k₁ ^ n + b₂ * k₂ ^ n := by
  constructor
  · intro n
    push_cast
    ring
  · rintro ⟨b₁, b₂, k₁, k₂, h1, h2, h⟩
    have e1 : k₁ = 1 := by
      have : (k₁ - 1) ^ 2 = 0 := by linear_combination h1
      have := pow_eq_zero_iff (two_ne_zero) |>.mp this
      linarith
    have e2 : k₂ = 1 := by
      have : (k₂ - 1) ^ 2 = 0 := by linear_combination h2
      have := pow_eq_zero_iff (two_ne_zero) |>.mp this
      linarith
    have h0 := h 0
    have h1' := h 1
    rw [e1, e2] at h0 h1'
    norm_num at h0 h1'
    linarith

/-- **Line 4049, as on the page, is false.** Order 1, `T_n = 2T_{n−1} + 1`, `T₀ = 3` (so the first part is
`b kⁿ = 3·2ⁿ`): `T₁ = 7`, but `b k¹ + f(1)·(b k¹) = 6 + 6 = 12`. -/
theorem line_3567_as_written_false :
    (2 * 3 + 1 : ℚ) ≠ 3 * 2 ^ 1 + ∑ m ∈ Finset.Icc 1 1, 1 * (3 * 2 ^ m) := by
  norm_num

/-! ## The equation for `k` and the `a` in terms of the `k` (lines 4095–4110) -/

section Vieta

variable {K : Type*} [Field K]

/-- **Notebook lines 4095–4104, for `r = 2` and `r = 3`.** "This is a polynomial in k_m of degree r and has
r solutions as k₁, k₂, …, k_r. We have, a₁ = k₁ + k₂ + … + k_r = Σ k_m; −a₂ = k₁k₂ + k₂k₃ + … = Σ k_m k_n;
a₃ = Σ k_m k_n k_p and so on": with the `a` so defined, each `k` satisfies `k^r = a₁k^{r−1} + … + a_r`.

In modern terms: Vieta's formulas (Viète 1591, Girard 1629).

*Faithfulness: STATEMENT ONLY (quoted by the notebook as known; checked here for degrees 2 and 3, and for
every degree in `vieta_general`).* -/
theorem vieta_two_three (k₁ k₂ k₃ : K) :
    k₁ ^ 2 = (k₁ + k₂) * k₁ + -(k₁ * k₂)
      ∧ k₁ ^ 3 = (k₁ + k₂ + k₃) * k₁ ^ 2 + -(k₁ * k₂ + k₂ * k₃ + k₁ * k₃) * k₁ + k₁ * k₂ * k₃ := by
  constructor <;> ring

/-- **Notebook lines 4108–4110, in general.** "In general, a_m = (−1)^{m−1} Σ k k … k" (the sum of the
products of the `k` taken `m` at a time): with these `a`, every `k_m` satisfies the equation for `k`.

*Faithfulness: STATEMENT ONLY (from the library's expansion of `Π (X − k_m)`).* -/
theorem vieta_general {r : ℕ} (k : Fin r → K) (m : Fin r) :
    IsRoot (fun j : Fin r => (-1) ^ (j : ℕ) * (Finset.univ.val.map k).esymm ((j : ℕ) + 1)) (k m) := by
  have hcard : Multiset.card (Finset.univ.val.map k) = r := by simp
  have h := congrArg (Polynomial.eval (k m))
    (Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map k))
  have hzero : Polynomial.eval (k m)
      ((Finset.univ.val.map k).map fun t => Polynomial.X - Polynomial.C t).prod = 0 := by
    rw [Polynomial.eval_multiset_prod]
    apply Multiset.prod_eq_zero
    simp only [Multiset.map_map, Multiset.mem_map, Function.comp]
    exact ⟨m, Finset.mem_univ_val m, by simp⟩
  rw [hzero, hcard, Polynomial.eval_finsetSum, Finset.sum_range_succ'] at h
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, pow_zero, one_mul, Multiset.esymm_zero, Nat.sub_zero] at h
  unfold IsRoot
  rw [← Finset.sum_range (fun j => (-1) ^ j * (Finset.univ.val.map k).esymm (j + 1) * k m ^ (r - 1 - j))]
  have hsum : ∑ j ∈ range r, (-1) ^ (j + 1) * ((Finset.univ.val.map k).esymm (j + 1) * k m ^ (r - (j + 1)))
      = -∑ j ∈ range r, (-1) ^ j * (Finset.univ.val.map k).esymm (j + 1) * k m ^ (r - 1 - j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show r - (j + 1) = r - 1 - j by omega, pow_succ]
    ring
  rw [hsum] at h
  linear_combination -h

end Vieta

/-- **Notebook lines 4114–4118.** "Always it may be noted that k may not be real. For e.g. if a₁, a₂, … a_r
are given, k₁, …, k_r are the solⁿs of eqⁿ k^r − a₁k^{r−1} − a₂k^{r−2} − … − a_r = 0 and may not be real."
An instance: for `T_n = −T_{n−2}` (`a₁ = 0`, `a₂ = −1`) the equation `k² = −1` has no real solution.

*Faithfulness: FAITHFUL (a remark; the example is not the notebook's).* -/
theorem k_may_not_be_real : ¬ ∃ k : ℝ, k ^ 2 = 0 * k + -1 := by
  rintro ⟨k, hk⟩
  nlinarith [sq_nonneg k]

/-! ## The limit of `T_n/T_{n−1}` (lines 4120–4121, 4064–4091) -/

/-- **Notebook lines 4120–4121 and 4064–4091, CORRECTED.** "lt_{n→∞} T_n/T_{n−1} if … exists — let us find
it. let it be x … Applying L.H. Limit … App. L'Hospital's theorem, we get x = k₁ lt (C₁(k₂/k₁)ⁿ + … )/
(C₁(k₂/k₁)^{n−1} + …) where C_{r−1} = b_r ln(k_r/k₁) … Again applying L'Hosp. theorem and continuing the same
process, we'll get finally x = k_r ∴ lt_{n→∞} T_n/T_{n−1} = k_m where 1 ≤ m ≤ r since m has no preference."

**The argument is not valid.** After dividing by `k₁ⁿ`, numerator and denominator are
`b₁ + b₂(k₂/k₁)ⁿ + …`; they tend to `b₁`, not to `0` or `∞`, so L'Hospital's rule does not apply.
Differentiating anyway removes the constant `b₁`, which is exactly the term that decides the limit; repeated,
it arrives at "x = k_r", the *last* `k`. The true statement: the limit is the `k_m` of **greatest size**
(with `b_m ≠ 0`), because all the other powers die out in comparison. "One of the `k_m`" is right; which
one is not a matter of "no preference". Example: `ratio_example`.

In modern terms: the dominant root; the basis of Bernoulli's method (1728) for the largest root of an
equation. For real `k` here; the same holds for complex `k` with absolute values.

*Faithfulness: CORRECTED. Proof: divide by the dominant power, as the notebook does in its first step, and
let the other ratios tend to 0.* -/
theorem ratio_tendsto_dominant {r : ℕ} (b k : Fin r → ℝ) (m₀ : Fin r) (hb : b m₀ ≠ 0)
    (hk0 : k m₀ ≠ 0) (hdom : ∀ m, m ≠ m₀ → |k m| < |k m₀|) :
    Tendsto (fun n => T b k (n + 1) / T b k n) atTop (𝓝 (k m₀)) := by
  -- D n = b₁ + b₂ (k₂/k₁)ⁿ + … tends to b₁
  have hD : Tendsto (fun n : ℕ => ∑ m, b m * (k m / k m₀) ^ n) atTop (𝓝 (b m₀)) := by
    have h1 : Tendsto (fun n : ℕ => ∑ m, b m * (k m / k m₀) ^ n) atTop
        (𝓝 (∑ m, if m = m₀ then b m₀ else 0)) := by
      apply tendsto_finsetSum
      intro m _
      by_cases hm : m = m₀
      · subst hm
        simp only [div_self hk0, one_pow, mul_one, ite_true]
        exact tendsto_const_nhds
      · rw [ite_eq_right hm]
        have hlt : |k m / k m₀| < 1 := by
          rw [abs_div, div_lt_one (abs_pos.mpr hk0)]
          exact hdom m hm
        have := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt).const_mul (b m)
        simpa using this
    simpa using h1
  have hT : ∀ n, T b k n = k m₀ ^ n * ∑ m, b m * (k m / k m₀) ^ n := by
    intro n
    unfold T
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [div_pow]
    field_simp
  have hD1 : Tendsto (fun n : ℕ => ∑ m, b m * (k m / k m₀) ^ (n + 1)) atTop (𝓝 (b m₀)) :=
    hD.comp (tendsto_add_atTop_nat 1)
  have hratio := ((hD1.div hD hb).const_mul (k m₀))
  rw [div_self hb, mul_one] at hratio
  refine hratio.congr fun n => ?_
  simp only [Pi.div_apply]
  rw [hT (n + 1), hT n, pow_succ]
  have hpow : k m₀ ^ n ≠ 0 := pow_ne_zero _ hk0
  field_simp

/-- **An example against "x = k_r … m has no preference".** For `T_n = 2ⁿ + 1` (`k₁ = 2`, `k₂ = 1`,
`b₁ = b₂ = 1`) the ratio `T_{n+1}/T_n` tends to `2 = k₁`, not to the last one, `k₂ = 1`. -/
theorem ratio_example :
    Tendsto (fun n : ℕ => ((2 : ℝ) ^ (n + 1) + 1) / (2 ^ n + 1)) atTop (𝓝 2) := by
  have h := ratio_tendsto_dominant (r := 2) ![1, 1] ![2, 1] 0 (by simp) (by simp) (by
    intro m hm
    fin_cases m
    · exact absurd rfl hm
    · simp)
  simpa [T, Fin.sum_univ_two] using h

end Rediscovery.V2.Recurrences
