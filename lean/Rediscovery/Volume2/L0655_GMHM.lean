import Mathlib

/-!
# Volume 2, lines 805–826: "To prove GM ≥ HM"

Notebook: `diary/volume_2/raw_research_notebook.md` lines 805–826. The twin proof of AM ≥ GM is on
`page19.jpg` (not formalized).

The statement: for positive numbers `a_1, …, a_n`, `(Π a_m)^{1/n} ≥ n / Σ (1/a_m)`: the geometric mean is at
least the harmonic mean. Classical.

The notebook's proof is an induction on `n`. With `k₁` the geometric mean and `k₂` the harmonic mean of the
first `r` numbers, and `a` the next number, the step needs
`(k₂^r · a)^{1/(r+1)} ≥ (r + 1)/(r/k₂ + 1/a)`.
The notebook proves this with calculus: hold `C = r/k₂ + 1/a` fixed, let `k₂` vary, and find where
`y = k₂^r · a` is least; that is at `a = k₂`, where both sides are equal.

| Notebook | Meaning | Lean |
|---|---|---|
| `Π a_m`, `Σ (1/a_m)` | product and sum over the first `n` numbers | `∏ i ∈ range n, a i`, `∑ i ∈ range n, 1 / a i` |
| `k₁` | `(Π a_m)^{1/r}`, the geometric mean | used as `k₁^r = ∏ i ∈ range r, a i` |
| `k₂` | `r / Σ (1/a_m)`, the harmonic mean | `r / ∑ i ∈ range r, 1 / a i` |
| `C` | `r/k₂ + 1/a`, held constant | `C` |
| `da/dk₂` | derivative | `HasDerivAt` |
-/

namespace Rediscovery.V2.GMHM

open Finset

/-! ## The calculus step (lines 812–822) -/

/-- **Notebook line 813.** "∴ a = 1/(C − r/k₂) ⇒ da/dk₂ = −r a²/k₂²."

*Faithfulness: FAITHFUL (the derivative is the notebook's; computed with the library's rules).* -/
theorem da_dk (C : ℝ) (r : ℕ) {k : ℝ} (hk : k ≠ 0) (hC : C - r / k ≠ 0) :
    HasDerivAt (fun x : ℝ => 1 / (C - r / x)) (-(r * (1 / (C - r / k)) ^ 2 / k ^ 2)) k := by
  have h1 : HasDerivAt (fun x : ℝ => (r : ℝ) / x) ((r : ℝ) * -(k ^ 2)⁻¹) k := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hk).const_mul (r : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => C - r / x) (-((r : ℝ) * -(k ^ 2)⁻¹)) k := h1.const_sub C
  have h3 := h2.inv hC
  convert h3 using 1
  · funext x
    simp [one_div]
  · field_simp

/-- **Notebook line 814.** "dy/dk₂ = r (k₂^{r−1} a − k₂^{r−2} a²)", for `y = k₂^r · a` with `a` the function
of `k₂` above.

*Faithfulness: FAITHFUL (product rule and the previous line).* -/
theorem dy_dk (C : ℝ) (r : ℕ) {k : ℝ} (hk : k ≠ 0) (hC : C - r / k ≠ 0) :
    HasDerivAt (fun x : ℝ => x ^ r * (1 / (C - r / x)))
      (r * (k ^ (r - 1) * (1 / (C - r / k)) - k ^ r * (1 / (C - r / k)) ^ 2 / k ^ 2)) k := by
  have h := ((hasDerivAt_id k).pow r).mul (da_dk C r hk hC)
  convert h using 1
  · funext x
    simp
  · simp only [id_eq, Pi.pow_apply]
    ring

/-- **Notebook lines 814–815.** "= 0 for y to be extreme, or k₂ = a": for positive `k₂` and `a` and `r ≥ 1`
the derivative vanishes exactly when `k₂ = a`.

*Faithfulness: FAITHFUL.* -/
theorem stationary_iff {r : ℕ} (hr : 1 ≤ r) {k a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    (r : ℝ) * (k ^ (r - 1) * a - k ^ r * a ^ 2 / k ^ 2) = 0 ↔ k = a := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  -- the derivative is r k^{r−2} a (k − a)
  have e : ((s + 1 : ℕ) : ℝ) * (k ^ (s + 1 - 1) * a - k ^ (s + 1) * a ^ 2 / k ^ 2)
      = ((s + 1 : ℕ) : ℝ) * k ^ s * a / k * (k - a) := by
    rw [Nat.add_sub_cancel]
    field_simp
    ring
  rw [e]
  have hpos : 0 < ((s + 1 : ℕ) : ℝ) * k ^ s * a / k := by positivity
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h0 | h0
    · exact absurd h0 hpos.ne'
    · linarith
  · rintro rfl
    simp

/-- **Notebook lines 816–822: "d²y/dk₂² > 0 (can be obtained) ∴ y is minimum at a = k₂ ∴ C = (r+1)/k₂ …
Also y = k₂^{r+1} ∴ y^{1/(r+1)} = k₂ ≥ (r+1)/(r/k₂ + 1/a) (min value)".** The inequality the calculus is for:
for positive `k₂` and `a`, `((r+1)/(r/k₂ + 1/a))^{r+1} ≤ k₂^r · a`, with equality at `a = k₂`.

**GAP IN THE NOTEBOOK.** The stationary point is found (`stationary_iff`), and the second derivative is said
to be positive without being computed. A positive second derivative at the one stationary point shows a local
minimum; that it is the least value over the whole range `k₂ > r/C` also needs the behaviour at the ends of
the range (or the sign of `dy/dk₂` on each side), which the notebook does not give. The conclusion is right.

*Faithfulness: GAP FILLED. Proved here without calculus, from Bernoulli's inequality `1 + n x ≤ (1 + x)ⁿ`
(library), with `1 + x = (r + k₂/a)/(r + 1)`.* -/
theorem step_min {k a : ℝ} (hk : 0 < k) (ha : 0 < a) (r : ℕ) :
    ((r + 1) / (r / k + 1 / a)) ^ (r + 1) ≤ k ^ r * a := by
  set t : ℝ := (k / a - 1) / (r + 1) with ht
  have hr : (0 : ℝ) < r + 1 := by positivity
  have hka : 0 < k / a := div_pos hk ha
  have ht1 : -1 ≤ t := by
    rw [ht, le_div_iff₀ hr]
    nlinarith
  -- Bernoulli: 1 + (r+1) t ≤ (1 + t)^{r+1}, and 1 + (r+1) t = k/a
  have hb : 1 + ((r + 1 : ℕ) : ℝ) * t ≤ (1 + t) ^ (r + 1) := one_add_mul_le_pow (by linarith) (r + 1)
  have h1 : 1 + ((r + 1 : ℕ) : ℝ) * t = k / a := by
    rw [ht]
    push_cast
    field_simp
    ring
  rw [h1] at hb
  have hpos : 0 < 1 + t := by
    have : 1 + t = (r + k / a) / (r + 1) := by rw [ht]; field_simp; ring
    rw [this]
    positivity
  -- the left side is (k / (1 + t))^{r+1}
  have hL : (0 : ℝ) < r / k + 1 / a := by positivity
  have e : (r + 1) / (r / k + 1 / a) = k / (1 + t) := by
    rw [div_eq_div_iff hL.ne' hpos.ne', ht]
    field_simp
    ring
  rw [e, div_pow, div_le_iff₀ (by positivity)]
  calc k ^ (r + 1) = k ^ r * a * (k / a) := by field_simp; ring
    _ ≤ k ^ r * a * (1 + t) ^ (r + 1) := by gcongr

/-- Equality in the step at `a = k₂`: "Also y = k₂^{r+1}" (line 821). -/
theorem step_min_eq {k : ℝ} (hk : 0 < k) (r : ℕ) : ((r + 1) / (r / k + 1 / k)) ^ (r + 1) = k ^ r * k := by
  have e : (r + 1) / (r / k + 1 / k) = k := by field_simp
  rw [e, pow_succ]

/-! ## The induction (lines 807–826) -/

/-- **Notebook lines 805–826, in the form without roots.** `(n / Σ (1/a_m))ⁿ ≤ Π a_m` for `n ≥ 1` positive
numbers.

The notebook's induction: "Let P(r) be true … k₁ ≥ k₂ … Now y^{1/(r+1)} = (k₂^r a)^{1/(r+1)} ≤ (k₁^r a)^{1/(r+1)}
(∵ k₁ ≥ k₂) ∴ (r+1)/(r/k₂ + 1/a) ≤ (k₁^r a)^{1/(r+1)} … Hence P(r+1) is true. Since P(1) is true, P(n) is
true for all n ∈ N."

*Faithfulness: FAITHFUL, DETAIL ADDED. The induction is the notebook's, with both sides raised to the power
`r + 1`; its one analytic step is `step_min`, where the notebook has a gap.* -/
theorem hm_pow_le_prod (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) / ∑ i ∈ range n, 1 / a i) ^ n ≤ ∏ i ∈ range n, a i := by
  induction n, hn using Nat.le_induction with
  | base =>
    -- P(1): both means are a_1
    have h0 := ha 0
    simp
  | succ r hr ih =>
    -- k₂, the harmonic mean of the first r numbers
    have hS : 0 < ∑ i ∈ range r, 1 / a i :=
      sum_pos (fun i _ => one_div_pos.mpr (ha i)) (nonempty_range_iff.mpr (by omega))
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
    set k₂ : ℝ := (r : ℝ) / ∑ i ∈ range r, 1 / a i with hk₂
    have hk₂pos : 0 < k₂ := div_pos hrpos hS
    -- r / k₂ is the sum of the reciprocals
    have hrk : (r : ℝ) / k₂ = ∑ i ∈ range r, 1 / a i := by
      rw [hk₂]
      field_simp
    -- the notebook's "C = r/k₂ + 1/a"
    rw [sum_range_succ, prod_range_succ, ← hrk]
    push_cast
    calc ((r + 1) / (r / k₂ + 1 / a r)) ^ (r + 1)
        ≤ k₂ ^ r * a r := step_min hk₂pos (ha r) r
      _ ≤ (∏ i ∈ range r, a i) * a r := by
          -- "(k₂^r a) ≤ (k₁^r a) (∵ k₁ ≥ k₂)", where k₁^r is the product
          exact mul_le_mul_of_nonneg_right ih (ha r).le

/-- **Notebook line 805: "To prove GM ≥ HM i.e. (Π a_m)^{1/n} ≥ n / Σ (1/a_m)".** The inequality between
the geometric and the harmonic mean of `n ≥ 1` positive numbers. Classical (it is the inequality between
the arithmetic and geometric means applied to the reciprocals; Cauchy, 1821).

*Faithfulness: FAITHFUL, DETAIL ADDED. `hm_pow_le_prod` with the `n`th root taken.* -/
theorem gm_ge_hm (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / ∑ i ∈ range n, 1 / a i ≤ (∏ i ∈ range n, a i) ^ ((n : ℝ)⁻¹) := by
  have hS : 0 < ∑ i ∈ range n, 1 / a i :=
    sum_pos (fun i _ => one_div_pos.mpr (ha i)) (nonempty_range_iff.mpr (by omega))
  have hx : (0 : ℝ) ≤ (n : ℝ) / ∑ i ∈ range n, 1 / a i := by positivity
  have h := hm_pow_le_prod a ha hn
  calc (n : ℝ) / ∑ i ∈ range n, 1 / a i
      = (((n : ℝ) / ∑ i ∈ range n, 1 / a i) ^ n) ^ ((n : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast hx (by omega)).symm
    _ ≤ (∏ i ∈ range n, a i) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow (pow_nonneg hx n) h (by positivity)

end Rediscovery.V2.GMHM
