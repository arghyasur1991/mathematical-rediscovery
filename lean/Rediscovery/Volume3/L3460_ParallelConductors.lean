import Mathlib

/-!
# Volume 3, lines 3917–3949: "To prove: straight conductors" (the force between two parallel conductors of finite length)

Notebook: `diary/volume_3/advanced_mathematics.md` lines 3917–3949.

A physics exercise, the sequel of the one at lines 1563–1623 (the field of a straight conductor of finite
length, `Volume3/L1370_BiotSavart.lean`): two parallel conductors `AB` and `CD` of the same length `l`, a
distance `r` apart, carry currents `I₁` and `I₂`; the force on `CD` is
`F = (μ₀/4π)·(2I₁I₂/r)·(√(r² + l²) − r)`.

**On the page the distance between the conductors is `r`, and `x` is the position of the point `P` along
`CD`.**

The physics (the field of `AB` at `P`, from the earlier exercise, and the force `dF = I₂·dx·B` on an element
of `CD`) is a premise and is not formalized. The mathematics is one integral and one limit, which are
formalized here.

| Notebook | Meaning | Lean |
|---|---|---|
| `l` | the length of each conductor | `l` |
| `r` | the distance between them | `r` |
| `x` | the distance `PD` of the point `P` from the end `D` | the variable of integration `u` |
| `k` | `(μ₀/4π)·(I₁I₂/r)` | `k` |
-/

namespace Rediscovery.V3.Conductors3460

open Real Filter Topology intervalIntegral

/-- The derivative of `√(r² + u²)` is `u/√(r² + u²)`. -/
theorem hasDerivAt_sqrt {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (fun u : ℝ => √(r ^ 2 + u ^ 2)) (x / √(r ^ 2 + x ^ 2)) x := by
  have hpos : 0 < r ^ 2 + x ^ 2 := by positivity
  have h1 : HasDerivAt (fun u : ℝ => r ^ 2 + u ^ 2) (2 * x) x := by
    have := (hasDerivAt_pow 2 x).const_add (r ^ 2)
    simpa using this
  have h2 := h1.sqrt hpos.ne'
  convert h2 using 1
  rw [mul_div_mul_left _ _ two_ne_zero]

/-- **Notebook lines 3940–3943 (`page88.jpg`).** "∴ F = ∫dF = ∫₀^l (μ₀/4π)(I₁I₂/r)(x/√(r²+x²) +
(l−x)/√(r²+(l−x)²)) dx = k∫₀^l (x/√(r²+x²) + (l−x)/√(r²+(l−x)²)) dx where k = (μ₀/4π)(I₁I₂/r) ∴ F =
(μ₀/4π)(2I₁I₂/r)(√(r²+l²) − r)": the integral.

*Faithfulness: STATEMENT ONLY. The page goes from the integral to its value in one line. Proved here from
the antiderivative `√(r² + x²) − √(r² + (l − x)²)`.* -/
theorem the_integral {r : ℝ} (hr : 0 < r) (l : ℝ) :
    ∫ u in (0 : ℝ)..l, (u / √(r ^ 2 + u ^ 2) + (l - u) / √(r ^ 2 + (l - u) ^ 2))
      = 2 * (√(r ^ 2 + l ^ 2) - r) := by
  have hderiv : ∀ u ∈ Set.uIcc 0 l,
      HasDerivAt (fun u : ℝ => √(r ^ 2 + u ^ 2) - √(r ^ 2 + (l - u) ^ 2))
        (u / √(r ^ 2 + u ^ 2) + (l - u) / √(r ^ 2 + (l - u) ^ 2)) u := by
    intro u _
    have h1 := hasDerivAt_sqrt hr u
    have h2 : HasDerivAt (fun u : ℝ => √(r ^ 2 + (l - u) ^ 2))
        ((l - u) / √(r ^ 2 + (l - u) ^ 2) * (-1)) u :=
      (hasDerivAt_sqrt hr (l - u)).comp u ((hasDerivAt_id' u).const_sub l)
    have h3 := h1.sub h2
    convert h3 using 1
    ring
  have hne : ∀ v : ℝ, √(r ^ 2 + v ^ 2) ≠ 0 := fun v => (Real.sqrt_pos.mpr (by positivity)).ne'
  have hc1 : Continuous fun u : ℝ => u / √(r ^ 2 + u ^ 2) :=
    continuous_id.div (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))
      fun u => hne u
  have hc2 : Continuous fun u : ℝ => (l - u) / √(r ^ 2 + (l - u) ^ 2) :=
    (continuous_const.sub continuous_id).div
      (Real.continuous_sqrt.comp (continuous_const.add ((continuous_const.sub continuous_id).pow 2)))
      fun u => hne (l - u)
  rw [integral_eq_sub_of_hasDerivAt hderiv ((hc1.add hc2).intervalIntegrable _ _)]
  have h0 : √(r ^ 2 + (0 : ℝ) ^ 2) = r := by
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr.le]
  simp only [sub_self, sub_zero, h0]
  ring

/-- **Notebook line 3943 (`page88.jpg`).** "∴ F = (μ₀/4π)·(2I₁I₂/r)·(√(r² + l²) − r). Hence proved": the
integral with its constant `k = (μ₀/4π)(I₁I₂/r)`.

*Faithfulness: STATEMENT ONLY (as `the_integral`).* -/
theorem force {r : ℝ} (hr : 0 < r) (l μ₀ I₁ I₂ : ℝ) :
    ∫ u in (0 : ℝ)..l,
        μ₀ / (4 * π) * (I₁ * I₂ / r) * (u / √(r ^ 2 + u ^ 2) + (l - u) / √(r ^ 2 + (l - u) ^ 2))
      = μ₀ / (4 * π) * (2 * I₁ * I₂ / r) * (√(r ^ 2 + l ^ 2) - r) := by
  rw [intervalIntegral.integral_const_mul, the_integral hr l]
  ring

/-- **Notebook lines 3945–3949 (`page88.jpg`).** "Also, F/l = Force per unit length of conductor =
(μ₀/4π)(2I₁I₂/r)·((√(r²+l²) − r)/l). If the conductors are of infinite length, RHS = (μ₀/4π)(2I₁I₂/r)·
lt_{l→∞} ((√(r²+l²) − r)/l) = (μ₀/4π)(2I₁I₂/r)": the limit is 1.

So the force per unit length between two long parallel conductors is `μ₀I₁I₂/(2πr)`, the standard formula
(the one by which the ampere was defined).

*Faithfulness: STATEMENT ONLY (the limit is written down, not worked out).* -/
theorem limit_per_unit_length (r : ℝ) :
    Tendsto (fun l : ℝ => (√(r ^ 2 + l ^ 2) - r) / l) atTop (𝓝 1) := by
  have h0 : Tendsto (fun l : ℝ => r / l) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h1 : Tendsto (fun l : ℝ => √((r / l) ^ 2 + 1) - r / l) atTop (𝓝 (√((0 : ℝ) ^ 2 + 1) - 0)) :=
    ((Real.continuous_sqrt.tendsto _).comp ((h0.pow 2).add_const 1)).sub h0
  have h2 : √((0 : ℝ) ^ 2 + 1) - 0 = 1 := by norm_num
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  have h3 : (r / l) ^ 2 + 1 = (r ^ 2 + l ^ 2) / l ^ 2 := by
    field_simp
  rw [h3, Real.sqrt_div' _ (sq_nonneg l), Real.sqrt_sq hl.le]
  ring

/-- The force per unit length for conductors of infinite length, with the constants. -/
theorem force_per_unit_length_infinite (r μ₀ I₁ I₂ : ℝ) :
    Tendsto (fun l : ℝ => μ₀ / (4 * π) * (2 * I₁ * I₂ / r) * ((√(r ^ 2 + l ^ 2) - r) / l)) atTop
      (𝓝 (μ₀ / (4 * π) * (2 * I₁ * I₂ / r))) := by
  simpa using (limit_per_unit_length r).const_mul (μ₀ / (4 * π) * (2 * I₁ * I₂ / r))

end Rediscovery.V3.Conductors3460
