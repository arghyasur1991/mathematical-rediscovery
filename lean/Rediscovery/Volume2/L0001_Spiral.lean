import Mathlib

/-!
# Volume 2, lines 21–35: the equiangular (logarithmic) spiral

Notebook: `diary/volume_2/raw_research_notebook.md` lines 21–35. Scan: `diary2/page1.jpg`, left-hand page (the
planner page "Wednesday, February 16").

The page has ONE derivation, and it is complete. What the page says:

> ∠OPQ = α is constant. Let OP = r, ∠POQ = θ.
> tan ∠PQX = [dy/dx]_P = (d(r sin θ)/dθ) / (d(r cos θ)/dθ) = (dr/dθ · tan θ + r) / (dr/dθ − r tan θ).
> Now ∠PQX = θ + α, or dr/dθ · tan θ + r = (dr/dθ − r tan θ) tan(θ + α).
> Simplifying, dr/dθ · tan α = r, or dr/r = dθ cot α, or ∫ dr/r = ∫ cot α dθ
> ⇒ ln r = θ cot α + C ⇒ r = A e^{θ cot α}.

`O` is the pole, `P` the point of the curve, `Q` the point where the tangent at `P` meets the axis `OX`. The
angle `∠PQX` is the exterior angle of the triangle `OPQ`, so it is `θ + α`; it is also the inclination of the
tangent, so its tangent is `dy/dx`.

| Notebook | Meaning | Lean |
|---|---|---|
| `r`, `θ` | polar coordinates of the point `P` | `r θ`, with `r : ℝ → ℝ` |
| `dr/dθ` | derivative of `r` | `r'`, with `HasDerivAt r r' θ` |
| `α` | the constant angle between the radius `OP` and the tangent | `α` |
| `[dy/dx]_P` | slope of the tangent at `P` | the quotient of the two derivatives in `cartesian_derivs` |
| `A` | constant of integration (`A = e^C`) | `r 0` |
-/

namespace Rediscovery.V2.Spiral

open Real

/-- **Notebook line 24 (scan).** "[dy/dx]_P = (d(r sin θ)/dθ) / (d(r cos θ)/dθ)": the derivatives of the
Cartesian coordinates `x = r cos θ`, `y = r sin θ` of the point `P` with respect to `θ`.

*Faithfulness: FAITHFUL. The two derivatives the notebook forms, by the product rule.* -/
theorem cartesian_derivs {r : ℝ → ℝ} {r' θ : ℝ} (hr : HasDerivAt r r' θ) :
    HasDerivAt (fun t => r t * cos t) (r' * cos θ - r θ * sin θ) θ ∧
      HasDerivAt (fun t => r t * sin t) (r' * sin θ + r θ * cos θ) θ := by
  constructor
  · have h := hr.mul (hasDerivAt_cos θ)
    convert h using 1
    ring
  · have h := hr.mul (hasDerivAt_sin θ)
    convert h using 1

/-- **Notebook line 24 (scan).** "= (dr/dθ · tan θ + r) / (dr/dθ − r tan θ)": the slope, after dividing
numerator and denominator by `cos θ`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The division needs `cos θ ≠ 0`, which the notebook does not say.* -/
theorem slope_polar (r r' θ : ℝ) (hc : cos θ ≠ 0) :
    (r' * sin θ + r * cos θ) / (r' * cos θ - r * sin θ) = (r' * tan θ + r) / (r' - r * tan θ) := by
  have h1 : r' * tan θ + r = (r' * sin θ + r * cos θ) / cos θ := by
    rw [tan_eq_sin_div_cos]
    field_simp
  have h2 : r' - r * tan θ = (r' * cos θ - r * sin θ) / cos θ := by
    rw [tan_eq_sin_div_cos]
    field_simp
  rw [h1, h2, div_div_div_cancel_right₀ hc]

/-- **Notebook lines 28–31 (scan).** "Now ∠PQX = θ + α, or dr/dθ · tan θ + r = (dr/dθ − r tan θ) tan(θ + α).
Simplifying, dr/dθ · tan α = r."

The notebook does not show the simplification. It is: clear the three cosines, expand `sin(θ + α)` and
`cos(θ + α)`, and use `sin² θ + cos² θ = 1`; what is left is `r cos α = dr/dθ · sin α`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The step is the notebook's; the algebra behind "Simplifying" and the
conditions `cos θ, cos α, cos(θ + α) ≠ 0` (needed for the three tangents to exist) are supplied.* -/
theorem simplify_tangent_condition (r r' θ α : ℝ) (hθ : cos θ ≠ 0) (hα : cos α ≠ 0)
    (hθα : cos (θ + α) ≠ 0)
    (h : r' * tan θ + r = (r' - r * tan θ) * tan (θ + α)) : r' * tan α = r := by
  -- clear the denominators cos θ and cos (θ + α)
  have h1 : (r' * sin θ + r * cos θ) * cos (θ + α) = (r' * cos θ - r * sin θ) * sin (θ + α) := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos] at h
    field_simp at h
    linarith
  -- expand sin (θ + α), cos (θ + α); sin² θ + cos² θ = 1 leaves r cos α = r' sin α
  have h2 : r * cos α = r' * sin α := by
    rw [cos_add, sin_add] at h1
    have hs := sin_sq_add_cos_sq θ
    linear_combination h1 - (r * cos α - r' * sin α) * hs
  rw [tan_eq_sin_div_cos]
  field_simp
  linarith

/-- **Notebook lines 33–35 (scan).** "dr/r = dθ cot α, or ∫ dr/r = ∫ cot α dθ ⇒ ln r = θ cot α + C
⇒ r = A e^{θ cot α}."

Stated with derivatives: if `r` is positive and `dr/dθ · tan α = r` at every `θ`, then
`r = A e^{θ cot α}`, with `A = r(0)`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook separates the differentials and integrates both sides.
That cannot be copied line by line; here the same computation is done as: the function `ln r − θ cot α` has
derivative `(dr/dθ)/r − cot α = 0`, so it is a constant `C`. The condition `r > 0` (for `ln r`) is not in the
notebook.* -/
theorem log_spiral_of_ode {r r' : ℝ → ℝ} {α : ℝ} (hr : ∀ θ, HasDerivAt r (r' θ) θ)
    (hpos : ∀ θ, 0 < r θ) (hode : ∀ θ, r' θ * tan α = r θ) :
    ∀ θ, r θ = r 0 * exp (θ * cot α) := by
  -- tan α ≠ 0, because r' tan α = r > 0
  have htan : tan α ≠ 0 := by
    intro h0
    have h := hode 0
    rw [h0, mul_zero] at h
    exact absurd h.symm (hpos 0).ne'
  have hcot : cot α = 1 / tan α := by
    rw [cot_eq_cos_div_sin, tan_eq_sin_div_cos, one_div, inv_div]
  -- "dr/r = cot α dθ": the derivative of ln r is cot α
  have hlog : ∀ θ, HasDerivAt (fun t => log (r t)) (cot α) θ := by
    intro θ
    have h := (hr θ).log (hpos θ).ne'
    have hr'0 : r' θ ≠ 0 := by
      intro h0
      have h1 := hode θ
      rw [h0, zero_mul] at h1
      exact absurd h1.symm (hpos θ).ne'
    have hval : r' θ / r θ = cot α := by
      rw [hcot, ← hode θ]
      field_simp
    rwa [hval] at h
  -- "ln r = θ cot α + C": the function ln r − θ cot α has derivative 0, so it is constant
  have hg : ∀ θ, HasDerivAt (fun t => log (r t) - t * cot α) 0 θ := by
    intro θ
    have h : HasDerivAt (fun t => log (r t) - t * cot α) (cot α - 1 * cot α) θ :=
      (hlog θ).sub ((hasDerivAt_id' θ).mul_const (cot α))
    convert h using 1
    ring
  have hconst : ∀ θ, log (r θ) - θ * cot α = log (r 0) - 0 * cot α :=
    fun θ => is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) θ 0
  -- "r = A e^{θ cot α}"
  intro θ
  have h1 : log (r θ) = θ * cot α + log (r 0) := by
    have h := hconst θ
    linarith
  rw [← exp_log (hpos θ), h1, exp_add, exp_log (hpos 0), mul_comm]

/-- **Notebook lines 21–35, the whole argument.** A curve `r = r(θ)` (with `r > 0`) whose tangent at every
point makes the angle `θ + α` with the axis `OX`, that is, the constant angle `α` with the radius, is
`r = A e^{θ cot α}`. Known as the equiangular or logarithmic spiral (Descartes 1638; Jakob Bernoulli's
*spira mirabilis*).

The hypothesis says that the tangent vector `(dx/dθ, dy/dθ)` is parallel to `(cos(θ + α), sin(θ + α))`. It is
the notebook's equation `dy/dx = tan(θ + α)` with the denominators cleared, so that no tangent has to exist;
only `sin α ≠ 0` is needed (`α` is not 0 or π: the curve is not a straight line through `O`).

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's chain (slope, exterior angle, "Simplifying",
integration), with the cosines cleared.* -/
theorem equiangular_spiral {r r' : ℝ → ℝ} {α : ℝ} (hr : ∀ θ, HasDerivAt r (r' θ) θ)
    (hpos : ∀ θ, 0 < r θ) (hα : sin α ≠ 0)
    (hangle : ∀ θ, (r' θ * sin θ + r θ * cos θ) * cos (θ + α)
      = (r' θ * cos θ - r θ * sin θ) * sin (θ + α)) :
    ∀ θ, r θ = r 0 * exp (θ * cot α) := by
  -- "Simplifying": r cos α = r' sin α
  have h2 : ∀ θ, r θ * cos α = r' θ * sin α := by
    intro θ
    have h1 := hangle θ
    rw [cos_add, sin_add] at h1
    have hs := sin_sq_add_cos_sq θ
    linear_combination h1 - (r θ * cos α - r' θ * sin α) * hs
  -- The notebook divides by cos α (it writes tan α). If cos α = 0 (α a right angle) the curve is a
  -- circle, r constant, and the formula still holds because cot α = 0. That case is treated first.
  by_cases hc : cos α = 0
  · -- α = π/2: r' = 0, r is constant, and cot α = 0
    have hr'0 : ∀ θ, r' θ = 0 := by
      intro θ
      have h := h2 θ
      rw [hc, mul_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_right hα
    have hconst : ∀ θ, r θ = r 0 := fun θ =>
      is_const_of_deriv_eq_zero (fun t => (hr t).differentiableAt)
        (fun t => by rw [(hr t).deriv, hr'0 t]) θ 0
    intro θ
    rw [cot_eq_cos_div_sin, hc, zero_div, mul_zero, exp_zero, mul_one, hconst θ]
  · refine log_spiral_of_ode hr hpos (fun θ => ?_)
    rw [tan_eq_sin_div_cos]
    field_simp
    linarith [h2 θ]

/-- **A check, not in the notebook.** Conversely the curve `r = A e^{θ cot α}` does have the property: its
tangent at every point makes the angle `θ + α` with the axis. -/
theorem log_spiral_is_equiangular (A α : ℝ) (hα : sin α ≠ 0) (θ : ℝ) :
    HasDerivAt (fun t => A * exp (t * cot α)) (A * exp (θ * cot α) * cot α) θ ∧
      (A * exp (θ * cot α) * cot α * sin θ + A * exp (θ * cot α) * cos θ) * cos (θ + α)
        = (A * exp (θ * cot α) * cot α * cos θ - A * exp (θ * cot α) * sin θ) * sin (θ + α) := by
  constructor
  · have h : HasDerivAt (fun t => A * exp (t * cot α)) (A * (exp (θ * cot α) * (1 * cot α))) θ :=
      (((hasDerivAt_id' θ).mul_const (cot α)).exp).const_mul A
    convert h using 1
    ring
  · rw [cot_eq_cos_div_sin, cos_add, sin_add]
    field_simp

end Rediscovery.V2.Spiral
