import Mathlib

/-!
# Volume 2, lines 5129–5155: "To find mass at velocity v"

Notebook: `diary/volume_2/raw_research_notebook.md`. The pages are written **backwards** here; in the
notebook's order:

| Notebook order | Transcript lines | Photograph |
|---|---|---|
| "To find mass at velocity v" up to the two integrals | 5142–5155 | `page124.jpg`, left |
| "Now, let z = c² − v²" to formula (iii) | 5129–5140 | `page123.jpg`, right |

The passage is physics: it takes `E = mc²` and Newton's second law `F = d(mv)/dt`, sets the work
`dw = F ds = v d(mv)` equal to `c² dm`, and gets the differential equation `mv dv = (c² − v²) dm`, which it
solves for the mass. The physical assumptions are not formalized. The mathematics is: *the solutions of
`m·v = (c² − v²)·dm/dv` with `m(0) = m₀` are `m = m₀/√(1 − v²/c²)`*, and that is proved here.

| Notebook | Meaning | Lean |
|---|---|---|
| `m`, `m₀` | mass at velocity `v`, rest mass | `m : ℝ → ℝ`, `m₀` |
| `dm`, `dv` | differentials | `m' v` is the derivative of `m` at `v` |
| `c` | the velocity of light | `c > 0` |
-/

namespace Rediscovery.V2.RelativisticMass

/-- **Notebook lines 5146–5148.** "dw = d(mv)·ds/dt = v d(mv) = v(m dv + v dm) = mv dv + v² dm": the
product rule, written with derivatives with respect to `v`.

*Faithfulness: FAITHFUL.* -/
theorem v_d_mv {m : ℝ → ℝ} {m' v : ℝ} (hm : HasDerivAt m m' v) :
    HasDerivAt (fun u => m u * u) (m' * v + m v * 1) v :=
  hm.mul (hasDerivAt_id v)

/-- **Notebook lines 5150–5153.** "mv dv + v² dm = c² dm, or, mv dv = (c² − v²) dm": with (i),
`dw = c² dm`, the equation for `m`.

*Faithfulness: FAITHFUL. One line of algebra; `m'` stands for `dm/dv`.* -/
theorem ode_of_energy {c m m' v : ℝ} (h : v * (m' * v + m * 1) = c ^ 2 * m') :
    m * v = (c ^ 2 - v ^ 2) * m' := by
  linear_combination h

/-- **Notebook lines 5153–5155 and 5129–5136.** "or, v/(c² − v²) dv = dm/m. Integrating L.H.S within
limits 0 to v and R.H.S from m₀ (rest mass) to m, we get ∫₀ᵛ v/(c² − v²) dv = ∫ dm/m. Now, let
z = c² − v² ∴ dz = −2v dv … ⇒ −½[ln(c² − v²)]₀ᵛ = [ln m] ⇒ −½ ln(1 − v²/c²) = ln(m/m₀)
⇒ … m = m₀/√(1 − v²/c²) … (ii)."

The mass formula of special relativity (Lorentz 1904, Einstein 1905), here as the solution of the
differential equation.

*Faithfulness: FAITHFUL, DETAIL ADDED. Separation of variables with differentials cannot be followed line
by line. The same computation is done as: `m·√(c² − v²)` has derivative `0` for `|v| < c`, so it keeps its
value `m₀c`. (The notebook's two logarithms are the logarithm of this product.) No sign condition on `m`
is needed.* -/
theorem mass_formula {c m₀ : ℝ} (hc : 0 < c) (m m' : ℝ → ℝ)
    (hm : ∀ v ∈ Set.Ioo (-c) c, HasDerivAt m (m' v) v)
    (hode : ∀ v ∈ Set.Ioo (-c) c, m v * v = (c ^ 2 - v ^ 2) * m' v)
    (h0 : m 0 = m₀) :
    ∀ v ∈ Set.Ioo (-c) c, m v = m₀ / Real.sqrt (1 - v ^ 2 / c ^ 2) := by
  have hpos : ∀ v ∈ Set.Ioo (-c) c, 0 < c ^ 2 - v ^ 2 := by
    intro v hv
    nlinarith [hv.1, hv.2]
  -- g(v) = m(v)·√(c² − v²) has derivative 0
  have hgd : ∀ v ∈ Set.Ioo (-c) c,
      HasDerivAt (fun u => m u * Real.sqrt (c ^ 2 - u ^ 2)) 0 v := by
    intro v hv
    have hD := hpos v hv
    have h1 : HasDerivAt (fun y : ℝ => c ^ 2 - y ^ 2) (-(2 * v)) v := by
      have h := (hasDerivAt_pow 2 v).const_sub (c ^ 2)
      simpa using h
    have h3 := (hm v hv).mul (h1.sqrt hD.ne')
    convert h3 using 1
    have hs : Real.sqrt (c ^ 2 - v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
    have hss : Real.sqrt (c ^ 2 - v ^ 2) * Real.sqrt (c ^ 2 - v ^ 2) = c ^ 2 - v ^ 2 :=
      Real.mul_self_sqrt hD.le
    have e : m' v * Real.sqrt (c ^ 2 - v ^ 2) + m v * (-(2 * v) / (2 * Real.sqrt (c ^ 2 - v ^ 2)))
        = (m' v * (Real.sqrt (c ^ 2 - v ^ 2) * Real.sqrt (c ^ 2 - v ^ 2)) - m v * v)
          / Real.sqrt (c ^ 2 - v ^ 2) := by
      field_simp
      ring
    rw [e, hss, hode v hv]
    ring
  -- so g is constant on (−c, c)
  have hconst : ∀ v ∈ Set.Ioo (-c) c,
      m v * Real.sqrt (c ^ 2 - v ^ 2) = m 0 * Real.sqrt (c ^ 2 - 0 ^ 2) := by
    intro v hv
    exact IsOpen.is_const_of_deriv_eq_zero (f := fun u => m u * Real.sqrt (c ^ 2 - u ^ 2))
      isOpen_Ioo isPreconnected_Ioo
      (fun x hx => (hgd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hgd x hx).deriv) hv ⟨by linarith, hc⟩
  intro v hv
  have h := hconst v hv
  have hD := hpos v hv
  have hsc : Real.sqrt (c ^ 2 - 0 ^ 2) = c := by
    rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hc.le]
  rw [hsc, h0] at h
  -- √(1 − v²/c²) = √(c² − v²)/c
  have hroot : Real.sqrt (1 - v ^ 2 / c ^ 2) = Real.sqrt (c ^ 2 - v ^ 2) / c := by
    rw [show 1 - v ^ 2 / c ^ 2 = (c ^ 2 - v ^ 2) / c ^ 2 by field_simp, Real.sqrt_div hD.le,
      Real.sqrt_sq hc.le]
  have hs : Real.sqrt (c ^ 2 - v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  rw [hroot, eq_div_iff (div_ne_zero hs hc.ne')]
  field_simp
  linarith

/-- **Notebook lines 5137–5140.** "∴ (from (i)) Actual kinetic energy is given by ∫₀^W dW = ∫_(m₀)^m c² dm
⇒ W = E = c²(m − m₀) ⇒ E = m₀c²(1/√(1 − v²/c²) − 1) … (iii)."

The relativistic kinetic energy. The integral of the constant `c²` from `m₀` to `m`, then (ii).

*Faithfulness: FAITHFUL.* -/
theorem kinetic_energy (c m₀ m : ℝ) : ∫ _μ in m₀..m, c ^ 2 = c ^ 2 * (m - m₀) := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem kinetic_energy_formula {c m₀ m v : ℝ} (hm : m = m₀ / Real.sqrt (1 - v ^ 2 / c ^ 2)) :
    c ^ 2 * (m - m₀) = m₀ * c ^ 2 * (1 / Real.sqrt (1 - v ^ 2 / c ^ 2) - 1) := by
  rw [hm]
  ring

/-- A check that is not in the notebook: the formula does satisfy the notebook's equation
`mv dv = (c² − v²) dm`, so the equation has this solution and (by `mass_formula`) no other with the same
rest mass. -/
theorem mass_formula_solves {c m₀ v : ℝ} (hv : v ∈ Set.Ioo (-c) c) :
    ∃ m' : ℝ, HasDerivAt (fun u => m₀ * c / Real.sqrt (c ^ 2 - u ^ 2)) m' v
      ∧ m₀ * c / Real.sqrt (c ^ 2 - v ^ 2) * v = (c ^ 2 - v ^ 2) * m' := by
  have hD : 0 < c ^ 2 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have hs : Real.sqrt (c ^ 2 - v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hss : Real.sqrt (c ^ 2 - v ^ 2) * Real.sqrt (c ^ 2 - v ^ 2) = c ^ 2 - v ^ 2 :=
    Real.mul_self_sqrt hD.le
  have h1 : HasDerivAt (fun y : ℝ => c ^ 2 - y ^ 2) (-(2 * v)) v := by
    have h := (hasDerivAt_pow 2 v).const_sub (c ^ 2)
    simpa using h
  have h2 := (hasDerivAt_const v (m₀ * c)).div (h1.sqrt hD.ne') hs
  refine ⟨_, h2, ?_⟩
  generalize Real.sqrt (c ^ 2 - v ^ 2) = s at hs hss ⊢
  rw [← hss]
  field_simp
  ring

end Rediscovery.V2.RelativisticMass
