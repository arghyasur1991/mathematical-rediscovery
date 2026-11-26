import Mathlib

/-!
# Volume 3, lines 1563–1623: the magnetic field of a straight conductor of finite length (Biot–Savart)

Notebook: `diary/volume_3/advanced_mathematics.md` lines 1563–1623.

A physics exercise: "By applying Biot Savart's law, prove that magnetic field due to a current carrying
straight conductor of finite length is given by B = (μ₀/4π)·(I/a)(sin φ₁ + sin φ₂), where φ₁ and φ₂ are the
angles which the lines joining the observation point with the two ends of the conductor make with the
normal to the conductor from the observation point."

**What is and is not formalized.** The Biot–Savart law `dB = k I dl sin θ/r²` is a physical law and is the
premise; it is not formalized. The mathematics of the derivation is:

1. the geometry of the figure: `a/r = sin θ`, and `r dθ = dl sin θ` (the notebook's (5), from an
   elementary triangle and the neglect of `dθ·dl`);
2. hence `dB = (kI/a) sin θ dθ`;
3. the integral `∫ sin θ dθ` from `π/2 − φ₂` to `π/2 + φ₁`, which is `sin φ₁ + sin φ₂`;
4. the infinite wire: `φ₁ = φ₂ = π/2`.

Steps 2–4 are formalized as they stand. Step 1 is a manipulation of differentials and cannot be followed
line by line; the relation `r dθ = dl sin θ` is proved instead as a statement about the derivative of the
position `l = −a cot θ` of the element along the conductor. All the mathematics is correct.

They are a first plan (two halves `OA`, `OB`) abandoned for the single integral.

| Notebook | Meaning | Lean |
|---|---|---|
| `k = μ₀/4π`, `I` | constants | `k`, `I` |
| `a` | distance `OP` of the observation point from the conductor | `a` |
| `θ` | angle between the conductor and the line from the element to `P` | `θ` |
| `r` | distance `PC` from the element to `P` | `r = a / sin θ` |
| `l` | position of the element along the conductor, from the foot `O` | `−a cos θ / sin θ` |
-/

namespace Rediscovery.V3.BiotSavart

open Real

/-- **Notebook lines 1582–1583.** "∠OPC = θ − π/2 (∵ ∠OPC + π/2 + (π − θ) = π)": the angles of the
triangle `OPC`.

*Faithfulness: FAITHFUL.* -/
theorem angle_OPC {x θ : ℝ} (h : x + π / 2 + (π - θ) = π) : x = θ - π / 2 := by linarith

/-- **Notebook line 1603.** "Also a/r = cos(θ − π/2) = sin θ".

*Faithfulness: FAITHFUL.* -/
theorem a_over_r (θ : ℝ) : cos (θ - π / 2) = sin θ := by
  rw [cos_sub, cos_pi_div_two, sin_pi_div_two]
  ring

/-- **Notebook lines 1590–1599, equation (5): "r dθ = dl sin θ".** The notebook gets it from the small
triangle `PCR`: `du/r ≈ dθ`, `du/dl = sin(θ + dθ) = sin θ + cos θ dθ`, "dθ dl can be neglected".

Here: the element is at `l = −a cot θ` along the conductor (from `tan(θ − π/2) = l/a`), and
`dl/dθ = a/sin²θ`; so `sin θ · dl/dθ = a/sin θ = r`.

*Faithfulness: STATEMENT ONLY. The notebook's argument with differentials is not followed; the same
relation is proved as a derivative.* -/
theorem eq_5 (a : ℝ) {θ : ℝ} (hθ : sin θ ≠ 0) :
    HasDerivAt (fun θ : ℝ => -a * cos θ / sin θ) (a / sin θ ^ 2) θ
      ∧ sin θ * (a / sin θ ^ 2) = a / sin θ := by
  constructor
  · have h1 := ((hasDerivAt_cos θ).const_mul (-a)).div (hasDerivAt_sin θ) hθ
    convert h1 using 1
    field_simp
    linear_combination (-a) * sin_sq_add_cos_sq θ
  · field_simp

/-- **Notebook lines 1601–1604.** "∴ dB = k I r dθ/r² = k I dθ/r from (1). Also a/r = … = sin θ ∴ dB =
(kI/a) sin θ dθ": the algebra, with `dl sin θ` already replaced by `r dθ`.

*Faithfulness: FAITHFUL.* -/
theorem dB_form {k I a r θ dθ : ℝ} (hr : r ≠ 0) (ha : a ≠ 0) (har : a / r = sin θ) :
    k * I * (r * dθ) / r ^ 2 = k * I / a * sin θ * dθ := by
  rw [← har]
  field_simp

/-- **Notebook lines 1610–1613 (page 37 left).** "θ at B is π/2 − φ₂ and at A is π/2 + φ₁ ∴ B = ∫dB =
(kI/a) ∫_{π/2−φ₂}^{π/2+φ₁} sin θ dθ = (kI/a)[−cos θ]_{π/2−φ₂}^{π/2+φ₁} = (kI/a)(sin φ₁ + sin φ₂)".

*Faithfulness: FAITHFUL.* -/
theorem field_integral (k I a φ₁ φ₂ : ℝ) :
    ∫ θ in (π / 2 - φ₂)..(π / 2 + φ₁), k * I / a * sin θ = k * I / a * (sin φ₁ + sin φ₂) := by
  rw [intervalIntegral.integral_const_mul, integral_sin, cos_pi_div_two_sub, add_comm (π / 2) φ₁,
    cos_add_pi_div_two]
  ring

/-- **Notebook lines 1619–1623 (page 37 left).** "Hence proved. If AB is infinitely long, φ₁ = φ₂ = π/2
∴ B = (μ₀/4π)·(I·2(sin π/2)/a) = (μ₀/4π)·(2I/a)".

*Faithfulness: FAITHFUL.* -/
theorem infinite_wire (μ₀ I a : ℝ) :
    μ₀ / (4 * π) * (I / a) * (sin (π / 2) + sin (π / 2)) = μ₀ / (4 * π) * (2 * I / a) := by
  rw [sin_pi_div_two]
  ring

end Rediscovery.V3.BiotSavart
