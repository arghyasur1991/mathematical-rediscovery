import Mathlib

/-!
# Volume 2, lines 828–872: the law of refraction from the shortest time

Notebook: `diary/volume_2/raw_research_notebook.md` lines 828–872.

"To prove that if speed of light at two mediums are v₁ and v₂, then refractive index = v₁/v₂ = sin i / sin r,
where i is the incident ray and r is the refracted ray. Proof: We know, to travel a distance, light chooses
the … shortest time."

**What is physics and what is mathematics.** The premise (light takes the path of least time: Fermat's
principle, 1662) is a physical law and is not formalized. The mathematics is: the travel time, as a function
of the angle of incidence, is stationary exactly when `sin i / sin r = v₁ / v₂` (Snell's law). That is what
is proved below, with the notebook's own parametrization.

| Notebook | Meaning | Lean |
|---|---|---|
| `a`, `b` | distances of the two end points from the boundary between the mediums | `a`, `b` |
| `c` | distance between the feet of the two perpendiculars (`EF`) | `c` |
| `i`, `r` | angles of incidence and refraction (from the normal) | `i`, `refr a b c i` |
| `r = tan⁻¹((c − a tan i)/b)` | from `c = a tan i + b tan r` (line 845) | `refr a b c i` |
| `t = a/(v₁ cos i) + b/(v₂ cos r)` | the time taken (line 842) | `time a b c v₁ v₂ i` |
| `dt/di` | derivative | `HasDerivAt` |
-/

namespace Rediscovery.V2.Refraction

open Real

/-- **Notebook lines 843–845.** "OF = a tan i, OE = b tan r ∴ OF + OE = EF = c = a tan i + b tan r ⇒
r = tan⁻¹((c − a tan i)/b)": the angle of refraction as a function of the angle of incidence. -/
noncomputable def refr (a b c i : ℝ) : ℝ := arctan ((c - a * tan i) / b)

/-- **Notebook lines 841–842.** "time taken (t) = AO/v₁ + OB/v₂ = a/(v₁ cos i) + b/(v₂ cos r)". -/
noncomputable def time (a b c v₁ v₂ i : ℝ) : ℝ := a / (v₁ * cos i) + b / (v₂ * cos (refr a b c i))

/-- The relation between the two angles that defines `r` (line 844): `c = a tan i + b tan r`. -/
theorem constraint (a c i : ℝ) {b : ℝ} (hb : b ≠ 0) : c = a * tan i + b * tan (refr a b c i) := by
  rw [refr, tan_arctan]
  field_simp
  ring

/-- **Notebook lines 846–860: `dt/di`.** The notebook differentiates the two terms,
"d/di (a/(v₁ cos i)) = (a/v₁)(sec i tan i)" and, by the chain rule,
"−(b/v₂) d/di (sec r) = −(b/v₂)[sec r tan r · 1/(1 + ((c − a tan i)/b)²) · (−a/b)(sec² i)]". Together:
`dt/di = (a / cos² i) · (sin i / v₁ − sin r / v₂)`.

The notebook simplifies the second term with the lengths of the figure (`b² + (c − a tan i)² = BO²`,
`sec r = BO/b`, `c − a tan i = OE`, `BO/OE = 1/sin r`); here the same simplification is the identity
`cos² r · (1 + tan² r) = 1`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The chain rule as in the notebook, on Mathlib's derivative; the
conditions `cos i ≠ 0`, `b ≠ 0`, `v₁ ≠ 0`, `v₂ ≠ 0` are made explicit.* -/
theorem time_deriv (a c : ℝ) {b v₁ v₂ i : ℝ} (hi : cos i ≠ 0) (hb : b ≠ 0) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    HasDerivAt (time a b c v₁ v₂)
      (a / cos i ^ 2 * (sin i / v₁ - sin (refr a b c i) / v₂)) i := by
  have hcr : cos (refr a b c i) ≠ 0 := (cos_arctan_pos _).ne'
  -- d/di of (c − a tan i)/b
  have hu : HasDerivAt (fun x => (c - a * tan x) / b) (-(a * (1 / cos i ^ 2)) / b) i :=
    (((hasDerivAt_tan hi).const_mul a).const_sub c).div_const b
  -- d/di of r, "(Chain rule)"
  have hr : HasDerivAt (refr a b c)
      (1 / (1 + ((c - a * tan i) / b) ^ 2) * (-(a * (1 / cos i ^ 2)) / b)) i := hu.arctan
  -- d/di of cos r
  have hcosr := hr.cos
  -- the two terms of t
  have h1 : HasDerivAt (fun x => a / (v₁ * cos x))
      ((0 * (v₁ * cos i) - a * (v₁ * -sin i)) / (v₁ * cos i) ^ 2) i :=
    (hasDerivAt_const i a).div ((hasDerivAt_cos i).const_mul v₁) (mul_ne_zero hv₁ hi)
  have h2 := (hasDerivAt_const i b).div (hcosr.const_mul v₂) (mul_ne_zero hv₂ hcr)
  have h := h1.add h2
  -- 1 + tan² r = 1 / cos² r
  have hsec : 1 + ((c - a * tan i) / b) ^ 2 = 1 / cos (refr a b c i) ^ 2 := by
    rw [refr, cos_sq_arctan]
    field_simp
  convert h using 1
  · rfl
  · rw [hsec]
    field_simp
    ring

/-- **Notebook lines 846 and 858–866: Snell's law.** "Now for t to be shortest, dt/di = 0 … ⇒ v₁/v₂ =
sin i / sin r. Hence, proved." The time is stationary exactly when `sin i / v₁ = sin r / v₂`.

The second half is the notebook's closing remark (lines 869–872): "Similarly, if we start from
μ = sin i / sin r = v₁/v₂, we would end up proving that light rays covers the shortest distance while
changing the medium." What that reverse argument gives is a stationary time; that the stationary point is
the least time is not shown in the notebook (it is true: the time is a convex function of the crossing
point).

*Faithfulness: FAITHFUL (given `time_deriv`). The physical premise is an assumption, not formalized.* -/
theorem stationary_iff_snell {a b v₁ v₂ i : ℝ} (c : ℝ) (ha : a ≠ 0) (hi : cos i ≠ 0) :
    a / cos i ^ 2 * (sin i / v₁ - sin (refr a b c i) / v₂) = 0 ↔
      sin i / v₁ = sin (refr a b c i) / v₂ := by
  have h : a / cos i ^ 2 ≠ 0 := div_ne_zero ha (pow_ne_zero 2 hi)
  rw [mul_eq_zero, sub_eq_zero]
  exact ⟨fun h' => h'.resolve_left h, Or.inr⟩

/-- **Notebook line 866, in the notebook's form:** `v₁/v₂ = sin i / sin r` when `dt/di = 0`.

*Faithfulness: FAITHFUL.* -/
theorem snell {a b c v₁ v₂ i : ℝ} (ha : a ≠ 0) (hi : cos i ≠ 0) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hr : sin (refr a b c i) ≠ 0)
    (hstat : a / cos i ^ 2 * (sin i / v₁ - sin (refr a b c i) / v₂) = 0) :
    v₁ / v₂ = sin i / sin (refr a b c i) := by
  have h := (stationary_iff_snell c ha hi).mp hstat
  field_simp at h ⊢
  linarith

end Rediscovery.V2.Refraction
