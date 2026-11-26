import Mathlib

/-!
# Volume 2, lines 5066–5125: circumference and area of a circle; volumes of a sphere and a cone

Notebook: `diary/volume_2/raw_research_notebook.md`. The pages are written **backwards** here; in the
notebook's order:

| Notebook order | Transcript lines | Photograph |
|---|---|---|
| "1) Circumference"; "2) Area" (beginning) | 5108–5125 | `page123.jpg`, left |
| Area (end); "Sphere, 1) Volume" | 5085–5100 | `page122.jpg`, right |
| Sphere (last lines, written again); "Cone, 1) Volume" | 5066–5081 | `page122.jpg`, left |

What can be followed in Lean and what cannot. The notebook cuts each figure into infinitely thin pieces
(`ds`, `da`, `dv`) and adds them up with an integral. The integrals are stated and evaluated here with
Mathlib's integral. The step "as dθ → 0, sin(dθ/2) → dθ/2", a manipulation of differentials, is stated as
a derivative at `0`. That the sums of thin pieces *are* the circumference, the area and the volumes is
geometry and is taken as the notebook takes it.

| Notebook | Meaning | Lean |
|---|---|---|
| `ds = 2r sin(dθ/2)` | the chord of a small angle `dθ` | `2 * r * Real.sin (t / 2)` |
| `∫₀^{2π} r dθ` | | `∫ θ in (0:ℝ)..(2 * π), r` |
| `dv = π(r² − x²)dx` | a thin disc of the sphere | the integrand `π * (r ^ 2 - x ^ 2)` |
-/

namespace Rediscovery.V2.Mensuration

open Real

/-! ## The circle (lines 5108–5125 and 5085–5088) -/

/-- **Notebook lines 5112–5117.** "In △AOB, AB = √(OA² + OB² − 2·OA·OB·cos dθ) = √(2r² − 2r² cos dθ)
= r√(2(1 − cos dθ)) = r√(2·2 sin²(dθ/2)) = 2r sin(dθ/2)."

The chord of an angle `t` in a circle of radius `r` (law of cosines, then the half-angle formula).

*Faithfulness: FAITHFUL. The notebook's chain; the last step needs `sin(t/2) ≥ 0`, true for `0 ≤ t ≤ 2π`.* -/
theorem chord {r t : ℝ} (hr : 0 ≤ r) (ht0 : 0 ≤ t) (ht : t ≤ 2 * π) :
    Real.sqrt (r ^ 2 + r ^ 2 - 2 * r * r * Real.cos t) = 2 * r * Real.sin (t / 2) := by
  have hs : 0 ≤ Real.sin (t / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  -- 1 − cos t = 2 sin²(t/2)
  have hc : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have h := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h
    rw [h, Real.cos_sq' (t / 2)]
    ring
  have h : r ^ 2 + r ^ 2 - 2 * r * r * Real.cos t = (2 * r * Real.sin (t / 2)) ^ 2 := by
    rw [hc]
    ring
  rw [h, Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) hr) hs)]

/-- **Notebook lines 5118–5119.** "Now, as dθ → 0, sin(dθ/2) → dθ/2 ∴ ds = 2r·dθ/2 = r dθ."

Stated as: the chord `2r sin(t/2)` has derivative `r` at `t = 0` (to first order the chord is `r·dθ`).

*Faithfulness: FAITHFUL, DETAIL ADDED. A manipulation of differentials cannot be followed line by line;
this is its content.* -/
theorem chord_first_order (r : ℝ) : HasDerivAt (fun t : ℝ => 2 * r * Real.sin (t / 2)) r 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) 0 := (hasDerivAt_id 0).div_const 2
  have h3 := h1.sin.const_mul (2 * r)
  convert h3 using 1
  simp
  ring

/-- **Notebook lines 5120–5121.** "∴ Circ (S) = ∫₀^{2π} ds = ∫₀^{2π} r dθ ⇒ S = 2πr."

*Faithfulness: FAITHFUL.* -/
theorem circumference (r : ℝ) : ∫ _θ in (0 : ℝ)..(2 * π), r = 2 * π * r := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Notebook lines 5123–5125.** "Area of isosceles △AOB (da) = (AB/4)√(4r² − AB²)."

The triangle has two sides `r` and base `b`; its height is `√(r² − (b/2)²)`.

*Faithfulness: STATEMENT ONLY. The notebook writes the formula down; it is half the base times the
height.* -/
theorem isosceles_area (r b : ℝ) :
    1 / 2 * b * Real.sqrt (r ^ 2 - (b / 2) ^ 2) = b / 4 * Real.sqrt (4 * r ^ 2 - b ^ 2) := by
  have h : 4 * r ^ 2 - b ^ 2 = 2 ^ 2 * (r ^ 2 - (b / 2) ^ 2) := by ring
  rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

/-- **Notebook lines 5085–5087.** "As ds is very small, (ds)² can be neglected.
∴ da = (ds/4)·2r = (r/2) ds."

Stated as: the triangle's area `(s/4)√(4r² − s²)` has derivative `r/2` at `s = 0`.

*Faithfulness: FAITHFUL, DETAIL ADDED.* -/
theorem triangle_first_order {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => s / 4 * Real.sqrt (4 * r ^ 2 - s ^ 2)) (r / 2) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => s / 4) (1 / 4) 0 := (hasDerivAt_id 0).div_const 4
  have h2 : HasDerivAt (fun s : ℝ => 4 * r ^ 2 - s ^ 2) (-(2 * 0)) 0 := by
    have h := (hasDerivAt_pow 2 (0 : ℝ)).const_sub (4 * r ^ 2)
    simpa using h
  have hpos : (4 * r ^ 2 - (0 : ℝ) ^ 2) ≠ 0 := by
    rw [zero_pow two_ne_zero, sub_zero]
    positivity
  have h3 := h1.mul (h2.sqrt hpos)
  convert h3 using 1
  have hsq : Real.sqrt (4 * r ^ 2 - 0 ^ 2) = 2 * r := by
    rw [show 4 * r ^ 2 - (0 : ℝ) ^ 2 = (2 * r) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hsq]
  ring

/-- **Notebook lines 5087–5088.** "∴ Area of circle (a) = ∫₀^{2πr} da = ∫₀^{2πr} (r/2) ds ⇒ a = (r/2)·2πr
= πr²."

*Faithfulness: FAITHFUL (the page reads "∫₀^a da = ∫₀^(2πr) r ds/2").* -/
theorem circle_area (r : ℝ) : ∫ _s in (0 : ℝ)..(2 * π * r), r / 2 = π * r ^ 2 := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-! ## The sphere (lines 5090–5100 and 5066–5068) -/

/-- **Notebook lines 5096–5098.** "The section is a circular disc of radius AP = √(r² − x²) and thickness
dx ∴ dv = Volume of the section = π(r² − x²) dx."

*Faithfulness: FAITHFUL.* -/
theorem disc_area {r x : ℝ} (hx : x ^ 2 ≤ r ^ 2) :
    π * Real.sqrt (r ^ 2 - x ^ 2) ^ 2 = π * (r ^ 2 - x ^ 2) := by
  rw [Real.sq_sqrt (by linarith)]

/-- **Notebook lines 5099–5100 and 5066–5068.** "∴ Volume of sphere (v) = ∫₋ᵣʳ dv = ∫₋ᵣʳ π(r² − x²) dx, or
V = 2π∫₀ʳ (r² − x²) dx = 2π(∫₀ʳ r²dx − ∫₀ʳ x²dx)", and at the head of the next page of the notebook,
"or V = 2π(r²[x]₀ʳ − [x³]₀ʳ/3) = 2π(r³ − r³/3) = (4/3)πr³."

The volume of a ball by discs (Archimedes; in this form, Cavalieri's method).

*Faithfulness: FAITHFUL.* -/
theorem sphere_volume (r : ℝ) : ∫ x in (-r)..r, π * (r ^ 2 - x ^ 2) = 4 / 3 * π * r ^ 3 := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_pow 2).intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_pow, smul_eq_mul]
  ring

/-- **Notebook line 5100.** The same with the notebook's halving, "V = 2π∫₀ʳ (r² − x²) dx".

*Faithfulness: FAITHFUL.* -/
theorem sphere_volume_half (r : ℝ) : 2 * π * ∫ x in (0 : ℝ)..r, (r ^ 2 - x ^ 2) = 4 / 3 * π * r ^ 3 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_pow 2).intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_pow, smul_eq_mul]
  ring

/-! ## The cone (lines 5070–5081) -/

/-- **Notebook lines 5073–5081.** "Let this be a cone of height h, radius r and semi-vertical ∠α,
∴ r = h tan α … CO = x tan α. Vol. of disc = dv = π(x tan α)² dx = π tan²α x² dx. ∴ Vol. of cone
V = ∫₀ʰ dv = ∫₀ʰ π tan²α x² dx = π tan²α h³/3 = (1/3)π(h tan α)²·h = (1/3)πr²h." (The angle is `α` on the
page; `a` here.)

*Faithfulness: FAITHFUL.* -/
theorem cone_volume (h a : ℝ) :
    ∫ x in (0 : ℝ)..h, π * (x * Real.tan a) ^ 2 = 1 / 3 * π * (h * Real.tan a) ^ 2 * h := by
  have e : (fun x : ℝ => π * (x * Real.tan a) ^ 2) = fun x => π * Real.tan a ^ 2 * x ^ 2 := by
    funext x
    ring
  rw [e, intervalIntegral.integral_const_mul, integral_pow]
  ring

/-- **Notebook line 5081, last step.** With `r = h tan a`: `V = (1/3)πr²h`. -/
theorem cone_volume' {h a r : ℝ} (hr : r = h * Real.tan a) :
    ∫ x in (0 : ℝ)..h, π * (x * Real.tan a) ^ 2 = 1 / 3 * π * r ^ 2 * h := by
  rw [cone_volume, hr]

end Rediscovery.V2.Mensuration
