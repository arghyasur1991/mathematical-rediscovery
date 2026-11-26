import Mathlib

/-!
# Volume 3, lines 2155–2225: "Short Note → Conic Section"

Notebook: `diary/volume_3/advanced_mathematics.md` lines 2155–2225 (`diary3/page49.jpg` right, `page50.jpg`,
`page51.jpg` left). The pages carry two figures (the cone; the cone cut by the plane).

## What the note claims and what it shows

The note gives two definitions of a conic section, (1) the curve in which a plane cuts a double right
circular cone, (2) the locus of a point whose distances from a fixed point (focus) and a fixed line
(directrix) are in a constant ratio `e`, and sets out to prove them equivalent. Its argument:

* the cone with vertex `(α, β, γ)`, axis parallel to the `z`-axis and semi-vertical angle `α` is
  `(x−α)² + (y−β)² = (z−γ)² tan²α`  … (i);
* a plane `ax + by + cz + d = 0` making the angle `θ` with the axis has `c = tan θ·√(a²+b²)`  … (ii);
* putting `z` from (ii) into (i):
  `(x−α)² + (y−β)² = ((ax+by+d+cγ)²/(a²+b²))·(tan²α/tan²θ)`  … (iii);
* (iii) is the equation of a conic with focus `(α, β)`, directrix `ax + by + (d + cγ) = 0` and eccentricity
  `e = tan α/tan θ`. "Thus both the definitions of conic lead to same equivalent eqⁿ. Hence proved."

Every step of the algebra is correct. **But (iii) is not the equation of the section.** Eliminating `z`
gives the relation between the `x` and `y` of the points of the section: that is the *shadow* of the section
on a plane perpendicular to the axis, not the section in its own plane. So what the note proves is the
(true, classical) fact that **the projection of a plane section of a right circular cone on a plane
perpendicular to the axis is a conic with a focus on the axis, eccentricity `tan α/tan θ`**, the directrix
being the line in which the cutting plane meets the plane through the vertex perpendicular to the axis
(`projection_focus_directrix`).

The section itself has eccentricity `cos θ/cos α` (a classical formula; Dandelin's spheres, 1822), not
`tan α/tan θ`. The two agree only for the parabola (`θ = α`) and the circle. The theorem
`example_section` exhibits a section with eccentricity `3/4` for which the note's formula gives `9/16`.

The classification at the end (`θ = α` parabola, `θ < α` hyperbola, `θ > α` ellipse) is right, because
projection does not change the type of the curve and the two formulas are `< 1`, `= 1`, `> 1` together
(`classification`). Also, only one direction of the "equivalence" is argued (a section satisfies a
focus–directrix equation); that every focus–directrix curve is a section of some cone is not addressed.

## Notation

The notebook uses `α` both for a coordinate of the vertex and for the semi-vertical angle. Here the vertex
is `(x₀, y₀, z₀)`.

| Notebook | Lean |
|---|---|
| vertex `O(α, β, γ)` | `(x₀, y₀, z₀)` |
| semi-vertical angle `α`, angle `θ` between the plane and the axis | `α`, `θ` |
| plane `ax + by + cz + d = 0` | hypothesis `a * x + b * y + c * z + d = 0` |
| eccentricity `e` | `e` |
-/

namespace Rediscovery.V3.Conic

open Real

/-! ## The cone and the plane (lines 2163–2197) -/

/-- **Notebook lines 2169–2179.** "Draw PM ⊥ to axis of cone … PM = √((x−α)² + (y−β)²). Now PM/MO = tan α,
MO = z − γ ∴ PM² = MO² tan²α: (x−α)² + (y−β)² = (z−γ)² tan²α. This is the eqⁿ of right circular cone with
axis ∥ to z axis and vertex at O(α, β, γ)".

*Faithfulness: FAITHFUL (squaring; `MO = z − γ` is for the upper nappe, the squared equation holds on
both).* -/
theorem cone_equation {x y z x₀ y₀ z₀ α : ℝ}
    (h : √((x - x₀) ^ 2 + (y - y₀) ^ 2) = (z - z₀) * tan α) :
    (x - x₀) ^ 2 + (y - y₀) ^ 2 = (z - z₀) ^ 2 * tan α ^ 2 := by
  have h1 := congrArg (fun t => t ^ 2) h
  simp only [mul_pow] at h1
  rw [sq_sqrt (by positivity)] at h1
  exact h1

/-- **Notebook lines 2189–2193.** "∴ sin θ = c/√(a²+b²+c²) (∵ sin θ = (al+bm+cn)/(√(a²+b²+c²)√(l²+m²+n²))
and for z-axis l = m = 0, n = 1). Solving for c, c = tan θ √(a²+b²)".

*Faithfulness: FAITHFUL, DETAIL ADDED (the solving is not shown; `0 < θ < π/2` is understood).* -/
theorem c_solved {a b c θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π / 2)
    (h : sin θ = c / √(a ^ 2 + b ^ 2 + c ^ 2)) : c = tan θ * √(a ^ 2 + b ^ 2) := by
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hR : 0 < √(a ^ 2 + b ^ 2 + c ^ 2) := by
    by_contra hneg
    have h0 : √(a ^ 2 + b ^ 2 + c ^ 2) = 0 := le_antisymm (not_lt.mp hneg) (sqrt_nonneg _)
    rw [h0, div_zero] at h
    linarith
  have hc : 0 < c := by
    have e : c = sin θ * √(a ^ 2 + b ^ 2 + c ^ 2) := by
      rw [h]
      field_simp
    rw [e]
    positivity
  -- c² = sin²θ (a² + b² + c²)
  have hsq : c ^ 2 = sin θ ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    rw [h, div_pow, sq_sqrt (by positivity)]
    field_simp
  -- √(a² + b²) = c cos θ / sin θ
  have key : √(a ^ 2 + b ^ 2) = c * cos θ / sin θ := by
    rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, eq_div_iff (by positivity)]
    nlinarith [sin_sq_add_cos_sq θ]
  rw [key, tan_eq_sin_div_cos]
  field_simp

/-! ## Equation (iii) (lines 2194–2199) -/

/-- **Notebook lines 2194–2199, first half.** "if P(x, y, z) lies on the intersection it satisfies both
the eqⁿ … From (ii), z = (−d − ax − by)/c … Putting value of z in (i) and simplifying": the points of the
section satisfy `(x−x₀)² + (y−y₀)² = (ax + by + d + c z₀)²/c² · tan²α`.

*Faithfulness: FAITHFUL.* -/
theorem eq_iii_first {a b c d x y z x₀ y₀ z₀ α : ℝ} (hc : c ≠ 0)
    (hcone : (x - x₀) ^ 2 + (y - y₀) ^ 2 = (z - z₀) ^ 2 * tan α ^ 2)
    (hplane : a * x + b * y + c * z + d = 0) :
    (x - x₀) ^ 2 + (y - y₀) ^ 2 = (a * x + b * y + d + c * z₀) ^ 2 / c ^ 2 * tan α ^ 2 := by
  have hz : z - z₀ = -(a * x + b * y + d + c * z₀) / c := by
    field_simp
    linarith
  rw [hcone, hz, div_pow, neg_sq]

/-- **Notebook line 2199, equation (iii).** "(x−α)² + (y−β)² = ((ax+by+d+cγ)²/(a²+b²))·(tan²α/tan²θ) … (iii)".

*Faithfulness: FAITHFUL.* -/
theorem eq_iii {a b c d x y z x₀ y₀ z₀ α θ : ℝ} (hab : 0 < a ^ 2 + b ^ 2) (hθ : tan θ ≠ 0)
    (hcθ : c = tan θ * √(a ^ 2 + b ^ 2))
    (hcone : (x - x₀) ^ 2 + (y - y₀) ^ 2 = (z - z₀) ^ 2 * tan α ^ 2)
    (hplane : a * x + b * y + c * z + d = 0) :
    (x - x₀) ^ 2 + (y - y₀) ^ 2
      = (a * x + b * y + d + c * z₀) ^ 2 / (a ^ 2 + b ^ 2) * (tan α ^ 2 / tan θ ^ 2) := by
  have hs : √(a ^ 2 + b ^ 2) ≠ 0 := (sqrt_pos.mpr hab).ne'
  have hc : c ≠ 0 := by
    rw [hcθ]
    exact mul_ne_zero hθ hs
  have hc2 : c ^ 2 = tan θ ^ 2 * (a ^ 2 + b ^ 2) := by
    rw [hcθ, mul_pow, sq_sqrt hab.le]
  rw [eq_iii_first hc hcone hplane, hc2]
  field_simp

/-! ## The focus–directrix equation (lines 2201–2210) -/

/-- **Notebook line 2201.** "Now for a conic with focus at S(α, β) and directrix at ax+by+c = 0 and
eccentricity e, eqⁿ is (x−α)² + (y−β)² = e² (ax+by+c)²/(a²+b²)": the distance to the focus is `e` times the
distance `|ax+by+c|/√(a²+b²)` to the directrix, exactly when this equation holds.

*Faithfulness: STATEMENT ONLY (the standard equation, quoted).* -/
theorem focus_directrix_iff {a b C e x y x₀ y₀ : ℝ} (hab : 0 < a ^ 2 + b ^ 2) (he : 0 ≤ e) :
    √((x - x₀) ^ 2 + (y - y₀) ^ 2) = e * (|a * x + b * y + C| / √(a ^ 2 + b ^ 2))
      ↔ (x - x₀) ^ 2 + (y - y₀) ^ 2 = e ^ 2 * ((a * x + b * y + C) ^ 2 / (a ^ 2 + b ^ 2)) := by
  rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, div_pow, sq_abs, sq_sqrt hab.le]

/-- **Notebook lines 2205–2210: what the note proves.** "it is same as eqⁿ (iii) with e = tan α/tan θ and
c = d + γ [a slip on the page: the constant that (iii) gives is d + cγ]. Thus both the definitions of conic
lead to equivalent eqⁿs. Hence proved."

For a point `(x, y, z)` of the section, the pair `(x, y)`, **which is the foot of the perpendicular from the
point to a plane perpendicular to the axis, not the point itself**, is at a distance from `(x₀, y₀)` equal
to `tan α/tan θ` times its distance from the line `ax + by + (d + c z₀) = 0`. So the projection of the
section is a conic with a focus on the axis. That is a true classical statement; it is not the statement
that the section is a conic with eccentricity `tan α/tan θ` (see `example_section`).

*Faithfulness: FAITHFUL for the algebra, which is the notebook's; the conclusion that the notebook
draws from it is not right as stated (see above, and `example_section`).* -/
theorem projection_focus_directrix {a b c d x y z x₀ y₀ z₀ α θ : ℝ} (hab : 0 < a ^ 2 + b ^ 2)
    (hα0 : 0 < α) (hα1 : α < π / 2) (hθ0 : 0 < θ) (hθ1 : θ < π / 2)
    (hcθ : c = tan θ * √(a ^ 2 + b ^ 2))
    (hcone : (x - x₀) ^ 2 + (y - y₀) ^ 2 = (z - z₀) ^ 2 * tan α ^ 2)
    (hplane : a * x + b * y + c * z + d = 0) :
    √((x - x₀) ^ 2 + (y - y₀) ^ 2)
      = tan α / tan θ * (|a * x + b * y + (d + c * z₀)| / √(a ^ 2 + b ^ 2)) := by
  have htα : 0 < tan α := tan_pos_of_pos_of_lt_pi_div_two hα0 hα1
  have htθ : 0 < tan θ := tan_pos_of_pos_of_lt_pi_div_two hθ0 hθ1
  rw [focus_directrix_iff hab (by positivity), eq_iii hab htθ.ne' hcθ hcone hplane, div_pow]
  ring

/-! ## The eccentricity of the section itself -/

/-- Take the cone `x² + y² = (9/16) z²` (vertex at the origin, `tan α = 3/4`) and the plane
`3x − 4z + 20 = 0`, which makes the angle `θ` with the axis with `tan θ = 4/3`. The note's formula gives
`e = tan α/tan θ = 9/16`.

In its own plane the section is an ellipse of eccentricity `3/4 = cos θ/cos α`: every point of it is at a
distance from the point `F = (36/5, 0, 52/5)` of the plane equal to `3/4` of its distance from the line
`x = 52/5, z = 64/5` of the plane (distances measured in space, hence in the plane).

Not in the notebook. -/
theorem example_section {x y z : ℝ} (hcone : x ^ 2 + y ^ 2 = 9 / 16 * z ^ 2)
    (hplane : 3 * x - 4 * z + 20 = 0) :
    (x - 36 / 5) ^ 2 + y ^ 2 + (z - 52 / 5) ^ 2
      = (3 / 4) ^ 2 * ((x - 52 / 5) ^ 2 + (z - 64 / 5) ^ 2) := by
  have hz : z = (3 * x + 20) / 4 := by linarith
  subst hz
  linear_combination hcone

/-- The focus and the directrix of `example_section` lie in the cutting plane. -/
theorem example_section_in_plane :
    (3 * (36 / 5 : ℝ) - 4 * (52 / 5) + 20 = 0) ∧ ∀ t : ℝ, 3 * (52 / 5 : ℝ) - 4 * (64 / 5) + 20 + 0 * t = 0 := by
  constructor
  · norm_num
  · intro t
    norm_num

/-- For the same cone and plane, the projection on the `xy`-plane is the conic with focus `(0, 0)`,
directrix `x = −20/3` and eccentricity `9/16`: this is what equation (iii) describes. -/
theorem example_projection {x y z : ℝ} (hcone : x ^ 2 + y ^ 2 = 9 / 16 * z ^ 2)
    (hplane : 3 * x - 4 * z + 20 = 0) : x ^ 2 + y ^ 2 = (9 / 16) ^ 2 * (x + 20 / 3) ^ 2 := by
  have hz : z = (3 * x + 20) / 4 := by linarith
  subst hz
  linear_combination hcone

/-- The two formulas at the angles of the example: `tan α = 3/4`, `tan θ = 4/3` give
`tan α/tan θ = 9/16` and `cos θ/cos α = 3/4`. -/
theorem example_values :
    tan (arctan (3 / 4)) / tan (arctan (4 / 3)) = 9 / 16
      ∧ cos (arctan (4 / 3)) / cos (arctan (3 / 4)) = 3 / 4 := by
  have h1 : √(1 + (4 / 3 : ℝ) ^ 2) = 5 / 3 := by
    rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    norm_num
  have h2 : √(1 + (3 / 4 : ℝ) ^ 2) = 5 / 4 := by
    rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    norm_num
  constructor
  · rw [tan_arctan, tan_arctan]
    norm_num
  · rw [cos_arctan, cos_arctan, h1, h2]
    norm_num

/-! ## The classification (lines 2215–2224) -/

/-- **Notebook lines 2219–2224.** "ii) For e = 1, tan α = tan θ ⇒ θ = α. iii) For e > 1, tan α > tan θ ⇒
θ < α. iv) For e < 1, tan α < tan θ ⇒ θ > α. Obviously ii) refers to parabola, iii) to hyperbola and iv)
to ellipse." With `e = tan α/tan θ`, and equally with the correct `e = cos θ/cos α`: the three cases
are the same for both formulas, so the classification stands.

(Line 2216, "e = 0 ⇒ tan α/tan θ = 0 or tan θ = ∞ ⇒ θ = π/2", the circle, is a limiting case and is
not stated here: in the library `tan (π/2)` is `0`. With `cos θ/cos α` it is exact: `cos (π/2) = 0`.)

*Faithfulness: FAITHFUL for the three statements about `tan α/tan θ` (the tangent increases on
`(0, π/2)`); the statements about `cos θ/cos α` are added.* -/
theorem classification {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < π / 2) (hθ0 : 0 < θ) (hθ1 : θ < π / 2) :
    (tan α / tan θ = 1 ↔ θ = α) ∧ (1 < tan α / tan θ ↔ θ < α) ∧ (tan α / tan θ < 1 ↔ α < θ)
      ∧ (cos θ / cos α = 1 ↔ θ = α) ∧ (1 < cos θ / cos α ↔ θ < α) ∧ (cos θ / cos α < 1 ↔ α < θ) := by
  have htθ : 0 < tan θ := tan_pos_of_pos_of_lt_pi_div_two hθ0 hθ1
  have hcα : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, hα1⟩
  have hαm : α ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith, hα1⟩
  have hθm : θ ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith, hθ1⟩
  have hαc : α ∈ Set.Icc 0 π := ⟨hα0.le, by linarith⟩
  have hθc : θ ∈ Set.Icc 0 π := ⟨hθ0.le, by linarith⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_eq_one_iff_eq htθ.ne']
    exact ⟨fun h => (strictMonoOn_tan.injOn hαm hθm h).symm, fun h => by rw [h]⟩
  · rw [one_lt_div htθ]
    exact strictMonoOn_tan.lt_iff_lt hθm hαm
  · rw [div_lt_one htθ]
    exact strictMonoOn_tan.lt_iff_lt hαm hθm
  · rw [div_eq_one_iff_eq hcα.ne']
    exact ⟨fun h => strictAntiOn_cos.injOn hθc hαc h, fun h => by rw [h]⟩
  · rw [one_lt_div hcα]
    exact strictAntiOn_cos.lt_iff_gt hαc hθc
  · rw [div_lt_one hcα]
    exact strictAntiOn_cos.lt_iff_gt hθc hαc

/-- **Notebook line 2215–2217, i), in the corrected formula.** "we know for e = 0, conic is circle …
⇒ θ = π/2": with `e = cos θ/cos α`, `e = 0` exactly when the plane is perpendicular to the axis. -/
theorem circle_case {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < π / 2) (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) :
    cos θ / cos α = 0 ↔ θ = π / 2 := by
  have hcα : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, hα1⟩
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · by_contra hne
      have hlt : θ < π / 2 := lt_of_le_of_ne hθ1 hne
      exact absurd h (cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩).ne'
    · exact absurd h hcα.ne'
  · intro h
    left
    rw [h, cos_pi_div_two]

end Rediscovery.V3.Conic
