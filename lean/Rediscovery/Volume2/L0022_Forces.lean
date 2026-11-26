import Mathlib

/-!
# Volume 2, lines 39–63: forces on a body (the magnitude of a resultant)

Notebook: `diary/volume_2/raw_research_notebook.md` lines 39–63. Scans: `diary2/page1.jpg`, right-hand page
(lines 39–48), and `diary2/page2.jpg`, right-hand page (lines 50–63).

The notebook states four formulas for the displacement of a body of mass `m` in time `t` under several
constant forces, each of the form

> S = t²/(2m) · (magnitude of the resultant force),

and gives no derivation of any of them. Two things are in each formula:

* **Mechanics** (not formalized as a theorem about the world): a body of mass `m` that starts at rest and is
  pushed by a constant force `F` moves `t²/(2m) · |F|` in time `t` (`s = ½ a t²` with `a = F/m`). The notebook
  does not say "from rest". `rest_motion` below checks that this motion satisfies Newton's law `m ẍ = F`
  with `x(0) = 0`, `ẋ(0) = 0`.
* **Mathematics** (formalized): the magnitude of the sum of two, three or `n` vectors in terms of their
  magnitudes and the angles between them.

| Notebook | Meaning | Lean |
|---|---|---|
| `P, Q` and `R, S` | magnitudes of two pairs of opposed forces | reals `P Q R S` |
| `a`, `b` | the differences `P − Q`, `R − S` | `a`, `b` |
| `θ` | angle between the two greater forces `P` and `R` | `θ`, or `InnerProductGeometry.angle u v` |
| `ξ` | angle of the line of motion with the horizontal (in the figure `P` is vertical) | `ξ` |
| `F₁ − F₂` | the notebook's notation for the angle between the forces `F₁` and `F₂` | `angle (F i) (F j)` |
-/

namespace Rediscovery.V2.Forces

open Real InnerProductGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ## The kinematic factor `t²/(2m)` -/

/-- **Notebook lines 41–42, the factor `t²/(2m)`.** The motion `x(t) = t²/(2m) · F` starts at the origin, at
rest, and satisfies Newton's second law `m ẍ = F`. This is the assumption behind every displacement formula
on these two pages; the notebook does not state it.

*Faithfulness: not a notebook statement; a check of the kinematic factor.* -/
theorem rest_motion (m : ℝ) (hm : m ≠ 0) (F : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (s ^ 2 / (2 * m)) • F) ((t / m) • F) t ∧
      HasDerivAt (fun s : ℝ => (s / m) • F) ((1 / m) • F) t ∧
      ((0 : ℝ) ^ 2 / (2 * m)) • F = 0 ∧ ((0 : ℝ) / m) • F = 0 ∧ m • ((1 / m) • F) = F := by
  refine ⟨?_, ?_, by simp, by simp, ?_⟩
  · have h : HasDerivAt (fun s : ℝ => s ^ 2 / (2 * m)) (t / m) t := by
      have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / (2 * m)) (2 * t / (2 * m)) t := by
        have h0 := (hasDerivAt_pow 2 t).div_const (2 * m)
        simpa using h0
      convert h1 using 1
      field_simp
    exact h.smul_const F
  · have h : HasDerivAt (fun s : ℝ => s / m) (1 / m) t := (hasDerivAt_id' t).div_const m
    exact h.smul_const F
  · rw [smul_smul]
    field_simp
    simp

/-! ## Two forces at an angle `θ` (four forces in two opposed pairs) -/

/-- **Notebook line 39.** Four forces "with two in a pair acting face to face along a straight line": `P`
and `Q` along one line (unit vector `u`), `R` and `S` along another (unit vector `v`). Their sum is
`(P − Q) u + (R − S) v`. -/
theorem opposed_pairs (P Q R S : ℝ) (u v : V) :
    P • u + Q • (-u) + R • v + S • (-v) = (P - Q) • u + (R - S) • v := by
  simp only [smul_neg, sub_smul]
  abel

/-- **Notebook lines 46–47.** "If diff in P and Q is taken as a and difference between R and S is taken as b,
then S = t²/(2m) √(a² + b² + 2ab cos θ)": the resultant of forces `a` and `b` along directions at an angle `θ`
has magnitude `√(a² + b² + 2ab cos θ)`. Known as the parallelogram law of forces (the law of cosines).

*Faithfulness: STATEMENT ONLY. The notebook gives the formula without derivation. Proved by expanding the
inner product.* -/
theorem resultant_two_sq (a b : ℝ) (u v : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖a • u + b • v‖ ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * cos (angle u v) := by
  have hang : inner ℝ u v = cos (angle u v) := by
    have h := cos_angle_mul_norm_mul_norm u v
    rw [hu, hv] at h
    linarith
  rw [@norm_add_sq_real, norm_smul, norm_smul, hu, hv, inner_smul_left, inner_smul_right, hang]
  simp only [norm_eq_abs, mul_one, sq_abs, conj_trivial]
  ring

/-- **Notebook lines 41–42.** "S = t²/(2m) √((P−Q)² + (R−S)² + 2(P−Q)(R−S) cos θ)": the magnitude of the
resultant of the four forces.

*Faithfulness: STATEMENT ONLY, as `resultant_two_sq`.* -/
theorem resultant_four (P Q R S : ℝ) (u v : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖P • u + Q • (-u) + R • v + S • (-v)‖
      = √((P - Q) ^ 2 + (R - S) ^ 2 + 2 * (P - Q) * (R - S) * cos (angle u v)) := by
  rw [opposed_pairs, ← resultant_two_sq (P - Q) (R - S) u v hu hv, sqrt_sq (norm_nonneg _)]

/-- **Notebook lines 45 and 48.** "If the line joining the initial and the final position of the body makes
an angle ξ with the horizontal, then tan ξ = (a + b cos θ)/(b sin θ)."

In the notebook's figure the force `P` is drawn vertical and `R` at the angle `θ` to it, so the resultant has
vertical part `a + b cos θ` and horizontal part `b sin θ`. If it has length `ρ` and makes the angle `ξ` with
the horizontal, then `tan ξ` is the quotient.

*Faithfulness: STATEMENT ONLY. No derivation in the notebook.* -/
theorem direction_two (a b θ ρ ξ : ℝ) (hρ : ρ ≠ 0)
    (hx : ρ * cos ξ = b * sin θ) (hy : ρ * sin ξ = a + b * cos θ) :
    tan ξ = (a + b * cos θ) / (b * sin θ) := by
  rw [tan_eq_sin_div_cos, ← hx, ← hy, mul_div_mul_left _ _ hρ]

/-- The components used in `direction_two` do give the magnitude of lines 46–47:
`(b sin θ)² + (a + b cos θ)² = a² + b² + 2ab cos θ`. -/
theorem components_two (a b θ : ℝ) :
    (b * sin θ) ^ 2 + (a + b * cos θ) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * cos θ := by
  have h := sin_sq_add_cos_sq θ
  linear_combination b ^ 2 * h

/-! ## Three forces -/

/-- **Notebook lines 50–52 (scan of page 2).** "If 3 forces act on a body none acting along a same line, then
if the magnitude of the force be a, b and c and b and c makes angles θ and φ with a, then displacement
S = t²/(2m) √(a² + b² + c² + 2[ab cos θ + ac cos φ + bc cos(θ + φ)])."

In the figure `b` and `c` lie on opposite sides of `a`, so the angle between them is `θ + φ`. With `a` along
the first axis the three forces are `(a, 0)`, `(b cos θ, b sin θ)`, `(c cos φ, −c sin φ)`; the statement is
the squared length of their sum.

*Faithfulness: STATEMENT ONLY. No derivation in the notebook.* -/
theorem resultant_three_opposite_sides (a b c θ φ : ℝ) :
    (a + b * cos θ + c * cos φ) ^ 2 + (b * sin θ - c * sin φ) ^ 2
      = a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b * cos θ + a * c * cos φ + b * c * cos (θ + φ)) := by
  rw [cos_add]
  have h1 := sin_sq_add_cos_sq θ
  have h2 := sin_sq_add_cos_sq φ
  linear_combination b ^ 2 * h1 + c ^ 2 * h2

/-- It is the right formula when `b` and `c` lie on the same side of `a`. Not what the page says, but also
true. -/
theorem resultant_three_same_side (a b c θ φ : ℝ) :
    (a + b * cos θ + c * cos φ) ^ 2 + (b * sin θ + c * sin φ) ^ 2
      = a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b * cos θ + a * c * cos φ + b * c * cos (θ - φ)) := by
  rw [cos_sub]
  have h1 := sin_sq_add_cos_sq θ
  have h2 := sin_sq_add_cos_sq φ
  linear_combination b ^ 2 * h1 + c ^ 2 * h2

/-- **Notebook lines 54–56.** "In the figure, Displacement = t²/(2m) √(a² + b² + c² + 2[ab cos C + bc cos A
+ ac cos B])", where (second figure of page 2) `C` is the angle between the forces `a` and `b`, `A` the angle
between `b` and `c`, and `B` the angle between `a` and `c`. For any three vectors.

*Faithfulness: STATEMENT ONLY. No derivation in the notebook.* -/
theorem resultant_three_sq (x y z : V) :
    ‖x + y + z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2
      + 2 * (‖x‖ * ‖y‖ * cos (angle x y) + ‖y‖ * ‖z‖ * cos (angle y z)
        + ‖x‖ * ‖z‖ * cos (angle x z)) := by
  have hxy := cos_angle_mul_norm_mul_norm x y
  have hyz := cos_angle_mul_norm_mul_norm y z
  have hxz := cos_angle_mul_norm_mul_norm x z
  rw [@norm_add_sq_real, @norm_add_sq_real, inner_add_left]
  linarith

/-! ## `n` forces -/

/-- **Notebook lines 58–61 (scan of page 2).** "Let x forces act on the body with mass m. Let the magnitude
of all the forces are F₁, F₂, F₃, …, F_x. Let the angle bet. two forces = F_a − F_b. Then displacement (S) in
time t is S = t²/(2m) √((F₁)² + (F₂)² + … + (F_x)² + 2[F₁F₂ cos(F₁−F₂) + F₁F₃ cos(F₁−F₃) + … all the possible
combinations])."

The squared length of a sum of `n` vectors is the sum of the squared lengths plus twice the sum, over all
pairs `j < i`, of the product of the two lengths and the cosine of the angle between them.

*Faithfulness: STATEMENT ONLY. No derivation in the notebook. Proved by induction on the number of forces.* -/
theorem resultant_n_sq (F : ℕ → V) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, F i‖ ^ 2
      = ∑ i ∈ Finset.range n, ‖F i‖ ^ 2
        + 2 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i,
            ‖F j‖ * ‖F i‖ * cos (angle (F j) (F i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, @norm_add_sq_real, ih, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_inner]
    have h : ∑ j ∈ Finset.range n, inner ℝ (F j) (F n)
        = ∑ j ∈ Finset.range n, ‖F j‖ * ‖F n‖ * cos (angle (F j) (F n)) :=
      Finset.sum_congr rfl fun j _ => by
        rw [← cos_angle_mul_norm_mul_norm (F j) (F n)]
        ring
    rw [h]
    ring

/-- **Notebook line 63.** "No. of possible combinations = x(x−1)/2": the number of pairs of forces, that is,
the number of cosine terms in `resultant_n_sq`.

*Faithfulness: STATEMENT ONLY. Stated in the notebook without proof; it is `1 + 2 + … + (x−1)`.* -/
theorem number_of_pairs (n : ℕ) :
    ∑ i ∈ Finset.range n, (Finset.range i).card = n * (n - 1) / 2 := by
  simp only [Finset.card_range]
  exact Finset.sum_range_id n

/-- The same count as a binomial coefficient: `x(x−1)/2 = ˣC₂`. -/
theorem number_of_pairs_choose (n : ℕ) : n * (n - 1) / 2 = n.choose 2 :=
  (Nat.choose_two_right n).symm

end Rediscovery.V2.Forces
