import Mathlib

/-!
# Volume 2, lines 2945–2995: a theorem on a right-angled triangle (the circle of Apollonius)

Notebook: `diary/volume_2/raw_research_notebook.md` lines 2945–2995, between the relational functions and
"Power Factors".

The page has a figure, "Let DC be l and AC be a", the cosine rule with `sin θ`, and the two equations
`AC/(l − AC) = k`, `AD/(l + AD) = k`. One slip is the notebook's own: the last two lines of the computation of
`AP²` have `− l(l − 2a) cos²θ` where the sign is `+` (the end of the proof uses `+`).

## What the notebook does

"Theorem 1) If △DPC is a right angled triangle with ∠P = 90° and ∠C = θ°, then if A and B are two points on
line DC such that `AC/BC = AD/BD = k` then `AP/BP = k`."

`A` divides the hypotenuse `DC` internally and `B` divides it externally (beyond `C`) in the same ratio.
The proof takes `DC = l`, `AC = a`, finds `BC = al/(l − 2a)` and `k = (l − 2a)/l`, computes `AP²` by the
cosine rule and `BP²` by Pythagoras, and divides. The conclusion drawn: every point `P` of the circle on
`CD` as diameter has `AP/BP = k`. This is the **circle of Apollonius** (Apollonius of Perga, about
200 BC), in the direction "the circle lies in the locus".

## Notation and set-up

| Notebook | Lean |
|---|---|
| `DC = l`, `AC = a`, `BC` | `l`, `a`, `b = a·l/(l − 2a)` |
| `∠C = θ` | `θ`; so `PC = l·cos θ`, `PD = l·sin θ` |
| `AP`, `BP` in coordinates with `P` the origin, `C` on the first axis, `D` on the second | `A = ((l − a)cos θ, a·sin θ)`, `B = ((l + b)cos θ, −b·sin θ)` |
| the general statement (any right angle at `P`) | vectors in a real inner product space: `apollonius` |
-/

namespace Rediscovery.V2.Apollonius

/-! ## The lengths on the line (lines 2951–2955) -/

/-- **Notebook lines 2951–2955.** "Let DC be l and [AC] be a ∴ `DA = l − a` and `DB = l + BC`. According
to condition, `AC/BC = AD/BD` ⇒ `a/BC = (l − a)/(l + BC)` and hence, `BC = al/(l − 2a)`."

*Faithfulness: FAITHFUL. Cross-multiplication; `l ≠ 2a` (that is, `A` is not the midpoint, `k ≠ 1`) is
needed for the division and is not stated here (the notebook treats `k = 1` in its closing note).* -/
theorem BC_eq {l a b : ℝ} (hla : l ≠ 2 * a) (hb : b ≠ 0) (hlb : l + b ≠ 0)
    (h : a / b = (l - a) / (l + b)) : b = a * l / (l - 2 * a) := by
  rw [div_eq_div_iff hb hlb] at h
  rw [eq_div_iff (sub_ne_zero.mpr hla)]
  linarith

/-- **Notebook line 2955.** "∴ `AC/BC = (l − 2a)/l = k`."

*Faithfulness: FAITHFUL.* -/
theorem k_eq {l a : ℝ} (hl : l ≠ 0) (ha : a ≠ 0) (hla : l ≠ 2 * a) :
    a / (a * l / (l - 2 * a)) = (l - 2 * a) / l := by
  have h : l - 2 * a ≠ 0 := sub_ne_zero.mpr hla
  field_simp

/-! ## `AP²` and `BP²` (lines 2957–2977) -/

/-- **Notebook lines 2957–2964.** "From △DPA, we get `AP² = AD² + DP² − 2·AD·DP·cos D`
⇒ `AP² = (l − a)² + (l sin θ)² − 2(l − a)(l sin θ) sin θ = (l − a)² + l² sin²θ − 2l(l − a) sin²θ
= (l − a)² + (l² − 2l² + 2al)(1 − cos²θ) = l² − 2al + a² − l² + 2al + l(l − 2a) cos²θ
= a² + l(l − 2a) cos²θ`."

The cosine rule in the triangle `DPA`, with `AD = l − a`, `DP = l sin θ` and the angle at `D` equal to
`90° − θ` (cosine `sin θ`).

*Faithfulness: CORRECTED (a sign slip in the notebook). The page has `sin θ` in the
cosine rule, but its last two lines have
`− l(l − 2a) cos²θ` and `a² − l(l − 2a) cos²θ`, where the sign must be `+` (the last step of the proof,
line 2978, uses `l(l − 2a) cos²θ + a²`). The chain quoted above is with the sign put right.* -/
theorem AP_sq_cosine_rule (l a θ : ℝ) :
    (l - a) ^ 2 + (l * Real.sin θ) ^ 2 - 2 * (l - a) * (l * Real.sin θ) * Real.sin θ
      = a ^ 2 + l * (l - 2 * a) * Real.cos θ ^ 2 := by
  linear_combination (-(l * (l - 2 * a))) * Real.sin_sq_add_cos_sq θ

/-- The same `AP²` from the coordinates of `A`: `A = ((l − a) cos θ, a sin θ)` with `P` at the origin. A
check that the cosine rule was applied to the right triangle. -/
theorem AP_sq_coordinates (l a θ : ℝ) :
    ((l - a) * Real.cos θ) ^ 2 + (a * Real.sin θ) ^ 2 = a ^ 2 + l * (l - 2 * a) * Real.cos θ ^ 2 := by
  linear_combination (a ^ 2) * Real.sin_sq_add_cos_sq θ

/-- The step both computations rest on: `k·(l + BC) = l − a` and `k·BC = a`, so `k²·BP²` is the
coordinate expression of `AP²`. -/
theorem k_sq_mul_BP_sq {l a : ℝ} (hl : l ≠ 0) (hla : l ≠ 2 * a) (θ : ℝ) :
    ((l - 2 * a) / l) ^ 2 *
        (((l + a * l / (l - 2 * a)) * Real.cos θ) ^ 2 + (a * l / (l - 2 * a) * Real.sin θ) ^ 2)
      = ((l - a) * Real.cos θ) ^ 2 + (a * Real.sin θ) ^ 2 := by
  have h : l - 2 * a ≠ 0 := sub_ne_zero.mpr hla
  have e1 : (l - 2 * a) / l * (l + a * l / (l - 2 * a)) = l - a := by field_simp; ring
  have e2 : (l - 2 * a) / l * (a * l / (l - 2 * a)) = a := by field_simp
  calc ((l - 2 * a) / l) ^ 2 *
        (((l + a * l / (l - 2 * a)) * Real.cos θ) ^ 2 + (a * l / (l - 2 * a) * Real.sin θ) ^ 2)
      = (((l - 2 * a) / l * (l + a * l / (l - 2 * a))) * Real.cos θ) ^ 2
          + (((l - 2 * a) / l * (a * l / (l - 2 * a))) * Real.sin θ) ^ 2 := by ring
    _ = ((l - a) * Real.cos θ) ^ 2 + (a * Real.sin θ) ^ 2 := by rw [e1, e2]

/-- **Notebook lines 2968–2977.** "Again `BP² = (PC + CQ)² + PE²`. Now, `PC = l cos θ`, `CQ = BC cos θ
= (al/(l − 2a)) cos θ` and `PE = (al/(l − 2a)) sin θ` ∴ `BP² = (l + al/(l − 2a))² cos²θ +
(al/(l − 2a))² sin²θ = (l/(l − 2a))²((l − a)² cos²θ + a² sin²θ)
= (1/k²)(l² cos²θ − 2al cos²θ + a²(cos²θ + sin²θ)) = (1/k²)(l(l − 2a) cos²θ + a²)`."

Pythagoras for `B`, with `Q` and `E` the feet of the perpendiculars from `B` to the lines `PC` and `PD`.

*Faithfulness: FAITHFUL. The notebook takes out the factor `(l/(l − 2a))² = 1/k²`; here both sides are
multiplied by `k²`, which is the same step.* -/
theorem BP_sq {l a : ℝ} (hl : l ≠ 0) (hla : l ≠ 2 * a) (θ : ℝ) :
    ((l + a * l / (l - 2 * a)) * Real.cos θ) ^ 2 + (a * l / (l - 2 * a) * Real.sin θ) ^ 2
      = 1 / ((l - 2 * a) / l) ^ 2 * (l * (l - 2 * a) * Real.cos θ ^ 2 + a ^ 2) := by
  have h : l - 2 * a ≠ 0 := sub_ne_zero.mpr hla
  have hk2 : ((l - 2 * a) / l) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero h hl)
  rw [one_div, eq_inv_mul_iff_mul_eq₀ hk2, k_sq_mul_BP_sq hl hla, AP_sq_coordinates]
  ring

/-- **Notebook lines 2945–2981, Theorem 1.** "∴ `AP²/BP² = k²(l(l − 2a) cos²θ + a²)/(l(l − 2a) cos²θ + a²)
= k²` ⇒ `AP/BP = k`. Hence, proved."

In coordinates: `AP² = k²·BP²` with `k = (l − 2a)/l`.

*Faithfulness: FAITHFUL (the two computations above, divided).* -/
theorem theorem_one {l a : ℝ} (hl : l ≠ 0) (hla : l ≠ 2 * a) (θ : ℝ) :
    ((l - a) * Real.cos θ) ^ 2 + (a * Real.sin θ) ^ 2
      = ((l - 2 * a) / l) ^ 2 *
        (((l + a * l / (l - 2 * a)) * Real.cos θ) ^ 2 + (a * l / (l - 2 * a) * Real.sin θ) ^ 2) :=
  (k_sq_mul_BP_sq hl hla θ).symm

/-! ## The general statement: any point `P` with a right angle `DPC` (lines 2985–2988) -/

section Vector

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Notebook lines 2985–2986.** "Thus we conclude if A, B, C and D are fixed points such that
`AC/BC = AD/BD = k` and P be a point such that `∠DPC = 90°` then `AP/BP = k`."

Stated with vectors: `A = C + s(D − C)` lies between `C` and `D`, `B = C − t(D − C)` lies beyond `C`; the
conditions `AC = k·BC` and `AD = k·BD` are `s = k·t` and `1 − s = k(1 + t)`; the right angle is
`(C − P)·(D − P) = 0`.

*Faithfulness: STATEMENT ONLY for this general form. The notebook passes from its triangle to "a point P
such that ∠DPC = 90°" without a new argument; its coordinate proof covers it, since any such `P` gives a
right-angled triangle `DPC`. Proved here directly with the inner product.* -/
theorem apollonius (P C D A B : V) {s t k : ℝ} (h90 : inner ℝ (C - P) (D - P) = 0)
    (hA : A = C + s • (D - C)) (hB : B = C - t • (D - C)) (h1 : s = k * t)
    (h2 : 1 - s = k * (1 + t)) (hk : 0 ≤ k) : ‖A - P‖ = k * ‖B - P‖ := by
  have hA' : A - P = (1 - s) • (C - P) + s • (D - P) := by rw [hA]; module
  have hB' : B - P = (1 + t) • (C - P) - t • (D - P) := by rw [hB]; module
  have eA : ‖A - P‖ ^ 2 = (1 - s) ^ 2 * ‖C - P‖ ^ 2 + s ^ 2 * ‖D - P‖ ^ 2 := by
    rw [hA', norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, h90]
    ring
  have eB : ‖B - P‖ ^ 2 = (1 + t) ^ 2 * ‖C - P‖ ^ 2 + t ^ 2 * ‖D - P‖ ^ 2 := by
    rw [hB', norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, h90]
    ring
  have e : ‖A - P‖ ^ 2 = (k * ‖B - P‖) ^ 2 := by
    rw [mul_pow, eA, eB, h2, h1]
    ring
  rw [← Real.sqrt_sq (norm_nonneg (A - P)), e, Real.sqrt_sq (mul_nonneg hk (norm_nonneg _))]

/-- **Notebook line 2988.** "Locus of the point P is the circle with diameter CD": the angle `DPC` is a
right angle exactly when `P` is on the circle whose centre is the midpoint of `CD` and whose radius is
half of `CD` (Thales' theorem and its converse).

*Faithfulness: STATEMENT ONLY (quoted as known).* -/
theorem right_angle_iff_on_circle (P C D : V) :
    inner ℝ (C - P) (D - P) = 0 ↔ ‖P - (1 / 2 : ℝ) • (C + D)‖ = ‖C - D‖ / 2 := by
  have h1 : P - (1 / 2 : ℝ) • (C + D) = -((1 / 2 : ℝ) • ((C - P) + (D - P))) := by module
  have h2 : C - D = (C - P) - (D - P) := by abel
  have e1 : ‖P - (1 / 2 : ℝ) • (C + D)‖ ^ 2
      = (‖C - P‖ ^ 2 + 2 * inner ℝ (C - P) (D - P) + ‖D - P‖ ^ 2) / 4 := by
    rw [h1, norm_neg, norm_smul, mul_pow, norm_add_sq_real, Real.norm_eq_abs, sq_abs]
    ring
  have e2 : (‖C - D‖ / 2) ^ 2
      = (‖C - P‖ ^ 2 - 2 * inner ℝ (C - P) (D - P) + ‖D - P‖ ^ 2) / 4 := by
    rw [h2, div_pow, norm_sub_sq_real]
    ring
  constructor
  · intro h
    have hsq : ‖P - (1 / 2 : ℝ) • (C + D)‖ ^ 2 = (‖C - D‖ / 2) ^ 2 := by rw [e1, e2, h]; ring
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  · intro h
    have hsq : ‖P - (1 / 2 : ℝ) • (C + D)‖ ^ 2 = (‖C - D‖ / 2) ^ 2 := by rw [h]
    rw [e1, e2] at hsq
    linarith

/-- **Notebook line 2988.** "Hence, the distance of every point on the circumference of that circle from
A and B are proportional."

The circle of Apollonius, one direction: every point of the circle on `CD` as diameter has `AP = k·BP`.
The converse (a point with `AP = k·BP` lies on the circle), which the word "locus" would also need, is not
in the notebook and is not proved here.

*Faithfulness: FAITHFUL (the two results above, combined as the notebook combines them).* -/
theorem apollonius_circle (P C D A B : V) {s t k : ℝ}
    (hP : ‖P - (1 / 2 : ℝ) • (C + D)‖ = ‖C - D‖ / 2)
    (hA : A = C + s • (D - C)) (hB : B = C - t • (D - C)) (h1 : s = k * t)
    (h2 : 1 - s = k * (1 + t)) (hk : 0 ≤ k) : ‖A - P‖ = k * ‖B - P‖ :=
  apollonius P C D A B ((right_angle_iff_on_circle P C D).mpr hP) hA hB h1 h2 hk

end Vector

/-! ## The radius of the circle (lines 2989–2993) -/

/-- **Notebook lines 2989–2993.** "If we take `AB = l`, and the common ratio be k then we get
`AC = kl/(1 + k)` and `AD = kl/(1 − k)` ∴ Diameter of the circle `= kl/(1 + k) + kl/(1 − k) = 2kl/(1 − k²)`
and the radius `(r_c) = kl/(1 − k²)`."

Here `AC + CB = AB` (`C` between `A` and `B`) and `BD − AD = AB` (`D` beyond `A`, the case `k < 1`). The
radius `kl/(1 − k²)` is the classical radius of the circle of Apollonius. (For `k > 1` the point `D` is
beyond `B` and the formulas hold with `k − 1` for `1 − k`.)

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook gives the four values without the two equations they
come from; they are `AC + CB = AB` and `BD − AD = AB`.* -/
theorem radius {l k AC BC AD BD : ℝ} (hk : k ≠ 1) (hk' : k ≠ -1) (h1 : AC = k * BC)
    (h2 : AC + BC = l) (h3 : AD = k * BD) (h4 : BD - AD = l) :
    AC = k * l / (1 + k) ∧ AD = k * l / (1 - k) ∧ AC + AD = 2 * k * l / (1 - k ^ 2) ∧
      (AC + AD) / 2 = k * l / (1 - k ^ 2) := by
  have hp : (1 : ℝ) + k ≠ 0 := fun h => hk' (by linarith)
  have hm : (1 : ℝ) - k ≠ 0 := fun h => hk (by linarith)
  have hsq : (1 : ℝ) - k ^ 2 ≠ 0 := by
    have : (1 : ℝ) - k ^ 2 = (1 - k) * (1 + k) := by ring
    rw [this]; exact mul_ne_zero hm hp
  have hAC : AC = k * l / (1 + k) := by
    rw [eq_div_iff hp]; linear_combination h1 + k * h2
  have hAD : AD = k * l / (1 - k) := by
    rw [eq_div_iff hm]; linear_combination h3 + k * h4
  have hsum : AC + AD = 2 * k * l / (1 - k ^ 2) := by
    rw [hAC, hAD]; field_simp; ring
  exact ⟨hAC, hAD, hsum, by rw [hsum]; field_simp⟩

end Rediscovery.V2.Apollonius
