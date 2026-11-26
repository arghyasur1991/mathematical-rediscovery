import Mathlib

/-!
# Volume 3, lines 369–446: "An important theorem" (a series from repeated integration by parts), the graph
of an inverse function, and the rule for `∫ u v₁ dx`

Notebook: `diary/volume_3/advanced_mathematics.md` lines 369–446. On `page10.jpg` a marginal note belongs to
rule 3): "and u_n = dⁿu/dxⁿ, dⁿ(vⁿ)/dxⁿ = v", which fixes `vⁿ` as the n-th integral of `v`.

Three results, numbered 1), 2), 3) in the notebook:

1. "If y = f(x), then if y_n = f⁽ⁿ⁾(x), y − x y₁ + (x²/⌊2) y₂ − (x³/⌊3) y₃ + … to ∞ = C, if
   lim_{n→∞} ∫ (y_{n+1} xⁿ/⌊n) dx = 0", with the Remark "C = f(0)". This is **Taylor's theorem** read
   backwards: the series is the Taylor expansion of `f(x − x) = f(0)` about the point `x` (Taylor 1715;
   the remainder as an integral is Cauchy's form).
2. The graph of the inverse function is the mirror image of the graph in the line `y = x`.
3. `∫ u v₁ dx = u v − u₁ v¹ + u₂ v² − …`, where `u_n` is the `n`-th derivative of `u`, `v₁` the derivative of
   `v`, and `v^n` the `n`-th repeated integral of `v`: the rule of **repeated (tabular) integration by
   parts**. The notebook notes that 1) is the case `u = y₁`, `v = x`.

| Notebook | Meaning | Lean |
|---|---|---|
| `⌊n` | factorial of `n` | `n !` |
| `y_n`, `u_n` | the `n`-th derivative | a sequence `F : ℕ → ℝ → ℝ` with `F (n+1)` the derivative of `F n` |
| `v^n` | the `n`-th repeated integral of `v` | a sequence `V` with `V n` the derivative of `V (n+1)`, `V 0 = v` |
| `∫ … dx` | an indefinite integral | a statement about a derivative, or the integral from `0` to `x` |
-/

namespace Rediscovery.V3.ImportantTheorem

open Finset
open scoped Nat Topology

/-! ## 3) The rule for `∫ u v₁ dx` (lines 436–444) -/

/-- **Notebook lines 438–442, equation (2).** "∫ u v₁ dx + (−1)ⁿ ∫ u_{n+1} vⁿ dx = ∫ (u v₁ + (−1)ⁿ u_{n+1} vⁿ) dx
= u v − u₁ v¹ + u₂ v² … + (−1)ⁿ u_n vⁿ + C … Proof is directly obtained by applying integration by parts
repeatedly, treating u as the 1st fⁿ and v₁ as the 2nd fⁿ."

Stated as a derivative: the sum `u v − u₁ v¹ + … + (−1)ⁿ u_n vⁿ` has derivative `u v₁ + (−1)ⁿ u_{n+1} vⁿ`.
Classical: repeated integration by parts.

*Faithfulness: FAITHFUL, DETAIL ADDED. "Repeatedly" is an induction on `n`; each integration by parts is the
product rule read backwards. The notebook works with indefinite integrals; here the same identity is a
statement about a derivative.* -/
theorem rule_2 (U V : ℕ → ℝ → ℝ) (v₁ : ℝ → ℝ)
    (hU : ∀ j x, HasDerivAt (U j) (U (j + 1) x) x)
    (hV : ∀ j x, HasDerivAt (V (j + 1)) (V j x) x)
    (hv : ∀ x, HasDerivAt (V 0) (v₁ x) x) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x => ∑ j ∈ range (n + 1), (-1) ^ j * U j x * V j x)
      (U 0 x * v₁ x + (-1) ^ n * U (n + 1) x * V n x) x := by
  induction n with
  | zero =>
    -- the first integration by parts: (u v)′ = u₁ v + u v₁
    have h := (hU 0 x).mul (hv x)
    simp only [zero_add, range_one, sum_singleton, pow_zero, one_mul]
    convert h using 1
    ring
  | succ n ih =>
    -- one more integration by parts, on the term (−1)^{n+1} u_{n+1} v^{n+1}
    have hterm : HasDerivAt (fun x => (-1 : ℝ) ^ (n + 1) * U (n + 1) x * V (n + 1) x)
        ((-1) ^ (n + 1) * (U (n + 2) x * V (n + 1) x + U (n + 1) x * V n x)) x := by
      have h := ((hU (n + 1) x).mul (hV n x)).const_mul ((-1 : ℝ) ^ (n + 1))
      convert h using 1
      funext y
      simp only [Pi.mul_apply]
      ring
    have h := ih.add hterm
    have hfun : (fun x => ∑ j ∈ range (n + 1 + 1), (-1 : ℝ) ^ j * U j x * V j x)
        = (fun x => ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * U j x * V j x)
          + fun x => (-1 : ℝ) ^ (n + 1) * U (n + 1) x * V (n + 1) x := by
      funext y
      simp only [Pi.add_apply]
      rw [sum_range_succ]
    rw [hfun]
    convert h using 1
    rw [pow_succ]
    ring

/-! ## 1) "An important theorem" (lines 369–417) -/

/-- The sum `y − x y₁ + (x²/⌊2) y₂ − … + (−1)ⁿ (xⁿ/⌊n) y_n` of the notebook, with `y_j = F j`. -/
noncomputable def partialSum (F : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), (-1) ^ j * (x ^ j / j !) * F j x

/-- **Notebook lines 375–381 and 395–396, equation (i).** After `n` integrations by parts,
"I = (x²/2) g(x) − (x³/⌊3) g′(x) + … + (−1)ⁿ (xⁿ/⌊n) g⁽ⁿ⁻²⁾(x) + (−1)ⁿ⁺¹ ∫ (xⁿ/⌊n) g⁽ⁿ⁻¹⁾(x) dx + C₁"; combined
with (ii) `I = x y₁ − y + C₂` it says that the sum up to `(−1)ⁿ (xⁿ/⌊n) y_n` and `(−1)ⁿ ∫ (xⁿ/⌊n) y_{n+1} dx`
differ by a constant. As a derivative: the sum has derivative `(−1)ⁿ (xⁿ/⌊n) y_{n+1}`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook integrates `x g(x)` by parts in two ways and subtracts;
both chains of integrations by parts collapse to this one identity, proved here by induction with the
product rule. Its lines cannot be followed one by one because they are equations between indefinite
integrals.* -/
theorem partialSum_hasDerivAt (F : ℕ → ℝ → ℝ) (hF : ∀ j x, HasDerivAt (F j) (F (j + 1) x) x) (n : ℕ)
    (x : ℝ) : HasDerivAt (partialSum F n) ((-1) ^ n * (x ^ n / n !) * F (n + 1) x) x := by
  induction n with
  | zero =>
    have h := hF 0 x
    have hfun : partialSum F 0 = F 0 := by
      funext y
      simp [partialSum]
    rw [hfun]
    simpa using h
  | succ n ih =>
    -- the new term (−1)^{n+1} x^{n+1}/⌊(n+1) · y_{n+1}
    have hpow : HasDerivAt (fun x : ℝ => x ^ (n + 1) / (n + 1)!) (x ^ n / n !) x := by
      have h := (hasDerivAt_pow (n + 1) x).div_const ((n + 1)! : ℝ)
      convert h using 1
      rw [Nat.factorial_succ]
      push_cast
      have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (n ! : ℝ) ≠ 0 := by positivity
      field_simp
    have hterm : HasDerivAt (fun x => (-1 : ℝ) ^ (n + 1) * (x ^ (n + 1) / (n + 1)!) * F (n + 1) x)
        ((-1) ^ (n + 1) * (x ^ n / n ! * F (n + 1) x + x ^ (n + 1) / (n + 1)! * F (n + 2) x)) x := by
      have h := (hpow.mul (hF (n + 1) x)).const_mul ((-1 : ℝ) ^ (n + 1))
      convert h using 1
      funext y
      simp only [Pi.mul_apply]
      ring
    have h := ih.add hterm
    have hfun : partialSum F (n + 1)
        = partialSum F n + fun x => (-1 : ℝ) ^ (n + 1) * (x ^ (n + 1) / (n + 1)!) * F (n + 1) x := by
      funext y
      simp only [partialSum, Pi.add_apply]
      rw [sum_range_succ]
    rw [hfun]
    convert h using 1
    rw [pow_succ]
    ring

/-- **Notebook lines 413–416, the Remark.** "Putting x = 0 in (1), we've [y]₀ − 0(…) = C, or C = f(0)."

*Faithfulness: FAITHFUL.* -/
theorem partialSum_zero (F : ℕ → ℝ → ℝ) (n : ℕ) : partialSum F n 0 = F 0 0 := by
  unfold partialSum
  rw [sum_range_succ']
  simp

/-- The finite form of the theorem, with the integral from `0` to `x`:
`y − x y₁ + … + (−1)ⁿ (xⁿ/⌊n) y_n = f(0) + (−1)ⁿ ∫₀ˣ (tⁿ/⌊n) y_{n+1}(t) dt`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the notebook's "+ C" made definite by integrating from 0, which is
what its Remark does).* -/
theorem partialSum_eq (F : ℕ → ℝ → ℝ) (hF : ∀ j x, HasDerivAt (F j) (F (j + 1) x) x) (n : ℕ) (x : ℝ) :
    partialSum F n x = F 0 0 + (-1) ^ n * ∫ t in (0 : ℝ)..x, t ^ n / n ! * F (n + 1) t := by
  have hcont : Continuous (F (n + 1)) :=
    continuous_iff_continuousAt.mpr fun y => (hF (n + 1) y).continuousAt
  have hcont2 : Continuous fun t : ℝ => (-1 : ℝ) ^ n * (t ^ n / n !) * F (n + 1) t := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => partialSum_hasDerivAt F hF n t) (hcont2.intervalIntegrable 0 x)
  rw [partialSum_zero] at h
  have h2 : (∫ t in (0 : ℝ)..x, (-1 : ℝ) ^ n * (t ^ n / n !) * F (n + 1) t)
      = (-1) ^ n * ∫ t in (0 : ℝ)..x, t ^ n / n ! * F (n + 1) t := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    ring
  rw [h2] at h
  linarith

/-- **Notebook lines 369–373 and 406–408, "An important theorem", with the Remark of lines 413–416.** "If
y = f(x), then if y_n = f⁽ⁿ⁾(x), y − x y₁ + (x²/⌊2) y₂ − (x³/⌊3) y₃ + … to ∞ = C, if
lim_{n→∞} (∫ (y_{n+1} xⁿ/⌊n) dx) = 0", and "C = f(0)".

Classical: Taylor's theorem with the remainder as an integral, for the expansion of `f(0)` about `x`.

*Faithfulness: FAITHFUL, DETAIL ADDED. "To ∞" is the limit of the sums up to `n`; the notebook's integral
is taken from `0` to `x`.* -/
theorem important_theorem (F : ℕ → ℝ → ℝ) (hF : ∀ j x, HasDerivAt (F j) (F (j + 1) x) x) (x : ℝ)
    (hlim : Filter.Tendsto (fun n : ℕ => ∫ t in (0 : ℝ)..x, t ^ n / n ! * F (n + 1) t) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n => partialSum F n x) Filter.atTop (𝓝 (F 0 0)) := by
  have h1 : (fun n => partialSum F n x)
      = fun n : ℕ => F 0 0 + (-1) ^ n * ∫ t in (0 : ℝ)..x, t ^ n / n ! * F (n + 1) t := by
    funext n
    exact partialSum_eq F hF n x
  rw [h1]
  have h2 : Filter.Tendsto
      (fun n : ℕ => (-1 : ℝ) ^ n * ∫ t in (0 : ℝ)..x, t ^ n / n ! * F (n + 1) t) Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at hlim ⊢
    simpa [norm_mul] using hlim
  simpa using h2.const_add (F 0 0)

/-- **Notebook lines 443–444.** "If u = y₁ and v = x, we get (1). Thus (1) is a special case of (2)."
With `u_j = y_{j+1}` and `v^j = x^{j+1}/⌊(j+1)`, the sum of rule (2) is `y` minus the sum of (1).

*Faithfulness: FAITHFUL.* -/
theorem special_case (F : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :
    F 0 x - ∑ j ∈ range (n + 1), (-1) ^ j * F (j + 1) x * (x ^ (j + 1) / (j + 1)!)
      = partialSum F (n + 1) x := by
  unfold partialSum
  rw [sum_range_succ' _ (n + 1)]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  have : ∑ j ∈ range (n + 1), (-1 : ℝ) ^ (j + 1) * (x ^ (j + 1) / (j + 1)!) * F (j + 1) x
      = -∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * F (j + 1) x * (x ^ (j + 1) / (j + 1)!) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [pow_succ]; ring
  rw [this]
  ring

/-! ## 2) The graph of the inverse function (lines 419–431) -/

/-- **Notebook lines 421–424.** "Let P(x₁, y₁) is a point on f(x). y₁ = f(x₁) ⇒ x₁ = g(y₁) ∴ Q(y₁, x₁) is a
point on g(x)."

*Faithfulness: FAITHFUL.* -/
theorem point_on_inverse {f g : ℝ → ℝ} (hgf : Function.LeftInverse g f) {x₁ y₁ : ℝ} (h : y₁ = f x₁) :
    x₁ = g y₁ := by
  rw [h, hgf x₁]

/-- **Notebook lines 426–427.** "Also slope of PQ = (y₁ − x₁)/(x₁ − y₁) = −1 ∴ PQ ⟂ l, where l ⇒ y = x": the
slope is `−1`, and its product with the slope `1` of the line `y = x` is `−1`.

*Faithfulness: FAITHFUL (for `x₁ ≠ y₁`; when `x₁ = y₁` the points `P`, `Q` coincide, on the line).* -/
theorem slope_PQ {x₁ y₁ : ℝ} (h : x₁ ≠ y₁) : (y₁ - x₁) / (x₁ - y₁) = -1 ∧ (y₁ - x₁) / (x₁ - y₁) * 1 = -1 := by
  have h2 : x₁ - y₁ ≠ 0 := sub_ne_zero.mpr h
  have h3 : (y₁ - x₁) / (x₁ - y₁) = -1 := by
    field_simp
    ring
  exact ⟨h3, by rw [h3]; ring⟩

/-- **Notebook lines 428–429.** "and midpoint of PQ = R((x₁+y₁)/2, (x₁+y₁)/2) lies on y = x."

*Faithfulness: FAITHFUL.* -/
theorem midpoint_PQ (x₁ y₁ : ℝ) : (x₁ + y₁) / 2 = (y₁ + x₁) / 2 := by ring

/-- The mirror image of a point in the line `y = x`. That this is the point `(y, x)` is what the two facts
above say: the segment joining the two points is perpendicular to the line, and its midpoint is on it. -/
def mirror (p : ℝ × ℝ) : ℝ × ℝ := (p.2, p.1)

/-- **Notebook lines 419 and 430–431.** "If g(x) = f⁻¹(x), then graph of g(x) is the mirror image of f(x)
about the line y = x … Since for every point P on f(x) there is one and only image of it on g(x), g(x) is the
mirror image of f(x) about line y = x. Hence proved."

Classical (standard fact).

*Faithfulness: FAITHFUL, DETAIL ADDED (the notebook shows that the image of each point of `f` is on `g`;
that every point of `g` is such an image needs `f(g(y)) = y`, which is part of "g = f⁻¹").* -/
theorem graph_inverse {f g : ℝ → ℝ} (hgf : Function.LeftInverse g f) (hfg : Function.RightInverse g f) :
    {p : ℝ × ℝ | p.2 = g p.1} = mirror '' {p : ℝ × ℝ | p.2 = f p.1} := by
  ext ⟨u, w⟩
  simp only [Set.mem_ofPred_eq, Set.mem_image, mirror, Prod.mk.injEq, Prod.exists]
  constructor
  · intro h
    exact ⟨w, u, by rw [h, hfg u], rfl, rfl⟩
  · rintro ⟨a, b, hb, rfl, rfl⟩
    rw [hb, hgf a]

end Rediscovery.V3.ImportantTheorem
