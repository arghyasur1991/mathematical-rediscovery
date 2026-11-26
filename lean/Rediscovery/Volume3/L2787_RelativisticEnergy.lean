import Mathlib

/-!
# Volume 3, lines 3116–3130: "To prove relativistic energy … is given by `E = √(m₀²c⁴ + p²c²)`"

Notebook: `diary/volume_3/advanced_mathematics.md` lines 3116–3130. Scan `diary3/page70.jpg` (left-hand page,
Friday 11 June 1999). Nothing else differs.

A textbook formula (the energy–momentum relation of special relativity, Einstein 1905; in this form Dirac and
others), verified from `E = mc²`, `p = mv` and the mass formula `m = m₀/√(1 − v²/c²)` that Volume 2 derives
(`Rediscovery/Volume2/L4605_RelativisticMass.lean`). The physics is in those three starting points; what is
proved on the page, and here, is the algebraic identity between them.

| Notebook | Meaning | Lean |
|---|---|---|
| `m₀` | rest mass | `m₀ ≥ 0` |
| `c`, `v` | speed of light, speed of the body, `\|v\| < c` | `c`, `v` |
| `m` | mass at speed `v` | `mass m₀ c v` |
| `p` | momentum `mv` | `mass m₀ c v * v` |
-/

namespace Rediscovery.V3.RelEnergy2787

open Real

/-- The mass at speed `v` (Volume 2, lines 5129–5136): `m = m₀/√(1 − v²/c²)`. -/
noncomputable def mass (m₀ c v : ℝ) : ℝ := m₀ / √(1 - v ^ 2 / c ^ 2)

theorem sq_sub_sq_pos {c v : ℝ} (hv : |v| < c) : 0 < c ^ 2 - v ^ 2 := by
  have h := abs_lt.mp hv
  nlinarith [mul_pos (sub_pos.mpr h.2) (by linarith : (0 : ℝ) < c + v)]

/-- **Notebook lines 3118–3119.** "We've `E = mc² = m₀c²/√(1 − v²/c²) = m₀c³/√(c² − v²)`."

*Faithfulness: FAITHFUL, DETAIL ADDED (`√(1 − v²/c²) = √(c² − v²)/c` needs `c > 0`).* -/
theorem lhs_form {m₀ c v : ℝ} (hc : 0 < c) (hv : |v| < c) :
    mass m₀ c v * c ^ 2 = m₀ * c ^ 3 / √(c ^ 2 - v ^ 2) := by
  have hD := sq_sub_sq_pos hv
  have h1 : 1 - v ^ 2 / c ^ 2 = (c ^ 2 - v ^ 2) / c ^ 2 := by field_simp
  have hs : √(c ^ 2 - v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  unfold mass
  rw [h1, Real.sqrt_div hD.le, Real.sqrt_sq hc.le]
  field_simp

/-- **Notebook lines 3120–3128.** "RHS `= √(m₀²c⁴ + p²c²) = √(m₀²c⁴ + (mv)²c²) = √(m₀²c⁴ + (m₀v/√(1 − v²/c²))²c²) =
√(m₀²c⁴ + m₀²v²c²c²/(c² − v²)) = m₀c²√(1 + v²/(c² − v²)) = m₀c³/√(c² − v²)`."

*Faithfulness: FAITHFUL, DETAIL ADDED. Taking `m₀c²` out of the root needs `m₀ ≥ 0`; done here by squaring the
last expression.* -/
theorem rhs_form {m₀ c v : ℝ} (hc : 0 < c) (hv : |v| < c) (hm : 0 ≤ m₀) :
    √(m₀ ^ 2 * c ^ 4 + (mass m₀ c v * v) ^ 2 * c ^ 2) = m₀ * c ^ 3 / √(c ^ 2 - v ^ 2) := by
  have hD := sq_sub_sq_pos hv
  have h1 : 1 - v ^ 2 / c ^ 2 = (c ^ 2 - v ^ 2) / c ^ 2 := by field_simp
  have hpos : 0 < (c ^ 2 - v ^ 2) / c ^ 2 := div_pos hD (by positivity)
  -- (√(1 − v²/c²))² = (c² − v²)/c², and (√(c² − v²))² = c² − v²
  have hs : (√(1 - v ^ 2 / c ^ 2)) ^ 2 = (c ^ 2 - v ^ 2) / c ^ 2 := by
    rw [Real.sq_sqrt (by rw [h1]; exact hpos.le), h1]
  have hsD : (√(c ^ 2 - v ^ 2)) ^ 2 = c ^ 2 - v ^ 2 := Real.sq_sqrt hD.le
  -- the quantity under the root is the square of m₀c³/√(c² − v²)
  have key : m₀ ^ 2 * c ^ 4 + (mass m₀ c v * v) ^ 2 * c ^ 2 = (m₀ * c ^ 3 / √(c ^ 2 - v ^ 2)) ^ 2 := by
    unfold mass
    rw [div_pow, mul_pow, div_pow, hs, hsD]
    have hc2 : c ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [key, Real.sqrt_sq]
  exact div_nonneg (mul_nonneg hm (by positivity)) (Real.sqrt_nonneg _)

/-- **Notebook lines 3116–3130.** "To prove: relativistic energy of a body of rest mass `m₀` is given by
`E = √(m₀²c⁴ + p²c²)`. Proof: … `= LHS`. Hence proved." With `E = mc²` and `p = mv`.

*Faithfulness: FAITHFUL, DETAIL ADDED (both sides are brought to `m₀c³/√(c² − v²)`, as in the notebook; the
conditions `c > 0`, `|v| < c`, `m₀ ≥ 0` are made explicit).* -/
theorem energy_momentum {m₀ c v : ℝ} (hc : 0 < c) (hv : |v| < c) (hm : 0 ≤ m₀) :
    mass m₀ c v * c ^ 2 = √(m₀ ^ 2 * c ^ 4 + (mass m₀ c v * v) ^ 2 * c ^ 2) := by
  rw [lhs_form hc hv, rhs_form hc hv hm]

end Rediscovery.V3.RelEnergy2787
