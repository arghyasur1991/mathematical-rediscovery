import Rediscovery.Volume1.Ch6_Sec10_GoldenRatio

/-!
# Volume 2, lines 1160–1293: "Logarithmic spirals (& Golden Ratio)"

Notebook: `diary/volume_2/raw_research_notebook.md` lines 1160–1293.

The passage is geometry on a figure: a golden rectangle `ABCD` from which squares are cut off in turn, the
points `E`, `P`, `Q`, `R`, `M`, … where the cuts meet the sides, and the "central point" `O` to which the
rectangles shrink. The notebook's proofs are by similar triangles. Here the figure is put in coordinates and
the statements are checked by calculation; that is not the notebook's method, and the labels say so.

**The figure in coordinates** (`R` is the golden ratio; the notebook also calls a point `R`, written `R'`
here). `D = (0, 0)`, `C = (R, 0)`, `B = (R, 1)`, `A = (0, 1)`: so `AB/AD = R`.

| Point | Coordinates | What it is |
|---|---|---|
| `E`, `F` | `(1, 1)`, `(1, 0)` | the first square `AEFD` is cut off |
| `P`, `N` | `(R, 2 − R)`, `(1, 2 − R)` | the second square `EBPN` |
| `Q` | `(2R − 2, 0)` | the third square `PCQ·`, with `CQ = PC` |
| `R'` | `(1, 2R − 3)` | the fourth square, with `FR' = FQ`; `R'` is on `EF` |
| `M` | `(6 − 3R, 2 − R)` | the fifth square; `M` is on `PN` |
| `O` | `((3R + 1)/5, (3 − R)/5)` | the central point |

| Notebook | Meaning | Lean |
|---|---|---|
| `R` (a number) | the golden ratio `(1 + √5)/2` | `GR` (Volume 1, Chapter 6) |
| the step from each rectangle to the next | turn through a right angle about `O` and shrink by `1/R` | `S` |
| `EO`, `OP`, … | lengths | `sqDist` (squared length) |
| `r`, `t` | polar coordinates | `r`, `t` |

The squares follow one another by the same step each time: the map `S` below takes `A, B, C, D` to
`B, C, F, E` and `D → E → P → Q → R' → M`. `S` is a quarter turn about `O` together with a shrinking by
`1/R = R − 1`. Everything the notebook asserts about ratios and right angles at `O` follows from that.
-/

namespace Rediscovery.V2.GoldenSpiral

open Rediscovery.V1.Ch6 Real

/-! ## The golden rectangle (lines 1161–1171) -/

/-- **Notebook lines 1170–1171.** "⇒ R = 1 + 1/R. Solving we get R = (1+√5)/2."

*Faithfulness: FAITHFUL (the positive root of `R² = R + 1`).* -/
theorem eq_one_add_inv_iff {R : ℝ} (hR : 0 < R) : R = 1 + 1 / R ↔ R = GR := by
  have hg := GR_sq
  have hgpos := GR_pos
  constructor
  · intro h
    -- R² = R + 1, so (R − G)(R + G − 1) = 0, and R + G − 1 > 0 as G > 1
    have h2 : R ^ 2 = R + 1 := by
      field_simp at h
      linarith
    have hG1 : 1 < GR := by nlinarith
    have hprod : (R - GR) * (R + GR - 1) = 0 := by linear_combination h2 - hg
    rcases mul_eq_zero.mp hprod with h0 | h0
    · linarith
    · linarith
  · rintro rfl
    have := GR_inv
    linarith

/-- **Notebook lines 1164–1171, "A property of G. Rect".** "If a square is cut from a golden rect of a side
equal to the breadth, then a new golden rect. is formed. i.e. if AB/AD = R ⇒ AD/(AB−AD) = R. Proof ⇒
AD/(AB−AD) = R ⇒ (AB−AD)/AD = 1/R ⇒ AB/AD − 1 = 1/R ⇒ AB/AD = 1 + 1/R ⇒ R = 1 + 1/R. Solving we get
R = (1+√5)/2. Hence only if R = (1+√5)/2, this is proved."

For a rectangle with sides `AB > AD > 0` in the ratio `R`: the rectangle left after cutting off a square has
the same ratio exactly when `R` is the golden ratio.

*Faithfulness: FAITHFUL. The notebook's chain of steps, each reversible.* -/
theorem golden_rectangle {AB AD R : ℝ} (hAD : 0 < AD) (hlt : AD < AB) (hR : AB / AD = R) :
    AD / (AB - AD) = R ↔ R = GR := by
  have hRpos : 0 < R := by rw [← hR]; exact div_pos (by linarith) hAD
  have hsub : 0 < AB - AD := by linarith
  rw [← eq_one_add_inv_iff hRpos]
  -- AD/(AB − AD) = R ⟺ (AB − AD)/AD = 1/R ⟺ AB/AD − 1 = 1/R
  have hAB : AB = R * AD := by
    field_simp at hR
    linarith
  subst hAB
  have hR1 : R * AD - AD = (R - 1) * AD := by ring
  rw [hR1] at hsub ⊢
  have hR1pos : 0 < R - 1 := by
    by_contra h
    have : (R - 1) * AD ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hAD.le
    linarith
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    field_simp at h ⊢
    linarith

/-- The lengths in the figure: `1/R = R − 1`, `1/R² = 2 − R`, `1/R³ = 2R − 3 = √5 − 2`. These are `EB`,
`PC` and `FQ` when `AD = 1`. -/
theorem inverse_powers : 1 / GR = GR - 1 ∧ 1 / GR ^ 2 = 2 - GR ∧ 1 / GR ^ 3 = 2 * GR - 3 ∧
    2 * GR - 3 = Real.sqrt 5 - 2 := by
  have h := GR_sq
  have hpos := GR_pos
  refine ⟨GR_inv, ?_, ?_, by rw [GR]; ring⟩
  · rw [div_eq_iff (by positivity)]
    linear_combination (GR - 1) * h
  · rw [div_eq_iff (by positivity)]
    linear_combination (-(1 - GR + 2 * GR ^ 2)) * h

/-! ## The figure and the step `S` -/

/-- Squared distance between two points of the plane. -/
def sqDist (u v : ℝ × ℝ) : ℝ := (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2

noncomputable def ptA : ℝ × ℝ := (0, 1)
noncomputable def ptB : ℝ × ℝ := (GR, 1)
noncomputable def ptC : ℝ × ℝ := (GR, 0)
noncomputable def ptD : ℝ × ℝ := (0, 0)
noncomputable def ptE : ℝ × ℝ := (1, 1)
noncomputable def ptF : ℝ × ℝ := (1, 0)
noncomputable def ptP : ℝ × ℝ := (GR, 2 - GR)
noncomputable def ptQ : ℝ × ℝ := (2 * GR - 2, 0)
/-- The notebook's point `R`, on `EF`. -/
noncomputable def ptR : ℝ × ℝ := (1, 2 * GR - 3)
/-- The notebook's point `M`, on `PN`. -/
noncomputable def ptM : ℝ × ℝ := (6 - 3 * GR, 2 - GR)
/-- The central point of the spiral. -/
noncomputable def ptO : ℝ × ℝ := ((3 * GR + 1) / 5, (3 - GR) / 5)

/-- The step from one rectangle to the next: a quarter turn with a shrinking by `1/R = R − 1`, taking
`A, B, C, D` to `B, C, F, E`. -/
noncomputable def S (u : ℝ × ℝ) : ℝ × ℝ := (GR + (u.2 - 1) * (GR - 1), 1 - u.1 * (GR - 1))

/-- `S` takes the rectangle `ABCD` to the next golden rectangle `BCFE`. -/
theorem S_rectangle : S ptA = ptB ∧ S ptB = ptC ∧ S ptC = ptF ∧ S ptD = ptE := by
  have h := GR_sq
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp only [S, ptA, ptB, ptC, ptD, ptE, ptF] <;>
    first | ring1 | linear_combination (-1 : ℝ) * h

/-- `S` takes each point of the spiral to the next: `D → E → P → Q → R → M`. -/
theorem S_points : S ptD = ptE ∧ S ptE = ptP ∧ S ptP = ptQ ∧ S ptQ = ptR ∧ S ptR = ptM := by
  have h := GR_sq
  refine ⟨S_rectangle.2.2.2, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp only [S, ptE, ptP, ptQ, ptR, ptM] <;>
    first
      | ring1
      | linear_combination (-1 : ℝ) * h
      | linear_combination (-2 : ℝ) * h
      | linear_combination (2 : ℝ) * h

/-- **The central point.** `O` is left in place by the step, so it lies in every one of the rectangles: it is
the point to which they "converge" (line 1172). -/
theorem S_O : S ptO = ptO := by
  have h := GR_sq
  ext <;> simp only [S, ptO]
  · linear_combination (-1 / 5 : ℝ) * h
  · linear_combination (-3 / 5 : ℝ) * h

/-- The step shrinks every length by `1/R`: squared lengths are multiplied by `1/R² = 2 − R`. -/
theorem S_sqDist (u v : ℝ × ℝ) : sqDist (S u) (S v) = (2 - GR) * sqDist u v := by
  have h := GR_sq
  simp only [sqDist, S]
  linear_combination (v.2 ^ 2 + v.1 ^ 2 - 2 * u.2 * v.2 + u.2 ^ 2 - 2 * u.1 * v.1 + u.1 ^ 2) * h

/-- The step turns every direction from `O` through a right angle. -/
theorem S_perp (u : ℝ × ℝ) :
    ((S u).1 - ptO.1) * (u.1 - ptO.1) + ((S u).2 - ptO.2) * (u.2 - ptO.2) = 0 := by
  have h := GR_sq
  simp only [S, ptO]
  linear_combination (2 / 5 - 3 / 5 * u.2 - 1 / 5 * u.1) * h

/-- Two steps: a half turn about `O` with a shrinking by `1/R²`. So `u`, `O` and `S (S u)` are on one line,
with `O` between. -/
theorem S_two (u : ℝ × ℝ) :
    (S (S u)).1 - ptO.1 = -(2 - GR) * (u.1 - ptO.1) ∧ (S (S u)).2 - ptO.2 = -(2 - GR) * (u.2 - ptO.2) := by
  have h := GR_sq
  constructor <;> simp only [S, ptO]
  · linear_combination (3 / 5 - u.1) * h
  · linear_combination (-1 / 5 - u.2) * h

/-! ## The three stages (lines 1261–1293, page 35) -/

/-- **Notebook lines 1263–1274 (page 35), 1st stage.** "To prove PD passes through R in EF … In Δs DFX and
ΔDCP, ∠D = ∠D (common), ∠DFX = ∠DCP = 90° ∴ ΔDFX ∼ ΔDCP ⇒ DC/DF = PC/FX = R ⇒ PC/x = R. But PC/FR = R ⇒ x =
FR. Hence PD passes through R."

The proportion, with `DC = R`, `DF = 1`, `PC = 2 − R`, `FR = 2R − 3`: the line `DP` has height `PC/R` above
`F`, and `PC/R = FR`.

*Faithfulness: FAITHFUL (the proportion of the two similar triangles, checked with the lengths of the
figure).* -/
theorem stage_1 : GR / 1 = (2 - GR) / (2 * GR - 3) ∧ ptR.1 * ptP.2 = ptR.2 * ptP.1 := by
  have h := GR_sq
  have hpos : 0 < 2 * GR - 3 := by
    have h3 := inverse_powers.2.2.1
    have : 0 < 1 / GR ^ 3 := by have := GR_pos; positivity
    linarith
  refine ⟨?_, ?_⟩
  · rw [div_one, eq_div_iff hpos.ne']
    linear_combination (2 : ℝ) * h
  · -- R is on the line through D = (0,0) and P
    simp only [ptR, ptP]
    linear_combination (-2 : ℝ) * h

/-- **Notebook line 1273 (page 35).** "Similarly we can prove that EQ passes through M": `E`, `Q`, `M` are
on one line.

*Faithfulness: STATEMENT ONLY ("similarly"; checked in coordinates).* -/
theorem stage_1_M :
    (ptQ.1 - ptE.1) * (ptM.2 - ptE.2) - (ptQ.2 - ptE.2) * (ptM.1 - ptE.1) = 0 := by
  have h := GR_sq
  simp only [ptQ, ptE, ptM]
  linear_combination (-2 : ℝ) * h

/-- **Notebook lines 1276–1279 (page 35), 2nd stage.** "To prove that EQ and PD intersects at the central
point of the spiral … Since, EQ and PD cuts the corners of all smaller rectangles, no other line can cut all
these corners. Then if O doesn't lie on EQ and PD, it cannot lie within all the smaller golden rectangles,
which is a contrary to the definition. Hence EQ and POD are straight lines and EQ and PD intersects at O."

**GAP IN THE NOTEBOOK.** The argument does not show that the point common to all the rectangles is on the two
lines; "no other line can cut all these corners" is about lines, not about the point. (It can be completed:
each line meets every rectangle, and the rectangles shrink to `O`.)

Here: `O` is the point the step leaves fixed, and `Q − O` is a negative multiple of `E − O`, `P − O` a
negative multiple of `D − O`. So `E, O, Q` are on one line with `O` between, and so are `D, O, P`.

*Faithfulness: GAP FILLED (in coordinates, from `S_two`).* -/
theorem stage_2 :
    (ptQ.1 - ptO.1 = -(2 - GR) * (ptE.1 - ptO.1) ∧ ptQ.2 - ptO.2 = -(2 - GR) * (ptE.2 - ptO.2)) ∧
    (ptP.1 - ptO.1 = -(2 - GR) * (ptD.1 - ptO.1) ∧ ptP.2 - ptO.2 = -(2 - GR) * (ptD.2 - ptO.2)) := by
  have hQ : S (S ptE) = ptQ := by rw [S_points.2.1, S_points.2.2.1]
  have hP : S (S ptD) = ptP := by rw [S_points.1, S_points.2.1]
  exact ⟨hQ ▸ S_two ptE, hP ▸ S_two ptD⟩

/-- **Notebook lines 1281–1285 (page 35), 3rd stage.** "In Δs DCP and ΔEFQ, ∠DCP = ∠EFQ = 90° (Given),
DC/EF = PC/FQ = R (Given) ∴ ΔPDC ∼ ΔEFQ (SAS)." The two ratios, with `DC = R`, `EF = 1`, `PC = 2 − R`,
`FQ = 2R − 3`.

*Faithfulness: FAITHFUL (the two ratios the notebook calls "given", checked).* -/
theorem stage_3_ratios : GR / 1 = GR ∧ (2 - GR) / (2 * GR - 3) = GR := by
  have h := stage_1.1
  rw [div_one] at h
  exact ⟨div_one _, h.symm⟩

/-- **Notebook lines 1174–1176 and 1281–1293: "∠OEA = ∠OPB = ∠OQC = ∠ORF".** "All lines joining the central
point and a point in the spiral subtends equal angles with the tangents at that point", the notebook taking
the sides `AB`, `BC`, `CD`, `EF` as the tangents at `E`, `P`, `Q`, `R`.

The angles between `EO` and `AB`, `PO` and `BC`, … are equal because the step `S` takes `E, A, O` to
`P, B, O` (and so on) and keeps angles: it multiplies every scalar product of two directions by `1/R²`, and
every length by `1/R`.

*Faithfulness: STATEMENT ONLY for the equality of these angles (the notebook's proof is by similar triangles
and alternate angles on the figure; here it is the invariance of scalar products under `S`). Whether the
sides are tangents of the spiral is a different matter: see `side_is_not_the_tangent`.* -/
theorem S_angle (u v w : ℝ × ℝ) :
    ((S u).1 - (S w).1) * ((S v).1 - (S w).1) + ((S u).2 - (S w).2) * ((S v).2 - (S w).2)
      = (2 - GR) * ((u.1 - w.1) * (v.1 - w.1) + (u.2 - w.2) * (v.2 - w.2)) := by
  have h := GR_sq
  simp only [S]
  linear_combination ((u.1 - w.1) * (v.1 - w.1) + (u.2 - w.2) * (v.2 - w.2)) * h

/-! ## Ratios at the central point (lines 1180–1203) -/

/-- **Notebook lines 1180–1181.** "Now ∠EPQ = 90° (∵ ∠EPQ = 180° − (∠EPB + ∠BPQ) = 180° − (45° + 45°) = 90°)":
`EP` and `PQ` are diagonals of two of the squares, so each makes 45° with the side `BC`. In coordinates the
directions `PE` and `PQ` are perpendicular.

*Faithfulness: STATEMENT ONLY (checked in coordinates).* -/
theorem angle_EPQ : (ptE.1 - ptP.1) * (ptQ.1 - ptP.1) + (ptE.2 - ptP.2) * (ptQ.2 - ptP.2) = 0 := by
  simp only [ptE, ptP, ptQ]
  ring

/-- **Notebook lines 1180–1189: "∴ ∠POQ = 180° − ∠POM = 90°".** The lines `EQ` and `PD` meet at right angles
at `O`: the directions `OE` and `OP` are perpendicular.

*Faithfulness: STATEMENT ONLY (the notebook: similar triangles `ENM`, `POM`; here: the step is a quarter
turn about `O`).* -/
theorem right_angle_at_O :
    (ptP.1 - ptO.1) * (ptE.1 - ptO.1) + (ptP.2 - ptO.2) * (ptE.2 - ptO.2) = 0 := by
  have h := S_perp ptE
  rwa [S_points.2.1] at h

/-- **Notebook lines 1193–1194.** "Now ΔEPQ ∼ ΔEOP ∼ ΔPOQ ∴ EO/OP = OP/OQ = EP/PQ = √2 BP/(√2 PC) = BP/PC = R":
each step shrinks the distance from `O` by `R`. In squared lengths: `EO² = R² · OP²` and `OP² = R² · OQ²`.

*Faithfulness: STATEMENT ONLY (the notebook: similar triangles; here: `S` shrinks lengths by `1/R` and keeps
`O` fixed).* -/
theorem ratio_R :
    sqDist ptE ptO = GR ^ 2 * sqDist ptP ptO ∧ sqDist ptP ptO = GR ^ 2 * sqDist ptQ ptO := by
  have h := GR_sq
  have hinv : GR ^ 2 * (2 - GR) = 1 := by linear_combination (1 - GR) * h
  have key : ∀ u : ℝ × ℝ, sqDist u ptO = GR ^ 2 * sqDist (S u) ptO := by
    intro u
    have h1 := S_sqDist u ptO
    rw [S_O] at h1
    rw [h1, ← mul_assoc, hinv, one_mul]
  have h1 := key ptE
  have h2 := key ptP
  rw [S_points.2.1] at h1
  rw [S_points.2.2.1] at h2
  exact ⟨h1, h2⟩

/-- **Notebook lines 1194–1195: "BP/PC = R".** With `BP = R − 1` and `PC = 2 − R`. -/
theorem BP_over_PC : (GR - 1) / (2 - GR) = GR := by
  have h := GR_sq
  have hpos : 0 < 2 - GR := by
    have h2 := inverse_powers.2.1
    have : 0 < 1 / GR ^ 2 := by have := GR_pos; positivity
    linarith
  rw [div_eq_iff hpos.ne']
  linear_combination h

/-- **Notebook lines 1195–1203.** "∴ EO/OQ = R². Similarly EO/OM = R² · R² = R⁴. ∴ On a logarithmic spiral, the
line passing through the central point and joining any two point on the spiral, is divided by the central
point in the ratio R^{4n}, where R is the golden ratio and n is the turn difference."

Four steps bring a point back to the same ray from `O`, `R⁴` times nearer: `M − O = (E − O)/R⁴`, where
`1/R⁴ = (2 − R)²`. (For `n` whole turns the factor is `R^{4n}`, by repeating this.)

*Faithfulness: STATEMENT ONLY (checked in coordinates for one turn).* -/
theorem one_turn :
    ptM.1 - ptO.1 = (2 - GR) ^ 2 * (ptE.1 - ptO.1) ∧ ptM.2 - ptO.2 = (2 - GR) ^ 2 * (ptE.2 - ptO.2) ∧
      GR ^ 4 * (2 - GR) ^ 2 = 1 := by
  have h := GR_sq
  have hM : S (S (S (S ptE))) = ptM := by
    rw [S_points.2.1, S_points.2.2.1, S_points.2.2.2.1, S_points.2.2.2.2]
  have h1 := S_two (S (S ptE))
  have h2 := S_two ptE
  rw [hM] at h1
  have hinv : GR ^ 2 * (2 - GR) = 1 := by linear_combination (1 - GR) * h
  refine ⟨?_, ?_, ?_⟩
  · rw [h1.1, h2.1]
    ring
  · rw [h1.2, h2.2]
    ring
  · calc GR ^ 4 * (2 - GR) ^ 2 = (GR ^ 2 * (2 - GR)) ^ 2 := by ring
      _ = 1 := by rw [hinv, one_pow]

/-! ## The logarithm (lines 1208–1244) -/

/-- **Notebook lines 1208–1212.** "Conversely if A and P are two points on the spiral, then
AO/OP = K = R^{4n} ⇒ n = (1/4) log_R K = (1/(4 log_e R)) log_e K. But 1/(4 log_e R) is a constant, say a.
∴ n = a log_e K ⇒ n ∝ log_e K."

*Faithfulness: FAITHFUL.* -/
theorem turns_eq_log {K n : ℝ} (hK : K = GR ^ (4 * n)) : n = 1 / (4 * Real.log GR) * Real.log K := by
  have hpos := GR_pos
  have hlog : Real.log GR ≠ 0 := by
    have h1 : 1 < GR := by nlinarith [GR_sq]
    exact (Real.log_pos h1).ne'
  rw [hK, Real.log_rpow hpos]
  field_simp

/-- **Notebook lines 1234–1236, "The actual formula is t + 2πn = k log r, n ∈ Z".** "because a spiral has
different r for same t when the no. of complete turns are different": for `r > 0` and `k ≠ 0` the formula
says `r = e^{(t + 2πn)/k}`.

*Faithfulness: FAITHFUL (a rewriting; and lines 1239–1241, "Now t = k log r ⇒ e^{t/k} = r").* -/
theorem log_form_iff {r k t : ℝ} (hr : 0 < r) (hk : k ≠ 0) (n : ℤ) :
    t + 2 * π * n = k * Real.log r ↔ r = Real.exp ((t + 2 * π * n) / k) := by
  constructor
  · intro h
    rw [h, mul_div_cancel_left₀ _ hk, Real.exp_log hr]
  · intro h
    rw [h, Real.log_exp]
    field_simp

/-- **Notebook lines 1237–1239.** "dr/(r dt) = 1/k (from t = k log r ⇒ dt/dr = k/r ⇒ dr/dt = r/k)": for
`r = e^{t/k}`, `dr/dt = r/k`.

*Faithfulness: FAITHFUL (the same derivative, taken of `r` as a function of `t`; the notebook differentiates
`t` as a function of `r` and inverts).* -/
theorem dr_dt (k t : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (t / k)) (Real.exp (t / k) / k) t := by
  have h := ((hasDerivAt_id t).div_const k).exp
  simpa [div_eq_mul_inv] using h

/-- **Notebook lines 1242–1244: "Then r = e^{kt} where k = cot α … the formula is r = l e^{kt}".** For the
curve with polar equation `r = l e^{kt}`, at the point with angle `t` the velocity has component `k r` along
the line from the centre and `r` across it. So the angle `α` between that line and the tangent has
`cot α = k`, the same at every point.

*Faithfulness: STATEMENT ONLY (the notebook states `k = cot α`; this is the calculation behind it).* -/
theorem velocity_components (l k t : ℝ) :
    HasDerivAt (fun t : ℝ => l * Real.exp (k * t) * Real.cos t)
      (k * (l * Real.exp (k * t)) * Real.cos t - l * Real.exp (k * t) * Real.sin t) t ∧
    HasDerivAt (fun t : ℝ => l * Real.exp (k * t) * Real.sin t)
      (k * (l * Real.exp (k * t)) * Real.sin t + l * Real.exp (k * t) * Real.cos t) t := by
  have hr : HasDerivAt (fun t : ℝ => l * Real.exp (k * t)) (k * (l * Real.exp (k * t))) t := by
    have h := (((hasDerivAt_id' t).const_mul k).exp).const_mul l
    convert h using 1
    ring
  constructor
  · have h := hr.mul (Real.hasDerivAt_cos t)
    convert h using 1
    ring
  · have h := hr.mul (Real.hasDerivAt_sin t)
    convert h using 1

/-! ## The angle (lines 1245–1257, pages 34–35) -/

/-- **Notebook lines 1246–1255.** "Now ∠AEO = 90° + ∠FEQ = 90° + tan⁻¹(FQ/EF) … ⇒ k = (R−1)/R² = √5 − 2.
∴ Angle subtended = 90° + tan⁻¹(√5 − 2) = 90° + 13°17′ = 103°17′." The tangent of the angle `FEQ`:
`FQ/EF = (2R − 3)/1 = (R − 1)/R² = √5 − 2`.

(`tan⁻¹(√5 − 2)` is 13.2825°, that is 13°17′ to the minute: computed outside Lean.)

*Faithfulness: FAITHFUL for the value of `FQ/EF`.* -/
theorem tan_FEQ : (ptQ.1 - ptF.1) / (ptE.2 - ptF.2) = (GR - 1) / GR ^ 2 ∧
    (GR - 1) / GR ^ 2 = Real.sqrt 5 - 2 := by
  have h := GR_sq
  have hpos := GR_pos
  have e : (GR - 1) / GR ^ 2 = 2 * GR - 3 := by
    rw [div_eq_iff (by positivity)]
    linear_combination (1 - 2 * GR) * h
  refine ⟨?_, by rw [e]; exact inverse_powers.2.2.2⟩
  simp only [ptQ, ptF, ptE]
  rw [e]
  ring

/-- **What the growth of a logarithmic spiral through `E, P, Q, …` must be.** The points are a quarter turn
apart and `R` times nearer the centre each time (`ratio_R`). For `r = l e^{kt}` that means
`e^{k π/2} = R`, so `k = 2 log R / π` (about 0.3063).

Not in the notebook. -/
theorem growth_of_the_spiral (k : ℝ) : Real.exp (k * (π / 2)) = GR ↔ k = 2 * Real.log GR / π := by
  have hpos := GR_pos
  have hpi := Real.pi_pos
  constructor
  · intro h
    have h1 := congrArg Real.log h
    rw [Real.log_exp] at h1
    field_simp
    linarith
  · rintro rfl
    rw [show 2 * Real.log GR / π * (π / 2) = Real.log GR by field_simp, Real.exp_log hpos]

/-- **The sides of the rectangles are not tangents of that logarithmic spiral: lines 1255–1257 corrected.**

The notebook takes the side `AB` as the tangent at `E` and gets the angle between `EO` and the tangent as
`90° + tan⁻¹(√5 − 2) = 103°17′`; with its own formula `r = l e^{kt}`, `k = cot α` (lines 1243–1244), that is
`k = √5 − 2` (about 0.2361) in size. But a spiral `r = l e^{kt}` with that `k` grows by `e^{(√5−2)π/2}`, about
1.449, in a quarter turn, which is less than `R` (1.618): it cannot pass through `E`, `P`, `Q`, … The
logarithmic spiral through those points has `k = 2 log R / π` (`growth_of_the_spiral`), which gives the angle
`90° + tan⁻¹(2 log R/π)`, about `107°2′` (computed outside Lean).

What the notebook computed correctly is the angle between `EO` and the side `AB`, which is the same at `E`,
`P`, `Q`, `R` (`S_angle`). The side is the tangent of the curve made of quarter circles drawn in the squares,
which is close to the logarithmic spiral but is not one.

*Faithfulness: CORRECTED.* -/
theorem side_is_not_the_tangent : Real.exp ((Real.sqrt 5 - 2) * (π / 2)) < GR := by
  -- √5 < 2.2361 and π < 3.1416, so the exponent is below 0.371
  have h5 : Real.sqrt 5 < 2.2361 := by
    rw [show (2.2361 : ℝ) = Real.sqrt (2.2361 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h5' : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [show (2.236 : ℝ) = Real.sqrt (2.236 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  have hx0 : 0 < (Real.sqrt 5 - 2) * (π / 2) := by
    have : 0 < Real.sqrt 5 - 2 := by linarith
    positivity
  have hx1 : (Real.sqrt 5 - 2) * (π / 2) < 0.371 := by nlinarith
  -- e^x < 1/(1 − x) for 0 < x < 1
  have hexp := Real.exp_bound_div_one_sub_of_interval' hx0 (by linarith)
  have hbound : 1 / (1 - (Real.sqrt 5 - 2) * (π / 2)) < 1.618 := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hG : (1.618 : ℝ) ≤ GR := by
    rw [GR]
    linarith
  linarith

end Rediscovery.V2.GoldenSpiral
