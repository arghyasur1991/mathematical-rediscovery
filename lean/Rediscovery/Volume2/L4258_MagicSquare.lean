import Mathlib

/-!
# Volume 2, lines 4766–5046: "Filling a square matrix"; magic squares of prime size

Notebook: `diary/volume_2/raw_research_notebook.md`. The pages are written **backwards** in this part of the
notebook, so the order of reading is the reverse of the order of the transcript.

| Notebook order | Transcript lines | Photograph (L/R = left/right page) |
|---|---|---|
| "General term of a magic square of size 2n−1"; coordinates | 5029–5046 | `page121.jpg` L |
| "Filling a square matrix": patterns, their number | 5023–5027 | `page120.jpg` R |
| The ordinary step; the "sequence-breaker" | 5003–5019 | `page120.jpg` L |
| The breaker step; "Formula for predicting position of a no." (i)–(iv) | 4988–5001 | `page119.jpg` R |
| "To find c₂" (v), (vi); `b₁x − a₁y` | 4963–4984 | `page119.jpg` L |
| The inverse formulas (vii)–(ix); when the formula fails | 4942–4961 | `page118.jpg` R |
| Notes 1, 2; "sum … is always a multiple of P", Case I | 4922–4938 | `page118.jpg` L |
| Case I finished; Case II, left diagonal | 4903–4920 | `page117.jpg` R |
| Right diagonal; polynomial relations | 4880–4899 | `page117.jpg` L |
| `Σxᵃ`; "Sum of rows, columns and diagonals : Magic Square", rows | 4863–4878 | `page116.jpg` R |
| Rows finished; `b₁ = b₂` | 4846–4861 | `page116.jpg` L |
| Columns; diagonals | 4828–4844 | `page115.jpg` R |
| Conditions 1)–4); the algorithm; notes | 4804–4826 | `page115.jpg` L |
| `P = 3`: the diagonals | 4786–4802 | `page114.jpg` R (read) |
| `P = 3` finished | 4766–4784 | `page114.jpg` L (read) |

The pages confirm them, with small differences and one real one: the "General term" of lines 5029–5037 reads
differently on the page (see `general_term`, `general_term_count`).

The construction. A `P × P` square, `P` an odd prime, is filled with `1, 2, …, P²`. The number 1 goes in
the box `(x₀, y₀)` (`x` the column, `y` the row). Each next number goes `(a₁, b₁)` boxes further, columns
and rows counted modulo `P`; after a multiple of `P` that box is already taken (the "sequence-breaker"),
and the next number goes `(a₂, b₂)` boxes further instead. The notebook finds where a given number lands,
which number is in a given box, and conditions on `a₁, b₁, a₂, b₂` for the rows, columns and diagonals to
have equal sums. This is the classical **uniform step method** for magic squares of odd order
(De la Loubère 1693 is the case `(a₁, b₁) = (1, −1)`, `(a₂, b₂) = (0, 1)`; the general method and its
conditions: De la Hire 1705; D. N. Lehmer 1929).

Notebook notation, and how it is modelled:

| Notebook | Meaning | Lean |
|---|---|---|
| `S(x, y) = c` | the box in column `x`, row `y` holds `c` | `S.cell x y = c`, with `x y : ZMod P` (the notebook's `1, …, P`, where `P` is `0`) |
| `x₀, y₀, a₁, b₁, a₂, b₂` | first box, ordinary step, breaker step | fields of `Filling P` |
| `ᶜ⁻¹Q_P`, `ᶜ⁻¹R_P` | quotient and remainder of `c − 1` by `P` | `(c - 1) / P`, `(c - 1) % P` |
| `[…] R_P` | "remainder" of a fraction modulo `P` | an element of `ZMod P`; its value in `0, …, P−1` is `.val` |
| `Q_R`, `R_R` | the quotient and remainder belonging to a box | `S.Qof x y`, `S.Rof x y` |
| `ΣC_r` | the sum of the numbers in a row, column or diagonal | `∑ t, S.cell …` |
-/

namespace Rediscovery.V2.MagicSquare

open Finset

/-- **Notebook lines 5003–5019 and 4988–4989.** The data of a filling "in a pattern": the box of 1, the
ordinary step and the breaker step, all taken modulo `P`. -/
structure Filling (P : ℕ) where
  /-- column of the number 1 -/
  x₀ : ZMod P
  /-- row of the number 1 -/
  y₀ : ZMod P
  /-- ordinary step, columns -/
  a₁ : ZMod P
  /-- ordinary step, rows -/
  b₁ : ZMod P
  /-- breaker step, columns -/
  a₂ : ZMod P
  /-- breaker step, rows -/
  b₂ : ZMod P

namespace Filling

variable {P : ℕ} [Fact P.Prime] (S : Filling P)

/-- **Notebook lines 4958–4960.** `b₁a₂ − a₁b₂`. "The formula fails when b₁a₂ − a₁b₂ = 0, or a₁/a₂ = b₁/b₂
… Also if P = F(b₁a₂ − a₁b₂), the formula fails." -/
def det : ZMod P := S.b₁ * S.a₂ - S.a₁ * S.b₂

/-- **Notebook lines 4968–4969, (v) and (vi).** "x = [x₀ + (a₂−a₁)·ᶜ⁻¹Q_P + a₁·ᶜ⁻¹R_P] R_P,
y = [y₀ + (b₂−b₁)·ᶜ⁻¹Q_P + b₁·ᶜ⁻¹R_P] R_P": the box reached with quotient `Q` and remainder `R`. -/
def pos (Q R : ZMod P) : ZMod P × ZMod P :=
  (S.x₀ + (S.a₂ - S.a₁) * Q + S.a₁ * R, S.y₀ + (S.b₂ - S.b₁) * Q + S.b₁ * R)

/-- The box in which the number `c` is put. -/
def place (c : ℕ) : ZMod P × ZMod P :=
  S.pos (((c - 1) / P : ℕ) : ZMod P) (((c - 1) % P : ℕ) : ZMod P)

/-- **Notebook lines 4946–4951, (vii).** "ᶜ⁻¹Q_P = [(b₁(x−x₀) − a₁(y−y₀)) / (b₁a₂ − a₁b₂)] R_P." -/
def Qof (x y : ZMod P) : ZMod P := (S.b₁ * (x - S.x₀) - S.a₁ * (y - S.y₀)) / S.det

/-- **Notebook line 4954, (viii).** "ᶜ⁻¹R_P = [((x−x₀)(b₁−b₂) + (y−y₀)(a₂−a₁)) / (b₁a₂ − a₁b₂)] R_P." -/
def Rof (x y : ZMod P) : ZMod P :=
  ((x - S.x₀) * (S.b₁ - S.b₂) + (y - S.y₀) * (S.a₂ - S.a₁)) / S.det

/-- **Notebook line 4957, (ix).** "c = P·ᶜ⁻¹Q_P + ᶜ⁻¹R_P + 1": the number in the box `(x, y)`. -/
def cell (x y : ZMod P) : ℕ := P * (S.Qof x y).val + (S.Rof x y).val + 1

/-! ## Where a number goes (lines 4988–5019, 4963–4984) -/

/-- **Notebook line 5004.** "Let 1 be put anywhere in the matrix … S(x₀, y₀) = 1." -/
theorem place_one : S.place 1 = (S.x₀, S.y₀) := by
  simp [place, pos]

/-- **Notebook lines 4995–5001, (i)–(iv), with line 4966.** "Out of C−1 fillings, we'll have … c₁ for which
the normal sequence is maintained and c₂ no. of times for which the breaker step is done. Thus
c₁ + c₂ = c − 1 … x = [x₀ + c₂(a₂−a₁) + a₁(c−1)] R_P (iii). Similarly, y = [y₀ + c₂(b₂−b₁) + b₁(c−1)] R_P
(iv)", with "c₂ = ᶜ⁻¹Q_P".

*Faithfulness: FAITHFUL. Formulas (iii), (iv); they agree with (v), (vi) because `c − 1` and its remainder
are the same modulo `P`.* -/
theorem place_eq (c : ℕ) : S.place c =
    (S.x₀ + (S.a₂ - S.a₁) * (((c - 1) / P : ℕ) : ZMod P) + S.a₁ * ((c - 1 : ℕ) : ZMod P),
     S.y₀ + (S.b₂ - S.b₁) * (((c - 1) / P : ℕ) : ZMod P) + S.b₁ * ((c - 1 : ℕ) : ZMod P)) := by
  simp only [place, pos, ZMod.natCast_mod]

/-- **Notebook lines 5005–5012.** "Since 2 can also be filled in random, let S(x₀+a₁, y₀+b₁) = 2 … In the
similar way, S(x₀+2a₁, y₀+2b₁) = 3 …": after a number that is not a multiple of `P`, the next number goes
one ordinary step further.

*Faithfulness: FAITHFUL. This is the rule of the filling, recovered from formulas (iii), (iv).* -/
theorem place_step (k : ℕ) (h : ¬ P ∣ k + 1) :
    S.place (k + 2) = S.place (k + 1) + (S.a₁, S.b₁) := by
  rw [place_eq, place_eq, Prod.mk_add_mk, Prod.mk.injEq]
  simp only [show k + 2 - 1 = k + 1 from rfl, Nat.add_sub_cancel, Nat.succ_div, h, ite_false, add_zero]
  constructor <;> (push_cast; ring)

/-- **Notebook lines 5014–5019 and 4988–4989.** "When n−1 = P … n = P+1 will fall upon 1, which we can't
let happen. This sort of situation when a multiple of P is encountered is called sequence-breaker. To deal
with this breaker, we need to modify the position of 'P+1' further and change it [to]
S(x₀+a₂, y₀+b₂) where S(x, y) = P": after a multiple of `P`, the next number goes one breaker step
further.

*Faithfulness: FAITHFUL. As above.* -/
theorem place_breaker (k : ℕ) (h : P ∣ k + 1) :
    S.place (k + 2) = S.place (k + 1) + (S.a₂, S.b₂) := by
  rw [place_eq, place_eq, Prod.mk_add_mk, Prod.mk.injEq]
  simp only [show k + 2 - 1 = k + 1 from rfl, Nat.add_sub_cancel, Nat.succ_div, h, ite_true]
  constructor <;> (push_cast; ring)

/-- **Notebook lines 4971–4984 and 4942–4945.** "For c ≤ P, obviously … b₁x − a₁y = b₁x₀ − a₁y₀ =
independent of C = Constant. But when c = P+1 … b₁x − a₁y = b₁x₀ − a₁y₀ + b₁a₂ − a₁b₂. Thus, for each
successive increase in ᶜ⁻¹Q_P, the value of b₁x − a₁y increases by b₁a₂ − a₁b₂:
b₁x − a₁y = b₁x₀ − a₁y₀ + ᶜ⁻¹Q_P (b₁a₂ − a₁b₂)."

*Faithfulness: FAITHFUL.* -/
theorem invariant (Q R : ZMod P) :
    S.b₁ * (S.pos Q R).1 - S.a₁ * (S.pos Q R).2 = S.b₁ * S.x₀ - S.a₁ * S.y₀ + Q * S.det := by
  simp only [pos, det]
  ring

/-! ## Which number is in a box (lines 4942–4961) -/

/-- **Notebook lines 4945–4951, (vii).** Solving the last equation for the quotient.

*Faithfulness: FAITHFUL. Needs `P ≠ F(b₁a₂ − a₁b₂)`, as the notebook says at line 4960.* -/
theorem Qof_pos (hdet : S.det ≠ 0) (Q R : ZMod P) : S.Qof (S.pos Q R).1 (S.pos Q R).2 = Q := by
  rw [Qof, div_eq_iff hdet]
  simp only [pos, det]
  ring

/-- **Notebook lines 4953–4954, (viii).** "Putting the value of ᶜ⁻¹Q_P in (v) or (vi) and simplifying for
the value of ᶜ⁻¹R_P we'll end up finding that ᶜ⁻¹R_P = […] R_P."

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook leaves out the simplification; it is checked here.* -/
theorem Rof_pos (hdet : S.det ≠ 0) (Q R : ZMod P) : S.Rof (S.pos Q R).1 (S.pos Q R).2 = R := by
  rw [Rof, div_eq_iff hdet]
  simp only [pos, det]
  ring

/-- The two formulas are inverse to (v), (vi) the other way round as well: every box is reached. -/
theorem pos_Qof_Rof (hdet : S.det ≠ 0) (x y : ZMod P) : S.pos (S.Qof x y) (S.Rof x y) = (x, y) := by
  have hdet' : S.b₁ * S.a₂ - S.a₁ * S.b₂ ≠ 0 := hdet
  have hQ : S.Qof x y * (S.b₁ * S.a₂ - S.a₁ * S.b₂)
      = S.b₁ * (x - S.x₀) - S.a₁ * (y - S.y₀) := div_mul_cancel₀ _ hdet
  have hR : S.Rof x y * (S.b₁ * S.a₂ - S.a₁ * S.b₂)
      = (x - S.x₀) * (S.b₁ - S.b₂) + (y - S.y₀) * (S.a₂ - S.a₁) := div_mul_cancel₀ _ hdet
  simp only [pos, Prod.mk.injEq]
  constructor
  · apply mul_right_cancel₀ hdet'
    linear_combination (S.a₂ - S.a₁) * hQ + S.a₁ * hR
  · apply mul_right_cancel₀ hdet'
    linear_combination (S.b₂ - S.b₁) * hQ + S.b₁ * hR

theorem cell_pos (x y : ZMod P) : 1 ≤ S.cell x y := by
  unfold cell
  omega

theorem cell_le (x y : ZMod P) : S.cell x y ≤ P ^ 2 := by
  have hP := (Fact.out : P.Prime).one_le
  have hq := ZMod.val_lt (S.Qof x y)
  have hr := ZMod.val_lt (S.Rof x y)
  have h1 : P * (S.Qof x y).val ≤ P * (P - 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : P * (P - 1) + P = P ^ 2 := by
    rw [sq, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hP]
  unfold cell
  omega

/-- **Notebook lines 4956–4957, (ix).** "If x and y are given, we'll find ᶜ⁻¹Q_P and ᶜ⁻¹R_P from (vii) and
(viii) and find c as c = P·ᶜ⁻¹Q_P + ᶜ⁻¹R_P + 1": the box where `c` is put holds `c`.

*Faithfulness: FAITHFUL, DETAIL ADDED. "Since 0 ≤ ᶜ⁻¹Q_P < P" (line 4947) is what lets the quotient be
read off from its remainder modulo `P`.* -/
theorem cell_place (hdet : S.det ≠ 0) {c : ℕ} (h1 : 1 ≤ c) (hc : c ≤ P ^ 2) :
    S.cell (S.place c).1 (S.place c).2 = c := by
  have hP := (Fact.out : P.Prime).pos
  have hq : (c - 1) / P < P := by
    rw [Nat.div_lt_iff_lt_mul hP]
    rw [sq] at hc
    omega
  have hr : (c - 1) % P < P := Nat.mod_lt _ hP
  unfold cell place
  rw [Qof_pos S hdet, Rof_pos S hdet, ZMod.val_natCast_of_lt hq, ZMod.val_natCast_of_lt hr,
    Nat.div_add_mod]
  omega

/-- The number in the box `(x, y)` is put in the box `(x, y)`. -/
theorem place_cell (hdet : S.det ≠ 0) (x y : ZMod P) : S.place (S.cell x y) = (x, y) := by
  have hP := (Fact.out : P.Prime).pos
  have hr := ZMod.val_lt (S.Rof x y)
  have h1 : S.cell x y - 1 = P * (S.Qof x y).val + (S.Rof x y).val := by
    unfold cell
    omega
  unfold place
  rw [h1, Nat.mul_add_div hP, Nat.div_eq_of_lt hr, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hr,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, pos_Qof_Rof S hdet]

/-- **Notebook line 4989.** "In this way, overlapping is avoided and the whole square is filled": each box
gets exactly one of the numbers `1, …, P²`.

The notebook asks for `a₂/a₁ ≠ b₂/b₁` (line 4988) and adds "also if P = F(b₁a₂ − a₁b₂), the formula fails"
(line 4960); the second is the condition needed.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook asserts it; it follows from its formulas (v)–(ix)
being inverse to each other.* -/
theorem filled (hdet : S.det ≠ 0) (x y : ZMod P) :
    ∃! c, (1 ≤ c ∧ c ≤ P ^ 2) ∧ S.place c = (x, y) := by
  refine ⟨S.cell x y, ⟨⟨S.cell_pos x y, S.cell_le x y⟩, S.place_cell hdet x y⟩, ?_⟩
  rintro c ⟨⟨h1, hc⟩, hpl⟩
  have h := S.cell_place hdet h1 hc
  rw [hpl] at h
  exact h.symm

/-- **Notebook lines 5029–5037 as the page has them.** "General term of a magic (partial or full) square of
size 2n−1. a(x,y) = Σ_{c=1}^{(2n−1)²} 1 − f, where, f = ((x_c == x) && (y_c == y))_f; x₀, y₀ − choice; x_c =
φ(x_{c−1}) + f·(x_{c−1} − φ(x_{c−1})), y_c = g(y_{c−1}) + f·(y_{c−1} − g(y_{c−1}))", with `φ`, `g` the rule
for the next box.

A reading: `f` is 1 when the walk is at the box `(x, y)` and 0 otherwise. While `f = 0` the walk moves on
(`x_c = φ(x_{c−1})`); once `f = 1` it stays (`x_c = x_{c−1}`). So if the walk first stands on the box at
step `k`, `f` is 0 for `c < k` and 1 from `k` on, and the sum of `1 − f` over `c = 1, …, N` counts the
steps before `k`. That count is `k − 1`, which is what is checked here. It gives the number written in
the box, up to where the count starts (the page does not fix that).

*Faithfulness: STATEMENT ONLY, for the reading given. The rules `φ` and `g` of the page (a step of `± n`,
a different step of `± m` at every multiple of `2n − 1`, wrapping at the edges) are not modelled.* -/
theorem general_term_count (N k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ N + 1) :
    ∑ c ∈ Icc 1 N, (if k ≤ c then (0 : ℕ) else 1) = k - 1 := by
  have h : (Icc 1 N).filter (fun c => ¬ k ≤ c) = Icc 1 (k - 1) := by
    ext c
    simp only [mem_filter, mem_Icc]
    omega
  have e : ∑ c ∈ Icc 1 N, (if k ≤ c then (0 : ℕ) else 1) = ∑ c ∈ Icc 1 N, (if ¬ k ≤ c then 1 else 0) := by
    refine sum_congr rfl fun c _ => ?_
    by_cases hc : k ≤ c <;> simp [hc]
  rw [e, ← card_filter, h, Nat.card_Icc]
  omega

/-! ## Sums over the residues modulo `P` -/

/-- A sum over all residues modulo `P` is a sum over `0, 1, …, P − 1`. -/
theorem sum_zmod_eq_sum_range {M : Type*} [AddCommMonoid M] (g : ZMod P → M) :
    ∑ t : ZMod P, g t = ∑ k ∈ range P, g (k : ZMod P) := by
  refine sum_bij' (fun t _ => t.val) (fun k _ => (k : ZMod P)) ?_ ?_ ?_ ?_ ?_
  · intro t _
    exact mem_range.mpr (ZMod.val_lt t)
  · intro k _
    exact mem_univ _
  · intro t _
    exact ZMod.natCast_zmod_val t
  · intro k hk
    exact ZMod.val_natCast_of_lt (mem_range.mp hk)
  · intro t _
    rw [ZMod.natCast_zmod_val]

/-- **Notebook line 4848.** "0 + 1 + … + P−1 = P(P−1)/2." -/
theorem sum_val : (∑ t : ZMod P, t.val) * 2 = P * (P - 1) := by
  rw [sum_zmod_eq_sum_range, ← sum_range_id_mul_two]
  congr 1
  exact sum_congr rfl fun k hk => ZMod.val_natCast_of_lt (mem_range.mp hk)

/-- **Notebook lines 4878 and 4846–4848.** "R_R is of the form (x k₁ + k₂) R_P. If R_R is same for x₁ and
x₂, P = F(k₁(x₁ − x₂)) = F(x₁ − x₂) if k₁ ≠ 0. Both x₁, x₂ ≤ P, only possibility is x₁ = x₂. Again since
0 ≤ R_R ≤ P−1, … R_R varies from 0 to P−1 and attains all of them. ∴ ΣR_R = 0 + 1 + … + P−1."

*Faithfulness: FAITHFUL. The notebook's argument: different `x` give different values, so all values are
taken.* -/
theorem sum_val_affine {k : ZMod P} (hk : k ≠ 0) (l : ZMod P) :
    ∑ t : ZMod P, (k * t + l).val = ∑ t : ZMod P, t.val := by
  have hbij : Function.Bijective (fun t : ZMod P => k * t + l) := by
    apply Function.Injective.bijective_of_finite
    intro t t' h
    exact mul_left_cancel₀ hk (add_right_cancel h)
  exact hbij.sum_comp (fun t => t.val)

/-- **Notebook lines 4877, 4935–4937, 4917–4919, 4884–4886.** Along a row, a column or a diagonal the
quotient and the remainder of the box are of the form `k₁·t + k₂` ("separating constant and variable
part"). Here for any line `t ↦ (u₁t + v₁, u₂t + v₂)`. -/
theorem Qof_line (u₁ v₁ u₂ v₂ t : ZMod P) :
    S.Qof (u₁ * t + v₁) (u₂ * t + v₂) = (S.b₁ * u₁ - S.a₁ * u₂) / S.det * t + S.Qof v₁ v₂ := by
  simp only [Qof]
  ring

theorem Rof_line (u₁ v₁ u₂ v₂ t : ZMod P) :
    S.Rof (u₁ * t + v₁) (u₂ * t + v₂)
      = (u₁ * (S.b₁ - S.b₂) + u₂ * (S.a₂ - S.a₁)) / S.det * t + S.Rof v₁ v₂ := by
  simp only [Rof]
  ring

/-! ## "Sum of rows, columns and diagonals : Magic Square" (lines 4874–4878, 4846–4861, 4828–4844, 4804–4826) -/

/-- **Notebook lines 4854–4856.** "∴ ΣC_r = PΣQ_R + ΣR_R + P = P(P(P−1)/2 + (P−1)/2 + 1) = P(P²+1)/2." -/
theorem magic_arith {P V : ℕ} (hP : 1 ≤ P) (hV : V * 2 = P * (P - 1)) :
    2 * (P * V + V + P) = P * (P ^ 2 + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, P = n + 1 := ⟨P - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hV
  nlinarith [hV, congrArg (fun z => z * (n + 2)) hV]

/-- **Notebook lines 4874–4878, 4846–4856 (rows), 4315–4319 (columns), 4321–4330 and 4311–4313
(diagonals).** If, along a line of boxes, neither the quotient nor the remainder is constant, the `P`
numbers on the line add up to `P(P²+1)/2`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's argument for rows ("ΣR_R = P(P−1)/2 if b₁ ≠ b₂ … in
the same way … if b₁ ≠ 0, Q_R varies from 0 to P−1"), done once for every line; the notebook repeats it
for columns and diagonals with "we can similarly prove".* -/
theorem line_sum (hdet : S.det ≠ 0) (u₁ v₁ u₂ v₂ : ZMod P)
    (hQ : S.b₁ * u₁ - S.a₁ * u₂ ≠ 0) (hR : u₁ * (S.b₁ - S.b₂) + u₂ * (S.a₂ - S.a₁) ≠ 0) :
    2 * ∑ t : ZMod P, S.cell (u₁ * t + v₁) (u₂ * t + v₂) = P * (P ^ 2 + 1) := by
  have hsum : ∑ t : ZMod P, S.cell (u₁ * t + v₁) (u₂ * t + v₂)
      = P * (∑ t : ZMod P, t.val) + (∑ t : ZMod P, t.val) + P := by
    simp only [cell, sum_add_distrib, ← mul_sum, sum_const, card_univ, ZMod.card, smul_eq_mul,
      mul_one, S.Qof_line, S.Rof_line]
    rw [sum_val_affine (div_ne_zero hQ hdet), sum_val_affine (div_ne_zero hR hdet)]
  rw [hsum]
  exact magic_arith (Fact.out : P.Prime).one_le sum_val

/-- **Notebook lines 4874–4878 and 4846–4856, "1) Rows".** "ΣC_r = P(P²+1)/2", if `b₁ ≠ b₂` and `b₁ ≠ 0`.

*Faithfulness: FAITHFUL.* -/
theorem row_sum (hdet : S.det ≠ 0) (hb₁ : S.b₁ ≠ 0) (hb : S.b₁ ≠ S.b₂) (y : ZMod P) :
    2 * ∑ x : ZMod P, S.cell x y = P * (P ^ 2 + 1) := by
  have h := S.line_sum hdet 1 0 0 y (by simpa using hb₁) (by simpa [sub_eq_zero] using hb)
  simpa using h

/-- **Notebook lines 4828–4832, "2) Columns".** "Since, here x is constant, we can similarly prove that
ΣC_r = P(P²+1)/2, if a₁ ≠ a₂" (and `a₁ ≠ 0`, condition 3).

*Faithfulness: FAITHFUL.* -/
theorem column_sum (hdet : S.det ≠ 0) (ha₁ : S.a₁ ≠ 0) (ha : S.a₁ ≠ S.a₂) (x : ZMod P) :
    2 * ∑ y : ZMod P, S.cell x y = P * (P ^ 2 + 1) := by
  have h := S.line_sum hdet 0 x 1 0 (by simpa using ha₁)
    (by simpa [sub_eq_zero] using fun h : S.a₂ = S.a₁ => ha h.symm)
  simpa using h

/-- **Notebook lines 4834–4844 and 4824–4826, "3) Diagonals", the left diagonal `x = y`.**
"If P ≠ F(b₁ − b₂ ± (a₂ − a₁)), R_x varies from 0 to P−1 … If b₁ ≠ ±a₁, ΣQ_R = P(P−1)/2
∴ ΣC_r = P(P²+1)/2."

*Faithfulness: FAITHFUL.* -/
theorem left_diagonal_sum (hdet : S.det ≠ 0) (h3 : S.b₁ ≠ S.a₁)
    (h4 : S.b₁ - S.b₂ + (S.a₂ - S.a₁) ≠ 0) :
    2 * ∑ t : ZMod P, S.cell t t = P * (P ^ 2 + 1) := by
  have h := S.line_sum hdet 1 0 1 0 (by simpa [sub_eq_zero] using h3) (by simpa using h4)
  simpa using h

/-- **The same for the right diagonal `x + y = P + 1`**, that is, `y = 1 − x` modulo `P`.

*Faithfulness: FAITHFUL.* -/
theorem right_diagonal_sum (hdet : S.det ≠ 0) (h3 : S.b₁ ≠ -S.a₁)
    (h4 : S.b₁ - S.b₂ - (S.a₂ - S.a₁) ≠ 0) :
    2 * ∑ t : ZMod P, S.cell t (1 - t) = P * (P ^ 2 + 1) := by
  have h := S.line_sum hdet 1 0 (-1) 1
    (by
      intro h0
      apply h3
      linear_combination h0)
    (by
      intro h0
      apply h4
      linear_combination h0)
  have e : ∀ t : ZMod P, S.cell (1 * t + 0) (-1 * t + 1) = S.cell t (1 - t) := fun t => by
    congr 1 <;> ring
  simpa only [e] using h

/-- **Notebook lines 4804–4814 (`page115.jpg`), the conditions.** "Hence we see ΣC_r =
P(P²+1)/2 = a constant [for] all rows, columns and diagonals if a₁, b₁, a₂, b₂ satisfies the following
condition: 1) a₁ ≠ a₂; 2) b₁ ≠ b₂; 3) (a₁, b₁) ≠ 0 and b₁ ≠ ±a₁; 4) P ≠ F(b₁ − b₂ ± (a₁ − a₂)). If all
the conditions are simultaneously satisfied the sum of all rows, columns and diagonals are equal i.e.
P(P²+1)/2 and such a square is called a magic square."

With the condition of line 4960 (`P ≠ F(b₁a₂ − a₁b₂)`), which the list does not repeat. In condition 4
the page has `a₁ − a₂`; the sign does not matter because of the `±`.

*Faithfulness: FAITHFUL.* -/
theorem magic_square (hdet : S.det ≠ 0) (h1 : S.a₁ ≠ S.a₂) (h2 : S.b₁ ≠ S.b₂)
    (h3a : S.a₁ ≠ 0) (h3b : S.b₁ ≠ 0) (h3c : S.b₁ ≠ S.a₁) (h3d : S.b₁ ≠ -S.a₁)
    (h4a : S.b₁ - S.b₂ + (S.a₁ - S.a₂) ≠ 0) (h4b : S.b₁ - S.b₂ - (S.a₁ - S.a₂) ≠ 0) :
    (∀ y, 2 * ∑ x : ZMod P, S.cell x y = P * (P ^ 2 + 1))
      ∧ (∀ x, 2 * ∑ y : ZMod P, S.cell x y = P * (P ^ 2 + 1))
      ∧ 2 * ∑ t : ZMod P, S.cell t t = P * (P ^ 2 + 1)
      ∧ 2 * ∑ t : ZMod P, S.cell t (1 - t) = P * (P ^ 2 + 1) :=
  ⟨S.row_sum hdet h3b h2, S.column_sum hdet h3a h1,
    S.left_diagonal_sum hdet h3c (fun h => h4b (by linear_combination h)),
    S.right_diagonal_sum hdet h3d (fun h => h4a (by linear_combination h))⟩

/-- **Notebook lines 4858–4861 (rows with `b₁ = b₂`), lines 4831–4832 (columns with `a₁ = a₂`), lines 4791–4793.**
"If b₁ = b₂, then R_x = … = R (say) which is constant ∴ ΣC_r = PΣQ_R + PR + P = P(P(P−1)/2 + R + 1)."

For any line along which the remainder is constant and the quotient is not.

*Faithfulness: FAITHFUL.* -/
theorem line_sum_const_R (hdet : S.det ≠ 0) (u₁ v₁ u₂ v₂ : ZMod P)
    (hQ : S.b₁ * u₁ - S.a₁ * u₂ ≠ 0) (hR : u₁ * (S.b₁ - S.b₂) + u₂ * (S.a₂ - S.a₁) = 0) :
    ∑ t : ZMod P, S.cell (u₁ * t + v₁) (u₂ * t + v₂)
      = P * (∑ t : ZMod P, t.val) + P * ((S.Rof v₁ v₂).val + 1) := by
  simp only [cell, sum_add_distrib, ← mul_sum, sum_const, card_univ, ZMod.card, smul_eq_mul,
    mul_one, S.Qof_line, S.Rof_line, hR, zero_div, zero_mul, zero_add]
  rw [sum_val_affine (div_ne_zero hQ hdet)]
  ring

/-- **Notebook lines 4775–4781 (`page114.jpg`, left).** "Q_R = … = constant = Q (say) ∴ [ΣQ_R =] PQ":
a line along which the quotient is constant and the remainder is not.

*Faithfulness: FAITHFUL.* -/
theorem line_sum_const_Q (hdet : S.det ≠ 0) (u₁ v₁ u₂ v₂ : ZMod P)
    (hQ : S.b₁ * u₁ - S.a₁ * u₂ = 0) (hR : u₁ * (S.b₁ - S.b₂) + u₂ * (S.a₂ - S.a₁) ≠ 0) :
    ∑ t : ZMod P, S.cell (u₁ * t + v₁) (u₂ * t + v₂)
      = P * (P * (S.Qof v₁ v₂).val) + (∑ t : ZMod P, t.val) + P := by
  simp only [cell, sum_add_distrib, ← mul_sum, sum_const, card_univ, ZMod.card, smul_eq_mul,
    mul_one, S.Qof_line, S.Rof_line, hQ, zero_div, zero_mul, zero_add]
  rw [sum_val_affine (div_ne_zero hR hdet)]

/-- **Notebook lines 4795–4799 (`page114.jpg`, right).** "Now ∵ ΣC_r = P(ΣQ_R + R + 1) and ΣQ_R =
P(P−1)/2 ∴ For ΣC_r to be = P(P²+1)/2, we have P(P−1)/2 + R + 1 = (P²+1)/2, or R = (P−1)/2 … (xi)."

*Faithfulness: FAITHFUL.* -/
theorem const_R_magic_iff (hdet : S.det ≠ 0) (u₁ v₁ u₂ v₂ : ZMod P)
    (hQ : S.b₁ * u₁ - S.a₁ * u₂ ≠ 0) (hR : u₁ * (S.b₁ - S.b₂) + u₂ * (S.a₂ - S.a₁) = 0) :
    2 * ∑ t : ZMod P, S.cell (u₁ * t + v₁) (u₂ * t + v₂) = P * (P ^ 2 + 1)
      ↔ 2 * (S.Rof v₁ v₂).val + 1 = P := by
  have hP := (Fact.out : P.Prime).pos
  have hV : (∑ t : ZMod P, t.val) * 2 = P * (P - 1) := sum_val
  rw [S.line_sum_const_R hdet u₁ v₁ u₂ v₂ hQ hR]
  have e1 : 2 * (P * (∑ t : ZMod P, t.val) + P * ((S.Rof v₁ v₂).val + 1))
      = P * (P * (P - 1) + 2 * (S.Rof v₁ v₂).val + 2) := by
    rw [← hV]
    ring
  have e2 : P ^ 2 + 1 = P * (P - 1) + P + 1 := by
    rw [sq, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hP]
  rw [e1, e2, Nat.mul_left_cancel_iff hP]
  omega

/-- **Notebook lines 4781–4782 (`page114.jpg`, left).** "∴ PQ = P(P−1)/2, or […] R_P = (P−1)/2 … (xiii)."

*Faithfulness: FAITHFUL.* -/
theorem const_Q_magic_iff (hdet : S.det ≠ 0) (u₁ v₁ u₂ v₂ : ZMod P)
    (hQ : S.b₁ * u₁ - S.a₁ * u₂ = 0) (hR : u₁ * (S.b₁ - S.b₂) + u₂ * (S.a₂ - S.a₁) ≠ 0) :
    2 * ∑ t : ZMod P, S.cell (u₁ * t + v₁) (u₂ * t + v₂) = P * (P ^ 2 + 1)
      ↔ 2 * (S.Qof v₁ v₂).val + 1 = P := by
  have hP := (Fact.out : P.Prime).pos
  have hV : (∑ t : ZMod P, t.val) * 2 = P * (P - 1) := sum_val
  rw [S.line_sum_const_Q hdet u₁ v₁ u₂ v₂ hQ hR]
  have e1 : 2 * (P * (P * (S.Qof v₁ v₂).val) + (∑ t : ZMod P, t.val) + P)
      = P * (P * (2 * (S.Qof v₁ v₂).val) + (P - 1) + 2) := by
    rw [mul_add, mul_add, mul_comm 2 (∑ t : ZMod P, t.val), hV]
    ring
  have e2 : P ^ 2 + 1 = P * (P - 1) + P + 1 := by
    rw [sq, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hP]
  rw [e1, e2, Nat.mul_left_cancel_iff hP]
  constructor
  · intro h
    have h5 : P * (2 * (S.Qof v₁ v₂).val) = P * (P - 1) := by omega
    have h6 := Nat.eq_of_mul_eq_mul_left hP h5
    omega
  · intro h
    have h6 : 2 * (S.Qof v₁ v₂).val = P - 1 := by omega
    rw [h6]
    omega

/-! ## "In any row, column or diagonal … sum of all the numbers is always a multiple of P" (lines 4924–4938, 4903–4920, 4880–4899, 4863–4872) -/

/-- **Notebook lines 4928–4930.** "Further let Q_r = ᶜʳ⁻¹Q_P, R_r = ᶜʳ⁻¹R_P ∴ C_r = PQ_r + R_r + 1": modulo
`P`, the number in a box is its remainder plus 1. -/
theorem cell_cast (x y : ZMod P) : ((S.cell x y : ℕ) : ZMod P) = S.Rof x y + 1 := by
  unfold cell
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
    ZMod.natCast_zmod_val, Nat.cast_one]

/-- **Notebook lines 4906–4908.** "Now Σx_R = 1 + 2 + … + P = P(P+1)/2 ∴ Σx_R R_P = 0": the residues
modulo an odd prime add up to `0`. -/
theorem sum_univ_zmod (hP2 : P ≠ 2) : ∑ t : ZMod P, t = 0 := by
  have h2 := (Fact.out : P.Prime).two_le
  have h := FiniteField.sum_pow_lt_card_sub_one (ZMod P) 1 (by rw [ZMod.card]; omega)
  simpa using h

/-- A constant added up over all residues gives a multiple of `P` ("P k₂", line 4904). -/
theorem sum_const_zmod (c : ZMod P) : ∑ _t : ZMod P, c = 0 := by
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- **Notebook lines 4924–4938, 4903–4920 and 4880–4888, Note 2.** "In any row, column or diagonal (left
and right) sum of all the numbers is always a multiple of P. Proof: … ΣC_r = PΣQ_r + ΣR_r + P. Obviously
P = F(ΣC_r) only if P = F(ΣR_r). Case I: Row elements … R_r = (k₁x + k₂) R_P … ∴ ΣR_R = (k₁Σx_r + Pk₂) R_P =
k₁Σx_R R_P … ∴ P = F(ΣR_R) = F(ΣC_R). Hence proved. … Case II: Diagonal elements … The rest proof is
similar."

For every line of boxes and every choice of steps (none of conditions 1–4 is needed).

*Faithfulness: FAITHFUL. The notebook's proof, done once for every line. `P` must be odd, as the notebook
assumes throughout.* -/
theorem line_sum_dvd (hP2 : P ≠ 2) (u₁ v₁ u₂ v₂ : ZMod P) :
    P ∣ ∑ t : ZMod P, S.cell (u₁ * t + v₁) (u₂ * t + v₂) := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  simp only [cell_cast, Rof_line, sum_add_distrib, sum_const_zmod, add_zero]
  rw [← mul_sum, sum_univ_zmod hP2, mul_zero]

/-- **Notebook lines 4863 and 4869–4872.** "Now Σxᵃ is obviously an algebraic multiple of P. For P to be a
numerical factor of Σxᵃ, P shouldn't be a factor of the denominator in the formula for Σxᵃ."

`1ⁿ + 2ⁿ + … + Pⁿ` is a multiple of `P` when `n + 1 < P`. (With the notebook's own formula of lines
199–324, `Σxⁿ = N_n/⌊(n+1)`, the denominator `⌊(n+1)` is free of `P` exactly when `n + 1 < P`.) The
classical statement: the sum is `≡ 0` unless `P − 1` divides `n`, and then it is `≡ −1`.

*Faithfulness: STATEMENT ONLY. The notebook's reason is the remark quoted; proved here from the library
(the sum of `xⁿ` over a finite field).* -/
theorem sum_pow_zmod {n : ℕ} (hn : n + 1 < P) : ∑ t : ZMod P, t ^ n = 0 :=
  FiniteField.sum_pow_lt_card_sub_one (ZMod P) n (by rw [ZMod.card]; omega)

theorem sum_pow_dvd {n : ℕ} (hn : n + 1 < P) : P ∣ ∑ x ∈ Icc 1 P, x ^ n := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  have h1 : ∑ x ∈ Icc 1 P, ((x ^ n : ℕ) : ZMod P) = ∑ k ∈ range P, (((k : ℕ) : ZMod P) + 1) ^ n := by
    rw [show Icc 1 P = Ico 1 (P + 1) from by ext x; simp, sum_Ico_eq_sum_range]
    simp [add_comm]
  have h2 : ∑ t : ZMod P, (t + 1) ^ n = ∑ t : ZMod P, t ^ n := by
    simpa using Equiv.sum_comp (Equiv.addRight (1 : ZMod P)) (fun t => t ^ n)
  rw [h1, ← sum_zmod_eq_sum_range (fun t => (t + 1) ^ n), h2, sum_pow_zmod hn]

/-- **Notebook lines 4890–4899 and 4869–4872.** "In fact, we can find a condition for which if y is the
remainder of a polynomial algebraic fⁿ of x, ΣC(x, y) will be a multiple of P. Let y = [a₀xⁿ + a₁xⁿ⁻¹ + …]
R_P … Then it can be easily seen that R_R can be written as R_R = (k₀xⁿ + k₁xⁿ⁻¹ + … + kx + k′) R_P …
Thus, if … P ≠ F(denom. (Σxⁿ)) for all n then, P = F(ΣC(x, y))."

If `y` is a polynomial in `x` of degree `d` with `d + 1 < P`, the `P` numbers in the boxes
`(x, y(x))` add up to a multiple of `P`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's argument (`R_R` is a polynomial in `x`; sum term by
term), with the condition "P is not a factor of the denominators" made the explicit bound `d + 1 < P`
(`sum_pow_zmod`).* -/
theorem polynomial_sum_dvd (hP2 : P ≠ 2) (d : ℕ) (hd : d + 1 < P) (c : ℕ → ZMod P) :
    P ∣ ∑ x : ZMod P, S.cell x (∑ i ∈ range (d + 1), c i * x ^ i) := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  have hR : ∀ x : ZMod P, S.Rof x (∑ i ∈ range (d + 1), c i * x ^ i) + 1
      = (S.b₁ - S.b₂) / S.det * x + (S.a₂ - S.a₁) / S.det * (∑ i ∈ range (d + 1), c i * x ^ i)
        + (1 - (S.x₀ * (S.b₁ - S.b₂) + S.y₀ * (S.a₂ - S.a₁)) / S.det) := by
    intro x
    simp only [Rof]
    ring
  have hzero : ∑ x : ZMod P, ∑ i ∈ range (d + 1), c i * x ^ i = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun i hi => ?_
    rw [← mul_sum, sum_pow_zmod (by have := mem_range.mp hi; omega), mul_zero]
  simp only [cell_cast, hR, sum_add_distrib, ← mul_sum, sum_const_zmod, hzero, mul_zero, add_zero]
  rw [← mul_sum, sum_univ_zmod hP2, mul_zero]

/-! ## The number of patterns (lines 5025–5027) -/

/-- **Notebook line 5026.** "If we put first element anywhere in the matrix, no. of ways of doing so is P².
Out of remaining P²−1 boxes, only 1 box is filled with the second element … Thus, total no. of ways of
filling a matrix in a pattern is P²(P²−1)."

The number of ordered pairs of different boxes. As a count of patterns it leaves out the choice of the
breaker step, and it includes patterns that do not fill the square (`b₁a₂ − a₁b₂` a multiple of `P`).

*Faithfulness: FAITHFUL, for the count of pairs of boxes.* -/
theorem card_first_two_boxes :
    (univ : Finset (ZMod P × ZMod P)).offDiag.card = P ^ 2 * (P ^ 2 - 1) := by
  rw [offDiag_card, card_univ, Fintype.card_prod, ZMod.card, Nat.mul_sub_one, sq]

/-- **Notebook line 5026.** "For filling in random, total no. of ways is P²!." -/
theorem card_all_fillings : Fintype.card (Equiv.Perm (ZMod P × ZMod P)) = (P ^ 2).factorial := by
  rw [Fintype.card_perm, Fintype.card_prod, ZMod.card, sq]

end Filling

/-! ## `P = 3` (lines 4822, 4786–4802, 4766–4784; `page114.jpg`) -/

/-- **Notebook lines 4822, 4786–4787 and 4771–4773 (`page114.jpg`).** "Above algorithm is truly valid when
P > 3. When P = 3, condition 4 can't be obtained. Since (b₁−b₂) R_P ≠ 0 and (a₁−a₂) R_P ≠ 0, it follows
that (b₁−b₂) R_P, (a₁−a₂) R_P = 1 or 2. In any case (b₁−b₂) R_P = ±(a₁−a₂) R_P ⇒ P = F(b₁−b₂ ± (a₁−a₂))";
and "Moreover, b₁ ≠ ±a₁ ≠ 0 [cannot hold]: b₁ ± a₁ must be 3. Thus b₁ R_P = ±a₁ R_P which violates the
third condition."

Modulo 3 two non-zero residues are equal or opposite, so conditions 3 and 4 both fail.

*Faithfulness: FAITHFUL.* -/
theorem three_obstruction : ∀ d e : ZMod 3, d ≠ 0 → e ≠ 0 → e = d ∨ e = -d := by
  decide

/-- **Notebook lines 4788–4802 and 4766–4784 (`page114.jpg`), the `3 × 3` square.** "Hence to form a magic
square 3×3, we've to manipulate ΣC_r in case of diagonals … R = (P−1)/2 (xi) … Q … (xiii). Solving (xii)
and (xiii) we'll get reqd. value of x₀ and y₀."

One instance, checked by computation: the number 1 in the middle of the top row, step one box right and
one up, breaker step one box down (the classical rule, De la Loubère 1693). Here `b₁ = −a₁`, so condition
3 fails, as it must; the square is

```
8 1 6
3 5 7
4 9 2
```

On the left diagonal the remainder is constant and equal to `(P−1)/2 = 1` (the notebook's (xi)); on the
right diagonal the quotient is constant and equal to 1 (its (xiii)).

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook gives the two equations for `x₀`, `y₀` and does not
solve them; a solution is exhibited and checked.* -/
def loShu : Filling 3 := ⟨2, 1, 1, -1, 0, 1⟩

/-- For this filling `b₁a₂ − a₁b₂ = −1`, and formulas (vii), (viii) become `Q = x + y`, `R = 2x + y + 1`
(modulo 3). -/
theorem loShu_Qof (x y : ZMod 3) : loShu.Qof x y = x + y := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  simp only [Filling.Qof, Filling.det, loShu]
  rw [div_eq_iff (by decide)]
  linear_combination h3

theorem loShu_Rof (x y : ZMod 3) : loShu.Rof x y = 2 * x + y + 1 := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  simp only [Filling.Rof, Filling.det, loShu]
  rw [div_eq_iff (by decide)]
  linear_combination 2 * h3

theorem loShu_square :
    (loShu.cell 1 1, loShu.cell 2 1, loShu.cell 0 1) = (8, 1, 6)
      ∧ (loShu.cell 1 2, loShu.cell 2 2, loShu.cell 0 2) = (3, 5, 7)
      ∧ (loShu.cell 1 0, loShu.cell 2 0, loShu.cell 0 0) = (4, 9, 2) := by
  simp only [Filling.cell, loShu_Qof, loShu_Rof]
  decide

theorem loShu_magic :
    (∀ y : ZMod 3, ∑ x : ZMod 3, loShu.cell x y = 15) ∧ (∀ x : ZMod 3, ∑ y : ZMod 3, loShu.cell x y = 15)
      ∧ ∑ t : ZMod 3, loShu.cell t t = 15 ∧ ∑ t : ZMod 3, loShu.cell t (1 - t) = 15 := by
  simp only [Filling.cell, loShu_Qof, loShu_Rof]
  decide

theorem loShu_constants :
    (∀ t : ZMod 3, loShu.Rof t t = 1) ∧ (∀ t : ZMod 3, loShu.Qof t (1 - t) = 1) := by
  simp only [loShu_Qof, loShu_Rof]
  decide

/-- **The list of conditions 1)–4) does not contain `P ≠ F(b₁a₂ − a₁b₂)`, and does not imply it.** For
`P = 7`, `(a₁, b₁) = (1, 2)`, `(a₂, b₂) = (2, 4)`: conditions 1)–4) all hold, `b₁a₂ − a₁b₂ = 0`, and the
number 8 is put in the box that already holds 2. The notebook does state the extra condition earlier
(lines 4958–4960 and 4988: "a₂/a₁ ≠ b₂/b₁ … also if P = F(b₁a₂ − a₁b₂), the formula fails"); the algorithm
of lines 4815–4817 says only "choose a₁, b₁, a₂, b₂ satisfying all the above conditions". -/
def collide : Filling 7 := ⟨1, 1, 1, 2, 2, 4⟩

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

theorem conditions_incomplete :
    collide.a₁ ≠ collide.a₂ ∧ collide.b₁ ≠ collide.b₂ ∧ collide.a₁ ≠ 0 ∧ collide.b₁ ≠ 0
      ∧ collide.b₁ ≠ collide.a₁ ∧ collide.b₁ ≠ -collide.a₁
      ∧ collide.b₁ - collide.b₂ + (collide.a₁ - collide.a₂) ≠ 0
      ∧ collide.b₁ - collide.b₂ - (collide.a₁ - collide.a₂) ≠ 0
      ∧ collide.det = 0 ∧ collide.place 8 = collide.place 2 := by
  decide

/-- **Notebook lines 4864–4868.** "For e.g. If P = 3, Σx = P(P+1)/2 = 6 and 3 ≠ F(2) ∴ 3 = F(Σx). But
Σx² = P(P+1)(2P+1)/6 = 14 ∴ 3 = F(6), 3 ≠ F(Σx²)." -/
theorem example_three :
    ∑ x ∈ Icc 1 3, x = 6 ∧ 3 ∣ ∑ x ∈ Icc 1 3, x ∧ ∑ x ∈ Icc 1 3, x ^ 2 = 14
      ∧ ¬ 3 ∣ ∑ x ∈ Icc 1 3, x ^ 2 := by
  decide

end Rediscovery.V2.MagicSquare
