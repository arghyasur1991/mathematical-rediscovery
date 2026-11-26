import Mathlib

/-!
# Volume 3, lines 1388–1494: "Chapter 4: Puzzles. 1: Fifteen's Puzzle"

Notebook: `diary/volume_3/advanced_mathematics.md` lines 1388–1494. Fig 1 of the notebook shows the starting
position (its last row is 13, 15, 14, blank). The two small grids of lines 1479–1492 are filled with numbers;
in the first the empty square is drawn at `Q`'s place and not at `R`'s, a slip of the drawing. The chapter is
taken up again at lines 1628–1638 ("Chapter 4 Contd.", the order of the subgrid `S(P, Q, R)`), formalized in
`L1428_SubgridOrder.lean`, and breaks off there ("To be contd.").

**What the notebook does with the puzzle.** It sets it ("As a startup, the position of no. 15 and no. 14
is interchanged. The solver is asked to make it straight"), and then builds a vocabulary for moving one
square: positions `A1 … D4`, subgrids, the "subgrid of progression" of a square, the distance between two
positions, clockwise and anticlockwise movement, the subgrid `S(P, Q, R)`. It proves two things:

* **Theorem 1** (line 1445): every route between two positions has a length that differs from the
  shortest distance by an even number;
* at least one of `P`, `Q`, `R` is at a corner of `S(P, Q, R)` (line 1494).

**What it does not do.** It does not say whether the 14–15 position can be made straight, and nothing in
these lines is about the arrangement as a permutation. The classical answer (Johnson and Story 1879: the
position cannot be solved; exactly half of the arrangements can be reached) is not stated, used or
proved. The last section of this file, marked as not the notebook's, shows that Theorem 1 is one of the
two ingredients of the classical invariant, and that with the other (a slide is an interchange of two
places, so it reverses the sign of the arrangement) the 14–15 position is impossible.

| Notebook | Meaning | Lean |
|---|---|---|
| `(i, j)` | the position in row `i`, column `j` (`A` is the 1st column) | `(i, j) : ℤ × ℤ` |
| `↑ ↓ → ←` | the four steps | `Step.up`, `.down`, `.right`, `.left` |
| a route from `P` to `Q`, its distance `k` | a list of steps leading from `P` to `Q`; its length | `walk l P = Q`, `l.length` |
| `k_m` | the shortest distance | `dist P Q` |
| `S(B2, D3)` | the subgrid with those two opposite corners | `subgrid P Q` |
| `S(P, Q, R)` | the smallest subgrid containing the three positions | rows `min … max`, columns `min … max` |
-/

namespace Rediscovery.V3.FifteenPuzzle

/-! ## Positions, steps and routes (lines 1401–1402, 1435, 1458–1464) -/

/-- **Notebook line 1435.** "let (i, j) be a position in the grid. This implies the position of iᵗʰ row
and jᵗʰ column." The edge of the grid is left out of account, as in the notebook ("provided it is free to
do so"). -/
abbrev Pos := ℤ × ℤ

/-- **Notebook lines 1458–1464.** "Symbols that'll be used for different steps: ↑ up one position, ↓ down
one position, → right one position, ← left one position." (On the page "(clockwise)" and
"(anticlockwise)" were written after the last two and hatched out.) -/
inductive Step
  | up
  | down
  | right
  | left
  deriving DecidableEq

/-- The position reached by one step. Row numbers grow downwards. -/
def Step.apply : Step → Pos → Pos
  | .up, P => (P.1 - 1, P.2)
  | .down, P => (P.1 + 1, P.2)
  | .right, P => (P.1, P.2 + 1)
  | .left, P => (P.1, P.2 - 1)

/-- The position reached from `P` by a route, a list of steps "in order". -/
def walk : List Step → Pos → Pos
  | [], P => P
  | s :: l, P => walk l (s.apply P)

/-- **Notebook line 1438.** "k_m = |i₁ − i₂| + |j₁ − j₂|".

Modern name: the taxicab (Manhattan) distance. -/
def dist (P Q : Pos) : ℤ := |P.1 - Q.1| + |P.2 - Q.2|

theorem walk_append (l₁ l₂ : List Step) (P : Pos) : walk (l₁ ++ l₂) P = walk l₂ (walk l₁ P) := by
  induction l₁ generalizing P with
  | nil => rfl
  | cons s l ih => exact ih (s.apply P)

/-- Where a route ends depends only on how many steps of each kind it has. -/
theorem walk_counts (l : List Step) (P : Pos) :
    (walk l P).1 = P.1 + l.count .down - l.count .up ∧
      (walk l P).2 = P.2 + l.count .right - l.count .left := by
  induction l generalizing P with
  | nil => simp [walk]
  | cons s l ih =>
    have h := ih (s.apply P)
    cases s <;> simp only [walk, Step.apply] at h ⊢ <;>
      simp [h] <;> ring

/-- The number of steps of a route is the number of its steps of the four kinds together. -/
theorem length_counts (l : List Step) :
    l.length = l.count .up + l.count .down + l.count .right + l.count .left := by
  induction l with
  | nil => simp
  | cons s l ih => cases s <;> simp [ih] <;> omega

/-! ## The shortest distance (lines 1426–1439) -/

theorem walk_replicate_down (k : ℕ) (P : Pos) :
    walk (List.replicate k .down) P = (P.1 + k, P.2) := by
  induction k generalizing P with
  | zero => simp [walk]
  | succ k ih =>
    rw [List.replicate_succ, walk, ih]
    simp only [Step.apply]
    ext <;> simp
    ring

theorem walk_replicate_up (k : ℕ) (P : Pos) :
    walk (List.replicate k .up) P = (P.1 - k, P.2) := by
  induction k generalizing P with
  | zero => simp [walk]
  | succ k ih =>
    rw [List.replicate_succ, walk, ih]
    simp only [Step.apply]
    ext <;> simp
    ring

theorem walk_replicate_right (k : ℕ) (P : Pos) :
    walk (List.replicate k .right) P = (P.1, P.2 + k) := by
  induction k generalizing P with
  | zero => simp [walk]
  | succ k ih =>
    rw [List.replicate_succ, walk, ih]
    simp only [Step.apply]
    ext <;> simp
    ring

theorem walk_replicate_left (k : ℕ) (P : Pos) :
    walk (List.replicate k .left) P = (P.1, P.2 - k) := by
  induction k generalizing P with
  | zero => simp [walk]
  | succ k ih =>
    rw [List.replicate_succ, walk, ih]
    simp only [Step.apply]
    ext <;> simp
    ring

/-- **Notebook lines 1436–1438.** "Now from (i₁, j₁) to reach the (i₂, j₁), [x] has to move |i₁ − i₂|
places. Then from (i₂, j₁) to reach (i₂, j₂) it has to move |j₁ − j₂| places. Hence total no. of places
to move from (i₁, j₁) to (i₂, j₂) = k_m = |i₁ − i₂| + |j₁ − j₂|."

*Faithfulness: FAITHFUL (the route: first along the column, then along the row).* -/
theorem route_of_shortest_length (P Q : Pos) :
    ∃ l : List Step, walk l P = Q ∧ (l.length : ℤ) = dist P Q := by
  obtain ⟨i₁, j₁⟩ := P
  obtain ⟨i₂, j₂⟩ := Q
  -- along the column
  obtain ⟨v, hv, hvl⟩ : ∃ v : List Step, walk v (i₁, j₁) = (i₂, j₁) ∧ (v.length : ℤ) = |i₁ - i₂| := by
    rcases le_total i₁ i₂ with h | h
    · refine ⟨List.replicate (i₂ - i₁).toNat .down, ?_, ?_⟩
      · rw [walk_replicate_down]
        ext <;> simp
        omega
      · rw [List.length_replicate, abs_of_nonpos (by omega)]
        omega
    · refine ⟨List.replicate (i₁ - i₂).toNat .up, ?_, ?_⟩
      · rw [walk_replicate_up]
        ext <;> simp
        omega
      · rw [List.length_replicate, abs_of_nonneg (by omega)]
        omega
  -- then along the row
  obtain ⟨w, hw, hwl⟩ : ∃ w : List Step, walk w (i₂, j₁) = (i₂, j₂) ∧ (w.length : ℤ) = |j₁ - j₂| := by
    rcases le_total j₁ j₂ with h | h
    · refine ⟨List.replicate (j₂ - j₁).toNat .right, ?_, ?_⟩
      · rw [walk_replicate_right]
        ext <;> simp
        omega
      · rw [List.length_replicate, abs_of_nonpos (by omega)]
        omega
    · refine ⟨List.replicate (j₁ - j₂).toNat .left, ?_, ?_⟩
      · rw [walk_replicate_left]
        ext <;> simp
        omega
      · rw [List.length_replicate, abs_of_nonneg (by omega)]
        omega
  refine ⟨v ++ w, by rw [walk_append, hv, hw], ?_⟩
  rw [List.length_append]
  push_cast
  rw [hvl, hwl]
  rfl

/-! ## Theorem 1 (lines 1443–1454; `page33.jpg`) -/

/-- **Notebook line 1447, the first half of the proof.** "Suppose [x] is at P. Now it wants to come back
at P … to reach back P in whatsoever way we want, a step for advance must be complimented by another step in
the reverse direction. Thus total no. of steps to comeback at P from P must be a multiple of 2."

*Faithfulness: FAITHFUL (as many `↑` as `↓`, as many `→` as `←`).* -/
theorem closed_route_even {l : List Step} {P : Pos} (h : walk l P = P) :
    l.count .up = l.count .down ∧ l.count .right = l.count .left ∧ Even l.length := by
  have h1 := walk_counts l P
  rw [h] at h1
  have hlen := length_counts l
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.even_iff]
  omega

/-- **Notebook lines 1445–1454, Theorem 1.** "If k is the distance of any route from P to Q and k_m is the
distance of shortest route from P to Q, then k − k_m is an even no. … If we consider k is the total no. of
steps, we've k = k_m + 2m or k − k_m = 2m = an even no. Hence Proved."

It also contains "This is the shortest distance" (line 1439): no route is shorter than `k_m`.

Modern statement: the square grid is bipartite (the colouring of a chessboard).

*Faithfulness: GAP FILLED. The notebook proves that a route back to its start has an even number of steps
(`closed_route_even`), and then shows that the shortest route with any closed route of `2m` steps
inserted into it is a route of `k_m + 2m` steps (`route_with_detour`). It does not show that every route
is of that kind. The step is filled by the notebook's own counting applied to the route itself: the steps
`↓` less the steps `↑` are `i₂ − i₁`, the steps `→` less the steps `←` are `j₂ − j₁`.* -/
theorem theorem_1 {l : List Step} {P Q : Pos} (h : walk l P = Q) :
    ∃ m : ℕ, (l.length : ℤ) = dist P Q + 2 * m := by
  have h1 := walk_counts l P
  rw [h] at h1
  have hlen := length_counts l
  have key : dist P Q ≤ l.length ∧ ((l.length : ℤ) - dist P Q) % 2 = 0 := by
    unfold dist
    rcases abs_cases (P.1 - Q.1) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
      rcases abs_cases (P.2 - Q.2) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
      rw [e1, e2] <;> constructor <;> omega
  obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero key.2
  have hc0 : 0 ≤ c := by omega
  lift c to ℕ using hc0
  exact ⟨c, by omega⟩

/-- **Notebook line 1439.** "This is the shortest distance": no route from `P` to `Q` has fewer than
`k_m` steps.

*Faithfulness: FAITHFUL, DETAIL ADDED (asserted on the page; it is part of `theorem_1`).* -/
theorem no_shorter_route {l : List Step} {P Q : Pos} (h : walk l P = Q) : dist P Q ≤ l.length := by
  obtain ⟨m, hm⟩ := theorem_1 h
  omega

/-- Steps may be taken in any order: the end of a route is the same. -/
theorem walk_perm {l₁ l₂ : List Step} (h : l₁.Perm l₂) (P : Pos) : walk l₁ P = walk l₂ P := by
  have h1 := walk_counts l₁ P
  have h2 := walk_counts l₂ P
  ext
  · rw [h1.1, h2.1, h.count_eq, h.count_eq]
  · rw [h1.2, h2.2, h.count_eq, h.count_eq]

/-- **Notebook lines 1447–1452, the second half of the proof.** "Suppose we've reached Q in the shortest
route possible taking k_m steps. Now remove the k_mᵗʰ step. Then [x] is one step behind Q … let this
position be R. Then from [R] we can again reach R in an even no. of steps, say 2m. Now if we add the
k_mᵗʰ step between any of the extra 2m steps we'll reach Q instead of R such that no. of steps is
k_m + 2m."

A route from `P` to `Q` cut anywhere, with a closed route put in at the cut, still leads from `P` to `Q`,
and is longer by the even number of steps of the closed route.

*Faithfulness: FAITHFUL (this is what the passage shows; see `theorem_1` for what it leaves out).* -/
theorem route_with_detour {l₁ l₂ loop : List Step} {P Q : Pos} (h : walk (l₁ ++ l₂) P = Q)
    (hloop : ∀ R : Pos, walk loop R = R) :
    walk (l₁ ++ loop ++ l₂) P = Q ∧ (l₁ ++ loop ++ l₂).length = (l₁ ++ l₂).length + loop.length ∧
      Even loop.length := by
  refine ⟨?_, ?_, (closed_route_even (hloop (0, 0))).2.2⟩
  · rw [walk_append, walk_append, hloop, ← walk_append, h]
  · simp only [List.length_append]
    omega

/-! ## Clockwise and anticlockwise (lines 1466–1472) -/

/-- A step as an arrow on the page: (to the right, upwards). -/
def Step.arrow : Step → ℤ × ℤ
  | .up => (0, 1)
  | .down => (0, -1)
  | .right => (1, 0)
  | .left => (-1, 0)

/-- The turn made in passing from step `s` to step `t`: `−1` for a turn to the right (clockwise), `+1`
for a turn to the left (anticlockwise), `0` for no turn or a reversal. -/
def turn (s t : Step) : ℤ := s.arrow.1 * t.arrow.2 - s.arrow.2 * t.arrow.1

/-- **Notebook lines 1466–1472.** "(i) If → is followed by ↓ and preceded by ↑, the movement is
clockwise. (ii) If ← is followed by ↑ and preceded by ↓, the movement is clockwise. (iii) ↓ → ↑ is
anticlockwise. (iv) ↑ ← ↓ is anticlockwise. (The symbols in order denote the route)."

The four statements agree with one rule: in a clockwise movement every turn is to the right, in an
anticlockwise one every turn is to the left.

*Faithfulness: FAITHFUL (the four cases checked against that rule).* -/
theorem clockwise_table :
    (turn .up .right = -1 ∧ turn .right .down = -1) ∧ (turn .down .left = -1 ∧ turn .left .up = -1) ∧
      (turn .down .right = 1 ∧ turn .right .up = 1) ∧ (turn .up .left = 1 ∧ turn .left .down = 1) := by
  decide

/-! ## Subgrids (lines 1404–1432 and 1476–1494) -/

/-- **Notebook lines 1405 and 1410.** "Rectangle of importance (subgrid) … to denote a subgrid it is
enough to write the position of any two non-adjacent corners": the subgrid with opposite corners `P` and
`Q`. -/
def subgrid (P Q : Pos) : Finset Pos :=
  Finset.Icc (min P.1 Q.1) (max P.1 Q.1) ×ˢ Finset.Icc (min P.2 Q.2) (max P.2 Q.2)

/-- **Notebook line 1410.** "For eg. in the above eg., the subgrid can be denoted as S(B2, D3) or
S(D2, B3)": either pair of opposite corners gives the same subgrid.

*Faithfulness: FAITHFUL.* -/
theorem subgrid_other_corners (i₁ j₁ i₂ j₂ : ℤ) :
    subgrid (i₁, j₁) (i₂, j₂) = subgrid (i₁, j₂) (i₂, j₁) := by
  unfold subgrid
  simp only
  rw [min_comm j₂ j₁, max_comm j₂ j₁]

/-- **Notebook lines 1405 and 1411.** "the subgrid may be the rectangle consisting B2, B3, C3, D3, D2, C2
[struck out: as squares]. Since this subgrid has 3 columns and 2 rows its order is 2 × 3"; "S(B2, B4) represents a
vertical subgrid consisting of B2, B3, B4." (Columns `A, B, C, D` are `1, 2, 3, 4`; `B2` is row 2,
column 2.)

*Faithfulness: FAITHFUL (the examples counted).* -/
theorem subgrid_examples :
    (subgrid (2, 2) (3, 4)).card = 2 * 3 ∧ subgrid (2, 2) (3, 4) = subgrid (2, 4) (3, 2) ∧
      subgrid (2, 2) (4, 2) = {(2, 2), (3, 2), (4, 2)} := by
  decide

/-- **Notebook lines 1414–1415 and 1428.** "S_x is defined as the [struck out: smallest] subgrid consisting
of [x] at one corner and [ ] at the opposite corner … since D2 is [1], so B3 (opposite corner) must be
[ ]." (The example drawn has `B2 = 4`, `C2 = 15`, `D2 = 1`, `B3` blank, `C3 = 3`, `D3 = 2`.)

In the subgrid with opposite corners `P` and `R`, the two are in opposite extreme rows and opposite
extreme columns.

*Faithfulness: FAITHFUL (the definition, checked).* -/
theorem progression_corners (P R : Pos) :
    ((P.1 = min P.1 R.1 ∧ R.1 = max P.1 R.1) ∨ (P.1 = max P.1 R.1 ∧ R.1 = min P.1 R.1)) ∧
      ((P.2 = min P.2 R.2 ∧ R.2 = max P.2 R.2) ∨ (P.2 = max P.2 R.2 ∧ R.2 = min P.2 R.2)) := by
  constructor
  · rcases le_total P.1 R.1 with h | h
    · exact Or.inl ⟨(min_eq_left h).symm, (max_eq_right h).symm⟩
    · exact Or.inr ⟨(max_eq_left h).symm, (min_eq_right h).symm⟩
  · rcases le_total P.2 R.2 with h | h
    · exact Or.inl ⟨(min_eq_left h).symm, (max_eq_right h).symm⟩
    · exact Or.inr ⟨(max_eq_left h).symm, (min_eq_right h).symm⟩

/-- **Notebook lines 1477 and 1494.** "the smallest subgrid containing P, Q and R … atleast one of P, Q
or R has to occupy a corner position. It is because there are 2 extreme rows and 2 extreme columns. If
there is none of P, Q and R in any of the extreme row/column, it can be removed as S is smallest. Thus
P, Q and R together occupy all 4 extreme rows & columns. But since they are three in no. atleast one of
them is present in both extreme row & column i.e. at a corner position."

*Faithfulness: FAITHFUL, DETAIL ADDED. The four facts "each extreme row and column holds one of the
three" are the notebook's; the counting step is done by trying the cases. One case is not mentioned on
the page: the square that lies in two extreme lines may lie in the two extreme rows (when the subgrid has
a single row), which is not yet "an extreme row and an extreme column"; a corner is occupied then too.* -/
theorem corner_occupied (i₁ i₂ i₃ j₁ j₂ j₃ : ℤ) :
    let top := min i₁ (min i₂ i₃)
    let bottom := max i₁ (max i₂ i₃)
    let lft := min j₁ (min j₂ j₃)
    let rgt := max j₁ (max j₂ j₃)
    ((i₁ = top ∨ i₁ = bottom) ∧ (j₁ = lft ∨ j₁ = rgt)) ∨
      ((i₂ = top ∨ i₂ = bottom) ∧ (j₂ = lft ∨ j₂ = rgt)) ∨
      ((i₃ = top ∨ i₃ = bottom) ∧ (j₃ = lft ∨ j₃ = rgt)) := by
  intro top bottom lft rgt
  -- each extreme row and column holds one of P, Q, R (else it could be removed)
  have htop : i₁ = top ∨ i₂ = top ∨ i₃ = top := by simp only [top]; omega
  have hbottom : i₁ = bottom ∨ i₂ = bottom ∨ i₃ = bottom := by simp only [bottom]; omega
  have hlft : j₁ = lft ∨ j₂ = lft ∨ j₃ = lft := by simp only [lft]; omega
  have hrgt : j₁ = rgt ∨ j₂ = rgt ∨ j₃ = rgt := by simp only [rgt]; omega
  have h1 : top ≤ i₁ ∧ top ≤ i₂ ∧ top ≤ i₃ := by simp only [top]; omega
  have h2 : i₁ ≤ bottom ∧ i₂ ≤ bottom ∧ i₃ ≤ bottom := by simp only [bottom]; omega
  have h3 : lft ≤ j₁ ∧ lft ≤ j₂ ∧ lft ≤ j₃ := by simp only [lft]; omega
  have h4 : j₁ ≤ rgt ∧ j₂ ≤ rgt ∧ j₃ ≤ rgt := by simp only [rgt]; omega
  -- three squares, four extreme lines
  omega

/-- **Notebook lines 1478–1492, the two examples.** "(i) let P(1, 3), Q(2, 2) and R(3, 1). Then the
subgrid S will look like [a 3 × 3 grid] … ii) if P(1, 2), Q(2, 3), R(1, 3) then S = [a 2 × 2 grid]."

The numbers of rows and columns (the biggest difference plus one: see `L1428_SubgridOrder.lean`, where
the notebook's later formula is found to be one too small), and the corners: in (i) `P` and `R` are at
corners and `Q` is not; in (ii) all three are.

On the page the two grids are filled with numbers: rows "8 2 5 / 1 · 3 / 13 7 14" and "5 · / 2 13". In
the first the empty square stands at (2, 2), which is `Q`'s place, though `R(3, 1)` is named as the place
of the blank: a slip of the drawing. The sizes are as counted here.

*Faithfulness: FAITHFUL (the examples counted).* -/
theorem subgrid_PQR_examples :
    (Finset.Icc (min (1 : ℤ) (min 2 3)) (max 1 (max 2 3))).card = 3 ∧
      (Finset.Icc (min (3 : ℤ) (min 2 1)) (max 3 (max 2 1))).card = 3 ∧
      (Finset.Icc (min (1 : ℤ) (min 2 1)) (max 1 (max 2 1))).card = 2 ∧
      (Finset.Icc (min (2 : ℤ) (min 3 3)) (max 2 (max 3 3))).card = 2 := by
  decide

/-! ## Not in the notebook: what Theorem 1 gives for the puzzle itself

The notebook stops before it says anything about the arrangement of the fifteen squares. The following
is the classical argument (Johnson and Story, 1879), set down to show where Theorem 1 enters it. An
arrangement is recorded as a permutation `σ` of the sixteen places: `σ p` is the home place of the square
that stands at `p` (the blank is the sixteenth "square", with home `D4`). -/

/-- The sixteen places of the grid: (row, column), each from 0 to 3. -/
abbrev Place := Fin 4 × Fin 4

/-- A place as a position of the notebook. -/
def Place.pos (p : Place) : Pos := ((p.1 : ℕ), (p.2 : ℕ))

/-- Two places are next to each other. -/
def Adjacent (p q : Place) : Prop := dist p.pos q.pos = 1

/-- `Reach σ b τ c k`: starting from the arrangement `σ` with the blank at `b`, `k` slides give the
arrangement `τ` with the blank at `c`. One slide moves the square at a place `d` next to the blank `c`
into the blank: the contents of `c` and `d` are interchanged. -/
inductive Reach (σ : Equiv.Perm Place) (b : Place) : Equiv.Perm Place → Place → ℕ → Prop
  | start : Reach σ b σ b 0
  | slide {τ : Equiv.Perm Place} {c : Place} {k : ℕ} (h : Reach σ b τ c k) (d : Place)
      (hd : Adjacent c d) : Reach σ b (τ * Equiv.swap c d) d (k + 1)

theorem Adjacent.ne {p q : Place} (h : Adjacent p q) : p ≠ q := by
  rintro rfl
  unfold Adjacent dist at h
  simp at h

/-- A slide moves the blank by one step of the notebook. -/
theorem Adjacent.step {p q : Place} (h : Adjacent p q) : ∃ s : Step, s.apply p.pos = q.pos := by
  unfold Adjacent dist at h
  have h' : |p.pos.1 - q.pos.1| + |p.pos.2 - q.pos.2| = 1 := h
  rcases abs_cases (p.pos.1 - q.pos.1) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
    rcases abs_cases (p.pos.2 - q.pos.2) with ⟨e2, _⟩ | ⟨e2, _⟩ <;> rw [e1, e2] at h'
  · by_cases hz : p.pos.1 - q.pos.1 = 0
    · exact ⟨.left, by simp only [Step.apply]; ext <;> simp <;> omega⟩
    · exact ⟨.up, by simp only [Step.apply]; ext <;> simp <;> omega⟩
  · by_cases hz : p.pos.1 - q.pos.1 = 0
    · exact ⟨.right, by simp only [Step.apply]; ext <;> simp <;> omega⟩
    · exact ⟨.up, by simp only [Step.apply]; ext <;> simp <;> omega⟩
  · by_cases hz : p.pos.1 - q.pos.1 = 0
    · exact ⟨.left, by simp only [Step.apply]; ext <;> simp <;> omega⟩
    · exact ⟨.down, by simp only [Step.apply]; ext <;> simp <;> omega⟩
  · by_cases hz : p.pos.1 - q.pos.1 = 0
    · exact ⟨.right, by simp only [Step.apply]; ext <;> simp <;> omega⟩
    · exact ⟨.down, by simp only [Step.apply]; ext <;> simp <;> omega⟩

/-- The blank travels along a route of the notebook, one step for each slide. -/
theorem Reach.route {σ τ : Equiv.Perm Place} {b c : Place} {k : ℕ} (h : Reach σ b τ c k) :
    ∃ l : List Step, l.length = k ∧ walk l b.pos = c.pos := by
  induction h with
  | start => exact ⟨[], rfl, rfl⟩
  | slide h d hd ih =>
    obtain ⟨l, hl, hw⟩ := ih
    obtain ⟨s, hs⟩ := hd.step
    exact ⟨l ++ [s], by rw [List.length_append, hl]; rfl, by rw [walk_append, hw]; exact hs⟩

/-- Each slide interchanges the contents of two places, so it reverses the sign of the arrangement. -/
theorem Reach.sign {σ τ : Equiv.Perm Place} {b c : Place} {k : ℕ} (h : Reach σ b τ c k) :
    Equiv.Perm.sign τ = Equiv.Perm.sign σ * (-1) ^ k := by
  induction h with
  | start => simp
  | slide h d hd ih =>
    rw [Equiv.Perm.sign_mul, ih, Equiv.Perm.sign_swap hd.ne, pow_succ, mul_assoc]

/-- **The invariant.** The sign of the arrangement changes by `(−1)^{k_m}`, where `k_m` is the shortest
distance between the first and the last place of the blank. This is where the notebook's Theorem 1 is
used: the number of slides differs from `k_m` by an even number. -/
theorem Reach.invariant {σ τ : Equiv.Perm Place} {b c : Place} {k : ℕ} (h : Reach σ b τ c k) :
    Equiv.Perm.sign τ = Equiv.Perm.sign σ * (-1) ^ (dist b.pos c.pos).toNat := by
  obtain ⟨l, hl, hw⟩ := h.route
  obtain ⟨m, hm⟩ := theorem_1 hw
  have hd0 : 0 ≤ dist b.pos c.pos := by
    unfold dist
    positivity
  have hk : k = (dist b.pos c.pos).toNat + 2 * m := by omega
  rw [h.sign, hk, pow_add, pow_mul]
  simp

/-- If the blank is back where it began, the arrangement has the sign it had. -/
theorem Reach.sign_eq {σ τ : Equiv.Perm Place} {b : Place} {k : ℕ} (h : Reach σ b τ b k) :
    Equiv.Perm.sign τ = Equiv.Perm.sign σ := by
  have h1 := h.invariant
  have h2 : dist b.pos b.pos = 0 := by simp [dist]
  rw [h2] at h1
  simpa using h1

/-- **The 14–15 position cannot be made straight** (notebook line 1400 sets the task; the notebook does
not say this). The starting arrangement has the squares 14 and 15 interchanged, that is, it is the
interchange of the places `B4` and `C4`; the blank is at `D4` at the start and at the end. An interchange
has sign `−1`; the straight arrangement has sign `+1`.

Classical: Johnson and Story (1879). Not the notebook's result. -/
theorem fourteen_fifteen_impossible :
    ¬ ∃ k : ℕ, Reach (Equiv.swap ((3, 1) : Place) (3, 2)) (3, 3) 1 (3, 3) k := by
  rintro ⟨k, h⟩
  have h1 := h.sign_eq
  rw [Equiv.Perm.sign_one, Equiv.Perm.sign_swap (by decide)] at h1
  exact absurd h1 (by decide)

end Rediscovery.V3.FifteenPuzzle
