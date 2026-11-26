import Mathlib

/-!
# Volume 3, lines 1178–1383: "Chapter 3. An Hypothesis on matrix and determinants"

Notebook: `diary/volume_3/advanced_mathematics.md` lines 1178–1383. The quotations are as on the page.

**Order of the pages.** The order on the paper is:
1. lines 1178–1194 (Sat 27 Feb): the chapter heading, with the note "This is under research and not
   confirmed yet (13.05.2008)", and the concept: a matrix whose elements may themselves be matrices;
2. lines 1199–1216 (Mon 1 Mar): Theorem 1, its `2 × 2` instance, "This theorem is verified for order 2
   and 3";
3. lines 1221–1233 (Tue 2 Mar): "Proof of Theorem 1 for all n": Property 1 and the Note on degrees;
4. lines 1240–1249 (Wed 3 Mar): `C` as an `n × n` matrix of matrices `b_ij A`;
5. lines 1254–1267 (Thu 4 Mar): the row and column operations;
6. lines 1271–1289 (Fri 5 Mar): the end of the proof; then Theorem 2, the conditions "A", Theorem 3,
   Theorem 4.

**What the hypothesis is.** "In this concept, I've treated matrix as an ordered collection … of mn
elements where elements may be scalars … or matrices themselves" (line 1183). The question the chapter
puts is what the determinant of such a matrix of matrices is. The answer it reaches (lines 1240–1247,
1302–1318): when every element matrix is a scalar multiple `b_ij A` of one matrix `A`, the determinant
found "by usual rule" (treating `A` as one symbol, which gives the matrix `Aⁿ|B|`, and then taking the
determinant of that) is the same as the determinant of the big matrix of numbers. That rests on
Theorem 1, `|C| = (|A||B|)ⁿ`, first "verified for order 2 and 3" and then proved "for all n".

**Verdict** (details at each result):
* Theorem 1 and Theorem 2 are **true** (`theorem_1`, `theorem_2`). They are the determinant of the
  Kronecker product (Zehfuss 1858). The proof on the page is right in its two main steps (the same
  interchanges of rows and of columns; block row operations) and has a gap at the end: the degree count
  shows that the leftover coefficient `k` is a constant, not that it is 1.
* "Whether we treat C as a matrix of matrices or as a matrix of nos., |C| remains same in this case":
  **true** in that case (`matrix_of_matrices`, `det_matrix_of_matrices`).
* "Thus determinant of a matrix of matrices is obtainable **only** in the following conditions": for
  arbitrary square element matrices the usual rule is **false** (`usual_rule_false`: a `2 × 2` matrix of
  `2 × 2` matrices, the smallest size where the question arises), and the word "only" is too strong: the
  rule also holds when the element matrices commute without being multiples of one matrix
  (`usual_rule_of_commute`, `commuting_not_multiples`).
* Theorem 3 (the determinant of a sum) is **true** as written on the page (`theorem_3`).

| Notebook | Meaning | Lean |
|---|---|---|
| `|A|` | determinant | `det A` |
| "C formed by multiplying each element of B with matrix A", `C = [b_ij A]`, "SM", `A × B` | the matrix of blocks `b_ij A` | `B ⊗ₖ A` (Kronecker product) |
| `D = [a_ij B]`, "the other way round matrix" | | `A ⊗ₖ B` |
| "MM", `AB` | matrix multiplication | `A * B` |
| `O`, a null matrix | | `0` |
| the determinant with only the diagonal elements `A` | | `(1 : Matrix n n R) ⊗ₖ A` |
-/

namespace Rediscovery.V3.DeterminantHypothesis

open Matrix
open scoped Kronecker

variable {R : Type*} [CommRing R]
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-! ## Property 1: `|C| = |D|` (lines 1223–1227; `page26.jpg`, right) -/

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- `D` is `C` with its rows and its columns rearranged in the same way (block number and place within
the block change roles). -/
theorem D_eq_submatrix (A : Matrix m m R) (B : Matrix n n R) :
    A ⊗ₖ B = (B ⊗ₖ A).submatrix (Equiv.prodComm m n) (Equiv.prodComm m n) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [mul_comm]

/-- **Notebook lines 1224–1227, Property 1.** "If C is the previous matrix and D is another matrix of
order n² formed by multiplying each element of A with B then |C| = |D| … Proof: If any two rows or
columns are interchanged, the determinant reverses in sign. Now we can see that in C, a_i comes as a
coefficient after a constant interval (n) in both rows and column. So to bring them together we've to
perform equal no. of operations (interchanging rows/columns) in both rows and columns … If the no. of
operations in rows and columns each is q, then total no. of operations to get D from C is 2q.
∴ |D| = (−1)^{2q} |C| = |C|."

Here the rearrangement is a permutation `σ` of the `n²` places; its sign is the notebook's `(−1)^q`, and
it is used once for the rows and once for the columns.

*Faithfulness: FAITHFUL (the sign of `σ` squared is 1).* -/
theorem property_1 (A B : Matrix n n R) : det (A ⊗ₖ B) = det (B ⊗ₖ A) := by
  let σ : Equiv.Perm (n × n) := Equiv.prodComm n n
  have hD : A ⊗ₖ B = ((B ⊗ₖ A).submatrix id σ).submatrix σ id := by
    rw [submatrix_submatrix]
    exact D_eq_submatrix A B
  -- q interchanges of rows, then q interchanges of columns
  rw [hD, det_permute, det_permute', ← mul_assoc, ← Int.cast_mul, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]

/-- **Property 1 for two orders `m` and `n`** (line 1297, in the proof of Theorem 2: "First we prove that
|C| = |D| where D is the other way round matrix"; line 1336: "|A × B| = |B × A| (if A and B are sq.
matrices)").

*Faithfulness: FAITHFUL (the same argument; the library's statement that a determinant does not change
when rows and columns are rearranged alike).* -/
theorem property_1_general (A : Matrix m m R) (B : Matrix n n R) : det (A ⊗ₖ B) = det (B ⊗ₖ A) := by
  rw [D_eq_submatrix, det_submatrix_equiv_self]

/-! ## The proof of Theorem 1 (lines 1240–1289; `page27.jpg`, `page28.jpg`) -/

omit [DecidableEq n] in
/-- **Notebook line 1249.** "We can easily see that doing n row/column operations on n consecutive
rows/columns containing a full set of A elements is same as doing a single row/column operation on a
row/column of matrices (b_ij A)."

A row operation on `B` is multiplication on the left by a matrix `E`; done on the blocks of `C` it is
multiplication by `E ⊗ 1`.

*Faithfulness: FAITHFUL, DETAIL ADDED (stated as an identity of matrices).* -/
theorem row_operation_on_blocks (E B : Matrix n n R) (A : Matrix m m R) :
    (E ⊗ₖ (1 : Matrix m m R)) * (B ⊗ₖ A) = (E * B) ⊗ₖ A := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

/-- **Notebook lines 1271–1275.** "If at present A is replaced by the original matrix and O by a null
matrix of order n then from R₁ to R_n we can take |A| common leaving behind 1 in the diagonal. Similarly
|A| can be taken common from other set of rows. Thus |C| = k|A|ⁿ·|1 0 … ; 0 1 … ; …| = k|A|ⁿ."

The determinant with `A` in each diagonal place and null matrices elsewhere is `|A|ⁿ`.

*Faithfulness: FAITHFUL, DETAIL ADDED ("take |A| common from each set of rows" is the library's
determinant of a matrix of diagonal blocks).* -/
theorem det_diagonal_blocks (A : Matrix m m R) :
    det ((1 : Matrix n n R) ⊗ₖ A) = det A ^ Fintype.card n := by
  rw [one_kronecker, det_reindex_self, det_blockDiagonal, Finset.prod_const, Finset.card_univ]

/-- **Notebook lines 1256–1267 and 1271–1275.** "Keeping R₁ constant we can induce all C₁ elements except
C₁₁ to zero by suitable row operations [R_i → R_i − (B_{i1}/B_{11}) R₁] … Thus finally, we get a
determinant with only the diag. elements present along with a coefficient which we shouldn't worry about
at present. Thus |C| = k |A O … O; O A … O; …; O … O A| … = k|A|ⁿ. Thus |A|ⁿ is a factor of |C|."

`|C| = k·|A|ⁿ` with a coefficient `k` in which `A` does not occur: `k = |B ⊗ 1|`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook reaches the diagonal form by eliminating with
`B_{i1}/B_{11}` (which needs `B₁₁ ≠ 0` and so on); here the same splitting is the identity
`[b_ij A] = [b_ij 1]·[diagonal blocks A]`, with no division.* -/
theorem det_C_factor_A (A : Matrix m m R) (B : Matrix n n R) :
    det (B ⊗ₖ A) = det (B ⊗ₖ (1 : Matrix m m R)) * det A ^ Fintype.card n := by
  have h : B ⊗ₖ A = (B ⊗ₖ (1 : Matrix m m R)) * ((1 : Matrix n n R) ⊗ₖ A) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [h, det_mul, det_diagonal_blocks]

/-- **Notebook lines 1294–1300, Theorem 2.** "If A and B are square matrices of orders m and n
respectively and C is a matrix of order mn obtained by multiplying each element of A with B then
|C| = |A|ⁿ |B|ᵐ. Proof is exactly similar as in case of Theorem 1. First we prove that |C| = |D| where D
is the other way round matrix and then we prove that |C| = M(|A|ⁿ) = M(|B|ᵐ) = M(|A|ⁿ|B|ᵐ) = |A|ⁿ|B|ᵐ
(∵ degrees are same no other factor possible)."

Classical: the determinant of the Kronecker product (Zehfuss 1858; in the library as
`Matrix.det_kronecker`).

*Faithfulness: GAP FILLED. The notebook's last step is: `|C| = k|A|ⁿ|B|ᵐ` "since |A|ⁿ and |B|ᵐ are
independent of each other", and `k = 1` because the degrees agree. Two things are missing there: that
two factors without a common variable multiply to a factor (unique factorization of polynomials), and
the value of the constant: equal degrees give that `k` is a number, not that it is 1 (putting `A` and
`B` equal to unit matrices would give it). The gap is filled from the notebook's own two steps: the
coefficient left after taking out `|B|ᵐ` is `|A ⊗ 1|`, which by Property 1 is `|1 ⊗ A|`, a determinant
with only diagonal blocks, `= |A|ⁿ`.* -/
theorem theorem_2 (A : Matrix m m R) (B : Matrix n n R) :
    det (A ⊗ₖ B) = det A ^ Fintype.card n * det B ^ Fintype.card m := by
  -- |B|ᵐ is a factor of |C|, with a coefficient free of B
  rw [det_C_factor_A B A]
  -- the coefficient: by Property 1 it is a determinant with only the diagonal blocks A
  rw [property_1_general A (1 : Matrix n n R), det_diagonal_blocks]

/-- **Notebook lines 1201–1203, Theorem 1.** "Let A and B be two square matrices of order n. Then if C is
a matrix of order n² formed by multiplying each element of B with matrix A then |C| = (|A||B|)ⁿ
= (|AB|)ⁿ."

*Faithfulness: GAP FILLED (see `theorem_2`; lines 1277–1289: "Since |A|ⁿ and |B|ⁿ are independent of each
other we get |C| = k|A|ⁿ|B|ⁿ. But [struck out: order of] degree of |C| = 2n² and that of |A|ⁿ|B|ⁿ = 2n² ∴ k =
1").* -/
theorem theorem_1 (A B : Matrix n n R) :
    det (B ⊗ₖ A) = (det A * det B) ^ Fintype.card n ∧
      det (B ⊗ₖ A) = det (A * B) ^ Fintype.card n := by
  have h : det (B ⊗ₖ A) = (det A * det B) ^ Fintype.card n := by
    rw [theorem_2, mul_pow, mul_comm]
  exact ⟨h, by rw [h, det_mul]⟩

/-- The notebook's Theorem 2 is the library's `Matrix.det_kronecker`. -/
theorem theorem_2_eq_library (A : Matrix m m R) (B : Matrix n n R) :
    det (A ⊗ₖ B) = det A ^ Fintype.card n * det B ^ Fintype.card m :=
  det_kronecker A B

/-- **Notebook lines 1230–1233, the Note (as on the page).** "If we take a_i, b_i as one unit then the
degree of |C| = 2n². Since each element is of degree 2 and C is of order n². Also |A|ⁿ|B|ⁿ is of
degree = 2n². Thus degree satisfies for the theorem."

Stated as: multiplying every `a` by `t` and every `b` by `s` multiplies `|C|`, and `|A|ⁿ|B|ⁿ`, by
`(st)^{n²}`.

*Faithfulness: FAITHFUL (the degree count, as homogeneity).* -/
theorem degree_note (A B : Matrix n n R) (s t : R) :
    det ((s • B) ⊗ₖ (t • A)) = (s * t) ^ (Fintype.card n * Fintype.card n) * det (B ⊗ₖ A) ∧
      det (t • A) ^ Fintype.card n * det (s • B) ^ Fintype.card n
        = (s * t) ^ (Fintype.card n * Fintype.card n) * (det A ^ Fintype.card n * det B ^ Fintype.card n) := by
  constructor
  · rw [smul_kronecker, kronecker_smul, smul_smul, det_smul, Fintype.card_prod]
  · rw [det_smul, det_smul]
    ring

/-- **Notebook lines 1205–1213 and 1216.** "Thus if say A = [a₁ a₂; a₃ a₄] and B = [b₁ b₂; b₃ b₄] then
C = [a₁b₁ a₂b₁ a₁b₂ a₂b₂; a₃b₁ a₄b₁ a₃b₂ a₄b₂; a₁b₃ a₂b₃ a₁b₄ a₂b₄; a₃b₃ a₄b₃ a₃b₄ a₄b₄]. Then the theorem
states that |C| = (|A||B|)² = (a₁a₄ − a₂a₃)²(b₁b₄ − b₂b₃)²"; "This theorem is verified for order 2 and 3."

The order-2 verification, by expanding the `4 × 4` determinant. (The order-3 verification, a `9 × 9`
determinant, is not written out in the notebook and is not expanded here; it is `theorem_1` with
`n = 3`.)

*Faithfulness: STATEMENT ONLY (the verification is said to have been made and is not shown on the page;
it is done here by expansion).* -/
theorem theorem_1_order_two (a1 a2 a3 a4 b1 b2 b3 b4 : R) :
    det !![a1 * b1, a2 * b1, a1 * b2, a2 * b2;
           a3 * b1, a4 * b1, a3 * b2, a4 * b2;
           a1 * b3, a2 * b3, a1 * b4, a2 * b4;
           a3 * b3, a4 * b3, a3 * b4, a4 * b4]
      = (a1 * a4 - a2 * a3) ^ 2 * (b1 * b4 - b2 * b3) ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
  ring

/-- The `4 × 4` matrix `C` written out at line 1209 is the matrix of blocks `b_ij A`. -/
theorem C_order_two (a1 a2 a3 a4 b1 b2 b3 b4 : R) :
    (!![b1, b2; b3, b4] ⊗ₖ !![a1, a2; a3, a4]).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
      = !![a1 * b1, a2 * b1, a1 * b2, a2 * b2;
           a3 * b1, a4 * b1, a3 * b2, a4 * b2;
           a1 * b3, a2 * b3, a1 * b4, a2 * b4;
           a3 * b3, a4 * b3, a3 * b4, a4 * b4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [finProdFinEquiv, Fin.divNat, Fin.modNat, mul_comm]

/-! ## The determinant of a matrix of matrices (lines 1240–1247, 1302–1320; `page27.jpg` left,
`page29.jpg` left) -/

open Polynomial in
/-- **Notebook lines 1240–1244 (as on the page).** "If we divide C in n² equal parts and each part is
treated as a n × n square matrix we get C = [b_ij A]_{n×n} ∴ |C| = |b_ij A|_{n×n} = |Aⁿ|B||."

The determinant "by usual rule" of the matrix of matrices `[b_ij A]`, with `A` kept as one symbol `X`:
it is `Xⁿ|B|`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the symbol is made a polynomial variable, so that the usual rule
has a meaning; all the element matrices are multiples of `A`, so the order of the products does not
matter).* -/
theorem usual_rule (B : Matrix n n R) :
    det ((X : R[X]) • B.map C) = X ^ Fintype.card n * C (det B) := by
  rw [det_smul]
  congr 1
  exact (RingHom.map_det C B).symm

open Polynomial in
/-- …and with the matrix `A` put back for the symbol it is the matrix `Aⁿ|B|`: "(∵ Aⁿ|B| is matrix we
got to take |·|)". -/
theorem matrix_of_matrices (A : Matrix m m R) (B : Matrix n n R) :
    aeval A (det ((X : R[X]) • B.map C)) = det B • A ^ Fintype.card n := by
  rw [usual_rule, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    mul_smul_comm, mul_one]

/-- **Notebook lines 1243–1247 and 1302–1305.** "|C| = |b_ij A| = |Aⁿ|B|| = |A|ⁿ|B|ⁿ. So, whether we
treat C as a matrix of matrices or as a matrix of nos., |C| remains same in this case"; for two orders:
"If we think C as a n × n matrix each element of which is a m × m matrix of form b_ij A, then
|C| = |Aⁿ|B|| = |A|ⁿ|B|ᵐ. Thus in this case, |C| is same whether we think of it as a matrix of matrices or
a matrix of nos."

*Faithfulness: FAITHFUL (given Theorem 2; `|c·M| = c^m |M|` for a matrix `M` of order `m`).* -/
theorem det_matrix_of_matrices (A : Matrix m m R) (B : Matrix n n R) :
    det (det B • A ^ Fintype.card n) = det A ^ Fintype.card n * det B ^ Fintype.card m ∧
      det (det B • A ^ Fintype.card n) = det (B ⊗ₖ A) := by
  have h : det (det B • A ^ Fintype.card n) = det A ^ Fintype.card n * det B ^ Fintype.card m := by
    rw [det_smul, det_pow, mul_comm]
  exact ⟨h, by rw [h, theorem_2, mul_comm]⟩

/-- **Notebook lines 1310–1314 ("A").** "Thus determinant of a matrix A of matrices is obtainable only in
the following conditions: i) If all the element matrices are of the same order and square. ii) If all
element matrices can be expressed as a scalar multiple of a particular matrix B. Then if the coefficients
of B in each element matrix constitute the matrix C then |A| = |B|ᵐ|C|ⁿ where B is of order n and order
of A and C = m."

*Faithfulness: FAITHFUL for the formula (it is Theorem 2 with the letters changed). The word "only" is
not right: see `usual_rule_of_commute` and `commuting_not_multiples`.* -/
theorem conditions_A (B : Matrix n n R) (C : Matrix m m R) :
    det (C ⊗ₖ B) = det B ^ Fintype.card m * det C ^ Fintype.card n := by
  rw [theorem_2, mul_comm]

/-! ## Testing the hypothesis beyond the notebook's case -/

/-- **The usual rule for arbitrary element matrices: FALSE.** A `2 × 2` matrix of `2 × 2` matrices
`[A B; C D]` (the smallest case: with `1 × 1` element matrices there is nothing to test). Its
determinant as a `4 × 4` matrix of numbers is `−1`, while the usual rule `AD − BC`, in any order of the
products, gives a matrix of determinant `0`.

`A = [0 0; 0 1]`, `B = [0 1; 0 0]`, `C = [0 0; 1 0]`, `D = [1 0; 0 0]`: the big matrix interchanges the
first and the fourth row of the unit matrix. Found by a search over all 0/1 element matrices (outside
Lean); this is one with the fewest non-zero entries.

Not in the notebook, which restricts itself to condition (ii) before using the rule. -/
theorem usual_rule_false :
    ∃ A B C D : Matrix (Fin 2) (Fin 2) ℤ,
      det (fromBlocks A B C D) = -1 ∧ det (A * D - B * C) = 0 ∧ det (D * A - B * C) = 0 ∧
        det (A * D - C * B) = 0 ∧ det (D * A - C * B) = 0 := by
  refine ⟨!![0, 0; 0, 1], !![0, 1; 0, 0], !![0, 0; 1, 0], !![1, 0; 0, 0], ?_, by decide, by decide,
    by decide, by decide⟩
  have h : (fromBlocks !![0, 0; 0, 1] !![0, 1; 0, 0] !![0, 0; 1, 0] !![1, 0; 0, 0] :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ)
      = (!![0, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ).submatrix
          finSumFinEquiv finSumFinEquiv := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> rfl
  rw [h, det_submatrix_equiv_self]
  decide

/-- **The usual rule holds when the two lower element matrices commute** (and `D` has an inverse):
`|[A B; C D]| = |AD − BC|`.

Classical: the determinant of a matrix of commuting blocks (Silvester 2000 gives the general statement
for `n × n` blocks, without the inverse; only this case is proved here).

Not in the notebook. It shows that the notebook's condition (ii) is sufficient and not necessary. -/
theorem usual_rule_of_commute (A B C D : Matrix n n R) [Invertible D] (h : C * D = D * C) :
    det (fromBlocks A B C D) = det (A * D - B * C) := by
  rw [det_fromBlocks₂₂, mul_comm, ← det_mul]
  congr 1
  have e : B * ⅟D * C * D = B * C := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h, ← Matrix.mul_assoc (⅟D), invOf_mul_self,
      Matrix.one_mul]
  rw [Matrix.sub_mul, e]

/-- An example outside condition (ii): the element matrices `1, N, N, 1` with `N = [0 1; 0 0]` commute,
are not all scalar multiples of one matrix, and the usual rule gives the right determinant. -/
theorem commuting_not_multiples :
    let N : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]
    det (fromBlocks 1 N N 1) = det ((1 : Matrix (Fin 2) (Fin 2) ℤ) * 1 - N * N) ∧
      ¬ ∃ (B₀ : Matrix (Fin 2) (Fin 2) ℤ) (c d : ℤ), (1 : Matrix (Fin 2) (Fin 2) ℤ) = c • B₀ ∧
        N = d • B₀ := by
  intro N
  constructor
  · let _ : Invertible (1 : Matrix (Fin 2) (Fin 2) ℤ) := invertibleOne
    exact usual_rule_of_commute (1 : Matrix (Fin 2) (Fin 2) ℤ) N N 1
      (by rw [Matrix.mul_one, Matrix.one_mul])
  · rintro ⟨B₀, c, d, h1, h2⟩
    have e1 := congrFun (congrFun h1 0) 0
    have e2 := congrFun (congrFun h1 0) 1
    have e3 := congrFun (congrFun h2 0) 1
    simp [N] at e1 e2 e3
    rcases e2 with hc | hB
    · rw [hc] at e1
      simp at e1
    · rw [hB] at e3
      simp at e3

/-! ## "Scalar multiplication" and matrix multiplication of matrices (lines 1319–1337; `page29.jpg`) -/

/-- **Notebook line 1334.** "Equalities: 1) Both MM and SM are not commutative."

*Faithfulness: STATEMENT ONLY (examples supplied).* -/
theorem mm_sm_not_commutative :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A) ∧
      ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A ⊗ₖ B ≠ B ⊗ₖ A := by
  constructor
  · exact ⟨!![1, 1; 0, 1], !![1, 0; 1, 1], by decide⟩
  · refine ⟨!![1, 0; 0, 0], !![0, 0; 0, 1], ?_⟩
    intro h
    have e := congrFun (congrFun h (0, 1)) (0, 1)
    simp at e

/-- **Notebook lines 1335–1337.** "2) Both SM of A and B denoted by A × B and MM denoted by AB observe the
following property — |A × B| = |B × A| (if A and B are sq. matrices), |AB| = |BA| = |A||B| (if A and B
are sq. mat of order n)."

*Faithfulness: FAITHFUL for the first (Property 1); STATEMENT ONLY for the second, a known theorem
(Binet, Cauchy 1812), from the library.* -/
theorem determinant_equalities (A : Matrix m m R) (B : Matrix n n R) (A' B' : Matrix n n R) :
    det (A ⊗ₖ B) = det (B ⊗ₖ A) ∧ det (A' * B') = det (B' * A') ∧ det (A' * B') = det A' * det B' :=
  ⟨property_1_general A B, det_mul_comm A' B', det_mul A' B'⟩

/-! ## Theorem 3: the determinant of a sum (lines 1339–1379; `page29.jpg` right, `page30.jpg`) -/

/-- **Notebook lines 1340–1353, Theorem 3, as on the page.** "If C = A + B where A, B, C are sq. matrices
of order n, then … |C| − |A| = |b₁ … b_n; c_{n+1} …; c_{2n+1} …; …| + |a₁ … a_n; b_{n+1} …; c_{2n+1} …; …|
+ |a₁ … a_n; a_{n+1} …; b_{2n+1} …; c_{3n+1} …; …| + … + |a₁ … a_n; a_{n+1} …; …; b_{n²−n+1} … b_{n²}| … (i).
Proof not required. Verification for n = 2 and 3 is given. For all orders the method remains same."

The `k`-th determinant has the rows of `A` above row `k`, the row of `B` in row `k`, and the rows of
`C = A + B` below.

*Faithfulness: FAITHFUL, DETAIL ADDED ("the method remains same" made an induction: one row is split at a
time, and the sum telescopes).* -/
theorem theorem_3 {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    det (A + B) - det A = ∑ k : Fin n,
      det (Matrix.of fun i : Fin n => if i < k then A i else if i = k then B i else (A + B) i) := by
  -- M k: the first k rows from A, the others from C = A + B
  let M : ℕ → Matrix (Fin n) (Fin n) R :=
    fun k => Matrix.of fun i : Fin n => if (i : ℕ) < k then A i else (A + B) i
  have hstep : ∀ k : Fin n,
      det (Matrix.of fun i : Fin n => if i < k then A i else if i = k then B i else (A + B) i)
        = det (M k) - det (M (k + 1)) := by
    intro k
    -- in M (k+1), row k is the row of A; put the row of C, or the row of B, in its place
    have h1 : M k = updateRow (M (k + 1)) k (A k + B k) := by
      ext i j
      by_cases hik : i = k
      · subst hik
        simp [M]
      · have hne : (i : ℕ) ≠ k := fun h => hik (Fin.ext h)
        have hiff : ((i : ℕ) < (k : ℕ) + 1) ↔ ((i : ℕ) < k) := by omega
        simp only [M, Matrix.of_apply, updateRow_ne hik, hiff]
    have h2 : M (k + 1) = updateRow (M (k + 1)) k (A k) := by
      ext i j
      by_cases hik : i = k
      · subst hik
        simp [M]
      · simp [updateRow_ne hik]
    have h3 : (Matrix.of fun i : Fin n => if i < k then A i else if i = k then B i else (A + B) i)
        = updateRow (M (k + 1)) k (B k) := by
      ext i j
      by_cases hik : i = k
      · subst hik
        simp
      · have hne : (i : ℕ) ≠ k := fun h => hik (Fin.ext h)
        have hiff : ((i : ℕ) < (k : ℕ) + 1) ↔ ((i : ℕ) < k) := by omega
        simp only [M, Matrix.of_apply, updateRow_ne hik, hik, hiff, Fin.lt_def, ite_false]
    have h4 := det_updateRow_add (M (k + 1)) k (A k) (B k)
    rw [← h1, ← h2, ← h3] at h4
    rw [h4]
    ring
  rw [Finset.sum_congr rfl (fun k _ => hstep k),
    Fin.sum_univ_eq_sum_range (fun k => det (M k) - det (M (k + 1))) n, Finset.sum_range_sub']
  have h0 : M 0 = A + B := by
    ext i j
    simp [M]
  have hn : M n = A := by
    ext i j
    simp [M]
  rw [h0, hn]

/-- **Notebook lines 1362–1368, the verification for n = 2 (as on the page).** "|C| = |a₁+b₁ a₂+b₂;
a₃+b₃ a₄+b₄| = |a₁ a₂; a₃+b₃ a₄+b₄| + |b₁ b₂; a₃+b₃ a₄+b₄| = |a₁ a₂; a₃ a₄| + |a₁ a₂; b₃ b₄| + |b₁ b₂;
a₃+b₃ a₄+b₄| or |C| − |A| = |b₁ b₂; c₃ c₄| + |a₁ a₂; b₃ b₄|. Hence for n = 2, (i) is true."

*Faithfulness: FAITHFUL (each of the three equalities).* -/
theorem theorem_3_order_two (a1 a2 a3 a4 b1 b2 b3 b4 : R) :
    det !![a1 + b1, a2 + b2; a3 + b3, a4 + b4]
        = det !![a1, a2; a3 + b3, a4 + b4] + det !![b1, b2; a3 + b3, a4 + b4] ∧
      det !![a1, a2; a3 + b3, a4 + b4] = det !![a1, a2; a3, a4] + det !![a1, a2; b3, b4] ∧
      det !![a1 + b1, a2 + b2; a3 + b3, a4 + b4] - det !![a1, a2; a3, a4]
        = det !![b1, b2; a3 + b3, a4 + b4] + det !![a1, a2; b3, b4] := by
  simp only [det_fin_two_of]
  refine ⟨by ring, by ring, by ring⟩

/-- **Notebook lines 1370–1378, the verification for n = 3 (as on the page).** "|C| = … = |A| + |a₁ a₂ a₃;
a₄ a₅ a₆; b₇ b₈ b₉| + |a₁ a₂ a₃; b₄ b₅ b₆; c₇ c₈ c₉| + |b₁ b₂ b₃; c₄ c₅ c₆; c₇ c₈ c₉|. Thus (i) is true for
n = 3."

*Faithfulness: FAITHFUL.* -/
theorem theorem_3_order_three (a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 b7 b8 b9 : R) :
    det !![a1 + b1, a2 + b2, a3 + b3; a4 + b4, a5 + b5, a6 + b6; a7 + b7, a8 + b8, a9 + b9]
      = det !![a1, a2, a3; a4, a5, a6; a7, a8, a9]
        + det !![a1, a2, a3; a4, a5, a6; b7, b8, b9]
        + det !![a1, a2, a3; b4, b5, b6; a7 + b7, a8 + b8, a9 + b9]
        + det !![b1, b2, b3; a4 + b4, a5 + b5, a6 + b6; a7 + b7, a8 + b8, a9 + b9] := by
  simp [det_fin_three]
  ring

/-! ## Theorem 4 (lines 1381–1383; `page31.jpg`) -/

omit [DecidableEq m] in
/-- **Notebook lines 1381–1382, Theorem 4.** "If A is a (m × n) matrix AAᵀ is conformable. So does AᵀA
and both AAᵀ and AᵀA are square matrices of order m and n respectively. (Proof is obvious) … We know
|AB| = |A||B| when both A and B are square matrices of same order. The eqⁿ |AAᵀ| = |A||Aᵀ| also holds
under certain conditions even if A is not a square matrix. To be contd."

That the two products exist and are square of orders `m` and `n` is the first part of the statement
below. For a square matrix `S` the equation holds, and both sides
are `|S|²`. For a matrix that is not square, `|A|` has a meaning only through the chapter's own idea (a
matrix that is not square written as a square matrix of matrices, line 1191), and the passage stops
there; the classical statement for that case is the Cauchy–Binet formula, which is not stated or proved
here.

*Faithfulness: STATEMENT ONLY ("proof is obvious"; the square case from the library).* -/
theorem theorem_4 (A : Matrix m n R) (S : Matrix n n R) :
    (∃ M : Matrix m m R, M = A * Aᵀ) ∧ (∃ M : Matrix n n R, M = Aᵀ * A) ∧
      det (S * Sᵀ) = det S * det Sᵀ ∧ det (S * Sᵀ) = det S ^ 2 := by
  refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩, det_mul S Sᵀ, ?_⟩
  rw [det_mul, det_transpose, sq]

end Rediscovery.V3.DeterminantHypothesis
