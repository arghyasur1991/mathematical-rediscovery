import Mathlib

/-!
# Volume 3, lines 2971–2974: "Important result": the remainder bracket of a determinant

Notebook: `diary/volume_3/advanced_mathematics.md` lines 2971–2974. Scan `diary3/page67.jpg` (left-hand page,
Friday 4 June 1999), read.

| Notebook | Meaning | Lean |
|---|---|---|
| `△ₐ(E) = △ₐ(E₁)` | `E` and `E₁` leave the same remainder on division by `a` | `E ≡ E₁ [ZMOD a]`; as objects, equality in `ZMod a` |
| `\|A\|` | the determinant of the square matrix `A` | `A.det` |
| `⟨aₙ⟩` | the array of the elements of `A` | `A`, a `Matrix n n ℤ` |

The notebook states the result and writes it out for a 2 × 2 matrix; there is no proof.
-/

namespace Rediscovery.V3.DetBracket2659

open Matrix

/-- **Notebook lines 2973–2974, the example.** "e.g. If `A = [p q; r s]` then `△ₐ(|A|) = △ₐ(|p q; r s|) =
△ₐ(| △ₐ(p) △ₐ(q); △ₐ(r) △ₐ(s) |)`": a 2 × 2 determinant may be computed from the remainders of its entries.

*Faithfulness: FAITHFUL (the example, checked by properties 3 and 4 of the remainder bracket: sums and
products may be reduced term by term).* -/
theorem example_two_by_two (a p q r s : ℤ) :
    p * s - q * r ≡ (p % a) * (s % a) - (q % a) * (r % a) [ZMOD a] :=
  Int.ModEq.sub (Int.ModEq.mul (Int.mod_modEq p a).symm (Int.mod_modEq s a).symm)
    (Int.ModEq.mul (Int.mod_modEq q a).symm (Int.mod_modEq r a).symm)

/-- The same example with Lean's determinant of a 2 × 2 matrix. -/
theorem example_two_by_two' (a p q r s : ℤ) :
    (!![p, q; r, s]).det ≡ (!![p % a, q % a; r % a, s % a]).det [ZMOD a] := by
  rw [Matrix.det_fin_two_of, Matrix.det_fin_two_of]
  exact example_two_by_two a p q r s

/-- **Notebook lines 2971–2973, "Important result".** "`△ₐ(|A|)`, where `A` is a square matrix, is given by
`△ₐ(|⟨aₙ⟩|) = △ₐ(|⟨△ₐ(aₙ)⟩|)`": the residue class of a determinant is the determinant of the matrix of residue
classes.

Modern statement: the determinant commutes with the ring homomorphism `ℤ → ℤ/aℤ`.

*Faithfulness: STATEMENT ONLY. The notebook gives the statement and the 2 × 2 example. The general case is
taken from the library (a ring homomorphism maps determinants to determinants).* -/
theorem important_result {n : Type*} [Fintype n] [DecidableEq n] (a : ℕ) (A : Matrix n n ℤ) :
    ((A.det : ℤ) : ZMod a) = (A.map (Int.cast : ℤ → ZMod a)).det := by
  have h := RingHom.map_det (Int.castRingHom (ZMod a)) A
  simpa [RingHom.mapMatrix_apply] using h

/-- **The same result between two integer matrices**: if the entries of `A` and `B` leave the same remainders
on division by `a`, so do the determinants. -/
theorem det_congr {n : Type*} [Fintype n] [DecidableEq n] (a : ℕ) (A B : Matrix n n ℤ)
    (h : ∀ i j, A i j ≡ B i j [ZMOD a]) : A.det ≡ B.det [ZMOD a] := by
  rw [← ZMod.intCast_eq_intCast_iff, important_result, important_result]
  congr 1
  ext i j
  simp only [Matrix.map_apply]
  exact (ZMod.intCast_eq_intCast_iff _ _ a).mpr (h i j)

/-- **Notebook line 2973 in the notebook's form**: `△ₐ(|⟨aₙ⟩|) = △ₐ(|⟨△ₐₛ(aₙ)⟩|)`, with each entry replaced by
its remainder ("shortest positive value"). -/
theorem important_result_remainders {n : Type*} [Fintype n] [DecidableEq n] (a : ℕ) (A : Matrix n n ℤ) :
    A.det ≡ (A.map fun x => x % (a : ℤ)).det [ZMOD a] :=
  det_congr a A _ fun i j => by
    simp only [Matrix.map_apply]
    exact (Int.mod_modEq (A i j) a).symm

/-- A numerical instance: modulo 5, the determinant of `[7 9; 12 6]` (which is `−66`) leaves the same remainder
as that of `[2 4; 2 1]` (which is `−6`). -/
example : (7 * 6 - 9 * 12 : ℤ) % 5 = (2 * 1 - 4 * 2 : ℤ) % 5 := by decide

end Rediscovery.V3.DetBracket2659
