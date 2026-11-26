import Mathlib
import Rediscovery.Volume1.Ch7_Sec3_Results
import Rediscovery.Volume1.Ch7_Sec2_G

/-!
# Volume 2, lines 4237–4462 and 4475–4484: "Sum to series of F_n", notes, an "Important relation"

Notebook: `diary/volume_2/raw_research_notebook.md`.

`page107.jpg`: the line "Adding, we get" reads
"`S_n − S_0 = (d/(a+b−1))[b{b(F_{n−1} − 1) + F_n} − bn + b(F_n − 1) + F_{n+1}]`"; it is where the slip of
formula (4) is made, the two sums being put in without their denominator `a + b − 1`. The second equation is
labelled (ii) on the page and has `rⁿab`; "Note: if |r| < 1 …" at the foot is struck out. `page106.jpg`: the
notebook writes `Δn` and `Δn₁` (not `Δ_n`, `Δ_{n−1}`) and ends with "`Δn ≈ −Δn₁(1 − a/G)`".

**The order of writing is the reverse of the order of the transcript** (this part of the notebook was
written from the back of the book towards the front). The passage was written in this order, and the file
follows it:

1. lines 4475–4484 (`page108.jpg` left, printed date Monday 30 October): "Sum to series of F_n", Type 1,
   equation (i);
2. lines 4437–4462 (`page107.jpg` right): the second equation, the solution (1), the factorization (2);
3. lines 4411–4433 (`page107.jpg` left): Type II, equation (3);
4. lines 4385–4408 (`page106.jpg` right, Thursday 26 October): equation (4); Type 1 with `r = G`;
5. lines 4362–4381 (`page106.jpg` left, Wednesday 25 October): "Important relation";
6. lines 4332–4359 (`page105.jpg` right, Tuesday 24 October): Type III; "Note for Type I";
7. lines 4296–4328 (`page105.jpg` left, Monday 23 October): `e^G − e^{−b/G}`, Corollary 1, 2, the general
   rule;
8. lines 4266–4294 (`page104.jpg` right, Saturday 21 October): Notes (1)–(4);
9. lines 4237–4246 (`page104.jpg` left, Friday 20 October, top): `F_{−n}` and `G^{−n}`.

## The series

`F_n` is the "general" (standard bidependent) series of Volume 1, Chapter 7: `F_0 = 0`, `F_1 = b`,
`F_n = a F_{n−1} + b F_{n−2}`. In modern terms `F_n = b·U_n(a, −b)` with `U_n` the Lucas sequence of the
first kind. `G = (a + √(a² + 4b))/2` is a root of `x² = ax + b`; the other root is `−b/G = a − G`.

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `F_n` | the general series of Volume 1, Chapter 7 | `GF a b n` (whole-number index), `GFz a b n` (integer index) |
| `G` | `(a + √(a² + 4b))/2`; in most proofs any root of `x² = ax + b` | `G a b`; `g` with `hG : g ^ 2 = a * g + b` |
| `S_n` of Type 1 | `F_n + r F_{n−1} + r² F_{n−2} + … + r^{n−1} F_1` | `typeI a b r n` |
| `S_n` of Type II (with `d = 1`) | `F_{n−1} + 2F_{n−2} + … + (n−1) F_1` | `typeII a b n` |
| `S` of Type III | `F_0 + F_1/⌊1 + F_2/⌊2 + …` to infinity | a `HasSum` statement |
| `⌊n` | factorial | `n !` |
| `ⁿC_r` | binomial coefficient | `Nat.choose n r` |
| `Δn`, `Δn₁` | `F_n/F_{n−1} − G`, `F_{n−1}/F_{n−2} − G` | `Δ`, `Δ'` |
-/

open Finset Filter Topology Nat

namespace Rediscovery.V2.SeriesSums

open Rediscovery.V1.Ch7

/-! ## Type 1 (pages 108 left, 107 right, 106 right) -/

section Ring

variable {R : Type*} [CommRing R] (a b r : R)

/-- **Notebook line 4476 (page 108 left).** "1) Type 1: S_n = F_n + r F_{n−1} + r² F_{n−2} + … + r^{n−1} F_1". -/
def typeI (n : ℕ) : R := ∑ j ∈ range n, r ^ j * GF a b (n - j)

@[simp] theorem typeI_zero : typeI a b r 0 = 0 := by simp [typeI]

@[simp] theorem typeI_one : typeI a b r 1 = b := by simp [typeI]

/-- `S_{n+1} = F_{n+1} + r S_n`: the sum with one more term in front. -/
theorem typeI_succ (n : ℕ) : typeI a b r (n + 1) = GF a b (n + 1) + r * typeI a b r n := by
  unfold typeI
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.sub_zero]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by
    rw [Nat.add_sub_add_right, pow_succ]
    ring

/-- **Notebook lines 4477–4484 (page 108 left), equation (i).** "∴ a S_n = a F_n + a r F_{n−1} + … ;
r S_n = r F_n + r² F_{n−1} + … + r^{n−1} F_2 + rⁿ F_1. Subtracting, ∴ (r − a) S_n = rⁿ F_1 − a F_n +
(r(F_n − a F_{n−1}) + r²(F_{n−1} − a F_{n−2}) + … + r^{n−1}(F_2 − a F_1)) = rⁿ F_1 − a F_n + b{r F_{n−2} +
r² F_{n−3} + … + r^{n−2} F_1} = rⁿ F_1 − a F_n + b{S_{n−1} − F_{n−1}} ∴ (r − a) S_n − b S_{n−1} = rⁿ b −
F_{n+1} … (i)". Here with `n + 1` for the notebook's `n`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook subtracts the two sums term by term, with "…"; here
that is an induction on `n` with the same two facts (`F_k − a F_{k−1} = b F_{k−2}`, and the shifted sum is
`S_{n−1}`).* -/
theorem equation_i (n : ℕ) :
    (r - a) * typeI a b r (n + 1) - b * typeI a b r n = r ^ (n + 1) * b - GF a b (n + 2) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    have h1 := typeI_succ a b r (n + 1)
    have h2 := typeI_succ a b r n
    have h3 := GF_add_two a b (n + 1)
    linear_combination (r - a) * h1 + r * ih + h3 - b * h2

/-- **Notebook lines 4437–4446, the second equation.** "Again, b S_n = b F_n + b r F_{n−1} + …; r² S_n = r²
F_n + … + rⁿ F_2 + r^{n+1} F_1. Subtracting, (r² − b) S_n = rⁿ F_2 + r^{n+1} F_1 + a r (…) − b F_n − b r
F_{n−1} = … = b(r^{n+1} − F_n − r F_{n−1}) + a r² S_{n−1} or, (r² − b) S_n − a r² S_{n−1} = b(r^{n+1} − F_n −
r F_{n−1})".

*Faithfulness: FAITHFUL, DETAIL ADDED (induction for the term-by-term subtraction).* -/
theorem equation_ii (n : ℕ) :
    (r ^ 2 - b) * typeI a b r (n + 1) - a * r ^ 2 * typeI a b r n
      = b * (r ^ (n + 2) - GF a b (n + 1) - r * GF a b n) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    have h1 := typeI_succ a b r (n + 1)
    have h2 := typeI_succ a b r n
    have h3 := GF_add_two a b n
    linear_combination (r ^ 2 - b) * h1 + r * ih + r ^ 2 * h3 - a * r ^ 2 * h2

/-- **Notebook lines 4447–4450 (page 107 right), "Solving eqⁿ (i) and (ii), and simplifying".** Eliminating
`S_{n−1}` between the two equations: `a r²·(i) − b·(ii)`. What comes out is the formula (1) multiplied by
`a r − b`. So the notebook's route gives (1) only when `a r ≠ b`; the notebook does not say so. The formula
itself holds without that condition (`typeI_mul`).

*Faithfulness: FAITHFUL, DETAIL ADDED (the elimination, which the notebook does not write out).* -/
theorem solving_i_and_ii (n : ℕ) :
    (a * r - b) * (typeI a b r (n + 1) * (r ^ 2 - a * r - b))
      = (a * r - b) * (b * r ^ (n + 2) - GF a b (n + 1) * b - r * GF a b (n + 2)) := by
  have hi := equation_i a b r n
  have hii := equation_ii a b r n
  have h3 := GF_add_two a b n
  linear_combination a * r ^ 2 * hi - b * hii - b * r * h3

/-- **Notebook line 4450 (page 107 right), formula (1), multiplied out.** "We shall get
S_n = (b r^{n+1} − F_n b − r F_{n+1})/(r² − a r − b) … (1)". True for every `n` and every `r`.

*Faithfulness: FAITHFUL, DETAIL ADDED. Proved directly by induction on `n` (from `S_{n+1} = F_{n+1} + r S_n`),
which also covers the case `a r = b` that the notebook's elimination misses.* -/
theorem typeI_mul (n : ℕ) :
    typeI a b r n * (r ^ 2 - a * r - b) = b * r ^ (n + 1) - GF a b n * b - r * GF a b (n + 1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    have h1 := typeI_succ a b r n
    have h3 := GF_add_two a b n
    linear_combination (r ^ 2 - a * r - b) * h1 + r * ih + r * h3

variable {a b}

/-- **Notebook lines 4452–4454 (page 107 right).** "Now, r² − a r − b = (r − a/2)² − (a² + 4b)/4 =
(r − a/2)² − (G − a/2)² = (r + G − a)(r − G)", for any root `G` of `x² = a x + b`.

*Faithfulness: FAITHFUL.* -/
theorem factorization {g : R} (hG : g ^ 2 = a * g + b) : r ^ 2 - a * r - b = (r + g - a) * (r - g) := by
  linear_combination hG

/-- **Volume 1, the power rule** (`Gⁿ = (F_n/b) G + F_{n−1}`), in the form the notebook uses on page 106:
"Now, G^{n+1} = F_{n+1} G / b + F_n, or F_n b = b G^{n+1} − F_{n+1} G". Without division, in any commutative
ring. (Volume 1's `power_rule` is the same with a division by `b`.) -/
theorem pow_rule {g : R} (hG : g ^ 2 = a * g + b) (n : ℕ) :
    b * g ^ (n + 1) = GF a b (n + 1) * g + b * GF a b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h3 := GF_add_two a b n
    linear_combination g * ih + GF a b (n + 1) * hG - g * h3

/-- **Notebook lines 4397–4399 (page 106 right).** "Putting the value of F_n b in R.H.S and simplifying we
get R.H.S = [b((r^{n+1} − G^{n+1})/(r − G)) − F_{n+1}]/(r + G − a)": the numerator of (1) is
`b(r^{n+1} − G^{n+1}) − F_{n+1}(r − G)`.

*Faithfulness: FAITHFUL.* -/
theorem numerator_at_root {g : R} (hG : g ^ 2 = a * g + b) (n : ℕ) :
    b * r ^ (n + 1) - GF a b n * b - r * GF a b (n + 1)
      = b * (r ^ (n + 1) - g ^ (n + 1)) - GF a b (n + 1) * (r - g) := by
  linear_combination pow_rule hG n

/-- **Notebook lines 4402–4405 (page 106 right).** "∴ When r = G, S_n = lt_{r→G} R.H.S = lt_{r→G}
[b(rⁿ + r^{n−1} G + … + Gⁿ) − F_{n+1}]/(r + G − a)". The expression under the limit, multiplied out, equals
`S_n (r + G − a)` for **every** `r`, with no limit needed: after the factor `r − G` is cancelled the
formula no longer breaks down at `r = G`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook cancels `r − G` and passes to the limit; here the
cancelled identity is proved for all `r` by induction, so that `r = G` may simply be put in.* -/
theorem typeI_mul_sum {g : R} (hG : g ^ 2 = a * g + b) (n : ℕ) :
    typeI a b r n * (r + g - a)
      = b * (∑ i ∈ range (n + 1), r ^ i * g ^ (n - i)) - GF a b (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := typeI_succ a b r n
    have h3 := GF_add_two a b n
    have hp := pow_rule hG n
    have hsum : ∑ i ∈ range (n + 1 + 1), r ^ i * g ^ (n + 1 - i)
        = r * (∑ i ∈ range (n + 1), r ^ i * g ^ (n - i)) + g ^ (n + 1) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, one_mul, Nat.sub_zero]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by
        rw [Nat.add_sub_add_right, pow_succ]
        ring
    rw [hsum]
    linear_combination (r + g - a) * h1 + r * ih - hp + h3

/-- **Notebook lines 4408–4411 (page 106 right).** "= (b(n+1)Gⁿ − F_{n+1})/(2G − a)": the sum of Type 1 for
`r = G`, multiplied out. For the Fibonacci series: `F_n + φ F_{n−1} + … + φ^{n−1} F_1 =
((n+1)φⁿ − F_{n+1})/√5`.

*Faithfulness: FAITHFUL (put `r = G` in the previous result; the `n + 1` terms are each `Gⁿ`).* -/
theorem typeI_at_root {g : R} (hG : g ^ 2 = a * g + b) (n : ℕ) :
    typeI a b g n * (2 * g - a) = b * (n + 1) * g ^ n - GF a b (n + 1) := by
  have h := typeI_mul_sum g hG n
  have hsum : ∑ i ∈ range (n + 1), g ^ i * g ^ (n - i) = (n + 1) * g ^ n := by
    rw [Finset.sum_congr rfl (fun i hi => show g ^ i * g ^ (n - i) = g ^ n by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hi))])]
    simp
  rw [hsum] at h
  linear_combination h

/-! ## Type II (page 107 left; page 106 right) -/

variable (a b)

/-- **Notebook line 4411 (page 107 left).** "Type II: S_n = d F_{n−1} + 2d F_{n−2} + … + (n−1) d F_1", taken
with `d = 1` as the notebook does from line 4414 on. -/
def typeII (n : ℕ) : R := ∑ j ∈ range n, (j : R) * GF a b (n - j)

/-- **Notebook lines 4412–4414 (page 107 left).** "S_{n−1} = d F_{n−2} + … + (n−2) d F_1. Subtracting,
S_n − S_{n−1} = d(F_{n−1} + F_{n−2} + … + F_1)".

*Faithfulness: FAITHFUL.* -/
theorem typeII_succ (n : ℕ) :
    typeII a b (n + 1) = typeII a b n + ∑ i ∈ range (n + 1), GF a b i := by
  unfold typeII
  rw [Finset.sum_range_succ' (fun j => (j : R) * GF a b (n + 1 - j)),
    Finset.sum_range_succ' (fun i => GF a b i)]
  simp only [Nat.cast_zero, zero_mul, add_zero, GF_zero]
  rw [← Finset.sum_range_reflect (fun i => GF a b (i + 1)) n, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [Nat.add_sub_add_right, show n - 1 - j + 1 = n - j by omega]
  push_cast
  ring

/-- **Notebook lines 4417–4425 (page 107 left), equation (3).** "To find R.H.S. Let S = F_{n−1} + F_{n−2} +
… + F_1 … (a + b) S = a F_1 + b F_{n−1} + (F_n + F_{n−1} + … + F_3) = ab + b F_{n−1} + F_n + S − F_2 − F_1 or,
(a + b − 1) S = b(F_{n−1} − 1) + F_n or S = (b(F_{n−1} − 1) + F_n)/(a + b − 1) … (3)". Multiplied out, with
`n + 1` for the notebook's `n`. Volume 1, §7.4.2 gives the same sum through `G`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the regrouping `a F_i + b F_{i−1} = F_{i+1}` under the sum is an
induction on `n`).* -/
theorem equation_3 (n : ℕ) :
    (a + b - 1) * ∑ i ∈ range (n + 1), GF a b i = b * (GF a b n - 1) + GF a b (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h3 := GF_add_two a b n
    linear_combination ih - h3

/-- **Notebook lines 4427–4433 (page 107 left) and lines 4385–4389 (page 106 right), equation (4), CORRECTED.**
"∴ S_n − S_{n−1} = (d/(a+b−1))[b F_{n−1} − b + F_n]; S_{n−1} − S_{n−2} = …; … Adding, we get … Simplifying, we
get S_n = (d/(a+b−1))[b²(F_{n−1} − 1) + 2b F_n + F_{n+1} − b(n+1)] … (4)" (boxed on page 106).

As written this is wrong unless `a + b = 2` (`equation_4_as_written_false`,
`equation_4_as_written_of_sum_two`): when the lines are added, the two sums `Σ F_{j−1}` and `Σ F_j` are
each replaced by (3), which has its own denominator `a + b − 1`; that second factor is dropped. The
correct result is

`S_n = (d/(a+b−1)²)[b²(F_{n−1} − 1) + 2b F_n + F_{n+1} − b] − d b n/(a+b−1)`.

Here multiplied out, with `d = 1` and `n + 1` for `n`.

*Faithfulness: CORRECTED. The notebook's method (add the differences, use (3) twice), with the factor
restored.* -/
theorem equation_4_corrected (n : ℕ) :
    (a + b - 1) ^ 2 * typeII a b (n + 1)
      = b ^ 2 * (GF a b n - 1) + 2 * b * GF a b (n + 1) + GF a b (n + 2) - b
        - b * (n + 1) * (a + b - 1) := by
  induction n with
  | zero => simp [typeII]; ring
  | succ n ih =>
    have h1 := typeII_succ a b (n + 1)
    have h2 := equation_3 a b (n + 1)
    have h3 := GF_add_two a b n
    have h4 := GF_add_two a b (n + 1)
    push_cast
    linear_combination (a + b - 1) ^ 2 * h1 + ih + (a + b - 1) * h2 - h4 - b * h3

/-- **Equation (4) as written holds when `a + b = 2`** (in particular for the Fibonacci series,
`a = b = 1`): then `a + b − 1 = 1` and the dropped factor does not matter. -/
theorem equation_4_as_written_of_sum_two (hab : a + b - 1 = 1) (n : ℕ) :
    typeII a b (n + 1)
      = b ^ 2 * (GF a b n - 1) + 2 * b * GF a b (n + 1) + GF a b (n + 2) - b * (n + 2) := by
  have h := equation_4_corrected a b n
  rw [hab] at h
  linear_combination h

/-! ## "Note for Type I": the sum `F_1 + F_2 k + … + F_n k^{n−1}` (page 105 right) -/

/-- **Notebook lines 4334–4342 (page 105 right), CORRECTED.** "Note for Type I: If we take r = 1/k then we
have S = (1/k^{n−1})(F_1 + F_2 k + F_3 k² + … + F_n k^{n−1}) or, ((b r^{n+1} − F_n b − r F_{n+1})/(r² − a r −
b))(1/r^{n−1}) = F_1 + F_2 k + … + F_n k^{n−1} = S_1 (say) ∴ S_1 = (b k² − b k^{n+1} F_n − kⁿ F_{n+1})/(1 − a k
− b k²)".

The first term of the numerator is `b`, not `b k²` (`note_type_I_as_written_false`): putting `r = 1/k` in
(1) and multiplying by `k^{n−1}` gives `(b − b k^{n+1} F_n − kⁿ F_{n+1})/(1 − a k − b k²)`. Multiplied out:

*Faithfulness: CORRECTED. Proved by induction on `n`, not by the notebook's substitution.* -/
theorem note_type_I (k : R) (n : ℕ) :
    (∑ i ∈ range n, GF a b (i + 1) * k ^ i) * (1 - a * k - b * k ^ 2)
      = b - b * k ^ (n + 1) * GF a b n - k ^ n * GF a b (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h3 := GF_add_two a b n
    linear_combination ih + k ^ (n + 1) * h3

end Ring

/-- **Equation (4) as written is false.** For `a = 2`, `b = 1` (the series `0, 1, 2, 5, 12, …`) and `n = 2`:
`S_2 = F_1 = 1`, but `(1/(a+b−1))[b²(F_1 − 1) + 2b F_2 + F_3 − b(2+1)] = (0 + 4 + 5 − 3)/2 = 3`. -/
theorem equation_4_as_written_false :
    typeII (2 : ℚ) 1 2
      ≠ (1 / (2 + 1 - 1)) * (1 ^ 2 * (GF (2 : ℚ) 1 1 - 1) + 2 * 1 * GF (2 : ℚ) 1 2 + GF (2 : ℚ) 1 3
          - 1 * (2 + 1)) := by
  simp [typeII, Finset.sum_range_succ, GF_add_two]
  norm_num

/-- **The formula of line 4342 as written is false.** For the Fibonacci series (`a = b = 1`), `n = 1` and
`k = 1/2`: the sum is `F_1 = 1`, the formula gives `(1/4 − 1/4 − 1/2)/(1 − 1/2 − 1/4) = −2`. -/
theorem note_type_I_as_written_false :
    (∑ i ∈ range 1, GF (1 : ℚ) 1 (i + 1) * (1 / 2 : ℚ) ^ i)
      ≠ (1 * (1 / 2) ^ 2 - 1 * (1 / 2) ^ (1 + 1) * GF (1 : ℚ) 1 1 - (1 / 2) ^ 1 * GF (1 : ℚ) 1 2)
          / (1 - 1 * (1 / 2) - 1 * (1 / 2) ^ 2) := by
  simp [GF_add_two]
  norm_num

/-! ## The series through the two roots (pages 105, 104) -/

section Field

variable {K : Type*} [Field K] {a b g : K}

/-- **Notebook line 4353 (page 105 right).** "we need to use the formula for F_n = (b/(2G−a))[Gⁿ −
(−b/G)ⁿ]": the conversion formula of Volume 1 (page 87), for a whole-number index. -/
theorem GF_eq_roots (hb : b ≠ 0) (hG : g ^ 2 = a * g + b) (h2 : 2 * g - a ≠ 0) (n : ℕ) :
    GF a b n = b / (2 * g - a) * (g ^ n - (-b / g) ^ n) := by
  have h := conversion_formula' hb hG h2 (n : ℤ)
  rwa [GFz_natCast, zpow_natCast, zpow_natCast] at h

/-- **Notebook lines 4334–4337 (page 105 right).** "Note for Type I: If we take r = 1/k then we have
S = (1/k^{n−1})(F_1 + F_2 k + F_3 k² + … + F_n k^{n−1})": the sum of Type 1 with `r = 1/k`, multiplied by
`k^{n−1}`, is the sum with ascending powers of `k`.

*Faithfulness: FAITHFUL.* -/
theorem typeI_inv (a b : K) {k : K} (hk : k ≠ 0) (n : ℕ) :
    typeI a b k⁻¹ n * k ^ (n - 1) = ∑ i ∈ range n, GF a b (i + 1) * k ^ i := by
  unfold typeI
  rw [Finset.sum_mul, ← Finset.sum_range_reflect (fun i => GF a b (i + 1) * k ^ i) n]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have e : k ^ (n - 1) = k ^ (n - 1 - j) * k ^ j := by
    rw [← pow_add]
    congr 1
    omega
  have hkj : k ^ j ≠ 0 := pow_ne_zero _ hk
  rw [show n - 1 - j + 1 = n - j by omega, inv_pow, e]
  field_simp

/-- **Notebook lines 4320–4328 (page 105 left) and Note (2), lines 4276–4280 (page 104 right): the general
rule, for a finite sum.** "∴ S = Σ a_r F_r = (b/(2G−a))[Σ a_r Gʳ − Σ a_r (−b/G)ʳ] = (b/(2G−a))(S₁ − S₂)
where S₁ = f(G), S₂ = f(−b/G)": a sum of the `F_r` with any coefficients is the difference of the same sum
of powers at the two roots.

*Faithfulness: FAITHFUL.* -/
theorem general_rule (hb : b ≠ 0) (hG : g ^ 2 = a * g + b) (h2 : 2 * g - a ≠ 0) (c : ℕ → K) (m : ℕ) :
    ∑ r ∈ range m, c r * GF a b r
      = b / (2 * g - a) * (∑ r ∈ range m, c r * g ^ r - ∑ r ∈ range m, c r * (-b / g) ^ r) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by
    rw [GF_eq_roots hb hG h2 r]
    ring

/-- **Notebook lines 4296–4304 (page 105 left), Corollary 1.** "ⁿC₀F₀ + ⁿC₁F₁ + ⁿC₂F₂ + … + ⁿCₙFₙ =
(ⁿC₀ + ⁿC₁G + … + ⁿCₙGⁿ) − (ⁿC₀ + ⁿC₁(−b/G) + … + ⁿCₙ(−b/G)ⁿ) [times b/(2G−a)], or,
S = (b/(2G−a))[(G+1)ⁿ − (1 − b/G)ⁿ]". For the Fibonacci series this is the known `Σ ⁿC_i F_i = F_{2n}`.

*Faithfulness: FAITHFUL (the general rule, then the binomial theorem twice).* -/
theorem corollary_1 (hb : b ≠ 0) (hG : g ^ 2 = a * g + b) (h2 : 2 * g - a ≠ 0) (n : ℕ) :
    ∑ i ∈ range (n + 1), (n.choose i : K) * GF a b i
      = b / (2 * g - a) * ((g + 1) ^ n - (1 - b / g) ^ n) := by
  rw [general_rule hb hG h2]
  congr 2
  · rw [add_pow]
    exact Finset.sum_congr rfl fun i _ => by rw [one_pow, mul_one, mul_comm]
  · rw [show (1 : K) - b / g = -b / g + 1 by ring, add_pow]
    exact Finset.sum_congr rfl fun i _ => by rw [one_pow, mul_one, mul_comm]

/-- **Notebook lines 4266–4274 (page 104 right), Note (1).** "If [in] a series, T_n is of the form
T_n = k₁k₂((k₁ⁿ − k₂ⁿ)/(k₁ − k₂)) = (k₁ⁿ − k₂ⁿ)/(1/k₂ − 1/k₁), then ⟨T_n⟩ is a bidependent series where
a = k₁ + k₂, b = −k₁k₂ and G = k₁."

True: `T` obeys the rule `T_{n+2} = a T_{n+1} + b T_n` with these `a`, `b` (`note_1_rule`), and `k₁` is a root
of `x² = ax + b` (`note_1_root`). It is not the *standard* series `F_n` of those generators but its negative
(`T_1 = k₁k₂ = −b`), which is what this theorem records.

*Faithfulness: STATEMENT ONLY (asserted without proof; proved by induction on `n`; the sign against `F_n`
is added).* -/
theorem note_1 {k₁ k₂ : K} (h : k₁ ≠ k₂) (n : ℕ) :
    k₁ * k₂ * ((k₁ ^ n - k₂ ^ n) / (k₁ - k₂)) = -GF (k₁ + k₂) (-(k₁ * k₂)) n := by
  have hd : k₁ - k₂ ≠ 0 := sub_ne_zero.mpr h
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [pow_one, GF_one, neg_neg]
    field_simp
  | more n h0 h1 =>
    have e : k₁ * k₂ * ((k₁ ^ (n + 2) - k₂ ^ (n + 2)) / (k₁ - k₂))
        = (k₁ + k₂) * (k₁ * k₂ * ((k₁ ^ (n + 1) - k₂ ^ (n + 1)) / (k₁ - k₂)))
          + (-(k₁ * k₂)) * (k₁ * k₂ * ((k₁ ^ n - k₂ ^ n) / (k₁ - k₂))) := by
      field_simp
      ring
    rw [e, h0, h1, GF_add_two]
    ring

/-- Note (1): the rule of the series `T`. -/
theorem note_1_rule {k₁ k₂ : K} (h : k₁ ≠ k₂) (n : ℕ) :
    k₁ * k₂ * ((k₁ ^ (n + 2) - k₂ ^ (n + 2)) / (k₁ - k₂))
      = (k₁ + k₂) * (k₁ * k₂ * ((k₁ ^ (n + 1) - k₂ ^ (n + 1)) / (k₁ - k₂)))
        + (-(k₁ * k₂)) * (k₁ * k₂ * ((k₁ ^ n - k₂ ^ n) / (k₁ - k₂))) := by
  have hd : k₁ - k₂ ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring

/-- Note (1): "and G = k₁": `k₁` is a root of `x² = ax + b` for `a = k₁ + k₂`, `b = −k₁k₂`. -/
theorem note_1_root (k₁ k₂ : K) : k₁ ^ 2 = (k₁ + k₂) * k₁ + -(k₁ * k₂) := by ring

/-- Note (1): the two forms of `T_n` agree. -/
theorem note_1_forms {k₁ k₂ : K} (h1 : k₁ ≠ 0) (h2 : k₂ ≠ 0) (h : k₁ ≠ k₂) (n : ℕ) :
    k₁ * k₂ * ((k₁ ^ n - k₂ ^ n) / (k₁ - k₂)) = (k₁ ^ n - k₂ ^ n) / (1 / k₂ - 1 / k₁) := by
  have hd : k₁ - k₂ ≠ 0 := sub_ne_zero.mpr h
  have hd' : (1 : K) / k₂ - 1 / k₁ ≠ 0 := by
    rw [div_sub_div _ _ h2 h1]
    exact div_ne_zero (by simpa using hd) (mul_ne_zero h2 h1)
  rw [eq_div_iff hd']
  field_simp

/-- **Notebook lines 4276–4280 (page 104 right), Note (2), for a finite sum.** "If f(x) can be expressed in
the ascending powers of x and f(k₁) and f(k₂) are real then (f(k₁) − f(k₂))/(1/k₂ − 1/k₁) = Σ a_r T_r where
⟨T_r⟩ is a bidependent series having a = k₁ + k₂, b = −k₁k₂."

*Faithfulness: FAITHFUL (term by term; the notebook means a power series, here a polynomial).* -/
theorem note_2 (k₁ k₂ : K) (c : ℕ → K) (m : ℕ) :
    (∑ r ∈ range m, c r * k₁ ^ r - ∑ r ∈ range m, c r * k₂ ^ r) / (1 / k₂ - 1 / k₁)
      = ∑ r ∈ range m, c r * ((k₁ ^ r - k₂ ^ r) / (1 / k₂ - 1 / k₁)) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- **Notebook lines 4288–4290 (page 104 right) and lines 4237–4240 (page 104 left), Note (4).**
"F_{−n} = (b/(2G−a))[G^{−n} − (−b/G)^{−n}] = (b/(2G−a))[1/Gⁿ − Gⁿ/(−b)ⁿ] = (b/((−b)ⁿ(2G−a)))[(−b/G)ⁿ − Gⁿ]
= F_n (−1)^{n−1}/bⁿ". This is Volume 1's rule for a negative index (§7.3), derived there by induction and
here from the formula in `G`.

*Faithfulness: restatement of Volume 1 (`GFz_neg`).* -/
theorem note_4 (hb : b ≠ 0) (n : ℤ) : GFz a b (-n) = (-1) ^ (n - 1) * GFz a b n / b ^ n :=
  GFz_neg a hb n

/-- **Notebook lines 4243–4246 (page 104 left).** "∴ G^{−n} = (F_{−n}/b) G + F_{−n−1} =
(−1)^{n−1}(F_n G − F_{n+1})/b^{n+1}": a negative power of `G` through the series.

*Faithfulness: FAITHFUL (the power rule of Volume 1 at `−n`, then Note (4) twice).* -/
theorem G_neg_pow (hb : b ≠ 0) (hG : g ^ 2 = a * g + b) (n : ℤ) :
    g ^ (-n) = (-1) ^ (n - 1) * (GFz a b n * g - GFz a b (n + 1)) / b ^ (n + 1) := by
  have h1 := power_rule hb hG (-n)
  have h2 := GFz_neg a hb n
  have h3 := GFz_neg a hb (n + 1)
  rw [show -(n + 1) = -n - 1 by ring, show n + 1 - 1 = n by ring] at h3
  rw [h1, h2, h3]
  have e1 : (-1 : K) ^ n = -((-1) ^ (n - 1)) := by
    rw [zpow_sub_one₀ (by norm_num : (-1 : K) ≠ 0)]
    simp
  have e2 : b ^ (n + 1) = b ^ n * b := zpow_add_one₀ hb n
  have hbn : b ^ n ≠ 0 := zpow_ne_zero _ hb
  rw [e1, e2]
  field_simp
  ring

end Field

section Real

variable {a b : ℝ}

/-- `−b/G = a − G`: the second root. -/
theorem neg_b_div_G (hb : b ≠ 0) (hk : 0 ≤ a ^ 2 + 4 * b) : -b / G a b = a - G a b := by
  have hG := G_sq hk
  have hg : G a b ≠ 0 := root_ne_zero hb hG
  field_simp
  linear_combination hG

/-- `2G − a ≠ 0` when `a² + 4b > 0`. -/
theorem two_G_sub_ne_zero (hk : 0 < a ^ 2 + 4 * b) : 2 * G a b - a ≠ 0 := by
  rw [two_mul_G_sub]
  exact (Real.sqrt_pos.mpr hk).ne'

/-- **Notebook lines 4345–4347 (page 105 right), CORRECTED.** "If |k| < 1, kⁿ → 0 as n → ∞ ∴ lt_{n→∞} S_1 =
S (say) = b k²/(1 − a k − b k²)."

Two things are wrong. The numerator is `b`, not `b k²` (see `note_type_I`). And `|k| < 1` is not enough: the
terms `k^{n+1} F_n` and `kⁿ F_{n+1}` die out only when `k` times each root is below 1 in size, because `F_n`
grows like `Gⁿ` (`note_type_I_limit_false_for_abs_lt_one`). With those two conditions:

`F_1 + F_2 k + F_3 k² + … to ∞ = b/(1 − a k − b k²)`.

In modern terms this is the generating function of the Lucas sequence; for the Fibonacci series,
`Σ F_{n+1} kⁿ = 1/(1 − k − k²)` (de Moivre, about 1718).

*Faithfulness: CORRECTED. The notebook's argument (let the two terms with `kⁿ` go to 0), with the right
condition; that they go to 0 is shown from Volume 1's formula for `F_n` in `G`.* -/
theorem note_type_I_limit (hb : b ≠ 0) (hk : 0 < a ^ 2 + 4 * b) {k : ℝ} (h1 : |k * G a b| < 1)
    (h2 : |k * (-b / G a b)| < 1) :
    Tendsto (fun n : ℕ => ∑ i ∈ range n, GF a b (i + 1) * k ^ i) atTop
      (𝓝 (b / (1 - a * k - b * k ^ 2))) := by
  have hG : G a b ^ 2 = a * G a b + b := G_sq hk.le
  have h2g := two_G_sub_ne_zero hk
  have hg0 : G a b ≠ 0 := root_ne_zero hb hG
  have hprod : G a b * (-b / G a b) = -b := by field_simp
  have hsum : G a b + -b / G a b = a := by
    rw [neg_b_div_G hb hk.le]
    ring
  have hden : 1 - a * k - b * k ^ 2 = (1 - k * G a b) * (1 - k * (-b / G a b)) := by
    linear_combination k * hsum - k ^ 2 * hprod
  have hne1 : 1 - k * G a b ≠ 0 := by
    intro h
    have : k * G a b = 1 := by linear_combination -h
    rw [this, abs_one] at h1
    exact lt_irrefl _ h1
  have hne2 : 1 - k * (-b / G a b) ≠ 0 := by
    intro h
    have : k * (-b / G a b) = 1 := by linear_combination -h
    rw [this, abs_one] at h2
    exact lt_irrefl _ h2
  have hden0 : 1 - a * k - b * k ^ 2 ≠ 0 := by
    rw [hden]
    exact mul_ne_zero hne1 hne2
  have t1 : Tendsto (fun n : ℕ => (k * G a b) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one h1
  have t2 : Tendsto (fun n : ℕ => (k * (-b / G a b)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one h2
  have key : ∀ n : ℕ, ∑ i ∈ range n, GF a b (i + 1) * k ^ i
      = (b - b * k * (b / (2 * G a b - a)) * ((k * G a b) ^ n - (k * (-b / G a b)) ^ n)
          - b / (2 * G a b - a) * (G a b * (k * G a b) ^ n - -b / G a b * (k * (-b / G a b)) ^ n))
        / (1 - a * k - b * k ^ 2) := by
    intro n
    rw [eq_div_iff hden0, note_type_I a b k n, GF_eq_roots hb hG h2g n, GF_eq_roots hb hG h2g (n + 1)]
    ring
  have hlim := (((tendsto_const_nhds (x := b)).sub
    ((t1.sub t2).const_mul (b * k * (b / (2 * G a b - a))))).sub
    (((t1.const_mul (G a b)).sub (t2.const_mul (-b / G a b))).const_mul
      (b / (2 * G a b - a)))).div_const (1 - a * k - b * k ^ 2)
  simp only [sub_zero, mul_zero] at hlim
  rw [show (fun n : ℕ => ∑ i ∈ range n, GF a b (i + 1) * k ^ i) = _ from funext key]
  exact hlim

/-- **`|k| < 1` is not enough for the limit of line 4347.** For the Fibonacci series (`a = b = 1`) and
`k = 9/10`: every partial sum `F_1 + F_2 k + … + F_n k^{n−1}` is positive, but
`b/(1 − a k − b k²) = 1/(−0.71)` is negative (and so is the notebook's `b k²/(1 − a k − b k²)`). The series
diverges, because `k·G = 0.9 × 1.618… > 1`. -/
theorem note_type_I_limit_false_for_abs_lt_one :
    ¬ Tendsto (fun n : ℕ => ∑ i ∈ range n, GF (1 : ℝ) 1 (i + 1) * (9 / 10 : ℝ) ^ i) atTop
        (𝓝 ((1 : ℝ) / (1 - 1 * (9 / 10) - 1 * (9 / 10) ^ 2))) := by
  intro h
  have hnonneg : ∀ n : ℕ, (0 : ℝ) ≤ ∑ i ∈ range n, GF (1 : ℝ) 1 (i + 1) * (9 / 10 : ℝ) ^ i :=
    fun n => Finset.sum_nonneg fun i _ => by
      rw [GF_one_one_eq_fib]
      positivity
  have := ge_of_tendsto' h hnonneg
  norm_num at this

/-- The exponential series, in the form used below. -/
theorem hasSum_pow_div_factorial (x : ℝ) : HasSum (fun n : ℕ => x ^ n / (n ! : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- **The general rule for an infinite series** (lines 4320–4328, page 105 left; Note (2), page 104
right): if `f(G) = Σ a_r Gʳ` and `f(−b/G) = Σ a_r (−b/G)ʳ` converge, then `Σ a_r F_r` converges to
`(b/(2G−a))(f(G) − f(−b/G))`.

*Faithfulness: FAITHFUL, DETAIL ADDED (convergence, which the notebook does not mention).* -/
theorem general_rule_hasSum (hb : b ≠ 0) (hk : 0 < a ^ 2 + 4 * b) {c : ℕ → ℝ} {s₁ s₂ : ℝ}
    (h1 : HasSum (fun r => c r * G a b ^ r) s₁) (h2 : HasSum (fun r => c r * (-b / G a b) ^ r) s₂) :
    HasSum (fun r => c r * GF a b r) (b / (2 * G a b - a) * (s₁ - s₂)) := by
  convert (h1.sub h2).mul_left (b / (2 * G a b - a)) using 1
  funext r
  rw [GF_eq_roots hb (G_sq hk.le) (two_G_sub_ne_zero hk) r]
  ring

/-- **Notebook lines 4332, 4353–4359 (page 105 right) and 3798–3799 (page 105 left), Type III.**
"Type III: S = F_0 + F_1/⌊1 + F_2/⌊2 + F_3/⌊3 + … to ∞ … Putting the values for F_0, F_1, … etc in S and
simplifying we get ((2G−a)/b) S = (1 + G/⌊1 + G²/⌊2 + G³/⌊3 + …) − (1 − (b/G)/⌊1 + (b/G)²/⌊2 − (b/G)³/⌊3 +
…) or, ((2G−a)/b) S = e^G − e^{−b/G} or, S = (b/(2G−a))(e^G − e^{−b/G})."

In modern terms: the exponential generating function of the Lucas sequence, at 1. For the Fibonacci series,
`Σ F_n/n! = (e^φ − e^{−1/φ})/√5`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the series converge for every `G`; the notebook takes that for
granted).* -/
theorem typeIII (hb : b ≠ 0) (hk : 0 < a ^ 2 + 4 * b) :
    HasSum (fun n : ℕ => GF a b n / (n ! : ℝ))
      (b / (2 * G a b - a) * (Real.exp (G a b) - Real.exp (-b / G a b))) := by
  have h := general_rule_hasSum hb hk (c := fun n => 1 / (n ! : ℝ))
    (s₁ := Real.exp (G a b)) (s₂ := Real.exp (-b / G a b))
    (by simpa [div_eq_inv_mul] using hasSum_pow_div_factorial (G a b))
    (by simpa [div_eq_inv_mul] using hasSum_pow_div_factorial (-b / G a b))
  convert h using 1
  funext n
  ring

/-- **Notebook lines 4306–4314 (page 105 left), Corollary 2, CORRECTED.** "2) S = F_0 + F_1/⌊1 − F_2/⌊2 −
F_3/⌊3 + … ∞ = (1 − G²/⌊2 + G⁴/⌊4 − …) + (b/G − (b/G)³/⌊3 + (b/G)⁵/⌊5 − …) = cos G + sin(b/G)."

The signs of the series go `+ + − − + + − − …`. Putting `F_n = (b/(2G−a))(Gⁿ − (−b/G)ⁿ)` in every term gives
**four** series: `cos G`, `sin G`, `−cos(b/G)` and `+sin(b/G)`. The page keeps the first and the last and
loses the other two (and the factor `b/(2G−a)`). The correct value is

`S = (b/(2G−a)) [cos G + sin G − cos(b/G) + sin(b/G)]`.

Here the series is summed two terms at a time (`F_{2m}` with `F_{2m+1}`), which is how the signs pair.

*Faithfulness: CORRECTED. The notebook's method (the general rule with the cosine and sine series).* -/
theorem corollary_2_corrected (hb : b ≠ 0) (hk : 0 < a ^ 2 + 4 * b) :
    HasSum (fun m : ℕ => (-1 : ℝ) ^ m
        * (GF a b (2 * m) / ((2 * m)! : ℝ) + GF a b (2 * m + 1) / ((2 * m + 1)! : ℝ)))
      (b / (2 * G a b - a)
        * (Real.cos (G a b) + Real.sin (G a b) - Real.cos (b / G a b) + Real.sin (b / G a b))) := by
  have hG := G_sq hk.le
  have h2g := two_G_sub_ne_zero hk
  have hc1 := Real.hasSum_cos (G a b)
  have hc2 := Real.hasSum_cos (-b / G a b)
  have hs1 := Real.hasSum_sin (G a b)
  have hs2 := Real.hasSum_sin (-b / G a b)
  have h := ((hc1.sub hc2).add (hs1.sub hs2)).mul_left (b / (2 * G a b - a))
  have e : -b / G a b = -(b / G a b) := by ring
  rw [e, Real.cos_neg, Real.sin_neg] at h
  convert h using 1
  · funext m
    rw [GF_eq_roots hb hG h2g (2 * m), GF_eq_roots hb hG h2g (2 * m + 1), e]
    ring
  · ring

/-- **Corollary 2 as written is false.** Take `a = 0`, `b = (π/2)²`, so that `G = π/2` and `b/G = π/2`. The
bracket of the correct value is `cos G + sin G − cos(b/G) + sin(b/G) = 2`; the page's `cos G + sin(b/G)`
is `1`. -/
theorem corollary_2_as_written_false :
    G 0 ((Real.pi / 2) ^ 2) = Real.pi / 2
      ∧ Real.cos (Real.pi / 2) + Real.sin (Real.pi / 2) - Real.cos ((Real.pi / 2) ^ 2 / (Real.pi / 2))
          + Real.sin ((Real.pi / 2) ^ 2 / (Real.pi / 2)) = 2
      ∧ Real.cos (Real.pi / 2) + Real.sin ((Real.pi / 2) ^ 2 / (Real.pi / 2)) = 1 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have e : (Real.pi / 2) ^ 2 / (Real.pi / 2) = Real.pi / 2 := by
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · unfold G
    rw [show (0 : ℝ) ^ 2 + 4 * (Real.pi / 2) ^ 2 = Real.pi ^ 2 by ring, Real.sqrt_sq hpi.le]
    ring
  · rw [e, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  · rw [e, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num

/-- **Notebook lines 4282–4286 (page 104 right), Note (3).** "For a and b to be rational, obviously k₁ and
k₂ have to be conjugate surds. If k₁ = c + √d, k₂ = c − √d so that a = 2c, b = d − c²."

*Faithfulness: FAITHFUL for the two formulas. The first sentence is not formalized; it needs "or both
rational" (for `a = 3`, `b = −2` the roots are 1 and 2).* -/
theorem note_3 (c : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    (c + Real.sqrt d) + (c - Real.sqrt d) = 2 * c
      ∧ -((c + Real.sqrt d) * (c - Real.sqrt d)) = d - c ^ 2 := by
  refine ⟨by ring, ?_⟩
  have h := Real.sq_sqrt hd
  linear_combination h

/-! ## "Important relation" (page 106 left) -/

/-- **Notebook lines 4362–4372 (page 106 left).** "We know F_n/F_{n−1} = G + Δn where Δn → 0 as n → ∞. Let
F_{n−1}/F_{n−2} = G + Δn₁. Then relation bet. Δn₁ and Δn is as follows: F_n = a F_{n−1} + b F_{n−2} ⇒
F_n/F_{n−1} = a + b/(F_{n−1}/F_{n−2}) ⇒ G + Δn = a + b/(G + Δn₁) ⇒ b/(G + Δn₁) = G − a + Δn ⇒ G + Δn₁ =
b/(G − a + Δn)". With `b = G(G − a)` this is the exact relation `Δn₁ (G − a + Δn) = −G Δn`.

*Faithfulness: FAITHFUL (the notebook's lines up to the point where it approximates).* -/
theorem delta_relation {g Δ Δ' : ℝ} (hG : g ^ 2 = a * g + b) (hy : g + Δ' ≠ 0)
    (h : g + Δ = a + b / (g + Δ')) : Δ' * (g - a + Δ) = -(g * Δ) := by
  have h1 : (g + Δ - a) * (g + Δ') = b := by
    rw [h]
    field_simp
    ring
  linear_combination h1 - hG

/-- **Notebook lines 4374–4379 (page 106 left).** "Now b/(G − a) = G ∴ G + Δn₁ = G/(1 + Δn/(G − a)) ≈
G(1 − Δn/(G − a)) (∵ Δn ≪ G − a) ∴ Δn₁ ≈ −G Δn/(G − a) ⇒ Δn ≈ −Δn₁(1 − a/G)."

The "≈" made exact: if the differences `Δn` tend to 0 (and are not 0), the ratio of each to the one before
tends to `−(1 − a/G)`. In modern terms: the error of the ratio `F_n/F_{n−1}` is multiplied at each step by
about `−(G − a)/G = −b/G²`, the ratio of the two roots (linear convergence).

*Faithfulness: FAITHFUL, DETAIL ADDED (the approximation stated as a limit; from the exact relation
`Δn₁ (G − a + Δn) = −G Δn`).* -/
theorem delta_ratio_tendsto {g : ℝ} (hg : g ≠ 0) {Δ : ℕ → ℝ} (hne : ∀ n, Δ n ≠ 0)
    (hrel : ∀ n, Δ n * (g - a + Δ (n + 1)) = -(g * Δ (n + 1))) (hlim : Tendsto Δ atTop (𝓝 0)) :
    Tendsto (fun n => Δ (n + 1) / Δ n) atTop (𝓝 (-(1 - a / g))) := by
  have key : ∀ n, Δ (n + 1) / Δ n = -((g - a + Δ (n + 1)) / g) := by
    intro n
    rw [div_eq_iff (hne n)]
    field_simp
    linear_combination hrel n
  rw [show (fun n => Δ (n + 1) / Δ n) = fun n => -((g - a + Δ (n + 1)) / g) from funext key]
  have h1 : Tendsto (fun n => Δ (n + 1)) atTop (𝓝 0) := hlim.comp (tendsto_add_atTop_nat 1)
  have h2 := (((tendsto_const_nhds (x := g - a)).add h1).div_const g).neg
  convert h2 using 2
  field_simp
  ring

/-- **Notebook line 4381 (page 106 left).** "∵ G − a ≥ 0, Δn₁ and Δn are different in signs."

Exact, not only approximate, when `G > 0` and `G − a + Δn > 0` (that is, `F_n/F_{n−1} > a`, which holds
whenever `a`, `b` and the terms are positive): then the product `Δn · Δn₁` is negative. So the ratios
`F_n/F_{n−1}` lie alternately above and below `G`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the notebook argues from the approximate relation; the exact relation
gives the same, under the condition stated).* -/
theorem delta_opposite_signs {g Δ Δ' : ℝ} (hg : 0 < g) (hpos : 0 < g - a + Δ) (hΔ : Δ ≠ 0)
    (hrel : Δ' * (g - a + Δ) = -(g * Δ)) : Δ * Δ' < 0 := by
  have h1 : Δ * Δ' * (g - a + Δ) = -(g * Δ ^ 2) := by linear_combination Δ * hrel
  have h2 : 0 < g * Δ ^ 2 := by positivity
  by_contra hc
  have h3 := mul_nonneg (not_lt.mp hc) hpos.le
  linarith

/-- **Notebook line 4381 (page 106 left).** "If G = a, Δn = 0 = Δn₁." From the exact relation: if `G = a`
then `Δn = 0`. (`G = a` forces `b = 0`, and then the standard series is all zeros; the statement has content
only for a series with other first terms.)

*Faithfulness: FAITHFUL, DETAIL ADDED.* -/
theorem delta_zero_of_G_eq_a {g Δ Δ' : ℝ} (hga : g = a) (hy : g + Δ' ≠ 0)
    (hrel : Δ' * (g - a + Δ) = -(g * Δ)) : Δ = 0 := by
  have h1 : Δ * (g + Δ') = 0 := by
    rw [hga] at hrel ⊢
    linear_combination hrel
  exact (mul_eq_zero.mp h1).resolve_right hy

end Real

end Rediscovery.V2.SeriesSums
