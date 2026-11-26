import Mathlib

/-!
# Volume 2, lines 199–324: "Summation" (sums of powers `1ˣ + 2ˣ + … + nˣ`)

Notebook: `diary/volume_2/raw_research_notebook.md` lines 199–324. Scans: `diary2/page8.jpg`, right-hand page
(lines 199–217), and `diary2/page9.jpg`.

The page has `(n² + n)²` in N-theorem 6; "4 = F(x−1)" in N-theorem 5; "⌊x < C_x ≤ ⌊x+1" in N-theorem 9
(`N_theorem_9_page_small`); and the sum of the two forms exactly as `sum_of_forms` proves it. In lines 290–324
the page itself exchanges the letters (exponent `n`, number of terms `x`). The formula for the constants is
written "C_x = ⌊x⌊x+1/(⌊x+1 − (a₀ + … + a_{x−1})), where x is odd": as `last_coeff` says, it is the one for
`C_{x+1}` with `x` even.

> Summation. 1ˣ + 2ˣ + 3ˣ + … + nˣ = S_x (Σaˣ).
> S_x = [n^{x+1} + ˣ⁺¹C₂ S_{x−1} − ˣ⁺¹C₃ S_{x−2} + … − (−1)ˣ S₀] / (x+1).

In modern terms `S_x` is a power sum, the recursion is Pascal's (1654), and the coefficients found below are
Faulhaber's formula with the Bernoulli numbers (Jakob Bernoulli, 1713). The notebook's constants `C_k` are
`C_{j+1} = j!/B_j` (with `B₁ = +½`); see `Cc`.

| Notebook | Meaning | Lean |
|---|---|---|
| `S_x` | `1ˣ + 2ˣ + … + nˣ` (so `S₀ = n`) | `S x n` |
| "algebraically", "algebraic multiple" | divisibility of polynomials in `n` | `∣` in `ℚ[X]`, for `P x` |
| `S_x` as a polynomial in `n` | | `P x : ℚ[X]`, with `(P x).eval n = S x n` |
| `⌊x+1` | the factorial `(x+1)!` | `(x + 1).factorial` |
| `N_x` | "numerator polynomial": `S_x` over the denominator `(x+1)!` | `N x n = (x+1)! * S x n` |
| `a₀, a₁, …, a_x` | coefficients of `N_x = a₀n^{x+1} + a₁nˣ + … + a_x n` | `a x i` |
| `C_k` | the constant in `a_j = x!(x+1)!/(C_{j+1}·(x−j+1)!)` | `Cc k` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
-/

namespace Rediscovery.V2.Summation

open Finset Polynomial

/-! ## The sums `S_x` and the two recursions -/

/-- **Notebook line 200 (scan).** "1ˣ + 2ˣ + 3ˣ + … + nˣ = S_x". -/
def S (x n : ℕ) : ℕ := ∑ k ∈ Finset.Ico 1 (n + 1), k ^ x

@[simp] theorem S_zero_right (x : ℕ) : S x 0 = 0 := by simp [S]

theorem S_succ (x n : ℕ) : S x (n + 1) = S x n + (n + 1) ^ x := by
  rw [S, S, Finset.sum_Ico_succ_top (by omega)]

/-- `S₀ = n` (the notebook's last term "− (−1)ˣ n" on the scan of page 9). -/
@[simp] theorem S_zero_left (n : ℕ) : S 0 n = n := by simp [S]

/-- For `n = 1`: `S_x = 1ˣ = 1` (line 208). -/
@[simp] theorem S_one_right (x : ℕ) : S x 1 = 1 := by simp [S]

theorem neg_one_pow_sub {R : Type*} [Ring R] {m i : ℕ} (h : i ≤ m) :
    (-1 : R) ^ (m - i) = (-1) ^ (m + i) := by
  have e : m + i = (m - i) + 2 * i := by omega
  rw [e, pow_add, pow_mul]
  simp

/-- **Notebook lines 318–323.** "(x+1)^{x+1} − x^{x+1} = ˣ⁺¹C₁ xˣ + ˣ⁺¹C₂ x^{x−1} + … + x⁰; … ; 2^{x+1} − 1 =
ˣ⁺¹C₁ 1ˣ + … + 1⁰. Adding, (n+1)^{x+1} − 1 = ˣ⁺¹C₁ S_x + ˣ⁺¹C₂ S_{x−1} + … + S₀." Known as Pascal's identity
(1654).

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook writes the binomial expansion of
`(k+1)^{x+1} − k^{x+1}` for `k = n, n−1, …, 1` and adds; here the adding is an induction on `n`.* -/
theorem pascal_sum (x n : ℕ) :
    (n + 1) ^ (x + 1) = 1 + ∑ i ∈ range (x + 1), (x + 1).choose i * S i n := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- (k+1)^{x+1} − k^{x+1} = Σ_{i ≤ x} C(x+1, i) kⁱ, with k = n + 1
    have hbin : (n + 1 + 1) ^ (x + 1)
        = ∑ i ∈ range (x + 1), (x + 1).choose i * (n + 1) ^ i + (n + 1) ^ (x + 1) := by
      rw [add_pow, Finset.sum_range_succ]
      simp [mul_comm]
    rw [hbin, ih]
    simp only [S_succ, mul_add, Finset.sum_add_distrib]
    ring

/-- **Notebook lines 203 and 294 ("We earlier knew"), before dividing by `x + 1`.** The companion of
`pascal_sum`, from `k^{x+1} − (k−1)^{x+1}`: `n^{x+1} = ˣ⁺¹C₁ S_x − ˣ⁺¹C₂ S_{x−1} + ˣ⁺¹C₃ S_{x−2} − … ± S₀`.

*Faithfulness: STATEMENT ONLY. The notebook states this recursion at the head of the section ("we earlier
knew") without deriving it. Proved here the way the notebook derives the other one (lines 318–323).* -/
theorem pascal_alt (x n : ℕ) :
    (n : ℤ) ^ (x + 1)
      = ∑ i ∈ range (x + 1), (-1) ^ (x + i) * ((x + 1).choose i : ℤ) * (S i n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hbin : (n : ℤ) ^ (x + 1) = ((n : ℤ) + 1) ^ (x + 1)
        - ∑ i ∈ range (x + 1), (-1) ^ (x + i) * ((x + 1).choose i : ℤ) * ((n : ℤ) + 1) ^ i := by
      have h : (n : ℤ) = ((n : ℤ) + 1) + (-1) := by ring
      have hs : ∑ i ∈ range (x + 1), ((n : ℤ) + 1) ^ i * (-1) ^ (x + 1 - i) * ((x + 1).choose i : ℤ)
          = -∑ i ∈ range (x + 1), (-1) ^ (x + i) * ((x + 1).choose i : ℤ) * ((n : ℤ) + 1) ^ i := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ x + 1 := by
          have := Finset.mem_range.mp hi
          omega
        rw [neg_one_pow_sub hi', show x + 1 + i = (x + i) + 1 by ring, pow_succ]
        ring
      conv_lhs => rw [h, add_pow, Finset.sum_range_succ, hs]
      simp
      ring
    simp only [S_succ, Nat.cast_add, Nat.cast_pow, Nat.cast_one, mul_add, Finset.sum_add_distrib]
    rw [← ih]
    linarith [hbin]

/-- **Notebook lines 200–203 (scan of page 8): the recursion.**
"S_x = [n^{x+1} + ˣ⁺¹C₂ S_{x−1} − ˣ⁺¹C₃ S_{x−2} + … − (−1)ˣ S₀] / (x+1)", multiplied through by `x + 1`.
The sign of the term in `S_i` is `−(−1)^{x+i}`: plus for `S_{x−1}`, minus for `S_{x−2}`, and `−(−1)ˣ` for
`S₀`, as on the page.

*Faithfulness: STATEMENT ONLY, as `pascal_alt` (it is that identity with the term in `S_x` taken to the
left).* -/
theorem recursion (x n : ℕ) :
    ((x : ℤ) + 1) * S x n
      = (n : ℤ) ^ (x + 1) - ∑ i ∈ range x, (-1) ^ (x + i) * ((x + 1).choose i : ℤ) * (S i n : ℤ) := by
  have h := pascal_alt x n
  rw [Finset.sum_range_succ] at h
  have h2 : (-1 : ℤ) ^ (x + x) = 1 := by
    rw [← two_mul, pow_mul]
    simp
  rw [h2, Nat.choose_succ_self_right] at h
  push_cast at h
  linarith

/-! ## Theorems 1 and 2 (lines 203–213) -/

/-- **Notebook lines 204–210, Theorem 1.** "If S_x = (a₀n^{x+1} + a₁nˣ + … + a_x n)/a_{x+1}, then
a₀ + a₁ + … + a_x = a_{x+1}. Proof: Let n = 1 … Now S_x = 1ˣ = 1 … Proved." Here `d` is the notebook's
`a_{x+1}`.

*Faithfulness: FAITHFUL.* -/
theorem theorem_1 (x : ℕ) (a : ℕ → ℚ) (d : ℚ)
    (h : ∀ n : ℕ, d * (S x n : ℚ) = ∑ i ∈ range (x + 1), a i * (n : ℚ) ^ (x + 1 - i)) :
    ∑ i ∈ range (x + 1), a i = d := by
  -- "Let n = 1"
  have h1 := h 1
  simp only [S_one_right, Nat.cast_one, mul_one, one_pow] at h1
  exact h1.symm

/-- **Notebook lines 212–213, Theorem 2.** "(x+1) = F(n^{x+1} + ˣ⁺¹C₂ S_{x−1} − ˣ⁺¹C₃ S_{x−2} + … (−1)ˣ S₀).
Proof: As S_x is a whole no., the above must be true."

*Faithfulness: FAITHFUL. By the recursion the bracket is `(x + 1) · S_x`.* -/
theorem theorem_2 (x n : ℕ) :
    ((x : ℤ) + 1) ∣ (n : ℤ) ^ (x + 1)
      - ∑ i ∈ range x, (-1) ^ (x + i) * ((x + 1).choose i : ℤ) * (S i n : ℤ) :=
  Dvd.intro _ (recursion x n)

/-! ## `S_x` as a polynomial in `n` -/

/-- `S_x` as a polynomial in `n` with rational coefficients, written with the library's Bernoulli numbers
(Faulhaber's formula, `sum_Ico_pow`). The notebook treats `S_x` as such a polynomial throughout
("algebraically") without constructing it. -/
noncomputable def P (x : ℕ) : ℚ[X] :=
  ∑ i ∈ range (x + 1), C (bernoulli' i * (x + 1).choose i / (x + 1)) * X ^ (x + 1 - i)

theorem P_eval (x n : ℕ) : (P x).eval (n : ℚ) = (S x n : ℚ) := by
  rw [P, eval_finsetSum, S]
  push_cast
  rw [sum_Ico_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

/-- Two polynomials with rational coefficients that agree at every whole number are equal. This is what
"algebraically" rests on: an identity between the sums for all `n` is an identity between polynomials. -/
theorem poly_ext {p q : ℚ[X]} (h : ∀ n : ℕ, p.eval (n : ℚ) = q.eval (n : ℚ)) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℚ)) Nat.cast_injective h

theorem P_zero : P 0 = X := by
  apply poly_ext
  intro n
  rw [P_eval]
  simp

/-- "We know, S₁ = n(n+1)/2" (line 216), in whole numbers. -/
theorem S_one_mul_two (n : ℕ) : S 1 n * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [S_succ, add_mul, ih]
    ring

/-- "S₂ = n(n+1)(2n+1)/(2·3)" (line 216), in whole numbers. -/
theorem S_two_mul_six (n : ℕ) : S 2 n * 6 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [S_succ, add_mul, ih]
    ring

theorem P_one : P 1 = C (1 / 2) * (X * (X + 1)) := by
  apply poly_ext
  intro n
  rw [P_eval]
  have h : ((S 1 n * 2 : ℕ) : ℚ) = ((n * (n + 1) : ℕ) : ℚ) := by rw [S_one_mul_two]
  push_cast at h
  simp only [eval_mul, eval_C, eval_X, eval_add, eval_one]
  linarith

theorem P_two : P 2 = C (1 / 6) * (X * (X + 1) * (C 2 * X + 1)) := by
  apply poly_ext
  intro n
  rw [P_eval]
  have h : ((S 2 n * 6 : ℕ) : ℚ) = ((n * (n + 1) * (2 * n + 1) : ℕ) : ℚ) := by rw [S_two_mul_six]
  push_cast at h
  simp only [eval_mul, eval_C, eval_X, eval_add, eval_one]
  linarith

/-- The recursion (`recursion`) as an identity between polynomials. -/
theorem P_recursion (x : ℕ) :
    C ((x : ℚ) + 1) * P x
      = X ^ (x + 1) - ∑ i ∈ range x, C ((-1) ^ (x + i) * ((x + 1).choose i : ℚ)) * P i := by
  apply poly_ext
  intro n
  simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_finsetSum, P_eval]
  have h := congrArg (Int.cast : ℤ → ℚ) (recursion x n)
  push_cast at h
  rw [h]

/-! ## Theorem 3 (lines 215–217 and the left-hand page of `diary2/page9.jpg`) -/

/-- **Notebook lines 215–217 and the page after them, Theorem 3.**
"n(n+1)/2 = F(S_x), x ≠ 0 (Algebraically). Proof: We know, S₁ = n(n+1)/2, S₂ = n(n+1)(2n+1)/(2·3). Let's
assume n(n+1)/2 = F(S_{x−1}, …, S₁); then
S_x = [n^{x+1} + ˣ⁺¹C₂ S_{x−1} − … ± S₁ − (−1)ˣ n]/(x+1)
    = [n^{x+1} − (−1)ˣ n + (n(n+1)/2) φ(n)]/(x+1)   (∵ Rest is a multiple of n(n+1)/2).
For x odd, (n^{x+1} + n)/(x+1) = n(n+1)(n^{x−1} − n^{x−2} + …)/(x+1) …
For x even = 2y, (n^{x+1} − n)/(x+1) = n(n^{2y} − 1)/(2y+1) = n(n+1)(n−1)(…)/(2y+1) …
∴ S_x is a multiple of n(n+1)/2 for all values of x when S_{x−1}, S_{x−2}, …, S₁ are the multiples of
n(n+1)/2. ∴ As S₁, S₂ are the multiples of n(n+1)/2, so do S₃, S₄ and others. Proved."

The statement is about polynomials in `n` (as numbers it is false: `S₂ = 5` and `n(n+1)/2 = 3` at `n = 2`),
which is what "(Algebraically)" says. `X (X + 1)` and `n(n+1)/2` differ by the constant `2`; see `theorem_3'`.

*Faithfulness: FAITHFUL, DETAIL ADDED. Strong induction on `x` through the recursion, with the notebook's
two cases for `n^{x+1} − (−1)ˣ n`. The detail added: that each `S_x` is a polynomial in `n` at all, which the
notebook takes for granted (it follows from the same recursion); here the polynomial `P x` comes from the
library's Faulhaber formula.* -/
theorem theorem_3 : ∀ x : ℕ, 1 ≤ x → (X * (X + 1) : ℚ[X]) ∣ P x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    have hrec := P_recursion x
    -- the last term of the recursion is −(−1)ˣ S₀ = −(−1)ˣ n
    have hsplit : ∑ i ∈ range x, C ((-1) ^ (x + i) * ((x + 1).choose i : ℚ)) * P i
        = C ((-1 : ℚ) ^ x) * X
          + ∑ i ∈ Finset.Ico 1 x, C ((-1) ^ (x + i) * ((x + 1).choose i : ℚ)) * P i := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      simp [P_zero]
    -- "Rest is a multiple of n(n+1)/2"
    have hrest : (X * (X + 1) : ℚ[X])
        ∣ ∑ i ∈ Finset.Ico 1 x, C ((-1) ^ (x + i) * ((x + 1).choose i : ℚ)) * P i :=
      Finset.dvd_sum fun i hi =>
        Dvd.dvd.mul_left (ih i (Finset.mem_Ico.mp hi).2 (Finset.mem_Ico.mp hi).1) _
    -- n^{x+1} − (−1)ˣ n is a multiple of n(n+1), in the notebook's two cases
    have hhead : (X * (X + 1) : ℚ[X]) ∣ X ^ (x + 1) - C ((-1 : ℚ) ^ x) * X := by
      rcases Nat.even_or_odd x with he | ho
      · -- "For x = even = 2y: n^{x+1} − n = n(n^{2y} − 1) = n(n+1)(n−1)(…)"
        obtain ⟨y, rfl⟩ := he
        have h1 : (X + 1 : ℚ[X]) ∣ X ^ (y + y) - 1 := by
          have h2 : (X + 1 : ℚ[X]) ∣ X ^ 2 - 1 := ⟨X - 1, by ring⟩
          have h3 := h2.trans (sub_dvd_pow_sub_pow (X ^ 2 : ℚ[X]) 1 y)
          rwa [one_pow, ← pow_mul, two_mul] at h3
        obtain ⟨g, hg⟩ := h1
        refine ⟨g, ?_⟩
        rw [Even.neg_one_pow ⟨y, rfl⟩, map_one, one_mul, pow_succ]
        linear_combination X * hg
      · -- "For x = odd: n^{x+1} + n = n(n+1)(n^{x−1} − n^{x−2} + …)"
        have h1 : (X + 1 : ℚ[X]) ∣ X ^ x + 1 ^ x := ho.add_dvd_pow_add_pow X 1
        obtain ⟨g, hg⟩ := h1
        refine ⟨g, ?_⟩
        rw [one_pow] at hg
        rw [ho.neg_one_pow, map_neg, map_one, pow_succ]
        linear_combination X * hg
    -- so (x+1) S_x is a multiple, and then S_x
    have hall : (X * (X + 1) : ℚ[X]) ∣ C ((x : ℚ) + 1) * P x := by
      rw [hrec, hsplit, ← sub_sub]
      exact dvd_sub hhead hrest
    have hx1 : ((x : ℚ) + 1) ≠ 0 := by positivity
    have hP : P x = C (((x : ℚ) + 1)⁻¹) * (C ((x : ℚ) + 1) * P x) := by
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hx1, C_1, one_mul]
    rw [hP]
    exact Dvd.dvd.mul_left hall _

/-- **Theorem 3 in the notebook's words:** `S_x` is an algebraic multiple of `n(n+1)/2 = S₁`. -/
theorem theorem_3' {x : ℕ} (hx : 1 ≤ x) : P 1 ∣ P x := by
  obtain ⟨g, hg⟩ := theorem_3 x hx
  refine ⟨C 2 * g, ?_⟩
  rw [hg, P_one, ← mul_assoc, mul_comm (C (1 / 2) * (X * (X + 1))) (C 2), ← mul_assoc, ← C_mul]
  norm_num

/-- A consequence used later (line 299, "∴ By factor theorem f(−1) = 0"): for `x ≥ 1` the polynomial `S_x`
vanishes at `n = −1` and at `n = 0`. -/
theorem P_eval_neg_one {x : ℕ} (hx : 1 ≤ x) : (P x).eval (-1) = 0 := by
  obtain ⟨g, hg⟩ := theorem_3 x hx
  rw [hg]
  simp

theorem P_eval_zero (x : ℕ) : (P x).eval 0 = 0 := by
  have h := P_eval x 0
  simpa using h

/-! ## The numerator polynomial `N_x` (lines 235–249) -/

/-- **Notebook lines 235–241.** "Numerator polynomial — It is the polynomial numerator of n in S_x when the
denominator is equal to (x+1)!. … It is denoted as N_x." So `N_x = (x+1)! · S_x`. -/
def N (x n : ℕ) : ℕ := (x + 1).factorial * S x n

/-- **Notebook lines 238–239.** "e.g. Num. Polynomial of S₃ = 6n⁴ + 12n³ + 6n²."

*Faithfulness: STATEMENT ONLY (an example; checked by induction on `n`).* -/
theorem N_three (n : ℕ) : N 3 n = 6 * n ^ 4 + 12 * n ^ 3 + 6 * n ^ 2 := by
  induction n with
  | zero => simp [N]
  | succ n ih =>
    have h : N 3 (n + 1) = N 3 n + 24 * (n + 1) ^ 3 := by
      simp only [N, S_succ, mul_add]
      rfl
    rw [h, ih]
    ring

/-- **Notebook lines 243–245 (scan of page 9), N-theorem 1.** "N_x in terms of N₀ to N_{x−1}:
= x!·n^{x+1} + ˣ⁺¹C₂ N_{x−1} − (x!/(x−1)!) ˣ⁺¹C₃ N_{x−2} + (x!/(x−2)!) ˣ⁺¹C₄ N_{x−3} − … − (−1)ˣ x! N₀."
The term in `N_i` has the coefficient `−(−1)^{x+i} · ˣ⁺¹C_i · x!/(i+1)!`.

*Faithfulness: STATEMENT ONLY. Stated without derivation; it is the recursion for `S_x` multiplied through
by `x!`.* -/
theorem N_recursion (x n : ℕ) :
    (N x n : ℤ) = x.factorial * (n : ℤ) ^ (x + 1)
      - ∑ i ∈ range x, (-1) ^ (x + i) * ((x + 1).choose i : ℤ)
          * ((x.factorial / (i + 1).factorial : ℕ) : ℤ) * (N i n : ℤ) := by
  have h := recursion x n
  have hN : (N x n : ℤ) = x.factorial * (((x : ℤ) + 1) * S x n) := by
    simp only [N, Nat.factorial_succ]
    push_cast
    ring
  rw [hN, h, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i + 1 ≤ x := by
    have := Finset.mem_range.mp hi
    omega
  have hdiv : ((x.factorial / (i + 1).factorial : ℕ) : ℤ) * ((i + 1).factorial : ℤ) = x.factorial := by
    exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial hi')
  simp only [N, Nat.cast_mul]
  linear_combination (-((-1) ^ (x + i) * ((x + 1).choose i : ℤ) * (S i n : ℤ))) * hdiv

/-- **Notebook lines 247–249, N-theorem 2.** "(x+1)! = F(N_x). Proof: As S_x is a whole no. it is always
true."

*Faithfulness: FAITHFUL.* -/
theorem factorial_dvd_N (x n : ℕ) : (x + 1).factorial ∣ N x n := Dvd.intro _ rfl

/-! ## The coefficients of `N_x` (lines 251–275) -/

/-- The coefficient `a_i` of `n^{x+1−i}` in `N_x` ("If N_x = a₀n^{x+1} + a₁nˣ + … + a_x n", line 251). -/
noncomputable def a (x i : ℕ) : ℚ :=
  (x + 1).factorial * (bernoulli' i * (x + 1).choose i / (x + 1))

theorem N_eq_poly (x n : ℕ) :
    ((x + 1).factorial : ℚ) * (S x n : ℚ) = ∑ i ∈ range (x + 1), a x i * (n : ℚ) ^ (x + 1 - i) := by
  rw [S]
  push_cast
  rw [sum_Ico_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [a]
  ring

/-- **Notebook line 306, (ii).** "a₀ + a₁ + a₂ + a₃ + … + a_x = (x+1)!": Theorem 1 applied to `N_x`.

*Faithfulness: FAITHFUL.* -/
theorem coeff_sum (x : ℕ) : ∑ i ∈ range (x + 1), a x i = (x + 1).factorial :=
  theorem_1 x (a x) _ (N_eq_poly x)

/-- **Notebook lines 255–257 and 274, N-theorem 4: the general coefficient.** In the notebook's form,
`a_j = x!(x+1)! / (C_{j+1} · (x−j+1)!)` with a constant `C_{j+1}` that does not depend on `x`. Here the
constant appears as its reciprocal `B_j / j!`, where `B_j` is the Bernoulli number (`bernoulli' j`, the
convention with `B₁ = +½`). That the same constant serves for every `x` is the fact the proof of "all odd
positioned coefficients are 0" (lines 313–316) relies on.

*Faithfulness: STATEMENT ONLY. The notebook gives the form of the coefficients without proof. Taken from
the library's form of Faulhaber's formula (`sum_Ico_pow`).* -/
theorem a_formula {x j : ℕ} (hj : j ≤ x + 1) :
    a x j = x.factorial * (x + 1).factorial / (x + 1 - j).factorial * (bernoulli' j / j.factorial) := by
  have hx1 : ((x : ℚ) + 1) ≠ 0 := by positivity
  have hf1 : (j.factorial : ℚ) ≠ 0 := by positivity
  have hf2 : ((x + 1 - j).factorial : ℚ) ≠ 0 := by positivity
  rw [a, Nat.cast_choose ℚ hj, Nat.factorial_succ]
  push_cast
  field_simp

/-- The notebook's constants `C_k` (lines 255–269): `C_k = (k−1)!/B_{k−1}`, so that
`a_j = x!(x+1)!/(C_{j+1}·(x−j+1)!)`. They are defined when `B_{k−1} ≠ 0`. -/
noncomputable def Cc (k : ℕ) : ℚ := (k - 1).factorial / bernoulli' (k - 1)

/-- **Notebook lines 256, 269 and 273–274.** The constants that can be read off the notebook: `C₁ = 1`
(from `a₀`), `C₂ = 2` ("C₂ is equal to 2"), `C₃ = 12` (from `a₂`), `C₅ = −720` ("C₅ is negative"; the 720
of line 274). -/
theorem Cc_values : Cc 1 = 1 ∧ Cc 2 = 2 ∧ Cc 3 = 12 ∧ Cc 5 = -720 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Cc]
  · simp [Cc, bernoulli'_one]
  · norm_num [Cc, bernoulli'_two, Nat.factorial]
  · norm_num [Cc, bernoulli'_four, Nat.factorial]

/-- **Notebook lines 256–257, N-theorem 4, in the notebook's form:**
"a_j = x!(x+1)!/(C_{j+1} · (x−j+1)!)", whenever the constant exists (`B_j ≠ 0`). -/
theorem a_eq_Cc {x j : ℕ} (hj : j ≤ x + 1) (hB : bernoulli' j ≠ 0) :
    a x j = x.factorial * (x + 1).factorial / (Cc (j + 1) * (x + 1 - j).factorial) := by
  have hf1 : (j.factorial : ℚ) ≠ 0 := by positivity
  have hf2 : ((x + 1 - j).factorial : ℚ) ≠ 0 := by positivity
  rw [a_formula hj, Cc, Nat.add_sub_cancel]
  field_simp

/-- **Notebook line 256.** "a₀ = x!(x+1)!/(1·(x+1)!)", that is `a₀ = x!`. -/
theorem a_zero (x : ℕ) : a x 0 = x.factorial := by
  have hf : ((x + 1).factorial : ℚ) ≠ 0 := by positivity
  rw [a_formula (Nat.zero_le _)]
  simp only [Nat.sub_zero, bernoulli'_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  field_simp

/-- **Notebook lines 256 and 311.** "a₁ = x!(x+1)!/(2·x!)", that is `a₁ = (x+1)!/2`. -/
theorem a_one (x : ℕ) : a x 1 = (x + 1).factorial / 2 := by
  have hf : (x.factorial : ℚ) ≠ 0 := by positivity
  rw [a_formula (by omega), bernoulli'_one]
  simp only [Nat.add_sub_cancel, Nat.factorial_one, Nat.cast_one, div_one]
  field_simp

/-- **Notebook lines 256 and 274.** "a₂ = x!(x+1)!/(12·(x−1)!)". -/
theorem a_two {x : ℕ} (hx : 1 ≤ x) :
    a x 2 = x.factorial * (x + 1).factorial / (12 * (x - 1).factorial) := by
  have hf : ((x - 1).factorial : ℚ) ≠ 0 := by positivity
  rw [a_formula (by omega), bernoulli'_two, show x + 1 - 2 = x - 1 by omega]
  norm_num [Nat.factorial]
  field_simp

/-- **Notebook line 274.** The fourth term of
"N_x = x!·n^{x+1} + ((x+1)!/2) nˣ + (x!(x+1)!/(12 (x−1)!)) n^{x−1} − (x!(x+1)!/(720 (x−3)!)) n^{x−3} + …":
`a₄ = −x!(x+1)!/(720·(x−3)!)` (and `a₃ = 0`, see `a_odd`). -/
theorem a_four {x : ℕ} (hx : 3 ≤ x) :
    a x 4 = -(x.factorial * (x + 1).factorial / (720 * (x - 3).factorial)) := by
  have hf : ((x - 3).factorial : ℚ) ≠ 0 := by positivity
  rw [a_formula (by omega), bernoulli'_four, show x + 1 - 4 = x - 3 by omega]
  norm_num [Nat.factorial]
  field_simp

/-- **Notebook lines 258–267.** "C_k = k!(k+1)!/((k+1)! − (a₀ + a₁ + … + a_{k−1}))" and the Note: the last
coefficient of `N_k` is "(k+1)! − (a₀ + … + a_{k−1})". By Theorem 1 the last coefficient of `N_k` is what is
left of `(k+1)!` after the others; by the general form it is `k!(k+1)!/C_{k+1}`. So each constant can be found
from the earlier ones.

*Faithfulness: FAITHFUL, DETAIL ADDED. From Theorem 1 and the general form, as the notebook indicates.* -/
theorem last_coeff (k : ℕ) :
    a k k = (k + 1).factorial - ∑ i ∈ range k, a k i ∧
      a k k = k.factorial * (k + 1).factorial * (bernoulli' k / k.factorial) := by
  constructor
  · have h := coeff_sum k
    rw [Finset.sum_range_succ] at h
    linarith
  · rw [a_formula (by omega)]
    simp

/-! ## "To prove that a₃, a₅, a₇, …, a_{2k+1} = 0" (lines 251–253 and 298–316) -/

/-- **Notebook lines 299–304, (i).** "We know n(n+1) = F(N_x) ⇒ n+1 = F(N_x) … ∴ By factor theorem
f(−1) = 0 ⇒ a₀(−1)^{x+1} + a₁(−1)ˣ + … + a_x(−1) = 0 [⇒] a₀ − a₁ + a₂ − a₃ + … + (−1)ˣ a_x = 0."

*Faithfulness: FAITHFUL. From Theorem 3 (`P_eval_neg_one`).* -/
theorem alternating_sum {x : ℕ} (hx : 1 ≤ x) : ∑ i ∈ range (x + 1), (-1) ^ i * a x i = 0 := by
  have h := P_eval_neg_one hx
  rw [P, eval_finsetSum] at h
  simp only [eval_mul, eval_C, eval_pow, eval_X] at h
  -- multiply by (x+1)! · (−1)^{x+1}
  have h2 : ∑ i ∈ range (x + 1), (-1) ^ i * a x i
      = (x + 1).factorial * (-1) ^ (x + 1)
        * ∑ i ∈ range (x + 1), bernoulli' i * ((x + 1).choose i : ℚ) / ((x : ℚ) + 1) * (-1) ^ (x + 1 - i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ x + 1 := by
      have := Finset.mem_range.mp hi
      omega
    have hsign : (-1 : ℚ) ^ (x + 1) * (-1) ^ (x + 1 - i) = (-1) ^ i := by
      rw [neg_one_pow_sub hi', ← pow_add, show x + 1 + (x + 1 + i) = 2 * (x + 1) + i by ring, pow_add,
        pow_mul]
      simp
    rw [a, ← hsign]
    ring
  rw [h2, h, mul_zero]

/-- **Notebook lines 308–310.** "Subtracting (i) from (ii), we get 2(a₁ + a₃ + …) = (x+1)!
⇒ a₁ + a₃ + a₅ + … = (x+1)!/2."

*Faithfulness: FAITHFUL.* -/
theorem odd_sum {x : ℕ} (hx : 1 ≤ x) :
    2 * ∑ i ∈ (range (x + 1)).filter Odd, a x i = (x + 1).factorial := by
  have h1 := alternating_sum hx
  have h2 := coeff_sum x
  have hterm : ∀ i, a x i - (-1) ^ i * a x i = if Odd i then 2 * a x i else 0 := by
    intro i
    rcases Nat.even_or_odd i with he | ho
    · have hno : ¬ Odd i := Nat.not_odd_iff_even.mpr he
      simp [he.neg_one_pow, hno]
    · simp only [ho.neg_one_pow, ho, ite_true]
      ring
  rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_congr rfl (fun i _ => hterm i),
    Finset.sum_sub_distrib, h1, h2, sub_zero]

/-- **Notebook line 311.** "Now, a₁ = (x+1)!/2 ∴ a₃ + a₅ + … = 0."

*Faithfulness: FAITHFUL.* -/
theorem odd_tail_sum {x : ℕ} (hx : 1 ≤ x) :
    ∑ i ∈ (range (x + 1)).filter (fun i => Odd i ∧ 3 ≤ i), a x i = 0 := by
  have h := odd_sum hx
  have hsplit : ∑ i ∈ (range (x + 1)).filter Odd, a x i
      = a x 1 + ∑ i ∈ (range (x + 1)).filter (fun i => Odd i ∧ 3 ≤ i), a x i := by
    rw [Finset.sum_filter, Finset.sum_filter]
    have h1 : a x 1 = ∑ i ∈ range (x + 1), if i = 1 then a x i else 0 := by
      have hmem : (1 : ℕ) ∈ range (x + 1) := Finset.mem_range.mpr (by omega)
      simp [Finset.sum_ite_eq', hmem]
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi1 : i = 1
    · subst hi1
      simp
    · by_cases ho : Odd i
      · have h3 : 3 ≤ i := by
          obtain ⟨m, rfl⟩ := ho
          omega
        simp [ho, h3, hi1]
      · simp [ho, hi1]
  rw [hsplit, a_one] at h
  linarith

/-- **Notebook lines 313–316 and N-theorem 3 (lines 251–253).** "For x = 3, a₃ = 0. For x = 5,
a₃ + a₅ = 0 ⇒ a₅ = 0 (∵ a₃ = 0). Similarly, all odd positioned coefficients are 0 (except a₁)." In modern
terms: the Bernoulli numbers `B₃, B₅, B₇, …` vanish (`bernoulli'_odd_eq_zero` in the library, which is not
used here).

**GAP IN THE NOTEBOOK.** "a₅ = 0 (∵ a₃ = 0)" uses, for `x = 5`, that `a₃ = 0`, which was found for
`x = 3`. The coefficients depend on `x`: the `a₃` of `N₅` is not the `a₃` of `N₃`. The step is right only
because `a_j` is `x!(x+1)!/(x−j+1)!` times a constant that does not depend on `x` (N-theorem 4, which the
notebook states and does not prove). With that, the argument is complete.

*Faithfulness: GAP FILLED. The notebook's induction, step by step; the form of the coefficients it needs
(`a_formula`) is taken from the library's Faulhaber formula.* -/
theorem bernoulli_odd_zero : ∀ p : ℕ, Odd p → 3 ≤ p → bernoulli' p = 0 := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hodd h3
    -- "a₃ + a₅ + … = 0" for x = p; all the terms before the last are 0 by the earlier cases
    have h := odd_tail_sum (x := p) (by omega)
    have hmem : p ∈ (range (p + 1)).filter (fun i => Odd i ∧ 3 ≤ i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hodd, h3⟩
    rw [Finset.sum_eq_single_of_mem p hmem] at h
    · -- the last coefficient a_p of N_p is (p+1)! · B_p
      have hf : ((p + 1).factorial : ℚ) ≠ 0 := by positivity
      have hp1 : ((p : ℚ) + 1) ≠ 0 := by positivity
      rw [a, Nat.choose_succ_self_right] at h
      push_cast at h
      have h' : ((p + 1).factorial : ℚ) * bernoulli' p = 0 := by
        rw [← h]
        field_simp
      exact (mul_eq_zero.mp h').resolve_left hf
    · intro i hi hne
      obtain ⟨hr, ho, hi3⟩ := Finset.mem_filter.mp hi
      have hlt : i < p := by
        have := Finset.mem_range.mp hr
        omega
      rw [a, ih i hlt ho hi3]
      simp

/-- **Notebook lines 251–253 and 315–316, N-theorem 3.** "If N_x = a₀n^{x+1} + a₁nˣ + … + a_x n, then
a_p = 0, where p is odd (Except a₁)."

*Faithfulness: GAP FILLED, as `bernoulli_odd_zero`.* -/
theorem a_odd (x : ℕ) {p : ℕ} (hodd : Odd p) (h3 : 3 ≤ p) : a x p = 0 := by
  rw [a, bernoulli_odd_zero p hodd h3]
  simp

/-! ## The common factor `F_x` (lines 286–289) -/

/-- **Notebook lines 286–289.** "Common Factor: If N_x = a₀n^{x+1} + a₁nˣ + … + a_x n, then
HCF(a₀, a₁, a₂, …, a_x) is known as the common factor of N_x. It is denoted as F_x. F_x is always a factor of
(x+1)!." The HCF of the coefficients divides their sum, which is `(x+1)!` by Theorem 1.

The notebook takes for granted that the coefficients `a_i` are whole numbers. That is true but not obvious
(it needs the denominators of the Bernoulli numbers, the von Staudt–Clausen theorem), and it is not proved
here: the statement below assumes whole numbers `b i` equal to the `a_i`.

*Faithfulness: STATEMENT ONLY. No proof in the notebook.* -/
theorem common_factor_dvd (x : ℕ) (b : ℕ → ℤ) (hb : ∀ i ∈ range (x + 1), (b i : ℚ) = a x i) :
    (range (x + 1)).gcd b ∣ ((x + 1).factorial : ℤ) := by
  have hsum : ∑ i ∈ range (x + 1), b i = ((x + 1).factorial : ℤ) := by
    have h := coeff_sum x
    rw [← Finset.sum_congr rfl hb] at h
    exact_mod_cast h
  rw [← hsum]
  exact Finset.dvd_sum fun i hi => Finset.gcd_dvd hi

/-! ## "Another form of S_n" (lines 290–296 and 323–324) -/

/-- **Notebook lines 291 and 324.** "S_x = [(n+1)^{x+1} − 1 − (ˣ⁺¹C₂ S_{x−1} + ˣ⁺¹C₃ S_{x−2} + … + S₀)]/(x+1)":
the second recursion, with all signs plus.

*Faithfulness: FAITHFUL. It is `pascal_sum` with the term in `S_x` taken out.* -/
theorem another_form (x n : ℕ) :
    ((x : ℤ) + 1) * S x n
      = ((n : ℤ) + 1) ^ (x + 1) - 1 - ∑ i ∈ range x, ((x + 1).choose i : ℤ) * (S i n : ℤ) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (pascal_sum x n)
  rw [Finset.sum_range_succ, Nat.choose_succ_self_right] at h
  push_cast at h
  linarith

/-- **Notebook lines 295–296.** "Adding (i) and (ii), we get" a recursion through every second sum only:
`2(x+1) S_x = n^{x+1} + (n+1)^{x+1} − 1 − 2(ˣ⁺¹C₃ S_{x−2} + ˣ⁺¹C₅ S_{x−4} + …)`.

What adding the two recursions gives is proved here.

*Faithfulness: FAITHFUL (the page's own step: add the two forms).* -/
theorem sum_of_forms (x n : ℕ) :
    2 * ((x : ℤ) + 1) * S x n
      = (n : ℤ) ^ (x + 1) + ((n : ℤ) + 1) ^ (x + 1) - 1
        - 2 * ∑ i ∈ (range x).filter (fun i => Even (x + i)), ((x + 1).choose i : ℤ) * (S i n : ℤ) := by
  have h1 := recursion x n
  have h2 := another_form x n
  have hterm : ∀ i, (-1 : ℤ) ^ (x + i) * ((x + 1).choose i : ℤ) * (S i n : ℤ)
      + ((x + 1).choose i : ℤ) * (S i n : ℤ)
      = if Even (x + i) then 2 * (((x + 1).choose i : ℤ) * (S i n : ℤ)) else 0 := by
    intro i
    rcases Nat.even_or_odd (x + i) with he | ho
    · simp only [he.neg_one_pow, he, ite_true]
      ring
    · have hne : ¬ Even (x + i) := Nat.not_even_iff_odd.mpr ho
      simp [ho.neg_one_pow, hne]
  have hsum : 2 * ∑ i ∈ (range x).filter (fun i => Even (x + i)), ((x + 1).choose i : ℤ) * (S i n : ℤ)
      = ∑ i ∈ range x, (-1 : ℤ) ^ (x + i) * ((x + 1).choose i : ℤ) * (S i n : ℤ)
        + ∑ i ∈ range x, ((x + 1).choose i : ℤ) * (S i n : ℤ) := by
    rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (hterm i).symm
  rw [hsum]
  linarith

/-! ## Theorems 4 and 5, and N-theorems 6–8 (lines 231–233 and 277–279)

Stated in the notebook without proof. They are Faulhaber's observations (1631): `S_x` for odd `x ≥ 3` is a
multiple of `S₁²`, and for even `x` of `S₂`. Proved here from the library's Bernoulli polynomials (the
reflection formula `B_k(1 − t) = (−1)ᵏ B_k(t)` and the derivative `B_k′ = k B_{k−1}`), together with the
notebook's own Theorem 3 and its result that the odd Bernoulli numbers vanish. -/

/-- `S_x` through the Bernoulli polynomial `B_{x+1}`: `S_x(n) = (B_{x+1}(n+1) − B_{x+1})/(x+1)`, as an
identity between polynomials. A bridge to the library. -/
theorem P_eq_bernoulli {x : ℕ} (hx : 1 ≤ x) :
    P x = C (((x : ℚ) + 1)⁻¹)
      * ((Polynomial.bernoulli (x + 1)).comp (X + 1) - C (_root_.bernoulli (x + 1))) := by
  apply poly_ext
  intro n
  rw [P_eval]
  simp only [eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, eval_one]
  have h := Polynomial.bernoulli_succ_eval (n + 1) x
  have hS : ∑ k ∈ range (n + 1), (k : ℚ) ^ x = (S x n : ℚ) := by
    rw [S, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    push_cast
    simp [zero_pow (by omega : x ≠ 0)]
  rw [hS] at h
  push_cast at h
  rw [h]
  have hx1 : ((x : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- `B_k(1/2) = 0` for odd `k`, from the reflection formula. -/
theorem bernoulli_poly_half {k : ℕ} (hk : Odd k) : (Polynomial.bernoulli k).eval (1 / 2) = 0 := by
  have h := Polynomial.bernoulli_eval_one_sub k (1 / 2)
  rw [show (1 : ℚ) - 1 / 2 = 1 / 2 by norm_num, hk.neg_one_pow] at h
  linarith

/-- For even `x ≥ 2` the polynomial `S_x` vanishes at `n = −1/2`: it has the factor `2n + 1`. -/
theorem P_eval_neg_half {x : ℕ} (hx : 2 ≤ x) (he : Even x) : (P x).eval (-1 / 2) = 0 := by
  rw [P_eq_bernoulli (by omega)]
  simp only [eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, eval_one]
  rw [show (-1 / 2 : ℚ) + 1 = 1 / 2 by norm_num, bernoulli_poly_half he.add_one,
    bernoulli_eq_bernoulli'_of_ne_one (by omega), bernoulli_odd_zero (x + 1) he.add_one (by omega)]
  simp

/-- **Notebook line 233, Theorem 5.** "S_x where x is even is a algebraic multiple of S₂."
Known (Faulhaber 1631).

*Faithfulness: STATEMENT ONLY. No proof in the notebook.* -/
theorem theorem_5 {x : ℕ} (hx : 2 ≤ x) (he : Even x) : P 2 ∣ P x := by
  obtain ⟨g, hg⟩ := theorem_3 x (by omega)
  have h0 := P_eval_neg_half hx he
  rw [hg] at h0
  simp only [eval_mul, eval_X, eval_add, eval_one] at h0
  have hg0 : g.eval (-1 / 2) = 0 := by
    have hne : (-1 / 2 : ℚ) * (-1 / 2 + 1) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp h0).resolve_left hne
  obtain ⟨k, hk⟩ := Polynomial.dvd_iff_isRoot.mpr (show g.IsRoot (-1 / 2) from hg0)
  refine ⟨C 3 * k, ?_⟩
  have h1 : (C (2 : ℚ) * X + 1) = C 2 * (X - C (-1 / 2 : ℚ)) := by
    rw [mul_sub, ← C_mul]
    norm_num
  have h2 : C (1 / 6 : ℚ) * C 2 * C 3 = 1 := by
    rw [← C_mul, ← C_mul]
    norm_num
  rw [hg, hk, P_two, h1]
  linear_combination (-(X * (X + 1) * (X - C (-1 / 2 : ℚ)) * k)) * h2

/-- The derivative of the polynomial `S_x` is `B_x(n + 1)`. -/
theorem derivative_P {x : ℕ} (hx : 1 ≤ x) :
    derivative (P x) = (Polynomial.bernoulli x).comp (X + 1) := by
  have hx1 : ((x : ℚ) + 1) ≠ 0 := by positivity
  have hc : C (((x : ℚ) + 1)⁻¹) * ((x + 1 : ℕ) : ℚ[X]) = 1 := by
    rw [← C_eq_natCast, ← C_mul]
    push_cast
    rw [inv_mul_cancel₀ hx1, C_1]
  rw [P_eq_bernoulli hx, derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
    derivative_C, sub_zero, derivative_comp, Polynomial.derivative_bernoulli]
  simp only [derivative_add, derivative_X, derivative_one, add_zero, one_mul, Nat.add_sub_cancel,
    mul_comp, natCast_comp]
  rw [← mul_assoc, hc, one_mul]

/-- **Notebook lines 231–232 (scan of page 9), Theorem 4.** "S_x where x is odd and greater than 1 is a
algebraic multiple of n²(n+1)²/4, {S₃}, (S₁)²." Known (Faulhaber 1631). `(X (X + 1))²` is `4 S₁²`.

*Faithfulness: STATEMENT ONLY. No proof in the notebook. Proved here: the derivative of `S_x` at `n = 0`
and at `n = −1` is the Bernoulli number `B_x`, which is 0 for odd `x ≥ 3` (the notebook's own result
`bernoulli_odd_zero`), so the roots `0` and `−1` of Theorem 3 are double.* -/
theorem theorem_4 {x : ℕ} (hx : 3 ≤ x) (ho : Odd x) : ((X * (X + 1)) ^ 2 : ℚ[X]) ∣ P x := by
  obtain ⟨g, hg⟩ := theorem_3 x (by omega)
  have hB : bernoulli' x = 0 := bernoulli_odd_zero x ho hx
  have hd := derivative_P (x := x) (by omega)
  rw [hg] at hd
  have e0 := congrArg (eval (0 : ℚ)) hd
  have e1 := congrArg (eval (-1 : ℚ)) hd
  simp only [derivative_mul, derivative_add, derivative_X, derivative_one, eval_add, eval_mul, eval_X,
    eval_one, eval_comp, add_zero, mul_zero, zero_mul, zero_add, one_mul, mul_one, neg_add_cancel,
    Polynomial.bernoulli_eval_one, Polynomial.bernoulli_eval_zero, hB,
    bernoulli_eq_bernoulli'_of_ne_one (show x ≠ 1 by omega)] at e0 e1
  -- g vanishes at 0 and at −1
  have hg0 : g.eval 0 = 0 := by linarith
  have hg1 : g.eval (-1) = 0 := by linarith
  obtain ⟨k, hk⟩ := Polynomial.dvd_iff_isRoot.mpr (show g.IsRoot 0 from hg0)
  rw [C_0, sub_zero] at hk
  have hk1 : k.eval (-1) = 0 := by
    rw [hk] at hg1
    simp only [eval_mul, eval_X] at hg1
    linarith
  obtain ⟨m, hm⟩ := Polynomial.dvd_iff_isRoot.mpr (show k.IsRoot (-1) from hk1)
  refine ⟨m, ?_⟩
  rw [hg, hk, hm, show (X - C (-1 : ℚ)) = X + 1 by rw [C_neg, C_1]; ring]
  ring

/-- The numerator polynomial `N_x = (x+1)! · S_x` as a polynomial in `n`. -/
noncomputable def NP (x : ℕ) : ℚ[X] := C ((x + 1).factorial : ℚ) * P x

theorem NP_eval (x n : ℕ) : (NP x).eval (n : ℚ) = (N x n : ℚ) := by
  rw [NP, eval_mul, eval_C, P_eval, N]
  push_cast
  ring

/-- **Notebook line 279, N-theorem 8.** "(n² + n) is a factor of N_x, for all values of x > 0."

*Faithfulness: FAITHFUL. It is Theorem 3 for `N_x` (line 299 quotes it: "We know n(n+1) = F(N_x)").* -/
theorem N_theorem_8 {x : ℕ} (hx : 1 ≤ x) : (X ^ 2 + X : ℚ[X]) ∣ NP x := by
  rw [show (X ^ 2 + X : ℚ[X]) = X * (X + 1) by ring]
  exact Dvd.dvd.mul_left (theorem_3 x hx) _

/-- **Notebook line 277, N-theorem 6.** In that form it is a special case of N-theorem 8. By Theorem 4 the
square `(n² + n)²` is a factor, which is what the page says.

*Faithfulness: STATEMENT ONLY (the stronger statement with the square).* -/
theorem N_theorem_6 {x : ℕ} (hx : 3 ≤ x) (ho : Odd x) : ((X ^ 2 + X) ^ 2 : ℚ[X]) ∣ NP x := by
  rw [show (X ^ 2 + X : ℚ[X]) = X * (X + 1) by ring]
  exact Dvd.dvd.mul_left (theorem_4 hx ho) _

/-- **Notebook line 278, N-theorem 7.** "(2n³ + 3n² + n) is a factor of N_x, where x is even."
(`2n³ + 3n² + n = n(n+1)(2n+1) = 6 S₂`; for `x ≥ 2`.)

*Faithfulness: STATEMENT ONLY. It is Theorem 5 for `N_x`.* -/
theorem N_theorem_7 {x : ℕ} (hx : 2 ≤ x) (he : Even x) :
    (C 2 * X ^ 3 + C 3 * X ^ 2 + X : ℚ[X]) ∣ NP x := by
  obtain ⟨g, hg⟩ := theorem_5 hx he
  refine ⟨C ((x + 1).factorial : ℚ) * C (1 / 6) * g, ?_⟩
  rw [NP, hg, P_two]
  have h23 : (C (2 : ℚ) * X ^ 3 + C 3 * X ^ 2 + X) = X * (X + 1) * (C 2 * X + 1) := by
    have : (C (3 : ℚ)) = C 2 + 1 := by rw [← C_1, ← C_add]; norm_num
    rw [this]
    ring
  rw [h23]
  ring

/-! ## The sign of the constants `C_x` (lines 271–273) and their size (lines 280–281) -/

/-- The sign of the Bernoulli numbers of even index: `(−1)^{m+1} B_{2m} > 0` for `m ≥ 1`. Classical
(Euler). From the library's value of `ζ(2m)`, a sum of positive terms. -/
theorem bernoulli_even_sign {m : ℕ} (hm : m ≠ 0) : 0 < (-1 : ℚ) ^ (m + 1) * bernoulli' (2 * m) := by
  have h := hasSum_zeta_nat hm
  have hpos : (1 : ℝ) ≤ (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m)
      * (_root_.bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) := by
    have h1 := sum_le_hasSum {1} (fun i _ => by positivity) h
    simpa using h1
  rw [bernoulli_eq_bernoulli'_of_ne_one (by omega)] at hpos
  by_contra hneg
  rw [not_lt] at hneg
  have hneg' : (-1 : ℝ) ^ (m + 1) * (bernoulli' (2 * m) : ℝ) ≤ 0 := by exact_mod_cast hneg
  have hp : (0 : ℝ) < (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) / ((2 * m).factorial : ℝ) := by
    positivity
  have hle : (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m)
      * (bernoulli' (2 * m) : ℝ) / ((2 * m).factorial : ℝ) ≤ 0 := by
    have e : (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m)
        * (bernoulli' (2 * m) : ℝ) / ((2 * m).factorial : ℝ)
        = ((-1 : ℝ) ^ (m + 1) * (bernoulli' (2 * m) : ℝ))
          * ((2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) / ((2 * m).factorial : ℝ)) := by ring
    rw [e]
    exact mul_nonpos_of_nonpos_of_nonneg hneg' hp.le
  linarith

/-- The sign of the notebook's constants: `(−1)^{m+1} C_{2m+1} > 0`. -/
theorem Cc_sign {m : ℕ} (hm : m ≠ 0) : 0 < (-1 : ℚ) ^ (m + 1) * Cc (2 * m + 1) := by
  have hB := bernoulli_even_sign hm
  have hBne : bernoulli' (2 * m) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hB
    exact lt_irrefl _ hB
  have hs : ((-1 : ℚ) ^ (m + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    simp
  have e : (-1 : ℚ) ^ (m + 1) * Cc (2 * m + 1)
      = (2 * m).factorial / ((-1 : ℚ) ^ (m + 1) * bernoulli' (2 * m)) := by
    rw [Cc, Nat.add_sub_cancel, eq_div_iff hB.ne']
    have e1 : (-1 : ℚ) ^ (m + 1) * (((2 * m).factorial : ℚ) / bernoulli' (2 * m))
        * ((-1) ^ (m + 1) * bernoulli' (2 * m))
        = ((-1 : ℚ) ^ (m + 1)) ^ 2 * ((2 * m).factorial : ℚ) * (bernoulli' (2 * m) / bernoulli' (2 * m)) := by
      ring
    rw [e1, hs, div_self hBne]
    ring
  rw [e]
  exact div_pos (by positivity) hB

/-- **Notebook lines 271–273, N-theorem 5.** "If x is odd, and 4 = F(x−1), then C_x is negative, else it is
positive (when 4 = F(x+1)). e.g. C₅ is negative, C₇ is positive." In modern terms: the Bernoulli numbers
`B₂, B₄, B₆, …` alternate in sign. True for odd `x ≥ 3`; for `x = 1` the rule would make `C₁ = 1` negative.

*Faithfulness: STATEMENT ONLY. The notebook gives the rule and two examples. Proved from the value of
`ζ(2m)` in the library.* -/
theorem N_theorem_5 {x : ℕ} (ho : Odd x) (h3 : 3 ≤ x) :
    (4 ∣ x - 1 → Cc x < 0) ∧ (4 ∣ x + 1 → 0 < Cc x) := by
  obtain ⟨m, rfl⟩ := ho
  have hm : m ≠ 0 := by omega
  have h := Cc_sign hm
  constructor
  · intro h4
    have hme : Even m := by
      obtain ⟨c, hc⟩ := h4
      exact ⟨c, by omega⟩
    rw [hme.add_one.neg_one_pow] at h
    linarith
  · intro h4
    have hmo : Odd m := by
      obtain ⟨c, hc⟩ := h4
      exact ⟨c - 1, by omega⟩
    rw [hmo.add_one.neg_one_pow] at h
    linarith

/-- **Notebook lines 280–281, N-theorem 9.** "C_x is always less than or equal to (x+1)!, and greater than
1: 1 < C_x ≤ (x+1)!." As written it contradicts N-theorem 5, by which `C₅` is negative (`C₅ = −720`). In
absolute value it holds in the cases checked here (`C₂ = 2 ≤ 3!`, `C₃ = 12 ≤ 4!`, `|C₅| = 720 = 6!`, with
equality in the last). The general statement `1 < |C_x| ≤ (x+1)!`, which is a bound on the size of the
Bernoulli numbers, is not proved here.

*Faithfulness: NOT FORMALIZED in general; these are the small cases.* -/
theorem N_theorem_9_small :
    (1 < Cc 2 ∧ Cc 2 ≤ (3 : ℕ).factorial) ∧ (1 < Cc 3 ∧ Cc 3 ≤ (4 : ℕ).factorial) ∧
      ¬ (1 < Cc 5) ∧ |Cc 5| = (6 : ℕ).factorial := by
  obtain ⟨-, h2, h3, h5⟩ := Cc_values
  rw [h2, h3, h5]
  norm_num [Nat.factorial]

/-- **N-theorem 9 as the page has it**: "C_x is always less than or equal to ⌊x+1, and greater than ⌊x. ∴ ⌊x <
C_x ≤ ⌊x+1." The small cases: true for `C₃ = 12`; for `C₅ = −720` only in absolute value; and `C₂ = 2` is not
greater than `2!`.

*Faithfulness: NOT FORMALIZED in general; these are the small cases.* -/
theorem N_theorem_9_page_small :
    ((3 : ℕ).factorial < Cc 3 ∧ Cc 3 ≤ (4 : ℕ).factorial) ∧ ¬ ((5 : ℕ).factorial < Cc 5) ∧
      ((5 : ℕ).factorial < |Cc 5| ∧ |Cc 5| ≤ (6 : ℕ).factorial) ∧ ¬ ((2 : ℕ).factorial < Cc 2) := by
  obtain ⟨-, h2, h3, h5⟩ := Cc_values
  rw [h2, h3, h5]
  norm_num [Nat.factorial]

end Rediscovery.V2.Summation
