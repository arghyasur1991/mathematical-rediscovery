import Rediscovery.Volume1.Ch6_Defs

/-!
# Volume 1, Chapter 7 (Generalization of Fibonacci series): shared definitions

Diary: `diary/volume_1/math_research_diary.md`, §7.1 (lines 2652–2670, page 83) and the definition of `G` in
§7.2 (lines 2675–2695, page 84).

This file holds what every section of the chapter needs: the diary's general series, its continuation to
negative indices, and the constant `G`. Each is defined the way the diary defines it, with bridge lemmas to the
Fibonacci series of Chapter 6 (the case `a = b = 1`) and to the library.

| Diary | Meaning | Lean |
|---|---|---|
| `a`, `b` | the "first generator" and "second generator": the two coefficients of the rule | `a b : R` |
| `F_n`, `n` a whole number | the general series: `F_0 = 0`, `F_1 = b`, `F_m = a F_{m−1} + b F_{m−2}` | `GF a b n` |
| `F_n / b` | the same series divided by `b` (it appears as `F_n/b` in the power rule and in (xvi)) | `GU a b n` |
| `F_{−n}` | the backward terms, from `F_m = (F_{m+2} − a F_{m+1})/b` | `GFneg a b n` |
| `F_n`, `n` any integer | the series with any integer index | `GFz a b n` |
| `G` | `(a + √(a² + 4b))/2` | `G a b` |

**The letters `a`, `b` are not those of Chapter 6.** In §6.1 `ᵃ_bF_n` is the series with *first two terms* `a`
and `b` and the plain rule "sum of the preceding two" (`Ch6.FSeries a b`). Here the first two terms are always
`0` and `b`, and `a`, `b` are the *coefficients* of the rule.

**In modern terms.** `F_n = b · U_n(P, Q)` where `U_n(P, Q)` is the Lucas sequence of the first kind with
`P = a`, `Q = −b` (`U_0 = 0`, `U_1 = 1`, `U_n = P U_{n−1} − Q U_{n−2}`); `GU a b` is `U_n(a, −b)` itself.
`G` is a root of the characteristic equation `x² = a x + b`. The library has no Lucas sequences; the bridge
is to its linear recurrences (`GF_isSolution`).

**Where the numbers live.** The diary takes "(a, b) ∈ R" (real numbers). The whole-number-index series needs
only addition and multiplication, so `GF` is defined over any semiring: the same definition serves real,
whole-number and modular arithmetic (`map_GF`). Negative indices need division by `b`, so `GFz` is defined
over a field, and its rule needs `b ≠ 0` (the diary: "We'll consider b to non-zero in this chapter").
-/

namespace Rediscovery.V1.Ch7

/-! ## §7.1: the general series -/

/-- **Diary lines 2658–2661 (page 83).** "Now in this chapter, we shall define a more general series such
that F_0 = 0, F_1 = b and F_m = a F_{m−1} + b F_{m−2}, m > 1, where (a, b) ∈ R and m ∈ Z."
`GF a b n` is the diary's `F_n` for a whole number `n`.

The modern name: `b` times the Lucas sequence `U_n(a, −b)`. -/
def GF {R : Type*} [Semiring R] (a b : R) : ℕ → R
  | 0 => 0
  | 1 => b
  | (n + 2) => a * GF a b (n + 1) + b * GF a b n

/-- The series `F_n / b`, defined without a division: `0, 1, a, a² + b, …`, with the same rule. The diary
writes it as `F_n/b` (the power rule, line 2698) and as the bracket of (xvi), "F_m = b(a^{m−1} + …)"
(line 2941). It is the Lucas sequence `U_n(a, −b)`. See `GF_eq_mul_GU`. -/
def GU {R : Type*} [Semiring R] (a b : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | (n + 2) => a * GU a b (n + 1) + b * GU a b n

section Semiring

variable {R : Type*} [Semiring R] (a b : R)

/-- **Diary line 2659.** `F_0 = 0`. -/
@[simp] theorem GF_zero : GF a b 0 = 0 := rfl

/-- **Diary line 2659.** `F_1 = b`. -/
@[simp] theorem GF_one : GF a b 1 = b := rfl

/-- **Diary line 2659.** The rule of the series: `F_{n+2} = a F_{n+1} + b F_n`. -/
theorem GF_add_two (n : ℕ) : GF a b (n + 2) = a * GF a b (n + 1) + b * GF a b n := rfl

/-- `F_2 = ab`. (Used by the diary on page 89: "If k = 2 … F_2 = …".) -/
@[simp] theorem GF_two : GF a b 2 = a * b := by simp [GF_add_two]

@[simp] theorem GU_zero : GU a b 0 = 0 := rfl
@[simp] theorem GU_one : GU a b 1 = 1 := rfl
theorem GU_add_two (n : ℕ) : GU a b (n + 2) = a * GU a b (n + 1) + b * GU a b n := rfl
@[simp] theorem GU_two : GU a b 2 = a := by simp [GU_add_two]

/-- **Diary line 2663 (page 83).** "If b = 0, all the terms are 0."

*Faithfulness: STATEMENT ONLY. The diary states it without proof; it is immediate from the rule, by
induction.* -/
theorem GF_b_zero (n : ℕ) : GF a 0 n = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h0 h1 => rw [GF_add_two, h0, h1]; simp

/-- **Diary lines 2663–2664 (page 83).** "If a = 0, b ≠ 0 then the series is 0, b, 0, b², 0, b³, …": the
terms with even index are `0`. (`b ≠ 0` is not needed.)

*Faithfulness: STATEMENT ONLY. Stated here without proof; proved from the rule by induction. The diary
derives it later, in §7.4 (1), from equations (iii) and (iv): see `Ch7_Sec4_Analysis`.* -/
theorem GF_a_zero_even (n : ℕ) : GF 0 b (2 * n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, GF_add_two, ih]
    simp

/-- **Diary lines 2663–2664 (page 83).** "… 0, b, 0, b², 0, b³, …": the term with index `2n + 1` is
`b^{n+1}`.

*Faithfulness: STATEMENT ONLY, as for `GF_a_zero_even`.* -/
theorem GF_a_zero_odd (n : ℕ) : GF 0 b (2 * n + 1) = b ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, GF_add_two, ih, pow_succ' b (n + 1)]
    simp

/-- A ring homomorphism carries the series for `a, b` to the series for the images of `a, b`. This is what
lets one definition serve real numbers, whole numbers and remainders. -/
theorem map_GF {S : Type*} [Semiring S] (f : R →+* S) (n : ℕ) : f (GF a b n) = GF (f a) (f b) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h0 h1 => rw [GF_add_two, GF_add_two, map_add, map_mul, map_mul, h0, h1]

theorem map_GU {S : Type*} [Semiring S] (f : R →+* S) (n : ℕ) : f (GU a b n) = GU (f a) (f b) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h0 h1 => rw [GU_add_two, GU_add_two, map_add, map_mul, map_mul, h0, h1]

/-- **Bridge to the library, any semiring.** With `a = b = 1` the series is the Fibonacci sequence. -/
theorem GF_one_one_eq_fib (n : ℕ) : GF (1 : R) 1 n = (Nat.fib n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h0 h1 =>
    rw [GF_add_two, h0, h1, Nat.fib_add_two]
    push_cast
    rw [one_mul, one_mul, add_comm]

end Semiring

/-- **Diary line 2662 (page 83).** "Obviously, if a = b = 1, then the series is the general fibonacci
series. Thus fibonacci series is a special case of this general series." Bridge to Chapter 6: `GF 1 1 n` is
the diary's `F_n` of Chapter 6 (`Ch6.F n`), with the same numbering.

*Faithfulness: FAITHFUL. Same first two terms, same rule.* -/
theorem GF_one_one (n : ℕ) : GF (1 : ℕ) 1 n = Ch6.F n := by
  rw [GF_one_one_eq_fib, Ch6.F_eq_fib, Nat.cast_id]

section CommSemiring

variable {R : Type*} [CommSemiring R] (a b : R)

/-- `F_n = b · (F_n / b)`: the series is `b` times the series `GU`. So for whole numbers `a`, `b` every
term is divisible by `b` (the diary's first remark in §7.4, line 2959). -/
theorem GF_eq_mul_GU (n : ℕ) : GF a b n = b * GU a b n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h0 h1 =>
    rw [GF_add_two, GU_add_two, h0, h1]
    ring

/-- The rule of the series as a linear recurrence of order 2 with coefficients `b, a`, in the library's
sense. -/
def genRec : LinearRecurrence R where
  order := 2
  coeffs := ![b, a]

/-- **Bridge to the library.** The general series is a solution of the linear recurrence `genRec a b`
(`u (n + 2) = b · u n + a · u (n + 1)`). The library has no Lucas sequences `U_n(P, Q)`; this is the
nearest notion it has. -/
theorem GF_isSolution : (genRec a b).IsSolution (GF a b) := by
  intro n
  show GF a b (n + 2) = ∑ i : Fin 2, ![b, a] i * GF a b (n + i)
  rw [Fin.sum_univ_two, GF_add_two]
  simp [add_comm]

theorem GU_isSolution : (genRec a b).IsSolution (GU a b) := by
  intro n
  show GU a b (n + 2) = ∑ i : Fin 2, ![b, a] i * GU a b (n + i)
  rw [Fin.sum_univ_two, GU_add_two]
  simp [add_comm]

end CommSemiring

/-- For whole numbers `a`, `b`: the series computed in any ring is the image of the whole-number series. -/
theorem GF_intCast {R : Type*} [Ring R] (a b : ℤ) (n : ℕ) :
    ((GF a b n : ℤ) : R) = GF (a : R) (b : R) n :=
  map_GF a b (Int.castRingHom R) n

theorem GU_intCast {R : Type*} [Ring R] (a b : ℤ) (n : ℕ) :
    ((GU a b n : ℤ) : R) = GU (a : R) (b : R) n :=
  map_GU a b (Int.castRingHom R) n

/-- For natural numbers `a`, `b`: the series computed in any semiring is the image of the natural-number
series. (The diary, line 2959: "if both a and b are positive whole nos., F_n is also a whole no. when n is
positive".) -/
theorem GF_natCast {R : Type*} [Semiring R] (a b n : ℕ) :
    ((GF a b n : ℕ) : R) = GF (a : R) (b : R) n :=
  map_GF a b (Nat.castRingHom R) n

/-! ## §7.1: negative index -/

section Field

variable {K : Type*} [Field K] (a b : K)

/-- **Diary lines 2665–2666 (page 83).** "Negative index is also valid in the series. If b ≠ 0, F_{−1} = 1,
∵ F_m = (F_{m+2} − a F_{m+1})/b ⇒ F_{−1} = (F_1 − a F_0)/b = 1." `GFneg a b n` is the diary's `F_{−n}`,
built backwards by that rule: `F_{−(n+2)} = (F_{−n} − a F_{−(n+1)})/b`. -/
def GFneg : ℕ → K
  | 0 => 0
  | 1 => 1
  | (n + 2) => (GFneg n - a * GFneg (n + 1)) / b

/-- The general series with any integer index: `F_n` for `n ≥ 0`, and the backward terms `GFneg` for
`n < 0`. See `GFz_add_two` (the rule holds at every integer when `b ≠ 0`). -/
def GFz : ℤ → K
  | Int.ofNat n => GF a b n
  | Int.negSucc n => GFneg a b (n + 1)

@[simp] theorem GFneg_zero : GFneg a b 0 = 0 := rfl
@[simp] theorem GFneg_one : GFneg a b 1 = 1 := rfl
theorem GFneg_add_two (n : ℕ) : GFneg a b (n + 2) = (GFneg a b n - a * GFneg a b (n + 1)) / b := rfl

/-- **Bridge between the two index sets.** For a whole number `n`, the integer-indexed series agrees with
the natural-indexed one. -/
@[simp] theorem GFz_natCast (n : ℕ) : GFz a b (n : ℤ) = GF a b n := rfl

/-- For a whole number `n`, `GFz (−n)` is the diary's backward term `F_{−n}`. -/
theorem GFz_neg_natCast (n : ℕ) : GFz a b (-(n : ℤ)) = GFneg a b n := by
  cases n with
  | zero => rfl
  | succ n => rfl

@[simp] theorem GFz_zero : GFz a b 0 = 0 := rfl
@[simp] theorem GFz_one : GFz a b 1 = b := rfl
@[simp] theorem GFz_two : GFz a b 2 = a * b := GF_two a b

/-- **Diary lines 2666–2668 (page 83):** "If b ≠ 0, F_{−1} = 1 … F_{−1} = (F_1 − a F_0)/b = 1".

*Faithfulness: FAITHFUL. It is the first backward term (the definition of `GFneg`).* -/
@[simp] theorem GFz_neg_one : GFz a b (-1) = 1 := rfl

variable {b}

/-- **The rule of the series at every integer index** (for `b ≠ 0`): `F_{n+2} = a F_{n+1} + b F_n` for all
integers `n`. For `n ≥ 0` it is `GF_add_two`; for `n < 0` it is the backward rule that defines `GFneg`.
Everything the chapter proves about `GFz` is derived from this rule and the two values `F_0 = 0`,
`F_1 = b`. -/
theorem GFz_add_two (hb : b ≠ 0) (n : ℤ) : GFz a b (n + 2) = a * GFz a b (n + 1) + b * GFz a b n := by
  rcases n with n | n
  · -- n ≥ 0
    show GFz a b (((n + 2 : ℕ) : ℤ)) = a * GFz a b ((n + 1 : ℕ) : ℤ) + b * GFz a b (n : ℤ)
    simp only [GFz_natCast, GF_add_two]
  · rcases n with _ | _ | n
    · -- n = −1: F_1 = a F_0 + b F_{−1}
      show GF a b 1 = a * GF a b 0 + b * GFneg a b 1
      simp
    · -- n = −2: F_0 = a F_{−1} + b F_{−2}
      show GF a b 0 = a * GFneg a b 1 + b * ((GFneg a b 0 - a * GFneg a b 1) / b)
      rw [GF_zero, GFneg_one, GFneg_zero]
      field_simp
      ring
    · -- n = −(n+3): F_{−(n+1)} = a F_{−(n+2)} + b F_{−(n+3)}
      show GFneg a b (n + 1) = a * GFneg a b (n + 2) + b * GFneg a b (n + 3)
      rw [GFneg_add_two a b (n + 1)]
      field_simp
      ring

/-- The rule read one step later: `F_{n+1} = a F_n + b F_{n−1}`. (The diary's line 2681.) -/
theorem GFz_add_one (hb : b ≠ 0) (n : ℤ) : GFz a b (n + 1) = a * GFz a b n + b * GFz a b (n - 1) := by
  have h := GFz_add_two a hb (n - 1)
  rw [show n - 1 + 2 = n + 1 by ring, show n - 1 + 1 = n by ring] at h
  exact h

/-- The rule read at `n`: `F_n = a F_{n−1} + b F_{n−2}`, the form in which the diary states it. -/
theorem GFz_rule (hb : b ≠ 0) (n : ℤ) : GFz a b n = a * GFz a b (n - 1) + b * GFz a b (n - 2) := by
  have h := GFz_add_two a hb (n - 2)
  rw [show n - 2 + 2 = n by ring, show n - 2 + 1 = n - 1 by ring] at h
  exact h

/-- **Diary line 2666 (page 83):** "F_m = (F_{m+2} − a F_{m+1})/b", the rule read backwards. -/
theorem GFz_backward (hb : b ≠ 0) (m : ℤ) : GFz a b m = (GFz a b (m + 2) - a * GFz a b (m + 1)) / b := by
  rw [GFz_add_two a hb m]
  field_simp
  ring

/-- A series on the integers that obeys the rule and starts `0, b` at indices `0, 1` is the general
series. -/
theorem eq_GFz_of_rule (hb : b ≠ 0) {f : ℤ → K} (h0 : f 0 = 0) (h1 : f 1 = b)
    (rule : ∀ n : ℤ, f (n + 2) = a * f (n + 1) + b * f n) (n : ℤ) : f n = GFz a b n := by
  -- forwards, two terms at a time
  have fwd : ∀ m : ℕ, f m = GFz a b m ∧ f (m + 1) = GFz a b (m + 1) := by
    intro m
    induction m with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ m ih =>
      refine ⟨by push_cast; exact ih.2, ?_⟩
      have e : ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 := by push_cast; ring
      rw [e, rule, GFz_add_two a hb, ih.1, ih.2]
  -- backwards, two terms at a time
  have bwd : ∀ m : ℕ,
      f (-(m : ℤ)) = GFz a b (-(m : ℤ)) ∧ f (-(m : ℤ) + 1) = GFz a b (-(m : ℤ) + 1) := by
    intro m
    induction m with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ m ih =>
      have e : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by push_cast; ring
      refine ⟨?_, by rw [e]; exact ih.1⟩
      have r1 := rule (-((m + 1 : ℕ) : ℤ))
      have r2 := GFz_add_two a hb (-((m + 1 : ℕ) : ℤ))
      have e2 : -((m + 1 : ℕ) : ℤ) + 2 = -(m : ℤ) + 1 := by push_cast; ring
      rw [e2, e] at r1 r2
      have hmul : b * f (-((m + 1 : ℕ) : ℤ)) = b * GFz a b (-((m + 1 : ℕ) : ℤ)) := by
        linear_combination r2 - r1 + ih.2 - a * ih.1
      exact mul_left_cancel₀ hb hmul
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact (fwd m).1
  · exact (bwd m).1

end Field

/-- **Bridge to Chapter 6, integer index.** With `a = b = 1` the series with any integer index is the
Fibonacci series of §6.5 (`Ch6.Fz`, the library's `Int.fib`), read in the field `K`. -/
theorem GFz_one_one {K : Type*} [Field K] (n : ℤ) : GFz (1 : K) 1 n = ((Ch6.Fz n : ℤ) : K) := by
  symm
  refine eq_GFz_of_rule (1 : K) one_ne_zero (f := fun n => ((Ch6.Fz n : ℤ) : K)) ?_ ?_ ?_ n
  · simp
  · simp
  · intro n
    show ((Ch6.Fz (n + 2) : ℤ) : K) = 1 * ((Ch6.Fz (n + 1) : ℤ) : K) + 1 * ((Ch6.Fz n : ℤ) : K)
    rw [Ch6.Fz_add_two]
    push_cast
    ring

/-- **Bridge to the library, integer index.** With `a = b = 1` the series is the library's `Int.fib`. -/
theorem GFz_one_one_eq_intFib {K : Type*} [Field K] (n : ℤ) : GFz (1 : K) 1 n = ((Int.fib n : ℤ) : K) := by
  rw [GFz_one_one, Ch6.Fz_eq_intFib]

/-! ## §7.2: the constant `G` -/

/-- **Diary lines 2689–2691 (page 84).** "By definition of G, G = (a + √(a² + 4b))/2." The diary introduces
`G` as the limit of `F_{n+1}/F_n` and then takes this value; from here on it uses only that `G` is this root
of `x² − a x − b = 0`. Whether it is the limit is examined in `Ch7_Sec2_G` (it is when `a > 0` and
`a² + 4b > 0`; not in general).

The square root is the real one, so the definition is the diary's only when `a² + 4b ≥ 0` (the diary's
footnote: "G is imaginary if a² < −4b"). -/
noncomputable def G (a b : ℝ) : ℝ := (a + Real.sqrt (a ^ 2 + 4 * b)) / 2

/-- **Diary line 2695 (page 84).** "When a = b = 1, G = (1 + √5)/2, as obtained in the previous chapter."
Bridge to Chapter 6: `G 1 1` is the golden ratio `Ch6.GR` (the library's `Real.goldenRatio`).

*Faithfulness: FAITHFUL. Substitution.* -/
theorem G_one_one : G 1 1 = Ch6.GR := by
  unfold G Ch6.GR
  norm_num

/-- **Diary lines 2689–2691.** `G` is a root of `x² − a x − b = 0`, in the form the diary uses
(`G² = aG + b`), when `a² + 4b ≥ 0`. -/
theorem G_sq {a b : ℝ} (h : 0 ≤ a ^ 2 + 4 * b) : G a b ^ 2 = a * G a b + b := by
  have hs := Real.sq_sqrt h
  unfold G
  linear_combination (1 / 4 : ℝ) * hs

/-- **Diary line 2771 (page 87):** "2G − a = √(a² + 4b)".

*Faithfulness: FAITHFUL. Substitution.* -/
theorem two_mul_G_sub (a b : ℝ) : 2 * G a b - a = Real.sqrt (a ^ 2 + 4 * b) := by
  unfold G
  ring

/-- **Diary line 2770 (page 87):** "a − G = (a − √(a² + 4b))/2".

*Faithfulness: FAITHFUL. Substitution.* -/
theorem sub_G (a b : ℝ) : a - G a b = (a - Real.sqrt (a ^ 2 + 4 * b)) / 2 := by
  unfold G
  ring

end Rediscovery.V1.Ch7
