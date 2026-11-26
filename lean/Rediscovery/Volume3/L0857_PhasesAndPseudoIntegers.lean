import Mathlib
import Rediscovery.Volume3.L0452_ModifiableEntityDefs
import Rediscovery.Volume3.L0454_RemainderBrackets
import Rediscovery.Volume3.L0673_ModifiableEntityContd

/-!
# Volume 3, lines 1003–1173: the end of Chapter 2. All the `n`-th roots, `cos nθ` and `sin nθ`, "phases",
and "pseudo integral expressions"

Notebook: `diary/volume_3/advanced_mathematics.md` lines 1003–1173. The quotations are as on the page.

What the passage does:
* every value of `ⁿ√a` is one known value times an `n`-th root of 1 (857–866);
* `cos nθ` and `sin nθ` from De Moivre's theorem and the binomial theorem (868–885);
* **phases** (887–971). A surd has several whole-number equivalents with respect to a prime `P` (`i` has
  the two values `±m` when `P = F(m² + 1)`). Two expressions that are multiples of `P` are "in the same
  phase" when the same value of the surd makes both of them multiples. Two theorems: a first one, struck
  out on the page (it is false; see `balloon_theorem_false` in the previous file), and a second one on
  `P = F((a − c)² + (b − d)²)`;
* **pseudo integral expressions** (973–1015): an expression that has a whole-number equivalent with
  respect to `P`. Theorem 1 (a fraction whose denominator is not a multiple of `P`), Theorem 2 (a
  combination of surds), and closure under `±`, `×`, `÷`. The page ends "To be contd."

In modern terms: a phase is a choice of ring homomorphism from the ring of the expressions into the whole
numbers modulo `P` (for `i`: one of the two prime factors of `P` among the complex whole numbers). The
pseudo integral expressions with respect to `P` are the elements of the ring on which such a homomorphism
is defined; among fractions they are the fractions whose denominator is prime to `P` (the localization
of the whole numbers at `P`).

| Notebook | Meaning | Lean |
|---|---|---|
| `△_P(E) = △_P` | `E` is a multiple of `P` (`△_P` is short for `△_P(0)`) | `(P : ℤ) ∣ …` |
| `△_P(i) = △_P(±m)`, `P = F(m² + 1)` | the two whole-number equivalents of `i` | `(P : ℤ) ∣ m ^ 2 + 1` |
| `E₁ = a + ib` and `E₂ = c + id` are multiples in the same phase | `P = F(a + mb)` and `P = F(c + md)` for the same `m` | hypotheses `(P : ℤ) ∣ a + m * b`, `(P : ℤ) ∣ c + m * d` |
| … in different phase | `P = F(a + mb)` and `P = F(c − md)` | `(P : ℤ) ∣ a + m * b`, `(P : ℤ) ∣ c - m * d` |
| `I(E) ∈ Z`, the integer equivalent of `E` | a whole number that is the same entity as `E` | `∃ z : ℤ, SameBracketQ P E z` |
| `E` is a P.I.E. w.r.t. `P` | `E` has an integer equivalent | `IsPIE P E` |
| `△_P(a/b) ≠ △_P(∞)` | `△_P(b) ≠ △_P` | `¬ (P : ℤ) ∣ b` |
-/

namespace Rediscovery.V3.Modifiable

open Rediscovery.V3.RemainderBrackets

/-! ## "To find ⁿ√a" (lines 1003–1011) -/

/-- **Notebook lines 1003–1011.** "let b = ⁿ√a. And let k be a known value of ⁿ√a. Then bⁿ = kⁿ = a ⟹
(b/k)ⁿ = 1 ⟹ b/k = ⁿ√1 ⟹ b/k = cos(△_{2π}/n) + i sin(△_{2π}/n) ⟹ b = k(cos(△_{2π}/n) + i sin(△_{2π}/n))."

Every `n`-th root of `a` is one known root `k` times an `n`-th root of 1, `cos(2πr/n) + i sin(2πr/n)`.

Classical: De Moivre; Euler.

*Faithfulness: FAITHFUL, DETAIL ADDED (the step `(b/k)ⁿ = 1 ⟹ b/k = cos(2πr/n) + i sin(2πr/n)` is the
library's description of the roots of 1).* -/
theorem all_nth_roots {n : ℕ} (hn : n ≠ 0) {a b k : ℂ} (hk : k ≠ 0) (hka : k ^ n = a)
    (hb : b ^ n = a) :
    ∃ r < n, b = k * (Complex.cos (2 * Real.pi * r / n)
      + Complex.sin (2 * Real.pi * r / n) * Complex.I) := by
  have : NeZero n := ⟨hn⟩
  have hkn : k ^ n ≠ 0 := pow_ne_zero n hk
  have h1 : (b / k) ^ n = 1 := by rw [div_pow, hb, ← hka, div_self hkn]
  obtain ⟨r, hr, hζ⟩ := (Complex.isPrimitiveRoot_exp n hn).eq_pow_of_pow_eq_one h1
  refine ⟨r, hr, ?_⟩
  have hbk : b = k * (b / k) := by field_simp
  have e : (r : ℂ) * (2 * Real.pi * Complex.I / n) = (2 * Real.pi * r / n) * Complex.I := by ring
  rw [← Complex.exp_mul_I, ← e, Complex.exp_nat_mul, hζ]
  exact hbk

/-- **Notebook lines 1033–1035 (the same fact with respect to `P`).** "Now let m ∈ Z and △_P(mᵏ) = △_P(n),
where n ∈ Z or △_P(ᵏ√n) = △_P(mt) where t = ᵏ√1 = cos(△_{2π}/k) + i sin(△_{2π}/k) ∴ ᵏ√1 = t₁, t₂, … t_k
(say)": every whole-number equivalent `u` of a `k`-th root of `n` is one equivalent `m` times a `k`-th
root of 1 modulo `P`.

*Faithfulness: FAITHFUL (the argument of lines 1003–1009 among the whole numbers modulo `P`).* -/
theorem equivalents_of_root {K : Type*} [Field K] {k : ℕ} {m u a : K} (hm : m ≠ 0) (hmk : m ^ k = a)
    (hu : u ^ k = a) : ∃ t : K, t ^ k = 1 ∧ u = m * t := by
  have hmk0 : m ^ k ≠ 0 := pow_ne_zero k hm
  exact ⟨u / m, by rw [div_pow, hu, ← hmk, div_self hmk0], by field_simp⟩

/-! ## `cos nθ` and `sin nθ` (lines 1014–1031) -/

/-- A sum over `0, …, 2N − 1` taken two terms at a time. -/
theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ m ∈ Finset.range (2 * N), f m = ∑ r ∈ Finset.range N, (f (2 * r) + f (2 * r + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

/-- **Notebook lines 1014–1031.** "(cos θ + i sin θ)ⁿ = cos nθ + i sin nθ, n ∈ N ⟹ cosⁿθ − ⁿC₂ cosⁿ⁻²θ sin²θ +
ⁿC₄ cosⁿ⁻⁴θ sin⁴θ … = cos nθ … (i) and ⁿC₁ cosⁿ⁻¹θ sin θ − ⁿC₃ cosⁿ⁻³θ sin³θ + … = sin nθ … (ii), equating
real and complex part. In summation notation, cos nθ = Σ_{r=0} (−1)^r ⁿC_{2r} cosⁿ⁻²ʳθ sin²ʳθ and
sin nθ = Σ_{r=0} (−1)^r ⁿC_{2r+1} cosⁿ⁻²ʳ⁻¹θ sin²ʳ⁺¹θ."

(The sums run over `r = 0, …, n`; the terms with `2r > n` are zero because `ⁿC_{2r}` is.)

Classical: Viète (1593); in this form from De Moivre's theorem.

*Faithfulness: FAITHFUL (binomial theorem, then real and imaginary parts).* -/
theorem cos_sin_multiple (n : ℕ) (θ : ℝ) :
    Real.cos (n * θ) = ∑ r ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ r * (n.choose (2 * r)) * Real.cos θ ^ (n - 2 * r) * Real.sin θ ^ (2 * r) ∧
    Real.sin (n * θ) = ∑ r ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ r * (n.choose (2 * r + 1)) * Real.cos θ ^ (n - 2 * r - 1)
          * Real.sin θ ^ (2 * r + 1) := by
  set c : ℝ := Real.cos θ with hc
  set s : ℝ := Real.sin θ with hs
  set A : ℝ := ∑ r ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ r * (n.choose (2 * r)) * c ^ (n - 2 * r) * s ^ (2 * r) with hA
  set B : ℝ := ∑ r ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ r * (n.choose (2 * r + 1)) * c ^ (n - 2 * r - 1) * s ^ (2 * r + 1) with hB
  -- the binomial theorem for (i sin θ + cos θ)ⁿ
  have hbin : ((s : ℂ) * Complex.I + c) ^ n = (A : ℂ) + (B : ℂ) * Complex.I := by
    rw [add_pow]
    -- terms beyond n vanish
    have hext : ∑ m ∈ Finset.range (n + 1), ((s : ℂ) * Complex.I) ^ m * (c : ℂ) ^ (n - m) * (n.choose m)
        = ∑ m ∈ Finset.range (2 * (n + 1)),
          ((s : ℂ) * Complex.I) ^ m * (c : ℂ) ^ (n - m) * (n.choose m) := by
      refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) ?_
      intro m _ hm
      have hlt : n < m := by
        have := Finset.mem_range.not.mp hm
        omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
    rw [hext, sum_range_two_mul, hA, hB]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hI : Complex.I ^ (2 * r) = (-1) ^ r := by rw [pow_mul, Complex.I_sq]
    have hI' : Complex.I ^ (2 * r + 1) = (-1) ^ r * Complex.I := by rw [pow_succ, hI]
    rw [mul_pow, mul_pow, hI, hI', Nat.sub_sub]
    ring
  -- De Moivre's theorem for the same power
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = Real.cos (n * θ) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = Real.sin (n * θ) := ⟨_, rfl⟩
  have hdm : ((s : ℂ) * Complex.I + c) ^ n = (C : ℂ) + (S : ℂ) * Complex.I := by
    have e : (s : ℂ) * Complex.I + c = Complex.cos θ + Complex.sin θ * Complex.I := by
      rw [hc, hs]
      push_cast
      ring
    rw [e, Complex.cos_add_sin_mul_I_pow, hC, hS]
    push_cast
    rfl
  rw [hbin] at hdm
  have hre := congrArg Complex.re hdm
  have him := congrArg Complex.im hdm
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
    zero_add] at hre him
  rw [← hC, ← hS]
  exact ⟨hre.symm, him.symm⟩

/-! ## Phases (lines 1033–1123) -/

/-- **Notebook lines 1037–1053 and 1103–1109.** "let E₁ = a + b·ᵏ√n and E₂ = c + d·ᵏ√n. If △(E₁) = △ ⟹
△(a + bmt_{r₁}) = △ and if △(E₂) = △ ⟹ △(c + dmt_{r₂}) = △. Then if r₁ = r₂, we say E₁ and E₂ are
multiples in the same phase".

Here `u` is the value `m t_r` of the surd that makes both expressions multiples of `P`. (Lines 1107–1109
have another hypothesis on the page, "if △_P(E₁) = △_P(E₂)", and "iff": see `same_phase_sub_page` and
`diff_phase_sub_iff` below.)

*Faithfulness: FAITHFUL.* -/
theorem same_phase_sub {P : ℕ} {u a b c d : ℤ} (h₁ : (P : ℤ) ∣ a + b * u) (h₂ : (P : ℤ) ∣ c + d * u) :
    (P : ℤ) ∣ (a - c) + (b - d) * u := by
  have e : (a - c) + (b - d) * u = (a + b * u) - (c + d * u) := by ring
  rw [e]
  exact dvd_sub h₁ h₂

/-- **Notebook lines 1113–1115.** "If r₁ ≠ r₂, we've △(a − c + m(b t_{r₁} − d t_{r₂})) = △": in different
phases the difference is a multiple only when each expression keeps its own value of the surd.

*Faithfulness: FAITHFUL.* -/
theorem diff_phase_sub {P : ℕ} {u₁ u₂ a b c d : ℤ} (h₁ : (P : ℤ) ∣ a + b * u₁)
    (h₂ : (P : ℤ) ∣ c + d * u₂) : (P : ℤ) ∣ (a - c) + (b * u₁ - d * u₂) := by
  have e : (a - c) + (b * u₁ - d * u₂) = (a + b * u₁) - (c + d * u₂) := by ring
  rw [e]
  exact dvd_sub h₁ h₂

/-- **Notebook lines 1107–1109, as on the page: the "if" half.** "if △_P(E₁) = △_P(E₂), △_P(E₁ − E₂) = △_P
iff r₁ = r₂": when the two expressions are the same entity for one and the same value `u` of the surd,
their difference is a multiple of `P` for that value.

*Faithfulness: FAITHFUL.* -/
theorem same_phase_sub_page {P : ℕ} {u a b c d : ℤ} (h : (P : ℤ) ∣ (a + b * u) - (c + d * u)) :
    (P : ℤ) ∣ (a - c) + (b - d) * u := by
  have e : (a - c) + (b - d) * u = (a + b * u) - (c + d * u) := by ring
  rw [e]
  exact h

/-- **Notebook lines 1107–1109, as on the page: the "only if" half, with the condition it needs.** Let
`E₁` and `E₂` be the same entity, each with its own value of the surd (`u₁` for `E₁`, `u₂` for `E₂`), and
let the two values be different. Then `E₁ − E₂`, taken with the value `u₁`, is a multiple of `P` exactly
when `P` is a factor of `d`.

So the notebook's "iff r₁ = r₂" holds whenever `P ≠ F(d)`, and fails when `P = F(d)`
(`diff_phase_sub_example`). With the value `u₂` the condition is `P ≠ F(b)`, by symmetry.

*Faithfulness: CORRECTED (the condition `P ≠ F(d)` is added).* -/
theorem diff_phase_sub_iff {P : ℕ} (hP : P.Prime) {u₁ u₂ a b c d : ℤ}
    (h : (P : ℤ) ∣ (a + b * u₁) - (c + d * u₂)) (hu : ¬ (P : ℤ) ∣ u₁ - u₂) :
    (P : ℤ) ∣ (a - c) + (b - d) * u₁ ↔ (P : ℤ) ∣ d := by
  constructor
  · intro h3
    have h4 : (P : ℤ) ∣ d * (u₁ - u₂) := by
      have e : d * (u₁ - u₂) = ((a + b * u₁) - (c + d * u₂)) - ((a - c) + (b - d) * u₁) := by ring
      rw [e]
      exact dvd_sub h h3
    exact ((Nat.prime_iff_prime_int.mp hP).dvd_or_dvd h4).resolve_right hu
  · intro h3
    have e : (a - c) + (b - d) * u₁ = ((a + b * u₁) - (c + d * u₂)) - d * (u₁ - u₂) := by ring
    rw [e]
    exact dvd_sub h (Dvd.dvd.mul_right h3 _)

/-- The "only if" half of lines 1107–1109 fails without the condition: `P = 5`, `E₁ = 5·s`, `E₂ = 5·s`,
with the values 1 and 2 of the surd `s`. The two are the same entity, the values differ, and `E₁ − E₂`
is a multiple of 5. -/
theorem diff_phase_sub_example :
    (5 : ℤ) ∣ (0 + 5 * 1) - (0 + 5 * 2) ∧ ¬ (5 : ℤ) ∣ 1 - 2 ∧ (5 : ℤ) ∣ (0 - 0) + (5 - 5) * 1 := by
  decide

/-- **Notebook lines 1055–1061 (as on the page).** "√−1 has two values i and −i; if P = F(m² + 1), m and
−m. So if △_P(a + mb) = △_P and △_P(c + md) = △_P we say E₁ = a + ib and E₂ = c + id are in same phase.
Now △_P(c + md) = △_P(c − (P − m)d) = △_P ∴ E₁ = a + ib and E₃ = c − id are in different phase."

`c − id` is a multiple of `P` for the other value `P − m` of `i`.

*Faithfulness: FAITHFUL.* -/
theorem conjugate_other_phase {P : ℕ} {m c d : ℤ} (h : (P : ℤ) ∣ c + m * d) :
    (P : ℤ) ∣ c - (P - m) * d := by
  have e : c - ((P : ℤ) - m) * d = (c + m * d) - P * d := by ring
  rw [e]
  exact dvd_sub h (Dvd.intro _ rfl)

/-- **Notebook line 1098, the reason of the theorem.** "(∵ △_P(y) = △_P ⟹ △_P(|y|²) = △_P)": if
`u + iv` is a multiple of `P` in the phase `m`, then `P = F(u² + v²)`.

*Faithfulness: FAITHFUL, DETAIL ADDED (`u² + v² = (u + mv)(u − mv) + (m² + 1)v²`).* -/
theorem norm_of_phase {P : ℕ} {m u v : ℤ} (hm : (P : ℤ) ∣ m ^ 2 + 1) (h : (P : ℤ) ∣ u + m * v) :
    (P : ℤ) ∣ u ^ 2 + v ^ 2 := by
  have e : u ^ 2 + v ^ 2 = (u + m * v) * (u - m * v) + (m ^ 2 + 1) * v ^ 2 := by ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_right h _) (Dvd.dvd.mul_right hm _)

/-- **Notebook lines 1084–1086 and 1091–1092, the theorem (first half).** "Theorem: If E₁ = a + ib and
E₂ = c + id and if E₁ and E₂ are multiples of P in same phase then P = F((a − c)² + (b − d)²). Proof:
△_P(a + ib) = △_P(c + id) = △_P ⟹ △_P((a − c) + i(b − d)) = △_P (if E₁ and E₂ are in same phase)."

*Faithfulness: FAITHFUL.* -/
theorem same_phase_theorem {P : ℕ} {m a b c d : ℤ} (hm : (P : ℤ) ∣ m ^ 2 + 1)
    (h₁ : (P : ℤ) ∣ a + m * b) (h₂ : (P : ℤ) ∣ c + m * d) :
    (P : ℤ) ∣ (a - c) ^ 2 + (b - d) ^ 2 := by
  apply norm_of_phase hm
  have e : (a - c) + m * (b - d) = (a + m * b) - (c + m * d) := by ring
  rw [e]
  exact dvd_sub h₁ h₂

/-- **Notebook lines 1087–1097, the theorem (second half).** "If E₁ and E₂ are multiples in diff phase then
P = F((a − c)² + (b + d)²) or P = F((a + c)² + (b − d)²). Proof: … ⟹ △_P((a − c) + i(b + d)) = △_P (if
phases are diff). This is because if E₁ and E₂ are in diff. phase, E₁ and Ē₂ are in same phase. Also E₁
and −Ē₂ are in same phase ∴ △_P((a + c) + i(b − d)) = △_P. Hence the results."

Both hold (the notebook's "or" can be "and").

*Faithfulness: FAITHFUL.* -/
theorem diff_phase_theorem {P : ℕ} {m a b c d : ℤ} (hm : (P : ℤ) ∣ m ^ 2 + 1)
    (h₁ : (P : ℤ) ∣ a + m * b) (h₂ : (P : ℤ) ∣ c - m * d) :
    (P : ℤ) ∣ (a - c) ^ 2 + (b + d) ^ 2 ∧ (P : ℤ) ∣ (a + c) ^ 2 + (b - d) ^ 2 := by
  constructor
  · -- E₁ and the conjugate of E₂ are in the same phase
    apply norm_of_phase hm
    have e : (a - c) + m * (b + d) = (a + m * b) - (c - m * d) := by ring
    rw [e]
    exact dvd_sub h₁ h₂
  · -- E₁ and minus the conjugate of E₂ are in the same phase
    apply norm_of_phase hm
    have e : (a + c) + m * (b - d) = (a + m * b) + (c - m * d) := by ring
    rw [e]
    exact dvd_add h₁ h₂

/-- **Notebook line 1102.** "Thus △(E₁) = △(E₂) doesn't necessarily imply that △(E₁ − E₂) = △ if they
contains surds. Only if E₁ and E₂ are in same phase it is true."

The notebook's own numbers (line 948): with `P = 13`, `2 + 3i` is a multiple in the phase `i = 8` and
`2 − 3i` in the phase `i = 5`; their difference `6i` is not a multiple of 13 in any phase (`13 ≠ F(36)`).

*Faithfulness: FAITHFUL, DETAIL ADDED (an instance supplied).* -/
theorem difference_not_multiple :
    (13 : ℤ) ∣ 2 + 8 * 3 ∧ (13 : ℤ) ∣ 2 + 5 * (-3) ∧ ¬ (13 : ℤ) ∣ (2 - 2) ^ 2 + (3 - (-3)) ^ 2 := by
  decide

/-! ## Pseudo integral expressions (lines 1125–1173) -/

/-- **Notebook line 1125.** "If an expression E has an integer equivalent with respect to P, then E is
called a pseudo integral expression w.r.t P or simply P.I.E w.r.t P." (Line 995: "When I(E) ∈ Z then that
I(E) is called the integer equivalent of E.")

For a fraction `E`: some whole number is the same entity as `E` in the remainder bracket of `P`. -/
def IsPIE (P : ℕ) (E : ℚ) : Prop := ∃ z : ℤ, SameBracketQ P E z

/-- **Notebook lines 1130–1141, Theorem 1.** "If E is a rational expression of form a/b, a, b ∈ Z such that
△(a/b) ≠ △(∞) (i.e. △(b) ≠ △) then E is a P.I.E. w.r.t P. Proof: … then △(a/b) = △((a + Pn)/b). Now, we
know there exists n ∈ N in [0, b) such that b = F(a + Pn) if P ≠ F(b) ∴ (a + Pn)/b ∈ Z for some n ∈ N in
[0, b). Thus (a + Pn)/b is I.E. of E and hence E is PIE."

Classical: a fraction whose denominator is prime to `P` is a residue modulo `P` (division modulo a
prime).

*Faithfulness: FAITHFUL, DETAIL ADDED ("we know there exists n": from Remark 2 of line 558, with `n`
brought into `[0, b)`. The page has "△_P(b) = △_P" in the first line of the proof, a slip of the pen for
"≠", which the statement has.)* -/
theorem pie_theorem_1 {P : ℕ} (hP : P.Prime) {a b : ℤ} (hb : 0 < b) (hPb : ¬ (P : ℤ) ∣ b) :
    ∃ n : ℤ, 0 ≤ n ∧ n < b ∧ b ∣ a + P * n ∧
      SameBracketQ P ((a : ℚ) / b) (((a + P * n) / b : ℤ) : ℚ) := by
  have hcop : IsCoprime (P : ℤ) b := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h := (Nat.Prime.coprime_iff_not_dvd hP).mpr (fun h => hPb (Int.natCast_dvd.mpr h))
    simpa [Int.gcd] using h
  obtain ⟨n, hn⟩ := remark_2_exists hcop a
  have hn' : b ∣ a + P * (n % b) := by
    have e : a + (P : ℤ) * (n % b) = (a + P * n) - b * (P * (n / b)) := by
      have h := Int.emod_add_mul_ediv n b
      linear_combination (P : ℤ) * h
    rw [e]
    exact dvd_sub hn (Dvd.intro _ rfl)
  exact ⟨n % b, Int.emod_nonneg n hb.ne', Int.emod_lt_of_pos n hb, hn', remark_2 hb.ne' hcop hn'⟩

/-- **Theorem 1 both ways:** a fraction is a P.I.E. with respect to a prime `P` exactly when its
denominator (in lowest terms) is not a multiple of `P`; "△(a/b) ≠ △(∞)". -/
theorem pie_iff_den {P : ℕ} (hP : P.Prime) (E : ℚ) : IsPIE P E ↔ ¬ P ∣ E.den := by
  constructor
  · rintro ⟨z, hz⟩ hden
    unfold SameBracketQ RatFactor at hz
    have h1 : (E - z).den = E.den := Rat.sub_intCast_den E z
    have h2 : Nat.gcd (E - z).num.natAbs (E - z).den = 1 := (E - z).reduced
    rw [h1] at h2
    have h3 : P ∣ (E - (z : ℚ)).num.natAbs := Int.natCast_dvd.mp hz
    have h4 := Nat.dvd_gcd h3 hden
    rw [h2] at h4
    exact hP.one_lt.ne' (Nat.dvd_one.mp h4)
  · intro hden
    have hE : ((E.num : ℚ)) / ((E.den : ℤ) : ℚ) = E := by
      rw [Int.cast_natCast]
      exact Rat.num_div_den E
    obtain ⟨n, -, -, -, hs⟩ := pie_theorem_1 hP (a := E.num) (b := (E.den : ℤ))
      (by exact_mod_cast E.den_pos) (by exact_mod_cast hden)
    rw [hE] at hs
    exact ⟨_, hs⟩

/-- **Notebook lines 1167–1168.** "Thus if E₁ and E₂ be two PIEs, then we've 1) E₁ ± E₂ is a PIE."

*Faithfulness: STATEMENT ONLY ("The reasons are obvious"). Proved here for fractions, through the
denominators. For expressions with surds the integer equivalents must be taken in one phase.* -/
theorem pie_add_sub {P : ℕ} (hP : P.Prime) {E₁ E₂ : ℚ} (h₁ : IsPIE P E₁) (h₂ : IsPIE P E₂) :
    IsPIE P (E₁ + E₂) ∧ IsPIE P (E₁ - E₂) := by
  rw [pie_iff_den hP] at h₁ h₂
  refine ⟨(pie_iff_den hP _).mpr ?_, (pie_iff_den hP _).mpr ?_⟩
  · intro h
    rcases (Nat.Prime.dvd_mul hP).mp (dvd_trans h (Rat.add_den_dvd E₁ E₂)) with h | h
    · exact h₁ h
    · exact h₂ h
  · intro h
    rcases (Nat.Prime.dvd_mul hP).mp (dvd_trans h (Rat.sub_den_dvd E₁ E₂)) with h | h
    · exact h₁ h
    · exact h₂ h

/-- **Notebook line 1169.** "2) E₁E₂ is a PIE."

*Faithfulness: STATEMENT ONLY (as above).* -/
theorem pie_mul {P : ℕ} (hP : P.Prime) {E₁ E₂ : ℚ} (h₁ : IsPIE P E₁) (h₂ : IsPIE P E₂) :
    IsPIE P (E₁ * E₂) := by
  rw [pie_iff_den hP] at *
  intro h
  rcases (Nat.Prime.dvd_mul hP).mp (dvd_trans h (Rat.mul_den_dvd E₁ E₂)) with h | h
  · exact h₁ h
  · exact h₂ h

/-- **Notebook line 1170.** "3) E₁/E₂ is a PIE, if △(E₂) ≠ △."

`△(E₂) ≠ △` says `P` is not a factor of (the numerator of) `E₂`. `E₂` need not itself be a P.I.E.

*Faithfulness: STATEMENT ONLY (as above).* -/
theorem pie_div {P : ℕ} (hP : P.Prime) {E₁ E₂ : ℚ} (h₁ : IsPIE P E₁)
    (h₂ : ¬ RatFactor (P : ℤ) E₂) : IsPIE P (E₁ / E₂) := by
  have hE₂ : E₂ ≠ 0 := by
    rintro rfl
    exact h₂ (by unfold RatFactor; simp)
  have hinv : IsPIE P E₂⁻¹ := by
    rw [pie_iff_den hP, Rat.den_inv_of_ne_zero hE₂]
    intro h
    exact h₂ (Int.natCast_dvd.mpr h)
  rw [div_eq_mul_inv]
  exact pie_mul hP h₁ hinv

/-- **Notebook lines 1144–1153 (as on the page).** "Let E = Q + R where R is the irrational part and Q is
the rational part. Now △(E) = △(Q + R) = △(△(Q) + △(R)). Now △(Q) is PIE as proved in theorem 1. So E is
PIE iff R is PIE."

Proved here for `Q` and `R` fractions.

*Faithfulness: FAITHFUL (property 3, and Theorem 1 for `Q`).* -/
theorem pie_add_iff {P : ℕ} (hP : P.Prime) {Q R : ℚ} (hQ : IsPIE P Q) :
    IsPIE P (Q + R) ↔ IsPIE P R := by
  constructor
  · intro h
    have h1 := (pie_add_sub hP h hQ).2
    rwa [add_sub_cancel_left] at h1
  · intro h
    exact (pie_add_sub hP hQ h).1

/-- **Notebook lines 1143 and 1154–1162, Theorem 2 (the "if" half).** "If E is a linear combination of n
perfect surds and rest are rational then E is PIE iff all the individual surds are PIE … let R = a₁s₁ +
a₂s₂ + … + a_ns_n where s_r is a perfect surd and a_r ∈ Q ∴ △(R) = △(Σ a_r s_r) = △(Σ(△(a_r)△(s_r))). Now
△(a_r) is a PIE for all r. If s_r is a PIE, for all r, we've Σ a_r s_r is a PIE ∴ R is a PIE."

Stated for any ring `𝔼` of expressions and any choice `φ` of whole-number equivalents (a phase: a map
into the whole numbers modulo `P` that respects sums and products): the equivalent of `Q + Σ a_r s_r` is
got from the equivalents of `Q`, of the `a_r` and of the surds `s_r`.

*Faithfulness: FAITHFUL for this half. The other half ("Otherwise R is not PIE") is asserted without
proof; it fails when the surds are not independent (`√8 − 2√2 = 0` is a P.I.E. for every `P`, and `√2` is
not one for `P = 3`).* -/
theorem pie_theorem_2 {𝔼 : Type*} [CommRing 𝔼] {P : ℕ} (φ : 𝔼 →+* ZMod P) {ι : Type*}
    (s : Finset ι) (Q : 𝔼) (a surd : ι → 𝔼) :
    φ (Q + ∑ r ∈ s, a r * surd r) = φ Q + ∑ r ∈ s, φ (a r) * φ (surd r) := by
  simp only [map_add, map_sum, map_mul]

/-- `√2` has no integer equivalent with respect to `3` (for the remark on Theorem 2). -/
theorem sqrt_two_not_pie_mod_three : ∀ z : ZMod 3, z ^ 2 ≠ 2 := by
  decide

end Rediscovery.V3.Modifiable
