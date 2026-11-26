import Mathlib
import Rediscovery.Volume1.Ch6_Sec1_4_Identities

/-!
# Volume 2, lines 159–197: the "very important formula" for `sin(na)` and `cos(na)`

Notebook: `diary/volume_2/raw_research_notebook.md` lines 159–197. Scans: `diary2/page6.jpg`, right-hand page
(lines 159–175, `sin(na)`), and `diary2/page7.jpg`, both pages (line 177, `cos(na)`, on the left;
lines 188–197, `sin(ab)`, on the right).

The notebook states, without proof, expansions of `sin(na)` and `cos(na)` in powers of `2 cos a` with binomial
coefficients.

> sin(na) = sin a [2ⁿ⁻¹cosⁿ⁻¹a − ⁿ⁻²C₁ 2ⁿ⁻³cosⁿ⁻³a + ⁿ⁻³C₂ 2ⁿ⁻⁵cosⁿ⁻⁵a − … ],
> ending in `+ (−1)^{(n−1)/2}` when `n` is odd and in `− (−1)^{n/2} · ^{n/2}C_{(n−2)/2} · 2 cos a` when `n`
> is even.
>
> cos(na) = 2ⁿ⁻¹cosⁿa − (ⁿC₁) 2ⁿ⁻³cosⁿ⁻²a + (ⁿ⁻¹C₂ − 1) 2ⁿ⁻⁵cosⁿ⁻⁴a − (ⁿ⁻²C₃ − ⁿ⁻⁴C₁) 2ⁿ⁻⁷cosⁿ⁻⁶a + …,
> general term `(ⁿ⁻ᵃC_{a+1} − ⁿ⁻ᵃ⁻²C_{a−1}) 2^{n−(2a+3)} cos^{n−(2a+2)} a`.

In modern terms these are the Chebyshev polynomials of the second and first kind written out
(`sin(na)/sin a = U_{n−1}(cos a)`, `cos(na) = T_n(cos a)`); the formulas go back to Viète and Jakob Bernoulli.

**The same bracket as in Volume 1.** The sum `xᵐ⁻¹ − ᵐ⁻²C₁ xᵐ⁻³ + ᵐ⁻³C₂ xᵐ⁻⁵ − …` is the bracket of Volume 1's
"important theorem" for Fibonacci numbers, `F_{km} = F_k (c^{m−1} + (−1)^{k−1} ᵐ⁻²C₁ c^{m−3} + …)`
(§6.4, `Rediscovery.V1.Ch6.bracket`), with the sign `(−1)^{k−1}` replaced by `−1` and `c` by `2 cos a`. The
notebook does not remark on this; `bracketR_int` records it.

| Notebook | Meaning | Lean |
|---|---|---|
| `[2ⁿ⁻¹cosⁿ⁻¹a − ⁿ⁻²C₁ 2ⁿ⁻³cosⁿ⁻³a + …]` | the bracket of the `sin(na)` formula | `W n (2 * cos a)` |
| `a = F(b)` | `a` is a factor of `b` | `b = k * a` |
-/

namespace Rediscovery.V2.MultipleAngles

open Real

variable {R : Type*} [CommRing R]

/-! ## The bracket -/

/-- The bracket `c^{m−1} + e · ᵐ⁻²C₁ c^{m−3} + e² · ᵐ⁻³C₂ c^{m−5} + …` in any commutative ring. The terms
with `2j > m − 1` vanish because the binomial coefficient does. -/
def bracketR (c e : R) (m : ℕ) : R :=
  ∑ j ∈ Finset.range m, e ^ j * ((m - 1 - j).choose j : R) * c ^ (m - 1 - 2 * j)

/-- The bracket of the `sin(na)` formula: `W m x = x^{m−1} − ᵐ⁻²C₁ x^{m−3} + ᵐ⁻³C₂ x^{m−5} − …`. -/
def W (m : ℕ) (x : R) : R := bracketR x (-1) m

@[simp] theorem bracketR_zero (c e : R) : bracketR c e 0 = 0 := rfl

@[simp] theorem bracketR_one (c e : R) : bracketR c e 1 = 1 := by simp [bracketR]

@[simp] theorem bracketR_two (c e : R) : bracketR c e 2 = c := by
  simp [bracketR, Finset.sum_range_succ]

/-- **Bridge to Volume 1.** Over the integers this is the bracket of Volume 1, §6.4. -/
theorem bracketR_int (c e : ℤ) (m : ℕ) : bracketR c e m = Rediscovery.V1.Ch6.bracket c e m := by
  simp [bracketR, Rediscovery.V1.Ch6.bracket]

theorem bracketR_succ_eq_antidiagonal (c e : R) (m : ℕ) :
    bracketR c e (m + 1)
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, e ^ p.1 * (p.2.choose p.1 : R) * c ^ (p.2 - p.1) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, bracketR]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.add_sub_cancel, show m - 2 * j = m - j - j by omega]

/-- The bracket obeys a two-term rule: `bracket (m + 2) = c · bracket (m + 1) + e · bracket m` (Pascal's
rule applied to each term). The proof is the one of Volume 1 (`bracket_rule`), now in any commutative
ring. Not in the notebook; it is what makes the formulas provable. -/
theorem bracketR_rule (c e : R) (m : ℕ) :
    bracketR c e (m + 2) = c * bracketR c e (m + 1) + e * bracketR c e m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [bracketR_succ_eq_antidiagonal c e (m + 2), bracketR_succ_eq_antidiagonal c e (m + 1),
      bracketR_succ_eq_antidiagonal c e m, Finset.Nat.antidiagonal_succ_succ',
      Finset.Nat.antidiagonal_succ]
    simp only [Finset.sum_cons, Finset.sum_map, Function.Embedding.coe_prodMap,
      Function.Embedding.coeFn_mk, Prod.map_fst, Prod.map_snd, Function.Embedding.refl_apply,
      Nat.succ_eq_add_one, Nat.add_sub_add_right]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, add_assoc (c * _), ← Finset.sum_add_distrib]
    have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        e ^ (p.1 + 1) * ((p.2 + 1).choose (p.1 + 1) : R) * c ^ (p.2 - p.1)
          = c * (e ^ (p.1 + 1) * (p.2.choose (p.1 + 1) : R) * c ^ (p.2 - (p.1 + 1)))
            + e * (e ^ p.1 * (p.2.choose p.1 : R) * c ^ (p.2 - p.1)) := by
      intro p _
      rw [Nat.choose_succ_succ]
      push_cast
      by_cases hlt : p.1 + 1 ≤ p.2
      · have hc : c ^ (p.2 - p.1) = c * c ^ (p.2 - (p.1 + 1)) := by
          rw [← pow_succ', show p.2 - (p.1 + 1) + 1 = p.2 - p.1 by omega]
        rw [hc]
        ring
      · rw [Nat.choose_eq_zero_of_lt (by omega : p.2 < p.1 + 1)]
        push_cast
        ring
    rw [Finset.sum_congr rfl hterm]
    simp
    ring

/-- The rule for `W`: `W (m + 2) = x · W (m + 1) − W m`. -/
theorem W_rule (x : R) (m : ℕ) : W (m + 2) x = x * W (m + 1) x - W m x := by
  rw [W, W, W, bracketR_rule]
  ring

@[simp] theorem W_zero (x : R) : W 0 x = 0 := rfl
@[simp] theorem W_one (x : R) : W 1 x = 1 := by simp [W]
@[simp] theorem W_two (x : R) : W 2 x = x := by simp [W]

/-! ## `sin(na)` (lines 161–175) -/

/-- **Notebook lines 161–168 (scan of page 6), the "very important formula".**
"sin(na) = sin a [2ⁿ⁻¹cosⁿ⁻¹a − ⁿ⁻²C₁ 2ⁿ⁻³cosⁿ⁻³a + ⁿ⁻³C₂ 2ⁿ⁻⁵cosⁿ⁻⁵a − …]", for every `n` (odd or even; the
two cases of the notebook differ only in the last term, see `last_term_odd`, `last_term_even`).
Classical (Viète 1590s; `sin(na)/sin a = U_{n−1}(cos a)`, Chebyshev's polynomial of the second kind).

*Faithfulness: STATEMENT ONLY. The notebook gives the formula with no proof. Proved here by induction on
`n`: both sides obey `u_{n+2} = 2 cos a · u_{n+1} − u_n`.* -/
theorem sin_multiple (n : ℕ) (a : ℝ) : sin (n * a) = sin a * W n (2 * cos a) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h0 h1 =>
    -- sin((n+2)a) = 2 cos a · sin((n+1)a) − sin(na)
    have key : sin (((n + 2 : ℕ) : ℝ) * a) = 2 * cos a * sin (((n + 1 : ℕ) : ℝ) * a) - sin (n * a) := by
      have e1 : ((n + 2 : ℕ) : ℝ) * a = ((n + 1 : ℕ) : ℝ) * a + a := by push_cast; ring
      have e2 : (n : ℝ) * a = ((n + 1 : ℕ) : ℝ) * a - a := by push_cast; ring
      rw [e1, e2, sin_add, sin_sub]
      ring
    rw [key, h0, h1, W_rule]
    ring

/-- **Notebook lines 167–168 and 175 (scan): the general term.** The `(j+1)`-th term of the bracket is
`(−1)ʲ · ⁿ⁻¹⁻ʲC_j · (2 cos a)^{n−1−2j}`: "ⁿ⁻¹C₀·2ⁿ⁻¹·cosⁿ⁻¹a, −ⁿ⁻²C₁·2ⁿ⁻³cosⁿ⁻³a, …".

The notebook then writes the general term with a letter `a` for the upper index of the binomial coefficient,
as `−(−1)^{n−a} · ᵃC_{n−a+1} · 2^{2n−2a+1} cos^{2n−2a+1} a` (twice: line 168 and line 175). That is a slip:
with upper index `a = n − 1 − j` the term is `(−1)^{n−1−a} · ᵃC_{n−1−a} · (2 cos a)^{2a−n+1}`, so the lower
index should be `n − a − 1` and the exponent `2a − n + 1`. (For `n = 3` the first term has `a = 2`: the
notebook's form gives `²C₂ · 2³cos³a`, the true term is `²C₀ · 2²cos²a`.).

*Faithfulness: CORRECTED (the general term only; the first two terms as written are right).* -/
theorem general_term (n : ℕ) (x : R) :
    W n x = ∑ j ∈ Finset.range n, (-1) ^ j * ((n - 1 - j).choose j : R) * x ^ (n - 1 - 2 * j) := rfl

/-- The corrected general term in the notebook's own indexing: with upper index `u = n − 1 − j` the term
is `(−1)^{n−1−u} · ᵘC_{n−1−u} · x^{2u−n+1}` (the exponent is written `2u + 1 − n` so that the
subtraction is one of whole numbers). -/
theorem general_term_upper_index {n j : ℕ} (hj : 2 * j ≤ n - 1) (hn : 1 ≤ n) (x : R) :
    (-1) ^ j * ((n - 1 - j).choose j : R) * x ^ (n - 1 - 2 * j)
      = (-1) ^ (n - 1 - (n - 1 - j)) * ((n - 1 - j).choose (n - 1 - (n - 1 - j)) : R)
        * x ^ (2 * (n - 1 - j) + 1 - n) := by
  rw [show n - 1 - (n - 1 - j) = j by omega, show 2 * (n - 1 - j) + 1 - n = n - 1 - 2 * j by omega]

/-- **Notebook line 163: "… + (−1)^{(n−1)/2}" when `n` is odd.** The last term of the bracket, `j = (n−1)/2`,
is `(−1)^{(n−1)/2}`.

*Faithfulness: STATEMENT ONLY.* -/
theorem last_term_odd (k : ℕ) (x : R) :
    (-1) ^ k * (((2 * k + 1) - 1 - k).choose k : R) * x ^ ((2 * k + 1) - 1 - 2 * k) = (-1) ^ k := by
  rw [show 2 * k + 1 - 1 - k = k by omega, show 2 * k + 1 - 1 - 2 * k = 0 by omega]
  simp

/-- **Notebook line 166 (scan): "… − (−1)^{n/2} · ^{n/2}C_{(n−2)/2} · 2 cos a" when `n` is even.** The last
term of the bracket, `j = n/2 − 1`, is `(−1)^{n/2−1} · ^{n/2}C_{n/2−1} · x`, and `^{n/2}C_{n/2−1} = n/2`.

*Faithfulness: STATEMENT ONLY.* -/
theorem last_term_even (k : ℕ) (x : R) :
    (-1) ^ k * (((2 * k + 2) - 1 - k).choose k : R) * x ^ ((2 * k + 2) - 1 - 2 * k)
      = -(-1) ^ (k + 1) * ((k + 1).choose k : R) * x ∧ (k + 1).choose k = k + 1 := by
  rw [show 2 * k + 2 - 1 - k = k + 1 by omega, show 2 * k + 2 - 1 - 2 * k = 1 by omega]
  refine ⟨by ring, ?_⟩
  rw [Nat.choose_succ_self_right]

/-- **Notebook lines 172–173.** "If a = 1, the above formula, sin n = sin 1 (2ⁿ⁻¹(cos 1)ⁿ⁻¹ − ⁿ⁻²C₁ (2 cos 1)ⁿ⁻³
+ … ± 1)": the formula at the angle of one radian.

*Faithfulness: FAITHFUL. The special case, as in the notebook.* -/
theorem sin_nat (n : ℕ) : sin n = sin 1 * W n (2 * cos 1) := by
  have h := sin_multiple n 1
  rwa [mul_one] at h

/-- The first cases of the formula written out: `sin 2a`, `sin 3a`, `sin 4a`, `sin 5a`. -/
theorem sin_small (a : ℝ) :
    sin (2 * a) = sin a * (2 * cos a) ∧
      sin (3 * a) = sin a * (2 ^ 2 * cos a ^ 2 - 1) ∧
      sin (4 * a) = sin a * (2 ^ 3 * cos a ^ 3 - 2 * (2 * cos a)) ∧
      sin (5 * a) = sin a * (2 ^ 4 * cos a ^ 4 - 3 * (2 ^ 2 * cos a ^ 2) + 1) := by
  have h2 := sin_multiple 2 a
  have h3 := sin_multiple 3 a
  have h4 := sin_multiple 4 a
  have h5 := sin_multiple 5 a
  simp only [W, bracketR, Finset.sum_range_succ, Finset.sum_range_zero] at h2 h3 h4 h5
  norm_num [Nat.choose] at h2 h3 h4 h5
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h2]
  · rw [h3]; ring
  · rw [h4]; ring
  · rw [h5]; ring

/-! ## `cos(na)` (line 177; the left-hand page of `diary2/page7.jpg`) -/

/-- **`2 cos(na)` as a difference of two brackets** (the standard form, not the notebook's):
`2 cos((n+1)a) = W(n+2) − W(n)` at `x = 2 cos a`; that is, `2 cos(na) sin a = sin((n+1)a) − sin((n−1)a)`. -/
theorem two_cos_multiple (n : ℕ) (a : ℝ) :
    2 * cos (((n + 1 : ℕ) : ℝ) * a) = W (n + 2) (2 * cos a) - W n (2 * cos a) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h : W 3 (2 * cos a) = (2 * cos a) ^ 2 - 1 := by
      rw [W_rule, W_two, W_one]; ring
    rw [h, W_one, show (((1 + 1 : ℕ) : ℝ)) * a = 2 * a by push_cast; ring, cos_two_mul]
    ring
  | more n h0 h1 =>
    -- cos((n+3)a) = 2 cos a · cos((n+2)a) − cos((n+1)a)
    have key : cos (((n + 2 + 1 : ℕ) : ℝ) * a)
        = 2 * cos a * cos (((n + 1 + 1 : ℕ) : ℝ) * a) - cos (((n + 1 : ℕ) : ℝ) * a) := by
      have e1 : ((n + 2 + 1 : ℕ) : ℝ) * a = ((n + 1 + 1 : ℕ) : ℝ) * a + a := by push_cast; ring
      have e2 : ((n + 1 : ℕ) : ℝ) * a = ((n + 1 + 1 : ℕ) : ℝ) * a - a := by push_cast; ring
      rw [e1, e2, cos_add, cos_sub]
      ring
    have r1 := W_rule (2 * cos a) (n + 2)
    have r2 := W_rule (2 * cos a) (n + 1)
    have r3 := W_rule (2 * cos a) n
    rw [key]
    linear_combination (2 * cos a) * h1 - h0 - r1 + r3

/-- **Notebook line 177 (`page7.jpg`): the notebook's formula for `cos(na)`.**
"cos na = 2ⁿ⁻¹cosⁿa − (ⁿC₁) 2ⁿ⁻³cosⁿ⁻²a + (ⁿ⁻¹C₂ − 1) 2ⁿ⁻⁵cosⁿ⁻⁴a − (ⁿ⁻²C₃ − ⁿ⁻⁴C₁) 2ⁿ⁻⁷cosⁿ⁻⁶a + …,
(ⁿ⁻ᵃC_{a+1} − ⁿ⁻ᵃ⁻²C_{a−1}) 2^{n−(2a+3)} cos^{n−(2a+2)} a."

Multiplied by `2 · 2 cos a` to clear the negative powers of 2, the notebook's formula says
`2 cos a · 2 cos(na) = W(n+2) − W(n−2)` at `x = 2 cos a`: the coefficient of `x^{n+1−2j}` on the right is
`(−1)ʲ (ⁿ⁺¹⁻ʲC_j − ⁿ⁻¹⁻ʲC_{j−2})`, which with `j = a + 1` is the notebook's `ⁿ⁻ᵃC_{a+1} − ⁿ⁻ᵃ⁻²C_{a−1}`. Here
`n` is written `n + 2` so that `n − 2` is a whole number; `cos_small` gives `n = 2, …, 6` in the notebook's
own form. Classical (`cos(na) = T_n(cos a)`, Chebyshev's polynomial of the first kind); the usual way to
write the coefficient is `(n/(n−j)) · ⁿ⁻ʲC_j` (see `coefficient_forms`).

The notebook's formula is correct. It is equivalent to `sin((n+2)a) − sin((n−2)a) = 2 cos(na) · sin 2a`, which
is probably how it was found from the `sin(na)` formula.

*Faithfulness: STATEMENT ONLY. The notebook gives the formula with no proof. Proved from the rule for the
bracket.* -/
theorem cos_multiple (n : ℕ) (a : ℝ) :
    2 * cos a * (2 * cos (((n + 2 : ℕ) : ℝ) * a)) = W (n + 4) (2 * cos a) - W n (2 * cos a) := by
  have h : 2 * cos (((n + 2 : ℕ) : ℝ) * a) = W (n + 3) (2 * cos a) - W (n + 1) (2 * cos a) :=
    two_cos_multiple (n + 1) a
  have r1 : W (n + 4) (2 * cos a) = 2 * cos a * W (n + 3) (2 * cos a) - W (n + 2) (2 * cos a) :=
    W_rule (2 * cos a) (n + 2)
  have r2 := W_rule (2 * cos a) n
  linear_combination (2 * cos a) * h - r1 + r2

/-- **The notebook's coefficients and the usual ones agree.** For `j ≥ 2`, writing `j = i + 2` and
`n − 1 − j = u`: the notebook's `ⁿ⁺¹⁻ʲC_j − ⁿ⁻¹⁻ʲC_{j−2}` is `ᵘ⁺²C_{i+2} − ᵘC_i`, and it equals
`ᵘ⁺¹C_{i+2} + ᵘC_{i+1} = ⁿ⁻ʲC_j + ⁿ⁻ʲ⁻¹C_{j−1}`, the coefficient that comes from
`2 cos(na) sin a = sin((n+1)a) − sin((n−1)a)`. -/
theorem coefficient_forms (u i : ℕ) :
    (u + 2).choose (i + 2) = u.choose i + ((u + 1).choose (i + 2) + u.choose (i + 1)) := by
  rw [Nat.choose_succ_succ (u + 1) (i + 1), Nat.choose_succ_succ u i]
  ring

/-- **The first cases of the notebook's `cos(na)` formula, in its own form** (the coefficients written as
on the page: `ⁿC₁`, `ⁿ⁻¹C₂ − 1`, `ⁿ⁻²C₃ − ⁿ⁻⁴C₁`), multiplied by 2 to clear `2⁻¹`:
`n = 2, 3, 4, 5, 6`. -/
theorem cos_small (a : ℝ) :
    2 * cos (2 * a) = 2 ^ 2 * cos a ^ 2 - ((2 : ℕ).choose 1 : ℝ) ∧
      cos (3 * a) = 2 ^ 2 * cos a ^ 3 - ((3 : ℕ).choose 1 : ℝ) * cos a ∧
      2 * cos (4 * a) = 2 ^ 4 * cos a ^ 4 - ((4 : ℕ).choose 1 : ℝ) * 2 ^ 2 * cos a ^ 2
        + (((3 : ℕ).choose 2 : ℝ) - 1) ∧
      cos (5 * a) = 2 ^ 4 * cos a ^ 5 - ((5 : ℕ).choose 1 : ℝ) * 2 ^ 2 * cos a ^ 3
        + (((4 : ℕ).choose 2 : ℝ) - 1) * cos a ∧
      2 * cos (6 * a) = 2 ^ 6 * cos a ^ 6 - ((6 : ℕ).choose 1 : ℝ) * 2 ^ 4 * cos a ^ 4
        + (((5 : ℕ).choose 2 : ℝ) - 1) * 2 ^ 2 * cos a ^ 2
        - (((4 : ℕ).choose 3 : ℝ) - ((2 : ℕ).choose 1 : ℝ)) := by
  have h2 := two_cos_multiple 1 a
  have h3 := two_cos_multiple 2 a
  have h4 := two_cos_multiple 3 a
  have h5 := two_cos_multiple 4 a
  have h6 := two_cos_multiple 5 a
  simp only [W, bracketR, Finset.sum_range_succ, Finset.sum_range_zero] at h2 h3 h4 h5 h6
  norm_num [Nat.choose] at h2 h3 h4 h5 h6 ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [h2, h3, h4, h5, h6]

/-! ## `sin(ab)` two ways (lines 188–197; the right-hand page of `diary2/page7.jpg`) -/

/-- **Notebook lines 188–189, (i) and (ii).** "sin(ab) = sin a [(2 cos a)^{b−1} − ᵇ⁻²C₁ (2 cos a)^{b−3} + …]
…(i); sin ab = sin b [(2 cos b)^{a−1} − ᵃ⁻²C₁ (2 cos b)^{a−3} + …] …(ii)". Here `a` and `b` are whole numbers,
used both as multipliers and as angles (in radians).

*Faithfulness: FAITHFUL. The `sin(na)` formula applied twice, as in the notebook.* -/
theorem sin_mul_two_ways (a b : ℕ) :
    sin ((a : ℝ) * b) = sin a * W b (2 * cos a) ∧ sin ((a : ℝ) * b) = sin b * W a (2 * cos b) := by
  constructor
  · rw [mul_comm]
    exact sin_multiple b a
  · exact sin_multiple a b

/-- **Notebook lines 190–191, (iii).** "Equating and transposing (i) and (ii),
sin b / sin a = [(2 cos a)^{b−1} − …] / [(2 cos b)^{a−1} − …]."

*Faithfulness: FAITHFUL, DETAIL ADDED. The division needs `sin a ≠ 0` and a non-zero denominator, which the
notebook does not say.* -/
theorem ratio_iii (a b : ℕ) (ha : sin (a : ℝ) ≠ 0) (hW : W a (2 * cos (b : ℝ)) ≠ 0) :
    sin (b : ℝ) / sin a = W b (2 * cos (a : ℝ)) / W a (2 * cos (b : ℝ)) := by
  obtain ⟨h1, h2⟩ := sin_mul_two_ways a b
  rw [div_eq_div_iff ha hW, ← h2, h1, mul_comm]

/-- **Notebook lines 192–194, (iv).** "Again, when a = F(b): sin b = sin a [(2 cos a)^{b/a − 1} − …]
⇒ sin b / sin a = (2 cos a)^{b/a − 1} − ᵇ/ᵃ⁻²C₁ (2 cos a)^{b/a − 3} + …". With `b = k a`.

*Faithfulness: FAITHFUL.* -/
theorem ratio_iv (a k : ℕ) :
    sin (((k * a : ℕ) : ℝ)) = sin a * W k (2 * cos (a : ℝ)) := by
  have h := sin_multiple k (a : ℝ)
  rwa [show (k : ℝ) * (a : ℝ) = ((k * a : ℕ) : ℝ) by push_cast; ring] at h

/-- **Notebook lines 196–197 (scan of page 7).** "Again equating (iii) and (iv) (when a = F(b)), and
transposing, [(2 cos a)^{b−1} − ᵇ⁻²C₁ (2 cos a)^{b−3} + …] / [(2 cos a)^{b/a − 1} − …] = (2 cos b)^{a−1} − … + …".
With `b = k a`: the bracket of order `b` at `2 cos a` is the product of the bracket of order `b/a` at
`2 cos a` and the bracket of order `a` at `2 cos b`.

In modern terms it is the composition rule for Chebyshev polynomials,
`U_{mn−1}(x) = U_{n−1}(x) · U_{m−1}(T_n(x))`, at the angle `a`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The cancellation of `sin a` needs `sin a ≠ 0`.* -/
theorem bracket_composition (a k : ℕ) (ha : sin (a : ℝ) ≠ 0) :
    W (k * a) (2 * cos (a : ℝ)) = W k (2 * cos (a : ℝ)) * W a (2 * cos (((k * a : ℕ) : ℝ))) := by
  obtain ⟨h1, h2⟩ := sin_mul_two_ways a (k * a)
  have h3 := ratio_iv a k
  -- sin a · W_b(2 cos a) = sin(ab) = sin b · W_a(2 cos b) = sin a · W_k(2 cos a) · W_a(2 cos b)
  have h4 : sin (a : ℝ) * W (k * a) (2 * cos (a : ℝ))
      = sin (a : ℝ) * (W k (2 * cos (a : ℝ)) * W a (2 * cos (((k * a : ℕ) : ℝ)))) := by
    rw [← h1, h2, h3]
    ring
  exact mul_left_cancel₀ ha h4

/-- The same for any angle `θ` (not in the notebook): `W_{nk}(2 cos θ) = W_k(2 cos θ) · W_n(2 cos kθ)`
when `sin θ ≠ 0`. -/
theorem bracket_composition_real (n k : ℕ) (θ : ℝ) (hθ : sin θ ≠ 0) :
    W (n * k) (2 * cos θ) = W k (2 * cos θ) * W n (2 * cos (k * θ)) := by
  have h1 := sin_multiple (n * k) θ
  have h2 := sin_multiple n (k * θ)
  have h3 := sin_multiple k θ
  have h4 : sin θ * W (n * k) (2 * cos θ) = sin θ * (W k (2 * cos θ) * W n (2 * cos (k * θ))) := by
    rw [← h1, ← mul_assoc, ← h3, ← h2]
    push_cast
    ring_nf
  exact mul_left_cancel₀ hθ h4

end Rediscovery.V2.MultipleAngles
