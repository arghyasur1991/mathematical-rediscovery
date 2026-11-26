import Mathlib

/-!
# Volume 3, lines 5074–5181 and 5629–5642: "Ch-12 contd.", recurrences `T_n = Σ a_m T_{n−m} + f(n)`

Notebook: `diary/volume_3/advanced_mathematics.md` lines 5074–5181 (the passage begins at line 5030, in the
file before this one; lines 5030–5081 are used here as far as lines 5074–5081 need them) and lines 5629–5642
("Ch-12 contd., eg. 2").

The index is `n` on the page throughout, and the constants are a small `c`. On `page116.jpg` the page has
`K_m^n` in every line: after "the I.F = a^{−n}" it writes "∴ d/dn (a^{−n} T_n) = Σ c′_m K_m^n", leaving out
the factor `a^{−n}` on the right, and goes on with `K_m^n` ("a^{−n} T_n − T₀ = Σ c_m (K_m^n − 1) where c_m =
c′_m/log K_m"). The facing page then takes `K_i` as the roots of the equation with `b_m = a_m/a^m`, which are
the first roots divided by `a`; with that meaning the closed form is right. On `page127.jpg` the page has
`d²T_n/dn` (for `dn²`) in two lines, a slip of the pen.

The order followed here is the order of writing.

## What the passage does

Chapter 12 ("Series revisited", line 4197) solves `T_n = Σ_{i=1}^{r} a_i T_{n−i}` as `T_n = Σ b_i k_i^n`, the
`k_i` being the roots of `x^r − a₁x^{r−1} − … − a_r = 0`. Here a term `f(n)` is added on the right.

1. `f(n) = C` (lines 5030–5081): `S_n = T_n − T_{n−1}` satisfies the relation without `C`; summing,
   `T_n = T₀ + Σ (b_m k_m/(k_m − 1))(k_m^n − 1)`; putting this back into the relation gives
   `T₀ − Σ b_m k_m/(k_m − 1) = C/(1 − Σ a_i)`, and so **`T_n = Σ C_m k_m^n + C/(1 − Σ a_i)`**
   (`closed_form_constant`).
2. `f(n) = C₁n + C₂` (page 115, left): the same device once more, and the closed form
   `T_n = Σ C_m K_m^n + (C₁n + C₂)/(1 − Σ a_m) − C₁ Σ m a_m/(1 − Σ a_m)²` (`linear_particular`).
3. In general `T_n` is "composed of two parts", an *exponential part* which satisfies the relation without
   `f`, and a *polynomial part* which satisfies the relation itself (`two_parts`). On the page: "also called
   characteristic", "also called particular polynomial": the complementary function and the particular
   solution of the theory of linear difference equations.
4. "Another method … by successive differentiation": `n` is treated as a real variable `u`, and the
   relation is differentiated until `f` disappears (`derivative_relation`, `integrate_exponentials`). Used
   for `f(n) = aⁿ` (lines 5142–5181: `S_u = T_u log a − dT_u/du`) and for `f(n) = C sin n` (lines 5629–5642:
   `S_n = d²T_n/dn² + T_n`).

The closed forms are right. The method of item 4 has a gap that the notebook does not notice: for a
function of a real variable, satisfying the relation `S_u = Σ a_m S_{u−m}` does not make `S_u` a sum
`Σ C_m K_m^u` with constant `C_m` (the coefficients may be any functions of period 1). The steps before and
after that one are formalized; the closed forms are checked directly (`exponential_particular`).

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `T_n = Σ_{m=1}^{r} a_m T_{n−m} + f(n)` | the relation, for `n ≥ r` | `Satisfies r a f T` |
| `Σ a_i`, `Σ m a_m` | sums over `1 ≤ m ≤ r` | `∑ m ∈ Icc 1 r, a m`, `∑ m ∈ Icc 1 r, m * a m` |
| `k_m` (`K_m`), `b_m`, `C_m` | the roots and the constants | functions `k b c : ι → K` on a finite index set `J` |
| `dT_u/du` | derivative with respect to the index | `HasDerivAt` |
-/

namespace Rediscovery.V3.Forcing4501

open Finset

section discrete

variable {K : Type*} [Field K]

/-- `T_n = Σ_{m=1}^{r} a_m T_{n−m} + f(n)` for all `n ≥ r`. -/
def Satisfies (r : ℕ) (a : ℕ → K) (f : ℕ → K) (T : ℕ → K) : Prop :=
  ∀ n, r ≤ n → T n = ∑ m ∈ Icc 1 r, a m * T (n - m) + f n

/-! ### `f(n) = C` (lines 5030–5081) -/

/-- **Notebook lines 5034–5042 and, for `f(n) = C₁n + C₂`, line 5114.** "let T_n = Σ a_m T_{n−m} + C and
T_{n−1} = Σ a_m T_{n−m−1} + C ∴ T_n − T_{n−1} = Σ a_m (T_{n−m} − T_{n−m−1}). let S_n = T_n − T_{n−1}. Then
S_n = Σ a_m S_{n−m}"; "then we'll write S_n = T_n − T_{n−1} so that S_n = Σ a_m S_{n−m} + C₁".

For any `f`: the differences satisfy the relation with `f(n) − f(n−1)` in place of `f(n)`.

*Faithfulness: FAITHFUL.* -/
theorem difference {r : ℕ} {a f T : ℕ → K} (h : Satisfies r a f T) {n : ℕ} (hn : r + 1 ≤ n) :
    T n - T (n - 1) = ∑ m ∈ Icc 1 r, a m * (T (n - m) - T (n - m - 1)) + (f n - f (n - 1)) := by
  have h1 := h n (by omega)
  have h2 := h (n - 1) (by omega)
  have e : ∑ m ∈ Icc 1 r, a m * T (n - 1 - m) = ∑ m ∈ Icc 1 r, a m * T (n - m - 1) :=
    sum_congr rfl fun m _ => by rw [Nat.sub_right_comm]
  rw [e] at h2
  rw [h1, h2]
  simp only [mul_sub, sum_sub_distrib]
  ring

/-- **Notebook line 5042.** "Thus T_n = Σ_{m=1}^{n} S_m + T₀".

*Faithfulness: FAITHFUL.* -/
theorem telescope (T : ℕ → K) (n : ℕ) : T n = ∑ m ∈ Icc 1 n, (T m - T (m - 1)) + T 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), Nat.add_sub_cancel]
    linear_combination ih

/-- **Notebook lines 5042–5048 and 5042, equation (i).** "Closed form of S_n is, as we know
S_n = Σ b_m k_m^n ∴ T_n = T_{n−1} + Σ b_m k_m^n. Similarly, T_{n−1} = T_{n−2} + Σ b_m k_m^{n−1}. Adding, …
T_n = T₀ + Σ b_m k_m (k_m^n − 1)/(k_m − 1)".

*Faithfulness: FAITHFUL (the sum of the geometric progression, by induction).* -/
theorem equation_i {ι : Type*} {J : Finset ι} {b k : ι → K} {T : ℕ → K}
    (hS : ∀ n, 1 ≤ n → T n - T (n - 1) = ∑ j ∈ J, b j * k j ^ n) (hk : ∀ j ∈ J, k j ≠ 1) (n : ℕ) :
    T n = T 0 + ∑ j ∈ J, b j * k j / (k j - 1) * (k j ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hS (n + 1) (by omega)
    rw [Nat.add_sub_cancel] at h
    have e : ∑ j ∈ J, b j * k j / (k j - 1) * (k j ^ (n + 1) - 1)
        = ∑ j ∈ J, b j * k j / (k j - 1) * (k j ^ n - 1) + ∑ j ∈ J, b j * k j ^ (n + 1) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hne : k j - 1 ≠ 0 := sub_ne_zero.mpr (hk j hj)
      field_simp
      ring
    rw [e]
    linear_combination h + ih

/-- **Notebook lines 5066–5074 (page 114, right).** "Since this is an identity, the following terms must
vanish: 1) a_r + a_{r−1} k_m + … + a₁ k_m^{r−1} − k_m^r for m = 1, 2, …, r; 2) (1 − Σ a_i)(T₀ − Σ b_m k_m/(k_m
− 1)) − C. From 1), k_m = root of eqⁿ x^r − a₁x^{r−1} − a₂x^{r−2} − … − a_r = 0 … From 2), T₀ = Σ b_m k_m/(k_m
− 1) + C/(1 − Σ a_i)."

In the form: if `T_n = D + Σ c_m k_m^n` with the `k_m` roots of the equation, and `T` satisfies the relation
at `n = r`, then `(1 − Σ a_i)·D = C`. (`D` is the notebook's `T₀ − Σ b_m k_m/(k_m − 1)`.)

*Faithfulness: FAITHFUL, DETAIL ADDED. The substitution into the relation is carried out; the page gives
only its outcome. The page reads the outcome as "these terms must vanish", which needs the `k_m^n` to be
independent; here the direction used is the other one: 1) is known (that is how the `k_m` were found), and
2) follows.* -/
theorem constant_term {ι : Type*} {J : Finset ι} {r : ℕ} {a : ℕ → K} {C D : K} {c k : ι → K}
    {T : ℕ → K} (hroot : ∀ j ∈ J, k j ^ r = ∑ m ∈ Icc 1 r, a m * k j ^ (r - m))
    (hform : ∀ n, T n = D + ∑ j ∈ J, c j * k j ^ n)
    (hrec : T r = ∑ m ∈ Icc 1 r, a m * T (r - m) + C) :
    (1 - ∑ m ∈ Icc 1 r, a m) * D = C := by
  have e1 : ∑ m ∈ Icc 1 r, a m * T (r - m)
      = (∑ m ∈ Icc 1 r, a m) * D + ∑ j ∈ J, c j * k j ^ r := by
    have : ∀ m ∈ Icc 1 r, a m * T (r - m) = a m * D + ∑ j ∈ J, c j * (a m * k j ^ (r - m)) := by
      intro m _
      rw [hform, mul_add, mul_sum]
      congr 1
      exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, ← sum_mul, sum_comm]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_sum, hroot j hj]
  rw [e1, hform r] at hrec
  linear_combination hrec

/-- **Notebook lines 5074–5081.** "∴ from (i), T_n = T₀ + Σ (b_m k_m/(k_m − 1))(k_m^n − 1) = C/(1 − Σ a_i) + Σ
(b_m k_m/(k_m − 1)) k_m^n. Putting, C_m = b_m k_m/(k_m − 1), we get T_n = Σ_{m=1}^{r} C_m k_m^n + C/(1 − Σ
a_i) where K_i are roots of eqⁿ x^r − a₁x^{r−1} − … − a_r = 0."

Hypotheses: `T` satisfies the relation with the constant `C`; its differences are `Σ b_m k_m^n` (Chapter 12's
closed form for the relation without `C`); the `k_m` are roots of the equation, none equal to 1; and
`Σ a_i ≠ 1`.

Classical: the general solution of a linear difference equation with constant coefficients and a
constant right-hand side (complementary function plus the particular solution `C/(1 − Σ a_i)`).

*Faithfulness: FAITHFUL, DETAIL ADDED (the conditions `k_m ≠ 1` and `Σ a_i ≠ 1`, which the formula needs and
the page does not state here; `k_i ≠ 1` is stated at line 4205).* -/
theorem closed_form_constant {ι : Type*} {J : Finset ι} {r : ℕ} {a : ℕ → K} {C : K} {b k : ι → K}
    {T : ℕ → K} (hT : Satisfies r a (fun _ => C) T)
    (hS : ∀ n, 1 ≤ n → T n - T (n - 1) = ∑ j ∈ J, b j * k j ^ n)
    (hroot : ∀ j ∈ J, k j ^ r = ∑ m ∈ Icc 1 r, a m * k j ^ (r - m)) (hk : ∀ j ∈ J, k j ≠ 1)
    (ha : ∑ m ∈ Icc 1 r, a m ≠ 1) (n : ℕ) :
    T n = ∑ j ∈ J, b j * k j / (k j - 1) * k j ^ n + C / (1 - ∑ m ∈ Icc 1 r, a m) := by
  have hi := equation_i hS hk
  have hform : ∀ n, T n = (T 0 - ∑ j ∈ J, b j * k j / (k j - 1))
      + ∑ j ∈ J, b j * k j / (k j - 1) * k j ^ n := by
    intro n
    rw [hi n]
    simp only [mul_sub, mul_one, sum_sub_distrib]
    ring
  have hD : (1 - ∑ m ∈ Icc 1 r, a m) * (T 0 - ∑ j ∈ J, b j * k j / (k j - 1)) = C :=
    constant_term hroot hform (hT r le_rfl)
  have hne : 1 - ∑ m ∈ Icc 1 r, a m ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  rw [hform n, ← hD]
  field_simp
  ring

/-- **The matrix equation at the head of page 115 (left):** "[K₁ K₂ … K_r; K₁² K₂² … K_r²; …; K₁^r …
K_r^r][C₁; C₂; …; C_r] = [T₁ − d; T₂ − d; …; T_r − d] where d = C/(1 − Σ a_i), provided K is not a singular
matrix". Row `i` of it.

*Faithfulness: FAITHFUL (the closed form at `n = i`).* -/
theorem matrix_row {ι : Type*} {J : Finset ι} {c k : ι → K} {T : ℕ → K} {d : K}
    (h : ∀ n, T n = ∑ j ∈ J, c j * k j ^ n + d) (i : ℕ) : ∑ j ∈ J, k j ^ i * c j = T i - d := by
  rw [h i]
  simp only [mul_comm]
  ring

/-! ### `f(n) = C₁n + C₂` (page 115, left; lines 5092–5114) -/

/-- **Notebook line 5114.** "Similarly, if T_n = Σ_{m=1}^{r} a_m T_{n−m} + C₁n + C₂ then we'll write
S_n = T_n − T_{n−1} so that S_n = Σ a_m S_{n−m} + C₁."

*Faithfulness: FAITHFUL.* -/
theorem linear_difference {r : ℕ} {a T : ℕ → K} {C₁ C₂ : K}
    (h : Satisfies r a (fun n => C₁ * n + C₂) T) {n : ℕ} (hn : r + 1 ≤ n) :
    T n - T (n - 1) = ∑ m ∈ Icc 1 r, a m * (T (n - m) - T (n - m - 1)) + C₁ := by
  rw [difference h hn]
  congr 1
  have : ((n - 1 : ℕ) : K) = (n : K) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [this]
  ring

/-- **Notebook lines 5098–5100 (the last, uncrossed form on the page).** "[The closed form in this case is
T_n = Σ C_m K_m^n + (C₁n + C₂)/(1 − Σ a_m) − C₁ Σ m a_m/(1 − Σ a_m)²]": the part without the `K_m` satisfies the
relation `φ(n) = Σ a_m φ(n−m) + C₁n + C₂` by itself.

*Faithfulness: FAITHFUL, DETAIL ADDED (the page states the formula; that it satisfies the relation is
checked here by substitution).* -/
theorem linear_particular {r : ℕ} {a : ℕ → K} {C₁ C₂ : K} (ha : ∑ m ∈ Icc 1 r, a m ≠ 1) :
    Satisfies r a (fun n => C₁ * n + C₂)
      (fun n => (C₁ * n + C₂) / (1 - ∑ m ∈ Icc 1 r, a m)
        - C₁ * (∑ m ∈ Icc 1 r, m * a m) / (1 - ∑ m ∈ Icc 1 r, a m) ^ 2) := by
  intro n hn
  beta_reduce
  have hne : 1 - ∑ m ∈ Icc 1 r, a m ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  generalize hA : ∑ m ∈ Icc 1 r, a m = A at *
  generalize hB : ∑ m ∈ Icc 1 r, (m : K) * a m = B
  have e1 : ∀ m ∈ Icc 1 r, a m * ((C₁ * ((n - m : ℕ) : K) + C₂) / (1 - A) - C₁ * B / (1 - A) ^ 2)
      = a m * ((C₁ * n + C₂) / (1 - A) - C₁ * B / (1 - A) ^ 2) - C₁ / (1 - A) * ((m : K) * a m) := by
    intro m hm
    have hm' := mem_Icc.mp hm
    rw [Nat.cast_sub (by omega)]
    ring
  rw [sum_congr rfl e1, sum_sub_distrib, ← sum_mul, ← mul_sum, hA, hB]
  field_simp
  ring

/-! ### The two parts (page 115: foot of the left-hand page, and lines 5113–5123) -/

/-- **Notebook lines 5113–5123 (page 115, right) and the sentence before them.** "In general, we see that if
T_n = Σ a_m T_{n−m} + f(n) where f(n) is a polynomial in n then T_n = Σ C_m K_m^n + φ(n), where φ(n) is a
polynomial in n such that φ_n = Σ a_m φ_{n−m} + f(n). As such, T_n is composed of two parts: 1) Σ C_m K_m^n is
called the exponential part E(n), which satisfies E(n) = Σ a_m E(n−m) and 2) φ(n) is called the polynomial
part, which itself satisfies the general relation φ(n) = Σ a_m φ(n−m) + f(n)."

For any `f`: when `φ` satisfies the relation, `T` satisfies it exactly when `T − φ` satisfies the relation
without `f`.

Classical: general solution = complementary function + particular solution.

*Faithfulness: FAITHFUL for the decomposition. That a polynomial `φ` exists for every polynomial `f` is
asserted on the page and shown only for degree 0 and 1 (`closed_form_constant`, `linear_particular`); it is
true when `Σ a_m ≠ 1` and is not formalized in general.* -/
theorem two_parts {r : ℕ} {a f φ T : ℕ → K} (hφ : Satisfies r a f φ) :
    Satisfies r a f T ↔ Satisfies r a (fun _ => 0) (fun n => T n - φ n) := by
  constructor
  · intro hT n hn
    simp only [mul_sub, sum_sub_distrib, add_zero]
    rw [hT n hn, hφ n hn]
    ring
  · intro hE n hn
    have h1 := hE n hn
    simp only [mul_sub, sum_sub_distrib, add_zero] at h1
    rw [hφ n hn] at h1
    linear_combination h1

/-! ### `f(n) = aⁿ` (lines 5142–5181): the closed form -/

/-- **Notebook lines 5170–5177.** "Closed form in this case, is T₀ = Σ c_m + 1/(1 − Σ b_m) … ∴ T_n = aⁿ(Σ c_m
K_m^n + 1/(1 − Σ b_m)) = aⁿ(Σ c_m K_m^n + d) where, d = 1/(1 − Σ a_m/a^m)": the term `d·aⁿ` satisfies the
relation with `f(n) = aⁿ` by itself.

Written with `x` for the notebook's `a`, the letter `a` being taken by the coefficients.

*Faithfulness: FAITHFUL, DETAIL ADDED (checked by substitution; the page reaches it by the method of
differentiation, see `derivative_relation`).* -/
theorem exponential_particular {r : ℕ} {a : ℕ → K} {x : K} (hx : x ≠ 0)
    (hd : ∑ m ∈ Icc 1 r, a m / x ^ m ≠ 1) :
    Satisfies r a (fun n => x ^ n) (fun n => 1 / (1 - ∑ m ∈ Icc 1 r, a m / x ^ m) * x ^ n) := by
  intro n hn
  beta_reduce
  have hne : 1 - ∑ m ∈ Icc 1 r, a m / x ^ m ≠ 0 := sub_ne_zero.mpr (Ne.symm hd)
  have e : ∑ m ∈ Icc 1 r, a m * (1 / (1 - ∑ m ∈ Icc 1 r, a m / x ^ m) * x ^ (n - m))
      = 1 / (1 - ∑ m ∈ Icc 1 r, a m / x ^ m) * x ^ n * ∑ m ∈ Icc 1 r, a m / x ^ m := by
    rw [mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have hm' := mem_Icc.mp hm
    have hp : x ^ n = x ^ (n - m) * x ^ m := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hxm : x ^ m ≠ 0 := pow_ne_zero m hx
    rw [hp]
    field_simp
  rw [e]
  generalize ∑ m ∈ Icc 1 r, a m / x ^ m = A at *
  field_simp
  ring

/-- **Notebook lines 5172–5176.** "and K_i is the solⁿ of eqⁿ x^r − b₁x^{r−1} − b₂x^{r−2} … − b_r = 0 where
b_m = a_m/a^m ∴ T_n = aⁿ(Σ c_m K_m^n + 1/(1 − Σ b_m))": dividing `T_n` by `aⁿ` turns the relation into one
with the coefficients `b_m = a_m/a^m` and the constant term 1 (the case of `closed_form_constant`). (The
page has no dash on `K` here: the `K_i` of this page are the roots of the equation with the `b_m`.)

*Faithfulness: FAITHFUL, DETAIL ADDED (the reduction is implicit in the page's last formula).* -/
theorem exponential_reduction {r : ℕ} {a T : ℕ → K} {x : K} (hx : x ≠ 0)
    (h : Satisfies r a (fun n => x ^ n) T) :
    Satisfies r (fun m => a m / x ^ m) (fun _ => 1) (fun n => T n / x ^ n) := by
  intro n hn
  beta_reduce
  have hxn : x ^ n ≠ 0 := pow_ne_zero n hx
  have e : ∑ m ∈ Icc 1 r, a m / x ^ m * (T (n - m) / x ^ (n - m))
      = (∑ m ∈ Icc 1 r, a m * T (n - m)) / x ^ n := by
    rw [sum_div]
    refine sum_congr rfl fun m hm => ?_
    have hm' := mem_Icc.mp hm
    have hp : x ^ n = x ^ (n - m) * x ^ m := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hxm : x ^ m ≠ 0 := pow_ne_zero m hx
    have hxnm : x ^ (n - m) ≠ 0 := pow_ne_zero _ hx
    rw [hp]
    field_simp
  have hn' : T n = ∑ m ∈ Icc 1 r, a m * T (n - m) + x ^ n := h n hn
  rw [e, hn']
  field_simp

end discrete

/-! ## "Another method": differentiation with respect to the index (page 115 right; pages 116, 127) -/

section calculus

/-- **Notebook lines 5128–5129, 5147–5148, 5631–5632: the relation may be differentiated.** "If
T_u = Σ a_m T_{u−m} + C ⟹ dT_u/du = Σ a_m dT_{u−m}/du"; "Let T_u = Σ a_m T_{u−m} + aᵘ. So, dT_u/du =
Σ a_m dT_{u−m}/d(u−m) + aᵘ log a".

`T` is a function of a real variable satisfying the relation for every real `u`, with derivative `T'`;
`g` is the added term, with derivative `g'`.

*Faithfulness: FAITHFUL (stated with the derivative of the library; the notebook takes `T_u` to be defined
and differentiable for real `u` without comment).* -/
theorem derivative_relation {r : ℕ} {a : ℕ → ℝ} {T T' g g' : ℝ → ℝ} (hT : ∀ u, HasDerivAt T (T' u) u)
    (hg : ∀ u, HasDerivAt g (g' u) u) (hrec : ∀ u, T u = ∑ m ∈ Icc 1 r, a m * T (u - m) + g u) (u : ℝ) :
    T' u = ∑ m ∈ Icc 1 r, a m * T' (u - m) + g' u := by
  have hs : HasDerivAt (fun u => ∑ m ∈ Icc 1 r, a m * T (u - m))
      (∑ m ∈ Icc 1 r, a m * T' (u - m)) u :=
    HasDerivAt.fun_sum fun m _ => ((hT (u - m)).comp_sub_const u m).const_mul (a m)
  have h1 : HasDerivAt (fun u => ∑ m ∈ Icc 1 r, a m * T (u - m) + g u)
      (∑ m ∈ Icc 1 r, a m * T' (u - m) + g' u) u := hs.add (hg u)
  have h2 : T = fun u => ∑ m ∈ Icc 1 r, a m * T (u - m) + g u := funext hrec
  rw [← h2] at h1
  exact (hT u).unique h1

/-- **Notebook lines 5128–5129.** For `f = C` the derivative satisfies the relation without `C`. -/
theorem derivative_constant {r : ℕ} {a : ℕ → ℝ} {T T' : ℝ → ℝ} {C : ℝ} (hT : ∀ u, HasDerivAt T (T' u) u)
    (hrec : ∀ u, T u = ∑ m ∈ Icc 1 r, a m * T (u - m) + C) (u : ℝ) :
    T' u = ∑ m ∈ Icc 1 r, a m * T' (u - m) := by
  have h := derivative_relation (g := fun _ => C) (g' := fun _ => 0) hT (fun u => hasDerivAt_const u C)
    hrec u
  rw [h, add_zero]

/-- **Notebook lines 5130–5136 (page 115, right).** "∴ dT_n/dn = Σ C_m K_m^n or ∫_{T₀}^{T_n} dT_n = ∫₀ⁿ Σ C_m
K_m^n dn or, T_n − T₀ = Σ (C_m/log K_m)(K_m^n − 1) or, T_n = T₀ + Σ C′_m (K_m^n − 1). Rest procedure is
similar."

For positive `K_m ≠ 1`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the integration, done here by showing that the difference of the two
sides has derivative 0). The hypothesis "dT_u/du = Σ C_m K_m^u" is the step the notebook does not justify;
see the header.* -/
theorem integrate_exponentials {ι : Type*} {J : Finset ι} {c K : ι → ℝ} {T : ℝ → ℝ}
    (hK : ∀ j ∈ J, 0 < K j ∧ K j ≠ 1) (hT : ∀ u, HasDerivAt T (∑ j ∈ J, c j * K j ^ u) u) (u : ℝ) :
    T u - T 0 = ∑ j ∈ J, c j / Real.log (K j) * (K j ^ u - 1) := by
  have hG : ∀ v, HasDerivAt (fun v => T v - ∑ j ∈ J, c j / Real.log (K j) * K j ^ v) 0 v := by
    intro v
    have h1 : HasDerivAt (fun v => ∑ j ∈ J, c j / Real.log (K j) * K j ^ v)
        (∑ j ∈ J, c j / Real.log (K j) * (K j ^ v * Real.log (K j))) v :=
      HasDerivAt.fun_sum fun j hj =>
        ((Real.hasStrictDerivAt_const_rpow (hK j hj).1 v).hasDerivAt).const_mul _
    have h2 := (hT v).sub h1
    have e : ∑ j ∈ J, c j * K j ^ v - ∑ j ∈ J, c j / Real.log (K j) * (K j ^ v * Real.log (K j)) = 0 := by
      rw [← sum_sub_distrib]
      refine sum_eq_zero fun j hj => ?_
      have hl : Real.log (K j) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (hK j hj).1 (hK j hj).2
      field_simp
      ring
    rwa [e] at h2
  have hconst := is_const_of_deriv_eq_zero (fun v => (hG v).differentiableAt) (fun v => (hG v).deriv) u 0
  simp only [Real.rpow_zero, mul_one] at hconst
  simp only [mul_sub, mul_one, sum_sub_distrib]
  linarith

/-- **Notebook lines 5147–5151 (page 116, left).** "for e.g; Let T_u = Σ a_m T_{u−m} + aᵘ. So, dT_u/du =
Σ a_m dT_{u−m}/d(u−m) + aᵘ log a or, we've S_u = T_u log a − dT_u/du = Σ a_m S_{u−m}".

Written with `x` for the notebook's `a`.

*Faithfulness: FAITHFUL.* -/
theorem exponential_S {r : ℕ} {a : ℕ → ℝ} {T T' : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hT : ∀ u, HasDerivAt T (T' u) u) (hrec : ∀ u, T u = ∑ m ∈ Icc 1 r, a m * T (u - m) + x ^ u) (u : ℝ) :
    T u * Real.log x - T' u = ∑ m ∈ Icc 1 r, a m * (T (u - m) * Real.log x - T' (u - m)) := by
  have h := derivative_relation (g := fun u => x ^ u) (g' := fun u => x ^ u * Real.log x) hT
    (fun u => (Real.hasStrictDerivAt_const_rpow hx u).hasDerivAt) hrec u
  rw [h, hrec u]
  simp only [mul_sub, sum_sub_distrib, add_mul, sum_mul]
  have e : ∑ m ∈ Icc 1 r, a m * T (u - m) * Real.log x = ∑ m ∈ Icc 1 r, a m * (T (u - m) * Real.log x) :=
    sum_congr rfl fun m _ => by ring
  rw [e]
  ring

/-- **Notebook lines 5152–5169 (page 116), with the factor the page leaves out.** The page: "∴ dT_n/dn − T_n
log a = Σ c′_m K_m^n. This is a linear differential eqⁿ with the I.F = a^{−n} ∴ d/dn (a^{−n} T_n) = Σ c′_m
K_m^n … Integrating both sides from n = 0 to n, a^{−n} T_n − T₀ = Σ c_m (K_m^n − 1) where c_m = c′_m/log K_m ∴
T_n = aⁿ(T₀ + Σ c_m (K_m^n − 1))". Multiplying by the integrating factor gives
`Σ c′_m K_m^n a^{−n} = Σ c′_m (K_m/a)^n` on the right: the page drops `a^{−n}`, and its `K_m` from that line
on stands for `K_m/a`. Proved here with `K_m/a` written out.

For positive `a` (here `x`) and positive `K_m ≠ a`.

*Faithfulness: CORRECTED (the factor `a^{−n}`; the integrating factor and the integration, through
`integrate_exponentials`, are the page's). The first line, "dT_n/dn − T_n log a = Σ c′_m K_m^n", is a
hypothesis; see the header.* -/
theorem integrating_factor {ι : Type*} {J : Finset ι} {c K : ι → ℝ} {T T' : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hK : ∀ j ∈ J, 0 < K j ∧ K j ≠ x) (hT : ∀ u, HasDerivAt T (T' u) u)
    (hode : ∀ u, T' u - T u * Real.log x = ∑ j ∈ J, c j * K j ^ u) (u : ℝ) :
    x ^ (-u) * T u - T 0 = ∑ j ∈ J, c j / Real.log (K j / x) * ((K j / x) ^ u - 1) := by
  have hK' : ∀ j ∈ J, 0 < K j / x ∧ K j / x ≠ 1 := fun j hj =>
    ⟨div_pos (hK j hj).1 hx, fun h => (hK j hj).2 ((div_eq_one_iff_eq hx.ne').mp h)⟩
  have hV : ∀ v, HasDerivAt (fun v => x ^ (-v) * T v) (∑ j ∈ J, c j * (K j / x) ^ v) v := by
    intro v
    have h1 : HasDerivAt (fun v : ℝ => x ^ (-v)) (x ^ (-v) * Real.log x * (-1)) v :=
      ((Real.hasStrictDerivAt_const_rpow hx (-v)).hasDerivAt).comp v (hasDerivAt_neg v)
    have h2 := h1.mul (hT v)
    have e : x ^ (-v) * Real.log x * (-1) * T v + x ^ (-v) * T' v = ∑ j ∈ J, c j * (K j / x) ^ v := by
      have : x ^ (-v) * Real.log x * (-1) * T v + x ^ (-v) * T' v
          = x ^ (-v) * (T' v - T v * Real.log x) := by ring
      rw [this, hode v, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [Real.div_rpow (hK j hj).1.le hx.le, Real.rpow_neg hx.le]
      field_simp
    rwa [e] at h2
  have h := integrate_exponentials hK' hV u
  simpa using h

/-- **Notebook lines 5630–5636 (page 127, right), "eg. 2".** "T_n = Σ a_m T_{n−m} + c Sin n. Here
S_n = Σ a_m S_{n−m}, where S_n = d²T_n/dn + T_n" (the page has `dn` for `dn²` here and in the next line: a slip
of the pen).

*Faithfulness: FAITHFUL.* -/
theorem sine_S {r : ℕ} {a : ℕ → ℝ} {T T' T'' : ℝ → ℝ} {C : ℝ} (hT : ∀ u, HasDerivAt T (T' u) u)
    (hT' : ∀ u, HasDerivAt T' (T'' u) u)
    (hrec : ∀ u, T u = ∑ m ∈ Icc 1 r, a m * T (u - m) + C * Real.sin u) (u : ℝ) :
    T'' u + T u = ∑ m ∈ Icc 1 r, a m * (T'' (u - m) + T (u - m)) := by
  have h1 : ∀ u, T' u = ∑ m ∈ Icc 1 r, a m * T' (u - m) + C * Real.cos u :=
    derivative_relation (g := fun u => C * Real.sin u) (g' := fun u => C * Real.cos u) hT
      (fun u => (Real.hasDerivAt_sin u).const_mul C) hrec
  have h2 := derivative_relation (g := fun u => C * Real.cos u) (g' := fun u => C * -Real.sin u) hT'
    (fun u => (Real.hasDerivAt_cos u).const_mul C) h1 u
  rw [h2, hrec u]
  simp only [mul_add, sum_add_distrib]
  ring

/-- **Notebook lines 5636–5639.** "∴ d²T_n/dn² + T_n = Σ C′_m K_m^n; T_n = (A cos n + B sin n) + (1/(D² + 1))
Σ C′_m K_m^n; T_n = A cos n + B sin n + Σ C′_m K_m^n/(1 + (log K_m)²)": the function on the right does satisfy
`T'' + T = Σ C′_m K_m^u`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the page writes the particular integral with the operator `D`;
here the two derivatives are computed).* -/
theorem sine_solution {ι : Type*} {J : Finset ι} {c K : ι → ℝ} (hK : ∀ j ∈ J, 0 < K j) (A B : ℝ) :
    ∃ Φ Φ' Φ'' : ℝ → ℝ,
      (∀ u, Φ u = A * Real.cos u + B * Real.sin u + ∑ j ∈ J, c j * K j ^ u / (1 + Real.log (K j) ^ 2)) ∧
      (∀ u, HasDerivAt Φ (Φ' u) u) ∧ (∀ u, HasDerivAt Φ' (Φ'' u) u) ∧
      ∀ u, Φ'' u + Φ u = ∑ j ∈ J, c j * K j ^ u := by
  refine ⟨fun u => A * Real.cos u + B * Real.sin u + ∑ j ∈ J, c j * K j ^ u / (1 + Real.log (K j) ^ 2),
    fun u => A * -Real.sin u + B * Real.cos u
      + ∑ j ∈ J, c j * (K j ^ u * Real.log (K j)) / (1 + Real.log (K j) ^ 2),
    fun u => A * -Real.cos u + B * -Real.sin u
      + ∑ j ∈ J, c j * (K j ^ u * Real.log (K j) * Real.log (K j)) / (1 + Real.log (K j) ^ 2),
    fun _ => rfl, ?_, ?_, ?_⟩
  · intro u
    refine (((Real.hasDerivAt_cos u).const_mul A).add ((Real.hasDerivAt_sin u).const_mul B)).add
      (HasDerivAt.fun_sum fun j hj => ?_)
    exact (((Real.hasStrictDerivAt_const_rpow (hK j hj) u).hasDerivAt).const_mul (c j)).div_const _
  · intro u
    refine ((((Real.hasDerivAt_sin u).neg).const_mul A).add ((Real.hasDerivAt_cos u).const_mul B)).add
      (HasDerivAt.fun_sum fun j hj => ?_)
    exact ((((Real.hasStrictDerivAt_const_rpow (hK j hj) u).hasDerivAt).mul_const _).const_mul
      (c j)).div_const _
  · intro u
    have e : ∑ j ∈ J, c j * (K j ^ u * Real.log (K j) * Real.log (K j)) / (1 + Real.log (K j) ^ 2)
        + ∑ j ∈ J, c j * K j ^ u / (1 + Real.log (K j) ^ 2) = ∑ j ∈ J, c j * K j ^ u := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have hpos : (1 + Real.log (K j) ^ 2) ≠ 0 := by positivity
      field_simp
      ring
    linear_combination e

/-- **Notebook lines 5641–5642.** "When n = 0, T₀ = A + Σ C′_m/(1 + (log K_m)²). When n = 1, T₁ = A cos 1 + B sin 1 +
Σ C′_m K_m/(1 + (log K_m)²)."

*Faithfulness: FAITHFUL.* -/
theorem sine_initial {ι : Type*} {J : Finset ι} {c K : ι → ℝ} (A B : ℝ) {Φ : ℝ → ℝ}
    (hΦ : ∀ u, Φ u = A * Real.cos u + B * Real.sin u + ∑ j ∈ J, c j * K j ^ u / (1 + Real.log (K j) ^ 2)) :
    Φ 0 = A + ∑ j ∈ J, c j / (1 + Real.log (K j) ^ 2) ∧
      Φ 1 = A * Real.cos 1 + B * Real.sin 1 + ∑ j ∈ J, c j * K j / (1 + Real.log (K j) ^ 2) := by
  constructor
  · rw [hΦ 0]
    simp
  · rw [hΦ 1]
    simp

end calculus

end Rediscovery.V3.Forcing4501
