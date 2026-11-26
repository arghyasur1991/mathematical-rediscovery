import Mathlib

/-!
# Volume 3, lines 3604–3669: "Chapter 10. Differentiation as a modulus of prime nos."

Notebook: `diary/volume_3/advanced_mathematics.md` lines 3604–3669. On `page80.jpg` the chapter opens "At
first we'll define that all nos. are modulo infinity. That's true."; on `page82.jpg` item 1) has "Here d = P −
1 (or ᵐN_P)" and item 2) is "f(x) = xⁿ. d = P".

The headings "Limit", "Derivative", "L-Hospital's Theorem" and "Some leading derivatives of some functions"
are **not** about the calculus of real functions. The chapter is the notebook's own construction: ordinary
arithmetic is "modulus infinity" (the only multiple of ∞ is 0), and replacing ∞ by a prime `P` turns "tends to
0" into "tends to a multiple of `P`". The derivative of `f` becomes

> `l = lt_{h₁ → d·m₁, h₂ → P·m₂} (f(x + h₁) − f(x))/h₂`, `m₁, m₂ ∈ Z`; `l (mod P)` is called the derivative of
> `f(x)` mod `P`, denoted `d^P/dx (f(x))`

where `d` is a period of `f` modulo `P`. With `m₁ = m₂ = 1` it is the **leading derivative**:
`(f(x + d) − f(x))/P`, taken modulo `P`.

In modern terms this is a difference quotient with step `P` (a "`p`-derivation"): for `f(x) = mˣ` it gives
`mˣ` times the **Fermat quotient** `(m^(P−1) − 1)/P`, and for a polynomial it gives the ordinary (formal)
derivative modulo `P`. The two examples the notebook works out are correct and are formalized. The general
definitions (limit modulo `P`, the general derivative, L'Hôpital's rule modulo `P`) are not precise enough to
state; the notebook itself marks the last "\*\* Not yet verified".

| Notebook | Meaning | Lean |
|---|---|---|
| `x ≡ y (mod P)`, `△_P(x) = △_P(y)` | the same remainder on division by `P` | `x ≡ y [ZMOD P]` |
| `d^P/dx f(x)` with `m₁ = m₂ = 1` | the leading derivative | `leading P d f x` |
| `q₀` | `(m^(P−1) − 1)/P` | `(m ^ (P - 1) - 1) / P` |
-/

namespace Rediscovery.V3.DerivModP3183

open Filter Topology

/-! ## "the basic properties of modulo `P`" (lines 3609–3615; `page80.jpg`) -/

/-- **Notebook line 3609, property 1.** "`0 (mod ∞)` is equivalent to `nP (mod P)` where `n ∈ Z`": the multiples
of `P` play the part of 0.

*Faithfulness: FAITHFUL (a restatement of the definition of a remainder).* -/
theorem property_1 (P n : ℤ) : n * P ≡ 0 [ZMOD P] :=
  Int.modEq_zero_iff_dvd.mpr (dvd_mul_left P n)

/-- **Notebook lines 3610–3611, property 2.** "`(x + nP) (mod P) ≡ x (mod P)`. This no. system is periodic with
period `P`."

*Faithfulness: FAITHFUL.* -/
theorem property_2 (P n x : ℤ) : x + n * P ≡ x [ZMOD P] := by
  have h := (Int.ModEq.refl x).add (property_1 P n)
  rwa [add_zero] at h

/-- **Notebook line 3612, property 3.** "Number system (modulo `P`) has `P` nos., i.e. `0, 1, 2, …, P−1`."

*Faithfulness: FAITHFUL.* -/
theorem property_3 (P : ℕ) [NeZero P] : Fintype.card (ZMod P) = P :=
  ZMod.card P

/-- **Notebook lines 3613–3614, property 4.** "`m/P (mod P)` is undefined if `P ≠ F(m)`. (This is equivalent to
`m/0 (mod ∞)`)": there is a `y` with `P·y ≡ m (mod P)` only when `P` is a factor of `m`.

*Faithfulness: FAITHFUL (the remark made precise).* -/
theorem property_4 (P m : ℤ) : (∃ y : ℤ, P * y ≡ m [ZMOD P]) ↔ P ∣ m := by
  constructor
  · rintro ⟨y, hy⟩
    have h := Int.modEq_iff_dvd.mp hy
    have h2 : P ∣ m - P * y + P * y := dvd_add h (dvd_mul_right P y)
    rwa [sub_add_cancel] at h2
  · intro h
    exact ⟨0, by simpa using (Int.modEq_zero_iff_dvd.mpr h).symm⟩

/-! ## The leading derivative (lines 3626–3631 and 3654; `page81.jpg`) -/

/-- **Notebook lines 3629–3631 and 3654.** "`l = lt_{h₁ → d·m₁, h₂ → P·m₂} (f(x + h₁) − f(x))/h₂` … When
`m₁ = m₂ = 1`, `d^P/dx f(x)` is called the leading derivative of `f(x)` (mod `P`)": the quotient
`(f(x + d) − f(x))/P`, where `d` is a period of `f` modulo `P`. Its remainder on division by `P` is the
notebook's value. -/
def leading (P d : ℕ) (f : ℤ → ℤ) (x : ℤ) : ℤ := (f (x + d) - f x) / P

/-- **Notebook line 3629: "Hence on `f(x + kd) ≡ f(x) (mod P)`"**: the quotient is exact when `d` is a period
modulo `P`, so that `f(x + d) − f(x) = P·(leading derivative)`. -/
theorem leading_spec {P d : ℕ} {f : ℤ → ℤ} {x : ℤ} (h : f (x + d) ≡ f x [ZMOD P]) :
    f (x + d) - f x = P * leading P d f x := by
  unfold leading
  rw [Int.mul_ediv_cancel']
  exact Int.ModEq.dvd h.symm

/-! ## "Some leading derivatives of some functions" (lines 3658–3669; `page82.jpg`) -/

/-- **Notebook lines 3659–3662, example 1.** "`f(x) = mˣ`, `m ∈ N`. Here `d = P − 1` … `d^P/dx f(x) =
lt_{h → P−1, h₂ → P} (m^(x+h) − mˣ)/h₂ = (m^(x+P−1) − mˣ)/P = mˣ·(m^(P−1) − 1)/P`. This quotient `(m^(P−1) − 1)/P`
will be denoted by `q₀` henceforth."

`q₀` is the Fermat quotient of `m`; the division is exact by Volume 1's Theorem 1 (Fermat's little theorem).

*Faithfulness: FAITHFUL.* -/
theorem leading_exp {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (x : ℕ) :
    (m ^ (x + (P - 1)) - m ^ x) / P = m ^ x * ((m ^ (P - 1) - 1) / P) := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hm (dvd_zero P))
  have hF : P ∣ m ^ (P - 1) - 1 := by
    have hcop : Nat.Coprime m P := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hP).mpr hm)
    have h1 := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hP] at h1
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hm0)).mp h1.symm
  have e : m ^ (x + (P - 1)) - m ^ x = m ^ x * (m ^ (P - 1) - 1) := by
    rw [pow_add, Nat.mul_sub, mul_one]
  rw [e, Nat.mul_div_assoc _ hF]

/-- The binomial expansion to the first order: `(u + w)^(k+1) = u^(k+1) + (k+1)·uᵏ·w + w²·s`. -/
theorem first_order (u w : ℤ) (k : ℕ) :
    ∃ s : ℤ, (u + w) ^ (k + 1) = u ^ (k + 1) + (k + 1) * u ^ k * w + w ^ 2 * s := by
  induction k with
  | zero => exact ⟨0, by ring⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨(k + 1) * u ^ k + s * (u + w), ?_⟩
    rw [pow_succ, hs]
    push_cast
    ring

/-- **Notebook lines 3664–3667, example 2.** "`f(x) = xⁿ`. `d = P` ∴ `d^P/dx f(x) = lt_{h → P} ((x + h)ⁿ − xⁿ)/h =
△(((x + P)ⁿ − xⁿ)/P) = △((n x^(n−1) P + P²(…))/P) = △(n x^(n−1))`. To be contd."

The leading derivative of a power is the ordinary derivative, modulo `P`. `P` need not be prime.

*Faithfulness: FAITHFUL (the binomial expansion, with "`P²(…)`" carried as `P²·s`).* -/
theorem leading_pow {P : ℤ} (hP : P ≠ 0) (x : ℤ) (n : ℕ) :
    ((x + P) ^ n - x ^ n) / P ≡ n * x ^ (n - 1) [ZMOD P] := by
  rcases n with _ | k
  · simp
  · obtain ⟨s, hs⟩ := first_order x P k
    have e : (x + P) ^ (k + 1) - x ^ (k + 1) = P * ((k + 1) * x ^ k + P * s) := by
      rw [hs]
      ring
    rw [e, Int.mul_ediv_cancel_left _ hP, Nat.add_sub_cancel]
    push_cast
    exact Int.modEq_iff_dvd.mpr ⟨-s, by ring⟩

/-- Example 2 with the definition `leading`: for `f(x) = xⁿ` and the period `d = P`. -/
theorem leading_pow' {P : ℕ} (hP : P ≠ 0) (x : ℤ) (n : ℕ) :
    leading P P (fun y => y ^ n) x ≡ n * x ^ (n - 1) [ZMOD P] :=
  leading_pow (by exact_mod_cast hP) x n

/-- **Not in the notebook: a check of the construction.** For any polynomial with whole-number coefficients,
the leading derivative with period `P` is the ordinary derivative modulo `P`. Example 2 is the case of a
single power. -/
theorem leading_polynomial {P : ℤ} (hP : P ≠ 0) (f : Polynomial ℤ) (x : ℤ) :
    (f.eval (x + P) - f.eval x) / P ≡ f.derivative.eval x [ZMOD P] := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion f x P
  have e : f.eval (x + P) - f.eval x = P * (f.derivative.eval x + k * P) := by
    rw [hk]
    ring
  rw [e, Int.mul_ediv_cancel_left _ hP]
  exact Int.modEq_iff_dvd.mpr ⟨-k, by ring⟩

/-- **Notebook line 3632 and the footnote on `page81.jpg`: "We can observe that `m₁` and `m₂` can assume any
value"; "hence `d^P/dx f(x)` can have many values (mod `P`)".** For a power, the general derivative with
`h₁ → m₁·P` (and `m₂ = 1`) is `m₁` times the leading derivative: the "many values" are its multiples.

*Faithfulness: FAITHFUL, DETAIL ADDED (the notebook only remarks that there are many values; this shows what
they are for `f(x) = xⁿ`). The footnote's count "no. of results is `P²`" counts the pairs `(m₁, m₂)`; the values
are remainders on division by `P`, so there are at most `P` of them.* -/
theorem general_pow {P : ℤ} (hP : P ≠ 0) (x m₁ : ℤ) (n : ℕ) :
    ((x + m₁ * P) ^ n - x ^ n) / P ≡ m₁ * (n * x ^ (n - 1)) [ZMOD P] := by
  rcases n with _ | k
  · simp
  · obtain ⟨s, hs⟩ := first_order x (m₁ * P) k
    have e : (x + m₁ * P) ^ (k + 1) - x ^ (k + 1) = P * (m₁ * ((k + 1) * x ^ k) + P * (m₁ ^ 2 * s)) := by
      rw [hs]
      ring
    rw [e, Int.mul_ediv_cancel_left _ hP, Nat.add_sub_cancel]
    push_cast
    exact Int.modEq_iff_dvd.mpr ⟨-(m₁ ^ 2 * s), by ring⟩

/-! ## "L-Hospital's Theorem (Limit of indeterminate form)" (lines 3649–3653; `page81.jpg`, right) -/

/-- **Notebook lines 3650–3652, the rule "as in (mod ∞)"**: the classical L'Hôpital rule for the form `0/0`
(Johann Bernoulli 1694; published by L'Hôpital 1696), which the notebook takes as known: if `f(a) = g(a) = 0`
then `lt_{x→a} f(x)/g(x) = lt_{x→a} f′(x)/g′(x)`, when the limit on the right exists.

*Faithfulness: STATEMENT ONLY (quoted, with no proof and no conditions; from the library, with the library's
conditions). The form `∞/∞`, which the notebook also names, is not stated here.* -/
theorem lhopital_quoted {f g : ℝ → ℝ} {a l : ℝ} (hdf : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x)
    (hg' : ∀ᶠ x in 𝓝 a, deriv g x ≠ 0) (hfa : Tendsto f (𝓝 a) (𝓝 0)) (hga : Tendsto g (𝓝 a) (𝓝 0))
    (hdiv : Tendsto (fun x => deriv f x / deriv g x) (𝓝 a) (𝓝 l)) :
    Tendsto (fun x => f x / g x) (𝓝[≠] a) (𝓝 l) :=
  deriv.lhopital_zero_nhds hdf hg' hfa hga hdiv

/-- **Not in the notebook: what the rule modulo `P` comes to for polynomials.** The notebook states
`△_P lt_{x→a} (f(x)/g(x)) = lt_{x→a} (d^P/dx f(x))/(d^P/dx g(x))` and marks it "\*\* Not yet verified". If `f`
and `g` are polynomials that vanish at `a`, then at `x = a + P` both `f(x)` and `g(x)` are multiples of `P`,
and the two quotients are the leading derivatives, which are `f′(a)` and `g′(a)` modulo `P`. So for
polynomials the rule holds in this sense: `f(a + P)·g′(a) ≡ g(a + P)·f′(a) (mod P²)`. -/
theorem lhopital_mod_P_polynomial (P : ℤ) (f g : Polynomial ℤ) (a : ℤ) (hf : f.eval a = 0)
    (hg : g.eval a = 0) :
    f.eval (a + P) * g.derivative.eval a ≡ g.eval (a + P) * f.derivative.eval a [ZMOD P ^ 2] := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion f a P
  obtain ⟨j, hj⟩ := Polynomial.binomExpansion g a P
  rw [hk, hj, hf, hg]
  exact Int.modEq_iff_dvd.mpr
    ⟨j * f.derivative.eval a - k * g.derivative.eval a, by ring⟩

/-- Example 1 on numbers: `m = 2`, `P = 7`, `x = 3`. `(2⁹ − 2³)/7 = 72 = 2³·9`, and `q₀ = (2⁶ − 1)/7 = 9`. -/
example : (2 ^ (3 + (7 - 1)) - 2 ^ 3) / 7 = 2 ^ 3 * ((2 ^ (7 - 1) - 1) / 7) := by decide

end Rediscovery.V3.DerivModP3183
