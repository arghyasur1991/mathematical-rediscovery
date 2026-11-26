import Mathlib
import Rediscovery.Volume1.Defs

/-!
# Volume 2, lines 2161–2248: "Vectors", the smallest resultant with a fixed dot product

Notebook: `diary/volume_2/raw_research_notebook.md` lines 2161–2248. Scans `diary2/page55.jpg` (lines
2161–2195), `page56.jpg` (lines 2198–2235) and `page57.jpg`, left-hand page (lines 2234–2248), all three read.

## The problem

`A = a î + b ĵ` is a fixed vector and `B = x î + y ĵ` a variable one, all four components whole numbers,
with `A·B = k` constant: `ax + by = k`. Among such `B`, find the one for which `|A + B|` is least.

The notebook's solution:
1. two solutions differ by a multiple of `(−b, a)`: the others are `(x − bq, y + aq)`;
2. `|A + B|² = a² + b² + 2k + (x² + y²)`, so `x² + y²` is to be least;
3. `(x − bq)² + (y + aq)² = x² + y² + g(q)` with `g(q) = q²(a² + b²) − 2q(bx − ay)`, least at
   `q = (bx − ay)/(a² + b²)` (calculus), so among whole `q` at the whole number nearest to that;
4. the nearest whole number is `q₁ + ᴿQ_{(a²+b²)/2}`, where `q₁` and `R` are the quotient and remainder of
   `bx − ay` by `a² + b²`: a rounding rule with no "if";
5. a starting solution: the least `y` is `(k·bⁿ⁻¹) mod a`, `n` the n-function `ᵇN_a` of Volume 1;
6. the least resultant is `√((c + k/c)² + (r/c)²)`, `c = √(a² + b²)`, with `r` a signed remainder.

In modern terms this is the closest-vector problem on the line `ax + by = k` in the lattice `ℤ²`
(equivalently: the lattice point of the line nearest to the origin), solved by rounding the real minimiser.

## What had to be added

* **`HCF(a, b) = 1`.** Step 1 ("b = F(x − x₁), a = F(y₁ − y)") is false without it (`a = b = 2`). The
  n-function `ᵇN_a` of step 5 also needs it. The notebook never states it.
* **Integers, not whole numbers.** The notebook says "let a, b, x and y all be whole nos." and "q ∈ W". The
  pair its recipe produces can have a negative component (`a = 2, b = 7, k = 12` gives `(−1, 2)`,
  `whole_number_counterexample`). What the recipe does find is the least resultant among all *integer* `B`.
  So everything here is stated for integers `ℤ`.

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `ᵖQ_d`, `ᵖR_d` | quotient and remainder of `p` on division by `d` (Volume 1) | `p / d`, `p % d` on `ℤ` |
| `ᵇN_a` | the n-function of Volume 1: least `n > 0` with `bⁿ` leaving remainder 1 mod `a` | `Rediscovery.V1.nFn b a` |
| `R = \|A + B\|` | magnitude of the resultant | `resultant a b x y` |
| `g` | `q²(a² + b²) − 2q(bx − ay)` | `gQuad a b x y q` |
| `q = ᵖQ_d + ᴿQ_{d/2}`, `p = bx − ay`, `d = a² + b²`, `R = ᵖR_d` | the nearest whole number to `p/d` | `nearestQ p d` |
| `R₁ = ²ᴿR_d`, `r = R − R₁` | so that `q = (p + r)/d` exactly | `p % d - 2 * (p % d) % d` |
| `c` | `√(a² + b²)` | `√(a ^ 2 + b ^ 2)` |

(`R` is used on pages 56–57 for three things: the resultant, a remainder, and in `R₁`. The `g` of this
section is not the signum function `g` of the next section.)
-/

namespace Rediscovery.V2.Vectors

/-! ## The equation `ax + by = k` and its solutions (lines 2163–2180, page 55) -/

/-- **Notebook lines 2164–2168.** "ax + by = k … (i). … From (i) we get y = (k − ax)/b, x = (k − by)/a
⇒ b = F(k − ax), a = F(k − by)."

*Faithfulness: FAITHFUL.* -/
theorem dvd_of_dot {a b x y k : ℤ} (h : a * x + b * y = k) : b ∣ k - a * x ∧ a ∣ k - b * y :=
  ⟨⟨y, by linarith⟩, ⟨x, by linarith⟩⟩

/-- **Notebook lines 2170–2172.** "let (x₁, y₁) be other pair of components such that ax₁ + by₁ = k …
∴ Subtracting the eqⁿ from (i) we get a(x − x₁) + b(y − y₁) = 0."

*Faithfulness: FAITHFUL.* -/
theorem sub_solutions {a b x y x₁ y₁ k : ℤ} (h : a * x + b * y = k) (h₁ : a * x₁ + b * y₁ = k) :
    a * (x - x₁) + b * (y - y₁) = 0 := by linear_combination h - h₁

/-- **Notebook line 2173, equation (ii)**, "(x − x₁)/b = (y₁ − y)/a", cleared of fractions:
`a(x − x₁) = b(y₁ − y)`.

*Faithfulness: FAITHFUL.* -/
theorem cross {a b x y x₁ y₁ k : ℤ} (h : a * x + b * y = k) (h₁ : a * x₁ + b * y₁ = k) :
    a * (x - x₁) = b * (y₁ - y) := by linear_combination h - h₁

/-- **Notebook line 2175.** "⇒ b = F(x − x₁), a = F(y₁ − y)."

*Faithfulness: CORRECTED. As written this is false: `a = b = 2`, `k = 4` has the solutions `(2, 0)` and
`(1, 1)`, and `2` is not a factor of `2 − 1` (`dvd_diff_counterexample`). It needs `HCF(a, b) = 1`, which
the notebook does not state anywhere in the section. With it: `b` is a factor of `a(x − x₁)` by (ii) and has
no factor in common with `a`.* -/
theorem dvd_diff {a b x y x₁ y₁ k : ℤ} (hco : Int.gcd a b = 1) (h : a * x + b * y = k)
    (h₁ : a * x₁ + b * y₁ = k) : b ∣ x - x₁ ∧ a ∣ y₁ - y := by
  have hc := cross h h₁
  constructor
  · have h2 : b ∣ a * (x - x₁) := ⟨y₁ - y, hc⟩
    exact Int.dvd_of_dvd_mul_right_of_gcd_one h2 (by rwa [Int.gcd_comm])
  · have h2 : a ∣ b * (y₁ - y) := ⟨x - x₁, hc.symm⟩
    exact Int.dvd_of_dvd_mul_right_of_gcd_one h2 hco

/-- The counterexample to line 2175 without `HCF(a, b) = 1`. -/
theorem dvd_diff_counterexample :
    (2 : ℤ) * 2 + 2 * 0 = 4 ∧ (2 : ℤ) * 1 + 2 * 1 = 4 ∧ ¬ ((2 : ℤ) ∣ 2 - 1) := by decide

/-- **Notebook lines 2179–2180.** "If we have a value of x₁, the other values can be expressed as x + bq,
and corr. to this value … y − aq, since as x increases, y must decrease or vice-versa. … other values are
(x − bq, y + aq)." Every solution is of this form, for a whole number `q` of either sign.

Classical: the general solution of a linear Diophantine equation (Brahmagupta, 7th century; Bachet 1624).

*Faithfulness: CORRECTED (the same missing condition `HCF(a, b) = 1`); otherwise the notebook's argument,
with the detail that the two quotients `(x − x₁)/b` and `(y₁ − y)/a` are the same `q`, by (ii).* -/
theorem all_solutions {a b x y x₁ y₁ k : ℤ} (hco : Int.gcd a b = 1) (h : a * x + b * y = k)
    (h₁ : a * x₁ + b * y₁ = k) : ∃ q : ℤ, x₁ = x - b * q ∧ y₁ = y + a * q := by
  have hc := cross h h₁
  obtain ⟨hbx, hay⟩ := dvd_diff hco h h₁
  by_cases hb : b = 0
  · -- b = 0: then a = ±1, x₁ = x, and q = (y₁ − y)/a
    subst hb
    have ha : a ≠ 0 := by rintro rfl; simp at hco
    obtain ⟨q, hq⟩ := hay
    refine ⟨q, ?_, by linarith⟩
    have h0 : a * (x - x₁) = 0 := by rw [hc]; ring
    have h1 := (mul_eq_zero.mp h0).resolve_left ha
    linarith
  · -- b ≠ 0: q = (x − x₁)/b, and then y₁ − y = aq by (ii)
    obtain ⟨q, hq⟩ := hbx
    refine ⟨q, by linarith, ?_⟩
    have h2 : b * (a * q) = b * (y₁ - y) := by rw [← hc, hq]; ring
    have h3 := mul_left_cancel₀ hb h2
    linarith

/-- The converse, which the notebook takes for granted: every `(x − bq, y + aq)` is a solution. -/
theorem solution_shift {a b x y k : ℤ} (h : a * x + b * y = k) (q : ℤ) :
    a * (x - b * q) + b * (y + a * q) = k := by linear_combination h

/-! ## The resultant (lines 2182–2189, page 55) -/

/-- **Notebook lines 2183–2184.** "R⃗ = A⃗ + B⃗ = (a + x)î + (b + y)ĵ and R = √((a + x)² + (b + y)²)." -/
noncomputable def resultant (a b x y : ℝ) : ℝ := √((a + x) ^ 2 + (b + y) ^ 2)

/-- **Notebook line 2186.** "R² = (a + x)² + (b + y)² = a² + b² + x² + y² + 2(ax + by)."

*Faithfulness: FAITHFUL.* -/
theorem resultant_sq {S : Type*} [CommRing S] (a b x y : S) :
    (a + x) ^ 2 + (b + y) ^ 2 = a ^ 2 + b ^ 2 + x ^ 2 + y ^ 2 + 2 * (a * x + b * y) := by ring

/-- **Notebook lines 2187–2189.** "Since R is minimum, so is R². But a² + b² + 2(ax + by) = a² + b² + 2k is
constant. so R is minimum if x² + y² is minimum." For two vectors `B`, `B₁` with the same dot product `k`:
`|A + B| ≤ |A + B₁|` exactly when `x² + y² ≤ x₁² + y₁²`.

*Faithfulness: FAITHFUL.* -/
theorem resultant_le_iff {a b x y x₁ y₁ k : ℝ} (h : a * x + b * y = k) (h₁ : a * x₁ + b * y₁ = k) :
    resultant a b x y ≤ resultant a b x₁ y₁ ↔ x ^ 2 + y ^ 2 ≤ x₁ ^ 2 + y₁ ^ 2 := by
  unfold resultant
  -- R is least when R² is
  rw [Real.sqrt_le_sqrt_iff (by positivity)]
  -- R² = (a² + b² + 2k) + (x² + y²)
  rw [resultant_sq, resultant_sq, h, h₁]
  constructor <;> intro h2 <;> linarith

/-! ## The function of `q` and its minimum (lines 2190–2198, pages 55–56) -/

/-- **Notebook lines 2191–2193.** "f = (x − bq)² + (y + aq)² … ⇒ f = x² + y² + q²(a² + b²) − 2q(bx − ay)."

*Faithfulness: FAITHFUL.* -/
theorem f_expand {S : Type*} [CommRing S] (a b x y q : S) :
    (x - b * q) ^ 2 + (y + a * q) ^ 2 = x ^ 2 + y ^ 2 + (q ^ 2 * (a ^ 2 + b ^ 2) - 2 * q * (b * x - a * y)) := by
  ring

/-- **Notebook line 2195.** "f is minimum when q²(a² + b²) − 2q(bx − ay) is minimum let this be g." -/
def gQuad (a b x y q : ℝ) : ℝ := q ^ 2 * (a ^ 2 + b ^ 2) - 2 * q * (b * x - a * y)

/-- **Notebook line 2195.** "Applying calculus …": the derivative `dg/dq = 2q(a² + b²) − 2(bx − ay)`.

*Faithfulness: FAITHFUL (the derivative the notebook writes down, with the library's derivative).* -/
theorem gQuad_hasDerivAt (a b x y q : ℝ) :
    HasDerivAt (fun q => gQuad a b x y q) (2 * q * (a ^ 2 + b ^ 2) - 2 * (b * x - a * y)) q := by
  unfold gQuad
  have h1 : HasDerivAt (fun q : ℝ => q ^ 2 * (a ^ 2 + b ^ 2)) (2 * q * (a ^ 2 + b ^ 2)) q := by
    have := (hasDerivAt_pow 2 q).mul_const (a ^ 2 + b ^ 2)
    simpa using this
  have h2 : HasDerivAt (fun q : ℝ => 2 * q * (b * x - a * y)) (2 * (b * x - a * y)) q := by
    have := ((hasDerivAt_id q).const_mul 2).mul_const (b * x - a * y)
    simpa using this
  exact h1.sub h2

/-- **Notebook lines 2195–2198.** "g is minimum if dg/dq = 0 ⇒ 2q(a² + b²) = 2(bx − ay)
⇒ q = (bx − ay)/(a² + b²)."

*Faithfulness: FAITHFUL.* -/
theorem deriv_zero_iff {a b x y q : ℝ} (hc : a ^ 2 + b ^ 2 ≠ 0) :
    2 * q * (a ^ 2 + b ^ 2) - 2 * (b * x - a * y) = 0 ↔ q = (b * x - a * y) / (a ^ 2 + b ^ 2) := by
  rw [eq_div_iff hc]
  constructor <;> intro h <;> linarith

/-- Completing the square: `g(q) − g(q*) = (a² + b²)(q − q*)²` with `q* = (bx − ay)/(a² + b²)`. Not written
in the notebook; it is what makes the two uses of calculus below exact. -/
theorem gQuad_sub {a b x y : ℝ} (hc : a ^ 2 + b ^ 2 ≠ 0) (q : ℝ) :
    gQuad a b x y q - gQuad a b x y ((b * x - a * y) / (a ^ 2 + b ^ 2)) =
      (a ^ 2 + b ^ 2) * (q - (b * x - a * y) / (a ^ 2 + b ^ 2)) ^ 2 := by
  unfold gQuad
  field_simp
  ring

/-- **Notebook line 2195.** "g is minimum if dg/dq = 0": the stationary point is the least value of `g`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook does not say why the stationary point is a minimum and
not a maximum; it is because the coefficient `a² + b²` of `q²` is positive (`gQuad_sub`).* -/
theorem gQuad_min {a b x y : ℝ} (hc : 0 < a ^ 2 + b ^ 2) (q : ℝ) :
    gQuad a b x y ((b * x - a * y) / (a ^ 2 + b ^ 2)) ≤ gQuad a b x y q := by
  have h := gQuad_sub (x := x) (y := y) hc.ne' q
  have h2 : 0 ≤ (a ^ 2 + b ^ 2) * (q - (b * x - a * y) / (a ^ 2 + b ^ 2)) ^ 2 := by positivity
  linarith

/-- **Notebook line 2214, the footnote \*.** "We can see there are two whole nos. near to
(bx − ay)/(a² + b²) = q. They are ᵇˣ⁻ᵃʸQ_{a²+b²} = q₁ (say) and q₁ + 1. Whichever is nearer to
(bx − ay)/(a² + b²) will correspond to lesser g."

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook asserts it; the reason is that `g` is a parabola
symmetric about its minimum (`gQuad_sub`).* -/
theorem gQuad_le_of_nearer {a b x y : ℝ} (hc : 0 < a ^ 2 + b ^ 2) {q₁ q₂ : ℝ}
    (h : |q₁ - (b * x - a * y) / (a ^ 2 + b ^ 2)| ≤ |q₂ - (b * x - a * y) / (a ^ 2 + b ^ 2)|) :
    gQuad a b x y q₁ ≤ gQuad a b x y q₂ := by
  have e1 := gQuad_sub (x := x) (y := y) hc.ne' q₁
  have e2 := gQuad_sub (x := x) (y := y) hc.ne' q₂
  have h3 : (a ^ 2 + b ^ 2) * (q₁ - (b * x - a * y) / (a ^ 2 + b ^ 2)) ^ 2 ≤
      (a ^ 2 + b ^ 2) * (q₂ - (b * x - a * y) / (a ^ 2 + b ^ 2)) ^ 2 :=
    mul_le_mul_of_nonneg_left (sq_le_sq.mpr h) hc.le
  linarith

/-! ## The nearest whole number, without "if" (lines 2200, 2214–2235, page 56)

Here `p` stands for `bx − ay` and `d` for `a² + b²`. -/

/-- **Notebook lines 2208, 2223–2227 (page 56).** "Hence, we can add ᴿQ_{(a²+b²)/2} to ᵇˣ⁻ᵃʸQ_{a²+b²} to get
the q. ∴ q = ᵇˣ⁻ᵃʸQ_{a²+b²} + ᴿQ_{(a²+b²)/2}", with `R = ᵇˣ⁻ᵃʸR_{a²+b²}`.

The quotient of `R` by the half `(a² + b²)/2` is written here as the quotient of `2R` by `a² + b²`, as the
notebook itself writes it two lines later ("²ᴿQ_{a²+b²}", line 2235); the two agree, and the second makes
sense when `a² + b²` is odd. -/
def nearestQ (p d : ℤ) : ℤ := p / d + 2 * (p % d) / d

/-- **Notebook line 2219.** "∴ q₁ = (bx − ay − R)/(a² + b²)": the quotient is `(p − R)/d`.

*Faithfulness: FAITHFUL.* -/
theorem q1_eq (p : ℤ) {d : ℤ} (hd : d ≠ 0) : p / d = (p - p % d) / d := by
  have h : p - p % d = d * (p / d) := by have := Int.mul_ediv_add_emod p d; linarith
  rw [h, Int.mul_ediv_cancel_left _ hd]

/-- **Notebook line 2220.** "q − q₁ … ⇒ R/(a² + b²)": the real quotient exceeds the whole quotient by
`R/(a² + b²)`.

*Faithfulness: FAITHFUL.* -/
theorem frac_eq (p : ℤ) {d : ℤ} (hd : 0 < d) :
    (p : ℝ) / d - ((p / d : ℤ) : ℝ) = ((p % d : ℤ) : ℝ) / d := by
  have h := Int.mul_ediv_add_emod p d
  have h' : (p : ℝ) = d * ((p / d : ℤ) : ℝ) + ((p % d : ℤ) : ℝ) := by exact_mod_cast h.symm
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp
  linarith

/-- **Notebook lines 2220–2221 (page 56).** "Hence if q − q₁ < 1/2 ⇒ R/(a² + b²) < 1/2 ⇒ 2R/(a² + b²) < 1
⇒ ᴿQ_{(a²+b²)/2} = 0."

*Faithfulness: FAITHFUL.* -/
theorem two_R_div_eq_zero {p d : ℤ} (hd : 0 < d) (h : 2 * (p % d) < d) : 2 * (p % d) / d = 0 := by
  have h0 := Int.emod_nonneg p hd.ne'
  exact Int.ediv_eq_zero_of_lt (by linarith) h

/-- **Notebook line 2222 (page 56).** "Similarly if q − q₁ > 1/2, we can see ᴿQ_{(a²+b²)/2} = 1."

*Faithfulness: FAITHFUL, DETAIL ADDED. "Similarly" written out: `d ≤ 2R < 2d` because `R < d`. The case
`q − q₁ = 1/2` exactly, which the notebook does not mention, falls here too.* -/
theorem two_R_div_eq_one {p d : ℤ} (hd : 0 < d) (h : d ≤ 2 * (p % d)) : 2 * (p % d) / d = 1 := by
  have h1 := Int.emod_lt_of_pos p hd
  have hlt : 2 * (p % d) / d < 2 := Int.ediv_lt_of_lt_mul hd (by linarith)
  have hle : 1 ≤ 2 * (p % d) / d := Int.le_ediv_of_mul_le hd (by linarith)
  linarith [Int.lt_iff_add_one_le.mp hlt]

/-- The whole number `q = ᵖQ_d + ᴿQ_{d/2}` lies within a half of the real quotient `p/d`:
`−1/2 ≤ p/d − q < 1/2`. -/
theorem nearestQ_bounds (p : ℤ) {d : ℤ} (hd : 0 < d) :
    -(1 / 2 : ℝ) ≤ (p : ℝ) / d - nearestQ p d ∧ (p : ℝ) / d - nearestQ p d < 1 / 2 := by
  have hfrac := frac_eq p hd
  have h0 := Int.emod_nonneg p hd.ne'
  have h1 := Int.emod_lt_of_pos p hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR0 : (0 : ℝ) ≤ ((p % d : ℤ) : ℝ) := by exact_mod_cast h0
  have hR1 : ((p % d : ℤ) : ℝ) < d := by exact_mod_cast h1
  rcases lt_or_ge (2 * (p % d)) d with h | h
  · -- 2R < d: q = q₁ and p/d − q = R/d, between 0 and 1/2
    have hq : nearestQ p d = p / d := by unfold nearestQ; rw [two_R_div_eq_zero hd h, add_zero]
    have h2 : 2 * ((p % d : ℤ) : ℝ) < d := by exact_mod_cast h
    rw [hq, hfrac]
    constructor
    · have : (0 : ℝ) ≤ ((p % d : ℤ) : ℝ) / d := div_nonneg hR0 hdR.le
      linarith
    · rw [div_lt_iff₀ hdR]; linarith
  · -- 2R ≥ d: q = q₁ + 1 and p/d − q = R/d − 1, between −1/2 and 0
    have hq : nearestQ p d = p / d + 1 := by unfold nearestQ; rw [two_R_div_eq_one hd h]
    have h2 : (d : ℝ) ≤ 2 * ((p % d : ℤ) : ℝ) := by exact_mod_cast h
    have e : (p : ℝ) / d - ((p / d + 1 : ℤ) : ℝ) = ((p % d : ℤ) : ℝ) / d - 1 := by
      rw [← hfrac]; push_cast; ring
    rw [hq, e]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hdR]; linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hdR]; linarith

/-- Bridge to the library: the notebook's `q` is the library's `round` (nearest whole number, halves
rounded up) of `p/d`. -/
theorem nearestQ_eq_round (p : ℤ) {d : ℤ} (hd : 0 < d) : nearestQ p d = round ((p : ℝ) / d) := by
  symm
  rw [round_eq_iff]
  obtain ⟨h1, h2⟩ := nearestQ_bounds p hd
  constructor <;> linarith

/-- **Notebook lines 2214–2227: what the rule is for.** `q = ᵖQ_d + ᴿQ_{d/2}` is a whole number nearest to
`p/d`: no whole number `n` is nearer.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's two cases (`nearestQ_bounds`); it compares `q₁` and
`q₁ + 1` only, and that no other whole number is nearer is the detail.* -/
theorem nearestQ_nearest (p : ℤ) {d : ℤ} (hd : 0 < d) (n : ℤ) :
    |(p : ℝ) / d - nearestQ p d| ≤ |(p : ℝ) / d - n| := by
  rw [nearestQ_eq_round p hd]
  exact round_le _ n

/-- **Notebook lines 2226–2235 (page 56).** "Now let ᵇˣ⁻ᵃʸR_{a²+b²} = R ∴ q = (bx − ay − R)/(a² + b²) +
²ᴿQ_{a²+b²} = (bx − ay + R − R₁)/(a² + b²), R₁ = ²ᴿR_{a²+b²}. let R − R₁ = r. ∴ q = (bx − ay + r)/(a² + b²)."
Cleared of the division: `q·d = p + r`, `r = R − R₁`.

*Faithfulness: FAITHFUL.* -/
theorem nearestQ_mul (p d : ℤ) : nearestQ p d * d = p + (p % d - 2 * (p % d) % d) := by
  unfold nearestQ
  have h1 := Int.ediv_mul_add_emod p d
  have h2 := Int.ediv_mul_add_emod (2 * (p % d)) d
  rw [add_mul]
  linarith

/-- **Notebook line 2236 (page 57).** "R₁ = ²ᴿR_{a²+b²} = ²⁽ᵇˣ⁻ᵃʸ⁾R_{a²+b²}": the remainder of `2R` is the
remainder of `2p`.

*Faithfulness: STATEMENT ONLY (stated without proof; a property of remainders).* -/
theorem R1_eq (p d : ℤ) : 2 * (p % d) % d = 2 * p % d :=
  Int.ModEq.mul_left 2 (Int.mod_modEq p d)

/-! ## The least `y` (lines 2202–2206, page 56) -/

/-- **Notebook lines 2202–2203 (page 56).** "We know, a = F(k − by) = F(kt/b − y) such that b = F(t) and
ᵗR_a = 1." Here `t = b·s`, so that `kt/b = k·s`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook gives the conclusion; the step is
`k·s − y = s(k − by) + y(t − 1)`, both terms having the factor `a`.* -/
theorem dvd_step {a b k y t s : ℤ} (h : a ∣ k - b * y) (hts : t = b * s) (ht : t % a = 1) :
    a ∣ k * s - y := by
  have ht' : a ∣ t - 1 := ⟨t / a, by have := Int.mul_ediv_add_emod t a; linarith⟩
  have e : k * s - y = s * (k - b * y) + y * (t - 1) := by rw [hts]; ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_left h s) (Dvd.dvd.mul_left ht' y)

/-- **Notebook lines 2204–2206 (page 56).** "let ᵇN_a = n ∴ ᵇⁿR_a = 1 ⇒ t = bⁿ ∴ a = F(k·bⁿ⁻¹ − y)."

*Faithfulness: FAITHFUL.* -/
theorem dvd_pow_step {a b k y : ℤ} {n : ℕ} (hn : 0 < n) (hbn : b ^ n % a = 1) (h : a ∣ k - b * y) :
    a ∣ k * b ^ (n - 1) - y :=
  dvd_step h (by rw [← pow_succ', Nat.sub_add_cancel hn]) hbn

/-- **Notebook line 2206 (page 56).** "⇒ y = ᵏ·ᵇⁿ⁻¹R_a": every `y` with `a = F(k − by)` leaves the
remainder of `k·bⁿ⁻¹` on division by `a`.

*Faithfulness: FAITHFUL.* -/
theorem y_mod {a b k y : ℤ} {n : ℕ} (hn : 0 < n) (hbn : b ^ n % a = 1) (h : a ∣ k - b * y) :
    y % a = k * b ^ (n - 1) % a :=
  Int.modEq_iff_dvd.mpr (dvd_pow_step hn hbn h)

/-- **Notebook lines 2202 and 2206.** "Now lets find the minimum value of y … y = ᵏ·ᵇⁿ⁻¹R_a": that remainder
is the least `y ≥ 0` possible.

*Faithfulness: FAITHFUL, DETAIL ADDED (that a number is at least its remainder).* -/
theorem y_min_le {a b k y : ℤ} {n : ℕ} (ha : 0 < a) (hn : 0 < n) (hbn : b ^ n % a = 1)
    (h : a ∣ k - b * y) (hy : 0 ≤ y) : k * b ^ (n - 1) % a ≤ y := by
  rw [← y_mod hn hbn h]
  have h1 := Int.mul_ediv_add_emod y a
  have h2 : 0 ≤ a * (y / a) := mul_nonneg ha.le (Int.ediv_nonneg hy ha.le)
  linarith

/-- The remainder `ᵏ·ᵇⁿ⁻¹R_a` does satisfy `a = F(k − by)`. The notebook takes this for granted; it is the
converse of its chain of implications. -/
theorem y_min_solves {a b k : ℤ} {n : ℕ} (hn : 0 < n) (hbn : b ^ n % a = 1) :
    a ∣ k - b * (k * b ^ (n - 1) % a) := by
  have hb : b ^ n = b * b ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have h1 : a ∣ b ^ n - 1 := ⟨b ^ n / a, by have := Int.mul_ediv_add_emod (b ^ n) a; linarith⟩
  have h3 : (1 : ℤ) ≡ b ^ n [ZMOD a] := Int.modEq_iff_dvd.mpr h1
  have h4 : b * (k * b ^ (n - 1) % a) ≡ b * (k * b ^ (n - 1)) [ZMOD a] :=
    Int.ModEq.mul_left b (Int.mod_modEq _ _)
  have h5 : b * (k * b ^ (n - 1)) = k * b ^ n := by rw [hb]; ring
  have h6 : k * b ^ n ≡ k * 1 [ZMOD a] := Int.ModEq.mul_left k h3.symm
  rw [h5] at h4
  rw [mul_one] at h6
  exact Int.modEq_iff_dvd.mp (h4.trans h6)

open Rediscovery.V1 in
/-- The n-function of Volume 1, when it is positive, gives a power with remainder 1 (Volume 1 proves this
for a prime modulus; here for any modulus). -/
theorem pow_nFn_mod_of_pos {b a : ℕ} (h : 0 < nFn b a) : b ^ nFn b a % a = 1 := by
  have hne : {n : ℕ | 0 < n ∧ b ^ n % a = 1}.Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    simp [nFn, hcon] at h
  exact (Nat.sInf_mem hne).2

open Rediscovery.V1 in
/-- **Notebook line 2204, "let ᵇN_a = n".** The n-function `ᵇN_a` exists (is positive) when `a > 1` and
`HCF(a, b) = 1`. The notebook assumes it. Volume 1 proved it for a prime `a` (Theorem 1); for a general `a` it
is filled here from the library (Euler's theorem, `Nat.ModEq.pow_totient`).

*Faithfulness: GAP FILLED (existence of `n`, from the library; the condition `HCF(a, b) = 1` is not in the
notebook).* -/
theorem nFn_pos_of_coprime {b a : ℕ} (ha : 1 < a) (hco : Nat.Coprime b a) : 0 < nFn b a := by
  have hmem : a.totient ∈ {n : ℕ | 0 < n ∧ b ^ n % a = 1} := by
    refine ⟨Nat.totient_pos.mpr (by omega), ?_⟩
    have h := Nat.ModEq.pow_totient hco
    rw [Nat.ModEq, Nat.mod_eq_of_lt ha] at h
    exact h
  exact (Nat.sInf_mem ⟨_, hmem⟩).1

open Rediscovery.V1 in
/-- **Notebook lines 2202–2206 in whole numbers, with the n-function of Volume 1.** For whole numbers
`a > 1`, `b`, `k` with `HCF(a, b) = 1`: the least whole `y` with `a = F(k − by)` is `ᵏ·ᵇⁿ⁻¹R_a`,
`n = ᵇN_a`.

*Faithfulness: FAITHFUL, DETAIL ADDED (see `dvd_step`, `nFn_pos_of_coprime`).* -/
theorem min_y {a b k : ℕ} (ha : 1 < a) (hco : Nat.Coprime b a) :
    ((a : ℤ) ∣ (k : ℤ) - b * ((k * b ^ (nFn b a - 1) % a : ℕ) : ℤ)) ∧
      ∀ y : ℕ, (a : ℤ) ∣ (k : ℤ) - b * y → k * b ^ (nFn b a - 1) % a ≤ y := by
  have hn := nFn_pos_of_coprime ha hco
  have hbn : (b : ℤ) ^ nFn b a % (a : ℤ) = 1 := by exact_mod_cast pow_nFn_mod_of_pos hn
  constructor
  · have h := y_min_solves (a := a) (b := b) (k := k) hn hbn
    push_cast
    exact h
  · intro y hy
    have h := y_min_le (a := a) (b := b) (k := k) (y := y) (by exact_mod_cast (by omega : 0 < a)) hn hbn
      hy (by positivity)
    exact_mod_cast h

/-! ## The answer (lines 2208–2212, page 56) -/

/-- **Notebook line 2208 (the boxed statement on page 56).** "∴ The values of (x, y) so that the resultant
is minimum is (x − bq, y + aq) where … q = ᵇˣ⁻ᵃʸQ_{a²+b²} + ᴿQ_{(a²+b²)/2}, R = ᵇˣ⁻ᵃʸR_{a²+b²}."

Starting from any solution `(x, y)` in integers, the pair `(x − bq, y + aq)` has the least `x² + y²` among
all integer solutions `(x₁, y₁)` of `ax + by = k`.

*Faithfulness: CORRECTED. Two conditions are missing in the notebook. (1) `HCF(a, b) = 1`, without which not
every solution is of the form `(x − bq, y + aq)`. (2) The notebook asks for whole-number components and
says `q ∈ W`; the pair found can have a negative component (`whole_number_counterexample`), so the
statement is true for integer components and is proved for those. The proof is the notebook's: steps 1–4 of
the header.* -/
theorem min_sum_sq {a b k x y x₁ y₁ : ℤ} (hco : Int.gcd a b = 1) (h : a * x + b * y = k)
    (h₁ : a * x₁ + b * y₁ = k) :
    (x - b * nearestQ (b * x - a * y) (a ^ 2 + b ^ 2)) ^ 2 +
      (y + a * nearestQ (b * x - a * y) (a ^ 2 + b ^ 2)) ^ 2 ≤ x₁ ^ 2 + y₁ ^ 2 := by
  -- a and b are not both 0
  have hd : 0 < a ^ 2 + b ^ 2 := by
    rcases eq_or_ne a 0 with ha | ha
    · subst ha
      have hb : b ≠ 0 := by rintro rfl; simp at hco
      positivity
    · positivity
  have hdR : (0 : ℝ) < (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by exact_mod_cast hd
  -- the other solution is (x − bq', y + aq')
  obtain ⟨q', rfl, rfl⟩ := all_solutions hco h h₁
  -- q is a whole number nearest to (bx − ay)/(a² + b²), so g(q) ≤ g(q')
  have hnear := nearestQ_nearest (b * x - a * y) hd q'
  push_cast at hnear
  have key : gQuad a b x y (nearestQ (b * x - a * y) (a ^ 2 + b ^ 2) : ℤ) ≤ gQuad a b x y (q' : ℤ) := by
    apply gQuad_le_of_nearer hdR
    rw [abs_sub_comm, abs_sub_comm (q' : ℝ)]
    exact hnear
  -- f = x² + y² + g
  have e1 := f_expand (a : ℝ) b x y (nearestQ (b * x - a * y) (a ^ 2 + b ^ 2) : ℤ)
  have e2 := f_expand (a : ℝ) b x y (q' : ℤ)
  have hfin : ((x : ℝ) - b * (nearestQ (b * x - a * y) (a ^ 2 + b ^ 2) : ℤ)) ^ 2 +
      (y + a * (nearestQ (b * x - a * y) (a ^ 2 + b ^ 2) : ℤ)) ^ 2 ≤
      ((x : ℝ) - b * (q' : ℤ)) ^ 2 + (y + a * (q' : ℤ)) ^ 2 := by
    rw [e1, e2]
    unfold gQuad at key
    linarith
  exact_mod_cast hfin

/-- **Notebook lines 2182 and 2208.** The same in terms of the resultant: `|A + B|` is least, among integer
vectors `B` with `A·B = k`, at `B = (x − bq, y + aq)`.

*Faithfulness: CORRECTED (see `min_sum_sq`).* -/
theorem min_resultant {a b k x y x₁ y₁ : ℤ} (hco : Int.gcd a b = 1) (h : a * x + b * y = k)
    (h₁ : a * x₁ + b * y₁ = k) :
    resultant a b ((x - b * nearestQ (b * x - a * y) (a ^ 2 + b ^ 2) : ℤ) : ℝ)
        ((y + a * nearestQ (b * x - a * y) (a ^ 2 + b ^ 2) : ℤ) : ℝ) ≤
      resultant a b x₁ y₁ := by
  have hs := solution_shift h (nearestQ (b * x - a * y) (a ^ 2 + b ^ 2))
  have hsR : (a : ℝ) * ((x - b * nearestQ (b * x - a * y) (a ^ 2 + b ^ 2) : ℤ) : ℝ) +
      b * ((y + a * nearestQ (b * x - a * y) (a ^ 2 + b ^ 2) : ℤ) : ℝ) = k := by exact_mod_cast hs
  have h₁R : (a : ℝ) * x₁ + b * y₁ = k := by exact_mod_cast h₁
  rw [resultant_le_iff hsR h₁R]
  exact_mod_cast min_sum_sq hco h h₁

/-- **Notebook line 2212 (page 56).** "The magnitude of the minimum resultant is
R = √(a² + b² + (x − bq)² + (y + aq)² + 2k)."

*Faithfulness: FAITHFUL (line 2186 applied to the pair `(x − bq, y + aq)`, which has the same `k`).* -/
theorem resultant_shift {a b x y k : ℝ} (h : a * x + b * y = k) (q : ℝ) :
    resultant a b (x - b * q) (y + a * q) =
      √(a ^ 2 + b ^ 2 + (x - b * q) ^ 2 + (y + a * q) ^ 2 + 2 * k) := by
  unfold resultant
  rw [resultant_sq, show a * (x - b * q) + b * (y + a * q) = k from by linear_combination h]

/-- **The notebook's claim fails for whole numbers.** `a = 2`, `b = 7`, `k = 12` (`HCF(2, 7) = 1`). The only
solution of `2x + 7y = 12` in whole numbers is `(6, 0)`. It is also the notebook's starting pair: `y` least.
The rule gives `q = ⁴²Q₅₃ + ⁸⁴Q₅₃ = 0 + 1 = 1`, and `(x − bq, y + aq) = (−1, 2)`: not whole numbers. (Among
integer vectors `(−1, 2)` is indeed the best: `1 + 4 = 5 < 36`.) -/
theorem whole_number_counterexample :
    (∀ x y : ℕ, 2 * x + 7 * y = 12 → x = 6 ∧ y = 0) ∧
    nearestQ (7 * 6 - 2 * 0) (2 ^ 2 + 7 ^ 2) = 1 ∧
    ((6 : ℤ) - 7 * 1 = -1 ∧ (0 : ℤ) + 2 * 1 = 2) := by
  refine ⟨fun x y h => by omega, by decide, by decide⟩

/-- A case where the recipe does give whole numbers: `a = 2`, `b = 7`, `k = 20`. Start `(10, 0)`;
`q = ⁷⁰Q₅₃ + ³⁴Q₅₃ = 1 + 0 = 1`; result `(3, 2)`, with `2·3 + 7·2 = 20`. -/
theorem recipe_example :
    nearestQ (7 * 10 - 2 * 0) (2 ^ 2 + 7 ^ 2) = 1 ∧ (2 : ℤ) * (10 - 7 * 1) + 7 * (0 + 2 * 1) = 20 := by
  decide

/-! ## The least resultant in closed form (lines 2226–2248, pages 56–57) -/

/-- **Notebook lines 2231–2232 (page 56).** "∴ x − bq = x − b(bx − ay + r)/(a² + b²)
= (a²x + aby − br)/(a² + b²) = (ak − br)/(a² + b²)."

*Faithfulness: FAITHFUL.* -/
theorem x_sub_bq {a b x y k r : ℝ} (hc : a ^ 2 + b ^ 2 ≠ 0) (hk : a * x + b * y = k) :
    x - b * ((b * x - a * y + r) / (a ^ 2 + b ^ 2)) = (a * k - b * r) / (a ^ 2 + b ^ 2) := by
  calc x - b * ((b * x - a * y + r) / (a ^ 2 + b ^ 2))
      = (a ^ 2 * x + a * b * y - b * r) / (a ^ 2 + b ^ 2) := by field_simp; ring
    _ = (a * k - b * r) / (a ^ 2 + b ^ 2) := by rw [← hk]; ring

/-- **Notebook lines 2234–2235 (page 57).** "Similarly, y + aq = y + a(bx − ay + r)/(a² + b²)
= (bk + ar)/(a² + b²)."

*Faithfulness: FAITHFUL.* -/
theorem y_add_aq {a b x y k r : ℝ} (hc : a ^ 2 + b ^ 2 ≠ 0) (hk : a * x + b * y = k) :
    y + a * ((b * x - a * y + r) / (a ^ 2 + b ^ 2)) = (b * k + a * r) / (a ^ 2 + b ^ 2) := by
  calc y + a * ((b * x - a * y + r) / (a ^ 2 + b ^ 2))
      = (b ^ 2 * y + a * b * x + a * r) / (a ^ 2 + b ^ 2) := by field_simp; ring
    _ = (b * k + a * r) / (a ^ 2 + b ^ 2) := by rw [← hk]; ring

/-- The identity behind "on further simplification" (line 2240) and behind the Note (line 2247):
`(bk + ar)² + (ak − br)² = (a² + b²)(k² + r²)`. The notebook uses it without writing it. It is the
two-squares identity of Diophantus (also named after Brahmagupta and Fibonacci). -/
theorem two_squares_identity {S : Type*} [CommRing S] (a b k r : S) :
    (b * k + a * r) ^ 2 + (a * k - b * r) ^ 2 = (a ^ 2 + b ^ 2) * (k ^ 2 + r ^ 2) := by ring

/-- **Notebook lines 2236–2241 (page 57).** "∴ R = √(a² + b² + ((bk + ar)/(a² + b²))² +
((ak − br)/(a² + b²))² + 2k) … On further simplification, R = √(a² + b² + (k² + r²)/(a² + b²) + 2k)."
The quantities under the two square roots are equal.

*Faithfulness: FAITHFUL, DETAIL ADDED (the simplification, not shown in the notebook, is
`two_squares_identity`).* -/
theorem radicand_simplified {a b k r : ℝ} (hc : a ^ 2 + b ^ 2 ≠ 0) :
    a ^ 2 + b ^ 2 + ((b * k + a * r) / (a ^ 2 + b ^ 2)) ^ 2 + ((a * k - b * r) / (a ^ 2 + b ^ 2)) ^ 2
        + 2 * k = a ^ 2 + b ^ 2 + (k ^ 2 + r ^ 2) / (a ^ 2 + b ^ 2) + 2 * k := by
  have h := two_squares_identity a b k r
  rw [div_pow, div_pow, add_assoc (a ^ 2 + b ^ 2), ← add_div, h, pow_two (a ^ 2 + b ^ 2),
    mul_div_mul_left _ _ hc]

/-- **Notebook lines 2241–2243 (page 57).** "= √((c + k/c)² + (r/c)²) Where c = √(a² + b²)."

*Faithfulness: FAITHFUL.* -/
theorem radicand_c {a b k r : ℝ} (hc : 0 < a ^ 2 + b ^ 2) :
    a ^ 2 + b ^ 2 + (k ^ 2 + r ^ 2) / (a ^ 2 + b ^ 2) + 2 * k =
      (√(a ^ 2 + b ^ 2) + k / √(a ^ 2 + b ^ 2)) ^ 2 + (r / √(a ^ 2 + b ^ 2)) ^ 2 := by
  have hc2 : √(a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hc.le
  have hcpos : 0 < √(a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hc
  generalize √(a ^ 2 + b ^ 2) = c at hc2 hcpos
  rw [← hc2]
  field_simp
  ring

/-- **Notebook lines 2236–2243 (page 57), the result.** The magnitude of the least resultant:
`R = √((c + k/c)² + (r/c)²)`, `c = √(a² + b²)`, for the pair `((ak − br)/(a² + b²), (bk + ar)/(a² + b²))`.

Geometrically: `k/c` is the distance of the line `ax + by = k` from the origin and `r/c` the distance, along
the line, of the lattice point from the foot of the perpendicular.

*Faithfulness: FAITHFUL.* -/
theorem least_resultant_formula {a b k r : ℝ} (hc : 0 < a ^ 2 + b ^ 2) :
    resultant a b ((a * k - b * r) / (a ^ 2 + b ^ 2)) ((b * k + a * r) / (a ^ 2 + b ^ 2)) =
      √((√(a ^ 2 + b ^ 2) + k / √(a ^ 2 + b ^ 2)) ^ 2 + (r / √(a ^ 2 + b ^ 2)) ^ 2) := by
  unfold resultant
  rw [← radicand_c hc, ← radicand_simplified hc.ne', resultant_sq]
  congr 1
  have hk : a * ((a * k - b * r) / (a ^ 2 + b ^ 2)) + b * ((b * k + a * r) / (a ^ 2 + b ^ 2)) = k := by
    field_simp; ring
  rw [hk]
  ring

/-- **Notebook lines 2245–2248 (page 57), the Note.** "If (x, y) corresponds to the minimum resultant, then
r = ±(bx − ay). Proof: we have (k² + r²)/(a² + b²) = x² + y² ⇒ (ax + by)² + r² = (ax + by)² + (bx − ay)²
⇒ r = ±(bx − ay)."

*Faithfulness: FAITHFUL. The middle step uses `(a² + b²)(x² + y²) = (ax + by)² + (bx − ay)²`, the two-squares
identity again, without saying so.* -/
theorem r_eq_pm {a b x y k r : ℝ} (hc : a ^ 2 + b ^ 2 ≠ 0) (hk : a * x + b * y = k)
    (h : (k ^ 2 + r ^ 2) / (a ^ 2 + b ^ 2) = x ^ 2 + y ^ 2) :
    r = b * x - a * y ∨ r = -(b * x - a * y) := by
  -- (ax + by)² + r² = (ax + by)² + (bx − ay)²
  have h1 : (a * x + b * y) ^ 2 + r ^ 2 = (a * x + b * y) ^ 2 + (b * x - a * y) ^ 2 := by
    rw [div_eq_iff hc, ← hk] at h
    rw [h]
    ring
  have h2 : r ^ 2 = (b * x - a * y) ^ 2 := by linarith
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h2

/-- The sign in the Note is always minus: for the pair of the formula, `bx − ay = −r`. Not in the notebook. -/
theorem r_eq_neg {a b k r : ℝ} (hc : a ^ 2 + b ^ 2 ≠ 0) :
    b * ((a * k - b * r) / (a ^ 2 + b ^ 2)) - a * ((b * k + a * r) / (a ^ 2 + b ^ 2)) = -r := by
  field_simp
  ring

end Rediscovery.V2.Vectors
