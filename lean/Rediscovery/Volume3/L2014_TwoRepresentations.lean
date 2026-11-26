import Mathlib

/-!
# Volume 3, lines 2276–2321: a number that is a sum of two squares in two ways is a product of two sums of two squares

Notebook: `diary/volume_3/advanced_mathematics.md` lines 2276–2321.

## What the passage does

"To prove that if `P = a² + b² = c² + d²`, `(a, b, c, d) ∈ Z`, then `P` can be expressed as product of
`m² + n²` and `x² + y²`, `m² + n² ≠ 1`, `x² + y² ≠ 1`, i.e. `a = mx + ny` (i), `b = my − nx` (ii),
`c = mx − ny` (iii), `d = my + nx` (iv) derivable."

Classical: **Euler's factorization method** (Euler, 1749): a number with two different representations as
a sum of two squares is composite, and its factors are found from the two representations. It is the
converse of the "two ways" identity of Volume 2 (lines 5351–5352).

The page's argument is an *analysis*, not a proof. It supposes that (i)–(iv) hold and reads off what `x`,
`y` and `m` must then be: `(a+c)/(b+d) = x/y`, `a + c = 2mx`, `b + d = 2my`, so `x = (a+c)/k`,
`y = (b+d)/k` with `k = HCF(a+c, b+d) = 2m`. Then it asserts "Also `x² + y² = F(a² + b²)`, hence
`(a² + b²)/(x² + y²) = m² + n²`" with no reason. That assertion is the theorem. Along the way it shows, by
a comparison written with an undetermined sign `≷`, that `x = (a+c)/2`, `y = (b+d)/2` give
`x² + y² < a² + b²`; this too uses (i)–(iv).

**Here** the numbers the page arrives at are taken as the definition (`k = HCF(a+c, b+d)`, `x = (a+c)/k`,
`y = (b+d)/k`, `m = k/2`), and it is *proved* that an `n` exists with (i)–(iv)
(`two_representations`). The proof is Euler's: from `(a+c)(a−c) = (b+d)(d−b)`, the page's own first step,
and `x`, `y` having no common factor, `a − c = y·t` and `d − b = x·t`, and `t` is even. Nothing of this
second half is on the page.

Two hypotheses are implicit on the page: the two representations must be different (otherwise `5 = 1² + 2²`
is a counterexample), and `P` is odd ("We consider P to be odd only …"; the sentence runs off the page).

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `a, b, c, d`; `m, n, x, y` | integers | `a b c d m n x y : ℤ` |
| `HCF(a+c, b+d)` | | `Int.gcd (a + c) (b + d)` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `≷` | a comparison whose direction is to be found | the two cases are compared explicitly |
-/

namespace Rediscovery.V3.TwoReps2014

/-! ## The statement in the direction that is an identity (lines 2278–2282) -/

/-- **Notebook lines 2278–2282.** "… product of m² + n² and x² + y² … i.e. a = mx + ny (i), b = my − nx
(ii), c = mx − ny (iii), d = my + nx (iv)": numbers of the forms (i)–(iv) give the same product in two
ways.

Classical: the Brahmagupta–Fibonacci identity (Diophantus; Brahmagupta, 7th century).

*Faithfulness: FAITHFUL (the identity the statement rests on; by expansion).* -/
theorem forms_give_two_representations (m n x y : ℤ) :
    (m * x + n * y) ^ 2 + (m * y - n * x) ^ 2 = (m ^ 2 + n ^ 2) * (x ^ 2 + y ^ 2) ∧
      (m * x - n * y) ^ 2 + (m * y + n * x) ^ 2 = (m ^ 2 + n ^ 2) * (x ^ 2 + y ^ 2) := by
  constructor <;> ring

/-! ## The first steps of the proof (lines 2284–2293) -/

/-- **Notebook lines 2284–2286.** "a² + b² = c² + d² ⇒ a² − c² = d² − b² ⇒ (a+c)(a−c) = (b+d)(d−b)."

*Faithfulness: FAITHFUL.* -/
theorem difference_of_squares {a b c d : ℤ} (h : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) :
    (a + c) * (a - c) = (b + d) * (d - b) := by
  linear_combination h

/-- **Notebook lines 2287–2291.** "Now let a and c be odd and b and d be even. Hence a + c and b + d have
2 as a common factor."

*Faithfulness: FAITHFUL.* -/
theorem two_dvd_sums {a b c d : ℤ} (ha : Odd a) (hc : Odd c) (hb : Even b) (hd : Even d) :
    (2 : ℤ) ∣ a + c ∧ (2 : ℤ) ∣ b + d :=
  ⟨even_iff_two_dvd.mp (ha.add_odd hc), even_iff_two_dvd.mp (hb.add hd)⟩

/-- **Notebook lines 2292–2293.** "Now if a, b, c, d can be expressed as (i), (ii), (iii), (iv) then
(a+c)/(b+d) = x/y", written without fractions; and "a + c = 2mx, b + d = 2my" (line 2315).

*Faithfulness: FAITHFUL.* -/
theorem ratio_of_forms {a b c d m n x y : ℤ} (h1 : a = m * x + n * y) (h2 : b = m * y - n * x)
    (h3 : c = m * x - n * y) (h4 : d = m * y + n * x) :
    a + c = 2 * m * x ∧ b + d = 2 * m * y ∧ (a + c) * y = (b + d) * x := by
  subst h1 h2 h3 h4
  refine ⟨by ring, by ring, by ring⟩

/-! ## The comparison `x² + y² ≷ a² + b²` (lines 2294–2314) -/

/-- **Notebook lines 2296–2297.** "If x = (a+c)/2, y = (b+d)/2 then x² + y² = (a² + b² + c² + d² +
2(ac + bd))/4", cleared of the denominator.

*Faithfulness: FAITHFUL.* -/
theorem half_sums_sq (a b c d : ℤ) :
    (a + c) ^ 2 + (b + d) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 2 * (a * c + b * d) := by
  ring

/-- **Notebook lines 2300–2303.** "Now ac + bd = (mx + ny)(mx − ny) + (my + nx)(my − nx) = m²x² − n²y² +
m²y² − n²x² = (m² − n²)(x² + y²)."

*Faithfulness: FAITHFUL.* -/
theorem ac_add_bd (m n x y : ℤ) :
    (m * x + n * y) * (m * x - n * y) + (m * y - n * x) * (m * y + n * x)
      = (m ^ 2 - n ^ 2) * (x ^ 2 + y ^ 2) := by
  ring

/-- **Notebook lines 2298–2314.** "Now let (a² + b² + c² + d² + 2(ac + bd))/4 ≷ a² + b² ⇒ (ac + bd) ≷
a² + b² (∵ c² + d² = a² + b²) … ∴ (m² − n²)(x² + y²) ≷ (m² + n²)(x² + y²) ⇒ m² − n² ≷ m² + n² (∵ x² + y²
> 0) ⇒ m² − n² < m² + n² (∵ n ≠ 0) ∴ x² + y² < a² + b² where x = (a+c)/2, y = (b+d)/2."

The page writes `≷` for a comparison still to be decided and decides it at the end. Cleared of the
denominator: `(a+c)² + (b+d)² < 4(a² + b²)`.

*Faithfulness: FAITHFUL. As on the page, the forms (i)–(iv) are assumed; `n ≠ 0` and `(x, y) ≠ (0, 0)`
are used as the page uses them.* -/
theorem half_sums_lt {m n x y : ℤ} (hn : n ≠ 0) (hxy : 0 < x ^ 2 + y ^ 2) :
    ((m * x + n * y) + (m * x - n * y)) ^ 2 + ((m * y - n * x) + (m * y + n * x)) ^ 2
      < 4 * ((m * x + n * y) ^ 2 + (m * y - n * x) ^ 2) := by
  have hn2 : 0 < n ^ 2 := by positivity
  have h := mul_pos hn2 hxy
  nlinarith [h]

/-- The same comparison **without** assuming the forms (i)–(iv): two different pairs with the same sum of
squares have `ac + bd < a² + b²`. Not on the page (which gets it from the forms, and so from what is to be
proved); it is the Cauchy–Schwarz inequality with the case of equality. -/
theorem ac_add_bd_lt {a b c d : ℤ} (h : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) (hne : a ≠ c ∨ b ≠ d) :
    a * c + b * d < a ^ 2 + b ^ 2 := by
  have hpos : 0 < (a - c) ^ 2 + (b - d) ^ 2 := by
    rcases hne with h1 | h1
    · have : 0 < (a - c) ^ 2 := by
        have : a - c ≠ 0 := sub_ne_zero.mpr h1
        positivity
      nlinarith [sq_nonneg (b - d)]
    · have : 0 < (b - d) ^ 2 := by
        have : b - d ≠ 0 := sub_ne_zero.mpr h1
        positivity
      nlinarith [sq_nonneg (a - c)]
  nlinarith [hpos]

/-- **Notebook line 2294.** "Obviously x² + y² < P", when `P = (m² + n²)(x² + y²)` with `m² + n² ≠ 1` and
`(x, y) ≠ (0, 0)`.

*Faithfulness: FAITHFUL, DETAIL ADDED ("obviously": the other factor is at least 2).* -/
theorem factor_lt {m n x y : ℤ} (hmn : m ^ 2 + n ^ 2 ≠ 1) (hmn0 : 0 < m ^ 2 + n ^ 2)
    (hxy : 0 < x ^ 2 + y ^ 2) : x ^ 2 + y ^ 2 < (m ^ 2 + n ^ 2) * (x ^ 2 + y ^ 2) := by
  have h2 : 2 ≤ m ^ 2 + n ^ 2 := by omega
  nlinarith

/-! ## The theorem (lines 2312–2321) -/

/-- If `x·A = y·B` and `x`, `y` have no common factor, then `A = y·t` and `B = x·t` for some `t`. Euler's
step; not on the page. -/
theorem exists_common_multiplier {x y A B : ℤ} (hcop : IsCoprime x y) (h : x * A = y * B) :
    ∃ t : ℤ, A = y * t ∧ B = x * t := by
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨u * B + v * A, ?_, ?_⟩
  · linear_combination (-A) * huv + u * h
  · linear_combination (-B) * huv - v * h

/-- **Notebook lines 2276–2282 and 2312–2321, the theorem.** "If x = (a+c)/k, y = (b+d)/k where
k = HCF(a+c, b+d) … also a + c = 2mx, b + d = 2my ∴ HCF(a+c, b+d) = 2m. Also x² + y² = F(a² + b²), hence
(a² + b²)/(x² + y²) = m² + n². Thus P can be expressed as product of x² + y² and m² + n². Hence proved."

With `k = HCF(a+c, b+d)`, `x = (a+c)/k`, `y = (b+d)/k` and `m = k/2`, there is an `n` such that
`a, b, c, d` have the forms (i)–(iv).

Classical: Euler's factorization method (1749).

*Faithfulness: GAP FILLED. The page finds `x`, `y`, `m` by assuming the forms (i)–(iv), and then asserts
"x² + y² = F(a² + b²)" without proof; that divisibility is the whole theorem. Filled by Euler's argument:
`(a+c)(a−c) = (b+d)(d−b)` (the page's first step) gives `x(a−c) = y(d−b)`; `x` and `y` have no common
factor, so `a − c = y·t`, `d − b = x·t`; `t` is even because `a − c` and `d − b` are even while `x`, `y` are
not both even; `n = t/2`. Hypotheses as on the page (`a`, `c` odd; `b`, `d` even).* -/
theorem two_representations {a b c d : ℤ} (h : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) (ha : Odd a) (hc : Odd c)
    (hb : Even b) (hd : Even d) (hne : a + c ≠ 0 ∨ b + d ≠ 0) :
    ∃ m n x y : ℤ, x = (a + c) / (Int.gcd (a + c) (b + d) : ℤ) ∧
      y = (b + d) / (Int.gcd (a + c) (b + d) : ℤ) ∧ (Int.gcd (a + c) (b + d) : ℤ) = 2 * m ∧
      a = m * x + n * y ∧ b = m * y - n * x ∧ c = m * x - n * y ∧ d = m * y + n * x := by
  have hpos : 0 < Int.gcd (a + c) (b + d) := Int.gcd_pos_iff.mpr hne
  have hk0 : (Int.gcd (a + c) (b + d) : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
  -- x = (a+c)/k, y = (b+d)/k have no common factor
  obtain ⟨x, y, hxy, hx, hy⟩ := Int.exists_gcd_one hpos
  set k : ℤ := (Int.gcd (a + c) (b + d) : ℤ) with hk
  have hcop : IsCoprime x y := Int.isCoprime_iff_gcd_eq_one.mpr hxy
  -- k is even: "a + c and b + d have 2 as a common factor"
  obtain ⟨h2ac, h2bd⟩ := two_dvd_sums ha hc hb hd
  obtain ⟨m, hm⟩ : (2 : ℤ) ∣ k := Int.dvd_coe_gcd h2ac h2bd
  -- (a+c)(a−c) = (b+d)(d−b), so x(a−c) = y(d−b)
  have hdiff := difference_of_squares h
  have hxy' : x * (a - c) = y * (d - b) := by
    have h1 : k * (x * (a - c)) = k * (y * (d - b)) := by
      rw [hx, hy] at hdiff
      linear_combination hdiff
    exact mul_left_cancel₀ hk0 h1
  -- so a − c = y t and d − b = x t
  obtain ⟨t, ht1, ht2⟩ := exists_common_multiplier hcop hxy'
  -- t is even
  have ht : Even t := by
    by_contra hodd
    have e1 : Even (y * t) := ht1 ▸ (ha.sub_odd hc)
    have e2 : Even (x * t) := ht2 ▸ (hd.sub hb)
    have ey : Even y := (Int.even_mul.mp e1).resolve_right hodd
    have ex : Even x := (Int.even_mul.mp e2).resolve_right hodd
    have h2 : (2 : ℤ) ∣ (Int.gcd x y : ℤ) :=
      Int.dvd_coe_gcd (even_iff_two_dvd.mp ex) (even_iff_two_dvd.mp ey)
    rw [hxy] at h2
    norm_num at h2
  obtain ⟨n, hn⟩ := ht
  refine ⟨m, n, x, y, ?_, ?_, hm, ?_, ?_, ?_, ?_⟩
  · rw [hx, Int.mul_ediv_cancel _ hk0]
  · rw [hy, Int.mul_ediv_cancel _ hk0]
  · rw [hm] at hx; rw [hn] at ht1; linarith
  · rw [hm] at hy; rw [hn] at ht2; linarith
  · rw [hm] at hx; rw [hn] at ht1; linarith
  · rw [hm] at hy; rw [hn] at ht2; linarith

/-- **Notebook lines 2278, 2316.** "P can be expressed as product of x² + y² and m² + n²",
"m² + n² ≠ 1, x² + y² ≠ 1": for two representations that are really different (`a ≠ ±c`), `P` is a product
of two sums of two squares, each greater than 1.

*Faithfulness: GAP FILLED (from `two_representations`). The condition that the two representations differ
is not stated on the page; without it `5 = 1² + 2² = 1² + 2²` is a counterexample (`same_representation`).* -/
theorem product_of_two_sums {a b c d : ℤ} (h : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) (ha : Odd a) (hc : Odd c)
    (hb : Even b) (hd : Even d) (hac : a ≠ c) (hac' : a ≠ -c) :
    ∃ m n x y : ℤ, a ^ 2 + b ^ 2 = (m ^ 2 + n ^ 2) * (x ^ 2 + y ^ 2) ∧ 1 < m ^ 2 + n ^ 2 ∧
      1 < x ^ 2 + y ^ 2 ∧ x ^ 2 + y ^ 2 ∣ a ^ 2 + b ^ 2 := by
  have hne : a + c ≠ 0 := fun h0 => hac' (by linarith)
  obtain ⟨m, n, x, y, -, -, hm, h1, h2, h3, h4⟩ := two_representations h ha hc hb hd (Or.inl hne)
  have hprod : a ^ 2 + b ^ 2 = (m ^ 2 + n ^ 2) * (x ^ 2 + y ^ 2) := by
    rw [h1, h2]; ring
  -- none of m, n, x, y is 0
  have hmx : m * x ≠ 0 := fun h0 => hne (by rw [h1, h3]; linarith)
  have hny : n * y ≠ 0 := fun h0 => hac (by rw [h1, h3]; linarith)
  have hm0 : m ≠ 0 := left_ne_zero_of_mul hmx
  have hx0 : x ≠ 0 := right_ne_zero_of_mul hmx
  have hn0 : n ≠ 0 := left_ne_zero_of_mul hny
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hny
  have p1 : 0 < m ^ 2 := by positivity
  have p2 : 0 < n ^ 2 := by positivity
  have p3 : 0 < x ^ 2 := by positivity
  have p4 : 0 < y ^ 2 := by positivity
  exact ⟨m, n, x, y, hprod, by linarith, by linarith, ⟨m ^ 2 + n ^ 2, by rw [hprod]; ring⟩⟩

/-- So such a `P` is not prime: it has a factor strictly between 1 and `P`. The modern use of the theorem
(Euler's test); not stated on the page. -/
theorem proper_factor {a b c d : ℤ} (h : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) (ha : Odd a) (hc : Odd c)
    (hb : Even b) (hd : Even d) (hac : a ≠ c) (hac' : a ≠ -c) :
    ∃ u : ℤ, 1 < u ∧ u < a ^ 2 + b ^ 2 ∧ u ∣ a ^ 2 + b ^ 2 := by
  obtain ⟨m, n, x, y, hprod, hmn, hxy, hdvd⟩ := product_of_two_sums h ha hc hb hd hac hac'
  refine ⟨x ^ 2 + y ^ 2, hxy, ?_, hdvd⟩
  rw [hprod]
  nlinarith

/-- The page's statement needs the two representations to be different: with `a = c`, `b = d` the number
may be prime. `5 = 1² + 2²` is not a product of two integers greater than 1. -/
theorem same_representation :
    (1 : ℤ) ^ 2 + 2 ^ 2 = 1 ^ 2 + 2 ^ 2 ∧ ¬ ∃ u v : ℤ, 1 < u ∧ 1 < v ∧ (1 : ℤ) ^ 2 + 2 ^ 2 = u * v := by
  refine ⟨rfl, ?_⟩
  rintro ⟨u, v, hu, hv, huv⟩
  have hu5 : u ≤ 5 := by nlinarith
  have hv5 : v ≤ 5 := by nlinarith
  interval_cases u <;> interval_cases v <;> omega

/-- A worked example (not on the page): `65 = 1² + 8² = 7² + 4²`. Here `a + c = 8`, `b + d = 12`, `k = 4`,
`x = 2`, `y = 3`, `m = 2`, `n = −1`, and `65 = (2² + 1²)(2² + 3²) = 5 · 13`. -/
theorem example_65 :
    (1 : ℤ) ^ 2 + 8 ^ 2 = 7 ^ 2 + 4 ^ 2 ∧ Int.gcd (1 + 7) (8 + 4) = 4 ∧
      (1 : ℤ) = 2 * 2 + (-1) * 3 ∧ (8 : ℤ) = 2 * 3 - (-1) * 2 ∧ (7 : ℤ) = 2 * 2 - (-1) * 3 ∧
      (4 : ℤ) = 2 * 3 + (-1) * 2 ∧ (65 : ℤ) = (2 ^ 2 + (-1) ^ 2) * (2 ^ 2 + 3 ^ 2) := by
  refine ⟨by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end Rediscovery.V3.TwoReps2014
