import Mathlib

/-!
# Volume 3, lines 3164–3173: "To prove that if `a, b ∈ Z` then there exists `x, y ∈ Z` such that `ax + by = HCF(a, b)`"

Notebook: `diary/volume_3/advanced_mathematics.md` lines 3164–3173. Scan `diary3/page71.jpg` (left-hand page,
Monday 14 June 1999), read.

The statement is **Bézout's identity** (Bachet 1624; Bézout 1779). The notebook's proof is its own and unusual:
it goes through sums of two squares.

1. Divide by `k = HCF(a, b)`: `p = a/k`, `q = b/k` are coprime.
2. "Now we know if `m = p² + q²` then there is an integer `y` such that `m = F(1 + y²)`."
3. "∴ let `(1 + y²)/(p² + q²) = r² + s²`."
4. "then `1 = pr + qs`, `y = ps − qr`", from `(p² + q²)(r² + s²) = (pr + qs)² + (ps − qr)²`.

**The proof has a gap at step 4.** `(pr + qs)² + (ps − qr)² = 1 + y²` does not give `pr + qs = ±1`: a number
can be a sum of two squares in more than one way, and step 2 supplies *some* `y`, not the right one. With
`p = 4`, `q = 7` and `y = 8` (`65 = F(65)`), the quotient is `1 = r² + s²` and no choice of `r`, `s` gives
`4r + 7s = ±1` or `4s − 7r = ±1` (`step_4_fails`). The `y` that works is `y = ps − qr` for a pair with
`pr + qs = 1`, which is what was to be found; and step 2 itself is ordinarily proved from Bézout's identity by
exactly that formula (`bezout_gives_y`). Steps 1 and the two-squares identity are correct.

| Notebook | Lean |
|---|---|
| `HCF(a, b)` | `Int.gcd a b` |
| `m = F(n)` | `m ∣ n` |
-/

namespace Rediscovery.V3.Bezout2818

/-- **Notebook lines 3164 and 3171–3173.** "there exists two integers `r, s ∈ Z` such that `HCF(p, q) = pr + qs`,
i.e. `HCF(a, b) = ar + bs`": Bézout's identity.

*Faithfulness: GAP FILLED. The notebook's argument does not prove it (see the head of this file and
`step_4_fails`). The statement is taken from the library (the extended Euclidean algorithm).* -/
theorem bezout (a b : ℤ) : ∃ x y : ℤ, a * x + b * y = Int.gcd a b :=
  ⟨Int.gcdA a b, Int.gcdB a b, (Int.gcd_eq_gcd_ab a b).symm⟩

/-- **Notebook lines 3166–3167 and 3173, step 1.** "Let `HCF(a, b) = k` ⇒ `HCF(a/k, b/k) = 1`. Let `a/k = p`,
`b/k = q` … `HCF(p, q) = pr + qs`, i.e. `HCF(a, b) = ar + bs`": a relation for the coprime pair gives one for
`a`, `b`.

*Faithfulness: FAITHFUL.* -/
theorem step_1 {a b p q k r s : ℤ} (ha : a = k * p) (hb : b = k * q) (h : p * r + q * s = 1) :
    a * r + b * s = k := by
  rw [ha, hb]
  linear_combination k * h

/-- **Notebook lines 3169–3170, the identity behind step 4**: `(p² + q²)(r² + s²) = (pr + qs)² + (ps − qr)²`
(Diophantus; Brahmagupta; Fibonacci). Volume 2 uses it at lines 5351–5352.

*Faithfulness: FAITHFUL (the notebook uses it without writing it out).* -/
theorem two_squares_identity (p q r s : ℤ) :
    (p ^ 2 + q ^ 2) * (r ^ 2 + s ^ 2) = (p * r + q * s) ^ 2 + (p * s - q * r) ^ 2 := by
  ring

/-- **Notebook line 3168, step 2.** "Now we know if `m = p² + q²` then there is an integer `y ∈ Z` such that
`m = F(1 + y²)`", for coprime `p`, `q`: `−1` is a square modulo a sum of two coprime squares.

*Faithfulness: STATEMENT ONLY ("we know"). From the library. The usual proof takes `r`, `s` with
`pr + qs = 1` and `y = ps − qr` (`bezout_gives_y`), so it rests on the identity being proved.* -/
theorem step_2 {p q : ℤ} (h : IsCoprime p q) : ∃ y : ℤ, (p ^ 2 + q ^ 2) ∣ 1 + y ^ 2 := by
  obtain ⟨z, hz⟩ := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_isCoprime (n := p ^ 2 + q ^ 2) rfl h
  refine ⟨(z.cast : ℤ), ?_⟩
  rw [← Int.natAbs_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  linear_combination -hz

/-- **Notebook line 3169, step 3.** "∴ let `(1 + y²)/(p² + q²) = r² + s²`": a factor of `1 + y²` is a sum of two
squares. Volume 2 states this as a property of sums of two squares (lines 5377–5387) and does not prove it
there.

*Faithfulness: STATEMENT ONLY (asserted; from the library's theory of sums of two squares).* -/
theorem step_3 {N : ℕ} {y : ℤ} (h : (N : ℤ) ∣ 1 + y ^ 2) : ∃ r s : ℕ, N = r ^ 2 + s ^ 2 := by
  apply Nat.eq_sq_add_sq_of_isSquare_mod_neg_one
  refine ⟨(y : ZMod N), ?_⟩
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (1 + y ^ 2) N).mpr h
  push_cast at h0
  linear_combination -h0

/-- **What step 4 needs and does not have.** If the representation of `1 + y²` produced by `r`, `s` happens to
be the one with `(pr + qs)² = 1`, then a Bézout relation follows. -/
theorem step_4_valid_part {p q r s : ℤ} (h1 : (p * r + q * s) ^ 2 = 1) :
    ∃ r' s' : ℤ, p * r' + q * s' = 1 := by
  have h2 : (p * r + q * s) ^ 2 = 1 ^ 2 := by rw [h1]; norm_num
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ h2 with h3 | h3
  · exact ⟨r, s, h3⟩
  · exact ⟨-r, -s, by linarith⟩

/-- **Step 4 fails** (lines 3169–3170: "then `1 = pr + qs`, `y = ps − qr`"). Take `p = 4`, `q = 7` (coprime),
`m = 65` and `y = 8`: `65 = F(1 + 8²)`. Then `(1 + y²)/(p² + q²) = 1`, so `r² + s² = 1`, and for every such
`r`, `s` neither `pr + qs` nor `ps − qr` is `±1`. So this `y` leads to no relation `4r + 7s = 1` at all. -/
theorem step_4_fails :
    IsCoprime (4 : ℤ) 7 ∧ ((4 : ℤ) ^ 2 + 7 ^ 2) ∣ 1 + 8 ^ 2 ∧
      ∀ r s : ℤ, 1 + (8 : ℤ) ^ 2 = (4 ^ 2 + 7 ^ 2) * (r ^ 2 + s ^ 2) →
        4 * r + 7 * s ≠ 1 ∧ 4 * r + 7 * s ≠ -1 ∧ 4 * s - 7 * r ≠ 1 ∧ 4 * s - 7 * r ≠ -1 := by
  refine ⟨⟨2, -1, by norm_num⟩, by norm_num, ?_⟩
  intro r s h
  have h1 : r ^ 2 + s ^ 2 = 1 := by linarith
  have hr : -1 ≤ r ∧ r ≤ 1 := by constructor <;> nlinarith [sq_nonneg s, sq_nonneg r]
  have hs : -1 ≤ s ∧ s ≤ 1 := by constructor <;> nlinarith [sq_nonneg s, sq_nonneg r]
  obtain ⟨hr1, hr2⟩ := hr
  obtain ⟨hs1, hs2⟩ := hs
  interval_cases r <;> interval_cases s <;> simp_all

/-- **The relation of step 4, read the other way.** A pair with `pr + qs = 1` gives a `y` with
`p² + q² = F(1 + y²)`, namely `y = ps − qr`, and the quotient is `r² + s²`. This is the standard proof of step 2;
it shows that the notebook's four steps go round in a circle. -/
theorem bezout_gives_y {p q r s : ℤ} (h : p * r + q * s = 1) :
    (p ^ 2 + q ^ 2) * (r ^ 2 + s ^ 2) = 1 + (p * s - q * r) ^ 2 := by
  rw [two_squares_identity, h]
  ring

/-- The example of the notebook's method going right: `p = 2`, `q = 1`, `y = 7`. `5 = F(50)`, the quotient is
`10 = (−1)² + 3²`, and `2·(−1) + 1·3 = 1`, `2·3 − 1·(−1) = 7`. With `10 = 1² + 3²` instead, `2·1 + 1·3 = 5`. -/
example : (1 + 7 ^ 2 : ℤ) = (2 ^ 2 + 1 ^ 2) * ((-1) ^ 2 + 3 ^ 2) ∧ (2 * (-1) + 1 * 3 : ℤ) = 1 ∧
    (2 * 3 - 1 * (-1) : ℤ) = 7 ∧ (2 * 1 + 1 * 3 : ℤ) = 5 := by decide

end Rediscovery.V3.Bezout2818
