import Mathlib

/-!
# Volume 3, lines 4610–4695: series of the values `S_p = Σ 1/nᵖ` (the zeta function at whole numbers)

Notebook: `diary/volume_3/advanced_mathematics.md` lines 4610–4695. Scans: `diary3/page104.jpg` (Monday 30 /
Tuesday 31 August 1999), `page105.jpg` (Wednesday 1 / Thursday 2 September), `page106.jpg` (left-hand page,
Friday 3 September); all three read.

`S_p = Σ_{n=1}^{∞} 1/nᵖ`, `p > 1` (Chapter 7's notation; the zeta function `ζ(p)`). Four things are done:

1. **A series for `S_p` in the later values `S_{p+1}, S_{p+2}, …`** (the boxed theorem of line 4612), from
   `Σ 1/(n+1)ᵖ = S_p − 1` and the binomial series for `(1 + 1/n)^{−p}`. Correct, with one unjustified step
   (the interchange of the two summations), which is justified here by absolute convergence
   (`alternating_expansion`, `theorem_i`).
2. **"Similarly"**, from `S_p = Σ_{n≥2} 1/(n−1)ᵖ` and `(1 − 1/n)^{−p}`. The expansion and the identity
   `1 = Σ_{r≥1} ^{p+r−1}C_r (S_{p+r} − 1)` are correct (`similarly_expansion`, `similarly_one`). The next line
   on the page has a sign slip, and the boxed formula (ii) and the result "S₂ = π²/6 = 3/4 + Σ (S_{2r+1} − 1)"
   drawn from it are **false**: the right-hand side is 1, by the notebook's own sums of the next two pages
   (`boxed_ii_false`, `S_two_claim_false`). The corrected (ii) is `corrected_ii`.
3. (12) is correct (`equation_12`, proved here from the library's values of `ζ(2p)`); the values `a₁ = 6`,
   `a₂ = 90`, `a₃ = 945` are what (13) gives.
4. **Three sums**: `Σ_{n≥1} (S_{2n} − 1) = 3/4`, `Σ_{n≥2} (S_n − 1) = 1`, `Σ_{n≥2} (S_{2n−1} − 1) = 1/4`. Correct.
   The notebook interchanges two summations of positive terms and telescopes with two divergent series;
   both steps are made exact here.

Everything is stated for whole numbers `p ≥ 2`.

| Notebook | Meaning | Lean |
|---|---|---|
| `S_p` | `Σ_{n=1}^{∞} 1/nᵖ` | `S p` |
| `S_p − 1` | `Σ_{n=2}^{∞} 1/nᵖ` | `tail p` (`S_eq_one_add_tail`) |
| `^{p+r−1}C_r` | binomial coefficient | `(r + k).choose k` with `p = k + 1` |
| `^{2p}P_{2r−1}` | number of arrangements, `(2p)!/(2p−2r+1)!` | `(2 * p).descFactorial (2 * r - 1)` |
| "`= …` to ∞" | sum of a series | `HasSum f a` |
-/

namespace Rediscovery.V3.ZetaSeries4070

open Finset Filter Topology

/-! ## The values `S_p` -/

/-- **Notebook line 4610.** "If S_p = Σ_{n=1}^{∞} 1/nᵖ, p > 1." -/
noncomputable def S (p : ℕ) : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ p

/-- `S_p − 1 = Σ_{n=2}^{∞} 1/nᵖ`. -/
noncomputable def tail (p : ℕ) : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 2) ^ p

theorem summable_shift (c : ℕ) {p : ℕ} (hp : 1 < p) : Summable fun n : ℕ => 1 / ((n : ℝ) + c) ^ p := by
  have h := (summable_nat_add_iff c).mpr (Real.summable_one_div_nat_pow.mpr hp)
  simpa using h

theorem hasSum_S {p : ℕ} (hp : 1 < p) : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ p) (S p) := by
  have h := (summable_shift 1 hp).hasSum
  simpa [S] using h

theorem hasSum_tail {p : ℕ} (hp : 1 < p) : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ p) (tail p) := by
  have h := (summable_shift 2 hp).hasSum
  simpa [tail] using h

/-- "`S_p − 1`" is the sum from `n = 2`. -/
theorem S_eq_one_add_tail {p : ℕ} (hp : 1 < p) : S p = 1 + tail p := by
  have h := (summable_shift 1 hp)
  have h2 := h.tsum_eq_zero_add
  simp only [Nat.cast_zero, zero_add, one_pow, div_one, Nat.cast_add, Nat.cast_one] at h2
  have e : (fun n : ℕ => 1 / ((n : ℝ) + 1 + 1) ^ p) = fun n : ℕ => 1 / ((n : ℝ) + 2) ^ p := by
    funext n
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
  have h3 : S p = 1 + ∑' n : ℕ, 1 / ((n : ℝ) + 1 + 1) ^ p := by
    simpa [S] using h2
  rw [h3, e, tail]

/-- The sum from `n = 3`: `Σ_{n≥3} 1/nᵖ = (S_p − 1) − 1/2ᵖ`. -/
theorem hasSum_from_three {p : ℕ} (hp : 1 < p) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 3) ^ p) (tail p - 1 / 2 ^ p) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_tail hp)
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, Nat.cast_add,
    Nat.cast_one] at h
  have e : (fun n : ℕ => 1 / ((n : ℝ) + 1 + 2) ^ p) = fun n : ℕ => 1 / ((n : ℝ) + 3) ^ p := by
    funext n
    rw [show (n : ℝ) + 1 + 2 = (n : ℝ) + 3 by ring]
  rw [e] at h
  exact h

theorem tail_pos {p : ℕ} (hp : 1 < p) : 0 < tail p := by
  have h := hasSum_tail hp
  have hle := le_hasSum h 0 (fun n _ => by positivity)
  have h0 : (0 : ℝ) < 1 / ((0 : ℕ) + 2 : ℝ) ^ p := by positivity
  linarith

/-- `S_p` with the sum written from `n = 0` as the library does (the term `1/0ᵖ` is 0 there). A bridge. -/
theorem S_eq_tsum {p : ℕ} (hp : 1 < p) : S p = ∑' n : ℕ, 1 / (n : ℝ) ^ p := by
  have h := (Real.summable_one_div_nat_pow.mpr hp).tsum_eq_zero_add
  have hp0 : p ≠ 0 := by omega
  simp only [Nat.cast_zero, zero_pow hp0, div_zero, zero_add, Nat.cast_add, Nat.cast_one] at h
  rw [h, S]

/-- `S₂ = π²/6` and `S₄ = π⁴/90` (Euler), from the library. -/
theorem S_two : S 2 = Real.pi ^ 2 / 6 := by
  rw [S_eq_tsum (by norm_num)]
  exact hasSum_zeta_two.tsum_eq

theorem S_four : S 4 = Real.pi ^ 4 / 90 := by
  rw [S_eq_tsum (by norm_num)]
  exact hasSum_zeta_four.tsum_eq

/-! ## Interchanging two summations -/

/-- If a double series is summable, the sum of its row sums is the sum of its column sums. (The library's
form of the interchange.) -/
theorem interchange {v : ℕ × ℕ → ℝ} (hv : Summable v) {R Cc : ℕ → ℝ} {a : ℝ}
    (hrow : ∀ m, HasSum (fun j => v (m, j)) (R m)) (hR : HasSum R a)
    (hcol : ∀ j, HasSum (fun m => v (m, j)) (Cc j)) : HasSum Cc a := by
  have h1 : HasSum R (∑' x, v x) := hv.hasSum.prod_fiberwise hrow
  have ha : a = ∑' x, v x := hR.unique h1
  have h2 : HasSum (v ∘ (Equiv.prodComm ℕ ℕ)) (∑' x, v x) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hv.hasSum
  rw [ha]
  exact h2.prod_fiberwise hcol

/-- A double series of terms `≥ 0` is summable when its rows are and the row sums are. -/
theorem summable_of_rows {u : ℕ × ℕ → ℝ} (hu : 0 ≤ u) {R : ℕ → ℝ} {a : ℝ}
    (hrow : ∀ m, HasSum (fun j => u (m, j)) (R m)) (hR : HasSum R a) : Summable u := by
  rw [summable_prod_of_nonneg hu]
  refine ⟨fun m => (hrow m).summable, ?_⟩
  have e : (fun m => ∑' j, u (m, j)) = R := funext fun m => (hrow m).tsum_eq
  rw [e]
  exact hR.summable

/-- A telescoping series: if `g` decreases to 0 then `Σ (g(n) − g(n+1)) = g(0)`. This is the exact form of
the notebook's "Σ_{n=1}^{∞} 1/n − Σ_{n=2}^{∞} 1/n = 1", where two divergent series are subtracted. -/
theorem hasSum_telescope {g : ℕ → ℝ} (hanti : ∀ n, g (n + 1) ≤ g n) (hlim : Tendsto g atTop (𝓝 0)) :
    HasSum (fun n => g n - g (n + 1)) (g 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => sub_nonneg.mpr (hanti n))]
  have e : (fun N => ∑ i ∈ range N, (g i - g (i + 1))) = fun N => g 0 - g N := by
    funext N
    rw [Finset.sum_range_sub']
  rw [e]
  have h := (tendsto_const_nhds (x := g 0)).sub hlim
  rwa [sub_zero] at h

/-- `1/(n + c)^q → 0`. -/
theorem tendsto_inv_pow (c : ℕ) (q : ℕ) :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + (c + 1 : ℕ)) ^ (q + 1)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n : ℕ => 1 / (((n + c : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    h0.comp (tendsto_add_atTop_nat c)
  have h2 := h1.pow (q + 1)
  rw [zero_pow (by omega)] at h2
  refine h2.congr fun n => ?_
  rw [one_div_pow]
  push_cast
  ring_nf

/-! ## The two binomial expansions (lines 4616–4623 and 4634–4637; `page104.jpg`)

The terms `r ≥ 1` of the two expansions are taken first (they converge for every `p ≥ 1`), and the term
`r = 0`, which is `S_p − 1` and needs `p ≥ 2`, is added afterwards. -/

/-- The terms of the double series, for `n ≥ 2` (written `n + 2`) and `r ≥ 1` (written `r + 1`):
`^{r+k}C_k · (±1/n)^r · (1/n)^{k+1}`, with `p = k + 1`. -/
noncomputable def term (k : ℕ) (s : ℝ) (x : ℕ × ℕ) : ℝ :=
  ((x.2 + 1 + k).choose k : ℝ) * (s * (1 / ((x.1 : ℝ) + 2))) ^ (x.2 + 1) * (1 / ((x.1 : ℝ) + 2)) ^ (k + 1)

theorem term_one_nonneg (k : ℕ) : 0 ≤ term k 1 := by
  intro x
  simp only [term, Pi.zero_apply]
  positivity

/-- The binomial series for a negative whole exponent, without its first term:
`Σ_{r≥1} ^{r+k}C_k x^r = 1/(1 − x)^{k+1} − 1` for `|x| < 1`. From the library. -/
theorem binomial_series (k : ℕ) {x : ℝ} (hx : ‖x‖ < 1) :
    HasSum (fun r : ℕ => ((r + 1 + k).choose k : ℝ) * x ^ (r + 1)) (1 / (1 - x) ^ (k + 1) - 1) := by
  have h0 : HasSum (fun n : ℕ => ((n + k).choose k : ℝ) * x ^ n) (1 / (1 - x) ^ (k + 1)) :=
    hasSum_choose_mul_geometric_of_norm_lt_one k hx
  have h := (hasSum_nat_add_iff' 1).mpr h0
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, Nat.choose_self, Nat.cast_one,
    pow_zero, mul_one] at h
  exact h

/-- A row with the sign `+`: "(1/nᵖ)(1 − 1/n)^{−p} = 1/(n−1)ᵖ" expanded, less its first term. -/
theorem row_plus (k n : ℕ) :
    HasSum (fun r => term k 1 (n, r))
      (1 / ((n : ℝ) + 1) ^ (k + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ (k + 1)) := by
  have hx : ‖(1 * (1 / ((n : ℝ) + 2)))‖ < 1 := by
    rw [one_mul, Real.norm_eq_abs, abs_of_pos (by positivity), div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h := (binomial_series k hx).mul_right ((1 / ((n : ℝ) + 2)) ^ (k + 1))
  have e : (1 / (1 - 1 * (1 / ((n : ℝ) + 2))) ^ (k + 1) - 1) * (1 / ((n : ℝ) + 2)) ^ (k + 1)
      = 1 / ((n : ℝ) + 1) ^ (k + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ (k + 1) := by
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have e1 : (1 : ℝ) - 1 * (1 / ((n : ℝ) + 2)) = ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
      field_simp
      ring
    rw [e1, sub_mul, one_mul, one_div_pow, div_pow]
    push_cast
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    have h3 : ((n : ℝ) + 1) ^ (k + 1) ≠ 0 := by positivity
    have h4 : ((n : ℝ) + 2) ^ (k + 1) ≠ 0 := by positivity
    field_simp
  rw [e] at h
  exact h

/-- A row with the sign `−`: "(1/nᵖ)(1 + 1/n)^{−p} = 1/(n+1)ᵖ" expanded, less its first term. -/
theorem row_minus (k n : ℕ) :
    HasSum (fun r => term k (-1) (n, r))
      (-(1 / ((n : ℝ) + 2) ^ (k + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 2) ^ (k + 1))) := by
  have hx : ‖(-1 * (1 / ((n : ℝ) + 2)))‖ < 1 := by
    rw [neg_one_mul, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity), div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h := (binomial_series k hx).mul_right ((1 / ((n : ℝ) + 2)) ^ (k + 1))
  have e : (1 / (1 - -1 * (1 / ((n : ℝ) + 2))) ^ (k + 1) - 1) * (1 / ((n : ℝ) + 2)) ^ (k + 1)
      = -(1 / ((n : ℝ) + 2) ^ (k + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 2) ^ (k + 1)) := by
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
    have e1 : (1 : ℝ) - -1 * (1 / ((n : ℝ) + 2)) = ((n : ℝ) + 3) / ((n : ℝ) + 2) := by
      field_simp
      ring
    rw [e1, sub_mul, one_mul, one_div_pow, div_pow]
    push_cast
    rw [show (n : ℝ) + 1 + 2 = (n : ℝ) + 3 by ring]
    have h4 : ((n : ℝ) + 2) ^ (k + 1) ≠ 0 := by positivity
    have h5 : ((n : ℝ) + 3) ^ (k + 1) ≠ 0 := by positivity
    field_simp
    ring
  rw [e] at h
  exact h

/-- A column: for a fixed `r ≥ 1` the sum over `n ≥ 2` is `(±1)^r ^{r+k}C_k (S_{k+1+r} − 1)`. -/
theorem column (k : ℕ) (s : ℝ) (r : ℕ) :
    HasSum (fun n => term k s (n, r))
      (s ^ (r + 1) * ((r + 1 + k).choose k : ℝ) * tail (k + 2 + r)) := by
  have h := (hasSum_tail (p := k + 2 + r) (by omega)).mul_left (s ^ (r + 1) * ((r + 1 + k).choose k : ℝ))
  have e : (fun n : ℕ => s ^ (r + 1) * ((r + 1 + k).choose k : ℝ) * (1 / ((n : ℝ) + 2) ^ (k + 2 + r)))
      = fun n => term k s (n, r) := by
    funext n
    simp only [term]
    rw [mul_pow, one_div_pow, one_div_pow, show k + 2 + r = (r + 1) + (k + 1) by ring,
      pow_add ((n : ℝ) + 2) (r + 1) (k + 1)]
    have h2 : ((n : ℝ) + 2) ^ (k + 1) ≠ 0 := by positivity
    have h3 : ((n : ℝ) + 2) ^ (r + 1) ≠ 0 := by positivity
    field_simp
  rw [e] at h
  exact h

/-- The rows with the sign `+` sum to 1: "Σ (1/(n−1)ᵖ − 1/nᵖ) = 1". -/
theorem rows_plus_sum (k : ℕ) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (k + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ (k + 1)) 1 := by
  have h := hasSum_telescope (g := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (k + 1)) (fun n => by
    push_cast
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    linarith) (by simpa using tendsto_inv_pow 0 k)
  simpa using h

/-- The rows with the sign `−` sum to `−1/2ᵖ`: "Σ_{n≥2} (1/(n+1)ᵖ − 1/nᵖ) = −1/2ᵖ". -/
theorem rows_minus_sum (k : ℕ) :
    HasSum (fun n : ℕ => -(1 / ((n : ℝ) + 2) ^ (k + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 2) ^ (k + 1)))
      (-(1 / 2 ^ (k + 1))) := by
  have h := hasSum_telescope (g := fun n : ℕ => 1 / ((n : ℝ) + 2) ^ (k + 1)) (fun n => by
    push_cast
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    linarith) (by simpa using tendsto_inv_pow 1 k)
  have h2 := h.neg
  simpa using h2

theorem summable_term_plus (k : ℕ) : Summable (term k 1) :=
  summable_of_rows (term_one_nonneg k) (row_plus k) (rows_plus_sum k)

theorem summable_term_minus (k : ℕ) : Summable (term k (-1)) := by
  apply Summable.of_norm
  refine (summable_term_plus k).congr fun x => ?_
  simp only [term, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, one_mul, neg_mul]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((x.2 + 1 + k).choose k : ℝ)),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((x.1 : ℝ) + 2))]

/-- **Notebook line 4637 (scan).** "or, 1 = Σ_{r=1}^{∞} ^{p+r−1}C_r (S_{p+r} − 1)", with `p = k + 1`; true for
every `p ≥ 1`.

Classical, I believe: for `p = 1` it is `Σ_{n≥2} (ζ(n) − 1) = 1`, and the general case is in the lists of
rational zeta series. Not checked against the literature.

*Faithfulness: FAITHFUL, DETAIL ADDED. The page expands `(1/nᵖ)(1 − 1/n)^{−p} = 1/(n−1)ᵖ` by the binomial
series and sums the columns. The interchange of the two summations is not mentioned; it is allowed
because every term is positive. The term `r = 0` is left out from the start here, so that `p = 1` is
covered.* -/
theorem similarly_one (k : ℕ) :
    HasSum (fun r : ℕ => ((r + 1 + k).choose k : ℝ) * tail (k + 2 + r)) 1 := by
  have h := interchange (summable_term_plus k) (row_plus k) (rows_plus_sum k) (column k 1)
  simpa using h

/-- **Notebook lines 4622–4623 (scan).** "From (i) and (ii), we get
0 = 1/2ᵖ + Σ_{r=1}^{∞} (−1)^r ^{p+r−1}C_r (S_{p+r} − 1)", with `p = k + 1`; true for every `p ≥ 1`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the interchange of the summations, by absolute convergence: the
absolute values are the terms of `similarly_one`).* -/
theorem from_i_and_ii (k : ℕ) :
    HasSum (fun r : ℕ => (-1 : ℝ) ^ (r + 1) * ((r + 1 + k).choose k : ℝ) * tail (k + 2 + r))
      (-(1 / 2 ^ (k + 1))) :=
  interchange (summable_term_minus k) (row_minus k) (rows_minus_sum k) (column k (-1))

/-- **Notebook lines 4634–4637 (scan).** "Similarly, since S_p = Σ_{n=2}^{∞} 1/(n−1)ᵖ = Σ_{n=2}^{∞} (1/nᵖ)(1 −
1/n)^{−p} ⟹ S_p = Σ_{r=0}^{∞} ^{p+r−1}C_r (S_{p+r} − 1)", with `p = k + 1 ≥ 2`.

*Faithfulness: FAITHFUL, DETAIL ADDED (`similarly_one` with the term `r = 0` put back).* -/
theorem similarly_expansion (k : ℕ) (hk : 1 ≤ k) :
    HasSum (fun r : ℕ => ((r + k).choose k : ℝ) * tail (k + 1 + r)) (S (k + 1)) := by
  apply (hasSum_nat_add_iff' 1).mp
  have hval : S (k + 1) - ∑ i ∈ range 1, ((i + k).choose k : ℝ) * tail (k + 1 + i) = 1 := by
    simp [S_eq_one_add_tail (show 1 < k + 1 by omega)]
  rw [hval]
  show HasSum (fun r : ℕ => ((r + 1 + k).choose k : ℝ) * tail (k + 1 + (r + 1))) 1
  have e : (fun r : ℕ => ((r + 1 + k).choose k : ℝ) * tail (k + 1 + (r + 1)))
      = fun r : ℕ => ((r + 1 + k).choose k : ℝ) * tail (k + 2 + r) := by
    funext r
    rw [show k + 1 + (r + 1) = k + 2 + r by ring]
  rw [e]
  exact similarly_one k

/-- **Notebook lines 4616–4621 (scan).** "Proof: We have Σ_{n=1}^{∞} 1/(n+1)ᵖ = S_p − 1 … (i). Now, LHS = Σ
(1/nᵖ)(1 + 1/n)^{−p} = 1/2ᵖ + Σ_{n=2}^{∞} (1/nᵖ)(1 − p/n + p(p+1)/2n² − …) = 1/2ᵖ + Σ_{n=2}^{∞} (1/nᵖ)
Σ_{r=0}^{∞} (−1)^r ^{p+r−1}C_r (1/n^r) = 1/2ᵖ + Σ_{r=0}^{∞} (−1)^r ^{p+r−1}C_r (S_{p+r} − 1) … (ii)", with
`p = k + 1 ≥ 2`: the alternating series has the sum `(S_p − 1) − 1/2ᵖ`.

The term `n = 1` is taken out first on the page, rightly: the binomial series for `(1 + 1/n)^{−p}` does
not converge at `n = 1`.

*Faithfulness: FAITHFUL, DETAIL ADDED (`from_i_and_ii` with the term `r = 0` put back).* -/
theorem alternating_expansion (k : ℕ) (_hk : 1 ≤ k) :
    HasSum (fun r : ℕ => (-1 : ℝ) ^ r * ((r + k).choose k : ℝ) * tail (k + 1 + r))
      (tail (k + 1) - 1 / 2 ^ (k + 1)) := by
  apply (hasSum_nat_add_iff' 1).mp
  have hval : tail (k + 1) - 1 / 2 ^ (k + 1)
      - ∑ i ∈ range 1, (-1 : ℝ) ^ i * ((i + k).choose k : ℝ) * tail (k + 1 + i) = -(1 / 2 ^ (k + 1)) := by
    simp
  rw [hval]
  show HasSum (fun r : ℕ => (-1 : ℝ) ^ (r + 1) * ((r + 1 + k).choose k : ℝ) * tail (k + 1 + (r + 1)))
    (-(1 / 2 ^ (k + 1)))
  have e : (fun r : ℕ => (-1 : ℝ) ^ (r + 1) * ((r + 1 + k).choose k : ℝ) * tail (k + 1 + (r + 1)))
      = fun r : ℕ => (-1 : ℝ) ^ (r + 1) * ((r + 1 + k).choose k : ℝ) * tail (k + 2 + r) := by
    funext r
    rw [show k + 1 + (r + 1) = k + 2 + r by ring]
  rw [e]
  exact from_i_and_ii k

/-! ## The theorem of line 4612 -/

/-- **Notebook line 4629 (scan).** "S_{p+1} = 1 + 1/(p·2ᵖ) + (1/p) Σ_{r=2}^{∞} (−1)^r ^{p+r−1}C_r (S_{p+r} − 1)",
in the form `p (S_{p+1} − 1) − 1/2ᵖ = Σ_{r≥2} …`, with `p = k + 1`.

*Faithfulness: FAITHFUL (the term `r = 1` of `from_i_and_ii` is `−p (S_{p+1} − 1)`).* -/
theorem from_r_two (k : ℕ) :
    HasSum (fun r : ℕ => (-1 : ℝ) ^ r * ((r + 2 + k).choose k : ℝ) * tail (k + 3 + r))
      (((k : ℝ) + 1) * tail (k + 2) - 1 / 2 ^ (k + 1)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (from_i_and_ii k)
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, add_zero] at h
  have hch : ((1 + k).choose k : ℝ) = (k : ℝ) + 1 := by
    rw [add_comm, Nat.choose_succ_self_right]
    push_cast
    ring
  rw [hch] at h
  have hval : -(1 / 2 ^ (k + 1)) - -1 * ((k : ℝ) + 1) * tail (k + 2)
      = ((k : ℝ) + 1) * tail (k + 2) - 1 / 2 ^ (k + 1) := by ring
  rw [hval] at h
  have e : (fun r : ℕ => (-1 : ℝ) ^ (r + 1 + 1) * ((r + 1 + 1 + k).choose k : ℝ) * tail (k + 2 + (r + 1)))
      = fun r : ℕ => (-1 : ℝ) ^ r * ((r + 2 + k).choose k : ℝ) * tail (k + 3 + r) := by
    funext r
    rw [show r + 1 + 1 = r + 2 by ring, show k + 2 + (r + 1) = k + 3 + r by ring, pow_add]
    norm_num
  rw [e] at h
  exact h

/-- **Notebook lines 4610–4612 and 4629–4632 (scan; boxed, "(i)"), the theorem.** "If S_p = Σ 1/nᵖ, p > 1 then
S_p = 1 + 1/((p−1)2^{p−1}) + (1/(p−1)) Σ_{r=0}^{∞} (−1)^r ^{p+r}C_{r+2} (S_{p+r+1} − 1) … Replacing p+1 by p
and r by r+2, we get the desired result. Hence proved."

For whole `p ≥ 2`. The notebook's proof starts from `Σ 1/(n+1)^{p−1} = S_{p−1} − 1`, which has a meaning only
for `p − 1 > 1`; so it does not cover `1 < p ≤ 2`, and `p = 2` is the case used next. The theorem is true
there too: the divergent term cancels, and it never enters when the terms `r ≥ 1` are summed first, as
here.

I do not know a name for this identity; it belongs to the "rational zeta series" (for `p = 2`:
`ζ(2) = 3/2 + (ζ(3) − 1) − (ζ(4) − 1) + …`). Not checked against the literature.

*Faithfulness: FAITHFUL, DETAIL ADDED (through `from_i_and_ii`; the case `p = 2` made good).* -/
theorem theorem_i {p : ℕ} (hp : 2 ≤ p) :
    HasSum (fun r : ℕ => (-1 : ℝ) ^ r * ((p + r).choose (r + 2) : ℝ) * (S (p + r + 1) - 1))
      (((p : ℝ) - 1) * (S p - 1) - 1 / 2 ^ (p - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  have h := from_r_two k
  have hS : ∀ q : ℕ, 2 ≤ q → S q - 1 = tail q := fun q hq => by
    rw [S_eq_one_add_tail (by omega)]
    ring
  rw [hS (k + 2) (by omega), show k + 2 - 1 = k + 1 by omega]
  have hval : (((k + 2 : ℕ) : ℝ) - 1) = (k : ℝ) + 1 := by push_cast; ring
  rw [hval]
  have e : (fun r : ℕ => (-1 : ℝ) ^ r * ((k + 2 + r).choose (r + 2) : ℝ) * (S (k + 2 + r + 1) - 1))
      = fun r : ℕ => (-1 : ℝ) ^ r * ((r + 2 + k).choose k : ℝ) * tail (k + 3 + r) := by
    funext r
    rw [hS (k + 2 + r + 1) (by omega), show k + 2 + r + 1 = k + 3 + r by ring,
      Nat.choose_symm_of_eq_add (show k + 2 + r = (r + 2) + k by ring), show r + 2 + k = k + 2 + r by ring]
  rw [e]
  exact h

/-- The theorem in the notebook's own shape: `S_p = 1 + 1/((p−1)2^{p−1}) + (1/(p−1)) Σ …`. -/
theorem theorem_i' {p : ℕ} (hp : 2 ≤ p) :
    S p = 1 + 1 / (((p : ℝ) - 1) * 2 ^ (p - 1))
      + 1 / ((p : ℝ) - 1) * ∑' r : ℕ, (-1 : ℝ) ^ r * ((p + r).choose (r + 2) : ℝ) * (S (p + r + 1) - 1) := by
  rw [(theorem_i hp).tsum_eq]
  have hp1 : ((p : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have h2 : (2 : ℝ) ^ (p - 1) ≠ 0 := by positivity
  field_simp
  ring

/-! ## "Similarly": the formula (ii), its sign, and "S₂ = 3/4 + Σ (S_{2r+1} − 1)" (lines 4638–4646) -/

/-- **Notebook lines 4638–4641, corrected.** From `similarly_one`, taking out the term `r = 1`:
`Σ_{r=0}^{∞} ^{p+r}C_{r+2} (S_{p+r+1} − 1) = 1 − (p − 1)(S_p − 1)`, that is
`S_p = 1 + (1/(p−1)) [1 − Σ_{r=0}^{∞} ^{p+r}C_{r+2} (S_{p+r+1} − 1)]`, for `p ≥ 2`.

The page has "or, p(S_{p+1} − 1) + 1 = Σ_{r=2}^{∞} …" (the 1 is on the wrong side: it should read
`p(S_{p+1} − 1) + Σ_{r≥2} … = 1`), then "S_{p+1} = 1 − 1/p + (1/p) Σ …" and the boxed "S_p = 1 − (1/(p−1)) [1
− Σ_{r=0}^{∞} ^{p+r}C_{r+2} (S_{p+r+1} − 1)] … (ii)": the sign before the bracket is wrong.

*Faithfulness: CORRECTED (`boxed_ii_false`).* -/
theorem corrected_ii {p : ℕ} (hp : 2 ≤ p) :
    HasSum (fun r : ℕ => ((p + r).choose (r + 2) : ℝ) * (S (p + r + 1) - 1))
      (1 - ((p : ℝ) - 1) * (S p - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  have h := (hasSum_nat_add_iff' 1).mpr (similarly_one k)
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, add_zero] at h
  have hch : ((1 + k).choose k : ℝ) = (k : ℝ) + 1 := by
    rw [add_comm, Nat.choose_succ_self_right]
    push_cast
    ring
  rw [hch] at h
  have hS : ∀ q : ℕ, 2 ≤ q → S q - 1 = tail q := fun q hq => by
    rw [S_eq_one_add_tail (by omega)]
    ring
  rw [hS (k + 2) (by omega)]
  have hval : (1 : ℝ) - (((k + 2 : ℕ) : ℝ) - 1) * tail (k + 2) = 1 - ((k : ℝ) + 1) * tail (k + 2) := by
    push_cast
    ring
  rw [hval]
  have e : (fun r : ℕ => ((k + 2 + r).choose (r + 2) : ℝ) * (S (k + 2 + r + 1) - 1))
      = fun r : ℕ => ((r + 1 + 1 + k).choose k : ℝ) * tail (k + 2 + (r + 1)) := by
    funext r
    rw [hS (k + 2 + r + 1) (by omega), show k + 2 + r + 1 = k + 2 + (r + 1) by ring,
      Nat.choose_symm_of_eq_add (show k + 2 + r = (r + 2) + k by ring),
      show r + 1 + 1 + k = k + 2 + r by ring]
  rw [e]
  exact h

/-- **The boxed formula (ii) of line 4641 is false**, for every whole `p ≥ 2`: with the true value of the
series it says `S_p = 1`. -/
theorem boxed_ii_false {p : ℕ} (hp : 2 ≤ p) :
    S p ≠ 1 - 1 / ((p : ℝ) - 1)
      * (1 - ∑' r : ℕ, ((p + r).choose (r + 2) : ℝ) * (S (p + r + 1) - 1)) := by
  rw [(corrected_ii hp).tsum_eq]
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have htail : 0 < S p - 1 := by
    rw [S_eq_one_add_tail (by omega)]
    have := tail_pos (p := p) (by omega)
    linarith
  intro h
  have h2 : S p - 1 = -(S p - 1) := by
    have e : (1 : ℝ) - 1 / ((p : ℝ) - 1) * (1 - (1 - ((p : ℝ) - 1) * (S p - 1))) = 1 - (S p - 1) := by
      field_simp
      ring
    rw [e] at h
    linarith
  linarith

/-! ## The three sums marked ★ (lines 4679–4695; `page105.jpg`, `page106.jpg`) -/

/-- **Notebook lines 4680–4691 (scan).** "★ Similarly, Σ_{n=2}^{∞} (S_n − 1) = 1. Proof:
Σ_{n=2}^{∞} (S_n − 1) = Σ_{n=2}^{∞} (1/2ⁿ + 1/3ⁿ + …) = Σ_{n=2}^{∞} (1/n²)(1/(1 − 1/n)) = Σ_{n=2}^{∞} 1/(n(n−1))
= Σ_{n=2}^{∞} (1/(n−1) − 1/n) = Σ_{n=1}^{∞} 1/n − Σ_{n=2}^{∞} 1/n = 1. QED."

Classical (it is in Stieltjes and in the textbooks as an exercise).

*Faithfulness: FAITHFUL, DETAIL ADDED. It is `similarly_one` for `p = 1`, whose proof is this one: the
columns are summed as geometric series, the summations interchanged (positive terms), and the last step,
written on the page as a difference of two divergent series, is a telescoping sum (`hasSum_telescope`).* -/
theorem star_all : HasSum (fun n : ℕ => S (n + 2) - 1) 1 := by
  have h := similarly_one 0
  have e : (fun r : ℕ => ((r + 1 + 0).choose 0 : ℝ) * tail (0 + 2 + r)) = fun n : ℕ => S (n + 2) - 1 := by
    funext n
    rw [S_eq_one_add_tail (by omega), Nat.choose_zero_right, show 0 + 2 + n = n + 2 by ring]
    simp
  rw [e] at h
  exact h

/-- `Σ_{m≥2} 1/(m² − 1) = 3/4`: "= (1/2) Σ_{n=2}^{∞} (1/(n−1) − 1/(n+1)) = (1/2)(Σ_{n=1}^{∞} 1/n − Σ_{n=3}^{∞} 1/n)
= (1/2)(3/2) = 3/4" (line 4681), as a telescoping sum. -/
theorem hasSum_three_quarters :
    HasSum (fun m : ℕ => 1 / (((m : ℝ) + 1) * ((m : ℝ) + 3))) (3 / 4) := by
  have hg : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 := tendsto_inv_pow 0 0
    have h2 := tendsto_inv_pow 1 0
    have h3 := h1.add h2
    simpa using h3
  have h := hasSum_telescope (g := fun n : ℕ => 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 2)) (fun n => by
    push_cast
    have h1 : 1 / ((n : ℝ) + 1 + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 1 / ((n : ℝ) + 1 + 2) ≤ 1 / ((n : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith) hg
  have h2 := h.mul_left (1 / 2)
  have e : (fun n : ℕ => (1 / 2 : ℝ) * ((1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 2))
      - (1 / (((n + 1 : ℕ) : ℝ) + 1) + 1 / (((n + 1 : ℕ) : ℝ) + 2))))
      = fun m : ℕ => 1 / (((m : ℝ) + 1) * ((m : ℝ) + 3)) := by
    funext n
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
    have h4 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    have h5 : (n : ℝ) + 1 + 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [e] at h2
  convert h2 using 1
  norm_num

/-- **Notebook lines 4679–4681 (scan).** "★ Σ_{n=1}^{∞} (S_{2n} − 1) = Σ_{n=1}^{∞} (1/2^{2n} + 1/3^{2n} + …)
= Σ_{m=2}^{∞} (1/m²)(1/(1 − 1/m²)) = Σ_{n=2}^{∞} 1/(n² − 1) = (1/2) Σ_{n=2}^{∞} (1/(n−1) − 1/(n+1)) = … = 3/4."

Classical.

*Faithfulness: FAITHFUL, DETAIL ADDED (the interchange of the summations, allowed for positive terms; the
telescoping in place of the two divergent series).* -/
theorem star_even : HasSum (fun n : ℕ => S (2 * n + 2) - 1) (3 / 4) := by
  -- the double series `1/m^{2n}`, `m ≥ 2`, `n ≥ 1`
  set w : ℕ × ℕ → ℝ := fun x => (1 / ((x.1 : ℝ) + 2)) ^ (2 * x.2 + 2) with hw
  have hw0 : 0 ≤ w := fun x => by simp only [hw, Pi.zero_apply]; positivity
  -- a row is a geometric series with the ratio `1/m²`
  have hrow : ∀ m : ℕ, HasSum (fun j => w (m, j)) (1 / (((m : ℝ) + 1) * ((m : ℝ) + 3))) := by
    intro m
    have hy0 : (0 : ℝ) ≤ (1 / ((m : ℝ) + 2)) ^ 2 := by positivity
    have hy1 : (1 / ((m : ℝ) + 2)) ^ 2 < 1 := by
      rw [one_div_pow, div_lt_one (by positivity)]
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h := (hasSum_geometric_of_lt_one hy0 hy1).mul_left ((1 / ((m : ℝ) + 2)) ^ 2)
    have e1 : (fun j : ℕ => (1 / ((m : ℝ) + 2)) ^ 2 * ((1 / ((m : ℝ) + 2)) ^ 2) ^ j)
        = fun j => w (m, j) := by
      funext j
      simp only [hw]
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    have e2 : (1 / ((m : ℝ) + 2)) ^ 2 * (1 - (1 / ((m : ℝ) + 2)) ^ 2)⁻¹
        = 1 / (((m : ℝ) + 1) * ((m : ℝ) + 3)) := by
      have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (m : ℝ) + 3 ≠ 0 := by positivity
      have e3 : (1 : ℝ) - (1 / ((m : ℝ) + 2)) ^ 2
          = (((m : ℝ) + 1) * ((m : ℝ) + 3)) / ((m : ℝ) + 2) ^ 2 := by
        field_simp
        ring
      rw [e3, inv_div, one_div_pow]
      field_simp
    rw [e1, e2] at h
    exact h
  have hcol : ∀ j : ℕ, HasSum (fun m => w (m, j)) (tail (2 * j + 2)) := by
    intro j
    have h := hasSum_tail (p := 2 * j + 2) (by omega)
    have e : (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ (2 * j + 2)) = fun m => w (m, j) := by
      funext n
      simp only [hw]
      rw [one_div_pow]
    rw [e] at h
    exact h
  have h := interchange (summable_of_rows hw0 hrow hasSum_three_quarters) hrow hasSum_three_quarters hcol
  have e : (fun j : ℕ => tail (2 * j + 2)) = fun n : ℕ => S (2 * n + 2) - 1 := by
    funext n
    rw [S_eq_one_add_tail (by omega)]
    ring
  rw [e] at h
  exact h

/-- **Notebook lines 4694–4695 (scan).** "★ Similarly, Σ_{n=2}^{∞} (S_{2n−1} − 1)
= Σ_{n=2}^{∞} (S_n − 1) − Σ_{n=1}^{∞} (S_{2n} − 1) = 1 − 3/4 = 1/4."

Classical.

*Faithfulness: FAITHFUL (the series of `star_all` split into its even and odd terms).* -/
theorem star_odd : HasSum (fun n : ℕ => S (2 * n + 3) - 1) (1 / 4) := by
  have hall := star_all
  have heven : HasSum (fun k : ℕ => S (2 * k + 2) - 1) (3 / 4) := star_even
  have hoddS : Summable (fun k : ℕ => S (2 * k + 1 + 2) - 1) :=
    hall.summable.comp_injective (f := fun n : ℕ => S (n + 2) - 1) (i := fun k : ℕ => 2 * k + 1)
      (fun a b h => by simpa using h)
  have hodd := hoddS.hasSum
  have hsum := HasSum.even_add_odd (f := fun n : ℕ => S (n + 2) - 1) heven hodd
  have hval := hsum.unique hall
  have e : (fun n : ℕ => S (2 * n + 3) - 1) = fun k : ℕ => S (2 * k + 1 + 2) - 1 := by
    funext n
    rw [show 2 * n + 1 + 2 = 2 * n + 3 by ring]
  rw [e]
  have : (∑' k : ℕ, (S (2 * k + 1 + 2) - 1)) = 1 / 4 := by linarith
  rw [← this]
  exact hodd

/-- **Notebook lines 4645–4646 (scan): "Adding (i) and (ii) and putting p = 2, we get
S₂ = π²/6 = 3/4 + Σ_{r=1}^{∞} (S_{2r+1} − 1)" is false.** By the notebook's own sum two pages later
(`star_odd`) the right-hand side is `3/4 + 1/4 = 1`, and `S₂ = π²/6 > 1`.

The error comes from the sign in (ii). With the corrected (ii), adding gives `S₂ = 7/4 − Σ_{r≥2} (S_{2r} − 1)`,
which is `star_even` again, and subtracting gives `star_odd`; neither gives a new value for `S₂`. -/
theorem S_two_claim_false : S 2 ≠ 3 / 4 + ∑' r : ℕ, (S (2 * r + 3) - 1) := by
  rw [star_odd.tsum_eq, S_eq_one_add_tail (by norm_num)]
  have := tail_pos (p := 2) (by norm_num)
  intro h
  linarith

/-- **Lines 4645–4646, corrected.** Adding (i) and the corrected (ii) at `p = 2` gives
`S₂ = 7/4 − Σ_{r=2}^{∞} (S_{2r} − 1)`. This is `star_even` with its first term taken out, so it gives no new
value for `S₂`.

*Faithfulness: CORRECTED (`S_two_claim_false`).* -/
theorem S_two_corrected : HasSum (fun r : ℕ => S (2 * r + 4) - 1) (7 / 4 - S 2) := by
  have h := (hasSum_nat_add_iff' 1).mpr star_even
  simp only [Finset.range_one, Finset.sum_singleton, mul_zero, zero_add] at h
  have e : (fun n : ℕ => S (2 * (n + 1) + 2) - 1) = fun r : ℕ => S (2 * r + 4) - 1 := by
    funext n
    rw [show 2 * (n + 1) + 2 = 2 * n + 4 by ring]
  rw [e] at h
  convert h using 1
  ring

/-! ## The recurrence for `S_{2p}`: equations (12), (13), (15) (lines 4652–4678; `page105.jpg`)

"From the entry at (30th Dec) we can see that" (12). (12) is true; it is proved here from the library's values
of `S_{2p}` in terms of the Bernoulli numbers. -/

/-- The library's value of `S_{2r}` (Euler): `S_{2r} = (−1)^{r+1} 2^{2r−1} π^{2r} B_{2r}/(2r)!`. -/
theorem S_even {r : ℕ} (hr : r ≠ 0) :
    S (2 * r) = (-1 : ℝ) ^ (r + 1) * 2 ^ (2 * r - 1) * Real.pi ^ (2 * r) * ((bernoulli (2 * r) : ℚ) : ℝ)
      / ((2 * r).factorial : ℝ) := by
  rw [S_eq_tsum (by omega)]
  exact (hasSum_zeta_nat hr).tsum_eq

/-- A sum over `0, …, 2N − 1` taken in pairs. A helper. -/
theorem sum_pairs (g : ℕ → ℚ) (N : ℕ) :
    ∑ k ∈ range (2 * N), g k = ∑ j ∈ range N, (g (2 * j) + g (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

/-- The identity among Bernoulli numbers that (12) amounts to:
`Σ_{r=1}^{p} ^{2p+1}C_{2r} (2^{2r} − 2) B_{2r} = 1`. Proved from the library: the Bernoulli polynomial of odd
degree vanishes at `1/2`, and `Σ_{k<n} ⁿC_k B_k = 0`. Not in the notebook. -/
theorem bernoulli_identity {p : ℕ} (hp : 1 ≤ p) :
    ∑ j ∈ range p, ((2 * p + 1).choose (2 * (j + 1)) : ℚ) * (2 ^ (2 * (j + 1)) - 2)
      * bernoulli (2 * (j + 1)) = 1 := by
  have hodd : Odd (2 * p + 1) := ⟨p, rfl⟩
  -- (A) `Σ ⁿC_k 2^k B_k = 0`, from `B_n(1/2) = 0`
  have hhalf : (Polynomial.bernoulli (2 * p + 1)).eval (1 / 2) = 0 := by
    have h := Polynomial.bernoulli_eval_one_sub (2 * p + 1) (1 / 2)
    rw [show (1 : ℚ) - 1 / 2 = 1 / 2 by norm_num, hodd.neg_one_pow] at h
    linarith
  have hA : ∑ k ∈ range (2 * p + 1 + 1), ((2 * p + 1).choose k : ℚ) * 2 ^ k * bernoulli k = 0 := by
    rw [Polynomial.bernoulli, Polynomial.eval_finsetSum] at hhalf
    simp only [Polynomial.eval_monomial] at hhalf
    have h2 : (2 : ℚ) ^ (2 * p + 1) * ∑ i ∈ range (2 * p + 1 + 1),
        bernoulli i * ((2 * p + 1).choose i : ℚ) * (1 / 2) ^ (2 * p + 1 - i) = 0 := by
      rw [hhalf, mul_zero]
    rw [Finset.mul_sum] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ 2 * p + 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have e : (2 : ℚ) ^ (2 * p + 1) = 2 ^ (2 * p + 1 - k) * 2 ^ k := by
      rw [← pow_add]
      congr 1
      omega
    rw [e, one_div_pow]
    have h3 : (2 : ℚ) ^ (2 * p + 1 - k) ≠ 0 := by positivity
    field_simp
  -- (B) `Σ ⁿC_k B_k = 0`
  have hB : ∑ k ∈ range (2 * p + 1 + 1), ((2 * p + 1).choose k : ℚ) * bernoulli k = 0 := by
    have hne : 2 * p + 1 ≠ 1 := by omega
    rw [Finset.sum_range_succ, sum_bernoulli]
    simp only [hne, ↓reduceIte, bernoulli_eq_zero_of_odd hodd (by omega : 1 < 2 * p + 1), mul_zero,
      add_zero]
  -- together, and in pairs
  have hg : ∑ k ∈ range (2 * (p + 1)), ((2 * p + 1).choose k : ℚ) * (2 ^ k - 2) * bernoulli k = 0 := by
    rw [show 2 * (p + 1) = 2 * p + 1 + 1 by ring]
    have e : ∀ k, ((2 * p + 1).choose k : ℚ) * (2 ^ k - 2) * bernoulli k
        = ((2 * p + 1).choose k : ℚ) * 2 ^ k * bernoulli k - 2 * (((2 * p + 1).choose k : ℚ) * bernoulli k) :=
      fun k => by ring
    simp only [e]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hA, hB]
    ring
  rw [sum_pairs] at hg
  -- the odd terms are zero
  have hoddterm : ∀ j : ℕ, ((2 * p + 1).choose (2 * j + 1) : ℚ) * (2 ^ (2 * j + 1) - 2) * bernoulli (2 * j + 1)
      = 0 := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · norm_num
    · rw [bernoulli_eq_zero_of_odd ⟨j, rfl⟩ (by omega), mul_zero]
  simp only [hoddterm, add_zero] at hg
  rw [Finset.sum_range_succ'] at hg
  simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, bernoulli_zero, mul_one, one_mul] at hg
  linarith

/-- **Notebook lines 4652–4654, equation (12).**
"From the entry at (30th Dec) we can see that
π^{2p}/(2(2p+1)) = Σ_{r=1}^{p} [(−1)^{r+1} π^{2(p−r)} ^{2p}P_{2r−1} (1 − 1/2^{2r−1}) S_{2r}] … (12)."

A recurrence that gives `S_{2p}` from `S₂, …, S_{2p−2}` (`p = 1`: `S₂ = π²/6`). Classical in substance: it is
the relation between the coefficients of `x/sin x` and of `sin x / x`, and Euler found the values of
`S_{2p}` by recurrences of this kind. I have not seen it in exactly this form.

*Faithfulness: STATEMENT ONLY (the notebook refers to "the entry at (30th Dec)" for the derivation; proved
here from the library's values of `S_{2r}` and an identity among Bernoulli numbers).* -/
theorem equation_12 {p : ℕ} (hp : 1 ≤ p) :
    Real.pi ^ (2 * p) / (2 * (2 * (p : ℝ) + 1))
      = ∑ r ∈ Finset.Ico 1 (p + 1), (-1 : ℝ) ^ (r + 1) * Real.pi ^ (2 * (p - r))
          * ((2 * p).descFactorial (2 * r - 1) : ℝ) * (1 - 1 / 2 ^ (2 * r - 1)) * S (2 * r) := by
  have hid := bernoulli_identity hp
  have hterm : ∀ r ∈ Finset.Ico 1 (p + 1), (-1 : ℝ) ^ (r + 1) * Real.pi ^ (2 * (p - r))
          * ((2 * p).descFactorial (2 * r - 1) : ℝ) * (1 - 1 / 2 ^ (2 * r - 1)) * S (2 * r)
        = Real.pi ^ (2 * p) / (2 * (2 * (p : ℝ) + 1))
          * (((2 * p + 1).choose (2 * r) : ℝ) * (2 ^ (2 * r) - 2) * ((bernoulli (2 * r) : ℚ) : ℝ)) := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_Ico.mp hr
    rw [S_even (by omega)]
    have h1 := Nat.factorial_mul_descFactorial (show 2 * r - 1 ≤ 2 * p by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show 2 * r ≤ 2 * p + 1 by omega)
    rw [show 2 * p + 1 - 2 * r = 2 * p - (2 * r - 1) by omega] at h2
    have h3 : (2 * p + 1).factorial = (2 * p + 1) * (2 * p).factorial := Nat.factorial_succ _
    have h1' : ((2 * p - (2 * r - 1)).factorial : ℝ) * ((2 * p).descFactorial (2 * r - 1) : ℝ)
        = ((2 * p).factorial : ℝ) := by exact_mod_cast h1
    have h2' : ((2 * p + 1).choose (2 * r) : ℝ) * ((2 * r).factorial : ℝ)
        * ((2 * p - (2 * r - 1)).factorial : ℝ) = (2 * (p : ℝ) + 1) * ((2 * p).factorial : ℝ) := by
      have := congrArg (Nat.cast : ℕ → ℝ) (h2.trans h3)
      push_cast at this
      exact this
    have hpi : Real.pi ^ (2 * (p - r)) * Real.pi ^ (2 * r) = Real.pi ^ (2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    have hpow : (2 : ℝ) ^ (2 * r) = 2 * 2 ^ (2 * r - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hsign : (-1 : ℝ) ^ (r + 1) * (-1) ^ (r + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have hA : ((2 * p - (2 * r - 1)).factorial : ℝ) ≠ 0 := by positivity
    have hR : ((2 * r).factorial : ℝ) ≠ 0 := by positivity
    have hu : (2 : ℝ) ^ (2 * r - 1) ≠ 0 := by positivity
    have hp1 : (2 * (p : ℝ) + 1) ≠ 0 := by positivity
    have hD : ((2 * p).descFactorial (2 * r - 1) : ℝ)
        = ((2 * p).factorial : ℝ) / ((2 * p - (2 * r - 1)).factorial : ℝ) := by
      rw [eq_div_iff hA, mul_comm]
      exact h1'
    have hC : ((2 * p + 1).choose (2 * r) : ℝ) = (2 * (p : ℝ) + 1) * ((2 * p).factorial : ℝ)
        / (((2 * r).factorial : ℝ) * ((2 * p - (2 * r - 1)).factorial : ℝ)) := by
      rw [eq_div_iff (mul_ne_zero hR hA), ← mul_assoc]
      exact h2'
    rw [hD, hC, hpow, ← hpi]
    calc (-1 : ℝ) ^ (r + 1) * Real.pi ^ (2 * (p - r))
          * (((2 * p).factorial : ℝ) / ((2 * p - (2 * r - 1)).factorial : ℝ))
          * (1 - 1 / 2 ^ (2 * r - 1))
          * ((-1) ^ (r + 1) * 2 ^ (2 * r - 1) * Real.pi ^ (2 * r) * ((bernoulli (2 * r) : ℚ) : ℝ)
            / ((2 * r).factorial : ℝ))
        = ((-1 : ℝ) ^ (r + 1) * (-1) ^ (r + 1)) * (Real.pi ^ (2 * (p - r))
          * (((2 * p).factorial : ℝ) / ((2 * p - (2 * r - 1)).factorial : ℝ))
          * (1 - 1 / 2 ^ (2 * r - 1))
          * (2 ^ (2 * r - 1) * Real.pi ^ (2 * r) * ((bernoulli (2 * r) : ℚ) : ℝ)
            / ((2 * r).factorial : ℝ))) := by ring
      _ = _ := by
        rw [hsign, one_mul]
        field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum : ∑ r ∈ Finset.Ico 1 (p + 1), (((2 * p + 1).choose (2 * r) : ℝ) * (2 ^ (2 * r) - 2)
      * ((bernoulli (2 * r) : ℚ) : ℝ)) = 1 := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    have := congrArg (fun q : ℚ => (q : ℝ)) hid
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat,
      Rat.cast_one] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 1 + j = j + 1 by ring]
  rw [hsum, mul_one]

/-- **Notebook lines 4655–4656.** "We can easily prove by induction that S_{2p} is of the form π^{2p}/a_p,
p ≥ 1": `S_{2p}` is a rational multiple of `π^{2p}`.

Euler (1735, 1740).

*Faithfulness: STATEMENT ONLY (the induction through (12) is sound: (12) gives `S_{2p}` from the earlier ones
with rational coefficients; it is not carried out here, the value is the library's).* -/
theorem S_even_rational {p : ℕ} (hp : 1 ≤ p) : ∃ q : ℚ, S (2 * p) = (q : ℝ) * Real.pi ^ (2 * p) := by
  refine ⟨(-1) ^ (p + 1) * 2 ^ (2 * p - 1) * bernoulli (2 * p) / (2 * p).factorial, ?_⟩
  rw [S_even (by omega)]
  push_cast
  ring

/-- **Notebook lines 4657–4658, equation (13) (scan).** "Then (12) becomes 1/(2(2p+1)) = Σ_{r=1}^{p}
[(−1)^{r+1} ^{2p}P_{2r−1} (1 − 1/2^{2r−1}) (1/a_r)] … (13)", with `1/a_r = S_{2r}/π^{2r}` written `c r`.

*Faithfulness: FAITHFUL ((12) divided by `π^{2p}`).* -/
theorem equation_13 {p : ℕ} (hp : 1 ≤ p) :
    1 / (2 * (2 * (p : ℝ) + 1))
      = ∑ r ∈ Finset.Ico 1 (p + 1), (-1 : ℝ) ^ (r + 1) * ((2 * p).descFactorial (2 * r - 1) : ℝ)
          * (1 - 1 / 2 ^ (2 * r - 1)) * (S (2 * r) / Real.pi ^ (2 * r)) := by
  have h := equation_12 hp
  have hpi : Real.pi ^ (2 * p) ≠ 0 := by positivity
  have e : (1 : ℝ) / (2 * (2 * (p : ℝ) + 1))
      = Real.pi ^ (2 * p) / (2 * (2 * (p : ℝ) + 1)) / Real.pi ^ (2 * p) := by
    field_simp
  rw [e, h, Finset.sum_div]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨hr1, hr2⟩ := Finset.mem_Ico.mp hr
  have hsplit : Real.pi ^ (2 * p) = Real.pi ^ (2 * (p - r)) * Real.pi ^ (2 * r) := by
    rw [← pow_add]
    congr 1
    omega
  have h1 : Real.pi ^ (2 * (p - r)) ≠ 0 := by positivity
  have h2 : Real.pi ^ (2 * r) ≠ 0 := by positivity
  rw [hsplit]
  field_simp

/-- **Notebook lines 4660–4662 (scan).** "By using this formula, we can determine a_p when a_{p−1}, a_{p−2}, …,
a₁ are known. for e.g. → a₁ = 6, a₂ = 90, a₃ = 945 etc." With `c_r = 1/a_r`: any numbers that satisfy (13)
for `p = 1, 2, 3` are `c₁ = 1/6`, `c₂ = 1/90`, `c₃ = 1/945`.

(So `S₂ = π²/6`, `S₄ = π⁴/90`, `S₆ = π⁶/945`: Euler's values.)

*Faithfulness: FAITHFUL (the three equations solved in turn).* -/
theorem a_values (c : ℕ → ℚ)
    (h : ∀ p ∈ ({1, 2, 3} : Finset ℕ), 1 / (2 * (2 * (p : ℚ) + 1))
      = ∑ r ∈ Finset.Ico 1 (p + 1), (-1 : ℚ) ^ (r + 1) * ((2 * p).descFactorial (2 * r - 1) : ℚ)
          * (1 - 1 / 2 ^ (2 * r - 1)) * c r) :
    c 1 = 1 / 6 ∧ c 2 = 1 / 90 ∧ c 3 = 1 / 945 := by
  have h1 := h 1 (by simp)
  have h2 := h 2 (by simp)
  have h3 := h 3 (by simp)
  have I1 : (Finset.Ico 1 (1 + 1) : Finset ℕ) = {1} := by decide
  have I2 : (Finset.Ico 1 (2 + 1) : Finset ℕ) = {1, 2} := by decide
  have I3 : (Finset.Ico 1 (3 + 1) : Finset ℕ) = {1, 2, 3} := by decide
  rw [I1] at h1
  rw [I2] at h2
  rw [I3] at h3
  norm_num [Nat.descFactorial] at h1 h2 h3
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Notebook lines 4674–4678, equation (15) (scan).** "Let (1/a_r)(1 − 1/2^{2r−1}) = b_r. Then, from (13), we
have Σ_{r=1}^{p} (−1)^{r+1} b_r/(2(p−r)+1)! = 1/(2·(2p+1)!) … (15)."

*Faithfulness: FAITHFUL ((13) divided by `(2p)!`).* -/
theorem equation_15 {p : ℕ} (c : ℕ → ℝ)
    (h13 : 1 / (2 * (2 * (p : ℝ) + 1))
      = ∑ r ∈ Finset.Ico 1 (p + 1), (-1 : ℝ) ^ (r + 1) * ((2 * p).descFactorial (2 * r - 1) : ℝ)
          * (1 - 1 / 2 ^ (2 * r - 1)) * c r) :
    ∑ r ∈ Finset.Ico 1 (p + 1), (-1 : ℝ) ^ (r + 1) * (c r * (1 - 1 / 2 ^ (2 * r - 1)))
        / ((2 * (p - r) + 1).factorial : ℝ)
      = 1 / (2 * ((2 * p + 1).factorial : ℝ)) := by
  have hF : ((2 * p).factorial : ℝ) ≠ 0 := by positivity
  have e : (1 : ℝ) / (2 * ((2 * p + 1).factorial : ℝ))
      = 1 / (2 * (2 * (p : ℝ) + 1)) / ((2 * p).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  rw [e, h13, Finset.sum_div]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨hr1, hr2⟩ := Finset.mem_Ico.mp hr
  have h1 := Nat.factorial_mul_descFactorial (show 2 * r - 1 ≤ 2 * p by omega)
  rw [show 2 * p - (2 * r - 1) = 2 * (p - r) + 1 by omega] at h1
  have h1' : ((2 * (p - r) + 1).factorial : ℝ) * ((2 * p).descFactorial (2 * r - 1) : ℝ)
      = ((2 * p).factorial : ℝ) := by exact_mod_cast h1
  have hA : ((2 * (p - r) + 1).factorial : ℝ) ≠ 0 := by positivity
  have hD : ((2 * p).descFactorial (2 * r - 1) : ℝ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1'
    exact hF h1'.symm
  rw [← h1']
  field_simp

/-- **Notebook line 4678 (scan).** "∴ Σ_{n=1}^{∞} 1/n^{2p} = π^{2p} b_p (2^{2p−1}/(2^{2p−1} − 1)) where b_p is
given by (15)": undoing `b_p = (1/a_p)(1 − 1/2^{2p−1})`.

*Faithfulness: FAITHFUL.* -/
theorem S_from_b {p : ℕ} (hp : 1 ≤ p) :
    S (2 * p) = Real.pi ^ (2 * p) * ((S (2 * p) / Real.pi ^ (2 * p)) * (1 - 1 / 2 ^ (2 * p - 1)))
      * (2 ^ (2 * p - 1) / (2 ^ (2 * p - 1) - 1)) := by
  have hpi : Real.pi ^ (2 * p) ≠ 0 := by positivity
  have hu : (2 : ℝ) ^ (2 * p - 1) ≠ 0 := by positivity
  have hu1 : (2 : ℝ) ^ (2 * p - 1) - 1 ≠ 0 := by
    have : (2 : ℝ) ^ 1 ≤ 2 ^ (2 * p - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  field_simp

/-! ## Equation (14) (lines 4663–4673; `page105.jpg`)

"Also, from (4) on that page, π^m/2^{m+1} = Σ_{r=0}^{(m−1)/2} (−1)^r ᵐP_{2r} π^{m−1−2r} Σ_{n=0}^{∞}
(−1)ⁿ/(2n+1)^{2r+1} … (14). From (14) we can find Σ_{n=0}^{∞} (−1)ⁿ/(2n+1)ᵖ where p is odd."

A recurrence for the alternating sums over the odd numbers (the values `β(2r+1)` of Dirichlet's beta function;
Euler). The two cases the library reaches are checked: both are right. -/

/-- **Notebook lines 4671–4673 (scan).** "e.g., Putting m = 1, we get Σ (−1)ⁿ/(2n+1) = 1 − 1/3 + 1/5 − 1/7 + …
= π/4." (14) with `m = 1` is this statement itself.

Leibniz's series (Mādhava, 14th century; Leibniz 1674).

*Faithfulness: STATEMENT ONLY (the library's proof).* -/
theorem equation_14_m_one :
    Tendsto (fun k => ∑ i ∈ range k, (-1 : ℝ) ^ i / (2 * i + 1)) atTop (𝓝 (Real.pi / 4)) :=
  Real.tendsto_sum_pi_div_four

/-- (14) with `m = 3` reads `π³/2⁴ = π²·β(1) − ³P₂·β(3)`. With `β(1) = π/4` and `β(3) = π³/32` (the library's
`hasSum_L_function_mod_four_eval_three`) it is correct. A check; the notebook does not work this case. -/
theorem equation_14_m_three_check :
    Real.pi ^ 3 / 2 ^ (3 + 1)
      = ((3 : ℕ).descFactorial 0 : ℝ) * Real.pi ^ 2 * (Real.pi / 4)
        - ((3 : ℕ).descFactorial 2 : ℝ) * Real.pi ^ 0 * (Real.pi ^ 3 / 32) := by
  norm_num [Nat.descFactorial]
  ring

end Rediscovery.V3.ZetaSeries4070
