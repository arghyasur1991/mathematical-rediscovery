import Mathlib
import Rediscovery.Volume1.Ch2_Sec8_9_PrimesOfForm

/-!
# Volume 2, lines 590–730: "A very important theorem" on `4k + 1 = m² + n²`

Notebook: `diary/volume_2/raw_research_notebook.md` lines 590–730.

Line 591 is "If 4k+1 = ₂T² = m² + n²", where `₂T²` is the notebook's sign for a sum of two squares, and lines
599–600 cite "₂T²/₂T² is also a ₂T²". Line 686 is "l = mt + n(tn−1)/m" and `t = n^(C_m − 1) R_m`, as used
here.

What the passage does. Let `4k + 1 = m² + n²` with `m`, `n` relatively prime (the alternative proofs use
that `4k + 1` is prime). Then:

1. (lines 591–624) for every `p` there is a `q` with `|q| ≤ 2k` and `4k + 1` a factor of `p² + q²`. The
   proof writes `p = mx + ny`, `q = my − nx`, so that `p² + q² = (m² + n²)(x² + y²)`; solves for `x`, `y`
   with a free whole number `t`; finds `q = pl − t(4k+1)` with `l = mk₂ − nk₁` (where `mk₁ + nk₂ = 1`), and
   `4k + 1` a factor of `1 + l²`; and picks `t` to bring `q` into the range. In modern terms `l` is a
   square root of `−1` modulo `4k + 1`, and `q ≡ pl`.
2. (lines 626–631) it follows that `4k + 1` is a factor of `(1 + 1/2² + 1/3² + … + 1/(2k)²)·((2k)!)²`,
   by pairing each `1/p²` with its `1/q²`.
3. (lines 638–666) two more proofs that `q` is "distinct".
4. (lines 668–682) an aside on `P = F(a² + b² + c²)`.
5. (lines 684–715) a formula for `l` from `m`, `n` with the coprime tendency `C_m` of Volume 1, and the
   cofactor `(1 + l²)/(4k+1)` as a sum of two squares.
6. (lines 719–730) how to find `b` from `a` and `l` so that `P = F(a² + b²)`.

| Notebook | Meaning | Lean |
|---|---|---|
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `m → n ∈ P` | `m` and `n` are relatively prime | `m * k₁ + n * k₂ = 1`, or `Nat.Coprime` |
| `l` | a number with `4k + 1 = F(1 + l²)` | `l` |
| `C_m` | coprime tendency of `m` (Volume 1, Chapter 4; Euler's totient) | `Rediscovery.V1.Ch4.C m` |
| `ᵃR_P` | remainder of `a` on division by `P` | `a % P` |
| `[x]` | whole part of `x` | `/` on whole numbers |
-/

namespace Rediscovery.V2.TwoSquares

open Rediscovery.V1

/-! ## 1. The theorem (lines 591–624) -/

/-- **Notebook lines 603–605.** "p² + q² = (4k+1)(x² + y²) = (m² + n²)(x² + y²) = (mx + ny)² + (my − nx)²."
Known as the Brahmagupta–Fibonacci identity (Diophantus; Brahmagupta, 7th century).

*Faithfulness: FAITHFUL.* -/
theorem two_squares_product (m n x y : ℤ) :
    (m ^ 2 + n ^ 2) * (x ^ 2 + y ^ 2) = (m * x + n * y) ^ 2 + (m * y - n * x) ^ 2 := by
  ring

/-- **Notebook lines 608–612.** "By solving for x and y, we get x = k₁p + nt, y = k₂p − mt, where
mk₁ + nk₂ = 1, and t is any integer": these `x`, `y` satisfy `mx + ny = p`.

*Faithfulness: FAITHFUL.* -/
theorem solve_xy (m n k₁ k₂ p t : ℤ) (hb : m * k₁ + n * k₂ = 1) :
    m * (k₁ * p + n * t) + n * (k₂ * p - m * t) = p := by
  linear_combination p * hb

/-- The other half of "solving for x and y" (not spelled out in the notebook): every solution of
`mx + ny = p` in whole numbers has that form, with `t = k₂x − k₁y`. -/
theorem solve_xy_complete (m n k₁ k₂ p x y : ℤ) (hb : m * k₁ + n * k₂ = 1) (h : m * x + n * y = p) :
    ∃ t, x = k₁ * p + n * t ∧ y = k₂ * p - m * t :=
  ⟨k₂ * x - k₁ * y, by linear_combination (-x) * hb + k₁ * h,
    by linear_combination (-y) * hb + k₂ * h⟩

/-- **Notebook lines 614–618.** "q = my − nx = m(k₂p − mt) − n(k₁p + nt) = p(mk₂ − nk₁) − t(m² + n²)
= pl − t(4k+1)", with `l = mk₂ − nk₁`.

*Faithfulness: FAITHFUL.* -/
theorem q_formula (m n k₁ k₂ p t : ℤ) :
    m * (k₂ * p - m * t) - n * (k₁ * p + n * t) = p * (m * k₂ - n * k₁) - t * (m ^ 2 + n ^ 2) := by
  ring

/-- **Notebook line 618.** "where 4k+1 = F(1 + l²)": for `l = mk₂ − nk₁` and `mk₁ + nk₂ = 1`,
`1 + l² = (m² + n²)(k₁² + k₂²)`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook states the divisibility; the identity behind it is
supplied.* -/
theorem one_add_l_sq (m n k₁ k₂ : ℤ) (hb : m * k₁ + n * k₂ = 1) :
    1 + (m * k₂ - n * k₁) ^ 2 = (m ^ 2 + n ^ 2) * (k₁ ^ 2 + k₂ ^ 2) := by
  have h : (1 : ℤ) = (m * k₁ + n * k₂) ^ 2 := by rw [hb]; ring
  linear_combination h

/-- **Notebook lines 619–623.** "∴ −2k ≤ pl − t(4k+1) ≤ 2k ⇒ (pl − 2k)/(4k+1) ≤ t ≤ (pl + 2k)/(4k+1). As
[the difference] = 4k/(4k+1) < 1 ∴ there will be only [one] t satisfying the condition": at most one `t`.

*Faithfulness: FAITHFUL.* -/
theorem t_unique (k : ℕ) (c t t' : ℤ) (h : |c - t * (4 * k + 1)| ≤ 2 * k)
    (h' : |c - t' * (4 * k + 1)| ≤ 2 * k) : t = t' := by
  by_contra hne
  have h1 : 1 ≤ |t - t'| := Int.one_le_abs (sub_ne_zero.mpr hne)
  rw [abs_le] at h h'
  rcases abs_cases (t - t') with ⟨he, _⟩ | ⟨he, _⟩ <;> nlinarith

/-- **Notebook lines 619–623, the other half.** There *is* such a `t`. The notebook's interval argument
shows there is at most one; that there is at least one is not argued. It is true because the `4k + 1`
consecutive numbers `c − 2k, …, c + 2k` contain exactly one multiple of `4k + 1`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the existence of `t`).* -/
theorem t_exists (k : ℕ) (c : ℤ) : ∃ t : ℤ, |c - t * (4 * k + 1)| ≤ 2 * k := by
  have hP : (0 : ℤ) < 4 * k + 1 := by positivity
  refine ⟨(c + 2 * k) / (4 * k + 1), ?_⟩
  have h1 := Int.emod_nonneg (c + 2 * k) hP.ne'
  have h2 := Int.emod_lt_of_pos (c + 2 * k) hP
  have h3 := Int.emod_add_mul_ediv (c + 2 * k) (4 * k + 1)
  rw [abs_le]
  constructor <;> nlinarith

/-- **Notebook lines 591–597, "A very important theorem".** "If 4k+1 = m² + n², then for every integer p …
there's a[n] integer q, where |q| ≤ 2k, such that 4k+1 = F(p² + q²)." Here `m`, `n` are relatively prime,
`mk₁ + nk₂ = 1`.

In modern terms: `−1` is a square modulo a sum of two coprime squares, so `p² + q² ≡ 0` can be solved for
`q`, and `q` can be taken between `−2k` and `2k`. Known (Euler). The notebook's route to it, through
`p = mx + ny`, `q = my − nx`, is its own.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's construction, step by step: `x = k₁p + nt`,
`y = k₂p − mt`, `q = my − nx = pl − t(4k+1)`, `p² + q² = (m² + n²)(x² + y²)`, and `t` chosen to bring `q`
into the range (its existence is the detail added).* -/
theorem very_important_theorem (k : ℕ) (m n k₁ k₂ : ℤ) (hP : (4 * k + 1 : ℤ) = m ^ 2 + n ^ 2)
    (hb : m * k₁ + n * k₂ = 1) (p : ℤ) :
    ∃ q : ℤ, |q| ≤ 2 * k ∧ (4 * k + 1 : ℤ) ∣ p ^ 2 + q ^ 2 := by
  obtain ⟨t, ht⟩ := t_exists k (p * (m * k₂ - n * k₁))
  refine ⟨p * (m * k₂ - n * k₁) - t * (4 * k + 1), ht, ?_⟩
  -- "p = mx + ny, q = my − nx"
  have hp : m * (k₁ * p + n * t) + n * (k₂ * p - m * t) = p := solve_xy m n k₁ k₂ p t hb
  have hq : p * (m * k₂ - n * k₁) - t * (4 * k + 1)
      = m * (k₂ * p - m * t) - n * (k₁ * p + n * t) := by
    rw [hP, q_formula]
  -- "p² + q² = (m² + n²)(x² + y²)"
  have hsum : p ^ 2 + (p * (m * k₂ - n * k₁) - t * (4 * k + 1)) ^ 2
      = (m ^ 2 + n ^ 2) * ((k₁ * p + n * t) ^ 2 + (k₂ * p - m * t) ^ 2) := by
    rw [hq, two_squares_product, hp]
  rw [hsum, ← hP]
  exact dvd_mul_right _ _

/-! ## 3. "q is distinct" (lines 622–624 and 638–666) -/

/-- **Notebook lines 638–654, "Alternative Proof of q to be distinct", 1).** "Let us assume, if possible for
p₁ ≠ p₂ … p₁l − t₁(4k+1) = p₂l − t₂(4k+1) ⇒ l(p₂ − p₁) = (4k+1)(t₂ − t₁) … since both l and Δp are less than
4k+1, 4k+1 ≠ F(lΔp) … which is contrary to our assumption": two different `p` in the range cannot give the
same `q = pl − t(4k+1)`. Uses that `4k + 1` is prime.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's core step is "`4k+1` is not a factor of `l·Δp`"; it
then expresses the contradiction through an inequality between `Δp/Δt` and `(4k+1)/l` that does not follow
as written. Here the contradiction is the direct one: `(4k+1)(t₂ − t₁) = l·Δp` would make `4k + 1` a factor
of `l·Δp`.* -/
theorem alternative_proof_1 {P k : ℕ} (hprime : P.Prime) (hPk : P = 4 * k + 1) (l : ℤ)
    (hl : (P : ℤ) ∣ 1 + l ^ 2) (p₁ p₂ t₁ t₂ : ℤ) (h₁ : |p₁| ≤ 2 * k) (h₂ : |p₂| ≤ 2 * k)
    (h : p₁ * l - t₁ * P = p₂ * l - t₂ * P) : p₁ = p₂ := by
  have hPint : Prime (P : ℤ) := Nat.prime_iff_prime_int.mp hprime
  -- "l(p₂ − p₁) = (4k+1)(t₂ − t₁)"
  have hdvd : (P : ℤ) ∣ l * (p₂ - p₁) := ⟨t₂ - t₁, by linear_combination -h⟩
  -- P is not a factor of l, because it is a factor of 1 + l²
  have hnl : ¬ (P : ℤ) ∣ l := by
    intro hdl
    have h1 : (P : ℤ) ∣ 1 := by
      have h2 : (P : ℤ) ∣ l ^ 2 := Dvd.dvd.pow hdl (by norm_num)
      exact (Int.dvd_add_left h2).mp hl
    exact hPint.not_dvd_one h1
  -- so it is a factor of p₂ − p₁, which is smaller than P in absolute value
  have hd2 : (P : ℤ) ∣ p₂ - p₁ := (hPint.dvd_or_dvd hdvd).resolve_left hnl
  have hlt : |p₂ - p₁| < (P : ℤ) := by
    rw [abs_le] at h₁ h₂
    rw [abs_lt, hPk]
    push_cast
    constructor <;> linarith
  have := Int.eq_zero_of_abs_lt_dvd hd2 hlt
  linarith

/-- **Notebook lines 656–666, "Alternative Proof", 2).** "If 4k+1 = F(p₁² + q²) = F(p₂² + q²)
⇒ 4k+1 = F(p₁² − p₂²) = F((p₁+p₂)(p₁−p₂)). Now, (p₁, p₂) < 4k+1 ∴ 4k+1 ≠ F(p₁−p₂) ⇒ 4k+1 = F(p₁+p₂)
⇒ p₁+p₂ > 4k+1. As such atleast one of them must be greater than 2k, which is contrary to the condition."
For `p₁`, `p₂` between 1 and `2k`: the same `q` belongs to only one `p`. Uses that `4k + 1` is prime.

*Faithfulness: FAITHFUL. (The notebook's "p₁+p₂ > 4k+1" should be "≥"; and the argument is for positive
`p₁`, `p₂`. For `p₂ = −p₁` the sum is 0, a multiple of `4k + 1`: see `q_unique_up_to_sign`.)* -/
theorem alternative_proof_2 {P k : ℕ} (hprime : P.Prime) (hPk : P = 4 * k + 1) (p₁ p₂ q : ℤ)
    (h₁ : 0 < p₁) (h₁' : p₁ ≤ 2 * k) (h₂ : 0 < p₂) (h₂' : p₂ ≤ 2 * k)
    (hd₁ : (P : ℤ) ∣ p₁ ^ 2 + q ^ 2) (hd₂ : (P : ℤ) ∣ p₂ ^ 2 + q ^ 2) : p₁ = p₂ := by
  have hPint : Prime (P : ℤ) := Nat.prime_iff_prime_int.mp hprime
  -- "4k+1 = F(p₁² − p₂²) = F((p₁+p₂)(p₁−p₂))"
  have hdvd : (P : ℤ) ∣ (p₁ + p₂) * (p₁ - p₂) := by
    have h := dvd_sub hd₁ hd₂
    rwa [show p₁ ^ 2 + q ^ 2 - (p₂ ^ 2 + q ^ 2) = (p₁ + p₂) * (p₁ - p₂) by ring] at h
  have hPk' : (P : ℤ) = 4 * k + 1 := by rw [hPk]; push_cast; ring
  rcases hPint.dvd_or_dvd hdvd with hs | hs
  · -- "⇒ p₁ + p₂ ≥ 4k+1 … contrary to the condition"
    have := Int.le_of_dvd (by linarith) hs
    linarith
  · have hlt : |p₁ - p₂| < (P : ℤ) := by
      rw [abs_lt, hPk']
      constructor <;> linarith
    have := Int.eq_zero_of_abs_lt_dvd hs hlt
    linarith

/-- **"q is distinct", what is true.** For a given `q`, the `p` with `|p| ≤ 2k` and `4k + 1 = F(p² + q²)` is
unique up to sign. -/
theorem q_unique_up_to_sign {P k : ℕ} (hprime : P.Prime) (hPk : P = 4 * k + 1) (p₁ p₂ q : ℤ)
    (h₁ : |p₁| ≤ 2 * k) (h₂ : |p₂| ≤ 2 * k)
    (hd₁ : (P : ℤ) ∣ p₁ ^ 2 + q ^ 2) (hd₂ : (P : ℤ) ∣ p₂ ^ 2 + q ^ 2) : p₁ = p₂ ∨ p₁ = -p₂ := by
  have hPint : Prime (P : ℤ) := Nat.prime_iff_prime_int.mp hprime
  have hdvd : (P : ℤ) ∣ (p₁ + p₂) * (p₁ - p₂) := by
    have h := dvd_sub hd₁ hd₂
    rwa [show p₁ ^ 2 + q ^ 2 - (p₂ ^ 2 + q ^ 2) = (p₁ + p₂) * (p₁ - p₂) by ring] at h
  have hPk' : (P : ℤ) = 4 * k + 1 := by rw [hPk]; push_cast; ring
  rw [abs_le] at h₁ h₂
  rcases hPint.dvd_or_dvd hdvd with hs | hs
  · right
    have hlt : |p₁ + p₂| < (P : ℤ) := by
      rw [abs_lt, hPk']
      constructor <;> linarith
    have := Int.eq_zero_of_abs_lt_dvd hs hlt
    linarith
  · left
    have hlt : |p₁ - p₂| < (P : ℤ) := by
      rw [abs_lt, hPk']
      constructor <;> linarith
    have := Int.eq_zero_of_abs_lt_dvd hs hlt
    linarith

/-- **Notebook lines 593 and 622–624: "there's a distinct integer q … Hence q is distinct."** As stated
(one `q` with `|q| ≤ 2k` for each `p`), the uniqueness is false: with `q`, `−q` also serves. For
`4k + 1 = 5` and `p = 1` both `q = 2` and `q = −2` give `1 + 4 = 5`. What the first proof shows is that `t`
is unique once `l` is fixed; replacing `l` by `−l` gives `−q`.

*Faithfulness: CORRECTED (unique up to sign; see `q_unique_up_to_sign`).* -/
theorem q_not_unique :
    (5 : ℤ) ∣ 1 ^ 2 + 2 ^ 2 ∧ (5 : ℤ) ∣ 1 ^ 2 + (-2) ^ 2 ∧ |(2 : ℤ)| ≤ 2 * 1 ∧ |(-2 : ℤ)| ≤ 2 * 1 ∧
      (2 : ℤ) ≠ -2 := by
  decide

/-! ## 6. Finding `b` from `a` and `l` (lines 719–730; placed here because part 2 uses it) -/

/-- **Notebook lines 729–730.** "b = ᵃˡR_P or P − ᵃˡR_P, whichever is lesser": the partner of `a`. -/
def partner (P l a : ℕ) : ℕ := min ((a * l) % P) (P - (a * l) % P)

/-- If `b` is `al` or `−al` modulo `P`, and `P` is a factor of `1 + l²`, then `P` is a factor of
`a² + b²`. -/
theorem dvd_sq_add_sq {P l a b : ℕ} (hl : P ∣ 1 + l ^ 2)
    (hb : (b : ZMod P) = (a : ZMod P) * l ∨ (b : ZMod P) = -((a : ZMod P) * l)) : P ∣ a ^ 2 + b ^ 2 := by
  have hl' : (1 : ZMod P) + (l : ZMod P) ^ 2 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (1 + l ^ 2) P).mpr hl
    exact_mod_cast this
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rcases hb with h | h <;> rw [h] <;> linear_combination (a : ZMod P) ^ 2 * hl'

/-- **Notebook lines 722–730.** "Let P = F(1 + l²) ⇒ P = F(a² + a²l²) … ∴ b = Pk − al, where
k = [al/P] + 1 … In other words, b = ᵃˡR_P or P − ᵃˡR_P, whichever is lesser": for `P = 4k + 1` a factor of
`1 + l²`, the number `b` so found satisfies `P = F(a² + b²)` and `0 ≤ b ≤ (P−1)/2`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook derives `b = Pk − al` from the factor `al + b` and then
states the rule in words; the rule is verified here (both remainders are `±al` modulo `P`, and the smaller
is at most `2k`).* -/
theorem partner_spec {P k l : ℕ} (hPk : P = 4 * k + 1) (hl : P ∣ 1 + l ^ 2) (a : ℕ) :
    P ∣ a ^ 2 + partner P l a ^ 2 ∧ partner P l a ≤ 2 * k := by
  have hPpos : 0 < P := by omega
  have hr : (a * l) % P < P := Nat.mod_lt _ hPpos
  constructor
  · apply dvd_sq_add_sq hl
    rcases min_choice ((a * l) % P) (P - (a * l) % P) with h | h
    · left
      rw [partner, h, ZMod.natCast_mod]
      push_cast
      ring
    · right
      rw [partner, h, Nat.cast_sub hr.le, ZMod.natCast_self, ZMod.natCast_mod]
      push_cast
      ring
  · rw [partner]
    rcases Nat.lt_or_ge ((a * l) % P) (2 * k + 1) with h | h
    · exact (min_le_left _ _).trans (by omega)
    · exact (min_le_right _ _).trans (by omega)

/-- **Notebook lines 722–724.** "P = F(a² + a²l²) = F((al)² − b²) ⇒ P = F((al + b)(al − b)) ∴ Let al + b = Pk":
if `P` is prime, a factor of `1 + l²` and of `a² + b²`, then `P` is a factor of `al + b` or of `al − b`.

*Faithfulness: FAITHFUL, DETAIL ADDED (that a prime factor of a product is a factor of one of the two;
the notebook takes the first case).* -/
theorem dvd_al_add_or_sub {P : ℕ} (hprime : P.Prime) (l a b : ℤ) (hl : (P : ℤ) ∣ 1 + l ^ 2)
    (hab : (P : ℤ) ∣ a ^ 2 + b ^ 2) : (P : ℤ) ∣ a * l + b ∨ (P : ℤ) ∣ a * l - b := by
  have hPint : Prime (P : ℤ) := Nat.prime_iff_prime_int.mp hprime
  apply hPint.dvd_or_dvd
  -- (al)² − b² = a²(1 + l²) − (a² + b²)
  have h : (a * l + b) * (a * l - b) = a ^ 2 * (1 + l ^ 2) - (a ^ 2 + b ^ 2) := by ring
  rw [h]
  exact dvd_sub (Dvd.dvd.mul_left hl _) hab

/-! ## 2. The corollary on `1 + 1/2² + … + 1/(2k)²` (lines 626–631) -/

/-- For a prime `P = 4k + 1` and `1 ≤ a ≤ 2k`, the partner is again between 1 and `2k`. -/
theorem partner_mem {P k l : ℕ} (hprime : P.Prime) (hPk : P = 4 * k + 1) (hl : P ∣ 1 + l ^ 2) {a : ℕ}
    (ha : a ∈ Finset.Icc 1 (2 * k)) : partner P l a ∈ Finset.Icc 1 (2 * k) := by
  obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
  refine Finset.mem_Icc.mpr ⟨?_, (partner_spec hPk hl a).2⟩
  -- the partner is not 0: P is a factor neither of a nor of l
  have hna : ¬ P ∣ a := fun h => by
    have := Nat.le_of_dvd (by omega) h
    omega
  have hnl : ¬ P ∣ l := fun h => by
    have h2 : P ∣ l ^ 2 := Dvd.dvd.pow h (by norm_num)
    have h1 : P ∣ 1 := (Nat.dvd_add_left h2).mp hl
    exact hprime.one_lt.ne' (Nat.dvd_one.mp h1)
  have hmod : (a * l) % P ≠ 0 := fun h =>
    (hprime.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h)).elim hna hnl
  have hr : (a * l) % P < P := Nat.mod_lt _ (by omega)
  rw [partner]
  exact Nat.one_le_iff_ne_zero.mpr (by
    rcases min_choice ((a * l) % P) (P - (a * l) % P) with h | h <;> rw [h] <;> omega)

/-- The partner of the partner is the number itself ("q is distinct", in the form of the second
alternative proof). -/
theorem partner_partner {P k l : ℕ} (hprime : P.Prime) (hPk : P = 4 * k + 1) (hl : P ∣ 1 + l ^ 2) {a : ℕ}
    (ha : a ∈ Finset.Icc 1 (2 * k)) : partner P l (partner P l a) = a := by
  have hb := partner_mem hprime hPk hl ha
  have hc := partner_mem hprime hPk hl hb
  obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hc1, hc2⟩ := Finset.mem_Icc.mp hc
  have h1 := (partner_spec hPk hl a).1
  have h2 := (partner_spec hPk hl (partner P l a)).1
  have e := alternative_proof_2 hprime hPk (partner P l (partner P l a) : ℤ) (a : ℤ) (partner P l a : ℤ)
    (by exact_mod_cast hc1) (by exact_mod_cast hc2) (by exact_mod_cast ha1) (by exact_mod_cast ha2)
    (by
      have := Int.natCast_dvd_natCast.mpr h2
      push_cast at this
      rw [add_comm]
      exact this)
    (by
      have := Int.natCast_dvd_natCast.mpr h1
      push_cast at this
      exact this)
  exact_mod_cast e

/-- **Notebook lines 626–631, in the integers modulo `P`.** "This theorem also follows that
4k+1 = F((1 + 1/2² + 1/3² + … + 1/(2k)²)·(2k!)²). As … there always exists a pair, say 1/p² and 1/q², which
add up to a multiple of (4k+1) according to the above theorem." The sum of the `1/j²`, `j = 1, …, 2k`, is 0
modulo `P`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's pairing. Three things are needed for the pairs to
exhaust the sum and are supplied: the partner `q` of `p` lies in the same range, is different from `p`,
and has `p` as its own partner (this last is the uniqueness of the alternative proof 2).* -/
theorem sum_inv_sq_zmod {P k l : ℕ} (hprime : P.Prime) (hPk : P = 4 * k + 1) (hl : P ∣ 1 + l ^ 2) :
    ∑ j ∈ Finset.Icc 1 (2 * k), ((j : ZMod P)⁻¹) ^ 2 = 0 := by
  have := Fact.mk hprime
  have hne : ∀ j ∈ Finset.Icc 1 (2 * k), (j : ZMod P) ≠ 0 := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  refine Finset.sum_involution (fun j _ => partner P l j) ?_ ?_ ?_ ?_
  · -- 1/p² + 1/q² is a multiple of P
    intro j hj
    have hj0 := hne j hj
    have hb0 := hne _ (partner_mem hprime hPk hl hj)
    have hsum : ((j : ZMod P)) ^ 2 + ((partner P l j : ℕ) : ZMod P) ^ 2 = 0 := by
      have := (ZMod.natCast_eq_zero_iff _ P).mpr (partner_spec hPk hl j).1
      exact_mod_cast this
    field_simp
    linear_combination hsum
  · -- the partner of p is not p
    intro j hj _ heq
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    have hd := (partner_spec hPk hl j).1
    rw [heq] at hd
    have hd2 : P ∣ 2 * j ^ 2 := by rwa [two_mul]
    rcases hprime.dvd_mul.mp hd2 with h | h
    · have := Nat.le_of_dvd (by norm_num) h
      omega
    · have := Nat.le_of_dvd (by omega) (hprime.dvd_of_dvd_pow h)
      omega
  · intro j hj
    exact partner_mem hprime hPk hl hj
  · intro j hj
    exact partner_partner hprime hPk hl hj

/-- **Notebook lines 626–627, in whole numbers.** "4k+1 = F((1 + 1/2² + 1/3² + … + 1/(2k)²)·(2k!)²)": `P` is a
factor of `((2k)!/1)² + ((2k)!/2)² + … + ((2k)!/2k)²`. Known: it is a case of Wolstenholme's congruence
(1862), `1 + 1/2² + … + 1/(p−1)² ≡ 0 (mod p)`, here for the first half of the sum and a prime
`p = 4k + 1`; the proof by pairing `p` with `±pl` is the notebook's.

*Faithfulness: FAITHFUL, DETAIL ADDED, as `sum_inv_sq_zmod`.* -/
theorem sum_inv_sq {P k l : ℕ} (hprime : P.Prime) (hPk : P = 4 * k + 1) (hl : P ∣ 1 + l ^ 2) :
    P ∣ ∑ j ∈ Finset.Icc 1 (2 * k), ((2 * k).factorial / j) ^ 2 := by
  have := Fact.mk hprime
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have hterm : ∀ j ∈ Finset.Icc 1 (2 * k),
      (((2 * k).factorial / j : ℕ) : ZMod P) ^ 2
        = ((2 * k).factorial : ZMod P) ^ 2 * ((j : ZMod P)⁻¹) ^ 2 := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    have hj0 : (j : ZMod P) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hmul : (((2 * k).factorial / j : ℕ) : ZMod P) * (j : ZMod P) = ((2 * k).factorial : ZMod P) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.dvd_factorial (by omega) h2)]
    rw [← hmul]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_inv_sq_zmod hprime hPk hl, mul_zero]

/-! ## 4. An aside on three squares (lines 668–682) -/

/-- **Notebook lines 668–682.** "If P = F(a² + b² + c²) and P = F((a⁶ − b⁶)/(a² − b²)) … ⇒ P = F(a⁴ + b⁴ + a²b²).
Similarly P = F(a⁴ + c⁴ + a²c²) = F(b⁴ + c⁴ + b²c²) = F(2(a⁴+b⁴+c⁴) + a²b² + b²c² + a²c²) …(i).
Now P = F(a² + b² + c²) = F(a²b² + b⁴ + b²c²) = F(a²c² + b²c² + c⁴) [= F(a⁴ + a²b² + a²c²)]
= F(a⁴+b⁴+c⁴ + 2(a²b² + b²c² + a²c²)) …(ii). Multiplying (ii) by 2 and [subtracting] (i) from that we get
P = F(3(a²b² + b²c² + a²c²)) = F(a²b² + b²c² + a²c²), if P > 3." (`(a⁶ − b⁶)/(a² − b²) = a⁴ + a²b² + b⁴`.)

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's steps. "Similarly" needs
`a⁴ + a²c² + c⁴ = a⁴ + a²b² + b⁴ + (c² − b²)(a² + b² + c²)`, which is supplied; "if P > 3" is used as "P is
a prime other than 3".* -/
theorem three_squares {P : ℕ} (hprime : P.Prime) (h3 : P ≠ 3) (a b c : ℤ)
    (h1 : (P : ℤ) ∣ a ^ 2 + b ^ 2 + c ^ 2) (h2 : (P : ℤ) ∣ a ^ 4 + b ^ 4 + a ^ 2 * b ^ 2) :
    (P : ℤ) ∣ a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + a ^ 2 * c ^ 2 := by
  have hPint : Prime (P : ℤ) := Nat.prime_iff_prime_int.mp hprime
  -- "Similarly"
  have h2ac : (P : ℤ) ∣ a ^ 4 + c ^ 4 + a ^ 2 * c ^ 2 := by
    have e : a ^ 4 + c ^ 4 + a ^ 2 * c ^ 2
        = (a ^ 4 + b ^ 4 + a ^ 2 * b ^ 2) + (c ^ 2 - b ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2) := by ring
    rw [e]
    exact dvd_add h2 (Dvd.dvd.mul_left h1 _)
  have h2bc : (P : ℤ) ∣ b ^ 4 + c ^ 4 + b ^ 2 * c ^ 2 := by
    have e : b ^ 4 + c ^ 4 + b ^ 2 * c ^ 2
        = (a ^ 4 + b ^ 4 + a ^ 2 * b ^ 2) + (c ^ 2 - a ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2) := by ring
    rw [e]
    exact dvd_add h2 (Dvd.dvd.mul_left h1 _)
  -- (i)
  have hi : (P : ℤ) ∣ 2 * (a ^ 4 + b ^ 4 + c ^ 4) + a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + a ^ 2 * c ^ 2 := by
    have e : 2 * (a ^ 4 + b ^ 4 + c ^ 4) + a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + a ^ 2 * c ^ 2
        = (a ^ 4 + b ^ 4 + a ^ 2 * b ^ 2) + (a ^ 4 + c ^ 4 + a ^ 2 * c ^ 2)
          + (b ^ 4 + c ^ 4 + b ^ 2 * c ^ 2) := by ring
    rw [e]
    exact dvd_add (dvd_add h2 h2ac) h2bc
  -- (ii): the sum of a², b², c² times (a² + b² + c²)
  have hii : (P : ℤ) ∣ a ^ 4 + b ^ 4 + c ^ 4 + 2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + a ^ 2 * c ^ 2) := by
    have e : a ^ 4 + b ^ 4 + c ^ 4 + 2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + a ^ 2 * c ^ 2)
        = (a ^ 2 + b ^ 2 + c ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2) := by ring
    rw [e]
    exact Dvd.dvd.mul_left h1 _
  -- "Multiplying (ii) by 2 and subtracting (i)"
  have h3' : (P : ℤ) ∣ 3 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + a ^ 2 * c ^ 2) := by
    have e : 3 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + a ^ 2 * c ^ 2)
        = 2 * (a ^ 4 + b ^ 4 + c ^ 4 + 2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + a ^ 2 * c ^ 2))
          - (2 * (a ^ 4 + b ^ 4 + c ^ 4) + a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + a ^ 2 * c ^ 2) := by ring
    rw [e]
    exact dvd_sub (Dvd.dvd.mul_left hii _) hi
  -- "if P > 3"
  rcases hPint.dvd_or_dvd h3' with h | h
  · exfalso
    have h' : P ∣ 3 := by exact_mod_cast h
    exact h3 ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).mp h')
  · exact h

/-! ## 5. A formula for `l` (lines 684–715) -/

/-- **Notebook lines 693–696: `t`.** "∴ t = n^{C_m − 1} R_m": the remainder `t` of `n^{C_m − 1}` on division by
`m` satisfies `tn ≡ 1` modulo `m`, by Euler's theorem (`C_m` is the coprime tendency of Volume 1, Chapter 4;
`euler_theorem` is Volume 1, §2.9, where the proof has a gap filled from the library). This makes
`n(tn − 1)/m` a whole number.

*Faithfulness: FAITHFUL. The notebook's choice of `t`, with Volume 1's Euler theorem.* -/
theorem t_inverse {m n : ℕ} (hm : 1 < m) (hcop : Nat.Coprime n m) :
    (m : ℤ) ∣ ((n ^ (Ch4.C m - 1) % m : ℕ) : ℤ) * n - 1 := by
  have hC : 0 < Ch4.C m := by
    rw [Ch4.C_eq_totient]
    exact Nat.totient_pos.mpr (by omega)
  have h1 : n ^ Ch4.C m ≡ 1 [MOD m] := by
    have h := Ch2.euler_theorem hm hcop
    have hpos : 1 ≤ n ^ Ch4.C m := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (by
      rintro rfl
      rw [Nat.coprime_zero_left] at hcop
      omega))
    exact ((Nat.modEq_iff_dvd' hpos).mpr h).symm
  have h2 : (n ^ (Ch4.C m - 1) % m) * n ≡ 1 [MOD m] := by
    have e : n ^ Ch4.C m = n ^ (Ch4.C m - 1) * n := by
      rw [← pow_succ, Nat.sub_add_cancel hC]
    rw [e] at h1
    exact ((Nat.mod_modEq _ _).mul_right n).trans h1
  have h3 := (Nat.modEq_iff_dvd.mp h2.symm)
  push_cast at h3 ⊢
  exact h3

/-- **Notebook line 697.** "or t = n^{N_m − 1} R_m": the same with any exponent `N ≥ 1` for which `n^N` leaves
remainder 1 on division by `m`, in particular the n-function `N_m` of Volume 1 (the order of `n` modulo `m`).

*Faithfulness: FAITHFUL.* -/
theorem t_inverse_of_pow {m n N : ℕ} (hN : 0 < N) (h : n ^ N ≡ 1 [MOD m]) :
    (m : ℤ) ∣ ((n ^ (N - 1) % m : ℕ) : ℤ) * n - 1 := by
  have h2 : (n ^ (N - 1) % m) * n ≡ 1 [MOD m] := by
    have e : n ^ N = n ^ (N - 1) * n := by rw [← pow_succ, Nat.sub_add_cancel hN]
    rw [e] at h
    exact ((Nat.mod_modEq _ _).mul_right n).trans h
  have h3 := (Nat.modEq_iff_dvd.mp h2.symm)
  push_cast at h3 ⊢
  exact h3

/-- **Notebook lines 684–696 and 707–712.** "If 4k+1 = m² + n² (m, n relatively prime), then 4k+1 = F(1 + l²),
where l = tm + n(tn − 1)/m … Proof: … Let ml + n = t(4k+1) = t(m² + n²) ⇒ l = (t(m² + n²) − n)/m = tm + n(tn −
1)/m", and "r = (1 + l²)/P = t² + ((tn − 1)/m)²". With `s` for the whole number `(tn − 1)/m`: `l = tm + ns`,
`ml + n = t(m² + n²)`, and `1 + l² = (m² + n²)(t² + s²)`.

*Faithfulness: FAITHFUL. The notebook's `l`; the cofactor is its formula of line 712.* -/
theorem l_formula (m n t s : ℤ) (hs : t * n - 1 = s * m) :
    m * (t * m + n * s) + n = t * (m ^ 2 + n ^ 2) ∧
      1 + (t * m + n * s) ^ 2 = (m ^ 2 + n ^ 2) * (t ^ 2 + s ^ 2) := by
  constructor
  · linear_combination (-n) * hs
  · have h : (1 : ℤ) = (t * n - s * m) ^ 2 := by
      rw [show t * n - s * m = 1 by linarith]
      ring
    linear_combination h

/-- **Notebook lines 689–693: the proof's first steps.** "Let x(4k+1) = 1 + l² ⇒ x(m² + n²)[m²] = m² + (ml)²
⇒ 4k+1 = F((m² + (ml)²) + n² − n²) [= F((ml + n)(ml − n))]": `m²(1 + l²) = (m² + n²) + (ml + n)(ml − n)`,
so if `m² + n²` is a factor of `ml + n` it is a factor of `m²(1 + l²)`, and then (being prime to `m`) of
`1 + l²`.

*Faithfulness: FAITHFUL, DETAIL ADDED (that `m² + n²` is prime to `m`, which the notebook's step from
`m²(1 + l²)` back to `1 + l²` needs).* -/
theorem l_proof_step (m n l : ℤ) (hcop : IsCoprime m n) (h : (m ^ 2 + n ^ 2) ∣ m * l + n) :
    (m ^ 2 + n ^ 2) ∣ 1 + l ^ 2 := by
  have e : m ^ 2 * (1 + l ^ 2) = (m ^ 2 + n ^ 2) + (m * l + n) * (m * l - n) := by ring
  have h1 : (m ^ 2 + n ^ 2) ∣ m ^ 2 * (1 + l ^ 2) := by
    rw [e]
    exact dvd_add (dvd_refl _) (Dvd.dvd.mul_right h _)
  -- m² + n² is prime to m²
  have hc : IsCoprime (m ^ 2 + n ^ 2) (m ^ 2) := by
    have h2 : IsCoprime (n ^ 2) (m ^ 2) := (hcop.symm.pow : IsCoprime (n ^ 2) (m ^ 2))
    have h3 : IsCoprime (n ^ 2 + m ^ 2 * 1) (m ^ 2) := h2.add_mul_left_left 1
    rwa [mul_one, add_comm] at h3
  exact hc.dvd_of_dvd_mul_left h1

/-- **Notebook lines 698–700.** "Again, if N_m is even, ml − n = t(4k+1) ⇒ l = tm + n(tn + 1)/m
⇒ t = n^{(N_m/2) − 1} R_m": the other factor. With a whole number `s = (tn + 1)/m` the formulas hold:

*Faithfulness: FAITHFUL for these identities; the choice of `t` is treated in `half_order` below.* -/
theorem l_formula_minus (m n t s : ℤ) (hs : t * n + 1 = s * m) :
    m * (t * m + n * s) - n = t * (m ^ 2 + n ^ 2) ∧
      1 + (t * m + n * s) ^ 2 = (m ^ 2 + n ^ 2) * (t ^ 2 + s ^ 2) := by
  constructor
  · linear_combination (-n) * hs
  · have h : (1 : ℤ) = (t * n - s * m) ^ 2 := by
      rw [show t * n - s * m = -1 by linarith]
      ring
    linear_combination h

/-- **Notebook lines 698–700: "t = n^{(N_m/2) − 1} R_m".** For this `t` to give `tn ≡ −1` modulo `m` one needs
`n^{N_m/2} ≡ −1` modulo `m`, where `N_m` is the n-function of Volume 1 (the order of `n` modulo `m`). That
holds when `m` is prime, and it is proved here in that case. For a composite `m` it can fail: for `m = 8`,
`n = 3` (so `4k + 1 = 73`), `N_m = 2`, `n^{N_m/2} = 3`, which is not `−1` modulo 8; the rule gives `t = 1`,
and `n(tn + 1)/m = 12/8` is not a whole number.

*Faithfulness: CORRECTED (the condition "m prime", or `n^{N_m/2} ≡ −1`, has to be added).* -/
theorem half_order {m : ℕ} (hm : m.Prime) (x : ZMod m) (hx : x ≠ 0) (he : Even (orderOf x)) :
    x ^ (orderOf x / 2) = -1 := by
  have := Fact.mk hm
  have hpos : 0 < orderOf x := by
    have h := orderOf_pos (Units.mk0 x hx)
    rwa [← orderOf_units, Units.val_mk0] at h
  obtain ⟨c, hc⟩ := he
  have hc0 : 0 < c := by omega
  have hhalf : orderOf x / 2 = c := by omega
  rw [hhalf]
  have hsq : x ^ c * x ^ c = 1 := by
    rw [← pow_add, ← hc, pow_orderOf_eq_one]
  rcases mul_self_eq_one_iff.mp hsq with h | h
  · exact absurd h (pow_ne_one_of_lt_orderOf hc0.ne' (by omega))
  · exact h

/-- The counterexample of `half_order` for a composite `m`: `m = 8`, `n = 3`. -/
theorem half_order_composite :
    orderOf (3 : ZMod 8) = 2 ∧ (3 : ZMod 8) ^ (2 / 2) ≠ -1 ∧ ¬ (8 : ℤ) ∣ 3 * (1 * 3 + 1) ∧
      (73 : ℕ) = 8 ^ 2 + 3 ^ 2 := by
  refine ⟨?_, by decide, by decide, by norm_num⟩
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun j hj hj0 => ?_⟩
  have : j = 1 := by omega
  subst this
  decide

/-- **Notebook lines 704–705.** "Note: If 4k+1 = F(1 + l²) then (4k+1) = F(1 + (4k+1 − l)²)."

*Faithfulness: FAITHFUL (stated without proof; one line).* -/
theorem l_complement (P l : ℤ) (h : P ∣ 1 + l ^ 2) : P ∣ 1 + (P - l) ^ 2 := by
  have e : 1 + (P - l) ^ 2 = (1 + l ^ 2) + P * (P - 2 * l) := by ring
  rw [e]
  exact dvd_add h (dvd_mul_right _ _)

/-- **Notebook lines 714–715.** "If (Pt − u)/m > (P−1)/2, l = P − (Pt − u)/m = (P(m−t) + u)/m
∴ r = (1 + l²)/P = (m−t)² + ((u(m−t) + 1)/m)²." (`u` is the `n` of the lines before; `P = m² + u²`.) With
`s = (tu − 1)/m` as before, the complement `P − l` is `(m−t)m + u(u−s)`, where `u − s = (u(m−t) + 1)/m`, and
`1 + (P − l)² = P((m−t)² + (u−s)²)`.

*Faithfulness: CORRECTED (a sign slip in the notebook).* -/
theorem cofactor_complement (m u t s : ℤ) (hs : t * u - 1 = s * m) :
    (m ^ 2 + u ^ 2) - (t * m + u * s) = (m - t) * m + u * (u - s) ∧
      (u * (m - t) + 1 = (u - s) * m) ∧
      1 + ((m ^ 2 + u ^ 2) - (t * m + u * s)) ^ 2 = (m ^ 2 + u ^ 2) * ((m - t) ^ 2 + (u - s) ^ 2) := by
  refine ⟨by ring, by linear_combination -hs, ?_⟩
  have h : (1 : ℤ) = (t * u - s * m) ^ 2 := by
    rw [show t * u - s * m = 1 by linarith]
    ring
  linear_combination h

/-- The numbers of the check in `cofactor_complement`: `13 = 2² + 3²`, `t = 1`, `l = 5`. -/
theorem example_thirteen :
    (13 : ℤ) = 2 ^ 2 + 3 ^ 2 ∧ (1 : ℤ) + 5 ^ 2 = 13 * (1 ^ 2 + 1 ^ 2) ∧
      (1 : ℤ) + 8 ^ 2 = 13 * (1 ^ 2 + 2 ^ 2) ∧ partner 13 5 1 = 5 ∧ partner 13 5 2 = 3 := by
  decide

end Rediscovery.V2.TwoSquares
