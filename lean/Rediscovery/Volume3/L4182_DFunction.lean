import Mathlib

/-!
# Volume 3, lines 4727–4802: the function `D(m, n)` and the powers of `S_p`

Notebook: `diary/volume_3/advanced_mathematics.md` lines 4727–4802. Scans: `diary3/page106.jpg` (the
definition, at the foot of the right-hand page, Saturday 4 September 1999; read).

> Defⁿ: Define a function `D(m, n)` such that `D(m, n) = Σ_{d|n} D(m−1, d)` and `D(0, n) = 1 ∀ n ∈ N`.
> Theorem: `(S_p)ᵐ = Σ_{n=1}^{∞} D(m−1, n)/nᵖ`.

So `D(1, n)` is the number of factors of `n` (the notebook's marginal note), and in general `D(m, n)` is the
number of ways of writing `n` as an ordered product of `m + 1` factors: the **generalized divisor function**
`d_{m+1}(n)` (Piltz, 1881), the coefficient of `1/nˢ` in `ζ(s)^{m+1}`. In the library's terms `D(m, ·)` is the
`(m+1)`-th power of the arithmetic function `ζ` under Dirichlet multiplication (`D_eq_zeta_pow`).

All of the section is correct. The proofs lean on three facts that are used without proof: that the product
of two series `Σ a_n/nᵖ` may be rearranged by `n = n₁n₂`; that such a series determines its coefficients
("equating coefficients on 1/nᵖ"); and that the divisor sum of a multiplicative function is
multiplicative.

| Notebook | Meaning | Lean |
|---|---|---|
| `D(m, n)` | as defined | `D m n` |
| `d\|n` | `d` is a factor of `n` | `d ∈ n.divisors` |
| `S_p` | `ζ(p)` | `riemannZeta s` |
| `Σ a_n/nᵖ` | Dirichlet series | `LSeries a s` |
| `^{q+m}C_m` | binomial coefficient | `(q + m).choose m` |
-/

namespace Rediscovery.V3.DFunction4182

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

/-- **Notebook lines 4727–4730 (scan).** "Defⁿ: Define a function D(m, n) such that
D(m, n) = Σ_{d|n} D(m−1, d) and D(0, n) = 1 ∀ n ∈ N." -/
def D : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, n => ∑ d ∈ n.divisors, D m d

@[simp] theorem D_zero (n : ℕ) : D 0 n = 1 := by simp [D]

theorem D_succ (m n : ℕ) : D (m + 1) n = ∑ d ∈ n.divisors, D m d := by simp [D]

/-- **The first line of `page107.jpg`**. "Thus D(1, n) = Σ_{d|n} (1) = d(n) = no. of factors of n." -/
theorem D_one (n : ℕ) : D 1 n = n.divisors.card := by
  simp [D_succ]

/-- In modern terms: `D(m, ·)` is the `(m+1)`-th power of `ζ` under Dirichlet multiplication (for `n ≥ 1`).
A bridge to the library. -/
theorem D_eq_zeta_pow (m : ℕ) {n : ℕ} (hn : n ≠ 0) : D m n = (ζ ^ (m + 1)) n := by
  induction m generalizing n with
  | zero => simp [zeta_apply_ne hn]
  | succ m ih =>
    rw [D_succ, pow_succ, mul_zeta_apply]
    exact Finset.sum_congr rfl fun d hd => ih (Nat.pos_of_mem_divisors hd).ne'

/-! ## The theorem (lines 4735–4757) -/

/-- The powers of `ζ` as complex-valued arithmetic functions: their series converge for `re s > 1` and have
the sum `ζ(s)ᵐ`. The induction is the notebook's: "(S_p)^{m+1} = S_pᵐ · S_p = Σ D(m−1, n)/nᵖ · Σ 1/nᵖ
= Σ_{n₁} Σ_{n₂} D(m−1, n₁)/(n₁n₂)ᵖ; let n = n₁n₂ … ∴ RHS = Σ_n (1/nᵖ) Σ_{n₁|n} D(m−1, n₁)". The rearrangement of
the double series by `n = n₁n₂` is the library's theorem on the product of two Dirichlet series (it needs
absolute convergence, which the notebook does not mention). -/
theorem zeta_pow_series {s : ℂ} (hs : 1 < s.re) (m : ℕ) :
    LSeriesSummable (fun n => ((ζ : ArithmeticFunction ℂ) ^ (m + 1)) n) s ∧
      LSeries (fun n => ((ζ : ArithmeticFunction ℂ) ^ (m + 1)) n) s = riemannZeta s ^ (m + 1) := by
  have h1 : LSeriesSummable (fun n => (ζ : ArithmeticFunction ℂ) n) s := by
    have := LSeriesSummable_zeta_iff.mpr hs
    refine (LSeriesSummable_congr s ?_).mp this
    intro n _
    simp
  have h2 : LSeries (fun n => (ζ : ArithmeticFunction ℂ) n) s = riemannZeta s := by
    rw [← LSeries_zeta_eq_riemannZeta hs]
    refine LSeries_congr (fun {n} _ => ?_) s
    simp
  induction m with
  | zero =>
    simp only [zero_add, pow_one]
    exact ⟨h1, h2⟩
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [pow_succ ((ζ : ArithmeticFunction ℂ)) (m + 1)]
    refine ⟨LSeriesSummable_mul ih1 h1, ?_⟩
    rw [LSeries_mul' ih1 h1, ih2, h2]
    ring

/-- **Notebook lines 4735–4757, the theorem.** "(S_p)ᵐ = Σ_{n=1}^{∞} D(m−1, n)/nᵖ. Proof: We will prove this by
induction. Case for m = 1 is clear. … Hence result is true for m + 1. Hence proved by MI."

Stated for a complex `s` with real part above 1 (so for every real `p > 1`), with `m` written `m + 1`.

Classical: `ζ(s)ᵏ = Σ d_k(n)/nˢ` (Dirichlet for `k = 2`; Piltz 1881 in general).

*Faithfulness: FAITHFUL, DETAIL ADDED (the notebook's induction; the rearrangement of the product of two
series is the library's theorem).* -/
theorem theorem_powers {s : ℂ} (hs : 1 < s.re) (m : ℕ) :
    LSeries (fun n => (D m n : ℂ)) s = riemannZeta s ^ (m + 1) := by
  rw [← (zeta_pow_series hs m).2]
  refine LSeries_congr (fun {n} hn => ?_) s
  rw [D_eq_zeta_pow m hn]
  have : ((ζ ^ (m + 1) : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) = (ζ : ArithmeticFunction ℂ) ^ (m + 1) := by
    induction m with
    | zero => simp
    | succ k ihk => rw [pow_succ, natCoe_mul, ihk, ← pow_succ]
  rw [← this]
  simp

/-! ## Results (1), (2), (3) and the product formula (lines 4759–4802) -/

/-- **Notebook lines 4759–4768, Result (1).** "D(m, n) = Σ_{d|n} D(m−r, d) D(r−1, n/d) where 1 ≤ r ≤ m. Proof:
We've S_pᵐ = S_p^{m−r} · S_pʳ … ∴ D(m−1, n) = Σ_{d|n} D(m−r−1, d) D(r−1, n/d) (Equating coefficients on 1/nᵖ).
Finally replacing m−1 by m we get the result."

*Faithfulness: GAP FILLED. "Equating coefficients" assumes that a series `Σ a_n/nᵖ` determines its
coefficients, which is true but is not shown. It is avoided here: the identity is `ζ^{m+1} = ζ^{m−r+1} ζ^{r}`
for Dirichlet multiplication, the algebra behind the notebook's product of series.* -/
theorem result_1 {m r n : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) (hn : n ≠ 0) :
    D m n = ∑ d ∈ n.divisors, D (m - r) d * D (r - 1) (n / d) := by
  rw [D_eq_zeta_pow m hn, show m + 1 = (m - r + 1) + (r - 1 + 1) by omega, pow_add,
    ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun d e =>
      (ζ ^ (m - r + 1)) d * (ζ ^ (r - 1 + 1)) e)]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have hnd : n / d ≠ 0 := by
    have hdvd := Nat.dvd_of_mem_divisors hd
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero hd0)).ne'
  rw [D_eq_zeta_pow _ hd0, D_eq_zeta_pow _ hnd]

/-- **Notebook lines 4769–4778, Result (2).** "D(m, n) is multiplicative ∀ m ∈ N i.e.
D(m, n₁)·D(m, n₂) = D(m, n₁n₂) provided gcd(n₁, n₂) = 1. Since D(1, n) is known to be multiplicative and
D(m, n) = Σ_{d|n} D(m−1, d) then result follows from induction."

*Faithfulness: FAITHFUL, DETAIL ADDED (the induction needs that the divisor sum of a multiplicative
function is multiplicative; the notebook does not say so; from the library).* -/
theorem result_2 (m : ℕ) {n₁ n₂ : ℕ} (h1 : n₁ ≠ 0) (h2 : n₂ ≠ 0) (hco : Nat.Coprime n₁ n₂) :
    D m (n₁ * n₂) = D m n₁ * D m n₂ := by
  have hmult : IsMultiplicative (ζ ^ (m + 1)) := isMultiplicative_zeta.pow
  rw [D_eq_zeta_pow m (mul_ne_zero h1 h2), D_eq_zeta_pow m h1, D_eq_zeta_pow m h2]
  exact hmult.map_mul_of_coprime hco

/-- **Notebook lines 4785–4787 and 4797–4800 (marked ★; as the page has them).** "∴ D(m+1, n) = Σ_{k=0}^{q}
^{k+m}C_m = ^{q+m+1}C_{m+1} ★" and "★ Proof: By induction, Let Σ_{k=0}^{q−1} ^{k+m}C_m = ^{q+m}C_{m+1} ∴
Σ_{k=0}^{q} ^{k+m}C_m = ^{q+m}C_{m+1} + ^{q+m}C_m = ^{q+m+1}C_{m+1}. Hence proved."

Classical (the "hockey stick" identity; Pascal).

*Faithfulness: FAITHFUL (induction on `q` with Pascal's rule, as written).* -/
theorem star (m q : ℕ) : ∑ k ∈ range (q + 1), (k + m).choose m = (q + m + 1).choose (m + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih, show q + 1 + m + 1 = (q + m + 1) + 1 by ring,
      Nat.choose_succ_succ (q + m + 1) m, show q + 1 + m = q + m + 1 by ring, add_comm]

/-- **Notebook lines 4779–4787, Result (3).** "If n = p^q, p is prime. Then D(m, n) = ^{q+m}C_m. Proof: Result
is clear for m = 1; let for m ∈ N this is true ∴ D(m+1, n) = Σ_{d|n} D(m, d). Now, if d|n then d = pᵏ,
k = 0, 1, …, q ∴ D(m+1, n) = Σ_{k=0}^{q} ^{k+m}C_m = ^{q+m+1}C_{m+1} ★. Hence the result."

*Faithfulness: FAITHFUL (the induction on `m` of the page, started at `m = 0`).* -/
theorem result_3 {p : ℕ} (hp : p.Prime) (m q : ℕ) : D m (p ^ q) = (q + m).choose m := by
  induction m generalizing q with
  | zero => simp
  | succ m ih =>
    rw [D_succ, Nat.sum_divisors_prime_pow hp]
    simp only [ih]
    rw [star, show q + (m + 1) = q + m + 1 by ring]

/-- **Notebook lines 4792–4796, the closing theorem.** "If n = p₁^{q₁} … p_r^{q_r} then
D(m, n) = Π_{k=1}^{r} ^{q_k+m}C_m. The proof follows directly from results (2) and (3)."

Classical: `d_{m+1}(n) = Π ^{q_k+m}C_m`.

*Faithfulness: FAITHFUL.* -/
theorem theorem_product (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    D m n = n.factorization.prod fun _ q => (q + m).choose m := by
  have hmult : IsMultiplicative (ζ ^ (m + 1)) := isMultiplicative_zeta.pow
  rw [D_eq_zeta_pow m hn, hmult.multiplicative_factorization _ hn]
  refine Finsupp.prod_congr fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
  rw [← D_eq_zeta_pow m (pow_ne_zero _ hpp.ne_zero), result_3 hpp]

/-- Examples: `D(1, 12) = 6` (the factors 1, 2, 3, 4, 6, 12); `D(2, 12) = ⁴C₂·³C₂ = 6·3 = 18`, the number of
ways of writing 12 as an ordered product of three factors. -/
example : D 1 12 = 6 ∧ D 2 12 = 18 := by
  refine ⟨by decide, by decide⟩

end Rediscovery.V3.DFunction4182
