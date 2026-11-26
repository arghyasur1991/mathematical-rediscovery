import Mathlib

/-!
# Volume 3, lines 5030–5081: "Ch-12 contd": the series `T_n = Σ a_m T_{n−m} + c`

Notebook: `diary/volume_3/advanced_mathematics.md` lines 5030–5081. Scans: `diary3/page113.jpg` (right-hand
page, Tuesday 21 September 1999) and `page114.jpg` (Wednesday 22 / Thursday 23 September); both read.

Chapter 12, Part 1 (lines 4197–4257) treated `T_n = Σ_{m=1}^{r} a_m T_{n−m}` with the closed form
`T_n = Σ b_m k_mⁿ`, the `k_m` being the roots of `x^r − a₁x^{r−1} − … − a_r = 0`. Here a constant is added to
the rule. The method: the differences `S_n = T_n − T_{n−1}` obey the rule without the constant; their closed
form is added up; and the result is put back into the rule to fix the remaining constant. The boxed
result (page of Thursday 23):

> `T_n = Σ_{m=1}^{r} c_m K_mⁿ + c/(1 − Σ a_i)`, where the `K_i` are the roots of `x^r − a₁x^{r−1} − … − a_r = 0`.

In modern terms: the general solution of the rule without the constant, plus the constant solution
`c/(1 − Σ a_i)`. It is correct when the roots are different from one another and from 1 (then `Σ a_i ≠ 1`),
which is the case the derivation covers; neither condition is stated here.

The headings "19 Wednesday" … "22 Saturday" stand for Tuesday 21 to Thursday 23 September; six lines of the
page of Wednesday 22 (the substitution, "Let Z_n = … Simplifying, we get …") are missing; lines 5076–5081
repeat the page of Thursday 23; and lines 5038–5042 (the case `k₁ = 1`, the example
`T_n = 2T_{n−1} − T_{n−2} + C`) are on neither photograph, nor on the three that follow, and the planner pages
run on without a gap: as far as can be found they are not the notebook's.

| Notebook | Meaning | Lean |
|---|---|---|
| `T_n = Σ_{m=1}^{r} a_m T_{n−m} + c` | the rule, for `n ≥ r` | `IsSeriesC r a c T` (with `a i` for `a_{i+1}`) |
| `S_n = T_n − T_{n−1}` | the differences | `T (n + 1) - T n` |
| `K_m` | the roots | `K m`, `m` in a finite index set `s` |
| `b_m` | `S_n = Σ b_m K_mⁿ` | `b m` |
| `c_m = b_m K_m/(K_m − 1)` | | `b m * K m / (K m - 1)` |
-/

namespace Rediscovery.V3.SeriesWithConstant4437

open Finset

variable {F : Type*} [Field F]

/-- **Notebook lines 5031–5032 (scan).** "If T_n = Σ_{m=1}^{r} a_m T_{n−m} + c, c is a real constant." -/
def IsSeriesC (r : ℕ) (a : Fin r → F) (c : F) (T : ℕ → F) : Prop :=
  ∀ n, r ≤ n → T n = ∑ i : Fin r, a i * T (n - 1 - i) + c

/-- **Notebook lines 5034–5042 (scan).** "Let T_n = Σ a_m T_{n−m} + c and T_{n−1} = Σ a_m T_{n−m−1} + c ∴ T_n
− T_{n−1} = Σ a_m (T_{n−m} − T_{n−m−1}). Let S_n = T_n − T_{n−1} ∴ S_n = Σ a_m S_{n−m}": the differences obey
the rule without the constant.

*Faithfulness: FAITHFUL.* -/
theorem differences {r : ℕ} {a : Fin r → F} {c : F} {T : ℕ → F} (hT : IsSeriesC r a c T) :
    ∀ n, r ≤ n → T (n + 1) - T n = ∑ i : Fin r, a i * (T (n - 1 - i + 1) - T (n - 1 - i)) := by
  intro n hn
  rw [hT (n + 1) (by omega), hT n hn]
  have e : ∀ i : Fin r, T (n + 1 - 1 - i) = T (n - 1 - i + 1) := by
    intro i
    congr 1
    have := i.isLt
    omega
  simp only [e]
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Notebook lines 5042–5048 (scan of `page114.jpg`), equation (1).** "Closed form of S_n is, as we know S_n
= Σ b_m K_mⁿ ∴ T_n = T_{n−1} + Σ b_m K_mⁿ. Similarly, T_{n−1} = T_{n−2} + Σ b_m K_m^{n−1}; …; T₁ = T₀ + Σ b_m
K_m. Adding, T_n = T₀ + Σ (b_m K_m/(K_m − 1))(K_mⁿ − 1) … (1)."

No `K_m` may be 1 (the notebook divides by `K_m − 1` without saying so).

*Faithfulness: FAITHFUL, DETAIL ADDED (the adding is an induction; each column is a geometric progression).* -/
theorem equation_1 {ι : Type*} {s : Finset ι} {b K : ι → F} {T : ℕ → F} (hK1 : ∀ m ∈ s, K m ≠ 1)
    (hS : ∀ n, T (n + 1) - T n = ∑ m ∈ s, b m * K m ^ (n + 1)) :
    ∀ n, T n = T 0 + ∑ m ∈ s, b m * K m / (K m - 1) * (K m ^ n - 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hS n
    have hstep : ∑ m ∈ s, b m * K m / (K m - 1) * (K m ^ (n + 1) - 1)
        = ∑ m ∈ s, b m * K m / (K m - 1) * (K m ^ n - 1) + ∑ m ∈ s, b m * K m ^ (n + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hne : K m - 1 ≠ 0 := sub_ne_zero.mpr (hK1 m hm)
      field_simp
      ring
    rw [hstep, ← add_assoc, ← ih, ← h]
    ring

/-- **Notebook lines 5066–5081 (scan of `page114.jpg`; boxed).** The page of Wednesday 22 puts (1) into the
rule, and the page of Thursday 23 concludes: "Since this is an identity, the following terms must vanish 1)
a_r + a_{r−1}K_m + … + a₁K_m^{r−1} − K_m^r for m = 1, 2, …, r; 2) (1 − Σ a_i)(T₀ − Σ b_m K_m/(K_m − 1)) − c.
From 1), K_m = root of eqⁿ x^r − a₁x^{r−1} − a₂x^{r−2} − … − a_r = 0. From 2), T₀ = Σ b_m K_m/(K_m − 1) + c/(1
− Σ a_i). ∴ from (i), T_n = T₀ + Σ (b_m K_m/(K_m − 1))(K_mⁿ − 1) = c/(1 − Σ a_i) + Σ (b_m K_m/(K_m − 1)) K_mⁿ.
Putting c_m = b_m K_m/(K_m − 1), we get T_n = Σ_{m=1}^{r} c_m K_mⁿ + c/(1 − Σ a_i)."

Here 1) is a hypothesis (the `K_m` are the roots, as the closed form of `S_n` already supposes), and 2) and
the boxed form are the conclusions; `Σ a_i ≠ 1` is needed for the division.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's "since this is an identity, the following terms must
vanish" is not needed in that generality: with 1) known, the substituted relation is 2) at once. The
substitution is made at `n = r`.* -/
theorem boxed_closed_form {r : ℕ} {a : Fin r → F} {c : F} {T : ℕ → F} (hT : IsSeriesC r a c T)
    {ι : Type*} {s : Finset ι} {b K : ι → F} (hK1 : ∀ m ∈ s, K m ≠ 1)
    (hroot : ∀ m ∈ s, K m ^ r = ∑ i : Fin r, a i * K m ^ (r - 1 - i))
    (hS : ∀ n, T (n + 1) - T n = ∑ m ∈ s, b m * K m ^ (n + 1)) (hsum : ∑ i : Fin r, a i ≠ 1) :
    (∀ n, T n = ∑ m ∈ s, b m * K m / (K m - 1) * K m ^ n + c / (1 - ∑ i : Fin r, a i)) ∧
      T 0 = ∑ m ∈ s, b m * K m / (K m - 1) + c / (1 - ∑ i : Fin r, a i) := by
  -- (1), in the form `T_n = E + Σ c_m K_mⁿ` with `E = T₀ − Σ c_m`
  have h1 := equation_1 hK1 hS
  set E : F := T 0 - ∑ m ∈ s, b m * K m / (K m - 1) with hE
  have hform : ∀ n, T n = E + ∑ m ∈ s, b m * K m / (K m - 1) * K m ^ n := by
    intro n
    rw [h1 n, hE]
    have : ∑ m ∈ s, b m * K m / (K m - 1) * (K m ^ n - 1)
        = ∑ m ∈ s, b m * K m / (K m - 1) * K m ^ n - ∑ m ∈ s, b m * K m / (K m - 1) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [this]
    ring
  -- put it into the rule at `n = r`
  have hr := hT r le_rfl
  rw [hform r] at hr
  simp only [hform] at hr
  have hexp : ∑ i : Fin r, a i * (E + ∑ m ∈ s, b m * K m / (K m - 1) * K m ^ (r - 1 - i))
      = E * ∑ i : Fin r, a i + ∑ m ∈ s, b m * K m / (K m - 1) * K m ^ r := by
    have h2 : ∑ m ∈ s, b m * K m / (K m - 1) * K m ^ r
        = ∑ i : Fin r, ∑ m ∈ s, a i * (b m * K m / (K m - 1) * K m ^ (r - 1 - i)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hroot m hm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, Finset.mul_sum]
    ring
  rw [hexp] at hr
  -- relation 2): `E (1 − Σ a_i) = c`
  have hne : (1 : F) - ∑ i : Fin r, a i ≠ 0 := sub_ne_zero.mpr (Ne.symm hsum)
  have hEval : E = c / (1 - ∑ i : Fin r, a i) := by
    rw [eq_div_iff hne]
    linear_combination hr
  refine ⟨fun n => ?_, ?_⟩
  · rw [hform n, hEval]
    ring
  · rw [← hEval, hE]
    ring

/-- **The boxed form is a solution, whatever the constants `c_m` are** (not in the notebook; the check in the
other direction): if every `K_m` is a root of `x^r = a₁x^{r−1} + … + a_r` and `Σ a_i ≠ 1`, then
`T_n = Σ c_m K_mⁿ + c/(1 − Σ a_i)` obeys `T_n = Σ a_m T_{n−m} + c`. -/
theorem boxed_form_is_solution {r : ℕ} {a : Fin r → F} {c : F} {ι : Type*} {s : Finset ι} {cm K : ι → F}
    (hroot : ∀ m ∈ s, K m ^ r = ∑ i : Fin r, a i * K m ^ (r - 1 - i)) (hsum : ∑ i : Fin r, a i ≠ 1) :
    IsSeriesC r a c fun n => ∑ m ∈ s, cm m * K m ^ n + c / (1 - ∑ i : Fin r, a i) := by
  intro n hn
  have hne : (1 : F) - ∑ i : Fin r, a i ≠ 0 := sub_ne_zero.mpr (Ne.symm hsum)
  -- `Kⁿ = Σ a_i K^{n−1−i}` for `n ≥ r`
  have hpow : ∀ m ∈ s, K m ^ n = ∑ i : Fin r, a i * K m ^ (n - 1 - i) := by
    intro m hm
    have e : K m ^ n = K m ^ (n - r) * K m ^ r := by
      rw [← pow_add]
      congr 1
      omega
    rw [e, hroot m hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := i.isLt
    have e2 : K m ^ (n - 1 - i) = K m ^ (n - r) * K m ^ (r - 1 - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [e2]
    ring
  have h2 : ∑ m ∈ s, cm m * K m ^ n = ∑ i : Fin r, ∑ m ∈ s, a i * (cm m * K m ^ (n - 1 - i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hpow m hm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ i : Fin r, a i * (∑ m ∈ s, cm m * K m ^ (n - 1 - i) + c / (1 - ∑ i : Fin r, a i))
      = ∑ m ∈ s, cm m * K m ^ n + (∑ i : Fin r, a i) * (c / (1 - ∑ i : Fin r, a i)) := by
    rw [h2, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, Finset.mul_sum]
  show ∑ m ∈ s, cm m * K m ^ n + c / (1 - ∑ i : Fin r, a i)
    = ∑ i : Fin r, a i * (∑ m ∈ s, cm m * K m ^ (n - 1 - i) + c / (1 - ∑ i : Fin r, a i)) + c
  rw [h3]
  field_simp
  ring

end Rediscovery.V3.SeriesWithConstant4437
