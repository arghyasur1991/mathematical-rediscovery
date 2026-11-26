import Mathlib

/-!
# Volume 3, lines 3200–3230: the sum of `⌊n / ∏ ⌊mᵢ` over the solutions of `x₁ + … + x_m = n` is `mⁿ`

Notebook: `diary/volume_3/advanced_mathematics.md` lines 3200–3230. Scan `diary3/page72.jpg` (Wednesday 16 /
Thursday 17 June 1999).

The result is the **multinomial theorem** with every variable equal to 1 (Leibniz, 1695): the multinomial
coefficients of a given degree `n` in `m` variables add up to `mⁿ`. The notebook proves it by induction on the
number of variables `m`, with the binomial theorem as the step. The proof is correct.

| Notebook | Meaning | Lean |
|---|---|---|
| `Σ_{i=1}^{m} xᵢ = n`, "`E(m, n)`" | the equation, in whole numbers `xᵢ ≥ 0` | — |
| "all solutions" `⟨mᵢ⟩` | the `m`-tuples of whole numbers with sum `n` | `Finset.Nat.antidiagonalTuple m n` |
| `⌊n` | `n` factorial | `n !` |
| `ⁿCᵢ` | binomial coefficient | `n.choose i` |
-/

namespace Rediscovery.V3.Multinomial2844

open Nat

/-- **Notebook lines 3217–3220.** "LHS `= Σ_{all sol of E(m+1, n)} ⌊n/(⌊m_{m+1} ∏ ⌊mᵢ) = Σ_{i=0}^{n} (⌊n/⌊i)
Σ_{all sol of E(m, n−i)} 1/∏ ⌊mⱼ`": a solution in `m + 1` unknowns is a value `i` of one unknown together with a
solution of `E(m, n − i)` in the others. (The notebook separates the last unknown; here it is the first, which
makes no difference.)

*Faithfulness: FAITHFUL, DETAIL ADDED (the one-to-one correspondence is written out).* -/
theorem sum_split {M : Type*} [AddCommMonoid M] (m n : ℕ) (g : (Fin (m + 1) → ℕ) → M) :
    ∑ x ∈ Finset.Nat.antidiagonalTuple (m + 1) n, g x =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ y ∈ Finset.Nat.antidiagonalTuple m p.2, g (Fin.cons p.1 y) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨(x 0, n - x 0), Fin.tail x⟩) (fun s => Fin.cons s.1.1 s.2)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have h := Finset.Nat.mem_antidiagonalTuple.mp hx
    rw [Fin.sum_univ_succ] at h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple]
    refine ⟨by omega, ?_⟩
    show ∑ i : Fin m, x i.succ = n - x 0
    omega
  · rintro ⟨p, y⟩ hs
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple] at hs
    simp only [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    omega
  · intro x _
    exact Fin.cons_self_tail x
  · rintro ⟨p, y⟩ hs
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple] at hs
    obtain ⟨p1, p2⟩ := p
    simp only at hs
    simp only [Fin.cons_zero, Fin.tail_cons, Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq, and_true, true_and]
    omega
  · intro x _
    rw [Fin.cons_self_tail]

/-- **Notebook lines 3200–3226.** "Consider the eqⁿ `Σ_{i=1}^{m} xᵢ = n` (`m < n`). Then if `⟨mᵢ⟩` are the solution
of the eqⁿ then `Σ_{all solutions} ⌊n/∏ ⌊mᵢ = mⁿ` … (i)."

The notebook's proof: "Let `P(m)` be (i). We observe that for `m = 1`, `m₁ = n`; no. of solution `= 1`; LHS
`= ⌊n/⌊n = 1 = 1ⁿ` = RHS ∴ `P(1)` is true. Let `P(m)` be true … LHS
`= Σ_{all sol of E(m+1, n)} ⌊n/(⌊m_{m+1} ∏ ⌊mᵢ) = Σ_{i=0}^{n} (⌊n/⌊i) Σ_{all sol of E(m, n−i)} 1/∏ ⌊mⱼ = Σ_{i=0}^{n} (⌊n/(⌊i ⌊(n−i))) Σ ⌊(n−i)/∏ ⌊mⱼ = Σ_{i=0}^{n} ⁿCᵢ m^(n−i)`
(∵ `P(m)` is assumed to be true) `= (m+1)ⁿ` = RHS. Hence `P(m+1)` is also true."

`P(m)` is used for every degree `n − i`, so the induction hypothesis is "for all `n`", as it is here. The
condition `m < n` of the statement is not needed. The induction is started at `m = 0` (no unknowns: one
solution when `n = 0`, none otherwise), which also gives the notebook's `P(1)` (`P_one`).

*Faithfulness: FAITHFUL. Each line of the notebook's chain is a line of the proof.* -/
theorem multinomial_sum (m n : ℕ) :
    ∑ x ∈ Finset.Nat.antidiagonalTuple m n, (n ! : ℚ) / ∏ i, ((x i)! : ℚ) = (m : ℚ) ^ n := by
  induction m generalizing n with
  | zero =>
    rcases n with _ | n
    · simp
    · simp
  | succ m ih =>
    -- one unknown takes the value i = p.1, the others solve E(m, n − i), n − i = p.2
    have step : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ y ∈ Finset.Nat.antidiagonalTuple m p.2,
          (n ! : ℚ) / ∏ i, (((Fin.cons p.1 y : Fin (m + 1) → ℕ) i)! : ℚ) =
        (n.choose p.1 : ℚ) * (m : ℚ) ^ p.2 := by
      intro p hp
      have hpn : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      -- ⌊n/(⌊i ⌊(n−i)) = ⁿCᵢ
      have hc : (n.choose p.1 : ℚ) = (n ! : ℚ) / ((p.1)! * (p.2)!) := by
        rw [← hpn]
        exact Nat.cast_add_choose ℚ
      -- P(m) for the degree n − i
      rw [hc, ← ih p.2, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have h1 : ((p.1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : ((p.2)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h3 : (∏ i, ((y i)! : ℚ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
    rw [sum_split, Finset.sum_congr rfl step]
    -- Σ ⁿCᵢ m^(n−i) = (m+1)ⁿ, the binomial theorem
    have hb := (Commute.all (1 : ℚ) (m : ℚ)).add_pow' n
    push_cast
    rw [add_comm, hb]
    apply Finset.sum_congr rfl
    intro p _
    simp [nsmul_eq_mul]

/-- **Notebook lines 3207–3210**, the base of the notebook's induction. "for `m = 1`, `m₁ = n`. No. of solution
`= 1`. LHS `= ⌊n/⌊n = 1 = 1ⁿ` = RHS ∴ `P(1)` is true."

*Faithfulness: FAITHFUL.* -/
theorem P_one (n : ℕ) :
    ∑ x ∈ Finset.Nat.antidiagonalTuple 1 n, (n ! : ℚ) / ∏ i, ((x i)! : ℚ) = (1 : ℚ) ^ n := by
  have h : ((n ! : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp [h]

/-- **Notebook line 3229, Note 1.** "This is also the no. of ways of distributing [`n`] distinct elements into
`m` groups, a group containing 0 to `n` elements in it": there are `mⁿ` ways of sending `n` different things
into `m` groups.

*Faithfulness: STATEMENT ONLY (a remark; the count of the maps from `n` things to `m` groups).* -/
theorem note_1 (m n : ℕ) : Fintype.card (Fin n → Fin m) = m ^ n := by
  simp

/-- A check on numbers: `n = 3`, `m = 2`. The solutions are `(0,3), (1,2), (2,1), (3,0)` and
`1 + 3 + 3 + 1 = 8 = 2³`. -/
example : (6 / (1 * 6) + 6 / (1 * 2) + 6 / (2 * 1) + 6 / (6 * 1) : ℚ) = 2 ^ 3 := by norm_num

end Rediscovery.V3.Multinomial2844
