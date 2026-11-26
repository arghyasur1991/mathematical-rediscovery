import Rediscovery.Volume1.Ch2_Sec1_Theorem1

/-!
# Volume 1: shared definitions

The diary's own functions, defined the way the diary defines them, with the few basic facts every later
section needs. Diary: `diary/volume_1/math_research_diary.md`, §2.3 (lines 292–304).

| Diary | Meaning | Lean |
|---|---|---|
| `R_n` (for fixed `m`, `P`) | `ᵐⁿR_P`, the remainder of `mⁿ` on division by `P` | `Rn m P n` |
| `ᵐN_P`, the "n-function" | the least `n > 0` with `ᵐⁿR_P = 1` | `nFn m P` |
| `ᵐS_P`, the "R-series" | `{R_1, R_2, …, R_n}` with `n = ᵐN_P` | `RSeries m P` |

The n-function is what is now called the multiplicative order of `m` modulo `P` (`nFn_eq_orderOf`).
-/

namespace Rediscovery.V1

open Rediscovery.V1.Ch2

/-- **Diary line 297.** `R_n = ᵐⁿR_P`: the remainder of `mⁿ` on division by `P`. -/
def Rn (m P n : ℕ) : ℕ := m ^ n % P

/-- **Diary line 294, the n-function `ᵐN_P`.** "A no. n such that 0 < n ≤ P−1, ᵐⁿR_P = 1 and ᵐᵏR_P ≠ 1
where k < n." Defined as the least such `n`; it is `0` if no power of `m` leaves remainder 1. -/
noncomputable def nFn (m P : ℕ) : ℕ := sInf {n : ℕ | 0 < n ∧ m ^ n % P = 1}

/-- **Diary lines 303–304, the R-series `ᵐS_P = {R_1, …, R_n}`**, as a list in the diary's order. -/
noncomputable def RSeries (m P : ℕ) : List ℕ := (List.range (nFn m P)).map fun i => Rn m P (i + 1)

theorem nFn_set_nonempty {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) :
    {n : ℕ | 0 < n ∧ m ^ n % P = 1}.Nonempty := by
  obtain ⟨d, hd0, -, hd⟩ := exists_pow_mod_eq_one hP hm
  exact ⟨d, hd0, hd⟩

/-- The n-function is positive (for `P` prime not dividing `m`). -/
theorem nFn_pos {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) : 0 < nFn m P :=
  (Nat.sInf_mem (nFn_set_nonempty hP hm)).1

/-- `m ^ (ᵐN_P)` leaves remainder 1. -/
theorem pow_nFn_mod {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) : m ^ nFn m P % P = 1 :=
  (Nat.sInf_mem (nFn_set_nonempty hP hm)).2

/-- No smaller positive power leaves remainder 1. -/
theorem pow_mod_ne_one_of_lt_nFn {m P k : ℕ} (hk0 : 0 < k) (hk : k < nFn m P) : m ^ k % P ≠ 1 :=
  fun h => Nat.notMem_of_lt_sInf hk ⟨hk0, h⟩

/-- The n-function is at most any positive exponent that gives remainder 1. -/
theorem nFn_le {m P k : ℕ} (hk0 : 0 < k) (hk : m ^ k % P = 1) : nFn m P ≤ k :=
  Nat.sInf_le ⟨hk0, hk⟩

/-- **Diary line 294: `0 < n ≤ P − 1`.** -/
theorem nFn_le_pred {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) : nFn m P ≤ P - 1 := by
  obtain ⟨d, hd0, hd, h⟩ := exists_pow_mod_eq_one hP hm
  exact (nFn_le hd0 h).trans hd

/-- **Diary line 296: "We have already seen that ᵐN_P = F(P−1)".** It rests on the gap in Theorem 1
(`Ch2.least_period_dvd`), which is filled from the library. -/
theorem nFn_dvd_pred {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) : nFn m P ∣ P - 1 :=
  least_period_dvd hP hm (nFn_pos hP hm) (pow_nFn_mod hP hm)
    (fun _ hk0 hk => pow_mod_ne_one_of_lt_nFn hk0 hk)

/-- The n-function is the multiplicative order of `m` in the integers mod `P`. -/
theorem nFn_eq_orderOf {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) :
    nFn m P = orderOf (m : ZMod P) := by
  symm
  rw [orderOf_eq_iff (nFn_pos hP hm)]
  exact ⟨(zmod_pow_eq_one_iff hP m _).mpr (pow_nFn_mod hP hm),
    fun k hk hk0 hk1 => pow_mod_ne_one_of_lt_nFn hk0 hk ((zmod_pow_eq_one_iff hP m k).mp hk1)⟩

end Rediscovery.V1
