import Mathlib

/-!
# Volume 3, lines 3671–3684: "Useful Theorem (Not discovered by me): Chinese Remainder Theorem"

Notebook: `diary/volume_3/advanced_mathematics.md` lines 3671–3684. Scan `diary3/page82.jpg` and the top of
its right-hand page.

The notebook marks this as a known theorem and gives no proof; the entry ends "(cont.)".

> If `(m₁, m₂, …, m_r) ∈ Z⁺` and pairwise coprime and `(a₁, a₂, …, a_r) ∈ Z`, then `x ≡ aᵢ (mod mᵢ)`,
> `i = 1, 2, …, r` have common solution given by `x = [Σ_{j=1}^{r} (m/mⱼ)·(m/mⱼ)⁻¹_{mⱼ}·aⱼ] (mod m)`. Here
> `m = m₁m₂…m_r` and `(n)⁻¹_a` denotes a no. `n′` such that `n n′ ≡ 1 (mod a)`.

Known as: the Chinese remainder theorem (Sun Tzu, 3rd–5th century; Qin Jiushao 1247; Gauss 1801, who gives
this formula).

| Notebook | Lean |
|---|---|
| `m/mⱼ` | `∏ k ∈ s.erase j, m k`, the product of the other moduli |
| `(n)⁻¹_a` | a number `inv j` with `(m/mⱼ)·inv j ≡ 1 [ZMOD mⱼ]` |
| `x ≡ aᵢ (mod mᵢ)` | `x ≡ a i [ZMOD m i]` |
-/

namespace Rediscovery.V3.CRT3246

open Finset

/-- **Notebook lines 3673–3684: the formula is a solution.** For moduli `m i` (`i ∈ s`) and numbers `inv j`
with `(m/mⱼ)·inv j ≡ 1 (mod mⱼ)`, the number `x = Σⱼ (m/mⱼ)·inv j·aⱼ` satisfies `x ≡ aᵢ (mod mᵢ)` for every `i`.

For this half the moduli need not be coprime; coprimality is what makes the inverses exist (`exists_inv`).

*Faithfulness: STATEMENT ONLY. The notebook quotes the theorem without proof. Proved directly: modulo `mᵢ`
every term of the sum with `j ≠ i` is 0, and the `i`-th term is `1·aᵢ`.* -/
theorem formula_is_solution {ι : Type*} [DecidableEq ι] (s : Finset ι) (m : ι → ℕ) (a inv : ι → ℤ)
    (hinv : ∀ j ∈ s, ((∏ k ∈ s.erase j, m k : ℕ) : ℤ) * inv j ≡ 1 [ZMOD m j]) :
    ∀ i ∈ s, (∑ j ∈ s, ((∏ k ∈ s.erase j, m k : ℕ) : ℤ) * inv j * a j) ≡ a i [ZMOD m i] := by
  intro i hi
  rw [← Finset.add_sum_erase s _ hi]
  -- the i-th term
  have h1 : ((∏ k ∈ s.erase i, m k : ℕ) : ℤ) * inv i * a i ≡ a i [ZMOD m i] := by
    simpa using (hinv i hi).mul_right (a i)
  -- the other terms are multiples of mᵢ
  have h2 : (∑ j ∈ s.erase i, ((∏ k ∈ s.erase j, m k : ℕ) : ℤ) * inv j * a j) ≡ 0 [ZMOD m i] := by
    rw [Int.modEq_zero_iff_dvd]
    apply Finset.dvd_sum
    intro j hj
    have hne : i ≠ j := fun h => (Finset.mem_erase.mp hj).1 h.symm
    have hd : m i ∣ ∏ k ∈ s.erase j, m k :=
      Finset.dvd_prod_of_mem m (Finset.mem_erase.mpr ⟨hne, hi⟩)
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hd) _) _
  simpa using h1.add h2

/-- **Notebook line 3684: "`(n)⁻¹_a` denotes a no. `n′` such that `n n′ ≡ 1 (mod a)`".** For pairwise coprime
moduli such a number exists for `n = m/mⱼ`, `a = mⱼ`.

*Faithfulness: STATEMENT ONLY (the notebook takes the inverse for granted; Bézout's identity, from the
library).* -/
theorem exists_inv {ι : Type*} [DecidableEq ι] (s : Finset ι) (m : ι → ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j)) :
    ∀ j ∈ s, ∃ y : ℤ, ((∏ k ∈ s.erase j, m k : ℕ) : ℤ) * y ≡ 1 [ZMOD m j] := by
  intro j hj
  have hc : Nat.Coprime (∏ k ∈ s.erase j, m k) (m j) :=
    Nat.Coprime.prod_left fun k hk =>
      hcop k (Finset.mem_of_mem_erase hk) j hj (Finset.ne_of_mem_erase hk)
  exact Int.mod_coprime hc

/-- **The Chinese remainder theorem as quoted**: for pairwise coprime moduli, the congruences `x ≡ aᵢ (mod mᵢ)`
have a common solution, of the form given.

*Faithfulness: STATEMENT ONLY.* -/
theorem chinese_remainder {ι : Type*} [DecidableEq ι] (s : Finset ι) (m : ι → ℕ) (a : ι → ℤ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j)) :
    ∃ inv : ι → ℤ, (∀ j ∈ s, ((∏ k ∈ s.erase j, m k : ℕ) : ℤ) * inv j ≡ 1 [ZMOD m j]) ∧
      ∀ i ∈ s, (∑ j ∈ s, ((∏ k ∈ s.erase j, m k : ℕ) : ℤ) * inv j * a j) ≡ a i [ZMOD m i] := by
  classical
  have h := exists_inv s m hcop
  choose! inv hinv using h
  exact ⟨inv, hinv, formula_is_solution s m a inv hinv⟩

/-- **"… (mod m)", `m = m₁m₂…m_r`**: two common solutions differ by a multiple of the product of the moduli,
so the solution is one residue modulo `m`.

*Faithfulness: STATEMENT ONLY (implied by the notebook's "(mod m)"; from the library).* -/
theorem solution_unique {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j)) {x y : ℤ}
    (h : ∀ i ∈ s, x ≡ y [ZMOD m i]) : x ≡ y [ZMOD ((∏ i ∈ s, m i : ℕ) : ℤ)] := by
  rw [Int.modEq_iff_dvd]
  push_cast
  apply Finset.prod_dvd_of_coprime
  · intro i hi j hj hij
    exact Nat.isCoprime_iff_coprime.mpr (hcop i hi j hj hij)
  · intro i hi
    exact Int.modEq_iff_dvd.mp (h i hi)

/-- A worked instance (Sun Tzu's own): `x ≡ 2 (mod 3)`, `x ≡ 3 (mod 5)`, `x ≡ 2 (mod 7)`. Here `m = 105`,
`m/mⱼ = 35, 21, 15` with inverses `2, 1, 1`, and `x = 35·2·2 + 21·1·3 + 15·1·2 = 233`, which is `23 (mod 105)`. -/
example : (35 * 2 * 2 + 21 * 1 * 3 + 15 * 1 * 2) % 105 = 23 ∧ 23 % 3 = 2 ∧ 23 % 5 = 3 ∧ 23 % 7 = 2 ∧
    35 * 2 % 3 = 1 ∧ 21 * 1 % 5 = 1 ∧ 15 * 1 % 7 = 1 := by decide

end Rediscovery.V3.CRT3246
