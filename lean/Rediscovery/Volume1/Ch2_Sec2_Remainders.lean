import Rediscovery.Volume1.Defs

/-!
# Volume 1, Chapter 2, §2.2: theorems on remainders

Diary: `diary/volume_1/math_research_diary.md` lines 257–290 (pages 8–9), written January 2005.

Diary notation used in this section:

| Diary | Meaning | Lean |
|---|---|---|
| `ᵃR_b` | remainder of `a` on division by `b` | `a % b` |
| `m = aq₁ + r₁` | division with remainder | `m = a * (m / a) + m % a` |
| `P` | a prime number | `P` with `hP : P.Prime` |
| `P ≠ F(m)` | `P` is not a factor of `m` | `¬ P ∣ m` |

A difference of whole numbers can be negative, so the `−` half of the `±` statements is stated in the
integers, with the non-negative remainder (`Int.emod`).
-/

namespace Rediscovery.V1.Ch2

/-! ## Thm (1): remainders of a sum and of a product (pages 8–9) -/

/-- **Diary lines 259–260 and 263–273 (pages 8–9), Thm (1) part (1), the sum.** "If ᵐR_a = r₁ and
ⁿR_a = r₂ (m, n ∈ W) then ⁽ᵐ⁺ⁿ⁾R_a = ⁽ʳ¹⁺ʳ²⁾R_a."

Elementary: addition is compatible with congruence (Gauss, *Disquisitiones Arithmeticae*, 1801).

*Faithfulness: FAITHFUL. Write `m = aq₁ + r₁`, `n = aq₂ + r₂`, add, and drop the multiple of `a`, as
the diary does.* -/
theorem remainder_add {m n a r₁ r₂ : ℕ} (h₁ : m % a = r₁) (h₂ : n % a = r₂) :
    (m + n) % a = (r₁ + r₂) % a := by
  -- Let m = a q₁ + r₁, n = a q₂ + r₂
  have hm : m = a * (m / a) + r₁ := by rw [← h₁]; exact (Nat.div_add_mod m a).symm
  have hn : n = a * (n / a) + r₂ := by rw [← h₂]; exact (Nat.div_add_mod n a).symm
  -- ∴ m + n = a (q₁ + q₂) + (r₁ + r₂) = a q₃ + (r₁ + r₂)
  have hsum : m + n = a * (m / a + n / a) + (r₁ + r₂) := by
    calc m + n = (a * (m / a) + r₁) + (a * (n / a) + r₂) := by rw [← hm, ← hn]
      _ = a * (m / a + n / a) + (r₁ + r₂) := by ring
  -- ∴ the remainder of m + n is the remainder of r₁ + r₂
  rw [hsum, Nat.mul_add_mod]

/-- **Diary line 273 (page 9, top line, as the scan has it), Thm (1) part (1), the difference.**
"∴ ᵐ±ⁿR_a = ⁽ʳ¹±ʳ²⁾R_a."

Stated in the integers, because `m − n` and `r₁ − r₂` can be negative; the remainder is the non-negative
one.

*Faithfulness: FAITHFUL. The same computation as for the sum, with `−` for `+`.* -/
theorem remainder_sub {m n a r₁ r₂ : ℕ} (h₁ : m % a = r₁) (h₂ : n % a = r₂) :
    ((m : ℤ) - n) % a = ((r₁ : ℤ) - r₂) % a := by
  -- Let m = a q₁ + r₁, n = a q₂ + r₂
  have hm : (m : ℤ) = a * (↑(m / a) : ℤ) + r₁ := by
    have h : m = a * (m / a) + r₁ := by rw [← h₁]; exact (Nat.div_add_mod m a).symm
    exact_mod_cast h
  have hn : (n : ℤ) = a * (↑(n / a) : ℤ) + r₂ := by
    have h : n = a * (n / a) + r₂ := by rw [← h₂]; exact (Nat.div_add_mod n a).symm
    exact_mod_cast h
  -- ∴ m − n = a (q₁ − q₂) + (r₁ − r₂)
  have hdiff : (m : ℤ) - n = ((r₁ : ℤ) - r₂) + a * ((↑(m / a) : ℤ) - ↑(n / a)) := by
    rw [hm, hn]; ring
  rw [hdiff, Int.add_mul_emod_self_left]

/-- **Diary lines 261 and 273–278 (pages 8–9), Thm (1) part (2), the product.** "ᵐⁿR_a = ʳ¹ʳ²R_a."

Elementary: multiplication is compatible with congruence (Gauss 1801).

*Faithfulness: FAITHFUL. `mn = (aq₁ + r₁)(aq₂ + r₂) = a(aq₁q₂ + q₁r₂ + q₂r₁) + r₁r₂ = aK + r₁r₂`, as in
the diary.* -/
theorem remainder_mul {m n a r₁ r₂ : ℕ} (h₁ : m % a = r₁) (h₂ : n % a = r₂) :
    (m * n) % a = (r₁ * r₂) % a := by
  have hm : m = a * (m / a) + r₁ := by rw [← h₁]; exact (Nat.div_add_mod m a).symm
  have hn : n = a * (n / a) + r₂ := by rw [← h₂]; exact (Nat.div_add_mod n a).symm
  -- mn = (a q₁ + r₁)(a q₂ + r₂) = a (a q₁ q₂ + q₁ r₂ + q₂ r₁) + r₁ r₂ = a K + r₁ r₂
  have hprod : m * n = a * (a * (m / a) * (n / a) + (m / a) * r₂ + (n / a) * r₁) + r₁ * r₂ := by
    calc m * n = (a * (m / a) + r₁) * (a * (n / a) + r₂) := by rw [← hm, ← hn]
      _ = a * (a * (m / a) * (n / a) + (m / a) * r₂ + (n / a) * r₁) + r₁ * r₂ := by ring
  rw [hprod, Nat.mul_add_mod]

/-! ## The note: any number of terms (page 9) -/

/-- **Diary lines 280–281 (page 9), note (i) with all signs `+`.** "If m₁, m₂, …, mₙ be n whole nos. such
that ᵐ¹R_a = r₁, ᵐ²R_a = r₂ and so on, then ⁽ᵐ¹⁺ᵐ²⁺…⁺ᵐⁿ⁾R_a = ⁽ʳ¹⁺ʳ²⁺…⁺ʳⁿ⁾R_a … the proof being similar."

The numbers `m₁, …, mₙ` are the list `l`; the remainders `r₁, …, rₙ` are `l.map (· % a)`.

*Faithfulness: FAITHFUL, DETAIL ADDED. "The proof being similar" is made an induction on the number of
terms, each step being Thm (1) part (1).* -/
theorem remainder_list_sum (a : ℕ) (l : List ℕ) : l.sum % a = (l.map (· % a)).sum % a := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    calc (x + l.sum) % a = (x % a + l.sum % a) % a := remainder_add rfl rfl
      _ = (x % a + (l.map (· % a)).sum % a) % a := by rw [ih]
      _ = (x % a + (l.map (· % a)).sum) % a := (remainder_add (Nat.mod_mod x a) rfl).symm

/-- **Diary lines 280–281 (page 9), note (i) with mixed signs.**
"⁽ᵐ¹±ᵐ²±ᵐ³±…ᵐⁿ⁾R_a = ⁽ʳ¹±ʳ²±ʳ³±…ʳⁿ⁾R_a."

The terms taken with `+` are the list `plus`, those taken with `−` the list `minus`. Stated in the
integers, as for `remainder_sub`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The sum rule for each group of terms, then the difference rule of
Thm (1).* -/
theorem remainder_list_signed_sum (a : ℕ) (plus minus : List ℕ) :
    ((plus.sum : ℤ) - minus.sum) % a
      = (((plus.map (· % a)).sum : ℤ) - (minus.map (· % a)).sum) % a := by
  have h₁ : ((plus.sum : ℤ) - minus.sum) % a
      = ((↑(plus.sum % a) : ℤ) - ↑(minus.sum % a)) % a := remainder_sub rfl rfl
  have h₂ : (((plus.map (· % a)).sum : ℤ) - (minus.map (· % a)).sum) % a
      = ((↑(plus.sum % a) : ℤ) - ↑(minus.sum % a)) % a :=
    remainder_sub (remainder_list_sum a plus).symm (remainder_list_sum a minus).symm
  rw [h₁, h₂]

/-- **Diary lines 282–283 (page 9), note (ii).** "ᵐ¹ᵐ²…ᵐⁿR_a = ʳ¹ʳ²…ʳⁿR_a … the proof being similar."

*Faithfulness: FAITHFUL, DETAIL ADDED. Induction on the number of factors, each step being Thm (1)
part (2).* -/
theorem remainder_list_prod (a : ℕ) (l : List ℕ) : l.prod % a = (l.map (· % a)).prod % a := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons]
    calc (x * l.prod) % a = (x % a * (l.prod % a)) % a := remainder_mul rfl rfl
      _ = (x % a * ((l.map (· % a)).prod % a)) % a := by rw [ih]
      _ = (x % a * (l.map (· % a)).prod) % a := (remainder_mul (Nat.mod_mod x a) rfl).symm

/-! ## The two corollaries (page 9) -/

/-- **Diary lines 285–287 (page 9), Corr (1), first step.** "We have ᵐⁿR_P = ᵐ^(n+q(P−1))R_P. Putting n = q,
we get ᵐ^q R_P = ᵐ^(Pq) R_P."

This is Fermat's little theorem in the form `m^P ≡ m`, raised to the power `q`.

*Faithfulness: FAITHFUL. The corollary of Theorem 1 with `k = q`, and `q + q(P − 1) = Pq`.* -/
theorem pow_prime_mul_mod {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (q : ℕ) :
    m ^ q % P = m ^ (P * q) % P := by
  -- we have m^(n + q(P−1)) R_P = m^n R_P; put n = q
  have h : m ^ (q + q * (P - 1)) % P = m ^ q % P := corollary_1 hP hm q q
  -- q + q (P − 1) = P q
  have hexp : q + q * (P - 1) = P * q := by
    obtain ⟨p, rfl⟩ : ∃ p, P = p + 1 := ⟨P - 1, by have := hP.pos; omega⟩
    rw [Nat.add_sub_cancel]; ring
  rw [hexp] at h
  exact h.symm

/-- **Diary lines 285–287 (page 9), Corr (1).** "ᵐ^q R_P = ᵐ^(Pq) R_P = ᵐ^(P²q) R_P = … = ᵐ^(Pⁿq) R_P."

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's "= … =" is an induction on `n`, each step being the
first step applied to the exponent `Pⁿq`.* -/
theorem pow_prime_pow_mul_mod {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (q n : ℕ) :
    m ^ q % P = m ^ (P ^ n * q) % P := by
  induction n with
  | zero => rw [pow_zero, one_mul]
  | succ k ih =>
    rw [ih, pow_succ, mul_comm (P ^ k) P, mul_assoc]
    exact pow_prime_mul_mod hP hm (P ^ k * q)

/-- **Diary lines 289–290 (page 9), Corr (2).** "Putting m₁ = m₂ = … = mₙ = m in (ii) we have
ᵐⁿR_a = ʳⁿR_a = ⁽ᵐR_a⁾ⁿR_a."

Elementary: powers are compatible with congruence.

*Faithfulness: FAITHFUL. Note (ii) for the list of `n` copies of `m`.* -/
theorem pow_remainder (m n a : ℕ) : m ^ n % a = (m % a) ^ n % a := by
  -- put m₁ = … = mₙ = m in (ii)
  have h := remainder_list_prod a (List.replicate n m)
  rwa [List.map_replicate, List.prod_replicate, List.prod_replicate] at h

end Rediscovery.V1.Ch2
