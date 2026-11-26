import Mathlib

/-!
# Volume 3, lines 3256–3300 and 3560: "Chapter 5 Contd. Theorem": the quotients of `m^(a+kn)` by `P` form an arithmetic progression modulo `P`

Notebook: `diary/volume_3/advanced_mathematics.md` lines 3256–3300, and Note 1 at line 3560. Scans
`diary3/page73.jpg` (Friday 18 / Saturday 19 June 1999) and `page74.jpg` (left-hand page, Monday 21 June),
both read.

> **Theorem.** If `q ≡ (mⁿ − 1)/P (mod P)`, where `n = ᵐN_P`, `q₀ ≡ (mᵃ − r)/P (mod P)`, `0 ≤ r < P`, then if
> `q_k ≡ (m^(a+kn) − r)/P (mod P)`, `q_k ≡ (q₀ + rkq) mod P`.

Here `r` is the remainder of `mᵃ` on division by `P`, so `q₀` is the quotient of `mᵃ` and `q_k` the quotient of
`m^(a+kn)`; `q = (mⁿ − 1)/P` is, for `n = P − 1`, what is now called the **Fermat quotient** of `m`. The theorem
and its proof (by induction, on `page73.jpg`) are correct. Note 1 (line 3560) observes that `P` need not be
prime, which is how it is stated here: `P` is any modulus and `n` any exponent with `P = F(mⁿ − 1)`.

| Notebook | Meaning | Lean |
|---|---|---|
| `△_P(x) = △_P(y)`, `x ≡ y (mod P)` | the same remainder on division by `P` | `x ≡ y [ZMOD P]` |
| `(mⁿ − 1)/P = q` | `mⁿ = 1 + Pq` | the hypothesis `m ^ n = 1 + P * q` |
| `(mᵃ − r)/P = q₀` | `mᵃ = r + Pq₀` | `m ^ a = r + P * q₀` |
| `[x/P]` | quotient (integral part) | `x / P` |
| `R_r` | the remainder of `mʳ` on division by `P` (Volume 1's R-series) | `m ^ r % P` |
-/

namespace Rediscovery.V3.QuotientAP2885

/-- **Notebook lines 3271–3279.** "Now to prove `△((m^(kn) − 1)/P) = △(kq)`. Let `P(k)` denote the statement.
Obviously `P(1)` is true. Let `P(a)` be true, i.e. `△((m^(an) − 1)/P) = △(aq)`. Now let
`△((m^((a+1)n) − 1)/P) = △(q₁)` ∴ `△((m^((a+1)n) − m^(an))/P) = △(q₁ − aq)` ⇒ `△(q₁ − aq) = △(m^(an)·(mⁿ − 1)/P) =
△(1·q)` ⇒ `△(q₁) = △((a+1)q)` ∴ `P(a+1)` is also true ∴ `P(k)` is true ∀ `k ∈ N`."

In words: the quotient of `m^(kn) − 1` by `P` is `k` times the quotient of `mⁿ − 1`, modulo `P`.

*Faithfulness: FAITHFUL. The same induction; the quotient `Q` of `m^(kn) − 1` is carried along explicitly.* -/
theorem multiple_rule {m P q : ℤ} {n : ℕ} (h : m ^ n = 1 + P * q) (k : ℕ) :
    ∃ Q : ℤ, m ^ (k * n) = 1 + P * Q ∧ Q ≡ k * q [ZMOD P] := by
  induction k with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨Q, hQ, hQk⟩ := ih
    -- m^(kn) leaves remainder 1
    have h1 : m ^ (k * n) ≡ 1 [ZMOD P] := by
      rw [hQ]
      exact Int.modEq_iff_dvd.mpr ⟨-Q, by ring⟩
    refine ⟨Q + m ^ (k * n) * q, ?_, ?_⟩
    · -- m^((k+1)n) − m^(kn) = m^(kn)(mⁿ − 1)
      rw [Nat.succ_mul, pow_add, h]
      linear_combination hQ
    · -- q₁ − kq = m^(kn)·q = 1·q
      have h2 := hQk.add (h1.mul_right q)
      rw [one_mul] at h2
      have e : ((k + 1 : ℕ) : ℤ) * q = k * q + q := by push_cast; ring
      rw [e]
      exact h2

/-- **Notebook lines 3257–3282, the Theorem** (as on `page73.jpg`). If `mⁿ = 1 + Pq`, `mᵃ = r + Pq₀` and
`m^(a+kn) = r + Pq_k`, then `q_k ≡ q₀ + rkq (mod P)`.

The notebook's proof: "`△(q_k) = △((m^(a+kn) − r)/P)` and `△(q₀) = △((mᵃ − r)/P)` ∴ `△(q_k − q₀) =
△(mᵃ·(m^(kn) − 1)/P) = △(r·(m^(kn) − 1)/P)`", then the induction above, "⇒ `△(q_k − q₀) = △(rkq)` ⇒
`△(q_k) = △(q₀ + rkq)`. Hence proved."

Known as: a rule for Fermat quotients (for `n = P − 1`, `a = 0`: the quotient of `m^(k(P−1)) − 1` is `k` times
the Fermat quotient; this is the "logarithmic" property found by Eisenstein, 1850). Not checked against the
literature.

*Faithfulness: FAITHFUL. `P` is any non-zero integer, as Note 1 (line 3560) says it may be.* -/
theorem quotient_progression {m P q q₀ qk r : ℤ} {n a k : ℕ} (hP : P ≠ 0) (h1 : m ^ n = 1 + P * q)
    (h2 : m ^ a = r + P * q₀) (h3 : m ^ (a + k * n) = r + P * qk) : qk ≡ q₀ + r * k * q [ZMOD P] := by
  obtain ⟨Q, hQ, hQk⟩ := multiple_rule h1 k
  -- q_k − q₀ = mᵃ·(m^(kn) − 1)/P
  have h3' : m ^ a * m ^ (k * n) = r + P * qk := by rw [← pow_add]; exact h3
  have e : P * (qk - q₀) = P * (m ^ a * Q) := by
    linear_combination -h3' + h2 + m ^ a * hQ
  have e2 : qk - q₀ = m ^ a * Q := mul_left_cancel₀ hP e
  -- △(mᵃ) = △(r)
  have hr : m ^ a ≡ r [ZMOD P] := by
    rw [h2]
    exact Int.modEq_iff_dvd.mpr ⟨-q₀, by ring⟩
  -- △(q_k − q₀) = △(r·kq)
  have h4 : m ^ a * Q ≡ r * (k * q) [ZMOD P] := hr.mul hQk
  have e3 : qk = q₀ + m ^ a * Q := by linarith
  rw [e3, mul_assoc]
  exact h4.add_left q₀

/-- **Notebook lines 3284–3286, Remark 1.** "It means that `q₀, q₁, …` constitute an A.P. with first term `q₀` and
common diff. `rq`" (modulo `P`).

*Faithfulness: FAITHFUL.* -/
theorem remark_1 {m P q q₀ qk qk' r : ℤ} {n a k : ℕ} (hP : P ≠ 0) (h1 : m ^ n = 1 + P * q)
    (h2 : m ^ a = r + P * q₀) (h3 : m ^ (a + k * n) = r + P * qk)
    (h3' : m ^ (a + (k + 1) * n) = r + P * qk') : qk' ≡ qk + r * q [ZMOD P] := by
  have e1 := quotient_progression hP h1 h2 h3
  have e2 := quotient_progression hP h1 h2 h3'
  have e3 : q₀ + r * ((k + 1 : ℕ) : ℤ) * q = q₀ + r * k * q + r * q := by push_cast; ring
  rw [e3] at e2
  exact e2.trans (e1.symm.add_right (r * q))

/-- **Notebook line 3560, Note 1.** "The theorem that if `q ≡ (mⁿ − 1)/P`, `q₀ ≡ (mᵃ − r)/P` and
`q_k ≡ (m^(a+kn) − r)/P`, then `q_k ≡ q₀ + rkq` is true even when `P` is composite and `m` is relatively prime to
`P`. Here `n = ᵐN_P`. Thus the theorem is general in nature."

An instance with the composite modulus 15: `m = 2`, `n = 4` (`2⁴ = 1 + 15·1`), `a = 1`, `r = 2`, `q₀ = 0`,
`k = 3`: `2¹³ = 8192 = 2 + 15·546`, and `546 ≡ 0 + 2·3·1 = 6 (mod 15)`.

*Faithfulness: FAITHFUL (`quotient_progression` has no condition on `P` beyond `P ≠ 0`).* -/
theorem note_1_example : (546 : ℤ) ≡ 0 + 2 * (3 : ℕ) * 1 [ZMOD 15] :=
  quotient_progression (m := 2) (P := 15) (q := 1) (q₀ := 0) (qk := 546) (r := 2) (n := 4) (a := 1)
    (k := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ## Remark 2 (lines 3287–3299; `page73.jpg` right, `page74.jpg` left) -/

/-- If `mⁿ` leaves remainder 1, the remainder of `mᵇ` is that of `m^r`, `r = ᵇR_n` (Volume 1, §2.1,
Corollary). -/
theorem pow_mod_eq {m P n : ℕ} (hP : 1 < P) (h : m ^ n % P = 1) (b : ℕ) :
    m ^ b % P = m ^ (b % n) % P := by
  conv_lhs => rw [← Nat.mod_add_div b n, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (m ^ n), h]
  rw [one_pow, Nat.mod_eq_of_lt hP, mul_one, Nat.mod_mod]

/-- **Notebook lines 3287–3298, Remark 2** (the second form, at the head of `page74.jpg`). "Every no. `b` can
be expressed as `b = n[b/n] + ᵇR_n`. Let `[b/n] = k`, `ᵇR_n = r` ⇒ `b = nk + r` ∴ `(mᵇ − r_b)/P ≡ [(m^r − r_b)/P +
r_b·k·(mⁿ − 1)/P] (mod P)`, or, `[mᵇ/P] ≡ ([m^r/P] + R_r·k·[mⁿ/P]) (mod P)`."

The quotient of any power of `m` is found from the quotient of a power below the `n`-th, and the quotient of
`mⁿ`.

*Faithfulness: FAITHFUL (the theorem with `a = r`, as in the notebook).* -/
theorem remark_2 {m P n : ℕ} (hP : 1 < P) (h : m ^ n % P = 1) (b : ℕ) :
    m ^ b / P ≡ m ^ (b % n) / P + m ^ (b % n) % P * (b / n) * (m ^ n / P) [MOD P] := by
  rw [← Int.natCast_modEq_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  -- mⁿ = 1 + P[mⁿ/P]
  have e1 : m ^ n = 1 + P * (m ^ n / P) := by
    have e := Nat.div_add_mod (m ^ n) P
    rw [h] at e
    omega
  -- m^r = R_r + P[m^r/P]
  have e2 : m ^ (b % n) = m ^ (b % n) % P + P * (m ^ (b % n) / P) := by
    have e := Nat.div_add_mod (m ^ (b % n)) P
    omega
  -- mᵇ = R_r + P[mᵇ/P]
  have e3 : m ^ (b % n + b / n * n) = m ^ (b % n) % P + P * (m ^ b / P) := by
    rw [Nat.mod_add_div' b n]
    have e := Nat.div_add_mod (m ^ b) P
    rw [pow_mod_eq hP h b] at e
    omega
  exact quotient_progression (m := (m : ℤ)) (P := (P : ℤ)) (n := n) (a := b % n) (k := b / n)
    (by exact_mod_cast (by omega : P ≠ 0)) (by exact_mod_cast e1) (by exact_mod_cast e2)
    (by exact_mod_cast e3)

/-- **Notebook line 3299.** "Or, `(mᵇ − m^r)/P ≡ (R_r·k·[mⁿ/P]) (mod P)`. To be contd."

*Faithfulness: FAITHFUL (`mᵇ` and `m^r` leave the same remainder, so the quotient of their difference is the
difference of their quotients).* -/
theorem remark_2' {m P n : ℕ} (hP : 1 < P) (h : m ^ n % P = 1) (b : ℕ) :
    ((m : ℤ) ^ b - (m : ℤ) ^ (b % n)) / (P : ℤ) ≡
      ((m ^ (b % n) % P : ℕ) : ℤ) * ((b / n : ℕ) : ℤ) * ((m ^ n / P : ℕ) : ℤ) [ZMOD P] := by
  have e2 : m ^ (b % n) = m ^ (b % n) % P + P * (m ^ (b % n) / P) := by
    have e := Nat.div_add_mod (m ^ (b % n)) P
    omega
  have e3 : m ^ b = m ^ (b % n) % P + P * (m ^ b / P) := by
    have e := Nat.div_add_mod (m ^ b) P
    rw [pow_mod_eq hP h b] at e
    omega
  have c2 : (m : ℤ) ^ (b % n) = ((m ^ (b % n) % P : ℕ) : ℤ) + (P : ℤ) * ((m ^ (b % n) / P : ℕ) : ℤ) := by
    exact_mod_cast e2
  have c3 : (m : ℤ) ^ b = ((m ^ (b % n) % P : ℕ) : ℤ) + (P : ℤ) * ((m ^ b / P : ℕ) : ℤ) := by
    exact_mod_cast e3
  have e : (m : ℤ) ^ b - (m : ℤ) ^ (b % n) =
      (P : ℤ) * (((m ^ b / P : ℕ) : ℤ) - ((m ^ (b % n) / P : ℕ) : ℤ)) := by
    linear_combination c3 - c2
  have hP0 : (P : ℤ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
  rw [e, Int.mul_ediv_cancel_left _ hP0]
  have h3 := Int.natCast_modEq_iff.mpr (remark_2 hP h b)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at h3
  have h4 := h3.sub_right ((m ^ (b % n) / P : ℕ) : ℤ)
  rw [add_sub_cancel_left] at h4
  exact h4

/-- A check of Remark 2 on numbers: `m = 2`, `P = 7`, `n = 3` (`2³ = 8` leaves 1), `b = 10 = 3·3 + 1`.
`[2¹⁰/7] = 146`, `[2¹/7] = 0`, `R₁ = 2`, `k = 3`, `[2³/7] = 1`, and `146 ≡ 0 + 2·3·1 = 6 (mod 7)`. -/
example : 2 ^ 10 / 7 % 7 = (2 ^ (10 % 3) / 7 + 2 ^ (10 % 3) % 7 * (10 / 3) * (2 ^ 3 / 7)) % 7 := by decide

end Rediscovery.V3.QuotientAP2885
