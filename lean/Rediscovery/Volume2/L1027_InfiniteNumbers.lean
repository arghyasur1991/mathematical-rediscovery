import Mathlib

/-!
# Volume 2, lines 1297–1353: "Infinite numbers"

Notebook: `diary/volume_2/raw_research_notebook.md` lines 1297–1353. The divisor is `10^(n+1)` in every line
of the page. "are called infinite nos." is struck out on the page (the heading stands).

"Nos. like x = k₁ + 10k₂ + 10²k₃ + … to ∞ such that x² = x are called infinite nos." An infinite string of
digits to the left cannot be squared as a whole number, so the notebook works with the numbers made of the
last `n + 1` digits: "To any limit say y = k₁ + 10k₂ + … + 10ⁿk_{n+1}, y² = k₁ + 10k₂ + … + 10ⁿk_{n+1} +
10^{n+1} q": the square of `y` ends in `y`.

In modern terms these are the idempotents of the ring of 10-adic integers: `0`, `1`, `…8212890625` and
`…7109376`. Numbers whose square ends in themselves are called automorphic numbers.

| Notebook | Meaning | Lean |
|---|---|---|
| `y_n = k₁ + 10k₂ + … + 10^{n−1}k_n` | the number made of the last `n` digits | `y` with `Auto n y` |
| `y² = y + 10ⁿ q` | the square ends in the same `n` digits | `Auto n y`: `y² ≡ y [MOD 10ⁿ]` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `ᵃR₁₀` | remainder on division by 10 | `a % 10` |
| `a`, "the (n+1)th digit of y_n² from the right" | `((y_n² − y_n)/10ⁿ) R₁₀` | `A % 10`, where `y² = y + 10ⁿ · A` |
-/

namespace Rediscovery.V2.InfiniteNumbers

/-- **Notebook lines 1300–1301.** The square of `y` ends in the same `N` digits as `y`:
"y² = k₁ + 10k₂ + … + 10ⁿk_{n+1} + 10^{n+1} q". -/
def Auto (N y : ℕ) : Prop := y ^ 2 ≡ y [MOD 10 ^ N]

instance (N y : ℕ) : Decidable (Auto N y) := by
  unfold Auto Nat.ModEq
  infer_instance

/-- **Notebook lines 1313–1314.** "y² − y = 10^{n+1} q ⇒ 10^{n+1} = F(y(y−1))". -/
theorem auto_iff_dvd (N y : ℕ) : Auto N y ↔ 10 ^ N ∣ y * (y - 1) := by
  have hle : y ≤ y ^ 2 := by nlinarith
  rw [Auto, Nat.ModEq.comm, Nat.modEq_iff_dvd' hle, sq, Nat.mul_sub_one]

/-! ## The last digit (line 1304) -/

/-- **Notebook line 1304.** "k₁ must be 0, 1, 5 or 6."

*Faithfulness: STATEMENT ONLY (asserted; checked for the ten digits).* -/
theorem last_digit {y : ℕ} (h : Auto 1 y) : y % 10 = 0 ∨ y % 10 = 1 ∨ y % 10 = 5 ∨ y % 10 = 6 := by
  have h' : (y % 10) ^ 2 % 10 = y % 10 := by
    rw [← Nat.pow_mod]
    simpa [Auto, Nat.ModEq] using h
  have hr : y % 10 < 10 := Nat.mod_lt _ (by norm_num)
  generalize y % 10 = r at h' hr
  interval_cases r <;> simp_all

/-! ## The two factors (lines 1312–1316) -/

/-- If a power of a prime divides `y(y − 1)` and the prime divides `y`, the whole power divides `y`
(`y` and `y − 1` have no common factor). -/
theorem prime_pow_dvd_left {p N y : ℕ} (hp : p.Prime) (h : p ^ N ∣ y * (y - 1)) (hy : p ∣ y)
    (hy1 : 1 ≤ y) : p ^ N ∣ y := by
  have hnot : ¬ p ∣ y - 1 := fun h1 => by
    have h2 := (Nat.dvd_sub hy h1)
    rw [Nat.sub_sub_self hy1] at h2
    exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
  have hcop : Nat.Coprime (p ^ N) (y - 1) :=
    Nat.Coprime.pow_left N ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnot)
  exact hcop.dvd_of_dvd_mul_right h

/-- The same when the prime divides `y − 1`. -/
theorem prime_pow_dvd_right {p N y : ℕ} (hp : p.Prime) (h : p ^ N ∣ y * (y - 1)) (hy : p ∣ y - 1)
    (hy1 : 1 ≤ y) : p ^ N ∣ y - 1 := by
  have hnot : ¬ p ∣ y := fun h1 => by
    have h2 := (Nat.dvd_sub h1 hy)
    rw [Nat.sub_sub_self hy1] at h2
    exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
  have hcop : Nat.Coprime (p ^ N) y :=
    Nat.Coprime.pow_left N ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnot)
  exact hcop.dvd_of_dvd_mul_left h

/-- The power of 2 and the power of 5 in `10ᴺ` each divide `y(y − 1)`. -/
theorem two_five_dvd {N y : ℕ} (h : Auto N y) : 2 ^ N ∣ y * (y - 1) ∧ 5 ^ N ∣ y * (y - 1) := by
  rw [auto_iff_dvd, show (10 : ℕ) = 2 * 5 from rfl, mul_pow] at h
  exact ⟨dvd_trans (Dvd.intro _ rfl) h, dvd_trans (Dvd.intro_left _ rfl) h⟩

/-- **Notebook line 1315.** "if k₁ = 5, 5^{n+1} = F(y), 2^{n+1} = F(y−1)".

*Faithfulness: STATEMENT ONLY. Asserted; the reason is that `y` and `y − 1` have no common factor.* -/
theorem case_five {N y : ℕ} (h : Auto N y) (h5 : y % 10 = 5) : 5 ^ N ∣ y ∧ 2 ^ N ∣ y - 1 := by
  obtain ⟨h2, h5'⟩ := two_five_dvd h
  exact ⟨prime_pow_dvd_left Nat.prime_five h5' (by omega) (by omega),
    prime_pow_dvd_right Nat.prime_two h2 (by omega) (by omega)⟩

/-- **Notebook line 1316.** "if k₁ = 6, 2^{n+1} = F(y), 5^{n+1} = F(y−1)".

*Faithfulness: STATEMENT ONLY.* -/
theorem case_six {N y : ℕ} (h : Auto N y) (h6 : y % 10 = 6) : 2 ^ N ∣ y ∧ 5 ^ N ∣ y - 1 := by
  obtain ⟨h2, h5⟩ := two_five_dvd h
  exact ⟨prime_pow_dvd_left Nat.prime_two h2 (by omega) (by omega),
    prime_pow_dvd_right Nat.prime_five h5 (by omega) (by omega)⟩

/-- **Notebook line 1304.** "If k₁ = 0 …, k₂ = k₃ = … = 0": a number ending in 0 whose square ends in itself
(to `N` digits) ends in `N` zeros.

*Faithfulness: STATEMENT ONLY.* -/
theorem case_zero {N y : ℕ} (h : Auto N y) (h0 : y % 10 = 0) : 10 ^ N ∣ y := by
  rcases Nat.eq_zero_or_pos y with rfl | hpos
  · exact dvd_zero _
  obtain ⟨h2, h5⟩ := two_five_dvd h
  have a2 := prime_pow_dvd_left Nat.prime_two h2 (by omega) hpos
  have a5 := prime_pow_dvd_left Nat.prime_five h5 (by omega) hpos
  rw [show (10 : ℕ) = 2 * 5 from rfl, mul_pow]
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow N N (by norm_num)) a2 a5

/-- **Notebook line 1304.** "If k₁ = … 1, k₂ = k₃ = … = 0": a number ending in 1 whose square ends in itself
ends in `00…01`.

*Faithfulness: STATEMENT ONLY.* -/
theorem case_one {N y : ℕ} (h : Auto N y) (h1 : y % 10 = 1) : 10 ^ N ∣ y - 1 := by
  obtain ⟨h2, h5⟩ := two_five_dvd h
  have a2 := prime_pow_dvd_right Nat.prime_two h2 (by omega) (by omega)
  have a5 := prime_pow_dvd_right Nat.prime_five h5 (by omega) (by omega)
  rw [show (10 : ℕ) = 2 * 5 from rfl, mul_pow]
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow N N (by norm_num)) a2 a5

/-! ## The examples (lines 1305–1311) -/

/-- **Notebook lines 1305–1308.** "If k₁ = 5, then k₂ = 2, k₃ = 6, k₄ = 0, k₅ = 9, and so on. i.e.
y = … 5, 25, 625, 90625, … ∴ y² = 25, 625, 390625, …"

*Faithfulness: FAITHFUL (numerical checks).* -/
theorem examples_five :
    Auto 1 5 ∧ Auto 2 25 ∧ Auto 3 625 ∧ Auto 4 625 ∧ Auto 5 90625 ∧
      5 ^ 2 = 25 ∧ 25 ^ 2 = 625 ∧ 625 ^ 2 = 390625 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩ <;> decide

/-- **Notebook lines 1309–1311.** "If k₁ = 6, then k₂ = 7, k₃ = 3, k₄ = 9, and so on. i.e.
y = 6, 76, 376, 9376, 109376 ∴ y² = 30+6, 5700+76, 87909376, etc."

*Faithfulness: FAITHFUL (numerical checks).* -/
theorem examples_six :
    Auto 1 6 ∧ Auto 2 76 ∧ Auto 3 376 ∧ Auto 4 9376 ∧ Auto 5 9376 ∧ Auto 6 109376 ∧
      6 ^ 2 = 30 + 6 ∧ 76 ^ 2 = 5700 + 76 ∧ 9376 ^ 2 = 87909376 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩ <;> decide

/-! ## The next digit (lines 1318–1353) -/

/-- **Notebook lines 1320–1326.** "We know, y_{n+1} = y_n + 10ⁿk … ∴ (y_n + 10ⁿk)² = 10^{2n}k² +
2y_n·10ⁿk + y_n² = 10^{2n}k² + 10ⁿk(2y_n − 1) + y_n(y_n − 1) + 10ⁿk + y_n. Now since 10^{n+1} =
F(10^{2n}k² + 10ⁿk(2y_n − 1) + y_n(y_n − 1)) = F(10ⁿk(2y_n − 1) + y_n(y_n − 1))".

With `y_n² = y_n + 10ⁿ·A` (so that `y_n(y_n − 1) = 10ⁿ·A`): the number `y_n + 10ⁿk` has a square ending in
itself, to `n + 1` digits, exactly when 10 is a factor of `A + (2y_n − 1)k`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's expansion; `10^{2n}` is dropped because `2n ≥ n + 1`,
which needs `n ≥ 1` (the notebook's `y_1 = k₁` is the case `n = 1`).* -/
theorem next_digit {n y k A : ℕ} (hn : 1 ≤ n) (hy : 1 ≤ y) (hA : y ^ 2 = y + 10 ^ n * A) :
    Auto (n + 1) (y + 10 ^ n * k) ↔ 10 ∣ A + (2 * y - 1) * k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
  rw [show 2 * (z + 1) - 1 = 2 * z + 1 by omega]
  -- the expansion
  have hexp : (z + 1 + 10 ^ (m + 1) * k) ^ 2
      = (z + 1 + 10 ^ (m + 1) * k) + (10 ^ (m + 1) * (A + (2 * z + 1) * k)
        + 10 ^ (m + 1 + 1) * (10 ^ m * k ^ 2)) := by
    have e : (z + 1 + 10 ^ (m + 1) * k) ^ 2
        = (z + 1) ^ 2 + 10 ^ (m + 1) * (2 * (z + 1) * k) + 10 ^ (m + 1 + 1) * (10 ^ m * k ^ 2) := by ring
    rw [e, hA]
    ring
  rw [Auto, hexp, Nat.ModEq.comm, Nat.modEq_iff_dvd' (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    Nat.dvd_add_left (Dvd.intro _ rfl), pow_succ 10 (m + 1), Nat.mul_dvd_mul_iff_left (by positivity)]

/-- **Notebook lines 1327–1342, equation (i), corrected.** "k₁ = 6, 2y_n − 1 has 1 in its unit place. Let
2y_n − 1 = 10q + 1 and y_n² − y_n = 10ⁿ(10q₁ + a), where a is the (n+1)th digit of y_n² from the right …
⇒ 10 = F(k + a). ∵ k and a are unit digit, ∴ 10 = k + a ⇒ k = 10 − a. ∴ k_{n+1} = 10 − a, where
a = ((y_n² − y_n)/10ⁿ) R₁₀ … (i)".

The argument is right up to `10 = F(k + a)`. From there, `k + a` is 10 **or 0**: when `a = 0` the next digit
is `k = 0`, not `10 − 0`. So the rule is `k = (10 − a) R₁₀`. The case `a = 0` occurs in the notebook's own
example (`examples_six`: after 9376 comes 09376, then 109376).

*Faithfulness: CORRECTED (the case `a = 0`); otherwise the notebook's argument, step by step.* -/
theorem equation_i {n y k A : ℕ} (hn : 1 ≤ n) (hy6 : y % 10 = 6) (hA : y ^ 2 = y + 10 ^ n * A)
    (hk : k < 10) : Auto (n + 1) (y + 10 ^ n * k) ↔ k = (10 - A % 10) % 10 := by
  rw [next_digit hn (by omega) hA]
  -- "2y_n − 1 has 1 in its unit place. Let 2y_n − 1 = 10q + 1"
  obtain ⟨q, hq⟩ : ∃ q, 2 * y - 1 = 10 * q + 1 := ⟨(2 * y - 1) / 10, by omega⟩
  rw [hq, show A + (10 * q + 1) * k = A + k + 10 * (q * k) by ring]
  omega

/-- **Equation (i) as written fails when `a = 0`.** `y_4 = 9376`: `9376² − 9376 = 10⁴ · 8790`, so `a = 0`,
and the next digit is `0` (`Auto 5 9376`), while "k = 10 − a" gives 10, which is not a digit. -/
theorem equation_i_as_written_fails :
    9376 ^ 2 = 9376 + 10 ^ 4 * 8790 ∧ 8790 % 10 = 0 ∧ Auto 5 (9376 + 10 ^ 4 * 0) ∧ 10 - 8790 % 10 = 10 := by
  refine ⟨by norm_num, by norm_num, by decide, by norm_num⟩

/-- **Notebook lines 1344–1353, equation (2).** "When k₁ = 5 … Here 2y_n − 1 has unit digit = 9.
∴ 2y_n − 1 = 10q − 1 … ⇒ 10 = F(a − k) ⇒ a − k = 0 ⇒ a = k (∵ a and k are unit digit). ∴ k_{n+1} = a, where
a = ((y_n² − y_n)/10ⁿ) R₁₀ … (2)".

*Faithfulness: FAITHFUL.* -/
theorem equation_2 {n y k A : ℕ} (hn : 1 ≤ n) (hy5 : y % 10 = 5) (hA : y ^ 2 = y + 10 ^ n * A)
    (hk : k < 10) : Auto (n + 1) (y + 10 ^ n * k) ↔ k = A % 10 := by
  rw [next_digit hn (by omega) hA]
  -- "2y_n − 1 has unit digit = 9. ∴ 2y_n − 1 = 10q − 1", written as 10q' + 9
  obtain ⟨q, hq⟩ : ∃ q, 2 * y - 1 = 10 * q + 9 := ⟨(2 * y - 1) / 10, by omega⟩
  rw [hq, show A + (10 * q + 9) * k = A + 9 * k + 10 * (q * k) by ring]
  omega

/-! ## The two infinite numbers, digit by digit -/

/-- The number `A` with `y² = y + 10ᴺ · A`, for a `y` whose square ends in itself to `N` digits. -/
theorem exists_quotient {N y : ℕ} (h : Auto N y) : y ^ 2 = y + 10 ^ N * ((y ^ 2 - y) / 10 ^ N) := by
  have hle : y ≤ y ^ 2 := by nlinarith
  have hdvd : 10 ^ N ∣ y ^ 2 - y := (Nat.modEq_iff_dvd' hle).mp h.symm
  rw [Nat.mul_div_cancel' hdvd]
  omega

/-- **The infinite number ending in 6** (lines 1309–1310, 1318–1342): `six n` is its last `n + 1` digits,
built by equation (i) in its corrected form. -/
def six : ℕ → ℕ
  | 0 => 6
  | n + 1 => six n + 10 ^ (n + 1) * ((10 - (six n ^ 2 - six n) / 10 ^ (n + 1) % 10) % 10)

/-- **The infinite number ending in 5** (lines 1305–1306, 1344–1353): `five n` is its last `n + 1` digits,
built by equation (2). -/
def five : ℕ → ℕ
  | 0 => 5
  | n + 1 => five n + 10 ^ (n + 1) * ((five n ^ 2 - five n) / 10 ^ (n + 1) % 10)

/-- **"… and so on"** (line 1309): at every length the square of `six n` ends in `six n`. This is what makes
the infinite number `…109376` satisfy `x² = x`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the notebook's rule for the next digit, applied at every step by
induction).* -/
theorem six_auto (n : ℕ) : Auto (n + 1) (six n) ∧ six n % 10 = 6 := by
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ n ih =>
    obtain ⟨hauto, h6⟩ := ih
    have hA := exists_quotient hauto
    constructor
    · exact (equation_i (Nat.succ_pos n) h6 hA (Nat.mod_lt _ (by norm_num))).mpr rfl
    · show (six n + 10 ^ (n + 1) * _) % 10 = 6
      rw [pow_succ, mul_comm (10 ^ n) 10, mul_assoc, Nat.add_mul_mod_self_left]
      exact h6

/-- **"… and so on"** (line 1305) for the number ending in 5: `…90625`.

*Faithfulness: FAITHFUL, DETAIL ADDED.* -/
theorem five_auto (n : ℕ) : Auto (n + 1) (five n) ∧ five n % 10 = 5 := by
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ n ih =>
    obtain ⟨hauto, h5⟩ := ih
    have hA := exists_quotient hauto
    constructor
    · exact (equation_2 (Nat.succ_pos n) h5 hA (Nat.mod_lt _ (by norm_num))).mpr rfl
    · show (five n + 10 ^ (n + 1) * _) % 10 = 5
      rw [pow_succ, mul_comm (10 ^ n) 10, mul_assoc, Nat.add_mul_mod_self_left]
      exact h5

/-- The rules reproduce the notebook's digits: `6, 76, 376, 9376, 09376, 109376` and
`5, 25, 625, 0625, 90625`. -/
theorem digits_check :
    six 1 = 76 ∧ six 2 = 376 ∧ six 3 = 9376 ∧ six 4 = 9376 ∧ six 5 = 109376 ∧
      five 1 = 25 ∧ five 2 = 625 ∧ five 3 = 625 ∧ five 4 = 90625 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

end Rediscovery.V2.InfiniteNumbers
