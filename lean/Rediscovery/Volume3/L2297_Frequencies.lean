import Mathlib

/-!
# Volume 3, lines 2580–2743: "Chapter 1 contd.", the frequency distribution of the quotients of a multiple series

Notebook: `diary/volume_3/advanced_mathematics.md` lines 2580–2743. No statement of this file changed.

## What the passage is about

Take `a < q` with no common factor (in the notebook `q` is a prime; `m < P` in lines 2580–2641). The
multiples `a, 2a, 3a, …, (q−1)a` have quotients `ᵃⁿQ_q` on division by `q` running through `0, 1, …, a−1`.
`f_m` is the number of `n` whose quotient is `m`: the "frequency distribution" (defined at line 307 of the
volume; here `n` runs over the whole range `1 ≤ n ≤ q−1`, "∵ Σfᵢ = P−1").

Results, in the notebook's order:

* (2297–2364) the number of frequencies with value `Q + 1` is `ᑫR_a − 1`, and with value `Q` it is
  `a − ᑫR_a + 1`, where `Q = ᑫQ_a`. Two proofs: by halves, using the symmetry `f_r = f_{a−1−r}` (Case I: `a`
  even; Case II: `a` odd, two subcases); and an "Aliter" from `Qx + (Q+1)y = q − 1`, `x + y = a`;
* (2369–2390) `f_m = f_{a−1−m}`, from the criterion of the next item;
* (2392–2432) `f_m = Q + k`, `k = 1` if `ʳᵐR_a > a − r` and `k = 0` otherwise, `r = ᑫR_a`;
* (2434–2456) the first `n` with quotient `k` is `n_k = f₀ + … + f_{k−1} + 1`; `a·n_k` leaves remainder
  `a − ᵏʳR_a`; hence `f₀ + … + f_{k−1} = ᑫᵏQ_a`, and `f_m = ᑫ⁽ᵐ⁺¹⁾Q_a − ᑫᵐQ_a` for `m < a − 1`.

All of it is correct, with one slip (lines 2732–2741: the formula for the places `t` where `f_t = Q + 1`; the
corrected statement is `high_places`, the slip is shown in `high_places_example`). In modern terms
`f_m = ⌈(m+1)q/a⌉ − ⌈mq/a⌉`, the gaps of a Beatty-type sequence; the results are elementary. They are the
lemmas for "A very important theorem" of line 2753 (`L2461_QuotientSumTheorem.lean`).

The order of proof here is the notebook's order of *dependence*, not of writing: the notebook proves the
count (first item) and the symmetry (second) from the formula `f_m = Q + k`, which it proves third.

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `ᵃR_b`, `ᵃQ_b` | remainder and quotient of `a` on division by `b` | `a % b`, `a / b` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `f_m` | number of `n`, `1 ≤ n ≤ q − 1`, with `ᵃⁿQ_q = m` | `freq a q m` |
| `Q`, `r` | `ᑫQ_a`, `ᑫR_a` | `q / a`, `q % a` |
| `n_k` | the first `n` with `ᵃⁿQ_q = k` | `q * k / a + 1` |
| `△ₐ(E)` | `E` up to multiples of `a` | arithmetic with `% a` |
| "quotient breaker (Q.B.)" | an `n` after which the quotient goes up by one | the last member of a block |
-/

namespace Rediscovery.V3.Freq2297

open Finset

/-- **Notebook line 307 and lines 2580–2586.** `f_m`: how many of the multiples `a·1, a·2, …, a·(q−1)` have
quotient `m` on division by `q`. -/
def freq (a q m : ℕ) : ℕ := ((Icc 1 (q - 1)).filter fun n => a * n / q = m).card

/-- The example used in the checks below: `a = 5`, `q = 7`. The quotients of `5, 10, 15, 20, 25, 30` by 7
are `0, 1, 2, 2, 3, 4`, so the frequencies are `1, 1, 2, 1, 1`. Here `Q = 1`, `r = 2`. -/
theorem freq_five_seven :
    freq 5 7 0 = 1 ∧ freq 5 7 1 = 1 ∧ freq 5 7 2 = 2 ∧ freq 5 7 3 = 1 ∧ freq 5 7 4 = 1 := by
  decide

variable {a q : ℕ}

/-! ## Preliminaries -/

/-- `r = ᑫR_a` is not `0`. -/
theorem rem_pos (ha : 2 ≤ a) (hcop : Nat.Coprime a q) : 0 < q % a := by
  rw [Nat.pos_iff_ne_zero]
  intro h
  have h1 := Nat.Coprime.eq_one_of_dvd hcop (Nat.dvd_of_mod_eq_zero h)
  omega

/-- `ᑫᵏR_a` is not `0` for `0 < k < a`. -/
theorem mul_rem_pos (hcop : Nat.Coprime a q) {k : ℕ} (hk0 : 0 < k) (hk : k < a) :
    0 < (q * k) % a := by
  rw [Nat.pos_iff_ne_zero]
  intro h
  have h1 := Nat.Coprime.dvd_of_dvd_mul_left hcop (Nat.dvd_of_mod_eq_zero h)
  exact absurd (Nat.le_of_dvd hk0 h1) (not_le.mpr hk)

/-! ## `f_m = Q + k` (lines 2670–2714; page 61) -/

/-- **Notebook lines 2716–2719, the Note (page 61).** "We've ᵃⁿᵏR_q = ᵏ⁽ᵃ⁻ʳ⁾R_a ∴ a(Σ₀^{k−1} fᵢ + 1) R_q =
a − ᵏʳR_a": with `n_k = ᑫᵏQ_a + 1`, the multiple `a·n_k` is `q·k` plus `a − ᑫᵏR_a`.

*Faithfulness: FAITHFUL, DETAIL ADDED (stated as an equation; that it is the remainder is
`block_start_quot_rem`).* -/
theorem block_start (a q k : ℕ) (ha : 0 < a) :
    a * (q * k / a + 1) = q * k + (a - (q * k) % a) := by
  have h1 := Nat.div_add_mod (q * k) a
  have h2 := Nat.mod_lt (q * k) ha
  have h3 : a * (q * k / a + 1) = a * (q * k / a) + a := by ring
  omega

/-- **Notebook lines 2718, 2719–2725.** "ᵃˢR_q = a − ᑫᵏR_a. Also ᵃˢQ_q = k" for `S = n_k`: the quotient of
`a·n_k` by `q` is `k` and the remainder is `a − ᑫᵏR_a`. (Needs `a ≤ q`, as in the notebook.) -/
theorem block_start_quot_rem (hcop : Nat.Coprime a q) (haq : a ≤ q) {k : ℕ} (hk0 : 0 < k) (hk : k < a) :
    a * (q * k / a + 1) / q = k ∧ a * (q * k / a + 1) % q = a - (q * k) % a := by
  have ha : 0 < a := by omega
  have h1 := block_start a q k ha
  have h2 := mul_rem_pos hcop hk0 hk
  have hlt : a - (q * k) % a < q := by omega
  rw [h1]
  constructor
  · rw [Nat.mul_add_div (by omega : q > 0), Nat.div_eq_of_lt hlt, add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- The members of block `k`, for `0 < k < a`: they are the `Q + 1` or `Q` numbers from `n_k = ᑫᵏQ_a + 1`
on. This is the page's argument (lines 2706–2713): the block starts with remainder `a − ᑫᵏR_a`, the
remainders then go up by `a`, and the block holds `Q + 1` multiples exactly when the starting remainder is
below `r`: "if f_k = Q + 1, we've ᵃⁿᵏR_q + Qa < q < ᵃⁿᵏR_q + a(Q+1) ⇒ ᵃⁿᵏR_q < ᑫR_a = r". -/
theorem block_iff (ha : 2 ≤ a) (hcop : Nat.Coprime a q) {k : ℕ} (hk0 : 0 < k) (hk : k < a) (n : ℕ) :
    (n ∈ Icc 1 (q - 1) ∧ a * n / q = k) ↔
      n ∈ Ico (q * k / a + 1)
        (q * k / a + 1 + (q / a + if a - q % a < (q * k) % a then 1 else 0)) := by
  have ha0 : 0 < a := by omega
  have hA := Nat.div_add_mod (q * k) a
  have hs := mul_rem_pos hcop hk0 hk
  have hs' := Nat.mod_lt (q * k) ha0
  have hQ := Nat.div_add_mod q a
  have hr := rem_pos ha hcop
  have hr' := Nat.mod_lt q ha0
  have hq0 : 0 < q := by omega
  rw [mem_Icc, mem_Ico]
  generalize q * k / a = A at *
  generalize (q * k) % a = s at *
  generalize q / a = Q at *
  generalize q % a = r at *
  constructor
  · rintro ⟨⟨hn1, hn2⟩, hdiv⟩
    have hlow : q * k ≤ a * n := by rw [← hdiv]; exact Nat.mul_div_le (a * n) q
    have hup : a * n < q * (k + 1) := by rw [← hdiv]; exact Nat.lt_mul_div_succ (a * n) hq0
    have hup' : q * (k + 1) = q * k + q := by ring
    constructor
    · by_contra hc
      have h1 := Nat.mul_le_mul_left a (by omega : n ≤ A)
      omega
    · by_contra hc
      split_ifs at hc with hε
      · have h1 := Nat.mul_le_mul_left a (by omega : A + Q + 2 ≤ n)
        have h2 : a * (A + Q + 2) = a * A + a * Q + 2 * a := by ring
        omega
      · have h1 := Nat.mul_le_mul_left a (by omega : A + Q + 1 ≤ n)
        have h2 : a * (A + Q + 1) = a * A + a * Q + a := by ring
        omega
  · rintro ⟨hn1, hn2⟩
    have hlow : k * q ≤ a * n := by
      have h1 := Nat.mul_le_mul_left a hn1
      have h2 : a * (A + 1) = a * A + a := by ring
      have h3 : k * q = q * k := mul_comm k q
      omega
    have hup : a * n < (k + 1) * q := by
      have h3 : (k + 1) * q = q * k + q := by ring
      split_ifs at hn2 with hε
      · have h1 := Nat.mul_le_mul_left a (by omega : n ≤ A + Q + 1)
        have h2 : a * (A + Q + 1) = a * A + a * Q + a := by ring
        omega
      · have h1 := Nat.mul_le_mul_left a (by omega : n ≤ A + Q)
        have h2 : a * (A + Q) = a * A + a * Q := by ring
        omega
    refine ⟨⟨by omega, ?_⟩, Nat.div_eq_of_lt_le hlow hup⟩
    have h4 : (k + 1) * q ≤ a * q := Nat.mul_le_mul_right q (by omega)
    have h5 : n < q := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hup h4)
    omega

/-- **Notebook line 2679 (page 61): "Also, f₀ = Q (∵ Q = ᑫQ_a ⇒ a + Qa > q)".**

*Faithfulness: FAITHFUL, DETAIL ADDED.* -/
theorem freq_zero (ha : 2 ≤ a) (hcop : Nat.Coprime a q) : freq a q 0 = q / a := by
  have ha0 : 0 < a := by omega
  have hQ := Nat.div_add_mod q a
  have hr := rem_pos ha hcop
  have hr' := Nat.mod_lt q ha0
  have hset : ((Icc 1 (q - 1)).filter fun n => a * n / q = 0) = Icc 1 (q / a) := by
    ext n
    rw [mem_filter, mem_Icc, mem_Icc, Nat.div_eq_zero_iff]
    generalize q / a = Q at *
    generalize q % a = r at *
    constructor
    · rintro ⟨⟨hn1, hn2⟩, hd⟩
      have hlt : a * n < q := hd.resolve_left (by omega)
      refine ⟨hn1, ?_⟩
      by_contra hc
      have h1 := Nat.mul_le_mul_left a (by omega : Q + 1 ≤ n)
      have h2 : a * (Q + 1) = a * Q + a := by ring
      omega
    · rintro ⟨hn1, hn2⟩
      have h1 := Nat.mul_le_mul_left a hn2
      have h2 : n ≤ a * n := Nat.le_mul_of_pos_left n ha0
      exact ⟨⟨hn1, by omega⟩, Or.inr (by omega)⟩
  rw [freq, hset, Nat.card_Icc, Nat.add_sub_cancel]

/-- **Notebook lines 2670–2672 and 2713, "To prove f_m = Q + k".** "f_m = Q + k, where k = 0, if ʳᵐR_a ≤
a − r; = 1, if ʳᵐR_a > a − r", with `Q = ᑫQ_a`, `r = ᑫR_a` (and `ᑫᵐR_a = ʳᵐR_a`, `criterion_rem`).

Needs `a ≥ 2` and that `a`, `q` have no common factor (in the notebook `q` is a prime above `a`).

*Faithfulness: FAITHFUL, DETAIL ADDED. The page's proof, with its pieces made exact: `f₀ = Q`; block `k`
starts at `n_k` with remainder `a − ᑫᵏR_a` (`block_start`); it holds `Q + 1` members exactly when that
remainder is below `r` (`block_iff`). The page's intermediate claim about "quotient breakers" (that the
remainders at the *ends* of the blocks are `ᵏᵐR_a`) is true only of the starts of the blocks, which is
where it is used.* -/
theorem freq_eq (ha : 2 ≤ a) (hcop : Nat.Coprime a q) {m : ℕ} (hm : m < a) :
    freq a q m = q / a + if a - q % a < (q * m) % a then 1 else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · rw [freq_zero ha hcop]
    simp
  · have hset : ((Icc 1 (q - 1)).filter fun n => a * n / q = m)
        = Ico (q * m / a + 1)
          (q * m / a + 1 + (q / a + if a - q % a < (q * m) % a then 1 else 0)) := by
      ext n
      rw [mem_filter]
      exact block_iff ha hcop h0 hm n
    rw [freq, hset, Nat.card_Ico, Nat.add_sub_cancel_left]

/-- **Notebook line 2650 (page 60): "Now ᑫᵐR_a = ʳᵐR_a".** -/
theorem criterion_rem (a q m : ℕ) : (q * m) % a = (q % a * m) % a := by
  rw [Nat.mod_mul_mod]

/-- Every frequency is `Q` or `Q + 1` (lines 2587–2588: "the no. of frequencies with value Q and Q + 1"). -/
theorem freq_eq_or (ha : 2 ≤ a) (hcop : Nat.Coprime a q) {m : ℕ} (hm : m < a) :
    freq a q m = q / a ∨ freq a q m = q / a + 1 := by
  rw [freq_eq ha hcop hm]
  split_ifs <;> simp

/-! ## The symmetry `f_m = f_{a−1−m}` (lines 2646–2666; page 60) -/

/-- **Notebook lines 2651–2661 (page 60).** "∴ If k = 1, ʳᵐR_a > a − r … ⇒ r + ʳᵐR_a > a. Now
△ₐ(r + ʳᵐR_a) = △ₐ(r + rm) = △ₐ(ʳ⁽ᵐ⁺¹⁾R_a) ∴ r + ʳᵐR_a = a + ʳ⁽ᵐ⁺¹⁾R_a. Now, ʳ⁽ᵐ⁺¹⁾R_a = ʳ⁽ᵃ⁻⁽ᵃ⁻ᵐ⁻¹⁾⁾R_a =
a − ʳ⁽ᵃ⁻ᵐ⁻¹⁾R_a ∴ r + ʳᵐR_a = 2a − ʳ⁽ᵃ⁻¹⁻ᵐ⁾R_a ⇒ ʳ⁽ᵃ⁻¹⁻ᵐ⁾R_a = a − r + a − ʳᵐR_a … > a − r ∴ If ʳᵐR_a > a − r,
ʳ⁽ᵃ⁻¹⁻ᵐ⁾R_a > a − r."

*Faithfulness: FAITHFUL (the page's steps, in the same order).* -/
theorem criterion_symm {a r m : ℕ} (hr : r < a) (hm : m < a) (h : a - r < (r * m) % a) :
    a - r < (r * (a - 1 - m)) % a := by
  have ha0 : 0 < a := by omega
  have hs' := Nat.mod_lt (r * m) ha0
  have ht' := Nat.mod_lt (r * (m + 1)) ha0
  have hu' := Nat.mod_lt (r * (a - 1 - m)) ha0
  -- △(r + ʳᵐR_a) = △(r + rm) = △(r(m+1))
  have h2 : (r + (r * m) % a) % a = (r * (m + 1)) % a := by
    rw [Nat.add_mod_mod]
    congr 1
    ring
  -- ʳ⁽ᵐ⁺¹⁾R_a + ʳ⁽ᵃ⁻ᵐ⁻¹⁾R_a is a multiple of a
  have h4 : ((r * (m + 1)) % a + (r * (a - 1 - m)) % a) % a = 0 := by
    rw [← Nat.add_mod, ← Nat.mul_add, show m + 1 + (a - 1 - m) = a by omega, Nat.mul_mod_left]
  generalize (r * m) % a = s at *
  generalize (r * (m + 1)) % a = t at *
  generalize (r * (a - 1 - m)) % a = u at *
  -- r + ʳᵐR_a > a
  have h1 : a < r + s := by omega
  -- ∴ r + ʳᵐR_a = a + ʳ⁽ᵐ⁺¹⁾R_a
  have h3 : r + s = a + t := by
    have e1 : (r + s) % a = r + s - a := by
      rw [Nat.mod_eq_sub_mod h1.le, Nat.mod_eq_of_lt (by omega)]
    rw [e1] at h2
    omega
  -- ʳ⁽ᵐ⁺¹⁾R_a = a − ʳ⁽ᵃ⁻ᵐ⁻¹⁾R_a
  have h5 : t + u = a :=
    Nat.eq_of_dvd_of_lt_two_mul (by omega) (Nat.dvd_of_mod_eq_zero h4) (by omega)
  -- ∴ ʳ⁽ᵃ⁻¹⁻ᵐ⁾R_a = a − r + a − ʳᵐR_a > a − r
  omega

/-- **Notebook lines 2646 and 2662–2666, "To prove that f_m = f_{a−1−m}".** "and hence f_m = Q + 1 ⟺
f_{a−1−m} = Q + 1 … ∴ If f_m = Q, f_{a−1−m} ≠ Q + 1 = Q ∴ f_m = f_{a−1−m}. Hence proved."

*Faithfulness: FAITHFUL (from `freq_eq` and `criterion_symm`, as on the page).* -/
theorem freq_symm (ha : 2 ≤ a) (hcop : Nat.Coprime a q) {m : ℕ} (hm : m < a) :
    freq a q m = freq a q (a - 1 - m) := by
  have ha0 : 0 < a := by omega
  have hr' := Nat.mod_lt q ha0
  rw [freq_eq ha hcop hm, freq_eq ha hcop (by omega : a - 1 - m < a), criterion_rem a q m,
    criterion_rem a q (a - 1 - m)]
  have hiff : a - q % a < (q % a * m) % a ↔ a - q % a < (q % a * (a - 1 - m)) % a := by
    constructor
    · exact criterion_symm hr' hm
    · intro h
      have h2 := criterion_symm hr' (by omega : a - 1 - m < a) h
      rwa [show a - 1 - (a - 1 - m) = m by omega] at h2
  simp only [hiff]

/-! ## The sums of the frequencies (lines 2586, 2716–2743; pages 61, 62) -/

/-- **Notebook lines 2586, 2636.** "f₀ + … + f_{m−1} = P − 1": every `n` from 1 to `q − 1` is counted once.

*Faithfulness: FAITHFUL, DETAIL ADDED (the page takes it as known).* -/
theorem sum_freq (a : ℕ) (hq : 0 < q) (ha : 0 < a) : ∑ m ∈ range a, freq a q m = q - 1 := by
  have hmaps : Set.MapsTo (fun n => a * n / q) (↑(Icc 1 (q - 1)) : Set ℕ) (↑(range a) : Set ℕ) := by
    intro n hn
    have hn' := mem_Icc.mp (mem_coe.mp hn)
    rw [mem_coe, mem_range, Nat.div_lt_iff_lt_mul hq]
    exact (Nat.mul_lt_mul_left ha).mpr (by omega)
  have h := card_eq_sum_card_fiberwise hmaps
  rw [Nat.card_Icc] at h
  unfold freq
  omega

/-- `q > 0`, since `a ≥ 2` and `q` have no common factor. -/
theorem q_pos (ha : 2 ≤ a) (hcop : Nat.Coprime a q) : 0 < q := by
  have hr := rem_pos ha hcop
  rcases Nat.eq_zero_or_pos q with h0 | h0
  · rw [h0] at hr
    simp at hr
  · exact h0

/-- **Notebook line 2716 (page 61): "Obviously n₁ = f₀ + 1, n₂ = f₀ + f₁ + 1, …, n_k = f₀ + f₁ + … + f_{k−1} +
1".** The `n` whose quotient is below `k` are exactly `1, 2, …, ᑫᵏQ_a`; the next one, `n_k = ᑫᵏQ_a + 1`, is the
first with quotient `k`. -/
theorem quot_lt_set (ha : 2 ≤ a) (hcop : Nat.Coprime a q) {k : ℕ} (hk : k < a) :
    ((Icc 1 (q - 1)).filter fun n => a * n / q < k) = Icc 1 (q * k / a) := by
  have ha0 : 0 < a := by omega
  have hq0 := q_pos ha hcop
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  have hA := Nat.div_add_mod (q * k) a
  have hs := mul_rem_pos hcop hk0 hk
  have hs' := Nat.mod_lt (q * k) ha0
  have h4 : q * k / a < q := by
    rw [Nat.div_lt_iff_lt_mul ha0]
    exact (Nat.mul_lt_mul_left hq0).mpr hk
  ext n
  rw [mem_filter, mem_Icc, mem_Icc, Nat.div_lt_iff_lt_mul hq0]
  have h3 : k * q = q * k := mul_comm k q
  generalize q * k / a = A at *
  generalize (q * k) % a = s at *
  constructor
  · rintro ⟨⟨hn1, hn2⟩, hlt⟩
    refine ⟨hn1, ?_⟩
    by_contra hc
    have h1 := Nat.mul_le_mul_left a (by omega : A + 1 ≤ n)
    have h2 : a * (A + 1) = a * A + a := by ring
    omega
  · rintro ⟨hn1, hn2⟩
    have h1 := Nat.mul_le_mul_left a hn2
    exact ⟨⟨hn1, by omega⟩, by omega⟩

/-- Among `1, …, ᑫᵏQ_a` the `n` with quotient `i < k` are all the `n` with quotient `i`. -/
theorem fiber_card (ha : 2 ≤ a) (hcop : Nat.Coprime a q) {k : ℕ} (hk : k < a) {i : ℕ} (hi : i < k) :
    ((Icc 1 (q * k / a)).filter fun n => a * n / q = i).card = freq a q i := by
  rw [← quot_lt_set ha hcop hk, filter_filter, freq]
  congr 1
  ext n
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨h1, -, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨h1, by rw [h3]; exact hi, h3⟩

/-- **Notebook lines 2716–2729 (pages 61, 62).** "Obviously n₁ = f₀ + 1, n₂ = f₀ + f₁ + 1, …, n_k = f₀ + f₁ +
… + f_{k−1} + 1 … Let Σ₀^{k−1} fᵢ + 1 = S ∴ ᵃˢR_q = a − ᑫᵏR_a. Also ᵃˢQ_q = k ∴ aS = q·ᵃˢQ_q + ᵃˢR_q = qk + a
− ᑫᵏR_a = a(ᑫᵏQ_a + 1) ⇒ S = ᑫᵏQ_a + 1 ⇒ Σ₀^{k−1} fᵢ = ᑫᵏQ_a."

*Faithfulness: FAITHFUL, DETAIL ADDED. "Obviously n_k = f₀ + … + f_{k−1} + 1" is made the statement that the
`n` with quotient below `k` are exactly `1, …, ᑫᵏQ_a` (`quot_lt_set`).* -/
theorem sum_freq_lt (ha : 2 ≤ a) (hcop : Nat.Coprime a q) {k : ℕ} (hk : k < a) :
    ∑ i ∈ range k, freq a q i = q * k / a := by
  have hmaps : Set.MapsTo (fun n => a * n / q)
      (↑((Icc 1 (q - 1)).filter fun n => a * n / q < k) : Set ℕ) (↑(range k) : Set ℕ) := by
    intro n hn
    exact mem_coe.mpr (mem_range.mpr (mem_filter.mp (mem_coe.mp hn)).2)
  have h := card_eq_sum_card_fiberwise hmaps
  rw [quot_lt_set ha hcop hk, Nat.card_Icc, Nat.add_sub_cancel] at h
  rw [sum_congr rfl fun i hi => fiber_card ha hcop hk (mem_range.mp hi)] at h
  exact h.symm

/-- **Notebook lines 2742–2743 (page 62).** "Also Σ_{i=0}^{m} fᵢ − Σ_{i=0}^{m−1} fᵢ = f_m ⇒ ᑫ⁽ᵐ⁺¹⁾Q_a − ᑫᵐQ_a
= f_m", for `m < a − 1`.

*Faithfulness: FAITHFUL.* -/
theorem freq_eq_sub (ha : 2 ≤ a) (hcop : Nat.Coprime a q) {m : ℕ} (hm : m + 1 < a) :
    freq a q m = q * (m + 1) / a - q * m / a := by
  have h1 := sum_freq_lt ha hcop hm
  have h2 := sum_freq_lt ha hcop (by omega : m < a)
  rw [sum_range_succ, h2] at h1
  omega

/-! ## How many frequencies are `Q + 1` (lines 2580–2641; pages 59, 60) -/

/-- **Notebook lines 2635–2641, "Aliter" (page 60).** "f₀ + … + f_{m−1} = P − 1. Let x and y denote the same
in 0 to m − 1, ∴ Qx + (Q+1)y = P − 1 …(i), x + y = m …(ii). Solving, y = P − 1 − Qm = ᴾR_m − 1 (for all m)":
the number of frequencies with value `Q + 1` is `ᑫR_a − 1`.

*Faithfulness: FAITHFUL.* -/
theorem count_high (ha : 2 ≤ a) (hcop : Nat.Coprime a q) :
    ((range a).filter fun m => freq a q m = q / a + 1).card = q % a - 1 := by
  have ha0 : 0 < a := by omega
  have hr := rem_pos ha hcop
  have hQ := Nat.div_add_mod q a
  have hq0 : 0 < q := by omega
  have hsum := sum_freq a hq0 ha0
  -- Σ f = Q·a + y
  have h1 : ∑ m ∈ range a, freq a q m
      = a * (q / a) + ((range a).filter fun m => a - q % a < (q * m) % a).card := by
    rw [sum_congr rfl fun m hm => freq_eq ha hcop (mem_range.mp hm), sum_add_distrib, sum_const,
      card_range, smul_eq_mul, card_filter]
  have h2 : ((range a).filter fun m => freq a q m = q / a + 1)
      = (range a).filter fun m => a - q % a < (q * m) % a := by
    refine filter_congr fun m hm => ?_
    rw [freq_eq ha hcop (mem_range.mp hm)]
    split_ifs with h <;> simp [h]
  rw [h2]
  omega

/-- **Notebook lines 2628–2632 (page 60).** "∴ No. of frequencies with value = Q = m − z = m − ᴾR_m + 1 =
ᴾ⁽ᵐ⁻¹⁾R_m + 1."

*Faithfulness: FAITHFUL.* -/
theorem count_low (ha : 2 ≤ a) (hcop : Nat.Coprime a q) :
    ((range a).filter fun m => freq a q m = q / a).card = a - q % a + 1 := by
  have ha0 : 0 < a := by omega
  have hr := rem_pos ha hcop
  have hr' := Nat.mod_lt q ha0
  have h1 := count_high ha hcop
  have h2 := card_filter_add_card_filter_not (s := range a) (fun m => freq a q m = q / a + 1)
  have h3 : ((range a).filter fun m => ¬ freq a q m = q / a + 1)
      = (range a).filter fun m => freq a q m = q / a := by
    refine filter_congr fun m hm => ?_
    rcases freq_eq_or ha hcop (mem_range.mp hm) with h | h <;> rw [h] <;> simp
  rw [h3, card_range] at h2
  generalize q % a = r at *
  omega

/-- The second form on the page: `a − ᑫR_a = ᑫ⁽ᵃ⁻¹⁾R_a`. -/
theorem second_form (ha : 2 ≤ a) (hcop : Nat.Coprime a q) : (q * (a - 1)) % a = a - q % a := by
  have ha0 : 0 < a := by omega
  have hr := rem_pos ha hcop
  have hr' := Nat.mod_lt q ha0
  have h1 : (q * (a - 1) + q) % a = 0 := by
    rw [show q * (a - 1) + q = q * a by
      have : a - 1 + 1 = a := by omega
      calc q * (a - 1) + q = q * (a - 1 + 1) := by ring
        _ = q * a := by rw [this]]
    exact Nat.mul_mod_left q a
  have h2 : ((q * (a - 1)) % a + q % a) % a = 0 := by rw [← Nat.add_mod]; exact h1
  have hu' := Nat.mod_lt (q * (a - 1)) ha0
  have h3 : (q * (a - 1)) % a + q % a = a :=
    Nat.eq_of_dvd_of_lt_two_mul (by omega) (Nat.dvd_of_mod_eq_zero h2) (by omega)
  omega

/-! ### The first proof, by halves (lines 2582–2630; pages 59, 60) -/

/-- A sum of `2h` terms that reads the same backwards is twice the sum of the first `h`. -/
theorem sum_symm_even {g : ℕ → ℕ} {h : ℕ} (hg : ∀ m < 2 * h, g m = g (2 * h - 1 - m)) :
    ∑ m ∈ range (2 * h), g m = 2 * ∑ m ∈ range h, g m := by
  have hrefl := sum_range_reflect g h
  have hsecond : ∑ x ∈ range h, g (h + x) = ∑ x ∈ range h, g x := by
    rw [← hrefl]
    refine sum_congr rfl fun x hx => ?_
    have hx' := mem_range.mp hx
    rw [hg (h + x) (by omega)]
    congr 1
    omega
  calc ∑ m ∈ range (2 * h), g m = ∑ m ∈ range (h + h), g m := by rw [two_mul]
    _ = ∑ x ∈ range h, g x + ∑ x ∈ range h, g (h + x) := sum_range_add g h h
    _ = 2 * ∑ m ∈ range h, g m := by rw [hsecond, two_mul]

/-- A sum of `2h + 1` terms that reads the same backwards is twice the sum of the first `h`, plus the
middle term. -/
theorem sum_symm_odd {g : ℕ → ℕ} {h : ℕ} (hg : ∀ m < 2 * h + 1, g m = g (2 * h - m)) :
    ∑ m ∈ range (2 * h + 1), g m = 2 * ∑ m ∈ range h, g m + g h := by
  have hrefl := sum_range_reflect g h
  have hsecond : ∑ x ∈ range h, g (h + (x + 1)) = ∑ x ∈ range h, g x := by
    rw [← hrefl]
    refine sum_congr rfl fun x hx => ?_
    have hx' := mem_range.mp hx
    rw [hg (h + (x + 1)) (by omega)]
    congr 1
    omega
  calc ∑ m ∈ range (2 * h + 1), g m = ∑ m ∈ range (h + (h + 1)), g m := by
        rw [show 2 * h + 1 = h + (h + 1) by ring]
    _ = ∑ x ∈ range h, g x + ∑ x ∈ range (h + 1), g (h + x) := sum_range_add g h (h + 1)
    _ = ∑ x ∈ range h, g x + (∑ x ∈ range h, g (h + (x + 1)) + g (h + 0)) := by
        rw [sum_range_succ' (fun x => g (h + x)) h]
    _ = 2 * ∑ m ∈ range h, g m + g h := by rw [hsecond, add_zero, two_mul, add_assoc]

/-- The sum of the first `h` frequencies is `Qh` plus the number of them that are `Q + 1`: the page's
"Qx + (Q+1)y" with "x + y" the number of terms. -/
theorem sum_first (ha : 2 ≤ a) (hcop : Nat.Coprime a q) {h : ℕ} (hh : h ≤ a) :
    ∑ m ∈ range h, freq a q m
      = (q / a) * h + ((range h).filter fun m => freq a q m = q / a + 1).card := by
  have h2 : ((range h).filter fun m => freq a q m = q / a + 1)
      = (range h).filter fun m => a - q % a < (q * m) % a := by
    refine filter_congr fun m hm => ?_
    rw [freq_eq ha hcop (by have := mem_range.mp hm; omega)]
    split_ifs with h' <;> simp [h']
  rw [h2, sum_congr rfl fun m hm => freq_eq ha hcop (by have := mem_range.mp hm; omega),
    sum_add_distrib, sum_const, card_range, smul_eq_mul, card_filter, mul_comm]

/-- **Notebook lines 2582–2594, Case I: `a` even.** "Obviously f_r = f_{m−1−r} … ∴ f₀ + f₁ + … + f_{m/2−1} =
(P−1)/2 … let x and y denote the no. of frequencies with value Q and Q + 1 respectively … ∴ Qx + (Q+1)y =
(P−1)/2 …(i). Also x + y = m/2 …(ii). Solving, we get y = (P − 1 − Qm)/2. Now, P − Qm = ᴾR_m ∴ y =
(ᴾR_m − 1)/2", and "z = 2y = ᴾR_m − 1": with `a = 2h`, twice the number of `Q + 1` among `f₀, …, f_{h−1}` is
`ᑫR_a − 1`.

*Faithfulness: FAITHFUL.* -/
theorem case_I {h : ℕ} (hh : 1 ≤ h) (hcop : Nat.Coprime (2 * h) q) :
    2 * ((range h).filter fun m => freq (2 * h) q m = q / (2 * h) + 1).card = q % (2 * h) - 1 := by
  have ha : 2 ≤ 2 * h := by omega
  have hr := rem_pos ha hcop
  have hQ := Nat.div_add_mod q (2 * h)
  have hq0 : 0 < q := by omega
  -- f₀ + … + f_{h−1} = (q − 1)/2
  have hsym : ∑ m ∈ range (2 * h), freq (2 * h) q m = 2 * ∑ m ∈ range h, freq (2 * h) q m :=
    sum_symm_even fun m hm => freq_symm ha hcop hm
  rw [sum_freq (2 * h) hq0 (by omega), sum_first ha hcop (by omega)] at hsym
  have e : 2 * (q / (2 * h) * h) = 2 * h * (q / (2 * h)) := by ring
  omega

/-- **Notebook lines 2602–2610, Case II: `a` odd.** "but f_{(m−1)/2} doesn't have a pair. Also … 2 Σ_{i=0}^{(m−3)/2}
fᵢ + f_{(m−1)/2} = P − 1 … ∴ f_{(m−1)/2} must be even (as LHS, RHS ∈ Z)": with `a = 2h + 1` and `q` odd, the
middle frequency `f_h` is even.

*Faithfulness: FAITHFUL.* -/
theorem middle_even {h : ℕ} (hh : 1 ≤ h) (hcop : Nat.Coprime (2 * h + 1) q) (hq : Odd q) :
    2 * ∑ m ∈ range h, freq (2 * h + 1) q m + freq (2 * h + 1) q h = q - 1 ∧
      Even (freq (2 * h + 1) q h) := by
  have ha : 2 ≤ 2 * h + 1 := by omega
  have hr := rem_pos ha hcop
  have hq0 : 0 < q := hq.pos
  have hsym : ∑ m ∈ range (2 * h + 1), freq (2 * h + 1) q m
      = 2 * ∑ m ∈ range h, freq (2 * h + 1) q m + freq (2 * h + 1) q h :=
    sum_symm_odd fun m hm => by
      rw [freq_symm ha hcop hm]
      congr 1
  rw [sum_freq (2 * h + 1) hq0 (by omega)] at hsym
  refine ⟨hsym.symm, ?_⟩
  obtain ⟨c, hc⟩ := hq
  rw [Nat.even_iff]
  omega

/-- **Notebook lines 2609–2610.** "Since f_{(m−1)/2} = Q or Q + 1, ∴ f_{(m−1)/2} = Q, if Q is even; = Q + 1, if
Q is odd."

*Faithfulness: FAITHFUL.* -/
theorem middle_value {h : ℕ} (hh : 1 ≤ h) (hcop : Nat.Coprime (2 * h + 1) q) (hq : Odd q) :
    (Even (q / (2 * h + 1)) → freq (2 * h + 1) q h = q / (2 * h + 1)) ∧
      (Odd (q / (2 * h + 1)) → freq (2 * h + 1) q h = q / (2 * h + 1) + 1) := by
  have ha : 2 ≤ 2 * h + 1 := by omega
  have heven := (middle_even hh hcop hq).2
  rw [Nat.even_iff] at heven
  constructor
  · intro hQ
    rw [Nat.even_iff] at hQ
    rcases freq_eq_or ha hcop (by omega : h < 2 * h + 1) with h1 | h1
    · exact h1
    · omega
  · intro hQ
    rw [Nat.odd_iff] at hQ
    rcases freq_eq_or ha hcop (by omega : h < 2 * h + 1) with h1 | h1
    · omega
    · exact h1

/-- **Notebook lines 2611–2628, Case II, Subcases I and II (page 60).** "Subcase I: Q is even, Qx + (Q+1)y =
(P − 1 − Q)/2 …(i). Also, x + y = (m−1)/2 …(ii). Solving, y = (P − 1 − Qm)/2 = (ᴾR_m − 1)/2 ∴ z = 2y = ᴾR_m − 1.
Subcase II: If Q is odd, Here, Qx + (Q+1)y = (P − 1 − (Q+1))/2 …(i), x + y = (m−1)/2 …(ii). Solving, y =
(P − Qm)/2 − 1 = ᴾR_m/2 − 1 ∴ z = 2y + 1 (1, for f_{(m−1)/2} = Q + 1) = ᴾR_m − 1."

With `a = 2h + 1`, `y` the number of `Q + 1` among `f₀, …, f_{h−1}`: `2y = r − 1` if `Q` is even and
`2y + 1 = r − 1` if `Q` is odd.

*Faithfulness: FAITHFUL.* -/
theorem case_II {h : ℕ} (hh : 1 ≤ h) (hcop : Nat.Coprime (2 * h + 1) q) (hq : Odd q) :
    (Even (q / (2 * h + 1)) →
        2 * ((range h).filter fun m => freq (2 * h + 1) q m = q / (2 * h + 1) + 1).card
          = q % (2 * h + 1) - 1) ∧
      (Odd (q / (2 * h + 1)) →
        2 * ((range h).filter fun m => freq (2 * h + 1) q m = q / (2 * h + 1) + 1).card + 1
          = q % (2 * h + 1) - 1) := by
  have ha : 2 ≤ 2 * h + 1 := by omega
  have hr := rem_pos ha hcop
  have hQ := Nat.div_add_mod q (2 * h + 1)
  have hsum := (middle_even hh hcop hq).1
  rw [sum_first ha hcop (by omega)] at hsum
  have hmid := middle_value hh hcop hq
  have e : (2 * h + 1) * (q / (2 * h + 1)) = 2 * (q / (2 * h + 1) * h) + q / (2 * h + 1) := by ring
  constructor
  · intro hQe
    have := hmid.1 hQe
    omega
  · intro hQo
    have := hmid.2 hQo
    omega

/-! ## Where the frequencies `Q + 1` stand (lines 2732–2741; page 62) -/

/-- **Notebook lines 2732–2741 (page 62).** "We know, f_t = Q + 1 where t = g₀ + g₁ + … + g_m, m < a − 1,
where g is frequency dist. of rn w.r.t. a ∴ Σ₀^m gᵢ = ʳ¹⁽ᵐ⁺¹⁾Q_r, where r₁ = ᵃR_r. Clearly, since m varies
from 0 to r − 2, ∴ t can attain r − 1 values ∴ f_t where t = ʳ¹⁽ᵐ⁺¹⁾Q_r, 0 ≤ m < a − 1, = Q + 1."

The idea is right: `f_t = Q + 1` exactly at the places `t = g₀ + … + g_m`, where the `g` are the frequencies
for the pair `(r, a)` in place of `(a, q)`; there are `r − 1` of them (`count_high`). **The formula for
those places is a slip**: by the notebook's own result `sum_freq_lt` for the pair `(r, a)`,
`g₀ + … + g_m = ᵃ⁽ᵐ⁺¹⁾Q_r`, not `ʳ¹⁽ᵐ⁺¹⁾Q_r` with `r₁ = ᵃR_r`; and the range is `0 ≤ m < r − 1`
(`high_places_example`).

The corrected statement: `f_t = Q + 1` if and only if `t = ᵃʲQ_r` for some `1 ≤ j ≤ r − 1`.

*Faithfulness: CORRECTED. The corrected statement is proved from the criterion `f_t = Q + 1 ⟺ ʳᵗR_a > a − r`
directly; the page's route (through the frequencies of the pair `(r, a)`) is not followed line by line.* -/
theorem high_places (ha : 2 ≤ a) (hcop : Nat.Coprime a q) {t : ℕ} (ht : t < a) :
    freq a q t = q / a + 1 ↔ ∃ j, 1 ≤ j ∧ j < q % a ∧ t = a * j / (q % a) := by
  have ha0 : 0 < a := by omega
  have hr := rem_pos ha hcop
  have hr' := Nat.mod_lt q ha0
  have hcr : Nat.Coprime a (q % a) := by
    rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]
    exact hcop
  rw [freq_eq ha hcop ht, criterion_rem]
  have hiff : (q / a + (if a - q % a < (q % a * t) % a then 1 else 0) = q / a + 1)
      ↔ a - q % a < (q % a * t) % a := by
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨fun h1 => absurd h1 (by omega), fun h1 => absurd h1 h⟩
  rw [hiff]
  have hB := Nat.div_add_mod (q % a * t) a
  have hs' := Nat.mod_lt (q % a * t) ha0
  generalize q % a = r at *
  generalize r * t / a = B at *
  generalize r * t % a = s at *
  constructor
  · intro h
    have h1 : a * (B + 1) = a * B + a := by ring
    refine ⟨B + 1, by omega, ?_, ?_⟩
    · have h2 : r * (t + 1) = r * t + r := by ring
      have h3 : r * (t + 1) ≤ r * a := Nat.mul_le_mul_left r (by omega)
      have h4 : a * (B + 1) < a * r := by
        rw [mul_comm a r]
        omega
      exact Nat.lt_of_mul_lt_mul_left h4
    · symm
      apply Nat.div_eq_of_lt_le
      · rw [mul_comm t r]
        omega
      · have h2 : (t + 1) * r = r * t + r := by ring
        omega
  · rintro ⟨j, hj1, hj2, rfl⟩
    have hr0 : 0 < r := by omega
    have h1 : r * (a * j / r) ≤ a * j := Nat.mul_div_le _ _
    have h2 : a * j < r * (a * j / r + 1) := Nat.lt_mul_div_succ _ hr0
    have hne : r * (a * j / r) ≠ a * j := by
      intro heq
      have hd : r ∣ a * j := ⟨a * j / r, heq.symm⟩
      have hd2 : r ∣ j := Nat.Coprime.dvd_of_dvd_mul_left hcr.symm hd
      exact absurd (Nat.le_of_dvd (by omega) hd2) (by omega)
    generalize a * j / r = t' at *
    have h3 : r * (t' + 1) = r * t' + r := by ring
    have hjB : B + 1 ≤ j := by
      by_contra hc
      have := Nat.mul_le_mul_left a (by omega : j ≤ B)
      omega
    have h4 := Nat.mul_le_mul_left a hjB
    have h5 : a * (B + 1) = a * B + a := by ring
    omega

/-- The slip of lines 2734–2740 on `a = 5`, `q = 7` (`r = 2`, `Q = 1`, `r₁ = ᵃR_r = 1`): the only frequency
equal to `Q + 1 = 2` is `f₂`; `ᵃ·¹Q_r = 5/2 = 2` is right, the page's `ʳ¹·¹Q_r = 1/2 = 0` is not. -/
theorem high_places_example :
    ((range 5).filter fun t => freq 5 7 t = 7 / 5 + 1) = {5 * 1 / (7 % 5)} ∧
      5 * 1 / (7 % 5) = 2 ∧ (5 % (7 % 5)) * 1 / (7 % 5) = 0 := by
  decide

end Rediscovery.V3.Freq2297
