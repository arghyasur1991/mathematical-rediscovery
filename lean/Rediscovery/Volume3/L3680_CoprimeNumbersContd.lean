import Mathlib

/-!
# Volume 3, lines 4154–4193: "Chapter 9 Contd." (the function `d(x)` at the primes and at their squares)

Notebook: `diary/volume_3/advanced_mathematics.md` lines 4154–4193.

**What it continues.** Chapter 9, "Coprime Numbers", is lines 3302–3377 (another file). There the notebook
takes Legendre's count of the primes from Volume 1 (§4.8), in the approximate form
`P(a) ≈ a·Π_{i=1}^{P(√a)} (1 − 1/P_i) + P(√a)`, and calls the relative error

`d(x) = Π_{i=1}^{P(√x)} (1 − 1/P_i) − (P(x) − P(√x))/x`

(`P(x)` the number of primes up to `x`, `P_i` the `i`-th prime). Its "Property 1" said that `d(x)` is
continuous everywhere and differentiable except at `x = P²`. This continuation corrects Property 1: `d` is
not continuous at a prime either. It computes the two jumps: `−1/P` at a prime `P`, and `(1 − mP)/P²` at
`P²`, where `m = Π_{P_i < P} (1 − 1/P_i)`, and shows both are falls (`m > 1/P`).

The formula for `d(x)` is read from `page93.jpg`.

| Notebook | Meaning | Lean |
|---|---|---|
| `P(x)` | the number of primes not above `x` | `primePi x` (`Nat.primeCounting ⌊x⌋₊`) |
| `P` | a prime number | `P` with `hP : P.Prime` |
| `Π_{i=1}^{P(√x)} (1 − 1/P_i)` | the product over the primes not above `√x` | `prodTo ⌊√x⌋₊` |
| `d(x)` | the relative deviation | `d x` |
| `a`, `b`, `m` | `P(P)`, `P(√P)`, the product (at a prime); at `P²` the page uses the same letters for `P(P²)`, the number of primes below `P`, and the product over them | written out |
| `Lt_{x→P⁻}` | the limit from the left | `Tendsto … (𝓝[<] P)` |
-/

namespace Rediscovery.V3.Coprime3680

open Real Filter Topology Finset

/-- `P(x)`: the number of primes not above `x`. -/
noncomputable def primePi (x : ℝ) : ℕ := Nat.primeCounting ⌊x⌋₊

/-- `Π (1 − 1/P_i)` over the primes not above `n`. -/
noncomputable def prodTo (n : ℕ) : ℝ := ∏ p ∈ (range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))

/-- **Notebook lines 3311–3320 (Chapter 9) and 3696 (`page93.jpg`).**
`d(x) = Π_{i=1}^{P(√x)} (1 − 1/P_i) − (P(x) − P(√x))/x`. -/
noncomputable def d (x : ℝ) : ℝ := prodTo ⌊√x⌋₊ - ((primePi x : ℝ) - primePi (√x)) / x

/-! ## Helpers: whole parts, counting primes, the product -/

theorem floor_of_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (h1 : (n : ℝ) - 1 < x) (h2 : x < n) :
    ⌊x⌋₊ = n - 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Nat.floor_eq_iff (by linarith), Nat.cast_sub hn, Nat.cast_one]
  constructor <;> linarith

theorem floor_sqrt_of {s : ℕ} {x : ℝ} (h1 : (s : ℝ) ^ 2 ≤ x) (h2 : x < ((s : ℝ) + 1) ^ 2) :
    ⌊√x⌋₊ = s := by
  rw [Nat.floor_eq_iff (Real.sqrt_nonneg x)]
  constructor
  · calc (s : ℝ) = √((s : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg s)).symm
      _ ≤ √x := Real.sqrt_le_sqrt h1
  · calc √x < √(((s : ℝ) + 1) ^ 2) := Real.sqrt_lt_sqrt (le_trans (sq_nonneg _) h1) h2
      _ = (s : ℝ) + 1 := Real.sqrt_sq (by positivity)

/-- At a prime the count of primes goes up by one. -/
theorem primeCounting_pred_of_prime {P : ℕ} (hP : P.Prime) :
    Nat.primeCounting (P - 1) + 1 = Nat.primeCounting P := by
  obtain ⟨k, rfl⟩ : ∃ k, P = k + 1 := ⟨P - 1, (Nat.sub_add_cancel hP.one_le).symm⟩
  rw [Nat.add_sub_cancel]
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ Nat.Prime (k + 1), ite_eq_left hP]

/-- At a number that is not prime it does not change. -/
theorem primeCounting_pred_of_not_prime {n : ℕ} (hn : 1 ≤ n) (h : ¬ n.Prime) :
    Nat.primeCounting (n - 1) = Nat.primeCounting n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [Nat.add_sub_cancel]
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ Nat.Prime (k + 1), ite_eq_right h, add_zero]

theorem prodTo_succ (n : ℕ) :
    prodTo (n + 1) = prodTo n * (if (n + 1).Prime then 1 - 1 / ((n + 1 : ℕ) : ℝ) else 1) := by
  unfold prodTo
  rw [Finset.range_add_one (n := n + 1), Finset.filter_insert]
  split_ifs with h
  · rw [Finset.prod_insert (by simp), mul_comm]
  · rw [mul_one]

theorem prodTo_zero : prodTo 0 = 1 := by
  unfold prodTo
  rw [show (range (0 + 1)).filter Nat.Prime = ∅ by decide, Finset.prod_empty]

/-- A prime is not a square. -/
theorem prime_ne_sq {P : ℕ} (hP : P.Prime) (s : ℕ) : s ^ 2 ≠ P := by
  intro h
  rcases (Nat.dvd_prime hP).mp ⟨s, by rw [← h]; ring⟩ with h1 | h1
  · rw [h1] at h
    have := hP.one_lt
    omega
  · rw [h1] at h
    have := hP.two_le
    nlinarith

/-! ## The fall at a prime (lines 4157–4174) -/

/-- **Notebook line 4171 (`page93.jpg`).** "Since Lt_{x→P⁻} P(x) = a − 1 but Lt_{x→P⁻} (P(√x)) = b": just
below a prime `P` the count `P(x)` is one less than at `P`, and `P(√x)` (and with it the product) is the same
as at `P`.

*Faithfulness: FAITHFUL, DETAIL ADDED (why `P(√x)` does not change: a prime is not a square, so `√x` does not
pass a whole number between `P − 1` and `P`).* -/
theorem below_prime {P : ℕ} (hP : P.Prime) {x : ℝ} (h1 : (P : ℝ) - 1 < x) (h2 : x < P) :
    (primePi x : ℝ) = (Nat.primeCounting P : ℝ) - 1 ∧ ⌊√x⌋₊ = Nat.sqrt P := by
  constructor
  · unfold primePi
    rw [floor_of_mem_Ioo hP.one_le h1 h2, ← primeCounting_pred_of_prime hP]
    push_cast
    ring
  · apply floor_sqrt_of
    · have hsq : Nat.sqrt P ^ 2 ≤ P := Nat.sqrt_le' P
      have hne := prime_ne_sq hP (Nat.sqrt P)
      have h3 : Nat.sqrt P ^ 2 + 1 ≤ P := by omega
      have h4 : ((Nat.sqrt P : ℝ)) ^ 2 + 1 ≤ P := by exact_mod_cast h3
      linarith
    · have h3 : P < (Nat.sqrt P + 1) ^ 2 := Nat.lt_succ_sqrt' P
      have h4 : (P : ℝ) < ((Nat.sqrt P : ℝ) + 1) ^ 2 := by exact_mod_cast h3
      linarith

/-- **Notebook line 4172 (`page93.jpg`).** "Also d(P) = m − (a − b)/P", with `a = P(P)`, `b = P(√P)`,
`m = Π_{i=1}^{P(√P)} (1 − 1/P_i)`. -/
theorem d_at_prime (P : ℕ) :
    d P = prodTo (Nat.sqrt P) - ((Nat.primeCounting P : ℝ) - Nat.primeCounting (Nat.sqrt P)) / P := by
  unfold d primePi
  rw [Nat.floor_natCast, Real.nat_floor_real_sqrt_eq_nat_sqrt]

/-- **Notebook lines 4167–4170 (`page93.jpg`).** "Here Lt_{x→P⁻} d(x) = Lt_{x→P⁻} Π_{i=1}^{P(√x)} (1 − 1/P_i) −
(P(x) − P(√x))/x … ∴ Above limit = Lt_{x→P⁻} m − (a − 1 − b)/P": the value of `d` just below a prime. -/
theorem d_below_prime {P : ℕ} (hP : P.Prime) {x : ℝ} (h1 : (P : ℝ) - 1 < x) (h2 : x < P) :
    d x = prodTo (Nat.sqrt P)
      - ((Nat.primeCounting P : ℝ) - 1 - Nat.primeCounting (Nat.sqrt P)) / x := by
  obtain ⟨hpi, hfl⟩ := below_prime hP h1 h2
  unfold d
  rw [hpi]
  unfold primePi
  rw [hfl]

/-- **Notebook lines 4167–4174 (`page93.jpg`).** "∴ d(P) − Lt_{x→P⁻} d(x) = −1/P. Thus d(x) takes an abrupt
fall when x → P⁻": the limit of `d` from the left at a prime `P` is `d(P) + 1/P`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the limit from the left as a limit; that the values just below `P`
are as the notebook says).* -/
theorem fall_at_prime {P : ℕ} (hP : P.Prime) : Tendsto d (𝓝[<] (P : ℝ)) (𝓝 (d P + 1 / P)) := by
  have hP0 : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne_zero
  have hcont : Tendsto
      (fun x : ℝ => prodTo (Nat.sqrt P)
        - ((Nat.primeCounting P : ℝ) - 1 - Nat.primeCounting (Nat.sqrt P)) / x)
      (𝓝[<] (P : ℝ))
      (𝓝 (prodTo (Nat.sqrt P)
        - ((Nat.primeCounting P : ℝ) - 1 - Nat.primeCounting (Nat.sqrt P)) / P)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div tendsto_id hP0)).mono_left nhdsWithin_le_nhds
  have hval : prodTo (Nat.sqrt P)
      - ((Nat.primeCounting P : ℝ) - 1 - Nat.primeCounting (Nat.sqrt P)) / P = d P + 1 / P := by
    rw [d_at_prime]
    field_simp
    ring
  rw [← hval]
  refine hcont.congr' ?_
  have hmem : Set.Ioo ((P : ℝ) - 1) P ∈ 𝓝[<] (P : ℝ) := Ioo_mem_nhdsLT (by linarith)
  filter_upwards [hmem] with x hx
  exact (d_below_prime hP hx.1 hx.2).symm

/-- **Notebook lines 4155–4162 (`page92.jpg`).** "In Property 1, there will be a change … Lets prove non
differentiability at x = P (Prime no.). Here Lt_{x→P⁻} P(x) = Lt_{x→P⁺} P(x) − 1 ∴ Lt_{h→0⁻}
(d(x+h) − d(x))/h ≠ Lt_{h→0⁺} (d(x+h) − d(x))/h. Hence the result": `d` is not continuous at a prime, so it is
not differentiable there.

This corrects Chapter 9, Property 1 (line 3322), which had "d(x) is continuous in its domain".

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's reason is the jump of `P(x)`; here the jump of `d`
itself (`fall_at_prime`) gives the discontinuity, and differentiability would give continuity.* -/
theorem not_continuousAt_prime {P : ℕ} (hP : P.Prime) : ¬ ContinuousAt d (P : ℝ) := by
  intro hc
  have h1 : Tendsto d (𝓝[<] (P : ℝ)) (𝓝 (d P)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 := tendsto_nhds_unique h1 (fall_at_prime hP)
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP.pos
  have : (1 : ℝ) / P = 0 := by linarith
  exact absurd this (one_div_pos.mpr hP0).ne'

theorem not_differentiableAt_prime {P : ℕ} (hP : P.Prime) : ¬ DifferentiableAt ℝ d (P : ℝ) :=
  fun h => not_continuousAt_prime hP h.continuousAt

/-! ## The fall at the square of a prime (lines 4180–4190) -/

/-- **Notebook line 4176 (`page93.jpg`).** "Similarly, Lt_{x→P²⁻} d(x) = m − (a − b)/P²": the value of `d`
just below `P²`. Here `m` is the product over the primes below `P`, `a = P(P²)`, and `b` the number of primes
below `P`. -/
theorem d_below_prime_sq {P : ℕ} (hP : P.Prime) {x : ℝ} (h1 : (P : ℝ) ^ 2 - 1 < x) (h2 : x < (P : ℝ) ^ 2) :
    d x = prodTo (P - 1)
      - ((Nat.primeCounting (P ^ 2) : ℝ) - Nat.primeCounting (P - 1)) / x := by
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP.one_le
  have hfloor : ⌊x⌋₊ = P ^ 2 - 1 := by
    apply floor_of_mem_Ioo (Nat.one_le_pow _ _ hP.pos)
    · push_cast
      exact h1
    · push_cast
      exact h2
  have hnp : ¬ (P ^ 2).Prime := by
    rw [sq]
    exact Nat.not_prime_mul hP.one_lt.ne' hP.one_lt.ne'
  have hsqrt : ⌊√x⌋₊ = P - 1 := by
    apply floor_sqrt_of
    · rw [Nat.cast_sub hP.one_le, Nat.cast_one]
      nlinarith
    · rw [Nat.cast_sub hP.one_le, Nat.cast_one]
      linarith
  unfold d primePi
  rw [hfloor, hsqrt, primeCounting_pred_of_not_prime (Nat.one_le_pow _ _ hP.pos) hnp]

/-- **Notebook line 4180 (`page93.jpg`).** "and d(P²) = m(1 − 1/P) − (a − (b+1))/P²". -/
theorem d_at_prime_sq {P : ℕ} (hP : P.Prime) :
    d ((P : ℝ) ^ 2) = prodTo (P - 1) * (1 - 1 / P)
      - ((Nat.primeCounting (P ^ 2) : ℝ) - (Nat.primeCounting (P - 1) + 1)) / (P : ℝ) ^ 2 := by
  have hprod : prodTo P = prodTo (P - 1) * (1 - 1 / P) := by
    have h := prodTo_succ (P - 1)
    rw [Nat.sub_add_cancel hP.one_le, ite_eq_left hP] at h
    exact h
  unfold d primePi
  rw [Real.sqrt_sq (Nat.cast_nonneg P), Nat.floor_natCast, ← Nat.cast_pow, Nat.floor_natCast, hprod,
    ← primeCounting_pred_of_prime hP]
  push_cast
  ring

/-- **Notebook lines 4180–4182 (`page93.jpg`).** "… = m − (a − b)/P² − m/P + 1/P² ∴ d(P²) − Lt_{x→P²⁻} d(x) =
(1/P²)(1 − mP)": the limit of `d` from the left at `P²` is `d(P²) − (1 − mP)/P²`.

*Faithfulness: FAITHFUL, DETAIL ADDED (as `fall_at_prime`).* -/
theorem jump_at_prime_sq {P : ℕ} (hP : P.Prime) :
    Tendsto d (𝓝[<] ((P : ℝ) ^ 2)) (𝓝 (d ((P : ℝ) ^ 2) - (1 - prodTo (P - 1) * P) / (P : ℝ) ^ 2)) := by
  have hP0 : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne_zero
  have hP2 : (P : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hP0
  have hcont : Tendsto
      (fun x : ℝ => prodTo (P - 1)
        - ((Nat.primeCounting (P ^ 2) : ℝ) - Nat.primeCounting (P - 1)) / x)
      (𝓝[<] ((P : ℝ) ^ 2))
      (𝓝 (prodTo (P - 1)
        - ((Nat.primeCounting (P ^ 2) : ℝ) - Nat.primeCounting (P - 1)) / (P : ℝ) ^ 2)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div tendsto_id hP2)).mono_left nhdsWithin_le_nhds
  have hval : prodTo (P - 1)
      - ((Nat.primeCounting (P ^ 2) : ℝ) - Nat.primeCounting (P - 1)) / (P : ℝ) ^ 2
      = d ((P : ℝ) ^ 2) - (1 - prodTo (P - 1) * P) / (P : ℝ) ^ 2 := by
    rw [d_at_prime_sq hP]
    field_simp
    ring
  rw [← hval]
  refine hcont.congr' ?_
  have hmem : Set.Ioo ((P : ℝ) ^ 2 - 1) ((P : ℝ) ^ 2) ∈ 𝓝[<] ((P : ℝ) ^ 2) := Ioo_mem_nhdsLT (by linarith)
  filter_upwards [hmem] with x hx
  exact (d_below_prime_sq hP hx.1 hx.2).symm

/-- The product over the primes up to `n` is at least `1/n`: it is part of the product
`(1 − 1/2)(1 − 1/3)…(1 − 1/n) = 1/n`, whose other factors are below 1. -/
theorem one_div_le_prodTo {n : ℕ} (hn : 1 ≤ n) : 1 / (n : ℝ) ≤ prodTo n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := prodTo_succ 0
    rw [ite_eq_right (by decide), mul_one, prodTo_zero] at h
    rw [h]
    norm_num
  | succ n hn ih =>
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [prodTo_succ]
    push_cast
    split_ifs with h
    · have h1 : (1 : ℝ) / (n + 1) = 1 / n * (1 - 1 / (n + 1)) := by
        field_simp
        ring
      have h2 : (0 : ℝ) ≤ 1 - 1 / ((n : ℝ) + 1) := by
        rw [sub_nonneg, div_le_one (by linarith)]
        linarith
      calc (1 : ℝ) / (n + 1) = 1 / n * (1 - 1 / (n + 1)) := h1
        _ ≤ prodTo n * (1 - 1 / (n + 1)) := mul_le_mul_of_nonneg_right ih h2
    · rw [mul_one]
      refine le_trans ?_ ih
      rw [div_le_div_iff_of_pos_left one_pos (by linarith) hn0]
      linarith

/-- **Notebook lines 4183–4186 (`page93.jpg`).** "Now, m = (1 − 1/P_1)…(1 − 1/P_y) such that P_y < P. Hence
m > (1 − 1/2)(1 − 1/3)…(1 − 1/P) or m > 1/P": the product over the primes below `P` is greater than `1/P`.

The comparison product telescopes: `(1/2)(2/3)…((P−1)/P) = 1/P`. A neat bound; no theorem about the primes
is used.

*Faithfulness: FAITHFUL, DETAIL ADDED (the telescoping product as an induction).* -/
theorem m_gt {P : ℕ} (hP : 2 ≤ P) : 1 / (P : ℝ) < prodTo (P - 1) := by
  have h1 := one_div_le_prodTo (show 1 ≤ P - 1 by omega)
  have h2 : (1 : ℝ) / P < 1 / ((P - 1 : ℕ) : ℝ) := by
    have hP1 : (0 : ℝ) < ((P - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < P - 1 by omega)
    have hlt : ((P - 1 : ℕ) : ℝ) < P := by exact_mod_cast (show P - 1 < P by omega)
    exact one_div_lt_one_div_of_lt hP1 hlt
  linarith

/-- **Notebook lines 4187–4190 (`page93.jpg`).** "∴ mP > 1 or 1 − mP < 0 ∴ Here also d(P²) − Lt_{x→P²⁻} d(x)
< 0. Thus d(x) takes a fall when x → P²⁻."

*Faithfulness: FAITHFUL.* -/
theorem fall_at_prime_sq {P : ℕ} (hP : P.Prime) : (1 - prodTo (P - 1) * P) / (P : ℝ) ^ 2 < 0 := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP.pos
  have hm := m_gt hP.two_le
  have hmP : 1 < prodTo (P - 1) * P := by
    rw [div_lt_iff₀ hP0] at hm
    exact hm
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- So `d` is not continuous at the square of a prime either (Chapter 9 had this, as "not differentiable at
x = P²", in its Case II). -/
theorem not_continuousAt_prime_sq {P : ℕ} (hP : P.Prime) : ¬ ContinuousAt d ((P : ℝ) ^ 2) := by
  intro hc
  have h1 : Tendsto d (𝓝[<] ((P : ℝ) ^ 2)) (𝓝 (d ((P : ℝ) ^ 2))) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 := tendsto_nhds_unique h1 (jump_at_prime_sq hP)
  have := fall_at_prime_sq hP
  linarith

/-! ## Property 1 as changed (lines 4157–4158): differentiable away from the primes and their squares -/

/-- Near a number that is not a prime, the count of primes and the product do not change. -/
theorem locally_constant {z : ℝ} (hnp : ∀ P : ℕ, P.Prime → z ≠ P) :
    ∀ᶠ y in 𝓝 z, Nat.primeCounting ⌊y⌋₊ = Nat.primeCounting ⌊z⌋₊ ∧ prodTo ⌊y⌋₊ = prodTo ⌊z⌋₊ := by
  rcases lt_or_ge z 0 with hneg | hnonneg
  · filter_upwards [eventually_lt_nhds hneg] with y hy
    rw [Nat.floor_of_nonpos hy.le, Nat.floor_of_nonpos hneg.le]
    exact ⟨rfl, rfl⟩
  · rcases eq_or_lt_of_le (Nat.floor_le hnonneg) with heq | hlt
    · -- z is a whole number n, not prime
      have hnprime : ¬ (⌊z⌋₊).Prime := fun h => hnp _ h heq.symm
      have hmem : Set.Ioo (z - 1) (z + 1) ∈ 𝓝 z := Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [hmem] with y hy
      rcases lt_or_ge y z with hyz | hyz
      · rcases Nat.eq_zero_or_pos ⌊z⌋₊ with h0 | hpos
        · have hy0 : y < 0 := by
            rw [← heq, h0] at hyz
            simpa using hyz
          rw [Nat.floor_of_nonpos hy0.le, h0]
          exact ⟨rfl, rfl⟩
        · have hfl : ⌊y⌋₊ = ⌊z⌋₊ - 1 :=
            floor_of_mem_Ioo hpos (by rw [heq]; exact hy.1) (by rw [heq]; exact hyz)
          rw [hfl]
          refine ⟨primeCounting_pred_of_not_prime hpos hnprime, ?_⟩
          have h := prodTo_succ (⌊z⌋₊ - 1)
          rw [Nat.sub_add_cancel hpos, ite_eq_right hnprime, mul_one] at h
          exact h.symm
      · have hfl : ⌊y⌋₊ = ⌊z⌋₊ := by
          rw [Nat.floor_eq_iff (le_trans hnonneg hyz)]
          exact ⟨by rw [heq]; exact hyz, by rw [heq]; exact hy.2⟩
        rw [hfl]
        exact ⟨rfl, rfl⟩
    · -- z lies strictly between two whole numbers
      have hlt2 : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
      have hmem : Set.Ioo ((⌊z⌋₊ : ℕ) : ℝ) ((⌊z⌋₊ : ℝ) + 1) ∈ 𝓝 z := Ioo_mem_nhds hlt hlt2
      filter_upwards [hmem] with y hy
      have hfl : ⌊y⌋₊ = ⌊z⌋₊ := by
        rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hy.1.le)]
        exact ⟨hy.1.le, hy.2⟩
      rw [hfl]
      exact ⟨rfl, rfl⟩

/-- **Notebook lines 4157–4158 (`page92.jpg`), Property 1 as changed:** "If x ≠ P and x ≠ P², then d(x) is
continuous and differentiable." With the derivative of Chapter 9 (line 3334): `d′(x) = (P(x) − P(√x))/x²`.

*Faithfulness: FAITHFUL, DETAIL ADDED. Chapter 9's argument ("in the vicinity of x and √x on both left and
right of them, P(x) and P(√x) remains constant and so Π(1 − 1/P_i) is constant", line 3331), which is valid
exactly when `x` is neither a prime nor the square of a prime; the "vicinity" is made explicit.* -/
theorem property_1 {x : ℝ} (hx : 0 < x) (h1 : ∀ P : ℕ, P.Prime → x ≠ P)
    (h2 : ∀ P : ℕ, P.Prime → x ≠ (P : ℝ) ^ 2) :
    HasDerivAt d (((primePi x : ℝ) - primePi (√x)) / x ^ 2) x := by
  have hs : ∀ P : ℕ, P.Prime → √x ≠ P := by
    intro P hP h
    apply h2 P hP
    rw [← h, Real.sq_sqrt hx.le]
  have e1 := locally_constant h1
  have e2 := (Real.continuous_sqrt.continuousAt (x := x)).eventually (locally_constant hs)
  have heq : d =ᶠ[𝓝 x] fun y => prodTo ⌊√x⌋₊ - ((primePi x : ℝ) - primePi (√x)) / y := by
    filter_upwards [e1, e2] with y hy1 hy2
    unfold d primePi
    rw [hy1.1, hy2.1, hy2.2]
  have hder : HasDerivAt (fun y : ℝ => prodTo ⌊√x⌋₊ - ((primePi x : ℝ) - primePi (√x)) / y)
      (((primePi x : ℝ) - primePi (√x)) / x ^ 2) x := by
    have h := ((hasDerivAt_inv hx.ne').const_mul ((primePi x : ℝ) - primePi (√x))).const_sub
      (prodTo ⌊√x⌋₊)
    convert h using 1
    · ext y
      rw [div_eq_mul_inv]
    · rw [div_eq_mul_inv]
      ring
  exact hder.congr_of_eventuallyEq heq

/-- **Notebook line 4193 (`page93.jpg`).** "We have seen earlier that d(x) is an increasing function in
the regions of differentiability": the derivative is not negative (for `x ≥ 1`, where `√x ≤ x`).

*Faithfulness: FAITHFUL (Chapter 9, line 3334: the derivative is `(P(x) − P(√x))/x² ≥ 0`).* -/
theorem derivative_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ ((primePi x : ℝ) - primePi (√x)) / x ^ 2 := by
  apply div_nonneg _ (by positivity)
  rw [sub_nonneg]
  have hle : √x ≤ x := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  unfold primePi
  exact_mod_cast Nat.monotone_primeCounting (Nat.floor_le_floor hle)

/-! ## Small cases (a check, not in the notebook) -/

/-- `d(2) = 1 − 1/2 = 1/2`, and just below 2 the value is `1`: a fall of `1/2 = 1/P`. -/
theorem d_two : d 2 = 1 / 2 := by
  have h := d_at_prime 2
  have hs : Nat.sqrt 2 = 1 := Nat.sqrt_two
  have hp1 : prodTo 1 = 1 := by
    have h := prodTo_succ 0
    rw [ite_eq_right (by decide), mul_one, prodTo_zero] at h
    exact h
  have hc2 : Nat.primeCounting 2 = 1 := by decide
  have hc1 : Nat.primeCounting 1 = 0 := by decide
  rw [hs, hp1, hc2, hc1] at h
  norm_num at h
  exact h

end Rediscovery.V3.Coprime3680
