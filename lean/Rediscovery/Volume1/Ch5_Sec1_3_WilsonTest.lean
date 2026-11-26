import Rediscovery.Supplement.WilsonByPairing
import Rediscovery.Volume1.Defs

/-!
# Volume 1, Chapter 5, §5.1–5.3: factorials; "a sure test for prime nos."

Diary: `diary/volume_1/math_research_diary.md` lines 1352–1427 (pages 41–43).

§5.3 states: `P` is prime if and only if `P` divides `(P−2)! − 1`. This is **Wilson's theorem** (stated by
Waring 1770, proved by Lagrange 1771) in the equivalent form `(P−2)! ≡ 1 (mod P)`; the usual form
`P ∣ (P−1)! + 1` is the diary's corollary. The diary proves **both directions**:

* prime ⇒ divides: by multiplying together all the powers of a number `m` whose n-function is `P − 1` (a
  primitive root). It is *not* the pairing-with-inverses proof.
* divides ⇒ prime: a composite `P > 4` divides `(P−2)!`.

Diary notation used in this file:

| Diary | Meaning | Lean |
|---|---|---|
| `⌊x` or `x!` | factorial of `x` | `x !` (`Nat.factorial x`) |
| `ᵃR_b` | remainder of `a` on division by `b` | `a % b` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `R_n` (for fixed `m`, `P`) | `ᵐⁿR_P` | `Rn m P n` (from `Defs.lean`) |
| `ᵐN_P` | the n-function (multiplicative order) | `nFn m P` (from `Defs.lean`) |
| `q` (page 42) | `(⌊(P−2) − 1) / P`, a whole number when `P` is prime | `wilsonQuot P` |
| `W` | the whole numbers | `ℕ` |

Each result names the diary lines it follows and carries one faithfulness label.
-/

open scoped Nat

namespace Rediscovery.V1.Ch5

open Rediscovery.V1 Rediscovery.V1.Ch2

/-! ## §5.1 Factorials (page 41) -/

/-- **Diary lines 1356–1357 (page 41).** "x! = x(x−1)(x−2)…3·2·1, i.e. product of all nos from 1 to x."
The library's factorial is the diary's.

*Faithfulness:* `FAITHFUL`. A definition; the library's product formula is quoted. -/
theorem factorial_eq_prod (x : ℕ) : x ! = ∏ i ∈ Finset.Icc 1 x, i := by
  rw [← Finset.prod_Ico_id_eq_factorial]
  rfl

/-- **Diary line 1357 (page 41).** "Only 0! is taken as 1."

*Faithfulness:* `FAITHFUL`. A convention, the same in the library. -/
theorem factorial_zero : (0)! = 1 := rfl

/-- **Diary line 1359 (page 41).** "⌊x = x⌊(x−1)". Needs `x ≥ 1` (for `x = 0` the right side is `0`).

*Faithfulness:* `FAITHFUL`. Immediate from the definition, as in the diary ("it is clear"). -/
theorem factorial_step {x : ℕ} (hx : 1 ≤ x) : x ! = x * (x - 1)! :=
  (Nat.mul_factorial_pred (by omega)).symm

/-- **Diary line 1359 (page 41).** "⌊x = x(x−1)⌊(x−2), and so on." Needs `x ≥ 2`.

*Faithfulness:* `FAITHFUL`. The previous step applied twice. -/
theorem factorial_two_steps {x : ℕ} (hx : 2 ≤ x) : x ! = x * (x - 1) * (x - 2)! := by
  rw [factorial_step (by omega : 1 ≤ x), factorial_step (by omega : 1 ≤ x - 1), mul_assoc]
  rfl

/-! ## §5.2 "Factorials are unmouldable" (page 41)

The section's heading claim ("nothing can be done with the factorials to build an expression without the
factorial sign") is not a mathematical statement and is not formalized. Its two instances are. -/

/-- **Diary line 1363 (page 41).** "⌊x can not be written in terms of a polynomial function of x."

The diary gives no proof. Proof here: if `p(x) = x!` for every `x`, then `p(x+1) = (x+1)·p(x)` for every
`x`, so the two sides are equal as polynomials; but the left side has the degree of `p` and the right side
one more.

*Faithfulness:* `STATEMENT ONLY`. No proof in the diary; the degree argument is supplied here. -/
theorem factorial_not_polynomial : ¬ ∃ p : Polynomial ℤ, ∀ x : ℕ, p.eval (x : ℤ) = (x ! : ℤ) := by
  rintro ⟨p, hp⟩
  -- p(X + 1) and (X + 1)·p(X) agree at every natural number, hence are the same polynomial
  have key : p.comp (Polynomial.X + Polynomial.C 1) = (Polynomial.X + Polynomial.C 1) * p := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℤ)) Nat.cast_injective
    intro x
    have h1 := hp (x + 1)
    rw [Nat.factorial_succ] at h1
    push_cast at h1
    simp only [Set.mem_ofPred_eq, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_mul]
    rw [h1, hp x]
  -- p is not the zero polynomial, because p(0) = 0! = 1
  have hp0 : p ≠ 0 := by
    rintro rfl
    have := hp 0
    simp at this
  -- compare degrees
  have hdeg := congrArg Polynomial.natDegree key
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C,
    Polynomial.natDegree_mul (Polynomial.X_add_C_ne_zero 1) hp0, Polynomial.natDegree_X_add_C] at hdeg
  omega

/-- **Diary line 1363 (page 41).** "⌊x / ⌊(x−r), where r is a constant, can be written as a polynomial in
x": it is `x(x−1)…(x−r+1)`, the falling factorial, a polynomial of degree `r` (`descPochhammer ℤ r`).

*Faithfulness:* `STATEMENT ONLY`. No proof in the diary; the library's falling-factorial polynomial is used. -/
theorem factorial_ratio_eq_polynomial {x r : ℕ} (h : r ≤ x) :
    ((x ! / (x - r)! : ℕ) : ℤ) = (descPochhammer ℤ r).eval (x : ℤ) := by
  rw [← Nat.descFactorial_eq_div h, descPochhammer_eval_eq_descFactorial]

/-- **Diary line 1363 (page 41).** "…but the coefficients will still contain factorials." One precise
instance: in `x(x−1)…(x−r)` the coefficient of `x` is `(−1)^r · r!`.

*Faithfulness:* `STATEMENT ONLY`. The diary's remark is informal; this instance is proved by induction on
`r`. -/
theorem factorial_ratio_coeff_one (r : ℕ) :
    (descPochhammer ℤ (r + 1)).coeff 1 = (-1) ^ r * (r ! : ℤ) := by
  -- the constant coefficient of x(x−1)…(x−r) is 0
  have coeff_zero : ∀ k : ℕ, (descPochhammer ℤ (k + 1)).coeff 0 = 0 := by
    intro k
    rw [descPochhammer_succ_left]
    simp
  induction r with
  | zero => simp [descPochhammer_one]
  | succ k ih =>
    rw [descPochhammer_succ_right, ← Polynomial.C_eq_natCast, show (1 : ℕ) = 0 + 1 from rfl,
      Polynomial.coeff_mul_X_sub_C, zero_add, ih, coeff_zero k, Nat.factorial_succ]
    push_cast
    ring

/-! ## Facts from Chapter 2 that §5.3 cites

The diary's proof of §5.3 starts "From chapter 2, we know…". The shared files (`Ch2_Sec1_Theorem1.lean`,
`Defs.lean`) do not contain these facts, so they are proved here, briefly, with the Chapter 2 line numbers.
They are not results of Chapter 5. -/

/-- **Chapter 2, diary lines 325–337 (§2.4 (1)).** "⁽ᴿˣᴿʸ⁾R_P = R_{x+y}". -/
theorem Rn_mul (m P x y : ℕ) : (Rn m P x * Rn m P y) % P = Rn m P (x + y) := by
  unfold Rn
  rw [pow_add]
  exact (Nat.mul_mod (m ^ x) (m ^ y) P).symm

/-- **Chapter 2, diary lines 339–340.** "We can easily extend the theorem to a finite number of
remainders: ⁽ᴿˣ¹·ᴿˣ²…ᴿˣⁿ⁾R_P = R_{x₁+x₂+…+xₙ}". Proved by adding one remainder at a time. -/
theorem prod_Rn (m P : ℕ) (s : Finset ℕ) : (∏ i ∈ s, Rn m P i) % P = Rn m P (∑ i ∈ s, i) := by
  induction s using Finset.induction_on with
  | empty => simp [Rn]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Nat.mul_mod, ih, ← Rn_mul]
    unfold Rn
    rw [Nat.mod_mod]

/-- **Chapter 2, diary lines 377–381.** "P = F(R² − 1) = F(R + 1) or F(R − 1) … it is 1 or P − 1": a
remainder whose square leaves remainder 1 is `1` or `P − 1`. -/
theorem eq_one_or_pred_of_sq_mod {P R : ℕ} (hP : P.Prime) (h0 : 0 < R) (hlt : R < P)
    (hsq : R * R % P = 1) : R = 1 ∨ R = P - 1 := by
  -- P = F(R² − 1) = F((R − 1)(R + 1))
  have h1 : P ∣ R * R - 1 := by
    have h : 1 ≡ R * R [MOD P] := by rw [Nat.ModEq, hsq, Nat.mod_eq_of_lt hP.one_lt]
    exact (Nat.modEq_iff_dvd' (Nat.mul_pos h0 h0)).mp h
  have h2 : R * R - 1 = (R - 1) * (R + 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, R = k + 1 := ⟨R - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring_nf
    omega
  rw [h2] at h1
  rcases (hP.dvd_mul).mp h1 with h | h
  · -- P = F(R − 1) and R − 1 < P, so R = 1
    left
    have := Nat.eq_zero_of_dvd_of_lt h (by omega)
    omega
  · -- P = F(R + 1) and R + 1 ≤ P, so R = P − 1
    right
    have := Nat.le_of_dvd (by omega) h
    omega

/-- **Chapter 2, diary lines 367–388 (§2.4 (2)).** "If ᵐN_P = n is even then R_{n/2} = P − 1." -/
theorem Rn_half_eq_pred {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (heven : Even (nFn m P)) :
    Rn m P (nFn m P / 2) = P - 1 := by
  have hpos := nFn_pos hP hm
  have hhalf : 0 < nFn m P / 2 ∧ nFn m P / 2 < nFn m P := by
    obtain ⟨c, hc⟩ := heven
    omega
  -- (R_{n/2})² leaves remainder R_n = 1
  have hsq : Rn m P (nFn m P / 2) * Rn m P (nFn m P / 2) % P = 1 := by
    rw [Rn_mul, ← two_mul, Nat.two_mul_div_two_of_even heven]
    exact pow_nFn_mod hP hm
  have h0 : 0 < Rn m P (nFn m P / 2) := Nat.pos_of_ne_zero (pow_mod_ne_zero hP hm _)
  have hlt : Rn m P (nFn m P / 2) < P := Nat.mod_lt _ hP.pos
  rcases eq_one_or_pred_of_sq_mod hP h0 hlt hsq with h | h
  · -- "according to definition of ᵐN_P, R_{n/2} ≠ 1, ∵ n/2 < n"
    exact absurd h (pow_mod_ne_one_of_lt_nFn hhalf.1 hhalf.2)
  · exact h

/-- **Chapter 2, diary line 297 (§2.3).** The remainders `R_1, …, R_n` (`n = ᵐN_P`) are all different:
"without repetition". If two were equal, an earlier power would leave remainder 1 (`repeat_gives_one`). -/
theorem Rn_injOn {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) :
    Set.InjOn (Rn m P) (Finset.Icc 1 (nFn m P) : Finset ℕ) := by
  have key : ∀ i j, 1 ≤ i → i < j → j ≤ nFn m P → Rn m P j ≠ Rn m P i := by
    intro i j hi hij hj h
    exact pow_mod_ne_one_of_lt_nFn (by omega) (by omega) (repeat_gives_one hP hm hij h)
  intro i hi j hj h
  simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h.symm (key i j hi.1 hij hj.2)
  · exact hij
  · exact absurd h (key j i hj.1 hij hi.2)

/-- **Chapter 2, diary line 297 (§2.3).** "ᵐN_P = P−1 implies that ᵐR_P, ᵐ²R_P to ᵐ^(P−1)R_P contains all
the nos. from 1 to P−1 without repetition": `P − 1` different remainders, all among `1, …, P − 1`. -/
theorem rseries_full {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (hfull : nFn m P = P - 1) :
    (Finset.Icc 1 (P - 1)).image (Rn m P) = Finset.Icc 1 (P - 1) := by
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr
    have h0 : Rn m P i ≠ 0 := pow_mod_ne_zero hP hm i
    have hlt : Rn m P i < P := Nat.mod_lt _ hP.pos
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [Finset.card_image_of_injOn (hfull ▸ Rn_injOn hP hm)]

/-- **Chapter 2, Corollary to Theorem 1 (diary lines 254–255), in the form the diary uses on page 42:**
"R_{Pq} = R_q". -/
theorem Rn_mul_P {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (q : ℕ) : Rn m P (P * q) = Rn m P q := by
  have h : P * q = q + q * (P - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, P = k + 1 := ⟨P - 1, by have := hP.pos; omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  unfold Rn
  rw [h]
  exact corollary_1 hP hm q q

/-- If `mᵏ` leaves remainder 1 then `ᵐN_P` divides `k`. Used throughout Chapter 2 (for example line 416);
taken here from the library through `nFn_eq_orderOf`. -/
theorem nFn_dvd_of_pow_mod {P m k : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (h : m ^ k % P = 1) :
    nFn m P ∣ k := by
  rw [nFn_eq_orderOf hP hm]
  exact orderOf_dvd_of_pow_eq_one ((zmod_pow_eq_one_iff hP m k).mpr h)

/-- **The diary's unproved assumption (line 1374; also line 558).** "Let m be a no. less than P, such that
ᵐN_P = P − 1."

**GAP IN THE DIARY.** That such an `m` exists for every prime `P` is the existence of a primitive root
(Gauss, *Disquisitiones Arithmeticae*, 1801). The diary never proves it; it is taken here from the library
(the group of units of `ZMod P` is cyclic). -/
theorem exists_full_period {P : ℕ} (hP : P.Prime) : ∃ m, 0 < m ∧ m < P ∧ nFn m P = P - 1 := by
  have := Fact.mk hP
  obtain ⟨g, hg⟩ := (ZMod.isCyclic_units_prime hP).exists_generator
  -- the order of a generator is the number of units, P − 1
  have horder : orderOf g = P - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hP]
  have hval_ne : (g : ZMod P).val ≠ 0 := by
    rw [Ne, ZMod.val_eq_zero]
    exact g.ne_zero
  have hndvd : ¬ P ∣ (g : ZMod P).val := fun h =>
    hval_ne (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt _))
  refine ⟨(g : ZMod P).val, Nat.pos_of_ne_zero hval_ne, ZMod.val_lt _, ?_⟩
  rw [nFn_eq_orderOf hP hndvd, ZMod.natCast_zmod_val, orderOf_units, horder]

/-! ## §5.3 "A sure test for prime nos." (pages 41–42) -/

/-- **Diary line 1377 (page 42).** "R₁R₂…R_{P−1} = 1·2·3…(P−1) = ⌊(P−1)": when `ᵐN_P = P − 1` the
R-series is a rearrangement of `1, …, P − 1`, so its product is `(P − 1)!`.

*Faithfulness:* `FAITHFUL`. The diary's step, using the Chapter 2 fact `rseries_full`. -/
theorem prod_rseries_eq_factorial {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (hfull : nFn m P = P - 1) :
    ∏ i ∈ Finset.Icc 1 (P - 1), Rn m P i = (P - 1)! := by
  rw [factorial_eq_prod, ← Finset.prod_image (f := fun r => r)
    (fun i hi j hj h => Rn_injOn hP hm (hfull ▸ Finset.mem_coe.mpr hi) (hfull ▸ Finset.mem_coe.mpr hj) h),
    rseries_full hP hm hfull]

/-- **Diary lines 1371–1384 (page 42): "∴ ⌊(P−1) R_P = P − 1".** This is **Wilson's theorem**:
`(P − 1)! ≡ −1 (mod P)` for a prime `P`.

The diary's proof: take `m` with `ᵐN_P = P − 1`; its R-series is `1, …, P − 1` in some order, so
`(P−1)!` leaves the same remainder as `R₁R₂…R_{P−1} = R_{1+2+…+(P−1)} = R_{P(P−1)/2} = R_{(P−1)/2}`
(because `R_{Pq} = R_q`), and `R_{(P−1)/2} = P − 1` because `ᵐN_P = P − 1` is even. This is the proof of
Wilson's theorem by a primitive root: the product of all the powers of `m` is `m^(P(P−1)/2)`.

Two things are added. (1) The existence of `m` is assumed in the diary and filled from the library
(`exists_full_period`). (2) "ᵐN_P = P − 1 is even" is false for `P = 2`; that case is checked directly.

*Faithfulness:* `GAP FILLED`. The step "let m be a no. such that ᵐN_P = P − 1" assumes a primitive root
exists, which the diary does not prove; it is filled from the library. Every other step is the diary's. -/
theorem factorial_pred_mod_diary_route {P : ℕ} (hP : P.Prime) : (P - 1)! % P = P - 1 := by
  -- P = 2 is not covered by the diary's argument: 1! leaves remainder 1 = 2 − 1
  rcases hP.eq_two_or_odd' with rfl | hodd
  · rfl
  -- "Let m be a no. less than P, such that ᵐN_P = P − 1"
  obtain ⟨m, hm0, hmP, hfull⟩ := exists_full_period hP
  have hm : ¬ P ∣ m := Nat.not_dvd_of_pos_of_lt hm0 hmP
  obtain ⟨k, rfl⟩ : ∃ k, P = 2 * k + 1 := hodd
  simp only [Nat.add_sub_cancel] at hfull ⊢
  have hfull' : nFn m (2 * k + 1) = 2 * k + 1 - 1 := by simpa using hfull
  -- "R₁R₂…R_{P−1} R_P = ⌊(P−1) R_P"
  have h1 : (2 * k)! % (2 * k + 1) = (∏ i ∈ Finset.Icc 1 (2 * k), Rn m (2 * k + 1) i) % (2 * k + 1) := by
    have := prod_rseries_eq_factorial hP hm hfull'
    simp only [Nat.add_sub_cancel] at this
    rw [this]
  -- "⇒ R_{1+2+3+…+(P−1)} = ⌊(P−1) R_P"
  rw [h1, prod_Rn]
  -- "⇒ R_{P(P−1)/2} = R_{(P−1)/2} = ⌊(P−1) R_P"
  have hsum : ∑ i ∈ Finset.Icc 1 (2 * k), i = (2 * k + 1) * k := by
    have h := Finset.sum_range_id_mul_two (2 * k + 1)
    have h' : ∑ i ∈ Finset.Icc 1 (2 * k), i = ∑ i ∈ Finset.range (2 * k + 1), i := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      simp
      rfl
    rw [h']
    simp only [Nat.add_sub_cancel] at h
    nlinarith
  -- "(∵ R_{Pq} = R_q)"
  rw [hsum, Rn_mul_P hP hm k]
  -- "Now, since ᵐN_P = P − 1 is even, R_{(P−1)/2} = P − 1"
  have heven : Even (nFn m (2 * k + 1)) := by rw [hfull]; exact even_two_mul k
  have hhalf := Rn_half_eq_pred hP hm heven
  rw [hfull, Nat.mul_div_cancel_left k (by norm_num)] at hhalf
  simpa using hhalf

/-- **Wilson's theorem again, the same statement as `factorial_pred_mod_diary_route`, proved by the modern
supplement** (`Rediscovery/Supplement/WilsonByPairing.lean`: pair each number with its inverse).

The diary's own proof is the theorem just above; it assumes a primitive root exists. Everything later in the
library that uses Wilson's theorem cites **this** version, so that no later result rests on that unproved
assumption. The later results still follow the diary's own steps; only the proof of this one lemma underneath
them is not the diary's.

*Faithfulness:* not the diary's proof. A supplement. -/
theorem factorial_pred_mod {P : ℕ} (hP : P.Prime) : (P - 1)! % P = P - 1 :=
  Rediscovery.Supplement.wilson_by_pairing hP

/-- **Diary lines 1366 and 1385–1391 (pages 41–42), the "if P is prime" half of the test.**
"⇒ P = F(⌊(P−1) − (P−1)) = F((P−1)(⌊(P−2) − 1)) = F(⌊(P−2) − 1). Hence, proved."

The last step cancels `P − 1`; the diary gives the reason in the margin, "(∵ P ≠ F(P−1))".

*Faithfulness:* `GAP FILLED`. Follows the diary line by line from Wilson's theorem. The gap is in the
diary's own proof of that theorem (`factorial_pred_mod_diary_route`: existence of `m` with `ᵐN_P = P − 1`).
The Lean proof goes through `factorial_pred_mod`, the supplemented version, so the Lean
term itself no longer depends on a primitive root. -/
theorem prime_dvd_factorial_sub_two_sub_one {P : ℕ} (hP : P.Prime) : P ∣ (P - 2)! - 1 := by
  have h2 := hP.two_le
  -- P = F(⌊(P−1) − (P−1))
  have h1 : P ∣ (P - 1)! - (P - 1) := by
    have h : P - 1 ≡ (P - 1)! [MOD P] := by
      rw [Nat.ModEq, factorial_pred_mod hP, Nat.mod_eq_of_lt (by omega)]
    exact (Nat.modEq_iff_dvd' (Nat.self_le_factorial _)).mp h
  -- = F((P−1)(⌊(P−2) − 1))
  have h3 : (P - 1)! - (P - 1) = (P - 1) * ((P - 2)! - 1) := by
    rw [factorial_step (by omega : 1 ≤ P - 1), Nat.mul_sub, mul_one]
    rfl
  rw [h3] at h1
  -- = F(⌊(P−2) − 1), because P and P − 1 have no common factor
  have hcop : Nat.Coprime P (P - 1) :=
    (Nat.Prime.coprime_iff_not_dvd hP).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  exact hcop.dvd_of_dvd_mul_left h1

/-- **Diary line 1366 (page 41): "(i.e., ⁽⌊(P−2)⁾R_P = 1".** The same half of the test in remainder form.

*Faithfulness:* `GAP FILLED`. A restatement of `prime_dvd_factorial_sub_two_sub_one`; the gap is the one
named there. -/
theorem factorial_sub_two_mod {P : ℕ} (hP : P.Prime) : (P - 2)! % P = 1 := by
  have h : 1 ≡ (P - 2)! [MOD P] :=
    (Nat.modEq_iff_dvd' (Nat.factorial_pos _)).mpr (prime_dvd_factorial_sub_two_sub_one hP)
  rw [Nat.ModEq, Nat.mod_eq_of_lt hP.one_lt] at h
  exact h.symm

/-- If `0 < a < b` then `a·b` divides `b!` (both `a` and `b` occur among `1, …, b`). A small tool for the
next result. -/
theorem mul_dvd_factorial_of_lt {a b : ℕ} (ha : 0 < a) (hab : a < b) : a * b ∣ b ! := by
  rw [factorial_step (by omega : 1 ≤ b), mul_comm a b]
  exact Nat.mul_dvd_mul_left b (Nat.dvd_factorial ha (by omega))

/-- **Diary line 1390 (page 42).** "If P is not prime, all the prime factors are less than P−2 (if
P > 4). Hence P = F(⌊(P−2))."

**GAP IN THE DIARY.** That every prime factor of `P` is below `P − 2` does not by itself give
`P ∣ (P−2)!`: a prime factor may be needed twice. For `P = 9` the factor 3 occurs once in the list of
prime factors below 7, and `9 ∣ 7!` holds only because 6 is also below 7. The statement is true. Proof
here: write `P = a·b` with `1 < a ≤ b`. If `a < b`, both occur among `1, …, P − 2`. If `a = b`, then
`a ≥ 3` and both `a` and `2a` occur among `1, …, P − 2`.

*Faithfulness:* `GAP FILLED`. The step from "prime factors are less than P − 2" to "P divides ⌊(P−2)"
is not valid as written (repeated prime factors); it is filled with the elementary two-case argument
above, not from the library. -/
theorem composite_dvd_factorial_sub_two {P : ℕ} (h4 : 4 < P) (hnp : ¬ P.Prime) : P ∣ (P - 2)! := by
  -- write P = a · b with a the least factor above 1
  have ha2 : 2 ≤ P.minFac := (Nat.minFac_prime (by omega)).two_le
  obtain ⟨b, hb⟩ := Nat.minFac_dvd P
  have hsq : P.minFac ^ 2 ≤ P := Nat.minFac_sq_le_self (by omega) hnp
  have hab : P.minFac ≤ b := by
    by_contra hlt
    have : P.minFac * b < P.minFac * P.minFac := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    nlinarith
  have hb2 : 2 * b ≤ P := by nlinarith
  rcases Nat.lt_or_eq_of_le hab with hlt | heq
  · -- a < b: a·b divides b!, and b ≤ P − 2
    rw [hb]
    exact (mul_dvd_factorial_of_lt (by omega) hlt).trans
      (Nat.factorial_dvd_factorial (by rw [← hb]; omega))
  · -- a = b: P = a², a ≥ 3, and a·(2a) divides (2a)!, with 2a ≤ P − 2
    subst heq
    have ha3 : 3 ≤ P.minFac := by
      by_contra hlt
      have h2 : P.minFac = 2 := by omega
      rw [h2] at hb
      omega
    have h2a : 2 * P.minFac ≤ P - 2 := by
      have : 2 * P.minFac + 2 ≤ P := by nlinarith
      omega
    have hdvd : P.minFac * (2 * P.minFac) ∣ (2 * P.minFac)! :=
      mul_dvd_factorial_of_lt (by omega) (by omega)
    have hP_dvd : P ∣ P.minFac * (2 * P.minFac) :=
      ⟨2, by nlinarith⟩
    exact hP_dvd.trans (hdvd.trans (Nat.factorial_dvd_factorial h2a))

/-- **Diary lines 1390–1393 (page 42), the "only if" half of the test.** "Hence P = F(⌊(P−2)) ≠
F(⌊(P−2) − 1). ∴ P must be a prime no. if P = F(⌊(P−2) − 1)."

The diary sets `P = 4` aside ("if P > 4") and does not return to it; `4` does not divide `2! − 1 = 1`, so
the test is right there too. The hypothesis `2 ≤ P` is what the diary's `⌊(P−2)` presupposes.

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The diary's argument (a number above 1 cannot divide two
consecutive numbers), resting on `composite_dvd_factorial_sub_two`; the case `P = 4` is added. -/
theorem prime_of_dvd_factorial_sub_two_sub_one {P : ℕ} (h2 : 2 ≤ P) (h : P ∣ (P - 2)! - 1) :
    P.Prime := by
  by_contra hnp
  have h4 : 4 ≤ P := by
    by_contra hlt
    have : P = 2 ∨ P = 3 := by omega
    rcases this with rfl | rfl
    · exact hnp Nat.prime_two
    · exact hnp Nat.prime_three
  rcases Nat.eq_or_lt_of_le h4 with rfl | h4'
  · -- P = 4: 4 does not divide 2! − 1 = 1
    revert h
    decide
  · -- P > 4: P = F(⌊(P−2)), so P ≠ F(⌊(P−2) − 1)
    have hdvd := composite_dvd_factorial_sub_two h4' hnp
    have hpos : 1 ≤ (P - 2)! := Nat.factorial_pos _
    have h1 : P ∣ (P - 2)! - ((P - 2)! - 1) := Nat.dvd_sub hdvd h
    rw [Nat.sub_sub_self hpos] at h1
    have := Nat.le_of_dvd Nat.one_pos h1
    omega

/-- **§5.3, the test (diary line 1366, page 41; recapitulation line 1633, page 50).** "If and only if P is a
prime no., P = F(⌊(P−2) − 1)."

This is Wilson's theorem with its converse, in the form `(P − 2)! ≡ 1 (mod P)`. The condition `2 ≤ P` is
implicit in the diary (it writes `⌊(P−2)`); in Lean `P − 2` is `0` for `P < 2`, which would make the
statement wrong for `P = 0` and `P = 1`.

*Faithfulness:* `GAP FILLED`. Both halves follow the diary; the "if prime" half contains the gap named in
`factorial_pred_mod`, and the "only if" half rests on `composite_dvd_factorial_sub_two`. -/
theorem prime_test {P : ℕ} (h2 : 2 ≤ P) : P.Prime ↔ P ∣ (P - 2)! - 1 :=
  ⟨prime_dvd_factorial_sub_two_sub_one, prime_of_dvd_factorial_sub_two_sub_one h2⟩

/-- **§5.3, the test in remainder form (diary line 1366): "(i.e., ⁽⌊(P−2)⁾R_P = 1".**

*Faithfulness:* `GAP FILLED`. A restatement of `prime_test`. -/
theorem prime_test_mod {P : ℕ} (h2 : 2 ≤ P) : P.Prime ↔ (P - 2)! % P = 1 := by
  refine ⟨factorial_sub_two_mod, fun h => prime_of_dvd_factorial_sub_two_sub_one h2 ?_⟩
  have h1 : 1 ≡ (P - 2)! [MOD P] := by rw [Nat.ModEq, h, Nat.mod_eq_of_lt (by omega)]
  exact (Nat.modEq_iff_dvd' (Nat.factorial_pos _)).mp h1

/-- **Diary lines 1395–1396 (page 42), the corollary.** "P = F(⌊(P−1) − (P−1)) = F(⌊(P−1) + 1) (adding P
to R.H.S)". The usual statement of **Wilson's theorem**: a prime `P` divides `(P − 1)! + 1`.

*Faithfulness:* `FAITHFUL`. The diary's one step: add `P`. (In the diary it inherits the gap of the proof
of Wilson's theorem; the Lean term uses the supplemented `factorial_pred_mod`.) -/
theorem prime_dvd_factorial_pred_add_one {P : ℕ} (hP : P.Prime) : P ∣ (P - 1)! + 1 := by
  have h2 := hP.two_le
  have h1 : P ∣ (P - 1)! - (P - 1) := by
    have h : P - 1 ≡ (P - 1)! [MOD P] := by
      rw [Nat.ModEq, factorial_pred_mod hP, Nat.mod_eq_of_lt (by omega)]
    exact (Nat.modEq_iff_dvd' (Nat.self_le_factorial _)).mp h
  -- adding P
  have h3 : (P - 1)! + 1 = ((P - 1)! - (P - 1)) + P := by
    have := Nat.self_le_factorial (P - 1)
    omega
  rw [h3]
  exact Nat.dvd_add h1 (dvd_refl P)

/-! ## The quantity `q` and the factors `P ± n` (pages 42–43) -/

/-- **Diary line 1398 (page 42).** The diary's `q`: "Now, let q = (⌊(P−2) − 1)/P", a whole number by the test. -/
def wilsonQuot (P : ℕ) : ℕ := ((P - 2)! - 1) / P

/-- **Diary line 1398 (page 42), rearranged:** `⌊(P−2) = Pq + 1`.

*Faithfulness:* `FAITHFUL`. The definition of `q`; the division is exact by the test of §5.3 (and so
inherits its gap). -/
theorem factorial_sub_two_eq {P : ℕ} (hP : P.Prime) : (P - 2)! = P * wilsonQuot P + 1 := by
  have h := Nat.mul_div_cancel' (prime_dvd_factorial_sub_two_sub_one hP)
  have hpos : 1 ≤ (P - 2)! := Nat.factorial_pos _
  unfold wilsonQuot
  omega

/-- **Diary line 1400 (page 42).** "We have P − n = F(⌊(P−2)) already": `P − n` is one of the numbers
`1, …, P − 2`.

The diary gives no range for `n`. The claim needs `2 ≤ n`: for `n = 1`, `P = 5` it fails (`4` does not divide
`3! = 6`).

*Faithfulness:* `CORRECTED`. The hypothesis `2 ≤ n` is added; without it the statement is false at
`P = 5`, `n = 1`. -/
theorem sub_dvd_factorial_sub_two {P n : ℕ} (hn2 : 2 ≤ n) (hnP : n < P) : P - n ∣ (P - 2)! :=
  Nat.dvd_factorial (by omega) (by omega)

/-- The counterexample to line 1400 with `n = 1`: `P = 5`, `P − 1 = 4`, `⌊(P−2) = 6`. -/
theorem four_not_dvd_six : ¬ (5 - 1 ∣ (5 - 2)!) := by decide

/-- **Diary lines 1399 and 1410–1418 (pages 42–43), the `+` sign.** "If P + n = F(⌊(P−2)) then
P + n = F(nq − 1)."

The diary's proof: `w = ⌊(P−2)/(P+n) − (⌊(P−2) − 1)/P` is a whole number (a difference of two whole
numbers), and bringing it to a common denominator gives `w = −(nq − 1)/(P + n)`. In Lean the same
computation is done in the integers without fractions: `(P + n)·w = −(nq − 1)`.

The first part of the conclusion, `1 ≤ n·q`, is added so that the subtraction `n·q − 1` is a genuine one.

*Faithfulness:* `FAITHFUL`. The diary's computation with `w`, cleared of denominators. -/
theorem add_dvd_mul_q_sub_one {P n : ℕ} (hP : P.Prime) (h : P + n ∣ (P - 2)!) :
    1 ≤ n * wilsonQuot P ∧ P + n ∣ n * wilsonQuot P - 1 := by
  -- ⌊(P−2)/(P+n) ∈ W: call it a
  obtain ⟨a, ha⟩ := h
  have hq := factorial_sub_two_eq hP
  -- w = a − q, and (P + n)·w = −(nq − 1), in the integers
  have hw : ((P + n : ℕ) : ℤ) * ((wilsonQuot P : ℤ) - a) = (n : ℤ) * wilsonQuot P - 1 := by
    have h1 : ((P + n : ℕ) : ℤ) * (a : ℤ) = (P : ℤ) * wilsonQuot P + 1 := by
      exact_mod_cast ha.symm.trans hq
    push_cast at h1 ⊢
    linear_combination -h1
  have hpos : 1 ≤ n * wilsonQuot P := by
    by_contra hlt
    have h0 : n * wilsonQuot P = 0 := by omega
    have h0' : (n : ℤ) * wilsonQuot P = 0 := by exact_mod_cast h0
    rw [h0'] at hw
    -- (P + n) would divide −1
    have hdvd : ((P + n : ℕ) : ℤ) ∣ 1 := ⟨-((wilsonQuot P : ℤ) - a), by linear_combination hw⟩
    have := Int.eq_one_of_dvd_one (by positivity) hdvd
    have h2 := hP.two_le
    omega
  refine ⟨hpos, ?_⟩
  have hdvd : ((P + n : ℕ) : ℤ) ∣ ((n * wilsonQuot P - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hpos]
    push_cast
    exact ⟨(wilsonQuot P : ℤ) - a, by push_cast at hw; linear_combination -hw⟩
  exact Int.natCast_dvd_natCast.mp hdvd

/-- **Diary lines 1399 and 1410–1418 (pages 42–43), the `−` sign.** "If P − n = F(⌊(P−2)) then
P − n = F(nq + 1)."

*Faithfulness:* `FAITHFUL`. The diary's computation with `w`, cleared of denominators:
`(P − n)·w = nq + 1`. -/
theorem sub_dvd_mul_q_add_one {P n : ℕ} (hP : P.Prime) (hn : n ≤ P) (h : P - n ∣ (P - 2)!) :
    P - n ∣ n * wilsonQuot P + 1 := by
  obtain ⟨a, ha⟩ := h
  have hq := factorial_sub_two_eq hP
  have hw : ((P - n : ℕ) : ℤ) * ((a : ℤ) - wilsonQuot P) = (n : ℤ) * wilsonQuot P + 1 := by
    have h1 : ((P - n : ℕ) : ℤ) * (a : ℤ) = (P : ℤ) * wilsonQuot P + 1 := by
      exact_mod_cast ha.symm.trans hq
    rw [Nat.cast_sub hn] at h1 ⊢
    linear_combination h1
  have hdvd : ((P - n : ℕ) : ℤ) ∣ ((n * wilsonQuot P + 1 : ℕ) : ℤ) := by
    push_cast
    exact ⟨(a : ℤ) - wilsonQuot P, by rw [Nat.cast_sub hn] at hw ⊢; linear_combination -hw⟩
  exact Int.natCast_dvd_natCast.mp hdvd

/-! ## The special case `n = 1` (page 43) -/

/-- **Diary lines 1420–1421 (page 43).** "When n = 1, almost always P + 1 = F(⌊(P−2))."

"Almost always" is made exact: it holds for every prime `P ≥ 5` (and fails for `P = 2, 3`). Reason:
`P + 1 = 2·(P+1)/2`, and `2 < (P+1)/2 ≤ P − 2`.

*Faithfulness:* `STATEMENT ONLY`. The diary states it without proof and without saying which primes are
excepted. -/
theorem succ_dvd_factorial_sub_two {P : ℕ} (hP : P.Prime) (h5 : 5 ≤ P) : P + 1 ∣ (P - 2)! := by
  obtain ⟨k, rfl⟩ : ∃ k, P = 2 * k + 1 := hP.eq_two_or_odd'.resolve_left (by omega)
  have h1 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
  rw [h1]
  exact (mul_dvd_factorial_of_lt (by norm_num) (by omega)).trans
    (Nat.factorial_dvd_factorial (by omega))

/-- **Diary line 1400 for `n = 1`.** `P − 1 = F(⌊(P−2))` holds for every prime `P ≥ 7` (it fails for
`P = 3` and `P = 5`). Reason: `P − 1 = 2·(P−1)/2`, and `2 < (P−1)/2 ≤ P − 2`.

*Faithfulness:* `CORRECTED`. Line 1400 claims this for every `P`; `P ≥ 7` is added
(`four_not_dvd_six`). -/
theorem pred_dvd_factorial_sub_two {P : ℕ} (hP : P.Prime) (h7 : 7 ≤ P) : P - 1 ∣ (P - 2)! := by
  obtain ⟨k, rfl⟩ : ∃ k, P = 2 * k + 1 := hP.eq_two_or_odd'.resolve_left (by omega)
  simp only [Nat.add_sub_cancel]
  exact (mul_dvd_factorial_of_lt (by norm_num) (by omega)).trans
    (Nat.factorial_dvd_factorial (by omega))

/-- **Diary line 1423 (page 43), the `+` sign.** "∴ P + 1 = F(q − 1)", for a prime `P ≥ 5`.

*Faithfulness:* `FAITHFUL`. The case `n = 1` of `add_dvd_mul_q_sub_one`, as in the diary. -/
theorem succ_dvd_q_sub_one {P : ℕ} (hP : P.Prime) (h5 : 5 ≤ P) :
    1 ≤ wilsonQuot P ∧ P + 1 ∣ wilsonQuot P - 1 := by
  have h := add_dvd_mul_q_sub_one hP (succ_dvd_factorial_sub_two hP h5)
  simpa using h

/-- **Diary line 1423 (page 43), the `−` sign.** "∴ P − 1 = F(q + 1)", for a prime `P ≥ 7`.

As written (for every prime) it is false: for `P = 5`, `q = 1` and `4` does not divide `2`
(`pred_not_dvd_q_add_one_five`). It fails because `P − 1 = F(⌊(P−2))` fails there.

*Faithfulness:* `CORRECTED`. `P ≥ 7` is added; the proof is then the diary's (the case `n = 1` of
`sub_dvd_mul_q_add_one`). -/
theorem pred_dvd_q_add_one {P : ℕ} (hP : P.Prime) (h7 : 7 ≤ P) : P - 1 ∣ wilsonQuot P + 1 := by
  have h := sub_dvd_mul_q_add_one hP (by omega : 1 ≤ P) (pred_dvd_factorial_sub_two hP h7)
  simpa using h

/-- For `P = 5`: `⌊3 = 6`, `q = (6 − 1)/5 = 1`. -/
theorem wilsonQuot_five : wilsonQuot 5 = 1 := by decide

/-- The counterexample to line 1423 (`−` sign) at `P = 5`: `P − 1 = 4` does not divide `q + 1 = 2`. -/
theorem pred_not_dvd_q_add_one_five : ¬ (5 - 1 ∣ wilsonQuot 5 + 1) := by decide

/-- **Diary line 1427 (page 43).** "∴ P² − 1 = F(q² − 1)", for a prime `P ≥ 5`.

The diary multiplies `P + 1 = F(q − 1)` by `P − 1 = F(q + 1)`. That works for `P ≥ 7`. For `P = 5` the
second factor is not available, but the statement still holds because `q = 1` and `q² − 1 = 0`. (For
`P = 2, 3`: `q = 0`, and the statement fails in the integers.)

*Faithfulness:* `FAITHFUL, DETAIL ADDED`. The diary's product of the two divisibilities for `P ≥ 7`;
the case `P = 5`, where the diary's second divisibility is false, is checked directly. -/
theorem sq_sub_one_dvd_q_sq_sub_one {P : ℕ} (hP : P.Prime) (h5 : 5 ≤ P) :
    P ^ 2 - 1 ∣ wilsonQuot P ^ 2 - 1 := by
  rcases Nat.lt_or_ge P 7 with hlt | h7
  · -- P = 5 (6 is not prime)
    have : P = 5 := by
      by_contra hne
      have h6 : P = 6 := by omega
      rw [h6] at hP
      exact absurd hP (by decide)
    subst this
    decide
  · obtain ⟨hq1, hplus⟩ := succ_dvd_q_sub_one hP h5
    have hminus := pred_dvd_q_add_one hP h7
    have h1 : P ^ 2 - 1 = (P + 1) * (P - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, P = k + 1 := ⟨P - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring_nf
      omega
    have h2 : wilsonQuot P ^ 2 - 1 = (wilsonQuot P - 1) * (wilsonQuot P + 1) := by
      obtain ⟨k, hk⟩ : ∃ k, wilsonQuot P = k + 1 := ⟨wilsonQuot P - 1, by omega⟩
      rw [hk]
      simp only [Nat.add_sub_cancel]
      ring_nf
      omega
    rw [h1, h2]
    exact Nat.mul_dvd_mul hplus hminus

end Rediscovery.V1.Ch5
