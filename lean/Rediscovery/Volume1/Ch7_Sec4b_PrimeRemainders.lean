import Rediscovery.Volume1.Ch7_Sec4_Analysis
import Rediscovery.Volume1.Ch2_Sec5_NFunction
import Rediscovery.Volume1.Ch5_Sec4_FactorialRemainders

/-!
# Volume 1, Chapter 7, §7.4.1: remainders of `F_n` when divided by prime numbers

Diary: `diary/volume_1/math_research_diary.md` lines 2990–3095 and 3200–3229 (pages 94–97 and the Note on
pages 100–101). The heading on page 94 reads "7.4.1 Remainders of F_n when divided by prime nos.".

The theorem on prime powers that closes the section (pages 97–100) is in `Ch7_Sec4c_PrimePowers`.

| Diary | Meaning | Lean |
|---|---|---|
| `F_n` | the general series of §7.1: `F_0 = 0`, `F_1 = b`, `F_m = a F_{m−1} + b F_{m−2}` | `GF a b n` (whole-number index), `GFz a b n` (any integer index) |
| `P` | a prime number | `P` with `[Fact P.Prime]`; "odd" is `hodd : P ≠ 2` |
| `F_n R_P` | the remainder of `F_n` on division by `P`; the diary lets it be `−b`, `a/2`, `−a/b` | `GF a b n` computed in the integers mod `P` (`ZMod P`), with `a b : ZMod P` |
| `k` | `a² + 4b` | `a ^ 2 + 4 * b` |
| `ᵏN_P = F((P−1)/2)` | the n-function of `k` (the order of `k` mod `P`) is a factor of `(P−1)/2` | `k ^ ((P - 1) / 2) = 1` in `ZMod P`; see `natCast_pow_eq_one_iff_nFn` |
| `ᴾ⁻ᵇN_P` | the n-function of `P − b`, that is of `−b` mod `P` | powers of `-b` in `ZMod P`; see `neg_natCast_pow_eq_one_iff_nFn` |
| `P = F(F_n)` | `P` is a factor of `F_n` | `GF a b n = 0` in `ZMod P`; for whole numbers `a`, `b` see `dvd_GF_iff` |
| `r`, `r₁` | `F_{n−1} R_P`, for an `n` with `F_n R_P = 0` | `GF a b (n - 1)`, `GFz a b (n - 1)` |

**Where the numbers live.** The diary's remainders are fractions "mod `P`": `a/2`, `−a/b`,
`(−1)^{m−1} F_m / b^m`. That is arithmetic in the field of integers mod `P`. So the results are stated for
`a`, `b` in `ZMod P`; for whole numbers `a`, `b` the remainder of `F_n` is the series of the remainders of
`a` and `b` (`GF_intCast`), and "`P` is a factor of `F_n`" is `GF a b n = 0` in `ZMod P` (`dvd_GF_iff`).
The results that use only the rule of the series are stated for any commutative ring or any field.

**Conditions the diary does not state.** From item 1) on the diary uses `2^{P−1} R_P = 1` and
`a^{P−1} R_P = 1` and divides by `b` and by `2` "mod `P`". So it is working with an odd prime `P` that is a
factor of neither `a` nor `b`, and it never says so. Equations (xvii)–(xix) are true for all `a`, `b` (odd
`P`). From page 96 on (the values `F_{n−1} R_P = 1` and `−b`, and everything that rests on them: (xxi),
(xxii), the periods, the special cases) the statements are false when `P` is a factor of `a`
(`conditions_needed_pred`, `conditions_needed_succ`); there the Lean statements carry the two conditions
`ha : a ≠ 0`, `hb : b ≠ 0` (in `ZMod P`) and are labelled `CORRECTED`.

**In modern terms.** With `F_n = b · U_n(a, −b)` (Lucas sequence, discriminant `k = a² + 4b`): equations
(xvii)–(xix) are `U_P ≡ (k/P)`, and the law of apparition `P ∣ U_{P − (k/P)}` (Lucas 1878), with the
Legendre symbol `(k/P)` written as `k^{(P−1)/2}` (Euler's criterion). Equation (xx) and (xxiii) say that
the remainders repeat, up to the factor `r`, with period `n`. The special case on page 97 is: if `−b` is a
quadratic residue mod `P` then `P` divides `F_{(P∓1)/2}` (known; Lucas, Lehmer).
-/

namespace Rediscovery.V1.Ch7

/-! ## Tools: arithmetic in the integers mod a prime -/

section Tools

variable {P : ℕ} [hP : Fact P.Prime]

/-- 2 is not a multiple of an odd prime. -/
theorem two_ne_zero_zmod (hodd : P ≠ 2) : (2 : ZMod P) ≠ 0 := by
  intro h
  have hd : P ∣ 2 := (ZMod.natCast_eq_zero_iff 2 P).mp (by exact_mod_cast h)
  exact hodd ((Nat.prime_dvd_prime_iff_eq hP.out Nat.prime_two).mp hd)

/-- `1` and `−1` leave different remainders on division by an odd prime. -/
theorem one_ne_neg_one_zmod (hodd : P ≠ 2) : (1 : ZMod P) ≠ -1 := by
  intro h
  apply two_ne_zero_zmod hodd
  linear_combination h

/-- **Theorem 1 of Chapter 2 (Fermat's little theorem), in the integers mod `P`:** `x^{P−1}` leaves
remainder 1 when `x` is not a multiple of `P`. The diary uses it here as "(∵ 2^{P−1} R_P = 1)",
"(∵ a^{P−1} R_P = 1)" and "K R_P = 1". Taken from `Ch2.theorem_1`. -/
theorem fermat_zmod {x : ZMod P} (hx : x ≠ 0) : x ^ (P - 1) = 1 := by
  have hnd : ¬ P ∣ x.val := by
    intro h
    apply hx
    rw [← ZMod.natCast_zmod_val x]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr h
  have m_pos : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hnd (h0 ▸ dvd_zero P))
  have h1 : x.val ^ (P - 1) % P = 1 := by
    have h := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ m_pos)).mpr (Ch2.theorem_1 hP.out hnd)
    rw [Nat.ModEq, Nat.mod_eq_of_lt hP.out.one_lt] at h
    exact h.symm
  have h := (Ch2.zmod_pow_eq_one_iff hP.out x.val (P - 1)).mpr h1
  rwa [ZMod.natCast_zmod_val] at h

/-- **Diary line 3176–3177 (page 99):** "Obviously the exponent of b is a multiple of P−1. Hence,
K R_P = 1": a power of `x` whose exponent is a multiple of `P − 1` leaves remainder 1. -/
theorem pow_eq_one_of_pred_dvd {x : ZMod P} (hx : x ≠ 0) {E : ℕ} (h : P - 1 ∣ E) : x ^ E = 1 := by
  obtain ⟨M, rfl⟩ := h
  rw [pow_mul, fermat_zmod hx, one_pow]

/-- **Diary line 3007 (page 94).** "Now, k^{(P−1)/2} R_P = 1 or −1, depending on whether ᵏN_P = F((P−1)/2)":
the remainder of `x^{(P−1)/2}` is `1` or `−1` (for `x` not a multiple of `P`), because its square is
`x^{P−1}`, which leaves 1, and `P` is prime.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary states it; the reason (the square is 1) is supplied.* -/
theorem pow_half_eq_one_or_neg_one (hodd : P ≠ 2) {x : ZMod P} (hx : x ≠ 0) :
    x ^ ((P - 1) / 2) = 1 ∨ x ^ ((P - 1) / 2) = -1 := by
  obtain ⟨s, hs⟩ := hP.out.odd_of_ne_two hodd
  have hsq : (x ^ ((P - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show (P - 1) / 2 * 2 = P - 1 by omega]
    exact fermat_zmod hx
  have hprod : (x ^ ((P - 1) / 2) - 1) * (x ^ ((P - 1) / 2) + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl (by linear_combination h)
  · exact Or.inr (by linear_combination h)

/-- **Bridge to the diary's n-function.** For a whole number `m` that is not a multiple of `P`: `mᵉ` leaves
remainder 1 exactly when `ᵐN_P = F(e)` (§2.5). With `e = (P−1)/2` and `m = k` this is the diary's condition
"ᵏN_P = F((P−1)/2)". -/
theorem natCast_pow_eq_one_iff_nFn {m : ℕ} (hm : ¬ P ∣ m) (e : ℕ) :
    (m : ZMod P) ^ e = 1 ↔ nFn m P ∣ e := by
  rw [Ch2.zmod_pow_eq_one_iff hP.out m e]
  exact ⟨Ch2.nFn_dvd_of_pow_mod_eq_one hP.out hm, Ch2.pow_mod_eq_one_of_nFn_dvd hP.out hm⟩

/-- **Bridge to the diary's `ᴾ⁻ᵇN_P`.** For a whole number `B` with `0 < B < P`: `(−B)^q` leaves remainder
1 exactly when the n-function of `P − B` is a factor of `q`. -/
theorem neg_natCast_pow_eq_one_iff_nFn {B : ℕ} (hB0 : 0 < B) (hB : B < P) (q : ℕ) :
    (-(B : ZMod P)) ^ q = 1 ↔ nFn (P - B) P ∣ q := by
  have hcast : ((P - B : ℕ) : ZMod P) = -(B : ZMod P) := by
    rw [Nat.cast_sub hB.le, ZMod.natCast_self, zero_sub]
  have hnd : ¬ P ∣ P - B := fun h => by
    have := Nat.le_of_dvd (by omega) h
    omega
  rw [← hcast]
  exact natCast_pow_eq_one_iff_nFn hnd q

/-- **Bridge to the library (Euler's criterion).** `x^{(P−1)/2}` leaves remainder 1 exactly when `x` is a
square mod `P` (a quadratic residue). So the diary's condition "ᵏN_P = F((P−1)/2)" says that `k = a² + 4b`
is a quadratic residue mod `P`. -/
theorem pow_half_eq_one_iff_isSquare (hodd : P ≠ 2) {x : ZMod P} (hx : x ≠ 0) :
    x ^ ((P - 1) / 2) = 1 ↔ IsSquare x := by
  obtain ⟨s, hs⟩ := hP.out.odd_of_ne_two hodd
  rw [ZMod.euler_criterion P hx, show P / 2 = (P - 1) / 2 by omega]

/-- **Diary line 3012 (page 95).** "Now, ᴾ⁺¹C_m R_P = 0, if m > 1": the coefficients `ᴾ⁺¹C_m` with
`2 ≤ m ≤ P − 1` are multiples of `P` (`ᴾ⁺¹C_m = ᴾC_{m−1} + ᴾC_m`).

*Faithfulness: STATEMENT ONLY. Stated in the diary without proof; proved from Pascal's rule.* -/
theorem choose_prime_succ_zmod {m : ℕ} (h2 : 2 ≤ m) (hm : m ≤ P - 1) :
    (((P + 1).choose m : ℕ) : ZMod P) = 0 := by
  have hP2 := hP.out.two_le
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [Nat.choose_succ_succ, Nat.cast_add,
    (ZMod.natCast_eq_zero_iff _ _).mpr (hP.out.dvd_choose_self (by omega) (by omega)),
    (ZMod.natCast_eq_zero_iff _ _).mpr (hP.out.dvd_choose_self (by omega) (by omega)), add_zero]

end Tools

/-- **"`P` is a factor of `F_n`" for whole numbers `a`, `b`** is "`F_n` is `0` in the integers mod `P`",
where the series is computed from the remainders of `a` and `b`. (No condition on `P`.) -/
theorem dvd_GF_iff {P : ℕ} (a b : ℤ) (n : ℕ) :
    (P : ℤ) ∣ GF a b n ↔ GF (a : ZMod P) (b : ZMod P) n = 0 := by
  rw [← GF_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-! ## Items 1) to 3): the remainders of `F_{P−1}`, `F_{P+1}` and `F_P` (pages 94–95) -/

section Apparition

variable {P : ℕ} [hP : Fact P.Prime]

/-- **Diary lines 2995–3005 (page 94), item 1),** with the divisions multiplied across.
"1) F_{P−1} % P. Since P−1 is even, if P > 2, Now F_{P−1} = ab (ᴾ⁻¹C₁ a^{P−3} + ᴾ⁻¹C₃ a^{P−5}·k + … +
ᴾ⁻¹C₁ k^{(P−3)/2}) / 2^{P−2}. Now, ᴾ⁻¹C_m = (−1)^m. Here m = 1, 3, … i.e. odd.
∴ F_{P−1} R_P = −ab (a^{P−3} + a^{P−5}·k + … + k^{(P−3)/2}) / (2^{P−1}/2)
= −2ab (a^{2(P−3)/2} + a^{2(P−5)/2}·k + … + k^{(P−3)/2}) (∵ 2^{P−1} R_P = 1)
= −2ab (a^{2(P−1)/2} − k^{(P−1)/2}) / (a² − k) = −2ab (a^{P−1} − k^{(P−1)/2}) / (a² − (a² + 4b))".

Here the last line is written without the division by `a² − k = −4b`:
`2b · F_{P−1} = ab (a^{P−1} − k^{(P−1)/2})` in the integers mod `P`. It holds for all `a`, `b`.

as `F_P` with a formula that is not on the page; the page is as quoted.)

*Faithfulness: FAITHFUL. Each step is the diary's: equation (iii) with `2m = P − 1` (in the form valid for
all `a`, `b`, `two_pow_mul_GF_even`); `ᴾ⁻¹C_m R_P = (−1)^m` (Chapter 5, `Ch5.choose_pred`); the sum of the
G.P.; `2^{P−1} R_P = 1` (Theorem 1 of Chapter 2).* -/
theorem two_mul_b_mul_GF_pred (hodd : P ≠ 2) (a b : ZMod P) :
    2 * b * GF a b (P - 1) = a * b * (a ^ (P - 1) - (a ^ 2 + 4 * b) ^ ((P - 1) / 2)) := by
  obtain ⟨s, hs⟩ := hP.out.odd_of_ne_two hodd
  have hP2 := hP.out.two_le
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have e1 : P - 1 = 2 * t + 2 := by omega
  have e2 : (P - 1) / 2 = t + 1 := by omega
  -- equation (iii) with 2m = P − 1
  have hiii := two_pow_mul_GF_even a b t
  -- "ᴾ⁻¹C_m = (−1)^m, m odd": every coefficient leaves −1
  have hsum : sumIII a (a ^ 2 + 4 * b) (t + 1)
      = -∑ j ∈ Finset.range (t + 1), (a ^ 2 + 4 * b) ^ j * (a ^ 2) ^ (t + 1 - 1 - j) := by
    rw [sumIII, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have hc : (((2 * (t + 1)).choose (2 * j + 1) : ℕ) : ZMod P) = -1 := by
      rw [show 2 * (t + 1) = P - 1 by omega, Ch5.choose_pred hP.out (by omega),
        Odd.neg_one_pow ⟨j, rfl⟩]
    rw [hc, ← pow_mul, show 2 * (t + 1) - 2 - 2 * j = 2 * (t + 1 - 1 - j) by omega]
    ring
  -- the sum of the G.P.: (sum) · (k − a²) = k^{(P−1)/2} − a^{P−1}
  have hgp := geom_sum₂_mul (a ^ 2 + 4 * b) (a ^ 2) (t + 1)
  -- 2^{P−1} leaves 1
  have h2 : (2 : ZMod P) ^ (2 * t + 2) = 1 := by
    have h := fermat_zmod (two_ne_zero_zmod hodd)
    rwa [e1] at h
  rw [hsum] at hiii
  rw [e2, e1]
  linear_combination 4 * b * hiii - a * b * hgp - 2 * b * GF a b (2 * t + 2) * h2

/-- **Diary line 3005 (page 94), item 1), the result.** "= −2ab/(−4b) · (1 − k^{(P−1)/2}) (∵ a^{P−1} R_P = 1)
= (a/2)(1 − k^{(P−1)/2}) R_P": for an odd prime `P` and `a`, `b` not multiples of `P`, `F_{P−1}` leaves the
remainder of `(a/2)(1 − k^{(P−1)/2})`.

The diary divides by `−4b` and uses `a^{P−1} R_P = 1` without saying that `a` and `b` must not be multiples
of `P`. (The formula is true without these conditions: `rem_xvii_all`.)

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's last two steps; the detail added is the two conditions
that the division and Theorem 1 of Chapter 2 need.* -/
theorem rem_xvii (hodd : P ≠ 2) {a b : ZMod P} (ha : a ≠ 0) (hb : b ≠ 0) :
    GF a b (P - 1) = a / 2 * (1 - (a ^ 2 + 4 * b) ^ ((P - 1) / 2)) := by
  have h := two_mul_b_mul_GF_pred hodd a b
  rw [fermat_zmod ha] at h
  have h2 := two_ne_zero_zmod hodd
  -- cancel b
  have h' : b * (2 * GF a b (P - 1)) = b * (a * (1 - (a ^ 2 + 4 * b) ^ ((P - 1) / 2))) := by
    linear_combination h
  have h'' := mul_left_cancel₀ hb h'
  field_simp
  linear_combination h''

/-- **Not in the diary: (xvii) holds for all `a`, `b`.** If `b` is a multiple of `P` every term is; if `a`
is, every even-numbered term is; and the formula gives `0` in both cases. -/
theorem rem_xvii_all (hodd : P ≠ 2) (a b : ZMod P) :
    GF a b (P - 1) = a / 2 * (1 - (a ^ 2 + 4 * b) ^ ((P - 1) / 2)) := by
  obtain ⟨s, hs⟩ := hP.out.odd_of_ne_two hodd
  have h2 := two_ne_zero_zmod hodd
  by_cases hb : b = 0
  · subst hb
    rw [GF_b_zero]
    by_cases ha : a = 0
    · subst ha; simp
    · rw [mul_zero, add_zero, ← pow_mul, show 2 * ((P - 1) / 2) = P - 1 by omega, fermat_zmod ha]
      simp
  · by_cases ha : a = 0
    · subst ha
      have h := two_mul_b_mul_GF_pred hodd 0 b
      have h0 : GF 0 b (P - 1) = 0 := by
        have h3 : (2 * b) * GF 0 b (P - 1) = 0 := by linear_combination h
        exact (mul_eq_zero.mp h3).resolve_left (mul_ne_zero h2 hb)
      rw [h0]; simp
    · exact rem_xvii hodd ha hb

/-- **Diary lines 3007–3008 (page 94) and line 3012 (page 95), equation (xvii).** "∴ If k^{(P−1)/2} R_P = 1,
F_{P−1} R_P = 0. If k^{(P−1)/2} R_P = −1, F_{P−1} R_P = (a/2)·2 = a. Hence F_{P−1} R_P = 0, or P = F(F_{P−1}),
if ᵏN_P = F((P−1)/2); = a/2, if P = F(k); = a, if ᵏN_P ≠ F((P−1)/2) … (xvii)".

*Faithfulness: FAITHFUL. The three cases read off the formula.* -/
theorem rem_xvii_cases (hodd : P ≠ 2) (a b : ZMod P) :
    ((a ^ 2 + 4 * b) ^ ((P - 1) / 2) = 1 → GF a b (P - 1) = 0)
      ∧ (a ^ 2 + 4 * b = 0 → GF a b (P - 1) = a / 2)
      ∧ ((a ^ 2 + 4 * b) ^ ((P - 1) / 2) = -1 → GF a b (P - 1) = a) := by
  obtain ⟨s, hs⟩ := hP.out.odd_of_ne_two hodd
  have hP2 := hP.out.two_le
  have h2 := two_ne_zero_zmod hodd
  have h := rem_xvii_all hodd a b
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · rw [h, hk]; ring
  · rw [h, hk, zero_pow (by omega)]; ring
  · rw [h, hk]
    field_simp
    ring

/-- **Diary line 3025 (page 95), item 2),** with the division by 2 multiplied
across. "2) F_{P+1} = ab (ᴾ⁺¹C₁·a^{P−1} + ᴾ⁺¹C₃ a^{P−3}·k + … + ᴾ⁺¹C₁ k^{(P−1)/2}) / (2^{P−1}·2). Now,
ᴾ⁺¹C_m R_P = 0, if m > 1; = 1, if m = 1. ∴ F_{P+1} R_P = ab (a^{P−1} + k^{(P−1)/2}) / 2".

*Faithfulness: FAITHFUL, DETAIL ADDED. Equation (iii) with `2m = P + 1`; the first and the last coefficient
are `P + 1`, which leaves 1, the others leave 0; `2^P = 2 · 2^{P−1}` leaves 2. The detail added: the diary
says "= 1, if m = 1" for the first coefficient and writes the last one as `ᴾ⁺¹C₁` too; the coefficients in
between are multiples of `P` only for `m ≤ P − 1` (`choose_prime_succ_zmod`).* -/
theorem two_mul_GF_succ (hodd : P ≠ 2) (a b : ZMod P) :
    2 * GF a b (P + 1) = a * b * (a ^ (P - 1) + (a ^ 2 + 4 * b) ^ ((P - 1) / 2)) := by
  obtain ⟨s, hs⟩ := hP.out.odd_of_ne_two hodd
  have hP2 := hP.out.two_le
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have e1 : P - 1 = 2 * t + 2 := by omega
  have e2 : (P - 1) / 2 = t + 1 := by omega
  have e3 : P + 1 = 2 * (t + 1) + 2 := by omega
  -- equation (iii) with 2m = P + 1
  have hiii := two_pow_mul_GF_even a b (t + 1)
  -- the first and the last coefficient are P + 1, which leaves 1
  have hfirst : (((2 * (t + 1 + 1)).choose (2 * 0 + 1) : ℕ) : ZMod P) = 1 := by
    rw [show 2 * (t + 1 + 1) = P + 1 by omega, show 2 * 0 + 1 = 1 from rfl, Nat.choose_one_right]
    simp
  have hlast : (((2 * (t + 1 + 1)).choose (2 * (t + 1) + 1) : ℕ) : ZMod P) = 1 := by
    rw [show 2 * (t + 1 + 1) = P + 1 by omega, show 2 * (t + 1) + 1 = P by omega,
      Nat.choose_succ_self_right]
    simp
  -- the coefficients in between leave 0
  have hmid : ∑ i ∈ Finset.range t,
      (((2 * (t + 1 + 1)).choose (2 * (i + 1) + 1) : ℕ) : ZMod P)
        * a ^ (2 * (t + 1 + 1) - 2 - 2 * (i + 1)) * (a ^ 2 + 4 * b) ^ (i + 1) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [show 2 * (t + 1 + 1) = P + 1 by omega, choose_prime_succ_zmod (by omega) (by omega)]
    ring
  have hsum : sumIII a (a ^ 2 + 4 * b) (t + 1 + 1)
      = a ^ (2 * t + 2) + (a ^ 2 + 4 * b) ^ (t + 1) := by
    rw [sumIII, Finset.sum_range_succ, Finset.sum_range_succ', hmid, hfirst, hlast,
      show 2 * (t + 1 + 1) - 2 - 2 * 0 = 2 * t + 2 by omega,
      show 2 * (t + 1 + 1) - 2 - 2 * (t + 1) = 0 by omega]
    ring
  -- 2^P = 2 · 2^{P−1}, and 2^{P−1} leaves 1
  have h2 : (2 : ZMod P) ^ (2 * t + 2) = 1 := by
    have h := fermat_zmod (two_ne_zero_zmod hodd)
    rwa [e1] at h
  rw [hsum] at hiii
  rw [e2, e1, e3]
  linear_combination hiii - 2 * GF a b (2 * (t + 1) + 2) * h2

/-- **Diary line 3026 (page 95), item 2), the result.** "= ab (k^{(P−1)/2} + 1) / 2": for an odd prime `P`,
`F_{P+1}` leaves the remainder of `ab (k^{(P−1)/2} + 1)/2`.

The step uses `a^{P−1} R_P = 1`, which needs `a` not a multiple of `P`; if `a` is a multiple of `P` both
sides are `0`. So the result holds for all `a`, `b`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The detail added is the case `P = F(a)`.* -/
theorem rem_xviii (hodd : P ≠ 2) (a b : ZMod P) :
    GF a b (P + 1) = a * b * ((a ^ 2 + 4 * b) ^ ((P - 1) / 2) + 1) / 2 := by
  have h := two_mul_GF_succ hodd a b
  have h2 := two_ne_zero_zmod hodd
  by_cases ha : a = 0
  · subst ha
    have h0 : GF 0 b (P + 1) = 0 := by
      have h3 : 2 * GF 0 b (P + 1) = 0 := by linear_combination h
      exact (mul_eq_zero.mp h3).resolve_left h2
    rw [h0]; simp
  · rw [fermat_zmod ha] at h
    field_simp
    linear_combination h

/-- **Diary lines 3027–3029 (page 95), equation (xviii).** "= 0, if ᵏN_P ≠ F((P−1)/2); = ab/2, if P = F(k); =
ab, if ᵏN_P = F((P−1)/2) … (xviii)".

*Faithfulness: FAITHFUL. The three cases read off the formula.* -/
theorem rem_xviii_cases (hodd : P ≠ 2) (a b : ZMod P) :
    ((a ^ 2 + 4 * b) ^ ((P - 1) / 2) = -1 → GF a b (P + 1) = 0)
      ∧ (a ^ 2 + 4 * b = 0 → GF a b (P + 1) = a * b / 2)
      ∧ ((a ^ 2 + 4 * b) ^ ((P - 1) / 2) = 1 → GF a b (P + 1) = a * b) := by
  obtain ⟨s, hs⟩ := hP.out.odd_of_ne_two hodd
  have hP2 := hP.out.two_le
  have h2 := two_ne_zero_zmod hodd
  have h := rem_xviii hodd a b
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · rw [h, hk]; simp
  · rw [h, hk, zero_pow (by omega)]; ring
  · rw [h, hk]
    field_simp
    ring

/-- **Diary lines 3031–3034 (page 95), item 3).** "3) F_P = b (ᴾC₁ a^{P−1} + ᴾC₃ a^{P−3}·k + … + k^{(P−1)/2})
/ 2^{P−1}. Now, (ᴾC_m) R_P = 0, always when m < P. ∴ F_P R_P = b (k^{(P−1)/2})": for an odd prime `P`, `F_P`
leaves the remainder of `b·k^{(P−1)/2}`, for all `a`, `b`. In modern terms `U_P ≡ (k/P) (mod P)` (Lucas 1878),
with the Legendre symbol in Euler's form.

*Faithfulness: FAITHFUL. Equation (iv) with `2m + 1 = P` (in the form valid for all `a`, `b`,
`two_pow_mul_GF_odd`); every coefficient but the last is a multiple of `P`; `2^{P−1} R_P = 1`, which the
diary uses without naming it.* -/
theorem rem_xix (hodd : P ≠ 2) (a b : ZMod P) :
    GF a b P = b * (a ^ 2 + 4 * b) ^ ((P - 1) / 2) := by
  obtain ⟨s, hs⟩ := hP.out.odd_of_ne_two hodd
  have e1 : 2 * s + 1 = P := hs.symm
  have e2 : (P - 1) / 2 = s := by omega
  -- equation (iv) with 2m + 1 = P
  have hiv := two_pow_mul_GF_odd a b s
  -- "(ᴾC_m) R_P = 0, always when m < P": only the last term is left
  have hsum : sumIV a (a ^ 2 + 4 * b) s = (a ^ 2 + 4 * b) ^ s := by
    rw [sumIV, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    · simp
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      have hdvd : P ∣ (2 * s + 1).choose (2 * j + 1) := by
        rw [e1]
        exact hP.out.dvd_choose_self (by omega) (by omega)
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdvd]
      ring
  -- 2^{P−1} leaves 1
  have h2 : (2 : ZMod P) ^ (2 * s) = 1 := by
    have h := fermat_zmod (two_ne_zero_zmod hodd)
    rwa [show P - 1 = 2 * s by omega] at h
  rw [hsum, h2, one_mul, e1] at hiv
  rw [hiv, e2]

/-- **Diary lines 3035–3037 (page 95), equation (xix).** "= b, if ᵏN_P = F((P−1)/2); = −b, if
ᵏN_P ≠ F((P−1)/2); = 0, if P = F(k) … (xix)".

*Faithfulness: FAITHFUL. The three cases read off the formula.* -/
theorem rem_xix_cases (hodd : P ≠ 2) (a b : ZMod P) :
    ((a ^ 2 + 4 * b) ^ ((P - 1) / 2) = 1 → GF a b P = b)
      ∧ ((a ^ 2 + 4 * b) ^ ((P - 1) / 2) = -1 → GF a b P = -b)
      ∧ (a ^ 2 + 4 * b = 0 → GF a b P = 0) := by
  obtain ⟨s, hs⟩ := hP.out.odd_of_ne_two hodd
  have hP2 := hP.out.two_le
  have h := rem_xix hodd a b
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · rw [h, hk]; ring
  · rw [h, hk]; ring
  · rw [h, hk, zero_pow (by omega)]; ring

/-- **Diary lines 3039–3040 (page 95).** "Thus, F_{P−1} R_P, F_P R_P and F_{P+1} R_P depends on whether
P = F(k), or ᵏN_P = F((P−1)/2) or not": an odd prime `P` is a factor of `F_{P−1}` when `k^{(P−1)/2}` leaves
1, of `F_{P+1}` when it leaves `−1`, and of `F_P` when `P = F(k)`; and one of the three always happens.
For `a = b = 1` (`k = 5`) it is Theorem 2 of §6.6 (`Ch6.theorem_2`) together with `5 = F(F_5)`. In modern
terms: the law of apparition for Lucas sequences, `P ∣ U_{P − (k/P)}` (Lucas 1878).

*Faithfulness: FAITHFUL. Read off (xvii), (xviii) and (xix), with `k^{(P−1)/2} R_P = ±1`.* -/
theorem prime_dvd_GF_pred_or_succ_or_self (hodd : P ≠ 2) (a b : ZMod P) :
    GF a b (P - 1) = 0 ∨ GF a b (P + 1) = 0 ∨ GF a b P = 0 := by
  by_cases hk : a ^ 2 + 4 * b = 0
  · exact Or.inr (Or.inr ((rem_xix_cases hodd a b).2.2 hk))
  · rcases pow_half_eq_one_or_neg_one hodd hk with h | h
    · exact Or.inl ((rem_xvii_cases hodd a b).1 h)
    · exact Or.inr (Or.inl ((rem_xviii_cases hodd a b).1 h))

/-- The same for whole numbers `a`, `b`, in the diary's words: an odd prime `P` that is not a factor of
`k = a² + 4b` is a factor of `F_{P−1}` or of `F_{P+1}`. This is Theorem 2 of §6.6 for the general series. -/
theorem prime_dvd_GF_pred_or_succ (hodd : P ≠ 2) (a b : ℤ) (hk : ¬ (P : ℤ) ∣ a ^ 2 + 4 * b) :
    (P : ℤ) ∣ GF a b (P - 1) ∨ (P : ℤ) ∣ GF a b (P + 1) := by
  rw [dvd_GF_iff, dvd_GF_iff]
  have hk' : (a : ZMod P) ^ 2 + 4 * (b : ZMod P) ≠ 0 := by
    intro h
    apply hk
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact h
  rcases pow_half_eq_one_or_neg_one hodd hk' with h | h
  · exact Or.inl ((rem_xvii_cases hodd _ _).1 h)
  · exact Or.inr ((rem_xviii_cases hodd _ _).1 h)

end Apparition

/-! ## The series after a term that is `0` (page 96) -/

section Shift

/-- **Diary lines 3045–3047 (page 96).** "Now, if n = P+1 or P−1, such that P = F(F_n) then let F_{n−1} R_P =
r. Since F_n R_P = 0, F_{n+1} R_P = rb. ∴ F_{n+k} R_P = r·F_k R_P, where k < n": after a term that is `0`, the
series starts again, multiplied by `r`, the term before the `0`.

It holds in any commutative ring (so for remainders on division by any number), for every `n ≥ 1` with
`F_n = 0` and every `k`; the diary's `n = P ± 1` and `k < n` are not needed. For `a = b = 1` it is the first
step of the Corr. on page 63 (`Ch6.F_add_modEq`).

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's "∴" (the two terms `0`, `rb` are `r` times `F_0`, `F_1`,
and the rule does the rest) is made an induction on `k`.* -/
theorem GF_add_of_zero {R : Type*} [CommSemiring R] (a b : R) {n : ℕ} (hn : 1 ≤ n)
    (h0 : GF a b n = 0) (k : ℕ) : GF a b (n + k) = GF a b (n - 1) * GF a b k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  induction k using Nat.twoStepInduction with
  | zero => simpa using h0
  | one =>
    -- F_{n+1} = a F_n + b F_{n−1} = rb
    rw [show m + 1 + 1 = m + 2 from rfl, GF_add_two, h0, GF_one]
    ring
  | more k h1 h2 =>
    rw [show m + 1 + (k + 2) = (m + 1 + k) + 2 by ring, GF_add_two, GF_add_two,
      show m + 1 + k + 1 = m + 1 + (k + 1) by ring, h1, h2]
    ring

/-- **Diary line 3052 (page 96), item 4), equation (xx).** "Similarly, F_{2n−1} R_P = r·F_{n−1} R_P = r². 4)
Similarly, F_{nk−1} R_P = r^k R_P … (xx)". For `a = b = 1` it is the Corr. on page 63
(`Ch6.corollary_powers`).

*Faithfulness: FAITHFUL, DETAIL ADDED. "Similarly" is made an induction on `k`.* -/
theorem rem_xx {R : Type*} [CommSemiring R] (a b : R) {n : ℕ} (hn : 1 ≤ n) (h0 : GF a b n = 0)
    {k : ℕ} (hk : 1 ≤ k) : GF a b (n * k - 1) = GF a b (n - 1) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have e : n * (k + 1) - 1 = n + (n * k - 1) := by
      have hpos : 1 ≤ n * k := Nat.mul_pos hn hk
      rw [mul_add, mul_one]
      omega
    rw [e, GF_add_of_zero a b hn h0, ih, pow_succ]
    ring

variable {K : Type*} [Field K] (a : K) {b : K}

/-- **Diary lines 3202–3204 (page 100), the Note.** "We know, F_m = F_n F_{m−n+1}/b + F_{n−1} F_{m−n} ∴ F_m
R_P = F_{n−1} R_P · F_{m−n} R_P": the same restart, for any integer shift, from equation (vi). Here with `k`
for `m − n`. It holds in any field (`b ≠ 0`).

*Faithfulness: FAITHFUL. Equation (vi) with the term `F_n = 0`.* -/
theorem GFz_add_of_zero (hb : b ≠ 0) {n : ℤ} (h0 : GFz a b n = 0) (k : ℤ) :
    GFz a b (n + k) = GFz a b (n - 1) * GFz a b k := by
  have h := expansion_vi a hb (n + k) n
  rw [show n + k - n + 1 = k + 1 by ring, show n + k - n = k by ring, h0] at h
  rw [h]
  ring

/-- Equation (xx) with integer indices, in any field: `F_{nq−1} = r^q`, `r = F_{n−1}`, for every whole
number `q` (for `q = 0` it reads `F_{−1} = 1`). -/
theorem GFz_mul_pred (hb : b ≠ 0) {n : ℤ} (h0 : GFz a b n = 0) (q : ℕ) :
    GFz a b (n * q - 1) = GFz a b (n - 1) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : n * ((q + 1 : ℕ) : ℤ) - 1 = n + (n * q - 1) := by push_cast; ring
    rw [e, GFz_add_of_zero a hb h0, ih, pow_succ]
    ring

/-- **Diary line 3073 (page 96):** "(∵ F_{qn} R_P = 0)". If `F_n = 0` then `F_{nq} = 0`: `F_n` is a factor
of `F_{nq}` (§7.3, equation (xv)). -/
theorem GFz_mul_of_zero (hb : b ≠ 0) {n : ℤ} (h0 : GFz a b n = 0) (q : ℕ) : GFz a b (n * q) = 0 := by
  rw [multiples_expansion a hb n q, h0, zero_mul]

/-- **Diary lines 3067–3074 (page 96), item 6), equation (xxiii).** "6) To find F_m R_P, when m > n. Let m =
qn + r, r < n. ∴ F_m R_P = F_{qn+r} R_P. Now, F_{qn+r} = F_{qn} F_{r+1}/b + F_{qn−1} F_r ∴ F_{qn+r} R_P = r₁^q
· F_r R_P (∵ F_{qn} R_P = 0) where r₁ = F_{n−1} R_P … (xxiii)". (`r < n` is not needed.)

*Faithfulness: FAITHFUL. Equation (vi), `F_{qn} = 0` and equation (xx).* -/
theorem rem_xxiii (hb : b ≠ 0) {n : ℤ} (h0 : GFz a b n = 0) (q : ℕ) (r : ℤ) :
    GFz a b (q * n + r) = GFz a b (n - 1) ^ q * GFz a b r := by
  -- F_{qn+r} = F_{qn} F_{r+1}/b + F_{qn−1} F_r
  have h := expansion_vi a hb (n * q + r) (n * q)
  rw [show n * (q : ℤ) + r - n * q + 1 = r + 1 by ring, show n * (q : ℤ) + r - n * q = r by ring,
    GFz_mul_of_zero a hb h0 q, GFz_mul_pred a hb h0 q] at h
  rw [show (q : ℤ) * n + r = n * q + r by ring, h]
  ring

/-- **Diary line 3054 (page 96).** "Infact, F_{n−m} R_P = F_{−m} R_P = (−1)^{m−1} F_m / b^m R_P" (written
there for `r = 1`): in general `F_{n−m} = r · F_{−m}`, and `F_{−m} = (−1)^{m−1} F_m / b^m` (§7.3, special case
(b)).

*Faithfulness: FAITHFUL.* -/
theorem GFz_sub_of_zero (hb : b ≠ 0) {n : ℤ} (h0 : GFz a b n = 0) (m : ℤ) :
    GFz a b (n - m) = GFz a b (n - 1) * ((-1) ^ (m - 1) * GFz a b m / b ^ m) := by
  have h := GFz_add_of_zero a hb h0 (-m)
  rw [show n + -m = n - m by ring, GFz_neg a hb m] at h
  exact h

/-- `(−1)^{m−1} b^m = −(−b)^m`, for any integer `m`. -/
theorem neg_one_zpow_pred_mul_zpow (b : K) (m : ℤ) : (-1 : K) ^ (m - 1) * b ^ m = -(-b) ^ m := by
  have h := neg_one_zpow_mul_zpow_succ b (m - 1)
  rwa [show m - 1 + 1 = m by ring] at h

/-- **Diary lines 3054–3059 (page 96), item 5), equation (xxi), in general form.** If `F_n = 0` and
`F_{n−1} = 1` then "F_{n−m} R_P = F_{−m} R_P = (−1)^{m−1} F_m / b^m R_P ∴ F_m R_P = −(−b)^m F_{n−m} R_P
… (xxi)", for every integer `m`. The diary has it for `n = P − 1` (`rem_xxi`).

*Faithfulness: FAITHFUL.* -/
theorem rem_xxi_of (hb : b ≠ 0) {n : ℤ} (h0 : GFz a b n = 0) (h1 : GFz a b (n - 1) = 1) (m : ℤ) :
    GFz a b m = -(-b) ^ m * GFz a b (n - m) := by
  have hbm : b ^ m ≠ 0 := zpow_ne_zero _ hb
  have hsq : (-1 : K) ^ (m - 1) * (-1) ^ (m - 1) = 1 := by rw [← mul_zpow]; norm_num
  rw [GFz_sub_of_zero a hb h0 m, h1, ← neg_one_zpow_pred_mul_zpow b m]
  field_simp
  linear_combination (-GFz a b m) * hsq

/-- **Diary lines 3061–3065 (page 96), item 5), equation (xxii), in general form.** If `F_n = 0` and
`F_{n−1} = −b` then "F_{n−m} R_P = −b · F_{−m} R_P = −(−1/b)^{m−1} F_m R_P ∴
F_m R_P = −(−b)^{m−1} F_{n−m} R_P … (xxii)", for every integer `m`. The diary has it for `n = P + 1`
(`rem_xxii`).

*Faithfulness: FAITHFUL.* -/
theorem rem_xxii_of (hb : b ≠ 0) {n : ℤ} (h0 : GFz a b n = 0) (h1 : GFz a b (n - 1) = -b) (m : ℤ) :
    GFz a b m = -(-b) ^ (m - 1) * GFz a b (n - m) := by
  have hnb : (-b) ≠ 0 := neg_ne_zero_of_ne_zero hb
  have hbm : b ^ m ≠ 0 := zpow_ne_zero _ hb
  have hsq : (-1 : K) ^ (m - 1) * (-1) ^ (m - 1) = 1 := by rw [← mul_zpow]; norm_num
  -- −(−b)^{m−1} · (−b) = −(−b)^m = (−1)^{m−1} b^m
  have key : -(-b) ^ (m - 1) * (-b) = (-1) ^ (m - 1) * b ^ m := by
    rw [neg_one_zpow_pred_mul_zpow b m, show m = m - 1 + 1 by ring, zpow_add_one₀ hnb,
      show m - 1 + 1 - 1 = m - 1 by ring]
    ring
  rw [GFz_sub_of_zero a hb h0 m, h1,
    show -(-b) ^ (m - 1) * (-b * ((-1) ^ (m - 1) * GFz a b m / b ^ m))
      = (-(-b) ^ (m - 1) * (-b)) * ((-1) ^ (m - 1) * GFz a b m / b ^ m) by ring, key]
  field_simp
  linear_combination (-GFz a b m) * hsq

/-- **Diary lines 3202–3208 (page 100), the Note.** "[Note: F_m R_P in terms of F_{n−m} R_P, m < n can be
obtained in this way too. We know, F_m = F_n F_{m−n+1}/b + F_{n−1} F_{m−n} ∴ F_m R_P = F_{n−1} R_P · F_{m−n}
R_P. Let F_{n−1} R_P = r₁ ∴ F_m R_P = r₁·(−1)^{n−m−1} F_{n−m} / b^{n−m} R_P = r₁·(−1)^{n−m−1}·b^{m−n} F_{n−m}
R_P".

*Faithfulness: FAITHFUL. Equation (vi), then `F_{−j} = (−1)^{j−1} F_j / b^j` with `j = n − m`.* -/
theorem note_general (hb : b ≠ 0) {n : ℤ} (h0 : GFz a b n = 0) (m : ℤ) :
    GFz a b m = GFz a b (n - 1) * (-1) ^ (n - m - 1) * GFz a b (n - m) / b ^ (n - m) := by
  -- F_m = F_{n−1} F_{m−n}
  have h1 : GFz a b m = GFz a b (n - 1) * GFz a b (m - n) := by
    have h := GFz_add_of_zero a hb h0 (m - n)
    rwa [show n + (m - n) = m by ring] at h
  -- F_{m−n} = F_{−(n−m)} = (−1)^{n−m−1} F_{n−m} / b^{n−m}
  have h2 := GFz_neg a hb (n - m)
  rw [show -(n - m) = m - n by ring] at h2
  rw [h1, h2]
  ring

/-- The Note's formula with the powers of `−1` and of `b` reduced: if `(−1)^{n−m−1} = (−1)^i` (the two
exponents differ by an even number) and `b^{m−n} = b^j` (that is, `b^{n−m} · b^j = 1`), then
`F_m = r₁ (−1)^i b^j F_{n−m}`. The three cases of the Note are instances. -/
theorem note_reduced (hb : b ≠ 0) {n : ℤ} (h0 : GFz a b n = 0) (m : ℤ) {i j : ℤ}
    (hpar : Even (n - m - 1 - i)) (hpow : b ^ (n - m) * b ^ j = 1) :
    GFz a b m = GFz a b (n - 1) * (-1) ^ i * b ^ j * GFz a b (n - m) := by
  have hbn : b ^ (n - m) ≠ 0 := zpow_ne_zero _ hb
  have hsign : (-1 : K) ^ (n - m - 1) = (-1) ^ i := by
    rw [show n - m - 1 = i + (n - m - 1 - i) by ring, zpow_add₀ (by norm_num : (-1 : K) ≠ 0),
      hpar.neg_one_zpow, mul_one]
  rw [note_general a hb h0 m, hsign, div_eq_iff hbn]
  linear_combination (-(GFz a b (n - 1) * (-1) ^ i * GFz a b (n - m))) * hpow

end Shift

/-! ## Items 5) and 6) for `n = P − 1` and `n = P + 1`; special cases (pages 96–97) -/

section PrimeIndex

variable {P : ℕ} [hP : Fact P.Prime]

/-- **Diary line 3054 (page 96).** "When n = P−1, F_{n+1} R_P = F_P R_P = b": if an odd prime `P` is a factor
of `F_{P−1}` and not of `a`, then `F_P` leaves remainder `b`.

By (xvii), `(a/2)(1 − k^{(P−1)/2})` leaves `0`, so `k^{(P−1)/2}` leaves 1, and (xix) gives `b`. The diary
does not say that `a` must not be a multiple of `P`. It is needed: with `a = 3`, `b = 2`, `P = 3` the term
`F_2 = 6` is a multiple of 3 and `F_3 = 22` leaves `1 = −b`, not `b` (`conditions_needed_pred`).

*Faithfulness: CORRECTED. The condition "`P` is not a factor of `a`" is added; the statement is false
without it. With the condition the proof is the diary's: (xvii), then (xix).* -/
theorem GF_prime_of_pred_zero (hodd : P ≠ 2) {a b : ZMod P} (ha : a ≠ 0) (h0 : GF a b (P - 1) = 0) :
    GF a b P = b := by
  have h2 := two_ne_zero_zmod hodd
  have h17 := rem_xvii_all hodd a b
  rw [h0] at h17
  -- (a/2)(1 − k^{(P−1)/2}) = 0 and a/2 ≠ 0
  have hk : (a ^ 2 + 4 * b) ^ ((P - 1) / 2) = 1 := by
    have h := (mul_eq_zero.mp h17.symm).resolve_left (div_ne_zero ha h2)
    linear_combination -h
  exact (rem_xix_cases hodd a b).1 hk

/-- **The conditions on `a` cannot be dropped, `n = P − 1`.** With `a = 3`, `b = 2`, `P = 3` (so `a` is a
multiple of `P`) the series is `0, 2, 6, 22, …`, with remainders `0, 2, 0, 1, …`. `3 = F(F_2)`, and yet:
`F_3` leaves `1`, not `b = 2`; `F_1` leaves `2`, not `1`; (xxi) fails for `m = 1`; the remainders do not
repeat with period `P − 1 = 2` (`F_3`, `F_1` leave `1`, `2`); and `(−b)^{(P−1)/2}` leaves `1` while
`F_{(P−1)/2} = F_1` is not a multiple of 3. -/
theorem conditions_needed_pred :
    GF (3 : ZMod 3) 2 (3 - 1) = 0
      ∧ GF (3 : ZMod 3) 2 3 ≠ 2
      ∧ GF (3 : ZMod 3) 2 (3 - 2) ≠ 1
      ∧ GF (3 : ZMod 3) 2 1 ≠ -(-2) ^ 1 * GF (3 : ZMod 3) 2 (3 - 1 - 1)
      ∧ GF (3 : ZMod 3) 2 (1 * (3 - 1) + 1) ≠ GF (3 : ZMod 3) 2 1
      ∧ (-(2 : ZMod 3)) ^ ((3 - 1) / 2) = 1 ∧ GF (3 : ZMod 3) 2 ((3 - 1) / 2) ≠ 0 := by
  decide

/-- **The conditions on `a` cannot be dropped, `n = P + 1`.** With `a = 5`, `b = 4`, `P = 5` the remainders
of the series are `0, 4, 0, 1, 0, 4, 0, 1, …`. `5 = F(F_6)`, and yet: `F_5` leaves `4 = b`, not `−b`; (xxii)
fails for `m = 1`; `F_{(P+1)+1} = F_7` leaves `1`, not `(−b)·F_1`; `(−b)^1` leaves `1` and `F_7`, `F_1` leave
`1`, `4`; and `(−b)^{(P−1)/2}` leaves `1` while `F_{(P+1)/2} = F_3` is not a multiple of 5. -/
theorem conditions_needed_succ :
    GF (5 : ZMod 5) 4 (5 + 1) = 0
      ∧ GF (5 : ZMod 5) 4 5 ≠ -4
      ∧ GF (5 : ZMod 5) 4 1 ≠ -(-4) ^ (1 - 1) * GF (5 : ZMod 5) 4 (5 + 1 - 1)
      ∧ GF (5 : ZMod 5) 4 (1 * (5 + 1) + 1) ≠ (-4) ^ 1 * GF (5 : ZMod 5) 4 1
      ∧ (-(4 : ZMod 5)) ^ 1 = 1 ∧ GF (5 : ZMod 5) 4 (1 * (5 + 1) + 1) ≠ GF (5 : ZMod 5) 4 1
      ∧ (-(4 : ZMod 5)) ^ ((5 - 1) / 2) = 1 ∧ GF (5 : ZMod 5) 4 ((5 + 1) / 2) ≠ 0 := by
  decide

/-- **Diary line 3054 (page 96).** "∴ F_{n−1} R_P = 1" (for `n = P − 1`): from `F_{n+1} = a F_n + b F_{n−1}`
with `F_{n+1} R_P = b` and `F_n R_P = 0`.

*Faithfulness: CORRECTED. Conditions added: `P` is not a factor of `a` (as for `GF_prime_of_pred_zero`) or of
`b` (`b` is cancelled); the statement is false without them (`conditions_needed_pred`). With them the proof
is the diary's.* -/
theorem GF_pred_pred_of_pred_zero (hodd : P ≠ 2) {a b : ZMod P} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : GF a b (P - 1) = 0) : GF a b (P - 2) = 1 := by
  have hP2 := hP.out.two_le
  have hrule : GF a b P = a * GF a b (P - 1) + b * GF a b (P - 2) := by
    have h := GF_add_two a b (P - 2)
    rwa [show P - 2 + 2 = P by omega, show P - 2 + 1 = P - 1 by omega] at h
  rw [GF_prime_of_pred_zero hodd ha h0, h0, mul_zero, zero_add] at hrule
  exact mul_left_cancel₀ hb (by rw [mul_one]; exact hrule.symm)

/-- **Diary line 3061 (page 96).** "When n = P+1, F_{n−1} R_P = F_P R_P = −b": if an odd prime `P` is a factor
of `F_{P+1}` and not of `a` or `b`, then `F_P` leaves remainder `−b`.

By (xviii), `ab (k^{(P−1)/2} + 1)/2` leaves `0`, so `k^{(P−1)/2}` leaves `−1`, and (xix) gives `−b`.

*Faithfulness: CORRECTED. The conditions "`P` is not a factor of `a` or of `b`" are added; the statement
is false without the first (`conditions_needed_succ`). With them the proof is the diary's: (xviii), then
(xix).* -/
theorem GF_prime_of_succ_zero (hodd : P ≠ 2) {a b : ZMod P} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : GF a b (P + 1) = 0) : GF a b P = -b := by
  have h18 := two_mul_GF_succ hodd a b
  rw [h0, mul_zero, fermat_zmod ha] at h18
  -- ab (1 + k^{(P−1)/2}) = 0
  have hk : (a ^ 2 + 4 * b) ^ ((P - 1) / 2) = -1 := by
    have h := (mul_eq_zero.mp h18.symm).resolve_left (mul_ne_zero ha hb)
    linear_combination h
  exact (rem_xix_cases hodd a b).2.1 hk

/-- For `n = P − 1` with `P = F(F_n)`: `F_n R_P = 0` and `r = F_{n−1} R_P = 1`, with integer indices. -/
theorem GFz_pred_zero_and_one (hodd : P ≠ 2) {a b : ZMod P} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : GF a b (P - 1) = 0) : GFz a b ((P : ℤ) - 1) = 0 ∧ GFz a b ((P : ℤ) - 1 - 1) = 1 := by
  have hP2 := hP.out.two_le
  constructor
  · rw [show (P : ℤ) - 1 = ((P - 1 : ℕ) : ℤ) by omega, GFz_natCast]
    exact h0
  · rw [show (P : ℤ) - 1 - 1 = ((P - 2 : ℕ) : ℤ) by omega, GFz_natCast]
    exact GF_pred_pred_of_pred_zero hodd ha hb h0

/-- For `n = P + 1` with `P = F(F_n)`: `F_n R_P = 0` and `r = F_{n−1} R_P = −b`, with integer indices. -/
theorem GFz_succ_zero_and_neg (hodd : P ≠ 2) {a b : ZMod P} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : GF a b (P + 1) = 0) : GFz a b ((P : ℤ) + 1) = 0 ∧ GFz a b ((P : ℤ) + 1 - 1) = -b := by
  constructor
  · rw [show (P : ℤ) + 1 = ((P + 1 : ℕ) : ℤ) by omega, GFz_natCast]
    exact h0
  · rw [show (P : ℤ) + 1 - 1 = ((P : ℕ) : ℤ) by omega, GFz_natCast]
    exact GF_prime_of_succ_zero hodd ha hb h0

/-- **Diary line 3054 (page 96).** "F_{n−2} R_P = −a/b and so on" (for `n = P − 1`): the terms before `F_n`
are those before `F_0`: `F_{−2} = −F_2/b² = −a/b`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The rule read backwards from `F_n R_P = 0`, `F_{n−1} R_P = 1`; the
conditions on `a`, `b` are those of `GF_pred_pred_of_pred_zero`.* -/
theorem GFz_pred_sub_two (hodd : P ≠ 2) {a b : ZMod P} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : GF a b (P - 1) = 0) : GFz a b ((P : ℤ) - 1 - 2) = -a / b := by
  obtain ⟨hn0, hn1⟩ := GFz_pred_zero_and_one hodd ha hb h0
  rw [GFz_sub_of_zero a hb hn0 2, hn1, GFz_two]
  norm_num
  field_simp

/-- **Diary lines 3054–3059 (page 96), item 5), equation (xxi).** "5) To find F_m R_P, when m < n in terms of
F_{n−m} R_P: When n = P−1, F_{n+1} R_P = F_P R_P = b ∴ F_{n−1} R_P = 1, F_{n−2} R_P = −a/b and so on. Infact,
F_{n−m} R_P = F_{−m} R_P = (−1)^{m−1} F_m / b^m R_P ∴ F_m R_P = −(−b)^m F_{n−m} R_P … (xxi)". For `a = b = 1`
it is result (i) of §6.8.

For an odd prime `P` that is a factor of `F_{P−1}` and not of `a` or `b`; `m` may be any integer (`m < n`
is not needed).

*Faithfulness: CORRECTED. The conditions "`P` is not a factor of `a` or of `b`" are added: (xxi) is false
without the first (`conditions_needed_pred`) and has no meaning without the second. With them the proof is
the diary's.* -/
theorem rem_xxi (hodd : P ≠ 2) {a b : ZMod P} (ha : a ≠ 0) (hb : b ≠ 0) (h0 : GF a b (P - 1) = 0)
    (m : ℤ) : GFz a b m = -(-b) ^ m * GFz a b ((P : ℤ) - 1 - m) := by
  obtain ⟨hn0, hn1⟩ := GFz_pred_zero_and_one hodd ha hb h0
  exact rem_xxi_of a hb hn0 hn1 m

/-- **Diary lines 3061–3065 (page 96), item 5), equation (xxii).** "When n = P+1, F_{n−1} R_P = F_P R_P = −b.
We shall obtain F_{n−m} R_P = −b · F_{−m} R_P = −(−1/b)^{m−1} F_m R_P ∴ F_m R_P = −(−b)^{m−1} F_{n−m} R_P …
(xxii)". For `a = b = 1` it is result (i) of §6.8.

*Faithfulness: CORRECTED, as for `rem_xxi` (`conditions_needed_succ`). With the two conditions the proof
is the diary's.* -/
theorem rem_xxii (hodd : P ≠ 2) {a b : ZMod P} (ha : a ≠ 0) (hb : b ≠ 0) (h0 : GF a b (P + 1) = 0)
    (m : ℤ) : GFz a b m = -(-b) ^ (m - 1) * GFz a b ((P : ℤ) + 1 - m) := by
  obtain ⟨hn0, hn1⟩ := GFz_succ_zero_and_neg hodd ha hb h0
  exact rem_xxii_of a hb hn0 hn1 m

/-- **Diary lines 3080–3081 (page 97).** "If n = P−1, r₁ = 1 ∴ F_{qn+r} R_P = F_r R_P, q ∈ W": when `P` is
a factor of `F_{P−1}` the remainders of the series repeat with period `P − 1`. For `a = b = 1` it is result
(iii) of §6.8.

*Faithfulness: CORRECTED, as for `rem_xxi`: the same two conditions are added (false without them,
`conditions_needed_pred`). With them the proof is the diary's: equation (xxiii) with `r₁ = 1`.* -/
theorem rem_period_pred (hodd : P ≠ 2) {a b : ZMod P} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : GF a b (P - 1) = 0) (q : ℕ) (r : ℤ) : GFz a b (q * ((P : ℤ) - 1) + r) = GFz a b r := by
  obtain ⟨hn0, hn1⟩ := GFz_pred_zero_and_one hodd ha hb h0
  rw [rem_xxiii a hb hn0 q r, hn1, one_pow, one_mul]

/-- **Diary lines 3082–3083 (page 97).** "If n = P+1, r₁ = −b ∴ F_{qn+r} R_P = (−b)^q · F_r R_P". For
`a = b = 1` it is result (ii) of §6.8.

*Faithfulness: CORRECTED, as for `rem_xxii`: the same two conditions are added (false without them,
`conditions_needed_succ`). With them the proof is the diary's: equation (xxiii) with `r₁ = −b`.* -/
theorem rem_period_succ (hodd : P ≠ 2) {a b : ZMod P} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : GF a b (P + 1) = 0) (q : ℕ) (r : ℤ) :
    GFz a b (q * ((P : ℤ) + 1) + r) = (-b) ^ q * GFz a b r := by
  obtain ⟨hn0, hn1⟩ := GFz_succ_zero_and_neg hodd ha hb h0
  rw [rem_xxiii a hb hn0 q r, hn1]

/-- **Diary lines 3084–3085 (page 97).** "when (−b)^q R_P = 1, i.e. q = m·ᴾ⁻ᵇN_P, m ∈ N, F_{qn+r} R_P = F_r
R_P": when `P` is a factor of `F_{P+1}` the remainders repeat with period `(P + 1) · ᴾ⁻ᵇN_P`. (For "i.e. q =
m·ᴾ⁻ᵇN_P" see `neg_natCast_pow_eq_one_iff_nFn`.)

*Faithfulness: CORRECTED, as for `rem_period_succ`.* -/
theorem rem_period_succ_of_pow (hodd : P ≠ 2) {a b : ZMod P} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : GF a b (P + 1) = 0) {q : ℕ} (hq : (-b) ^ q = 1) (r : ℤ) :
    GFz a b (q * ((P : ℤ) + 1) + r) = GFz a b r := by
  rw [rem_period_succ hodd ha hb h0 q r, hq, one_mul]

/-- **Diary lines 3087–3095 (page 97), the special case.** "If n = P−1, and m = n/2, from (xxi) we have
F_{n/2} R_P = −(−b)^{n/2} F_{n/2} R_P. ∴ Either, P = F(F_{(P−1)/2}), or (P−b)^{(P−1)/2} = −1, i.e. ᴾ⁻ᵇN_P ≠
F((P−1)/2)."

*Faithfulness: CORRECTED, as for `rem_xxi`: the same two conditions are added (false without them,
`conditions_needed_pred`). With them the proof is the diary's: `(1 + (−b)^{(P−1)/2}) · F_{(P−1)/2}` leaves
`0` and `P` is prime.* -/
theorem half_pred_cases (hodd : P ≠ 2) {a b : ZMod P} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : GF a b (P - 1) = 0) : GF a b ((P - 1) / 2) = 0 ∨ (-b) ^ ((P - 1) / 2) = -1 := by
  obtain ⟨s, hs⟩ := hP.out.odd_of_ne_two hodd
  have e2 : (P - 1) / 2 = s := by omega
  -- (xxi) with m = n/2
  have h := rem_xxi hodd ha hb h0 (s : ℤ)
  rw [show (P : ℤ) - 1 - s = s by omega, zpow_natCast, GFz_natCast] at h
  have h' : (1 + (-b) ^ s) * GF a b s = 0 := by linear_combination h
  rw [e2]
  rcases mul_eq_zero.mp h' with h1 | h1
  · exact Or.inr (by linear_combination h1)
  · exact Or.inl h1

/-- **Diary lines 3092–3093 (page 97), the special case.** "If n = P+1, and m = n/2 from (xxii), we have
F_{n/2} R_P = −(−b)^{(P−1)/2} F_{n/2} R_P. ∴ Either, P = F(F_{(P+1)/2}), or (P−b)^{(P−1)/2} = −1, i.e. ᴾ⁻ᵇN_P
≠ F((P−1)/2)."

*Faithfulness: CORRECTED, as for `rem_xxii` (`conditions_needed_succ`). With the two conditions the proof
is the diary's.* -/
theorem half_succ_cases (hodd : P ≠ 2) {a b : ZMod P} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : GF a b (P + 1) = 0) : GF a b ((P + 1) / 2) = 0 ∨ (-b) ^ ((P - 1) / 2) = -1 := by
  obtain ⟨s, hs⟩ := hP.out.odd_of_ne_two hodd
  have e2 : (P - 1) / 2 = s := by omega
  have e3 : (P + 1) / 2 = s + 1 := by omega
  -- (xxii) with m = n/2
  have h := rem_xxii hodd ha hb h0 ((s + 1 : ℕ) : ℤ)
  rw [show (P : ℤ) + 1 - ((s + 1 : ℕ) : ℤ) = ((s + 1 : ℕ) : ℤ) by omega,
    show ((s + 1 : ℕ) : ℤ) - 1 = (s : ℤ) by omega, zpow_natCast, GFz_natCast] at h
  have h' : (1 + (-b) ^ s) * GF a b (s + 1) = 0 := by linear_combination h
  rw [e2, e3]
  rcases mul_eq_zero.mp h' with h1 | h1
  · exact Or.inr (by linear_combination h1)
  · exact Or.inl h1

/-- **Diary line 3093 and the footnote at the bottom of page 97.** "∴ If P ≠ F(F_{n/2}) ⟹ ᴾ⁻ᵇN_P ≠ F((P−1)/2).
* Hence, if ᴾ⁻ᵇN_P = F((P−1)/2), then P = F(F_{n/2}) if n ≠ P." Here for `n = P − 1`: if `(−b)^{(P−1)/2}`
leaves 1 and `P` is a factor of `F_{P−1}`, then `P` is a factor of `F_{(P−1)/2}`.

In modern terms: if `−b = Q` is a quadratic residue mod `P` then `P` divides `U_{(P − (k/P))/2}` (known;
Lucas, Lehmer). For `a = b = 1` it is the special case of §6.8: `−1` is a residue when `4 = F(P − 1)`
(`Ch6.prime_dvd_F_half`).

*Faithfulness: CORRECTED, as for `half_pred_cases` (the same two conditions). With them the proof is the
diary's.* -/
theorem prime_dvd_GF_half_pred (hodd : P ≠ 2) {a b : ZMod P} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : GF a b (P - 1) = 0) (hQ : (-b) ^ ((P - 1) / 2) = 1) : GF a b ((P - 1) / 2) = 0 := by
  rcases half_pred_cases hodd ha hb h0 with h | h
  · exact h
  · exact absurd (hQ.symm.trans h) (one_ne_neg_one_zmod hodd)

/-- The same for `n = P + 1`: if `(−b)^{(P−1)/2}` leaves 1 and `P` is a factor of `F_{P+1}`, then `P` is a
factor of `F_{(P+1)/2}`.

*Faithfulness: CORRECTED, as for `half_succ_cases`.* -/
theorem prime_dvd_GF_half_succ (hodd : P ≠ 2) {a b : ZMod P} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : GF a b (P + 1) = 0) (hQ : (-b) ^ ((P - 1) / 2) = 1) : GF a b ((P + 1) / 2) = 0 := by
  rcases half_succ_cases hodd ha hb h0 with h | h
  · exact h
  · exact absurd (hQ.symm.trans h) (one_ne_neg_one_zmod hodd)

/-- **The footnote of page 97 for whole numbers `a`, `b`, in the diary's words:** let `P` be an odd prime
that is not a factor of `a` or of `b`, and let `(−b)^{(P−1)/2}` leave remainder 1 ("ᴾ⁻ᵇN_P = F((P−1)/2)").
If `P = F(F_{P−1})` then `P = F(F_{(P−1)/2})`, and if `P = F(F_{P+1})` then `P = F(F_{(P+1)/2})`. -/
theorem prime_dvd_GF_half (hodd : P ≠ 2) (a b : ℤ) (ha : ¬ (P : ℤ) ∣ a) (hb : ¬ (P : ℤ) ∣ b)
    (hQ : (P : ℤ) ∣ (-b) ^ ((P - 1) / 2) - 1) :
    ((P : ℤ) ∣ GF a b (P - 1) → (P : ℤ) ∣ GF a b ((P - 1) / 2))
      ∧ ((P : ℤ) ∣ GF a b (P + 1) → (P : ℤ) ∣ GF a b ((P + 1) / 2)) := by
  have ha' : (a : ZMod P) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a P).mp h)
  have hb' : (b : ZMod P) ≠ 0 := fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b P).mp h)
  have hQ' : (-(b : ZMod P)) ^ ((P - 1) / 2) = 1 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mpr hQ
    push_cast at h
    linear_combination h
  simp only [dvd_GF_iff]
  exact ⟨fun h0 => prime_dvd_GF_half_pred hodd ha' hb' h0 hQ',
    fun h0 => prime_dvd_GF_half_succ hodd ha' hb' h0 hQ'⟩

/-- A check of the footnote on numbers, not in the diary: `a = 3`, `b = 1` (`k = 13`), `P = 17`. Here
`−b = −1` and `(−1)^8 = 1`; `13^8` leaves 1 on division by 17, so `17 = F(F_16)`; and indeed
`17 = F(F_8)`: `F_8 = 3927 = 17 · 231`. -/
theorem prime_dvd_GF_half_example :
    GF (3 : ℤ) 1 8 = 3927 ∧ (17 : ℤ) ∣ GF (3 : ℤ) 1 8 ∧ (17 : ℤ) ∣ GF (3 : ℤ) 1 16 := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## The Note on pages 100–101: the same by equation (vi) -/

/-- `b^{P−1} = 1` with the exponent written as an integer. -/
theorem zpow_pred_eq_one {b : ZMod P} (hb : b ≠ 0) : b ^ ((P : ℤ) - 1) = 1 := by
  have hP2 := hP.out.two_le
  rw [show (P : ℤ) - 1 = ((P - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  exact fermat_zmod hb

/-- **Diary lines 3211–3217 (page 100), the Note, first case.** "If n = P−1, r₁ = 1 ∴ F_m R_P =
(−1)^{m−1}·b^{P−1−m} F_{n−m} R_P = (−1)^{m−1}·b^m·F_{n−m} R_P = −(−b)^m·F_{n−m} R_P": equation (xxi) again, by
the route of the Note.

On the page the middle expression has the exponent `P − 1 − m`; it should be `m − (P − 1)` (the line above
has `b^{m−n}`). A slip of the pen: the next expression, `b^m`, is right.

*Faithfulness: CORRECTED, as for `rem_xxi` (the same two conditions). With them the proof follows the
Note: `(−1)^{n−m−1} = (−1)^{m−1}` because `P` is odd, and `b^{m−n} = b^m` because `b^{P−1} R_P = 1`.* -/
theorem note_case_pred (hodd : P ≠ 2) {a b : ZMod P} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : GF a b (P - 1) = 0) (m : ℤ) :
    GFz a b m = -(-b) ^ m * GFz a b ((P : ℤ) - 1 - m) := by
  obtain ⟨s, hs⟩ := hP.out.odd_of_ne_two hodd
  obtain ⟨hn0, hn1⟩ := GFz_pred_zero_and_one hodd ha hb h0
  have hpar : Even ((P : ℤ) - 1 - m - 1 - (m - 1)) := ⟨(s : ℤ) - m, by omega⟩
  have hpow : b ^ ((P : ℤ) - 1 - m) * b ^ m = 1 := by
    rw [← zpow_add₀ hb, show (P : ℤ) - 1 - m + m = (P : ℤ) - 1 by ring, zpow_pred_eq_one hb]
  rw [note_reduced a hb hn0 m hpar hpow, hn1, one_mul, neg_one_zpow_pred_mul_zpow]

/-- **Diary lines 3218–3220 (page 100), the Note, second case.** "If n = P+1, r₁ = −b, ∴ F_m R_P =
(−b)·(−1)^{m−1}·b^{m−P−1} F_{n−m} R_P = −(−b)^{m−1} F_{n−m} R_P": equation (xxii) again.

*Faithfulness: CORRECTED, as for `rem_xxii` (the same two conditions). With them the proof follows the
Note.* -/
theorem note_case_succ (hodd : P ≠ 2) {a b : ZMod P} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : GF a b (P + 1) = 0) (m : ℤ) :
    GFz a b m = -(-b) ^ (m - 1) * GFz a b ((P : ℤ) + 1 - m) := by
  obtain ⟨s, hs⟩ := hP.out.odd_of_ne_two hodd
  obtain ⟨hn0, hn1⟩ := GFz_succ_zero_and_neg hodd ha hb h0
  have hpar : Even ((P : ℤ) + 1 - m - 1 - (m - 1)) := ⟨(s : ℤ) + 1 - m, by omega⟩
  have hpow : b ^ ((P : ℤ) + 1 - m) * b ^ (m - 2) = 1 := by
    rw [← zpow_add₀ hb, show (P : ℤ) + 1 - m + (m - 2) = (P : ℤ) - 1 by ring, zpow_pred_eq_one hb]
  -- (−b)^{m−1} = (−1)^{m−1} b^{m−2} b
  have e : (-b) ^ (m - 1) = (-1) ^ (m - 1) * (b ^ (m - 2) * b) := by
    rw [← zpow_add_one₀ hb, show m - 2 + 1 = m - 1 by ring, ← mul_zpow]
    congr 1
    ring
  rw [note_reduced a hb hn0 m hpar hpow, hn1, e]
  ring

/-- **Diary lines 3226–3229 (page 101), the Note, third case.** "If n = P, r₁ = a/2 ∴ F_m R_P =
(a/2)·(−1)^m·b^{m−P}·F_{n−m} R_P = −(a/2)(−b)^{m−1}·F_{n−m} R_P": when `P = F(k)` (so that `F_P R_P = 0` and
`F_{P−1} R_P = a/2`, by (xix) and (xvii)), `F_m` leaves the remainder of `−(a/2)(−b)^{m−1} F_{P−m}`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The detail added: `b` must not be a multiple of `P`.* -/
theorem note_case_prime (hodd : P ≠ 2) {a b : ZMod P} (hb : b ≠ 0) (hk : a ^ 2 + 4 * b = 0) (m : ℤ) :
    GFz a b m = -(a / 2) * (-b) ^ (m - 1) * GFz a b ((P : ℤ) - m) := by
  obtain ⟨s, hs⟩ := hP.out.odd_of_ne_two hodd
  have hP2 := hP.out.two_le
  have hn0 : GFz a b (P : ℤ) = 0 := (rem_xix_cases hodd a b).2.2 hk
  have hn1 : GFz a b ((P : ℤ) - 1) = a / 2 := by
    rw [show (P : ℤ) - 1 = ((P - 1 : ℕ) : ℤ) by omega, GFz_natCast]
    exact (rem_xvii_cases hodd a b).2.1 hk
  have hpar : Even ((P : ℤ) - m - 1 - m) := ⟨(s : ℤ) - m, by omega⟩
  have hpow : b ^ ((P : ℤ) - m) * b ^ (m - 1) = 1 := by
    rw [← zpow_add₀ hb, show (P : ℤ) - m + (m - 1) = (P : ℤ) - 1 by ring, zpow_pred_eq_one hb]
  -- (−1)^m = −(−1)^{m−1} and (−b)^{m−1} = (−1)^{m−1} b^{m−1}
  have e1 : (-1 : ZMod P) ^ m = -(-1) ^ (m - 1) := by
    rw [show m = m - 1 + 1 by ring, zpow_add_one₀ (by norm_num : (-1 : ZMod P) ≠ 0),
      show m - 1 + 1 - 1 = m - 1 by ring]
    ring
  have e2 : (-b) ^ (m - 1) = (-1) ^ (m - 1) * b ^ (m - 1) := by
    rw [← mul_zpow]
    congr 1
    ring
  rw [note_reduced a hb hn0 m hpar hpow, hn1, e1, e2]
  ring

end PrimeIndex

end Rediscovery.V1.Ch7
