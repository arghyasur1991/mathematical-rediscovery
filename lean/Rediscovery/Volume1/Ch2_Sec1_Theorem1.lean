import Mathlib

/-!
# Volume 1, Chapter 2, §2.1: powers and remainders; Theorem 1 (Fermat's little theorem)

Diary: `diary/volume_1/math_research_diary.md` lines 120–255 (pages 5–8), written January 2005.

Diary notation used in this section (see `Rediscovery/Notation.md`):

| Diary | Meaning | Lean |
|---|---|---|
| `ᵃR_b` | remainder of `a` on division by `b` | `a % b` |
| `ᵃQ_b` | quotient of `a` on division by `b` | `a / b` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `P` | a prime number | `P` with `hP : P.Prime` |
| `W` | the whole numbers | `ℕ` |

Each result names the diary lines it follows and says how faithful the Lean proof is.
-/

namespace Rediscovery.V1.Ch2

/-! ## The binomial step and proposition ★ (page 6) -/

/-- **Diary lines 157–161.** "(PQ+R)ⁿ = PⁿQⁿ + n Pⁿ⁻¹Qⁿ⁻¹R + … + Rⁿ = PQ′ + Rⁿ (∵ all the other terms have
P as coefficients)."

*Faithfulness: same statement; proved by induction on `n` where the diary appeals to the binomial expansion.* -/
theorem binomial_step (P Q R n : ℕ) : ∃ Q', (P * Q + R) ^ n = P * Q' + R ^ n := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨Q', h⟩ := ih
    refine ⟨Q' * (P * Q + R) + Q * R ^ k, ?_⟩
    rw [pow_succ, h, pow_succ]
    ring

/-- **Diary lines 163–173, proposition ★.** "If 0 < m < P, n ∈ W, Q ∈ W then ᵐⁿR_P = ⁽ᵐ⁺ᴾQ⁾ⁿR_P: all those
numbers whose remainders when divided by P are equal have their remainders equal when raised to any power."

The diary states it for `0 < m < P` with `P` prime; neither is needed, and the proof does not use them.

*Faithfulness: follows the diary (the binomial step, then drop the multiple of `P`).* -/
theorem star (m P Q n : ℕ) : m ^ n % P = (m + P * Q) ^ n % P := by
  obtain ⟨Q', h⟩ := binomial_step P Q m n
  rw [add_comm m (P * Q), h, Nat.mul_add_mod]

/-! ## Theorem 1 (pages 6–8) -/

/-- **Diary lines 149–187.** A power of `m` is never divisible by `P` when `m` is not, so its remainder is
one of `1, …, P − 1`. (§2.1 opens with this: "its powers raised to any no. will also be indivisible".) -/
theorem pow_mod_ne_zero {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (n : ℕ) : m ^ n % P ≠ 0 := fun h =>
  hm (hP.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h))

/-- **Diary lines 189–191.** "No. of possible remainders = 1 to P−1 = P−1, after which remainders must
repeat."

*Faithfulness: this is the diary's counting argument, made precise as the pigeonhole principle on the `P`
exponents `0, …, P−1` and the `P − 1` possible remainders.* -/
theorem remainders_repeat {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) :
    ∃ a d, a < d ∧ d ≤ P - 1 ∧ m ^ d % P = m ^ a % P := by
  have maps : ∀ n ∈ Finset.range P, m ^ n % P ∈ Finset.Icc 1 (P - 1) := by
    intro n _
    have h0 := pow_mod_ne_zero hP hm n
    have hlt := Nat.mod_lt (m ^ n) hP.pos
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have card : (Finset.Icc 1 (P - 1)).card < (Finset.range P).card := by
    have := hP.pos
    simp only [Nat.card_Icc, Finset.card_range]
    omega
  obtain ⟨x, hx, y, hy, hxy, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to card maps
  have hx' := Finset.mem_range.mp hx
  have hy' := Finset.mem_range.mp hy
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, y, h, by omega, heq.symm⟩
  · exact ⟨y, x, h, by omega, heq⟩

/-- **Diary lines 224–242 (page 8).** "ᵐᵃR_P = ᵐᵈR_P ∴ ⁽ᵐᵃ⁻¹·ᵐ⁾R_P = ⁽ᵐᵈ⁻¹·ᵐ⁾R_P ⇒ ᵐᵃ⁻¹R_P = ᵐᵈ⁻¹R_P … Similarly
ᵐᵃ⁻ᵃR_P = ᵐᵈ⁻ᵃR_P, or ᵐᵈ⁻ᵃR_P = ᵐ⁰R_P = 1": a repeated remainder forces an earlier power to leave remainder 1.

The page cancels one `m` at a time and says "Similarly" down to `m⁰`; here `mᵃ` is cancelled in one step. The
diary cancels without comment. That is allowed because `P` is prime and does not divide `m`, which is why the
note on page 7 says "for P being prime, the result is true".

*Faithfulness: the diary's argument, with its repeated cancellation done at once and justified explicitly.* -/
theorem repeat_gives_one {P m a d : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (had : a < d)
    (h : m ^ d % P = m ^ a % P) : m ^ (d - a) % P = 1 := by
  -- m^(d-a) · m^a ≡ 1 · m^a (mod P)
  have h1 : m ^ (d - a) * m ^ a ≡ 1 * m ^ a [MOD P] := by
    rw [← pow_add, Nat.sub_add_cancel had.le, one_mul]
    exact h
  -- m^a and P share no factor, so m^a can be cancelled
  have coprime : Nat.Coprime P (m ^ a) :=
    Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd hP).mpr hm)
  have h2 : m ^ (d - a) ≡ 1 [MOD P] := Nat.ModEq.cancel_right_of_coprime coprime h1
  rw [Nat.ModEq, Nat.mod_eq_of_lt hP.one_lt] at h2
  exact h2

/-- **Diary line 242, "∴ a must be 0 ⇒ ᵐᵈR_P = 1".** Some power `m ^ d` with `0 < d ≤ P − 1` leaves
remainder 1: the remainders "come back to 1".

*Faithfulness: the diary's conclusion, obtained from the two results above.* -/
theorem exists_pow_mod_eq_one {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) :
    ∃ d, 0 < d ∧ d ≤ P - 1 ∧ m ^ d % P = 1 := by
  obtain ⟨a, d, had, hd, h⟩ := remainders_repeat hP hm
  exact ⟨d - a, by omega, by omega, repeat_gives_one hP hm had h⟩

/-- "`m ^ k` leaves remainder 1 mod `P`", said in the integers mod `P`. A bridge to the library. -/
theorem zmod_pow_eq_one_iff {P : ℕ} (hP : P.Prime) (m k : ℕ) :
    (m : ZMod P) ^ k = 1 ↔ m ^ k % P = 1 := by
  have h : ((m ^ k : ℕ) : ZMod P) = ((1 : ℕ) : ZMod P) ↔ m ^ k % P = 1 % P :=
    ZMod.natCast_eq_natCast_iff' _ _ _
  rw [Nat.mod_eq_of_lt hP.one_lt] at h
  simpa using h

/-- **Diary lines 214–218 and 248: "∵ n repeats after d and also after P−1, ∴ d = F(P−1)".**

**GAP IN THE DIARY.** The diary takes `d`, the number of digits of the repeating block, and asserts that it
divides `P − 1` because the block "must repeat after P − 1 times". The counting argument only shows that a
repetition happens *within* `P − 1` steps, not *at* step `P − 1`. That `d` divides `P − 1` is Lagrange's
theorem for the powers of `m` mod `P`, and it is not proved at this point of the diary.

*Faithfulness: statement as in the diary; the proof is NOT the diary's. It is filled from the library
(the order of an element of `ZMod P` divides `P − 1`).* -/
theorem least_period_dvd {P m d : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (hd0 : 0 < d)
    (hd : m ^ d % P = 1) (hmin : ∀ k, 0 < k → k < d → m ^ k % P ≠ 1) : d ∣ P - 1 := by
  have := Fact.mk hP
  have hne : (m : ZMod P) ≠ 0 := fun h0 => hm ((ZMod.natCast_eq_zero_iff m P).mp h0)
  have horder : orderOf (m : ZMod P) = d := by
    rw [orderOf_eq_iff hd0]
    exact ⟨(zmod_pow_eq_one_iff hP m d).mpr hd,
      fun k hk hk0 hk1 => hmin k hk0 hk ((zmod_pow_eq_one_iff hP m k).mp hk1)⟩
  rw [← horder]
  exact ZMod.orderOf_dvd_card_sub_one hne

/-- **Diary line 250: "∴ mᵈ − 1 = F(m^(P−1) − 1)".** If `d` divides `e` then `mᵈ − 1` divides `mᵉ − 1`.

*Faithfulness: the diary states it without proof; proved here from `x − y ∣ xⁿ − yⁿ`.* -/
theorem pow_sub_one_dvd_of_dvd (m : ℕ) {d e : ℕ} (h : d ∣ e) : m ^ d - 1 ∣ m ^ e - 1 := by
  obtain ⟨q, rfl⟩ := h
  rw [pow_mul]
  exact Nat.sub_one_dvd_pow_sub_one (m ^ d) q

/-- **Theorem 1 (diary line 179; proof lines 149–252).** "If P ≠ F(m), then P = F(m^(P−1) − 1) if P is a
prime no." This is **Fermat's little theorem** (Fermat 1640; first published proof Euler 1736).

The diary's route: the remainders of `m, m², m³, …` repeat; the first repetition is a return to 1, at some
`d`; `d` divides `P − 1`; hence `mᵈ − 1` divides `m^(P−1) − 1`; hence `P` does.

*Faithfulness: follows the diary's chain of steps. One step, `d ∣ P − 1`, is a gap in the diary and is
filled from the library (`least_period_dvd`). Everything else is the diary's own argument.* -/
theorem theorem_1 {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) : P ∣ m ^ (P - 1) - 1 := by
  classical
  -- the remainders come back to 1; take the first time, d
  have ex : ∃ d, 0 < d ∧ m ^ d % P = 1 := by
    obtain ⟨d, hd0, -, hd⟩ := exists_pow_mod_eq_one hP hm
    exact ⟨d, hd0, hd⟩
  obtain ⟨hd0, hd⟩ := Nat.find_spec ex
  have hmin : ∀ k, 0 < k → k < Nat.find ex → m ^ k % P ≠ 1 := fun k hk0 hk hk1 =>
    Nat.find_min ex hk ⟨hk0, hk1⟩
  -- P = F(m^d − 1)
  have m_pos : 0 < m := Nat.pos_of_ne_zero (fun h0 => hm (h0 ▸ dvd_zero P))
  have hP_dvd : P ∣ m ^ Nat.find ex - 1 := by
    have h1 : 1 ≡ m ^ Nat.find ex [MOD P] := by
      rw [Nat.ModEq, hd, Nat.mod_eq_of_lt hP.one_lt]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ m_pos)).mp h1
  -- d = F(P − 1), so m^d − 1 = F(m^(P−1) − 1), so P = F(m^(P−1) − 1)
  have hd_dvd : Nat.find ex ∣ P - 1 := least_period_dvd hP hm hd0 hd hmin
  exact dvd_trans hP_dvd (pow_sub_one_dvd_of_dvd m hd_dvd)

/-- **Corollary (diary lines 254–255).** "ᵐ^(k+q(P−1)) R_P = ᵐᵏ R_P": exponents can be reduced by multiples
of `P − 1`.

*Faithfulness: follows the diary (split the power, use Theorem 1).* -/
theorem corollary_1 {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (k q : ℕ) :
    m ^ (k + q * (P - 1)) % P = m ^ k % P := by
  have m_pos : 0 < m := Nat.pos_of_ne_zero (fun h0 => hm (h0 ▸ dvd_zero P))
  -- m^(P−1) leaves remainder 1
  have h1 : m ^ (P - 1) % P = 1 := by
    have h := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ m_pos)).mpr (theorem_1 hP hm)
    rw [Nat.ModEq, Nat.mod_eq_of_lt hP.one_lt] at h
    exact h.symm
  -- m^(k + q(P−1)) = m^k · (m^(P−1))^q
  rw [pow_add, mul_comm q, pow_mul, Nat.mul_mod, Nat.pow_mod (m ^ (P - 1)), h1, one_pow,
    Nat.mod_eq_of_lt hP.one_lt, mul_one, Nat.mod_mod]

end Rediscovery.V1.Ch2
