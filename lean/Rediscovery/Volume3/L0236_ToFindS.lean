import Mathlib
import Rediscovery.Volume3.L0001_QuadraticCharacter

/-!
# Volume 3, lines 294–363: "To find S"

Notebook: `diary/volume_3/advanced_mathematics.md` lines 294–363.

Formula (1) of lines 275–282 gives `q^((P−1)/2) R_P` through `S = a₁ + a₂ + … + a_{(q−1)/2}`, where `a_r` is
the remainder of `r a₁` on division by `q`. This passage reduces the parity of `S`:

* `S` for `q − a₁` is `q(q−1)/2 − S` for `a₁`, so it is enough to treat an even `a₁`;
* for even `a₁`, each `a_r` has the parity of the quotient `q_r` of `r a₁` by `q`, so `S` has the parity of
  `S₁ = q₁ + … + q_{(q−1)/2}`;
* the quotients `q_r`, `r ≤ (q−1)/2`, run from `0` to `a₁/2 − 1`;
* the value `n` is taken `f_n = Q + k_n` times, `Q` the quotient of `q` by `a₁` and `k_n` 0 or 1, whence
  `S₁ = Q a₁(a₁−2)/8 + k₁ + 2k₂ + …`, and as a power of `−1`, `S₁ = Q a₁(a₁−2)/8 + K` with `K` the number of
  odd `n ≤ a₁/2 − 1` with `k_n = 1`. The passage ends "To be contd." (it is taken up again at line 1705).

In modern terms this is the first step of **Eisenstein's proof** of the reciprocity law (1844): for even `a`,
the sum of the least residues of `a, 2a, …` has the parity of the sum of the quotients `⌊ra/q⌋`; and the
last bullet starts a second reduction, from the pair `(a₁, q)` to the pair `(ᑫR_{a₁}, a₁)`.

The first three bullets are formalized here.

| Notebook | Meaning | Lean |
|---|---|---|
| `a_r` | the remainder of `r a₁` on division by `q` | `(r * a₁) % q` |
| `q_r = ʳᵃ¹Q_q` | the quotient of `r a₁` by `q` | `(r * a₁) / q` |
| `S_{a₁}` | `a₁ + a₂ + … + a_{(q−1)/2}` | `Srem a₁ q` |
| `S₁` | `q₁ + … + q_{(q−1)/2}` | `Squot a₁ q` |
-/

namespace Rediscovery.V3.ToFindS

open Finset Rediscovery.V3.QuadChar
open Rediscovery.V2.QuadChar (IsMultipleSeries)

/-- `S` as a function of `a₁`: the sum of the remainders of `a₁, 2a₁, …, ((q−1)/2) a₁` on division by `q`. -/
def Srem (a₁ q : ℕ) : ℕ := ∑ r ∈ Icc 1 ((q - 1) / 2), (r * a₁) % q

/-- `S₁`: the sum of the quotients of `a₁, 2a₁, …, ((q−1)/2) a₁` by `q`. -/
def Squot (a₁ q : ℕ) : ℕ := ∑ r ∈ Icc 1 ((q - 1) / 2), (r * a₁) / q

/-- **Notebook line 306.** "We can see that a_r = ʳᵃ¹R_q, r < q": the numbers `a_r` of formula (1) are the
remainders of the multiples of `a₁`.

*Faithfulness: FAITHFUL, DETAIL ADDED ("we can see": `r a₁ P` and `a_r P` both leave remainder `r`).* -/
theorem a_eq_mul_mod {P q : ℕ} {a : ℕ → ℕ} (hP : P.Prime) (hq1 : 1 < q) (hq : q < P)
    (h : IsMultipleSeries P q a) {r : ℕ} (hr0 : 0 < r) (hr : r < q) : a r = (r * a 1) % q := by
  have hcop := coprime_q_P hP (by omega) hq
  have e1 := a_mul_mod hq h (m := 1) (by omega) hq1
  have e2 := a_mul_mod hq h hr0 hr
  have h1 : a r * P ≡ (r * a 1) * P [MOD q] := by
    rw [Nat.ModEq, e2, mul_assoc, Nat.mul_mod, e1, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hr]
  have h3 : a r ≡ r * a 1 [MOD q] := Nat.ModEq.cancel_right_of_coprime hcop h1
  rw [Nat.ModEq, Nat.mod_eq_of_lt (h.lt r hr0 hr)] at h3
  exact h3

/-- So the `S` of formula (1) is `Srem a₁ q`. -/
theorem S1_eq_Srem {P q : ℕ} {a : ℕ → ℕ} (hP : P.Prime) (hq1 : 1 < q) (hq : q < P)
    (h : IsMultipleSeries P q a) : S1 a ((q - 1) / 2) = Srem (a 1) q := by
  unfold S1 Srem
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := mem_Icc.mp hr
  exact a_eq_mul_mod hP hq1 hq h (by omega) (by omega)

/-- The remainder of `r (q − a₁)` is `q` minus the remainder of `r a₁`, when the latter is not `0`. -/
theorem compl_mod {a₁ q r : ℕ} (ha : a₁ < q) (hne : (r * a₁) % q ≠ 0) :
    (r * (q - a₁)) % q = q - (r * a₁) % q := by
  have hq0 : 0 < q := by omega
  have hlt := Nat.mod_lt (r * a₁) hq0
  have hdm := Nat.div_add_mod (r * a₁) q
  -- r (q − a₁) + r a₁ = r q
  have h1 : r * (q - a₁) + r * a₁ = r * q := by rw [← mul_add, Nat.sub_add_cancel ha.le]
  -- r a₁ < r q, so the quotient d of r a₁ by q is less than r
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [h0] at hne
      simp at hne
    · exact h0
  have hd : (r * a₁) / q < r := by
    rw [Nat.div_lt_iff_lt_mul hq0]
    exact Nat.mul_lt_mul_of_pos_left ha hr0
  -- r (q − a₁) = q (r − d − 1) + (q − x)
  have h2 : r * (q - a₁) = q * (r - (r * a₁) / q - 1) + (q - (r * a₁) % q) := by
    have h3 : q * (r - (r * a₁) / q - 1) + q + q * ((r * a₁) / q) = q * r := by
      have : r - (r * a₁) / q - 1 + 1 + (r * a₁) / q = r := by omega
      calc q * (r - (r * a₁) / q - 1) + q + q * ((r * a₁) / q)
          = q * (r - (r * a₁) / q - 1 + 1 + (r * a₁) / q) := by ring
        _ = q * r := by rw [this]
    have h4 : r * q = q * r := mul_comm r q
    omega
  rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- **Notebook lines 297–299.** "If we find S for a₁, we can find S for a_{q−1}, since
S_{a_{q−1}} = q((q−1)/2) − S_{a₁}" (`a_{q−1} = q − a₁`).

*Faithfulness: FAITHFUL, DETAIL ADDED (each term `a_r` becomes `q − a_r`).* -/
theorem Srem_compl {a₁ q : ℕ} (ha : a₁ < q) (hcop : Nat.Coprime a₁ q) :
    Srem (q - a₁) q + Srem a₁ q = q * ((q - 1) / 2) := by
  unfold Srem
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ r ∈ Icc 1 ((q - 1) / 2), (r * (q - a₁)) % q + (r * a₁) % q = q := by
    intro r hr
    have hr' := mem_Icc.mp hr
    have hne : (r * a₁) % q ≠ 0 := by
      intro h0
      have hdvd : q ∣ r * a₁ := Nat.dvd_of_mod_eq_zero h0
      have h2 : q ∣ r := (Nat.Coprime.symm hcop).dvd_of_dvd_mul_right hdvd
      have := Nat.le_of_dvd (by omega) h2
      omega
    rw [compl_mod ha hne]
    have := Nat.mod_lt (r * a₁) (by omega : 0 < q)
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel,
    mul_comm]

/-- **Notebook line 301 (and 294).** "As a power of (−1), however, R.H.S can be written as (q−1)/2 − S_{a₁}",
`q` being odd.

*Faithfulness: FAITHFUL.* -/
theorem Srem_compl_parity {a₁ q : ℕ} (hq : q % 2 = 1) (ha : a₁ < q) (hcop : Nat.Coprime a₁ q) :
    (Srem (q - a₁) q) % 2 = ((q - 1) / 2 + Srem a₁ q) % 2 := by
  have h := Srem_compl ha hcop
  have h2 : (q * ((q - 1) / 2)) % 2 = ((q - 1) / 2) % 2 := by
    rw [Nat.mul_mod, hq, one_mul, Nat.mod_mod]
  omega

/-- **Notebook line 306.** "Let q_r = ʳᵃ¹Q_q. ∴ If r < q, q_r < a₁."

*Faithfulness: FAITHFUL.* -/
theorem quot_lt {a₁ q r : ℕ} (hr : r < q) (ha : 0 < a₁) : (r * a₁) / q < a₁ := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  rw [mul_comm a₁ q]
  exact Nat.mul_lt_mul_of_pos_right hr ha

/-- **Notebook lines 323–325**. "Since in the q_r = 1 part, a_r differs consecutively by a₁ (even), hence when
q_r = 1, a_r is odd. Similarly when q_r = 3, a_r is odd and so on. ∴ when q_r is odd, a_r is odd and when q_r
is even, a_r is even. ∴ as a power of (−1), q_r equals a_r."

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook goes through the stretches `q_r = 0, 1, 2, …` one after
another; here it is the single equation `r a₁ = q q_r + a_r` with `a₁` even and `q` odd.* -/
theorem rem_parity {a₁ q r : ℕ} (hq : q % 2 = 1) (ha : a₁ % 2 = 0) :
    ((r * a₁) % q) % 2 = ((r * a₁) / q) % 2 := by
  have hdm := Nat.div_add_mod (r * a₁) q
  have h1 : (r * a₁) % 2 = 0 := by rw [Nat.mul_mod, ha, mul_zero, Nat.zero_mod]
  have h2 : (q * ((r * a₁) / q)) % 2 = ((r * a₁) / q) % 2 := by
    rw [Nat.mul_mod, hq, one_mul, Nat.mod_mod]
  omega

/-- **Notebook line 326.** "Hence, (−1)^S = (−1)^{q₁ + q₂ + … + q_{(q−1)/2}} = (−1)^{S₁}", for even `a₁`.

Classical: the first step of Eisenstein's proof of the law of quadratic reciprocity (1844).

*Faithfulness: FAITHFUL.* -/
theorem Srem_parity {a₁ q : ℕ} (hq : q % 2 = 1) (ha : a₁ % 2 = 0) :
    Srem a₁ q % 2 = Squot a₁ q % 2 := by
  unfold Srem Squot
  rw [Finset.sum_nat_mod, Finset.sum_nat_mod _ 2 (fun r => (r * a₁) / q)]
  congr 1
  exact Finset.sum_congr rfl fun r _ => rem_parity hq ha

/-- **Notebook lines 328–335.** "Now, q_{(q−1)/2} = [a₁(q−1)/2] Q_q = [(a₁/2) q − a₁/2] Q_q = a₁/2 − 1
(∵ q(a₁/2 − 1) < a₁(q−1)/2 < q(a₁/2)) and q_{(q+1)/2} = [a₁(q+1)/2] Q_q = a₁/2. ∴ q_r = a₁/2 − 1 ends at
(q−1)/2 when a₁ is even." With `a₁ = 2b` and `q = 2k + 1`.

*Faithfulness: FAITHFUL.* -/
theorem quot_at_half {b k : ℕ} (hb0 : 0 < b) (hb : 2 * b < 2 * k + 1) :
    (k * (2 * b)) / (2 * k + 1) = b - 1 ∧ ((k + 1) * (2 * b)) / (2 * k + 1) = b := by
  constructor
  · -- q (b − 1) ≤ 2 k b < q b
    apply Nat.div_eq_of_lt_le
    · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      nlinarith
    · rw [Nat.sub_add_cancel hb0]
      nlinarith
  · apply Nat.div_eq_of_lt_le
    · nlinarith
    · nlinarith

end Rediscovery.V3.ToFindS
