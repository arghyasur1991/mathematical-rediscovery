import Mathlib

/-!
# Volume 3, lines 1640–1913: "Chapter 1 Contd.", the remainder of `q^((P−1)/2)` on division by a prime `P`

Notebook: `diary/volume_3/advanced_mathematics.md` lines 1640–1913.

## What Chapter 1 is about, and what this part adds

`q^((P−1)/2)` leaves remainder `1` or `P − 1` on division by an odd prime `P` (Euler's criterion); which of
the two is the Legendre symbol `(q/P)`. The opening of the volume (lines 23–282, another file) reaches

  `q^((P−1)/2) R_P = (−1)^{(q−1)(2P+q−1)/8 + S}`,   `S = a₁ + a₂ + … + a_{(q−1)/2}`   … (1)

where `a_m < q` is the number with `q = F(a_m P − m)`: the remainders of `a₁, 2a₁, 3a₁, …` on division by
`q`, with `a₁ P` leaving remainder 1. In modern terms (1) is the law of quadratic reciprocity combined with
Gauss's lemma. This part of the chapter does four things:

1. **Goldbach pairs**: for primes `P₁ + P₂ = 2q`, `r₂/r₁ = (−1)^((q−1)/2)` for odd `q` (i), `= (−1)^(q/2)` for
   even `q` (ii). Both are correct.
2. **"Generalization"** (1462–1484): the same for `P₁ − P₂ = mq`.
3. **"To find S"**, continued from lines 294–363 (1486–1600): `q S₁ + S₂ = a₁ (q²−1)/8` for the sum `S₁` of
   the quotients and `S₂` of the remainders; `8 r S₂ ≡ −1 (mod q)`; and a reduction of the quotient sum for
   the pair `(a₁, q)` to one for the pair `(r, a₁)`, `r = ^qR_{a₁}`, by frequency distributions.
4. **"A very important theorem"** (1603–1644): the sum of the `r_m` (remainders of `mP`) and the sum of the
   `a_m` have the same parity. Its proof contains the central step of **Gauss's lemma** (the numbers
   `b_m = a_m` or `q − a_m` are `1, …, (q−1)/2` in some order). With it (1) becomes

  `q^((P−1)/2) R_P = (−1)^{(q−1)(P+q)/4 + S₁}`,   `S₁ = ᴾQ_q + ²ᴾQ_q + … + ^{P(q−1)/2}Q_q`   … (4)

   which is the **law of quadratic reciprocity in Eisenstein's form**: `(−1)^{S₁}` is `(P/q)` by
   Eisenstein's lemma (1844), and `(q−1)(P+q)/4` has the parity of `(q−1)(P−1)/4`. On the way the notebook
   proves `⟨t⟩ = ⟨S₁⟩` (the number `t` of Gauss's lemma has the parity of Eisenstein's sum), which is how
   Eisenstein's lemma is derived from Gauss's. The notebook does not, in these lines, identify `(−1)^t` or
   `(−1)^{S₁}` with `P^((q−1)/2) R_q`; so it has reciprocity in the form (4) without saying so.

## How formula (1) is treated here

Formula (1) is derived in lines 23–282, which is formalized from the notebook's own derivation in
`Volume3/L0001_QuadraticCharacter.lean` (namespace `Rediscovery.V3.QuadChar`). This file stands alone:

* every result that the notebook derives *from* (1) is proved here **from (1) as a hypothesis**, following
  the notebook (`…_of_formula_1`);
* (4) is also proved outright from the library (`formula_4`: quadratic reciprocity and Eisenstein's lemma),
  and (1) then follows by the notebook's own chain read backwards (`formula_1`), for odd primes `q`. This
  shows the hypothesis is true; it is not the notebook's derivation of (1).

The notebook says (line 284) that (1) "is true also when q is odd but composite", and uses that in the
Goldbach passage ("Let q be any no."). For composite `q` the results are proved here through the Jacobi
symbol of the library (`goldbach_odd_general`, `goldbach_even`, `generalization_even`).

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `ᵃR_b`, `ᵃQ_b` | remainder and quotient of `a` on division by `b` | `a % b`, `a / b` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `⟨E⟩` | `E` up to even numbers ("power of (−1)", line 451) | `⟨E₁⟩ = ⟨E₂⟩` is `E₁ % 2 = E₂ % 2` |
| `Δ(E)` with `q` in the triangle | `E` up to multiples of `q`, fractions allowed | equations in `ZMod q` |
| `q^((P−1)/2) R_P`, `r₁`, `r₂` | the remainder, taken as `+1` or `−1` | `rSign q P` (`rSign_spec`) |
| `a_m` | remainder of `m a₁` on division by `q` | `(a * m) % q` |
| `r_m` | remainder of `m P` on division by `q` | `(P * m) % q` |
| `S`, `S₂` (sum of the `a_m`, `m ≤ (q−1)/2`) | | `S a q` |
| `S₁` (sum of the quotients) | | `SQ a q` |
| `(q²−1)/8 = 1 + 2 + … + (q−1)/2` | | `T q` (`T_eq`) |
| `t` (how many `a_m` exceed `(q−1)/2`) | the number of Gauss's lemma | `tcount a q` |
| `(q−1)(2P+q−1)/8` | | `E q P` |
-/

namespace Rediscovery.V3.QuadCharContd

open Finset

/-! ## Definitions -/

/-- **Notebook lines 296, 1731.** "S = a₁ + a₂ + … + a_{(q−1)/2}": the sum of the remainders of
`a, 2a, …, ((q−1)/2)a` on division by `q`. -/
def S (a q : ℕ) : ℕ := ∑ i ∈ Icc 1 ((q - 1) / 2), (a * i) % q

/-- **Notebook lines 1706–1710, 1891.** "q_r = ^{ra₁}Q_q … S₁": the sum of the quotients of
`a, 2a, …, ((q−1)/2)a` on division by `q`. -/
def SQ (a q : ℕ) : ℕ := ∑ i ∈ Icc 1 ((q - 1) / 2), (a * i) / q

/-- `1 + 2 + … + (q−1)/2`, which the notebook writes `(q²−1)/8`. -/
def T (q : ℕ) : ℕ := ∑ i ∈ Icc 1 ((q - 1) / 2), i

theorem two_mul_sum_Icc (k : ℕ) : 2 * ∑ i ∈ Icc 1 k, i = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

theorem two_mul_T {q k : ℕ} (hk : q = 2 * k + 1) : 2 * T q = k * (k + 1) := by
  unfold T
  rw [hk, show (2 * k + 1 - 1) / 2 = k by omega]
  exact two_mul_sum_Icc k

/-- **Notebook lines 1715, 1864.** "1 + 2 + … + (q−1)/2 = (q²−1)/8", for odd `q`. -/
theorem T_eq {q : ℕ} (hq : q % 2 = 1) : T q = (q ^ 2 - 1) / 8 := by
  obtain ⟨k, hk⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
  have h2 := two_mul_T hk
  symm
  apply Nat.div_eq_of_eq_mul_left (by norm_num)
  have e : q ^ 2 = 4 * (k * (k + 1)) + 1 := by rw [hk]; ring
  rw [e, ← h2]
  omega

/-- Powers of `−1` with exponents of the same parity are equal: the notebook's `⟨E₁⟩ = ⟨E₂⟩`. -/
theorem neg_one_pow_congr {R : Type*} [Ring R] {m n : ℕ} (h : m % 2 = n % 2) :
    (-1 : R) ^ m = (-1) ^ n := by
  rw [neg_one_pow_eq_pow_mod_two m, neg_one_pow_eq_pow_mod_two n, h]

/-! ## "Alternate proof" (page 39; lines 1705–1739) -/

/-- **Notebook lines 1711–1715 (page 39 left).** "Now, q·q₁ + a₁ = a₁, q·q₂ + a₂ = 2a₁, …,
q·q_{(q−1)/2} + a_{(q−1)/2} = ((q−1)/2)a₁ ∴ qS₁ + S₂ = ((q²−1)/8) a₁".

*Faithfulness: FAITHFUL. Division with remainder, added up.* -/
theorem sum_quot_rem (a q : ℕ) : q * SQ a q + S a q = a * T q := by
  unfold SQ S T
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Nat.div_add_mod (a * i) q

/-- **Notebook lines 1706–1718 (page 39 left), "Alternate proof 1".** "To prove that if q_r = ^{ra₁}Q_q
and a_r = ^{ra₁}R_q then ⟨Σ₁^{(q−1)/2}(q_r)⟩ = ⟨Σ₁^{(q−1)/2}(a_r)⟩ + ⟨((q²−1)/8)a₁⟩ … ∴ ⟨qS₁⟩ =
⟨S₂ + ((q²−1)/8)a₁⟩ ⇒ ⟨S₁⟩ = ⟨S₂ + ((q²−1)/8)a₁⟩ (as q is odd)".

*Faithfulness: FAITHFUL.* -/
theorem alt_1 {a q : ℕ} (hq : q % 2 = 1) : SQ a q % 2 = (S a q + a * T q) % 2 := by
  have h := sum_quot_rem a q
  obtain ⟨k, rfl⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
  have e : (2 * k + 1) * SQ a (2 * k + 1) = 2 * (k * SQ a (2 * k + 1)) + SQ a (2 * k + 1) := by ring
  omega

/-- **Notebook lines 1723–1725 (page 39 right).** "If a₁ is even, a₁(q²−1)/8 is even. ∴ ⟨S₁⟩ = ⟨S₂⟩.
This was exactly as obtained earlier." (Earlier: lines 323–326, by another argument.)

*Faithfulness: FAITHFUL.* -/
theorem alt_1_even {a q : ℕ} (hq : q % 2 = 1) (ha : a % 2 = 0) : SQ a q % 2 = S a q % 2 := by
  have h := alt_1 (a := a) hq
  obtain ⟨j, rfl⟩ : ∃ j, a = 2 * j := ⟨a / 2, by omega⟩
  have e : 2 * j * T q = 2 * (j * T q) := by ring
  omega

/-- **Notebook lines 1731–1735 (page 39 right).** "S₂ = a₁ + a₂ + … + a_{(q−1)/2} ∴ Δ(S₂) =
Δ((1/r)(a₁r + a₂r + … + a_{(q−1)/2}r)) = Δ((1/r)(1 + 2 + … + (q−1)/2)) (∵ Δ(a_m r) = Δ(m))", where
`q = F(a_m r − m)`: modulo `q`, `r` times the sum of the `a_m` is `1 + 2 + … + (q−1)/2`.

*Faithfulness: FAITHFUL (term by term, `r a_m` is `m` modulo `q`).* -/
theorem r_mul_S {a r q : ℕ} (har : (a * r) % q = 1) :
    ((r * S a q : ℕ) : ZMod q) = (T q : ZMod q) := by
  have hq1 : 1 % q = 1 := by
    rcases q with _ | _ | q
    · rfl
    · simp [Nat.mod_one] at har
    · exact Nat.mod_eq_of_lt (by omega)
  have h1 : ((a * r : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rw [har, hq1])
  unfold S T
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast at h1
  rw [ZMod.natCast_mod]
  push_cast
  rw [← mul_assoc, mul_comm (r : ZMod q) a, h1, one_mul]

/-- **Notebook lines 1726–1735 (page 39 right), statement 2.** "^{S₂}R_q = (1/r)((q²−1)/8), i.e.
Δ(S₂) = Δ((1/r)((q²−1)/8)) = Δ(−1/(8r)) where q = F(a_m r − m)". Without fractions: `8 r S₂ + 1` is a
multiple of `q`.

*Faithfulness: FAITHFUL. The notebook's two steps: `r S₂ ≡ (q²−1)/8`, and `8·(q²−1)/8 = q² − 1 ≡ −1`.* -/
theorem alt_2 {a r q : ℕ} (hq : q % 2 = 1) (har : (a * r) % q = 1) : q ∣ 8 * (r * S a q) + 1 := by
  have h1 := r_mul_S har
  obtain ⟨k, hk⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
  have h2 : 8 * T q + 1 = q * q := by
    have := two_mul_T hk
    have e : q * q = 4 * (k * (k + 1)) + 1 := by rw [hk]; ring
    omega
  rw [← ZMod.natCast_eq_zero_iff]
  have h3 : ((8 * (r * S a q) + 1 : ℕ) : ZMod q) = ((8 * T q + 1 : ℕ) : ZMod q) := by
    push_cast at h1 ⊢
    rw [h1]
  rw [h3, h2]
  push_cast
  simp

/-- **Notebook lines 1738–1739 (page 39 right), "Alter".** "We've qS₁ + S₂ = a₁((q²−1)/8) ∴ Δ(qS₁ + S₂)
= Δ(a₁((q²−1)/8)) or, Δ(S₂) = Δ((1/r)((q²−1)/8)) (∵ Δ(a₁) = Δ(1/r))": modulo `q`, `S₂` is
`a₁ (q²−1)/8`.

*Faithfulness: FAITHFUL.* -/
theorem alt_2' (a q : ℕ) : (S a q : ZMod q) = (a : ZMod q) * (T q : ZMod q) := by
  have h := sum_quot_rem a q
  have h' : ((q * SQ a q + S a q : ℕ) : ZMod q) = ((a * T q : ℕ) : ZMod q) := by rw [h]
  push_cast at h'
  rw [ZMod.natCast_self, zero_mul, zero_add] at h'
  exact h'

/-! ## The "Note" of page 40 left (lines 1748–1765)

The setting is that of lines 294–363: `a₁` even, `q` odd, `q_r = ^{ra₁}Q_q`, and `f_m` the number of
`r ≤ (q−1)/2` with `q_r = m`. Each `f_m` is `^qQ_{a₁}` or `^qQ_{a₁} + 1`; the Note says when it is the larger
value. -/

theorem wrap_mod {x r a : ℕ} (h1 : a ≤ x + r) (h2 : x + r < 2 * a) : (x + r) % a = x + r - a := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

theorem add_eq_of_mod {u v q : ℕ} (hu : u < q) (hv : v < q) (hv0 : 0 < v) (h : (u + v) % q = 0) :
    u + v = q :=
  Nat.eq_of_dvd_of_lt_two_mul (by omega) (Nat.dvd_of_mod_eq_zero h) (by omega)

/-- **Notebook lines 1748 and 1868.** "^{q(a₁−1)}R_{a₁} = ^{−q}R_{a₁} = a₁ − ^qR_{a₁}", and "q − a_m =
a_{q−m}": the remainder of `c (q − x)` is `q` less the remainder of `c x`, when the latter is not 0.

*Faithfulness: FAITHFUL, DETAIL ADDED (the notebook writes the remainder of a negative number; here the
two remainders are shown to add up to the divisor).* -/
theorem mul_sub_mod {c x q : ℕ} (hx : x ≤ q) (h0 : 0 < (c * x) % q) :
    (c * (q - x)) % q = q - (c * x) % q := by
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; simp at hx; subst hx; simp at h0
    · exact h
  have h1 : ((c * (q - x)) % q + (c * x) % q) % q = 0 := by
    rw [← Nat.add_mod, ← mul_add, Nat.sub_add_cancel hx, Nat.mul_mod_left]
  have h2 := add_eq_of_mod (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) h0 h1
  omega

/-- **Notebook line 1748 (page 40 left).** "Proof: ^{q(a₁−1)}R_{a₁} = ^{−q}R_{a₁} = a₁ − ^qR_{a₁}".

*Faithfulness: FAITHFUL.* -/
theorem note_pred {q a₁ : ℕ} (ha : 0 < a₁) (hr : 0 < q % a₁) : (q * (a₁ - 1)) % a₁ = a₁ - q % a₁ := by
  have h := mul_sub_mod (c := q) (x := 1) (q := a₁) ha (by rwa [mul_one])
  rwa [mul_one] at h

/-- **Notebook lines 1748–1755 (page 40 left), equation (1) of the Note.** "^{qm}R_{a₁} > ^{q(a₁−1)}R_{a₁}
has the similar meaning as ^{qm}R_{a₁} + ^qR_{a₁} = a₁ + ^{q(m+1)}R_{a₁}. Proof: … ∴ ^{qm}R_{a₁} > a₁ −
^qR_{a₁} ⇒ ^{qm}R_{a₁} + ^qR_{a₁} > a₁. Now Δ(^{qm}R_{a₁} + ^qR_{a₁}) = Δ(^{q(m+1)}R_{a₁}) ⇒ a₁ = F(^{qm}R_{a₁}
+ ^qR_{a₁} − ^{q(m+1)}R_{a₁}). Since a₁ < ^{qm}R_{a₁} + ^qR_{a₁} < 2a₁ ∴ … = a₁ … (1)".

*Faithfulness: FAITHFUL.* -/
theorem note_1 {q a₁ m : ℕ} (ha : 0 < a₁) (h : a₁ - q % a₁ < (q * m) % a₁) :
    (q * m) % a₁ + q % a₁ = a₁ + (q * (m + 1)) % a₁ := by
  have hx := Nat.mod_lt (q * m) ha
  have hr := Nat.mod_lt q ha
  have e : (q * (m + 1)) % a₁ = ((q * m) % a₁ + q % a₁) % a₁ := by
    rw [mul_add, mul_one, Nat.add_mod]
  have e2 := wrap_mod (x := (q * m) % a₁) (r := q % a₁) (a := a₁) (by omega) (by omega)
  omega

/-- **Notebook lines 1756–1757 (page 40 left), equation (2) of the Note.** "Also, ^{qm}R_{a₁} −
^{q(m+1)}R_{a₁} = a₁ − ^qR_{a₁} > 0 ∴ ^{qm}R_{a₁} > ^{q(m+1)}R_{a₁} … (2)".

*Faithfulness: FAITHFUL.* -/
theorem note_2 {q a₁ m : ℕ} (ha : 0 < a₁) (h : a₁ - q % a₁ < (q * m) % a₁) :
    (q * (m + 1)) % a₁ < (q * m) % a₁ := by
  have h1 := note_1 ha h
  have hr := Nat.mod_lt q ha
  omega

/-- **Notebook lines 1749–1765 (page 40 left).** "Now let ^qR_{a₁} = r. ^{rm}R_{a₁} = ^{r(m+1)}R_{a₁} + a₁ − r
⇒ ^{rm}R_{a₁} + r > ^{r(m+1)}R_{a₁} ⇒ ^{rm}R_{a₁} − rm > ^{r(m+1)}R_{a₁} − r(m+1) ⇒ −a₁·^{rm}Q_{a₁} >
−a₁·^{r(m+1)}Q_{a₁} ⇒ ^{r(m+1)}Q_{a₁} > ^{rm}Q_{a₁}, = ^{rm}Q_{a₁} + 1": under the condition of the Note, the
quotient of `r m` by `a₁` goes up by one at the next multiple.

*Faithfulness: FAITHFUL, DETAIL ADDED (that the increase is exactly 1 is stated without reason on the
page; it holds because `r < a₁`).* -/
theorem note_3 {q a₁ m : ℕ} (ha : 0 < a₁) (h : a₁ - q % a₁ < (q * m) % a₁) :
    (q % a₁ * (m + 1)) / a₁ = (q % a₁ * m) / a₁ + 1 := by
  have hx := Nat.mod_lt (q * m) ha
  have hr := Nat.mod_lt q ha
  have hmod : (q % a₁ * m) % a₁ = (q * m) % a₁ := Nat.mod_mul_mod _ _ _
  have hdm := Nat.div_add_mod (q % a₁ * m) a₁
  rw [hmod] at hdm
  apply Nat.div_eq_of_lt_le
  · have e : (q % a₁ * m / a₁ + 1) * a₁ = a₁ * (q % a₁ * m / a₁) + a₁ := by ring
    have e2 : q % a₁ * (m + 1) = q % a₁ * m + q % a₁ := by ring
    omega
  · have e : (q % a₁ * m / a₁ + 1 + 1) * a₁ = a₁ * (q % a₁ * m / a₁) + 2 * a₁ := by ring
    have e2 : q % a₁ * (m + 1) = q % a₁ * m + q % a₁ := by ring
    omega

/-- **Notebook lines 1770–1771 (page 40 right): the Note used in the other direction.** "∴ When f_m =
^qQ_{a₁} + 1 [is] when ^{r(m+1)}Q_{a₁} = ^{rm}Q_{a₁} + 1". The page proves one direction (`note_3`); "has
the similar meaning" claims both. The converse holds when `a₁` does not divide `q (m + 1)`, which is so in
the notebook's range (`q` and `a₁` coprime, `m + 1 < a₁`).

*Faithfulness: STATEMENT ONLY (the converse is not argued on the page).* -/
theorem note_converse {q a₁ m : ℕ} (ha : 0 < a₁) (hnd : ¬ a₁ ∣ q * (m + 1))
    (h : (q % a₁ * (m + 1)) / a₁ = (q % a₁ * m) / a₁ + 1) : a₁ - q % a₁ < (q * m) % a₁ := by
  have hx := Nat.mod_lt (q * m) ha
  have hr := Nat.mod_lt q ha
  have hmod : (q % a₁ * m) % a₁ = (q * m) % a₁ := Nat.mod_mul_mod _ _ _
  have hdm := Nat.div_add_mod (q % a₁ * m) a₁
  rw [hmod] at hdm
  have e2 : q % a₁ * (m + 1) = q % a₁ * m + q % a₁ := by ring
  -- the quotient went up, so the remainders add up to at least a₁
  have h1 : a₁ ≤ (q * m) % a₁ + q % a₁ := by
    by_contra hlt
    have : (q % a₁ * (m + 1)) / a₁ = (q % a₁ * m) / a₁ := by
      apply Nat.div_eq_of_lt_le
      · have e : q % a₁ * m / a₁ * a₁ = a₁ * (q % a₁ * m / a₁) := by ring
        omega
      · have e : (q % a₁ * m / a₁ + 1) * a₁ = a₁ * (q % a₁ * m / a₁) + a₁ := by ring
        omega
    omega
  -- and not exactly a₁, because a₁ does not divide q (m + 1)
  have h2 : (q * m) % a₁ + q % a₁ ≠ a₁ := by
    intro heq
    apply hnd
    apply Nat.dvd_of_mod_eq_zero
    rw [mul_add, mul_one, Nat.add_mod, heq, Nat.mod_self]
  omega

/-! ## The frequency distributions: equations (3) and (4) of pages 40–41 (lines 1770–1829) -/

/-- **Notebook lines 1784–1829 (pages 40 right, 41), equations (3) and (4), CORRECTED.** "S₁ =
Q a₁(a₁−2)/8 + K where K = Σ t, such that f_t = Q+1 … K = Σ_{i=0}^{(r−3)/2}(Σ₀^i g_i) … (3) … We denote
½(a₁ − g_{(r−1)/2}) = m (a known quantity) ∴ K = m(r−1)/2 − Σ_{n=1}^{m}(^{rn}Q_{a₁}) … (4) where r =
^qR_{a₁}".

Here `a₁` is even, `q` odd, `Q = ^qQ_{a₁}`, `r = ^qR_{a₁}`, `S₁` the sum of the quotients `^{na₁}Q_q` for
`n ≤ (q−1)/2`, and `g_i` the number of `n` with `^{rn}Q_{a₁} = i`. The result reduces the quotient sum for
the pair `(a₁, q)` to the quotient sum for the smaller pair `(r, a₁)`: one step of a Euclidean algorithm
for these sums (it is equivalent to the lattice-point identity `Σ⌊na/q⌋ + Σ⌊nq/a⌋ = …` of Eisenstein's proof
of reciprocity).

**Correction.** The page takes `m = ½(a₁ − g_{(r−1)/2})` with `g_{(r−1)/2}` even, from
"g₀ + g₁ + … + g_{(r−3)/2} + ½g_{(r−1)/2} = a₁/2". The `g_i` count `n = 1, …, a₁ − 1`, so the total is
`a₁ − 1`, the middle frequency is odd, and `m = ½(a₁ − 1 − g_{(r−1)/2})`: the number of `n` with
`^{rn}Q_{a₁} ≤ (r−3)/2` (for `a₁ = 4`, `r = 3`: `g₁ = 1`, `m = 1`; the page's formula gives `3/2`). With
that `m`, or with `m = a₁/2` as stated here (the extra terms are all `(r−1)/2` and cancel), equation (4) is
right; checked by computer for all odd `q < 80`.

*Faithfulness: CORRECTED (the value of `m`). The proof is NOT the notebook's: it uses the library's
lattice-point count (`ZMod.sum_mul_div_add_sum_mul_div_eq_mul`, from Eisenstein's proof), which needs `q`
prime. The notebook's own route (count the `n` by the value of the quotient, then sum by parts through the
`g_i`) is not formalized.* -/
theorem S1_reduction {q a₁ : ℕ} [hq : Fact q.Prime] (hq2 : q % 2 = 1) (ha0 : 0 < a₁) (haq : a₁ < q)
    (ha2 : a₁ % 2 = 0) :
    SQ a₁ q + ∑ n ∈ Icc 1 (a₁ / 2), (q % a₁ * n) / a₁
      = q / a₁ * (a₁ * (a₁ - 2) / 8) + a₁ / 2 * ((q % a₁ - 1) / 2) := by
  have hne : (a₁ : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd ha0 h) (by omega)
  have hlib := ZMod.sum_mul_div_add_sum_mul_div_eq_mul q a₁ hne
  obtain ⟨M, hM⟩ : ∃ M, a₁ = 2 * M := ⟨a₁ / 2, by omega⟩
  have hdm := Nat.div_add_mod q a₁
  set Q := q / a₁ with hQ
  set r := q % a₁ with hr
  have hrodd : r % 2 = 1 := by
    have e : a₁ * Q = 2 * (M * Q) := by rw [hM]; ring
    omega
  -- the two sums of the library, in our notation
  have e1 : ∑ x ∈ Ico 1 (q / 2).succ, x * a₁ / q = SQ a₁ q := by
    unfold SQ
    rw [show (q - 1) / 2 = q / 2 by omega]
    refine Finset.sum_congr (by ext x; simp) fun x _ => by rw [mul_comm]
  have e2 : ∑ x ∈ Ico 1 (a₁ / 2).succ, x * q / a₁
      = Q * ∑ x ∈ Icc 1 (a₁ / 2), x + ∑ n ∈ Icc 1 (a₁ / 2), (r * n) / a₁ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr (by ext x; simp) fun x _ => ?_
    have : x * q = r * x + a₁ * (Q * x) := by rw [← hdm]; ring
    rw [this, Nat.add_mul_div_left _ _ ha0]
    ring
  rw [e1, e2] at hlib
  have hM2 : a₁ / 2 = M := by omega
  have hsum := two_mul_sum_Icc M
  rw [hM2] at hlib ⊢
  -- arithmetic
  have h8 : a₁ * (a₁ - 2) / 8 * 2 = M * (M - 1) := by
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · subst h0; simp [hM]
    · obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
      rw [hM, show 2 * (N + 1) - 2 = 2 * N by omega, show N + 1 - 1 = N by omega]
      obtain ⟨c, hc⟩ : ∃ c, N * (N + 1) = 2 * c := by
        rcases Nat.even_mul_succ_self N with ⟨c, hc⟩
        exact ⟨c, by omega⟩
      have : 2 * (N + 1) * (2 * N) = 8 * c := by nlinarith
      rw [this, Nat.mul_div_cancel_left _ (by norm_num), mul_comm (N + 1) N, hc]
      ring
  have hq2' : q / 2 = M * Q + (r - 1) / 2 := by
    have e : a₁ * Q = 2 * (M * Q) := by rw [hM]; ring
    omega
  rw [hq2'] at hlib
  -- 2 × both sides
  have key : 2 * (SQ a₁ q + ∑ n ∈ Icc 1 M, r * n / a₁)
      = 2 * (Q * (a₁ * (a₁ - 2) / 8) + M * ((r - 1) / 2)) := by
    have e3 : 2 * (Q * (a₁ * (a₁ - 2) / 8)) = Q * (M * (M - 1)) := by rw [← h8]; ring
    have e4 : 2 * (Q * ∑ x ∈ Icc 1 M, x) = Q * (M * (M + 1)) := by rw [← hsum]; ring
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · subst h0; simp at hlib ⊢; omega
    · obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
      rw [show N + 1 - 1 = N by omega] at e3
      nlinarith
  omega

/-! ## "A very important theorem" (pages 41 right, 42; lines 1831–1878)

Both pages read. A footnote in the top margin of page 42 gives the reason for the parity step:
"⟨a_m⟩ = ⟨q − b_m⟩, if a_m > (q−1)/2, = ⟨q + b_m⟩. Now, Total no. of such a_m is t." -/

/-- **Notebook lines 1846–1851.** "We've r_n = ^{nr₁}R_q and a_n = ^{na₁}R_q. q = F(n a₁ − a_n) ⇒
F(n r₁ a₁ − a_n r₁) ⇒ F(a_n r₁ − n) (∵ a₁ r₁ … = 1) ∴ r_{a_n} = n. Thus if r_m = k, then a_k = m": the two
series undo each other.

*Faithfulness: FAITHFUL.* -/
theorem inv_series {a r q n : ℕ} (har : (a * r) % q = 1) (hn : n < q) :
    (r * ((a * n) % q)) % q = n := by
  have h1 : (r * ((a * n) % q)) % q = (a * r * n) % q := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    congr 1
    ring
  rw [h1, Nat.mul_mod, har, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hn]

/-- No `a_m` is 0 (for `0 < m < q`). Taken for granted in the notebook. -/
theorem a_pos {a r q m : ℕ} (har : (a * r) % q = 1) (hm0 : 0 < m) (hm : m < q) : 0 < (a * m) % q := by
  by_contra h0
  have h1 := inv_series har hm
  rw [show (a * m) % q = 0 by omega, mul_zero, Nat.zero_mod] at h1
  omega

/-- **Notebook lines 1853–1855.** "let's denote b_m by a no. such that b_m = a_m if a_m ≤ (q−1)/2,
= q − a_m, if a_m > (q−1)/2". -/
def bval (a q m : ℕ) : ℕ := if (a * m) % q ≤ (q - 1) / 2 then (a * m) % q else q - (a * m) % q

/-- **Notebook line 1852.** "Among them say t nos. (a_m)'s are > (q−1)/2": the number `t`. It is the
number that appears in Gauss's lemma. -/
def tcount (a q : ℕ) : ℕ := #{m ∈ Icc 1 ((q - 1) / 2) | (q - 1) / 2 < (a * m) % q}

/-- **Notebook line 1858.** "Since b_m ≤ (q−1)/2 always." -/
theorem bval_mem {a r q : ℕ} (hq : q % 2 = 1) (har : (a * r) % q = 1) {m : ℕ}
    (hm : m ∈ Icc 1 ((q - 1) / 2)) : bval a q m ∈ Icc 1 ((q - 1) / 2) := by
  rw [mem_Icc] at hm ⊢
  have hpos := a_pos har (m := m) (by omega) (by omega)
  have hlt := Nat.mod_lt (a * m) (show 0 < q by omega)
  unfold bval
  split_ifs with h <;> omega

/-- **Notebook lines 1866–1871.** "Now, b_m = a_m, if a_m ≤ (q−1)/2, = a_{q−m}, if a_m > (q−1)/2
(∵ q − a_m = a_{q−m}) ∴ r_{b_m} = r_{a_m} = m, if a_m ≤ (q−1)/2, = r_{a_{q−m}} = q − m, if a_m > (q−1)/2
where 1 ≤ m ≤ (q−1)/2".

*Faithfulness: FAITHFUL.* -/
theorem r_bval {a r q : ℕ} (hq : q % 2 = 1) (har : (a * r) % q = 1) {m : ℕ}
    (hm : m ∈ Icc 1 ((q - 1) / 2)) :
    (r * bval a q m) % q = if (a * m) % q ≤ (q - 1) / 2 then m else q - m := by
  rw [mem_Icc] at hm
  have hinv := inv_series har (n := m) (by omega)
  have hlt := Nat.mod_lt (a * m) (show 0 < q by omega)
  unfold bval
  split_ifs with h
  · exact hinv
  · rw [mul_sub_mod hlt.le (by rw [hinv]; omega), hinv]

/-- No two of the `b_m` are equal. The notebook does not say this ("Now obviously …"); it is what makes
the next statement true. It follows from the notebook's own `r_{b_m} = m` or `q − m`. -/
theorem bval_injOn {a r q : ℕ} (hq : q % 2 = 1) (har : (a * r) % q = 1) :
    Set.InjOn (bval a q) (Icc 1 ((q - 1) / 2) : Finset ℕ) := by
  intro m hm n hn hmn
  have h1 := r_bval hq har hm
  have h2 := r_bval hq har hn
  rw [hmn, h2] at h1
  rw [Finset.mem_coe, mem_Icc] at hm hn
  split_ifs at h1 <;> omega

/-- **Notebook lines 1857–1864.** "Now obviously b₁, b₂, …, b_{(q−1)/2} consists all the nos. from 1 to
(q−1)/2 … ∴ b₁ + b₂ + … + b_{(q−1)/2} = 1 + 2 + … + (q−1)/2": the `b_m` are the numbers `1, …, (q−1)/2`
in some order, so any sum over them is the sum over `1, …, (q−1)/2`. This is the central step of the
classical proof of **Gauss's lemma** (Gauss, 1808).

*Faithfulness: GAP FILLED. The notebook gives as the reason only "Since b_m ≤ (q−1)/2 always"; that the
`b_m` are different from one another is not mentioned. It is filled from the notebook's own relation
`r_{b_m} = m` or `q − m` (`bval_injOn`).* -/
theorem sum_bval {a r q : ℕ} (hq : q % 2 = 1) (har : (a * r) % q = 1) (f : ℕ → ℕ) :
    ∑ m ∈ Icc 1 ((q - 1) / 2), f (bval a q m) = ∑ k ∈ Icc 1 ((q - 1) / 2), f k := by
  have hinj := bval_injOn hq har
  have himg : (Icc 1 ((q - 1) / 2)).image (bval a q) = Icc 1 ((q - 1) / 2) := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.image_subset_iff.mpr fun m hm => bval_mem hq har hm
    · rw [Finset.card_image_of_injOn hinj]
  conv_rhs => rw [← himg]
  rw [Finset.sum_image hinj]

/-- If each `f m` is either `g m`, or `q − g m` (in the cases counted by `p`), then `Σ f` and
`q·(number of such cases) + Σ g` have the same parity. Used twice below; in the notebook it is the passage
from `S₂` to `⟨q t + (b₁ + … )⟩`. -/
theorem sum_flip_parity (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (f g : ℕ → ℕ) (q : ℕ)
    (h : ∀ m ∈ s, (¬ p m → f m = g m) ∧ (p m → f m + g m = q)) :
    (∑ m ∈ s, f m) % 2 = (q * #(s.filter p) + ∑ m ∈ s, g m) % 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have ih' : (∑ m ∈ s, f m) % 2 = (q * #(s.filter p) + ∑ m ∈ s, g m) % 2 :=
      ih fun m hm => h m (Finset.mem_insert_of_mem hm)
    obtain ⟨h1, h2⟩ := h x (Finset.mem_insert_self x s)
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.filter_insert]
    by_cases hp : p x
    · have hx' : x ∉ s.filter p := fun hmem => hx (Finset.mem_filter.mp hmem).1
      simp only [hp, ite_true]
      rw [Finset.card_insert_of_notMem hx', mul_add, mul_one]
      have := h2 hp
      omega
    · simp only [hp, ite_false]
      have := h1 hp
      omega

/-- **Notebook lines 1856–1865, equation (1) of the proof.** "Thus ⟨S₂⟩ = ⟨qt + (b₁ + b₂ + … +
b_{(q−1)/2})⟩ … ∴ ⟨S₂⟩ = ⟨(q²−1)/8 + qt⟩ … (1)".

*Faithfulness: FAITHFUL (given `sum_bval`).* -/
theorem gauss_parity {a r q : ℕ} (hq : q % 2 = 1) (har : (a * r) % q = 1) :
    S a q % 2 = (q * tcount a q + T q) % 2 := by
  have h1 := sum_flip_parity (Icc 1 ((q - 1) / 2)) (fun m => (q - 1) / 2 < (a * m) % q)
    (fun m => (a * m) % q) (bval a q) q (by
      intro m _
      have hlt := Nat.mod_lt (a * m) (show 0 < q by omega)
      unfold bval
      constructor
      · intro h; simp only [show (a * m) % q ≤ (q - 1) / 2 by omega, ite_true]
      · intro h; simp only [show ¬ (a * m) % q ≤ (q - 1) / 2 by omega, ite_false]; omega)
  have h2 := sum_bval hq har (fun k => k)
  unfold S tcount T
  rw [h1, h2]

/-- **Notebook lines 1873–1876, equation (2) of the proof.** "Now total no. of m for which a_m > (q−1)/2
is t. ∴ ⟨r_{b₁} + r_{b₂} + … + r_{b_{(q−1)/2}}⟩ = ⟨r₁ + r₂ + … + r_{(q−1)/2}⟩ = ⟨qt + (1 + 2 + … +
(q−1)/2)⟩ … or ⟨S₁⟩ = ⟨qt + (q²−1)/8⟩ … (2)".

*Faithfulness: FAITHFUL (given `sum_bval`).* -/
theorem inverse_parity {a r q : ℕ} (hq : q % 2 = 1) (har : (a * r) % q = 1) :
    S r q % 2 = (q * tcount a q + T q) % 2 := by
  have h1 := sum_flip_parity (Icc 1 ((q - 1) / 2)) (fun m => (q - 1) / 2 < (a * m) % q)
    (fun m => (r * bval a q m) % q) (fun m => m) q (by
      intro m hm
      rw [r_bval hq har hm]
      rw [mem_Icc] at hm
      constructor
      · intro h; simp only [show (a * m) % q ≤ (q - 1) / 2 by omega, ite_true]
      · intro h; simp only [show ¬ (a * m) % q ≤ (q - 1) / 2 by omega, ite_false]; omega)
  have h2 := sum_bval hq har (fun k => (r * k) % q)
  unfold S tcount T
  rw [← h2, h1]

/-- **Notebook lines 1831–1878, "A very important theorem".** "If Δ(r_m) = Δ(m/a₁) then
⟨Σ_{m=1}^{(q−1)/2} r_m⟩ = ⟨Σ_{m=1}^{(q−1)/2} a_m⟩ … from (1) and (2) we get ⟨S₁⟩ = ⟨S₂⟩. Hence proved."

For odd `q` and two numbers `a`, `r` with `a r` leaving remainder 1: the sum of the remainders of
`r, 2r, …, ((q−1)/2) r` and the sum of the remainders of `a, 2a, …, ((q−1)/2) a` have the same parity. In
modern terms: `(a/q) = (a⁻¹/q)`, seen through Gauss's lemma. `q` need not be prime.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's proof, equations (1) and (2); the one step it does
not justify is `sum_bval`.* -/
theorem very_important_theorem {a r q : ℕ} (hq : q % 2 = 1) (har : (a * r) % q = 1) :
    S r q % 2 = S a q % 2 := by
  rw [inverse_parity hq har, gauss_parity hq har]

/-! ## Equation (4) (page 43; lines 1882–1911) -/

/-- **Notebook lines 1889–1904.** "∴ qS₁ + S = P((q²−1)/8) ∴ ⟨qS₁ + S⟩ = ⟨P(q²−1)/8⟩ or, ⟨S₁⟩ =
⟨S + (q²−1)/8⟩ … (1). Now ⟨S⟩ = ⟨qt + (q²−1)/8⟩ … (2) ∴ ⟨S₁⟩ = ⟨qt⟩ = ⟨t⟩ ∴ If t is the no. of
m ≤ (q−1)/2 such that r_m > (q−1)/2 then ⟨t⟩ = ⟨ᴾQ_q + ²ᴾQ_q + … + ^{((q−1)/2)P}Q_q⟩".

For odd `P` and odd `q` (coprime): the number of `m ≤ (q−1)/2` whose `mP` leaves a remainder above
`(q−1)/2` has the parity of `Σ⌊mP/q⌋`. This is exactly the step by which **Eisenstein's lemma**
(Eisenstein, 1844) is derived from Gauss's lemma.

*Faithfulness: FAITHFUL.* -/
theorem eisenstein_parity {P r q : ℕ} (hq : q % 2 = 1) (hP : P % 2 = 1) (hPr : (P * r) % q = 1) :
    SQ P q % 2 = tcount P q % 2 := by
  have h1 := gauss_parity hq hPr
  have h2 := sum_quot_rem P q
  obtain ⟨k, hk⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u, P = 2 * u + 1 := ⟨P / 2, by omega⟩
  have e1 : q * SQ P q = 2 * (k * SQ P q) + SQ P q := by rw [hk]; ring
  have e2 : P * T q = 2 * (u * T q) + T q := by rw [hu]; ring
  have e3 : q * tcount P q = 2 * (k * tcount P q) + tcount P q := by rw [hk]; ring
  omega

/-- The notebook's `q^((P−1)/2) R_P` (and `r₁`, `r₂`), taken as the number `+1` or `−1`. In the library
this is the Legendre symbol `(q/P)`; `rSign_spec` says it is the remainder the notebook means. -/
def rSign (q P : ℕ) [Fact P.Prime] : ℤ := legendreSym P q

/-- `rSign q P` is `q^((P−1)/2)` modulo `P` (Euler's criterion; from the library). -/
theorem rSign_spec (q P : ℕ) [Fact P.Prime] (hP : P % 2 = 1) :
    ((rSign q P : ℤ) : ZMod P) = (q : ZMod P) ^ ((P - 1) / 2) := by
  rw [rSign, legendreSym.eq_pow, show (P - 1) / 2 = P / 2 by omega]
  norm_cast

/-- The exponent `(q−1)(2P+q−1)/8` of formula (1). -/
def E (q P : ℕ) : ℕ := (q - 1) * (2 * P + q - 1) / 8

theorem E_eq {q P k u c : ℕ} (hk : q = 2 * k + 1) (hu : P = 2 * u + 1) (hc : k * (k + 1) = 2 * c) :
    E q P = c + u * k := by
  unfold E
  apply Nat.div_eq_of_eq_mul_left (by norm_num)
  rw [hk, hu, show 2 * k + 1 - 1 = 2 * k by omega,
    show 2 * (2 * u + 1) + (2 * k + 1) - 1 = 4 * u + 2 * k + 2 by omega]
  have : 2 * k * (4 * u + 2 * k + 2) = 8 * (u * k) + 4 * (k * (k + 1)) := by ring
  rw [this, hc]
  ring

/-- **Notebook lines 1882–1910: the exponents of (1) and (4) have the same parity.** "Hence from now on we can
write q^((P−1)/2) R_P = (−1)^{(q−1)(2P+q−1)/8 + S} = (−1)^M (say) where S = r₁ + r₂ + … + r_{(q−1)/2} … If we
put S₁ + (q²−1)/8 in place of S in expression for M, we've ⟨M⟩ = ⟨(q−1)(2P+q−1)/8 + (q²−1)/8 + S₁⟩ =
⟨(q−1)(P+q)/4 + S₁⟩".

*Faithfulness: FAITHFUL. The three steps of the page: the very important theorem (sum of the `a_m` to sum
of the `r_m`), `qS₁ + S = P(q²−1)/8`, and the addition of the two fractions.* -/
theorem exponent_parity {P q a : ℕ} (hq : q % 2 = 1) (hP : P % 2 = 1) (haP : (a * P) % q = 1) :
    (E q P + S a q) % 2 = ((q - 1) * (P + q) / 4 + SQ P q) % 2 := by
  obtain ⟨k, hk⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u, P = 2 * u + 1 := ⟨P / 2, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, k * (k + 1) = 2 * c := by
    rcases Nat.even_mul_succ_self k with ⟨c, hc⟩
    exact ⟨c, by omega⟩
  -- the sum of the r's has the parity of the sum of the a's
  have h1 := very_important_theorem hq haP
  -- q S₁ + S = P (q² − 1)/8
  have h2 := sum_quot_rem P q
  have h3 := two_mul_T hk
  have e1 : q * SQ P q = 2 * (k * SQ P q) + SQ P q := by rw [hk]; ring
  have e2 : P * T q = 2 * (u * T q) + T q := by rw [hu]; ring
  have e4 : (q - 1) * (P + q) / 4 = u * k + 2 * c := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [hk, hu, show 2 * k + 1 - 1 = 2 * k by omega]
    have : 2 * k * (2 * u + 1 + (2 * k + 1)) = 4 * (u * k) + 4 * (k * (k + 1)) := by ring
    rw [this, hc]
    ring
  rw [E_eq hk hu hc, e4]
  omega

/-- **Notebook lines 1882–1886, formula (1) with the `r_m`.** "Hence from now on we can write
q^((P−1)/2) R_P = (−1)^{(q−1)(2P+q−1)/8 + S} where S = r₁ + r₂ + … + r_{(q−1)/2}, where r₁ = ᴾR_q."

*Faithfulness: FAITHFUL (formula (1) as a hypothesis; the very important theorem).* -/
theorem formula_1_with_r_of_formula_1 {P q a : ℕ} [Fact P.Prime] (hq : q % 2 = 1)
    (haP : (a * P) % q = 1) (h1 : rSign q P = (-1) ^ (E q P + S a q)) :
    rSign q P = (-1) ^ (E q P + S P q) := by
  rw [h1]
  apply neg_one_pow_congr
  have := very_important_theorem hq haP
  omega

/-- **Notebook line 1910, equation (4).** "∴ q^((P−1)/2) R_P = (−1)^{(q−1)(P+q)/4 + S₁} … (4) where
S₁ = ᴾQ_q + ²ᴾQ_q + … + ^{P(q−1)/2}Q_q", derived from formula (1).

*Faithfulness: FAITHFUL. Formula (1) is a hypothesis here (it is derived in lines 23–282, another file);
the step from (1) to (4) is the notebook's.* -/
theorem formula_4_of_formula_1 {P q a : ℕ} [Fact P.Prime] (hq : q % 2 = 1) (hP : P % 2 = 1)
    (haP : (a * P) % q = 1) (h1 : rSign q P = (-1) ^ (E q P + S a q)) :
    rSign q P = (-1) ^ ((q - 1) * (P + q) / 4 + SQ P q) := by
  rw [h1]
  exact neg_one_pow_congr (exponent_parity hq hP haP)

/-- **Equation (4), proved outright from the library**, for odd primes `P ≠ q`. It is the law of
quadratic reciprocity (Legendre 1785; Gauss 1796) with `(P/q)` written by Eisenstein's lemma as
`(−1)^{Σ⌊mP/q⌋}`.

Not the notebook's derivation; a check that (4) is true. -/
theorem formula_4 {P q : ℕ} [hP : Fact P.Prime] [hq : Fact q.Prime] (hP2 : P ≠ 2) (hq2 : q ≠ 2)
    (hPq : P ≠ q) : rSign q P = (-1) ^ ((q - 1) * (P + q) / 4 + SQ P q) := by
  have hPodd : P % 2 = 1 := Nat.odd_iff.mp (hP.out.odd_of_ne_two hP2)
  have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hq.out.odd_of_ne_two hq2)
  have hne : (P : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hPq ((Nat.prime_dvd_prime_iff_eq hq.out hP.out).mp h).symm
  have hrec := legendreSym.quadratic_reciprocity' (p := q) (q := P) hq2 hP2
  have heis := ZMod.eisenstein_lemma hq2 hPodd hne
  have e1 : ∑ x ∈ Ico 1 (q / 2).succ, x * P / q = SQ P q := by
    unfold SQ
    rw [show (q - 1) / 2 = q / 2 by omega]
    refine Finset.sum_congr (by ext x; simp) fun x _ => by rw [mul_comm]
  rw [e1] at heis
  rw [rSign, hrec, heis, ← pow_add]
  apply neg_one_pow_congr
  obtain ⟨k, hk⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u, P = 2 * u + 1 := ⟨P / 2, by omega⟩
  have e4 : (q - 1) * (P + q) / 4 = u * k + k * (k + 1) := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [hk, hu, show 2 * k + 1 - 1 = 2 * k by omega]
    ring
  obtain ⟨c, hc⟩ : ∃ c, k * (k + 1) = 2 * c := by
    rcases Nat.even_mul_succ_self k with ⟨c, hc⟩
    exact ⟨c, by omega⟩
  rw [e4, show q / 2 = k by omega, show P / 2 = u by omega, mul_comm k u, hc]
  omega

/-- **Formula (1) of line 282, proved from the library**, for odd primes `P ≠ q`:
`q^((P−1)/2) R_P = (−1)^{(q−1)(2P+q−1)/8 + S}` with `S = a₁ + … + a_{(q−1)/2}`, `a₁P` leaving remainder 1.

Obtained from `formula_4` by the notebook's chain (`exponent_parity`) read backwards. Not the notebook's
derivation of (1), which is in lines 23–282 (another file); a check that the hypothesis of the
`…_of_formula_1` results is true. -/
theorem formula_1 {P q a : ℕ} [hP : Fact P.Prime] [hq : Fact q.Prime] (hP2 : P ≠ 2) (hq2 : q ≠ 2)
    (hPq : P ≠ q) (haP : (a * P) % q = 1) : rSign q P = (-1) ^ (E q P + S a q) := by
  have hPodd : P % 2 = 1 := Nat.odd_iff.mp (hP.out.odd_of_ne_two hP2)
  have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hq.out.odd_of_ne_two hq2)
  rw [formula_4 hP2 hq2 hPq]
  exact neg_one_pow_congr (exponent_parity hqodd hPodd haP).symm

/-! ## Goldbach pairs: `P₁ + P₂ = 2q` (page 37 right, page 38; lines 1641–1684)

"Let q be any no. Let P₁ and P₂ be two prime nos. such that P₁ + P₂ = 2q (Acc. to Goldbach's conjecture,
such pair exists for every no. q). Then, lets find r₁/r₂ where r₁ = q^((P₁−1)/2) R_{P₁}, r₂ =
q^((P₂−1)/2) R_{P₂}." Goldbach's conjecture (1742) is **open**; it is only mentioned, as the reason such
pairs are plentiful. Nothing below depends on it: the results are about a given pair. -/

/-- **Notebook line 1647 (page 37 right).** "Since P₂ = 2q − P₁ ⇒ ^{P₂}R_q = q − ^{P₁}R_q".

*Faithfulness: FAITHFUL (needs `q` not a factor of `P₁`, which the notebook takes for granted).* -/
theorem rem_of_sum {q P₁ P₂ : ℕ} (hq : 0 < q) (hsum : P₁ + P₂ = 2 * q) (h0 : 0 < P₁ % q) :
    P₂ % q = q - P₁ % q := by
  have h1 : (P₂ % q + P₁ % q) % q = 0 := by
    rw [← Nat.add_mod, add_comm, hsum, Nat.mul_mod_left]
  have h2 := add_eq_of_mod (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) h0 h1
  omega

/-- **Notebook line 299 and line 1651.** "S_{q−a₁} = q((q−1)/2) − S_{a₁}", used as "then ⟨S₂⟩ =
⟨(q−1)/2 + S₁⟩": the sums for `a₁` and for `q − a₁` add up to `q (q−1)/2`.

*Faithfulness: FAITHFUL, DETAIL ADDED (term by term, the two remainders add up to `q`; line 299 states the
result only).* -/
theorem S_compl {a q : ℕ} (hq : q % 2 = 1) (haq : a ≤ q)
    (hpos : ∀ i ∈ Icc 1 ((q - 1) / 2), 0 < (a * i) % q) :
    S (q - a) q + S a q = q * ((q - 1) / 2) := by
  unfold S
  rw [← Finset.sum_add_distrib]
  have h : ∀ i ∈ Icc 1 ((q - 1) / 2), (q - a) * i % q + a * i % q = q := by
    intro i hi
    have h0 := hpos i hi
    have hlt := Nat.mod_lt (a * i) (show 0 < q by omega)
    rw [mul_comm (q - a) i, mul_sub_mod haq (by rwa [mul_comm]), mul_comm i a]
    omega
  rw [Finset.sum_congr rfl h, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  rw [show (q - 1) / 2 + 1 - 1 = (q - 1) / 2 by omega, mul_comm]

theorem one_mod_of {x q : ℕ} (h : x % q = 1) : 1 % q = 1 := by
  rcases q with _ | _ | q
  · rfl
  · simp [Nat.mod_one] at h
  · exact Nat.mod_eq_of_lt (by omega)

/-- If `a₁` belongs to `P₁` (that is, `a₁P₁` leaves remainder 1), then `q − a₁` belongs to
`P₂ = 2q − P₁`. Implicit in "^{P₂}R_q = q − ^{P₁}R_q … then ⟨S₂⟩ = ⟨(q−1)/2 + S₁⟩". -/
theorem inv_of_sum {a q P₁ P₂ : ℕ} (hsum : P₁ + P₂ = 2 * q) (ha : a ≤ q) (haP : (a * P₁) % q = 1) :
    ((q - a) * P₂) % q = 1 := by
  have h1 : ((a * P₁ : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rw [haP, one_mod_of haP])
  have h2 : ((P₁ + P₂ : ℕ) : ZMod q) = 0 := by
    rw [hsum]; push_cast; rw [ZMod.natCast_self, mul_zero]
  have h3 : (((q - a) * P₂ : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
    push_cast [Nat.cast_sub ha] at h1 h2 ⊢
    rw [ZMod.natCast_self, zero_sub]
    have : (P₂ : ZMod q) = -P₁ := by linear_combination h2
    rw [this, neg_mul_neg, h1]
  have h4 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h3
  rwa [one_mod_of haP] at h4

/-- **Notebook lines 1646–1655 and page 38 left, result (i).** "Case I: if q is odd … If q^((P₁−1)/2) R_{P₁} =
r₁ = (−1)^{(q−1)(2P₁+q−1)/8 + S₁} and r₂ = (−1)^{(q−1)(2P₂+q−1)/8 + S₂} then ⟨S₂⟩ = ⟨(q−1)/2 + S₁⟩ ∴ r₂/r₁ =
(−1)^{(q−1)(P₂−P₁)/4 + (q−1)/2} = (−1)^{(q−1)(P₂−P₁+2)/4}. Now, P₂ = 2q − P₁ ∴ r₂/r₁ = (−1)^{(q−1)(q−P₁+1)/2}.
Since q is odd, q − P₁ + 1 is odd as P₁ is odd prime no. ∴ r₂/r₁ = (−1)^{(q−1)/2} … (i)".

For a Goldbach pair of an odd number `q`: the two remainders agree when `q` leaves remainder 1 on
division by 4 and differ when it leaves 3. (`r₂/r₁` is written `r₂ = r₁·(…)`, both being `±1`.)

*Faithfulness: FAITHFUL. Formula (1) for the two primes is the hypothesis, as on the page; the parity
computation is the page's.* -/
theorem goldbach_odd_of_formula_1 {q P₁ P₂ a : ℕ} [Fact P₁.Prime] [Fact P₂.Prime] (hq : q % 2 = 1)
    (hP₁ : P₁ % 2 = 1) (hP₂ : P₂ % 2 = 1) (hsum : P₁ + P₂ = 2 * q) (ha : a ≤ q)
    (haP : (a * P₁) % q = 1) (h1 : rSign q P₁ = (-1) ^ (E q P₁ + S a q))
    (h2 : rSign q P₂ = (-1) ^ (E q P₂ + S (q - a) q)) :
    rSign q P₂ = rSign q P₁ * (-1) ^ ((q - 1) / 2) := by
  obtain ⟨k, hk⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u, P₁ = 2 * u + 1 := ⟨P₁ / 2, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, P₂ = 2 * v + 1 := ⟨P₂ / 2, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, k * (k + 1) = 2 * c := by
    rcases Nat.even_mul_succ_self k with ⟨c, hc⟩
    exact ⟨c, by omega⟩
  -- ⟨S₂⟩ = ⟨(q − 1)/2 + S₁⟩
  have hS := S_compl hq ha fun i hi => by
    rw [mem_Icc] at hi
    exact a_pos haP (by omega) (by omega)
  rw [h1, h2, ← pow_add]
  apply neg_one_pow_congr
  rw [E_eq hk hu hc, E_eq hk hv hc, show (q - 1) / 2 = k by omega]
  rw [show (q - 1) / 2 = k by omega] at hS
  have huv : u + v = 2 * k := by omega
  have e1 : u * k + v * k = 2 * (k * k) := by rw [← add_mul, huv]; ring
  have e2 : q * k = 2 * (k * k) + k := by rw [hk]; ring
  omega

/-- For a prime `q` not dividing `P` there is an `a₁` (below `q`) with `a₁P` leaving remainder 1. -/
theorem exists_inverse {q P : ℕ} [hq : Fact q.Prime] (hne : ¬ q ∣ P) :
    ∃ a, a ≤ q ∧ (a * P) % q = 1 := by
  have h0 : (P : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  refine ⟨((P : ZMod q)⁻¹).val, (ZMod.val_lt _).le, ?_⟩
  have h1 : (((((P : ZMod q)⁻¹).val * P : ℕ)) : ZMod q) = ((1 : ℕ) : ZMod q) := by
    push_cast
    rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ h0]
  have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
  rwa [Nat.mod_eq_of_lt hq.out.one_lt] at h2

/-- **Result (i) for an odd prime `q`, without hypotheses on formula (1)** (which is `formula_1`). -/
theorem goldbach_odd {q P₁ P₂ : ℕ} [hP₁ : Fact P₁.Prime] [hP₂ : Fact P₂.Prime] [hq : Fact q.Prime]
    (hq2 : q ≠ 2) (h1 : P₁ ≠ q) (h2 : P₂ ≠ q) (hsum : P₁ + P₂ = 2 * q) :
    rSign q P₂ = rSign q P₁ * (-1) ^ ((q - 1) / 2) := by
  have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hq.out.odd_of_ne_two hq2)
  have h12 : P₁ ≠ 2 := by
    rintro rfl
    have : P₂ % 2 = 0 := by omega
    have := (Nat.Prime.eq_two_or_odd hP₂.out).resolve_right (by omega)
    omega
  have h22 : P₂ ≠ 2 := by
    rintro rfl
    have := (Nat.Prime.eq_two_or_odd hP₁.out).resolve_right (by omega)
    omega
  have hP₁odd : P₁ % 2 = 1 := Nat.odd_iff.mp (hP₁.out.odd_of_ne_two h12)
  have hP₂odd : P₂ % 2 = 1 := Nat.odd_iff.mp (hP₂.out.odd_of_ne_two h22)
  obtain ⟨a, ha, haP⟩ := exists_inverse (q := q) (P := P₁)
    (fun h => h1 ((Nat.prime_dvd_prime_iff_eq hq.out hP₁.out).mp h).symm)
  exact goldbach_odd_of_formula_1 hqodd hP₁odd hP₂odd hsum ha haP (formula_1 h12 hq2 h1 haP)
    (formula_1 h22 hq2 h2 (inv_of_sum hsum ha haP))

/-! ### Any `q`, through the Jacobi symbol of the library

The notebook takes `q` to be "any no.", relying on line 284 ("This formula is true also when q is odd
but composite", asserted there without proof). For composite `q` the two results are proved here from the
library's reciprocity law for the Jacobi symbol. -/

open scoped NumberTheorySymbols

theorem rSign_eq_jacobi (q P : ℕ) [Fact P.Prime] : rSign q P = J(q | P) :=
  jacobiSym.legendreSym.to_jacobiSym P q

/-- For an odd `m` dividing `P₁ + P₂` (and coprime to `P₁`): the product of the two symbols. From the
library (reciprocity for the Jacobi symbol, and `(−1/m)`). -/
theorem jacobi_of_sum {m P₁ P₂ : ℕ} (hm : Odd m) (h1 : Odd P₁) (h2 : Odd P₂)
    (hc : Nat.Coprime P₁ m) (hsum : m ∣ P₁ + P₂) :
    J(m | P₁) * J(m | P₂) = (-1) ^ (m / 2 * (P₁ / 2) + m / 2 * (P₂ / 2) + m / 2) := by
  have hmod : J((P₁ : ℤ) * P₂ | m) = J(-1 * (P₁ : ℤ) ^ 2 | m) := by
    apply jacobiSym.mod_left'
    apply Int.ModEq.eq
    rw [Int.modEq_iff_dvd]
    obtain ⟨t, ht⟩ := hsum
    refine ⟨-(P₁ * t), ?_⟩
    have ht' : (P₁ : ℤ) + P₂ = m * t := by exact_mod_cast ht
    linear_combination -(P₁ : ℤ) * ht'
  have hsq : J((P₁ : ℤ) ^ 2 | m) = 1 := jacobiSym.sq_one' (by rwa [Int.gcd_natCast_natCast])
  have hprod : J(P₁ | m) * J(P₂ | m) = (-1) ^ (m / 2) := by
    rw [← jacobiSym.mul_left, hmod, jacobiSym.mul_left, hsq, mul_one, jacobiSym.at_neg_one hm,
      ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hm)]
  rw [jacobiSym.quadratic_reciprocity hm h1, jacobiSym.quadratic_reciprocity hm h2, pow_add, pow_add,
    ← hprod]
  ring

/-- **Result (i) for every odd `q`** (prime or composite): for odd primes `P₁ + P₂ = 2q` not dividing
`q`, `r₂ = r₁ (−1)^((q−1)/2)`.

Proved from the library (Jacobi symbol). The notebook's derivation is `goldbach_odd_of_formula_1`. -/
theorem goldbach_odd_general {q P₁ P₂ : ℕ} [hP₁ : Fact P₁.Prime] [hP₂ : Fact P₂.Prime]
    (hq : q % 2 = 1) (hodd₁ : P₁ % 2 = 1) (hodd₂ : P₂ % 2 = 1) (hc : Nat.Coprime P₁ q)
    (hsum : P₁ + P₂ = 2 * q) : rSign q P₂ = rSign q P₁ * (-1) ^ ((q - 1) / 2) := by
  have h := jacobi_of_sum (Nat.odd_iff.mpr hq) (Nat.odd_iff.mpr hodd₁) (Nat.odd_iff.mpr hodd₂) hc
    (Dvd.intro_left 2 hsum.symm)
  have hsq : J(q | P₁) ^ 2 = 1 := jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact hc.symm)
  rw [rSign_eq_jacobi, rSign_eq_jacobi]
  have h3 : J(q | P₂) = J(q | P₁) * (J(q | P₁) * J(q | P₂)) := by
    rw [← mul_assoc, ← sq, hsq, one_mul]
  rw [h3, h]
  congr 1
  apply neg_one_pow_congr
  obtain ⟨k, hk⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
  have e : q / 2 * (P₁ / 2) + q / 2 * (P₂ / 2) = 2 * (k * k) := by
    rw [← mul_add, show P₁ / 2 + P₂ / 2 = 2 * k by omega, show q / 2 = k by omega]
    ring
  rw [e]
  omega

/-- The remainders of `2^((P−1)/2)` for the two primes: they differ when `P₁ + P₂` leaves remainder 4 on
division by 8 and agree when it leaves 0. (`χ₈ P` is the library's name for `2^((P−1)/2) R_P =
(−1)^{(P²−1)/8}`, which the notebook has from Volume 2.) -/
theorem chi8_mul_of_sum {P₁ P₂ : ℕ} (h1 : P₁ % 2 = 1) (h2 : P₂ % 2 = 1) :
    ((P₁ + P₂) % 8 = 4 → ZMod.χ₈ P₁ * ZMod.χ₈ P₂ = -1)
      ∧ ((P₁ + P₂) % 8 = 0 → ZMod.χ₈ P₁ * ZMod.χ₈ P₂ = 1) := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₈_nat_eq_if_mod_eight]
  constructor <;> intro h <;> split_ifs <;> omega

/-- **Page 38 left.** "Now r₁ = 2^{n(P₁−1)/2} R_{P₁} · m^{(P₁−1)/2} R_{P₁}": the remainder for `q = 2ⁿ m` is
the product of the remainders for `2` (`n` times) and for `m`. -/
theorem rSign_two_pow_mul {n m P : ℕ} [hP : Fact P.Prime] (hodd : P % 2 = 1) :
    rSign (2 ^ n * m) P = ZMod.χ₈ P ^ n * J(m | P) := by
  rw [rSign_eq_jacobi]
  push_cast
  rw [jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.at_two (Nat.odd_iff.mpr hodd)]

/-- **Page 38, result (ii).** "Case II: If q is even. Let q = 2ⁿm where m is odd. Since P₂ = 2^{n+1}m − P₁ ⇒
^{P₂}R_m = m − ^{P₁}R_m ∴ S₂ = (m−1)/2 + S₁. Now r₁ = 2^{n(P₁−1)/2} R_{P₁}·m^{(P₁−1)/2} R_{P₁} =
(−1)^{n(P₁²−1)/8}·m^{(P₁−1)/2} R_{P₁}. Also, r₂ = (−1)^{n(P₂²−1)/8}·m^{(P₂−1)/2} R_{P₂}. Now as above, [the
ratio of the two remainders for m] = (−1)^{((m−1)/2)(q−P₁+1)}. ∵ q is even, q − P₁ + 1 is even … ∴ R.H.S = 1 ∴
r₂/r₁ = (−1)^{n(P₁²−P₂²)/8} = (−1)^{n(P₁+P₂)(P₁−P₂)/8} = (−1)^{n·2^{n+1}m(2^{n+1}m − 2P₂)/8} =
(−1)^{n·2^{n−1}·m(2ⁿm − P₂)}. Now m is odd and 2ⁿm − P₂ is odd. ∴ r₂/r₁ = (−1)^{n·2^{n−1}} = (−1)^{nq/2m} =
(−1)^{nq/2}. If n = 1, r₂/r₁ = −1, If n > 1, r₂/r₁ = 1. Thus r₂/r₁ = (−1)^{q/2} … (ii)".

For a Goldbach pair of an even number `q`: the two remainders differ when `q` leaves remainder 2 on
division by 4 and agree when 4 divides `q`.

*Faithfulness: STATEMENT ONLY, in this sense: the notebook's derivation is correct and its three steps are
the ones taken here (split `q = 2ⁿm`; the odd part contributes 1; the factor 2 contributes −1 exactly when
`n = 1`), but the Lean proof takes the odd part from the library's Jacobi reciprocity (`m` may be composite)
and settles the factor 2 by the remainders of `P₁`, `P₂` on division by 8, not by the notebook's
computation with the exponent `n(P₁²−P₂²)/8`.* -/
theorem goldbach_even {q n m P₁ P₂ : ℕ} [hP₁ : Fact P₁.Prime] [hP₂ : Fact P₂.Prime]
    (hqnm : q = 2 ^ n * m) (hn : 0 < n) (hm : m % 2 = 1) (hodd₁ : P₁ % 2 = 1) (hodd₂ : P₂ % 2 = 1)
    (hc : Nat.Coprime P₁ q) (hsum : P₁ + P₂ = 2 * q) :
    rSign q P₂ = rSign q P₁ * (-1) ^ (q / 2) := by
  have hcm : Nat.Coprime P₁ m := Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ hqnm.symm) hc
  -- the odd part: "R.H.S = 1"
  have hodd := jacobi_of_sum (Nat.odd_iff.mpr hm) (Nat.odd_iff.mpr hodd₁) (Nat.odd_iff.mpr hodd₂) hcm
    (Dvd.intro_left (2 * 2 ^ n) (by rw [hsum, hqnm]; ring))
  have hqeven : q % 2 = 0 := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have : 2 ^ (n' + 1) * m = 2 * (2 ^ n' * m) := by ring
    rw [hqnm, this]
    exact Nat.mul_mod_right 2 _
  have hodd1 : J(m | P₁) * J(m | P₂) = 1 := by
    rw [hodd]
    have e : m / 2 * (P₁ / 2) + m / 2 * (P₂ / 2) + m / 2 = 2 * (m / 2 * (q / 2)) := by
      rw [← mul_add, show P₁ / 2 + P₂ / 2 = q - 1 by omega]
      have : q - 1 + 1 = 2 * (q / 2) := by omega
      calc m / 2 * (q - 1) + m / 2 = m / 2 * (q - 1 + 1) := by ring
        _ = 2 * (m / 2 * (q / 2)) := by rw [this]; ring
    rw [e, pow_mul]
    norm_num
  -- r₂ = r₁ · (r₁ r₂)
  have hsq1 : rSign q P₁ ^ 2 = 1 := by
    rw [rSign_eq_jacobi]
    exact jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact hc.symm)
  have h3 : rSign q P₂ = rSign q P₁ * (rSign q P₁ * rSign q P₂) := by
    rw [← mul_assoc, ← sq, hsq1, one_mul]
  rw [h3]
  congr 1
  rw [hqnm, rSign_two_pow_mul hodd₁, rSign_two_pow_mul hodd₂]
  have h4 : ZMod.χ₈ P₁ ^ n * J(m | P₁) * (ZMod.χ₈ P₂ ^ n * J(m | P₂))
      = (ZMod.χ₈ P₁ * ZMod.χ₈ P₂) ^ n * (J(m | P₁) * J(m | P₂)) := by ring
  rw [h4, hodd1, mul_one]
  obtain ⟨hchi4, hchi0⟩ := chi8_mul_of_sum hodd₁ hodd₂
  -- "If n = 1, r₂/r₁ = −1, If n > 1, r₂/r₁ = 1"
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · obtain rfl : n = 1 := by omega
    simp only [pow_one] at hqnm ⊢
    rw [hchi4 (by omega), show 2 * m / 2 = m by omega]
    exact (Odd.neg_one_pow (Nat.odd_iff.mpr hm)).symm
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
    have e8 : q = 4 * (2 ^ n' * m) := by rw [hqnm, pow_add]; ring
    rw [hchi0 (by omega), one_pow, ← hqnm, e8, show 4 * (2 ^ n' * m) / 2 = 2 * (2 ^ n' * m) by omega,
      pow_mul]
    norm_num

/-! ## "Generalization": `P₁ − P₂ = mq` (page 38 right, page 39 left; lines 1676–1701) -/

/-- **Notebook lines 1686–1690 (page 38 right), Case I.** "1) If q is any no. such that P₁ − P₂ = mq then
to find r₂/r₁. Case I: If q is odd, m is even. We've r₂/r₁ = (−1)^{(q−1)(P₁−P₂)/4} = (−1)^{(m/4)(q−1)}".
(The first equality is line 289: the two primes leave the same remainder on division by `q`, so they have
the same `a₁` and the same `S`.)

*Faithfulness: FAITHFUL. Formula (1) for the two primes, with the same `S`, is the hypothesis.* -/
theorem generalization_odd_of_formula_1 {q P₁ P₂ a m : ℕ} [Fact P₁.Prime] [Fact P₂.Prime]
    (hq : q % 2 = 1) (hP₂ : P₂ % 2 = 1) (hm : m % 2 = 0) (hdiff : P₁ = P₂ + m * q)
    (h1 : rSign q P₁ = (-1) ^ (E q P₁ + S a q)) (h2 : rSign q P₂ = (-1) ^ (E q P₂ + S a q)) :
    rSign q P₁ = rSign q P₂ * (-1) ^ (m * (q - 1) / 4) := by
  obtain ⟨k, hk⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, P₂ = 2 * v + 1 := ⟨P₂ / 2, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j, m = 2 * j := ⟨m / 2, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, k * (k + 1) = 2 * c := by
    rcases Nat.even_mul_succ_self k with ⟨c, hc⟩
    exact ⟨c, by omega⟩
  have hu : P₁ = 2 * (v + j * q) + 1 := by rw [hdiff, hv, hj]; ring
  have e1 : m * (q - 1) / 4 = j * k := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [hj, hk, show 2 * k + 1 - 1 = 2 * k by omega]
    ring
  rw [h1, h2, ← pow_add]
  apply neg_one_pow_congr
  rw [E_eq hk hu hc, E_eq hk hv hc, e1]
  have e2 : (v + j * q) * k = v * k + 2 * (j * k * k) + j * k := by rw [hk]; ring
  omega

/-- **Case I of the generalization for an odd prime `q`, without hypotheses on formula (1).** -/
theorem generalization_odd {q P₁ P₂ m : ℕ} [hP₁ : Fact P₁.Prime] [hP₂ : Fact P₂.Prime]
    [hq : Fact q.Prime] (hq2 : q ≠ 2) (h12 : P₁ ≠ 2) (h22 : P₂ ≠ 2) (h1 : P₁ ≠ q) (h2 : P₂ ≠ q)
    (hm : m % 2 = 0) (hdiff : P₁ = P₂ + m * q) :
    rSign q P₁ = rSign q P₂ * (-1) ^ (m * (q - 1) / 4) := by
  have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hq.out.odd_of_ne_two hq2)
  have hP₂odd : P₂ % 2 = 1 := Nat.odd_iff.mp (hP₂.out.odd_of_ne_two h22)
  obtain ⟨a, -, haP⟩ := exists_inverse (q := q) (P := P₂)
    (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hq.out hP₂.out).mp h).symm)
  -- the same a₁ serves P₁, because P₁ and P₂ leave the same remainder
  have haP₁ : (a * P₁) % q = 1 := by
    rw [hdiff, mul_add, ← mul_assoc, Nat.add_mul_mod_self_right]
    exact haP
  exact generalization_odd_of_formula_1 hqodd hP₂odd hm hdiff (formula_1 h12 hq2 h1 haP₁)
    (formula_1 h22 hq2 h2 haP)

/-- **The second supplement in the notebook's form** (Volume 2, line 3903; page 38 left of this volume):
`2^((P−1)/2) R_P = (−1)^{(P²−1)/8}`. The library states it through the character `χ₈`; this is the bridge. -/
theorem chi8_eq_neg_one_pow {P : ℕ} (h : P % 2 = 1) : ZMod.χ₈ P = (-1) ^ ((P ^ 2 - 1) / 8) := by
  obtain ⟨v, hv⟩ : ∃ v, P = 2 * v + 1 := ⟨P / 2, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, v * (v + 1) = 2 * c := by
    rcases Nat.even_mul_succ_self v with ⟨c, hc⟩
    exact ⟨c, by omega⟩
  have hdiv : (P ^ 2 - 1) / 8 = c := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    have e : P ^ 2 = 4 * (v * (v + 1)) + 1 := by rw [hv]; ring
    rw [e, hc]
    omega
  have hpar : c % 2 = if P % 8 = 1 ∨ P % 8 = 7 then 0 else 1 := by
    obtain ⟨j, hj | hj | hj | hj⟩ : ∃ j, v = 4 * j ∨ v = 4 * j + 1 ∨ v = 4 * j + 2 ∨ v = 4 * j + 3 :=
      ⟨v / 4, by omega⟩
    · have e : v * (v + 1) = 2 * (2 * (j * (4 * j + 1))) := by rw [hj]; ring
      simp only [show P % 8 = 1 ∨ P % 8 = 7 by omega, ite_true]
      omega
    · have e : v * (v + 1) = 2 * (2 * (4 * (j * j) + 3 * j) + 1) := by rw [hj]; ring
      simp only [show ¬ (P % 8 = 1 ∨ P % 8 = 7) by omega, ite_false]
      omega
    · have e : v * (v + 1) = 2 * (2 * (4 * (j * j) + 5 * j + 1) + 1) := by rw [hj]; ring
      simp only [show ¬ (P % 8 = 1 ∨ P % 8 = 7) by omega, ite_false]
      omega
    · have e : v * (v + 1) = 2 * (2 * ((4 * j + 3) * (j + 1))) := by rw [hj]; ring
      simp only [show P % 8 = 1 ∨ P % 8 = 7 by omega, ite_true]
      omega
  rw [hdiv, ZMod.χ₈_nat_eq_if_mod_eight, neg_one_pow_eq_pow_mod_two, hpar]
  split_ifs <;> omega

/-- For an odd `a` (coprime to `P₂`) and `P₁ ≡ P₂ (mod a)`: the product of the two symbols. From the
library (reciprocity for the Jacobi symbol). -/
theorem jacobi_of_diff {a P₁ P₂ : ℕ} (ha : Odd a) (h1 : Odd P₁) (h2 : Odd P₂) (hc : Nat.Coprime P₂ a)
    (hmod : (P₁ : ℤ) % a = (P₂ : ℤ) % a) :
    J(a | P₁) * J(a | P₂) = (-1) ^ (a / 2 * (P₁ / 2) + a / 2 * (P₂ / 2)) := by
  have hsq : J(P₂ | a) ^ 2 = 1 := jacobiSym.sq_one (by rwa [Int.gcd_natCast_natCast])
  rw [jacobiSym.quadratic_reciprocity ha h1, jacobiSym.quadratic_reciprocity ha h2,
    jacobiSym.mod_left' hmod, pow_add]
  calc (-1) ^ (a / 2 * (P₁ / 2)) * J(P₂ | a) * ((-1) ^ (a / 2 * (P₂ / 2)) * J(P₂ | a))
      = (-1) ^ (a / 2 * (P₁ / 2)) * (-1) ^ (a / 2 * (P₂ / 2)) * J(P₂ | a) ^ 2 := by ring
    _ = (-1) ^ (a / 2 * (P₁ / 2)) * (-1) ^ (a / 2 * (P₂ / 2)) := by rw [hsq, mul_one]

/-- **Notebook lines 1692–1698 (page 38 right, page 39 left), Case II of the generalization.** "Case II:
If q is even, say q = 2ⁿa ∴ r₁ = (−1)^{n(P₁²−1)/8 + (a−1)(a+2P₁−1)/8 + S}, r₂ = (−1)^{n(P₂²−1)/8 +
(a−1)(2P₂+a−1)/8 + S} ∴ r₂/r₁ = (−1)^{n(P₁+P₂)(P₁−P₂)/8 + (a−1)(P₁−P₂)/4}", for `P₁ − P₂ = mq`.

The page goes on to rewrite the exponent three times with `P₁ − P₂ = mq` (lines 1699–1701); those forms
were checked by computer only.

*Faithfulness: STATEMENT ONLY, in the sense of `goldbach_even`. The notebook's derivation is correct (the
factor 2 by `2^((P−1)/2) R_P = (−1)^{(P²−1)/8}`, the odd part `a` by Case I); the Lean proof takes the odd
part from the library's Jacobi reciprocity, because `a` may be composite.* -/
theorem generalization_even {q n a m P₁ P₂ : ℕ} [hP₁ : Fact P₁.Prime] [hP₂ : Fact P₂.Prime]
    (hq : q = 2 ^ n * a) (ha : a % 2 = 1) (hodd₁ : P₁ % 2 = 1) (hodd₂ : P₂ % 2 = 1)
    (hc : Nat.Coprime P₂ q) (hdiff : P₁ = P₂ + m * q) :
    rSign q P₁
      = rSign q P₂ * (-1) ^ (n * ((P₁ + P₂) * (P₁ - P₂) / 8) + (a - 1) * (P₁ - P₂) / 4) := by
  have hca : Nat.Coprime P₂ a := Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ hq.symm) hc
  have hmod : (P₁ : ℤ) % a = (P₂ : ℤ) % a := by
    rw [hdiff, hq]
    push_cast
    rw [show (P₂ : ℤ) + m * (2 ^ n * a) = P₂ + a * (m * 2 ^ n) by ring, Int.add_mul_emod_self_left]
  have hjac := jacobi_of_diff (Nat.odd_iff.mpr ha) (Nat.odd_iff.mpr hodd₁) (Nat.odd_iff.mpr hodd₂)
    hca hmod
  have hsq2 : rSign q P₂ ^ 2 = 1 := by
    rw [rSign_eq_jacobi]
    exact jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact hc.symm)
  have h3 : rSign q P₁ = rSign q P₂ * (rSign q P₂ * rSign q P₁) := by
    rw [← mul_assoc, ← sq, hsq2, one_mul]
  have hle : P₂ ≤ P₁ := by rw [hdiff]; exact Nat.le_add_right _ _
  rw [h3]
  congr 1
  rw [hq, rSign_two_pow_mul hodd₂, rSign_two_pow_mul hodd₁, chi8_eq_neg_one_pow hodd₁,
    chi8_eq_neg_one_pow hodd₂]
  have h4 : ((-1 : ℤ) ^ ((P₂ ^ 2 - 1) / 8)) ^ n * J(a | P₂) * (((-1) ^ ((P₁ ^ 2 - 1) / 8)) ^ n * J(a | P₁))
      = (-1) ^ (n * ((P₁ ^ 2 - 1) / 8) + n * ((P₂ ^ 2 - 1) / 8)) * (J(a | P₁) * J(a | P₂)) := by
    rw [pow_add, pow_mul', pow_mul']
    ring
  rw [h4, hjac, ← pow_add]
  apply neg_one_pow_congr
  -- the arithmetic of the exponents
  obtain ⟨k, hk⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, P₂ = 2 * v + 1 := ⟨P₂ / 2, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, P₁ = P₂ + 2 * w := ⟨(P₁ - P₂) / 2, by omega⟩
  obtain ⟨cB, hcB⟩ : ∃ c, v * (v + 1) = 2 * c := by
    rcases Nat.even_mul_succ_self v with ⟨c, hc⟩
    exact ⟨c, by omega⟩
  obtain ⟨cW, hcW⟩ : ∃ c, w * (w + 1) = 2 * c := by
    rcases Nat.even_mul_succ_self w with ⟨c, hc⟩
    exact ⟨c, by omega⟩
  have eB : (P₂ ^ 2 - 1) / 8 = cB := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    have e : P₂ ^ 2 = 4 * (v * (v + 1)) + 1 := by rw [hv]; ring
    rw [e, hcB]
    omega
  have eA : (P₁ ^ 2 - 1) / 8 = cB + v * w + cW := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    have e : P₁ ^ 2 = 4 * (v * (v + 1)) + 8 * (v * w) + 4 * (w * (w + 1)) + 1 := by rw [hw, hv]; ring
    rw [e, hcB, hcW]
    omega
  have eD : (P₁ + P₂) * (P₁ - P₂) / 8 = v * w + cW := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [hw, show P₂ + 2 * w - P₂ = 2 * w by omega, hv]
    have e : (2 * v + 1 + 2 * w + (2 * v + 1)) * (2 * w) = 8 * (v * w) + 4 * (w * (w + 1)) := by ring
    rw [e, hcW]
    ring
  have eK : (a - 1) * (P₁ - P₂) / 4 = k * w := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [hw, show P₂ + 2 * w - P₂ = 2 * w by omega, hk, show 2 * k + 1 - 1 = 2 * k by omega]
    ring
  rw [eA, eB, eD, eK, show a / 2 = k by omega, show P₁ / 2 = v + w by omega, show P₂ / 2 = v by omega]
  have e : n * (cB + v * w + cW) + n * cB + (k * (v + w) + k * v)
      = 2 * (n * cB + k * v) + (n * (v * w + cW) + k * w) := by ring
  omega

end Rediscovery.V3.QuadCharContd
