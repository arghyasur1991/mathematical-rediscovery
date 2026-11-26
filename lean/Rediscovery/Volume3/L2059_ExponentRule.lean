import Mathlib

/-!
# Volume 3, lines 2323–2490: the "multiple theorem" in terms of exponents; self-contained entities; the "Exponent Rule"

Notebook: `diary/volume_3/advanced_mathematics.md` lines 2323–2490. No statement of this file changed.

## What the passage does

1. **"Multiple theorem of Prime nos. in terms of exponent"** (2059–2072). `ᴾE_a` is the exponent of the
   prime `P` in `a` (Volume 2, "Power Factors": the `P`-adic valuation). The notebook extends "P is a
   factor of a" from whole numbers to fractions and to roots: `P = F(a)` if and only if `ᴾE_{|a|} > 0`;
   for a fraction, `ᴾE_{m/n} = ᴾE_m − ᴾE_n`. For fractions this agrees with the definition of Chapter 2
   (line 648: `P` is a factor of the numerator in lowest terms): `multiple_theorem`.
2. **"Self contained entity"** (2074–2133): `Pˣ` with `P` prime and `x` a non-zero rational (and `πˣ`, `eˣ`,
   `iˣ`); its "generator" `P` and "exponent" `x`; the multiple theorem for a product of entities with
   different generators. In modern terms: a number of the form `∏ pᵢ^{xᵢ}` has a well-defined exponent at each
   prime. Formalized for whole exponents (`exponent_of_generator`, `multiple_theorem_entities`,
   `generator_unique`).
3. **"Exponent Rule (for all nos.)"** (2135–2205): `ᵃE_x` for a base `a` that need not be prime, defined
   as `log_a(x/t₂)`, where `x/t₂` is the part of `x` made of the primes of `a`. Properties 1, 2 and the
   corollaries are right. **Property 3 (`ᵃE_{x₁+x₂} = ᵃE_{x₁}` if `ᵃE_{x₁} < ᵃE_{x₂}`) is false for composite
   `a`**: `a = 6`, `2 + 4 = 6` (`property_3_fails_for_six`). It is right for prime `a`, and the page's
   proof is right whenever the exponents are whole numbers (`property_3_whole_exponents`).
4. **HCF** (2207–2212): `HCF(a, b) = ∏ Pᵢ^{min(aᵢ, bᵢ)}`.

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `ᴾE_a` (`P` prime) | the exponent of `P` in `a` | `padicValRat P a` for a fraction `a` (an integer); `padicValInt P m` for a whole number `m` |
| `P = F(a)` for a fraction `a` | `P` is a factor of `a` | `(P : ℤ) ∣ a.num` (Chapter 2, line 648), equivalently `0 < padicValRat P a` |
| `ᵃE_x` (any `a`) | `log_a` of the part of `x` made of the primes of `a` | `E a x` (a real number) |
| "generators of `a`" | the primes dividing `a` | `a.primeFactors` |
| `(a → t) ∈ P` | `a` and `t` are coprime | no prime of `a` occurs in `t`: `∀ p ∈ a.primeFactors, padicValRat p t = 0`; for whole numbers `Nat.Coprime a t` |
| `HCF(a, b)` | | `Nat.gcd a b` |
-/

namespace Rediscovery.V3.Exponent2059

open Finset

/-! ## 1. The multiple theorem in terms of exponents (lines 2323–2336; page 53) -/

/-- **Notebook lines 2324–2325.** "Let P be a prime no. and a be a no. ∈ C. Then P = F(a), if and only if
ᴾE_{|a|} > 0 and ᴾE_{|a|} ∈ Q."

For a fraction `a ≠ 0`: `P` is a factor of `a` in the sense of Chapter 2 (a factor of the numerator in
lowest terms) exactly when the exponent of `P` in `a` is positive. For numbers that are not fractions the
notebook's sentence is a definition; see the examples below.

*Faithfulness: STATEMENT ONLY. The page states it as a principle, with no proof; proved here from the
library's valuation.* -/
theorem multiple_theorem {P : ℕ} (hP : P.Prime) {a : ℚ} (ha : a ≠ 0) :
    (P : ℤ) ∣ a.num ↔ 0 < padicValRat P a := by
  have := Fact.mk hP
  have hnum : a.num ≠ 0 := Rat.num_ne_zero.mpr ha
  have h1 := padicValInt_dvd_iff (p := P) 1 a.num
  rw [pow_one] at h1
  rw [padicValRat_def]
  constructor
  · intro h
    have h2 : 1 ≤ padicValInt P a.num := (h1.mp h).resolve_left hnum
    have h3 : ¬ P ∣ a.den := by
      intro hden
      have h4 : P ∣ a.num.natAbs := Int.natCast_dvd.mp h
      have h5 := Nat.dvd_gcd h4 hden
      rw [a.reduced.gcd_eq_one] at h5
      exact hP.one_lt.ne' (Nat.dvd_one.mp h5)
    rw [multiplicity_eq_zero_of_not_dvd h3]
    omega
  · intro h
    have h2 : 1 ≤ padicValInt P a.num := by omega
    exact h1.mpr (Or.inr h2)

/-- **Notebook line 2325.** "If a = m/n then ᴾE_{|m/n|} = ᴾE_{|m|} − ᴾE_{|n|}."

*Faithfulness: STATEMENT ONLY (no proof on the page; from the library).* -/
theorem exponent_of_fraction {P : ℕ} (hP : P.Prime) {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    padicValRat P ((m : ℚ) / n) = padicValInt P m - padicValInt P n := by
  have := Fact.mk hP
  rw [padicValRat.div (by exact_mod_cast hm) (by exact_mod_cast hn), padicValRat.of_int,
    padicValRat.of_int]

/-- **Notebook line 2326.** "∴ P = F(a) ⟺ ᴾE_{|m|} > ᴾE_{|n|}", for `a = m/n`.

*Faithfulness: FAITHFUL (from the two statements above).* -/
theorem multiple_theorem_fraction {P : ℕ} (hP : P.Prime) {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    0 < padicValRat P ((m : ℚ) / n) ↔ padicValInt P n < padicValInt P m := by
  rw [exponent_of_fraction hP hm hn]
  omega

/-- **Notebook lines 2328–2330, example i).** "If a = Pq, q ∈ Z then ᴾE_{|a|} = ᴾE_a > 0 ∴ P = F(a)."

*Faithfulness: FAITHFUL.* -/
theorem example_i {P : ℕ} (hP : P.Prime) {q : ℤ} (hq : q ≠ 0) : 0 < padicValInt P (P * q) := by
  have := Fact.mk hP
  have h := (padicValInt_dvd_iff (p := P) 1 ((P : ℤ) * q)).mp (by rw [pow_one]; exact dvd_mul_right _ _)
  have hne : (P : ℤ) * q ≠ 0 := mul_ne_zero (by exact_mod_cast hP.ne_zero) hq
  have := h.resolve_left hne
  omega

/-- The exponent of `P` in `Pq` is one more than in `q` (used in example ii). -/
theorem exponent_mul_self {P : ℕ} (hP : P.Prime) {q : ℤ} (hq : q ≠ 0) :
    padicValInt P (P * q) = padicValInt P q + 1 := by
  have := Fact.mk hP
  have hP0 : (P : ℤ) ≠ 0 := by exact_mod_cast hP.ne_zero
  have h := padicValRat.mul (p := P) (q := (P : ℚ)) (r := (q : ℚ)) (by exact_mod_cast hP.ne_zero)
    (by exact_mod_cast hq)
  rw [padicValRat.self hP.one_lt, padicValRat.of_int] at h
  have h2 : padicValRat P ((P : ℚ) * (q : ℚ)) = padicValInt P ((P : ℤ) * q) := by
    rw [← padicValRat.of_int]
    push_cast
    rfl
  rw [h2] at h
  omega

/-- **Notebook lines 2331–2333, example ii).** "If a = Pq/r, P = F(a), if ᴾE_{Pq} > ᴾE_r ⇒ ᴾE_q + 1 > ᴾE_r
⇒ ᴾE_q ≥ ᴾE_r."

*Faithfulness: FAITHFUL.* -/
theorem example_ii {P : ℕ} (hP : P.Prime) {q r : ℤ} (hq : q ≠ 0) (hr : r ≠ 0) :
    0 < padicValRat P (((P * q : ℤ) : ℚ) / r) ↔ padicValInt P r ≤ padicValInt P q := by
  have hne : (P : ℤ) * q ≠ 0 := mul_ne_zero (by exact_mod_cast hP.ne_zero) hq
  rw [multiple_theorem_fraction hP hne hr, exponent_mul_self hP hq]
  omega

/-- **Notebook lines 2334–2336, example iii).** "If a = q√P / P^{1/6}, ᴾE_{q√P} ≥ 1/2 and ᴾE_{P^{1/6}} = 1/6
∴ 1/2 > 1/6, P = F(a) etc."

Here the exponents are fractions and `a` is not a fraction, so "P = F(a)" is the notebook's definition.
What can be checked is the arithmetic of exponents: `√P / P^{1/6} = P^{1/3}`, with exponent
`1/2 − 1/6 = 1/3 > 0`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the identity behind the comparison of the two exponents).* -/
theorem example_iii {P : ℝ} (hP : 0 < P) :
    Real.sqrt P / P ^ ((1 : ℝ) / 6) = P ^ ((1 : ℝ) / 3) ∧ (1 : ℝ) / 6 < 1 / 2 := by
  refine ⟨?_, by norm_num⟩
  rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hP]
  norm_num

/-! ## 2. Self-contained entities (lines 2343–2405; pages 54, 55) -/

/-- **Notebook lines 2350–2352.** In the example `E = sin(e⁵ + i log(72/125))` the entities are
`e⁵, i, 2³, 3², 5³`: the arithmetic `72/125 = 2³·3²/5³`. -/
theorem example_entities : (72 : ℚ) / 125 = 2 ^ 3 * 3 ^ 2 / 5 ^ 3 := by norm_num

/-- The exponent of a prime `P` in another prime `p` is `1` if they are the same and `0` otherwise. -/
theorem exponent_prime_prime {P p : ℕ} (hP : P.Prime) (hp : p.Prime) :
    padicValRat P (p : ℚ) = if p = P then 1 else 0 := by
  have := Fact.mk hP
  have := Fact.mk hp
  split_ifs with h
  · rw [h, padicValRat.self hP.one_lt]
  · rw [padicValRat.of_nat, multiplicity_primes (fun hh => h hh.symm)]
    rfl

/-- **Notebook lines 2370–2376.** "If S = Pˣ, x ∈ Q, P ∈ Prime then P is called the generator of S. It is
denoted by G_S … Exponent of S is x which is denoted by E_S … Thus, S = (G_S)^{E_S}."

On the page "Prime" carries a star, with the footnote "π, e, i in other cases", and the example that
follows is "S₁ = 5^{3/2}, S₂ = 2⁵ … E_{S₁} = 3/2, E_{S₂} = 5": the exponents are fractions in general.

That the generator and the exponent of a self-contained entity are determined by it, for whole exponents:
if `pᵏ = qˡ` with `p`, `q` prime and `k ≠ 0`, then `p = q` and `k = l`. The notebook takes this for
granted; it is unique factorization.

*Faithfulness: STATEMENT ONLY (a definition on the page; that it is well defined is proved here, for whole
exponents).* -/
theorem generator_unique {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {k l : ℤ} (hk : k ≠ 0)
    (h : (p : ℚ) ^ k = (q : ℚ) ^ l) : p = q ∧ k = l := by
  have := Fact.mk hp
  have h1 : padicValRat p ((p : ℚ) ^ k) = padicValRat p ((q : ℚ) ^ l) := by rw [h]
  rw [padicValRat.zpow, padicValRat.zpow, padicValRat.self hp.one_lt, exponent_prime_prime hp hq,
    mul_one] at h1
  by_cases hqp : q = p
  · rw [ite_eq_left hqp, mul_one] at h1
    exact ⟨hqp.symm, h1⟩
  · rw [ite_eq_right hqp, mul_zero] at h1
    exact absurd h1 hk

/-- **Notebook lines 2378–2381, the exponent.** For a product `E = ∏ pᵉ⁽ᵖ⁾` over a finite set `s` of different
primes ("G_{Sᵢ} ≠ G_{Sⱼ}, if i ≠ j"; an entity `Pˣ` may have a negative exponent), the exponent of a generator
`P` in `E` is its own exponent `e(P)`. This is line 2381 as the page has it: "E_{Sᵢ} = ᴾE_E, in this case."

*Faithfulness: STATEMENT ONLY (no proof on the page).* -/
theorem exponent_of_generator {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (e : ℕ → ℤ) {P : ℕ} (hP : P ∈ s) :
    padicValRat P (∏ p ∈ s, (p : ℚ) ^ e p) = e P := by
  have hPp : P.Prime := hs P hP
  have := Fact.mk hPp
  have key : ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime) →
      padicValRat P (∏ p ∈ t, (p : ℚ) ^ e p) = if P ∈ t then e P else 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert p t hpt ih =>
      intro ht
      have hp : p.Prime := ht p (mem_insert_self p t)
      have ht' : ∀ p ∈ t, p.Prime := fun p hp => ht p (mem_insert_of_mem hp)
      have hne1 : ((p : ℚ) ^ e p) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      have hne2 : (∏ p ∈ t, (p : ℚ) ^ e p) ≠ 0 :=
        prod_ne_zero_iff.mpr fun r hr => zpow_ne_zero _ (by exact_mod_cast (ht' r hr).ne_zero)
      rw [prod_insert hpt, padicValRat.mul hne1 hne2, ih ht', padicValRat.zpow,
        exponent_prime_prime hPp hp]
      by_cases hpP : p = P
      · subst hpP
        simp [hpt]
      · have hPp' : P ≠ p := fun h => hpP h.symm
        simp [hpP, hPp']
  rw [key s hs, ite_eq_left hP]

/-- **Notebook lines 2378–2381, "Multiple theorem in terms of self contained entities and layers".** "If E =
S₁S₂S₃…S_m SL₁SL₂…SL_n and G_{Sᵢ} ≠ G_{Sⱼ}, if i ≠ j, then P = F(E) if G_{Sᵢ} = P for a certain value i in [1,
m] and E_{Sᵢ} > 0."

For whole exponents; it is "if and only if". ("Layers", the values of `sin`, `log`, … that may also stand
in `E`, are left out: the notebook does not say what their exponents are.)

*Faithfulness: STATEMENT ONLY (no proof on the page).* -/
theorem multiple_theorem_entities {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (e : ℕ → ℤ) {P : ℕ}
    (hP : P ∈ s) : 0 < padicValRat P (∏ p ∈ s, (p : ℚ) ^ e p) ↔ 0 < e P := by
  rw [exponent_of_generator hs e hP]

/-! ## 3. The "Exponent Rule (for all nos.)" (lines 2407–2483; pages 55 to 57) -/

/-- **Notebook lines 2408–2420 and Property 1 (lines 2432–2433).** "ᵃE_x … e = log_a(x/t₂)", where
`x = P₁^{b₁}…P_k^{b_k}·t₂` and `P₁, …, P_k` are the generators (primes) of `a`; "ᵃE_x = (1/log a)(ᴾ¹E_x log P₁ +
ᴾ²E_x log P₂ + … + ᴾⁿE_x log P_n)".

Defined by the formula of Property 1; that it is `log_a(x/t₂)` is `rpow_E` and `exists_coprime_part`. -/
noncomputable def E (a : ℕ) (x : ℚ) : ℝ :=
  (∑ p ∈ a.primeFactors, (padicValRat p x : ℝ) * Real.log p) / Real.log a

/-- **Notebook lines 2416–2420.** "ᵃE_x = e … ∴ t₂ = x/aᵉ, or, e = log_a(x/t₂)": `a` raised to the power
`ᵃE_x` is the part `P₁^{b₁}…P_k^{b_k}` of `x` made of the primes of `a`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the page's definition and its Property 1 are the same thing: the
logarithm of a product).* -/
theorem rpow_E {a : ℕ} (ha : 2 ≤ a) (x : ℚ) :
    (a : ℝ) ^ E a x = ∏ p ∈ a.primeFactors, (p : ℝ) ^ padicValRat p x := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hlog : Real.log a ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < a))).ne'
  rw [Real.rpow_def_of_pos ha0, E, mul_div_cancel₀ _ hlog, Real.exp_sum]
  refine prod_congr rfl fun p hp => ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos hp0, mul_comm]

/-- **Notebook lines 2418–2419.** "(t₂ → a) ∈ P … ∴ t₂ = x/aᵉ": `x` is `a^{ᵃE_x}` times a fraction `t₂` in
which no prime of `a` occurs.

*Faithfulness: FAITHFUL, DETAIL ADDED.* -/
theorem exists_coprime_part {a : ℕ} (ha : 2 ≤ a) {x : ℚ} (hx : x ≠ 0) :
    ∃ t : ℚ, t ≠ 0 ∧ (∀ P ∈ a.primeFactors, padicValRat P t = 0) ∧
      (x : ℝ) = (a : ℝ) ^ E a x * (t : ℝ) := by
  have hprime : ∀ p ∈ a.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hA : (∏ p ∈ a.primeFactors, (p : ℚ) ^ padicValRat p x) ≠ 0 :=
    prod_ne_zero_iff.mpr fun r hr => zpow_ne_zero _ (by exact_mod_cast (hprime r hr).ne_zero)
  refine ⟨x / ∏ p ∈ a.primeFactors, (p : ℚ) ^ padicValRat p x, div_ne_zero hx hA, ?_, ?_⟩
  · intro P hP
    have := Fact.mk (hprime P hP)
    rw [padicValRat.div hx hA, exponent_of_generator hprime (fun p => padicValRat p x) hP, sub_self]
  · rw [rpow_E ha]
    push_cast
    have hA' : (∏ p ∈ a.primeFactors, (p : ℝ) ^ padicValRat p x) ≠ 0 :=
      prod_ne_zero_iff.mpr fun r hr => zpow_ne_zero _ (by exact_mod_cast (hprime r hr).ne_zero)
    field_simp

/-- **Notebook lines 2424–2428.** "If a is prime, x = a^{b₁} t₂ (say) and a = a¹. ∴ ᵃE_x = log_a(x/t₂) =
log_a a^{b₁} = b₁. Since bᵢ ∈ Q, ᵃE_x ∈ Q if a is prime. But if a is not prime, ᵃE_x may not ∈ Q": for a prime
base the new exponent is the old one.

*Faithfulness: FAITHFUL.* -/
theorem E_prime {a : ℕ} (ha : a.Prime) (x : ℚ) : E a x = padicValRat a x := by
  have hlog : Real.log a ≠ 0 := (Real.log_pos (by exact_mod_cast ha.one_lt)).ne'
  rw [E, ha.primeFactors, sum_singleton, mul_div_cancel_right₀ _ hlog]

/-- **Notebook lines 2431–2441, Property 1.** "If P₁, P₂, P₃ … P_n are the generators of a which are also
the generators of x, then ᵃE_x = (1/log a)(ᴾ¹E_x log P₁ + ᴾ²E_x log P₂ + … + ᴾⁿE_x log P_n)."

*Faithfulness: FAITHFUL (it is the definition used here; the page derives it from `log_a(x/t₂)`, which is
`rpow_E`).* -/
theorem property_1 (a : ℕ) (x : ℚ) :
    E a x = 1 / Real.log a * ∑ p ∈ a.primeFactors, (padicValRat p x : ℝ) * Real.log p := by
  rw [E]
  ring

/-- **Notebook lines 2446–2454, Property 2.** "ᵃE_{x₁x₂} = ᵃE_{x₁} + ᵃE_{x₂}. Proof: … x₁x₂ =
P₁^{b₁+c₁}P₂^{b₂+c₂}…P_n^{b_n+c_n} t₂t₃ ∴ ᵃE_{x₁x₂} = log_a(x₁x₂/(t₂t₃)) = log_a(x₁/t₂) + log_a(x₂/t₃)."

*Faithfulness: FAITHFUL (the exponents of each generator add).* -/
theorem property_2 (a : ℕ) {x₁ x₂ : ℚ} (h1 : x₁ ≠ 0) (h2 : x₂ ≠ 0) :
    E a (x₁ * x₂) = E a x₁ + E a x₂ := by
  unfold E
  rw [← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  have := Fact.mk (Nat.prime_of_mem_primeFactors hp)
  rw [padicValRat.mul h1 h2]
  push_cast
  ring

/-- **Notebook line 2457, Corollary i).** "ᵃE_{x₁/x₂} = ᵃE_{x₁} − ᵃE_{x₂}."

*Faithfulness: FAITHFUL.* -/
theorem corollary_i (a : ℕ) {x₁ x₂ : ℚ} (h1 : x₁ ≠ 0) (h2 : x₂ ≠ 0) :
    E a (x₁ / x₂) = E a x₁ - E a x₂ := by
  have h := property_2 a (div_ne_zero h1 h2) h2
  rw [div_mul_cancel₀ _ h2] at h
  linarith

/-- **Notebook line 2458, Corollary ii).** "ᵃE_{xⁿ} = n ᵃE_x."

*Faithfulness: FAITHFUL.* -/
theorem corollary_ii (a : ℕ) (x : ℚ) (k : ℕ) : E a (x ^ k) = k * E a x := by
  unfold E
  rw [mul_div_assoc', mul_sum]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  have := Fact.mk (Nat.prime_of_mem_primeFactors hp)
  rw [padicValRat.pow]
  push_cast
  ring

/-- **Notebook line 2458, Corollary iii).** "ᵃE_{x₁} = ᵃE_{x₁t} (if a → t ∈ P)."

*Faithfulness: FAITHFUL.* -/
theorem corollary_iii (a : ℕ) {x t : ℚ} (hx : x ≠ 0) (ht : t ≠ 0)
    (hcop : ∀ p ∈ a.primeFactors, padicValRat p t = 0) : E a (x * t) = E a x := by
  rw [property_2 a hx ht]
  have h0 : E a t = 0 := by
    unfold E
    rw [sum_eq_zero fun p hp => by rw [hcop p hp]; simp, zero_div]
  rw [h0, add_zero]

/-- **Notebook lines 2459–2472, Property 3, first case, the page's proof.** "Obviously x₁ = a^{e₁}t₁,
(t₁, t₂ → a) ∈ P, x₂ = a^{e₂}t₂ ∴ x₁ + x₂ = a^{e₁}t₁ + a^{e₂}t₂ = a^{e₁}(t₁ + a^{e₂−e₁}t₂). Now e₁ < e₂ ⇒
e₂ − e₁ > 0 ∴ a = F(a^{e₂−e₁}t₂). But (a → t₁) ∈ P ∴ (a → (t₁ + a^{e₂−e₁}t₂)) ∈ P (∵ (a → m) ∈ P ⇒
(a → m + na) ∈ P)."

This argument is valid, for any `a`, **when the exponents `e₁`, `e₂` are whole numbers**: then
`x₁ + x₂ = a^{e₁}·t` with `t` coprime to `a`.

*Faithfulness: FAITHFUL (the page's steps, with whole exponents).* -/
theorem property_3_whole_exponents {a t₁ t₂ e₁ e₂ : ℕ} (ht1 : Nat.Coprime a t₁) (he : e₁ < e₂) :
    ∃ t, a ^ e₁ * t₁ + a ^ e₂ * t₂ = a ^ e₁ * t ∧ Nat.Coprime a t := by
  -- x₁ + x₂ = a^{e₁}(t₁ + a^{e₂−e₁} t₂)
  refine ⟨t₁ + a ^ (e₂ - e₁) * t₂, ?_, ?_⟩
  · have hpow : a ^ e₂ = a ^ e₁ * a ^ (e₂ - e₁) := by
      rw [← pow_add, Nat.add_sub_cancel' he.le]
    rw [hpow]
    ring
  · -- a = F(a^{e₂−e₁} t₂), so adding it to t₁ keeps the sum coprime to a
    obtain ⟨d, hd⟩ : a ∣ a ^ (e₂ - e₁) * t₂ :=
      Dvd.dvd.mul_right (dvd_pow_self a (by omega : e₂ - e₁ ≠ 0)) t₂
    rw [hd, Nat.Coprime, Nat.gcd_add_mul_left_right]
    exact ht1

/-- **Notebook lines 2479–2482, Property 3, second case.** "If e₁ = e₂, e₂ − e₁ = 0 ∴ x₁ + x₂ =
a^{e₁}(t₁ + t₂). We can't say whether (t₁ + t₂ → a) ∈ P or not. ∴ ᵃE_{x₁+x₂} ≥ e₁ = ᵃE_{x₁}."

*Faithfulness: FAITHFUL.* -/
theorem property_3_equal_exponents (a t₁ t₂ e : ℕ) : a ^ e ∣ a ^ e * t₁ + a ^ e * t₂ :=
  ⟨t₁ + t₂, by ring⟩

/-- **Notebook lines 2459–2460, Property 3 for a prime base.** "ᵃE_{x₁+x₂} = ᵃE_{x₁}, if ᵃE_{x₁} < ᵃE_{x₂};
≥ ᵃE_{x₁}, if ᵃE_{x₁} = ᵃE_{x₂}." True when `a` is prime.

Classical: the ultrametric property of the `p`-adic valuation.

*Faithfulness: CORRECTED. The page states it under the heading "Exponent Rule (for all nos.)", for any `a`
(`page56.jpg`); it is false for composite `a` (`property_3_fails_for_six`). For prime `a` it is true (here
from the library; the page's own argument for whole exponents is `property_3_whole_exponents`).* -/
theorem property_3_prime {a : ℕ} (ha : a.Prime) {x₁ x₂ : ℚ} (h1 : x₁ ≠ 0) (h2 : x₂ ≠ 0)
    (h12 : x₁ + x₂ ≠ 0) :
    (E a x₁ < E a x₂ → E a (x₁ + x₂) = E a x₁) ∧ (E a x₁ = E a x₂ → E a x₁ ≤ E a (x₁ + x₂)) := by
  have := Fact.mk ha
  rw [E_prime ha, E_prime ha, E_prime ha]
  constructor
  · intro h
    have h' : padicValRat a x₁ < padicValRat a x₂ := by exact_mod_cast h
    rw [padicValRat.add_eq_of_lt h12 h1 h2 h']
  · intro h
    have h' : padicValRat a x₁ = padicValRat a x₂ := by exact_mod_cast h
    have hmin := padicValRat.min_le_padicValRat_add (p := a) h12
    rw [h', min_self, ← h'] at hmin
    exact_mod_cast hmin

/-- The values of `⁶E_x` in terms of the exponents of 2 and 3. -/
theorem E_six (x : ℚ) :
    E 6 x = ((padicValRat 2 x : ℝ) * Real.log 2 + (padicValRat 3 x : ℝ) * Real.log 3) / Real.log 6 := by
  have h6 : Nat.primeFactors 6 = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    rfl
  rw [E, h6, sum_pair (by norm_num)]
  norm_num

/-- **Property 3 is false for a composite base.** With `a = 6`: `⁶E₂ = log 2/log 6 < ⁶E₄ = 2 log 2/log 6`,
but `⁶E_{2+4} = ⁶E₆ = 1`, which is not `⁶E₂`.

The step of the page's proof that fails is "a = F(a^{e₂−e₁} t₂)": here `a^{e₂−e₁} = 6^{log 2/log 6} = 2`,
which is not a multiple of 6. -/
theorem property_3_fails_for_six : E 6 2 < E 6 4 ∧ E 6 (2 + 4) = 1 ∧ E 6 2 < 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have v22 : padicValRat 2 (2 : ℚ) = 1 := by
    have := padicValRat.self (p := 2) (by norm_num)
    exact_mod_cast this
  have v33 : padicValRat 3 (3 : ℚ) = 1 := by
    have := padicValRat.self (p := 3) (by norm_num)
    exact_mod_cast this
  have v32 : padicValRat 3 (2 : ℚ) = 0 := by
    have := exponent_prime_prime Nat.prime_three Nat.prime_two
    simpa using this
  have v23 : padicValRat 2 (3 : ℚ) = 0 := by
    have := exponent_prime_prime Nat.prime_two Nat.prime_three
    simpa using this
  have v24 : padicValRat 2 (4 : ℚ) = 2 := by
    rw [show (4 : ℚ) = 2 * 2 by norm_num, padicValRat.mul (by norm_num) (by norm_num), v22]
    rfl
  have v34 : padicValRat 3 (4 : ℚ) = 0 := by
    rw [show (4 : ℚ) = 2 * 2 by norm_num, padicValRat.mul (by norm_num) (by norm_num), v32]
    rfl
  have v26 : padicValRat 2 ((2 : ℚ) + 4) = 1 := by
    rw [show (2 : ℚ) + 4 = 2 * 3 by norm_num, padicValRat.mul (by norm_num) (by norm_num), v22, v23]
    rfl
  have v36 : padicValRat 3 ((2 : ℚ) + 4) = 1 := by
    rw [show (2 : ℚ) + 4 = 2 * 3 by norm_num, padicValRat.mul (by norm_num) (by norm_num), v32, v33]
    rfl
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have l6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have l6pos : 0 < Real.log 6 := by rw [l6]; linarith
  rw [E_six, E_six, E_six, v22, v32, v24, v34, v26, v36]
  refine ⟨?_, ?_, ?_⟩
  · apply div_lt_div_of_pos_right _ l6pos
    push_cast
    linarith
  · push_cast
    rw [one_mul, one_mul, ← l6, div_self l6pos.ne']
  · rw [div_lt_one l6pos, l6]
    push_cast
    linarith

/-! ## 4. Highest common factor (lines 2485–2490; page 57) -/

/-- **Notebook lines 2485–2490.** "Let a = P₁^{a₁}P₂^{a₂}…P_n^{a_n} t₁, b = P₁^{b₁}P₂^{b₂}…P_n^{b_n} t₂ where
(t₁ → t₂) ∈ P. Then if Cᵢ = Min(aᵢ, bᵢ), for 1 ≤ i ≤ n, HCF(a, b) = P₁^{C₁}P₂^{C₂}…P_n^{C_n}": the exponent of
each prime in the HCF is the smaller of its exponents in `a` and in `b`.

*Faithfulness: STATEMENT ONLY (no proof on the page; from the library).* -/
theorem hcf_exponents {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (P : ℕ) :
    (Nat.gcd a b).factorization P = min (a.factorization P) (b.factorization P) := by
  rw [Nat.factorization_gcd ha hb]
  rfl

/-- An instance: `HCF(2³·3·5, 2·3²·7) = 2·3`. -/
theorem hcf_example : Nat.gcd (2 ^ 3 * 3 * 5) (2 * 3 ^ 2 * 7) = 2 * 3 := by decide

end Rediscovery.V3.Exponent2059
