import Mathlib
import Rediscovery.Volume1.Defs
import Rediscovery.Volume3.L0452_ModifiableEntityDefs

/-!
# Volume 3, lines 527–720: Chapter 2, "Modifiable Entity — In Remainder Brackets"

Notebook: `diary/volume_3/advanced_mathematics.md` lines 527–720.

The chapter defines the remainder bracket `△ₐ(E)`: the expression `E`, free to be modified in any way that
keeps its remainder on division by `a`. It lists five properties, then spends several pages finding out when a
*quotient* inside the bracket may be modified ("Is this always true. No. It is true only when (a, E₂) ∈ P"),
which leads it to sort "multiples" into integral, rational and algebraic, and to a remark on statements "whose
definition implements the theorem itself".

In modern terms: `△ₐ( )` is reduction modulo `a`; properties 1–5 say it respects sums, products and
polynomials; the long discussion finds that division modulo `a` is only possible by a number with no factor
in common with `a`.

The definitions are in `L0452_ModifiableEntityDefs.lean`.

| Notebook | Meaning | Lean |
|---|---|---|
| `△ₐ(E) = △ₐ(E₁)` | `a = F(E − E₁)` | `SameBracket a E E₁` (whole numbers), `SameBracketQ a E E₁` (fractions) |
| `△ₐ(△ₐ(E₁) + △ₐ(E₂))` | the inner brackets may be replaced by any of their expressions | hypotheses `SameBracket a E₁ E₁'`, … |
| `△ₐₛ(E)` | shortest positive value, `ᴱR_a` | `shortest a E` |
| `a = F(b)`, `b = M(a)` | `a` is a factor of `b`, `b` is a multiple of `a` | `a ∣ b`; `RatFactor a b` |
| `(a → b) ∈ P`, `(a, b) ∈ P` | `a` and `b` have no common factor | `IsCoprime a b` |
| `ᵇN_P` | the n-function of Volume 1 | `Rediscovery.V1.nFn b P` |
| `f(△(E))` is meaningful | | `Meaningful T f` |
-/

namespace Rediscovery.V3.RemainderBrackets

open Rediscovery.V3.Modifiable

/-! ## Properties 1–5 (lines 540–553) -/

/-- **Notebook line 540, property 1.** "△(E) = △(E ± an), n ∈ Z."

*Faithfulness: STATEMENT ONLY (listed without proof; immediate from the definition).* -/
theorem prop_1 (a : ℕ) (E n : ℤ) : SameBracket a E (E + a * n) ∧ SameBracket a E (E - a * n) := by
  unfold SameBracket
  exact ⟨⟨-n, by ring⟩, ⟨n, by ring⟩⟩

/-- **Notebook line 540, property 2.** "△(E) = △((an+1)E), n ∈ Z."

*Faithfulness: STATEMENT ONLY (listed without proof).* -/
theorem prop_2 (a : ℕ) (E n : ℤ) : SameBracket a E ((a * n + 1) * E) := by
  unfold SameBracket
  exact ⟨-(n * E), by ring⟩

/-- **Notebook line 540, property 3.** "△(E₁ ± E₂ ± … ± E_n) = △(△(E₁) ± △(E₂) ± … △(E_n))." Two terms.

*Faithfulness: STATEMENT ONLY (listed without proof).* -/
theorem prop_3 {a : ℕ} {E₁ E₁' E₂ E₂' : ℤ} (h₁ : SameBracket a E₁ E₁') (h₂ : SameBracket a E₂ E₂') :
    SameBracket a (E₁ + E₂) (E₁' + E₂') ∧ SameBracket a (E₁ - E₂) (E₁' - E₂') := by
  unfold SameBracket at *
  constructor
  · have : E₁ + E₂ - (E₁' + E₂') = (E₁ - E₁') + (E₂ - E₂') := by ring
    rw [this]
    exact dvd_add h₁ h₂
  · have : E₁ - E₂ - (E₁' - E₂') = (E₁ - E₁') - (E₂ - E₂') := by ring
    rw [this]
    exact dvd_sub h₁ h₂

/-- Property 3 for any finite number of terms. -/
theorem prop_3_sum {ι : Type*} (a : ℕ) (s : Finset ι) (E E' : ι → ℤ)
    (h : ∀ i ∈ s, SameBracket a (E i) (E' i)) : SameBracket a (∑ i ∈ s, E i) (∑ i ∈ s, E' i) := by
  unfold SameBracket at *
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum h

/-- **Notebook line 544, property 4, the numerator:** "△(E₁E₂…E_n) = △(△(E₁)△(E₂)…△(E_n))." Two factors.

*Faithfulness: STATEMENT ONLY (listed without proof).* -/
theorem prop_4_mul {a : ℕ} {E₁ E₁' E₂ E₂' : ℤ} (h₁ : SameBracket a E₁ E₁') (h₂ : SameBracket a E₂ E₂') :
    SameBracket a (E₁ * E₂) (E₁' * E₂') := by
  unfold SameBracket at *
  have : E₁ * E₂ - E₁' * E₂' = (E₁ - E₁') * E₂ + E₁' * (E₂ - E₂') := by ring
  rw [this]
  exact dvd_add (Dvd.dvd.mul_right h₁ _) (Dvd.dvd.mul_left h₂ _)

/-- Property 4 for a product of any finite number of factors. -/
theorem prop_4_prod {ι : Type*} (a : ℕ) (s : Finset ι) (E E' : ι → ℤ)
    (h : ∀ i ∈ s, SameBracket a (E i) (E' i)) : SameBracket a (∏ i ∈ s, E i) (∏ i ∈ s, E' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact SameBracket.refl a 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact prop_4_mul (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- **Notebook line 544, property 4 with a denominator, as stated: FALSE.** "△(E₁…E_n / E_{n+1}…E_{n+m})
= △(△(E₁)…△(E_n) / △(E_{n+1})…△(E_{n+m})) where (△ₛ(E_{n+1}), …, △ₛ(E_{n+m})) ≠ 0." With `a = 4`: `2/2` and
`6/2` have the same numerator bracket (`4 = F(6 − 2)`) and the same denominator, whose shortest value `2`
is not `0`; but the quotients `1` and `3` are different entities.

The notebook finds this itself, at lines 602–636. -/
theorem prop_4_div_as_stated_false :
    ∃ (a : ℕ) (E₁ E₁' E₂ : ℤ), shortest a E₂ ≠ 0 ∧ E₂ ∣ E₁ ∧ E₂ ∣ E₁' ∧ SameBracket a E₁ E₁' ∧
      ¬ SameBracket a (E₁ / E₂) (E₁' / E₂) := by
  refine ⟨4, 2, 6, 2, by decide, by norm_num, by norm_num, ?_, ?_⟩ <;>
    · unfold SameBracket
      norm_num

/-- **Property 4 with a denominator, with the notebook's own correction (lines 602–609, 619–621):** "Is
this always true. No. It is true only when (a, E₂) ∈ P." When the denominator has no factor in common with
`a` (and the divisions come out exactly), numerator and denominator may be modified separately.

*Faithfulness: CORRECTED. The condition is the notebook's later one. The notebook shows only that the
condition is needed (`prop_4_needs_coprime` below); that it is enough is proved here by cancelling `E₂`.* -/
theorem prop_4_div {a : ℕ} {E₁ E₁' E₂ E₂' : ℤ} (hcop : IsCoprime (a : ℤ) E₂) (hd : E₂ ∣ E₁)
    (hd' : E₂' ∣ E₁') (h₁ : SameBracket a E₁ E₁') (h₂ : SameBracket a E₂ E₂') :
    SameBracket a (E₁ / E₂) (E₁' / E₂') := by
  -- (E₁/E₂)·E₂ = E₁ and (E₁'/E₂')·E₂' = E₁' are the same entity
  have e1 : E₁ / E₂ * E₂ = E₁ := Int.ediv_mul_cancel hd
  have e2 : E₁' / E₂' * E₂' = E₁' := Int.ediv_mul_cancel hd'
  have h3 : SameBracket a (E₁' / E₂' * E₂) (E₁' / E₂' * E₂') := prop_4_mul (SameBracket.refl a _) h₂
  rw [e2] at h3
  have h4 : SameBracket a (E₁ / E₂ * E₂) (E₁' / E₂' * E₂) := by
    rw [e1]
    exact h₁.trans h3.symm
  -- so a = F((E₁/E₂ − E₁'/E₂')·E₂), and a has no factor in common with E₂
  unfold SameBracket at h4 ⊢
  have h5 : (a : ℤ) ∣ (E₁ / E₂ - E₁' / E₂') * E₂ := by
    have : (E₁ / E₂ - E₁' / E₂') * E₂ = E₁ / E₂ * E₂ - E₁' / E₂' * E₂ := by ring
    rw [this]
    exact h4
  exact hcop.dvd_of_dvd_mul_right h5

/-- **Notebook line 549, property 5.** "△(f(E)) = △(f(△(E))) if f(E) is an algebraic polynomial of E."

*Faithfulness: STATEMENT ONLY (listed without proof; it is `x − y ∣ f(x) − f(y)`).* -/
theorem prop_5 {a : ℕ} {E E' : ℤ} (f : Polynomial ℤ) (h : SameBracket a E E') :
    SameBracket a (f.eval E) (f.eval E') := by
  unfold SameBracket at *
  exact dvd_trans h (Polynomial.sub_dvd_eval_sub E E' f)

/-! ## Remarks 1–4 (lines 555–576) -/

/-- **Notebook line 556, Remark 1.** "△ₛ(E) denotes the shortest positive value of △(E) and is thus equal
to ᴱR_a": it is an expression of the same entity, lies from `0` to `a − 1`, and is the only such.

*Faithfulness: FAITHFUL (the definition, with the facts that make it one).* -/
theorem remark_1 {a : ℕ} (ha : 0 < a) (E : ℤ) :
    shortest a E = E % a ∧ SameBracket a E (shortest a E) ∧ 0 ≤ shortest a E ∧ shortest a E < a ∧
      ∀ s : ℤ, 0 ≤ s → s < a → SameBracket a E s → s = shortest a E :=
  ⟨rfl, sameBracket_shortest a E, shortest_nonneg ha E, shortest_lt ha E,
    fun _ h0 hs h => eq_shortest_of_sameBracket h0 hs h⟩

/-- **Notebook lines 558–563, Remark 2: the choice of `n`.** "By prop. (4) and (1), we can calculate
△(E₁/E₂) even when E₂ ≠ F(E₁) as △(E₁/E₂) = △((± an + E₁)/E₂) … We choose n such that now E₂ = F(E₁ + an)."
Such an `n` exists when `E₂` has no factor in common with `a`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the notebook says "we choose n"; that one exists is Bézout's
identity, from the library).* -/
theorem remark_2_exists {a : ℕ} {E₂ : ℤ} (hcop : IsCoprime (a : ℤ) E₂) (E₁ : ℤ) :
    ∃ n : ℤ, E₂ ∣ E₁ + a * n := by
  obtain ⟨u, v, huv⟩ := hcop
  -- u a + v E₂ = 1, so E₁ − E₁ u a = E₁ v E₂
  exact ⟨-(E₁ * u), ⟨E₁ * v, by linear_combination -E₁ * huv⟩⟩

/-- **Remark 2: the value is the bracket of the fraction, and does not depend on the choice of `n`.** If
`E₂` has no factor in common with `a`, the whole number `(E₁ + an)/E₂` is the same entity as the fraction
`E₁/E₂`, in the notebook's sense for fractions (`a` is a factor of the numerator of the difference).

*Faithfulness: CORRECTED. The notebook's condition is "if HCF(E₁, E₂) = HCF(a, E₂)", under which the value
depends on `n` (`remark_2_as_stated_false`); with "HCF(a, E₂) = 1", which the notebook reaches at line 630,
it is right.* -/
theorem remark_2 {a : ℕ} {E₁ E₂ n : ℤ} (hE₂ : E₂ ≠ 0) (hcop : IsCoprime (a : ℤ) E₂)
    (hn : E₂ ∣ E₁ + a * n) :
    SameBracketQ a ((E₁ : ℚ) / E₂) (((E₁ + a * n) / E₂ : ℤ) : ℚ) := by
  obtain ⟨c, hc⟩ := hn
  rw [hc, Int.mul_ediv_cancel_left c hE₂]
  unfold SameBracketQ
  have hq : (E₂ : ℚ) ≠ 0 := by exact_mod_cast hE₂
  have : (E₁ : ℚ) / E₂ - (c : ℚ) = ((E₁ - E₂ * c : ℤ) : ℚ) / E₂ := by
    push_cast
    field_simp
  rw [this, ratFactor_div_iff hE₂ hcop]
  exact ⟨-n, by linarith⟩

/-- Two choices of `n` give the same entity (when `E₂` has no factor in common with `a`). -/
theorem remark_2_unique {a : ℕ} {E₁ E₂ n n' : ℤ} (hcop : IsCoprime (a : ℤ) E₂)
    (hn : E₂ ∣ E₁ + a * n) (hn' : E₂ ∣ E₁ + a * n') :
    SameBracket a ((E₁ + a * n) / E₂) ((E₁ + a * n') / E₂) :=
  prop_4_div hcop hn hn' ⟨n - n', by ring⟩ (SameBracket.refl a E₂)

/-- **Remark 2 under the notebook's condition "HCF(E₁, E₂) = HCF(a, E₂)" fails.** `a = 4`, `E₁ = E₂ = 2`:
both highest common factors are `2`; `n = 0` gives `2/2 = 1` and `n = 1` gives `6/2 = 3`, different
entities. -/
theorem remark_2_as_stated_false :
    Int.gcd 2 2 = Int.gcd 4 2 ∧ (2 : ℤ) ∣ 2 + 4 * 0 ∧ (2 : ℤ) ∣ 2 + 4 * 1 ∧
      ¬ SameBracket 4 ((2 + 4 * 0) / 2) ((2 + 4 * 1) / 2) := by
  refine ⟨by decide, by norm_num, by norm_num, ?_⟩
  unfold SameBracket
  norm_num

/-- **Notebook lines 564–567 and 608.** "When a ≠ F(E₂), R.H.S = △(△ₛ(E₁ ± an)/△ₛ(E₂))": the numbers may
first be replaced by their remainders, because "HCF(a, E₂) = HCF(a, ᴱ²R_a)".

*Faithfulness: FAITHFUL (one step of Euclid's algorithm).* -/
theorem gcd_shortest (a : ℕ) (E₂ : ℤ) : Int.gcd a (shortest a E₂) = Int.gcd a E₂ := by
  unfold shortest
  rw [Int.emod_def]
  exact Int.gcd_sub_mul_left_right (a : ℤ) E₂ (E₂ / a)

/-- **Notebook line 569, Remark 3.** "By applying △( ) function both sides we can remove all the presence
of multiples of a and simplify; it is because △(an) = △(an − an) = 0 (By (1))."

*Faithfulness: FAITHFUL (property 1 with `E = an`).* -/
theorem remark_3 (a : ℕ) (n : ℤ) : SameBracket a (a * n) 0 := by
  have h := (prop_1 a (a * n) n).2
  rwa [sub_self] at h

/-- **Notebook lines 573–575, Remark 4.** "If in an eqⁿ we've △(E₁) = △(E₂/E₃) then we can write
△(E₁E₃) = △(E₂) and simplify." With the notebook's definition for fractions this step is always allowed.

*Faithfulness: STATEMENT ONLY. The notebook gives no proof; on the page the caution "But we must take care
that (a → E₃) ∈ P" is struck out, and it is right to strike it for this direction.* -/
theorem remark_4 {a : ℕ} {E₁ E₂ E₃ : ℤ} (hE₃ : E₃ ≠ 0)
    (h : SameBracketQ a (E₁ : ℚ) ((E₂ : ℚ) / E₃)) : SameBracket a (E₁ * E₃) E₂ := by
  unfold SameBracketQ RatFactor at h
  unfold SameBracket
  set x : ℚ := (E₁ : ℚ) - (E₂ : ℚ) / E₃ with hx
  have hq : (E₃ : ℚ) ≠ 0 := by exact_mod_cast hE₃
  -- x.num * E₃ = (E₁ E₃ − E₂) * x.den
  have h1 : (x.num : ℚ) * E₃ = ((E₁ * E₃ - E₂ : ℤ) : ℚ) * x.den := by
    have h2 := Rat.mul_den_eq_num x
    rw [← h2, hx]
    push_cast
    field_simp
  have h3 : x.num * E₃ = (E₁ * E₃ - E₂) * x.den := by exact_mod_cast h1
  -- the numerator and the denominator of x have no common factor
  have hcop : IsCoprime x.num (x.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact x.reduced
  -- so x.num is a factor of E₁E₃ − E₂
  have h4 : x.num ∣ E₁ * E₃ - E₂ :=
    hcop.dvd_of_dvd_mul_right ⟨E₃, h3.symm⟩
  exact dvd_trans h h4

/-- **Notebook lines 602–609: the converse of Remark 4.** "△(E₁) = △(E₂/E₃) ⇒ △(E₁E₃) = △(E₂). Is this
always true. No. It is true only when (a, E₃) ∈ P." What needs the condition is the step back, from
`△(E₁E₃) = △(E₂)` to `△(E₁) = △(E₂/E₃)`.

*Faithfulness: CORRECTED (the direction that needs the condition is the converse; see
`remark_4_converse_needs_coprime`).* -/
theorem remark_4_converse {a : ℕ} {E₁ E₂ E₃ : ℤ} (hE₃ : E₃ ≠ 0) (hcop : IsCoprime (a : ℤ) E₃)
    (h : SameBracket a (E₁ * E₃) E₂) : SameBracketQ a (E₁ : ℚ) ((E₂ : ℚ) / E₃) := by
  unfold SameBracketQ
  have hq : (E₃ : ℚ) ≠ 0 := by exact_mod_cast hE₃
  have : (E₁ : ℚ) - (E₂ : ℚ) / E₃ = ((E₁ * E₃ - E₂ : ℤ) : ℚ) / E₃ := by
    push_cast
    field_simp
  rw [this, ratFactor_div_iff hE₃ hcop]
  exact h

/-- Without the condition the converse fails: `a = 4`, `E₁ = 1`, `E₂ = 6`, `E₃ = 2`. `△(1·2) = △(6)`, but
`1 − 6/2 = −2` and `4` is not a factor of `−2`. -/
theorem remark_4_converse_needs_coprime :
    SameBracket 4 (1 * 2) 6 ∧ ¬ SameBracketQ 4 ((1 : ℤ) : ℚ) (((6 : ℤ) : ℚ) / ((2 : ℤ) : ℚ)) := by
  constructor
  · unfold SameBracket
    norm_num
  · unfold SameBracketQ RatFactor
    norm_num

/-! ## When may a quotient be modified? (lines 602–636) -/

/-- **Notebook lines 624–631.** "By property (4), we should've △(E₁/E₂) = △((E₁ + a)/E₂). But by definition,
a = F((E₁ + a)/E₂ − E₁/E₂) = F(a/E₂). This is true only if HCF(E₂, a) = 1. Hence it is proved."

`a` is a factor of the fraction `a/E₂` exactly when `E₂` has no factor in common with `a`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the notebook asserts "only if"; both directions are proved, from the
fraction in lowest terms).* -/
theorem ratFactor_self_div_iff {a : ℕ} (ha : 0 < a) {E₂ : ℤ} (hE₂ : E₂ ≠ 0) :
    RatFactor (a : ℤ) ((a : ℚ) / E₂) ↔ IsCoprime (a : ℤ) E₂ := by
  constructor
  · intro h
    unfold RatFactor at h
    set x : ℚ := (a : ℚ) / E₂ with hx
    have hq : (E₂ : ℚ) ≠ 0 := by exact_mod_cast hE₂
    have h1 : (x.num : ℚ) * E₂ = (a : ℚ) * x.den := by
      have h2 := Rat.mul_den_eq_num x
      rw [← h2, hx]
      field_simp
    have h3 : x.num * E₂ = (a : ℤ) * x.den := by exact_mod_cast h1
    obtain ⟨c, hc⟩ := h
    -- c E₂ = x.den
    have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
    have h4 : c * E₂ = x.den := by
      have : (a : ℤ) * (c * E₂) = (a : ℤ) * x.den := by rw [← h3, hc]; ring
      exact mul_left_cancel₀ ha0 this
    have hcop : IsCoprime x.num (x.den : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact x.reduced
    rw [hc, ← h4] at hcop
    exact (hcop.of_mul_left_left).of_mul_right_right
  · intro hcop
    have h := (ratFactor_div_iff (p := (a : ℤ)) hE₂ hcop).mpr (dvd_refl _)
    simpa using h

/-- **The same, as a statement about the bracket (lines 624–631):** `△(E₁/E₂) = △((E₁ + a)/E₂)` holds
exactly when `HCF(E₂, a) = 1`. So the numerator of a fraction may be modified only then. -/
theorem prop_4_needs_coprime {a : ℕ} (ha : 0 < a) {E₁ E₂ : ℤ} (hE₂ : E₂ ≠ 0) :
    SameBracketQ a (((E₁ + a : ℤ) : ℚ) / E₂) ((E₁ : ℚ) / E₂) ↔ IsCoprime (a : ℤ) E₂ := by
  unfold SameBracketQ
  have hq : (E₂ : ℚ) ≠ 0 := by exact_mod_cast hE₂
  have : ((E₁ + a : ℤ) : ℚ) / E₂ - (E₁ : ℚ) / E₂ = (a : ℚ) / E₂ := by
    push_cast
    field_simp
    ring
  rw [this]
  exact ratFactor_self_div_iff ha hE₂

/-- **Notebook lines 632–636, "in another way".** "let △(E₁/E₂) = △(E₁/(E₂ + a)) ∴ a = F(E₁/(E₂ + a) −
E₁/E₂) = F(−aE₁/(E₂(E₂ + a))) ∴ (E₂ → a) must ∈ P": the denominator may be modified when it has no factor in
common with `a`.

*Faithfulness: FAITHFUL for the direction proved (no common factor ⇒ the denominator may be modified). The
notebook states the other direction ("must"); it holds when `E₁` too has no factor in common with `a`, which
the notebook assumes at line 624, and is not proved here; `denominator_needs_coprime` is an example.* -/
theorem prop_4_denominator {a : ℕ} {E₁ E₂ : ℤ} (hE₂ : E₂ ≠ 0) (hE₂a : E₂ + a ≠ 0)
    (hcop : IsCoprime (a : ℤ) E₂) : SameBracketQ a ((E₁ : ℚ) / ((E₂ + a : ℤ) : ℚ)) ((E₁ : ℚ) / E₂) := by
  unfold SameBracketQ
  have hq : (E₂ : ℚ) ≠ 0 := by exact_mod_cast hE₂
  have hq' : ((E₂ + a : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hE₂a
  have : (E₁ : ℚ) / ((E₂ + a : ℤ) : ℚ) - (E₁ : ℚ) / E₂
      = ((-(a * E₁) : ℤ) : ℚ) / ((E₂ * (E₂ + a) : ℤ) : ℚ) := by
    push_cast at hq' ⊢
    field_simp
    ring
  rw [this]
  have hcop2 : IsCoprime (a : ℤ) (E₂ * (E₂ + a)) := by
    refine IsCoprime.mul_right hcop ?_
    have : IsCoprime (a : ℤ) (E₂ + a * 1) := hcop.add_mul_left_right 1
    simpa using this
  rw [ratFactor_div_iff (mul_ne_zero hE₂ hE₂a) hcop2]
  exact ⟨-E₁, by ring⟩

/-- With a common factor the denominator may not be modified: `a = 2`, `E₁ = 1`, `E₂ = 2`.
`1/4 − 1/2 = −1/4`, and `2` is not a factor of `−1`. -/
theorem denominator_needs_coprime :
    ¬ SameBracketQ 2 (((1 : ℤ) : ℚ) / ((2 + 2 : ℤ) : ℚ)) (((1 : ℤ) : ℚ) / ((2 : ℤ) : ℚ)) := by
  unfold SameBracketQ RatFactor
  norm_num

/-! ## Remark 5: which expressions with a modifiable entity make sense (lines 580–599) -/

/-- **Notebook lines 584–585.** "For e.g. (−1)^△(E) is meaningful. Since whatever happens to the mod.
entity, the value of expression remains same." (With `a = 2`; the same holds for any even `a`.)

*Faithfulness: FAITHFUL.* -/
theorem neg_one_pow_meaningful : Meaningful (2 : ℤ) (fun E : ℤ => (-1 : ℤˣ) ^ E) := by
  intro E E₁ h
  have h2 : SamePower E E₁ := (sameBracket_iff_sameEntity 2 E E₁).mpr h
  exact (samePower_iff_zpow E E₁).mp h2

/-- **Notebook lines 586–588.** "Similarly, if a = ᵇN_P (i.e. P = F(bᵃ − 1)) then (b^△(E)) R_P is meaningful
since whatever be the value of △(E), the value of expression remains constant": the remainder of `b^E` on
division by `P` depends only on the bracket of `E` to the modulus `ᵇN_P`, the n-function of Volume 1.

*Faithfulness: FAITHFUL, DETAIL ADDED (the reason, `b^{E₁ + a c} = b^{E₁} (bᵃ)^c`, is supplied; the
exponents are whole numbers `≥ 0`).* -/
theorem pow_mod_meaningful {P b : ℕ} (hP : P.Prime) (hb : ¬ P ∣ b) {E E₁ : ℕ}
    (h : SameBracket (Rediscovery.V1.nFn b P) E E₁) : b ^ E % P = b ^ E₁ % P := by
  have hone : b ^ Rediscovery.V1.nFn b P % P = 1 := Rediscovery.V1.pow_nFn_mod hP hb
  -- it is enough to treat E₁ ≤ E
  have key : ∀ x y : ℕ, y ≤ x → ((Rediscovery.V1.nFn b P : ℕ) : ℤ) ∣ (x : ℤ) - y →
      b ^ x % P = b ^ y % P := by
    intro x y hyx hdvd
    have h1 : ((Rediscovery.V1.nFn b P : ℕ) : ℤ) ∣ ((x - y : ℕ) : ℤ) := by
      rw [Nat.cast_sub hyx]
      exact hdvd
    obtain ⟨c, hc⟩ := Int.natCast_dvd_natCast.mp h1
    have hx : x = y + Rediscovery.V1.nFn b P * c := by omega
    rw [hx, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (b ^ Rediscovery.V1.nFn b P), hone, one_pow,
      Nat.mod_eq_of_lt hP.one_lt, mul_one, Nat.mod_mod]
  unfold SameBracket at h
  rcases le_total E₁ E with hle | hle
  · exact key E E₁ hle h
  · exact (key E₁ E hle (by rw [← dvd_neg]; simpa using h)).symm

/-- **Notebook line 589.** On the page: "Again, sin(b + △_2π(E)) is meaningful".

*Faithfulness: FAITHFUL (the sine has period 2π).* -/
theorem sin_meaningful (b : ℝ) : Meaningful (2 : ℝ) (fun E : ℝ => Real.sin (b + Real.pi * E)) := by
  rw [meaningful_iff_periodic]
  intro x
  have : b + Real.pi * (x + 2) = b + Real.pi * x + 2 * Real.pi := by ring
  simp only [this, Real.sin_add_two_pi]

/-- **Notebook lines 580–582.** "We cannot associate with a real no. with a modifiable entity, i.e. if
b ∈ R, then b^△(E), log_b △(E), sin(b + △(E)) etc. has no meaning." One instance: `sin(b + △₁(E))` with
`b = 0` takes different values on `0` and `1`, which are the same entity to the modulus 1.

*Faithfulness: STATEMENT ONLY (an example of the notebook's remark).* -/
theorem sin_not_meaningful : ¬ Meaningful (1 : ℝ) (fun E : ℝ => Real.sin (0 + E)) := by
  intro h
  have h1 := h 1 0 ⟨1, by simp⟩
  simp only [zero_add, Real.sin_zero] at h1
  have hpos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  linarith

/-! ## Periodic functions and the properties (line 642) -/

/-- **Notebook line 642.** "If f(E) is a periodic function of period T then f(△(E)) does not implement
property (4). In this case only prop 1, 2 and 3 are followed."

For a modifiable entity among the real numbers (whole multiples of the period `T` may be added) properties
1 and 3 hold; property 4 fails, as the notebook says; **property 2 fails too**, unlike what it says:
`(an + 1)E` differs from `E` by `a·nE`, a whole multiple of `a` only if `nE` is a whole number.

*Faithfulness: CORRECTED (property 2 is not followed).* -/
theorem periodic_props :
    -- property 1
    (∀ T E : ℝ, ∀ n : ℤ, SameEntity T E (E + T * n)) ∧
    -- property 3
    (∀ T E₁ E₁' E₂ E₂' : ℝ, SameEntity T E₁ E₁' → SameEntity T E₂ E₂' →
      SameEntity T (E₁ + E₂) (E₁' + E₂')) ∧
    -- property 2 fails: T = 1, n = 1, E = 1/2
    ¬ SameEntity (1 : ℝ) (1 / 2) ((1 * 1 + 1) * (1 / 2)) ∧
    -- property 4 fails: 1/2 and 3/2 are the same entity, but (1/2)(1/2) and (3/2)(1/2) are not
    (SameEntity (1 : ℝ) (1 / 2) (3 / 2) ∧ ¬ SameEntity (1 : ℝ) (1 / 2 * (1 / 2)) (3 / 2 * (1 / 2))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T E n
    exact ⟨-n, by rw [zsmul_eq_mul]; push_cast; ring⟩
  · rintro T E₁ E₁' E₂ E₂' ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨n + m, by rw [add_smul, ← hn, ← hm]; ring⟩
  · rintro ⟨n, hn⟩
    rw [zsmul_eq_mul, mul_one] at hn
    have h2 : (2 * n : ℝ) = -1 := by linarith
    have h3 : (2 * n : ℤ) = -1 := by exact_mod_cast h2
    omega
  · exact ⟨-1, by rw [zsmul_eq_mul]; norm_num⟩
  · rintro ⟨n, hn⟩
    rw [zsmul_eq_mul, mul_one] at hn
    have h2 : (2 * n : ℝ) = -1 := by linarith
    have h3 : (2 * n : ℤ) = -1 := by exact_mod_cast h2
    omega

/-! ## De Moivre's theorem with a modifiable angle (lines 662–666) -/

/-- **Notebook lines 662–666.** "In demorgan's theorem [De Moivre's is meant], cos(△_2π θ/n) + i sin(△_2π θ/n)
returns the nth roots of cos θ + i sin θ" (page; the triangle holds 2π): here the angle `θ` is a modifiable
entity with `T = 2π`, and every one of its expressions `θ + 2πk` gives an `n`-th root.

*Faithfulness: FAITHFUL (De Moivre's theorem and the period 2π).* -/
theorem de_moivre_roots {n : ℕ} (hn : 0 < n) (θ : ℝ) (k : ℤ) :
    (Complex.cos (((θ + 2 * Real.pi * k) / n : ℝ)) + Complex.sin (((θ + 2 * Real.pi * k) / n : ℝ))
      * Complex.I) ^ n = Complex.cos θ + Complex.sin θ * Complex.I := by
  rw [Complex.cos_add_sin_mul_I_pow]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h : (n : ℂ) * (((θ + 2 * Real.pi * k) / n : ℝ) : ℂ) = (θ : ℂ) + k * (2 * Real.pi) := by
    push_cast
    field_simp
  rw [h, Complex.cos_add_int_mul_two_pi, Complex.sin_add_int_mul_two_pi]

/-- …and every `n`-th root of `cos θ + i sin θ` is got this way. (Not stated separately in the notebook; it
is the word "returns the nth roots".) -/
theorem de_moivre_all_roots {n : ℕ} (hn : 0 < n) (θ : ℝ) {z : ℂ}
    (hz : z ^ n = Complex.cos θ + Complex.sin θ * Complex.I) :
    ∃ k : ℤ, z = Complex.cos (((θ + 2 * Real.pi * k) / n : ℝ))
      + Complex.sin (((θ + 2 * Real.pi * k) / n : ℝ)) * Complex.I := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← Complex.exp_mul_I] at hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hz
    exact Complex.exp_ne_zero _ hz.symm
  -- z = exp w, with |z| = 1
  have hw : Complex.exp (Complex.log z) = z := Complex.exp_log hz0
  rw [← hw, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int] at hz
  obtain ⟨k, hk⟩ := hz
  refine ⟨k, ?_⟩
  rw [← Complex.exp_mul_I, ← hw]
  congr 1
  have : Complex.log z = ((θ : ℂ) * Complex.I + k * (2 * Real.pi * Complex.I)) / n := by
    field_simp
    linear_combination hk
  rw [this]
  push_cast
  field_simp

/-! ## Three kinds of multiples (lines 646–655, 671–701) -/

/-- **Notebook lines 672 and 683.** "Integral multiples — If b is an IM of a then a, b ∈ Z and b/a ∈ Z …
18 is an IM of 3, 2, 6."

*Faithfulness: FAITHFUL (a check of the example).* -/
theorem im_examples : (3 : ℤ) ∣ 18 ∧ (2 : ℤ) ∣ 18 ∧ (6 : ℤ) ∣ 18 := by decide

/-- **Notebook lines 674 and 684–686.** "Rational multiples … (a) 3/4 is a RM of 3 (b) 3 is a RM of 3/4.
Note that 3/(3/4) = 4 ∈ Z but 3 is not IM of 3/4 because according to prop. of I.M both (a, b) ∈ Z."

`b` is a rational multiple of `a` when `b/a` is a fraction; the two examples, and the quotient `4`.

*Faithfulness: FAITHFUL (a check of the examples).* -/
theorem rm_examples : (3 / 4 : ℚ) = (1 / 4 : ℚ) * 3 ∧ (3 : ℚ) = 4 * (3 / 4) ∧ (3 : ℚ) / (3 / 4) = 4 := by
  norm_num

/-- **Notebook line 651, "Conditions" (iii).** "If a = p/q, q ≠ 0, then p = F(bq)": if the whole number `b`
is a whole multiple of the fraction `p/q`, then `p` is a factor of `bq`.

*Faithfulness: STATEMENT ONLY (no proof in the notebook).* -/
theorem condition_iii {p q b n : ℤ} (hq : q ≠ 0) (h : (b : ℚ) = n * ((p : ℚ) / q)) : p ∣ b * q := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have h1 : (b : ℚ) * q = n * p := by
    rw [h]
    field_simp
  have h2 : b * q = n * p := by exact_mod_cast h1
  exact ⟨n, by rw [h2]; ring⟩

/-- **Notebook line 651, "Conditions" (iv).** "If a ∈ (R − Q), then b ∈ (R − Q) … and b/a ∈ Q": a non-zero
whole multiple of an irrational number is irrational.

*Faithfulness: STATEMENT ONLY. (On the page "and b/a ∈ Q" is struck out; what is left is "then b ∈ (R − Q)
and HCF(a/b, a) = 1".)* -/
theorem condition_iv {a : ℝ} (ha : Irrational a) {n : ℤ} (hn : n ≠ 0) : Irrational (n * a) :=
  ha.intCast_mul hn

/-- **Notebook lines 676 and 688.** "Algebraic multiples … x²(x+1)(x+2) is an AM of x, x(x+1), x(x+2)."

*Faithfulness: FAITHFUL (a check of the example, among polynomials with whole coefficients).* -/
theorem am_examples :
    let x : Polynomial ℤ := Polynomial.X
    x ∣ x ^ 2 * (x + 1) * (x + 2) ∧ x * (x + 1) ∣ x ^ 2 * (x + 1) * (x + 2) ∧
      x * (x + 2) ∣ x ^ 2 * (x + 1) * (x + 2) := by
  intro x
  exact ⟨⟨x * (x + 1) * (x + 2), by ring⟩, ⟨x * (x + 2), by ring⟩, ⟨x * (x + 1), by ring⟩⟩

/-- **Notebook lines 689–690.** "x(x+1) is an AM of x/8. In (b), x(x+1) = (x/8) · 8(x+1)."

*Faithfulness: FAITHFUL.* -/
theorem am_example_b :
    let x : Polynomial ℚ := Polynomial.X
    x * (x + 1) = (Polynomial.C (1 / 8) * x) * (Polynomial.C 8 * (x + 1)) := by
  intro x
  have h : (Polynomial.C (1 / 8 : ℚ)) * Polynomial.C 8 = 1 := by
    rw [← Polynomial.C_mul]
    norm_num
  calc x * (x + 1) = (Polynomial.C (1 / 8 : ℚ) * Polynomial.C 8) * (x * (x + 1)) := by rw [h, one_mul]
    _ = (Polynomial.C (1 / 8) * x) * (Polynomial.C 8 * (x + 1)) := by ring

/-- **Notebook line 693.** "But x(x+1) is ≠ AM of 8x": among polynomials with whole coefficients, `8x` is
not a factor of `x(x+1)` (put `x = 1`: `8` would be a factor of `2`).

*Faithfulness: STATEMENT ONLY. The notebook's reason: "because 8/(x+1) has a factor 8 in
common to 8x" (writing `x(x+1) = 8x ÷ (8/(x+1))`).* -/
theorem am_example_not :
    ¬ ((Polynomial.C 8 * Polynomial.X : Polynomial ℤ) ∣ Polynomial.X * (Polynomial.X + 1)) := by
  rintro ⟨g, hg⟩
  have h := congrArg (Polynomial.eval 1) hg
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_C] at h
  omega

/-! ## "Recursive statements" (lines 703–720) -/

/-- **Notebook lines 714–716, statement P.** "A no. is odd only if all its integral factors are odd."

The notebook calls it a "recursive statement" (the condition for a number to be odd is put in terms of
oddness itself). As a statement about whole numbers it is true, both ways.

*Faithfulness: STATEMENT ONLY (given as an example, without proof).* -/
theorem statement_P (n : ℤ) : Odd n ↔ ∀ d : ℤ, d ∣ n → Odd d := by
  constructor
  · rintro hn d ⟨c, rfl⟩
    exact (Int.odd_mul.mp hn).1
  · intro h
    exact h n (dvd_refl n)

/-- **Notebook line 717, statement Q.** "A no. is even if at least one of its IFs is even."

*Faithfulness: STATEMENT ONLY.* -/
theorem statement_Q (n : ℤ) : Even n ↔ ∃ d : ℤ, d ∣ n ∧ Even d := by
  constructor
  · intro h
    exact ⟨n, dvd_refl n, h⟩
  · rintro ⟨d, ⟨c, rfl⟩, hd⟩
    exact hd.mul_right c

end Rediscovery.V3.RemainderBrackets
