import Mathlib

/-!
# Volume 3: "modifiable entities" and "remainder brackets" — the definitions

Notebook: `diary/volume_3/advanced_mathematics.md`.

* Lines 451–453, "Power of (−1)": the first modifiable entity, `⟨E⟩`.
* Lines 483–488 and 509–520: its "shortest positive value" `⟨E⟩_s` (`page11.jpg`, read).
* Lines 527–538, "Chapter 2 — Modifiable Entity. In Remainder Brackets!": the remainder bracket (`page12.jpg`,
  left-hand page, read).
* Lines 556, 584–591, 642–655: the shortest value, "meaningful" expressions, factors of rational numbers.

This file holds the definitions only, with the lemmas that say they are what the notebook says. The properties
the notebook lists are proved in `L0380_PowerOfMinusOne.lean` and `L0454_RemainderBrackets.lean`. The next file
of the notebook (line 774 onward, the rest of Chapter 2) imports this file.

## What the notebook defines

**Modifiable entity.** "Let E be an expression and k = (−1)^E. When we modify E so as to simplify it up, we can
denote E by ⟨E⟩. Thus ⟨E⟩ is a modifiable entity so that (−1)^⟨E⟩ remains same" (lines 452–453). And for
Chapter 2: "Let E be an expression and we've to simplify or modify E in such a way that its remainder on
division by a remains constant. Then the modifiable entity corresponding to E can be denoted by … △ₐ(E)"
(lines 533–534).

So a modifiable entity is an expression that may be replaced by any other expression, as long as a chosen
quantity computed from it (a power of `−1`; a remainder on division by `a`; the value of a periodic function)
does not change. In modern terms it is an **equivalence class**: `⟨E⟩` is the class of `E` modulo 2, and
`△ₐ(E)` is the class of `E` modulo `a` (the residue class). The "remainder bracket" `△ₐ( )` is the map that
sends a number to its residue class modulo `a`, that is, the canonical map `ℤ → ℤ/aℤ`. The "shortest positive
value" `△ₐₛ(E)` is the least non-negative residue, the notebook's `ᴱR_a`.

## Notation

| Notebook | Meaning | Lean |
|---|---|---|
| `ᵃR_b` | remainder of `a` on division by `b` | `a % b` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` (whole numbers); `RatFactor a b` (`b` a fraction) |
| `△ₐ(E) = △ₐ(E₁)` | `E` and `E₁` are the same modifiable entity in remainder brackets | `SameBracket a E E₁`; as objects, `bracket a E = bracket a E₁` |
| `△ₐₛ(E)` | the shortest positive value of `△ₐ(E)`, "equal to `ᴱR_a`" | `shortest a E` |
| `⟨E⟩ = ⟨E₁⟩` | the same power of `−1` | `SamePower E E₁`; as objects, `pm E = pm E₁` |
| `⟨E⟩_s` | the shortest positive value of `⟨E⟩`: `0` or `1` | `pmShortest E`; for real `E`, `pmShortestReal E` in `(−1, 1]` |
| "`f(△(E))` is meaningful" | the value does not change when the entity is modified | `Meaningful T f` |
| `△ₐ(E₁/E₂)` for a fraction | the bracket of a rational number | `SameBracketQ a E E₁`, `bracketQ a E` |
-/

namespace Rediscovery.V3.Modifiable

/-! ## The general notion: an expression modified by whole multiples of a fixed quantity -/

/-- **A modifiable entity, in general** (notebook lines 452–453, 533–534, 540, 590–591). `E` and `E₁` are the
same entity with respect to `T` when one is got from the other by adding a whole multiple of `T`:
"△(E) = △(E ± an), n ∈ Z". Here `T` is `2` for `⟨E⟩`, the constant `a` for remainder brackets, and the period
for a periodic function. `E` may be a whole number, a fraction, a real number or an angle.

Modern name: congruence modulo `T` in a commutative group (`sameEntity_iff_modEq`). -/
def SameEntity {α : Type*} [AddCommGroup α] (T E E₁ : α) : Prop := ∃ n : ℤ, E - E₁ = n • T

theorem SameEntity.refl {α : Type*} [AddCommGroup α] (T E : α) : SameEntity T E E :=
  ⟨0, by simp⟩

theorem SameEntity.symm {α : Type*} [AddCommGroup α] {T E E₁ : α} (h : SameEntity T E E₁) :
    SameEntity T E₁ E := by
  obtain ⟨n, hn⟩ := h
  exact ⟨-n, by rw [neg_smul, ← hn]; abel⟩

theorem SameEntity.trans {α : Type*} [AddCommGroup α] {T E E₁ E₂ : α} (h : SameEntity T E E₁)
    (h' : SameEntity T E₁ E₂) : SameEntity T E E₂ := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := h'
  exact ⟨n + m, by rw [add_smul, ← hn, ← hm]; abel⟩

/-- Bridge to the library: `SameEntity T E E₁` is congruence modulo `T`. -/
theorem sameEntity_iff_modEq {α : Type*} [AddCommGroup α] (T E E₁ : α) :
    SameEntity T E E₁ ↔ E₁ ≡ E [PMOD T] := by
  rw [AddCommGroup.modEq_iff_zsmul']
  rfl

/-- **The modifiable entity as an object:** the class of all expressions that `E` may be modified into.
Modern name: the coset of `E` in the quotient of the group by the whole multiples of `T`. -/
def entity {α : Type*} [AddCommGroup α] (T E : α) : α ⧸ AddSubgroup.zmultiples T :=
  (E : α ⧸ AddSubgroup.zmultiples T)

/-- Two expressions give the same object exactly when one can be modified into the other. -/
theorem entity_eq_iff {α : Type*} [AddCommGroup α] (T E E₁ : α) :
    entity T E = entity T E₁ ↔ SameEntity T E E₁ := by
  unfold entity SameEntity
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  constructor <;> rintro ⟨n, h⟩ <;> exact ⟨n, h.symm⟩

/-- **"Meaningful" (notebook lines 584–591, Remark 5).** "Expressions involving real no. and modifiable
entities make sense when their value remains constant when the entity is modified." `Meaningful T f` says
that `f(△(E))` makes sense: `f` gives the same value on every expression of the same entity.

Modern name: `f` is well defined on the classes, that is, it factors through the quotient. -/
def Meaningful {α β : Type*} [AddCommGroup α] (T : α) (f : α → β) : Prop :=
  ∀ E E₁ : α, SameEntity T E E₁ → f E = f E₁

/-- **Notebook lines 590–591.** "In general, if y = f(E) is a periodic function of period T then f(△(E)) is
meaningful." It holds both ways: meaningful is the same as periodic with period `T`. -/
theorem meaningful_iff_periodic {α β : Type*} [AddCommGroup α] (T : α) (f : α → β) :
    Meaningful T f ↔ Function.Periodic f T := by
  constructor
  · intro h x
    exact h (x + T) x ⟨1, by simp⟩
  · intro h E E₁ ⟨n, hn⟩
    have h2 := (h.zsmul n) E₁
    rw [← hn] at h2
    rw [← h2]
    congr 1
    abel

/-! ## Remainder brackets on whole numbers (Chapter 2, lines 527–538) -/

/-- **Notebook line 536, the definition.** "△ₐ(E) = △ₐ(E₁) ⟺ a = F(E − E₁) ⟺ ᴱR_a = ᴱ¹R_a": `E` and `E₁`
are the same modifiable entity in remainder brackets when `a` is a factor of `E − E₁`.

Modern name: `E ≡ E₁ (mod a)` (Gauss 1801). -/
def SameBracket (a : ℕ) (E E₁ : ℤ) : Prop := (a : ℤ) ∣ E - E₁

/-- **Notebook line 536, the second "⟺".** `a = F(E − E₁)` exactly when `E` and `E₁` leave the same
remainder on division by `a`. -/
theorem sameBracket_iff_emod (a : ℕ) (E E₁ : ℤ) : SameBracket a E E₁ ↔ E % a = E₁ % a := by
  unfold SameBracket
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.dvd_iff_emod_eq_zero]

/-- The remainder bracket is the general modifiable entity with `T = a`. -/
theorem sameBracket_iff_sameEntity (a : ℕ) (E E₁ : ℤ) :
    SameBracket a E E₁ ↔ SameEntity (a : ℤ) E E₁ := by
  unfold SameBracket SameEntity
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [hc, smul_eq_mul, mul_comm]⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [hn, smul_eq_mul, mul_comm]⟩

theorem SameBracket.refl (a : ℕ) (E : ℤ) : SameBracket a E E := by
  unfold SameBracket
  simp

theorem SameBracket.symm {a : ℕ} {E E₁ : ℤ} (h : SameBracket a E E₁) : SameBracket a E₁ E := by
  unfold SameBracket at *
  have : E₁ - E = -(E - E₁) := by ring
  rw [this]
  exact (dvd_neg).mpr h

theorem SameBracket.trans {a : ℕ} {E E₁ E₂ : ℤ} (h : SameBracket a E E₁) (h' : SameBracket a E₁ E₂) :
    SameBracket a E E₂ := by
  unfold SameBracket at *
  have : E - E₂ = (E - E₁) + (E₁ - E₂) := by ring
  rw [this]
  exact dvd_add h h'

/-- **The remainder bracket `△ₐ(E)` as an object:** the residue class of `E` modulo `a`. -/
def bracket (a : ℕ) (E : ℤ) : ZMod a := (E : ZMod a)

/-- `△ₐ(E) = △ₐ(E₁)` as objects is the notebook's relation `a = F(E − E₁)`. -/
theorem bracket_eq_iff (a : ℕ) (E E₁ : ℤ) : bracket a E = bracket a E₁ ↔ SameBracket a E E₁ := by
  unfold bracket SameBracket
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← dvd_neg]
  have : -(E₁ - E) = E - E₁ := by ring
  rw [this]

/-- **Notebook line 556 (Remark 1), `△ₐₛ(E)`.** "△ₐₛ(E) denotes the shortest positive value of △ₐ(E) and is
thus equal to ᴱR_a." Unlike the bracket, it is "not modifiable but a fixed value" (line 593). -/
def shortest (a : ℕ) (E : ℤ) : ℤ := E % a

/-- The shortest value is one of the expressions of the entity. -/
theorem sameBracket_shortest (a : ℕ) (E : ℤ) : SameBracket a E (shortest a E) := by
  rw [sameBracket_iff_emod]
  unfold shortest
  rw [Int.emod_emod_of_dvd _ (dvd_refl _)]

/-- "Shortest positive": it lies from `0` to `a − 1` (for `a > 0`). The notebook says "△ₐₛ(E) ∈ Z⁺" (line 573);
it can be `0`. -/
theorem shortest_nonneg {a : ℕ} (ha : 0 < a) (E : ℤ) : 0 ≤ shortest a E :=
  Int.emod_nonneg E (by exact_mod_cast ha.ne')

theorem shortest_lt {a : ℕ} (ha : 0 < a) (E : ℤ) : shortest a E < a :=
  Int.emod_lt_of_pos E (by exact_mod_cast ha)

/-- Two expressions are the same entity exactly when their shortest values are equal. -/
theorem shortest_eq_iff (a : ℕ) (E E₁ : ℤ) : shortest a E = shortest a E₁ ↔ SameBracket a E E₁ :=
  (sameBracket_iff_emod a E E₁).symm

/-- The shortest value is the only expression of the entity from `0` to `a − 1`. -/
theorem eq_shortest_of_sameBracket {a : ℕ} {E s : ℤ} (h0 : 0 ≤ s) (hs : s < a)
    (h : SameBracket a E s) : s = shortest a E := by
  have h1 := (sameBracket_iff_emod a E s).mp h
  unfold shortest
  rw [h1, Int.emod_eq_of_lt h0 hs]

/-! ## Factors of fractions, and remainder brackets of fractions (lines 534, 558–576, 602–655) -/

/-- **Notebook line 648, "Conditions" (ii).** "If a ∈ Z but b ∈ Q, then let b = p/q, q ≠ 0, then a = F(p)":
a whole number `a` is a factor of the fraction `b` when it is a factor of the numerator of `b` in lowest
terms. For a whole number `b` this is ordinary divisibility (`ratFactor_intCast`). -/
def RatFactor (a : ℤ) (b : ℚ) : Prop := a ∣ b.num

theorem ratFactor_intCast (a b : ℤ) : RatFactor a (b : ℚ) ↔ a ∣ b := by
  unfold RatFactor
  rw [Rat.num_intCast]

/-- A fraction `p/d` whose denominator `d` has no factor in common with `a` (it need not be in lowest
terms): `a` is a factor of it exactly when `a` is a factor of `p`. -/
theorem ratFactor_div_iff {a p d : ℤ} (hd : d ≠ 0) (hcop : IsCoprime a d) :
    RatFactor a ((p : ℚ) / d) ↔ a ∣ p := by
  unfold RatFactor
  set x : ℚ := (p : ℚ) / d with hx
  -- x.num * d = p * x.den
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have h1 : (x.num : ℚ) * d = p * x.den := by
    have h2 := Rat.mul_den_eq_num x
    rw [hx] at h2 ⊢
    rw [← h2]
    field_simp
  have h3 : x.num * d = p * x.den := by exact_mod_cast h1
  -- the denominator in lowest terms divides d, so it too has no factor in common with a
  have hden : (x.den : ℤ) ∣ d := by
    have := Rat.den_dvd p d
    rwa [Rat.divInt_eq_div] at this
  have hcop2 : IsCoprime a (x.den : ℤ) := hcop.of_isCoprime_of_dvd_right hden
  constructor
  · intro h
    have h4 : a ∣ p * x.den := by rw [← h3]; exact Dvd.dvd.mul_right h d
    exact hcop2.dvd_of_dvd_mul_right h4
  · intro h
    have h4 : a ∣ x.num * d := by rw [h3]; exact Dvd.dvd.mul_right h _
    exact hcop.dvd_of_dvd_mul_right h4

/-- **The remainder bracket for fractions** (notebook line 534, "E ∈ Q", with line 536): `△ₐ(E) = △ₐ(E₁)`
when `a` is a factor of the fraction `E − E₁`. -/
def SameBracketQ (a : ℕ) (E E₁ : ℚ) : Prop := RatFactor (a : ℤ) (E - E₁)

/-- For whole numbers the two definitions agree. -/
theorem sameBracketQ_intCast (a : ℕ) (E E₁ : ℤ) :
    SameBracketQ a (E : ℚ) (E₁ : ℚ) ↔ SameBracket a E E₁ := by
  unfold SameBracketQ SameBracket
  rw [← Int.cast_sub, ratFactor_intCast]

/-- **The bracket of a fraction as an object:** numerator times the inverse of the denominator, among the
residues modulo `a`. It is the right object only when the denominator has no factor in common with `a`; the
notebook finds this restriction itself (lines 602–636). -/
def bracketQ (a : ℕ) (E : ℚ) : ZMod a := (E.num : ZMod a) * ((E.den : ZMod a))⁻¹

theorem bracketQ_intCast (a : ℕ) (E : ℤ) : bracketQ a (E : ℚ) = bracket a E := by
  unfold bracketQ bracket
  simp

/-! ## The power of `−1`: `⟨E⟩` (lines 451–523) -/

/-- **Notebook lines 452–453 and 538.** `⟨E⟩ = ⟨E₁⟩`: the two expressions give the same power of `−1`. "It
is easy to see ⟨E⟩ is nothing but △₂(E)" (line 538), and that is how it is defined here;
`samePower_iff_zpow` shows it is the notebook's first definition. -/
def SamePower (E E₁ : ℤ) : Prop := SameBracket 2 E E₁

/-- **Notebook line 453.** "⟨E⟩ is a modifiable entity so that (−1)^⟨E⟩ remains same": `⟨E⟩ = ⟨E₁⟩` exactly
when `(−1)^E = (−1)^{E₁}`. -/
theorem samePower_iff_zpow (E E₁ : ℤ) : SamePower E E₁ ↔ (-1 : ℤˣ) ^ E = (-1 : ℤˣ) ^ E₁ := by
  unfold SamePower SameBracket
  constructor
  · rintro ⟨c, hc⟩
    have : E = E₁ + 2 * c := by push_cast at hc; linarith
    rw [this, zpow_add, zpow_mul]
    simp
  · intro h
    have h1 : (-1 : ℤˣ) ^ (E - E₁) = 1 := by
      rw [zpow_sub, h]
      simp
    have h2 : Even (E - E₁) := by
      by_contra hodd
      rw [Int.not_even_iff_odd] at hodd
      rw [hodd.neg_one_zpow] at h1
      exact absurd h1 (by decide)
    obtain ⟨c, hc⟩ := h2
    exact ⟨c, by push_cast; rw [hc]; ring⟩

/-- `⟨E⟩` as an object: the class of `E` modulo 2. -/
def pm (E : ℤ) : ZMod 2 := bracket 2 E

theorem pm_eq_iff (E E₁ : ℤ) : pm E = pm E₁ ↔ SamePower E E₁ := bracket_eq_iff 2 E E₁

/-- **Notebook lines 483–485, `⟨E⟩_s`.** "Shortest positive value of ⟨E⟩ is denoted by ⟨E⟩_s … If E is even,
⟨E⟩_s = 0; is odd, ⟨E⟩_s = 1." -/
def pmShortest (E : ℤ) : ℤ := shortest 2 E

/-- **Notebook lines 509–512, `⟨E⟩_s` for a real exponent.** "If E ∈ R … ⟨E⟩_s is defined as the value of ⟨E⟩
when −1 < ⟨E⟩ ≤ 1": the number in `(−1, 1]` that differs from `E` by an even whole number. -/
noncomputable def pmShortestReal (E : ℝ) : ℝ := toIocMod (two_pos : (0 : ℝ) < 2) (-1) E

theorem pmShortestReal_mem (E : ℝ) : pmShortestReal E ∈ Set.Ioc (-1 : ℝ) 1 := by
  have h := toIocMod_mem_Ioc (two_pos : (0 : ℝ) < 2) (-1) E
  rw [show (-1 : ℝ) + 2 = 1 by norm_num] at h
  exact h

/-- `⟨E⟩_s` is one of the expressions of the entity `⟨E⟩` (with `T = 2` among the real numbers). -/
theorem sameEntity_pmShortestReal (E : ℝ) : SameEntity (2 : ℝ) E (pmShortestReal E) :=
  ⟨toIocDiv (two_pos : (0 : ℝ) < 2) (-1) E, self_sub_toIocMod _ _ _⟩

end Rediscovery.V3.Modifiable
