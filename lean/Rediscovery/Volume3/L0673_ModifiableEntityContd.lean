import Mathlib
import Rediscovery.Volume1.Defs
import Rediscovery.Volume3.L0452_ModifiableEntityDefs
import Rediscovery.Volume3.L0454_RemainderBrackets
import Rediscovery.Volume3.L0624_NFunctionCounts

/-!
# Volume 3, lines 780–999: Chapter 2 continued. Complex factors, roots inside the bracket, the "general
factor theorem", the remainder of a complex number, and whole-number equivalents of `√−1` and of `√x`

Notebook: `diary/volume_3/advanced_mathematics.md` lines 780–999.

The passage goes on from "Factor theorem on Complex no. system" (line 772, previous file). It
* takes a real factor `x` of a complex number `y` (673–682);
* puts roots inside the remainder bracket: an `n`-th root of 1 modulo `P` through De Moivre's theorem
  (684–700) and an `n`-th root of `m` by adding a multiple of `P` to `m` (702–707);
* names the "instances" of a modifiable entity (709–711);
* tries to prove that a factor `c ≠ 1` of `a` has `△ₐ(c) = △ₐ(0)`, and from it a "general factor theorem"
  (713–737, 781–801). **The first claim is false** and the notebook then restricts itself to prime moduli;
* finds the remainder of a complex number on division by a real one (742–779);
* corrects the claim of line 774 ("the converse is not true", 803–811) and finds the two whole-number
  equivalents `±m` of `i` modulo a prime `P` with `P = F(m² + 1)` (813–838), and `±y` of `√x` (843–851);
* counts the values of `△(ⁿ√a)` and of the "integer equivalents" of an expression (853–855).

In modern terms: `△_P` of an expression with `i` or a surd in it is the image of the expression under a
ring homomorphism into the whole numbers modulo `P`, got by sending `i` to a square root `m` of `−1`
modulo `P` (or the surd to a root of its equation modulo `P`). There are as many such maps as there are
roots: the notebook calls each choice a "phase" (next file).

| Notebook | Meaning | Lean |
|---|---|---|
| `x = F(y)` | `x` is a factor of `y` | `x ∣ y` |
| `△ₐ(E) = △ₐ(E₁)` | the same modifiable entity in remainder brackets | `SameBracket a E E₁` |
| `△ₐ` | short for `△ₐ(0)`: "the set of multiples of `a`" | `SameBracket a · 0` |
| `△ₐₛ(E)` | shortest positive value | `shortest a E` |
| `I_n(E)_a` | an instance of `△ₐ(E)`: one of its values | `IsInstance a E v` |
| `ᵐN_P` | the n-function of Volume 1 | `Rediscovery.V1.nFn m P` |
| `a + ib` with `a, b` whole | a complex whole number | `(⟨a, b⟩ : GaussianInt)` |
| `|y|²` for `y = a + ib` | | `Zsqrtd.norm y` (`= a² + b²`) |
| `△_P(i) = △_P(±m)` | `m` is a whole-number equivalent of `i` | hypothesis `(P : ℤ) ∣ m ^ 2 + 1` |
| `P = F(a ⊕ ib)` (`⊕` is the notebook's `±`) | `a + ib` or `a − ib` is a multiple of `P` once `i` is replaced by `m` | `(P : ℤ) ∣ a + m * b ∨ (P : ℤ) ∣ a - m * b` |
-/

namespace Rediscovery.V3.Modifiable

open Rediscovery.V3.RemainderBrackets

/-! ## A real factor of a complex number (lines 780–786; `page18.jpg`, left) -/

/-- **Notebook lines 780–781.** "Now let x ∈ R. ∴ x = |x|. ∴ If y ∈ C, and x = F(y) then x = F(|y|)."

For a whole number `x` and a complex whole number `y`: `x²` is a factor of `|y|²`. (`|y|` itself is the
square root of a whole number, so "x = F(|y|)" is read through the squares.)

*Faithfulness: FAITHFUL, DETAIL ADDED (the notebook cites its "factor theorem" of line 774; the proof is
`y = x·c ⟹ |y|² = x²·|c|²`).* -/
theorem real_factor_norm {x : ℤ} {y : GaussianInt} (h : (x : GaussianInt) ∣ y) :
    x ^ 2 ∣ Zsqrtd.norm y := by
  obtain ⟨c, rfl⟩ := h
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_intCast]
  exact ⟨Zsqrtd.norm c, by ring⟩

/-- When `|y|` is a whole number `m`, `x = F(|y|)` holds as it stands. -/
theorem real_factor_abs {x m : ℤ} {y : GaussianInt} (h : (x : GaussianInt) ∣ y)
    (hm : Zsqrtd.norm y = m ^ 2) : x ∣ m := by
  have h1 := real_factor_norm h
  rw [hm] at h1
  exact (Int.pow_dvd_pow_iff two_ne_zero).mp h1

/-- **Notebook lines 782–786.** "or x = F(y − |y|). Similarly, x = F(yA + B|y|) where HCF(x, 1/A) = 1 and
HCF(x, 1/B) = 1." A factor of `y` and of `|y|` is a factor of their difference and of every combination
`yA + B|y|`. Stated in any commutative ring that holds `y`, `|y|`, `A` and `B`.

(The conditions on `A` and `B` say that they may be fractions whose denominators have no factor in common
with `x`; here `A` and `B` are taken in the ring.)

*Faithfulness: FAITHFUL.* -/
theorem real_factor_combination {R : Type*} [CommRing R] {x y m : R} (hy : x ∣ y) (hm : x ∣ m) :
    x ∣ y - m ∧ ∀ A B : R, x ∣ y * A + B * m :=
  ⟨dvd_sub hy hm, fun A B => dvd_add (Dvd.dvd.mul_right hy A) (Dvd.dvd.mul_left hm B)⟩

/-! ## Roots inside the bracket (lines 788–817; `page18.jpg`) -/

/-- **Notebook lines 790–793, as on the page.** "(1) △_P m^{N/n}, where N = ᵐN_P and n = F(N)
= △_P (m^N)^{1/n} = △_P(△_P(m^N))^{1/n} (By prop. (5)) = △_P(△_P(1))^{1/n}."

The whole number `x = m^{N/n}` is an `n`-th root of 1 modulo `P`: `xⁿ = m^N` leaves remainder 1.

*Faithfulness: FAITHFUL (`(m^{N/n})ⁿ = m^N`, and `m^N` leaves remainder 1 by the definition of the
n-function).* -/
theorem root_of_one_from_nFn {P m n : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m)
    (hn : n ∣ Rediscovery.V1.nFn m P) : (m ^ (Rediscovery.V1.nFn m P / n)) ^ n % P = 1 := by
  rw [← pow_mul, Nat.div_mul_cancel hn]
  exact Rediscovery.V1.pow_nFn_mod hP hm

/-- **Notebook lines 797–801.** "∴ P = F(x − cos(△/n) + i sin(△/n)) = F((x − cos(△/n))² + sin²(△/n))" and
line 809, "∴ P = F(x² − 2x cos(△/n) + 1)": the squared modulus of `x − (cos φ + i sin φ)`.

*Faithfulness: FAITHFUL (the algebra of the step; `c² + s² = 1`).* -/
theorem modulus_step {K : Type*} [CommRing K] (x c s : K) (h : c ^ 2 + s ^ 2 = 1) :
    (x - c) ^ 2 + s ^ 2 = x ^ 2 - 2 * x * c + 1 := by
  linear_combination h

/-- **Notebook line 809.** "P = F(x² − 2x cos(△/n) + 1) ⟹ △_P(cos(△/n)) = △_P((x²+1)/2x)."

Among the whole numbers modulo an odd prime (any field in which `2 ≠ 0`): `x² − 2xc + 1 = 0` exactly when
`c = (x² + 1)/(2x)`.

*Faithfulness: FAITHFUL (solving for the cosine; the page has "⟹", and it holds both ways).* -/
theorem cos_equivalent_iff {K : Type*} [Field K] {x c : K} (hx : x ≠ 0) (h2 : (2 : K) ≠ 0) :
    x ^ 2 - 2 * x * c + 1 = 0 ↔ c = (x ^ 2 + 1) / (2 * x) := by
  have h2x : (2 * x) ≠ 0 := mul_ne_zero h2 hx
  rw [eq_div_iff h2x]
  constructor
  · intro h
    linear_combination -h
  · intro h
    linear_combination -h

open Polynomial in
/-- The polynomial `T_n` with `T_n(cos φ) = cos nφ` (Chebyshev's) takes the value `(xⁿ + yⁿ)/2` at
`(x + y)/2` when `xy = 1`. A helper for the next result; not in the notebook. -/
theorem chebyshev_half_sum {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {x y : K} (hxy : x * y = 1)
    (n : ℕ) : (Chebyshev.T K n).eval ((x + y) / 2) = (x ^ n + y ^ n) / 2 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [Nat.cast_zero, Chebyshev.T_zero, eval_one, pow_zero]
    field_simp
    norm_num
  | one =>
    simp only [Nat.cast_one, Chebyshev.T_one, eval_X, pow_one]
  | more n ih0 ih1 =>
    have hc : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
    have hc1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [hc1] at ih1
    rw [hc, Chebyshev.T_add_two]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, ih0, ih1]
    have e : 2 * ((x + y) / 2) = x + y := by field_simp
    rw [e]
    linear_combination (x ^ n + y ^ n) / 2 * hxy

open Polynomial in
/-- **Notebook lines 794–809: what the passage finds.** "= △_P(△_P(cos △_{2π}(0) + i sin △_{2π}(0)))^{1/n}
= △_P(cos(△_{2π}(0)/n) + i sin(△_{2π}(0)/n)) = △_P(x) where x ∈ Z and x = (m^{N/n}) R_P … ⟹
△_P(cos(△_{2π}/n)) = △_P((x²+1)/2x)."

Read as: if `x` is an `n`-th root of 1 modulo `P`, then the residue `(x² + 1)/(2x)` is a "value of
`cos(2πk/n)` modulo `P`". Made exact here: `c = (x² + 1)/(2x)` satisfies `T_n(c) = 1`, the equation whose
real solutions are the numbers `cos(2πk/n)` (`cos_two_pi_div_chebyshev`).

The notebook comes back to this at line 4711 ("Chapter 2 (contd.)", another file): "We already know
that if ᵐN_P = n then ((m²+1)/2m) ≡ cos(2πk/n) (mod P)", and puts it into its expansion of `cos nx`, which
is this equation.

*Faithfulness: STATEMENT ONLY. The notebook applies property 5 (which is about polynomials) to an `n`-th
root and takes remainders of complex numbers, without saying what that means; the statement as read here
is proved by other means (the recurrence of `T_n`).* -/
theorem cos_equivalent_of_root_of_one {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {x : K} {n : ℕ}
    (hxn : x ^ n = 1) (hn : n ≠ 0) : (Chebyshev.T K n).eval ((x ^ 2 + 1) / (2 * x)) = 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hn] at hxn
    exact zero_ne_one hxn
  have e : (x ^ 2 + 1) / (2 * x) = (x + x⁻¹) / 2 := by
    field_simp
  rw [e, chebyshev_half_sum h2 (mul_inv_cancel₀ hx), inv_pow, hxn, inv_one]
  field_simp
  norm_num

open Polynomial in
/-- The real numbers `cos(2πk/n)` satisfy the same equation `T_n(c) = 1`. -/
theorem cos_two_pi_div_chebyshev {n : ℕ} (hn : n ≠ 0) (k : ℤ) :
    (Chebyshev.T ℝ n).eval (Real.cos (2 * Real.pi * k / n)) = 1 := by
  rw [Chebyshev.T_real_cos]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have e : ((n : ℤ) : ℝ) * (2 * Real.pi * k / n) = k * (2 * Real.pi) := by
    push_cast
    field_simp
  rw [e, Real.cos_int_mul_two_pi]

/-- **Notebook lines 812–817.** "(2) △_P m^{1/n} where n ∈ Z = △_P(△_P(m))^{1/n} (By prop. (5))
= △_P(m + Pq)^{1/n} such that (m + Pq)^{1/n} ∈ Z ∴ P = F(m^{1/n}) implies P = F((m + Pq)^{1/n}) when
R.H.S ∈ Z."

To find an `n`-th root of `m` in the bracket, add a multiple of `P` to `m` until it is a perfect `n`-th
power `yⁿ`; then `y` stands for `m^{1/n}`: `yⁿ` and `m` are the same entity.

*Faithfulness: FAITHFUL (the content of the rule; that such a `q` exists is not claimed, and for some `m`
none does).* -/
theorem root_by_adding_multiple (P : ℕ) {m q y : ℤ} {n : ℕ} (h : y ^ n = m + P * q) :
    SameBracket P (y ^ n) m := by
  unfold SameBracket
  exact ⟨q, by rw [h]; ring⟩

/-! ## Instances of a modifiable entity (lines 819–822; `page18.jpg`, right) -/

/-- **Notebook lines 820–822.** "Since △ₐ(E) is a modifiable entity it returns not a single value but a
set of infinite values. One such value under consideration is called the instance of mod. entity …
denoted by I_n(E)_a."

Modern name: a representative of the residue class. -/
def IsInstance (a : ℕ) (E v : ℤ) : Prop := SameBracket a E v

/-- **Notebook line 820.** "Obviously △ₐₛ(E) is an instance."

*Faithfulness: FAITHFUL.* -/
theorem shortest_isInstance (a : ℕ) (E : ℤ) : IsInstance a E (shortest a E) :=
  sameBracket_shortest a E

/-- **Notebook line 820.** "it returns not a single value but a set of infinite values."

*Faithfulness: FAITHFUL, DETAIL ADDED (the values `E + an` are all different).* -/
theorem instances_infinite {a : ℕ} (ha : 0 < a) (E : ℤ) : {v : ℤ | IsInstance a E v}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℤ => E + a * n) ?_ ?_
  · intro n n' h
    have h1 : (a : ℤ) * n = a * n' := by simpa using h
    exact mul_left_cancel₀ (by exact_mod_cast ha.ne') h1
  · intro n
    exact (prop_1 a E n).1

/-! ## "Factor theorem and mod-entity" (lines 824–852 and 906–931; `page18.jpg`–`page20.jpg`) -/

/-- **Notebook lines 825–831.** "We already know, that if a = F(b) it implies △ₐₛ(b) = 0 or,
△ₐ(b) = △ₐ(0) = △ₐ. ∴ △ₐ represents the set of multiples of a."

*Faithfulness: FAITHFUL (both are the definition of line 536).* -/
theorem factor_iff_bracket_zero (a : ℕ) (b : ℤ) :
    ((a : ℤ) ∣ b ↔ shortest a b = 0) ∧ ((a : ℤ) ∣ b ↔ SameBracket a b 0) := by
  constructor
  · unfold shortest
    exact Int.dvd_iff_emod_eq_zero
  · unfold SameBracket
    rw [sub_zero]

/-- **Notebook lines 832–838, as stated: FALSE.** "Now we shall prove that if c = F(a) then △ₐ(c) = △ₐ,
if c ≠ 1." With `a = 4`, `c = 2`: `2` is a factor of `4` and is not `1`, but `4` is not a factor of `2`,
so `△₄(2) ≠ △₄(0)`. (This is the smallest `a` for which it fails: for a prime `a` the only factors are 1
and `a`.) -/
theorem factor_bracket_as_stated_false :
    ∃ (a : ℕ) (c : ℤ), c ∣ (a : ℤ) ∧ c ≠ 1 ∧ ¬ SameBracket a c 0 := by
  refine ⟨4, 2, by norm_num, by norm_num, ?_⟩
  unfold SameBracket
  norm_num

/-- **The step that fails (notebook lines 835–838).** "Now △ₐ(a) = △ₐ(cd) = △ₐ(△ₐ(c)△ₐ(d)) = △ₐ(0)
∴ either of △ₐ(c) or △ₐ(d) = △ₐ(0). But ∵ there's no preference we can say both △ₐ(c) and △ₐ(d) = △ₐ."

A product can be the entity of `0` when neither factor is: `△₄(2·2) = △₄(0)`, `△₄(2) ≠ △₄(0)`.

Modern name: `2` is a zero divisor modulo `4`; the whole numbers modulo a composite number are not an
integral domain. -/
theorem zero_product_fails : SameBracket 4 (2 * 2) 0 ∧ ¬ SameBracket 4 2 0 := by
  unfold SameBracket
  norm_num

/-- **The step, corrected: it holds for a prime modulus.** "In this article however we'll deal with the
base of mod. entity being prime nos. only" (line 931).

Classical: Euclid's lemma (*Elements* VII.30).

*Faithfulness: CORRECTED (the notebook uses the step for every `a`; it is right exactly when `a` is
prime, which is where the notebook goes next).* -/
theorem zero_product_prime {P : ℕ} (hP : P.Prime) {c d : ℤ} (h : SameBracket P (c * d) 0) :
    SameBracket P c 0 ∨ SameBracket P d 0 := by
  unfold SameBracket at *
  simp only [sub_zero] at *
  exact (Nat.prime_iff_prime_int.mp hP).dvd_or_dvd h

/-- **Lines 832–833 corrected:** a factor `c > 0` of `a` has `△ₐ(c) = △ₐ(0)` only when `c = a`. -/
theorem factor_bracket_iff {a : ℕ} {c : ℤ} (hc : 0 < c) (hca : c ∣ (a : ℤ)) :
    SameBracket a c 0 ↔ c = a := by
  unfold SameBracket
  rw [sub_zero]
  constructor
  · intro h
    exact Int.dvd_antisymm hc.le (Int.natCast_nonneg a) hca h
  · rintro rfl
    exact dvd_rfl

/-- **Notebook lines 843–852 (boxed on the page), the "general factor theorem".** "…which states that if
a = F(b) then b = a/q where HCF(a, q) = 1 … Hence HCF(a, q) must be 1 if a = F(b)."

With the notebook's rule for a factor of a fraction (line 648): `a` is a factor of the fraction `a/q`
exactly when `a` and `q` have no common factor. It is the statement of lines 624–631 again, and the
"General theorem of multiplicity" of line 703.

*Faithfulness: STATEMENT ONLY. The proof given here is not valid: it splits `△ₐ(a/q)` into
`△ₐ(△ₐ(a)/△ₐ(q))` (property 4 for a quotient, which the notebook itself found to need `HCF(a, q) = 1`)
and then uses the false lemma marked `*` (`common_factor_star_false`). The valid proof is the notebook's
own at lines 624–631, formalized in the previous file (`ratFactor_self_div_iff`), which is what is
used.* -/
theorem general_factor_theorem {a : ℕ} (ha : 0 < a) {q : ℤ} (hq : q ≠ 0) :
    RatFactor (a : ℤ) ((a : ℚ) / q) ↔ IsCoprime (a : ℤ) q :=
  ratFactor_self_div_iff ha hq

/-- **Notebook lines 906–912 (the note `*`), as stated: FALSE.** "General factor theorem states that if
HCF(a, b) > 1 then △ₐ(b) = △ₐ(0). Proof: let HCF(a, b) = c > 1 ∴ b = cq (say) and c = F(a) ∴ △ₐ(b)
= △ₐ(△ₐ(c)△ₐ(q)) = △ₐ(0) (∵ △ₐ(F_a) = △ₐ(0))."

`a = 4`, `b = 2`: the highest common factor is 2, and `△₄(2) ≠ △₄(0)`. The proof uses the false claim of
lines 832–838. -/
theorem common_factor_star_false : 1 < Int.gcd (4 : ℤ) 2 ∧ ¬ SameBracket 4 2 0 := by
  refine ⟨by decide, ?_⟩
  unfold SameBracket
  norm_num

/-- **The note `*`, corrected.** `b` has a factor in common with `a` exactly when `b` times some entity
other than `△ₐ(0)` is `△ₐ(0)`.

Modern name: `b` is a zero divisor modulo `a` if and only if `gcd(a, b) > 1`.

*Faithfulness: CORRECTED. What the notebook's computation `△ₐ(c)△ₐ(d) = △ₐ(0)` shows is that `c` is a
zero divisor, not that it is zero.* -/
theorem common_factor_iff_zero_divisor {a : ℕ} (ha : 0 < a) (b : ℤ) :
    1 < Int.gcd a b ↔ ∃ d : ℤ, ¬ SameBracket a d 0 ∧ SameBracket a (b * d) 0 := by
  unfold SameBracket
  simp only [sub_zero]
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  constructor
  · intro hg
    obtain ⟨d, hd⟩ : ((Int.gcd a b : ℕ) : ℤ) ∣ (a : ℤ) := Int.gcd_dvd_left (a := (a : ℤ)) (b := b)
    obtain ⟨b', hb'⟩ : ((Int.gcd a b : ℕ) : ℤ) ∣ b := Int.gcd_dvd_right (a := (a : ℤ)) (b := b)
    have hg' : (1 : ℤ) < (Int.gcd a b : ℕ) := by exact_mod_cast hg
    have hd0 : 0 < d := by
      by_contra hneg
      have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℤ) ≤ (Int.gcd a b : ℕ))
        (not_lt.mp hneg)
      linarith
    refine ⟨d, ?_, ?_⟩
    · intro h
      have h1 := Int.le_of_dvd hd0 h
      have h2 := mul_pos (by linarith : (0 : ℤ) < (Int.gcd a b : ℕ) - 1) hd0
      nlinarith
    · exact ⟨b', by rw [hb']; nth_rewrite 2 [hd]; ring⟩
  · rintro ⟨d, hnd, hbd⟩
    by_contra hg
    have h0 : Int.gcd (a : ℤ) b ≠ 0 := by
      intro h0
      rw [Int.gcd_eq_zero_iff] at h0
      omega
    have hg1 : Int.gcd (a : ℤ) b = 1 := by omega
    have hcop : IsCoprime (a : ℤ) b := Int.isCoprime_iff_gcd_eq_one.mpr hg1
    exact hnd (hcop.dvd_of_dvd_mul_left hbd)

/-- **Notebook lines 919–925.** "So, △ₐ(b) = 0 doesn't imply that a = F(b). But since Prime nos. have
only two factors 1 and no. itself … hence △_P(b) = 0 ⟺ P = F(b)."

By the definition of line 536, `△ₐ(b) = △ₐ(0)` says `a = F(b − 0)`: it always implies `a = F(b)`, for
every `a`, prime or not. The first sentence follows from the false lemma `*`.

*Faithfulness: CORRECTED (the first sentence is false; the second holds, and not only for primes).* -/
theorem bracket_zero_iff_factor (a : ℕ) (b : ℤ) : SameBracket a b 0 ↔ (a : ℤ) ∣ b :=
  ((factor_iff_bracket_zero a b).2).symm

/-- **Notebook lines 926–928.** "(For others, if a = P₁·P₂…P_n, P₁ ≠ P₂ ≠ … ≠ P_n then a = F(b) if
△_{P_i}(b) = 0 for all 1 ≤ i ≤ n."

A product of different primes is a factor of `b` exactly when each of the primes is.

*Faithfulness: STATEMENT ONLY (no proof in the notebook; from the library).* -/
theorem squarefree_factor (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (b : ℤ) :
    (((∏ p ∈ s, p : ℕ) : ℤ) ∣ b) ↔ ∀ p ∈ s, SameBracket p b 0 := by
  simp only [bracket_zero_iff_factor]
  constructor
  · intro h p hp
    exact dvd_trans (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ hp)) h
  · intro h
    rw [Int.natCast_dvd]
    exact Finset.prod_primes_dvd _ (fun p hp => (hs p hp).prime)
      (fun p hp => Int.natCast_dvd.mp (h p hp))

/-- **Notebook lines 929–930.** "if P₁^e = F(a), e > 1 then we can't confirm whether a = F(b) by this
method." An instance: `a = 4 = 2²`, `b = 2`: `△₂(b) = △₂(0)` and `4` is not a factor of `2`.

*Faithfulness: FAITHFUL (an example of the remark).* -/
theorem repeated_prime_example : SameBracket 2 2 0 ∧ ¬ (4 : ℤ) ∣ 2 := by
  unfold SameBracket
  norm_num

/-! ## The remainder of a complex number on division by a real one (lines 859–901; `page19.jpg` right,
`page20.jpg` left) -/

/-- **Notebook lines 863 and 866.** "x = F(a − r + ib) … (i). From (i) x = F((a − r)² + b²) … (iii)
(∵ x = F(y) ⟺ x = F(|y|))."

*Faithfulness: FAITHFUL (the "⟹" half of the factor theorem, `real_factor_norm`).* -/
theorem complex_remainder_iii {x : ℕ} {a r b : ℤ}
    (h : (((x : ℤ) : ℤ) : GaussianInt) ∣ (⟨a - r, b⟩ : GaussianInt)) :
    (x : ℤ) ∣ (a - r) ^ 2 + b ^ 2 := by
  have h1 := real_factor_norm h
  have h2 : Zsqrtd.norm (⟨a - r, b⟩ : GaussianInt) = (a - r) ^ 2 + b ^ 2 := by
    rw [Zsqrtd.norm_def]
    ring
  rw [h2] at h1
  exact dvd_trans (dvd_pow_self _ two_ne_zero) h1

/-- Equation (i) by itself already settles the question: `x` is a factor of `b`, and `r` is the same
entity as `a`. (Not noted in the notebook; it makes the rest of the passage unnecessary for whole
`a`, `b`, `r`.) -/
theorem complex_remainder_direct {x : ℕ} {a r b : ℤ}
    (h : (((x : ℤ) : ℤ) : GaussianInt) ∣ (⟨a - r, b⟩ : GaussianInt)) :
    (x : ℤ) ∣ b ∧ SameBracket x r a := by
  rw [Zsqrtd.intCast_dvd] at h
  exact ⟨h.2, SameBracket.symm h.1⟩

/-- **Notebook lines 864–865.** "and x = F(√(a²+b²) − r₁) = F(a² + b² − r₁²) (∵ if √(a²+b²) = c,
c² − r₁² = (c − r₁)(c + r₁)) … (ii)."

*Faithfulness: FAITHFUL (`|y| = c` a whole number).* -/
theorem complex_remainder_ii {x : ℕ} {a b c r₁ : ℤ} (hc : c ^ 2 = a ^ 2 + b ^ 2)
    (h : (x : ℤ) ∣ c - r₁) : (x : ℤ) ∣ a ^ 2 + b ^ 2 - r₁ ^ 2 := by
  rw [← hc]
  exact dvd_trans h ⟨c + r₁, by ring⟩

/-- **Notebook lines 867–871.** "∴ Subtracting (iii) from (ii), we get x = F(2ar − r² − r₁²) or
△ₓ(2ar − r² − r₁²) = △ₓ(0) ∴ △ₓ(r) = △ₓ((2a ± √(4a² − 4r₁²))/2) = △ₓ(a ± √(a² − r₁²))."

The last line, the quadratic formula inside the bracket, is read as: `(r − a)²` and `a² − r₁²` are the
same entity.

*Faithfulness: FAITHFUL, DETAIL ADDED (the square root inside the bracket is given that meaning).* -/
theorem complex_remainder {x : ℕ} {a b r r₁ : ℤ} (hii : (x : ℤ) ∣ a ^ 2 + b ^ 2 - r₁ ^ 2)
    (hiii : (x : ℤ) ∣ (a - r) ^ 2 + b ^ 2) :
    (x : ℤ) ∣ 2 * a * r - r ^ 2 - r₁ ^ 2 ∧ SameBracket x (2 * a * r - r ^ 2 - r₁ ^ 2) 0 ∧
      SameBracket x ((r - a) ^ 2) (a ^ 2 - r₁ ^ 2) := by
  have h : (x : ℤ) ∣ 2 * a * r - r ^ 2 - r₁ ^ 2 := by
    have h1 := dvd_sub hii hiii
    have e : a ^ 2 + b ^ 2 - r₁ ^ 2 - ((a - r) ^ 2 + b ^ 2) = 2 * a * r - r ^ 2 - r₁ ^ 2 := by ring
    rwa [e] at h1
  refine ⟨h, (bracket_zero_iff_factor _ _).mpr h, ?_⟩
  unfold SameBracket
  have e : (r - a) ^ 2 - (a ^ 2 - r₁ ^ 2) = -(2 * a * r - r ^ 2 - r₁ ^ 2) := by ring
  rw [e]
  exact (dvd_neg).mpr h

/-- **Notebook lines 878–886.** "Let r = c + id, (c, d) ∈ R. Then x = F(a − r + ib) = F((a − c)² +
(b − d)²). After required simplification we get △ₓ(c) = △ₓ(a ± √(a² − r₁² + d(2b − d)))."

*Faithfulness: FAITHFUL, DETAIL ADDED (the "required simplification" is the same subtraction).* -/
theorem complex_remainder_general {x : ℕ} {a b c d r₁ : ℤ}
    (hii : (x : ℤ) ∣ a ^ 2 + b ^ 2 - r₁ ^ 2) (h : (x : ℤ) ∣ (a - c) ^ 2 + (b - d) ^ 2) :
    SameBracket x ((c - a) ^ 2) (a ^ 2 - r₁ ^ 2 + d * (2 * b - d)) := by
  unfold SameBracket
  have e : (c - a) ^ 2 - (a ^ 2 - r₁ ^ 2 + d * (2 * b - d))
      = ((a - c) ^ 2 + (b - d) ^ 2) - (a ^ 2 + b ^ 2 - r₁ ^ 2) := by ring
  rw [e]
  exact dvd_sub h hii

/-- **Notebook lines 891–894.** "If b − √(m² − r₁²) < 0, d = 0 also falls in the range. Hence
△ₓ(c) = △ₓ(r) = △ₓ(a ± √(a² − r₁²)) as obtained earlier": with `d = 0` the general formula is the
earlier one.

*Faithfulness: FAITHFUL.* -/
theorem complex_remainder_general_zero {x : ℕ} {a b c r₁ : ℤ}
    (hii : (x : ℤ) ∣ a ^ 2 + b ^ 2 - r₁ ^ 2) (h : (x : ℤ) ∣ (a - c) ^ 2 + (b - 0) ^ 2) :
    SameBracket x ((c - a) ^ 2) (a ^ 2 - r₁ ^ 2) := by
  have h1 := complex_remainder_general hii h
  simpa using h1

/-- **Notebook lines 887–890.** "But since (c, d) ∈ R, a² − r₁² + 2bd − d² ≥ 0 or b − √(a²+b²−r₁²) ≤ d ≤
b + √(a²+b²−r₁²) or, d ∈ [b − √(m² − r₁²), b + √(m² − r₁²)], m = |y|."

*Faithfulness: FAITHFUL (completing the square; `r₁ ≤ |y|`).* -/
theorem d_range {a b d r₁ : ℝ} (hS : 0 ≤ a ^ 2 + b ^ 2 - r₁ ^ 2) :
    0 ≤ a ^ 2 - r₁ ^ 2 + 2 * b * d - d ^ 2 ↔
      b - √(a ^ 2 + b ^ 2 - r₁ ^ 2) ≤ d ∧ d ≤ b + √(a ^ 2 + b ^ 2 - r₁ ^ 2) := by
  have h := Real.sq_le (x := d - b) hS
  constructor
  · intro h0
    have h1 : (d - b) ^ 2 ≤ a ^ 2 + b ^ 2 - r₁ ^ 2 := by nlinarith
    obtain ⟨h2, h3⟩ := h.mp h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have h3 := h.mpr ⟨by linarith, by linarith⟩
    nlinarith

/-- **Notebook lines 891–901.** "If b − √(m² − r₁²) < 0, d = 0 also falls in the range … Are the
conditions different? No. ∵ b − √(m² − r₁²) < 0 ⟹ b < √(m² − r₁²) ⟹ b² < a² + b² − r₁² ⟹ a² > r₁² ⟹
|r₁| < a which was the earlier condition."

*Faithfulness: FAITHFUL, DETAIL ADDED (squaring needs `b ≥ 0`, and the last step `a ≥ 0`; neither is
stated).* -/
theorem conditions_same {a b r₁ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b - √(a ^ 2 + b ^ 2 - r₁ ^ 2) < 0 ↔ |r₁| < a := by
  rw [sub_neg, Real.lt_sqrt hb]
  constructor
  · intro h
    have h1 : r₁ ^ 2 < a ^ 2 := by linarith
    exact abs_lt_of_sq_lt_sq h1 ha
  · intro h
    have h1 : r₁ ^ 2 < a ^ 2 := sq_lt_sq' (abs_lt.mp h).1 (abs_lt.mp h).2
    linarith

/-! ## "The converse is not true"; whole-number equivalents of `i` (lines 933–983; `page20.jpg` right,
`page21.jpg` left) -/

/-- **Notebook lines 933–944.** "Now x = F(y) ⟹ |x| = F(|y|). But the converse is not true. For eg. let
|y| = √(a²+b²) ∴ y = a + ib or a − ib (any one) … So, if y = a − ib, x ≠ F(y) even if |x| = F(|y|)."

This withdraws the "⟺" of line 774. An instance of the notebook's example: `x = 2 + i` is a factor of
`2 + i`, and of the same modulus as `y = 2 − i`, but not a factor of it.

*Faithfulness: FAITHFUL, DETAIL ADDED (a definite instance of "y = a + ib or a − ib" is supplied).* -/
theorem converse_not_true :
    (∀ x y : GaussianInt, x ∣ y → Zsqrtd.norm x ∣ Zsqrtd.norm y) ∧
      ∃ x y : GaussianInt, Zsqrtd.norm x ∣ Zsqrtd.norm y ∧ ¬ x ∣ y := by
  refine ⟨fun x y h => Rediscovery.V3.NFunctionCounts.complex_factor_forward h, ?_⟩
  obtain ⟨x, y, h1, h2⟩ := Rediscovery.V3.NFunctionCounts.complex_factor_converse_false
  exact ⟨x, y, by rw [h1], h2⟩

/-- **Notebook lines 938–939, as stated: FALSE.** "If b ≠ 0, and x = F(a + ib) ⟹ x ≠ F(a − ib)."
`x = 1 + i`, `a = b = 1`: `1 + i` is a factor of `1 + i` and of `1 − i = (1 + i)(−i)`. (Any real `x`
is another counterexample.) -/
theorem conjugate_claim_false :
    ((⟨1, 1⟩ : GaussianInt) ∣ ⟨1, 1⟩) ∧ ((⟨1, 1⟩ : GaussianInt) ∣ ⟨1, -1⟩) :=
  ⟨dvd_rfl, ⟨⟨0, -1⟩, by decide⟩⟩

/-- A prime `P ≠ 2` is not a factor of `2`. -/
theorem prime_not_dvd_two {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) : ¬ (P : ℤ) ∣ 2 := by
  intro h
  have h' : P ∣ 2 := by exact_mod_cast h
  exact hodd ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).mp h')

/-- If `P = F(m² + 1)` then `P` is not a factor of `m`. -/
theorem prime_not_dvd_root {P : ℕ} (hP : P.Prime) {m : ℤ} (hm : (P : ℤ) ∣ m ^ 2 + 1) :
    ¬ (P : ℤ) ∣ m := by
  intro h
  have h1 : (P : ℤ) ∣ 1 := by
    have h2 := dvd_sub hm (Dvd.dvd.mul_right h m)
    have e : m ^ 2 + 1 - m * m = 1 := by ring
    rwa [e] at h2
  have h3 : P ∣ 1 := by exact_mod_cast h1
  exact hP.one_lt.ne' (Nat.dvd_one.mp h3)

/-- **Lines 938–939 in the sense the notebook goes on to use (the two "phases", line 1048 onward):** with
`i` replaced by a whole number `m`, `P = F(m² + 1)`, an odd prime `P` cannot be a factor of both `a + mb`
and `a − mb` unless it is a factor of `a` and of `b`.

*Faithfulness: CORRECTED (this is the true statement behind "x = F(a + ib) ⟹ x ≠ F(a − ib)"; it needs
`P` odd and `P ≠ F(b)` in place of `b ≠ 0`).* -/
theorem both_phases {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) {m a b : ℤ} (hm : (P : ℤ) ∣ m ^ 2 + 1)
    (h₁ : (P : ℤ) ∣ a + m * b) (h₂ : (P : ℤ) ∣ a - m * b) : (P : ℤ) ∣ a ∧ (P : ℤ) ∣ b := by
  have hprime := Nat.prime_iff_prime_int.mp hP
  constructor
  · have h : (P : ℤ) ∣ 2 * a := by
      have h3 := dvd_add h₁ h₂
      have e : a + m * b + (a - m * b) = 2 * a := by ring
      rwa [e] at h3
    exact (hprime.dvd_or_dvd h).resolve_left (prime_not_dvd_two hP hodd)
  · have h : (P : ℤ) ∣ 2 * (m * b) := by
      have h3 := dvd_sub h₁ h₂
      have e : a + m * b - (a - m * b) = 2 * (m * b) := by ring
      rwa [e] at h3
    have h4 := (hprime.dvd_or_dvd h).resolve_left (prime_not_dvd_two hP hodd)
    exact (hprime.dvd_or_dvd h4).resolve_left (prime_not_dvd_root hP hm)

theorem phase_exclusive {P : ℕ} (hP : P.Prime) (hodd : P ≠ 2) {m a b : ℤ}
    (hm : (P : ℤ) ∣ m ^ 2 + 1) (hb : ¬ (P : ℤ) ∣ b) (h : (P : ℤ) ∣ a + m * b) :
    ¬ (P : ℤ) ∣ a - m * b :=
  fun h₂ => hb (both_phases hP hodd hm h h₂).2

/-- **Notebook lines 948–961, the example.** "let P = 13, a = 2, b = 3 ∴ P = F(a² + b²) ⟹ 13 = F(13)
∴ P = F(a ⊕ ib) … △₁₃(2 ⊕ 3√−1) = △₁₃(2 ⊕ 3√12) = △₁₃(2 ⊕ 3a) where a ∈ Z and a = 5 or 8.
∵ △₁₃(√12) = △₁₃(±5). If a = 8, then ⊕ = +. If a = 5, then ⊕ = −."

*Faithfulness: FAITHFUL (each number checked).* -/
theorem example_13 :
    (13 : ℤ) ∣ 2 ^ 2 + 3 ^ 2 ∧ SameBracket 13 (-1) 12 ∧ SameBracket 13 (5 ^ 2) 12 ∧
      SameBracket 13 (8 ^ 2) 12 ∧ SameBracket 13 8 (-5) ∧ (13 : ℤ) ∣ 2 + 3 * 8 ∧
      (13 : ℤ) ∣ 2 - 3 * 5 := by
  unfold SameBracket
  norm_num

/-- **Notebook lines 970–973.** "Here △_P(i) = △_P(√(P−1)). Now let m ∈ Z and m² + 1 = M(P). Also
(P − m)² + 1 = M(P) ∴ △_P(√(P−1)) = △_P(±m) = △_P(i)."

*Faithfulness: FAITHFUL.* -/
theorem other_root_of_minus_one {P : ℕ} {m : ℤ} (h : (P : ℤ) ∣ m ^ 2 + 1) :
    SameBracket P (-1) (P - 1) ∧ (P : ℤ) ∣ (P - m) ^ 2 + 1 ∧ SameBracket P (P - m) (-m) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold SameBracket
    exact ⟨-1, by ring⟩
  · have e : ((P : ℤ) - m) ^ 2 + 1 = (m ^ 2 + 1) + P * (P - 2 * m) := by ring
    rw [e]
    exact dvd_add h (Dvd.intro _ rfl)
  · unfold SameBracket
    exact ⟨1, by ring⟩

/-- **Notebook lines 974–976.** "∴ If P = F(a² + b²) = F((a + ib)(a − ib)) = F((a + mb)(a − mb))."

*Faithfulness: FAITHFUL (`(a + mb)(a − mb) = a² + b² − (m² + 1)b²`).* -/
theorem norm_split {P : ℕ} {m : ℤ} (h : (P : ℤ) ∣ m ^ 2 + 1) (a b : ℤ) :
    (P : ℤ) ∣ a ^ 2 + b ^ 2 ↔ (P : ℤ) ∣ (a + m * b) * (a - m * b) := by
  have e : (a + m * b) * (a - m * b) = (a ^ 2 + b ^ 2) - (m ^ 2 + 1) * b ^ 2 := by ring
  rw [e]
  constructor
  · intro h1
    exact dvd_sub h1 (Dvd.dvd.mul_right h _)
  · intro h1
    have h2 := dvd_add h1 (Dvd.dvd.mul_right h (b ^ 2))
    rwa [sub_add_cancel] at h2

/-- **The conclusion of the example, in general (lines 949–950 with 836–838):** "P = F(a² + b²) …
∴ P = F(a ⊕ ib)": a prime factor of `a² + b²` is a factor of `a + mb` or of `a − mb`.

*Faithfulness: FAITHFUL, DETAIL ADDED (a prime factor of a product is a factor of one of the two; the
notebook has just restricted itself to prime moduli for this reason).* -/
theorem multiple_in_some_phase {P : ℕ} (hP : P.Prime) {m : ℤ} (h : (P : ℤ) ∣ m ^ 2 + 1) {a b : ℤ}
    (hab : (P : ℤ) ∣ a ^ 2 + b ^ 2) : (P : ℤ) ∣ a + m * b ∨ (P : ℤ) ∣ a - m * b :=
  (Nat.prime_iff_prime_int.mp hP).dvd_or_dvd ((norm_split h a b).mp hab)

/-- **Notebook lines 963–966 (in a balloon on the page), and the struck-out theorem of lines 1064–1081:
FALSE.** Page 21: "Theorem — If P = F(y) = F(z) and |y| = F(|z|) then y = F(z)." Page 23 (struck out
there): "If E₁ = a + ib and E₂ = c + id such that △_P(E₁) = △_P(E₂) = △_P then △_{c+id}(a + ib) = △_{c+id}
iff c² + d² = F(a² + b²) and E₁ and E₂ are in same phase."

`P = 5`, `m = 2`, `y = −4 + 7i`, `z = 8 + i`: both are multiples of `5` in the same phase
(`−4 + 2·7 = 10`, `8 + 2·1 = 10`), `|y|² = |z|² = 65`, and `y` is not a factor of `z`
(`z/y = −(5 + 12i)/13`). -/
theorem balloon_theorem_false :
    ∃ (P : ℕ) (m : ℤ) (y z : GaussianInt), P.Prime ∧ (P : ℤ) ∣ m ^ 2 + 1 ∧
      (P : ℤ) ∣ y.re + m * y.im ∧ (P : ℤ) ∣ z.re + m * z.im ∧
      Zsqrtd.norm y ∣ Zsqrtd.norm z ∧ ¬ y ∣ z := by
  refine ⟨5, 2, ⟨-4, 7⟩, ⟨8, 1⟩, by norm_num, by norm_num, by norm_num, by norm_num, by decide, ?_⟩
  rintro ⟨⟨u, v⟩, h⟩
  have h1 := congrArg Zsqrtd.re h
  have h2 := congrArg Zsqrtd.im h
  simp at h1 h2
  omega

/-- **The half of the struck-out theorem that is true:** if `y` is a multiple of `P` in the phase `m`
and `y = F(z)`, then `z` is a multiple of `P` in the same phase, and `|y|² = F(|z|²)`. -/
theorem phase_of_dvd {P : ℕ} {m : ℤ} (hm : (P : ℤ) ∣ m ^ 2 + 1) {y z : GaussianInt}
    (hy : (P : ℤ) ∣ y.re + m * y.im) (hyz : y ∣ z) :
    (P : ℤ) ∣ z.re + m * z.im ∧ Zsqrtd.norm y ∣ Zsqrtd.norm z := by
  obtain ⟨w, rfl⟩ := hyz
  refine ⟨?_, by rw [Zsqrtd.norm_mul]; exact Dvd.intro _ rfl⟩
  have e : (y * w).re + m * (y * w).im
      = (y.re + m * y.im) * (w.re + m * w.im) - (m ^ 2 + 1) * (y.im * w.im) := by
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring
  rw [e]
  exact dvd_sub (Dvd.dvd.mul_right hy _) (Dvd.dvd.mul_right hm _)

/-! ## Whole-number equivalents of `√x` and of `ⁿ√a` (lines 981–999; `page21.jpg`, right) -/

/-- **Notebook lines 981–989.** "Similarly, △_P(√x) = △_P(±y) if P = F(y² − x) ∴ △_P(a + √x) = △_P(0) ⟹
△_P(a ⊕ y) = △_P. Also, in another way P = F(a + √x) = F(a² − x) = F(a² − y²) = F((a + y)(a − y))
= F(a ⊕ y)."

*Faithfulness: FAITHFUL (the "another way"; the last step uses that `P` is prime).* -/
theorem sqrt_equivalents {P : ℕ} (hP : P.Prime) {x y a : ℤ} (hy : (P : ℤ) ∣ y ^ 2 - x)
    (ha : (P : ℤ) ∣ a ^ 2 - x) : (P : ℤ) ∣ a + y ∨ (P : ℤ) ∣ a - y := by
  have h : (P : ℤ) ∣ (a + y) * (a - y) := by
    have e : (a + y) * (a - y) = (a ^ 2 - x) - (y ^ 2 - x) := by ring
    rw [e]
    exact dvd_sub ha hy
  exact (Nat.prime_iff_prime_int.mp hP).dvd_or_dvd h

/-- **Notebook line 991, corrected.** "Since ⁿ√a has n values (real or complex), hence △_{P,s}(ⁿ√a) has
n values."

Modulo a prime `P` there are **at most** `n` whole numbers from `0` to `P − 1` whose `n`-th power is `a`.

Classical: Lagrange (1770), a congruence of degree `n` modulo a prime has at most `n` roots.

*Faithfulness: CORRECTED (not always `n`: see `nth_root_values_examples`).* -/
theorem nth_root_values_le {P : ℕ} [Fact P.Prime] {n : ℕ} (hn : 0 < n) (a : ZMod P) :
    ((Finset.univ : Finset (ZMod P)).filter fun z => z ^ n = a).card ≤ n := by
  classical
  have hsub : ((Finset.univ : Finset (ZMod P)).filter fun z => z ^ n = a) ⊆
      (Polynomial.nthRoots n a).toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]
    exact (Finset.mem_filter.mp hz).2
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n a))

/-- `△₃(√2)` has no value; `△₅(∛1)` has one value; `△₁₃(√12)` has the two values of the notebook's
example. -/
theorem nth_root_values_examples :
    ((Finset.univ : Finset (ZMod 3)).filter fun z => z ^ 2 = 2).card = 0 ∧
      ((Finset.univ : Finset (ZMod 5)).filter fun z => z ^ 3 = 1).card = 1 ∧
      ((Finset.univ : Finset (ZMod 13)).filter fun z => z ^ 2 = 12) = {5, 8} := by
  decide

/-- **Notebook line 995, as stated: FALSE.** "If the degrees of all the surds are n₁, n₂, …, n_m then no.
of I.E (integer equivalents) is L.C.M(n₁, n₂, …, n_m) if all the surds can separately be converted to
integer."

`√2 + √11` with respect to `7`: `√2` is `±3` and `√11` is `±2`, and the four sums `5, 1, 6, 2` are all
different; the L.C.M. of the degrees is 2. -/
theorem integer_equivalents_count_example :
    (((Finset.univ : Finset (ZMod 7 × ZMod 7)).filter fun p => p.1 ^ 2 = 2 ∧ p.2 ^ 2 = 11).image
      fun p => p.1 + p.2).card = 4 ∧ Nat.lcm 2 2 = 2 := by
  decide

/-- **Line 995 corrected:** the integer equivalents of a sum of two surds of degrees `n₁`, `n₂` are at
most `n₁·n₂` in number (the product of the degrees, not their L.C.M.).

*Faithfulness: CORRECTED.* -/
theorem integer_equivalents_count_le {P : ℕ} [Fact P.Prime] {n₁ n₂ : ℕ} (h₁ : 0 < n₁) (h₂ : 0 < n₂)
    (x₁ x₂ : ZMod P) :
    (((Finset.univ : Finset (ZMod P × ZMod P)).filter fun p => p.1 ^ n₁ = x₁ ∧ p.2 ^ n₂ = x₂).image
      fun p => p.1 + p.2).card ≤ n₁ * n₂ := by
  classical
  refine Finset.card_image_le.trans ?_
  have hsub : ((Finset.univ : Finset (ZMod P × ZMod P)).filter
      fun p => p.1 ^ n₁ = x₁ ∧ p.2 ^ n₂ = x₂) ⊆
      ((Finset.univ : Finset (ZMod P)).filter fun z => z ^ n₁ = x₁) ×ˢ
        ((Finset.univ : Finset (ZMod P)).filter fun z => z ^ n₂ = x₂) := by
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product]
  exact Nat.mul_le_mul (nth_root_values_le h₁ x₁) (nth_root_values_le h₂ x₂)

end Rediscovery.V3.Modifiable
