import Mathlib

/-!
# Volume 3, lines 4892–5027: "Chapter-10 Contd." (the set of derivatives modulo a prime), the "Modification
in the concept of Ch-4", and "An ordered set"

Notebook: `diary/volume_3/advanced_mathematics.md` lines 4892–5027. Scans: `diary3/page111.jpg` (Wednesday 15
/ Thursday 16 September 1999; read), `page112.jpg`, `page113.jpg` (Monday 20 / Tuesday 21 September; read).

**Chapter 10** (lines 3604–3669, `L3183_DerivativeModP.lean`, another file) replaces "tends to 0" by "tends to
a multiple of `P`": the derivative of `f` modulo a prime `P` is a difference quotient
`(f(x + h₁) − f(x))/h₂` with `h₁` a multiple of a period `d` of `f` modulo `P` and `h₂` a multiple of `P`. This
continuation names all of them:

> `f₁(a, b) ≡ (f(x + a·d) − f(x))/(b·P) (mod P)`, `0 ≤ a ≤ P − 1`, `0 < b ≤ P − 1`; `f₁(0, 0) ≡ f′(x)`.

`f₁(0, 0)` is the "principal value" (the ordinary derivative) and `f₁(1, 1)` the "P-value". What the
continuation establishes, on the page of Monday 20: for `f(x) = mˣ` and for polynomials,
`f₁(a, b) = (a/b)·f₁(1, 1)`, so the set of derivatives is the set of multiples of the P-value. For `mˣ` the
P-value is `mˣ·q` with `q = (mⁿ − 1)/P` (a Fermat quotient when `n = P − 1`); for a polynomial it is the
ordinary derivative. Both are correct and are proved here (`exp_quotient`, `poly_quotient`). In modern terms
these are first-order expansions modulo `P²`: `m^{an} ≡ 1 + a·Pq` and `f(x + aP) ≡ f(x) + aP·f′(x)`.

The counts on `page111.jpg` ("in total P(P−1)+1 derivatives", "n(F₁) ≤ P² − 2P", "≤ P(P−2)") are counts of
symbols `(a, b)`; the number of different values is at most `P` (`values`), which the notebook reaches on
the page of Tuesday 21 ("F₁ = {n; 1 ≤ n ≤ P − 1}").

| Notebook | Meaning | Lean |
|---|---|---|
| `f(x + d) ≡ f(x) (mod P)` | `d` is a period of `f` modulo `P` | hypothesis `(P : ℤ) ∣ f (x + d) − f x` |
| `f₁(a, b)·b`, the quotient | `(f(x + a·d) − f(x))/P` | `quot P d f a x` |
| `f₁(a, b)` | the quotient divided by `b`, as a residue | `(quot P d f a x : ZMod P) / b` |
| `q` | `(mⁿ − 1)/P` | `(m ^ n - 1) / P` |
| `ᵐN_P` | the n-function: the least `n` with `mⁿ ≡ 1 (mod P)` | any `n` with `P ∣ mⁿ − 1` serves |
-/

namespace Rediscovery.V3.DerivativesModP4331

open Finset

/-! ## The definition (lines 4893–4909; `page111.jpg`) -/

/-- **Notebook lines 4897–4906 (scan).** "Let f be a periodic function modulo P, such that
f(x + d) ≡ f(x) (mod P) and f(x + d′) ≢ f(x) (mod P) ∀ d′ < d, for all x. Then we define
f₁(a, b) ≡ Lt_{dx₁→a, dx₂→b} (f(x + ad) − f(x))/(bP) (mod P) such that 0 ≤ a ≤ P − 1 and 0 < b ≤ P − 1."

The whole-number part of the definition: the quotient `(f(x + a·d) − f(x))/P`, which is `b·f₁(a, b)`. -/
def quot (P d : ℕ) (f : ℤ → ℤ) (a : ℕ) (x : ℤ) : ℤ := (f (x + a * d) - f x) / P

/-- If `d` is a period of `f` modulo `P`, so is every multiple `a·d`: the quotient is exact. -/
theorem quot_spec {P d : ℕ} {f : ℤ → ℤ} (hper : ∀ x, (P : ℤ) ∣ f (x + d) - f x) (a : ℕ) (x : ℤ) :
    (P : ℤ) * quot P d f a x = f (x + a * d) - f x := by
  have hdvd : (P : ℤ) ∣ f (x + a * d) - f x := by
    induction a with
    | zero => simp
    | succ a ih =>
      have h := hper (x + a * d)
      have e : f (x + ((a + 1 : ℕ) : ℤ) * d) - f x
          = (f (x + a * d + d) - f (x + a * d)) + (f (x + a * d) - f x) := by
        push_cast
        ring_nf
      rw [e]
      exact dvd_add h ih
  exact Int.mul_ediv_cancel' hdvd

/-- **Notebook lines 4908–4909 (scan).** "Thus there are in total (P)(P − 1) + 1 derivatives modulo P": the
number of symbols `f₁(a, b)` with `0 ≤ a ≤ P − 1`, `0 < b ≤ P − 1`, and `f₁(0, 0)`.

A count of symbols, not of values (see `values`).

*Faithfulness: FAITHFUL.* -/
theorem number_of_symbols (P : ℕ) : (Finset.range P ×ˢ Finset.Icc 1 (P - 1)).card + 1 = P * (P - 1) + 1 := by
  simp

/-- **Notebook lines 4929–4931 (scan).** "But if f(x + d) = f(x) ∀ x then n(F₁ (mod P)) = 1 and
f′(x) = f₁(0, 0)": for a function that is periodic outright every quotient is 0, so only the principal
value is left.

*Faithfulness: FAITHFUL, DETAIL ADDED.* -/
theorem quot_of_exact_period {P d : ℕ} {f : ℤ → ℤ} (hper : ∀ x, f (x + d) = f x) (a : ℕ) (x : ℤ) :
    quot P d f a x = 0 := by
  have h : f (x + a * d) = f x := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [show x + ((a + 1 : ℕ) : ℤ) * d = (x + a * d) + d by push_cast; ring, hper, ih]
  rw [quot, h, sub_self, Int.zero_ediv]

/-! ## Example 1: `mˣ` (lines 4932–4940 and 4951–4953) -/

/-- To the first order: `(1 + Pq)ᵃ = 1 + a·Pq + P²·t`. -/
theorem first_order (P q : ℤ) (a : ℕ) : ∃ t : ℤ, (1 + P * q) ^ a = 1 + a * P * q + P ^ 2 * t := by
  induction a with
  | zero => exact ⟨0, by simp⟩
  | succ a ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t * (1 + P * q) + a * q ^ 2, ?_⟩
    rw [pow_succ, ht]
    push_cast
    ring

/-- **Notebook lines 4933–4940 (scan), Example 1.** "1) mˣ. Since m^{x+n} ≡ mˣ (mod P) ∴ d = n, where n = ᵐN_P.
Thus F₁ (mod P) = {mˣ log m} ∪ {mˣ (a/b) q ; 0 < a ≤ P − 1, 0 < b ≤ P − 1} where q ≡ (mⁿ − 1)/P (mod P)."

The quotient for `f(x) = mˣ` with the period `n`: `(m^{x + an} − mˣ)/P ≡ a·mˣ·q (mod P)`. Dividing by `b` gives
`f₁(a, b) = mˣ (a/b) q`. Any `n` with `mⁿ ≡ 1 (mod P)` serves; with `n = P − 1`, `q` is the Fermat quotient.

*Faithfulness: STATEMENT ONLY (the notebook gives the set with no computation; proved by expanding
`m^{an} = (1 + Pq)ᵃ` to the first order).* -/
theorem exp_quotient {P : ℕ} (hP : 0 < P) {m : ℤ} {n : ℕ} (hmn : (P : ℤ) ∣ m ^ n - 1) (a x : ℕ) :
    (m ^ (x + a * n) - m ^ x) / (P : ℤ) ≡ a * (m ^ x * ((m ^ n - 1) / P)) [ZMOD P] := by
  obtain ⟨q, hq⟩ := hmn
  have hP0 : (P : ℤ) ≠ 0 := by exact_mod_cast hP.ne'
  have hq' : (m ^ n - 1) / (P : ℤ) = q := by rw [hq, Int.mul_ediv_cancel_left _ hP0]
  have hmn' : m ^ n = 1 + P * q := by linarith
  obtain ⟨t, ht⟩ := first_order P q a
  have hnum : m ^ (x + a * n) - m ^ x = (P : ℤ) * (m ^ x * (a * q + P * t)) := by
    rw [pow_add, mul_comm a n, pow_mul, hmn', ht]
    ring
  rw [hnum, Int.mul_ediv_cancel_left _ hP0, hq']
  have e : m ^ x * (a * q + P * t) = a * (m ^ x * q) + P * (m ^ x * t) := by ring
  rw [e]
  exact Int.modEq_iff_dvd.mpr ⟨-(m ^ x * t), by ring⟩

/-- **Notebook lines 4944–4953.** "f₁(0, 0) is called the principal value of F₁ … f₁(1, 1) is called the 2nd
Principal or Simple P-value of F₁ (mod P) in case f is periodic modulo P. Thus in the above example,
Principal value = mˣ log m, 2nd Principal / P-value = mˣ q": the P-value of `mˣ` is exactly `mˣ·q`.

*Faithfulness: FAITHFUL (`m^{x+n} − mˣ = mˣ(mⁿ − 1)`).* -/
theorem p_value_exp {P : ℕ} (hP : 0 < P) {m : ℤ} {n : ℕ} (hmn : (P : ℤ) ∣ m ^ n - 1) (x : ℕ) :
    (m ^ (x + n) - m ^ x) / (P : ℤ) = m ^ x * ((m ^ n - 1) / P) := by
  obtain ⟨q, hq⟩ := hmn
  have hP0 : (P : ℤ) ≠ 0 := by exact_mod_cast hP.ne'
  rw [hq, Int.mul_ediv_cancel_left _ hP0, pow_add]
  have e : m ^ x * m ^ n - m ^ x = (P : ℤ) * (m ^ x * q) := by
    have : m ^ n = 1 + P * q := by linarith
    rw [this]
    ring
  rw [e, Int.mul_ediv_cancel_left _ hP0]

/-! ## The page of Monday 20 September (`page113.jpg`, left) -/

/-- **`page113.jpg`, left-hand page, Example 2.** "2) Algebraic polynomials: f(x) = a₀xⁿ + … + a_n. In this
case, Principal value of F₁ = f₁(0, 0) = n a₀ x^{n−1} + … + a_{n−1} and P-value = f₁(1, 1) = f₁(0, 0). Also,
f₁(a, b) = (a/b) f₁(0, 0) = (a/b) f₁(1, 1)."

For a polynomial with whole coefficients the period modulo `P` is `P`, and
`(f(x + aP) − f(x))/P ≡ a·f′(x) (mod P)`. So the P-value is the ordinary derivative modulo `P`, and
`f₁(a, b) = (a/b) f′(x)`.

*Faithfulness: STATEMENT ONLY (no computation on the page; proved from the first-order expansion of a
polynomial).* -/
theorem poly_quotient {P : ℕ} (hP : 0 < P) (f : Polynomial ℤ) (a : ℕ) (x : ℤ) :
    (f.eval (x + a * P) - f.eval x) / (P : ℤ) ≡ a * f.derivative.eval x [ZMOD P] := by
  have hP0 : (P : ℤ) ≠ 0 := by exact_mod_cast hP.ne'
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion f x (a * P)
  have hnum : f.eval (x + a * P) - f.eval x = (P : ℤ) * (a * f.derivative.eval x + P * (k * a ^ 2)) := by
    rw [hk]
    ring
  rw [hnum, Int.mul_ediv_cancel_left _ hP0]
  exact Int.modEq_iff_dvd.mpr ⟨-(k * a ^ 2), by ring⟩

/-- **`page113.jpg`, left-hand page: "In our earlier example too, f₁(a, b) = (a/b) f₁(1, 1)."** For `mˣ`: the
quotient with `a` periods is `a` times the quotient with one, modulo `P`.

*Faithfulness: FAITHFUL (`exp_quotient` and `p_value_exp`).* -/
theorem exp_quotient_multiple {P : ℕ} (hP : 0 < P) {m : ℤ} {n : ℕ} (hmn : (P : ℤ) ∣ m ^ n - 1) (a x : ℕ) :
    (m ^ (x + a * n) - m ^ x) / (P : ℤ) ≡ a * ((m ^ (x + n) - m ^ x) / (P : ℤ)) [ZMOD P] := by
  rw [p_value_exp hP hmn]
  exact exp_quotient hP hmn a x

/-- **`page113.jpg`: "Since there are only P − 1 remainders available, we can write
F₁ = {n f₁(1, 1); 1 ≤ n ≤ P − 1} (mod P)"** (left-hand page) **and lines 5016–5018:** "If f₁(1, 1) ≢ 0 (mod P)
then F₁ = {n; 1 ≤ n ≤ P − 1} (mod P) as ⟨n f₁(1, 1)⟩ is a residual system."

The values `(a/b)·v` with `a, b ≢ 0` are the products `n·v`, `n ≢ 0`; and when `v ≢ 0` these are all the
residues except 0. So the set of derivatives (the principal value apart) has `P − 1` members, or `P` with
`a = 0`: far fewer than the `P(P − 1)` symbols.

*Faithfulness: FAITHFUL, DETAIL ADDED.* -/
theorem values {P : ℕ} [Fact P.Prime] (v : ZMod P) :
    {w : ZMod P | ∃ a b : ZMod P, a ≠ 0 ∧ b ≠ 0 ∧ w = a / b * v} = {w | ∃ n : ZMod P, n ≠ 0 ∧ w = n * v} ∧
    (v ≠ 0 → {w : ZMod P | ∃ n : ZMod P, n ≠ 0 ∧ w = n * v} = {w | w ≠ 0}) := by
  constructor
  · ext w
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      exact ⟨a / b, div_ne_zero ha hb, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, 1, hn, one_ne_zero, by rw [div_one]⟩
  · intro hv
    ext w
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact mul_ne_zero hn hv
    · intro hw
      exact ⟨w / v, div_ne_zero hw hv, by rw [div_mul_cancel₀ w hv]⟩

/-! ## "Modification in the concept of Ch-4" (lines 4954–4989; `page112.jpg`)

"The modulo operator is valid only when the operand is a rational no. or a surd with rational powers
["proper" and "integral" are struck out on the page]. In the relation, these are defined as follows." The
chapter meant is Chapter 2 (the "modifiable entity", the remainder bracket); the page has "Ch-4", and the
notebook had headed a continuation of Chapter 2 "Chapter-4 contd." before (`page88.jpg`). These are definitions of
`E ≡ a (mod P)` for an expression `E` that is not a whole number; they replace the heuristic use of the
bracket on surds in Chapter 2 (lines 788–817, 981–999). -/

/-- **Notebook lines 4963–4974, definition 1).** "If a is an integer, and p and q are two relatively prime
integers such that q ≢ 0 (mod P) then p/q ≡ a (mod P) ⟹ p ≡ aq (mod P)."

It agrees with division among the residues: `p/q = a` in `ZMod P` exactly when `p = a·q` there.

*Faithfulness: FAITHFUL (the definition, checked against the library's meaning of a fraction modulo `P`).* -/
theorem definition_1 {P : ℕ} [Fact P.Prime] (p q a : ℤ) (hq : (q : ZMod P) ≠ 0) :
    (p : ZMod P) / (q : ZMod P) = (a : ZMod P) ↔ p ≡ a * q [ZMOD P] := by
  rw [div_eq_iff hq, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  rfl

/-- **Notebook lines 4975–4985, definitions 2) and 3).** "2) If p, q are two integers, then
ᵠ√p ≡ a (mod P) ⟹ p ≡ a^q (mod P). 3) If b, a₁, …, a_n, p₁, …, p_n are integers such that
p = ^{p₁}√a₁ + ^{p₂}√a₂ + … + ^{p_n}√a_n + b then p ≡ a (mod P) ⟹ f(a) ≡ 0 (mod P) where f(x) is a polynomial in
x with integral coefficients and f(p) = 0."

The whole number `a` is an equivalent of the number `p` modulo `P` when `a` is a root, modulo `P`, of a
polynomial with whole coefficients that has `p` for a root. (2) is the case `f = x^q − p`.) In modern terms:
`a` is the image of the algebraic number `p` under a reduction modulo a prime above `P`; Chapter 2 called
such an `a` an "integer equivalent". -/
def IsEquivalentMod (P : ℕ) (f : Polynomial ℤ) (a : ℤ) : Prop := (P : ℤ) ∣ f.eval a

/-- Definition 2) is definition 3) for the polynomial `x^q − p`. -/
theorem definition_2 (P : ℕ) (p a : ℤ) (q : ℕ) :
    IsEquivalentMod P (Polynomial.X ^ q - Polynomial.C p) a ↔ p ≡ a ^ q [ZMOD P] := by
  unfold IsEquivalentMod
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  rw [Int.modEq_iff_dvd]

/-- **Notebook lines 4970–4971 and 4985 (the footnote, in the top margin of the page).** "* Such a polynomial
always exist for a given p according to the theorem in (Dec 21)", to the star at "f(p) = 0 *": a sum of roots
of whole numbers, plus a whole number, is a root of a polynomial with whole coefficients (and leading
coefficient 1).

The theorem of "Dec 21" is cited, not given here. Classical: the algebraic integers are closed under
addition (Dedekind; Eisenstein).

*Faithfulness: STATEMENT ONLY (cited by the notebook from another place; from the library).* -/
theorem such_a_polynomial_exists {n : ℕ} (s : Fin n → ℝ) (a : Fin n → ℤ) (p : Fin n → ℕ) (b : ℤ)
    (hp : ∀ i, 0 < p i) (hs : ∀ i, s i ^ p i = a i) :
    ∃ f : Polynomial ℤ, f.Monic ∧ Polynomial.aeval (∑ i, s i + b) f = 0 := by
  have hi : ∀ i, IsIntegral ℤ (s i) := fun i => by
    apply IsIntegral.of_pow (hp i)
    rw [hs i]
    exact isIntegral_algebraMap
  have hsum : IsIntegral ℤ (∑ i, s i + (b : ℝ)) :=
    (IsIntegral.sum _ fun i _ => hi i).add isIntegral_algebraMap
  obtain ⟨f, hf, hf0⟩ := hsum
  exact ⟨f, hf, by rwa [Polynomial.aeval_def]⟩

/-- **Notebook lines 4986–4989, the Note (as the page has it).** "Here, if p ≡ a (mod P) and p ≡ b (mod P)
⇏ a ≡ b (mod P). Since ᵖ√a has p roots": the equivalent is not unique. For `√2` modulo 7 both 3 and 4 serve
(`3² = 9`, `4² = 16`), and `3 ≢ 4`.

*Faithfulness: FAITHFUL, DETAIL ADDED (an instance supplied).* -/
theorem equivalent_not_unique :
    IsEquivalentMod 7 (Polynomial.X ^ 2 - Polynomial.C 2) 3 ∧
    IsEquivalentMod 7 (Polynomial.X ^ 2 - Polynomial.C 2) 4 ∧ ¬ (3 : ℤ) ≡ 4 [ZMOD 7] := by
  refine ⟨?_, ?_, by decide⟩
  · rw [definition_2]; decide
  · rw [definition_2]; decide

/-! ## "An important note: An ordered set" (lines 5020–5027; `page113.jpg`, right)

"An ordered set — If a₁, a₂, …, a_n is a set of elements such that the order is important then the set is
represented as follows: A = {a₁, {a₁, a₂}, {a₁, a₂, a₃}, …, {a₁, a₂, …, a_n}}. Quite clearly, A is unique for a
particular order of ⟨a_n⟩."

A sequence coded as the set of its beginnings. In modern terms this is the idea of Kuratowski's ordered
pair `{{a}, {a, b}}` (1921) carried to `n` terms; for `n = 2` the notebook's `{a₁, {a₁, a₂}}` is the short
form of that pair. Here the first member is taken as `{a₁}` so that all members are sets. -/

/-- The notebook's set `A` for the sequence `a₁, …, a_n`: `{{a₁}, {a₁, a₂}, …, {a₁, …, a_n}}`. -/
def chain {α : Type*} [DecidableEq α] : List α → Finset (Finset α)
  | [] => ∅
  | a :: l => insert {a} ((chain l).image (insert a))

example : chain [1, 2, 3] = {{1}, {1, 2}, {1, 2, 3}} := by decide

/-- Every member of the set is a non-empty set of terms of the sequence. -/
theorem mem_chain {α : Type*} [DecidableEq α] {l : List α} {S : Finset α} (h : S ∈ chain l) :
    S.Nonempty ∧ ∀ x ∈ S, x ∈ l := by
  induction l generalizing S with
  | nil => simp [chain] at h
  | cons a l ih =>
    simp only [chain, Finset.mem_insert, Finset.mem_image] at h
    rcases h with rfl | ⟨T, hT, rfl⟩
    · exact ⟨Finset.singleton_nonempty a, fun x hx => by simp [Finset.mem_singleton.mp hx]⟩
    · refine ⟨Finset.insert_nonempty a T, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp
      · exact List.mem_cons_of_mem _ ((ih hT).2 x hx')

/-- **Notebook lines 5026–5027.** "Quite clearly, A is unique for a particular order of ⟨a_n⟩": two sequences
of different terms with the same set `A` are the same sequence. True when the terms of each sequence are
all different (`chain_not_injective_with_repeats` for the other case).

*Faithfulness: STATEMENT ONLY ("quite clearly"; proved here by induction on the sequence. Condition added:
no repeated terms).* -/
theorem chain_injective {α : Type*} [DecidableEq α] :
    ∀ l l' : List α, l.Nodup → l'.Nodup → chain l = chain l' → l = l' := by
  intro l
  induction l with
  | nil =>
    intro l' _ _ h
    cases l' with
    | nil => rfl
    | cons b l'' =>
      have : ({b} : Finset α) ∈ chain (b :: l'') := by simp [chain]
      rw [← h] at this
      simp [chain] at this
  | cons a l ih =>
    intro l' hl hl' h
    cases l' with
    | nil =>
      have : ({a} : Finset α) ∈ chain (a :: l) := by simp [chain]
      rw [h] at this
      simp [chain] at this
    | cons b l'' =>
      have hal : a ∉ l := (List.nodup_cons.mp hl).1
      have hbl : b ∉ l'' := (List.nodup_cons.mp hl').1
      -- a set `insert c T` with `T` a member for a sequence without `c` has at least two elements
      have hbig : ∀ (c : α) (m : List α), c ∉ m → ∀ T ∈ chain m, ∀ x : α, insert c T ≠ {x} := by
        intro c m hcm T hT x hEq
        obtain ⟨⟨y, hy⟩, hsub⟩ := mem_chain hT
        have hyc : y ≠ c := fun hyc => hcm (hyc ▸ hsub y hy)
        have h1 : c ∈ ({x} : Finset α) := hEq ▸ Finset.mem_insert_self c T
        have h2 : y ∈ ({x} : Finset α) := hEq ▸ Finset.mem_insert_of_mem hy
        rw [Finset.mem_singleton] at h1 h2
        exact hyc (h2.trans h1.symm)
      -- the one-element member gives the first term
      have hab : a = b := by
        have hmem : ({a} : Finset α) ∈ chain (b :: l'') := by
          rw [← h]
          simp [chain]
        simp only [chain, Finset.mem_insert, Finset.mem_image] at hmem
        rcases hmem with h1 | ⟨T, hT, h1⟩
        · exact Finset.singleton_injective h1
        · exact absurd h1 (hbig b l'' hbl T hT a)
      subst hab
      -- the other members, with the first term taken out, are the set for the rest
      have hrest : chain l = chain l'' := by
        have key : ∀ m m' : List α, a ∉ m → a ∉ m' →
            insert ({a} : Finset α) ((chain m).image (insert a))
              = insert {a} ((chain m').image (insert a)) → chain m ⊆ chain m' := by
          intro m m' ham ham' hEq T hT
          have h1 : insert a T ∈ insert ({a} : Finset α) ((chain m').image (insert a)) := by
            rw [← hEq]
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hT)
          rcases Finset.mem_insert.mp h1 with h2 | h2
          · exact absurd h2 (hbig a m ham T hT a)
          · obtain ⟨T', hT', h3⟩ := Finset.mem_image.mp h2
            have haT : a ∉ T := fun hx => ham ((mem_chain hT).2 a hx)
            have haT' : a ∉ T' := fun hx => ham' ((mem_chain hT').2 a hx)
            have : T' = T := by
              have h4 := congrArg (fun S => S.erase a) h3
              simpa [Finset.erase_insert haT, Finset.erase_insert haT'] using h4
            exact this ▸ hT'
        have h' : insert ({a} : Finset α) ((chain l).image (insert a))
            = insert {a} ((chain l'').image (insert a)) := h
        exact Finset.Subset.antisymm (key l l'' hal hbl h') (key l'' l hbl hal h'.symm)
      rw [ih l'' (List.nodup_cons.mp hl).2 (List.nodup_cons.mp hl').2 hrest]

/-- With a repeated term the set does not fix the order: `a, a, b` and `a, b, b` give the same set
`{{a}, {a, b}}`. -/
theorem chain_not_injective_with_repeats : chain [1, 1, 2] = chain [1, 2, 2] ∧ [1, 1, 2] ≠ [1, 2, 2] := by
  refine ⟨by decide, by decide⟩

end Rediscovery.V3.DerivativesModP4331
