import Mathlib

/-!
# Volume 3, lines 2984–3078: "Chapter-8. Mutual Remainder Series (M·R)"

Notebook: `diary/volume_3/advanced_mathematics.md` lines 2984–3078. Scans `diary3/page67.jpg` (right-hand
page, Saturday 5 June 1999), `page68.jpg` (Monday 7 / Tuesday 8 June) and `page69.jpg` (left-hand page,
Wednesday 9 June), all three read.

The chapter is the notebook's own account of **Euclid's algorithm**: the series of successive remainders of two
numbers, the number of its terms `φ(a, b)` (the number of steps of the algorithm, plus two), and how that number
depends on `a` for a fixed `b`. "The definition is already given" refers to lines 2829–2837 (in the previous
file), where the same series is written with `R₁ = b`, `R₂ = a`.

| Notebook | Meaning | Lean |
|---|---|---|
| `R₁ = a, R₂ = b (a > b), Rₙ = Rₙ₋₂ % Rₙ₋₁` | the mutual remainder series (M·R) of `a`, `b` | `R a b n` (`n ≥ 1`) |
| `Q₁ = a, Q₂ = b, Qₙ = ^{Rₙ₋₂}Q_{Rₙ₋₁}` | the mutual quotient series (M·Q) | `Q a b n` |
| `φ(M·R(a, b))`, then `φ(a, b)` | number of terms: the smallest `n` with `Rₙ = HCF(a, b)` | `phi a b` |
| `⟨φ(b)⟩` | the series `φ(b+1, b), …, φ(2b, b)` | — (statements about `phi (b + m) b`) |
| `△_{Rₙ}(x) = △_{Rₙ}(y)` | `x` and `y` leave the same remainder on division by `Rₙ` | `x ≡ y [MOD R a b n]` |
| `Fₖ` | Fibonacci numbers, `F₁ = F₂ = 1` | `Nat.fib k` |

Lean's `x % 0 = x` continues the series after it reaches `0` exactly as the notebook says at line 2837
("it oscillates becoming 0 and HCF(a, b) again and again"); nothing below depends on that.

Each result names the notebook lines it follows and says how faithful the Lean proof is.
-/

namespace Rediscovery.V3.MutualRemainder

open Nat

/-! ## The definitions (lines 2987–3000; `page67.jpg`, right) -/

/-- **Notebook lines 2987–2989.** "M·R series is a series such that its terms are denoted `Rₙ` given by
`R₁ = a`, `R₂ = b` (`a > b`) (`a, b > 0`) and `Rₙ = Rₙ₋₂ % Rₙ₋₁`, for `n > 2`." The index starts at 1 as in the
notebook; the value at index 0 is a filler and is never used. Modern name: the remainder sequence of Euclid's
algorithm. -/
def R (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => a
  | 2 => b
  | (n + 3) => R a b (n + 1) % R a b (n + 2)

@[simp] theorem R_one (a b : ℕ) : R a b 1 = a := rfl

@[simp] theorem R_two (a b : ℕ) : R a b 2 = b := rfl

theorem R_add_three (a b n : ℕ) : R a b (n + 3) = R a b (n + 1) % R a b (n + 2) := by
  rw [R]

/-- **Notebook line 2991.** "M·Q (Mutual Quotient) series is a related series defined by `Q₁ = a`, `Q₂ = b` and
`Qₙ = ^{Rₙ₋₂}Q_{Rₙ₋₁}`." Modern name: the partial quotients of the continued fraction of `a/b`. -/
def Q (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => a
  | 2 => b
  | (n + 3) => R a b (n + 1) / R a b (n + 2)

theorem Q_add_three (a b n : ℕ) : Q a b (n + 3) = R a b (n + 1) / R a b (n + 2) := by
  rw [Q]

/-- **Notebook line 2992.** "∴ `Rₙ₋₂ = Rₙ₋₁ Qₙ + Rₙ`": the division identity.

*Faithfulness: FAITHFUL. Immediate from the two definitions, as in the notebook.* -/
theorem R_eq_mul_Q_add (a b n : ℕ) : R a b (n + 1) = R a b (n + 2) * Q a b (n + 3) + R a b (n + 3) := by
  rw [R_add_three, Q_add_three]
  exact (Nat.div_add_mod _ _).symm

/-- **Notebook line 2993.** "or, `Qₙ = (Rₙ₋₂ − Rₙ)/Rₙ₋₁`, or `Qₙ₊₁ = (Rₙ₋₁ − Rₙ₊₁)/Rₙ`."

*Faithfulness: FAITHFUL. The identity above solved for `Qₙ`; it needs `Rₙ₋₁ ≠ 0`, which the notebook has for
every term up to the last (property 2).* -/
theorem Q_eq_sub_div (a b n : ℕ) (h : R a b (n + 2) ≠ 0) :
    Q a b (n + 3) = (R a b (n + 1) - R a b (n + 3)) / R a b (n + 2) := by
  have h1 := R_eq_mul_Q_add a b n
  have h2 : R a b (n + 1) - R a b (n + 3) = R a b (n + 2) * Q a b (n + 3) := by omega
  rw [h2, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h)]

/-- **Notebook lines 2996–3000 and the footnote at the head of `page67.jpg` (right): "\* n must be the
smallest no. satisfying it."** "If `Rₙ = HCF(a, b)` then no. of terms of M.R., denoted by `φ(M·R(a, b))`,
`= n`"; "From here on, `φ(M·R(a, b))` will be denoted by `φ(a, b)`."

The number of terms of the series up to and including the highest common factor. In modern terms it is the
number of division steps of Euclid's algorithm plus 2. -/
noncomputable def phi (a b : ℕ) : ℕ := sInf {n : ℕ | 1 ≤ n ∧ R a b n = Nat.gcd a b}

/-! ## Two facts the notebook uses throughout -/

/-- The series of `(b, a % b)` is the series of `(a, b)` with its first term removed. The notebook uses this
in the proof of property 4 of `⟨φ(b)⟩` (line 3053): "`R₂(b+m, b) = R₁(b, m)` ⇒ `R₃(b+m, b) = R₂(b, m)` and
so on." -/
theorem R_shift (a b : ℕ) : ∀ n, 1 ≤ n → R b (a % b) n = R a b (n + 1) := by
  have key : ∀ n, R b (a % b) (n + 1) = R a b (n + 2) ∧ R b (a % b) (n + 2) = R a b (n + 3) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, by rw [R_add_three]; rfl⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show R b (a % b) (k + 3) = R a b (k + 1 + 3)
      rw [R_add_three b (a % b) k, ih.1, ih.2]
      exact (R_add_three a b (k + 1)).symm
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact (key k).1

/-- Two neighbouring terms have the highest common factor of `a` and `b`: the invariant of Euclid's algorithm.
This is what is true of the notebook's property 6 (see `property_6_adjacent`). -/
theorem gcd_R (a b : ℕ) : ∀ n, Nat.gcd (R a b (n + 1)) (R a b (n + 2)) = Nat.gcd a b := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    show Nat.gcd (R a b (k + 2)) (R a b (k + 3)) = Nat.gcd a b
    rw [R_add_three, Nat.gcd_comm (R a b (k + 2)), ← Nat.gcd_rec, Nat.gcd_comm]
    exact ih

/-- **Notebook line 2995: "It can be noted that this series is not indefinite."** Some term of the series is
the highest common factor.

*Faithfulness: STATEMENT ONLY. The notebook only remarks it. Proved here by induction on `b` (Euclid's
algorithm stops).* -/
theorem exists_R_eq_gcd : ∀ b : ℕ, 0 < b → ∀ a : ℕ, ∃ n, 1 ≤ n ∧ R a b n = Nat.gcd a b := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro hb a
    by_cases h : b ∣ a
    · exact ⟨2, by norm_num, by simp [Nat.gcd_eq_right h]⟩
    · have hr : 0 < a % b := Nat.pos_of_ne_zero fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
      obtain ⟨n, hn1, hn⟩ := ih (a % b) (Nat.mod_lt a hb) hr b
      refine ⟨n + 1, by omega, ?_⟩
      rw [← R_shift a b n hn1, hn, Nat.gcd_comm b (a % b), ← Nat.gcd_rec, Nat.gcd_comm]

theorem phi_spec {a b : ℕ} (hb : 0 < b) : 1 ≤ phi a b ∧ R a b (phi a b) = Nat.gcd a b := by
  obtain ⟨n, h1, h2⟩ := exists_R_eq_gcd b hb a
  exact Nat.sInf_mem (s := {n : ℕ | 1 ≤ n ∧ R a b n = Nat.gcd a b}) ⟨n, h1, h2⟩

theorem phi_le {a b n : ℕ} (h1 : 1 ≤ n) (h : R a b n = Nat.gcd a b) : phi a b ≤ n :=
  Nat.sInf_le (s := {n : ℕ | 1 ≤ n ∧ R a b n = Nat.gcd a b}) ⟨h1, h⟩

/-! ## Properties of `Rₙ` (lines 3002–3027; `page67.jpg` right, `page68.jpg` left) -/

/-- **Notebook line 3027, property 7.** "If `b = F(a)`, `φ(a, b) = 2`."

*Faithfulness: FAITHFUL (no proof is written; it is the definition read off: `R₂ = b` is the highest common
factor and `R₁ = a` is not).* -/
theorem property_7 {a b : ℕ} (h : b ∣ a) (hlt : b < a) : phi a b = 2 := by
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with rfl | h0
    · have := Nat.eq_zero_of_zero_dvd h
      omega
    · exact h0
  have hg : Nat.gcd a b = b := Nat.gcd_eq_right h
  obtain ⟨h1, hs⟩ := phi_spec (a := a) hb
  have hle : phi a b ≤ 2 := phi_le (by norm_num) (by simp [hg])
  have hne : phi a b ≠ 1 := by
    intro h1'
    rw [h1', R_one, hg] at hs
    omega
  omega

/-- The step of Euclid's algorithm in terms of `φ`: if `b` does not divide `a`, the series of `(a, b)` has one
term more than the series of `(b, a % b)`. This is the notebook's property 4 of `⟨φ(b)⟩` in general form (see
`phi_property_4`), proved the way the notebook proves that property (lines 3051–3060). -/
theorem phi_step {a b : ℕ} (hb : 0 < b) (hlt : b < a) (h : ¬ b ∣ a) : phi a b = phi b (a % b) + 1 := by
  have hr : 0 < a % b := Nat.pos_of_ne_zero fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
  -- "Also HCF(b+m, b) = HCF(m, b) = HCF(b, m)"
  have hg : Nat.gcd b (a % b) = Nat.gcd a b := by
    rw [Nat.gcd_comm b (a % b), ← Nat.gcd_rec, Nat.gcd_comm]
  obtain ⟨h1, hs⟩ := phi_spec (a := b) hr
  obtain ⟨h1', hs'⟩ := phi_spec (a := a) hb
  apply le_antisymm
  · -- "if Rₙ(b+m, b) = HCF(b+m, b), Rₙ₋₁(b, m) = HCF(b, m)", read from right to left
    apply phi_le (by omega)
    rw [← R_shift a b _ h1, hs, hg]
  · have hne : phi a b ≠ 1 := by
      intro h1''
      rw [h1'', R_one] at hs'
      have : Nat.gcd a b ≤ b := Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)
      omega
    obtain ⟨k, hk⟩ : ∃ k, phi a b = k + 1 := ⟨phi a b - 1, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have : phi b (a % b) ≤ k := phi_le hk1 (by rw [R_shift a b k hk1, ← hk, hs', hg])
    omega

/-- **Notebook lines 2999 and 3004, property 2.** "Also `Rₙ ≠ 0` for `1 ≤ n ≤ φ(M·R)`"; "2. `Rₙ ≠ 0`, for
`n ∈ [1, φ(a, b)]`."

*Faithfulness: STATEMENT ONLY. The notebook lists it without proof. Proved by induction along Euclid's
algorithm.* -/
theorem property_2 : ∀ b : ℕ, 0 < b → ∀ a : ℕ, b < a → ∀ n, 1 ≤ n → n ≤ phi a b → R a b n ≠ 0 := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro hb a hlt n hn1 hn
    by_cases h : b ∣ a
    · rw [property_7 h hlt] at hn
      interval_cases n
      · simp only [R_one]; omega
      · simp only [R_two]; omega
    · have hr : 0 < a % b := Nat.pos_of_ne_zero fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
      rw [phi_step hb hlt h] at hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [zero_add, R_one]; omega
      · rw [← R_shift a b k hk]
        exact ih (a % b) (Nat.mod_lt a hb) hr b (Nat.mod_lt a hb) k hk (by omega)

/-- One step of property 1: each term up to the last is smaller than the one before. -/
theorem R_succ_lt {a b : ℕ} (hb : 0 < b) (hlt : b < a) {n : ℕ} (h1 : 1 ≤ n) (hn : n + 1 ≤ phi a b) :
    R a b (n + 1) < R a b n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rcases k with _ | k
  · simpa using hlt
  · show R a b (k + 3) < R a b (k + 2)
    rw [R_add_three]
    exact Nat.mod_lt _ (Nat.pos_of_ne_zero (property_2 b hb a hlt (k + 2) (by omega) (by omega)))

/-- **Notebook lines 2999 and 3003, property 1.** "It is obvious that `Rₙ > Rₘ`, if `n < m`"; "1. `Rₙ > Rₘ`, if
`m > n`" (for terms up to the last, `m ≤ φ(a, b)`).

*Faithfulness: STATEMENT ONLY ("It is obvious"). A remainder is smaller than its divisor, and the divisors are
not zero by property 2.* -/
theorem property_1 {a b : ℕ} (hb : 0 < b) (hlt : b < a) {n m : ℕ} (h1 : 1 ≤ n) (hnm : n < m)
    (hm : m ≤ phi a b) : R a b m < R a b n := by
  induction m, hnm using Nat.le_induction with
  | base => exact R_succ_lt hb hlt h1 hm
  | succ m hnm ih => exact lt_trans (R_succ_lt hb hlt (by omega) hm) (ih (by omega))

/-- **Notebook lines 3009–3011, property 3**. "3. `△_{Rₙ}(Rₙ₋₁) = △_{Rₙ}(Rₙ₊₁)`. Since `Rₙ₊₁ = ^{Rₙ₋₁}R_{Rₙ}`
∴ `△_{Rₙ}(Rₙ₊₁) = △_{Rₙ}(Rₙ₋₁)`": alternate terms leave the same remainder on division by the term between
them.

*Faithfulness: FAITHFUL.* -/
theorem property_3 (a b n : ℕ) : R a b (n + 3) ≡ R a b (n + 1) [MOD R a b (n + 2)] := by
  rw [R_add_three]
  exact Nat.mod_modEq _ _

/-- **Notebook line 3011.** "∴ `Rₙ = F(Rₙ₋₁ − Rₙ₊₁)`."

*Faithfulness: FAITHFUL.* -/
theorem property_3_dvd (a b n : ℕ) : R a b (n + 2) ∣ R a b (n + 1) - R a b (n + 3) := by
  rw [R_add_three]
  exact Nat.dvd_sub_mod _

/-- **Notebook lines 3019–3020, property 5.** "In this case `Rₙ(c, d) = (c/a) Rₙ(a, b)`", where
`c/a = d/b ∈ N`: multiplying both numbers by `k` multiplies every term by `k`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook states it; the induction along the series is added.* -/
theorem R_mul (k a b : ℕ) : ∀ n, R (k * a) (k * b) n = k * R a b n := by
  have key : ∀ n, R (k * a) (k * b) (n + 1) = k * R a b (n + 1) ∧
      R (k * a) (k * b) (n + 2) = k * R a b (n + 2) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      show R (k * a) (k * b) (m + 3) = k * R a b (m + 3)
      rw [R_add_three, R_add_three, ih.1, ih.2, Nat.mul_mod_mul_left]
  intro n
  rcases n with _ | n
  · simp [R]
  · exact (key n).1

/-- **Notebook line 3019, property 5.** "If `c/a = d/b ∈ N`, then `φ(a, b) = φ(c, d)`."

*Faithfulness: FAITHFUL (from `Rₙ(c, d) = (c/a) Rₙ(a, b)` and the same for the highest common factor, as in
the notebook).* -/
theorem property_5 {k : ℕ} (hk : 0 < k) (a b : ℕ) : phi (k * a) (k * b) = phi a b := by
  unfold phi
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, R_mul, Nat.gcd_mul_left]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, Nat.eq_of_mul_eq_mul_left hk h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2]⟩

/-- **Notebook line 3021.** "∴ `R_{φ(c, d)} = HCF(c, d) = (c/a) R_{φ(a, b)} = (c/a) HCF(a, b)`."

*Faithfulness: FAITHFUL.* -/
theorem property_5_last {k : ℕ} (hk : 0 < k) {a b : ℕ} (hb : 0 < b) :
    R (k * a) (k * b) (phi (k * a) (k * b)) = k * Nat.gcd a b := by
  rw [property_5 hk, R_mul, (phi_spec hb).2]

/-- **Notebook line 3023, property 6, corrected.** "6. `HCF(Rₘ, Rₙ)` is constant for
`1 ≤ m, n ≤ φ(a, b)` and `m ≠ n`." True for neighbouring terms, where the constant is `HCF(a, b)`.

*Faithfulness: CORRECTED. As written (any two different terms) the statement is false:
`property_6_as_written_false`. For neighbouring terms it is the invariant of Euclid's algorithm.* -/
theorem property_6_adjacent (a b n : ℕ) (hn : 1 ≤ n) :
    Nat.gcd (R a b n) (R a b (n + 1)) = Nat.gcd a b := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact gcd_R a b k

/-! ## Fibonacci numbers (lines 3013–3015, property 4; `page68.jpg`, left) -/

/-- For `j ≥ 2`, `F_{j+2}` divided by `F_{j+1}` leaves `F_j`. -/
theorem fib_mod {j : ℕ} (hj : 2 ≤ j) : fib (j + 2) % fib (j + 1) = fib j := by
  rw [fib_add_two, Nat.add_mod_right, Nat.mod_eq_of_lt (fib_lt_fib_succ hj)]

/-- **Notebook line 3013, property 4.** "if `a = Fₖ` and `b = Fₖ₋₁` … The series is given in this case as
`{Fₖ, Fₖ₋₁, Fₖ₋₂, …, 3, 2, 1}`": the `(n+1)`-th term of the series of `F_{k+2}`, `F_{k+1}` is `F_{k+2−n}`, down
to `F₂ = 1`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook writes the series down; the induction is added.* -/
theorem R_fib (k : ℕ) : ∀ n, n ≤ k → R (fib (k + 2)) (fib (k + 1)) (n + 1) = fib (k + 2 - n) := by
  have key : ∀ n, (n ≤ k → R (fib (k + 2)) (fib (k + 1)) (n + 1) = fib (k + 2 - n)) ∧
      (n + 1 ≤ k → R (fib (k + 2)) (fib (k + 1)) (n + 2) = fib (k + 2 - (n + 1))) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ m ih =>
      refine ⟨ih.2, fun h => ?_⟩
      have h1 := ih.1 (by omega)
      have h2 := ih.2 (by omega)
      show R (fib (k + 2)) (fib (k + 1)) (m + 3) = fib (k + 2 - (m + 1 + 1))
      rw [R_add_three, h1, h2]
      obtain ⟨j, rfl⟩ : ∃ j, k = m + j := ⟨k - m, by omega⟩
      have e1 : m + j + 2 - m = j + 2 := by omega
      have e2 : m + j + 2 - (m + 1) = j + 1 := by omega
      have e3 : m + j + 2 - (m + 1 + 1) = j := by omega
      rw [e1, e2, e3]
      exact fib_mod (by omega)
  intro n hn
  exact (key n).1 hn

/-- **Notebook line 3013, property 4.** The number of terms for two neighbouring Fibonacci numbers:
`φ(F_{k+2}, F_{k+1}) = k + 1`. In the notebook's indexing, `φ(Fₖ, Fₖ₋₁) = k − 1` for `k ≥ 3`.

*Faithfulness: FAITHFUL, DETAIL ADDED (the count of the series `{Fₖ, …, 3, 2, 1}`, by induction).* -/
theorem phi_fib (k : ℕ) (hk : 1 ≤ k) : phi (fib (k + 2)) (fib (k + 1)) = k + 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    show phi 2 1 = 2
    exact property_7 (one_dvd 2) (by norm_num)
  | succ k hk ih =>
    have hmod : fib (k + 3) % fib (k + 2) = fib (k + 1) := fib_mod (by omega)
    have hpos : 0 < fib (k + 1) := fib_pos.mpr (by omega)
    have hnd : ¬ fib (k + 2) ∣ fib (k + 3) := by
      intro hd
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    show phi (fib (k + 3)) (fib (k + 2)) = k + 1 + 1
    rw [phi_step (fib_pos.mpr (by omega)) (fib_lt_fib_succ (by omega)) hnd, hmod, ih]

/-- **Notebook line 3014.** "It can be seen easily that M·Q series is given by `{Fₖ, Fₖ₋₁, 1, 1, …, 1, 1}`": every
quotient is 1.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's reason is the next line (`fib_ratio`).* -/
theorem Q_fib (k n : ℕ) (hn : n + 2 ≤ k) : Q (fib (k + 2)) (fib (k + 1)) (n + 3) = 1 := by
  rw [Q_add_three, R_fib k n (by omega)]
  have h2 := R_fib k (n + 1) (by omega)
  rw [show n + 1 + 1 = n + 2 from rfl] at h2
  rw [h2]
  obtain ⟨j, rfl⟩ : ∃ j, k = n + j := ⟨k - n, by omega⟩
  have e1 : n + j + 2 - n = j + 2 := by omega
  have e2 : n + j + 2 - (n + 1) = j + 1 := by omega
  rw [e1, e2, fib_add_two]
  have hlt : fib j < fib (j + 1) := fib_lt_fib_succ (by omega)
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- **Notebook line 3015, corrected.** "Since `1 < Fₖ/Fₖ₋₁ < 2`, if `k > 2`." True for `k > 3`; at `k = 3` the
ratio is `F₃/F₂ = 2`.

*Faithfulness: CORRECTED (a slip of one in the bound; `fib_ratio_fails_at_three`). The quotient `F₃/F₂` is
not one of the quotients of the series, so the conclusion about the M·Q series stands.* -/
theorem fib_ratio {k : ℕ} (hk : 3 < k) : fib (k - 1) < fib k ∧ fib k < 2 * fib (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have h1 : fib j < fib (j + 1) := fib_lt_fib_succ (by omega)
  have h0 : 0 < fib j := fib_pos.mpr (by omega)
  have e : j + 2 - 1 = j + 1 := by omega
  rw [e, fib_add_two]
  omega

theorem fib_ratio_fails_at_three : ¬ (fib 3 < 2 * fib 2) := by decide

/-- **Notebook line 3013, property 4: "In a small range, `φ(a, b)` is maximum, if `a = Fₖ` and `b = Fₖ₋₁`."**
Made precise: a series with `n` terms has `b ≥ Fₙ` and `a ≥ Fₙ₊₁`. This is **Lamé's theorem** (G. Lamé, 1844) on
the number of steps of Euclid's algorithm.

*Faithfulness: STATEMENT ONLY. The notebook states it in words and gives no proof. Proved here by induction
along Euclid's algorithm (`a ≥ b + a % b`).* -/
theorem lame : ∀ b : ℕ, 0 < b → ∀ a : ℕ, b < a → fib (phi a b) ≤ b ∧ fib (phi a b + 1) ≤ a := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro hb a hlt
    by_cases h : b ∣ a
    · rw [property_7 h hlt]
      refine ⟨by rw [fib_two]; omega, ?_⟩
      have h3 : fib (2 + 1) = 2 := by decide
      omega
    · have hr : 0 < a % b := Nat.pos_of_ne_zero fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
      rw [phi_step hb hlt h]
      obtain ⟨h1, h2⟩ := ih (a % b) (Nat.mod_lt a hb) hr b (Nat.mod_lt a hb)
      refine ⟨h2, ?_⟩
      rw [fib_add_two]
      have h3 : b ≤ b * (a / b) := Nat.le_mul_of_pos_right b (Nat.div_pos hlt.le hb)
      have h4 := Nat.div_add_mod a b
      omega

/-- **Notebook line 3013, property 4, in the notebook's form.** Among all pairs `a > b` with `a ≤ F_{k+2}`, the
number of terms is at most `k + 1`, the value for `a = F_{k+2}`, `b = F_{k+1}` (`phi_fib`).

*Faithfulness: STATEMENT ONLY (a consequence of `lame`).* -/
theorem property_4 {a b k : ℕ} (hb : 0 < b) (hlt : b < a) (hk : a ≤ fib (k + 2)) : phi a b ≤ k + 1 := by
  by_contra hcon
  have h1 : fib (k + 3) ≤ fib (phi a b + 1) := fib_mono (by omega)
  have h2 := (lame b hb a hlt).2
  have h3 : fib (k + 2) < fib (k + 3) := fib_lt_fib_succ (by omega)
  omega

/-! ## `φ(a, b)` for a fixed `b` (lines 3032–3078; `page68.jpg` right, `page69.jpg` left) -/

/-- **Notebook lines 3064–3068, Note 1, and lines 3032–3033.** "`φ(a, b) = φ(b + r, b)` where `r = ᵃR_b`. Proof:
`HCF(a, b) = HCF(b + r, b)` and `R₃(a, b) = R₃(b + r, b) = r`. Q.E.D." In general: two values of `a` that leave
the same remainder on division by `b` give the same number of terms.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's two reasons (same highest common factor, same third
term) are what `phi_step` uses.* -/
theorem phi_eq_of_mod_eq {a a' b : ℕ} (hb : 0 < b) (h1 : b < a) (h2 : b < a') (h : a % b = a' % b) :
    phi a b = phi a' b := by
  by_cases hd : b ∣ a
  · have hd' : b ∣ a' := Nat.dvd_of_mod_eq_zero (by rw [← h]; exact Nat.mod_eq_zero_of_dvd hd)
    rw [property_7 hd h1, property_7 hd' h2]
  · have hd' : ¬ b ∣ a' := fun hh => hd (Nat.dvd_of_mod_eq_zero (by rw [h]; exact Nat.mod_eq_zero_of_dvd hh))
    rw [phi_step hb h1 hd, phi_step hb h2 hd', h]

/-- **Notebook lines 3032–3033.** "`φ(a, b)` starts repeating after the fixed interval `b`, i.e.
`φ(b+m, b) = φ(2b+m, b) = φ(3b+m, b)` and so on. It is because `R₃` in all the case is same `= ᵐR_b`."

*Faithfulness: FAITHFUL.* -/
theorem phi_periodic {b m : ℕ} (hb : 0 < b) (hm : 0 < m) (k : ℕ) :
    phi (b + m + k * b) b = phi (b + m) b := by
  apply phi_eq_of_mod_eq hb
  · have : 0 ≤ k * b := Nat.zero_le _
    omega
  · omega
  · exact Nat.add_mul_mod_self_right _ _ _

/-- **Notebook lines 3064–3066, Note 1**, in the notebook's form: `φ(a, b) = φ(b + r, b)`, `r = ᵃR_b`. It needs
`r ≠ 0`; when `r = 0` the value is `φ(2b, b) = 2`.

*Faithfulness: FAITHFUL.* -/
theorem note_1 {a b : ℕ} (hb : 0 < b) (hlt : b < a) (h : ¬ b ∣ a) : phi a b = phi (b + a % b) b := by
  have hr : 0 < a % b := Nat.pos_of_ne_zero fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
  apply phi_eq_of_mod_eq hb hlt (by omega)
  rw [Nat.add_mod_left, Nat.mod_mod]

/-- **Notebook lines 3037–3040, property 1 of `⟨φ(b)⟩`.** "1. `φ(b+1, b) = 3`, if `b > 1`. Proof: `R₁ = b+1`,
`R₂ = b` ⇒ `R₃ = ^{b+1}R_b = 1 = HCF(b, b+1)` ∴ `φ(b+1, b) = 3`."

*Faithfulness: FAITHFUL (the third term is 1; the first two are not).* -/
theorem phi_property_1 {b : ℕ} (hb : 1 < b) : phi (b + 1) b = 3 := by
  have hmod : (b + 1) % b = 1 := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hb]
  have hnd : ¬ b ∣ b + 1 := by
    intro h
    have := Nat.mod_eq_zero_of_dvd h
    omega
  rw [phi_step (by omega) (by omega) hnd, hmod, property_7 (one_dvd b) hb]

/-- **Notebook lines 3042–3045, property 2 of `⟨φ(b)⟩`.** "2. `φ(2b−1, b) = 4`, if `b > 2`. Proof: `R₁ = 2b−1`,
`R₂ = b` ⇒ `R₃ = ^{2b−1}R_b = b−1 ≠ 1`, if `b > 2` ⇒ `R₄ = ᵇR_{b−1} = 1 = HCF(2b−1, b)` ∴ `φ(2b−1, b) = 4`."

*Faithfulness: FAITHFUL.* -/
theorem phi_property_2 {b : ℕ} (hb : 2 < b) : phi (2 * b - 1) b = 4 := by
  -- R₃ = b − 1
  have hmod : (2 * b - 1) % b = b - 1 := by
    have e : 2 * b - 1 = b - 1 + b := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hnd : ¬ b ∣ 2 * b - 1 := by
    intro h
    have := Nat.mod_eq_zero_of_dvd h
    omega
  -- R₄ = 1
  have hmod' : b % (b - 1) = 1 := by
    have h := Nat.add_mod_left (b - 1) 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b), Nat.mod_eq_of_lt (by omega : 1 < b - 1)] at h
    exact h
  have hnd' : ¬ (b - 1) ∣ b := by
    intro h
    have := Nat.mod_eq_zero_of_dvd h
    omega
  rw [phi_step (by omega) (by omega) hnd, hmod, phi_step (by omega) (by omega) hnd', hmod',
    property_7 (one_dvd _) (by omega)]

/-- **Notebook lines 3047–3048, property 3 of `⟨φ(b)⟩`.** "3. `φ(2b, b) = 2`, if `b ≥ 1`. Proof: `R₁ = 2b`,
`R₂ = b = HCF(2b, b)` ∴ `φ(2b, b) = 2`."

*Faithfulness: FAITHFUL.* -/
theorem phi_property_3 {b : ℕ} (hb : 1 ≤ b) : phi (2 * b) b = 2 :=
  property_7 (Dvd.intro_left 2 rfl) (by omega)

/-- **Notebook lines 3051–3060, property 4 of `⟨φ(b)⟩`.** "4. `φ(b+m, b) = φ(b, m) + 1`, if `1 ≤ m < b`. Proof:
`R₁ = b+m`, `R₂ = b` ⇒ `R₃ = ^{b+m}R_b = m` ∴ `R₂(b+m, b) = R₁(b, m)` ⇒ `R₃(b+m, b) = R₂(b, m)` and so on. Also
`HCF(b+m, b) = HCF(m, b) = HCF(b, m)` ∴ if `Rₙ(b+m, b) = HCF(b+m, b)`, `Rₙ₋₁(b, m) = HCF(b, m)`, or
`φ(b, m) = n − 1 = φ(b+m, b) − 1`."

*Faithfulness: FAITHFUL (`phi_step` is this argument, written for any `a` in place of `b + m`).* -/
theorem phi_property_4 {b m : ℕ} (hm : 1 ≤ m) (hmb : m < b) : phi (b + m) b = phi b m + 1 := by
  have hmod : (b + m) % b = m := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hmb]
  have hnd : ¬ b ∣ b + m := by
    intro h
    have := Nat.mod_eq_zero_of_dvd h
    omega
  rw [phi_step (by omega) (by omega) hnd, hmod]

/-- **Notebook lines 3073–3078, Note 2.** "If we know `⟨φ(b)⟩` for `1 ≤ b ≤ m` (say) then `⟨φ(m+1)⟩` can be
completely known. As `φ(m+1+r, m+1)` where `1 ≤ r ≤ m+1` `= φ(m+1, r) + 1`. For `r = 1` to `m`, `φ(m+1, r)` is
known as we know `⟨φ(r)⟩` … Again for `r = m+1`, `φ(2(m+1), m+1) = 2` (known)."

The three facts that make the table of `φ` computable row by row: the step for `1 ≤ r ≤ m`, the value at
`r = m + 1`, and that `φ(m+1, r)` is an entry of the row `⟨φ(r)⟩` (or is 2).

*Faithfulness: FAITHFUL. (The notebook's "= φ(m+1, r) + 1" is right for `r ≤ m` only; at `r = m + 1` it gives
the separate value 2, as the notebook then says.)* -/
theorem note_2 (m r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) :
    phi (m + 1 + r) (m + 1) = phi (m + 1) r + 1 ∧ phi (2 * (m + 1)) (m + 1) = 2 ∧
      (r ∣ m + 1 → phi (m + 1) r = 2) ∧ (¬ r ∣ m + 1 → phi (m + 1) r = phi (r + (m + 1) % r) r) :=
  ⟨phi_property_4 hr (by omega), phi_property_3 (by omega), fun h => property_7 h (by omega),
    fun h => note_1 (by omega) (by omega) h⟩

/-! ## Worked values, and the two statements that are false as written -/

theorem phi_two_one : phi 2 1 = 2 := property_7 (one_dvd 2) (by norm_num)

theorem phi_three_two : phi 3 2 = 3 := phi_property_1 (by norm_num)

theorem phi_four_one : phi 4 1 = 2 := property_7 (one_dvd 4) (by norm_num)

theorem phi_five_two : phi 5 2 = 3 := by
  rw [phi_step (by norm_num) (by norm_num) (by decide)]
  exact congrArg (· + 1) phi_two_one

theorem phi_five_three : phi 5 3 = 4 := by
  rw [phi_step (by norm_num) (by norm_num) (by decide)]
  exact congrArg (· + 1) phi_three_two

theorem phi_five_four : phi 5 4 = 3 := phi_property_1 (by norm_num)

theorem phi_seven_five : phi 7 5 = 4 := by
  rw [phi_step (by norm_num) (by norm_num) (by decide)]
  exact congrArg (· + 1) phi_five_two

theorem phi_eight_five : phi 8 5 = 5 := by
  rw [phi_step (by norm_num) (by norm_num) (by decide)]
  exact congrArg (· + 1) phi_five_three

theorem phi_nine_five : phi 9 5 = 4 := by
  rw [phi_step (by norm_num) (by norm_num) (by decide)]
  exact congrArg (· + 1) phi_five_four

/-- **Property 6 as written is false** (line 3023). The series of 8 and 5 is `8, 5, 3, 2, 1`, with five
terms; `HCF(R₁, R₄) = HCF(8, 2) = 2`, but `HCF(R₁, R₂) = HCF(8, 5) = 1`. -/
theorem property_6_as_written_false :
    phi 8 5 = 5 ∧ Nat.gcd (R 8 5 1) (R 8 5 4) = 2 ∧ Nat.gcd (R 8 5 1) (R 8 5 2) = 1 := by
  refine ⟨phi_eight_five, ?_, ?_⟩
  · have h4 : R 8 5 4 = 2 := by simp [R]
    rw [h4]; rfl
  · rfl

/-- **Notebook line 3069: "Here we may note that `φ(m, b) = φ(n, b)` iff `ᵐR_b = ⁿR_b`."** "If" is
`phi_eq_of_mod_eq`. "Only if" is false: `φ(7, 5) = φ(9, 5) = 4` (the series are `7, 5, 2, 1` and
`9, 5, 4, 1`), but 7 and 9 leave different remainders on division by 5.

*Faithfulness: CORRECTED ("iff" should be "if").* -/
theorem note_1_iff_false : phi 7 5 = phi 9 5 ∧ 7 % 5 ≠ 9 % 5 := by
  refine ⟨by rw [phi_seven_five, phi_nine_five], by decide⟩

end Rediscovery.V3.MutualRemainder
