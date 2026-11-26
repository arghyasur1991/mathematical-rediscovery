import Mathlib

/-!
# Volume 3, lines 2951–2969 and 3687–3699: sums of remainders and the quadratic character ("Chapter 1 contd.")

Notebook: `diary/volume_3/advanced_mathematics.md`.

* Lines 2951–2969, "To prove: ⟨Σ ^{ai}R_P + Σ ^{bi}R_P⟩ = ⟨Σ ^{abi}R_P + (P²−1)/8⟩". Scans `diary3/page66.jpg`
  and `page67.jpg` (left-hand page, Friday 4 June; read). This is the first topic that begins in the file
  2641–3276; lines 2943–2949 above it end the previous one.
* Lines 3687–3699, "Chapter 1 Contd.": the exponent `t` and its table.

Both continue the notebook's Chapter 1 (lines 23–451, 1640–1913, 2580–2949), whose result is quoted at line 2956
and line 3688: `q^((P−1)/2)` leaves the remainder `(−1)^((P²−1)/8 + Σ ^{qi}R_P)` on division by `P`.

| Notebook | Meaning | Lean |
|---|---|---|
| `ᵃR_b` | remainder of `a` on division by `b` | `a % b` |
| `Σ ^{ai}R_P` (the sum is over `i = 1, …, (P−1)/2`) | sum of the remainders of `a, 2a, …, ((P−1)/2)a` | `remSum a P` |
| `φ(^{ai}R_P > (P−1)/2) = t₁` ("`φ(x)` denotes no. of times `x` occurs") | how many of those remainders exceed `(P−1)/2` | `big a P` |
| `⟨E⟩` | `E` up to an even number (the exponent of a power of `−1`) | `E % 2`; inside proofs, the cast to `ZMod 2` |
| `q^((P−1)/2) R_P` | the remainder of `q^((P−1)/2)`: `1` or `P − 1` | `(q : ZMod P) ^ (P / 2)`; `legendreSym P q` |

For an odd `P`, `(P − 1)/2` is Lean's `P / 2`.

Each result names the notebook lines it follows and says how faithful the Lean proof is.
-/

namespace Rediscovery.V3.QCSums2641

open Finset

/-- **Notebook lines 2951–2954.** `Σ ^{ai}R_P`: the sum of the remainders of `a·i` for `i = 1, …, (P−1)/2`. -/
def remSum (a P : ℕ) : ℕ := ∑ i ∈ Ico 1 (P / 2 + 1), a * i % P

/-- **Notebook lines 2952–2954.** "Let `φ(^{ai}R_P > (P−1)/2) = t₁` … and `φ(x)` denotes no. of times `x`
occurs": the number of `i` in `1, …, (P−1)/2` for which the remainder of `a·i` exceeds `(P−1)/2`. This is the
exponent in Gauss's lemma. -/
def big (a P : ℕ) : ℕ := #{i ∈ Ico 1 (P / 2 + 1) | P / 2 < a * i % P}

/-! ## What the notebook takes from its earlier pages -/

/-- Folding the remainders of `a, 2a, …, ((P−1)/2)a` into the lower half (`r` or `P − r`, whichever is smaller)
gives `1, 2, …, (P−1)/2` in some order; so a sum over the folded remainders is a sum over `1, …, (P−1)/2`. The
notebook uses this silently at line 2964 ("we can write …"); it is the fact behind Gauss's lemma and is taken
here from the library. -/
theorem fold_sum {P : ℕ} [Fact P.Prime] {a : ℕ} (ha : ¬ P ∣ a) {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ i ∈ Ico 1 (P / 2 + 1), g (min (a * i % P) (P - a * i % P)) = ∑ i ∈ Ico 1 (P / 2 + 1), g i := by
  have ha' : (a : ZMod P) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff a P).mp h)
  have key := ZMod.Ico_map_valMinAbs_natAbs_eq_Ico_map_id P (a : ZMod P) ha'
  have h2 := congrArg (fun m : Multiset ℕ => (m.map g).sum) key
  simp only [Multiset.map_map, Function.comp_def] at h2
  have e : ∀ x : ℕ, ((a : ZMod P) * (x : ZMod P)).valMinAbs.natAbs = min (a * x % P) (P - a * x % P) := by
    intro x
    rw [ZMod.valMinAbs_natAbs_eq_min, ← Nat.cast_mul, ZMod.val_natCast]
  simp only [e] at h2
  exact h2

/-- **Notebook lines 2962–2964** (as on `page67.jpg`): "`^{a(^{bi}R_P)}R_P = P − ^{a(P − ^{bi}R_P)}R_P`, where
`P − ^{bi}R_P ≤ (P−1)/2`", read as a statement about parity. For a remainder `s` (here `s = ^{bi}R_P`), the
remainder of `a·s` has the parity of the remainder of `a·(folded s)`, plus one when `s > (P−1)/2`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The identity is the notebook's; that the two remainders add up to `P`
(their sum is a multiple of `P` between `0` and `2P`) is made explicit.* -/
theorem term_parity {P : ℕ} (hP : P.Prime) (hodd : Odd P) {a s : ℕ} (ha : ¬ P ∣ a) (hs0 : 0 < s)
    (hsP : s < P) :
    ((a * s % P : ℕ) : ZMod 2) =
      ((a * min s (P - s) % P : ℕ) : ZMod 2) + (if P / 2 < s then 1 else 0) := by
  by_cases h : P / 2 < s
  · have hmin : min s (P - s) = P - s := by
      apply min_eq_right
      obtain ⟨u, rfl⟩ := hodd
      omega
    rw [hmin]
    simp only [h, ↓reduceIte]
    have hx0 : a * s % P ≠ 0 := by
      intro h0
      rcases hP.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0) with h1 | h1
      · exact ha h1
      · exact absurd (Nat.le_of_dvd hs0 h1) (by omega)
    -- the two remainders add up to a multiple of P
    have hsum : (a * s % P + a * (P - s) % P) % P = 0 := by
      rw [← Nat.add_mod, ← Nat.mul_add, Nat.add_sub_cancel' hsP.le]
      exact Nat.mul_mod_left a P
    have hxP : a * s % P < P := Nat.mod_lt _ hP.pos
    have hyP : a * (P - s) % P < P := Nat.mod_lt _ hP.pos
    -- so they add up to P itself
    have hxy : a * s % P + a * (P - s) % P = P := by
      obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hsum
      have hc2 : c < 2 := by
        by_contra hh
        have h2 : P * 2 ≤ P * c := Nat.mul_le_mul_left P (by omega)
        omega
      interval_cases c
      · omega
      · omega
    have hP1 : ((P : ℕ) : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr hodd
    have h2 : (2 : ZMod 2) = 0 := rfl
    have hc : ((a * s % P : ℕ) : ZMod 2) + ((a * (P - s) % P : ℕ) : ZMod 2) = 1 := by
      rw [← Nat.cast_add, hxy, hP1]
    linear_combination hc - ((a * (P - s) % P : ℕ) : ZMod 2) * h2
  · have hmin : min s (P - s) = s := by
      apply min_eq_left
      obtain ⟨u, rfl⟩ := hodd
      omega
    rw [hmin]
    simp only [h, ↓reduceIte, add_zero]

/-- **Notebook lines 2956–2964** (in the integers modulo 2). "Now, `Σ ^{abi}R_P = Σ ^{a(^{bi}R_P)}R_P`. If
`^{bi}R_P > (P−1)/2`, we can write `^{a(^{bi}R_P)}R_P = P − ^{a(P − ^{bi}R_P)}R_P` … Since
`φ(^{bi}R_P > (P−1)/2) = t₂`, we can write `⟨Σ ^{a(^{bi}R_P)}R_P⟩ = ⟨t₂ + Σ ^{ai}R_P⟩`." -/
theorem remSum_mul_cast {P : ℕ} [hPf : Fact P.Prime] (hodd : Odd P) {a b : ℕ} (ha : ¬ P ∣ a)
    (hb : ¬ P ∣ b) : ((remSum (a * b) P : ℕ) : ZMod 2) = (big b P : ZMod 2) + (remSum a P : ZMod 2) := by
  have hP := hPf.out
  unfold remSum big
  rw [Finset.card_filter]
  push_cast
  -- term by term: the remainder of a·(b·i) against the remainder of a·(folded remainder of b·i)
  have step : ∀ i ∈ Ico 1 (P / 2 + 1), ((a * b * i % P : ℕ) : ZMod 2) =
      ((a * min (b * i % P) (P - b * i % P) % P : ℕ) : ZMod 2) +
        (if P / 2 < b * i % P then 1 else 0) := by
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    have hiP : i < P := by
      obtain ⟨u, rfl⟩ := hodd
      omega
    have hs0 : 0 < b * i % P := by
      apply Nat.pos_of_ne_zero
      intro h0
      rcases hP.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0) with h1 | h1
      · exact hb h1
      · exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
    have h := term_parity hP hodd ha hs0 (Nat.mod_lt _ hP.pos)
    rw [Nat.mul_mod_mod, ← mul_assoc] at h
    exact h
  rw [Finset.sum_congr rfl step, Finset.sum_add_distrib,
    fold_sum hb (fun j => ((a * j % P : ℕ) : ZMod 2)), add_comm]

/-- `Σ ^{i}R_P` over `i = 1, …, (P−1)/2` is `1 + 2 + … + (P−1)/2 = (P² − 1)/8`. -/
theorem remSum_one {P : ℕ} (hodd : Odd P) : remSum 1 P = (P ^ 2 - 1) / 8 := by
  obtain ⟨u, rfl⟩ := hodd
  unfold remSum
  have h1 : (2 * u + 1) / 2 = u := by omega
  rw [h1]
  have h2 : ∀ i ∈ Ico 1 (u + 1), 1 * i % (2 * u + 1) = i := by
    intro i hi
    have := Finset.mem_Ico.mp hi
    rw [one_mul]
    exact Nat.mod_eq_of_lt (by omega)
  rw [Finset.sum_congr rfl h2]
  have h3 : ∀ n : ℕ, (∑ i ∈ Ico 1 (n + 1), i) * 2 = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Ico_succ_top (by omega), add_mul, ih]
      ring
  have h4 : (2 * u + 1) ^ 2 - 1 = 8 * ∑ i ∈ Ico 1 (u + 1), i := by
    have e : (2 * u + 1) ^ 2 = 4 * (u * (u + 1)) + 1 := by ring
    rw [e, Nat.add_sub_cancel, ← h3 u]
    ring
  rw [h4, Nat.mul_div_cancel_left _ (by norm_num)]

/-- **Notebook line 2956, quoted from the earlier pages of Chapter 1.** "Now `⟨Σ ^{ai}R_P⟩ = ⟨t₁ + (P²−1)/8⟩`,
`⟨Σ ^{bi}R_P⟩ = ⟨t₂ + (P²−1)/8⟩`": the sum of the remainders has the parity of the number of remainders above
`(P−1)/2`, plus `(P²−1)/8`.

*Faithfulness: STATEMENT ONLY at this place (the notebook quotes it; its own derivation is in the previous
files). Proved here as the case `a = 1` of the step above.* -/
theorem remSum_cast {P : ℕ} [Fact P.Prime] (hodd : Odd P) {b : ℕ} (hb : ¬ P ∣ b) :
    ((remSum b P : ℕ) : ZMod 2) = (big b P : ZMod 2) + (((P ^ 2 - 1) / 8 : ℕ) : ZMod 2) := by
  have h1 : ¬ P ∣ 1 := fun h => (Fact.out : P.Prime).one_lt.ne' (Nat.dvd_one.mp h)
  have h := remSum_mul_cast hodd h1 hb
  rwa [one_mul, remSum_one hodd] at h

/-- **Notebook line 2956**, as a statement about remainders on division by 2. -/
theorem remSum_parity {P : ℕ} [Fact P.Prime] (hodd : Odd P) {b : ℕ} (hb : ¬ P ∣ b) :
    remSum b P % 2 = (big b P + (P ^ 2 - 1) / 8) % 2 := by
  have h := remSum_cast hodd hb
  rw [← Nat.cast_add] at h
  exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mp h

/-! ## The result of lines 2951–2969 -/

/-- **Notebook line 2964.** "`⟨Σ ^{a(^{bi}R_P)}R_P⟩ = ⟨t₂ + Σ ^{ai}R_P⟩`."

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's two lines (2652–2654); the rearrangement of the folded
remainders into `1, …, (P−1)/2` is the step it does not mention (`fold_sum`, from the library).* -/
theorem remSum_mul_parity {P : ℕ} [Fact P.Prime] (hodd : Odd P) {a b : ℕ} (ha : ¬ P ∣ a) (hb : ¬ P ∣ b) :
    remSum (a * b) P % 2 = (big b P + remSum a P) % 2 := by
  have h := remSum_mul_cast hodd ha hb
  rw [← Nat.cast_add] at h
  exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mp h

/-- **Notebook lines 2951–2969.** "To prove: `⟨Σ ^{ai}R_P + Σ ^{bi}R_P⟩ = ⟨Σ ^{abi}R_P + (P²−1)/8⟩`", the sums
over `i = 1, …, (P−1)/2`, for an odd prime `P` dividing neither `a` nor `b`.

The notebook: `⟨Σ ^{abi}R_P⟩ = ⟨t₂ + Σ ^{ai}R_P⟩ = ⟨t₂ + t₁ + (P²−1)/8⟩ = ⟨t₁ + (P²−1)/8 + t₂ + (P²−1)/8 +
(P²−1)/8⟩ = ⟨Σ ^{ai}R_P + Σ ^{bi}R_P + (P²−1)/8⟩. Hence the result."

Together with `q^((P−1)/2) R_P = (−1)^((P²−1)/8 + Σ ^{qi}R_P)` this says that the remainder of `q^((P−1)/2)` is
multiplicative in `q`, derived from the sums of remainders alone. Classical content: the multiplicativity of
the Legendre symbol, by the counting behind Gauss's lemma.

*Faithfulness: FAITHFUL, DETAIL ADDED (see `remSum_mul_parity`). The hypotheses (`P` an odd prime, not a
factor of `a` or `b`) are those of the chapter; the statement is false for `P = F(a)`.* -/
theorem sum_parity_mul {P : ℕ} [Fact P.Prime] (hodd : Odd P) {a b : ℕ} (ha : ¬ P ∣ a) (hb : ¬ P ∣ b) :
    (remSum a P + remSum b P) % 2 = (remSum (a * b) P + (P ^ 2 - 1) / 8) % 2 := by
  have h1 := remSum_cast hodd ha
  have h2 := remSum_cast hodd hb
  have h3 := remSum_mul_cast hodd ha hb
  have h22 : (2 : ZMod 2) = 0 := rfl
  have key : ((remSum a P + remSum b P : ℕ) : ZMod 2) =
      ((remSum (a * b) P + (P ^ 2 - 1) / 8 : ℕ) : ZMod 2) := by
    push_cast
    rw [h3, h1, h2]
    ring
  exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mp key

/-- The hypothesis `P ≠ F(a)` cannot be dropped: `P = 3`, `a = 3`, `b = 2`. -/
theorem sum_parity_mul_needs_coprime :
    (remSum 3 3 + remSum 2 3) % 2 ≠ (remSum (3 * 2) 3 + (3 ^ 2 - 1) / 8) % 2 := by
  decide

/-! ## The link with `q^((P−1)/2)` (quoted at lines 2956 and 3688) -/

/-- **Gauss's lemma in the notebook's terms**: the Legendre symbol of `a` is `(−1)^t`, `t = big a P`. From the
library (C. F. Gauss, 1808). -/
theorem legendreSym_eq_neg_one_pow_big {P : ℕ} [Fact P.Prime] (hP2 : P ≠ 2) {a : ℕ} (ha : ¬ P ∣ a) :
    legendreSym P a = (-1) ^ big a P := by
  have ha' : (((a : ℕ) : ℤ) : ZMod P) ≠ 0 := by
    rw [Int.cast_natCast]
    exact fun h => ha ((ZMod.natCast_eq_zero_iff a P).mp h)
  rw [ZMod.gauss_lemma hP2 ha']
  congr 2
  apply Finset.filter_congr
  intro x _
  rw [Int.cast_natCast, ← Nat.cast_mul, ZMod.val_natCast]

theorem neg_one_pow_congr {m n : ℕ} (h : m % 2 = n % 2) : (-1 : ℤ) ^ m = (-1) ^ n := by
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

/-- **Notebook line 2891 (previous file), used at lines 2956 and 3688:** "`q^((P−1)/2) R_P =
(−1)^((P²−1)/8 + Σ [qi mod P])` for all `0 < q < P`."

*Faithfulness: STATEMENT ONLY here (it belongs to lines 2888–2908). Proved from Gauss's lemma in the library
and `remSum_parity`.* -/
theorem legendreSym_eq_neg_one_pow_remSum {P : ℕ} [Fact P.Prime] (hP2 : P ≠ 2) {a : ℕ} (ha : ¬ P ∣ a) :
    legendreSym P a = (-1) ^ ((P ^ 2 - 1) / 8 + remSum a P) := by
  have hodd : Odd P := (Fact.out : P.Prime).odd_of_ne_two hP2
  rw [legendreSym_eq_neg_one_pow_big hP2 ha]
  apply neg_one_pow_congr
  have := remSum_parity hodd ha
  omega

/-! ## "Chapter 1 Contd." (lines 3687–3699) -/

/-- **Notebook line 3690.** "where `t = (q−1)(2P+q−1)/8`." -/
def tExp (P q : ℕ) : ℕ := (q - 1) * (2 * P + q - 1) / 8

/-- For odd `P` and `q`, `t = ((P−1)/2)·((q−1)/2) + (q²−1)/8` exactly: the exponent of the law of quadratic
reciprocity plus the constant of the formula of line 2891. This is how the formula of line 3689 comes out of
the earlier pages. -/
theorem tExp_eq {P q : ℕ} (hP : Odd P) (hq : Odd q) : tExp P q = P / 2 * (q / 2) + (q ^ 2 - 1) / 8 := by
  obtain ⟨u, rfl⟩ := hP
  obtain ⟨v, rfl⟩ := hq
  obtain ⟨w, hw⟩ : ∃ w, v * (v + 1) = 2 * w := by
    obtain ⟨w, hw⟩ := Nat.even_mul_succ_self v
    exact ⟨w, by omega⟩
  unfold tExp
  have e1 : 2 * v + 1 - 1 = 2 * v := by omega
  have e2 : 2 * (2 * u + 1) + (2 * v + 1) - 1 = 4 * u + 2 * v + 2 := by omega
  have e3 : (2 * u + 1) / 2 = u := by omega
  have e4 : (2 * v + 1) / 2 = v := by omega
  have e5 : 2 * v * (4 * u + 2 * v + 2) = 8 * (u * v + w) := by
    have : 2 * v * (4 * u + 2 * v + 2) = 8 * (u * v) + 4 * (v * (v + 1)) := by ring
    rw [this, hw]
    ring
  have e6 : (2 * v + 1) ^ 2 - 1 = 8 * w := by
    have : (2 * v + 1) ^ 2 = 4 * (v * (v + 1)) + 1 := by ring
    rw [this, Nat.add_sub_cancel, hw]
    ring
  rw [e1, e2, e3, e4, e5, e6, Nat.mul_div_cancel_left _ (by norm_num),
    Nat.mul_div_cancel_left _ (by norm_num)]

/-- `Σ ^{ri}R_q` depends on `P` only through `r = ᴾR_q` (line 3691: "`S = Σ ^{ri}R_q`, `r = ᴾR_q`"). -/
theorem remSum_mod (a P : ℕ) : remSum (a % P) P = remSum a P := by
  unfold remSum
  exact Finset.sum_congr rfl fun i _ => Nat.mod_mul_mod a i P

/-- **Notebook lines 3688–3691**, with the Legendre symbol. "When `q` is odd, we know `q^((P−1)/2) R_P =
(−1)^(t+S)`, where `t = (q−1)(2P+q−1)/8` and `S = Σ_{i=1}^{(q−1)/2} ^{ri}R_q`, `r = ᴾR_q`", for two different odd
primes `P`, `q`.

This is the **law of quadratic reciprocity** (Euler, Legendre; first proof Gauss 1796) joined to the formula of
line 2891 for the prime `q`: `(q/P) = (−1)^(((P−1)/2)((q−1)/2)) (P/q)` and `(P/q) = (−1)^((q²−1)/8 + S)`.

*Faithfulness: STATEMENT ONLY. The notebook says "we know" (the derivation is in the earlier files of
Chapter 1). Proved here from the library's law of quadratic reciprocity and `legendreSym_eq_neg_one_pow_remSum`.
`q` is taken to be prime, which the earlier pages assume.* -/
theorem legendreSym_eq_neg_one_pow_t_add_S {P q : ℕ} [Fact P.Prime] [Fact q.Prime] (hP : P ≠ 2)
    (hq : q ≠ 2) (hPq : P ≠ q) : legendreSym P q = (-1) ^ (tExp P q + remSum (P % q) q) := by
  have hPodd : Odd P := (Fact.out : P.Prime).odd_of_ne_two hP
  have hqodd : Odd q := (Fact.out : q.Prime).odd_of_ne_two hq
  have hndvd : ¬ q ∣ P := fun h =>
    hPq (((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : P.Prime)).mp h).symm)
  rw [legendreSym.quadratic_reciprocity' (p := q) (q := P) hq hP,
    legendreSym_eq_neg_one_pow_remSum hq hndvd, ← pow_add, remSum_mod, tExp_eq hPodd hqodd]
  apply neg_one_pow_congr
  rw [Nat.mul_comm (q / 2)]
  omega

/-- **Notebook lines 3688–3691**, in the notebook's own form: `q^((P−1)/2)`, as a remainder on division by
`P`, is `(−1)^(t+S)`.

*Faithfulness: STATEMENT ONLY (the previous theorem, with Euler's criterion from the library).* -/
theorem chapter_1_contd {P q : ℕ} [Fact P.Prime] [Fact q.Prime] (hP : P ≠ 2) (hq : q ≠ 2) (hPq : P ≠ q) :
    (q : ZMod P) ^ (P / 2) = (-1) ^ (tExp P q + remSum (P % q) q) := by
  have h := legendreSym.eq_pow P (q : ℤ)
  rw [legendreSym_eq_neg_one_pow_t_add_S hP hq hPq] at h
  push_cast at h
  exact h.symm

/-- **Notebook lines 3692–3697: "This is a list of `⟨t⟩` when `ᵠR₈` is known":**

| `ᵠR₈` | `⟨t⟩` |
|---|---|
| 1 | 0 |
| 3 | (P+1)/2 |
| 5 | 1 |
| 7 | (P−1)/2 |

*Faithfulness: STATEMENT ONLY. The notebook gives the list without working. Each row is checked by writing
`q = 8k + 1, 3, 5, 7` and `P = 2u + 1`.* -/
theorem t_table {P q : ℕ} (hP : Odd P) :
    (q % 8 = 1 → tExp P q % 2 = 0) ∧ (q % 8 = 3 → tExp P q % 2 = (P + 1) / 2 % 2) ∧
      (q % 8 = 5 → tExp P q % 2 = 1) ∧ (q % 8 = 7 → tExp P q % 2 = (P - 1) / 2 % 2) := by
  obtain ⟨u, rfl⟩ := hP
  unfold tExp
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, q = 8 * k + 1 := ⟨q / 8, by omega⟩
    have e1 : 8 * k + 1 - 1 = 8 * k := by omega
    have e2 : 2 * (2 * u + 1) + (8 * k + 1) - 1 = 4 * u + 8 * k + 2 := by omega
    have e3 : 8 * k * (4 * u + 8 * k + 2) = 8 * (2 * (k * (2 * u + 4 * k + 1))) := by ring
    rw [e1, e2, e3, Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, q = 8 * k + 3 := ⟨q / 8, by omega⟩
    have e1 : 8 * k + 3 - 1 = 8 * k + 2 := by omega
    have e2 : 2 * (2 * u + 1) + (8 * k + 3) - 1 = 4 * u + 8 * k + 4 := by omega
    have e3 : (8 * k + 2) * (4 * u + 8 * k + 4) = 8 * (2 * (2 * (k * u) + 4 * (k * k) + 3 * k) + (u + 1)) := by
      ring
    have e4 : (2 * u + 1 + 1) / 2 = u + 1 := by omega
    rw [e1, e2, e3, e4, Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, q = 8 * k + 5 := ⟨q / 8, by omega⟩
    have e1 : 8 * k + 5 - 1 = 8 * k + 4 := by omega
    have e2 : 2 * (2 * u + 1) + (8 * k + 5) - 1 = 4 * u + 8 * k + 6 := by omega
    have e3 : (8 * k + 4) * (4 * u + 8 * k + 6) = 8 * (2 * (2 * (k * u) + 4 * (k * k) + 5 * k + u + 1) + 1) := by
      ring
    rw [e1, e2, e3, Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, q = 8 * k + 7 := ⟨q / 8, by omega⟩
    have e1 : 8 * k + 7 - 1 = 8 * k + 6 := by omega
    have e2 : 2 * (2 * u + 1) + (8 * k + 7) - 1 = 4 * u + 8 * k + 8 := by omega
    have e3 : (8 * k + 6) * (4 * u + 8 * k + 8) =
        8 * (2 * (2 * (k * u) + 4 * (k * k) + 7 * k + u + 3) + u) := by
      ring
    have e4 : (2 * u + 1 - 1) / 2 = u := by omega
    rw [e1, e2, e3, e4, Nat.mul_div_cancel_left _ (by norm_num)]
    omega

/-- **Notebook line 3699.** "Thus only when `ᵠR₈ = 3 or 7`, `⟨t⟩` depends on `P`. Thus when `ᵠR₈ = 1 or 5`,
`q^((P−1)/2) R_P` depends only on `ᴾR_q = r` and not on `P`": for a prime `q` of the form `4k + 1`, two odd
primes `P`, `P'` that leave the same remainder on division by `q` give the same value.

Classical content: for `q ≡ 1 (mod 4)`, `(q/P) = (P/q)`.

*Faithfulness: FAITHFUL. From the formula `(−1)^(t+S)` and the table, as in the notebook.* -/
theorem depends_only_on_remainder {P P' q : ℕ} [Fact P.Prime] [Fact P'.Prime] [Fact q.Prime]
    (hq4 : q % 4 = 1) (hP : P ≠ 2) (hP' : P' ≠ 2) (hPq : P ≠ q) (hP'q : P' ≠ q) (h : P % q = P' % q) :
    legendreSym P q = legendreSym P' q := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    omega
  have hPodd : Odd P := (Fact.out : P.Prime).odd_of_ne_two hP
  have hP'odd : Odd P' := (Fact.out : P'.Prime).odd_of_ne_two hP'
  rw [legendreSym_eq_neg_one_pow_t_add_S hP hq2 hPq, legendreSym_eq_neg_one_pow_t_add_S hP' hq2 hP'q, h]
  apply neg_one_pow_congr
  have t1 := t_table (q := q) hPodd
  have t2 := t_table (q := q) hP'odd
  have h8 : q % 8 = 1 ∨ q % 8 = 5 := by omega
  rcases h8 with h8 | h8
  · have a1 := t1.1 h8
    have a2 := t2.1 h8
    omega
  · have a1 := t1.2.2.1 h8
    have a2 := t2.2.2.1 h8
    omega

/-- A check of the formula of line 3689 on numbers: `P = 7`, `q = 3`. Here `t = (2·16)/8 = 4`, `r = 1`,
`S = ^{1}R₃ = 1`, and `3³ = 27` leaves `6 = 7 − 1`. -/
example : tExp 7 3 = 4 ∧ remSum (7 % 3) 3 = 1 ∧ 3 ^ (7 / 2) % 7 = 6 := by decide

end Rediscovery.V3.QCSums2641
