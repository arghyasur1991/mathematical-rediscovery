import Rediscovery.Volume1.Ch2_Sec2_Remainders

/-!
# Volume 1, Chapter 2, §2.3 and §2.4: the n-function, the R-series, complementary remainders

Diary: `diary/volume_1/math_research_diary.md` lines 292–401 (pages 9–12), written January 2005.

Diary notation used in this file (the definitions are in `Defs.lean`):

| Diary | Meaning | Lean |
|---|---|---|
| `ᵃR_b` | remainder of `a` on division by `b` | `a % b` |
| `R_n` (for fixed `m`, `P`) | `ᵐⁿR_P` | `Rn m P n` |
| `ᵐN_P`, the n-function | least `n > 0` with `ᵐⁿR_P = 1` (the order of `m` mod `P`) | `nFn m P` |
| `ᵐS_P`, the R-series | `{R_1, …, R_n}`, `n = ᵐN_P` | `RSeries m P` (a list) |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `P` | a prime number | `P` with `hP : P.Prime` |
| `m < P` (a non-multiple) | `P` is not a factor of `m` | `hm : ¬ P ∣ m` |

Where the diary says `0 < m < P`, the results here ask only that `P` does not divide `m`; nothing more is
used.
-/

namespace Rediscovery.V1.Ch2

/-! ## Small facts used below -/

/-- Helper. Every `R_k` is one of `1, …, P − 1` (diary lines 187–189, page 7). -/
theorem Rn_pos_le {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (k : ℕ) :
    1 ≤ Rn m P k ∧ Rn m P k ≤ P - 1 := by
  have h0 : m ^ k % P ≠ 0 := pow_mod_ne_zero hP hm k
  have hlt : m ^ k % P < P := Nat.mod_lt (m ^ k) hP.pos
  unfold Rn
  omega

/-- Helper. If `P` divides `k + 1` then `k` leaves remainder `P − 1`. (The diary's "`P = F(mᶻ + 1) =
F(mᶻ − (P − 1))`, ∴ `R_z = P − 1`", lines 358–361.) -/
theorem mod_eq_pred_of_dvd_succ {P k : ℕ} (hP : 0 < P) (h : P ∣ k + 1) : k % P = P - 1 := by
  obtain ⟨c, hc⟩ := h
  rcases c with _ | c
  · simp at hc
  · have hk : k = P * c + (P - 1) := by
      have : P * (c + 1) = P * c + P := by ring
      omega
    rw [hk, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- Helper. The converse: if `k` leaves remainder `P − 1` then `P` divides `k + 1`. -/
theorem dvd_succ_of_mod_eq_pred {P k : ℕ} (hP : 0 < P) (h : k % P = P - 1) : P ∣ k + 1 := by
  have hk := Nat.div_add_mod k P
  rw [h] at hk
  refine ⟨k / P + 1, ?_⟩
  rw [mul_add, mul_one]
  omega

/-- Helper. A way to compute the n-function: `n` works and nothing smaller does (the definition, diary
line 294). -/
theorem nFn_eq_of_min {m P n : ℕ} (hn : 0 < n) (h1 : m ^ n % P = 1)
    (hmin : ∀ k, 0 < k → k < n → m ^ k % P ≠ 1) : nFn m P = n := by
  apply Nat.le_antisymm (nFn_le hn h1)
  by_contra hlt
  have hlt' : nFn m P < n := Nat.lt_of_not_le hlt
  have hne : {n : ℕ | 0 < n ∧ m ^ n % P = 1}.Nonempty := ⟨n, hn, h1⟩
  have hmem := Nat.sInf_mem hne
  exact hmin (nFn m P) hmem.1 hlt' hmem.2

/-! ## §2.3: the n-function and the R-series (pages 9–10)

The definitions (diary lines 294, 297, 303–304) are `nFn`, `Rn` and `RSeries` in `Defs.lean`.
Line 296, "we have already seen that ᵐN_P = F(P−1)", is `nFn_dvd_pred` there; it rests on the gap in
Theorem 1. -/

/-- Helper. The R-series has `ᵐN_P` terms. -/
theorem rseries_length (m P : ℕ) : (RSeries m P).length = nFn m P := by
  simp [RSeries]

/-- Helper. **Diary lines 303–304 (page 10), the definition unfolded.** `a` comes in the R-series of `m`
exactly when `a = R_x` for some `1 ≤ x ≤ ᵐN_P`. -/
theorem mem_rseries {m P r : ℕ} : r ∈ RSeries m P ↔ ∃ x, 1 ≤ x ∧ x ≤ nFn m P ∧ r = Rn m P x := by
  unfold RSeries
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have := List.mem_range.mp hi
    exact ⟨i + 1, by omega, by omega, rfl⟩
  · rintro ⟨x, hx1, hxn, rfl⟩
    exact ⟨x - 1, List.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel hx1]⟩

/-- **Diary lines 224–242 (page 8) applied to the R-series.** Two different terms `R_x`, `R_y` with
`0 < x < y ≤ ᵐN_P` are never equal: a repetition would give remainder 1 at the smaller exponent `y − x`.

*Faithfulness: FAITHFUL. This is the diary's own "repeated remainder" argument from the proof of
Theorem 1 (`repeat_gives_one`), with the definition of the n-function.* -/
theorem Rn_ne_of_lt {P m x y : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (hx : 0 < x) (hxy : x < y)
    (hy : y ≤ nFn m P) : Rn m P x ≠ Rn m P y := by
  intro h
  -- a repeated remainder gives remainder 1 at the exponent y − x
  have h1 : m ^ (y - x) % P = 1 := repeat_gives_one hP hm hxy h.symm
  -- but 0 < y − x < n, and no such power leaves remainder 1
  exact pow_mod_ne_one_of_lt_nFn (by omega) (by omega) h1

/-- The R-series has no repeated term (the list form of `Rn_ne_of_lt`). -/
theorem rseries_nodup {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) : (RSeries m P).Nodup := by
  unfold RSeries
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj hij
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact Rn_ne_of_lt hP hm (by omega) (by omega : i + 1 < j + 1) (by omega) hij
  · exact Rn_ne_of_lt hP hm (by omega) (by omega : j + 1 < i + 1) (by omega) hij.symm

/-- **Diary line 297 (page 9).** "ᵐN_P = P−1 implies that ᵐR_P, ᵐ²R_P to ᵐ^(P−1)R_P contains all the nos.
from 1 to P−1 without repetition."

In modern words: if `m` has order `P − 1` then `m` is a primitive root mod `P`, and its powers run
through every non-zero residue once.

*Faithfulness: STATEMENT ONLY. The diary gives no argument. Proved here from the diary's own tools: the
terms do not repeat (`Rn_ne_of_lt`), there are `P − 1` of them, and each is one of the `P − 1` numbers
`1, …, P − 1`.* -/
theorem rseries_full {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (h : nFn m P = P - 1) :
    (RSeries m P).Nodup ∧ ∀ r, r ∈ RSeries m P ↔ 1 ≤ r ∧ r ≤ P - 1 := by
  have nodup := rseries_nodup hP hm
  refine ⟨nodup, ?_⟩
  -- every term is one of 1, …, P − 1
  have sub : (RSeries m P).toFinset ⊆ Finset.Icc 1 (P - 1) := by
    intro r hr
    obtain ⟨x, -, -, rfl⟩ := mem_rseries.mp (List.mem_toFinset.mp hr)
    exact Finset.mem_Icc.mpr (Rn_pos_le hP hm x)
  -- there are P − 1 different terms
  have card : (Finset.Icc 1 (P - 1)).card ≤ (RSeries m P).toFinset.card := by
    rw [List.toFinset_card_of_nodup nodup, rseries_length, h, Nat.card_Icc]
    omega
  -- so the terms are all of 1, …, P − 1
  have eq := Finset.eq_of_subset_of_card_le sub card
  intro r
  rw [← List.mem_toFinset, eq, Finset.mem_Icc]

/-- **Diary lines 312–313 (page 10): `m + m² + … + mⁿ = (m^(n+1) − m)/(m − 1)`**, written without
division: `(m + m² + … + mⁿ)(m − 1) + m = m^(n+1)`. The sum of a geometric progression.

*Faithfulness: STATEMENT ONLY. The diary quotes the formula without proof; proved here by induction on
`n`.* -/
theorem geometric_sum (m n : ℕ) (hm : 1 ≤ m) :
    ((List.range n).map fun i => m ^ (i + 1)).sum * (m - 1) + m = m ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      add_mul, add_right_comm, ih]
    -- m^(k+1) + m^(k+1) (m − 1) = m^(k+2)
    obtain ⟨c, rfl⟩ : ∃ c, m = c + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring

/-- **Diary lines 306–320 (page 10), result (3) of §2.3.** "P = F(R₁ + R₂ + … + Rₙ)": the terms of an
R-series add up to a multiple of `P`.

In modern words: the elements of the subgroup generated by `m` in the non-zero residues mod `P` sum
to 0, unless the subgroup is trivial.

**The statement as written is false for `m = 1`** (and for any `m` leaving remainder 1): then
`ᵐN_P = 1`, the R-series is `{1}`, and `P` does not divide 1. The diary's proof divides by `m − 1`
(`ᵐ⁄₍ₘ₋₁₎ (mⁿ − 1)`), which is not possible when `m = 1`, and in general needs `P ≠ F(m − 1)`. With
the hypothesis `ᵐR_P ≠ 1` added (for `m < P` this just says `m ≠ 1`) the proof goes through.

*Faithfulness: CORRECTED. The hypothesis `m % P ≠ 1` is added; the proof then follows the diary
(replace each `R_i` by `mⁱ`, sum the geometric progression, use `P = F(mⁿ − 1)`), with the division
by `m − 1` justified.* -/
theorem rseries_sum_dvd {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (hm1 : m % P ≠ 1) :
    P ∣ (RSeries m P).sum := by
  have m_pos : 0 < m := Nat.pos_of_ne_zero (fun h0 => hm (h0 ▸ dvd_zero P))
  -- the list m, m², …, mⁿ
  obtain ⟨pows, hpows⟩ : ∃ pows : List ℕ, pows = (List.range (nFn m P)).map fun i => m ^ (i + 1) :=
    ⟨_, rfl⟩
  -- (R₁ + R₂ + … + Rₙ) R_P = (m + m² + … + mⁿ) R_P      [note (i) of §2.2]
  have h1 : (RSeries m P).sum % P = pows.sum % P := by
    have hmap : RSeries m P = pows.map (· % P) := by
      rw [hpows, List.map_map]; rfl
    rw [hmap]
    exact (remainder_list_sum P pows).symm
  -- (m + m² + … + mⁿ)(m − 1) = m^(n+1) − m = m (mⁿ − 1)
  have h2 : pows.sum * (m - 1) = m * (m ^ nFn m P - 1) := by
    have g := geometric_sum m (nFn m P) m_pos
    rw [← hpows] at g
    have hpow : m ^ (nFn m P + 1) = m * (m ^ nFn m P - 1) + m := by
      have h1le : 1 ≤ m ^ nFn m P := Nat.one_le_pow _ _ m_pos
      obtain ⟨c, hc⟩ : ∃ c, m ^ nFn m P = c + 1 := ⟨m ^ nFn m P - 1, by omega⟩
      rw [pow_succ, hc, Nat.add_sub_cancel]
      ring
    omega
  -- ∵ P = F(mⁿ − 1)
  have h3 : P ∣ m ^ nFn m P - 1 := by
    have h : 1 ≡ m ^ nFn m P [MOD P] := by
      rw [Nat.ModEq, pow_nFn_mod hP hm, Nat.mod_eq_of_lt hP.one_lt]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ m_pos)).mp h
  -- so P = F((m + … + mⁿ)(m − 1))
  have h4 : P ∣ pows.sum * (m - 1) := by
    rw [h2]
    exact Dvd.dvd.mul_left h3 m
  -- the step the diary leaves out: P ≠ F(m − 1), because m does not leave remainder 1
  have h5 : ¬ P ∣ m - 1 := by
    intro hdiv
    have h : 1 ≡ m [MOD P] := (Nat.modEq_iff_dvd' m_pos).mpr hdiv
    rw [Nat.ModEq, Nat.mod_eq_of_lt hP.one_lt] at h
    exact hm1 h.symm
  -- hence P = F(m + … + mⁿ)
  have h6 : P ∣ pows.sum := (hP.dvd_mul.mp h4).resolve_right h5
  -- ∴ (R₁ + … + Rₙ) R_P = 0, ∴ P = F(R₁ + … + Rₙ)
  exact Nat.dvd_of_mod_eq_zero (h1.trans (Nat.mod_eq_zero_of_dvd h6))

/-- The counterexample to result (3) as written: for `m = 1`, `P = 7` the R-series is `{1}` and its sum,
1, is not a multiple of 7. -/
theorem rseries_sum_counterexample : RSeries 1 7 = [1] ∧ ¬ 7 ∣ (RSeries 1 7).sum := by
  have h : nFn 1 7 = 1 := nFn_eq_of_min (by norm_num) (by norm_num) (fun k hk0 hk => by omega)
  have hS : RSeries 1 7 = [1] := by
    unfold RSeries
    rw [h]
    simp [Rn]
  rw [hS]
  exact ⟨rfl, by norm_num⟩

/-! ## §2.4: theorems on the R-series (pages 10–12) -/

/-- Helper. **Diary line 323 (page 10).** `ᵐ⁰R_P = 1`. -/
theorem R_zero {P : ℕ} (hP : P.Prime) (m : ℕ) : Rn m P 0 = 1 := by
  unfold Rn
  rw [pow_zero, Nat.mod_eq_of_lt hP.one_lt]

/-- **Diary line 323 (page 10).** "For convenience, we denote R_(P−1) as R₀, since
ᵐ⁰R_P = ᵐ^(P−1)R_P = 1."

*Faithfulness: FAITHFUL. This is Theorem 1, in the form of its corollary with `k = 0`, `q = 1`.* -/
theorem R_pred_eq_R_zero {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) : Rn m P (P - 1) = Rn m P 0 := by
  have h := corollary_1 hP hm 0 1
  rw [zero_add, one_mul] at h
  exact h

/-- **Diary lines 325–337 (page 10), theorem (1) of §2.4.** "R_x and R_y be ᵐˣR_P and ᵐʸR_P respectively
then ⁽ᴿˣᴿʸ⁾R_P = R_(x+y)."

In modern words: `k ↦ mᵏ mod P` turns addition of exponents into multiplication mod `P`. Nothing
about `P` being prime is used.

*Faithfulness: FAITHFUL. `mˣ = Pq₁ + R_x`, `mʸ = Pq₂ + R_y`, multiply, and compare with
`m^(x+y) = Pq + R_(x+y)`, as the diary does.* -/
theorem R_mul (m P x y : ℕ) : (Rn m P x * Rn m P y) % P = Rn m P (x + y) := by
  -- Let m^x = P q₁ + R_x, m^y = P q₂ + R_y
  have hx : m ^ x = P * (m ^ x / P) + Rn m P x := (Nat.div_add_mod (m ^ x) P).symm
  have hy : m ^ y = P * (m ^ y / P) + Rn m P y := (Nat.div_add_mod (m ^ y) P).symm
  -- ∴ m^x · m^y = P (P q₁ q₂ + q₁ R_y + q₂ R_x) + R_x R_y = P q₃ + R_x R_y
  have hprod : m ^ (x + y)
      = P * (P * (m ^ x / P) * (m ^ y / P) + (m ^ x / P) * Rn m P y + (m ^ y / P) * Rn m P x)
        + Rn m P x * Rn m P y := by
    calc m ^ (x + y) = m ^ x * m ^ y := pow_add m x y
      _ = (P * (m ^ x / P) + Rn m P x) * (P * (m ^ y / P) + Rn m P y) := by rw [← hx, ← hy]
      _ = P * (P * (m ^ x / P) * (m ^ y / P) + (m ^ x / P) * Rn m P y + (m ^ y / P) * Rn m P x)
            + Rn m P x * Rn m P y := by ring
  -- but m^(x+y) = P q + R_(x+y);  ∴ R_(x+y) = (R_x R_y) R_P
  show (Rn m P x * Rn m P y) % P = m ^ (x + y) % P
  rw [hprod, Nat.mul_add_mod]

/-- **Diary lines 339–340 (page 10).** "We can easily extend the theorem to a finite number of
remainders: ⁽ᴿˣ¹·ᴿˣ²…ᴿˣⁿ⁾R_P = R_(x₁+x₂+…+xₙ)."

The exponents `x₁, …, xₙ` are the list `xs`.

*Faithfulness: FAITHFUL, DETAIL ADDED. "Easily extend" is made an induction on the number of
remainders, each step being theorem (1).* -/
theorem R_list_prod (m P : ℕ) (xs : List ℕ) : (xs.map (Rn m P)).prod % P = Rn m P xs.sum := by
  induction xs with
  | nil => simp [Rn]
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, List.sum_cons]
    calc (Rn m P x * (xs.map (Rn m P)).prod) % P
        = (Rn m P x * Rn m P xs.sum) % P := remainder_mul (Nat.mod_mod (m ^ x) P) ih
      _ = Rn m P (x + xs.sum) := R_mul m P x xs.sum

/-! ### (2) Complementary remainders (page 11)

**Diary line 346.** "If (x, y) < P and R_x + R_y = P, then R_x and R_y are said to be complementary
remainders." In Lean the condition is written out: `Rn m P x + Rn m P y = P`. -/

/-- **Diary lines 350–352 (page 11).** "We have mˣ = Pq₁ + R_x …(i), m^(x+z) = Pq₂ + R_(x+z) …(ii).
Adding, mˣ(mᶻ + 1) = P(q₁ + q₂) + R_x + R_(x+z)."

*Faithfulness: FAITHFUL. The diary's two lines, added.* -/
theorem complementary_adding (m P x z : ℕ) :
    m ^ x * (m ^ z + 1)
      = P * (m ^ x / P + m ^ (x + z) / P) + (Rn m P x + Rn m P (x + z)) := by
  have hx : m ^ x = P * (m ^ x / P) + Rn m P x := (Nat.div_add_mod (m ^ x) P).symm
  have hy : m ^ (x + z) = P * (m ^ (x + z) / P) + Rn m P (x + z) :=
    (Nat.div_add_mod (m ^ (x + z)) P).symm
  calc m ^ x * (m ^ z + 1) = m ^ x + m ^ (x + z) := by rw [pow_add]; ring
    _ = (P * (m ^ x / P) + Rn m P x) + (P * (m ^ (x + z) / P) + Rn m P (x + z)) := by
        rw [← hx, ← hy]
    _ = P * (m ^ x / P + m ^ (x + z) / P) + (Rn m P x + Rn m P (x + z)) := by ring

/-- **Diary lines 349–363 (page 11), the condition for complementary remainders.** If `y > x` and
`R_x + R_y = P`, then `R_(y−x) = P − 1`. "This is the required condition."

In modern words: `mˣ + mʸ ≡ 0` forces `m^(y−x) ≡ −1 (mod P)`.

The diary asks `y > x` and `x, y < P`; the proof needs only `x ≤ y`.

*Faithfulness: FAITHFUL. Add the two divisions, use `R_x + R_y = P`, cancel `mˣ` (allowed because
`P ≠ F(mˣ)`), and read off the remainder of `mᶻ`.* -/
theorem complementary_condition {P m x y : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (hxy : x ≤ y)
    (h : Rn m P x + Rn m P y = P) : Rn m P (y - x) = P - 1 := by
  -- Let y − x = z
  obtain ⟨z, rfl⟩ : ∃ z, y = x + z := ⟨y - x, by omega⟩
  rw [Nat.add_sub_cancel_left]
  -- adding (i) and (ii): m^x (m^z + 1) = P (q₁ + q₂) + R_x + R_(x+z)
  have hadd := complementary_adding m P x z
  -- complementary: R_x + R_y = P;  ∴ P = F(m^x (m^z + 1))
  have hdvd : P ∣ m ^ x * (m ^ z + 1) := by
    rw [hadd, h]
    exact ⟨m ^ x / P + m ^ (x + z) / P + 1, by ring⟩
  -- ∵ P ≠ F(m^x), we have P = F(m^z + 1)
  have hz : P ∣ m ^ z + 1 :=
    (hP.dvd_mul.mp hdvd).resolve_left (fun hd => hm (hP.dvd_of_dvd_pow hd))
  -- = F(m^z − (P − 1));  ∴ R_z = P − 1
  exact mod_eq_pred_of_dvd_succ hP.pos hz

/-- **Diary line 365 (page 11).** "Hence, if x and y are two nos. < P such that R_(y−x) = P−1, then
R_x + R_y = P."

**Gap in the diary.** This is the converse of what the lines above derive: they start from
`R_x + R_y = P` and arrive at `R_(y−x) = P − 1`. The diary states the converse with "Hence". It is
true, and the same steps run backwards prove it, with one extra step at the end: from
`P = F(R_x + R_y)` to `R_x + R_y = P` one needs `0 < R_x + R_y < 2P`.

*Faithfulness: GAP FILLED. The converse direction is asserted, not proved. Filled from the diary's own
steps read backwards, plus the bound `0 < R_x + R_y < 2P`.* -/
theorem complementary_of_condition {P m x y : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (hxy : x ≤ y)
    (h : Rn m P (y - x) = P - 1) : Rn m P x + Rn m P y = P := by
  obtain ⟨z, rfl⟩ : ∃ z, y = x + z := ⟨y - x, by omega⟩
  rw [Nat.add_sub_cancel_left] at h
  -- R_z = P − 1 means P = F(m^z + 1)
  have hz : P ∣ m ^ z + 1 := dvd_succ_of_mod_eq_pred hP.pos h
  -- so P = F(m^x (m^z + 1)) = F(P (q₁ + q₂) + R_x + R_(x+z))
  have hdvd : P ∣ m ^ x * (m ^ z + 1) := Dvd.dvd.mul_left hz _
  rw [complementary_adding m P x z] at hdvd
  -- so P = F(R_x + R_y)
  have hsum : P ∣ Rn m P x + Rn m P (x + z) := (Nat.dvd_add_right (Dvd.intro _ rfl)).mp hdvd
  -- and 0 < R_x + R_y < 2P, so the sum is P itself
  have bx := Rn_pos_le hP hm x
  have bxz := Rn_pos_le hP hm (x + z)
  have hPpos := hP.pos
  exact Nat.eq_of_dvd_of_lt_two_mul (by omega) hsum (by omega)

/-- **Diary lines 367–388 (pages 11–12).** "We shall now prove that if ᵐN_P = n is even then
R_(n/2) = P−1."

In modern words: if `m` has even order `n` mod a prime `P`, then `m^(n/2) ≡ −1`. Classical (it is the
fact that `x² ≡ 1` has only the solutions `±1` mod a prime).

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's chain: `mⁿ = (m^(n/2))²`, so `P = F(R² − 1)`, so
`P = F(R + 1)` or `F(R − 1)`, so `R = P − 1` or `1`, and `R ≠ 1` by the definition of `ᵐN_P`. Made
explicit: `R² − 1 = (R + 1)(R − 1)`, and that a prime dividing a product divides a factor.* -/
theorem R_half {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (heven : Even (nFn m P)) :
    Rn m P (nFn m P / 2) = P - 1 := by
  have n_pos := nFn_pos hP hm
  obtain ⟨h, hh⟩ := heven
  have hhalf : nFn m P / 2 = h := by omega
  rw [hhalf]
  -- m^n R_P = ((m^(n/2))²) R_P = ((R_(n/2))²) R_P
  have hsq : (Rn m P h * Rn m P h) % P = m ^ nFn m P % P := by
    show (Rn m P h * Rn m P h) % P = Rn m P (nFn m P)
    rw [R_mul, ← hh]
  -- but m^n R_P = 1
  rw [pow_nFn_mod hP hm] at hsq
  have b := Rn_pos_le hP hm h
  -- ∴ P = F((R_(n/2))² − 1) = F((R + 1)(R − 1))
  have hdvd : P ∣ (Rn m P h + 1) * (Rn m P h - 1) := by
    have h1 : 1 ≡ Rn m P h * Rn m P h [MOD P] := by
      rw [Nat.ModEq, hsq, Nat.mod_eq_of_lt hP.one_lt]
    have h2 : P ∣ Rn m P h * Rn m P h - 1 :=
      (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.mpr (by nlinarith [b.1]))).mp h1
    have h3 : (Rn m P h + 1) * (Rn m P h - 1) = Rn m P h * Rn m P h - 1 := by
      obtain ⟨c, hc⟩ : ∃ c, Rn m P h = c + 1 := ⟨Rn m P h - 1, by omega⟩
      rw [hc, Nat.add_sub_cancel]
      have : (c + 1) * (c + 1) = (c + 1 + 1) * c + 1 := by ring
      omega
    rw [h3]
    exact h2
  -- ∴ P = F(R + 1) or F(R − 1), i.e. R = −1 or 1; it cannot be negative, so it is P − 1 or 1
  have hPpos := hP.pos
  rcases hP.dvd_mul.mp hdvd with hplus | hminus
  · -- R + 1 is a multiple of P with 0 < R + 1 ≤ P, so R = P − 1
    have : Rn m P h + 1 = P := Nat.eq_of_dvd_of_lt_two_mul (by omega) hplus (by omega)
    omega
  · -- R − 1 is a multiple of P below P, so R = 1; but R_(n/2) ≠ 1 by the definition of ᵐN_P, ∵ n/2 < n
    have h0 : Rn m P h - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hminus (by omega)
    have hR1 : m ^ h % P = 1 := by
      show Rn m P h = 1
      omega
    exact absurd hR1 (pow_mod_ne_one_of_lt_nFn (by omega) (by omega))

/-- **Diary line 389 (page 12).** "Hence, if ᵐN_P is even, R_x + R_(x+n/2) = P."

In modern words: when the order `n` of `m` is even, the residues `mˣ` and `m^(x+n/2)` are negatives of
each other.

*Faithfulness: FAITHFUL. The condition of line 365 (`complementary_of_condition`, the direction the
diary asserted without proof) applied with `y − x = n/2`, and `R_(n/2) = P − 1`.* -/
theorem complementary_half {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (heven : Even (nFn m P)) (x : ℕ) :
    Rn m P x + Rn m P (x + nFn m P / 2) = P := by
  apply complementary_of_condition hP hm (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel_left]
  exact R_half hP hm heven

/-- **Diary lines 391–401 (page 12), theorem (3) of §2.4.** "If ⁽ᴿˣ⁺ᴿʸ⁾R_P = R_z, then
⁽ᴿ₍ₓ₊ₖ₎ ⁺ ᴿ₍ᵧ₊ₖ₎⁾R_P = R_(z+k), if y − x ≠ n/2."

In modern words: an additive relation `mˣ + mʸ ≡ mᶻ` can be multiplied through by `mᵏ`.

The condition `y − x ≠ n/2` is not needed for the implication, and is left out; its role in the diary is
explained by the note that follows (`R_add_half_undefined`). Nothing about `P` being prime is used.

*Faithfulness: FAITHFUL. `R_(x+k) = (R_x R_k) R_P`, `R_(y+k) = (R_y R_k) R_P`, add, take out `R_k`,
use the hypothesis, and apply theorem (1) again.* -/
theorem R_add_shift {m P x y z : ℕ} (k : ℕ) (h : (Rn m P x + Rn m P y) % P = Rn m P z) :
    (Rn m P (x + k) + Rn m P (y + k)) % P = Rn m P (z + k) := by
  -- we know R_(x+k) = (R_x R_k) R_P and R_(y+k) = (R_y R_k) R_P
  have hx : Rn m P (x + k) = (Rn m P x * Rn m P k) % P := (R_mul m P x k).symm
  have hy : Rn m P (y + k) = (Rn m P y * Rn m P k) % P := (R_mul m P y k).symm
  calc (Rn m P (x + k) + Rn m P (y + k)) % P
      = ((Rn m P x * Rn m P k) % P + (Rn m P y * Rn m P k) % P) % P := by rw [hx, hy]
    _ = (Rn m P x * Rn m P k + Rn m P y * Rn m P k) % P := (remainder_add rfl rfl).symm
    -- = (R_k (R_x + R_y)) R_P
    _ = ((Rn m P x + Rn m P y) * Rn m P k) % P := by rw [add_mul]
    -- = (R_k R_z) R_P
    _ = (Rn m P z * Rn m P k) % P := remainder_mul h (Nat.mod_mod (m ^ k) P)
    -- = R_(k+z)
    _ = Rn m P (z + k) := R_mul m P z k

/-- **Diary line 401 (page 12), the note.** "If y − x = n/2, then ⁽ᴿˣ⁺ᴿʸ⁾R_P = ᴾR_P = 0, ∴ z is
undefined."

Both halves: the sum leaves remainder 0, and no `R_z` is 0.

The diary does not say that `z` exists whenever `y − x ≠ n/2`, and it need not: for `P = 7`, `m = 2`
the R-series is `{2, 4, 1}` and `R₁ + R₂ = 6` is not in it (`R_add_need_not_be_in_series`).

*Faithfulness: FAITHFUL. From `R_x + R_(x+n/2) = P` (line 389).* -/
theorem R_add_half_undefined {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (heven : Even (nFn m P))
    (x : ℕ) :
    (Rn m P x + Rn m P (x + nFn m P / 2)) % P = 0 ∧ ∀ z, Rn m P z ≠ 0 := by
  refine ⟨?_, fun z => pow_mod_ne_zero hP hm z⟩
  rw [complementary_half hP hm heven x, Nat.mod_self]

/-- A check on the note above: for `P = 7`, `m = 2` (where `ᵐN_P = 3` is odd, so `y − x = n/2` never
happens) the sum `R₁ + R₂ = 2 + 4 = 6` is not a term `R_z` for any `z`. So "`z` exists" is an extra
assumption of theorem (3), not a consequence of `y − x ≠ n/2`. -/
theorem R_add_need_not_be_in_series : ∀ z, (Rn 2 7 1 + Rn 2 7 2) % 7 ≠ Rn 2 7 z := by
  intro z
  -- 2^z leaves the same remainder as 2^(z mod 3), since 2³ = 8 = 7 + 1
  have hz : Rn 2 7 z = 2 ^ (z % 3) % 7 := by
    show 2 ^ z % 7 = 2 ^ (z % 3) % 7
    conv_lhs => rw [← Nat.div_add_mod z 3, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  rw [hz]
  have h3 : z % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases (z % 3) <;> simp [Rn]

end Rediscovery.V1.Ch2
