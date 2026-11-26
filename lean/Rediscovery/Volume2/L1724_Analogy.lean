import Mathlib
import Rediscovery.Volume1.Ch2_Sec5_NFunction

/-!
# Volume 2, lines 2055–2159: "Analogy", between sets and the number system

Notebook: `diary/volume_2/raw_research_notebook.md` lines 2055–2159. Scans `diary2/page52.jpg` (right-hand
page, lines 2055–2070), `page53.jpg` (lines 2072–2118) and `page54.jpg` (lines 2120–2159), all three read.

## The analogy (lines 2063–2077)

| | Term in sets (cardinal numbers) | Analogy in the number system |
|---|---|---|
| 1 | union, `n(A ∪ B)` | `LCM(a, b)` |
| 2 | intersection, `n(A ∩ B)` | `HCF(a, b)` |
| 3 | `+` for cardinal numbers, `n(A) + n(B)` | `×`, `ab` |
| 4 | `−`, `n(A) − n(B)` | `/`, `a/b` |
| 5 | subtraction `A − B`, `n(A − B)` | `a / HCF(a, b)` |
| 6 | subset, `A ⊆ B` | factor, `a = F(b)` |
| 7 | universal set `U`, `A, B ⊆ U` | a number `M` such that `LCM(a, b) = F(M)` ("needs modification … in a later page": lines 2132–2138) |
| 8 | null set `φ` | `1` |
| 9 | complement `Aᶜ` | `M/a` |
| 10 | elements of a set | prime factors of numbers |

"Symbol for analogically equal is `∝`." Each result below is a pair: a statement about finite sets, and the
statement about whole numbers that the analogy turns it into. **The notebook proves none of them**; it reads
them off the analogy. Both halves are proved here. The number half is true for all positive whole numbers
(not only square-free ones) in results 1–6; result 7 needs the notebook's modified definition of `M`.

In modern terms the analogy is exact, not only suggestive: a positive whole number is the multiset of its
prime factors, `HCF` is the multiset intersection (minimum of exponents) and `LCM` the multiset union
(maximum of exponents); for square-free numbers the multisets are sets, which is the notebook's remark at
line 2149. The number proofs below work prime by prime on the exponents (`fact_gcd`, `fact_lcm`).

## Notation

| Notebook | Lean |
|---|---|
| `n(A)` | `A.card`, for a finite set `A : Finset β` |
| `A − B`, `Aᶜ` (inside `U`) | `A \ B`, `U \ A` |
| `HCF(a, b)`, `LCM(a, b)` | `Nat.gcd a b`, `Nat.lcm a b` |
| `a = F(b)` | `a ∣ b` |
| "all the prime factors are present only once" | `Squarefree a` |
| the set of prime factors of `a` | `a.primeFactors` |
-/

namespace Rediscovery.V2.Analogy

/-! ## Exponents of a prime: the tools for the number half

`a.factorization p` is the power of the prime `p` in `a`. -/

/-- The power of `p` in `HCF(a, b)` is the smaller of the powers in `a` and `b`. -/
theorem fact_gcd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    (Nat.gcd a b).factorization p = min (a.factorization p) (b.factorization p) := by
  rw [Nat.factorization_gcd ha hb]; rfl

/-- The power of `p` in `LCM(a, b)` is the larger of the powers in `a` and `b`. -/
theorem fact_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    (Nat.lcm a b).factorization p = max (a.factorization p) (b.factorization p) := by
  rw [Nat.factorization_lcm ha hb]; rfl

/-- The power of `p` in a product is the sum of the powers. -/
theorem fact_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    (a * b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha hb]; rfl

/-- The power of `p` in an exact quotient is the difference of the powers. -/
theorem fact_div {d n : ℕ} (h : d ∣ n) (p : ℕ) :
    (n / d).factorization p = n.factorization p - d.factorization p := by
  rw [Nat.factorization_div h]; rfl

/-- A factor has a smaller power of every prime. -/
theorem fact_le {d n : ℕ} (hn : n ≠ 0) (h : d ∣ n) (p : ℕ) :
    d.factorization p ≤ n.factorization p :=
  (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hn h) hn).mpr h p

/-- An exact quotient of a non-zero number is not zero. -/
theorem div_ne_zero_of_dvd {d n : ℕ} (hn : n ≠ 0) (h : d ∣ n) : n / d ≠ 0 := by
  intro h0
  have := Nat.div_mul_cancel h
  rw [h0, zero_mul] at this
  exact hn this.symm

/-! ## Results 1 and 2: the cardinal of a union (lines 2083–2087) -/

section Sets

variable {β : Type*} [DecidableEq β]

/-- **Notebook line 2083, result 1), the set half.** `n(A ∪ B) = n(A) + n(B) − n(A ∩ B)`.
Classical (inclusion–exclusion for two sets).

*Faithfulness: STATEMENT ONLY. Quoted as known; from the library's `Finset.card_union_add_card_inter`.* -/
theorem card_union (A B : Finset β) : (A ∪ B).card = A.card + B.card - (A ∩ B).card := by
  have h := Finset.card_union_add_card_inter A B
  omega

/-- **Notebook line 2086, result 2), the set half.** `n(A ∪ B ∪ C) = n(A) + n(B) + n(C) − n(A ∩ B) −
n(B ∩ C) − n(C ∩ A) + n(A ∩ B ∩ C)`. Classical (inclusion–exclusion for three sets).

*Faithfulness: STATEMENT ONLY. Quoted as known. Proved by result 1 twice and the distributive law
`(A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C)` (result 4).* -/
theorem card_union_three (A B C : Finset β) :
    ((A ∪ B ∪ C).card : ℤ) = A.card + B.card + C.card - (A ∩ B).card - (B ∩ C).card - (C ∩ A).card
      + (A ∩ B ∩ C).card := by
  have h1 := Finset.card_union_add_card_inter (A ∪ B) C
  have h2 := Finset.card_union_add_card_inter A B
  have h3 : (A ∪ B) ∩ C = A ∩ C ∪ B ∩ C := Finset.union_inter_distrib_right A B C
  have h4 := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  have h5 : A ∩ C ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x; simp only [Finset.mem_inter]; tauto
  have h6 : C ∩ A = A ∩ C := Finset.inter_comm C A
  rw [h3] at h1
  rw [h5] at h4
  rw [h6]
  omega

end Sets

/-- **Notebook line 2084, result 1), the number half.** `LCM(a, b) = a·b / HCF(a, b)`.

Volume 1 has the same formula as a note on page 13 (`V1.Ch2.lcm_eq_mul_div_hcf`); it is reused here.

*Faithfulness: STATEMENT ONLY. No proof in the notebook; in the library this formula is the definition of
`Nat.lcm`.* -/
theorem lcm_two (a b : ℕ) : Nat.lcm a b = a * b / Nat.gcd a b :=
  Rediscovery.V1.Ch2.lcm_eq_mul_div_hcf a b

/-- **Notebook lines 2111–2113, result 4), the number half.** `HCF(LCM(a, b), c) = LCM(HCF(a, c), HCF(b, c))`.
Classical: the whole numbers under divisibility form a distributive lattice.

On the page the heading "De Morgan's Laws" above this result is struck out, and line 2118 names (4) and (5)
correctly: "the distributive laws".

*Faithfulness: STATEMENT ONLY. No proof in the notebook. Proved prime by prime:
`min(max(x, y), z) = max(min(x, z), min(y, z))`.* -/
theorem hcf_lcm_distrib {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Nat.gcd (Nat.lcm a b) c = Nat.lcm (Nat.gcd a c) (Nat.gcd b c) := by
  have hl := Nat.lcm_ne_zero ha hb
  have h1 : Nat.gcd a c ≠ 0 := Nat.gcd_ne_zero_left ha
  have h2 : Nat.gcd b c ≠ 0 := Nat.gcd_ne_zero_left hb
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left hl) (Nat.lcm_ne_zero h1 h2)
  intro p
  rw [fact_gcd hl hc, fact_lcm ha hb, fact_lcm h1 h2, fact_gcd ha hc, fact_gcd hb hc]
  omega

/-- **Notebook lines 2115–2116, result 5), the number half.** `LCM(HCF(a, b), c) = HCF(LCM(a, c), LCM(b, c))`.
The other distributive law.

*Faithfulness: STATEMENT ONLY. No proof in the notebook. Proved prime by prime:
`max(min(x, y), z) = min(max(x, z), max(y, z))`.* -/
theorem lcm_hcf_distrib {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Nat.lcm (Nat.gcd a b) c = Nat.gcd (Nat.lcm a c) (Nat.lcm b c) := by
  have hg : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha
  have h1 := Nat.lcm_ne_zero ha hc
  have h2 := Nat.lcm_ne_zero hb hc
  apply Nat.eq_of_factorization_eq (Nat.lcm_ne_zero hg hc) (Nat.gcd_ne_zero_left h1)
  intro p
  rw [fact_lcm hg hc, fact_gcd ha hb, fact_gcd h1 h2, fact_lcm ha hc, fact_lcm hb hc]
  omega

/-- **Notebook line 2087, result 2), the number half**, cleared of the division:
`LCM(a, b, c)·HCF(a, b)·HCF(b, c)·HCF(a, c) = abc·HCF(a, b, c)`.

*Faithfulness: STATEMENT ONLY. No proof in the notebook. The proof here is the proof of the set half
(`card_union_three`) translated by the analogy, step for step: result 1 for `LCM(a, b)` and `c`; the
distributive law (result 4); result 1 for `HCF(a, c)` and `HCF(b, c)`; result 1 for `a` and `b`.* -/
theorem lcm_three_mul {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Nat.lcm (Nat.lcm a b) c * (Nat.gcd a b * Nat.gcd b c * Nat.gcd a c) =
      a * b * c * Nat.gcd (Nat.gcd a b) c := by
  -- n((A ∪ B) ∪ C) + n((A ∪ B) ∩ C) = n(A ∪ B) + n(C)
  have e1 : Nat.gcd (Nat.lcm a b) c * Nat.lcm (Nat.lcm a b) c = Nat.lcm a b * c := Nat.gcd_mul_lcm _ _
  -- (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C)
  have e2 : Nat.gcd (Nat.lcm a b) c = Nat.lcm (Nat.gcd a c) (Nat.gcd b c) := hcf_lcm_distrib ha hb hc
  -- n((A ∩ C) ∪ (B ∩ C)) + n(A ∩ B ∩ C) = n(A ∩ C) + n(B ∩ C)
  have e3 : Nat.gcd (Nat.gcd a c) (Nat.gcd b c) * Nat.lcm (Nat.gcd a c) (Nat.gcd b c) =
      Nat.gcd a c * Nat.gcd b c := Nat.gcd_mul_lcm _ _
  -- (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C
  have e4 : Nat.gcd (Nat.gcd a c) (Nat.gcd b c) = Nat.gcd (Nat.gcd a b) c := by
    have hg : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha
    have h1 : Nat.gcd a c ≠ 0 := Nat.gcd_ne_zero_left ha
    have h2 : Nat.gcd b c ≠ 0 := Nat.gcd_ne_zero_left hb
    apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left h1) (Nat.gcd_ne_zero_left hg)
    intro p
    rw [fact_gcd h1 h2, fact_gcd ha hc, fact_gcd hb hc, fact_gcd hg hc, fact_gcd ha hb]
    omega
  -- n(A ∪ B) + n(A ∩ B) = n(A) + n(B)
  have e5 : Nat.gcd a b * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
  rw [e2] at e1
  rw [e4] at e3
  calc Nat.lcm (Nat.lcm a b) c * (Nat.gcd a b * Nat.gcd b c * Nat.gcd a c)
      = Nat.lcm (Nat.lcm a b) c * Nat.gcd a b * (Nat.gcd a c * Nat.gcd b c) := by ring
    _ = Nat.lcm (Nat.lcm a b) c * Nat.gcd a b *
          (Nat.gcd (Nat.gcd a b) c * Nat.lcm (Nat.gcd a c) (Nat.gcd b c)) := by rw [e3]
    _ = Nat.lcm (Nat.gcd a c) (Nat.gcd b c) * Nat.lcm (Nat.lcm a b) c * Nat.gcd a b *
          Nat.gcd (Nat.gcd a b) c := by ring
    _ = Nat.lcm a b * c * Nat.gcd a b * Nat.gcd (Nat.gcd a b) c := by rw [e1]
    _ = Nat.gcd a b * Nat.lcm a b * c * Nat.gcd (Nat.gcd a b) c := by ring
    _ = a * b * c * Nat.gcd (Nat.gcd a b) c := by rw [e5]

/-- **Notebook line 2087, result 2), the number half**, as written:
`LCM(a, b, c) = abc·HCF(a, b, c) / (HCF(a, b)·HCF(b, c)·HCF(a, c))`. True for all positive whole numbers.

*Faithfulness: STATEMENT ONLY (see `lcm_three_mul`).* -/
theorem lcm_three {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Nat.lcm (Nat.lcm a b) c =
      a * b * c * Nat.gcd (Nat.gcd a b) c / (Nat.gcd a b * Nat.gcd b c * Nat.gcd a c) := by
  have hd : Nat.gcd a b * Nat.gcd b c * Nat.gcd a c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.gcd_ne_zero_left ha) (Nat.gcd_ne_zero_left hb))
      (Nat.gcd_ne_zero_left ha)
  exact Nat.eq_div_of_mul_eq_left hd (lcm_three_mul ha hb hc)

/-- A numerical check of result 2: `a = 12, b = 18, c = 30`. `LCM = 180`, and
`12·18·30·6 / (6·6·6) = 180`. -/
theorem lcm_three_example :
    Nat.lcm (Nat.lcm 12 18) 30 = 180 ∧ 12 * 18 * 30 * Nat.gcd (Nat.gcd 12 18) 30 / (6 * 6 * 6) = 180 := by
  decide

/-! ## "In general": the union of `n` sets and `1 − (1 − b₁)(1 − b₂)⋯(1 − bₙ)` (lines 2089–2106, 2151–2159)

The notebook's rule: expand `1 − (1 − b₁)⋯(1 − bₙ)` and read each product `b_{r₁}b_{r₂}⋯` as the cardinal of
the intersection `A_{r₁} ∩ A_{r₂} ∩ ⋯`. It checks the rule for `n = 3`. On the next page (lines 2151–2159) it
gives a reason: `A₁ ∪ … ∪ Aₙ = U − (U − A₁) ∩ … ∩ (U − Aₙ)`, with `∩` multiplied out like a product and
`U ∩ A = A` (so `U` behaves as `1`).

Multiplying out `∩` over a difference of sets is not an operation on sets. The rule becomes exact when each
`bᵢ` is the *0/1 function* of the set `Aᵢ` (`1` on its elements, `0` elsewhere): then `1 − ∏(1 − bᵢ)` is the
0/1 function of the union, a product `b_{r₁}b_{r₂}⋯` is the 0/1 function of the intersection, and adding up
over the elements of `U` gives the cardinals. That is what is proved below. (The same 0/1 device, with the
letters `f₁, f₂, …`, is the notebook's own "determinant function" of the next section, where
`1 − (1 − f₁)⋯(1 − fₙ)` returns as the formula for AND; see `L1924_Relations.lean`.) -/

/-- **Notebook lines 2100–2104 (page 53).** "For e.g. n(A₁ ∪ A₂ ∪ A₃) ∝ 1 − (1 − b₁)(1 − b₂)(1 − b₃)
= b₁ + b₂ + b₃ − (b₁b₂ + b₂b₃ + b₁b₃) + b₁b₂b₃ ∝ n(A₁) + n(A₂) + n(A₃) − (…) + n(A₁ ∩ A₂ ∩ A₃) which is
same as above."

*Faithfulness: FAITHFUL. The expansion, as the notebook does it.* -/
theorem expand_three {R : Type*} [CommRing R] (b₁ b₂ b₃ : R) :
    1 - (1 - b₁) * (1 - b₂) * (1 - b₃) = b₁ + b₂ + b₃ - (b₁ * b₂ + b₂ * b₃ + b₁ * b₃) + b₁ * b₂ * b₃ := by
  ring

section General

variable {ι β : Type*} [DecidableEq β]

/-- **Notebook lines 2151–2153 (page 54).** "(A₁ ∪ A₂ ∪ … Aₙ) = U − (A₁ ∪ A₂ ∪ … ∪ Aₙ)ᶜ = U − (A₁ᶜ ∩ A₂ᶜ ∩ … ∩
Aₙᶜ) = U − (U − A₁) ∩ (U − A₂) ∩ … (U − Aₙ)." Here `s` is the set of indices `1, …, n`, which must not be
empty.

*Faithfulness: FAITHFUL. A set identity (De Morgan's law for `n` sets inside `U`).* -/
theorem union_eq_sdiff_inter (s : Finset ι) (hs : s.Nonempty) (A : ι → Finset β) (U : Finset β)
    (hU : ∀ i ∈ s, A i ⊆ U) :
    s.biUnion A = U \ s.inf' hs (fun i => U \ A i) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_inf']
  constructor
  · rintro ⟨i, hi, hx⟩
    exact ⟨hU i hi hx, fun h => (h i hi).2 hx⟩
  · rintro ⟨hxU, h⟩
    by_contra hcon
    exact h fun i hi => ⟨hxU, fun hx => hcon ⟨i, hi, hx⟩⟩

/-- **Notebook lines 2089–2095 and 2157–2159, made exact.** With `bᵢ` the 0/1 function of `Aᵢ`, the
expression `1 − (1 − b₁)(1 − b₂)⋯(1 − bₙ)` is the 0/1 function of the union `A₁ ∪ … ∪ Aₙ`.

*Faithfulness: GAP FILLED. The notebook asserts the rule and checks `n = 3`; its reason (page 54) multiplies
out `(U − A₁) ∩ … ∩ (U − Aₙ)` as if `∩` were a product and `−` a subtraction of numbers. Read with 0/1
functions that step is correct, and this is the proof: if `x` is in some `A_k` the factor `1 − b_k` is `0`;
if in none, every factor is `1`.* -/
theorem indicator_union (s : Finset ι) (A : ι → Finset β) (x : β) :
    (if x ∈ s.biUnion A then (1 : ℤ) else 0) = 1 - ∏ i ∈ s, (1 - (if x ∈ A i then (1 : ℤ) else 0)) := by
  by_cases h : x ∈ s.biUnion A
  · obtain ⟨k, hk, hx⟩ := Finset.mem_biUnion.mp h
    rw [ite_eq_left h, Finset.prod_eq_zero hk (by rw [ite_eq_left hx, sub_self]), sub_zero]
  · have h' : ∀ i ∈ s, x ∉ A i := fun i hi hx => h (Finset.mem_biUnion.mpr ⟨i, hi, hx⟩)
    rw [ite_eq_right h, Finset.prod_eq_one (fun i hi => by rw [ite_eq_right (h' i hi), sub_zero]), sub_self]

/-- **Notebook line 2090–2091, made exact.** `n(A₁ ∪ A₂ ∪ … ∪ Aₙ)` is the sum over the elements `x` of `U`
of `1 − (1 − b₁(x))⋯(1 − bₙ(x))`. -/
theorem card_union_eq_sum (s : Finset ι) (A : ι → Finset β) (U : Finset β) (hU : ∀ i ∈ s, A i ⊆ U) :
    ((s.biUnion A).card : ℤ) = ∑ x ∈ U, (1 - ∏ i ∈ s, (1 - (if x ∈ A i then (1 : ℤ) else 0))) := by
  have hsub : s.biUnion A ⊆ U := Finset.biUnion_subset.mpr hU
  rw [← Finset.sum_congr rfl (fun x _ => indicator_union s A x), Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr hsub]
  simp

/-- **Notebook lines 2092–2095 and 2159, made exact.** "b_{r₁}b_{r₂} ∝ n(A_{r₁} ∩ A_{r₂}),
b_{r₁}b_{r₂}b_{r₃} ∝ n(A_{r₁} ∩ A_{r₂} ∩ A_{r₃}) and so on": a product of the 0/1 functions, summed over
`U`, is the cardinal of the intersection (the elements of `U` that lie in every `Aᵢ`, `i ∈ t`). -/
theorem card_inter_eq_sum (t : Finset ι) (A : ι → Finset β) (U : Finset β) :
    ((U.filter fun x => ∀ i ∈ t, x ∈ A i).card : ℤ) =
      ∑ x ∈ U, ∏ i ∈ t, (if x ∈ A i then (1 : ℤ) else 0) := by
  rw [Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun x _ => (Finset.prod_boole).symm

/-- The expansion of `1 − (1 − b₁)⋯(1 − bₙ)`: the sum, over the non-empty sets `t` of indices, of
`(−1)^(|t|+1)` times the product of the `bᵢ`, `i ∈ t`. (For `n = 3` this is `expand_three`.) -/
theorem one_sub_prod_one_sub {R : Type*} [CommRing R] [DecidableEq ι] (s : Finset ι) (b : ι → R) :
    1 - ∏ i ∈ s, (1 - b i) =
      ∑ t ∈ s.powerset.filter (·.Nonempty), (-1) ^ (t.card + 1) * ∏ i ∈ t, b i := by
  rw [Finset.prod_sub, ← Finset.sum_filter_add_sum_filter_not s.powerset (·.Nonempty)]
  have hempty : (s.powerset.filter fun t => ¬ t.Nonempty) = {∅} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
      Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨Finset.empty_subset s, rfl⟩
  rw [hempty, Finset.sum_singleton]
  simp only [Finset.card_empty, pow_zero, Finset.sdiff_empty, Finset.prod_const_one, mul_one,
    Finset.prod_empty]
  rw [show (1 : R) - (∑ t ∈ s.powerset.filter (·.Nonempty), (-1) ^ t.card * ∏ i ∈ t, b i + 1) =
    -∑ t ∈ s.powerset.filter (·.Nonempty), (-1) ^ t.card * ∏ i ∈ t, b i from by ring,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- **Notebook lines 2089–2095 and 2151–2159: the general result.** The cardinal of a union of `n` sets is
the alternating sum of the cardinals of the intersections:
`n(A₁ ∪ … ∪ Aₙ) = Σ n(Aᵢ) − Σ n(Aᵢ ∩ Aⱼ) + Σ n(Aᵢ ∩ Aⱼ ∩ A_k) − …`.
This is the inclusion–exclusion principle (de Moivre 1718; Sylvester; the library's
`Finset.inclusion_exclusion_card_biUnion`).

*Faithfulness: GAP FILLED. Obtained by the notebook's route (expand `1 − ∏(1 − bᵢ)` and read each product as
an intersection), with the `bᵢ` taken as 0/1 functions, which is what makes the route valid
(see `indicator_union`).* -/
theorem inclusion_exclusion [DecidableEq ι] (s : Finset ι) (A : ι → Finset β) (U : Finset β)
    (hU : ∀ i ∈ s, A i ⊆ U) :
    ((s.biUnion A).card : ℤ) =
      ∑ t ∈ s.powerset.filter (·.Nonempty),
        (-1) ^ (t.card + 1) * ((U.filter fun x => ∀ i ∈ t, x ∈ A i).card : ℤ) := by
  rw [card_union_eq_sum s A U hU]
  simp_rw [one_sub_prod_one_sub, card_inter_eq_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm

end General

/-! ## Result 3: the difference of two sets (lines 2108–2109) -/

/-- **Notebook line 2108, result 3), the set half.** `n(A − B) = n(A) − n(A ∩ B) = n(A ∪ B) − n(B)`.

*Faithfulness: STATEMENT ONLY. Quoted as known.* -/
theorem card_sdiff {β : Type*} [DecidableEq β] (A B : Finset β) :
    (A \ B).card = A.card - (A ∩ B).card ∧ (A \ B).card = (A ∪ B).card - B.card := by
  have h1 := Finset.card_sdiff_add_card_inter A B
  have h2 := Finset.card_union_add_card_inter A B
  omega

/-- **Notebook line 2109, result 3), the number half.** `a / HCF(a, b) = LCM(a, b) / b`.

*Faithfulness: STATEMENT ONLY. No proof in the notebook. From result 1: `HCF·LCM = ab`.* -/
theorem div_hcf_eq_lcm_div {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a / Nat.gcd a b = Nat.lcm a b / b := by
  have hg : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha
  have hga : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
  have hbl : b ∣ Nat.lcm a b := Nat.dvd_lcm_right a b
  -- both are the number q with q·HCF·b = a·b
  have h1 : a / Nat.gcd a b * (Nat.gcd a b * b) = a * b := by
    rw [← mul_assoc, Nat.div_mul_cancel hga]
  have h2 : Nat.lcm a b / b * (Nat.gcd a b * b) = a * b := by
    rw [mul_comm (Nat.gcd a b) b, ← mul_assoc, Nat.div_mul_cancel hbl, mul_comm, Nat.gcd_mul_lcm]
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (mul_ne_zero hg hb)) (h1.trans h2.symm)

/-! ## Results 4 and 5: the distributive laws, the set halves (lines 2111–2118) -/

/-- **Notebook line 2112, result 4), the set half.** `(A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C)`. The number half is
`hcf_lcm_distrib` above. -/
theorem union_inter_distrib {β : Type*} [DecidableEq β] (A B C : Finset β) :
    (A ∪ B) ∩ C = A ∩ C ∪ B ∩ C := Finset.union_inter_distrib_right A B C

/-- **Notebook line 2115, result 5), the set half.** `(A ∩ B) ∪ C = (A ∪ C) ∩ (B ∪ C)`. The number half is
`lcm_hcf_distrib` above. -/
theorem inter_union_distrib {β : Type*} [DecidableEq β] (A B C : Finset β) :
    A ∩ B ∪ C = (A ∪ C) ∩ (B ∪ C) := Finset.inter_union_distrib_right A B C

/-! ## Result 6: De Morgan's laws (lines 2120–2125) -/

/-- **Notebook lines 2121 and 2124, result 6), the set halves.** `(A ∪ B)ᶜ = Aᶜ ∩ Bᶜ` and
`(A ∩ B)ᶜ = Aᶜ ∪ Bᶜ`, the complements taken inside `U`. De Morgan's laws. -/
theorem de_morgan_sets {β : Type*} [DecidableEq β] (U A B : Finset β) :
    U \ (A ∪ B) = (U \ A) ∩ (U \ B) ∧ U \ (A ∩ B) = (U \ A) ∪ (U \ B) :=
  ⟨Finset.sdiff_union_distrib U A B, Finset.sdiff_inter_distrib_right U A B⟩

/-- **Notebook line 2122, result 6)(i), the number half.** `M / LCM(a, b) = HCF(M/a, M/b)`, for any `M` of
which `a` and `b` are factors (the definition of `M` in item 7 of the table is enough here).

*Faithfulness: STATEMENT ONLY. No proof in the notebook. Proved prime by prime:
`m − max(x, y) = min(m − x, m − y)`.* -/
theorem de_morgan_lcm {a b M : ℕ} (hM : M ≠ 0) (ha : a ∣ M) (hb : b ∣ M) :
    M / Nat.lcm a b = Nat.gcd (M / a) (M / b) := by
  have ha0 := ne_zero_of_dvd_ne_zero hM ha
  have hb0 := ne_zero_of_dvd_ne_zero hM hb
  have hl : Nat.lcm a b ∣ M := Nat.lcm_dvd ha hb
  have h1 := div_ne_zero_of_dvd hM ha
  have h2 := div_ne_zero_of_dvd hM hb
  apply Nat.eq_of_factorization_eq (div_ne_zero_of_dvd hM hl) (Nat.gcd_ne_zero_left h1)
  intro p
  rw [fact_div hl, fact_lcm ha0 hb0, fact_gcd h1 h2, fact_div ha, fact_div hb]
  have := fact_le hM ha p
  have := fact_le hM hb p
  omega

/-- **Notebook line 2125, result 6)(ii), the number half.** `M / HCF(a, b) = LCM(M/a, M/b)`.

*Faithfulness: STATEMENT ONLY. No proof in the notebook. Proved prime by prime:
`m − min(x, y) = max(m − x, m − y)`.* -/
theorem de_morgan_hcf {a b M : ℕ} (hM : M ≠ 0) (ha : a ∣ M) (hb : b ∣ M) :
    M / Nat.gcd a b = Nat.lcm (M / a) (M / b) := by
  have ha0 := ne_zero_of_dvd_ne_zero hM ha
  have hb0 := ne_zero_of_dvd_ne_zero hM hb
  have hg : Nat.gcd a b ∣ M := (Nat.gcd_dvd_left a b).trans ha
  have h1 := div_ne_zero_of_dvd hM ha
  have h2 := div_ne_zero_of_dvd hM hb
  apply Nat.eq_of_factorization_eq (div_ne_zero_of_dvd hM hg) (Nat.lcm_ne_zero h1 h2)
  intro p
  rw [fact_div hg, fact_gcd ha0 hb0, fact_lcm h1 h2, fact_div ha, fact_div hb]
  have := fact_le hM ha p
  have := fact_le hM hb p
  omega

/-! ## Result 7 and the definition of `M` (lines 2127–2138) -/

/-- **Notebook line 2127, result 7), the set half.** `A − B = A ∩ B′` (complement inside `U ⊇ A`). -/
theorem sdiff_eq_inter_compl {β : Type*} [DecidableEq β] (U A B : Finset β) (hA : A ⊆ U) :
    A \ B = A ∩ (U \ B) := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  exact ⟨fun h => ⟨h.1, hA h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- **Notebook lines 2127–2128, result 7), the number half, with the first definition of `M`** (item 7 of
the table: "a no. M such that LCM(a, b) = F(M)"). `a / HCF(a, b) = HCF(a, M/b)` is then **false**:
`a = 4`, `b = 2`, `M = 8` gives `2` on the left and `4` on the right.

On the page (53) item 7 of the table is ringed, with the note "needs modification … in a later page". The
modification is the "Definition of M" of lines 2132–2138; with it the result is true (`sdiff_number`). -/
theorem sdiff_number_needs_M :
    Nat.lcm 4 2 ∣ 8 ∧ 4 / Nat.gcd 4 2 = 2 ∧ Nat.gcd 4 (8 / 2) = 4 := by decide

/-- **Notebook lines 2127–2138, result 7), the number half, with the notebook's own later definition of
`M`**: "M is a no. … such that LCM(a, b, …) = F(M) and … i.e. HCF(M, ab…) = LCM(a, b, …)". Then
`a / HCF(a, b) = HCF(a, M/b)`.

*Faithfulness: STATEMENT ONLY. No proof in the notebook. Proved prime by prime: the condition on `M` says
`min(m, x + y) = max(x, y)`, and then `x − min(x, y) = min(x, m − y)`.* -/
theorem sdiff_number {a b M : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hM : M ≠ 0)
    (hdef : Nat.gcd M (a * b) = Nat.lcm a b) :
    a / Nat.gcd a b = Nat.gcd a (M / b) := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have hlM : Nat.lcm a b ∣ M := hdef ▸ Nat.gcd_dvd_left M (a * b)
  have hbM : b ∣ M := (Nat.dvd_lcm_right a b).trans hlM
  have hg : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
  have h2 := div_ne_zero_of_dvd hM hbM
  apply Nat.eq_of_factorization_eq (div_ne_zero_of_dvd ha hg) (Nat.gcd_ne_zero_left ha)
  intro p
  have hp : (Nat.gcd M (a * b)).factorization p = (Nat.lcm a b).factorization p := by rw [hdef]
  rw [fact_gcd hM hab, fact_mul ha hb, fact_lcm ha hb] at hp
  rw [fact_div hg, fact_gcd ha hb, fact_gcd ha h2, fact_div hbM]
  have := fact_le hM hbM p
  omega

/-- **Notebook lines 2134–2138 (page 54), the two forms of the definition of `M`.** The page reads
"LCM(a, b, …) = F(M) and M/LCM(a, b, …) → (a, b, …) ∈ P, i.e. HCF(M, ab…) = LCM(a, b, …)". Reading the
middle clause as "`M/LCM(a, b)` has no factor in common with `a`, `b`" (an interpretation; the clause is
not clear), it does imply the last form.

*Faithfulness: STATEMENT ONLY, on an interpreted reading.* -/
theorem M_definition {a b M : ℕ} (hl : Nat.lcm a b ∣ M)
    (hco : Nat.Coprime (M / Nat.lcm a b) (a * b)) : Nat.gcd M (a * b) = Nat.lcm a b := by
  have hM : M = Nat.lcm a b * (M / Nat.lcm a b) := (Nat.mul_div_cancel' hl).symm
  rw [hM, Nat.Coprime.gcd_mul_right_cancel _ hco]
  exact Nat.gcd_eq_left (Nat.lcm_dvd_mul a b)

/-- The two forms are not equivalent: `a = 2`, `b = 1`, `M = 4` has `HCF(M, ab) = LCM(a, b) = 2`, but
`M/LCM(a, b) = 2` shares the factor 2 with `a`. So "i.e." in line 2137 holds in one direction only. -/
theorem M_definition_not_iff :
    Nat.gcd 4 (2 * 1) = Nat.lcm 2 1 ∧ ¬ Nat.Coprime (4 / Nat.lcm 2 1) (2 * 1) := by decide

/-! ## "Difference bet. sets and no. system" (lines 2142–2149) -/

/-- **Notebook line 2143.** "A = {a, b, a, c, d} is same as A = {a, b, c, d}. But 2 × 3 = 6 is not same as
2 × 2 × 3 = 12." -/
theorem repeated_element_example :
    ({1, 2, 1, 3, 4} : Finset ℕ) = {1, 2, 3, 4} ∧ 2 * 3 = 6 ∧ 2 * 2 * 3 = 12 ∧ (6 : ℕ) ≠ 12 := by decide

/-- **Notebook line 2145, the set half.** "In sets, (A − B) ∩ (A ∩ B) = φ." -/
theorem sdiff_inter_inter {β : Type*} [DecidableEq β] (A B : Finset β) : (A \ B) ∩ (A ∩ B) = ∅ := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
  tauto

/-- **Notebook line 2145, the number half.** "but in nos. HCF(a/HCF(a, b), HCF(a, b)) ≠ 1 always when
(HCF(a, b))² = F(a)."

*Faithfulness: CORRECTED. As written it is false when `HCF(a, b) = 1` (then `1² = F(a)` always, and the
`HCF` in question is `1`: `a = 2`, `b = 3`, see `hcf_quotient_counterexample`). With `HCF(a, b) ≠ 1` added it
is true: `HCF(a, b)` is then a factor of `a/HCF(a, b)`, so the `HCF` of the two is `HCF(a, b)` itself.* -/
theorem hcf_quotient_ne_one {a b : ℕ} (ha : a ≠ 0) (h1 : Nat.gcd a b ≠ 1)
    (h2 : Nat.gcd a b ^ 2 ∣ a) : Nat.gcd (a / Nat.gcd a b) (Nat.gcd a b) ≠ 1 := by
  have hg : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha
  -- HCF(a, b) is a factor of a / HCF(a, b)
  have hdvd : Nat.gcd a b ∣ a / Nat.gcd a b := by
    obtain ⟨t, ht⟩ := h2
    rw [pow_two, mul_assoc] at ht
    exact ⟨t, Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero hg) ht⟩
  rw [Nat.gcd_eq_right hdvd]
  exact h1

/-- The counterexample to line 2145 as written: `a = 2`, `b = 3`. -/
theorem hcf_quotient_counterexample :
    Nat.gcd 2 3 ^ 2 ∣ 2 ∧ Nat.gcd (2 / Nat.gcd 2 3) (Nat.gcd 2 3) = 1 := by decide

/-- An example where the law of sets does fail in numbers, as the notebook says: `a = 12`, `b = 2`.
`HCF = 2`, `2² = F(12)`, and `HCF(12/2, 2) = 2 ≠ 1`. -/
theorem hcf_quotient_example :
    Nat.gcd 12 2 ^ 2 ∣ 12 ∧ Nat.gcd (12 / Nat.gcd 12 2) (Nat.gcd 12 2) = 2 := by decide

/-! ## "If all the prime factors are present only once": the analogy is exact (line 2149)

"But if a, b are nos. such that all the prime factors are present only once in each, all the set operations
will be valid in no. system." The notebook gives no proof. Made precise: for square-free numbers, the map
`a ↦ (the set of prime factors of a)` (item 10 of the table) turns `LCM` into `∪`, `HCF` into `∩`,
`a / HCF(a, b)` into `−`, "is a factor of" into `⊆` and `1` into `φ`; and the law that failed above holds. -/

/-- Item 2 of the table, exact: the prime factors of `HCF(a, b)` are the common prime factors.
(True for all positive `a`, `b`.) -/
theorem primeFactors_hcf {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := Nat.primeFactors_gcd ha hb

/-- Item 1 of the table, exact: the prime factors of `LCM(a, b)` are those of `a` together with those of
`b`. (True for all positive `a`, `b`.) -/
theorem primeFactors_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  have hl := Nat.lcm_ne_zero ha hb
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_union]
  constructor
  · rintro ⟨hp, hpl, -⟩
    have hpab : p ∣ a * b := hpl.trans (Nat.lcm_dvd_mul a b)
    rcases (Nat.Prime.dvd_mul hp).mp hpab with h | h
    · exact Or.inl ⟨hp, h, ha⟩
    · exact Or.inr ⟨hp, h, hb⟩
  · rintro (⟨hp, h, -⟩ | ⟨hp, h, -⟩)
    · exact ⟨hp, h.trans (Nat.dvd_lcm_left a b), hl⟩
    · exact ⟨hp, h.trans (Nat.dvd_lcm_right a b), hl⟩

/-- Item 8 of the table: the number `1` has no prime factors (the null set). -/
theorem primeFactors_one : (1 : ℕ).primeFactors = ∅ := Nat.primeFactors_one

/-- Item 6 of the table, exact for a square-free `a`: `a = F(b)` exactly when every prime factor of `a` is a
prime factor of `b`. -/
theorem dvd_iff_primeFactors_subset {a b : ℕ} (ha : Squarefree a) (hb : b ≠ 0) :
    a ∣ b ↔ a.primeFactors ⊆ b.primeFactors := by
  have ha0 : a ≠ 0 := ha.ne_zero
  constructor
  · exact fun h => Nat.primeFactors_mono h hb
  · intro h
    rw [← Nat.factorization_le_iff_dvd ha0 hb]
    intro p
    by_cases hp : p ∈ a.primeFactors
    · have h1 : a.factorization p ≤ 1 := (Nat.squarefree_iff_factorization_le_one ha0).mp ha p
      have hpb := Nat.mem_primeFactors.mp (h hp)
      have h2 : 0 < b.factorization p := hpb.1.factorization_pos_of_dvd hb hpb.2.1
      omega
    · have h0 : a.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp
      rw [h0]; exact Nat.zero_le _

/-- The law of line 2145 that fails in general holds for a square-free `a`:
`HCF(a/HCF(a, b), HCF(a, b)) = 1`, the analogue of `(A − B) ∩ (A ∩ B) = φ`. -/
theorem hcf_quotient_eq_one_of_squarefree {a : ℕ} (ha : Squarefree a) (b : ℕ) :
    Nat.gcd (a / Nat.gcd a b) (Nat.gcd a b) = 1 := by
  have hmul : a / Nat.gcd a b * Nat.gcd a b = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hsq : Squarefree (a / Nat.gcd a b * Nat.gcd a b) := by rw [hmul]; exact ha
  exact (Nat.squarefree_mul_iff.mp hsq).1

/-- Item 5 of the table, exact for a square-free `a`: the prime factors of `a / HCF(a, b)` are the prime
factors of `a` that are not prime factors of `b` (the set `A − B`). -/
theorem primeFactors_div_hcf {a b : ℕ} (ha : Squarefree a) (hb : b ≠ 0) :
    (a / Nat.gcd a b).primeFactors = a.primeFactors \ b.primeFactors := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have hmul : a / Nat.gcd a b * Nat.gcd a b = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hq0 : a / Nat.gcd a b ≠ 0 := div_ne_zero_of_dvd ha0 (Nat.gcd_dvd_left a b)
  have hco := hcf_quotient_eq_one_of_squarefree ha b
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_sdiff]
  constructor
  · rintro ⟨hp, hpq, -⟩
    have hpa : p ∣ a := hmul ▸ Dvd.dvd.mul_right hpq _
    refine ⟨⟨hp, hpa, ha0⟩, fun hpb => ?_⟩
    -- p would divide both a / HCF and HCF, which have no common factor
    have hpg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb.2.1
    have : p ∣ 1 := hco ▸ Nat.dvd_gcd hpq hpg
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  · rintro ⟨⟨hp, hpa, -⟩, hnb⟩
    have hpb : ¬ p ∣ b := fun h => hnb ⟨hp, h, hb⟩
    have hpg : ¬ p ∣ Nat.gcd a b := fun h => hpb (h.trans (Nat.gcd_dvd_right a b))
    have hpm : p ∣ a / Nat.gcd a b * Nat.gcd a b := hmul.symm ▸ hpa
    rcases (Nat.Prime.dvd_mul hp).mp hpm with h | h
    · exact ⟨hp, h, hq0⟩
    · exact absurd h hpg

end Rediscovery.V2.Analogy
