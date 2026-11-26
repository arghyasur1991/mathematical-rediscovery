import Mathlib
import Rediscovery.Volume1.Ch2_Sec6_7_CompoundNFunction

/-!
# Volume 2, lines 4631–4637 and 4656–4745: the theorem on HCF; "for every prime there is a number with n-function P − 1"

Notebook: `diary/volume_2/raw_research_notebook.md`. The pages are written **backwards** in this part of the
notebook, so the order of reading is the reverse of the order of the transcript:

| Notebook order | Transcript lines | Photograph |
|---|---|---|
| "Theorem: If n = HCF(p₁, p₂) and P = F(m^p₁ − 1) = F(m^p₂ − 1) then P = F(mⁿ − 1)" | 4726–4745 | `page113.jpg`, left |
| End of that proof; "Theorem (Very imp.)" and the first half of its proof | 4710–4723 | `page112.jpg`, right |
| "To prove q exists …"; "Corr."; "Condition for a to belong to S_b" | 4687–4708 | `page112.jpg`, left |
| "Proof: Since m = aˣR_P …"; special cases | 4656–4684 | `page111.jpg`, right |
| "Important property" | 4631–4637 | `page111.jpg`, left |

Notebook notation (as in Volume 1, Chapter 2):

| Notebook | Meaning | Lean |
|---|---|---|
| `ᵃR_P` | remainder of `a` on division by `P` | `a % P` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `ᵐN_P` | the n-function: least `n > 0` with `ᵐⁿR_P = 1` (the order of `m` modulo `P`) | `nFn m P` |
| `S_a` (`ᵃS_P`) | the R-series of `a`: `{ᵃR_P, ᵃ²R_P, …}` | `RSeries a P` |
| `a → b ∈ P` | `a` and `b` are relatively prime | `Nat.Coprime a b` |
| `HCF` | highest common factor | `Nat.gcd` |

**What these pages do for the two gaps of Volume 1**:

* *The existence of a number with n-function `P − 1`* (a primitive root) is stated here as a theorem and a
  proof is attempted. The proof is **not valid**: it needs a number `q` whose R-series contains two given
  numbers `a` and `b`, and takes for `q` the number with `P = F(aq − b)`, which does not have that
  property (`multiplier_counterexample`). Everything else in the proof is correct and is formalized
  (`exists_multiplier`, `mem_of_common_series`, `primitive_root_of_common_series`). The missing step is
  equivalent to the theorem itself (`common_series_iff_primitive_root`). The gap is **not closed**.
* *Lagrange's theorem* (`ᵐN_P = F(P − 1)`) is used on these pages as known ("when n₂ = P−1, n₁ = F(n₂)
  always") and is not proved. The theorem on HCF does prove the principle that Volume 1, §2.5 uses without
  proof, "if `mᵉ` leaves remainder 1 then `ᵐN_P = F(e)`" (`nFn_dvd_of_hcf`). Together with the fact shown
  in the middle of the primitive-root proof, that `aq R_P` runs through `1, …, P − 1` as `q` does, it
  would give Fermat's little theorem and Lagrange's theorem with no gap (`fermat_from_multiplier`,
  `lagrange_from_these_pages`); the notebook does not draw that conclusion.
-/

namespace Rediscovery.V2.PrimitiveRoot

open Rediscovery.V1 Rediscovery.V1.Ch2
open Finset

/-! ## The theorem on HCF (lines 4726–4745 and 4710–4713; `page113.jpg` left, `page112.jpg` right) -/

/-- **Notebook lines 4730–4731.** "m^p₁ − 1 = (mⁿ − 1)(1 + mⁿ + m²ⁿ + … + m^(n(p₁/n − 1)))", for `p₁ = nq`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook writes the factorization down; it is the sum of a
geometric progression.* -/
theorem factorization {m : ℕ} (hm : 0 < m) (n q : ℕ) :
    m ^ (n * q) - 1 = (m ^ n - 1) * ∑ i ∈ range q, m ^ (n * i) := by
  have h1 : 1 ≤ m ^ n := Nat.one_le_pow _ _ hm
  have h := geom_sum_mul_add (m ^ n - 1) q
  rw [Nat.sub_add_cancel h1] at h
  simp only [← pow_mul] at h
  rw [← h, Nat.add_sub_cancel, mul_comm]

/-- **Notebook lines 4737–4741.** "⇒ HCF(m^p₂ − m^p₁, m^p₁ − 1) = mⁿ − 1 (∵ HCF(a, b) = HCF(a − b, b))
⇒ HCF(m^(p₂−p₁) − 1, m^p₁ − 1) = mⁿ − 1 (∵ m^p₁ → (m^p₁ − 1) ∈ P)."

One step of the reduction: the pair `(p₂, p₁)` may be replaced by `(p₂ − p₁, p₁)`.

*Faithfulness: FAITHFUL. The notebook's two reasons in its order: subtract, then drop the factor `m^p₁`,
which is relatively prime to `m^p₁ − 1`.* -/
theorem hcf_sub_step {m p₁ p₂ : ℕ} (hm : 0 < m) (h : p₁ ≤ p₂) :
    Nat.gcd (m ^ p₂ - 1) (m ^ p₁ - 1) = Nat.gcd (m ^ (p₂ - p₁) - 1) (m ^ p₁ - 1) := by
  have h1 : 1 ≤ m ^ p₁ := Nat.one_le_pow _ _ hm
  have h2 : m ^ p₁ ≤ m ^ p₂ := Nat.pow_le_pow_right hm h
  -- (m^p₂ − 1) − (m^p₁ − 1) = m^p₂ − m^p₁ = m^p₁ (m^(p₂−p₁) − 1)
  have hsub : m ^ p₂ - 1 - (m ^ p₁ - 1) = m ^ p₁ * (m ^ (p₂ - p₁) - 1) := by
    have e : m ^ p₁ * m ^ (p₂ - p₁) = m ^ p₂ := by rw [← pow_add, Nat.add_sub_cancel' h]
    rw [Nat.mul_sub_one, e]
    omega
  -- HCF(a, b) = HCF(a − b, b)
  rw [← Nat.gcd_sub_self_left (Nat.sub_le_sub_right h2 1), hsub]
  -- m^p₁ and m^p₁ − 1 are relatively prime
  have hcop : Nat.Coprime (m ^ p₁) (m ^ p₁ - 1) :=
    (Nat.coprime_self_sub_right h1).mpr (Nat.coprime_one_right _)
  exact Nat.Coprime.gcd_mul_left_cancel _ hcop

/-- **Notebook lines 4742–4743.** "Similarly, we can prove that it implies
HCF(m^(p₂ R p₁) − 1, m^p₁ − 1) = mⁿ − 1": the subtraction repeated until what is left of `p₂` is its
remainder on division by `p₁`.

*Faithfulness: FAITHFUL, DETAIL ADDED. "Similarly" is an induction on `p₂`.* -/
theorem hcf_mod_step {m : ℕ} (hm : 0 < m) (p₁ p₂ : ℕ) :
    Nat.gcd (m ^ p₂ - 1) (m ^ p₁ - 1) = Nat.gcd (m ^ (p₂ % p₁) - 1) (m ^ p₁ - 1) := by
  induction p₂ using Nat.strong_induction_on with
  | _ p₂ ih =>
    rcases Nat.eq_zero_or_pos p₁ with rfl | hp₁
    · rw [Nat.mod_zero]
    · rcases Nat.lt_or_ge p₂ p₁ with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt]
      · rw [hcf_sub_step hm hge, ih (p₂ - p₁) (by omega), ← Nat.mod_eq_sub_mod hge]

/-- **Notebook lines 4736–4745 and 4710–4711 (`page113.jpg` left, `page112.jpg` right).** "Thus, we need
to prove … HCF(m^p₁ − 1, m^p₂ − 1) = mⁿ − 1 … Denoting p₂R_p₁ = p₃ and proceeding in the same manner, we
can show that it implies HCF(m^HCF(p₁,p₂) − 1, m^p₁ − 1) = mⁿ − 1, or HCF(mⁿ − 1, m^p₁ − 1) = mⁿ − 1, which
is obviously true. Thus, it is proved."

`HCF(m^a − 1, m^b − 1) = m^HCF(a,b) − 1`. A classical identity (the exponents follow Euclid's algorithm).

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook reduces the statement step by step along Euclid's
algorithm for `(p₁, p₂)` to an obvious one; each of its steps is an equality of HCFs, so the chain can be
read in either direction. "Proceeding in the same manner" is an induction along Euclid's algorithm.* -/
theorem hcf_pow_sub_one {m : ℕ} (hm : 0 < m) (p₁ p₂ : ℕ) :
    Nat.gcd (m ^ p₁ - 1) (m ^ p₂ - 1) = m ^ Nat.gcd p₁ p₂ - 1 := by
  induction p₁, p₂ using Nat.gcd.induction with
  | H0 n => simp
  | H1 a b _ ih =>
    rw [Nat.gcd_comm (m ^ a - 1) (m ^ b - 1), hcf_mod_step hm a b, ih, ← Nat.gcd_rec a b]

/-- **Notebook lines 4726–4728 (`page113.jpg`, left), the theorem.** "If n = HCF(p₁, p₂) and
P = F(m^p₁ − 1) = F(m^p₂ − 1), where m is coprime to P, then P = F(mⁿ − 1)."

`P` need not be prime, and "m is coprime to P" follows from the other hypotheses; only `m ≠ 0` is used.

*Faithfulness: FAITHFUL. A common factor of the two numbers is a factor of their HCF, which is `mⁿ − 1`.
The notebook words this as a proof by contradiction ("let P ≠ F(mⁿ − 1) … we need to prove if
P = F(m^p₁ − 1), P ≠ F(m^p₂ − 1)") and reduces it to the HCF identity.* -/
theorem hcf_theorem {P m p₁ p₂ : ℕ} (hm : 0 < m) (h₁ : P ∣ m ^ p₁ - 1) (h₂ : P ∣ m ^ p₂ - 1) :
    P ∣ m ^ Nat.gcd p₁ p₂ - 1 := by
  rw [← hcf_pow_sub_one hm]
  exact Nat.dvd_gcd h₁ h₂

/-- **Notebook lines 4736 and 4713.** "∴ HCF((m^p₁ − 1)/(mⁿ − 1), (m^p₂ − 1)/(mⁿ − 1)) = 1", `n = HCF(p₁, p₂)`.

Needs `m ≥ 2` and `n > 0`, so that `mⁿ − 1` is not `0`; the notebook does not say so.

*Faithfulness: FAITHFUL, DETAIL ADDED. Two numbers divided by their HCF are relatively prime.* -/
theorem cofactors_coprime {m p₁ p₂ : ℕ} (hm : 2 ≤ m) (hn : 0 < Nat.gcd p₁ p₂) :
    Nat.gcd ((m ^ p₁ - 1) / (m ^ Nat.gcd p₁ p₂ - 1)) ((m ^ p₂ - 1) / (m ^ Nat.gcd p₁ p₂ - 1)) = 1 := by
  have hpos : 0 < m ^ Nat.gcd p₁ p₂ - 1 := by
    have : 2 ^ 1 ≤ m ^ Nat.gcd p₁ p₂ := (Nat.pow_le_pow_left hm 1).trans (Nat.pow_le_pow_right (by omega) hn)
    omega
  have h := Nat.coprime_div_gcd_div_gcd (m := m ^ p₁ - 1) (n := m ^ p₂ - 1)
    (by rw [hcf_pow_sub_one (by omega)]; exact hpos)
  rwa [hcf_pow_sub_one (by omega)] at h

/-- **What the theorem on HCF gives for the n-function.** If `mᵉ` leaves remainder 1 then `ᵐN_P = F(e)`.

Volume 1, §2.5 uses this in every proof and never proves it (`Ch2.nFn_dvd_of_pow_mod_eq_one`, labelled
STATEMENT ONLY there). The theorem on HCF supplies a proof: with `p₁ = ᵐN_P` and `p₂ = e`, `P` is a factor
of `m^HCF(n, e) − 1`, and `n` is the smallest such exponent, so `HCF(n, e) = n`.

*Faithfulness: this corollary is not drawn in the notebook. It is the notebook's theorem applied to the
notebook's definition.* -/
theorem nFn_dvd_of_hcf {P m e : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (he : m ^ e % P = 1) : nFn m P ∣ e := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h0 => hm (h0 ▸ dvd_zero P))
  have hn := nFn_pos hP hm
  have h1 : P ∣ m ^ nFn m P - 1 := dvd_sub_one_of_mod_eq_one hP.one_lt (pow_nFn_mod hP hm)
  have h2 : P ∣ m ^ e - 1 := dvd_sub_one_of_mod_eq_one hP.one_lt he
  have h3 : P ∣ m ^ Nat.gcd (nFn m P) e - 1 := hcf_theorem hm0 h1 h2
  have hg : 0 < Nat.gcd (nFn m P) e := Nat.gcd_pos_of_pos_left _ hn
  have h4 : m ^ Nat.gcd (nFn m P) e % P = 1 :=
    mod_eq_one_of_dvd_sub_one hP.one_lt (Nat.pow_pos hm0) h3
  have h5 : Nat.gcd (nFn m P) e = nFn m P :=
    Nat.le_antisymm (Nat.gcd_le_left _ hn) (nFn_le hg h4)
  rw [← h5]
  exact Nat.gcd_dvd_right _ _

/-! ## "Theorem (Very imp.)": a number with n-function `P − 1` (lines 4715–4723 and 4687–4700) -/

/-- **Notebook lines 4687–4695 (`page112.jpg`, left).** "To prove q exists we assume P = F(aq − b) where
(1 ≤ q ≤ P−1). Then b = aq R_P … Here, q varies from 1 to P−1. aq R_P must also be different for diff.
values of q and hence it also varies from 1 to P−1. Hence for a particular value of q, aq R_P = b, for all
values of (a, b) < P."

The multiples `a·1, a·2, …, a·(P−1)` leave the remainders `1, 2, …, P−1` in some order.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's argument: different `q` give different remainders,
so every remainder occurs. Made explicit: why they differ (`P` is prime and is not a factor of `a`) and
the counting.* -/
theorem multiples_permute {P a : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) :
    (Icc 1 (P - 1)).image (fun q => a * q % P) = Icc 1 (P - 1)
      ∧ Set.InjOn (fun q => a * q % P) (Icc 1 (P - 1) : Set ℕ) := by
  have hcop : Nat.gcd P a = 1 := (Nat.Prime.coprime_iff_not_dvd hP).mpr ha
  -- aq R_P is one of 1, …, P − 1
  have hmaps : ∀ q ∈ Icc 1 (P - 1), a * q % P ∈ Icc 1 (P - 1) := by
    intro q hq
    have hq' := mem_Icc.mp hq
    have hlt := Nat.mod_lt (a * q) hP.pos
    have hne : a * q % P ≠ 0 := by
      intro h0
      rcases (Nat.Prime.dvd_mul hP).mp (Nat.dvd_of_mod_eq_zero h0) with h | h
      · exact ha h
      · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  -- "aq R_P must also be different for diff. values of q"
  have hinj : Set.InjOn (fun q => a * q % P) (Icc 1 (P - 1) : Set ℕ) := by
    intro q₁ h₁ q₂ h₂ heq
    have h₁' := mem_Icc.mp (mem_coe.mp h₁)
    have h₂' := mem_Icc.mp (mem_coe.mp h₂)
    have hmod : q₁ ≡ q₂ [MOD P] :=
      Nat.ModEq.cancel_left_of_coprime hcop (show a * q₁ ≡ a * q₂ [MOD P] from heq)
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    exact hmod
  -- "and hence it also varies from 1 to P − 1"
  refine ⟨eq_of_subset_of_card_le ?_ ?_, hinj⟩
  · intro r hr
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hr
    exact hmaps q hq
  · rw [card_image_of_injOn hinj]

/-- **Notebook lines 4687–4695, the conclusion.** "Hence for a particular value of q, aq R_P = b, for all
values of (a, b) < P. Thus q exists."

*Faithfulness: FAITHFUL.* -/
theorem exists_multiplier {P a b : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) (hb1 : 1 ≤ b) (hbP : b ≤ P - 1) :
    ∃ q, 1 ≤ q ∧ q ≤ P - 1 ∧ a * q % P = b := by
  have hb : b ∈ (Icc 1 (P - 1)).image (fun q => a * q % P) := by
    rw [(multiples_permute hP ha).1]
    exact mem_Icc.mpr ⟨hb1, hbP⟩
  obtain ⟨q, hq, hqb⟩ := mem_image.mp hb
  exact ⟨q, (mem_Icc.mp hq).1, (mem_Icc.mp hq).2, hqb⟩

/-- **The step that fails (notebook line 4690): "Then b = aq R_P and a, b ∈ S_q."**

From `b = aq R_P` it does not follow that `a` and `b` are powers of `q`. With `P = 7`, `a = 3`, `q = 2`:
`b = 6`, and the R-series of 2 is `{2, 4, 1}`, which contains neither 3 nor 6. -/
theorem multiplier_counterexample :
    3 * 2 % 7 = 6 ∧ RSeries 2 7 = [2, 4, 1] ∧ 3 ∉ RSeries 2 7 ∧ 6 ∉ RSeries 2 7 := by
  have hn : nFn 2 7 = 3 :=
    nFn_eq_of_min (by norm_num) (by norm_num) (by intro k hk0 hk; interval_cases k <;> norm_num)
  have hs : RSeries 2 7 = [2, 4, 1] := by
    unfold RSeries
    rw [hn]
    decide
  refine ⟨by norm_num, hs, ?_, ?_⟩ <;> rw [hs] <;> decide

/-- Every power of `q` leaves a remainder that is in the R-series of `q`. -/
theorem pow_mod_mem_rseries {P q : ℕ} (hP : P.Prime) (hq : ¬ P ∣ q) (j : ℕ) :
    q ^ j % P ∈ RSeries q P := by
  rw [mem_rseries]
  have hn := nFn_pos hP hq
  by_cases h0 : j % nFn q P = 0
  · refine ⟨nFn q P, hn, le_rfl, ?_⟩
    show q ^ j % P = q ^ nFn q P % P
    rw [pow_nFn_mod hP hq, pow_mod_mod_nFn hP hq j, h0, pow_zero, Nat.mod_eq_of_lt hP.one_lt]
  · exact ⟨j % nFn q P, Nat.pos_of_ne_zero h0, (Nat.mod_lt _ hn).le, pow_mod_mod_nFn hP hq j⟩

/-- If `a` is in the R-series of `q`, the whole R-series of `a` is in the R-series of `q`. -/
theorem rseries_subset {P a q : ℕ} (hP : P.Prime) (hq : ¬ P ∣ q) (haq : a ∈ RSeries q P) :
    ∀ r ∈ RSeries a P, r ∈ RSeries q P := by
  intro r hr
  obtain ⟨y, -, -, rfl⟩ := mem_rseries.mp haq
  obtain ⟨x, -, -, rfl⟩ := mem_rseries.mp hr
  show (q ^ y % P) ^ x % P ∈ RSeries q P
  rw [pow_mod_pow]
  exact pow_mod_mem_rseries hP hq _

/-- **Notebook lines 4721–4722 and 4695–4696 (`page112.jpg`).** "Thus b and a don't simultaneously belong
to any of the R-series of nos. < P" and "hence ᵠN_P > (P−1)/m, since b ∉ S_a but (a, b) ∈ S_q."

If the n-function of `q` is no greater than that of `a`, and `a` is in the R-series of `q`, then the two
R-series are the same; so any `b` in the R-series of `q` is in that of `a`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook gives the conclusion with the reason "since b ∉ S_a
but (a, b) ∈ S_q". Made explicit: `S_a` is contained in `S_q` and has at least as many members, and the
members of an R-series are all different (Volume 1, `rseries_nodup`).* -/
theorem mem_of_common_series {P a b q : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) (hq : ¬ P ∣ q)
    (hmax : nFn q P ≤ nFn a P) (haq : a ∈ RSeries q P) (hbq : b ∈ RSeries q P) : b ∈ RSeries a P := by
  have hsub : (RSeries a P).toFinset ⊆ (RSeries q P).toFinset := fun r hr =>
    List.mem_toFinset.mpr (rseries_subset hP hq haq r (List.mem_toFinset.mp hr))
  have hcard : (RSeries q P).toFinset.card ≤ (RSeries a P).toFinset.card := by
    rw [List.toFinset_card_of_nodup (rseries_nodup hP hq),
      List.toFinset_card_of_nodup (rseries_nodup hP ha), rseries_length, rseries_length]
    exact hmax
  have heq := eq_of_subset_of_card_le hsub hcard
  have hb : b ∈ (RSeries a P).toFinset := by
    rw [heq]
    exact List.mem_toFinset.mpr hbq
  exact List.mem_toFinset.mp hb

/-- **Notebook line 4721 with its footnote (`page112.jpg`, right).** "Let b ∉ S_a. But b will also have a
R-series where a ∉ S_b. * Since ᵃN_P ≥ ᵇN_P."

*Faithfulness: FAITHFUL, DETAIL ADDED. The footnote is the whole reason given; the rest is
`mem_of_common_series` with `q = b`.* -/
theorem not_mem_of_not_mem {P a b : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) (hb1 : 1 ≤ b) (hbP : b ≤ P - 1)
    (hmax : nFn b P ≤ nFn a P) (hba : b ∉ RSeries a P) : a ∉ RSeries b P := by
  have hb : ¬ P ∣ b := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  intro hab
  have hbb : b ∈ RSeries b P := by
    have h := pow_mod_mem_rseries hP hb 1
    rwa [pow_one, Nat.mod_eq_of_lt (by omega)] at h
  exact hba (mem_of_common_series hP ha hb hmax hab hbb)

/-- **Notebook lines 4715–4723 and 4687–4700 (`page112.jpg`), the proof of the theorem, with its one
invalid step made a hypothesis.**

"Let suppose that the above statement is not true … Also suppose that the highest N_P possible is
(P−1)/m, where m > 1 … Let one such no. be a such that ᵃN_P = (P−1)/m. Obviously all the nos. < P will not
be present in the R-series of a. Let b ∉ S_a … But, if we can prove that there exists a no. q such that
both (a, b) ∈ S_q then the above proposition will be false and hence ᵠN_P > (P−1)/m … For all values of
m > 1, we can similarly argue that there is a no. r where ʳN_P > (P−1)/m. Thus there exists a no. r such
that ʳN_P = P−1 (greatest). Hence proved."

Hypothesis `H` is what the notebook claims to have shown at "Thus q exists": any two numbers below `P`
lie in the R-series of one number `q`. Given `H`, the rest of the argument is correct.

The notebook writes the highest n-function as `(P−1)/m`, which uses `ᵃN_P = F(P−1)` (Lagrange's theorem,
taken from Volume 1). The argument does not need it: "less than `P − 1`" is enough, and that is how it is
stated here.

*Faithfulness: FAITHFUL, DETAIL ADDED, for the argument from `H`. `H` itself is not proved by the notebook
(see `multiplier_counterexample`) and is equivalent to the theorem (`common_series_iff_primitive_root`).* -/
theorem primitive_root_of_common_series {P : ℕ} (hP : P.Prime)
    (H : ∀ a b, 1 ≤ a → a ≤ P - 1 → 1 ≤ b → b ≤ P - 1 →
      ∃ q, 1 ≤ q ∧ q ≤ P - 1 ∧ a ∈ RSeries q P ∧ b ∈ RSeries q P) :
    ∃ r, 0 < r ∧ r < P ∧ nFn r P = P - 1 := by
  have h2 := hP.two_le
  have hnd : ∀ x, 1 ≤ x → x ≤ P - 1 → ¬ P ∣ x := fun x h1 hx =>
    Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  -- a number a with the highest n-function
  obtain ⟨a, haI, hamax⟩ := exists_max_image (Icc 1 (P - 1)) (fun x => nFn x P)
    ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨ha1, haP⟩ := mem_Icc.mp haI
  have ha := hnd a ha1 haP
  refine ⟨a, by omega, by omega, ?_⟩
  -- suppose the highest n-function is not P − 1
  by_contra hne
  have hlt : nFn a P < P - 1 := lt_of_le_of_ne (nFn_le_pred hP ha) hne
  -- "Obviously all the nos. < P will not be present in the R-series of a. Let b ∉ S_a."
  have hex : ∃ b ∈ Icc 1 (P - 1), b ∉ RSeries a P := by
    by_contra hall
    have hsub : Icc 1 (P - 1) ⊆ (RSeries a P).toFinset := fun b hb =>
      List.mem_toFinset.mpr (by_contra fun hnot => hall ⟨b, hb, hnot⟩)
    have hc := card_le_card hsub
    rw [Nat.card_Icc, List.toFinset_card_of_nodup (rseries_nodup hP ha), rseries_length] at hc
    omega
  obtain ⟨b, hbI, hb⟩ := hex
  obtain ⟨hb1, hbP⟩ := mem_Icc.mp hbI
  -- a number q with both a and b in its R-series
  obtain ⟨q, hq1, hqP, haq, hbq⟩ := H a b ha1 haP hb1 hbP
  -- its n-function is not greater than the highest, so b ∈ S_a after all
  exact hb (mem_of_common_series hP ha (hnd q hq1 hqP) (hamax q (mem_Icc.mpr ⟨hq1, hqP⟩)) haq hbq)

/-- **The missing step is the theorem itself.** "Any two numbers below `P` lie in one R-series" holds
exactly when some number has n-function `P − 1`: one direction is the notebook's argument above, the other
is Volume 1's remark that such a number's R-series contains everything (`Ch2.caseI_mem`). So the notebook's
proof assumes, at the step "a, b ∈ S_q", something as strong as what it sets out to prove. -/
theorem common_series_iff_primitive_root {P : ℕ} (hP : P.Prime) :
    (∀ a b, 1 ≤ a → a ≤ P - 1 → 1 ≤ b → b ≤ P - 1 →
      ∃ q, 1 ≤ q ∧ q ≤ P - 1 ∧ a ∈ RSeries q P ∧ b ∈ RSeries q P)
    ↔ ∃ r, 0 < r ∧ r < P ∧ nFn r P = P - 1 := by
  constructor
  · exact primitive_root_of_common_series hP
  · rintro ⟨r, hr0, hrP, hprim⟩ a b ha1 haP hb1 hbP
    have hr : ¬ P ∣ r := Nat.not_dvd_of_pos_of_lt hr0 hrP
    exact ⟨r, hr0, by omega, caseI_mem hP hr hprim ha1 haP, caseI_mem hP hr hprim hb1 hbP⟩

/-- **Notebook lines 4715–4716 (`page112.jpg`, right), "Theorem (Very imp.)".** "For every prime no. P,
there's at least one no., say r < P, such that ʳN_P = P−1."

The **existence of a primitive root** modulo a prime (stated by Lambert 1769 and Euler 1773; first
complete proof by Gauss, *Disquisitiones Arithmeticae*, 1801, art. 54–55).

*Faithfulness: GAP FILLED. The notebook's proof fails at line 4690, "Then b = aq R_P and a, b ∈ S_q": the
number `q` with `P = F(aq − b)` exists (`exists_multiplier`), but `a` and `b` need not be in its R-series
(`multiplier_counterexample`). No other part of the notebook supplies the step. The statement is true and
is taken from Volume 1's `Ch2.exists_primitive_root`, which is the library's theorem that the non-zero
residues modulo a prime form a cyclic group. The gap of Volume 1 is not closed here.* -/
theorem theorem_very_imp {P : ℕ} (hP : P.Prime) : ∃ r, 0 < r ∧ r < P ∧ nFn r P = P - 1 :=
  exists_primitive_root hP

/-- **Notebook line 4719 (`page112.jpg`, right).** "Now, total no. of numbers n's such that
ⁿN_P = (P−1)/m, is C_((P−1)/m)."

The count of Volume 1, §2.6 (there derived with a primitive root; `Ch2.card_b_eq_C`). The notebook adds
"But here since N_P = P−1 isn't present, that total no. will be more than C_((P−1)/m)", a remark about the
supposed case with no primitive root; it is not used again and is not formalized (the case does not
occur).

*Faithfulness: STATEMENT ONLY. Quoted by the notebook from Volume 1; proved from Volume 1's count with
`a = 1`.* -/
theorem card_nFn_eq {P n : ℕ} (hP : P.Prime) (hn : n ∣ P - 1) :
    ((Icc 1 (P - 1)).filter fun b => nFn b P = n).card = Ch4.C n := by
  have h := card_b_eq_C (a := 1) hP (Nat.not_dvd_of_pos_of_lt one_pos hP.one_lt) hn
  have hc : ∀ b, cnFn 1 b P = nFn b P := fun b => by rw [cnFn_comm, cnFn_one_right hP]
  simpa only [hc] using h

/-- **Notebook line 4702 (`page112.jpg`, left), "Corr."** "Since there exists a no. r such that
ʳN_P = P−1, hence for a given no. n where n = F(P−1), there exists a no. m < P such that ᵐN_P = n. Since r
being known, m can be easily found out."

*Faithfulness: FAITHFUL, DETAIL ADDED. The number is `m = r^((P−1)/n) R_P`, by Volume 1's formula for the
n-function of a power (`Ch2.nFn_pow`); the notebook does not name it.* -/
theorem corr {P n : ℕ} (hP : P.Prime) (hn : n ∣ P - 1) : ∃ m, 0 < m ∧ m < P ∧ nFn m P = n := by
  obtain ⟨r, hr0, hrP, hprim⟩ := theorem_very_imp hP
  have hr : ¬ P ∣ r := Nat.not_dvd_of_pos_of_lt hr0 hrP
  have h2 := hP.two_le
  obtain ⟨d, hd⟩ := hn
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; omega)
  refine ⟨r ^ d % P, Nat.pos_of_ne_zero (pow_mod_ne_zero hP hr d), Nat.mod_lt _ hP.pos, ?_⟩
  rw [nFn_pow hP hr d, hprim, hd, Nat.gcd_mul_left_right, Nat.mul_div_cancel _ hd0]

/-! ## "Condition for a to belong to S_b" (lines 4704–4708 and 4656–4684) -/

/-- At most `n` of the numbers `1, …, P − 1` have an `n`-th power that leaves remainder 1.

A congruence of degree `n` modulo a prime has at most `n` solutions (Lagrange 1770). Not in the notebook;
it is what the "condition" below needs, and it is taken from the library. -/
theorem card_pow_eq_one_le {P : ℕ} (hP : P.Prime) {n : ℕ} (hn : 0 < n) :
    ((Icc 1 (P - 1)).filter fun x => x ^ n % P = 1).card ≤ n := by
  classical
  have : Fact P.Prime := ⟨hP⟩
  have h2 := hP.two_le
  calc ((Icc 1 (P - 1)).filter fun x => x ^ n % P = 1).card
      ≤ (Polynomial.nthRootsFinset n (1 : ZMod P)).card := by
        apply card_le_card_of_injOn (fun x : ℕ => (x : ZMod P))
        · intro x hx
          have hx' := (mem_filter.mp (mem_coe.mp hx)).2
          exact mem_coe.mpr
            ((Polynomial.mem_nthRootsFinset hn 1).mpr ((zmod_pow_eq_one_iff hP x n).mpr hx'))
        · intro x hx y hy hxy
          have hx' := mem_Icc.mp (mem_filter.mp (mem_coe.mp hx)).1
          have hy' := mem_Icc.mp (mem_filter.mp (mem_coe.mp hy)).1
          have h := (ZMod.natCast_eq_natCast_iff' x y P).mp hxy
          rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    _ ≤ n := by
        rw [Polynomial.nthRootsFinset_def]
        exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n 1)

/-- **Notebook line 4704 (`page112.jpg`, left).** "Condition for a to belong to S_b is ᵃN_P = F(ᵇN_P)."

In modern words: in the group of non-zero residues modulo a prime, `a` is a power of `b` exactly when
the order of `a` divides the order of `b`.

"Only if" is theorem (1) of Volume 1, §2.5 (`Ch2.nFn_dvd_of_mem_rseries`). "If" is new here, and the
notebook gives no proof of it; it needs more than the n-function's definition (it is false for a
composite modulus: modulo 8 the numbers 3 and 5 both have order 2 and neither is a power of the other).

*Faithfulness: STATEMENT ONLY. "If" is proved here by counting: the `ᵇN_P` members of `S_b` all satisfy
`x^(ᵇN_P) R_P = 1`, at most `ᵇN_P` numbers do (`card_pow_eq_one_le`, from the library), so `S_b` is all of
them, and `a` is one.* -/
theorem mem_rseries_iff_nFn_dvd {P a b : ℕ} (hP : P.Prime) (ha1 : 1 ≤ a) (haP : a ≤ P - 1)
    (hb : ¬ P ∣ b) : a ∈ RSeries b P ↔ nFn a P ∣ nFn b P := by
  have ha : ¬ P ∣ a := Nat.not_dvd_of_pos_of_lt (by omega) (by have := hP.two_le; omega)
  constructor
  · exact fun h => (nFn_dvd_of_mem_rseries hP hb h).2
  · intro hdvd
    have hn : 0 < nFn b P := nFn_pos hP hb
    have hsub : (RSeries b P).toFinset ⊆ (Icc 1 (P - 1)).filter fun x => x ^ nFn b P % P = 1 := by
      intro r hr
      obtain ⟨x, -, -, rfl⟩ := mem_rseries.mp (List.mem_toFinset.mp hr)
      refine mem_filter.mpr ⟨mem_Icc.mpr (Rn_pos_le hP hb x), ?_⟩
      show (b ^ x % P) ^ nFn b P % P = 1
      rw [pow_mod_pow]
      exact pow_mod_eq_one_of_nFn_dvd hP hb (Dvd.intro_left _ rfl)
    have hcard : ((Icc 1 (P - 1)).filter fun x => x ^ nFn b P % P = 1).card
        ≤ (RSeries b P).toFinset.card := by
      rw [List.toFinset_card_of_nodup (rseries_nodup hP hb), rseries_length]
      exact card_pow_eq_one_le hP hn
    have heq := eq_of_subset_of_card_le hsub hcard
    have haT : a ∈ (Icc 1 (P - 1)).filter fun x => x ^ nFn b P % P = 1 :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨ha1, haP⟩, pow_mod_eq_one_of_nFn_dvd hP ha hdvd⟩
    rw [← heq] at haT
    exact List.mem_toFinset.mp haT

/-- The condition fails for a composite modulus: modulo 8, `3² ≡ 5² ≡ 1`, and 3 is not a power of 5. -/
theorem condition_fails_mod_eight : 3 ^ 2 % 8 = 1 ∧ 5 ^ 2 % 8 = 1 ∧ ∀ k < 2, 5 ^ k % 8 ≠ 3 := by
  decide

/-- **Notebook lines 4656–4671 (`page111.jpg`, right), the arithmetic of the proof.**
"⇒ n₁/HCF(x, n₁) = F(n₂) = F(HCF(n₁, n₂)) [∵ L.H.S = F(n₁) = F(n₂)] ⇒ n₁/HCF(n₁, n₂) = F(HCF(x, n₁)) = F(x)."

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's two steps, and the same steps backwards for the
converse (which the notebook uses when it lists all the `x`).* -/
theorem div_hcf_dvd_iff {n₁ n₂ x : ℕ} (h₁ : 0 < n₁) :
    n₁ / Nat.gcd x n₁ ∣ n₂ ↔ n₁ / Nat.gcd n₁ n₂ ∣ x := by
  have hd : 0 < Nat.gcd x n₁ := Nat.gcd_pos_of_pos_right _ h₁
  have hg : 0 < Nat.gcd n₁ n₂ := Nat.gcd_pos_of_pos_left _ h₁
  constructor
  · intro h
    -- L.H.S = F(n₁) and = F(n₂), so = F(HCF(n₁, n₂))
    have h1 : n₁ / Nat.gcd x n₁ ∣ Nat.gcd n₁ n₂ :=
      Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right x n₁)) h
    -- ⇒ n₁ / HCF(n₁, n₂) = F(HCF(x, n₁))
    have h2 : n₁ ∣ Nat.gcd x n₁ * Nat.gcd n₁ n₂ :=
      (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_right x n₁) hd).mp h1
    have h3 : n₁ / Nat.gcd n₁ n₂ ∣ Nat.gcd x n₁ :=
      (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left n₁ n₂) hg).mpr (by rwa [mul_comm])
    -- = F(x)
    exact h3.trans (Nat.gcd_dvd_left x n₁)
  · intro h
    have h3 : n₁ / Nat.gcd n₁ n₂ ∣ Nat.gcd x n₁ :=
      Nat.dvd_gcd h (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n₁ n₂))
    have h2 : n₁ ∣ Nat.gcd n₁ n₂ * Nat.gcd x n₁ :=
      (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left n₁ n₂) hg).mp h3
    have h1 : n₁ / Nat.gcd x n₁ ∣ Nat.gcd n₁ n₂ :=
      (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_right x n₁) hd).mpr (by rwa [mul_comm])
    exact h1.trans (Nat.gcd_dvd_right n₁ n₂)

/-- **Notebook lines 4705–4708 and 4656–4671 (`page112.jpg` left, `page111.jpg` right).** "Now let
(a, b) < P and ᵃN_P = n₁, ᵇN_P = n₂ and let m < P and m ∈ S_a. Then let m = aˣR_P. Then condition for
m ∈ S_b also, is x = k n₁/HCF(n₁, n₂) … Proof: Since m = aˣR_P, ᵐN_P = n₁/HCF(x, n₁). Now,
ᵐN_P = F(ᵇN_P) if m ∈ S_b ⇒ n₁/HCF(x, n₁) = F(n₂) … ∴ x = k n₁/HCF(n₁, n₂)."

`aˣR_P` is in the R-series of `b` exactly when `x` is a multiple of `n₁/HCF(n₁, n₂)`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook's proof: the n-function of a power (Volume 1,
`Ch2.nFn_pow`), the "condition", the arithmetic step. The notebook's lines prove "only if"; "if" needs the
"if" half of the condition.* -/
theorem pow_mem_rseries_iff {P a b x : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) (hb : ¬ P ∣ b) :
    a ^ x % P ∈ RSeries b P ↔ nFn a P / Nat.gcd (nFn a P) (nFn b P) ∣ x := by
  have hm : 1 ≤ a ^ x % P ∧ a ^ x % P ≤ P - 1 := Rn_pos_le hP ha x
  rw [mem_rseries_iff_nFn_dvd hP hm.1 hm.2 hb, nFn_pow hP ha x]
  exact div_hcf_dvd_iff (nFn_pos hP ha)

/-- **Notebook lines 4708 and 4671–4674.** "x = k n₁/HCF(n₁, n₂), where 1 ≤ k ≤ HCF(n₁, n₂)" ("But
∵ 1 ≤ x ≤ n₁, ∴ 1 ≤ k ≤ HCF(n₁, n₂). Hence proved.")

So the R-series of `a` and of `b` have exactly `HCF(ᵃN_P, ᵇN_P)` members in common.

*Faithfulness: FAITHFUL.* -/
theorem common_members {P a b x : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) (hb : ¬ P ∣ b) (hx1 : 1 ≤ x)
    (hxn : x ≤ nFn a P) :
    a ^ x % P ∈ RSeries b P ↔
      ∃ k, 1 ≤ k ∧ k ≤ Nat.gcd (nFn a P) (nFn b P)
        ∧ x = k * (nFn a P / Nat.gcd (nFn a P) (nFn b P)) := by
  rw [pow_mem_rseries_iff hP ha hb]
  have hn₁ : 0 < nFn a P := nFn_pos hP ha
  have hg : 0 < Nat.gcd (nFn a P) (nFn b P) := Nat.gcd_pos_of_pos_left _ hn₁
  have hgd : Nat.gcd (nFn a P) (nFn b P) ∣ nFn a P := Nat.gcd_dvd_left _ _
  have hq : 0 < nFn a P / Nat.gcd (nFn a P) (nFn b P) :=
    Nat.div_pos (Nat.le_of_dvd hn₁ hgd) hg
  have hmul : nFn a P / Nat.gcd (nFn a P) (nFn b P) * Nat.gcd (nFn a P) (nFn b P) = nFn a P :=
    Nat.div_mul_cancel hgd
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, Nat.pos_of_ne_zero ?_, ?_, by rw [hk, mul_comm]⟩
    · rintro rfl
      rw [mul_zero] at hk
      omega
    · by_contra hlt
      have h := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_le hlt) hq
      rw [hmul, ← hk] at h
      omega
  · rintro ⟨k, -, -, rfl⟩
    exact Dvd.intro_left k rfl

/-- **Notebook lines 4677–4680 (`page111.jpg`, right), special case i).** "If n₁ → n₂ ∈ P, then
HCF(n₁, n₂) = 1 ∴ k = 1 and x = n₁. Thus in this case only m = a^(n₁) R_P = 1 ∈ S_b."

*Faithfulness: FAITHFUL.* -/
theorem special_case_i {P a b x : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) (hb : ¬ P ∣ b)
    (hcop : Nat.Coprime (nFn a P) (nFn b P)) (hx1 : 1 ≤ x) (hxn : x ≤ nFn a P) :
    a ^ x % P ∈ RSeries b P ↔ x = nFn a P := by
  rw [pow_mem_rseries_iff hP ha hb, Nat.Coprime.gcd_eq_one hcop, Nat.div_one]
  constructor
  · exact fun h => Nat.le_antisymm hxn (Nat.le_of_dvd hx1 h)
  · rintro rfl
    exact dvd_rfl

/-- **Notebook lines 4681–4683 (`page111.jpg`, right), special case ii).** "If n₁ = F(n₂) ⇒
HCF(n₁, n₂) = n₁ ∴ x = k, 1 ≤ k ≤ n₁. Thus all nos. belonging to S_a ∈ S_b."

*Faithfulness: FAITHFUL.* -/
theorem special_case_ii {P a b : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) (hb : ¬ P ∣ b)
    (hdvd : nFn a P ∣ nFn b P) (x : ℕ) : a ^ x % P ∈ RSeries b P := by
  rw [pow_mem_rseries_iff hP ha hb, Nat.gcd_eq_left hdvd, Nat.div_self (nFn_pos hP ha)]
  exact one_dvd x

/-- **Notebook lines 4684–4685 (`page111.jpg`, right).** "When n₂ = P−1, n₁ = F(n₂) always. Thus when
ᵇN_P = P−1, all nos. (m < P) ∈ S_b."

The first sentence is Lagrange's theorem for the powers of `a`, used as known (it is the gap of Volume 1,
`nFn_dvd_pred`, filled there from the library). The second is line 366 of Volume 1.

*Faithfulness: restatement of Volume 1 (`nFn_dvd_pred`, `Ch2.caseI_mem`).* -/
theorem all_in_full_series {P a b : ℕ} (hP : P.Prime) (ha1 : 1 ≤ a) (haP : a ≤ P - 1) (hb : ¬ P ∣ b)
    (hfull : nFn b P = P - 1) : nFn a P ∣ nFn b P ∧ a ∈ RSeries b P := by
  have ha : ¬ P ∣ a := Nat.not_dvd_of_pos_of_lt (by omega) (by have := hP.two_le; omega)
  exact ⟨hfull ▸ nFn_dvd_pred hP ha, caseI_mem hP hb hfull ha1 haP⟩

/-! ## "Important property" (lines 4631–4637; `page111.jpg`, left) -/

/-- **Notebook lines 4632–4635.** "If aᵐR_P = b then b^(((P−1)q+1)/m) R_P = a, where m = F((P−1)q+1). Or,
a = b^((nq+1)/m) R_P, where n = ᵃN_P and m = F(nq+1)."

The second form: an `m`-th root modulo `P` is recovered by raising to the power `(nq+1)/m`.

*Faithfulness: STATEMENT ONLY. The notebook gives no proof. It is one line: `b^((nq+1)/m) = a^(nq+1)
= (aⁿ)^q · a`.* -/
theorem important_property {P a m q : ℕ} (hP : P.Prime) (ha1 : 1 ≤ a) (haP : a ≤ P - 1)
    (hmq : m ∣ nFn a P * q + 1) : (a ^ m % P) ^ ((nFn a P * q + 1) / m) % P = a := by
  have h2 := hP.two_le
  have ha : ¬ P ∣ a := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [pow_mod_pow, Nat.mul_div_cancel' hmq, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod,
    pow_nFn_mod hP ha, one_pow, Nat.mod_eq_of_lt hP.one_lt, one_mul, Nat.mod_mod,
    Nat.mod_eq_of_lt (by omega)]

/-- **Notebook lines 4632–4633, the first form**, with `P − 1` in place of the n-function.

*Faithfulness: STATEMENT ONLY. As above, with Fermat's little theorem (Volume 1, Theorem 1).* -/
theorem important_property' {P a m q : ℕ} (hP : P.Prime) (ha1 : 1 ≤ a) (haP : a ≤ P - 1)
    (hmq : m ∣ (P - 1) * q + 1) : (a ^ m % P) ^ (((P - 1) * q + 1) / m) % P = a := by
  have h2 := hP.two_le
  have ha : ¬ P ∣ a := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [pow_mod_pow, Nat.mul_div_cancel' hmq, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod,
    pow_pred_mod hP ha, one_pow, Nat.mod_eq_of_lt hP.one_lt, one_mul, Nat.mod_mod,
    Nat.mod_eq_of_lt (by omega)]

/-- **Notebook line 4637.** "It is obvious that it is possible to find q only if m → n ∈ P": a `q` with
`m = F(nq + 1)` exists exactly when `m` and `n` are relatively prime.

*Faithfulness: STATEMENT ONLY ("It is obvious"). "Only if": a common factor of `m` and `n` is a factor of
`nq + 1` and of `nq`. "If": `n` has an inverse modulo `m` (from the library).* -/
theorem exists_q_iff_coprime {m n : ℕ} (hm : 0 < m) : (∃ q, m ∣ n * q + 1) ↔ Nat.Coprime m n := by
  constructor
  · rintro ⟨q, hq⟩
    have h1 : Nat.gcd m n ∣ n * q + 1 := (Nat.gcd_dvd_left m n).trans hq
    have h2 : Nat.gcd m n ∣ n * q := (Nat.gcd_dvd_right m n).mul_right q
    exact Nat.dvd_one.mp ((Nat.dvd_add_right h2).mp h1)
  · intro hcop
    have : NeZero m := ⟨hm.ne'⟩
    refine ⟨(-(n : ZMod m)⁻¹).val, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, mul_neg, ZMod.coe_mul_inv_eq_one n hcop.symm]
    ring

/-- **Notebook line 4637.** "Hence only if m is coprime to n, then bˣR_P = a, x ≤ n. Otherwise there's no
such x and hence a ∉ S_b" (`b = aᵐR_P`, `n = ᵃN_P`).

`a` is a power of `aᵐ` modulo `P` exactly when `m` is relatively prime to the n-function of `a`.

*Faithfulness: STATEMENT ONLY. From the "condition" and Volume 1's n-function of a power:
`ᵇN_P = n/HCF(m, n)`, and `n` is a factor of that only when the HCF is 1.* -/
theorem mem_rseries_pow_iff_coprime {P a m : ℕ} (hP : P.Prime) (ha1 : 1 ≤ a) (haP : a ≤ P - 1) :
    a ∈ RSeries (a ^ m % P) P ↔ Nat.Coprime m (nFn a P) := by
  have h2 := hP.two_le
  have ha : ¬ P ∣ a := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hn : 0 < nFn a P := nFn_pos hP ha
  have hg : 0 < Nat.gcd m (nFn a P) := Nat.gcd_pos_of_pos_right _ hn
  rw [mem_rseries_iff_nFn_dvd hP ha1 haP (not_dvd_pow_mod hP ha m), nFn_pow hP ha m]
  constructor
  · intro h
    have hq : 0 < nFn a P / Nat.gcd m (nFn a P) :=
      Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right _ _)) hg
    have hle : nFn a P ≤ nFn a P / Nat.gcd m (nFn a P) := Nat.le_of_dvd hq h
    have hmul : nFn a P / Nat.gcd m (nFn a P) * Nat.gcd m (nFn a P) = nFn a P :=
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    by_contra hne
    have hg2 : 2 ≤ Nat.gcd m (nFn a P) := by
      have : Nat.gcd m (nFn a P) ≠ 1 := hne
      omega
    have := Nat.mul_le_mul_left (nFn a P / Nat.gcd m (nFn a P)) hg2
    omega
  · intro hcop
    rw [Nat.Coprime.gcd_eq_one hcop, Nat.div_one]

/-! ## Not in the notebook: what these pages would give for Volume 1's first gap -/

/-- **Fermat's little theorem from `multiples_permute` alone.** The numbers `a·1, a·2, …, a·(P−1)` leave
the remainders `1, …, P−1` in some order; multiplying them together, `a^(P−1)·⌊(P−1)` and `⌊(P−1)` leave the
same remainder, and `⌊(P−1)` can be cancelled.

This is the classical proof by Ivory (1806). **It is not in the notebook.** It is recorded because both
ingredients are on `page112.jpg`: the notebook proves that `aq R_P` "varies from 1 to P−1" and uses it
only to find `q`. With it, Theorem 1 of Volume 1 has a proof that does not pass through the gap
"the period divides `P − 1`". -/
theorem fermat_from_multiplier {P a : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) : a ^ (P - 1) % P = 1 := by
  obtain ⟨himg, hinj⟩ := multiples_permute hP ha
  have h2 := hP.two_le
  -- the product of the remainders is the product of 1, …, P − 1
  have h1 : ∏ q ∈ Icc 1 (P - 1), (a * q % P) = ∏ q ∈ Icc 1 (P - 1), q := by
    conv_rhs => rw [← himg]
    rw [prod_image hinj]
  -- so a^(P−1) · F and F leave the same remainder, F = 1·2·…·(P−1)
  have h3 : a ^ (P - 1) * ∏ q ∈ Icc 1 (P - 1), q ≡ 1 * ∏ q ∈ Icc 1 (P - 1), q [MOD P] := by
    have h4 : ∏ q ∈ Icc 1 (P - 1), (a * q) = a ^ (P - 1) * ∏ q ∈ Icc 1 (P - 1), q := by
      rw [prod_mul_distrib, prod_const, Nat.card_Icc]
      congr 2
    rw [Nat.ModEq, ← h4, one_mul, prod_nat_mod, h1]
  -- F is not a multiple of P
  have hcop : Nat.gcd P (∏ q ∈ Icc 1 (P - 1), q) = 1 := by
    rw [← Nat.coprime_iff_gcd_eq_one, Nat.Prime.coprime_iff_not_dvd hP]
    intro hd
    obtain ⟨q, hq, hdvd⟩ := Prime.exists_mem_finset_dvd (Nat.Prime.prime hP) hd
    have hq' := mem_Icc.mp hq
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
  have h5 := Nat.ModEq.cancel_right_of_coprime hcop h3
  rw [Nat.ModEq, Nat.mod_eq_of_lt hP.one_lt] at h5
  exact h5

/-- **Lagrange's theorem for the powers of `a` (`ᵃN_P = F(P−1)`) from the two results of these pages.**
`fermat_from_multiplier` gives `a^(P−1) R_P = 1`; the theorem on HCF (`nFn_dvd_of_hcf`) then gives
`ᵃN_P = F(P − 1)`. No group theory from the library is used.

**Not in the notebook**: the notebook has both results and does not combine them. So the first gap of
Volume 1 is not closed by the notebook, but it can be closed with what is on `page112.jpg` and
`page113.jpg`. -/
theorem lagrange_from_these_pages {P a : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) : nFn a P ∣ P - 1 :=
  nFn_dvd_of_hcf hP ha (fermat_from_multiplier hP ha)

end Rediscovery.V2.PrimitiveRoot
