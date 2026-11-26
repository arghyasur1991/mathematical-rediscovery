import Rediscovery.Volume1.Ch3_Sec1_3_MSeries

/-!
# Volume 1, Chapter 3, §3.4 and §3.5: the sum of the M-series; `m − 1 = F(c₁ + c₂ + … + c_n)`

Diary: `diary/volume_1/math_research_diary.md` lines 908–1038 (pages 27–30), written early February 2005.

Diary notation used in this file (the definitions are in `Ch3_Sec1_3_MSeries.lean` and `Defs.lean`):

| Diary | Meaning | Lean |
|---|---|---|
| `ᵃR_b`, `ᵃQ_b` | remainder, quotient of `a` on division by `b` | `a % b`, `a / b` |
| `R_n` | `ᵐⁿR_P` | `Rn m P n` |
| `ᵐN_P` | the n-function (the order of `m` mod `P`) | `nFn m P` |
| `c_n` | the `n`-th digit of the ORV of `P` in base `m` | `cDigit m P n` |
| `M_n` | `ᵐⁿQ_P` | `M m P n` |
| `ᵐM_P`, `∑ ᵐM_P` | the M-series, the sum of its elements | `MSeries m P`, `(MSeries m P).sum` |
| `f_n` | the frequency of `n` in `ᵐM_P` | `freq m P n` |
| `a = F(b)` | `a` is a factor of `b` | `a ∣ b` |
| `c₁ + c₂ + … + c_n` | | `∑ i ∈ Finset.range n, cDigit m P (i + 1)` |
| `R₀ + R₁ + … + R_(n−1)` | | `∑ i ∈ Finset.range n, Rn m P i` |

`∑ ᵐM_P = (m − 1)(P − 1)/2` is the classical identity `∑ₖ ⌊mk/P⌋ = (m − 1)(P − 1)/2` for `m`, `P`
relatively prime (it is the lattice-point count in Gauss's third proof and Eisenstein's proof of
quadratic reciprocity). The diary proves it twice; the "alternate method" is the usual textbook proof.

Results are stated as `2 × sum = …` as well as with the diary's division by 2.

Pages 28–30 were not.
-/

namespace Rediscovery.V1.Ch3

open Rediscovery.V1.Ch2

/-! ## Sums written out -/

/-- Helper. The sum of the list `f 0, f 1, …, f (N−1)`. -/
theorem list_sum_map_range (f : ℕ → ℕ) (N : ℕ) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- Helper. `f 1 + f 2 + … + f N`, counted from 1 or from 0. -/
theorem sum_Icc_eq_sum_range (f : ℕ → ℕ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, f k = ∑ i ∈ Finset.range N, f (i + 1) := by
  induction N with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- Helper. `g 1 + … + g n = g 0 + … + g (n−1)` when `g n = g 0`. -/
theorem sum_shift (g : ℕ → ℕ) {n : ℕ} (h : g n = g 0) :
    ∑ i ∈ Finset.range n, g (i + 1) = ∑ i ∈ Finset.range n, g i := by
  have h1 := Finset.sum_range_succ g n
  have h2 := Finset.sum_range_succ' g n
  rw [h1, h] at h2
  exact (Nat.add_right_cancel h2).symm

/-- Helper. The sum of the M-series is `M_1 + M_2 + … + M_(P−1)`. -/
theorem mseries_sum (m P : ℕ) : (MSeries m P).sum = ∑ k ∈ Finset.Icc 1 (P - 1), M m P k := by
  unfold MSeries
  rw [list_sum_map_range, sum_Icc_eq_sum_range]

/-! ## §3.4 The sum of all elements of the M-series, by frequencies (pages 27–28) -/

/-- **Diary lines 909–911 (page 27).** "Since there are nos. from 0 to m−1, each of frequency f_r, hence
S = ∑ ᵐM_P = 0f₀ + 1f₁ + 2f₂ + 3f₃ + … + (m−1)f_(m−1)."

*Faithfulness: FAITHFUL. The elements are grouped by their value.* -/
theorem mseries_sum_by_freq {m : ℕ} (hm : 0 < m) (P : ℕ) :
    (MSeries m P).sum = ∑ n ∈ Finset.range m, n * freq m P n := by
  rw [mseries_sum]
  have hmaps : ∀ k ∈ Finset.Icc 1 (P - 1), M m P k ∈ Finset.range m := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    exact Finset.mem_range.mpr (M_lt hm (by omega))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun k => M m P k)]
  apply Finset.sum_congr rfl
  intro n _
  -- each of the f_n elements equal to n contributes n
  calc ∑ k ∈ (Finset.Icc 1 (P - 1)).filter (fun k => M m P k = n), M m P k
      = ∑ _k ∈ (Finset.Icc 1 (P - 1)).filter (fun k => M m P k = n), n :=
        Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.mp hk).2)
    _ = n * freq m P n := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
        rfl

/-- Helper. An even number of terms, added in pairs: the first with the last, the second with the last
but one, and so on. -/
theorem sum_pairs_even (g : ℕ → ℕ) (h : ℕ) :
    ∑ r ∈ Finset.range (h + h), g r = ∑ r ∈ Finset.range h, (g r + g (h + h - 1 - r)) := by
  rw [Finset.sum_range_add, Finset.sum_add_distrib]
  congr 1
  -- the second half, read backwards
  calc ∑ x ∈ Finset.range h, g (h + x)
      = ∑ x ∈ Finset.range h, g (h + (h - 1 - x)) :=
        (Finset.sum_range_reflect (fun x => g (h + x)) h).symm
    _ = ∑ r ∈ Finset.range h, g (h + h - 1 - r) := by
        apply Finset.sum_congr rfl
        intro r hr
        have := Finset.mem_range.mp hr
        congr 1
        omega

/-- Helper. An odd number of terms, added in pairs, with the middle term left over. -/
theorem sum_pairs_odd (g : ℕ → ℕ) (h : ℕ) :
    ∑ r ∈ Finset.range (h + h + 1), g r
      = ∑ r ∈ Finset.range h, (g r + g (h + h - r)) + g h := by
  have e : h + h + 1 = h + (h + 1) := by ring
  rw [e, Finset.sum_range_add, Finset.sum_range_succ' (fun x => g (h + x)) h,
    Finset.sum_add_distrib]
  -- the terms after the middle one, read backwards
  have hrefl : ∑ k ∈ Finset.range h, g (h + (k + 1)) = ∑ r ∈ Finset.range h, g (h + h - r) := by
    calc ∑ k ∈ Finset.range h, g (h + (k + 1))
        = ∑ k ∈ Finset.range h, g (h + (h - 1 - k + 1)) :=
          (Finset.sum_range_reflect (fun k => g (h + (k + 1))) h).symm
      _ = ∑ r ∈ Finset.range h, g (h + h - r) := by
          apply Finset.sum_congr rfl
          intro r hr
          have := Finset.mem_range.mp hr
          congr 1
          omega
  rw [hrefl, add_zero, add_assoc]

/-- **Diary lines 913–932 (page 27), the sum of the M-series, first method, Case I.** "If m is odd, we
know f₁ = f_(m−2), f₂ = f_(m−3), … f_((m−3)/2) = f_((m+1)/2). ∴ S = (f₁ + (m−2)f_(m−2)) +
(2f₂ + (m−3)f_(m−3)) + … + f_((m−1)/2)·((m−1)/2) + f_(m−1)(m−1) = … = (m−1)/2 · (f₀ + f₁ + f₂ + … +
f_(m−1)) (using f_r = f_(m−1−r)) = (m−1)/2 · (P−1)." Stated without the division: `2S = (m−1)(P−1)`.

*Faithfulness: FAITHFUL. The diary's pairing: `r·f_r` with `(m−1−r)·f_(m−1−r)` for `r` below
`(m−1)/2` (the pair for `r = 0` is the diary's term `f_(m−1)(m−1)`), each pair giving `(m−1)·f_r`; the
middle term `((m−1)/2)·f_((m−1)/2)`; and the same pairing of the frequencies themselves to get
`P − 1`.* -/
theorem mseries_sum_odd_case {m P : ℕ} (hc : Nat.Coprime m P) (hodd : Odd m) :
    2 * (MSeries m P).sum = (m - 1) * (P - 1) := by
  obtain ⟨h, hh⟩ := hodd
  have hm' : m = h + h + 1 := by omega
  subst hm'
  have hm : 0 < h + h + 1 := by omega
  rw [mseries_sum_by_freq hm]
  -- we know f₁ = f_(m−2), f₂ = f_(m−3), …  (and f₀ = f_(m−1))
  have hsym : ∀ r ∈ Finset.range h, freq (h + h + 1) P (h + h - r) = freq (h + h + 1) P r := by
    intro r hr
    have hr' := Finset.mem_range.mp hr
    have hs := freq_symm hm hc (by omega : r < h + h + 1)
    rw [show h + h + 1 - 1 - r = h + h - r by omega] at hs
    exact hs.symm
  -- S = (pairs) + middle term = (m − 1)(f₀ + … + f_((m−3)/2)) + ((m−1)/2) f_((m−1)/2)
  have hS : ∑ n ∈ Finset.range (h + h + 1), n * freq (h + h + 1) P n
      = (h + h) * ∑ r ∈ Finset.range h, freq (h + h + 1) P r + h * freq (h + h + 1) P h := by
    have key : ∑ n ∈ Finset.range (h + h + 1), n * freq (h + h + 1) P n
        = ∑ r ∈ Finset.range h,
            (r * freq (h + h + 1) P r + (h + h - r) * freq (h + h + 1) P (h + h - r))
          + h * freq (h + h + 1) P h :=
      sum_pairs_odd (fun n => n * freq (h + h + 1) P n) h
    rw [key, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    have hr' := Finset.mem_range.mp hr
    rw [hsym r hr, ← add_mul]
    congr 1
    omega
  -- f₀ + f₁ + … + f_(m−1) = P − 1, paired in the same way
  have htot : ∑ r ∈ Finset.range h, freq (h + h + 1) P r
      + ∑ r ∈ Finset.range h, freq (h + h + 1) P r + freq (h + h + 1) P h = P - 1 := by
    have h1 := freq_sum hm P
    rw [sum_pairs_odd (freq (h + h + 1) P) h] at h1
    have hpair : ∑ r ∈ Finset.range h, (freq (h + h + 1) P r + freq (h + h + 1) P (h + h - r))
        = ∑ r ∈ Finset.range h, (freq (h + h + 1) P r + freq (h + h + 1) P r) :=
      Finset.sum_congr rfl (fun r hr => by rw [hsym r hr])
    rw [hpair, Finset.sum_add_distrib] at h1
    exact h1
  rw [hS, Nat.add_sub_cancel, ← htot]
  ring

/-- **Diary lines 936–949 (page 28), the sum of the M-series, first method, Case II.** "If m is even, we
have f₀ = f_(m−1), f₁ = f_(m−2), … f_(m/2−1) = f_(m/2). Hence S = … = (f₁ + (m−2)f_(m−2)) + … +
{(m/2−1)f_(m/2−1) + (m/2)f_(m/2)} + (m−1)f_(m−1) = (m−1)(f₁ + f₂ + … + f_(m/2−1) + f_(m−1)) =
(m−1)(f₀ + f₁ + … + f_(m/2−1)) = (m−1)·(P−1)/2 (using f_n = f_(m−1−n))."

*Faithfulness: FAITHFUL. The diary's pairing, each pair giving `(m−1)·f_r`; and
`f₀ + … + f_(m/2−1)` is half of `P − 1` by the same pairing of the frequencies.* -/
theorem mseries_sum_even_case {m P : ℕ} (hm : 0 < m) (hc : Nat.Coprime m P) (heven : Even m) :
    2 * (MSeries m P).sum = (m - 1) * (P - 1) := by
  obtain ⟨h, rfl⟩ := heven
  rw [mseries_sum_by_freq hm]
  -- we have f₀ = f_(m−1), f₁ = f_(m−2), …, f_(m/2−1) = f_(m/2)
  have hsym : ∀ r ∈ Finset.range h, freq (h + h) P (h + h - 1 - r) = freq (h + h) P r := by
    intro r hr
    have hr' := Finset.mem_range.mp hr
    exact (freq_symm hm hc (by omega : r < h + h)).symm
  -- S = (pairs) = (m − 1)(f₀ + f₁ + … + f_(m/2−1))
  have hS : ∑ n ∈ Finset.range (h + h), n * freq (h + h) P n
      = (h + h - 1) * ∑ r ∈ Finset.range h, freq (h + h) P r := by
    have key : ∑ n ∈ Finset.range (h + h), n * freq (h + h) P n
        = ∑ r ∈ Finset.range h,
            (r * freq (h + h) P r + (h + h - 1 - r) * freq (h + h) P (h + h - 1 - r)) :=
      sum_pairs_even (fun n => n * freq (h + h) P n) h
    rw [key, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have hr' := Finset.mem_range.mp hr
    rw [hsym r hr, ← add_mul]
    congr 1
    omega
  -- f₀ + … + f_(m/2−1) = (P − 1)/2, using f_n = f_(m−1−n)
  have hhalf : 2 * ∑ r ∈ Finset.range h, freq (h + h) P r = P - 1 := by
    have h1 := freq_sum hm P
    rw [sum_pairs_even (freq (h + h) P) h] at h1
    have hpair : ∑ r ∈ Finset.range h, (freq (h + h) P r + freq (h + h) P (h + h - 1 - r))
        = ∑ r ∈ Finset.range h, (freq (h + h) P r + freq (h + h) P r) :=
      Finset.sum_congr rfl (fun r hr => by rw [hsym r hr])
    rw [hpair, Finset.sum_add_distrib] at h1
    omega
  rw [hS]
  calc 2 * ((h + h - 1) * ∑ r ∈ Finset.range h, freq (h + h) P r)
      = (h + h - 1) * (2 * ∑ r ∈ Finset.range h, freq (h + h) P r) := by ring
    _ = (h + h - 1) * (P - 1) := by rw [hhalf]

/-- **Diary line 951 (page 28).** "∴ for all m, ∑ ᵐM_P = (m−1)·(P−1)/2." Stated without the division:
`2S = (m − 1)(P − 1)`.

"For all m" has to exclude the multiples of `P` (`mseries_sum_multiple`); `m` relatively prime to `P`
is what the symmetry of the frequencies needs.

*Faithfulness: FAITHFUL. The two cases above.* -/
theorem mseries_sum_two_mul_by_freq {m P : ℕ} (hm : 0 < m) (hc : Nat.Coprime m P) :
    2 * (MSeries m P).sum = (m - 1) * (P - 1) := by
  rcases Nat.even_or_odd m with he | ho
  · exact mseries_sum_even_case hm hc he
  · exact mseries_sum_odd_case hc ho

/-! ## §3.4 The alternate method (pages 28–29) -/

/-- **Diary lines 979–982 (page 29).** "Now, since 0 < ᵐᵏR_P < P, ∴ ᵐR_P + ²ᵐR_P + … + ᵐ⁽ᴾ⁻¹⁾R_P =
P(P−1)/2 (∵ each term is from 1 to P−1 with no repetition)." Here with the term for `k = 0`, which is
0, included on both sides.

In modern words: multiplication by `m` permutes the residues modulo `P`.

*Faithfulness: FAITHFUL, DETAIL ADDED. "No repetition" is made explicit: if `mk` and `mk′` leave the
same remainder then, cancelling `m` (relatively prime to `P`), so do `k` and `k′`. `P − 1` different
remainders from 1 to `P − 1` are all of them.* -/
theorem sum_mul_mod {m P : ℕ} (hP : 0 < P) (hc : Nat.Coprime m P) :
    ∑ k ∈ Finset.range P, m * k % P = ∑ k ∈ Finset.range P, k := by
  -- no repetition
  have hinj : Set.InjOn (fun k => m * k % P) ↑(Finset.range P) := by
    intro a ha b hb hab
    have ha' := Finset.mem_range.mp (Finset.mem_coe.mp ha)
    have hb' := Finset.mem_range.mp (Finset.mem_coe.mp hb)
    have h1 : m * a ≡ m * b [MOD P] := hab
    have h2 : a ≡ b [MOD P] := Nat.ModEq.cancel_left_of_coprime hc.symm h1
    rw [Nat.ModEq, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h2
    exact h2
  -- so the remainders are all the numbers below P
  have himage : (Finset.range P).image (fun k => m * k % P) = Finset.range P := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Nat.mod_lt _ hP)
    · rw [Finset.card_image_of_injOn hinj]
  calc ∑ k ∈ Finset.range P, m * k % P
      = ∑ x ∈ (Finset.range P).image (fun k => m * k % P), x :=
        (Finset.sum_image (f := fun x => x) hinj).symm
    _ = ∑ k ∈ Finset.range P, k := by rw [himage]

/-- **Diary lines 955–986 (pages 28–29), the sum of the M-series, alternate method.** "We know
M_n = ᵐⁿQ_P. ∴ S = ᵐQ_P + ²ᵐQ_P + … + ᵐ⁽ᴾ⁻¹⁾Q_P. Let ᵐQ_P = q₁, ²ᵐQ_P = q₂ and so on. m = Pq₁ + ᵐR_P,
2m = Pq₂ + ²ᵐR_P, …, m(P−1) = Pq_(P−1) + ᵐ⁽ᴾ⁻¹⁾R_P. Adding all the eqns, m·P(P−1)/2 = P(q₁ + … +
q_(P−1)) + (ᵐR_P + ²ᵐR_P + …). … ∴ S = m(P−1)/2 − (P−1)/2 = (m−1)(P−1)/2."

Classical: `∑ₖ ⌊mk/P⌋ = (m − 1)(P − 1)/2` for `m`, `P` relatively prime; this is the standard proof.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's steps in order; the sum of the remainders is
`sum_mul_mod`.* -/
theorem mseries_sum_two_mul_alternate {m P : ℕ} (hP : 0 < P) (hm : 0 < m) (hc : Nat.Coprime m P) :
    2 * (MSeries m P).sum = (m - 1) * (P - 1) := by
  -- S = ᵐQ_P + ²ᵐQ_P + … + ᵐ⁽ᴾ⁻¹⁾Q_P   (the term for k = 0 is 0)
  have hS : (MSeries m P).sum = ∑ k ∈ Finset.range P, M m P k := by
    rw [mseries_sum, sum_Icc_eq_sum_range]
    obtain ⟨c, rfl⟩ : ∃ c, P = c + 1 := ⟨P - 1, by omega⟩
    rw [Nat.add_sub_cancel, Finset.sum_range_succ' (fun k => M m (c + 1) k) c]
    simp [M]
  -- adding all the equations  m k = P q_k + (m k) R_P
  have hadd : ∑ k ∈ Finset.range P, m * k
      = P * ∑ k ∈ Finset.range P, M m P k + ∑ k ∈ Finset.range P, m * k % P := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    exact (Nat.div_add_mod (m * k) P).symm
  -- the remainders add up to 1 + 2 + … + (P−1), and so do the k
  have hleft : ∑ k ∈ Finset.range P, m * k = m * ∑ k ∈ Finset.range P, k :=
    (Finset.mul_sum (Finset.range P) (fun k => k) m).symm
  rw [sum_mul_mod hP hc, hleft] at hadd
  -- 1 + 2 + … + (P−1) = P(P−1)/2
  have hT := Finset.sum_range_id_mul_two P
  rw [hS]
  -- m T = P S + T and 2 T = P (P − 1)  give  2 S = (m − 1)(P − 1)
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h1 : m' * ∑ k ∈ Finset.range P, k = P * ∑ k ∈ Finset.range P, M (m' + 1) P k := by
    have hexp : (m' + 1) * ∑ k ∈ Finset.range P, k
        = m' * ∑ k ∈ Finset.range P, k + ∑ k ∈ Finset.range P, k := by ring
    omega
  apply Nat.eq_of_mul_eq_mul_left hP
  calc P * (2 * ∑ k ∈ Finset.range P, M (m' + 1) P k)
      = 2 * (P * ∑ k ∈ Finset.range P, M (m' + 1) P k) := by ring
    _ = 2 * (m' * ∑ k ∈ Finset.range P, k) := by rw [h1]
    _ = m' * ((∑ k ∈ Finset.range P, k) * 2) := by ring
    _ = m' * (P * (P - 1)) := by rw [hT]
    _ = P * (m' * (P - 1)) := by ring

/-- **Diary line 951 (page 28) and Recapitulation (3), line 1038 (page 30).** "Sum of all elements in M
series = (m−1)(P−1)/2", with the diary's division by 2.

*Faithfulness: FAITHFUL. From either method.* -/
theorem mseries_sum_eq {m P : ℕ} (hm : 0 < m) (hc : Nat.Coprime m P) :
    (MSeries m P).sum = (m - 1) * (P - 1) / 2 := by
  have h := mseries_sum_two_mul_by_freq hm hc
  omega

/-- A check that "for all m" (line 951) cannot include a multiple of `P`: for `m = 3`, `P = 3` the
M-series is `1, 2`, with sum 3, and `(m − 1)(P − 1)/2 = 2`. -/
theorem mseries_sum_multiple : (MSeries 3 3).sum = 3 ∧ (3 - 1) * (3 - 1) / 2 = 2 := by
  constructor <;> decide

/-! ## §3.5 `m − 1 = F(c₁ + c₂ + … + c_n)` (pages 29–30) -/

/-- **Diary lines 991–1012 (page 29), the computation.** "Now, mR₀ = Pc₁ + ᵐᴿ⁰R_P …(i), mR₁ = Pc₂ +
ᵐᴿ¹R_P …(ii), … mR_(n−1) = Pc_n + ᵐᴿ⁽ⁿ⁻¹⁾R_P …(n). Adding, we get m(R₀ + … + R_(n−1)) = PS +
(ᵐᴿ⁰R_P + … + ᵐᴿ⁽ⁿ⁻¹⁾R_P). … ᵐᴿᵏR_P = R_(k+1), ∴ ᵐᴿ⁽ⁿ⁻¹⁾R_P = R_n = R₀. … ⟹ PS = (m−1)(R₀ + … +
R_(n−1))." Here for any `n` with `R_n = R₀`.

*Faithfulness: FAITHFUL. The diary's steps: add the `n` divisions; the remainders on the right are
`R₁, …, R_n`, the same numbers as `R₀, …, R_(n−1)`; subtract.* -/
theorem c_sum_mul {m P n : ℕ} (hm : 0 < m) (hP : 0 < P) (h : Rn m P n = Rn m P 0) :
    P * ∑ i ∈ Finset.range n, cDigit m P (i + 1) = (m - 1) * ∑ i ∈ Finset.range n, Rn m P i := by
  -- adding the n equations  m R_(r−1) = P c_r + R_r
  have hadd : m * ∑ i ∈ Finset.range n, Rn m P i
      = P * ∑ i ∈ Finset.range n, cDigit m P (i + 1) + ∑ i ∈ Finset.range n, Rn m P (i + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => mR_eq hm hP i)
  -- the remainders on the right are R₁, …, R_n, and R_n = R₀
  rw [sum_shift (Rn m P) h] at hadd
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hexp : (m' + 1) * ∑ i ∈ Finset.range n, Rn (m' + 1) P i
      = m' * ∑ i ∈ Finset.range n, Rn (m' + 1) P i + ∑ i ∈ Finset.range n, Rn (m' + 1) P i := by
    ring
  omega

/-- The computation above for `n = ᵐN_P`, where `R_n = 1 = R₀`. -/
theorem c_sum_mul_nFn {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) :
    P * ∑ i ∈ Finset.range (nFn m P), cDigit m P (i + 1)
      = (m - 1) * ∑ i ∈ Finset.range (nFn m P), Rn m P i := by
  have m_pos : 0 < m := Nat.pos_of_ne_zero (fun h0 => hm (h0 ▸ dvd_zero P))
  apply c_sum_mul m_pos hP.pos
  show m ^ nFn m P % P = m ^ 0 % P
  rw [pow_nFn_mod hP hm, pow_zero, Nat.mod_eq_of_lt hP.one_lt]

/-- Helper. `R₀ + … + R_(n−1)` is the sum of the R-series `R₁ + … + R_n`. -/
theorem rseries_sum_eq {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) :
    (RSeries m P).sum = ∑ i ∈ Finset.range (nFn m P), Rn m P i := by
  unfold RSeries
  rw [list_sum_map_range]
  apply sum_shift (Rn m P)
  show m ^ nFn m P % P = m ^ 0 % P
  rw [pow_nFn_mod hP hm, pow_zero, Nat.mod_eq_of_lt hP.one_lt]

/-- **Diary lines 989–1015 (page 29), §3.5.** "To prove that m−1 = F(c₁ + c₂ + … + c_n) where
n = ᵐN_P. … Now, P = F(R₀ + … + R_(n−1)). Let R₀ + … + R_(n−1) = Pq. … mPq = PS + Pq ⟹ PS = Pq(m−1)
⟹ S = q(m−1) ⟹ m−1 = F(S)."

In modern words: the digits of one period of `1/P` in base `m` add up to a multiple of `m − 1`. (For
base 10 this is the familiar fact that the repeating block of `1/P`, being `(10ⁿ − 1)/P`, is a
multiple of 9 when `P ≠ 3`.)

The hypothesis `ᵐR_P ≠ 1` comes from §2.3 (3), `P = F(R₁ + … + R_n)`, which is false without it. In
the diary's setting `m < P` it excludes only `m = 1`, where every `c` is 0 and the statement reads
`0 = F(0)` (`sub_one_dvd_c_sum_of_lt`). For `m > P` it matters: `P = 3`, `m = 4` gives `S = 1`, not a
multiple of 3 (`sub_one_dvd_c_sum_fails`).

*Faithfulness: FAITHFUL. The diary's proof, with §2.3 (3) in its corrected form.* -/
theorem sub_one_dvd_c_sum {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (hm1 : m % P ≠ 1) :
    m - 1 ∣ ∑ i ∈ Finset.range (nFn m P), cDigit m P (i + 1) := by
  -- now P = F(R₀ + … + R_(n−1));  let R₀ + … + R_(n−1) = P q
  obtain ⟨q, hq⟩ : P ∣ ∑ i ∈ Finset.range (nFn m P), Rn m P i := by
    rw [← rseries_sum_eq hP hm]
    exact rseries_sum_dvd hP hm hm1
  -- P S = (m − 1) P q  ⟹  S = q (m − 1)  ⟹  m − 1 = F(S)
  have h := c_sum_mul_nFn hP hm
  rw [hq] at h
  refine ⟨q, Nat.eq_of_mul_eq_mul_left hP.pos ?_⟩
  rw [h]
  ring

/-- **Diary line 989 (page 29), §3.5 in the diary's own setting `0 < m < P`** (line 850: "from now on,
we shall consider cases of m < P only").

*Faithfulness: GAP FILLED. For `m ≥ 2` this is `sub_one_dvd_c_sum`, the diary's proof. For `m = 1` the
diary's proof does not apply (its step `P = F(R₀ + … + R_(n−1))` is false there: the sum is 1); the
case is filled directly: every digit is 0, and the statement reads `0 = F(0)`.* -/
theorem sub_one_dvd_c_sum_of_lt {P m : ℕ} (hP : P.Prime) (hm0 : 0 < m) (hmP : m < P) :
    m - 1 ∣ ∑ i ∈ Finset.range (nFn m P), cDigit m P (i + 1) := by
  have hm : ¬ P ∣ m := Nat.not_dvd_of_pos_of_lt hm0 hmP
  rcases Nat.lt_or_ge m 2 with h1 | h2
  · -- m = 1: every digit is 0
    have hm1 : m = 1 := by omega
    subst hm1
    have hzero : ∑ i ∈ Finset.range (nFn 1 P), cDigit 1 P (i + 1) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [cDigit_def, Nat.mod_one]
    rw [hzero]
  · apply sub_one_dvd_c_sum hP hm
    rw [Nat.mod_eq_of_lt hmP]
    omega

/-- A check that §3.5 does not extend to `m > P`: for `P = 3`, `m = 4` (`ᵐN_P = 1`) the sum is
`c₁ = 1`, and `m − 1 = 3` is not a factor of 1. -/
theorem sub_one_dvd_c_sum_fails :
    ¬ (4 - 1 ∣ ∑ i ∈ Finset.range (nFn 4 3), cDigit 4 3 (i + 1)) := by
  have h : nFn 4 3 = 1 := nFn_eq_of_min (by norm_num) (by norm_num) (fun k hk0 hk => by omega)
  rw [h, Finset.sum_range_one, cDigit_def]
  decide

/-- **Diary line 1017 (page 29).** "Thus, c₁ + c₂ + … + c_n = (m−1)(R₀ + … + R_(n−1))/P."

*Faithfulness: FAITHFUL. From `PS = (m − 1)(R₀ + … + R_(n−1))`.* -/
theorem c_sum_eq {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) :
    ∑ i ∈ Finset.range (nFn m P), cDigit m P (i + 1)
      = (m - 1) * (∑ i ∈ Finset.range (nFn m P), Rn m P i) / P :=
  (Nat.div_eq_of_eq_mul_right hP.pos (c_sum_mul_nFn hP hm).symm).symm

/-! ### When `n = P − 1` (page 29) -/

/-- Helper. When `ᵐN_P = P − 1`, a sum over `R₁, …, R_(P−1)` is a sum over `1, …, P − 1` (line 297 of
§2.3: the R-series then has all the numbers from 1 to `P − 1` without repetition). -/
theorem sum_over_full_rseries {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (hfull : nFn m P = P - 1)
    (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range (P - 1), f (Rn m P (i + 1)) = ∑ k ∈ Finset.Icc 1 (P - 1), f k := by
  obtain ⟨hnodup, hmem⟩ := rseries_full hP hm hfull
  have hfin : (RSeries m P).toFinset = Finset.Icc 1 (P - 1) := by
    ext r
    rw [List.mem_toFinset, hmem, Finset.mem_Icc]
  have hlist : (List.map f (RSeries m P)).sum = ∑ i ∈ Finset.range (P - 1), f (Rn m P (i + 1)) := by
    unfold RSeries
    rw [List.map_map, list_sum_map_range, hfull]
    rfl
  rw [← hfin, ← hlist]
  exact (List.sum_toFinset f hnodup).symm

/-- **Diary line 1019 (page 29).** "When n = P−1, R₀ + … + R_(n−1) = P(P−1)/2."

*Faithfulness: FAITHFUL, DETAIL ADDED. The R-series is then `1, 2, …, P − 1` in some order
(`rseries_full`), and `1 + 2 + … + (P − 1) = P(P − 1)/2`.* -/
theorem sum_R_full {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (hfull : nFn m P = P - 1) :
    2 * ∑ i ∈ Finset.range (P - 1), Rn m P i = P * (P - 1) := by
  -- R₀ + … + R_(n−1) = R₁ + … + R_n
  have hshift : ∑ i ∈ Finset.range (P - 1), Rn m P (i + 1) = ∑ i ∈ Finset.range (P - 1), Rn m P i := by
    apply sum_shift (Rn m P)
    rw [← hfull]
    show m ^ nFn m P % P = m ^ 0 % P
    rw [pow_nFn_mod hP hm, pow_zero, Nat.mod_eq_of_lt hP.one_lt]
  -- = 1 + 2 + … + (P − 1)
  have h1 : ∑ i ∈ Finset.range (P - 1), Rn m P (i + 1) = ∑ k ∈ Finset.Icc 1 (P - 1), k :=
    sum_over_full_rseries hP hm hfull (fun k => k)
  have h2 : ∑ k ∈ Finset.Icc 1 (P - 1), k = ∑ k ∈ Finset.range P, k := by
    rw [sum_Icc_eq_sum_range]
    obtain ⟨c, rfl⟩ : ∃ c, P = c + 1 := ⟨P - 1, by have := hP.pos; omega⟩
    rw [Nat.add_sub_cancel, Finset.sum_range_succ' (fun k => k) c]
    rfl
  -- = P(P − 1)/2
  have h3 := Finset.sum_range_id_mul_two P
  rw [← hshift, h1, h2]
  omega

/-- **Diary lines 1019–1021 (page 29).** "∴ ∑c_n = ∑ ᵐM_P": when `n = P − 1` the digits `c₁, …, c_(P−1)`
are the elements of the M-series in another order.

*Faithfulness: FAITHFUL, DETAIL ADDED. `c_r = M_(R_(r−1))` (line 798), and `R₀, …, R_(P−2)` are the
numbers `1, …, P − 1` in some order.* -/
theorem c_sum_eq_mseries_sum {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (hfull : nFn m P = P - 1) :
    ∑ i ∈ Finset.range (P - 1), cDigit m P (i + 1) = (MSeries m P).sum := by
  have m_pos : 0 < m := Nat.pos_of_ne_zero (fun h0 => hm (h0 ▸ dvd_zero P))
  have hR : Rn m P (P - 1) = Rn m P 0 := by
    rw [← hfull]
    show m ^ nFn m P % P = m ^ 0 % P
    rw [pow_nFn_mod hP hm, pow_zero, Nat.mod_eq_of_lt hP.one_lt]
  calc ∑ i ∈ Finset.range (P - 1), cDigit m P (i + 1)
      = ∑ i ∈ Finset.range (P - 1), M m P (Rn m P i) :=
        Finset.sum_congr rfl (fun i _ => cDigit_eq_M m_pos hP.pos i)
    _ = ∑ i ∈ Finset.range (P - 1), M m P (Rn m P (i + 1)) :=
        (sum_shift (fun i => M m P (Rn m P i)) (by rw [hR])).symm
    _ = ∑ k ∈ Finset.Icc 1 (P - 1), M m P k := sum_over_full_rseries hP hm hfull (M m P)
    _ = (MSeries m P).sum := (mseries_sum m P).symm

/-- **Diary lines 1019–1021 (page 29).** "∴ ∑c_n = ∑ ᵐM_P = (m−1)(P−1)/2, as obtained earlier": a third
derivation of the sum, valid when `ᵐN_P = P − 1`.

*Faithfulness: FAITHFUL. From `PS = (m − 1)(R₀ + … + R_(n−1))` and `R₀ + … + R_(n−1) = P(P − 1)/2`.* -/
theorem c_sum_full {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (hfull : nFn m P = P - 1) :
    2 * ∑ i ∈ Finset.range (P - 1), cDigit m P (i + 1) = (m - 1) * (P - 1) := by
  have h := c_sum_mul_nFn hP hm
  rw [hfull] at h
  have hR := sum_R_full hP hm hfull
  apply Nat.eq_of_mul_eq_mul_left hP.pos
  calc P * (2 * ∑ i ∈ Finset.range (P - 1), cDigit m P (i + 1))
      = 2 * (P * ∑ i ∈ Finset.range (P - 1), cDigit m P (i + 1)) := by ring
    _ = 2 * ((m - 1) * ∑ i ∈ Finset.range (P - 1), Rn m P i) := by rw [h]
    _ = (m - 1) * (2 * ∑ i ∈ Finset.range (P - 1), Rn m P i) := by ring
    _ = (m - 1) * (P * (P - 1)) := by rw [hR]
    _ = P * ((m - 1) * (P - 1)) := by ring

/-! ### When `n` is even (page 30) -/

/-- **Diary lines 1025–1028 (page 30).** "If n = ᵐN_P is even, R₀ + R₁ + … + R_(n−1) = (R₀ + R_(n/2)) +
(R₁ + R_(n/2+1)) + … + (R_(n/2−1) + R_(n−1)) = P + P + … n/2 times = Pn/2."

*Faithfulness: FAITHFUL. The complementary remainders of §2.4 (`complementary_half`), paired as the
diary pairs them.* -/
theorem sum_R_even {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (heven : Even (nFn m P)) :
    ∑ i ∈ Finset.range (nFn m P), Rn m P i = P * (nFn m P / 2) := by
  have hpairP : ∀ i, Rn m P i + Rn m P (i + nFn m P / 2) = P := complementary_half hP hm heven
  obtain ⟨h, hh⟩ := heven
  have hhalf : nFn m P / 2 = h := by omega
  rw [hhalf] at hpairP ⊢
  -- (R₀ + R_(n/2)) + (R₁ + R_(n/2+1)) + …
  have hsplit : ∑ i ∈ Finset.range (nFn m P), Rn m P i
      = ∑ i ∈ Finset.range h, (Rn m P i + Rn m P (i + h)) := by
    rw [hh, Finset.sum_range_add, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_comm h i]
  -- = P + P + … n/2 times
  rw [hsplit, Finset.sum_congr rfl (fun i _ => hpairP i), Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_comm]

/-- **Diary line 1030 (page 30).** "∴ c₁ + … + c_n = (m−1)n/2, if n is even."

In modern words: when the period `n` of `1/P` in base `m` is even, its digits add up to `(m − 1)n/2`
(for base 10: `9n/2`; the two halves of the block add up to `99…9`, Midy's theorem of 1836).

*Faithfulness: FAITHFUL. From `PS = (m − 1)(R₀ + … + R_(n−1))` and the line above.* -/
theorem c_sum_even {P m : ℕ} (hP : P.Prime) (hm : ¬ P ∣ m) (heven : Even (nFn m P)) :
    ∑ i ∈ Finset.range (nFn m P), cDigit m P (i + 1) = (m - 1) * (nFn m P / 2) := by
  have h := c_sum_mul_nFn hP hm
  rw [sum_R_even hP hm heven] at h
  apply Nat.eq_of_mul_eq_mul_left hP.pos
  rw [h]
  ring

/-! ## Recapitulation of Chapter 3 (page 30)

(1) is `quotient_eq_digit_sum` with `cDigit_eq_quotient`; (3) is `mseries_sum_eq`. -/

/-- **Diary line 1036 (page 30), Recapitulation (2).** "M-series (ᵐM_P) is an ordered collection of m
nos. from 0 to m−1, in total of (P−1) nos. M_n^m = ᵐⁿQ_P."

*Faithfulness: FAITHFUL. The three properties and the formula, collected. ("A collection of m nos."
is exact only for `m < P`, by `mseries_all_values`.)* -/
theorem recapitulation_2 {m : ℕ} (hm : 0 < m) (P : ℕ) :
    (MSeries m P).length = P - 1 ∧ (MSeries m P).Pairwise (· ≤ ·) ∧
      (∀ x ∈ MSeries m P, x < m) ∧ ∀ n, M m P n = m * n / P :=
  ⟨mseries_length m P, mseries_ascending m P, fun _ hx => mseries_lt hm hx, fun _ => rfl⟩

end Rediscovery.V1.Ch3
