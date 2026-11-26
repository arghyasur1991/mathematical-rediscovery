import Rediscovery.Volume1.Ch6_Sec5_NegativeIndex

/-!
# Volume 1, Chapter 6, §6.7: "two more important results" (the "law of means")

Diary: `diary/volume_1/math_research_diary.md` lines 2096–2185 (pages 64–66).

| Diary | Meaning | Lean |
|---|---|---|
| `F_n`, `n` any integer | Fibonacci number | `Fz n` |
| `(−1)ⁿ`, `n` an integer | sign | `minusOnePow n` |

"a and k being any two integers": the two results are stated and proved for all integers, as in the diary.
-/

namespace Rediscovery.V1.Ch6

/-! ## The two expansions used in both proofs (page 64) -/

/-- **Diary line 2100 (page 64): "(By (ii) of Art 6.3)".** `F_{a+k} = F_a F_{k+1} + F_{a−1} F_k`.

*Faithfulness: FAITHFUL. Equation (ii) with `n = a + k`.* -/
theorem F_add_expansion (a k : ℤ) : Fz (a + k) = Fz a * Fz (k + 1) + Fz (a - 1) * Fz k := by
  have h := expansion_ii (a + k) a
  rwa [show a + k + 1 - a = k + 1 by ring, show a + k - a = k by ring] at h

/-- **Diary page 64.** The first factor:
`F_{a−k} = F_a F_{−k+1} + F_{a−1} F_{−k} = (−1)^k F_a F_{k−1} + (−1)^{k+1} F_{a−1} F_k`.

*Faithfulness: FAITHFUL. Equation (ii) with `−k`, then `F_{−n} = (−1)^{n−1} F_n` of §6.5 for the two
negative indices.* -/
theorem F_sub_expansion (a k : ℤ) :
    Fz (a - k) = minusOnePow k * Fz a * Fz (k - 1) + minusOnePow (k + 1) * Fz (a - 1) * Fz k := by
  -- F_{a−k} = F_a F_{−k+1} + F_{a−1} F_{−k}
  have h := F_add_expansion a (-k)
  -- F_{−k} = (−1)^{k−1} F_k = (−1)^{k+1} F_k
  have h1 : Fz (-k) = minusOnePow (k + 1) * Fz k := by
    rw [Fz_neg, minusOnePow_pred, minusOnePow_succ]
  -- F_{−k+1} = F_{−(k−1)} = (−1)^{k−2} F_{k−1} = (−1)^k F_{k−1}
  have h2 : Fz (-k + 1) = minusOnePow k * Fz (k - 1) := by
    rw [show -k + 1 = -(k - 1) by ring, Fz_neg, minusOnePow_pred, minusOnePow_pred]
    ring
  rw [show a + -k = a - k by ring, h1, h2] at h
  rw [h]
  ring

/-! ## Result (1) (pages 64–65) -/

/-- **Diary lines 2097–2119 (page 64), result (1).** "a and k being any two integers,
F_{a−k} F_{a+k} = F_a² + (−1)^{a+k−1} (F_k)²." This is **Catalan's identity** (Catalan, 1879).

The diary's proof (from the scan of page 64):
- `L.H.S = [F_a F_{−k+1} + F_{a−1} F_{−k}] [F_a F_{k+1} + F_{a−1} F_k]` (by (ii) of Art 6.3)
- `= [(−1)^k F_a F_{k−1} + (−1)^{k+1} F_{a−1} F_k] [F_a F_{k+1} + F_{a−1} F_k]`
- multiplied out into four terms; the two middle terms combine by `F_{k+1} − F_{k−1} = F_k`, and then
  `F_{a−1} + F_a = F_{a+1}`, giving `(−1)^k F_a² F_{k−1} F_{k+1} + (−1)^{k+1} F_k² F_{a−1} F_{a+1}`
- "Now, F_{a−1} F_{a+1} = F_a² + (−1)^a and F_{k−1} F_{k+1} = F_k² + (−1)^k from (1) of Art. 6.5"
- `= (−1)^k F_a² (F_k² + (−1)^k) + (−1)^{k+1} F_k² (F_a² + (−1)^a) = F_a² + (−1)^{a+k+1} F_k²`.

*Faithfulness: FAITHFUL. The steps of the page, in order.* -/
theorem law_of_means_1 (a k : ℤ) :
    Fz (a - k) * Fz (a + k) = Fz a ^ 2 + minusOnePow (a + k - 1) * Fz k ^ 2 := by
  have hε : minusOnePow k * minusOnePow k = 1 := minusOnePow_mul_self k
  -- the two factors
  have hsub := F_sub_expansion a k
  have hadd := F_add_expansion a k
  rw [minusOnePow_succ] at hsub
  -- "(∵ F_{k+1} − F_{k−1} = F_k)" and "(∵ F_{a−1} + F_a = F_{a+1})"
  have hk1 : Fz (k + 1) - Fz (k - 1) = Fz k := by rw [Fz_add_one]; ring
  have ha1 : Fz (a - 1) + Fz a = Fz (a + 1) := by rw [Fz_add_one]; ring
  -- "= (−1)^k F_a² F_{k−1} F_{k+1} + (−1)^{k+1} F_k² F_{a−1} F_{a+1}"
  have step : Fz (a - k) * Fz (a + k)
      = minusOnePow k * Fz a ^ 2 * (Fz (k - 1) * Fz (k + 1))
        + -minusOnePow k * Fz k ^ 2 * (Fz (a - 1) * Fz (a + 1)) := by
    rw [hsub, hadd]
    linear_combination (-minusOnePow k * Fz a * Fz (a - 1) * Fz k) * hk1
      - (minusOnePow k * Fz k ^ 2 * Fz (a - 1)) * ha1
  -- "from (1) of Art. 6.5"
  have hca : Fz (a - 1) * Fz (a + 1) = Fz a ^ 2 + minusOnePow a := by linarith [cassini a]
  have hck : Fz (k - 1) * Fz (k + 1) = Fz k ^ 2 + minusOnePow k := by linarith [cassini k]
  -- "∴ L.H.S = (−1)^k F_a² (F_k² + (−1)^k) + (−1)^{k+1} F_k² (F_a² + (−1)^a)"
  rw [step, hck, hca]
  -- "= F_a² + (−1)^{a+k+1} F_k²"
  have hsign : minusOnePow (a + k - 1) = -(minusOnePow a * minusOnePow k) := by
    rw [minusOnePow_pred, minusOnePow_add]
  rw [hsign]
  linear_combination Fz a ^ 2 * hε

/-- **Diary lines 2125–2137 (page 65), Corr. of result (1), in the letters `a`, `k`, `k₁`.** Two products
with the same middle index `a`: with `p = a − k`, `q = a + k`, `c = a − k₁`, `d = a + k₁`,
`F_p F_q − F_c F_d = (−1)^{q+1} F_k² + (−1)^d F_{k₁}²`.

*Faithfulness: FAITHFUL. "Subtracting (ii) from (i)".* -/
theorem law_of_means_1_corr (a k k₁ : ℤ) :
    Fz (a - k) * Fz (a + k) - Fz (a - k₁) * Fz (a + k₁)
      = minusOnePow (a + k + 1) * Fz k ^ 2 + minusOnePow (a + k₁) * Fz k₁ ^ 2 := by
  -- (i) and (ii): result (1) for k and for k₁
  rw [law_of_means_1 a k, law_of_means_1 a k₁]
  have h1 : minusOnePow (a + k - 1) = minusOnePow (a + k + 1) := by
    rw [minusOnePow_pred, minusOnePow_succ]
  have h2 : minusOnePow (a + k₁ - 1) = -minusOnePow (a + k₁) := minusOnePow_pred _
  rw [h1, h2]
  ring

/-- **Diary line 2135 (page 65), equation (iii) of the Corr., in the diary's letters.**
"F_p F_q − F_c F_d = (−1)^{q+1} (F_{(q−p)/2})² + (−1)^d (F_{(d−c)/2})², if p + q = c + d = an even no."

On the page the diary writes "p − q = 2k"; it is `q − p = 2k`, and the page's own index is `(q − p)/2`.

*Faithfulness: FAITHFUL.* -/
theorem law_of_means_1_corr_iii {p q c d : ℤ} (hsum : p + q = c + d) (heven : Even (p + q)) :
    Fz p * Fz q - Fz c * Fz d
      = minusOnePow (q + 1) * Fz ((q - p) / 2) ^ 2 + minusOnePow d * Fz ((d - c) / 2) ^ 2 := by
  -- "p + q = c + d = 2a"
  obtain ⟨a, ha⟩ := heven
  have hk : (q - p) / 2 = q - a := by omega
  have hk1 : (d - c) / 2 = d - a := by omega
  have h := law_of_means_1_corr a (q - a) (d - a)
  rw [show a - (q - a) = p by omega, show a + (q - a) = q by ring,
    show a - (d - a) = c by omega, show a + (d - a) = d by ring] at h
  rw [hk, hk1]
  exact h

/-- **Diary lines 2138–2139 (page 65), special case.** "If k = 1, in (1): F_{a−1} F_{a+1} = F_a² + (−1)^a
which is same as (1) of Art 6.5."

*Faithfulness: FAITHFUL.* -/
theorem law_of_means_1_special (a : ℤ) : Fz (a - 1) * Fz (a + 1) = Fz a ^ 2 + minusOnePow a := by
  have h := law_of_means_1 a 1
  rwa [show a + 1 - 1 = a by ring, Fz_one, one_pow, mul_one] at h

/-! ## Result (2) (pages 65–66) -/

/-- **Diary lines 2141–2166 (pages 65–66), result (2).** "a and k being any two integers,
F_{a−k} F_{a+k+1} = F_a F_{a+1} + (−1)^{a+k−1} F_k F_{k+1}." A companion of Catalan's identity (it is the
case of Vajda's identity `F_{n+i} F_{n+j} − F_n F_{n+i+j} = (−1)^n F_i F_j` with `n = a − k`, `i = k`,
`j = k + 1`).

The diary's proof (from the scan of page 65):
- `L.H.S = [F_a F_{−k+1} + F_{a−1} F_{−k}] [F_{a+1} F_{k+1} + F_a F_k]`
- `= [(−1)^k F_a F_{k−1} + (−1)^{k+1} F_{a−1} F_k] [F_{a+1} F_{k+1} + F_a F_k]`
- `= (−1)^k F_a F_{a+1} F_{k−1} F_{k+1} + (−1)^{k+1} F_k F_{k+1} F_{a−1} F_{a+1}
  + (−1)^k F_a² F_k F_{k−1} + (−1)^{k+1} F_k² F_a F_{a−1}`
- "Putting F_{k−1} F_{k+1} = F_k² + (−1)^k and F_{a−1} F_{a+1} = F_a² + (−1)^a we get
  (−1)^k F_a F_{a+1} (F_k² + (−1)^k) + (−1)^{k+1} F_k F_{k+1} (F_a² + (−1)^a)
  + (−1)^k F_a² F_k F_{k−1} + (−1)^{k+1} F_k² F_a F_{a−1}".

The page ends there. What remains to be done is to see that the four terms carrying a single sign `(−1)^k`
cancel: `F_a F_k [F_k (F_{a+1} − F_{a−1}) − F_a (F_{k+1} − F_{k−1})] = F_a F_k [F_k F_a − F_a F_k] = 0`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The steps of page 65 in order; the final cancellation is supplied.* -/
theorem law_of_means_2 (a k : ℤ) :
    Fz (a - k) * Fz (a + k + 1)
      = Fz a * Fz (a + 1) + minusOnePow (a + k - 1) * Fz k * Fz (k + 1) := by
  have hε : minusOnePow k * minusOnePow k = 1 := minusOnePow_mul_self k
  -- the two factors
  have hsub := F_sub_expansion a k
  have hadd : Fz (a + k + 1) = Fz (a + 1) * Fz (k + 1) + Fz a * Fz k := by
    have h := F_add_expansion (a + 1) k
    rwa [show a + 1 + k = a + k + 1 by ring, show a + 1 - 1 = a by ring] at h
  -- multiplied out: four terms
  have step1 : Fz (a - k) * Fz (a + k + 1)
      = minusOnePow k * Fz a * Fz (a + 1) * (Fz (k - 1) * Fz (k + 1))
        + minusOnePow (k + 1) * Fz k * Fz (k + 1) * (Fz (a - 1) * Fz (a + 1))
        + minusOnePow k * Fz a ^ 2 * Fz k * Fz (k - 1)
        + minusOnePow (k + 1) * Fz k ^ 2 * Fz a * Fz (a - 1) := by
    rw [hsub, hadd]
    ring
  -- "Putting F_{k−1} F_{k+1} = F_k² + (−1)^k and F_{a−1} F_{a+1} = F_a² + (−1)^a"
  have hca : Fz (a - 1) * Fz (a + 1) = Fz a ^ 2 + minusOnePow a := by linarith [cassini a]
  have hck : Fz (k - 1) * Fz (k + 1) = Fz k ^ 2 + minusOnePow k := by linarith [cassini k]
  rw [step1, hck, hca]
  -- the end of the proof (page 66): F_{k+1} = F_k + F_{k−1}, F_{a+1} = F_a + F_{a−1}, and the terms
  -- with a single sign cancel
  have hsign : minusOnePow (a + k - 1) = -(minusOnePow a * minusOnePow k) := by
    rw [minusOnePow_pred, minusOnePow_add]
  rw [hsign, minusOnePow_succ, Fz_add_one k, Fz_add_one a]
  linear_combination (Fz a * (Fz a + Fz (a - 1))) * hε

/-- **Diary lines 2168–2178 (page 66), Corr. of result (2), in the letters `a`, `k`, `k₁`.** With
`c = a − k`, `d = a + k + 1`, `p = a − k₁`, `q = a + k₁ + 1`:
`F_p F_q − F_c F_d = (−1)^q F_{k₁} F_{k₁+1} + (−1)^{d−1} F_k F_{k+1}`.

*Faithfulness: FAITHFUL. "Subtracting".* -/
theorem law_of_means_2_corr (a k k₁ : ℤ) :
    Fz (a - k₁) * Fz (a + k₁ + 1) - Fz (a - k) * Fz (a + k + 1)
      = minusOnePow (a + k₁ + 1) * Fz k₁ * Fz (k₁ + 1) + minusOnePow (a + k) * Fz k * Fz (k + 1) := by
  rw [law_of_means_2 a k₁, law_of_means_2 a k]
  have h1 : minusOnePow (a + k₁ - 1) = minusOnePow (a + k₁ + 1) := by
    rw [minusOnePow_pred, minusOnePow_succ]
  have h2 : minusOnePow (a + k - 1) = -minusOnePow (a + k) := minusOnePow_pred _
  rw [h1, h2]
  ring

/-- **Diary line 2176 (page 66), the Corr. of result (2) in the diary's letters.**
"F_p F_q − F_c F_d = (−1)^q F_{(q−p−1)/2} F_{(q−p+1)/2} + (−1)^{d−1} F_{(d−c−1)/2} F_{(d−c+1)/2},
if p + q = c + d = an odd no."

*Faithfulness: FAITHFUL.* -/
theorem law_of_means_2_corr_odd {p q c d : ℤ} (hsum : p + q = c + d) (hodd : Odd (p + q)) :
    Fz p * Fz q - Fz c * Fz d
      = minusOnePow q * Fz ((q - p - 1) / 2) * Fz ((q - p + 1) / 2)
        + minusOnePow (d - 1) * Fz ((d - c - 1) / 2) * Fz ((d - c + 1) / 2) := by
  -- "c + d = p + q = 2a + 1"
  obtain ⟨a, ha⟩ := hodd
  have e1 : (q - p - 1) / 2 = q - a - 1 := by omega
  have e2 : (q - p + 1) / 2 = q - a - 1 + 1 := by omega
  have e3 : (d - c - 1) / 2 = d - a - 1 := by omega
  have e4 : (d - c + 1) / 2 = d - a - 1 + 1 := by omega
  have h := law_of_means_2_corr a (d - a - 1) (q - a - 1)
  rw [show a - (q - a - 1) = p by omega, show a + (q - a - 1) + 1 = q by ring,
    show a - (d - a - 1) = c by omega, show a + (d - a - 1) + 1 = d by ring,
    show a + (d - a - 1) = d - 1 by ring] at h
  rw [e1, e2, e3, e4]
  exact h

/-- **Diary lines 2180–2184 (page 66), special case.** "If k = 1, from (2), we get
F_{a−1} F_{a+2} − F_a F_{a+1} = (−1)^a which is same as (2) of Art 6.5."

*Faithfulness: FAITHFUL.* -/
theorem law_of_means_2_special (a : ℤ) :
    Fz (a - 1) * Fz (a + 2) - Fz a * Fz (a + 1) = minusOnePow a := by
  have h := law_of_means_2 a 1
  rw [show a + 1 + 1 = a + 2 by ring, show a + 1 - 1 = a by ring, show (1 : ℤ) + 1 = 2 by ring,
    Fz_one, Fz_two] at h
  rw [h]
  ring

end Rediscovery.V1.Ch6
