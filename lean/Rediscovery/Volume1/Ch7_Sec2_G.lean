import Rediscovery.Volume1.Ch7_Sec3_Results

/-!
# Volume 1, Chapter 7, §7.2: the value and significance of `G`

Diary: `diary/volume_1/math_research_diary.md` lines 2674–2786 (pages 84–87).

This file imports `Ch7_Sec3_Results` although §7.3 comes later in the diary: the proof of the conversion
formula (ii) uses `F_{−n} = (−1)^{n−1} F_n / bⁿ` with the note "(proof later)", and that proof is special
case (b) of §7.3 (`GFz_neg`), which does not use `G`.

| Diary | Meaning | Lean |
|---|---|---|
| `F_n` | the general series, whole-number index / any integer index | `GF a b n` / `GFz a b n` |
| `G` | `(a + √(a² + 4b))/2`; in the proofs, any root of `x² = a x + b` | `G a b`; `g` with `hG : g ^ 2 = a * g + b` |
| `Gⁿ`, `n` any integer | integer power | `g ^ n` with `n : ℤ` |
| `k`, `d` | `k = a² + 4b`, `d = √k` | `a ^ 2 + 4 * b`; `d` with `hd : d ^ 2 = a ^ 2 + 4 * b` |
| the bracket of (iii) | `²ᵐC₁ a^{2m−2} + ²ᵐC₃ a^{2m−4} k + … + ²ᵐC_{2m−1} k^{m−1}` | `sumIII a k m` |
| the bracket of (iv) | `²ᵐ⁺¹C₁ a^{2m} + ²ᵐ⁺¹C₃ a^{2m−2} k + … + k^m` | `sumIV a k m` |

**Where the numbers live.** The proofs of properties (1) and (2) use only that `G² = aG + b` and `b ≠ 0`. So
they are stated for any root `g` of `x² = a x + b` in any field, and then read off for the real number
`G a b` when `a² + 4b ≥ 0`. This also covers the case the diary's footnote mentions ("G is imaginary if
a² < −4b"): take the field of complex numbers.
-/

open Filter Topology

namespace Rediscovery.V1.Ch7

/-! ## `G` as the limit of `F_{n+1}/F_n` (page 84) -/

/-- **Diary lines 2679–2687 (page 84).** "Evidently, as n → ∞, F_{n+1}/F_n → F_n/F_{n−1} = x (say). Now,
F_{n+1} = a F_n + b F_{n−1} ∴ (a F_n + b F_{n−1})/F_n → F_n/F_{n−1}, as n → ∞. or, a + b/x → x … ∴ The limit
is x where a + b/x = x or x² − ax − b = 0."

If the ratio of consecutive terms has a limit `x`, then `x ≠ 0`, `a + b/x = x` and `x² − ax − b = 0`. The
terms must be non-zero from some point on for the ratio to mean anything (with `a = 0` every other term is
`0`).

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's argument: pass to the limit in
`F_{n+2}/F_{n+1} = a + b/(F_{n+1}/F_n)`. The details added: the terms are non-zero, and `x ≠ 0` (else the
limit equation, multiplied through, would give `b = 0`).* -/
theorem limit_is_root {a b x : ℝ} (hb : b ≠ 0) (hF : ∀ᶠ n in atTop, GF a b n ≠ 0)
    (h : Tendsto (fun n : ℕ => GF a b (n + 1) / GF a b n) atTop (𝓝 x)) :
    x ≠ 0 ∧ a + b / x = x ∧ x ^ 2 - a * x - b = 0 := by
  -- F_{n+2}/F_{n+1} → x as well
  have h' : Tendsto (fun n : ℕ => GF a b (n + 1 + 1) / GF a b (n + 1)) atTop (𝓝 x) :=
    h.comp (tendsto_add_atTop_nat 1)
  -- (F_{n+2}/F_{n+1}) · (F_{n+1}/F_n) = a (F_{n+1}/F_n) + b, from F_{n+2} = a F_{n+1} + b F_n
  have hF1 : ∀ᶠ n in atTop, GF a b (n + 1) ≠ 0 := (tendsto_add_atTop_nat 1).eventually hF
  have hrec : ∀ᶠ n : ℕ in atTop,
      GF a b (n + 1 + 1) / GF a b (n + 1) * (GF a b (n + 1) / GF a b n)
        = a * (GF a b (n + 1) / GF a b n) + b := by
    filter_upwards [hF, hF1] with n h0 h1
    rw [GF_add_two]
    field_simp
  -- pass to the limit: x · x = a x + b
  have hlim : x * x = a * x + b :=
    tendsto_nhds_unique_of_eventuallyEq (h'.mul h) ((h.const_mul a).add_const b) hrec
  have hx : x ≠ 0 := by
    rintro rfl
    apply hb
    linarith
  refine ⟨hx, ?_, by linarith⟩
  field_simp
  linarith

/-- **Diary line 2689 (page 84):** "x² − ax − b = 0 ⇒ x = (a + √(a² + 4b))/2". The equation has two roots,
`G` and `a − G = (a − √(a² + 4b))/2`; the diary takes the first without comment.

*Faithfulness: FAITHFUL, DETAIL ADDED. The quadratic formula, with both roots kept.* -/
theorem root_eq_G_or {a b x : ℝ} (hk : 0 ≤ a ^ 2 + 4 * b) (hx : x ^ 2 - a * x - b = 0) :
    x = G a b ∨ x = a - G a b := by
  have hG := G_sq hk
  have hprod : (x - G a b) * (x - (a - G a b)) = 0 := by linear_combination hx - hG
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- **The diary's footnote, line 2706 (page 84):** "G is imaginary if a² < −4b": when `a² + 4b < 0` the
equation `x² − ax − b = 0` has no real root (so the ratio `F_{n+1}/F_n` has no limit, by `limit_is_root`).

*Faithfulness: FAITHFUL. The discriminant is negative.* -/
theorem no_real_root {a b : ℝ} (hk : a ^ 2 + 4 * b < 0) (x : ℝ) : x ^ 2 - a * x - b ≠ 0 := by
  intro hx
  nlinarith [sq_nonneg (2 * x - a)]

/-- When `a² + 4b < 0` the ratio `F_{n+1}/F_n` has no limit (for real `a`, `b ≠ 0` and non-zero terms):
a limit would be a real root of `x² − ax − b = 0`. So in this case the diary's `G` is not a limit at all;
the diary's footnote calls it "imaginary". -/
theorem no_limit_of_neg {a b : ℝ} (hb : b ≠ 0) (hk : a ^ 2 + 4 * b < 0)
    (hF : ∀ᶠ n in atTop, GF a b n ≠ 0) :
    ¬ ∃ x : ℝ, Tendsto (fun n : ℕ => GF a b (n + 1) / GF a b n) atTop (𝓝 x) := by
  rintro ⟨x, hx⟩
  exact no_real_root hk x (limit_is_root hb hF hx).2.2

/-! ## Properties of `G`: (1) the power rule (pages 84–85) -/

section Field

variable {K : Type*} [Field K] {a b g : K}

/-- A root of `x² = ax + b` is not zero when `b ≠ 0`. The diary divides by `G` without saying this. -/
theorem root_ne_zero (hb : b ≠ 0) (hG : g ^ 2 = a * g + b) : g ≠ 0 := by
  rintro rfl
  apply hb
  linear_combination -hG

/-- **Diary line 2725 (page 85).** "Now G² = aG + b ⇒ G − a = b/G ⇒ 1/G = (G − a)/b."

*Faithfulness: FAITHFUL, DETAIL ADDED. The detail added is `G ≠ 0` (`root_ne_zero`).* -/
theorem inv_root (hb : b ≠ 0) (hG : g ^ 2 = a * g + b) : g⁻¹ = (g - a) / b := by
  have hg := root_ne_zero hb hG
  field_simp
  linear_combination -hG

/-- **Diary line 2704 (page 84).** "P(1): G = (F_1/b) G + F_0 = G (∵ F_1 = b, F_0 = 0). Hence P(1) is
true."

*Faithfulness: FAITHFUL.* -/
theorem power_rule_one (hb : b ≠ 0) : g ^ (1 : ℤ) = GFz a b 1 / b * g + GFz a b (1 - 1) := by
  rw [zpow_one, GFz_one, show (1 : ℤ) - 1 = 0 by ring, GFz_zero, div_self hb]
  ring

/-- **Diary lines 2716–2721 (page 85), the 1st part.** "G^{m+1} = (F_m/b) G² + F_{m−1} G (from (i))
= (F_m/b)(aG + b) + F_{m−1} G (∵ G² − aG − b = 0) = G (a F_m + b F_{m−1})/b + b F_m/b
= (F_{m+1}/b) G + F_m (∵ F_{m+1} = a F_m + b F_{m−1}). ∴ P(m+1) is true."

*Faithfulness: FAITHFUL. The diary's four lines.* -/
theorem power_rule_succ (hb : b ≠ 0) (hG : g ^ 2 = a * g + b) (m : ℤ)
    (h : g ^ m = GFz a b m / b * g + GFz a b (m - 1)) :
    g ^ (m + 1) = GFz a b (m + 1) / b * g + GFz a b (m + 1 - 1) := by
  have hg := root_ne_zero hb hG
  have hm : GFz a b (m + 1) = a * GFz a b m + b * GFz a b (m - 1) := GFz_add_one a hb m
  rw [show m + 1 - 1 = m by ring]
  calc g ^ (m + 1)
      = GFz a b m / b * g ^ 2 + GFz a b (m - 1) * g := by rw [zpow_add_one₀ hg, h]; ring
    _ = GFz a b m / b * (a * g + b) + GFz a b (m - 1) * g := by rw [hG]
    _ = g * ((a * GFz a b m + b * GFz a b (m - 1)) / b) + b * GFz a b m / b := by field_simp; ring
    _ = GFz a b (m + 1) / b * g + GFz a b m := by rw [← hm]; field_simp

/-- **Diary lines 2725–2731 (page 85), the 2nd part.** "G^{m−1} = F_m/b + F_{m−1}/G. Now G² = aG + b ⇒ G − a =
b/G ⇒ 1/G = (G − a)/b. ∴ R.H.S = F_m/b + F_{m−1}(G − a)/b = (F_{m−1}/b) G + (F_m − a F_{m−1})/b = (F_{m−1}/b)
G + F_{m−2}. ∴ P(m−1) is true."

*Faithfulness: FAITHFUL. The diary's four lines.* -/
theorem power_rule_pred (hb : b ≠ 0) (hG : g ^ 2 = a * g + b) (m : ℤ)
    (h : g ^ m = GFz a b m / b * g + GFz a b (m - 1)) :
    g ^ (m - 1) = GFz a b (m - 1) / b * g + GFz a b (m - 1 - 1) := by
  have hg := root_ne_zero hb hG
  have hinv := inv_root hb hG
  -- F_{m−2} = (F_m − a F_{m−1})/b
  have hm : GFz a b (m - 2) = (GFz a b m - a * GFz a b (m - 1)) / b := by
    have := GFz_backward a hb (m - 2)
    rwa [show m - 2 + 2 = m by ring, show m - 2 + 1 = m - 1 by ring] at this
  rw [show m - 1 - 1 = m - 2 by ring]
  calc g ^ (m - 1)
      = GFz a b m / b + GFz a b (m - 1) * g⁻¹ := by
        rw [zpow_sub_one₀ hg, h]; field_simp
    _ = GFz a b m / b + GFz a b (m - 1) * ((g - a) / b) := by rw [hinv]
    _ = GFz a b (m - 1) / b * g + (GFz a b m - a * GFz a b (m - 1)) / b := by ring
    _ = GFz a b (m - 1) / b * g + GFz a b (m - 2) := by rw [← hm]

/-- **Diary lines 2698–2732 (pages 84–85), property (1), "the Power rule".** "Gⁿ = (F_n/b) G + F_{n−1},
n ∈ Z … (i)"; "Since P(1) is true, hence by the principle of mathematical Induction, P(n) is true for all
n ∈ Z." For `a = b = 1` it is the known `φⁿ = F_n φ + F_{n−1}`.

Stated for any root `g` of `x² = a x + b` in any field, because that is all the proof uses.

*Faithfulness: FAITHFUL. The diary's induction in both directions from `n = 1`
(`power_rule_one`, `power_rule_succ`, `power_rule_pred`).* -/
theorem power_rule (hb : b ≠ 0) (hG : g ^ 2 = a * g + b) (n : ℤ) :
    g ^ n = GFz a b n / b * g + GFz a b (n - 1) := by
  refine Int.inductionOn' n 1 (power_rule_one hb) ?_ ?_
  · intro m _ hm
    exact power_rule_succ hb hG m hm
  · intro m _ hm
    exact power_rule_pred hb hG m hm

/-! ## Properties of `G`: (2) the conversion formula (pages 85–87) -/

/-- **Diary lines 2734–2757 (pages 85–86), property (2), "the conversion formula of F_n in terms of G, a and
b".** "F_n = b/(2G − a) [Gⁿ + (−1)^{n−1} (G/b)^{−n}] … (ii)".

The diary's proof: "R.H.S = b/(2G − a) [Gⁿ + (−1)^{n−1} G^{−n} bⁿ]
= b/(2G − a) [F_n G/b + F_{n−1} + (−1)^{n−1} (F_{−n} G/b + F_{−n−1}) bⁿ] (from property (1)).
Now F_{−n} = (−1)^{n−1} F_n / bⁿ (proof later).
∴ R.H.S = b/(2G − a) [F_n G/b + F_{n−1} + (F_n G/b^{n+1} − F_{n+1}/b^{n+1}) bⁿ]
= b/(2G − a) [(F_n G + b F_{n−1} + F_n G − F_{n+1})/b] = 1/(2G − a) (2 F_n G − (F_{n+1} − b F_{n−1}))
= 1/(2G − a) (2 F_n G − a F_n) = F_n (2G − a)/(2G − a) = F_n = L.H.S."

The formula divides by `2G − a`, so it needs `2G ≠ a` (that is, `a² + 4b ≠ 0`); the diary does not say so.

*Faithfulness: FAITHFUL, DETAIL ADDED. Each `have` is a line of page 86; the detail added is the condition
`2G − a ≠ 0`.* -/
theorem conversion_formula (hb : b ≠ 0) (hG : g ^ 2 = a * g + b) (h2 : 2 * g - a ≠ 0) (n : ℤ) :
    GFz a b n = b / (2 * g - a) * (g ^ n + (-1) ^ (n - 1) * (g / b) ^ (-n)) := by
  have hbn : b ^ n ≠ 0 := zpow_ne_zero _ hb
  -- (G/b)^{−n} = G^{−n} bⁿ
  have e1 : (g / b) ^ (-n) = g ^ (-n) * b ^ n := by
    rw [div_zpow, zpow_neg b n, div_eq_mul_inv, inv_inv]
  -- property (1) at n and at −n
  have p1 : g ^ n = GFz a b n / b * g + GFz a b (n - 1) := power_rule hb hG n
  have p2 : g ^ (-n) = GFz a b (-n) / b * g + GFz a b (-n - 1) := power_rule hb hG (-n)
  -- F_{−n} = (−1)^{n−1} F_n / bⁿ   ("proof later": §7.3, special case (b))
  have f1 : GFz a b (-n) = (-1) ^ (n - 1) * GFz a b n / b ^ n := GFz_neg a hb n
  -- the same with n + 1: F_{−n−1} = (−1)ⁿ F_{n+1} / b^{n+1}
  have f2 : GFz a b (-n - 1) = (-1) ^ n * GFz a b (n + 1) / (b ^ n * b) := by
    have := GFz_neg a hb (n + 1)
    rwa [show -(n + 1) = -n - 1 by ring, show n + 1 - 1 = n by ring, zpow_add_one₀ hb] at this
  -- signs: (−1)^{n−1} (−1)^{n−1} = 1 and (−1)ⁿ = −(−1)^{n−1}
  have s1 : (-1 : K) ^ (n - 1) * (-1) ^ (n - 1) = 1 := by rw [← mul_zpow]; norm_num
  have s2 : (-1 : K) ^ n = -(-1) ^ (n - 1) := by
    rw [show n = n - 1 + 1 by ring, zpow_add_one₀ (by norm_num : (-1 : K) ≠ 0)]
    simp
  -- (−1)^{n−1} (F_{−n} G/b + F_{−n−1}) bⁿ = F_n G/b − F_{n+1}/b
  have hmid : (-1 : K) ^ (n - 1) * (g ^ (-n) * b ^ n) = GFz a b n * g / b - GFz a b (n + 1) / b := by
    rw [p2, f1, f2, s2]
    field_simp
    linear_combination (GFz a b n * g - GFz a b (n + 1)) * s1
  -- F_{n+1} − b F_{n−1} = a F_n
  have hrule : GFz a b (n + 1) = a * GFz a b n + b * GFz a b (n - 1) := GFz_add_one a hb n
  -- R.H.S = 1/(2G − a) (2 F_n G − a F_n) = F_n
  rw [e1, hmid, p1, hrule]
  field_simp
  ring

/-- **Diary lines 2759–2761 (page 86).** "Now, we know 1/G = (G − a)/b ∴ The eqⁿ (ii) can be written as
F_n = b/(2G − a) (Gⁿ − (−b/G)ⁿ)".

*Faithfulness: FAITHFUL.* -/
theorem conversion_formula' (hb : b ≠ 0) (hG : g ^ 2 = a * g + b) (h2 : 2 * g - a ≠ 0) (n : ℤ) :
    GFz a b n = b / (2 * g - a) * (g ^ n - (-b / g) ^ n) := by
  have h := conversion_formula hb hG h2 n
  -- (−1)^{n−1} (G/b)^{−n} = −(−b/G)ⁿ
  have e : (-1 : K) ^ (n - 1) * (g / b) ^ (-n) = -(-b / g) ^ n := by
    rw [zpow_neg, ← inv_zpow, inv_div, show (-b / g : K) = -1 * (b / g) by ring, mul_zpow,
      show n = n - 1 + 1 by ring, zpow_add_one₀ (by norm_num : (-1 : K) ≠ 0),
      show n - 1 + 1 - 1 = n - 1 by ring]
    ring
  rw [h, e]
  ring

/-- **Diary lines 2762 and 2768 (pages 86–87).** "= b/(2G − a) (Gⁿ − (−(G − a))ⁿ)
= b/(2G − a) (Gⁿ − (a − G)ⁿ)". In modern terms: Binet's formula for the Lucas sequence, with the two roots
`G` and `a − G` of `x² = a x + b`.

*Faithfulness: FAITHFUL. `b/G = G − a`.* -/
theorem conversion_formula'' (hb : b ≠ 0) (hG : g ^ 2 = a * g + b) (h2 : 2 * g - a ≠ 0) (n : ℤ) :
    GFz a b n = b / (2 * g - a) * (g ^ n - (a - g) ^ n) := by
  have hg := root_ne_zero hb hG
  have e : (-b / g : K) = a - g := by
    field_simp
    linear_combination hG
  rw [conversion_formula' hb hG h2 n, e]

/-- **Diary lines 2770–2773 (page 87).** "Now G = (a + √(a² + 4b))/2 ∴ a − G = (a − √(a² + 4b))/2 and
2G − a = √(a² + 4b). Taking k = a² + 4b, and d = √k, we get F_n = (b/d) [((a + d)/2)ⁿ − ((a − d)/2)ⁿ]".
In modern terms: Binet's formula for the Lucas sequence `U_n(a, −b)` (times `b`).

Stated for any field in which `2 ≠ 0` and any `d ≠ 0` with `d² = a² + 4b`: the real square root when
`a² + 4b > 0` (`binet_real`), a complex one when `a² + 4b < 0`.

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary's substitution in the conversion formula; the detail added
is `d ≠ 0`.* -/
theorem binet {d : K} (hb : b ≠ 0) (h2 : (2 : K) ≠ 0) (hd : d ^ 2 = a ^ 2 + 4 * b) (hd0 : d ≠ 0)
    (n : ℤ) : GFz a b n = b / d * (((a + d) / 2) ^ n - ((a - d) / 2) ^ n) := by
  -- G = (a + d)/2 is a root of x² = a x + b
  have hG : ((a + d) / 2) ^ 2 = a * ((a + d) / 2) + b := by
    field_simp
    linear_combination hd
  -- 2G − a = d and a − G = (a − d)/2
  have e1 : 2 * ((a + d) / 2) - a = d := by field_simp; ring
  have e2 : a - (a + d) / 2 = (a - d) / 2 := by field_simp; ring
  have h := conversion_formula'' hb hG (by rw [e1]; exact hd0) n
  rw [e1, e2] at h
  exact h

end Field

/-! ## The same for the real number `G` -/

/-- Property (1), the power rule, for the diary's `G = (a + √(a² + 4b))/2` (when `a² + 4b ≥ 0`). -/
theorem power_rule_G {a b : ℝ} (hb : b ≠ 0) (hk : 0 ≤ a ^ 2 + 4 * b) (n : ℤ) :
    G a b ^ n = GFz a b n / b * G a b + GFz a b (n - 1) :=
  power_rule hb (G_sq hk) n

/-- Property (2), the conversion formula, for the diary's `G` (when `a² + 4b > 0`, so that `2G − a ≠ 0`). -/
theorem conversion_formula_G {a b : ℝ} (hb : b ≠ 0) (hk : 0 < a ^ 2 + 4 * b) (n : ℤ) :
    GFz a b n = b / (2 * G a b - a) * (G a b ^ n + (-1) ^ (n - 1) * (G a b / b) ^ (-n)) := by
  refine conversion_formula hb (G_sq hk.le) ?_ n
  rw [two_mul_G_sub]
  exact (Real.sqrt_pos.mpr hk).ne'

/-- The formula of line 2773 for real `a`, `b` with `a² + 4b > 0` and `d = √(a² + 4b)`. -/
theorem binet_real {a b : ℝ} (hb : b ≠ 0) (hk : 0 < a ^ 2 + 4 * b) (n : ℤ) :
    GFz a b n = b / Real.sqrt (a ^ 2 + 4 * b)
      * (((a + Real.sqrt (a ^ 2 + 4 * b)) / 2) ^ n - ((a - Real.sqrt (a ^ 2 + 4 * b)) / 2) ^ n) :=
  binet hb two_ne_zero (Real.sq_sqrt hk.le) (Real.sqrt_pos.mpr hk).ne' n

/-! ## Is `G` the limit? (page 84) -/

/-- **Diary lines 2675–2691 (page 84), corrected.** "'G' is defined as the limit of the ratio of F_{n+1}
and F_n when n → ∞ … By definition of G, G = (a + √(a² + 4b))/2."

The ratio does tend to `G` when `a > 0` and `a² + 4b > 0` (and `b ≠ 0`); also when `a² + 4b = 0` and
`a ≠ 0` (`tendsto_ratio_G_of_k_zero`). The diary proves neither that the
limit exists nor that it is the root with the `+` sign; it says "Evidently". Both come from the diary's own
formula `F_n = b/(2G − a) (Gⁿ − (a − G)ⁿ)`: under these conditions `|a − G| < G`, so the second power dies
out.

For `a < 0` the claim is false (`limit_ne_G_example`); for `a² + 4b < 0` there is no limit at all
(`no_limit_of_neg`).

*Faithfulness: CORRECTED. The conditions `a > 0`, `a² + 4b > 0` are added; the proof is not the diary's
(which has none) but uses the diary's conversion formula.* -/
theorem tendsto_ratio_G {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) (hk : 0 < a ^ 2 + 4 * b) :
    Tendsto (fun n : ℕ => GF a b (n + 1) / GF a b n) atTop (𝓝 (G a b)) := by
  set d := Real.sqrt (a ^ 2 + 4 * b) with hd
  have hd0 : 0 < d := Real.sqrt_pos.mpr hk
  have hGd : G a b = (a + d) / 2 := rfl
  have hGpos : 0 < G a b := by rw [hGd]; positivity
  -- q = (a − G)/G has |q| < 1
  set q := (a - G a b) / G a b with hq
  have hq1 : |q| < 1 := by
    rw [hq, abs_div, abs_of_pos hGpos, div_lt_one hGpos, abs_lt, hGd]
    constructor <;> linarith
  -- F_n = (b/d) (Gⁿ − (a − G)ⁿ) = (b/d) Gⁿ (1 − qⁿ)
  have hF : ∀ n : ℕ, GF a b n = b / d * (G a b ^ n * (1 - q ^ n)) := by
    intro n
    have h := conversion_formula'' hb (G_sq hk.le)
      (by rw [two_mul_G_sub]; exact hd0.ne') (n : ℤ)
    rw [GFz_natCast, zpow_natCast, zpow_natCast, two_mul_G_sub, ← hd] at h
    have hGn : G a b ^ n ≠ 0 := pow_ne_zero n hGpos.ne'
    have e : G a b ^ n * (1 - (a - G a b) ^ n / G a b ^ n) = G a b ^ n - (a - G a b) ^ n := by
      field_simp
    rw [h, hq, div_pow, e]
  -- so F_{n+1}/F_n = G (1 − q^{n+1})/(1 − qⁿ)
  have hratio : ∀ n : ℕ, GF a b (n + 1) / GF a b n = G a b * ((1 - q ^ (n + 1)) / (1 - q ^ n)) := by
    intro n
    have hbd : b / d ≠ 0 := div_ne_zero hb hd0.ne'
    have hGn : G a b ^ n ≠ 0 := pow_ne_zero n hGpos.ne'
    rw [hF (n + 1), hF n, mul_div_mul_left _ _ hbd, pow_succ,
      show G a b ^ n * G a b * (1 - q ^ (n + 1)) = G a b ^ n * (G a b * (1 - q ^ (n + 1))) by ring,
      mul_div_mul_left _ _ hGn, mul_div_assoc]
  -- qⁿ → 0
  have hqn : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq1
  have hqn1 : Tendsto (fun n : ℕ => q ^ (n + 1)) atTop (𝓝 0) := hqn.comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun n : ℕ => G a b * ((1 - q ^ (n + 1)) / (1 - q ^ n))) atTop
      (𝓝 (G a b * ((1 - 0) / (1 - 0)))) :=
    ((tendsto_const_nhds.sub hqn1).div (tendsto_const_nhds.sub hqn) (by norm_num)).const_mul _
  rw [show G a b * ((1 - 0) / (1 - 0)) = G a b by norm_num] at hlim
  exact hlim.congr (fun n => (hratio n).symm)

/-- **The limit when `a² + 4b = 0`** (and `a ≠ 0`): here `F_{n+1} = (n+1) b (a/2)ⁿ`, the ratio is
`((n+1)/n)(a/2)`, and it tends to `a/2 = G`, whatever the sign of `a`. Not in the diary; it completes
`tendsto_ratio_G`. -/
theorem tendsto_ratio_G_of_k_zero {a b : ℝ} (ha : a ≠ 0) (hk : a ^ 2 + 4 * b = 0) :
    Tendsto (fun n : ℕ => GF a b (n + 1) / GF a b n) atTop (𝓝 (G a b)) := by
  have hG : G a b = a / 2 := by unfold G; rw [hk]; simp
  have hb : b ≠ 0 := by
    rintro rfl
    apply ha
    simpa using hk
  -- F_{n+1} = (n+1) b (a/2)ⁿ
  have hF : ∀ n : ℕ, GF a b (n + 1) = (n + 1) * b * (a / 2) ^ n := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simp; ring
    | more n h0 h1 =>
      rw [GF_add_two, h1, h0]
      push_cast
      linear_combination (b * (a / 2) ^ n * (n + 1) / 4) * hk
  -- F_{n+2}/F_{n+1} = (1 + 1/(n+1)) (a/2)
  have hratio : ∀ n : ℕ, GF a b (n + 1 + 1) / GF a b (n + 1) = (1 + 1 / ((n : ℝ) + 1)) * (a / 2) := by
    intro n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have han : (a / 2) ^ n ≠ 0 := pow_ne_zero n (div_ne_zero ha two_ne_zero)
    rw [hF (n + 1), hF n]
    push_cast
    field_simp
    ring
  have hlim : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) * (a / 2)) atTop (𝓝 ((1 + 0) * (a / 2))) :=
    (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).mul_const _
  rw [add_zero, one_mul] at hlim
  rw [hG]
  exact (tendsto_add_atTop_iff_nat 1).mp (hlim.congr (fun n => (hratio n).symm))

/-- With `a = −1`, `b = 1` the series is `0, 1, −1, 2, −3, 5, −8, …`: the Fibonacci numbers with
alternating signs. -/
theorem GF_neg_one_one (n : ℕ) : GF (-1 : ℝ) 1 n = (-1) ^ (n + 1) * (Nat.fib n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h0 h1 =>
    rw [GF_add_two, h0, h1, Nat.fib_add_two]
    push_cast
    ring

/-- **A counterexample to the diary's value of the limit (lines 2689–2691, page 84).** With `a = −1`,
`b = 1` (so `a² + 4b = 5 > 0`) the ratio `F_{n+1}/F_n` has a limit, and the limit is not
`G = (a + √(a² + 4b))/2 = (−1 + √5)/2` but the other root, `(−1 − √5)/2`, which is minus the golden ratio.
The limit is the root of larger absolute value, and that is `G` only when `a ≥ 0`. -/
theorem limit_ne_G_example :
    Tendsto (fun n : ℕ => GF (-1 : ℝ) 1 (n + 1) / GF (-1 : ℝ) 1 n) atTop (𝓝 (-Ch6.GR))
      ∧ -Ch6.GR ≠ G (-1) 1 := by
  constructor
  · have h := tendsto_fib_succ_div_fib_atTop.neg
    rw [← Ch6.GR_eq_goldenRatio] at h
    refine h.congr (fun n => ?_)
    rw [GF_neg_one_one, GF_neg_one_one]
    have hne : ((-1 : ℝ) ^ (n + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [show ((-1 : ℝ) ^ (n + 1 + 1)) = (-1) ^ (n + 1) * (-1) by ring, mul_assoc,
      mul_div_mul_left _ _ hne]
    ring
  · have hpos : 0 < Ch6.GR := by rw [Ch6.GR_eq_goldenRatio]; exact Real.goldenRatio_pos
    have h5 : (1 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hG : G (-1) 1 = (-1 + Real.sqrt 5) / 2 := by
      unfold G
      norm_num
    rw [hG]
    linarith

/-! ## Equations (iii) and (iv): `F_n` in terms of `a`, `b` and `n` (page 87) -/

section Sums

variable {R : Type*} [CommRing R]

/-- **Diary line 2779 (page 87), the bracket of equation (iii):**
"²ᵐC₁ a^{2m−2} + ²ᵐC₃ a^{2m−4}·k + … + ²ᵐC₁ k^{m−1}" (the last coefficient is `²ᵐC_{2m−1} = ²ᵐC₁`).
The term with `k^j` is `²ᵐC_{2j+1} a^{2m−2−2j} k^j`, for `j = 0, …, m − 1`. -/
def sumIII (a k : R) (m : ℕ) : R :=
  ∑ j ∈ Finset.range m, ((2 * m).choose (2 * j + 1) : R) * a ^ (2 * m - 2 - 2 * j) * k ^ j

/-- **Diary line 2783 (page 87), the bracket of equation (iv):** "²ᵐ⁺¹C₁ a^{2m} + ²ᵐ⁺¹C₃ a^{2m−2}·k + … +
k^m". The term with `k^j` is `²ᵐ⁺¹C_{2j+1} a^{2m−2j} k^j`, for `j = 0, …, m`.
-/
def sumIV (a k : R) (m : ℕ) : R :=
  ∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose (2 * j + 1) : R) * a ^ (2 * m - 2 * j) * k ^ j

/-- The terms of `(a + d)ⁿ` with an even power of `d`, written in `k = d²`:
`ⁿC₀ aⁿ + ⁿC₂ a^{n−2} k + ⁿC₄ a^{n−4} k² + …`. Not named in the diary: these are the terms that cancel in
`(a + d)ⁿ − (a − d)ⁿ`. -/
def evenSum (a k : R) (n : ℕ) : R :=
  ∑ j ∈ Finset.range (n / 2 + 1), (n.choose (2 * j) : R) * a ^ (n - 2 * j) * k ^ j

theorem map_sumIII {S : Type*} [CommRing S] (f : R →+* S) (a k : R) (m : ℕ) :
    f (sumIII a k m) = sumIII (f a) (f k) m := by
  simp [sumIII, map_sum]

theorem map_sumIV {S : Type*} [CommRing S] (f : R →+* S) (a k : R) (m : ℕ) :
    f (sumIV a k m) = sumIV (f a) (f k) m := by
  simp [sumIV, map_sum]

theorem map_evenSum {S : Type*} [CommRing S] (f : R →+* S) (a k : R) (n : ℕ) :
    f (evenSum a k n) = evenSum (f a) (f k) n := by
  simp [evenSum, map_sum]

/-- A sum over `0, 1, …, 2N − 1` is the sum of its even-numbered terms plus the sum of its odd-numbered
terms. -/
theorem sum_range_two_mul (g : ℕ → R) (N : ℕ) :
    ∑ i ∈ Finset.range (2 * N), g i
      = ∑ j ∈ Finset.range N, g (2 * j) + ∑ j ∈ Finset.range N, g (2 * j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- **Diary line 2775 (page 87): "Simplifying separately for … 2m+1 (odd)".** The binomial expansion of
`(a + d)^{2m+1}`, with the even and the odd powers of `d` collected: the odd powers give `d` times the
bracket of (iv), in `k = d²`. -/
theorem add_pow_odd_split (a d : R) (m : ℕ) :
    (d + a) ^ (2 * m + 1) = evenSum a (d ^ 2) (2 * m + 1) + d * sumIV a (d ^ 2) m := by
  rw [add_pow, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, sum_range_two_mul, evenSum, sumIV,
    Finset.mul_sum, show (2 * m + 1) / 2 + 1 = m + 1 by omega]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_mul]
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ, pow_mul, show 2 * m + 1 - (2 * j + 1) = 2 * m - 2 * j by omega]
    ring

/-- **Diary line 2775 (page 87): "Simplifying separately for n = 2m (even) …".** The binomial expansion of
`(a + d)^{2m}`: the odd powers of `d` give `d · a` times the bracket of (iii), in `k = d²`. -/
theorem add_pow_even_split (a d : R) (m : ℕ) :
    (d + a) ^ (2 * m) = evenSum a (d ^ 2) (2 * m) + d * (a * sumIII a (d ^ 2) m) := by
  rw [add_pow, Finset.sum_range_succ, sum_range_two_mul, evenSum, sumIII,
    Finset.mul_sum, Finset.mul_sum, show (2 * m) / 2 + 1 = m + 1 by omega, Finset.sum_range_succ]
  have he : ∀ j ∈ Finset.range m, d ^ (2 * j) * a ^ (2 * m - 2 * j) * ((2 * m).choose (2 * j) : R)
      = ((2 * m).choose (2 * j) : R) * a ^ (2 * m - 2 * j) * (d ^ 2) ^ j := by
    intro j _
    rw [pow_mul]; ring
  have ho : ∀ j ∈ Finset.range m,
      d ^ (2 * j + 1) * a ^ (2 * m - (2 * j + 1)) * ((2 * m).choose (2 * j + 1) : R)
      = d * (a * (((2 * m).choose (2 * j + 1) : R) * a ^ (2 * m - 2 - 2 * j) * (d ^ 2) ^ j)) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [pow_succ, pow_mul, show 2 * m - (2 * j + 1) = (2 * m - 2 - 2 * j) + 1 by omega, pow_succ]
    ring
  rw [Finset.sum_congr rfl he, Finset.sum_congr rfl ho, pow_mul]
  ring

end Sums

section Field

variable {K : Type*} [Field K] {a b d : K}

/-- **Diary lines 2775–2785 (page 87), equation (iv).** "Simplifying separately for n = 2m (even) and 2m+1
(odd) and then substituting [k for d²], we will finally get these two eqⁿs. … F_{2m+1} = b (²ᵐ⁺¹C₁ a^{2m} +
²ᵐ⁺¹C₃ a^{2m−2}·k + … + k^m) / 2^{2m} … (iv)", where `k = a² + 4b`.

The diary's route: in `F_n = (b/d) [((a + d)/2)ⁿ − ((a − d)/2)ⁿ]` expand both powers; the even powers of `d`
cancel and the odd ones double; divide by `d`. It needs `d ≠ 0` (`a² + 4b ≠ 0`).

*Faithfulness: FAITHFUL, DETAIL ADDED. The diary gives the result of the simplification and not the steps;
the steps are the binomial theorem (`add_pow_odd_split`) for `d` and for `−d`.* -/
theorem eq_iv (hb : b ≠ 0) (h2 : (2 : K) ≠ 0) (hd : d ^ 2 = a ^ 2 + 4 * b) (hd0 : d ≠ 0) (m : ℕ) :
    GF a b (2 * m + 1) = b * sumIV a (a ^ 2 + 4 * b) m / 2 ^ (2 * m) := by
  have hB := binet hb h2 hd hd0 ((2 * m + 1 : ℕ) : ℤ)
  rw [GFz_natCast, zpow_natCast, zpow_natCast] at hB
  -- (a + d)^{2m+1} and (a − d)^{2m+1}
  have hp := add_pow_odd_split a d m
  have hn := add_pow_odd_split a (-d) m
  rw [neg_sq] at hn
  rw [hd] at hp hn
  rw [hB, div_pow, div_pow, show a + d = d + a by ring, show a - d = -d + a by ring, hp, hn]
  field_simp
  ring

/-- **Diary lines 2775–2781 (page 87), equation (iii).**
"F_{2m} = ab (²ᵐC₁ a^{2m−2} + ²ᵐC₃ a^{2m−4}·k + … + ²ᵐC₁ k^{m−1}) / 2^{2m−1} … (iii)", where `k = a² + 4b`.
(For `m = 0` both sides are `0`.)

*Faithfulness: FAITHFUL, DETAIL ADDED, as for `eq_iv`.* -/
theorem eq_iii (hb : b ≠ 0) (h2 : (2 : K) ≠ 0) (hd : d ^ 2 = a ^ 2 + 4 * b) (hd0 : d ≠ 0) (m : ℕ) :
    GF a b (2 * m) = a * b * sumIII a (a ^ 2 + 4 * b) m / 2 ^ (2 * m - 1) := by
  cases m with
  | zero => simp [sumIII]
  | succ m =>
    have hB := binet hb h2 hd hd0 ((2 * (m + 1) : ℕ) : ℤ)
    rw [GFz_natCast, zpow_natCast, zpow_natCast] at hB
    have hp := add_pow_even_split a d (m + 1)
    have hn := add_pow_even_split a (-d) (m + 1)
    rw [neg_sq] at hn
    rw [hd] at hp hn
    rw [hB, div_pow, div_pow, show a + d = d + a by ring, show a - d = -d + a by ring, hp, hn,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
      pow_succ (2 : K) (2 * m + 1)]
    field_simp
    ring

end Field

/-- Equations (iii) and (iv) for real `a`, `b` with `a² + 4b > 0`, as the diary has them. -/
theorem eq_iii_real {a b : ℝ} (hb : b ≠ 0) (hk : 0 < a ^ 2 + 4 * b) (m : ℕ) :
    GF a b (2 * m) = a * b * sumIII a (a ^ 2 + 4 * b) m / 2 ^ (2 * m - 1) :=
  eq_iii hb two_ne_zero (Real.sq_sqrt hk.le) (Real.sqrt_pos.mpr hk).ne' m

theorem eq_iv_real {a b : ℝ} (hb : b ≠ 0) (hk : 0 < a ^ 2 + 4 * b) (m : ℕ) :
    GF a b (2 * m + 1) = b * sumIV a (a ^ 2 + 4 * b) m / 2 ^ (2 * m) :=
  eq_iv hb two_ne_zero (Real.sq_sqrt hk.le) (Real.sqrt_pos.mpr hk).ne' m

/-! ## Equations (iii) and (iv) without `d`: for every `a`, `b`, in any commutative ring

The diary's derivation of (iii) and (iv) divides by `d = √(a² + 4b)`, so it gives them only when
`a² + 4b ≠ 0` (and, for real `d`, only when `a² + 4b > 0`). But the diary then uses them, in §7.4, with
`a² + 4b = 0` (special case (2)), with `a = 0` and any `b` (special case (1)), and for whole numbers and
remainders ("relation with prime nos."). The equations are true in all these cases, because `d` has
disappeared from them: they are identities between polynomials in `a` and `b`. This part proves that,
without any division: `2^{2m} · (F_{2m+1}/b)` and `2^{2m+1} · (F_{2m+2}/b)` are the two brackets, in any
commutative ring.

The method is the diary's computation with a formal square root: in the ring `R[ω]` with `ω² = a² + 4b`
(the library's `QuadraticAlgebra R (a² + 4b) 0`), the powers of `a + ω` are computed twice, once by the rule
of the series (`quad_pow`) and once by the binomial theorem (`add_pow_odd_split`, `add_pow_even_split`),
and the coefficients of `ω` are compared.
-/

section Ring

variable {R : Type*} [CommRing R]

/-- In `R[ω]`, `ω² = a² + 4b`: `(a + ω)^{n+1} = 2ⁿ (2U_{n+2} − a U_{n+1}) + 2ⁿ U_{n+1} ω`, where
`U_n = F_n / b` (`GU`). By induction on `n`, from the rule of the series. -/
theorem quad_pow (a b : R) (n : ℕ) :
    ((⟨a, 1⟩ : QuadraticAlgebra R (a ^ 2 + 4 * b) 0) ^ (n + 1)).im = 2 ^ n * GU a b (n + 1)
      ∧ ((⟨a, 1⟩ : QuadraticAlgebra R (a ^ 2 + 4 * b) 0) ^ (n + 1)).re
          = 2 ^ n * (2 * GU a b (n + 2) - a * GU a b (n + 1)) := by
  induction n with
  | zero => simp [GU_add_two]; ring
  | succ n ih =>
    obtain ⟨hi, hr⟩ := ih
    rw [pow_succ _ (n + 1), QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul, hi, hr]
    simp only [GU_add_two]
    constructor <;> ring

/-- The coefficient of `ω` in `e + ω s` is `s`. -/
theorem quad_split (k s e : R) :
    ((algebraMap R (QuadraticAlgebra R k 0) e)
      + (⟨0, 1⟩ : QuadraticAlgebra R k 0) * algebraMap R _ s).im = s := by
  simp

/-- `ω² = k`. -/
theorem omega_sq (k : R) : (⟨0, 1⟩ : QuadraticAlgebra R k 0) ^ 2 = algebraMap R _ k := by
  ext <;> simp [pow_two]

/-- `a + ω`, written as a sum. -/
theorem quad_eq (a k : R) :
    (⟨a, 1⟩ : QuadraticAlgebra R k 0) = (⟨0, 1⟩ : QuadraticAlgebra R k 0) + algebraMap R _ a := by
  ext <;> simp

/-- **Equation (iv) for every `a`, `b`** (diary lines 2783 and 2951), with no division:
`2^{2m} · (F_{2m+1}/b) = ²ᵐ⁺¹C₁ a^{2m} + ²ᵐ⁺¹C₃ a^{2m−2} k + … + k^m`, `k = a² + 4b`.

*Faithfulness: GAP FILLED. The diary's derivation covers only `a² + 4b ≠ 0`, yet the diary uses the
equation when `a² + 4b = 0` and for whole numbers. Filled here by computing with a formal `√k`; not from the
library and not the diary's argument, though it is the same binomial expansion.* -/
theorem eq_iv_ring (a b : R) (m : ℕ) :
    2 ^ (2 * m) * GU a b (2 * m + 1) = sumIV a (a ^ 2 + 4 * b) m := by
  have h1 := (quad_pow a b (2 * m)).1
  rw [quad_eq, add_pow_odd_split, omega_sq, ← map_sumIV, ← map_evenSum, quad_split] at h1
  exact h1.symm

/-- **Equation (iii) for every `a`, `b`** (diary lines 2779 and 2948), with no division:
`2^{2m+1} · (F_{2m+2}/b) = a (²ᵐ⁺²C₁ a^{2m} + ²ᵐ⁺²C₃ a^{2m−2} k + … + ²ᵐ⁺²C₁ k^m)`, `k = a² + 4b`.

*Faithfulness: GAP FILLED, as for `eq_iv_ring`.* -/
theorem eq_iii_ring (a b : R) (m : ℕ) :
    2 ^ (2 * m + 1) * GU a b (2 * m + 2) = a * sumIII a (a ^ 2 + 4 * b) (m + 1) := by
  have h1 := (quad_pow a b (2 * m + 1)).1
  rw [quad_eq, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, add_pow_even_split, omega_sq, ← map_sumIII,
    ← map_evenSum, ← map_mul, quad_split] at h1
  exact h1.symm

/-- Equation (iv) for every `a`, `b`, in terms of `F`: `2^{2m} F_{2m+1} = b (bracket of (iv))`. -/
theorem two_pow_mul_GF_odd (a b : R) (m : ℕ) :
    2 ^ (2 * m) * GF a b (2 * m + 1) = b * sumIV a (a ^ 2 + 4 * b) m := by
  rw [GF_eq_mul_GU]
  linear_combination b * eq_iv_ring a b m

/-- Equation (iii) for every `a`, `b`, in terms of `F`: `2^{2m+1} F_{2m+2} = ab (bracket of (iii))`. -/
theorem two_pow_mul_GF_even (a b : R) (m : ℕ) :
    2 ^ (2 * m + 1) * GF a b (2 * m + 2) = a * b * sumIII a (a ^ 2 + 4 * b) (m + 1) := by
  rw [GF_eq_mul_GU]
  linear_combination b * eq_iii_ring a b m

end Ring

/-- Equation (iv) for all real `a`, `b`, in the diary's form (no condition on `a² + 4b` or on `b`). -/
theorem eq_iv_all (a b : ℝ) (m : ℕ) :
    GF a b (2 * m + 1) = b * sumIV a (a ^ 2 + 4 * b) m / 2 ^ (2 * m) := by
  rw [← two_pow_mul_GF_odd]
  field_simp

/-- Equation (iii) for all real `a`, `b`, in the diary's form (no condition on `a² + 4b` or on `b`). -/
theorem eq_iii_all (a b : ℝ) (m : ℕ) :
    GF a b (2 * m) = a * b * sumIII a (a ^ 2 + 4 * b) m / 2 ^ (2 * m - 1) := by
  cases m with
  | zero => simp [sumIII]
  | succ m =>
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 2 by ring,
      ← two_pow_mul_GF_even]
    field_simp

end Rediscovery.V1.Ch7
