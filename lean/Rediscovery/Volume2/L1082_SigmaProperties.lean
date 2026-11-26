import Mathlib

/-!
# Volume 2, lines 1369–1396: "Properties of Σ operation"

Notebook: `diary/volume_2/raw_research_notebook.md` lines 1369–1396 (scan `diary2/page38.jpg`, left-hand page).

Seven rules for finite sums.

- rule 3 on the page has the upper limit `m` on the combined sum;
- rule 4 on the page is `Σ_{r=c}^{n} a_r ⇌ Σ_{r=d}^{n+d−c} a_{r+c−d}`;
- rule 7 on the page is `Σ_{r=0}^{n} a_r = Σ_{r=0}^{n} a_{n−r}`.

| Notebook | Meaning | Lean |
|---|---|---|
| `Σ_{r=c}^{n} a_r` | sum of `a_r` for `r = c, c+1, …, n` | `∑ r ∈ Finset.Icc c n, a r` (`c`, `n` integers) |
| `b = I(r)` | "`b` is independent of `r`" | `b` is a constant, not a function of `r` |
| `⇌` | the two sides are equal, read in either direction | `=` |
| `d/dx` | derivative | `deriv` |

The terms `a_r`, `b_r` are real numbers here; the index runs over the integers so that rule 4 can shift it
either way.
-/

namespace Rediscovery.V2.Sigma

open Finset

/-- **Notebook line 1373, rule 1.** "Σ_{r=c}^{m} (a_r ± b_r) ⇌ Σ a_r ± Σ b_r", with the upper sign.

*Faithfulness: STATEMENT ONLY. The notebook lists the rule without proof; it is the library's
`Finset.sum_add_distrib`.* -/
theorem rule_1_add (a b : ℤ → ℝ) (c m : ℤ) :
    ∑ r ∈ Icc c m, (a r + b r) = ∑ r ∈ Icc c m, a r + ∑ r ∈ Icc c m, b r :=
  sum_add_distrib

/-- **Notebook line 1373, rule 1,** with the lower sign.

*Faithfulness: STATEMENT ONLY.* -/
theorem rule_1_sub (a b : ℤ → ℝ) (c m : ℤ) :
    ∑ r ∈ Icc c m, (a r - b r) = ∑ r ∈ Icc c m, a r - ∑ r ∈ Icc c m, b r :=
  sum_sub_distrib a b

/-- **Notebook line 1374, rule 2.** "Σ_{r=c}^{m} b a_r ⇌ b Σ_{r=c}^{m} a_r, where b = I(r)": a factor that does
not depend on `r` comes out of the sum.

*Faithfulness: STATEMENT ONLY. Listed without proof; the library's `Finset.mul_sum`.* -/
theorem rule_2 (a : ℤ → ℝ) (b : ℝ) (c m : ℤ) :
    ∑ r ∈ Icc c m, b * a r = b * ∑ r ∈ Icc c m, a r :=
  (mul_sum _ _ _).symm

/-- A sum from `c` to `n` splits at `m`: `Σ_{c}^{n} = Σ_{c}^{m} + Σ_{m+1}^{n}`, when `c ≤ m + 1` and `m ≤ n`.
The step behind rule 3. -/
theorem sum_split (a : ℤ → ℝ) {c m n : ℤ} (hcm : c ≤ m + 1) (hmn : m ≤ n) :
    ∑ r ∈ Icc c n, a r = ∑ r ∈ Icc c m, a r + ∑ r ∈ Icc (m + 1) n, a r := by
  have hunion : Icc c n = Icc c m ∪ Icc (m + 1) n := by
    ext r
    simp only [mem_union, mem_Icc]
    omega
  have hdisj : Disjoint (Icc c m) (Icc (m + 1) n) := by
    rw [disjoint_left]
    intro r h1 h2
    simp only [mem_Icc] at h1 h2
    omega
  rw [hunion, sum_union hdisj]

/-- **Notebook lines 1375–1376, rule 3 (as on the page).**
"Σ_{r=c}^{n} a_r ± Σ_{r=c}^{m} b_r ⇌ Σ_{r=c}^{m} (a_r ± b_r) + Σ_{r=m+1}^{n} a_r (where n > m)", upper sign.

The notebook's condition is `n > m`; `m ≤ n` is enough. A second condition, `c ≤ m + 1`, is taken for granted
in the notebook (the sum `Σ_{r=c}^{m}` is written as starting at `c`); without it the rule fails
(`c = 5`, `m = 1`, `n = 6`: the right side would include `a_2, a_3, a_4`).

*Faithfulness: STATEMENT ONLY. Listed without proof. Proved by splitting the first sum at `m` and using
rule 1.* -/
theorem rule_3_add (a b : ℤ → ℝ) {c m n : ℤ} (hcm : c ≤ m + 1) (hmn : m ≤ n) :
    ∑ r ∈ Icc c n, a r + ∑ r ∈ Icc c m, b r
      = ∑ r ∈ Icc c m, (a r + b r) + ∑ r ∈ Icc (m + 1) n, a r := by
  rw [sum_split a hcm hmn, rule_1_add]
  ring

/-- **Notebook lines 1375–1376, rule 3,** lower sign.

*Faithfulness: STATEMENT ONLY.* -/
theorem rule_3_sub (a b : ℤ → ℝ) {c m n : ℤ} (hcm : c ≤ m + 1) (hmn : m ≤ n) :
    ∑ r ∈ Icc c n, a r - ∑ r ∈ Icc c m, b r
      = ∑ r ∈ Icc c m, (a r - b r) + ∑ r ∈ Icc (m + 1) n, a r := by
  rw [sum_split a hcm hmn, rule_1_sub]
  ring

/-- **Notebook lines 1377–1384, rule 4 (as on the page), "the rule of changing the range".**
"Σ_{r=c}^{n} a_r ⇌ Σ_{r=d}^{n+d−c} a_{r+c−d}. Proof: L.H.S = a_c + a_{c+1} + … + a_n. For R.H.S, first term
= a_{d+c−d} = a_c, 2nd term = a_{c+1}, last term = a_{n+d−c+c−d} = a_n. ∴ R.H.S = a_c + a_{c+1} + … + a_n =
L.H.S."

*Faithfulness: FAITHFUL, DETAIL ADDED. The notebook matches the first, second and last terms; here every term
is matched, by the shift `r ↦ r + (d − c)`.* -/
theorem rule_4 (a : ℤ → ℝ) (c n d : ℤ) :
    ∑ r ∈ Icc c n, a r = ∑ r ∈ Icc d (n + d - c), a (r + c - d) := by
  have hmap : Icc d (n + d - c) = (Icc c n).map (addRightEmbedding (d - c)) := by
    rw [map_add_right_Icc]
    congr 1 <;> ring
  rw [hmap, sum_map]
  refine sum_congr rfl fun r _ => ?_
  -- the term of the right side at `r + (d − c)` is `a_{r + (d−c) + c − d} = a_r`
  simp only [addRightEmbedding_apply]
  congr 1
  ring

/-- **Notebook line 1386, rule 5, first form.**
"(Σ_{r=c}^{m} a_r)(Σ_{k=d}^{n} b_k) ⇌ Σ_{r=c}^{m} (a_r Σ_{k=d}^{n} b_k), where k = I(r), r = I(n) and
k = I(m)". Proof (lines 1390–1392): "Since r = I(k, n), hence Σ_{k=d}^{n} b_k = I(r). ∴ Acc. to prop. (2),
R.H.S = Σ_{r=c}^{m} (a_r Σ_{k=d}^{n} b_k) = (Σ_{k=d}^{n} b_k)(Σ_{r=c}^{m} a_r) = L.H.S."

*Faithfulness: FAITHFUL. The inner sum does not depend on `r`, so rule 2 takes it out.* -/
theorem rule_5 (a b : ℤ → ℝ) (c m d n : ℤ) :
    (∑ r ∈ Icc c m, a r) * (∑ k ∈ Icc d n, b k) = ∑ r ∈ Icc c m, a r * ∑ k ∈ Icc d n, b k := by
  -- "Σ b_k = I(r)": call it B
  set B := ∑ k ∈ Icc d n, b k
  -- "Acc. to prop. (2)": Σ_r (B · a_r) = B · Σ_r a_r
  have h2 := rule_2 a B c m
  calc (∑ r ∈ Icc c m, a r) * B = B * ∑ r ∈ Icc c m, a r := mul_comm _ _
    _ = ∑ r ∈ Icc c m, B * a r := h2.symm
    _ = ∑ r ∈ Icc c m, a r * B := sum_congr rfl fun r _ => mul_comm _ _

/-- **Notebook lines 1387 and 1394, rule 5, second form.**
"⇌ Σ_{k=d}^{n} (b_k Σ_{r=c}^{m} a_r)… Similarly, other one is also proved."

*Faithfulness: FAITHFUL. The same argument with the two sums exchanged, as the notebook says.* -/
theorem rule_5' (a b : ℤ → ℝ) (c m d n : ℤ) :
    (∑ r ∈ Icc c m, a r) * (∑ k ∈ Icc d n, b k) = ∑ k ∈ Icc d n, b k * ∑ r ∈ Icc c m, a r := by
  rw [mul_comm]
  exact rule_5 b a d n c m

/-- **Notebook line 1395, rule 6.** "d/dx (Σ_{r=c}^{n} a_r) = Σ_{r=c}^{n} (d/dx (a_r))", each `a_r` now being
a function of `x`.

The notebook does not say so, but each `a_r` must be differentiable at the point (for a finite sum nothing
else is needed).

*Faithfulness: STATEMENT ONLY. Listed without proof; the library's `deriv_fun_sum`.* -/
theorem rule_6 (a : ℤ → ℝ → ℝ) (c n : ℤ) (x : ℝ)
    (h : ∀ r ∈ Icc c n, DifferentiableAt ℝ (a r) x) :
    deriv (fun y => ∑ r ∈ Icc c n, a r y) x = ∑ r ∈ Icc c n, deriv (a r) x :=
  deriv_fun_sum h

/-- **Notebook line 1396, rule 7 (as on the page).** "Σ_{r=0}^{n} a_r = Σ_{r=0}^{n} a_{n−r}": a sum can be
read backwards.

*Faithfulness: STATEMENT ONLY. Listed without proof; the library's `Finset.sum_range_reflect`.* -/
theorem rule_7 (a : ℕ → ℝ) (n : ℕ) :
    ∑ r ∈ range (n + 1), a r = ∑ r ∈ range (n + 1), a (n - r) := by
  have h := sum_range_reflect a (n + 1)
  simpa using h.symm

end Rediscovery.V2.Sigma
