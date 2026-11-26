import Mathlib

/-!
# Volume 3, lines 3135–3160: "Series": a recurrence in which each term depends on all the terms before it

Notebook: `diary/volume_3/advanced_mathematics.md` lines 3135–3160. Scans `diary3/page70.jpg` and `page71.jpg`
(left-hand page, Monday 14 June; read: the special case).

`a₁, …, a_k` are arbitrary; for `m > k`, `a_m = Σ_{i=1}^{k} a_i + Σ_{i=k+1}^{m−1} f(i)·a_i`. The notebook finds
`a_n = [∏_{i=k+1}^{n−1} (f(i) + 1)]·Σ_{i=1}^{k} a_i`.

With that lower limit the result of line 3152 is false (already `a_{k+1}` would be `Σ a_i + f(k) a_k`). What
is the notebook's own: in three intermediate lines the arguments of `f` are one too large ("= f(n)a_{n−1} +
…", "= (f(n)+1) Σ …", "a_n = (f(n)+1)(f(n−1)+1) Σ_{i=1}^{n−3} …", for `f(n−1)` and `f(n−2)`); the closed form
at the end has the right range.

| Notebook | Lean |
|---|---|
| `Σ_{i=1}^{k} a_i` | `∑ i ∈ Icc 1 k, a i` |
| `Σ_{i=k+1}^{m−1} f(i) a_i` | `∑ i ∈ Ico (k + 1) m, f i * a i` |
| `∏_{i=k+1}^{n−1} (f(i) + 1)` | `∏ i ∈ Ico (k + 1) n, (f i + 1)` |
| `⌊n` | `n !` |
-/

namespace Rediscovery.V3.Series2803

open Finset Nat

variable {R : Type*} [CommRing R]

/-- **Notebook lines 3142–3144.**
"`a_n = f(n−1) a_{n−1} + Σ_{i=1}^{n−2} f(i) a_i = (f(n−1) + 1) Σ_{i=1}^{n−2} f(i) a_i` (∵
`a_{n−1} = Σ_{i=1}^{n−2} f(i) a_i`)": each term beyond the `(k+1)`-th is `f + 1` times the one before.

The notebook first replaces `a_i` by `a_i/f(i)` for `i ≤ k`, so that all the terms have the same form, and
undoes the replacement at the end (lines 3138–3140, 3151). That needs `f(i) ≠ 0` for `i ≤ k`. Here the first
`k` terms are kept as they are, so no division is made.

*Faithfulness: FAITHFUL, DETAIL ADDED (the notebook's step; the change of variable is avoided).* -/
theorem step (k : ℕ) (f a : ℕ → R)
    (h : ∀ m, k < m → a m = ∑ i ∈ Icc 1 k, a i + ∑ i ∈ Ico (k + 1) m, f i * a i) {n : ℕ} (hn : k < n) :
    a (n + 1) = (f n + 1) * a n := by
  rw [h (n + 1) (by omega), Finset.sum_Ico_succ_top (by omega), ← add_assoc, ← h n hn]
  ring

/-- **Notebook lines 3135–3152.** "Continuing as above we find `a_n = [∏_{i=k+1}^{n−1} (f(i) + 1)]·(f(1)a₁ + … +
f(k)a_k)`. Now `f(i) a_i` can be replaced by original `a_i` for `1 ≤ i ≤ k` ∴ `a_n = [∏_{i=k+1}^{n−1} (f(i) + 1)]
Σ_{i=1}^{k} a_i`."

*Faithfulness: FAITHFUL, DETAIL ADDED ("continuing as above" is an induction on `n`).* -/
theorem closed_form (k : ℕ) (f a : ℕ → R)
    (h : ∀ m, k < m → a m = ∑ i ∈ Icc 1 k, a i + ∑ i ∈ Ico (k + 1) m, f i * a i) :
    ∀ n, k < n → a n = (∏ i ∈ Ico (k + 1) n, (f i + 1)) * ∑ i ∈ Icc 1 k, a i := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [h (k + 1) (by omega)]
    simp
  | succ n hn ih =>
    rw [step k f a h hn, ih, Finset.prod_Ico_succ_top (by omega)]
    ring

/-- `∏_{i=2}^{j+1} (i − 1) = ⌊j`. -/
theorem prod_eq_factorial (j : ℕ) : ∏ i ∈ Ico 2 (j + 2), (((i : ℤ) - 2) + 1) = (j ! : ℤ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show j + 1 + 2 = (j + 2) + 1 from rfl, Finset.prod_Ico_succ_top (by omega), ih,
      Nat.factorial_succ]
    push_cast
    ring

/-- **Notebook line 3160**. "If `k = 1`, `a₁ = 1` and `f(x) = x − k − 1 = x − 2`, then `a_n = ⌊(n−2)`": with
these choices the series is `1, 1, 1, 2, 6, 24, …`, the factorials.

*Faithfulness: FAITHFUL (the general formula with the values put in).* -/
theorem special_case (a : ℕ → ℤ) (h1 : a 1 = 1)
    (h : ∀ m, 1 < m → a m = ∑ i ∈ Icc 1 1, a i + ∑ i ∈ Ico (1 + 1) m, ((i : ℤ) - 2) * a i) :
    ∀ n, 2 ≤ n → a n = ((n - 2)! : ℤ) := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  rw [closed_form 1 (fun i => (i : ℤ) - 2) a h (j + 2) (by omega), prod_eq_factorial]
  simp [h1]

end Rediscovery.V3.Series2803
