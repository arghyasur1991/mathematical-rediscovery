import Rediscovery.Volume1.Ch6_Sec8_PrimeRemainders

/-!
# Volume 1, Chapter 6, §6.11: general condition for a Fibonacci element; the Recapitulation

Diary: `diary/volume_1/math_research_diary.md` lines 2566–2642 (pages 80–82).

| Diary | Meaning | Lean |
|---|---|---|
| `F_n` | Fibonacci number | `F n` (whole-number index), `Fz n` (integer index) |
| "a is a term of General Fibonacci series" | `a = F_n` for some `n` | `∃ n, a = F n` |
| "5a² ± 4 (either + or −) is a perfect square", `= k²` with `k ∈ W` | | `∃ k : ℕ, k ^ 2 = 5 * a ^ 2 + 4 ∨ k ^ 2 + 4 = 5 * a ^ 2` |
| `(−1)^k` | sign | `minusOnePow k`; in the converse, a number `s` with `s = 1 ∨ s = −1` |
| `W` | the whole numbers | `ℕ` |

The section proves: a whole number `a` is a Fibonacci number **if and only if** `5a² + 4` or `5a² − 4` is a
perfect square. Both directions are in the diary ("This is a necessary and sufficient condition"). The
"only if" direction is complete. The "if" direction is a descent whose last step ("it must end up at 1") is
asserted, not proved; it is filled here.

The result is known: it is usually credited to I. Gessel (problem H-187, *The Fibonacci Quarterly*, 1972).
(Attribution from general knowledge, not checked.)
-/

namespace Rediscovery.V1.Ch6

/-! ## The condition is necessary (page 80) -/

/-- **Diary lines 2568–2572 (page 80), equation (i).** "We know, F_{k−1} F_{k+1} − F_k² = (−1)^k. Let
F_{k−1} = a, F_k = b ∴ F_{k+1} = a + b ∴ a(a + b) − b² = (−1)^k."

*Faithfulness: FAITHFUL. Formula (1) of §6.5 with `F_{k+1} = F_k + F_{k−1}`.* -/
theorem test_i (k : ℤ) : Fz (k - 1) * (Fz (k - 1) + Fz k) - Fz k ^ 2 = minusOnePow k := by
  have h := cassini k
  rw [Fz_add_one k] at h
  linear_combination h

/-- **Diary line 2574 (page 80), equation (ii).** "or a = (−b ± √(5b² + 4(−1)^k))/2": the quadratic
`a² + ab − b² − (−1)^k = 0` solved for `a`. Written without the square root: `(2a + b)² = 5b² + 4(−1)^k`.

On the page the line is "or a = (−b + √(5b² + (−1)^k))/2": the factor 4 is missing under the root, here, in
(iii) and in the next line, and the sign is "+". The diary's conclusion one line later ("5a² ± 4 … is a
perfect square") has the 4.

*Faithfulness: CORRECTED (a dropped factor 4). The statement proved is the right one:
completing the square in (i), which is what the quadratic formula does.* -/
theorem test_ii (k : ℤ) : (2 * Fz (k - 1) + Fz k) ^ 2 = 5 * Fz k ^ 2 + 4 * minusOnePow k := by
  linear_combination 4 * test_i k

/-- **Diary line 2575 (page 80), equation (iii).** "and b = (a ± √(5a² − 4(−1)^k))/2": the same quadratic
solved for `b`. Written without the square root: `(2b − a)² = 5a² − 4(−1)^k`. On the page: "and b = (a +
√(5a² − (−1)^k))/2", without the 4 (see `test_ii`).

*Faithfulness: CORRECTED (the same dropped factor 4).* -/
theorem test_iii (k : ℤ) :
    (2 * Fz k - Fz (k - 1)) ^ 2 = 5 * Fz (k - 1) ^ 2 - 4 * minusOnePow k := by
  linear_combination (-4 : ℤ) * test_i k

/-- **Diary line 2577 (page 80).** "Now, a, b ∈ W ∴ 5b² + 4(−1)^k and 5a² − 4(−1)^k are perfect
squares, say k₁² and k₂² respectively." For every integer index: `5F_k² + 4(−1)^k` is the square of
`2F_{k−1} + F_k` (in modern terms, of the Lucas number `L_k`). On the page this line too has `(−1)^k` without
the 4; the conclusion that follows it, "5a² ± 4 (either + or −) is a perfect square", is as proved here.

*Faithfulness: FAITHFUL for the conclusion; the intermediate line carries the slip noted at `test_ii`.* -/
theorem isSquare_five_mul_sq (k : ℤ) : IsSquare (5 * Fz k ^ 2 + 4 * minusOnePow k) :=
  ⟨2 * Fz (k - 1) + Fz k, by rw [← test_ii k]; ring⟩

/-- **Diary line 2581 (page 80), the condition is necessary.** "Thus if a is a term of General Fibonacci
series, 5a² ± 4 (either + or −) is a perfect square." Here for `a = F_n`: `5F_n² + 4` is a perfect square
when `n` is even, `5F_n² − 4` when `n` is odd.

*Faithfulness: FAITHFUL.* -/
theorem fib_test_necessary (n : ℕ) :
    ∃ k : ℕ, k ^ 2 = 5 * F n ^ 2 + 4 ∨ k ^ 2 + 4 = 5 * F n ^ 2 := by
  have h := test_ii (n : ℤ)
  rw [Fz_natCast] at h
  refine ⟨(2 * Fz ((n : ℤ) - 1) + (F n : ℤ)).natAbs, ?_⟩
  have habs : (((2 * Fz ((n : ℤ) - 1) + (F n : ℤ)).natAbs : ℕ) : ℤ) ^ 2
      = (2 * Fz ((n : ℤ) - 1) + (F n : ℤ)) ^ 2 := Int.natAbs_sq _
  rw [h] at habs
  rcases minusOnePow_eq_or (n : ℤ) with he | he
  · left
    rw [he] at habs
    exact_mod_cast habs
  · right
    rw [he] at habs
    have h' : (((2 * Fz ((n : ℤ) - 1) + (F n : ℤ)).natAbs : ℕ) : ℤ) ^ 2 + 4 = 5 * (F n : ℤ) ^ 2 := by
      rw [habs]
      ring
    exact_mod_cast h'

/-! ## The converse (pages 80–81) -/

/-- **Diary lines 2585–2589 (page 80).** "Now let 5a² ± 4 = k² (say), k ∈ W. If b = (k − a)/2, from (ii)
and (iii), a = (b ± √(5b² ∓ 4))/2 ∴ 5b² ∓ 4 = k₁², k₁ ∈ W." With `k = a + 2b` and the sign `s`:
`5b² − 4s = (2a − b)²`. So the right-hand neighbour `b` satisfies the condition with the opposite sign.

*Faithfulness: FAITHFUL.* -/
theorem test_right_neighbour {a b k s : ℤ} (hk : k ^ 2 = 5 * a ^ 2 + 4 * s) (hb : k = a + 2 * b) :
    (2 * a - b) ^ 2 = 5 * b ^ 2 - 4 * s := by
  subst hb
  linear_combination -hk

/-- **Diary lines 2595–2598 (page 81).** "Similarly, if c = (k + a)/2, from (ii) and (iii),
a = (−c + √(5c² ∓ 4))/2 ∴ 5c² ∓ 4 = k₂², k₂ ∈ W." With `2c = k + a`: `5c² − 4s = (2a + c)²`. So the
left-hand neighbour `c` satisfies the condition with the opposite sign too.

*Faithfulness: FAITHFUL.* -/
theorem test_left_neighbour {a c k s : ℤ} (hk : k ^ 2 = 5 * a ^ 2 + 4 * s) (hc : 2 * c = k + a) :
    (2 * a + c) ^ 2 = 5 * c ^ 2 - 4 * s := by
  have hk' : k = 2 * c - a := by linarith
  subst hk'
  linear_combination -hk

/-- **Diary line 2600 (page 81).** "Again, a + b = a + (k − a)/2 = (k + a)/2 = c": the three numbers
`c, a, b` are consecutive terms of a series of the Fibonacci kind.

*Faithfulness: FAITHFUL.* -/
theorem test_neighbours_add {a b c k : ℤ} (hb : k = a + 2 * b) (hc : 2 * c = k + a) : a + b = c := by
  linarith

/-- With `k = a + 2b`, the pair `(a, b)` satisfies equation (i) of this section with the sign `−s`:
`a² − ab − b² = −s`. (Equation (i) for `F_{k−1} = b`, `F_k = a` reads `b(b + a) − a² = ±1`.) -/
theorem test_relation {a b k s : ℤ} (hk : k ^ 2 = 5 * a ^ 2 + 4 * s) (hb : k = a + 2 * b) :
    a ^ 2 - a * b - b ^ 2 = -s := by
  subst hb
  linarith

/-- **Diary line 2602 (page 81): "If we go more towards right, i.e. a − b, 2b − a, … etc. It must end up at 1,
1 since they satisfy the condition."** Two whole numbers `b ≤ a` with `a² − ab − b² = ±1` are consecutive
Fibonacci numbers: `a = F_{n+1}`, `b = F_n`.

**GAP IN THE DIARY.** The diary says the series `c, a, b, a − b, 2b − a, …` "must end up at 1, 1" and stops
there. What is missing: (1) that the terms going right stay whole numbers and get smaller (this needs
`a − b ≤ b`, true because otherwise `a² − ab − b² > 1`), so the descent does stop; and (2) that it stops at
the pair `1, 0`, the start of the General Fibonacci series, so that going back left the terms are
`F_1, F_2, F_3, …`. Both are supplied here: induction on `a + b`, the step being `(a, b) → (b, a − b)`, which
changes the sign of `a² − ab − b²`.

*Faithfulness: GAP FILLED. The diary's descent, with its termination proved. Nothing outside the diary's own
ideas is used (only inequalities between whole numbers).* -/
theorem consecutive_of_relation :
    ∀ (N a b : ℕ), a + b ≤ N → b ≤ a →
      ((a : ℤ) ^ 2 - a * b - (b : ℤ) ^ 2 = 1 ∨ (a : ℤ) ^ 2 - a * b - (b : ℤ) ^ 2 = -1) →
      ∃ n, a = F (n + 1) ∧ b = F n := by
  intro N
  induction N with
  | zero =>
    intro a b hN _ hrel
    -- a = b = 0 does not satisfy the relation
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb
    rcases hrel with h | h <;> norm_num at h
  | succ N ih =>
    intro a b hN hba hrel
    rcases Nat.eq_zero_or_pos b with hb0 | hbpos
    · -- the series has reached 0: then a² = 1, the pair is F_1, F_0
      subst hb0
      refine ⟨0, ?_, rfl⟩
      have ha2 : (a : ℤ) ^ 2 = 1 := by
        rcases hrel with h | h
        · simpa using h
        · exfalso
          have := sq_nonneg (a : ℤ)
          simp at h
          linarith
      have ha1 : (a : ℤ) = 1 := by
        have hnn : (0 : ℤ) ≤ a := Int.natCast_nonneg a
        nlinarith
      show a = F 1
      rw [F_one]
      exact_mod_cast ha1
    · -- one step to the right: (a, b) → (b, a − b)
      -- the next term a − b is at most b
      have hle : a ≤ 2 * b := by
        by_contra hcon
        obtain ⟨t, ht⟩ : ∃ t, a = 2 * b + 1 + t := ⟨a - (2 * b + 1), by omega⟩
        have hbz : (1 : ℤ) ≤ b := by exact_mod_cast hbpos
        have htz : (0 : ℤ) ≤ t := Int.natCast_nonneg t
        have hbt : (0 : ℤ) ≤ (b : ℤ) * t := mul_nonneg (by linarith) htz
        have hbig : (a : ℤ) ^ 2 - a * b - (b : ℤ) ^ 2 > 1 := by
          rw [ht]
          push_cast
          nlinarith [sq_nonneg (t : ℤ), sq_nonneg (b : ℤ)]
        rcases hrel with h | h <;> linarith
      -- the relation for the new pair, with the sign changed
      have hcast : ((a - b : ℕ) : ℤ) = (a : ℤ) - b := by
        push_cast [Nat.cast_sub hba]
        ring
      have hrel' : ((b : ℤ) ^ 2 - b * ((a - b : ℕ) : ℤ) - ((a - b : ℕ) : ℤ) ^ 2 = 1
          ∨ (b : ℤ) ^ 2 - b * ((a - b : ℕ) : ℤ) - ((a - b : ℕ) : ℤ) ^ 2 = -1) := by
        rw [hcast]
        rcases hrel with h | h
        · right
          linear_combination -h
        · left
          linear_combination -h
      obtain ⟨n, hn1, hn0⟩ := ih b (a - b) (by omega) (by omega) hrel'
      -- going back left: a = (a − b) + b = F_n + F_{n+1} = F_{n+2}
      refine ⟨n + 1, ?_, hn1⟩
      rw [show n + 1 + 1 = n + 2 from rfl, F_add_two, ← hn1, ← hn0]
      omega

/-- **Diary lines 2583–2606 (pages 80–81), the condition is sufficient.** "Now, we shall prove its converse,
i.e. if a is any no. such that 5a² ± 4 is a perfect square, a is a fibonacci element … Thus a is a term of
General Fibonacci series. Hence proved."

The diary's proof: let `5a² ± 4 = k²` and `b = (k − a)/2`; then `b` (and `c = a + b`) satisfy the condition
too, `c, a, b` are consecutive terms of a series of the Fibonacci kind, and going right the series "must end
up at 1".

Details the diary leaves out, supplied here: `k − a` is even (so that `b` is a whole number); `0 ≤ b ≤ a`;
and the end of the descent (`consecutive_of_relation`).

*Faithfulness: GAP FILLED. The diary's construction of `b`; the descent is completed by
`consecutive_of_relation`.* -/
theorem fib_test_sufficient {a k : ℕ} (h : k ^ 2 = 5 * a ^ 2 + 4 ∨ k ^ 2 + 4 = 5 * a ^ 2) :
    ∃ n, a = F n := by
  rcases Nat.eq_zero_or_pos a with ha0 | hapos
  · exact ⟨0, by rw [ha0]; rfl⟩
  -- the sign s = ±1 with k² = 5a² + 4s
  obtain ⟨s, hs, hk⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (k : ℤ) ^ 2 = 5 * (a : ℤ) ^ 2 + 4 * s := by
    rcases h with h | h
    · exact ⟨1, Or.inl rfl, by exact_mod_cast h⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have h' : (k : ℤ) ^ 2 + 4 = 5 * (a : ℤ) ^ 2 := by exact_mod_cast h
      linarith
  have haz : (1 : ℤ) ≤ a := by exact_mod_cast hapos
  have hkz : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  -- k ≥ a, so k = a + d
  have hak : a ≤ k := by
    by_contra hcon
    have hlt : (k : ℤ) + 1 ≤ a := by
      have : k + 1 ≤ a := by omega
      exact_mod_cast this
    rcases hs with rfl | rfl <;> nlinarith
  obtain ⟨d, rfl⟩ : ∃ d, k = a + d := ⟨k - a, by omega⟩
  -- d = k − a is even: d² = 2(2a² + 2s − ad)
  have hd2 : Even (d ^ 2) := by
    have hz : ((d ^ 2 : ℕ) : ℤ) = 2 * (2 * (a : ℤ) ^ 2 + 2 * s - a * d) := by
      push_cast at hk ⊢
      linarith
    have hev : Even ((d ^ 2 : ℕ) : ℤ) := ⟨2 * (a : ℤ) ^ 2 + 2 * s - a * d, by rw [hz]; ring⟩
    exact (Int.even_natCast _).mp hev
  obtain ⟨b, hb⟩ := (Nat.even_pow.mp hd2).1
  -- "b = (k − a)/2": k = a + 2b
  have hkb : ((a + d : ℕ) : ℤ) = (a : ℤ) + 2 * (b : ℤ) := by
    rw [hb]
    push_cast
    ring
  -- equation (i) for the pair (a, b)
  have hrel := test_relation hk hkb
  -- b ≤ a
  have hba : b ≤ a := by
    by_contra hcon
    have hlt : (a : ℤ) + 1 ≤ b := by
      have : a + 1 ≤ b := by omega
      exact_mod_cast this
    rcases hs with rfl | rfl <;> nlinarith
  -- the descent
  have hrel' : ((a : ℤ) ^ 2 - a * b - (b : ℤ) ^ 2 = 1 ∨ (a : ℤ) ^ 2 - a * b - (b : ℤ) ^ 2 = -1) := by
    rcases hs with rfl | rfl
    · right
      linarith
    · left
      linarith
  obtain ⟨n, hn, -⟩ := consecutive_of_relation (a + b) a b le_rfl hba hrel'
  exact ⟨n + 1, hn⟩

/-- **Diary line 2608 (page 81), the test.** "★ Thus condition for a no. 'a' to be a term of General
Fibonacci series is 5a² ± 4 must be a perfect square. This is a necessary and sufficient condition."

Known: usually credited to I. Gessel (1972).

*Faithfulness: GAP FILLED. "Only if" is the diary's proof, complete (`fib_test_necessary`). "If" is the
diary's descent with its end supplied (`fib_test_sufficient`).* -/
theorem fibonacci_test (a : ℕ) :
    (∃ n, a = F n) ↔ ∃ k : ℕ, k ^ 2 = 5 * a ^ 2 + 4 ∨ k ^ 2 + 4 = 5 * a ^ 2 := by
  constructor
  · rintro ⟨n, rfl⟩
    exact fib_test_necessary n
  · rintro ⟨k, h⟩
    exact fib_test_sufficient h

/-- The test on two numbers: `5·8² + 4 = 324 = 18²`, so 8 is a Fibonacci number (`F_6`); `5·4² ± 4` is 84 or
76, neither a perfect square, so 4 is not. A numerical check, not in the diary. -/
theorem fibonacci_test_examples : (∃ n, 8 = F n) ∧ ¬ ∃ n, 4 = F n := by
  refine ⟨(fibonacci_test 8).mpr ⟨18, Or.inl (by norm_num)⟩, ?_⟩
  rw [fibonacci_test]
  rintro ⟨k, h | h⟩
  · have hk : k ≤ 9 := by nlinarith
    interval_cases k <;> omega
  · have hk : k ≤ 8 := by nlinarith
    interval_cases k <;> omega

/-! ## Recapitulation (pages 81–82)

The Recapitulation restates ten results of the chapter. Eight of them are the statements proved in the files
of §6.1–§6.10. Two did not agree, with the statements in the body of the chapter. The page has item 6 as
"F_{km}/F_k = c^{m−1} + …" (so the factor is there, as a divisor on the left) and item 10 as "F_n R_P = (−1)ⁿ
k·F_{k−n} R_P" with k = P ± 1 (so the sign is there, as the factor k, which leaves the remainder ±1). Both are
restatements of `F_mul_expansion` (§6.4) and `rem_i` (§6.8). -/

end Rediscovery.V1.Ch6
