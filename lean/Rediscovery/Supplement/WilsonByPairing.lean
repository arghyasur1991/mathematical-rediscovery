import Mathlib

/-!
# Supplement: Wilson's theorem by pairing each number with its inverse

**This is NOT in the diaries.**

Why it is here. The diary proves Wilson's theorem (Volume 1 §5.3) by multiplying together all the powers
of a number whose n-function is `P − 1`. That assumes such a number (a primitive root) exists, which the
diaries never prove. Many later results, up to the law of quadratic reciprocity at the end of Volume 3, use
Wilson's theorem. With the textbook proof below, those results no longer rest on the unproved assumption.

The argument (Lagrange 1771; Gauss, *Disquisitiones* art. 77): among `1, 2, …, P − 1`, each number `x`
has an inverse modulo `P`. Numbers that are not their own inverse pair off, and each pair multiplies to 1.
The only numbers that are their own inverse are `1` and `P − 1`, because `x² ≡ 1` forces `x ≡ ±1` when
`P` is prime. So the whole product is `1 · (P − 1) ≡ −1`.

Nothing here uses a primitive root, Fermat's little theorem, or the order of an element.
-/

namespace Rediscovery.Supplement

-- Lean would otherwise find "ZMod P has more than one element" through a detour (the additive group of
-- ZMod P is simple), which drags in facts about cyclic groups. Switching that instance off here makes Lean
-- use the direct fact (P > 1). It changes no statement and no proof step.
attribute [-instance] ZMod.instIsSimpleAddGroup

open Finset Nat

/-- Wilson's theorem in the integers mod `P`: `(P − 1)! = −1`. Proved by pairing each number with its
inverse. *Not in the diaries: a modern supplement.* -/
theorem wilson_zmod (P : ℕ) [hP : Fact P.Prime] : ((P - 1)! : ZMod P) = -1 := by
  classical
  -- P = 2 is checked directly
  rcases hP.out.eq_two_or_odd' with h2 | hodd
  · subst h2; rfl
  have hP3 : 3 ≤ P := by
    have := hP.out.two_le
    rcases hodd with ⟨k, hk⟩
    omega
  -- (P − 1)! is the product of 1, 2, …, P − 1
  have hfac : ((P - 1)! : ZMod P) = ∏ x ∈ Ico 1 P, (x : ZMod P) := by
    have h := Finset.prod_Ico_id_eq_factorial (P - 1)
    rw [Nat.sub_add_cancel (by omega)] at h
    rw [← h, Nat.cast_prod]
  rw [hfac]
  -- basic facts about a number x with 1 ≤ x < P
  have ne_zero : ∀ x ∈ Ico 1 P, (x : ZMod P) ≠ 0 := by
    intro x hx
    have hx' := Finset.mem_Ico.mp hx
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hx'.2
  -- split the numbers into those that are their own inverse and those that are not
  rw [← Finset.prod_filter_mul_prod_filter_not (Ico 1 P) (fun x : ℕ => (x : ZMod P) = (x : ZMod P)⁻¹)]
  -- the numbers that are NOT their own inverse pair off, and each pair multiplies to 1
  have pairs : ∏ x ∈ (Ico 1 P).filter (fun x : ℕ => ¬ (x : ZMod P) = (x : ZMod P)⁻¹), (x : ZMod P) = 1 := by
    refine Finset.prod_involution (fun x _ => ((x : ZMod P)⁻¹).val) ?_ ?_ ?_ ?_
    · -- x times its inverse is 1
      intro x hx
      have hx0 := ne_zero x (Finset.mem_filter.mp hx).1
      rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ hx0]
    · -- the partner of x is not x itself
      intro x hx _ hfix
      apply (Finset.mem_filter.mp hx).2
      have h := congrArg (fun n : ℕ => (n : ZMod P)) hfix
      simp only [ZMod.natCast_zmod_val] at h
      exact h.symm
    · -- the partner of x is again in the list
      intro x hx
      have hx0 := ne_zero x (Finset.mem_filter.mp hx).1
      have hinv0 : (x : ZMod P)⁻¹ ≠ 0 := inv_ne_zero hx0
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ZMod.val_lt _⟩, ?_⟩
      · have : ((x : ZMod P)⁻¹).val ≠ 0 := fun h => hinv0 ((ZMod.val_eq_zero _).mp h)
        omega
      · rw [ZMod.natCast_zmod_val, inv_inv]
        exact fun h => (Finset.mem_filter.mp hx).2 h.symm
    · -- the partner of the partner is x
      intro x hx
      have hxlt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2
      simp only [ZMod.natCast_zmod_val, inv_inv]
      exact ZMod.val_natCast_of_lt hxlt
  -- the numbers that ARE their own inverse are exactly 1 and P − 1
  have selfinv : (Ico 1 P).filter (fun x : ℕ => (x : ZMod P) = (x : ZMod P)⁻¹) = {1, P - 1} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hx1, hxP⟩, h⟩
      have hx0 := ne_zero x (Finset.mem_Ico.mpr ⟨hx1, hxP⟩)
      -- x · x = 1, so x = 1 or x = −1
      have hsq : (x : ZMod P) * (x : ZMod P) = 1 := by
        nth_rewrite 2 [h]
        exact mul_inv_cancel₀ hx0
      rcases mul_self_eq_one_iff.mp hsq with h1 | hneg
      · left
        have : ((x : ℕ) : ZMod P) = ((1 : ℕ) : ZMod P) := by simpa using h1
        have := (ZMod.natCast_eq_natCast_iff' x 1 P).mp this
        rw [Nat.mod_eq_of_lt hxP, Nat.mod_eq_of_lt (by omega)] at this
        exact this
      · right
        have : ((x + 1 : ℕ) : ZMod P) = 0 := by
          rw [Nat.cast_add, Nat.cast_one, hneg]; ring
        have hdvd := (ZMod.natCast_eq_zero_iff (x + 1) P).mp this
        have := Nat.le_of_dvd (by omega) hdvd
        omega
    · rintro (rfl | rfl)
      · exact ⟨⟨le_refl 1, by omega⟩, by simp⟩
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hcast : ((P - 1 : ℕ) : ZMod P) = -1 := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
        rw [hcast, inv_neg_one]
  -- so the product is 1 · (P − 1) = −1
  have hne : (1 : ℕ) ≠ P - 1 := by omega
  rw [pairs, selfinv, Finset.prod_pair hne, mul_one, Nat.cast_one, one_mul,
    Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]

/-- Wilson's theorem in the diary's form (Volume 1, line 1384): `(P − 1)!` leaves remainder `P − 1` on
division by a prime `P`. *The statement is the diary's; this proof is not: a modern supplement.* -/
theorem wilson_by_pairing {P : ℕ} (hP : P.Prime) : (P - 1)! % P = P - 1 := by
  have := Fact.mk hP
  have h : (((P - 1)! : ℕ) : ZMod P) = ((P - 1 : ℕ) : ZMod P) := by
    rw [wilson_zmod P, Nat.cast_sub hP.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have := (ZMod.natCast_eq_natCast_iff' _ _ P).mp h
  rwa [Nat.mod_eq_of_lt (Nat.sub_lt hP.pos one_pos)] at this

end Rediscovery.Supplement
