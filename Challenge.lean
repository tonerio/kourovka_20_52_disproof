module

public import Mathlib.GroupTheory.ClassEquation

/-!
# Kourovka Notebook Problem 20.52

D. MacHale asks whether every positive multiple of 16 occurs as the order
minus the number of conjugacy classes of a finite nonabelian group of odd order.
-/

@[expose] public section

namespace Kourovka2052

-- This module contains only the three statement placeholders.
set_option warn.sorry false

/-- MacHale's question has a negative answer. -/
theorem not_kourovka_20_52 :
    ¬ ∀ m > 0, ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
      Odd (Nat.card G) ∧ Nat.card G = Nat.card (ConjClasses G) + 16 * m := by
  sorry

/-- Every positive level below 16384 is realized. -/
theorem below_16384 :
    ∀ m > 0, m < 16384 → ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
      Odd (Nat.card G) ∧ Nat.card G = Nat.card (ConjClasses G) + 16 * m := by
  sorry

/-- The first missing positive level is 16384, corresponding to deficiency 262144. -/
theorem first_missing :
    IsLeast {m : ℕ | 0 < m ∧ ¬ ∃ (G : Type) (_ : Group G), Finite G ∧
      (∃ a b : G, a * b ≠ b * a) ∧ Odd (Nat.card G) ∧
      Nat.card G = Nat.card (ConjClasses G) + 16 * m} 16384 := by
  sorry

end Kourovka2052
