module

public import Kourovka2052

@[expose] public section

namespace Kourovka2052

/-- MacHale's question has a negative answer. -/
theorem not_kourovka_20_52 :
    ¬ ∀ m > 0, ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
      Odd (Nat.card G) ∧ Nat.card G = Nat.card (ConjClasses G) + 16 * m := by
  exact fun h => no_16384 (h 16384 (by decide +kernel))

/-- Every positive level below 16384 is realized. -/
theorem below_16384 :
    ∀ m > 0, m < 16384 → ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
      Odd (Nat.card G) ∧ Nat.card G = Nat.card (ConjClasses G) + 16 * m := by
  exact fun _ hm h => ClassNumber.oddDefect_sixteen_mul_of_lt hm h

/-- The first missing positive level is 16384, corresponding to deficiency 262144. -/
theorem first_missing :
    IsLeast {m : ℕ | 0 < m ∧ ¬ ∃ (G : Type) (_ : Group G), Finite G ∧
      (∃ a b : G, a * b ≠ b * a) ∧ Odd (Nat.card G) ∧
      Nat.card G = Nat.card (ConjClasses G) + 16 * m} 16384 := by
  exact least_unrealized

end Kourovka2052
