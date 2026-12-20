module

public import Kourovka2052.ClassNumber

@[expose] public section

/- Adapted for Lean 4.36 with explicit kernel evaluation under Apache-2.0. -/

/-!
# Further levels, and the odd-order hypothesis

* `ClassNumber.oddDefect_two_pow_extra`: `OddDefect (16 * 2 ^ j)` for
  `j ∈ {28, 38, 40, 44, 48, 52, 84}`. For `j = 28, 40, 44, 84` the witness is a metacyclic group
  `ZMod (6 m + 1) ⋊ ZMod 3` given by a root of `r ^ 2 + r + 1` modulo `6 m + 1`, where
  `m = 2 ^ j`; for `j = 38, 48, 52` it is a direct product of two such groups. The roots are
  checked by kernel evaluation. These exponents are among those covered by the computer-assisted
  certificates of A. Ferudun (unrefereed manuscript, 2026, doi:10.5281/zenodo.23685552,
  Theorem 1.3); here the groups are checked by Lean's kernel.
* `ClassNumber.exists_evenDefect`: without the odd-order hypothesis every `m > 0` is realized,
  by `A₄ × ZMod (2 m)`, where `A₄ = (ZMod 2)² ⋊ ZMod 3`.
-/

namespace ClassNumber

theorem oddDefect_two_pow_28 : OddDefect (16 * 2 ^ 28) :=
  oddDefect_of_root (2 ^ 28) (by positivity) 221416752 (by decide +kernel)

theorem oddDefect_two_pow_40 : OddDefect (16 * 2 ^ 40) :=
  oddDefect_of_root (2 ^ 40) (by positivity) 2000779854491 (by decide +kernel)

theorem oddDefect_two_pow_44 : OddDefect (16 * 2 ^ 44) :=
  oddDefect_of_root (2 ^ 44) (by positivity) 55358444486537 (by decide +kernel)

theorem oddDefect_two_pow_84 : OddDefect (16 * 2 ^ 84) :=
  oddDefect_of_root (2 ^ 84) (by positivity) 35438983755622284244333495 (by decide +kernel)

theorem oddDefect_two_pow_38 : OddDefect (16 * 2 ^ 38) :=
  ((realizable_of_root 5 25 (by decide +kernel)).mul
    (realizable_of_root 2668717543 13327897454 (by decide +kernel))).oddDefect
    (by decide +kernel) (by positivity) (by norm_num)

theorem oddDefect_two_pow_48 : OddDefect (16 * 2 ^ 48) :=
  ((realizable_of_root 25 118 (by decide +kernel)).mul
    (realizable_of_root 559592399027 729424156125 (by decide +kernel))).oddDefect
    (by decide +kernel) (by positivity) (by norm_num)

theorem oddDefect_two_pow_52 : OddDefect (16 * 2 ^ 52) :=
  ((realizable_of_root 1 4 (by decide +kernel)).mul
    (realizable_of_root 195808679450891 979381526752956 (by decide +kernel))).oddDefect
    (by decide +kernel) (by positivity) (by norm_num)

/-- `OddDefect (16 * 2 ^ j)` for `j ∈ {28, 38, 40, 44, 48, 52, 84}`. -/
theorem oddDefect_two_pow_extra (j : ℕ) (hj : j ∈ [28, 38, 40, 44, 48, 52, 84]) :
    OddDefect (16 * 2 ^ j) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact oddDefect_two_pow_28
  · exact oddDefect_two_pow_38
  · exact oddDefect_two_pow_40
  · exact oddDefect_two_pow_44
  · exact oddDefect_two_pow_48
  · exact oddDefect_two_pow_52
  · exact oddDefect_two_pow_84

/-- The map `(a, b) ↦ (b, a + b)` of `(ZMod 2)²`, of order `3`. -/
def kleinHom : ZMod 2 × ZMod 2 →+ ZMod 2 × ZMod 2 where
  toFun v := (v.2, v.1 + v.2)
  map_zero' := by decide +kernel
  map_add' x y := Prod.ext rfl (add_add_add_comm _ _ _ _)

/-- `ZMod 3` acting on `(ZMod 2)²` through `kleinHom`; the semidirect product is `A₄`. -/
def kleinAct : CycAct (ZMod 2 × ZMod 2) 3 where
  act i := if i = 0 then AddMonoidHom.id _ else if i = 1 then kleinHom else kleinHom.comp kleinHom
  act_zero _ := rfl
  act_add := by decide +kernel

/-- `A₄ = (ZMod 2)² ⋊ ZMod 3`: order `12`, `4` conjugacy classes. -/
theorem realizable_12_4 : Realizable 12 4 := by
  refine ⟨kleinAct.SemiProd, inferInstance, inferInstance, ?_, ?_⟩
  · rw [kleinAct.card_semiProd, Nat.card_prod, Nat.card_zmod]
  · have h := kleinAct.card_conjClasses_three kleinAct.coord kleinAct.commute_coord
    have hf : Nat.card kleinAct.Fix = 1 := by
      rw [Nat.card_eq_fintype_card]
      decide +kernel
    rw [hf, Nat.card_prod, Nat.card_zmod] at h
    omega

/-- Without the odd-order hypothesis every `m > 0` is realized, by `A₄ × ZMod (2 m)`. -/
theorem exists_evenDefect (m : ℕ) (hm : 0 < m) :
    ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
      Nat.card G = Nat.card (ConjClasses G) + 16 * m := by
  have : NeZero (2 * m) := ⟨by omega⟩
  obtain ⟨G, _, _, hG, hk⟩ := realizable_12_4.mul (realizable_self (2 * m))
  refine ⟨G, inferInstance, inferInstance, ?_, ?_⟩
  · by_contra hc
    have : IsMulCommutative G := ⟨⟨fun a b => by_contra fun hab => hc ⟨a, b, hab⟩⟩⟩
    have h := card_conjClasses_eq_card_of_isMulCommutative G
    rw [hG, hk] at h
    omega
  · rw [hG, hk]
    ring

end ClassNumber
