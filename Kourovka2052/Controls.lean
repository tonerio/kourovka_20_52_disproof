module

public import Kourovka2052.Disproof
public import Kourovka2052.Levels

@[expose] public section

/-! Tightness, positive controls, and the exact first missing level. The two
positive-witness modules supply explicit constructions;
the negative proof in `Kourovka2052.Disproof` does not depend on them. -/
namespace Kourovka2052
open ClassNumber

private def shear : CycAct (ZMod 3 × ZMod 3) 3 where
  act i := {
    toFun := fun a => (a.1+i*a.2,a.2)
    map_zero' := by simp
    map_add' := fun a b => Prod.ext (by simp [mul_add];ring) rfl }
  act_zero := by decide +kernel
  act_add := by decide +kernel

private theorem noncomm {G : Type} [Group G] [Finite G] (ne : Nat.card G ≠ k G) :
    ∃ a b : G, a * b ≠ b * a := by
  by_contra! hc
  exact ne (((k_eq_iff _).mpr ⟨⟨hc⟩⟩).symm)

/-- `C₃² ⋊ C₃` with a unipotent shear: equality in the odd-order bound. -/
theorem sharp_27 : ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
    Odd (Nat.card G) ∧ Nat.card G=27 ∧ k G=11 ∧ 27*k G=11*Nat.card G := by
  have co : Nat.card shear.SemiProd=27 := by rw [shear.card_semiProd,Nat.card_prod,Nat.card_zmod]
  have ck : k shear.SemiProd=11 := by
    have h := shear.card_conjClasses_three shear.coord shear.commute_coord
    have hf : Nat.card shear.Fix=3 := by rw [Nat.card_eq_fintype_card];decide +kernel
    rw [hf,Nat.card_prod,Nat.card_zmod] at h
    unfold k;omega
  exact ⟨shear.SemiProd,inferInstance,inferInstance,noncomm (by omega : Nat.card shear.SemiProd ≠ k shear.SemiProd),
    by rw [co];decide +kernel,co,ck,by omega⟩

theorem witness1024 : ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
    Odd (Nat.card G) ∧ Nat.card G=16605 ∧ k G=221 ∧ Nat.card G=k G + 16*1024 := by
  obtain ⟨G,_,_,co,ck⟩ := realizable_81_17.mul realizable_205_13
  change k G=221 at ck
  exact ⟨G,inferInstance,inferInstance,noncomm (by omega : Nat.card G ≠ k G),
    by rw [co];decide +kernel,co,ck,by omega⟩

theorem even_order_witness : ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
    Even (Nat.card G) ∧ Nat.card G=393216 ∧ k G=131072 ∧ Nat.card G=k G + 16*16384 := by
  obtain ⟨G,_,_,co,ck⟩ := realizable_12_4.mul (realizable_self 32768)
  change k G=131072 at ck
  exact ⟨G,inferInstance,inferInstance,noncomm (by omega : Nat.card G ≠ k G),
    by rw [co];exact ⟨196608,rfl⟩,co,ck,by omega⟩

theorem least_unrealized : IsLeast {m : ℕ | 0<m ∧ ¬OddDefect (16*m)} 16384 := by
  refine ⟨⟨by decide +kernel,no_16384⟩,?_⟩
  intro m hm
  exact le_of_not_gt fun h => hm.2 (oddDefect_sixteen_mul_of_lt hm.1 h)
end Kourovka2052
