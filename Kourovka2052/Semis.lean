module

public import Kourovka2052.Congruence
public import Mathlib.GroupTheory.SemidirectProduct

@[expose] public section

/-! Counts of lifts of commuting pairs in a split extension. -/
noncomputable section
namespace Kourovka2052
open SemidirectProduct Subgroup
variable {N H G : Type*} [Group N] [Group H] [Group G]

theorem range_card (α : H →* G) : Nat.card α.range = α.ker.index :=
  (Nat.card_congr (QuotientGroup.quotientKerEquivRange α).toEquiv).symm

theorem rc_mul (α : H →* G) : Nat.card α.range * Nat.card α.ker = Nat.card H := by
  rw [range_card,index_mul_card]

def act (A B : Subgroup G) [A.Normal] : B →* MulAut A :=
  MulAut.conjNormal.comp B.subtype

theorem act_apply (A B : Subgroup G) [A.Normal] (b : B) (a : A) :
    (act A B b a : G) = b.val * a.val * b.val⁻¹ := rfl

def lifts (σ τ : MulAut N) := {p : N × N // p.1 * σ p.2 = p.2 * τ p.1}
instance [Finite N] (σ τ : MulAut N) : Finite (lifts σ τ) := by unfold lifts; infer_instance

def w (σ τ : MulAut N) := Nat.card (lifts σ τ)

theorem w_comm (σ τ : MulAut N) : w σ τ = w τ σ :=
  Nat.card_congr (show lifts σ τ ≃ lifts τ σ from {
    toFun := fun p => ⟨p.1.swap,p.2.symm⟩
    invFun := fun p => ⟨p.1.swap,p.2.symm⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl })

theorem w_one (N : Type*) [Group N] : w (1 : MulAut N) 1 = k N * Nat.card N := by
  rw [← pair_eq]
  rfl

theorem w_step (σ τ : MulAut N) (h : Commute σ τ) : w σ (τ * σ) = w σ τ := by
  have t (a b : N) : a * σ (b * τ a) = b * τ a * (τ * σ) a ↔ a * σ b = b * τ a := by
    rw [map_mul,← mul_assoc,← h.eq,MulAut.mul_apply, mul_left_inj]
  exact Nat.card_congr (show lifts σ (τ * σ) ≃ lifts σ τ from {
    toFun := fun p => ⟨(p.1.1,p.1.2 * (τ p.1.1)⁻¹),(t _ _).mp (by rw [inv_mul_cancel_right];exact p.2)⟩
    invFun := fun p => ⟨(p.1.1,p.1.2 * τ p.1.1),(t _ _).mpr p.2⟩
    left_inv := fun p => Subtype.ext (Prod.ext rfl (inv_mul_cancel_right _ _))
    right_inv := fun p => Subtype.ext (Prod.ext rfl (mul_inv_cancel_right _ _)) })

theorem w_pow (σ : MulAut N) (n : ℕ) : w σ (σ^n) = w σ 1 := by
  induction n with
  | zero => rw [pow_zero]
  | succ n ih => rw [pow_succ,w_step _ _ ((Commute.refl σ).pow_right n),ih]

instance finite_semi [Finite H] [Finite N] (φ : H →* MulAut N) : Finite (N ⋊[φ] H) :=
  Finite.of_equiv (N × H) equivProd.symm

theorem semis_sum (φ : H →* MulAut N) [Finite N] [Finite H] [Fintype (pairs H)] :
    (∑ p : pairs H, w (φ p.1.1) (φ p.1.2)) = k (N ⋊[φ] H) * (Nat.card N * Nat.card H) := by
  let X := N ⋊[φ] H
  let π : pairs X → pairs H := fun p => ⟨(p.1.1.right,p.1.2.right),p.2.map rightHom⟩
  have h (p : pairs H) : w (φ p.1.1) (φ p.1.2) = Nat.card {x // π x = p} := by
    let e : lifts (φ p.1.1) (φ p.1.2) → {x // π x = p} := fun a =>
      ⟨⟨(⟨a.1.1,p.1.1⟩,⟨a.1.2,p.1.2⟩),SemidirectProduct.ext a.2 p.2⟩,rfl⟩
    have he (z : {x // π x = p}) : z.1.1.1.right = p.1.1 ∧ z.1.1.2.right = p.1.2 :=
      ⟨congrArg (fun t : pairs H => t.1.1) z.2,congrArg (fun t : pairs H => t.1.2) z.2⟩
    exact Nat.card_congr {
      toFun := e
      invFun := fun z => ⟨(z.1.1.1.left,z.1.1.2.left),by
        simp only [← (he z).1,← (he z).2]
        exact congrArg SemidirectProduct.left z.1.2.eq⟩
      left_inv := fun _ => rfl
      right_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext (SemidirectProduct.ext rfl (he z).1.symm)
        (SemidirectProduct.ext rfl (he z).2.symm))) }
  simp_rw [h]
  rw [sum_fibers, pair_eq, SemidirectProduct.card]

variable [Finite H] [Finite N]

theorem k_split [Finite G] {A B : Subgroup G} [A.Normal] (hs : A.IsComplement' B) :
    k G = k (A ⋊[act A B] B) := (k_congr (mulEquivSubgroup hs)).symm

theorem k_trivial {φ : H →* MulAut N} (hi : φ.ker.index = 1) :
    k (N ⋊[φ] H) = k N * k H := by
  have e : φ = 1 := by
    apply MonoidHom.ext
    intro x
    exact (show x ∈ φ.ker from by rw [index_eq_one.mp hi]; exact mem_top _)
  subst φ
  exact (k_congr mulEquivProd).trans (k_prod N H)

omit [Finite H] in
theorem pair_sub_card (K : Subgroup H) :
    Nat.card {p : pairs H // p.1.1 ∈ K ∧ p.1.2 ∈ K} = k K * Nat.card K := by
  rw [← pair_eq]
  exact Nat.card_congr {
    toFun := fun p => ⟨(⟨p.1.1.1,p.2.1⟩,⟨p.1.1.2,p.2.2⟩),Subtype.ext p.1.2⟩
    invFun := fun p => ⟨⟨(p.1.1,p.1.2),congrArg Subtype.val p.2.eq⟩,p.1.1.2,p.1.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem k_kernel (φ : H →* MulAut N) (u : ℕ)
    (hu : ∀ x y : H, Commute x y → ¬(x ∈ φ.ker ∧ y ∈ φ.ker) → w (φ x) (φ y) = u * Nat.card N) :
    φ.ker.index * k (N ⋊[φ] H) + u * k φ.ker = φ.ker.index * u * k H + k N * k φ.ker := by
  classical
  let := Fintype.ofFinite (pairs H)
  let P := fun p : pairs H => p.1.1 ∈ φ.ker ∧ p.1.2 ∈ φ.ker
  have hw (p : pairs H) : w (φ p.1.1) (φ p.1.2) + (if P p then u * Nat.card N else 0) =
      u * Nat.card N + (if P p then k N * Nat.card N else 0) := by
    split
    · rename_i h; rw [show φ p.1.1 = 1 from h.1,show φ p.1.2 = 1 from h.2,w_one,add_comm]
    · rename_i h; rw [hu _ _ p.2 h]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun p _ => hw p)
  have aux (a : ℕ) : (∑ p : pairs H, if P p then a else 0) = k φ.ker * Nat.card φ.ker * a := by
    rw [← Finset.sum_filter P (fun _ => a), Finset.sum_const, smul_eq_mul, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]; exact congrArg (· * a) (pair_sub_card φ.ker)
  simp only [Finset.sum_add_distrib,semis_sum,aux,Finset.sum_const,smul_eq_mul,
    Finset.card_univ,← Nat.card_eq_fintype_card,pair_eq] at h
  rw [← φ.ker.index_mul_card] at h
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (show 0 < Nat.card N from Nat.card_pos)
    (show 0 < Nat.card φ.ker from Nat.card_pos))
  nlinarith only [h]
end Kourovka2052
