module

public import Kourovka2052.Abelian
public import Kourovka2052.Solvable

@[expose] public section

noncomputable section
namespace Kourovka2052
open Subgroup SemidirectProduct
variable {A H G : Type*} [Group A] [Group H] [Group G]

theorem sum_coset_dvd [Fintype A] (S : Subgroup A) (f : A → ℕ)
    (h : ∀ a b, b ∈ S → f (a*b) = f a) : Nat.card S ∣ ∑ a : A, f a := by
  classical
  let π : A → A ⧸ S := QuotientGroup.mk
  rw [← Fintype.sum_fiberwise π f]
  apply Finset.dvd_sum
  intro q _
  obtain ⟨a,rfl⟩ : ∃ a, π a = q := Quotient.mk''_surjective _
  let e : S ≃ {x : A // π x = π a} := {
    toFun := fun b => ⟨a*b,QuotientGroup.eq.mpr (by simp)⟩
    invFun := fun x => ⟨a⁻¹*x.val,QuotientGroup.eq.mp x.2.symm⟩
    left_inv := fun _ => Subtype.ext (inv_mul_cancel_left _ _)
    right_inv := fun _ => Subtype.ext (mul_inv_cancel_left _ _) }
  rw [← e.sum_comp]
  change Nat.card S ∣ ∑ b : S, f (a*b.val)
  simp_rw [show ∀ b : S, f (a*b.val) = f a from fun b => h a b b.2]
  simp [Nat.card_eq_fintype_card]

variable [Finite A] [Finite H] [IsMulCommutative A]

theorem fixed_dvd (φ : H →* MulAut A) (hc : (Nat.card A).Coprime (Nat.card H)) :
    Nat.card (fixed φ.range) ∣ k (A ⋊[φ] H) := by
  let := Fintype.ofFinite A
  have cp := hc.of_dvd_left (fixed φ.range).card_subgroup_dvd_card
  apply cp.dvd_of_dvd_mul_right
  rw [← stab_sum φ hc]
  apply sum_coset_dvd
  intro a b hb
  have e : stab φ (a*b) = stab φ a := by
    ext x
    change φ x (a*b)=a*b ↔ φ x a=a
    rw [map_mul,show φ x b=b from hb (φ.rangeRestrict x),mul_left_inj]
  rw [e]

theorem hall_bound (φ : H →* MulAut A) (hc : (Nat.card A).Coprime (Nat.card H))
    (ho : Odd (Nat.card H)) (h : fixed φ.range = ⊥) :
    9 * k (A ⋊[φ] H) ≤ Nat.card A * Nat.card H + 8 * Nat.card H := by
  classical
  let := Fintype.ofFinite A
  have w (a : A) : 9*(k (stab φ a)*Nat.card (stab φ a)) ≤ Nat.card H * Nat.card H +
      (if a=1 then 8*(Nat.card H*Nat.card H) else 0) := by
    let S := stab φ a
    split
    · have he := Nat.le_of_dvd Nat.card_pos S.card_subgroup_dvd_card
      have t := Nat.mul_le_mul ((k_le S).trans he) he
      unfold S at *;omega
    · rename_i e
      have ht : S ≠ ⊤ := by
        intro he
        have a' : a ∈ fixed φ.range := by
          rintro ⟨_,x,rfl⟩
          exact (show x ∈ S from by rw [he];exact mem_top _)
        rw [h] at a'
        exact e a'
      have l := small_odd ho _ S.index_dvd_card (one_lt_index_of_ne_top ht)
      have hl := (Nat.mul_le_mul_right (Nat.card S) l).trans_eq S.index_mul_card
      have t := Nat.mul_le_mul ((Nat.mul_le_mul_left 3 (k_le S)).trans hl) hl
      unfold S at *;nlinarith only [t]
  have e := Finset.sum_le_sum (s := Finset.univ) (fun a _ => w a)
  simp only [← Finset.mul_sum,stab_sum φ hc, Finset.sum_add_distrib, Finset.sum_const,smul_eq_mul,
    Finset.card_univ,← Nat.card_eq_fintype_card,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at e
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card H from Nat.card_pos)
  nlinarith only [e]

theorem nofix {φ : H →* MulAut A} (hc : (Nat.card A).Coprime (Nat.card H))
    (h : (Nat.card A).Coprime (k (A ⋊[φ] H))) : fixed φ.range = ⊥ :=
  eq_bot_of_card_eq _ (Nat.eq_one_of_dvd_coprimes h (card_subgroup_dvd_card _) (fixed_dvd φ hc))

theorem hall_bound_sub [Finite G] (ho : Odd (Nat.card G)) (hk : (Nat.card G).Coprime (k G))
    (Q : Subgroup G) [Q.Normal] [IsMulCommutative Q] (hQ : (Nat.card Q).Coprime Q.index) :
    9*k G ≤ Nat.card G + 8*Q.index := by
  obtain ⟨B,hB⟩ := exists_right_complement'_of_coprime hQ
  rw [k_split hB, ← hB.card_mul_card, hB.symm.index_eq_card]
  rw [hB.symm.index_eq_card] at hQ
  rw [k_split hB] at hk
  exact hall_bound _ hQ (ho.of_dvd_nat B.card_subgroup_dvd_card)
    (nofix hQ (hk.of_dvd_left Q.card_subgroup_dvd_card))

theorem cop_defect {n l : ℕ} (ho : Odd n) (h : n=l+262144) : n.Coprime l := by
  have t : n.Coprime (2^18) := (Nat.coprime_two_right.mpr ho).pow_right 18
  rw [Nat.coprime_comm,h,Nat.coprime_self_add_right]
  change n.Coprime 262144 at t
  rw [h,Nat.coprime_add_self_left] at t; exact t
end Kourovka2052
