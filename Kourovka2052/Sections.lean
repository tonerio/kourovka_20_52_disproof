module

public import Kourovka2052.Bounds

@[expose] public section

noncomputable section
namespace Kourovka2052
open Subgroup

theorem sum_fibers {X Y : Type*} [Finite X] [Fintype Y] (f : X → Y) :
    (∑ y : Y, Nat.card {x // f x = y}) = Nat.card X := by
  rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv f)]

theorem fiber_le {X Y : Type*} [Finite X] [Finite Y] {m : ℕ} (f : X → Y)
    (h : ∀ y, Nat.card {x // f x = y} ≤ m) : Nat.card X ≤ Nat.card Y * m := by
  let := Fintype.ofFinite Y
  rw [← sum_fibers f]
  simpa [Nat.card_eq_fintype_card] using Finset.sum_le_sum (s := Finset.univ) fun y _ => h y

theorem fiber_eq {X Y : Type*} [Finite X] [Finite Y] {m : ℕ} (f : X → Y)
    (h : ∀ y, Nat.card {x // f x = y} = m) : Nat.card X = Nat.card Y * m := by
  let := Fintype.ofFinite Y
  rw [← sum_fibers f]
  simp [h, Nat.card_eq_fintype_card]

variable {G L : Type*} [Group G] [Group L] [Finite G] [Finite L]

theorem k_congr (e : G ≃* L) : k G = k L := by
  apply le_antisymm
  · exact Nat.card_le_card_of_surjective (ConjClasses.map e.symm.toMonoidHom)
      (ConjClasses.map_surjective e.symm.surjective)
  · exact Nat.card_le_card_of_surjective (ConjClasses.map e.toMonoidHom)
      (ConjClasses.map_surjective e.surjective)

theorem k_prod (G L : Type*) [Group G] [Group L] [Finite G] [Finite L] :
    k (G × L) = k G * k L := by
  have h := commProb_prod G L
  rw [commProb_def', commProb_def', commProb_def', Nat.card_prod, Nat.cast_mul,
    div_mul_div_comm, div_left_inj₀ (mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')), ← Nat.cast_mul, Nat.cast_inj] at h
  exact h

omit [Finite L] in
theorem index_comap_le (C : Subgroup G) (f : L →* G) : (C.comap f).index ≤ C.index := by
  rw [index_comap, ← relIndex_top_right C]
  exact relIndex_le_of_le_right le_top (by rw [relIndex_top_right]; exact index_ne_zero_of_finite)

theorem mixed (H : Subgroup G) (x : G) :
    Nat.card (centralizer ({x} : Set G)) * Nat.card H ≤
    Nat.card ((centralizer ({x} : Set G)).subgroupOf H) * Nat.card G := by
  let C := centralizer ({x} : Set G)
  change Nat.card C * Nat.card H ≤ Nat.card (C.subgroupOf H) * Nat.card G
  calc
    _ = Nat.card C * ((C.subgroupOf H).index * Nat.card (C.subgroupOf H)) := by rw [index_mul_card]
    _ ≤ Nat.card C * (C.index * Nat.card (C.subgroupOf H)) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (index_comap_le C H.subtype))
    _ = _ := by rw [← mul_assoc, card_mul_index, mul_comm]

theorem k_sub_mul (H : Subgroup G) : k G * Nat.card H ≤ k H * Nat.card G := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  have he : ∑ x : G, Nat.card ((centralizer ({x} : Set G)).subgroupOf H) =
      ∑ y : H, Nat.card (centralizer ({(y:G)} : Set G)) := by
    rw [← Nat.card_sigma, ← Nat.card_sigma]
    exact Nat.card_congr {
      toFun := fun ⟨x,⟨y,h⟩⟩ => ⟨y,⟨x,mem_centralizer_singleton_iff.mpr
        (mem_centralizer_singleton_iff.mp (mem_subgroupOf.mp h)).symm⟩⟩
      invFun := fun ⟨y,⟨x,h⟩⟩ => ⟨x,⟨y,mem_subgroupOf.mpr (mem_centralizer_singleton_iff.mpr
        (mem_centralizer_singleton_iff.mp h).symm)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hw (y : H) : Nat.card ((centralizer ({(y:G)} : Set G)).subgroupOf H) =
      Nat.card (centralizer ({y} : Set H)) := by
    refine Nat.card_congr (Equiv.subtypeEquivRight ?_)
    intro x
    simp only [mem_subgroupOf, mem_centralizer_singleton_iff, Commute, SemiconjBy, ← Subgroup.coe_mul, SetLike.coe_eq_coe]
  have w := Finset.sum_le_sum (s := Finset.univ) (fun x _ => mixed H x)
  have v := Finset.sum_le_sum (s := Finset.univ) (fun y : H => fun _ => mixed H (y:G))
  simp only [← Finset.sum_mul, sum_centralizer, he] at w
  simp only [hw, ← Finset.sum_mul, sum_centralizer] at v
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card G from Nat.card_pos)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card H from Nat.card_pos)
  have a := Nat.mul_le_mul_right (Nat.card H) w
  have b := Nat.mul_le_mul_right (Nat.card G) v
  nlinarith only [a,b]

theorem k_sub (H : Subgroup G) : k G ≤ H.index * k H := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card H from Nat.card_pos)
  rw [mul_comm H.index, mul_assoc, H.index_mul_card]
  exact k_sub_mul H

theorem k_lower (H : Subgroup G) : k H ≤ k G * H.index := by
  have le := Nat.card_le_card_of_injective (β := pairs G)
    (fun p : pairs H => (⟨(p.1.1,p.1.2),congrArg Subtype.val p.2⟩ : pairs G))
    (by intro x y h; exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun z : pairs G => z.1.1) h))
        (Subtype.ext (congrArg (fun z : pairs G => z.1.2) h))))
  rw [pair_eq,pair_eq] at le
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card H from Nat.card_pos)
  rw [mul_assoc, H.index_mul_card]; exact le

theorem k_quot (N : Subgroup G) [N.Normal] : k G ≤ Nat.card N * k (G ⧸ N) := by
  let f := QuotientGroup.mk' N
  let F : pairs G → pairs (G ⧸ N) := fun p => ⟨(f p.1.1,f p.1.2),p.2.map f⟩
  have h : Nat.card (pairs G) ≤ Nat.card (pairs (G ⧸ N)) * (Nat.card N * Nat.card N) := by
    apply fiber_le F
    intro y
    obtain ⟨a,ha⟩ : ∃ a, f a = y.1.1 := QuotientGroup.mk'_surjective N _
    obtain ⟨b,hb⟩ : ∃ b, f b = y.1.2 := QuotientGroup.mk'_surjective N _
    rw [← Nat.card_prod]
    let t : {x // F x = y} → N × N := fun x =>
      (⟨a⁻¹*x.1.1.1, by
        apply (QuotientGroup.eq_one_iff _).mp
        change f _ = _
        rw [map_mul,map_inv,ha,show f x.1.1.1 = y.1.1 from congrArg (fun z => z.1.1) x.2,inv_mul_cancel]⟩,
       ⟨b⁻¹*x.1.1.2, by
        apply (QuotientGroup.eq_one_iff _).mp
        change f _ = _
        rw [map_mul,map_inv,hb,show f x.1.1.2 = y.1.2 from congrArg (fun z => z.1.2) x.2,inv_mul_cancel]⟩)
    exact Nat.card_le_card_of_injective t (by intro x z e; apply Subtype.ext; apply Subtype.ext; simpa [t,Subtype.ext_iff,Prod.ext_iff] using e)
  rw [pair_eq,pair_eq] at h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card G from Nat.card_pos)
  refine h.trans_eq ?_
  change k (G ⧸ N) * N.index * _ = _
  conv => rhs; rw [← N.index_mul_card]
  ring
end Kourovka2052
