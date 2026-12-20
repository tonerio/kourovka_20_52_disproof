module

public import Kourovka2052.TwoPrime

@[expose] public section

noncomputable section
namespace Kourovka2052
open Subgroup ConjClasses

/-- If every selected fibre is hit and the fibres hit by B have at least
two points, a plain surjectivity bound improves by half the size of B. -/
theorem deficit_le {D B Y : Type*} [Finite D] [Finite B] [Finite Y]
    (P : Y → Prop) (f : D → Y) (g : B → D) (inj : Function.Injective g)
    (cov : ∀ y, P y → ∃ x, f x=y) (dup : ∀ b, ∃ x, f x=f (g b) ∧ x≠g b) :
    2 * Nat.card {y // P y} + Nat.card B ≤ 2 * Nat.card D := by
  classical
  let := Fintype.ofFinite Y
  have t (y : Y) : 2 * (if P y then 1 else 0) + Nat.card {b // f (g b)=y} ≤ 2 * Nat.card {x // f x=y} := by
    have le : Nat.card {b // f (g b)=y} ≤ Nat.card {x // f x=y} :=
      Nat.card_le_card_of_injective (fun b => ⟨g b.1,b.2⟩) (fun a b e => Subtype.ext (inj (congrArg Subtype.val e)))
    split
    · rename_i hy
      obtain ⟨x,hx⟩ := cov y hy
      have pos : 0 < Nat.card {z // f z=y} := Nat.card_pos_iff.mpr ⟨⟨⟨x,hx⟩⟩,inferInstance⟩
      by_cases ht : 0 < Nat.card {b // f (g b)=y}
      · obtain ⟨b,hb⟩ := (Nat.card_pos_iff.mp ht).1
        obtain ⟨z,hz,hne⟩ := dup b
        have two : 1 < Nat.card {x // f x=y} := Finite.one_lt_card_iff_nontrivial.mpr
          ⟨⟨z,hz.trans hb⟩,⟨g b,hb⟩,fun e => hne (congrArg Subtype.val e)⟩
        omega
      omega
    omega
  have w := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => t y)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,sum_fibers f,sum_fibers (fun b => f (g b))] at w
  simpa only [Finset.sum_boole,Nat.cast_id,← Fintype.card_subtype,← Nat.card_eq_fintype_card] using w

variable {C : Type*} [Group C] [Finite C]

theorem cover_deficit (D R : Subgroup C) [hR : R.Normal] (le : R ≤ D)
    (P : ConjClasses C → Prop) (cov : ∀ c, P c → ∃ x : D, ConjClasses.mk x.val=c)
    (hr : Nat.card R=729) (ho : Odd (Nat.card C)) (hn : ¬R ≤ center C) :
    2*Nat.card {c // P c} + 486 ≤ 2*Nat.card D := by
  classical
  let B := {x : R // x.val ∉ center C}
  let g : B → D := fun x => ⟨x.1.val,le x.1.2⟩
  have ig : Function.Injective g := fun a b e => Subtype.ext (Subtype.ext (congrArg D.subtype e))
  have dup (b : B) : ∃ x : D, ConjClasses.mk x.val = ConjClasses.mk (g b).val ∧ x≠g b := by
    have t := b.2
    rw [mem_center_iff] at t
    push Not at t
    obtain ⟨u,hu⟩ := t
    refine ⟨⟨_,le (hR.conj_mem _ b.1.2 u)⟩,mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨u,rfl⟩).symm,?_⟩
    exact fun e => hu (mul_inv_eq_iff_eq_mul.mp (congrArg D.subtype e))
  have aux := deficit_le P (fun x : D => ConjClasses.mk x.val) g ig cov dup
  have ht : (center C).subgroupOf R ≠ ⊤ := fun h => hn fun x hx =>
    (show (⟨x,hx⟩ : R) ∈ (center C).subgroupOf R by rw [h];exact mem_top _)
  have oi := ho.of_dvd_nat R.card_subgroup_dvd_card
  have hz := (Nat.mul_le_mul_right (Nat.card ((center C).subgroupOf R))
    (small_odd oi _ (index_dvd_card _) (one_lt_index_of_ne_top ht))).trans_eq (index_mul_card _)
  have s : Nat.card R = Nat.card ((center C).subgroupOf R) + Nat.card B := by
    rw [← Nat.card_congr (Equiv.sumCompl (fun x : R => x.val ∈ center C)),Nat.card_sum];rfl
  omega

variable {G V : Type*} [Group G] [Group V] [Finite G] [Finite V]

omit [Finite G] in
/-- A kept class has a representative whose image is fixed. This is just
coprime orbit counting on a single conjugacy class downstairs. -/
theorem cover_kept (π : G →* V) (hs : Function.Surjective π) (Q P : Subgroup V) [Q.Normal]
    (hp : Nat.card P=3) (hq : ¬3 ∣ Nat.card Q)
    (c : ConjClasses (Q.comap π)) (h : Kept (Q.comap π) c) :
    ∃ x : (fixed (act Q P).range).comap (π.subgroupComap Q), ConjClasses.mk x.val=c := by
  let C := Q.comap π
  let ρ := π.subgroupComap Q
  let U := (act Q P).range
  obtain ⟨z,rfl⟩ := mk_surjective c
  have pg : IsPGroup 3 U := (IsPGroup.of_card (n:=1) hp).of_surjective (act Q P).rangeRestrict
    (act Q P).rangeRestrict_surjective
  have keep (a : U) : IsConj (a.val (ρ z)) (ρ z) := by
    obtain ⟨_,u,rfl⟩ := a
    obtain ⟨g,hg⟩ := hs u.val
    have t : IsConj ((MulAut.conjNormal g : MulAut C) z) z := mk_eq_mk_iff_isConj.mp (h g)
    obtain ⟨y,hy⟩ := isConj_iff.mp t
    have e : ρ ((MulAut.conjNormal g : MulAut C) z)=act Q P u (ρ z) := by
      apply Subtype.ext
      change π (g*z.val*g⁻¹)=u.val*π z.val*u.val⁻¹
      rw [map_mul,map_mul,map_inv,hg]
    apply isConj_iff.mpr
    refine ⟨ρ y,?_⟩
    simpa only [map_mul,map_inv,e] using congrArg ρ hy
  obtain ⟨x,hx⟩ := invariant_point (by decide +kernel : Nat.Prime 3) pg (fun y => IsConj y (ρ z))
    (fun y hy a => (conj_map _ hy).trans (keep a)) (fun hd => hq (hd.trans (conj_dvd (ρ z))))
  obtain ⟨b,hb⟩ := isConj_iff.mp hx.symm
  obtain ⟨y,hy⟩ := π.subgroupComap_surjective Q hs b
  have hy' : ρ (y*z*y⁻¹)=x.val := by rw [map_mul,map_mul,map_inv,show ρ y=_ from hy];exact hb
  exact ⟨⟨y*z*y⁻¹,show ρ (y*z*y⁻¹) ∈ fixed U by rw [hy'];exact x.2⟩,
    mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨y,rfl⟩).symm⟩
end Kourovka2052
