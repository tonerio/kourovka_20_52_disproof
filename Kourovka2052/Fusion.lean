module

public import Kourovka2052.Nine

@[expose] public section

noncomputable section
namespace Kourovka2052
open Subgroup ConjClasses
variable {G : Type*} [Group G] [Finite G]

theorem class_index (x : G) : Nat.card {y : G // IsConj y x} = (centralizer ({x} : Set G)).index := by
  let t : G → {y : G // IsConj y x} := fun a => ⟨a⁻¹*x*a,isConj_iff.mpr ⟨a,by simp [mul_assoc]⟩⟩
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card (centralizer ({x} : Set G)) from Nat.card_pos)
  rw [index_mul_card]
  symm
  apply fiber_eq t
  intro y
  rw [← tr_eq y.2]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun a => ?_)
  rw [Subtype.ext_iff]
  change a⁻¹*x*a=y.1 ↔ _
  rw [mul_assoc,inv_mul_eq_iff_eq_mul,eq_comm]

theorem fusion_bound {X : Type*} [Finite X] (v : X → G) (iv : Function.Injective v)
    (P : ConjClasses G → Prop) (hv : ∀ x, P (ConjClasses.mk (v x))) (hp : P (ConjClasses.mk 1))
    {m : ℕ} (h : ∀ x, (centralizer ({v x} : Set G)).index ≤ m) :
    Nat.card X + (m-1) ≤ Nat.card {c // P c} * m := by
  classical
  let Y := {c // P c}
  let := Fintype.ofFinite Y
  let := Classical.typeDecidableEq Y
  let t : X → Y := fun x => ⟨_,hv x⟩
  let z : Y := ⟨_,hp⟩
  have hw (y : Y) : Nat.card {x // t x=y} + (if y=z then m-1 else 0) ≤ m := by
    by_cases ne : Nonempty {x // t x=y}
    · obtain ⟨b,hb⟩ := ne
      have l : Nat.card {x // t x=y} ≤ Nat.card {a // IsConj a (v b)} := by
        let f : {x // t x=y} → {a // IsConj a (v b)} := fun x => ⟨v x.1,mk_eq_mk_iff_isConj.mp
          (congrArg Subtype.val (x.2.trans hb.symm))⟩
        exact Nat.card_le_card_of_injective f fun x w he => Subtype.ext (iv (congrArg Subtype.val he))
      rw [class_index] at l
      split
      · rename_i e
        have a : IsConj (v b) 1 := mk_eq_mk_iff_isConj.mp (congrArg Subtype.val (hb.trans e))
        obtain ⟨g,hg⟩ := isConj_iff.mp a.symm
        simp at hg
        have eq : centralizer ({v b} : Set G) = ⊤ := top_unique fun x _ => mem_centralizer_singleton_iff.mpr
          (by rw [← hg];simp)
        have t1 := h b;rw [eq,index_top] at l t1;omega
      · exact (add_zero _).trans_le (l.trans (h b))
    have : IsEmpty {x // t x=y} := not_nonempty_iff.mp ne
    simp; split <;> omega
  have w := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hw y)
  simp only [Finset.sum_add_distrib,sum_fibers,Finset.sum_const,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,smul_eq_mul,Finset.card_univ,← Nat.card_eq_fintype_card] at w
  exact w

omit [Finite G] in
theorem cyclic_restrict (A B : Subgroup G) [B.Normal] [IsCyclic (G ⧸ B)] :
    IsCyclic (A ⧸ B.subgroupOf A) := by
  let π := (QuotientGroup.mk' B).comp A.subtype
  have e : B.subgroupOf A=π.ker := by ext a;exact (QuotientGroup.eq_one_iff a.val).symm
  exact ((QuotientGroup.quotientMulEquivOfEq e).trans (QuotientGroup.quotientKerEquivRange π)).isCyclic.mpr inferInstance

theorem rel_num (A B : Subgroup G) : (A.subgroupOf B).index = (A ⊓ B).index/B.index := by
  rw [← relIndex_mul_index (show A ⊓ B ≤ B from inf_le_right),inf_relIndex_right,
    Nat.mul_div_cancel _ (Nat.pos_of_ne_zero index_ne_zero_of_finite)];rfl

theorem fuse_AB (A B : Subgroup G) [A.Normal] [B.Normal] (ia : A.index=3) (ib : B.index=9)
    (id : (A ⊓ B).index=27) [IsMulCommutative (B.subgroupOf A)] :
    fixK (B.subgroupOf A) + 2 ≤ fixK B * 3 := by
  let T := B.subgroupOf A
  let Z := (center A).subgroupOf T
  let v : Z → B := fun x => ⟨x.val.val.val,x.val.2⟩
  have iv : Function.Injective v := fun x y h => Subtype.ext (Subtype.ext (Subtype.ext (congrArg B.subtype h)))
  have hl : ¬B ≤ A := by
    intro le
    rw [inf_eq_right.mpr le,ib] at id;omega
  have ts := sup_prime A (by rw [ia];decide +kernel) hl
  have c (x : Z) : A ≤ centralizer ({(v x).val} : Set G) := fun y hy =>
    mem_centralizer_singleton_iff.mpr (congrArg A.subtype (mem_center_iff.mp x.2 ⟨y,hy⟩))
  have t (x : Z) : Kept B (ConjClasses.mk (v x)) := by
    rw [kept_iff,sup_comm];exact top_unique (ts ▸ sup_le_sup_right (c x) B)
  have b (x : Z) : (centralizer ({v x} : Set B)).index ≤ 3 := by
    have le : A.subgroupOf B ≤ centralizer ({v x} : Set B) := fun y hy =>
      mem_centralizer_singleton_iff.mpr (Subtype.ext (mem_centralizer_singleton_iff.mp (c x hy)))
    have h := index_dvd_of_le le
    rw [rel_num,id,ib] at h
    exact Nat.le_of_dvd (by decide +kernel) h
  rw [fixK_ab]
  exact fusion_bound v iv (Kept B) t (kept_zero B) b
end Kourovka2052
