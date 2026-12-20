module

public import Kourovka2052.Sections

@[expose] public section

/-! Prime-index formula by counting commuting pairs; no splitting or characters. -/
noncomputable section
namespace Kourovka2052
open Subgroup hiding mk
open ConjClasses
local notation "mk" => ConjClasses.mk
variable {G : Type*} [Group G]

/-- The commuting pairs with first component in a given class form a torsor in cardinality. -/
def Slice {G : Type*} [Group G] (c : ConjClasses G) := {z : pairs G // mk z.1.1 = c}
instance [Finite G] (c : ConjClasses G) : Finite (Slice c) := by unfold Slice; infer_instance

private theorem slice_equi (c : ConjClasses G) (a : G) (ha : mk a = c) :
    Nonempty (G ≃ Slice c) := by
  classical
  have aux (x : G) (h : mk x = c) : ∃ b, b * a * b⁻¹ = x :=
    isConj_iff.mp (mk_eq_mk_iff_isConj.mp (ha.trans h.symm))
  choose b hb using aux
  let f : G → Slice c := fun g =>
    let x := g*a*g⁻¹
    have h : mk x = c := (mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g,rfl⟩)).symm.trans ha
    ⟨⟨(x, g*(b x h)⁻¹), by
      change x * (g*(b x h)⁻¹) = (g*(b x h)⁻¹) * x
      have w : (b x h)⁻¹*x = a*(b x h)⁻¹ := by
        calc
          _ = (b x h)⁻¹*(b x h*a*(b x h)⁻¹) := congrArg _ (hb x h).symm
          _ = _ := by rw [← mul_assoc, inv_mul_cancel_left]
      rw [mul_assoc g _ x,w,← mul_assoc,← mul_assoc]
      simp [x,mul_assoc]⟩,h⟩
  let r : Slice c → G := fun z => z.1.1.2 * b z.1.1.1 z.2
  have hf (z : Slice c) : r z * a * (r z)⁻¹ = z.1.1.1 := by
    obtain ⟨⟨⟨x,y⟩,h⟩,hx⟩ := z
    change y*b x hx*a*(y*b x hx)⁻¹ = x
    change x*y=y*x at h
    rw [mul_inv_rev, mul_assoc y, ← mul_assoc, mul_assoc y, hb x hx, ← h,mul_inv_cancel_right]
  exact ⟨⟨f,r,fun g => inv_mul_cancel_right _ _,fun z => by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · exact hf z
    · change r z * (b (r z*a*(r z)⁻¹) _)⁻¹ = z.1.1.2
      have e : ∀ h, b (r z*a*(r z)⁻¹) h = b z.1.1.1 z.2 := by
        have hz := hf z
        generalize r z*a*(r z)⁻¹ = x at hz ⊢
        subst x; intro; rfl
      rw [e]; exact mul_inv_cancel_right _ _⟩⟩

theorem slice_card (c : ConjClasses G) : Nat.card (Slice c) = Nat.card G := by
  obtain ⟨a,ha⟩ := mk_surjective c
  exact (Nat.card_congr (slice_equi c a ha).some).symm

theorem sum_weight [Finite G] [Fintype G] (P : ConjClasses G → Prop) [DecidablePred P] :
    (∑ x : G, if P (mk x) then Nat.card (centralizer ({x} : Set G)) else 0) =
    Nat.card {c // P c} * Nat.card G := by
  classical
  let X := {z : pairs G // P (mk z.1.1)}
  let F : X → {c // P c} := fun z => ⟨mk z.1.1.1,z.2⟩
  have hf (c : {c // P c}) : Nat.card {z // F z = c} = Nat.card G := by
    rw [← slice_card c.val]
    exact Nat.card_congr {
      toFun := fun z => ⟨z.1.1,congrArg Subtype.val z.2⟩
      invFun := fun z => ⟨⟨z.1, z.2.symm ▸ c.2⟩, Subtype.ext z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← fiber_eq F hf, ← sum_fibers (fun z : X => z.1.1.1)]
  refine Finset.sum_congr rfl ?_
  intro x _
  split
  · rename_i hx
    refine Nat.card_congr {
      toFun := fun y => ⟨⟨⟨(x,y.1),(mem_centralizer_singleton_iff.mp y.2).symm⟩,hx⟩,rfl⟩
      invFun := fun z => ⟨z.1.1.1.2, mem_centralizer_singleton_iff.mpr (congrArg (fun t => z.1.1.1.2*t) z.2.symm |>.trans
        (z.1.1.2.symm.eq.trans (congrArg (fun t => t*z.1.1.1.2) z.2)))⟩
      left_inv := fun _ => rfl
      right_inv := ?_ }
    exact fun z => Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext z.2.symm rfl)))
  · rename_i hx
    have : IsEmpty {z : X // z.1.1.1 = x} := ⟨fun z => hx (by rw [← z.2]; exact z.1.2)⟩
    simp

/-- The stable classes, detected using one commuting lift outside the subgroup. -/
def Stable (H : Subgroup G) (c : ConjClasses H) : Prop :=
  ∃ x : H, mk x = c ∧ ∃ g : G, g ∉ H ∧ Commute g (x:G)

def f (H : Subgroup G) := Nat.card {c // Stable H c}

theorem stable_iff (H : Subgroup G) (x : H) : Stable H (mk x) ↔
    ¬ centralizer ({(x:G)} : Set G) ≤ H := by
  constructor
  · rintro ⟨y,e,g,hg,h⟩ le
    obtain ⟨b,hb⟩ := isConj_iff.mp (mk_eq_mk_iff_isConj.mp e)
    subst x
    have hn := le (show (b:G)*g*(b:G)⁻¹ ∈ centralizer ({((b*y*b⁻¹:H):G)} : Set G) from by
      rw [mem_centralizer_singleton_iff,Commute,SemiconjBy,coe_mul,coe_mul,coe_inv]
      simp only [mul_assoc,inv_mul_cancel_left]
      rw [← mul_assoc g, h.eq,mul_assoc])
    exact hg ((H.mul_mem_cancel_left b.2).mp ((H.mul_mem_cancel_right (H.inv_mem b.2)).mp hn))
  · intro h
    obtain ⟨g,hg,hg'⟩ := Set.not_subset.mp h
    exact ⟨x,rfl,g,hg',mem_centralizer_singleton_iff.mp hg⟩

variable [Finite G]

theorem f_bounds (H : Subgroup G) (hH : 1 < H.index) : 1 ≤ f H ∧ f H ≤ k H := by
  constructor
  · have : Nonempty {c // Stable H c} := ⟨⟨mk 1, (stable_iff H 1).mpr fun h => by
      have eq : H = ⊤ := top_unique fun g _ => h (mem_centralizer_singleton_iff.mpr (by simp))
      exact hH.ne' (index_eq_one.mpr eq)⟩⟩
    exact Nat.card_pos
  · exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem cross_sum (H : Subgroup G) [Fintype G] [Fintype H] :
    (∑ x : G, Nat.card ((centralizer ({x} : Set G)).subgroupOf H)) =
      ∑ y : H, Nat.card (centralizer ({(y:G)} : Set G)) := by
  rw [← Nat.card_sigma, ← Nat.card_sigma]
  exact Nat.card_congr {
    toFun := fun ⟨x,⟨y,h⟩⟩ => ⟨y,⟨x,mem_centralizer_singleton_iff.mpr
      (mem_centralizer_singleton_iff.mp (mem_subgroupOf.mp h)).symm⟩⟩
    invFun := fun ⟨y,⟨x,h⟩⟩ => ⟨x,⟨y,mem_subgroupOf.mpr (mem_centralizer_singleton_iff.mpr
      (mem_centralizer_singleton_iff.mp h).symm)⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

omit [Finite G] in
theorem cen_in (H : Subgroup G) (x : H) :
    Nat.card ((centralizer ({(x:G)} : Set G)).subgroupOf H) = Nat.card (centralizer ({x} : Set H)) := by
  refine Nat.card_congr (Equiv.subtypeEquivRight ?_)
  intro y
  simp only [mem_subgroupOf,mem_centralizer_singleton_iff,Commute,SemiconjBy,← Subgroup.coe_mul,SetLike.coe_eq_coe]

omit [Finite G] in
theorem cen_mul (H C : Subgroup G) : H.relIndex C * Nat.card (C.subgroupOf H) = Nat.card C := by
  have a : Nat.card (C.subgroupOf H) = Nat.card (H ⊓ C : Subgroup G) := by
    rw [← inf_subgroupOf_left]
    exact Nat.card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv
  rw [a, ← Nat.card_congr (subgroupOfEquivOfLe (show H ⊓ C ≤ C from inf_le_right)).toEquiv,
    inf_subgroupOf_right]
  exact index_mul_card _

theorem prime_formula (H : Subgroup G) [H.Normal] {p : ℕ} (hp : p.Prime) (hi : H.index = p) :
    p * k G + f H = k H + p^2 * f H := by
  classical
  let := Fintype.ofFinite G
  let c (x : G) := centralizer ({x} : Set G)
  let d (x : G) := Nat.card ((c x).subgroupOf H)
  have rel (x : G) (h : ¬ c x ≤ H) : H.relIndex (c x) = p := by
    have t := relIndex_dvd_index_of_normal H (c x)
    rw [hi] at t
    exact (hp.eq_one_or_self_of_dvd _ t).resolve_left (mt relIndex_eq_one.mp h)
  have w (x : H) : Nat.card (c x) + (if Stable H (mk x) then Nat.card (centralizer ({x} : Set H)) else 0) =
      Nat.card (centralizer ({x} : Set H)) + p * (if Stable H (mk x) then Nat.card (centralizer ({x} : Set H)) else 0) := by
    have h := cen_mul H (c x)
    unfold c at *
    rw [cen_in] at h
    split
    · rename_i hx; rw [rel x ((stable_iff H x).mp hx)] at h; omega
    · rename_i hx; rw [relIndex_eq_one.mpr (not_not.mp (mt (stable_iff H x).mpr hx))] at h; omega
  have m := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => w x)
  simp only [c,Finset.sum_add_distrib,← Finset.mul_sum,sum_weight,sum_centralizer] at m
  unfold f
  have din : (∑ x : H, d x) = k H * Nat.card H := by simp only [d,c,cen_in,sum_centralizer]
  have dout (x : {x : G // x ∉ H}) : Nat.card (c x) = p*d x := by
    have he := cen_mul H (c x)
    rw [rel x (fun h => x.2 (h (mem_centralizer_singleton_iff.mpr rfl)))] at he
    exact he.symm
  have sd : (∑ x : H, d x) + (∑ x : {x : G // x ∉ H}, d x) = ∑ x : H, Nat.card (c x) := by
    rw [← show (∑ x : G, d x) = ∑ x : H, Nat.card (c x) from cross_sum H]
    exact Fintype.sum_subtype_add_sum_subtype (· ∈ H) d
  have sc : (∑ x : H, Nat.card (c x)) + p * (∑ x : {x : G // x ∉ H}, d x) = k G * Nat.card G := by
    rw [Finset.mul_sum, ← sum_centralizer]
    simp_rw [← dout]
    exact Fintype.sum_subtype_add_sum_subtype (· ∈ H) (fun x => Nat.card (c x))
  unfold c at sd sc
  rw [din] at sd
  have e := H.index_mul_card
  rw [hi] at e
  rw [← e] at sc
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card H from Nat.card_pos)
  nlinarith only [sc,sd,m,congrArg (p * ·) sd,congrArg (p * ·) m]
end Kourovka2052
