module

public import Kourovka2052.Free

@[expose] public section

/-! Coprime abelian kernels. A commuting pair in the complement has precisely
`|A| * |C_A(x,y)|` commuting lifts. Swapping the two sums gives the full
stabilizer formula, with no character-theory assumptions. -/
noncomputable section
namespace Kourovka2052
open Subgroup SemidirectProduct MulAction
variable {A H : Type*} [Group A] [Group H]

private theorem mlc [IsMulCommutative A] (x y z : A) : x*(y*z)=y*(x*z) := by
  rw [← mul_assoc,mul_comm' x,mul_assoc]

/-- The difference homomorphism. -/
def diff [IsMulCommutative A] (σ : MulAut A) : A →* A where
  toFun x := x * (σ x)⁻¹
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul,mul_inv_rev]
    simp only [mul_assoc,mul_comm',mlc]

variable [IsMulCommutative A]

theorem diff_ker (σ : MulAut A) {x : A} : x ∈ (diff σ).ker ↔ σ x = x := by
  change x*(σ x)⁻¹ = 1 ↔ _
  rw [mul_inv_eq_one,eq_comm]

theorem diff_comm {σ τ : MulAut A} (h : Commute σ τ) (x : A) :
    diff σ (diff τ x) = diff τ (diff σ x) := by
  change x*(τ x)⁻¹*(σ (x*(τ x)⁻¹))⁻¹ = x*(σ x)⁻¹*(τ (x*(σ x)⁻¹))⁻¹
  rw [map_mul,map_inv,map_mul,map_inv,show σ (τ x) = τ (σ x) from DFunLike.congr_fun h.eq x,
    mul_inv_rev,mul_inv_rev,inv_inv]
  simp only [mul_assoc,mul_comm',mlc]

theorem pair_diff (σ τ : MulAut A) (x y : A) : x*σ y = y*τ x ↔ diff τ x = diff σ y := by
  change _ ↔ x*(τ x)⁻¹ = y*(σ y)⁻¹
  rw [mul_inv_eq_iff_eq_mul,mul_assoc,mul_comm' (σ y)⁻¹,← mul_assoc,eq_comm (a := x),mul_inv_eq_iff_eq_mul,eq_comm (a := y * τ x)]

variable [Finite A]

omit [Finite A] in
theorem split_diff {σ : MulAut A} {m : ℕ} (hs : σ^m = 1) (hc : (Nat.card A).Coprime m) :
    Disjoint (diff σ).range (diff σ).ker := by
  rw [disjoint_def]
  rintro x ⟨y,hy⟩ hx
  have h := (diff_ker σ).mp hx
  have e : ∀ i : ℕ, x^i * (σ^i) y = y := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',pow_succ',MulAut.mul_apply,mul_assoc,show x^i * σ ((σ^i) y) = σ y by
        simpa only [map_mul,map_pow,h] using congrArg σ ih]
      exact mul_inv_eq_iff_eq_mul.mp (show y*(σ y)⁻¹=x from hy) |>.symm
  apply (powCoprime hc).injective
  rw [powCoprime_apply,powCoprime_apply,one_pow]
  have a := e m
  rw [hs,MulAut.one_apply] at a
  exact mul_right_cancel (a.trans (one_mul y).symm)

omit [IsMulCommutative A] [Finite A] in
theorem prod_inj {R D : Subgroup A} (h : Disjoint R D) :
    Function.Injective (fun z : R × D => (z.1:A)*(z.2:A)) := by
  rintro ⟨r,d⟩ ⟨r',d'⟩ e
  change r.val*d.val=r'.val*d'.val at e
  have t : r'.val⁻¹*r.val = d'.val*d.val⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul,← mul_assoc,← e,mul_inv_cancel_right]
  have er := disjoint_def.mp h (R.mul_mem (R.inv_mem r'.2) r.2) (show r'.val⁻¹*r.val ∈ D by
    rw [t];exact D.mul_mem d'.2 (D.inv_mem d.2))
  have v := inv_mul_eq_one.mp er
  exact Prod.ext (Subtype.ext v.symm) (Subtype.ext (mul_left_cancel (by rwa [v] at e : r.val*d.val=r.val*d'.val)))

theorem split_prod {σ : MulAut A} {m : ℕ} (hs : σ^m = 1) (hc : (Nat.card A).Coprime m) :
    Function.Bijective (fun z : (diff σ).range × (diff σ).ker => (z.1:A)*(z.2:A)) :=
  (prod_inj (split_diff hs hc)).bijective_of_nat_card_le (by rw [Nat.card_prod,rc_mul])

theorem w_abelian {σ τ : MulAut A} (h : Commute σ τ) {m : ℕ} (hs : σ^m = 1)
    (hc : (Nat.card A).Coprime m) : w σ τ = Nat.card A * Nat.card ((diff σ).ker ⊓ (diff τ).ker : Subgroup A) := by
  let R := (diff σ).range
  let D := (diff σ).ker
  let C := D ⊓ (diff τ).ker
  choose t ht using fun r : R => (MonoidHom.mem_range.mp r.2)
  let E : (R × D) × C → lifts σ τ := fun ⟨⟨r,d⟩,c⟩ =>
    ⟨(r.val*c.val,diff τ (t r)*d.val),(pair_diff ..).mpr (by
      rw [map_mul,map_mul,show diff τ c.val = 1 from c.2.2,show diff σ d.val = 1 from d.2,
        diff_comm h,ht])⟩
  have he : Function.Bijective E := by
    constructor
    · rintro ⟨⟨r,d⟩,c⟩ ⟨⟨r',d'⟩,c'⟩ e
      have h1 : r.val*c.val = r'.val*c'.val := congrArg (fun x : lifts σ τ => x.1.1) e
      have ee := (split_prod hs hc).1 (a₁ := (r,⟨c.val,c.2.1⟩)) (a₂ := (r',⟨c'.val,c'.2.1⟩)) h1
      have er : r=r' := congrArg Prod.fst ee
      subst r'
      have h2 : diff τ (t r)*d.val=diff τ (t r)*d'.val := congrArg (fun x : lifts σ τ => x.1.2) e
      exact Prod.ext (Prod.ext rfl (Subtype.ext (mul_left_cancel h2))) (Subtype.ext (mul_left_cancel h1))
    · rintro ⟨⟨x,y⟩,hxy⟩
      obtain ⟨⟨r,d⟩,er⟩ := (split_prod hs hc).2 x
      change r.val*d.val=x at er; subst x
      have e := (pair_diff σ τ _ _).mp (show r.val*d.val*σ y=y*τ (r.val*d.val) from hxy)
      rw [map_mul] at e
      have h5 : diff τ d.val ∈ D := by
        change diff σ (diff τ d.val) = 1
        rw [diff_comm h,show diff σ d.val=1 from d.2,map_one]
      have h6 : diff τ d.val ∈ R := by
        have w : diff τ r.val ∈ R := ⟨diff τ (t r),by rw [diff_comm h,ht]⟩
        exact (R.mul_mem_cancel_left w).mp (by rw [e];exact ⟨y,rfl⟩)
      have hh := disjoint_def.mp (split_diff hs hc) h6 h5
      rw [hh,mul_one] at e
      have hy : (diff τ (t r))⁻¹*y ∈ D := by
        change diff σ _ = 1
        rw [map_mul,map_inv,diff_comm h,ht,e,inv_mul_cancel]
      exact ⟨((r,⟨_,hy⟩),⟨d.val,d.2,hh⟩),Subtype.ext (Prod.ext rfl (mul_inv_cancel_left _ _))⟩
  have ecard := Nat.card_congr (Equiv.ofBijective E he)
  rw [Nat.card_prod,Nat.card_prod,rc_mul] at ecard
  exact ecard.symm

omit [IsMulCommutative A] [Finite A] in
def stab (φ : H →* MulAut A) (a : A) : Subgroup H where
  carrier := {x | φ x a=a}
  one_mem' := by change φ 1 a = a; rw [map_one]; rfl
  mul_mem' := fun {x y} hx hy => by rw [Set.mem_ofPred_eq,map_mul,MulAut.mul_apply,show φ y a=a from hy];exact hx
  inv_mem' := fun {x} hx => by
    change φ x⁻¹ a=a
    rw [map_inv];apply (φ x).injective
    rw [show φ x ((φ x)⁻¹ a)=a from (φ x).apply_symm_apply a];exact (show φ x a=a from hx).symm

variable [Finite H]

theorem stab_sum [Fintype A] (φ : H →* MulAut A) (hc : (Nat.card A).Coprime (Nat.card H)) :
    (∑ a : A, k (stab φ a)*Nat.card (stab φ a)) = k (A ⋊[φ] H) * Nat.card H := by
  classical
  let := Fintype.ofFinite (pairs H)
  let P := fun (z : pairs H) (a : A) => z.1.1 ∈ stab φ a ∧ z.1.2 ∈ stab φ a
  have e (z : pairs H) : w (φ z.1.1) (φ z.1.2) = Nat.card A * Nat.card {a : A // P z a} := by
    rw [w_abelian (z.2.map φ) (by rw [← map_pow,pow_card_eq_one',map_one]) hc]
    exact congrArg (Nat.card A * ·) (Nat.card_congr (Equiv.subtypeEquivRight fun a =>
      and_congr (diff_ker _) (diff_ker _)))
  have hw := semis_sum φ
  simp_rw [e,← Finset.mul_sum] at hw
  have hs : ∑ z : pairs H, Nat.card {a : A // P z a} = ∑ a : A, k (stab φ a)*Nat.card (stab φ a) := by
    simp_rw [← pair_sub_card]
    rw [← Nat.card_sigma,← Nat.card_sigma]
    exact Nat.card_congr {
      toFun := fun ⟨z,⟨a,h⟩⟩ => ⟨a,⟨z,h⟩⟩
      invFun := fun ⟨a,⟨z,h⟩⟩ => ⟨z,⟨a,h⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [hs] at hw
  apply Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card A from Nat.card_pos)
  exact hw.trans (by ring)
end Kourovka2052
