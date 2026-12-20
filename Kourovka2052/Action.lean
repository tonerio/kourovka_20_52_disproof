module

public import Kourovka2052.Semis

@[expose] public section

noncomputable section
namespace Kourovka2052
open Subgroup ConjClasses MulAction SemidirectProduct
variable {G : Type*} [Group G]

theorem prime_gen {p : ℕ} (hp : p.Prime) (hg : Nat.card G = p) {x : G} (hx : x ≠ 1) (y : G) :
    ∃ n : ℕ, x^n = y := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero (hg.trans_ne hp.ne_zero)
  have ho : orderOf x = p := orderOf_eq_prime_iff.mpr ⟨hg ▸ pow_card_eq_one' (x := x),hx⟩
  have htop : zpowers x = ⊤ := eq_top_of_card_eq _ (by rw [Nat.card_zpowers,ho,hg])
  exact (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr (by rw [htop];exact mem_top _))

def fixed (P : Subgroup (MulAut G)) : Subgroup G where
  carrier := {x | ∀ σ : P, σ.val x = x}
  one_mem' := fun σ => map_one σ.val
  mul_mem' := fun {x y} hx hy σ => by rw [map_mul,hx σ,hy σ]
  inv_mem' := fun {x} hx σ => by rw [map_inv,hx σ]

theorem fixed_lt [Finite G] (P : Subgroup (MulAut G)) (hp : 1 < Nat.card P) :
    Nat.card (fixed P) < Nat.card G := by
  have ht : fixed P ≠ ⊤ := by
    intro he
    apply (P.one_lt_card_iff_ne_bot.mp hp)
    apply bot_unique
    intro a ha
    apply mem_bot.mpr
    exact MulEquiv.ext (fun g => (show g ∈ fixed P by rw [he]; exact mem_top _) ⟨a,ha⟩)
  simpa using card_lt_of_lt (lt_top_iff_ne_top.mpr ht)

theorem fixed_congr [Finite G] {p : ℕ} (hp : p.Prime) (P : Subgroup (MulAut G)) (hP : IsPGroup p P) :
    Nat.card G ≡ Nat.card (fixed P) [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  exact hP.card_modEq_card_fixedPoints G

theorem invariant_point {p : ℕ} (hp : p.Prime) {P : Subgroup (MulAut G)} (hP : IsPGroup p P)
    (S : G → Prop) (hs : ∀ x, S x → ∀ σ : P, S (σ.val x)) (hc : ¬ p ∣ Nat.card {x // S x}) :
    ∃ x : fixed P, S x := by
  have : Fact p.Prime := ⟨hp⟩
  let X : SubMulAction P G := ⟨{x | S x}, fun σ _ hx => hs _ hx σ⟩
  obtain ⟨x,hx⟩ := hP.nonempty_fixed_point_of_prime_not_dvd_card X hc
  exact ⟨⟨x.val,fun σ => congrArg Subtype.val ((mem_fixedPoints.mp hx) σ)⟩,x.property⟩

def tr (x y : G) := {b : G // b * x = y * b}
instance [Finite G] (x y : G) : Finite (tr x y) := by unfold tr; infer_instance

theorem tr_eq {x y : G} (h : IsConj x y) : Nat.card (tr x y) = Nat.card (centralizer ({y} : Set G)) := by
  obtain ⟨b,hb⟩ := isConj_iff.mp h
  have t : b*x = y*b := mul_inv_eq_iff_eq_mul.mp hb
  exact Nat.card_congr {
    toFun := fun a => ⟨a.1*b⁻¹,mem_centralizer_singleton_iff.mpr (by
      have v : b⁻¹*y=x*b⁻¹ := by rw [← hb,← mul_assoc,inv_mul_cancel_left]
      unfold Commute SemiconjBy
      rw [mul_assoc,v,← mul_assoc,a.2,mul_assoc])⟩
    invFun := fun a => ⟨a.1*b,by rw [mul_assoc,t,← mul_assoc,(mem_centralizer_singleton_iff.mp a.2).eq,mul_assoc]⟩
    left_inv := fun _ => Subtype.ext (inv_mul_cancel_right _ _)
    right_inv := fun _ => Subtype.ext (mul_inv_cancel_right _ _) }

theorem conj_dvd [Finite G] (x : G) : Nat.card {y : G // IsConj y x} ∣ Nat.card G := by
  let t : G → {y : G // IsConj y x} := fun a => ⟨a⁻¹*x*a,isConj_iff.mpr ⟨a,by simp [mul_assoc]⟩⟩
  refine ⟨Nat.card (centralizer ({x} : Set G)),fiber_eq t ?_⟩
  intro y
  rw [← tr_eq y.2]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun a => ?_)
  rw [Subtype.ext_iff]
  change a⁻¹*x*a=y.1 ↔ _
  rw [mul_assoc,inv_mul_eq_iff_eq_mul,eq_comm]

def preserved (P : Subgroup (MulAut G)) (c : ConjClasses G) :=
  ∃ x : G, ConjClasses.mk x = c ∧ ∀ a : P, IsConj (a.val x) x

theorem conj_map {x y : G} (e : MulAut G) (h : IsConj x y) : IsConj (e x) (e y) := by
  obtain ⟨a,rfl⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨e a,by rw [map_mul,map_mul,map_inv]⟩

theorem preserved_mk (P : Subgroup (MulAut G)) (x : G) : preserved P (ConjClasses.mk x) ↔
    ∀ a : P, IsConj (a.val x) x := by
  refine ⟨?_,fun h => ⟨x,rfl,h⟩⟩
  rintro ⟨y,he,h⟩ σ
  have t := mk_eq_mk_iff_isConj.mp he
  exact (conj_map _ t.symm).trans ((h σ).trans t)

variable [Finite G]

theorem preserved_eq {p : ℕ} (hp : p.Prime) {P : Subgroup (MulAut G)} (hP : IsPGroup p P)
    (hc : ¬p ∣ Nat.card G) : Nat.card {c // preserved P c} = k (fixed P) := by
  let e : ConjClasses (fixed P) → {c // preserved P c} := fun c =>
    ⟨ConjClasses.map (fixed P).subtype c,by
      obtain ⟨x,rfl⟩ := mk_surjective c
      refine ⟨x,rfl,fun a => ?_⟩
      rw [x.2 a]⟩
  symm
  apply Nat.card_congr
  apply Equiv.ofBijective e
  constructor
  · intro c d he
    obtain ⟨x,rfl⟩ := mk_surjective c
    obtain ⟨y,rfl⟩ := mk_surjective d
    have he' : IsConj (x:G) y := mk_eq_mk_iff_isConj.mp (congrArg Subtype.val he)
    obtain ⟨z,hz⟩ := invariant_point hp hP (fun a => a*x.val=y.val*a) (fun a ha σ => by
      have h := congrArg σ.val ha
      rwa [map_mul,map_mul,x.2 σ,y.2 σ] at h) (by
        change ¬p ∣ Nat.card (tr x.val y.val)
        rw [tr_eq he']; exact fun hd => hc (hd.trans (card_subgroup_dvd_card _)))
    exact mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨z,mul_inv_eq_iff_eq_mul.mpr (Subtype.ext hz)⟩)
  · rintro ⟨c,x,rfl,h⟩
    obtain ⟨y,hy⟩ := invariant_point hp hP (fun y => IsConj y x)
      (fun y hy a => (conj_map _ hy).trans (h a)) (fun hd => hc (hd.trans (conj_dvd x)))
    exact ⟨ConjClasses.mk y, Subtype.ext (mk_eq_mk_iff_isConj.mpr hy)⟩

theorem w_fixed {p : ℕ} (hp : p.Prime) {P : Subgroup (MulAut G)} (hP : Nat.card P = p)
    (hc : ¬p ∣ Nat.card G) (a : P) (ha : a ≠ 1) : w a.val 1 = k (fixed P) * Nat.card G := by
  classical
  let := Fintype.ofFinite G
  rw [← preserved_eq hp (P := P) (IsPGroup.of_card (n := 1) (by rw [pow_one,hP])) hc, ← sum_weight]
  change Nat.card (lifts a.val 1) = _
  rw [← sum_fibers (fun z : lifts a.val 1 => z.1.2)]
  refine Finset.sum_congr rfl ?_
  intro x _
  have aux : Nat.card {z : lifts a.val 1 // z.1.2=x} = Nat.card (tr (a.val x) x) := by
    exact Nat.card_congr {
      toFun := fun z => ⟨z.1.1.1, by obtain ⟨⟨⟨b,t⟩,h⟩,e⟩ := z; change t=x at e;subst t;exact h⟩
      invFun := fun b => ⟨⟨(b.1,x),b.2⟩,rfl⟩
      left_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext rfl z.2.symm))
      right_inv := fun _ => rfl }
  rw [aux]
  split
  · rename_i h; exact tr_eq ((preserved_mk P x).mp h a)
  · rename_i h
    have : IsEmpty (tr (a.val x) x) := by
      refine ⟨fun z => h ((preserved_mk P x).mpr fun b => ?_)⟩
      have hx : IsConj (a.val x) x := isConj_iff.mpr ⟨z.1,mul_inv_eq_iff_eq_mul.mpr z.2⟩
      obtain ⟨n,rfl⟩ := prime_gen hp hP ha b
      induction n with
      | zero => rw [pow_zero]; exact IsConj.refl _
      | succ n ih => rw [pow_succ'];exact (conj_map a.val ih).trans hx
    simp

variable {H : Type*} [Group H] [Finite H]

theorem k_prime_act (φ : H →* MulAut G) {p : ℕ} (hp : p.Prime) (hi : φ.ker.index = p)
    (hc : ¬p ∣ Nat.card G) :
    p * k (G ⋊[φ] H) + k (fixed φ.range) * k φ.ker =
      p * k (fixed φ.range) * k H + k G * k φ.ker := by
  have hP := (range_card φ).trans hi
  have h (x y : H) (hx : x ∉ φ.ker) : w (φ x) (φ y) = k (fixed φ.range) * Nat.card G := by
    have hn : φ.rangeRestrict x ≠ 1 := fun he => hx (congrArg Subtype.val he)
    obtain ⟨n,e⟩ := prime_gen hp hP hn (φ.rangeRestrict y)
    have eq : (φ x)^n = φ y := by simpa using congrArg Subtype.val e
    rw [← eq,w_pow]
    exact w_fixed hp hP hc _ hn
  rw [← hi]
  apply k_kernel
  intro x y _ hxy
  by_cases hx : x ∈ φ.ker
  · rw [w_comm]; exact h y x fun hy => hxy ⟨hx,hy⟩
  exact h x y hx
end Kourovka2052
