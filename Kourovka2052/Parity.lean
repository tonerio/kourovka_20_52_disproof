module

public import Kourovka2052.Prime

@[expose] public section

noncomputable section
namespace Kourovka2052
open Subgroup ConjClasses

private theorem invol_parity {X : Type*} [Finite X] (s : X → X) (hs : Function.Involutive s)
    (a : X) (ha : ∀ x, s x = x ↔ x = a) : Odd (Nat.card X) := by
  classical
  let j := Finite.equivFin X
  let p (x : X) := j x < j (s x)
  let q (x : X) := j (s x) < j x
  let b (x : {x // ¬ p x}) := q x.1
  have ne (x : X) : ¬ p x → ¬ q x → x = a := by
    intro hx hy
    exact (ha x).mp (j.injective (le_antisymm (not_lt.mp hx) (not_lt.mp hy)))
  let e : {x // p x} ≃ {x // b x} := {
    toFun := fun x => ⟨⟨s x, by simpa [p,hs x] using not_lt.mpr (le_of_lt x.2)⟩,
      by change j (s (s x)) < j (s x); rw [hs x]; exact x.2⟩
    invFun := fun x => ⟨s x.1.1, by change j (s x.1.1) < j (s (s x.1.1)); rw [hs]; exact x.2⟩
    left_inv := fun x => Subtype.ext (hs x.1)
    right_inv := fun x => Subtype.ext (Subtype.ext (hs x.1.1)) }
  have : Nonempty {x // ¬ b x} := ⟨⟨⟨a,by simp [p,(ha a).mpr rfl]⟩,by simp [b,q,(ha a).mpr rfl]⟩⟩
  have : Subsingleton {x // ¬ b x} := ⟨fun x y => Subtype.ext (Subtype.ext
    ((ne _ x.1.2 x.2).trans (ne _ y.1.2 y.2).symm))⟩
  rw [← Nat.card_congr (Equiv.sumCompl p), Nat.card_sum, ← Nat.card_congr (Equiv.sumCompl b),
    Nat.card_sum, Nat.card_unique (α := {x // ¬ b x}), ← Nat.card_congr e]
  exact ⟨Nat.card {x // p x}, by rw [two_mul,add_assoc]⟩

variable {G : Type*} [Group G]

def invClass (c : ConjClasses G) : ConjClasses G :=
  Quotient.liftOn c (fun x => ConjClasses.mk x⁻¹) (by
    intro x y h
    obtain ⟨b,hb⟩ := isConj_iff.mp (show IsConj x y from h)
    subst y
    exact mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨b,by simp [mul_assoc]⟩))

theorem invClass_inv (c : ConjClasses G) : invClass (invClass c) = c := by
  obtain ⟨x,rfl⟩ := mk_surjective c
  change ConjClasses.mk (x⁻¹)⁻¹ = _
  rw [inv_inv]

theorem invClass_fixed (ho : Odd (Nat.card G)) (c : ConjClasses G) :
    invClass c = c ↔ c = ConjClasses.mk 1 := by
  refine ⟨?_,fun e => by rw [e]; change ConjClasses.mk (1:G)⁻¹ = _; rw [inv_one]⟩
  obtain ⟨x,rfl⟩ := mk_surjective c
  intro e
  obtain ⟨b,hb⟩ := isConj_iff.mp (mk_eq_mk_iff_isConj.mp e.symm)
  change b*x*b⁻¹ = x⁻¹ at hb
  have ht : Commute (b^2) x := by
    apply mul_inv_eq_iff_eq_mul.mp
    rw [sq,mul_inv_rev]
    calc
      _ = b*(b*x*b⁻¹)*b⁻¹ := by simp only [mul_assoc]
      _ = x := by rw [hb,show b*x⁻¹*b⁻¹ = (b*x*b⁻¹)⁻¹ by simp [mul_assoc],hb,inv_inv]
  obtain ⟨r,hr⟩ := ho
  have e1 := pow_card_eq_one' (x := b)
  rw [hr,pow_succ,pow_mul] at e1
  have hbc := (ht.pow_left r).inv_left
  rw [inv_eq_of_mul_eq_one_right e1] at hbc
  rw [hbc.eq,mul_inv_cancel_right] at hb
  have e2 := pow_card_eq_one' (x := x)
  rw [hr,pow_succ,pow_mul,show x^2 = 1 by rw [sq]; exact (congrArg (x * ·) hb).trans (mul_inv_cancel _),one_pow,one_mul] at e2
  rw [e2]

variable [Finite G]

theorem odd_k (ho : Odd (Nat.card G)) : Odd (k G) :=
  invol_parity invClass invClass_inv (ConjClasses.mk (1:G)) (invClass_fixed ho)

theorem odd_f (ho : Odd (Nat.card G)) (H : Subgroup G) (hi : 1 < H.index) : Odd (f H) := by
  have incl (c : ConjClasses H) (h : Stable H c) : Stable H (invClass c) := by
    obtain ⟨x,rfl,y,hy,w⟩ := h
    exact ⟨x⁻¹,rfl,y,hy,w.inv_right⟩
  let s : {c // Stable H c} → {c // Stable H c} := fun c => ⟨invClass c.1, incl _ c.2⟩
  have hn : Stable H (ConjClasses.mk 1) := (stable_iff H 1).mpr fun h => by
    have eq : H = ⊤ := top_unique fun g _ => h (mem_centralizer_singleton_iff.mpr (by simp))
    exact hi.ne' (index_eq_one.mpr eq)
  exact invol_parity s (fun c => Subtype.ext (invClass_inv c.1)) ⟨_,hn⟩
    (fun c => by rw [Subtype.ext_iff,Subtype.ext_iff]; exact invClass_fixed (ho.of_dvd_nat H.card_subgroup_dvd_card) c.1)
end Kourovka2052
