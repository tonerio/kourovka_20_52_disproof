module

public import Kourovka2052.Program

@[expose] public section

/-! A local power-map certificate. No enumeration of groups of order 31^3
and no classification of their possible actions by groups of order nine. -/
noncomputable section
namespace Kourovka2052
open Subgroup MulAction ConjClasses
open scoped Pointwise
variable {G : Type*} [Group G]

def cpow (n : ℕ) (c : ConjClasses G) : ConjClasses G :=
  Quotient.liftOn c (fun x => ConjClasses.mk (x^n)) (by
    intro x y h;exact mk_eq_mk_iff_isConj.mpr (IsConj.pow n h))

theorem cpow_iter (n i : ℕ) (x : G) : (cpow n)^[i] (ConjClasses.mk x) = ConjClasses.mk (x^(n^i)) := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply',ih,pow_succ, pow_mul];rfl

theorem fixmod {X : Type*} [Finite X] (f : X → X) {p : ℕ} (hp : p.Prime)
    (h : ∀ x, f^[p] x=x) : Nat.card X ≡ Nat.card {x // f x=x} [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  let e : Equiv.Perm X := ⟨f,f^[n],fun x => by rw [← Function.iterate_succ_apply,← hn,h],
    fun x => by rw [← Function.iterate_succ_apply' f n x,← hn,h]⟩
  have he : e^p=1 := Equiv.ext (fun x => by rw [Equiv.Perm.coe_pow];exact h x)
  have hd := orderOf_dvd_iff_pow_eq_one.mpr he
  have pg : IsPGroup p (zpowers e) := by
    apply IsPGroup.iff_card.mpr
    rw [Nat.card_zpowers]
    exact (hp.eq_one_or_self_of_dvd _ hd).elim (fun t => ⟨0,by rw [t,pow_zero]⟩) (fun t => ⟨1,by rw [t,pow_one]⟩)
  have eq : fixedPoints (zpowers e) X = {x | f x=x} := by
    ext x; constructor
    · intro hx;exact mem_fixedPoints.mp hx ⟨e,mem_zpowers _⟩
    · intro hx;apply mem_fixedPoints.mpr
      rintro ⟨a,ha⟩
      obtain ⟨i,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr ha)
      change (e^i) x=x
      rw [Equiv.Perm.coe_pow]; exact Function.iterate_fixed (show e x=x from hx) _
  have := pg.card_modEq_card_fixedPoints X
  rw [eq] at this;exact this

theorem pow_fixed {n d r : ℕ} (h : Nat.card G=n) (hr : (d^r) % n = 1) (hn : 1<n)
    (ht : r ∣ n+1) (x : G) (hx : IsConj x (x^d)) : x^d=x := by
  obtain ⟨b,hb⟩ := isConj_iff.mp hx
  have eq (i : ℕ) : b^i*x*(b^i)⁻¹ = x^(d^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        _ = MulAut.conj b (b^i*x*(b^i)⁻¹) := by rw [pow_succ',MulAut.conj_apply,mul_inv_rev];simp [mul_assoc]
        _ = _ := by rw [ih,map_pow,MulAut.conj_apply,hb,← pow_mul,pow_succ']
  have h1 := eq (n+1)
  rw [pow_succ,show b^n=1 from h ▸ pow_card_eq_one',one_mul,hb] at h1
  have m : d^(n+1) ≡ 1 [MOD n] := by
    obtain ⟨u,hu⟩ := ht
    rw [hu,pow_mul]
    have hm : d^r ≡ 1 [MOD n] := Eq.trans hr (Nat.mod_eq_of_lt hn).symm
    simpa using hm.pow u
  exact h1.trans ((pow_eq_pow_of_modEq m (show x^n=1 from h ▸ pow_card_eq_one')).trans (pow_one _))

variable [Finite G]

theorem syl_rep {p : ℕ} (hp : p.Prime) (P : Sylow p G) (x : G) {a : ℕ} (he : x^(p^a)=1) :
    ∃ y : P.1, IsConj x y.val := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_iff_pow_eq_one.mpr he)
  have pg : IsPGroup p (zpowers x) := IsPGroup.of_card (by rw [Nat.card_zpowers];exact hi)
  obtain ⟨Q,hQ⟩ := pg.exists_le_sylow
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G Q P
  subst P
  exact ⟨⟨g*x*g⁻¹,Subgroup.smul_mem_pointwise_smul x (MulAut.conj g) Q.1 (hQ (mem_zpowers _))⟩,isConj_iff.mpr ⟨g,rfl⟩⟩

theorem m268119 : Excluded 268119 := by
  intro G _ _ _ ho he hk
  obtain ⟨hp,nh,Q,hQ,cq,iq⟩ := pre_ok ho he (Or.inr hk) (q:=31) (e:=3) (h:=9) (by decide +kernel)
  obtain ⟨B,hB⟩ := exists_right_complement'_of_coprime (N := Q) (by rw [cq,iq];decide +kernel)
  have cb : Nat.card B = 9 := hB.symm.index_eq_card.symm.trans iq
  have : Fact (Nat.Prime 3) := ⟨by decide +kernel⟩
  have : IsMulCommutative B := small_ab (p:=3) (by decide +kernel) (Or.inr cb)
  have : IsMulCommutative (G ⧸ Q) := small_ab (p:=3) (by decide +kernel) (Or.inr iq)
  let F := cpow (G:=G) 10945
  have f5 : ∀ c, F^[5] c=c := by
    intro c;obtain ⟨x,rfl⟩ := mk_surjective c
    rw [show F=cpow _ from rfl,cpow_iter]
    exact congrArg ConjClasses.mk ((pow_eq_pow_of_modEq (by decide +kernel : 10945^5 ≡ 1 [MOD 268119])
      (show x^268119=1 from he ▸ pow_card_eq_one')).trans (pow_one _))
  let Y := {c // F c=c}
  let g : B → Y := fun b => ⟨ConjClasses.mk b.val,by
    have h9 : b.val^9=1 := congrArg Subtype.val (show b^9=1 from cb ▸ pow_card_eq_one')
    exact congrArg ConjClasses.mk ((pow_eq_pow_of_modEq (by decide +kernel : 10945 ≡ 1 [MOD 9]) h9).trans (pow_one _))⟩
  have ig : Function.Injective g := by
    intro x y e
    have hc : IsConj x.val y.val := mk_eq_mk_iff_isConj.mp (congrArg Subtype.val e)
    obtain ⟨z,w⟩ := isConj_iff.mp hc
    have hh := congrArg (QuotientGroup.mk' Q) w
    rw [map_mul,map_mul,map_inv,mul_comm' _ (QuotientGroup.mk' Q x.val),mul_inv_cancel_right] at hh
    exact hB.symm.QuotientMulEquiv.symm.injective hh
  have sg : Function.Surjective g := by
    rintro ⟨c,hc⟩
    obtain ⟨x,rfl⟩ := mk_surjective c
    have hfix : x^10945=x := pow_fixed he (r:=5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      x (mk_eq_mk_iff_isConj.mp hc.symm)
    have h9 : x^9=1 := by
      have e : x^10944=1 := mul_right_cancel ((pow_succ x 10944).symm.trans (hfix.trans (one_mul x).symm))
      have f : x^268119=1 := he ▸ pow_card_eq_one'
      apply orderOf_dvd_iff_pow_eq_one.mp
      exact (by decide +kernel : Nat.gcd 10944 268119=9) ▸ Nat.dvd_gcd
        (orderOf_dvd_iff_pow_eq_one.mpr e) (orderOf_dvd_iff_pow_eq_one.mpr f)
    let P := (IsPGroup.of_card (p:=3) (n:=2) cb).toSylow (by rw [hB.index_eq_card,cq];decide +kernel)
    obtain ⟨y,hy⟩ := syl_rep (by decide +kernel : Nat.Prime 3) P x (a:=2) h9
    exact ⟨y,Subtype.ext (mk_eq_mk_iff_isConj.mpr hy.symm)⟩
  have cy : Nat.card Y=9 := (Nat.card_congr (Equiv.ofBijective g ⟨ig,sg⟩)).symm.trans cb
  have t : k G ≡ Nat.card Y [MOD 5] := fixmod F (by decide +kernel) f5
  rw [cy,hk] at t
  exact (by decide +kernel : ¬ (268119-262144 ≡ 9 [MOD 5])) t
end Kourovka2052
