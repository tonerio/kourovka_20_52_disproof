module

public import Kourovka2052.Hall

@[expose] public section

/-! Restricting the order of an action by counts of fixed elements, without
computing a general linear group. -/
noncomputable section
namespace Kourovka2052
open Subgroup MulAction
variable {A H : Type*} [Group A] [Group H] [Finite A]

theorem divides_moving (P : Subgroup (MulAut A))
    (h : ∀ a : P, a ≠ 1 → ∀ x, a.val x=x → x ∈ fixed P) :
    Nat.card P ∣ Nat.card A - Nat.card (fixed P) := by
  classical
  let X : SubMulAction P A := ⟨{x | x ∉ fixed P},fun g x hx hg => by
    have t : g.val x ∈ fixed P := hg
    have e : x = g.val x := by change x = g • x; simpa using (show (g⁻¹:P) • (g • x) = g • x from t g⁻¹)
    exact hx (e.symm ▸ t)⟩
  have ht (a : X) : stabilizer P a = ⊥ := by
    apply bot_unique
    intro g hg
    exact mem_bot.mpr (Classical.byContradiction fun hn => a.2 (h g hn a (congrArg Subtype.val (mem_stabilizer_iff.mp hg))))
  have eq : Nat.card A = Nat.card (fixed P) + Nat.card X := by
    rw [← Nat.card_congr (Equiv.sumCompl (fun x : A => x ∈ fixed P)),Nat.card_sum]; rfl
  rw [eq,Nat.add_sub_cancel_left]
  let := Fintype.ofFinite (orbitRel.Quotient P X)
  rw [Nat.card_congr (selfEquivSigmaOrbitsQuotientStabilizer P X),Nat.card_sigma]
  exact Finset.dvd_sum fun i _ => by rw [ht,← index_eq_card,index_bot]

variable [Finite H]

omit [Finite H] in
theorem free_index {φ : H →* MulAut A} (h : Free φ) : φ.ker.index ∣ Nat.card A-1 := by
  by_cases ht : φ.ker=⊤
  · rw [ht,index_top]; exact one_dvd _
  have e : fixed φ.range=⊥ := by
    obtain ⟨x,_,hx⟩ := Set.not_subset.mp (show ¬(⊤ : Subgroup H) ≤ φ.ker from fun he => ht (top_unique he))
    exact bot_unique fun a ha => mem_bot.mpr (h x hx a (ha (φ.rangeRestrict x)))
  have hd := divides_moving φ.range (by
    rintro ⟨_,x,rfl⟩ hn a ha
    rw [e];exact mem_bot.mpr (h x (fun h => hn (Subtype.ext h)) a ha))
  rw [e,card_bot,range_card] at hd; exact hd

theorem p_fixed_div {r : ℕ} (hr : r.Prime) (U : Subgroup (MulAut A)) (hU : IsPGroup r U)
    (hl : 1 < Nat.card U) :
    Nat.card (fixed U) ∣ Nat.card A ∧ Nat.card (fixed U) < Nat.card A ∧
      r ∣ Nat.card A - Nat.card (fixed U) := by
  have h := fixed_lt U hl
  have hc := fixed_congr hr U hU
  exact ⟨card_subgroup_dvd_card _,h,(Nat.modEq_iff_dvd' h.le).mp hc.symm⟩

theorem p_unique_div {r : ℕ} (hr : r.Prime) (U : Subgroup (MulAut A)) (hU : IsPGroup r U)
    (_hl : 1 < Nat.card U)
    (hun : ∀ c, c ∣ Nat.card A → c < Nat.card A → r ∣ Nat.card A - c → c = Nat.card (fixed U)) :
    Nat.card U ∣ Nat.card A - Nat.card (fixed U) := by
  apply divides_moving
  intro σ hσ x hx
  let R := (zpowers σ).map U.subtype
  have lr : 1 < Nat.card R := by
    rw [show Nat.card R = _ from card_map_of_injective (K := zpowers σ) U.subtype_injective]
    exact (one_lt_card_iff_ne_bot _).mpr fun e => hσ (mem_bot.mp (e ▸ mem_zpowers σ))
  have hrp : IsPGroup r R := (hU.of_injective (zpowers σ).subtype (zpowers σ).subtype_injective).map U.subtype
  obtain ⟨d,lt,d'⟩ := p_fixed_div hr R hrp lr
  have eq := hun _ d lt d'
  have le : fixed U ≤ fixed R := by
    intro z hz; rintro ⟨_,a,_,rfl⟩;exact hz a
  have e : fixed U = fixed R := le_antisymm le (by
    by_contra hn
    exact (card_lt_of_lt (lt_of_le_not_ge le hn)).ne eq.symm)
  rw [e]
  rintro ⟨_,a,ha,rfl⟩
  obtain ⟨i,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr ha)
  change (σ^i).val x=x
  clear ha
  induction i with
  | zero => rw [pow_zero]; rfl
  | succ i ih => rw [pow_succ'];exact (congrArg σ.val ih).trans hx

end Kourovka2052

namespace Kourovka2052
/-- For each proper power q^i, control the possible common prime divisors. -/
def imgTest (q e a r : ℕ) : Bool :=
  (r==1 || fastPrime r) &&
  every (fun i => let x := gcdB 32 a (q^e-q^i)
                  x == 1 || (x == r && (a%(r^2) != 0 ||
                    every (fun j => i == j || (q^e-q^j)%r != 0) e))) e

theorem imgTest_ok {A H : Type*} [Group A] [Group H] [Finite A] [Finite H]
    (φ : H →* MulAut A) {q e r : ℕ} (hq : q.Prime) (ha : Nat.card A=q^e)
    (chk : imgTest q e (Nat.card H) r = true) :
    φ.ker.index=1 ∨ (r.Prime ∧ φ.ker.index=r) := by
  let d := φ.ker.index
  rw [imgTest,Bool.and_eq_true] at chk
  have aux {p c : ℕ} (hp : p.Prime) (pd : p ∣ d) (cd : c ∣ Nat.card A) (cl : c < Nat.card A)
      (vd : p ∣ Nat.card A - c) : p=r ∧ Nat.gcd (Nat.card H) (Nat.card A-c) = p ∧
      (p^2 ∣ Nat.card H → ∀ b, b ∣ Nat.card A → b < Nat.card A → p ∣ Nat.card A-b → b=c) := by
    rw [ha] at cd cl vd ⊢
    obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp cd
    have ij := (Nat.pow_lt_pow_iff_right hq.one_lt).mp cl
    have hg := every_ok chk.2 ij
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at hg
    have dx := Nat.dvd_gcd (pd.trans φ.ker.index_dvd_card) vd
    rcases hg with h|⟨h,k⟩
    · rw [gcdB_ok (h.trans_ne one_ne_zero)] at h;rw [h] at dx;exact (hp.not_dvd_one dx).elim
    obtain h|hpr := (show r=1 ∨ fastPrime r=true by simpa using chk.1)
    · rename_i hh
      have eq := hh.trans h
      rw [gcdB_ok (eq.trans_ne one_ne_zero)] at eq;rw [eq] at dx;exact (hp.not_dvd_one dx).elim
    have hr := fastPrime_ok hpr
    rw [gcdB_ok (h.trans_ne hr.ne_zero)] at h
    rw [h] at dx
    have pr := (Nat.prime_dvd_prime_iff_eq hp hr).mp dx
    refine ⟨pr,h.trans pr.symm,?_⟩
    intro hr2 b db bl dv
    obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp db
    subst p
    have hj := every_ok (k.resolve_left (not_not.mpr (Nat.mod_eq_zero_of_dvd hr2)))
      ((Nat.pow_lt_pow_iff_right hq.one_lt).mp bl)
    simp [Nat.mod_eq_zero_of_dvd dv] at hj
    rw [hj]
  by_cases he : d=1
  · exact Or.inl he
  right
  have pr {p : ℕ} (hp : p.Prime) (pd : p ∣ d) : p=r := by
    obtain ⟨S,hs⟩ := card_prime_subgroup hp (show p ∣ Nat.card φ.range from by rw [range_card];exact pd)
    let U := S.map φ.range.subtype
    have hu : Nat.card U=p := (Subgroup.card_map_of_injective φ.range.subtype_injective).trans hs
    obtain ⟨cd,cl,vd⟩ := p_fixed_div hp U (IsPGroup.of_card (n := 1) (by rw [hu,pow_one])) (hu.symm ▸ hp.one_lt)
    exact (aux hp pd cd cl vd).1
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd he
  have pe := pr hp pd
  refine ⟨pe ▸ hp,?_⟩
  by_contra hne
  have pd' := pd
  obtain ⟨a,e⟩ := pd'
  obtain ⟨v,hv,vd⟩ := Nat.exists_prime_and_dvd (show a≠1 by intro t;rw [t,mul_one] at e; exact hne (e.trans pe))
  have ve := (pr hv (vd.trans (show a ∣ d from e ▸ dvd_mul_left _ _))).trans pe.symm
  subst v
  have hd : p^2 ∣ d := by rw [sq,e]; exact mul_dvd_mul_left p vd
  have : Fact p.Prime := ⟨hp⟩
  let Q : Sylow p φ.range := Classical.arbitrary _
  let U := Q.1.map φ.range.subtype
  have hu : p^2 ∣ Nat.card U := by
    rw [show Nat.card U = Nat.card Q.1 from Subgroup.card_map_of_injective φ.range.subtype_injective]
    apply Q.pow_dvd_card_of_pow_dvd_card; rw [range_card];exact hd
  have lu := (one_lt_pow₀ hp.one_lt (by decide +kernel : (2:ℕ)≠0)).trans_le (Nat.le_of_dvd Nat.card_pos hu)
  have up : IsPGroup p U := Q.isPGroup.map _
  obtain ⟨cd,cl,t⟩ := p_fixed_div hp U up lu
  obtain ⟨_,eq,un⟩ := aux hp pd cd cl t
  have dvd := hd.trans φ.ker.index_dvd_card
  have h2 := Nat.dvd_gcd dvd (hu.trans (p_unique_div hp U up lu (un dvd)))
  rw [eq] at h2
  exact (lt_irrefl p) ((lt_mul_of_one_lt_right hp.pos hp.one_lt).trans_le
    (by rw [← sq];exact Nat.le_of_dvd hp.pos h2))
end Kourovka2052
