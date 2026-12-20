module

public import Kourovka2052.Cosets

@[expose] public section

namespace Kourovka2052
open Subgroup
variable {G : Type*} [Group G] [Finite G]

theorem prime3_central (ho : Odd (Nat.card G)) (T : Subgroup G) [T.Normal] (ht : Nat.card T=3) :
    T ≤ center G := by
  let φ : G →* MulAut T := MulAut.conjNormal
  have h := prime_range φ (by decide +kernel : Nat.Prime 3) ht
  have e := Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_right.mpr ho) φ.ker.index_dvd_card h
  intro t hm
  rw [mem_center_iff]
  intro x
  have hw : φ x=1 := by rw [← MonoidHom.mem_ker,index_eq_one.mp e];exact mem_top _
  exact mul_inv_eq_iff_eq_mul.mp (congrArg (fun a : MulAut T => (a ⟨t,hm⟩ : G)) hw)

theorem cube_trivial (ho : Odd (Nat.card G)) (K : Subgroup G) [hK : K.Normal]
    (hi : (center G).relIndex K=3) (x : G) (y : K) : Commute (x^3) y.val := by
  let π := QuotientGroup.mk' (center G)
  let S := K.map π
  have hs : Nat.card S=3 := by
    have c := range_card (π.comp K.subtype)
    rw [MonoidHom.range_comp,range_subtype] at c
    have eq : (π.comp K.subtype).ker = (center G).subgroupOf K := by
      ext y;exact QuotientGroup.eq_one_iff y.val
    rw [eq] at c
    exact c.trans hi
  have : S.Normal := hK.map _ (QuotientGroup.mk'_surjective _)
  have oq : Odd (Nat.card (G ⧸ center G)) := ho.of_dvd_nat (center G).index_dvd_card
  have he := mem_center_iff.mp (prime3_central oq S hs (show π y.val ∈ S from ⟨_,y.2,rfl⟩)) (π x)
  let z := y.val⁻¹*(x*y.val*x⁻¹)
  have hz : z ∈ center G := by
    apply (QuotientGroup.eq_one_iff _).mp
    change π (y.val⁻¹*(x*y.val*x⁻¹))=1
    rw [map_mul,map_inv,map_mul,map_mul,map_inv,he,mul_inv_cancel_right,inv_mul_cancel]
  have cy : y.val^3 ∈ center G := by
    have t := pow_card_eq_one' (x := (⟨π y.val,⟨_,y.2,rfl⟩⟩:S))
    rw [hs] at t
    apply (QuotientGroup.eq_one_iff _).mp
    change π (y.val^3)=1;rw [map_pow];exact congrArg S.subtype t
  have a : MulAut.conj x y.val=y.val*z := (mul_inv_cancel_left _ _).symm
  have b : MulAut.conj x z=z := mul_inv_eq_iff_eq_mul.mpr (mem_center_iff.mp hz x)
  have c : z^3=1 := by
    have e : MulAut.conj x (y.val^3)=y.val^3 := mul_inv_eq_iff_eq_mul.mpr (mem_center_iff.mp cy x)
    rw [map_pow,a, (show Commute y.val z from mem_center_iff.mp hz _).mul_pow] at e
    exact mul_left_cancel (e.trans (mul_one _).symm)
  apply mul_inv_eq_iff_eq_mul.mp
  change MulAut.conj (x^3) y.val = y.val
  rw [map_pow,show 3=1+(1+1) from rfl,pow_add,pow_add,pow_one,MulAut.mul_apply,MulAut.mul_apply,
    a,map_mul,a,b,map_mul,map_mul,a,b,mul_assoc,mul_assoc,← sq,← pow_succ',c,mul_one]

theorem interNine (K : Subgroup G) [K.Normal] [IsCyclic (G ⧸ K)] (hi : K.index=9) :
    ∃ M : Subgroup G, M.Normal ∧ K ≤ M ∧ M.index=3 := by
  have h : Nat.card (G ⧸ K)=9 := hi
  obtain ⟨S,hs⟩ := card_prime_subgroup (G:=G ⧸ K) (by decide +kernel : Nat.Prime 3) (by rw [h];decide +kernel)
  have i := S.card_mul_index;rw [hs,h] at i
  refine ⟨S.comap (QuotientGroup.mk' K),inferInstance,?_,?_⟩
  · intro x hx;rw [mem_comap,QuotientGroup.mk'_apply,(QuotientGroup.eq_one_iff _).mpr hx];exact S.one_mem
  rw [index_comap_of_surjective S (QuotientGroup.mk'_surjective _)];omega

omit [Finite G] in
theorem card_div (K : Subgroup G) (M : Subgroup G) (le : K ≤ M) :
    Nat.card (K.subgroupOf M) = Nat.card K := Nat.card_congr (subgroupOfEquivOfLe le).toEquiv

theorem middle_comm (ho : Odd (Nat.card G)) (K M : Subgroup G) [K.Normal] [M.Normal]
    [IsCyclic (G ⧸ K)] [IsMulCommutative K] (ik : K.index=9) (im : M.index=3) (le : K ≤ M)
    (t : Nat.card K=3*fixK K) : k M=Nat.card M := by
  have h := ((center G).subgroupOf K).index_mul_card
  rw [fixK_ab] at t
  have e : (center G).relIndex K = 3 := Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card ((center G).subgroupOf K)
    from Nat.card_pos) (h.trans t)
  obtain ⟨z,hz⟩ := IsCyclic.exists_generator (α:=G ⧸ K)
  have oz := orderOf_eq_card_of_forall_mem_zpowers hz
  rw [← index_eq_card,ik] at oz
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective K z
  have xt : x^3 ∈ M := (QuotientGroup.eq_one_iff _).mp (by
    change QuotientGroup.mk' M _=1;rw [map_pow,← im,index_eq_card,pow_card_eq_one'])
  have xn : x^3 ∉ K := by
    intro hx
    have eh : (QuotientGroup.mk' K x)^3=1 := by rw [← map_pow];exact (QuotientGroup.eq_one_iff _).mpr hx
    have hd := orderOf_dvd_iff_pow_eq_one.mpr eh
    rw [oz] at hd;exact (by decide +kernel : ¬9 ∣ 3) hd
  let T := K.subgroupOf M
  have it := relIndex_mul_index le
  rw [im,ik] at it
  have ip : T.index=3 := by change K.relIndex M=3;omega
  have : Fact (Nat.Prime 3) := ⟨by decide +kernel⟩
  have : IsCyclic (M ⧸ T) := isCyclic_of_prime_card ip
  apply (k_eq_iff M).mpr
  apply (QuotientGroup.mk' T).isMulCommutative_of_isCyclic_of_ker_le_center
  rw [QuotientGroup.ker_mk']
  intro y hy
  let C := centralizer ({y} : Set M)
  have tl : T ≤ C := fun a ha => mem_centralizer_singleton_iff.mpr (Subtype.ext
    (congrArg K.subtype (mul_comm' (⟨a.val,ha⟩:K) (⟨y.val,hy⟩:K))))
  have nl : ¬C ≤ T := fun w => xn (w (show (⟨_,xt⟩:M) ∈ C from mem_centralizer_singleton_iff.mpr
    (Subtype.ext (cube_trivial ho K e x ⟨y,hy⟩).eq)))
  have tc := sup_prime T (by rw [ip];decide +kernel) nl
  rw [sup_eq_right.mpr tl] at tc
  exact mem_center_iff.mpr fun g => mem_centralizer_singleton_iff.mp (show g ∈ C by rw [tc];exact mem_top _)

theorem nine_data (ho : Odd (Nat.card G)) (pg : IsPGroup 3 G) (K : Subgroup G) [K.Normal]
    [IsCyclic (G ⧸ K)] (ik : K.index=9) :
    ∃ M : Subgroup G, M.Normal ∧ K ≤ M ∧ M.index=3 ∧
      3*k G = k M + 24*fixK K ∧ k K % 3=fixK K % 3 ∧
      (k K=Nat.card K → Nat.card K=3*fixK K → k M=Nat.card M) := by
  obtain ⟨M,hm,le,im⟩ := interNine K ik
  have eq := prime_formula M (by decide +kernel : Nat.Prime 3) im
  rw [fixK_chain M K le im (d:=3) ik (nine_sup K M ik im le)] at eq
  exact ⟨M,hm,le,im,by omega, fixK_congr (by decide +kernel) pg K,
    fun e t => by have := (k_eq_iff _).mp e;exact middle_comm ho K M ik im le t⟩
end Kourovka2052
