module

public import Kourovka2052.Deficit

@[expose] public section

/-! Both final orders. The 3-core exposes a normal index-three subgroup C;
we bound its classes and its stable classes separately. -/
namespace Kourovka2052
open Subgroup SemidirectProduct
variable {G : Type} [Group G] [Finite G] [Group.IsSolvable G] {b q : ℕ}

def LastCase (b q : ℕ) := (b=121 ∧ q=11) ∨ (b=125 ∧ q=5)

private theorem auxiliary3 (e : LastCase b q) : Big3 b ∧ q.Prime ∧ (∃ i, b=q^i) ∧ 3 < q ∧
    ¬3 ∣ b ∧ ¬q ∣ 729 ∧ Nat.Coprime 729 b := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨.inl rfl,by decide +kernel,⟨2,rfl⟩,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨.inr rfl,by decide +kernel,⟨3,rfl⟩,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem lower_C (ho : Odd (Nat.card G)) (he : Nat.card G=k G+262144) (e : LastCase b q)
    (C : Subgroup G) [C.Normal] (ic : C.index=3) (R : Subgroup C) [R.Normal]
    (cr : Nat.card R=729) (ir : R.index=b) :
    ¬R ≤ center C ∧ k C ≤ if q=11 then 1092 else 4770 := by
  obtain ⟨big,hp,ep,_,_,nq,cp⟩ := auxiliary3 e
  obtain ⟨H,hH⟩ := exists_right_complement'_of_coprime (N:=R) (by rw [cr,ir]; exact cp)
  have ch := hH.symm.index_eq_card.symm.trans ir
  have ih := hH.index_eq_card.trans cr
  have hne : (act R H).ker.index ≠ 1 := by
    intro t
    have := norm_of_trivial hH t
    have pg : IsPGroup q H := by obtain ⟨i,w⟩ := ep;exact IsPGroup.of_card (ch.trans w)
    have := char_up hp H pg (by rw [ih]; exact nq)
    have cm : Nat.card (H.map C.subtype)=b := (card_map_of_injective C.subtype_injective).trans ch
    exact no_normal_q ho he (Q:=H.map C.subtype) (by rw [cm];exact big) (by rw [index_map_subtype,ih,ic])
  constructor
  · intro h
    apply hne
    apply index_eq_one.mpr
    exact top_unique fun x _ => MonoidHom.mem_ker.mpr (MulEquiv.ext fun y => Subtype.ext
      (mul_inv_eq_iff_eq_mul.mpr (mem_center_iff.mp (h y.2) x.val)))
  · rw [k_split hH]
    exact inside_bound cr (q:=q) (by rw [ch];rcases e with ⟨a,d⟩|⟨a,d⟩;exact .inl ⟨d,a⟩;exact .inr ⟨d,a⟩) _ hne

private theorem fixed_small {Q : Type} [Group Q] [Finite Q] (e : LastCase b q)
    (cq : Nat.card Q=b) {U : Subgroup (MulAut Q)} (cu : Nat.card U=3) :
    Nat.card (fixed U) ≤ if q=11 then 1 else 5 := by
  have h := fixed_lt U (by omega)
  have t := fixed_congr (by decide +kernel : Nat.Prime 3) U (IsPGroup.of_card (n:=1) cu)
  have d := (fixed U).card_subgroup_dvd_card
  rw [cq] at h t d
  have w : ∀ i : Fin 125, (i.val < 121 → i.val ∣ 121 → 121%3=i.val%3 → i.val ≤ 1) ∧
      (i.val ∣ 125 → 125%3=i.val%3 → i.val ≤ 5) := by decide +kernel
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (w ⟨_,by exact h.trans (by decide +kernel)⟩).1 h d t
  · exact (w ⟨_,h⟩).2 d t

private theorem quotient_end (ho : Odd (Nat.card G)) (he : Nat.card G=k G+262144) (e : LastCase b q)
    (cg : Nat.card G=2187*b) (R : Subgroup G) [R.Normal] (cr : Nat.card R=729) : False := by
  obtain ⟨big,hp,ep,gt,n3,nq,cp⟩ := auxiliary3 e
  let V := G ⧸ R
  let π := QuotientGroup.mk' R
  have hs := QuotientGroup.mk'_surjective R
  have cv : Nat.card V=b*3 := by
    change R.index=b*3
    have a := R.card_mul_index
    rw [cr,cg] at a;omega
  have : Fact q.Prime := ⟨hp⟩
  let T : Sylow q V := Classical.arbitrary _
  let Q := T.1
  obtain ⟨cq,iq⟩ := exact_power hp ep (fun d => gt.not_ge (Nat.le_of_dvd (by decide +kernel) d)) cv T
  change Nat.card Q=b at cq
  change Q.index=3 at iq
  have norm : Q.Normal := by
    have d := T.card_dvd_index
    change _ ∣ Q.index at d;rw [iq] at d
    have h := Nat.le_of_dvd (by decide +kernel) d
    have t := syl_card_mod q V
    rw [Nat.mod_eq_of_lt (h.trans_lt gt)] at t
    have : Subsingleton (Sylow q V) := (Nat.card_eq_one_iff_unique.mp t).1
    exact T.normal_of_subsingleton
  obtain ⟨P,hP⟩ := exists_right_complement'_of_coprime (N:=Q) (by
    rw [cq,iq];exact ((by decide +kernel : Nat.Prime 3).coprime_iff_not_dvd.mpr n3).symm)
  have cP := hP.symm.index_eq_card.symm.trans iq
  have iP := hP.index_eq_card.trans cq
  let U := (act Q P).range
  have cU : Nat.card U=3 := by
    rw [show Nat.card U = _ from range_card (act Q P)]
    have d := (act Q P).ker.index_dvd_card; rw [cP] at d
    apply ((by decide +kernel : Nat.Prime 3).eq_one_or_self_of_dvd _ d).resolve_left
    intro h
    have := norm_of_trivial hP h
    have i : (P.comap π).index=b := (index_comap_of_surjective _ hs).trans iP
    have c : Nat.card (P.comap π) = 2187 := Nat.eq_of_mul_eq_mul_right
      (show b>0 by rcases big with a|a <;> omega) (by rw [← i,card_mul_index,cg,i])
    exact no_normal_3 ho he c (by rw [i];exact big)
  let C := Q.comap π
  let ρ := π.subgroupComap Q
  let A := ρ.ker
  let D := (fixed U).comap ρ
  have ic : C.index=3 := (index_comap_of_surjective _ hs).trans iq
  have ir : A.index=b := by
    unfold A;rw [index_ker,MonoidHom.range_eq_top.mpr (π.subgroupComap_surjective Q hs),card_top,cq]
  have cc : Nat.card C=729*b := by
    have a := C.index_mul_card;rw [ic,cg] at a;omega
  have ca : Nat.card A=729 := Nat.eq_of_mul_eq_mul_right (show b>0 by rcases big with a|a <;> omega)
    (by rw [← ir,card_mul_index,cc,ir])
  obtain ⟨hn,ub⟩ := lower_C ho he e C ic A ca ir
  have le : A ≤ D := fun x hx => show ρ x ∈ fixed U from (show ρ x=1 from hx) ▸ (fixed U).one_mem
  have cd : Nat.card D=729*Nat.card (fixed U) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<D.index from Nat.pos_of_ne_zero index_ne_zero_of_finite)
    rw [card_mul_index,cc,show D.index=(fixed U).index from index_comap_of_surjective _
      (π.subgroupComap_surjective Q hs),mul_assoc,card_mul_index,cq]
  have defic := cover_deficit D A le (Kept C) (cover_kept π hs Q P cP (by rw [cq];exact n3)) ca
    (ho.of_dvd_nat C.card_subgroup_dvd_card) hn
  have ew := prime_formula C (by decide +kernel : Nat.Prime 3) ic
  change 2*fixK C+486 ≤ 2*Nat.card D at defic
  rw [fixK_prime C (by rw [ic];decide +kernel)] at defic
  have ys := fixed_small e cq cU
  rcases e with ⟨a,d⟩|⟨a,d⟩ <;> rw [d] at ys ub <;> simp at ys ub <;> omega

theorem both (ho : Odd (Nat.card G)) (he : Nat.card G=k G+262144) (e : LastCase b q)
    (cg : Nat.card G=2187*b) : False := by
  have : Fact (Nat.Prime 3) := ⟨by decide +kernel⟩
  let P : Sylow 3 G := Classical.arbitrary _
  obtain ⟨hb,_,_,_,n3,_⟩ := auxiliary3 e
  obtain ⟨cp,ip⟩ := exact_power (by decide +kernel : Nat.Prime 3) (u:=2187) ⟨7,rfl⟩ n3 cg P
  have hn : ¬ P.1.Normal := fun h => no_normal_3 ho he cp (by rw [ip];exact hb)
  exact quotient_end ho he e cg _ (core729 hb P cp ip hn)

theorem m264627 : Excluded 264627 := by
  intro G _ _ _ ho he hk
  exact both ho (by omega) (b:=121) (q:=11) (.inl ⟨rfl,rfl⟩) he

theorem m273375 : Excluded 273375 := by
  intro G _ _ _ ho he hk
  exact both ho (by omega) (b:=125) (q:=5) (.inr ⟨rfl,rfl⟩) he
end Kourovka2052
