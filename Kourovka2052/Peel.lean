module

public import Kourovka2052.Pins

@[expose] public section

noncomputable section
namespace Kourovka2052
open Subgroup SemidirectProduct
variable {G : Type} [Group G] [Finite G] [Group.IsSolvable G]

def pin (n l q h : ℕ) (r : DB) (top : Bool) (d0 l0 u0 : ℕ) :=
  pre n l q 1 h && oneAll r q h top (fun d y u =>
    (d*y+(q-1)*u != d*l) || (d==d0 && y==l0 && u==u0))

theorem peel_pin (ho : Odd (Nat.card G)) {n l q h d0 l0 u0 : ℕ} {r : DB} {top : Bool}
    (hn : Nat.card G=n) (hl : k G=l) (v : Valid r) (ht : top=true → n.Coprime l)
    (ch : pin n l q h r top d0 l0 u0 = true) :
    ∃ B : Subgroup G, Nat.card B=h ∧ k B=l0 ∧ ∃ K : Subgroup B, ∃ (_ : K.Normal),
      IsCyclic (B ⧸ K) ∧ K.index=d0 ∧ k K=u0 := by
  rw [pin,Bool.and_eq_true] at ch
  obtain ⟨hp,nh,Q,hQ,cq,iq⟩ := pre_ok ho hn (Or.inr hl) ch.1
  rw [pow_one] at cq
  obtain ⟨B,hB⟩ := exists_right_complement'_of_coprime (N:=Q)
    (by rw [cq,iq];exact hp.coprime_iff_not_dvd.mpr nh)
  let φ := act Q B
  let K := φ.ker
  have cb := hB.symm.index_eq_card.symm.trans iq
  have := prime_cyclic hp cq φ
  have eq : K.index*l = K.index*k B + (q-1)*k K := by
    rw [← hl,k_split hB];exact k_prime _ hp cq
  have htop : top=true → 1<K.index := by
    intro t
    apply one_lt_index_of_ne_top
    intro e
    have w := k_trivial (φ:=φ) (index_eq_one.mpr e)
    have := small_ab hp (Or.inl cq)
    rw [(k_eq_iff Q).mpr inferInstance,cq,← show k G=k (Q ⋊[φ] B) from k_split hB,hl] at w
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (show q ∣ n by rw [← hn,← cq];exact card_subgroup_dvd_card _)
      (show q ∣ l by rw [w];exact dvd_mul_right _ _) (ht t)
  have ck := ch.2
  rw [← cb] at ck
  have t := oneAll_ok v (ho.of_dvd_nat B.card_subgroup_dvd_card) ck K (prime_range φ hp cq) htop
  simp only [← eq,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at t
  exact ⟨B,cb,t.1.2,K,inferInstance,this,t.1.1,t.2⟩

omit [Group.IsSolvable G] in
theorem k_central {Q : Subgroup G} [Q.Normal] {q : ℕ} (hp : q.Prime) (cq : Nat.card Q=q)
    (hc : ¬q ∣ Q.index) (he : Q ≤ center G) : q ∣ k G := by
  obtain ⟨B,hB⟩ := exists_right_complement'_of_coprime (N:=Q) (by rw [cq];exact hp.coprime_iff_not_dvd.mpr hc)
  have h : (act Q B).ker.index=1 := index_eq_one.mpr (top_unique fun x _ => MonoidHom.mem_ker.mpr
    (MulEquiv.ext fun y => Subtype.ext (mul_inv_eq_iff_eq_mul.mpr (mem_center_iff.mp (he y.2) x.val))))
  have := small_ab hp (Or.inl cq)
  rw [k_split hB,k_trivial h,(k_eq_iff Q).mpr inferInstance,cq]; exact dvd_mul_right _ _

omit [Group.IsSolvable G] [Finite G] in
theorem cent_of_disjoint {Q K : Subgroup G} [Q.Normal] [K.Normal] [IsMulCommutative (G ⧸ K)]
    (hd : (Nat.card Q).Coprime (Nat.card K)) : Q ≤ center G := by
  have dis : Disjoint Q K := by
    rw [disjoint_iff_inf_le]
    apply le_of_eq
    apply eq_bot_of_card_eq
    apply Nat.eq_one_of_dvd_coprimes hd
    · exact card_dvd_of_le inf_le_left
    · exact card_dvd_of_le inf_le_right
  intro x hx
  rw [mem_center_iff]
  intro y
  apply inv_mul_eq_one.mp
  exact disjoint_def.mp dis (by
    rw [mul_inv_rev, mul_assoc,← mul_assoc y⁻¹]
    exact Q.mul_mem (Q.inv_mem hx) (by simpa using (inferInstance : Q.Normal).conj_mem _ hx y⁻¹)) (qcomm K y x)

theorem m262521 : Excluded 262521 := by
  intro G _ _ _ ho he hk
  obtain ⟨B,cB,kB,K,hK,ck,iK,kK⟩ := peel_pin ho he hk r262521 (top:=true) (q:=463) (h:=567)
    (d0:=21) (l0:=135) (u0:=11) (by decide +kernel) (by decide +kernel)
  have ob := ho.of_dvd_nat B.card_subgroup_dvd_card
  obtain ⟨hp,nh,Q,hQ,cq,iq⟩ := pre_ok ob cB (Or.inl rfl) (q:=7) (e:=1) (h:=81) (by decide +kernel)
  have cK : Nat.card K = 27 := by rw [← size_index,cB,iK]
  have hd := k_central hp (show Nat.card Q=7 from cq) (by rw [iq];decide +kernel)
    (cent_of_disjoint (K:=K) (by rw [cq,cK];decide +kernel))
  rw [kB] at hd
  exact (by decide +kernel : ¬7 ∣ 135) hd

omit [Group.IsSolvable G] in
theorem char_up {K : Subgroup G} [K.Normal] {p : ℕ} (hp : p.Prime) (Q : Subgroup K) [Q.Normal]
    (pg : IsPGroup p Q) (hn : ¬p ∣ Q.index) : (Q.map K.subtype).Normal := by
  have : Fact p.Prime := ⟨hp⟩
  have hc : Q.Characteristic := (pg.toSylow hn).characteristic_of_normal (inferInstance : Q.Normal)
  constructor
  rintro x ⟨y,hy,rfl⟩ g
  exact ⟨MulAut.conjNormal g y,characteristic_iff_le_comap.mp hc (MulAut.conjNormal g) hy,rfl⟩

theorem m263655 : Excluded 263655 := by
  intro G _ _ _ ho he hk
  obtain ⟨B,cB,_,K,hK,_,iK,kK⟩ := peel_pin ho he hk r263655 (top:=true) (q:=31) (h:=8505)
    (d0:=3) (l0:=201) (u0:=131) (by decide +kernel) (by decide +kernel)
  have ok := (ho.of_dvd_nat B.card_subgroup_dvd_card).of_dvd_nat K.card_subgroup_dvd_card
  have cK : Nat.card K = 2835 := by rw [← size_index,cB,iK]
  obtain ⟨W,cW,kW,L,hL,_,iL,kL⟩ := peel_pin ok cK kK r2835 (top:=false) (q:=7) (h:=405)
    (d0:=3) (l0:=21) (u0:=55) (by simp) (by decide +kernel)
  have ol := (ok.of_dvd_nat W.card_subgroup_dvd_card).of_dvd_nat L.card_subgroup_dvd_card
  have cL : Nat.card L = 135 := by rw [← size_index,cW,iL]
  obtain ⟨hp,nh,Q,hQ,cq,iq⟩ := pre_ok ol cL (Or.inl rfl) (q:=5) (e:=1) (h:=27) (by decide +kernel)
  let S := Q.map L.subtype
  have : S.Normal := char_up hp Q (IsPGroup.of_card cq) (iq.symm ▸ nh)
  have cs : Nat.card S = 5 := (card_map_of_injective L.subtype_injective).trans cq
  have is' : S.index=81 := by unfold S;rw [index_map_subtype,iq,iL]
  obtain ⟨U,cu,V,_,dv,e⟩ := prime_peel S hp cs (by rw [is'];decide +kernel)
  rw [is'] at cu
  have dd := V.index_dvd_card
  rw [cu] at dd
  have v1 : V.index=1 := Nat.eq_one_of_dvd_coprimes (by decide +kernel : Nat.Coprime 81 (5-1)) dd dv
  rw [kW,v1,one_mul,one_mul, index_eq_one.mp v1,k_congr (topEquiv (G:=U))] at e
  omega
end Kourovka2052
