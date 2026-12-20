module

public import Kourovka2052.Fusion

@[expose] public section

namespace Kourovka2052
open Subgroup SemidirectProduct

/-- Asymmetric necessary data; the checker admits either order of the axes. -/
def trouble (a b d l x y u : ℕ) : Bool :=
  a==3 && b==9 && ((l==73 && y==17) || (l==233 && y==33) ||
    (d==27 && u==27 && (x==83 || x==67 || (x==99 && l==41 && y==33))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem square_scan : twoAll R263169 19 729 true (fun a b d l x y u =>
    splitNum 729 19 a b d l x y u != 1025*729 ||
    trouble a b d l x y u || trouble b a d l y x u) = true := by decide +kernel

theorem free_scan : oneAll R263169 361 729 true (fun d l u => d*1025 != d*l+360*u) = true := by decide +kernel

variable {H : Type} [Group H] [Finite H] [Group.IsSolvable H]

private theorem small_middle (ho : Odd (Nat.card H)) (ch : Nat.card H=243) (T : Subgroup H) [T.Normal]
    [IsCyclic (H ⧸ T)] (it : T.index=9) (kt : k T=27) (hx : k H=83 ∨ k H=67 ∨ k H=99) :
    k H=99 ∧ fixK T=9 := by
  have pg : IsPGroup 3 H := IsPGroup.of_card (n:=5) ch
  obtain ⟨M,_,le,im,e1,e2,e3⟩ := nine_data ho pg T it
  have ct : Nat.card T=27 := by rw [← size_index,it,ch]
  have cm : Nat.card M=81 := by rw [← size_index,im,ch]
  have e4 := crude_ok (ho.of_dvd_nat M.card_subgroup_dvd_card)
  simp only [crude,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at e4
  omega

theorem trouble_false (ch : Nat.card H=729) (A B : Subgroup H) [A.Normal] [B.Normal]
    [IsCyclic (H ⧸ B)] (t : trouble A.index B.index (A⊓B).index (k H) (k A) (k B)
      (k (A ⊓ B : Subgroup H)) = true) : False := by
  simp only [trouble,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at t
  obtain ⟨⟨ia,ib⟩,cases⟩ := t
  have pg : IsPGroup 3 H := IsPGroup.of_card (n:=6) ch
  have ho : Odd (Nat.card H) := by rw [ch];exact ⟨364,rfl⟩
  obtain ⟨M,_,le,im,e1,e2,e3⟩ := nine_data ho pg B ib
  have cm : Nat.card M=243 := by rw [← size_index,im,ch]
  have e4 := crude_ok (ho.of_dvd_nat M.card_subgroup_dvd_card)
  simp only [crude,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at e4
  have h5 := k_sub M
  rw [im] at h5
  have hi := relIndex_mul_index le; rw [im,ib] at hi
  have hm : (B.subgroupOf M).index=3 := by change B.relIndex M=3;omega
  have h6 := k_sub (B.subgroupOf M)
  rw [hm,k_congr (subgroupOfEquivOfLe le)] at h6
  rcases cases with h|⟨⟨id,u⟩,opts⟩
  · omega
  let T := B.subgroupOf A
  have ca : Nat.card A=243 := by rw [← size_index,ia,ch]
  have ct : T.index=9 := by unfold T; rw [rel_num,inf_comm,id,ia]
  have tk : k T=27 := by
    have e := k_congr (subgroupOfEquivOfLe (show A ⊓ B ≤ A from inf_le_left))
    rw [inf_subgroupOf_left] at e;exact e.trans u
  have : IsCyclic (A ⧸ T) := cyclic_restrict A B
  have ta : Nat.card T=27 := by rw [← size_index,ct,ca]
  have : IsMulCommutative (B.subgroupOf A) := (k_eq_iff T).mp (tk.trans ta.symm)
  have hh := small_middle (ho.of_dvd_nat A.card_subgroup_dvd_card) ca T ct tk (by omega)
  have ff := fuse_AB A B ia ib id
  change fixK T + 2 ≤ _ at ff
  omega

set_option maxHeartbeats 2500000 in
theorem m263169 : Excluded 263169 := by
  intro G _ _ _ ho he hk
  obtain ⟨hp,nh,Q,hQ,cq,iq⟩ := pre_ok ho he (Or.inr hk) (q:=19) (e:=2) (h:=729) (by decide +kernel)
  have := small_ab hp (Or.inr cq)
  obtain ⟨H,hH⟩ := exists_right_complement'_of_coprime (N:=Q) (by rw [cq,iq];decide +kernel)
  have ch := hH.symm.index_eq_card.symm.trans iq
  let φ := act Q H
  have cp : (Nat.card Q).Coprime (Nat.card H) := by rw [cq,ch];decide +kernel
  have oh := ho.of_dvd_nat H.card_subgroup_dvd_card
  have hx : k (Q ⋊[φ] H)=1025 := (k_split hH).symm.trans hk
  have ck : (Nat.card Q).Coprime (k (Q ⋊[φ] H)) := by rw [cq,hx];decide +kernel
  rcases square_cases φ cp oh hp cq with hf|⟨K,L,_,_,_,_,a,b,t,e⟩
  · have : IsMulCommutative (H ⧸ φ.ker) := qcomm_of _ fun x y => by
      rw [MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_mul,(square_comm hp cq oh cp φ x y).eq,inv_mul_cancel]
    have de : φ.ker.index ∣ 361-1 := by have t := free_index hf;rw [cq] at t;exact t
    have ht : 1 < φ.ker.index := by
      apply one_lt_index_of_ne_top;intro h
      have z := k_trivial (φ:=φ) (index_eq_one.mpr h)
      rw [hx,(k_eq_iff Q).mpr inferInstance,cq] at z;omega
    have w := free_scan
    rw [← ch] at w
    have z := oneAll_ok r263169 oh w φ.ker de (fun _ => ht)
    have e := k_free hf
    rw [hx,cq] at e
    exact (bne_iff_ne.mp z) e
  · have w := square_scan
    have w' : twoAll R263169 19 (Nat.card H) true (fun a b d l x y u =>
        splitNum 729 19 a b d l x y u != 1025*729 || trouble a b d l x y u || trouble b a d l y x u) = true := by
      rw [ch]; exact w
    have z := twoAll_ok r263169 oh w' K L a b (fun _ => t ck)
    rw [hx,ch] at e
    simp only [← e,bne_self_eq_false,Bool.false_or,Bool.or_eq_true] at z
    rcases z with h|h
    · exact trouble_false ch K L h
    · rw [show K ⊓ L = L ⊓ K from inf_comm _ _] at h
      exact trouble_false ch L K h
end Kourovka2052
