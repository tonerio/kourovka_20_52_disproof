module

public import Kourovka2052.Hall

@[expose] public section

namespace Kourovka2052
open Subgroup

/-- Decide that no outgoing action is compatible with the class count. -/
def quiet (n l p a : ℕ) : Bool :=
  n*(2*p+1+(p^2-1)) < l*(p^2*(2*p+1)) ||
  every (fun j => let v := idx p j
                  a % v != 0 || n*(v+(p^2-1)) < l*(p^2*v) || v.minFac^12 % v != 0) (a/(2*p))

theorem power12 {v : ℕ} (hv : 1 < v) (hu : v ≤ 442368) (ho : Odd v)
    (he : ∃ q i : ℕ, q.Prime ∧ v=q^i) : v ∣ v.minFac^12 := by
  obtain ⟨q,i,hq,rfl⟩ := he
  have h := Nat.minFac_prime hv.ne'
  have e : (q^i).minFac=q := (Nat.prime_dvd_prime_iff_eq h hq).mp (h.dvd_of_dvd_pow (Nat.minFac_dvd _))
  rw [e]
  have h3 := small_odd ho q (dvd_pow_self q (show i≠0 by rintro rfl; simp at hv)) hq.one_lt
  apply pow_dvd_pow
  by_contra! hlt
  have := (Nat.pow_le_pow_left h3 12).trans ((Nat.pow_le_pow_right hq.pos hlt.le).trans hu)
  omega

theorem quiet_ok {n l p e a : ℕ} (hp : p.Prime) (hn : n=p^e*a) (he : 0 < e)
    (ho : Odd n) (hu : n ≤ 442368) (h : quiet n l p a = true) : ¬Out n l p := by
  rintro ⟨v,⟨hv,hd,hw,hm⟩,hbound⟩
  have np : ¬ p ∣ v := by intro d; rw [Nat.mod_eq_zero_of_dvd d] at hm;omega
  have op : Odd p := ho.of_dvd_nat ((dvd_pow_self _ he.ne').trans (by rw [hn];exact dvd_mul_right _ _))
  have ov : Odd v := ho.of_dvd_nat hd
  have da : v ∣ a := (hp.coprime_iff_not_dvd.mpr np).symm.pow_right e |>.dvd_of_dvd_mul_left (hn ▸ hd)
  have al : 0 < a := by by_contra! t; rw [show a=0 by omega,mul_zero] at hn;exact ho.pos.ne' hn
  obtain ⟨j,hj,ej⟩ := idx_ok hp.pos hv ov op hm (Nat.le_of_dvd al da)
  have le : 2*p+1 ≤ v := by rw [← ej,idx,mul_add,mul_one];omega
  rw [quiet,Bool.or_eq_true] at h
  rcases h with t|t
  · have gt : n*(2*p+1+(p^2-1)) < l*(p^2*(2*p+1)) := of_decide_eq_true t
    have hmul := Nat.mul_lt_mul_of_pos_right gt (show 0<v by omega)
    nlinarith only [hmul,Nat.mul_le_mul_right (2*p+1) hbound,Nat.mul_le_mul_left (n*(p^2-1)) le]
  · have a' := every_ok t hj
    have h12 := power12 hv ((Nat.le_of_dvd ho.pos hd).trans hu) ov hw
    simp [ej,Nat.mod_eq_zero_of_dvd da,Nat.mod_eq_zero_of_dvd h12,hbound.not_gt] at a'

variable {G : Type*} [Group G] [Finite G]

theorem force_syl [Group.IsSolvable G] {p e a : ℕ} (hp : p.Prime) (he : 0 < e)
    (hn : Nat.card G = p^e*a) (ha : ¬p ∣ a) (ho : Odd (Nat.card G)) (hu : Nat.card G ≤ 442368)
    (h : quiet (Nat.card G) (k G) p a = true) :
    ∃ Q : Subgroup G, Q.Normal ∧ Nat.card Q = p^e ∧ Q.index = a := by
  have : Fact p.Prime := ⟨hp⟩
  let Q : Sylow p G := Classical.arbitrary _
  exact ⟨Q.1,Classical.byContradiction fun hs => quiet_ok hp hn he ho hu h (out_of_nonnormal hp Q hs),
    exact_power hp ⟨e,rfl⟩ ha hn Q⟩

def crude (n l : ℕ) : Bool := (0 < l && l % 16 == n % 16 && (l == n || 27*l ≤ 11*n))

theorem crude_ok [Group.IsSolvable G] (ho : Odd (Nat.card G)) : crude (Nat.card G) (k G) = true := by
  simp only [crude,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.or_eq_true]
  refine ⟨⟨k_pos G,(burnside ho).symm⟩,?_⟩
  by_cases ab : IsMulCommutative G
  · exact Or.inl ((k_eq_iff _).mpr ab)
  exact Or.inr (odd_bound ho ab)

/-- An upper test followed by the smaller window in the order of the kernel. -/
def failD (a l p d : ℕ) : Bool :=
  a*d^2+(p-1)*a < l*d^2 ||
   every (fun j => let u := (a/d)%16+16*j
                   let v := l-(p-1)/d*u
                   !(crude (a/d) u && crude a v && v ≤ d*u && u ≤ d*v)) ((a/d)/16+1)

def failWindow (a l p : ℕ) : Bool :=
  let g := gcdB 32 a (p-1)
  g != 0 && every (fun j => let d := j+2
                            g % d != 0 || failD a l p d) (g-1)

theorem failD_ok {a l p d u v : ℕ} (hd : 0<d) (hn : d ∣ p-1) (he : d*l=d*v+(p-1)*u)
    (hul : d*u ≤ a) (hvl : v ≤ a) (h1 : v ≤ d*u) (h2 : u ≤ d*v)
    (cu : crude (a/d) u = true) (cv : crude a v = true) (ch : failD a l p d = true) : False := by
  rw [failD,Bool.or_eq_true] at ch
  rcases ch with t|t
  · have gt : a*d^2+(p-1)*a < l*d^2 := of_decide_eq_true t
    nlinarith only [gt,congrArg (· * d) he,Nat.mul_le_mul_left (p-1) hul,Nat.mul_le_mul_right (d^2) hvl]
  have eql : l=v+(p-1)/d*u := by
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [he,mul_add,← mul_assoc d ((p-1)/d),Nat.mul_div_cancel' hn]
  have bu := (Nat.le_div_iff_mul_le hd).mpr (show u*d≤a from (mul_comm u d).trans_le hul)
  have ok := every_ok t (i := u/16) (by omega)
  have hmod : u%16=(a/d)%16 := by
    have t := cu; simp only [crude,Bool.and_eq_true,beq_iff_eq] at t; exact t.1.2
  have hu : (a/d)%16+16*(u/16) = u := by omega
  have hv : l-(p-1)/d*u = v := by omega
  simp [hu,hv,cu,cv,h1,h2] at ok

theorem failWindow_ok [Group.IsSolvable G] (ho : Odd (Nat.card G)) (hk : (Nat.card G).Coprime (k G))
    {p : ℕ} (hp : p.Prime) (Q : Subgroup G) [Q.Normal] (cq : Nat.card Q = p) (ha : ¬p ∣ Q.index)
    (ch : failWindow Q.index (k G) p = true) : False := by
  obtain ⟨H,hH,K,_,hd,e⟩ := prime_peel Q hp cq ha
  have hi : K.index ≠ 1 := by
    intro h
    have he : k K = k H := by rw [index_eq_one.mp h]; exact k_congr (Subgroup.topEquiv (G := H))
    rw [h,one_mul,one_mul,he] at e
    have t : k G=p*k H := by nlinarith only [e,congrArg (· * k H) (Nat.sub_add_cancel hp.one_lt.le)]
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (cq ▸ Q.card_subgroup_dvd_card) (t ▸ dvd_mul_right _ _) hk
  have hi' := Nat.pos_of_ne_zero (index_ne_zero_of_finite (H := K))
  have d := Nat.dvd_gcd (show K.index ∣ Q.index from hH ▸ K.index_dvd_card) hd
  have t := ch; rw [failWindow,Bool.and_eq_true] at t
  rw [gcdB_ok (bne_iff_ne.mp t.1)] at t
  have b := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (index_ne_zero_of_finite (H := Q)))) d
  have c := every_ok t.2 (i := K.index-2) (by omega)
  simp only [show K.index-2+2=K.index by omega,Nat.mod_eq_zero_of_dvd d,bne_self_eq_false,Bool.false_or] at c
  rw [← hH] at c
  have oh := ho.of_dvd_nat H.card_subgroup_dvd_card
  refine failD_ok hi' hd e ((Nat.mul_le_mul_left _ (k_le K)).trans_eq K.index_mul_card) (k_le H)
    (k_sub K) (by rw [mul_comm];exact k_lower K) ?_ (crude_ok oh) c
  rw [← K.card_mul_index,Nat.mul_div_cancel _ hi']
  exact crude_ok (oh.of_dvd_nat K.card_subgroup_dvd_card)
end Kourovka2052
