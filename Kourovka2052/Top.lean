module

public import Kourovka2052.Window

@[expose] public section

namespace Kourovka2052
open Subgroup

theorem small_pp {p e : ℕ} (hp : p.Prime) : Small p (p^e) := by
  intro d hd hl
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hl.ne'
  have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (hqd.trans hd))
  exact he ▸ Nat.le_of_dvd (by omega) hqd

def abForced (n l p e : ℕ) := decide (e ≤ 2) || decide ((p^2+p)*n < p^3*l+n)

theorem forced_ab {G : Type*} [Group G] [Finite G] {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (Q : Subgroup G) (hq : Nat.card Q = p^e) (chk : abForced (Nat.card G) (k G) p e = true) :
    IsMulCommutative Q := by
  rw [abForced,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at chk
  rcases chk with hl|hl
  · apply small_ab hp
    rcases (show e=1 ∨ e=2 by omega) with t|t <;> rw [hq,t] <;> simp
  by_contra hn
  have b := cp_bound (G := Q) (s := p) (hq.symm ▸ small_pp hp) hp.one_lt.le hn
  have m := k_sub_mul Q
  nlinarith only [Nat.mul_lt_mul_of_pos_right hl (show Nat.card Q > 0 from Nat.card_pos),
    Nat.mul_le_mul_right (Nat.card G) b,Nat.mul_le_mul_left (p^3) m]

def tReject (n code : ℕ) : Bool :=
  let p := code/16
  let e := code%16
  let l := n-262144
  let v := p^e
  let a := n/v
  fastPrime p && 0 < e && n == v*a && a%p != 0 && quiet n l p a &&
    ((n+8*a < 9*l && abForced n l p e) || (e == 1 && failWindow a l p))

theorem tReject_ok {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] (ho : Odd (Nat.card G))
    (hu : Nat.card G ≤ 442368) (hk : (Nat.card G).Coprime (k G)) (ht : Nat.card G = k G + 262144)
    {code : ℕ} (chk : tReject (Nat.card G) code = true) : False := by
  unfold tReject at chk
  rw [Nat.sub_eq_of_eq_add ht] at chk
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,bne_iff_ne] at chk
  obtain ⟨⟨⟨⟨⟨hh,he⟩,hn⟩,ha⟩,hq⟩,hcase⟩ := chk
  have hp := fastPrime_ok hh
  obtain ⟨Q,hQ,cq,iq⟩ := force_syl hp he hn (mt Nat.mod_eq_zero_of_dvd ha) ho hu hq
  rcases hcase with ⟨gt,hb⟩|⟨eq,hc⟩
  · have := forced_ab hp he Q cq hb
    have cp : (Nat.card Q).Coprime Q.index := by
      rw [cq,iq]; exact (hp.coprime_iff_not_dvd.mpr (mt Nat.mod_eq_zero_of_dvd ha)).pow_left _
    have t := hall_bound_sub ho hk Q cp
    rw [iq] at t
    exact gt.not_ge t
  · rw [eq,pow_one] at cq
    exact failWindow_ok ho hk hp Q cq (by rw [iq];exact mt Nat.mod_eq_zero_of_dvd ha) (by rw [iq];exact hc)

def tCase (L : List ℕ) (j code : ℕ) : Bool :=
  let n := 262149+6*j
  if code == 0 then L.contains n else tReject n code

theorem tCase_ok {L : List ℕ} (c : Covers (tCase L) 0 30037)
    {G : Type*} [Group G] [Finite G] (ho : Odd (Nat.card G)) (ht : Nat.card G = k G + 262144) :
    Nat.card G ∈ L := by
  have := target_solvable ho ht
  have t := three_dvd ho ht
  have o := Nat.odd_iff.mp ho
  have h := order_window ho ht
  let j := (Nat.card G - 262149)/6
  have eq : 262149+6*j = Nat.card G := by unfold j;omega
  obtain ⟨d,hd⟩ := c j (Nat.zero_le _) (by omega)
  unfold tCase at hd
  rw [eq] at hd
  split at hd
  · simpa using hd
  exact (tReject_ok ho h.2 (cop_defect ho ht) ht hd).elim
end Kourovka2052
