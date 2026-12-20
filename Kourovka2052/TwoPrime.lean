module

public import Kourovka2052.KernelUpper
public import Kourovka2052.Fusion

@[expose] public section

/-! The two orders with a 3^7 Sylow and no single prime factor. -/
namespace Kourovka2052
open Subgroup SemidirectProduct
variable {G : Type} [Group G] [Finite G]

def Big3 (b : ℕ) := b=121 ∨ b=125

theorem core729 {b : ℕ} (hb : Big3 b) (P : Sylow 3 G) (cp : Nat.card P.1=2187)
    (ip : P.1.index=b) (hn : ¬P.1.Normal) : Nat.card P.1.normalCore=729 := by
  have : Fact (Nat.Prime 3) := ⟨by decide +kernel⟩
  have ni : 1 < Nat.card (Sylow 3 G) := by
    by_contra! h
    have : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.mp
      (by have := Nat.card_pos (α := Sylow 3 G);omega)).1
    exact hn P.normal_of_subsingleton
  have nd := P.card_dvd_index
  rw [ip] at nd
  have nm := syl_card_mod 3 G
  have w : ∀ d j : Fin 126, (d.val=121 ∨ d.val=125) → 1<j.val → j.val ∣ d.val → j.val%3=1 →
      (j.val=121 ∨ j.val=25) ∧ (d.val=121 → j.val=121) ∧ (d.val=125 → j.val=25) := by decide +kernel
  unfold Big3 at hb
  have l := Nat.le_of_dvd (show 0<b by omega) nd
  have nw := w ⟨b,by omega⟩ ⟨Nat.card (Sylow 3 G),by omega⟩ hb ni nd nm
  simp only at nw
  have ge : 729 ≤ Nat.card P.1.normalCore := by
    by_contra! lt
    rcases syl_square_small P (by omega) (by omega) with m|⟨i,hil,hd,hm,hi⟩
    · omega
    rw [ip] at hd
    have t := w ⟨b,by omega⟩ ⟨i,by omega⟩ hb hil hd hm
    simp only at t;omega
  have lt : Nat.card P.1.normalCore < Nat.card P.1 := card_lt_of_lt (lt_of_le_of_ne P.1.normalCore_le
    (fun e => hn (e ▸ P.1.normalCore_normal)))
  have dd := card_dvd_of_le P.1.normalCore_le
  rw [cp] at dd
  have t : ∀ c : Fin 2187, c.val ∣ 2187 → 729 ≤ c.val → c.val=729 := by decide +kernel
  exact t ⟨Nat.card P.1.normalCore,by omega⟩ dd ge

theorem fixed729 {q : ℕ} (hq : q=11 ∨ q=5) {N : Type} [Group N] [Finite N]
    (cn : Nat.card N=729) (P : Subgroup (MulAut N)) (cp : Nat.card P=q) :
    k (fixed P) ≤ (if q=11 then 3 else 9) := by
  have hp : q.Prime := by rcases hq with h|h <;> rw [h] <;> decide +kernel
  have lt := fixed_lt P (cp.symm ▸ hp.one_lt)
  have dv := (fixed P).card_subgroup_dvd_card
  have t := fixed_congr hp P (IsPGroup.of_card (n:=1) (cp.trans (pow_one q).symm))
  rw [cn] at dv lt t
  have w : ∀ i : Fin 729, i.val ∣ 729 →
      (729 % 11 = i.val % 11 → i.val ≤ 3) ∧ (729%5=i.val%5 → i.val ≤ 9) := by decide +kernel
  apply (k_le _).trans
  rcases hq with h|h <;> rw [h] at t ⊢
  · exact (w ⟨_,lt⟩ dv).1 t
  exact (w ⟨_,lt⟩ dv).2 t

/-- C is a semidirect product of a group of order 729 and a q-group. -/
theorem inside_bound {N H : Type} [Group N] [Finite N] [Group H] [Finite H]
    (cn : Nat.card N=729) {q : ℕ} (ch : (q=11 ∧ Nat.card H=121) ∨ (q=5 ∧ Nat.card H=125))
    (φ : H →* MulAut N) (hi : φ.ker.index ≠ 1) :
    k (N ⋊[φ] H) ≤ if q=11 then 1092 else 4770 := by
  have hq : q=11 ∨ q=5 := ch.imp And.left And.left
  have hp : q.Prime := by rcases hq with h|h <;> rw [h] <;> decide +kernel
  have : Fact q.Prime := ⟨hp⟩
  have pg : IsPGroup q H := by
    rcases ch with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact IsPGroup.of_card (n:=2) h
    · exact IsPGroup.of_card (n:=3) h
  have u : ∀ x, x ∉ φ.ker → ∀ τ, w (φ x) τ ≤ (if q=11 then 3 else 9) * Nat.card N := by
    intro x hx τ
    obtain ⟨j,hj⟩ := pg x
    have a : orderOf (φ x) ∣ q^j := orderOf_dvd_iff_pow_eq_one.mpr (by rw [← map_pow,hj,map_one])
    obtain ⟨i,_,e⟩ := (Nat.dvd_prime_pow hp).mp a
    have i0 : i ≠ 0 := by
      intro he
      rw [he,pow_zero] at e
      exact hx (orderOf_eq_one_iff.mp e)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero i0
    let σ := φ x ^ (q^i)
    have hs : orderOf σ = q := by
      apply orderOf_eq_prime_iff.mpr
      constructor
      · unfold σ;rw [← pow_mul,← pow_succ,← e,pow_orderOf_eq_one]
      · intro he
        have dv := orderOf_dvd_iff_pow_eq_one.mpr (show φ x^(q^i)=1 from he)
        rw [e] at dv
        exact (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self i)).not_ge (Nat.le_of_dvd (pow_pos hp.pos i) dv)
    let P := zpowers σ
    have cp : Nat.card P=q := (Nat.card_zpowers _).trans hs
    let z : P := ⟨_,mem_zpowers _⟩
    have ne : z≠1 := fun h => (orderOf_eq_prime_iff.mp hs).2 (congrArg Subtype.val h)
    have hc : ¬q ∣ Nat.card N := by rw [cn];rcases hq with h|h <;> rw [h] <;> decide +kernel
    have w' : w σ 1 = _ := w_fixed hp cp hc z ne
    exact (w_power_le _ _ (q^i)).trans (w'.trans_le (Nat.mul_le_mul_right _ (fixed729 hq cn P cp)))
  have k' := k_upper φ _ u
  rw [cn] at k'
  have l : q ≤ φ.ker.index := by
    obtain ⟨i,ei⟩ := pg.index φ.ker
    have : i ≠ 0 := fun e => hi (by rw [ei,e,pow_zero])
    rw [ei];exact Nat.le_self_pow this _
  have bound := (Nat.mul_le_mul_right (Nat.card φ.ker) l).trans_eq φ.ker.index_mul_card
  rcases ch with ⟨rfl,ce⟩|⟨rfl,ce⟩ <;> simp only [ce,show (5:ℕ) ≠ 11 by decide +kernel,ite_true,ite_false] at bound k' ⊢
  · have b := Nat.pow_le_pow_left (show Nat.card φ.ker ≤ 11 by omega) 2;omega
  · have b := Nat.pow_le_pow_left (show Nat.card φ.ker ≤ 25 by omega) 2;omega

variable [Group.IsSolvable G]

theorem no_normal_3 (ho : Odd (Nat.card G)) (he : Nat.card G=k G+262144)
    {P : Subgroup G} [P.Normal] (cp : Nat.card P=2187) (ip : Big3 P.index) : False := by
  have hG := P.card_mul_index;rw [cp] at hG
  rcases ip with i|i
  · obtain ⟨H,h⟩ := exists_right_complement'_of_coprime (N:=P) (by rw [cp,i];decide +kernel)
    rw [i] at hG
    exact end121 (act P H) cp (h.symm.index_eq_card.symm.trans i) ((k_split h).symm.trans (by omega))
  · rw [i] at hG
    have t := pass_ok (consOk (primeRow (p:=5) (e:=3) (by decide +kernel) (by decide +kernel))
      (consOk (primeRow (p:=5) (e:=2) (by decide +kernel) (by decide +kernel))
       (consOk (primeRow (p:=3) (e:=3) (by decide +kernel) (by decide +kernel)) nilOk))) ho
      (by decide +kernel : Nat.Prime 3) (e:=7) (Q:=P) cp (by rw [i];decide +kernel)
      (top:=true) (fun _ => cop_defect ho he) (P:=fun l => l != 11231) (r:=5) (by rw [i];decide +kernel)
    rw [show k G=11231 by omega] at t;contradiction

theorem no_normal_q (ho : Odd (Nat.card G)) (he : Nat.card G=k G+262144)
    {Q : Subgroup G} [Q.Normal] (cq : Big3 (Nat.card Q)) (iq : Q.index=2187) : False := by
  have hG := Q.card_mul_index;rw [iq] at hG
  rcases cq with c|c
  · rw [c] at hG
    have t := pass_ok (consOk (primeRow (p:=11) (e:=2) (by decide +kernel) (by decide +kernel)) nilOk) ho
      (by decide +kernel : Nat.Prime 11) (e:=2) (Q:=Q) c (by rw [iq];decide +kernel)
      (top:=true) (fun _ => cop_defect ho he) (P:=fun l => l != 2483) (r:=3) (by rw [iq];decide +kernel)
    rw [show k G=2483 by omega] at t;contradiction
  · rw [c] at hG
    have t := pass_ok (consOk (primeRow (p:=5) (e:=3) (by decide +kernel) (by decide +kernel))
      (consOk (primeRow (p:=5) (e:=1) (by decide +kernel) (by decide +kernel)) nilOk)) ho
      (by decide +kernel : Nat.Prime 5) (e:=3) (Q:=Q) c (by rw [iq];decide +kernel)
      (top:=true) (fun _ => cop_defect ho he) (P:=fun l => l != 11231) (r:=3) (by rw [iq];decide +kernel)
    rw [show k G=11231 by omega] at t;contradiction
end Kourovka2052
