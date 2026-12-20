module

public import Kourovka2052.Controls

@[expose] public section

/-! A universe-polymorphic formulation and the equality case of the sharp
commuting-probability estimate. -/
noncomputable section
namespace Kourovka2052
open Subgroup
variable {G : Type*} [Group G] [Finite G]

theorem no_defect_any (ho : Odd (Nat.card G)) : Nat.card G - k G ≠ 2^18 := by
  let e := (Finite.equivFin G).symm
  let _ := e.group
  have h := no_262144 (Fin (Nat.card G)) (by rw [Nat.card_fin];exact ho)
  change Nat.card (Fin (Nat.card G)) ≠ k (Fin (Nat.card G)) + 262144 at h
  rw [k_congr e.mulEquiv, Nat.card_fin] at h
  omega

theorem odd_commProb (ho : Odd (Nat.card G)) (hna : ¬IsMulCommutative G) :
    commProb G ≤ 11/27 := by
  rw [commProb_def',div_le_div_iff₀ (Nat.cast_pos.mpr Nat.card_pos) (by norm_num),mul_comm _ 27]
  exact_mod_cast odd_bound ho hna

theorem odd_extremal (ho : Odd (Nat.card G)) (hna : ¬IsMulCommutative G) :
    commProb G = 11/27 ↔ (center G).index=9 := by
  rw [commProb_def',div_eq_div_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (by norm_num),mul_comm _ 27]
  have hs := small_odd ho
  have c := (center G).index_mul_card
  constructor
  · intro he
    have h : 27*k G=11*Nat.card G := by exact_mod_cast he
    have b := center_bound hs hna
    have d := class_bound_center hs
    apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card (center G) from Nat.card_pos)
    omega
  intro hi
  classical
  let := Fintype.ofFinite G
  let C := fun x : G => centralizer ({x} : Set G)
  have step (x : G) : 3*Nat.card (C x) = Nat.card G + (if x ∈ center G then 2*Nat.card G else 0) := by
    split
    · rename_i h
      have e : C x=⊤ := top_unique fun y _ => mem_centralizer_singleton_iff.mpr (mem_center_iff.mp h y)
      rw [e,card_top];omega
    · rename_i h
      have lt : center G < C x := lt_of_le_not_ge (fun y hy => mem_centralizer_singleton_iff.mpr
        ((mem_center_iff.mp hy) x).symm) (fun le => h (le (mem_centralizer_singleton_iff.mpr rfl)))
      have d := index_dvd_of_le lt.le
      rw [hi] at d
      have ix : (C x).index=3 := by
        rcases card_cases (by decide +kernel : Nat.Prime 3) d with h1|h1|h1
        · exact (h (mem_center_iff.mpr fun y => mem_centralizer_singleton_iff.mp
            (show y∈C x by rw [index_eq_one.mp h1];exact mem_top _))).elim
        · exact h1
        · have t := card_lt_of_lt lt
          have u := (C x).index_mul_card
          rw [hi] at c;rw [h1] at u;omega
      rw [add_zero,← ix,index_mul_card]
  have t := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => step x)
  have a : (∑ x : G, if x ∈ center G then 2*Nat.card G else 0) = Nat.card (center G)*(2*Nat.card G) := by
    rw [← Finset.sum_filter (fun x => x ∈ center G) (fun _ => 2*Nat.card G),Finset.sum_const,smul_eq_mul,
      ← Fintype.card_subtype,← Nat.card_eq_fintype_card]
  simp only [C,← Finset.mul_sum,sum_centralizer,Finset.sum_add_distrib,a,Finset.sum_const,smul_eq_mul,
    Finset.card_univ,← Nat.card_eq_fintype_card] at t
  rw [hi] at c
  have e : 27*k G=11*Nat.card G := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card G from Nat.card_pos)
    nlinarith only [t,congrArg (· * Nat.card G) c]
  exact_mod_cast e
end Kourovka2052
