module

public import Kourovka2052.Top

@[expose] public section

noncomputable section
namespace Kourovka2052
open Subgroup
variable {G : Type*} [Group G] [Finite G] {p : ℕ}

theorem prime_cube (hp : p.Prime) (h : Nat.card G=p^3) (hna : ¬ IsMulCommutative G) : k G + 1 = p^2+p := by
  classical
  let := Fintype.ofFinite G
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [h];exact one_lt_pow₀ hp.one_lt (by decide +kernel))
  have h0 := Finite.one_lt_card_iff_nontrivial.mpr (IsPGroup.of_card h).center_nontrivial
  have sm : Small p (Nat.card G) := by rw [h];exact small_pp hp
  have hc : Nat.card (center G) = p := by
    apply Nat.le_antisymm _ (sm _ (center G).card_subgroup_dvd_card h0)
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hp.pos 2)
    rw [← pow_succ,← h];exact center_bound sm hna
  let C := fun x : G => centralizer ({x} : Set G)
  have cn (x : G) (hx : x ∉ center G) : p * Nat.card (C x) = Nat.card G := by
    have hn : C x ≠ ⊤ := by
      intro ht;apply hx
      exact mem_center_iff.mpr fun y => mem_centralizer_singleton_iff.mp (show y ∈ C x by rw [ht]; exact mem_top _)
    have lt : center G < C x := lt_of_le_not_ge (fun y hy => mem_centralizer_singleton_iff.mpr
      ((mem_center_iff.mp hy) x).symm) fun w => hx (w (mem_centralizer_singleton_iff.mpr rfl))
    have hl := card_lt_of_lt lt
    rw [hc] at hl
    apply Nat.le_antisymm ((Nat.mul_le_mul_right _ (sm _ (C x).index_dvd_card
      (one_lt_index_of_ne_top hn))).trans_eq (C x).index_mul_card)
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp (show Nat.card (C x) ∣ p^3 by rw [← h];exact card_subgroup_dvd_card _)
    rw [hi] at hl
    have h2 : 2 ≤ i := by
      by_contra! hi
      exact hl.not_ge ((Nat.pow_le_pow_right hp.pos (show i≤1 by omega)).trans_eq (pow_one _))
    rw [h,hi,mul_comm p,← pow_succ]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  let n := Nat.card G
  have w (x : G) : p * Nat.card (C x) + (if x ∈ center G then n else 0) =
      n + (if x ∈ center G then p*n else 0) := by
    split
    · rename_i hx
      have he : C x = ⊤ := top_unique fun y _ => mem_centralizer_singleton_iff.mpr (mem_center_iff.mp hx y)
      rw [he,card_top,add_comm]
    · rename_i hx;rw [cn x hx]
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => w x)
  have aux (a : ℕ) : (∑ x : G, if x ∈ center G then a else 0) = p*a := by
    rw [← Finset.sum_filter (fun x => x ∈ center G) (fun _ => a),Finset.sum_const,smul_eq_mul,← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card];exact congrArg (· * a) hc
  simp only [C,Finset.sum_add_distrib,← Finset.mul_sum,sum_centralizer,aux,Finset.sum_const,smul_eq_mul,
    Finset.card_univ,← Nat.card_eq_fintype_card,n] at e
  rw [h] at e
  apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 4)
  nlinarith only [e]
end Kourovka2052
