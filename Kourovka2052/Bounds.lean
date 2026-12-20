module

public import Mathlib.GroupTheory.CommutingProbability
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.ClassEquation
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.Transfer
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Commuting counts. All bounds are integral and require no solvability. -/
noncomputable section
namespace Kourovka2052
open Subgroup

abbrev k (G : Type*) [Group G] := Nat.card (ConjClasses G)
def pairs (G : Type*) [Group G] := {z : G × G // Commute z.1 z.2}
variable {G : Type*} [Group G]
instance [Finite G] : Finite (pairs G) := by unfold pairs; infer_instance

theorem pair_eq (G : Type*) [Group G] : Nat.card (pairs G) = k G * Nat.card G :=
  card_comm_eq_card_conjClasses_mul_card G

variable [Finite G]

theorem k_pos (G : Type*) [Group G] [Finite G] : 0 < k G := Nat.card_pos

theorem k_le (G : Type*) [Group G] [Finite G] : k G ≤ Nat.card G :=
  Nat.card_le_card_of_surjective (ConjClasses.mk (α := G)) (by rintro ⟨x⟩; exact ⟨x,rfl⟩)

theorem k_eq_iff (G : Type*) [Group G] [Finite G] : k G = Nat.card G ↔ IsMulCommutative G := by
  rw [← commProb_eq_one_iff, commProb_def', div_eq_one_iff_eq (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), Nat.cast_inj]

theorem sum_centralizer (G : Type*) [Group G] [Fintype G] :
    ∑ x : G, Nat.card (centralizer ({x} : Set G)) = k G * Nat.card G := by
  rw [← pair_eq, pairs, Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (Commute : G → G → Prop)),
    Nat.card_sigma]
  refine Finset.sum_congr rfl fun x _ => Nat.card_congr ?_
  exact Equiv.subtypeEquivRight (fun y => mem_centralizer_singleton_iff.trans eq_comm)

def Small (s n : ℕ) : Prop := ∀ d : ℕ, d ∣ n → 1 < d → s ≤ d

theorem small_odd {n : ℕ} (h : Odd n) : Small 3 n := by
  intro d hd hgt
  have := h.of_dvd_nat hd
  rw [Nat.odd_iff] at this
  omega

theorem index_center_lb {s : ℕ} (hs : Small s (Nat.card G)) (hna : ¬ IsMulCommutative G) :
    s ^ 2 ≤ (center G).index := by
  let z := (center G).index
  have nz : z ≠ 1 := by
    intro hz
    have htop := index_eq_one.mp hz
    apply hna
    exact ⟨⟨fun a b => mem_center_iff.mp (show b ∈ center G from htop.symm ▸ mem_top _) a⟩⟩
  have np : ¬ z.Prime := by
    intro hp
    have : Fact z.Prime := ⟨hp⟩
    have : IsCyclic (G ⧸ center G) := isCyclic_of_prime_card (p := z) rfl
    exact hna (isMulCommutative_of_isCyclic_quotient_center_self G)
  have hz : 0 < z := show 0 < Nat.card (G ⧸ center G) from Nat.card_pos
  exact (Nat.pow_le_pow_left (hs z.minFac ((Nat.minFac_dvd z).trans (center G).index_dvd_card)
    (Nat.minFac_prime nz).one_lt) 2).trans (Nat.minFac_sq_le_self hz np)

theorem center_bound {s : ℕ} (hs : Small s (Nat.card G)) (hna : ¬ IsMulCommutative G) :
    s ^ 2 * Nat.card (center G) ≤ Nat.card G :=
  (Nat.mul_le_mul_right _ (index_center_lb hs hna)).trans_eq (center G).index_mul_card

theorem class_bound_center {s : ℕ} (hs : Small s (Nat.card G)) :
    s * k G + Nat.card (center G) ≤ Nat.card G + s * Nat.card (center G) := by
  classical
  let := Fintype.ofFinite G
  let z := center G
  let n := Nat.card G
  have h (x : G) : s * Nat.card (centralizer ({x} : Set G)) + (if x ∈ z then n else 0) ≤
      n + (if x ∈ z then s*n else 0) := by
    split
    · have hle : Nat.card (centralizer ({x} : Set G)) ≤ n := Nat.card_le_card_of_injective
        (centralizer ({x} : Set G)).subtype Subtype.val_injective
      rw [add_comm n]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) _
    · rename_i hnx
      have hc : centralizer ({x} : Set G) ≠ ⊤ := by
        intro he
        apply hnx
        exact mem_center_iff.mpr fun y => mem_centralizer_singleton_iff.mp (by rw [he]; exact mem_top _)
      exact Nat.add_le_add_right ((Nat.mul_le_mul_right _ (hs _ (index_dvd_card _)
        (one_lt_index_of_ne_top hc))).trans_eq (index_mul_card _)) _
  have w := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  have e : (Finset.univ.filter fun x : G => x ∈ z).card = Nat.card (center G) := by
    rw [← Fintype.card_subtype]; exact (Nat.card_eq_fintype_card).symm
  have aux (c : ℕ) : (∑ x : G, if x ∈ z then c else 0) = Nat.card (center G) * c := by
    rw [← Finset.sum_filter (fun x => x ∈ z) (fun _ => c), Finset.sum_const, e, smul_eq_mul]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_centralizer, aux,
    Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card] at w
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n from Nat.card_pos)
  unfold n at *
  nlinarith only [w]

theorem cp_bound {s : ℕ} (hs : Small s (Nat.card G)) (hs1 : 1 ≤ s) (hna : ¬ IsMulCommutative G) :
    s ^ 3 * k G + Nat.card G ≤ (s ^ 2 + s) * Nat.card G := by
  have h := Nat.mul_le_mul_left (s ^ 2) (class_bound_center hs)
  have t := Nat.mul_le_mul_left (s-1) (center_bound hs hna)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hs1
  rw [Nat.add_sub_cancel_left] at t
  nlinarith only [h,t]

theorem odd_bound (ho : Odd (Nat.card G)) (hna : ¬ IsMulCommutative G) :
    27 * Nat.card (ConjClasses G) ≤ 11 * Nat.card G := by
  have h := cp_bound (small_odd ho) (by decide +kernel) hna
  unfold k at h
  omega

theorem order_window (ho : Odd (Nat.card G))
    (he : Nat.card G = Nat.card (ConjClasses G) + 16 * 16384) :
    262145 ≤ Nat.card G ∧ Nat.card G ≤ 442368 := by
  have hna : ¬IsMulCommutative G := by rw [← k_eq_iff]; unfold k; omega
  have h := odd_bound ho hna
  have h' := k_pos G
  unfold k at h'
  omega
end Kourovka2052
