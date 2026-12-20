module

public import Kourovka2052.Program

@[expose] public section

noncomputable section
namespace Kourovka2052
open Subgroup SemidirectProduct
variable {N H : Type*} [Group N] [Group H] [Finite N] [Finite H]

/-- A nonempty solution set for b is a translate of the homogeneous one. -/
theorem w_le (σ τ : MulAut N) : w σ τ ≤ w σ 1 := by
  classical
  let := Fintype.ofFinite N
  unfold w
  rw [← sum_fibers (fun z : lifts σ τ => z.1.1),← sum_fibers (fun z : lifts σ 1 => z.1.1)]
  apply Finset.sum_le_sum
  intro a _
  by_cases ne : Nonempty {z : lifts σ τ // z.1.1=a}
  · have step (z : {z : lifts σ τ // z.1.1=a}) : a * σ z.1.1.2=z.1.1.2 * τ a := by
      obtain ⟨⟨⟨x,b⟩,h⟩,e⟩ := z
      change x=a at e;subst x;exact h
    let z := Classical.choice ne
    have aux (b : {z : lifts σ τ // z.1.1=a}) : a * σ (b.1.1.2*z.1.1.2⁻¹) = b.1.1.2*z.1.1.2⁻¹*a := by
      have e : τ a * (σ z.1.1.2)⁻¹=z.1.1.2⁻¹*a := by
        rw [eq_inv_mul_iff_mul_eq,← mul_assoc,← step,mul_inv_cancel_right]
      rw [map_mul,map_inv,← mul_assoc,step,mul_assoc,e,mul_assoc]
    let f : {z : lifts σ τ // z.1.1=a} → {z : lifts σ 1 // z.1.1=a} :=
      fun b => ⟨⟨(a,b.1.1.2*z.1.1.2⁻¹),aux b⟩,rfl⟩
    apply Nat.card_le_card_of_injective f
    intro x y h
    exact Subtype.ext (Subtype.ext (Prod.ext (x.2.trans y.2.symm)
      (mul_right_cancel (congrArg (fun z : {z : lifts σ 1 // z.1.1=a} => z.1.1.2) h))))
  have : IsEmpty {z : lifts σ τ // z.1.1=a} := not_nonempty_iff.mp ne
  simp

theorem w_power_le (σ τ : MulAut N) (i : ℕ) : w σ τ ≤ w (σ^i) 1 := by
  apply (w_le σ τ).trans
  rw [← w_pow σ i,w_comm]
  exact w_le _ _

theorem k_upper (φ : H →* MulAut N) (u : ℕ)
    (hu : ∀ x : H, x ∉ φ.ker → ∀ τ : MulAut N, w (φ x) τ ≤ u * Nat.card N) :
    k (N ⋊[φ] H) * Nat.card H ≤ u * Nat.card H ^ 2 + Nat.card N * Nat.card φ.ker ^ 2 := by
  classical
  let := Fintype.ofFinite (pairs H)
  let P := fun p : pairs H => p.1.1 ∈ φ.ker ∧ p.1.2 ∈ φ.ker
  have hw (p : pairs H) : w (φ p.1.1) (φ p.1.2) ≤
      u * Nat.card N + (if P p then k N * Nat.card N else 0) := by
    split
    · rename_i h; rw [show φ p.1.1 = 1 from h.1,show φ p.1.2 = 1 from h.2,w_one];omega
    · rename_i h;rw [add_zero]
      by_cases ha : p.1.1 ∈ φ.ker
      · rw [w_comm]; exact hu _ (fun hb => h ⟨ha,hb⟩) _
      exact hu _ ha _
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => hw p)
  have aux (a : ℕ) : (∑ p : pairs H, if P p then a else 0) = k φ.ker * Nat.card φ.ker * a := by
    rw [← Finset.sum_filter P (fun _ => a), Finset.sum_const, smul_eq_mul, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]; exact congrArg (· * a) (pair_sub_card φ.ker)
  simp only [Finset.sum_add_distrib,semis_sum,aux,Finset.sum_const,smul_eq_mul,
    Finset.card_univ,← Nat.card_eq_fintype_card,pair_eq] at h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card N from Nat.card_pos)
  have a := Nat.mul_le_mul_right (Nat.card H*(u*Nat.card N)) (k_le H)
  have b := Nat.mul_le_mul (Nat.mul_le_mul_right (Nat.card φ.ker) (k_le φ.ker))
    (Nat.mul_le_mul_right (Nat.card N) (k_le N))
  nlinarith only [h,a,b]

theorem fixed11 {P : Subgroup (MulAut N)} (hi : Nat.card P=11) (cn : Nat.card N=2187) :
    k (fixed P) ≤ 9 := by
  have h := fixed_lt P (by omega)
  have t := fixed_congr (by decide +kernel : Nat.Prime 11) P (IsPGroup.of_card (n:=1) hi)
  have d := (fixed P).card_subgroup_dvd_card
  rw [cn] at h t d
  have w : ∀ i : Fin 2187, i.val ∣ 2187 → 2187 % 11=i.val%11 → i.val ≤ 9 := by decide +kernel
  exact (k_le _).trans (w ⟨_,h⟩ d t)

theorem end121 (φ : H →* MulAut N) (cn : Nat.card N=2187) (ch : Nat.card H=121)
    (hk : k (N ⋊[φ] H)=2483) : False := by
  have hp : Nat.Prime 11 := by decide +kernel
  have : Fact (Nat.Prime 11) := ⟨hp⟩
  have : IsMulCommutative H := small_ab hp (Or.inr ch)
  have d : φ.ker.index ∣ 11^2 := φ.ker.index_dvd_card.trans (show Nat.card H ∣ 11^2 by rw [ch];decide +kernel)
  rcases card_cases hp d with hi|hi|hi
  · rw [k_trivial hi,(k_eq_iff H).mpr inferInstance,ch] at hk;omega
  · have f := fixed11 ((range_card φ).trans hi) cn
    have cc := φ.ker.index_mul_card
    rw [hi,ch] at cc
    have e := k_prime_act φ hp hi (by rw [cn];decide +kernel)
    rw [hk,(k_eq_iff H).mpr inferInstance,ch,(k_eq_iff φ.ker).mpr inferInstance] at e
    rw [show Nat.card φ.ker=11 by omega] at e
    by_cases hn : IsMulCommutative N
    · rw [(k_eq_iff N).mpr hn,cn] at e;omega
    · have b := cp_bound (G:=N) (s:=3) (by rw [cn];exact small_pp (e:=7) (by decide +kernel)) (by decide +kernel) hn
      rw [cn] at b;omega
  · have u : ∀ x, x ∉ φ.ker → ∀ τ, w (φ x) τ ≤ 9 * Nat.card N := by
      intro x hx τ
      have e : φ x ^ (11^2) = 1 := by rw [← map_pow,show 11^2=Nat.card H from ch.symm,pow_card_eq_one',map_one]
      obtain ⟨i,ho⟩ : ∃ i : ℕ, orderOf (φ x ^ i) = 11 := by
        by_cases a : φ x ^ 11=1
        · exact ⟨1,by rw [pow_one];exact orderOf_eq_prime_iff.mpr ⟨a,hx⟩⟩
        exact ⟨11,orderOf_eq_prime_iff.mpr ⟨by rw [← pow_mul];exact e,a⟩⟩
      let P := zpowers (φ x ^ i)
      have cp : Nat.card P=11 := (Nat.card_zpowers _).trans ho
      let σ : P := ⟨_,mem_zpowers _⟩
      have ne : σ≠1 := fun h => (orderOf_eq_prime_iff.mp ho).2 (congrArg Subtype.val h)
      have hs : w (φ x ^ i) 1 = _ := w_fixed hp cp (by rw [cn];decide +kernel) σ ne
      exact (w_power_le _ _ i).trans (hs.trans_le (Nat.mul_le_mul_right _ (fixed11 cp cn)))
    have a := k_upper φ 9 u
    have b := φ.ker.index_mul_card
    rw [hi,ch] at b
    rw [hk,ch,cn,show Nat.card φ.ker=1 by omega] at a
    omega
end Kourovka2052
