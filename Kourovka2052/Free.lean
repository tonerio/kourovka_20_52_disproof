module

public import Kourovka2052.Out

@[expose] public section

/-! Fixed-point-free image, including all actions on a prime-order group. -/
noncomputable section
namespace Kourovka2052
open Subgroup SemidirectProduct
variable {N H G : Type*} [Group N] [Group H] [Group G]

def Free (φ : H →* MulAut N) := ∀ x, x ∉ φ.ker → ∀ z : N, φ x z = z → z = 1

theorem prime_free (φ : H →* MulAut N) {q : ℕ} (hq : q.Prime) (h : Nat.card N = q) : Free φ := by
  intro x hx z hz
  by_contra hn
  apply hx
  apply MonoidHom.mem_ker.mpr
  apply MulEquiv.ext
  intro y
  obtain ⟨a,rfl⟩ := prime_gen hq h hn y
  rw [map_pow,hz];rfl

theorem w_free [Finite N] [IsMulCommutative N] (σ τ : MulAut N)
    (h : ∀ z, σ z = z → z = 1) : w σ τ = Nat.card N := by
  let δ := fun b => b * (σ b)⁻¹
  have hi : Function.Injective δ := by
    intro a b e
    unfold δ at e
    rw [mul_inv_eq_iff_eq_mul,mul_assoc] at e
    have d := h (b⁻¹*a) (by rw [map_mul,map_inv]; exact (inv_mul_eq_iff_eq_mul.mpr e).symm)
    exact (inv_mul_eq_one.mp d).symm
  have aux (a b : N) : a * σ b = b * τ a ↔ δ b = a * (τ a)⁻¹ := by
    unfold δ
    rw [mul_inv_eq_iff_eq_mul,mul_assoc, mul_comm' (τ a)⁻¹,← mul_assoc,eq_comm (a := b),mul_inv_eq_iff_eq_mul]
  apply Nat.card_congr
  apply Equiv.ofBijective (fun p : lifts σ τ => p.1.1)
  constructor
  · intro a b he
    apply Subtype.ext
    exact Prod.ext he (hi (((aux _ _).mp a.2).trans (by rw [show a.1.1=b.1.1 from he]; exact ((aux _ _).mp b.2).symm)))
  · intro a
    obtain ⟨b,hb⟩ := Finite.surjective_of_injective hi (a * (τ a)⁻¹)
    exact ⟨⟨(a,b),(aux a b).mpr hb⟩,rfl⟩

variable [Finite H] [Finite N]

theorem k_free [IsMulCommutative N] {φ : H →* MulAut N} (h : Free φ) :
    φ.ker.index * k (N ⋊[φ] H) = φ.ker.index * k H + (Nat.card N - 1) * k φ.ker := by
  have e := k_kernel φ 1 (by
    intro a b _ he
    rw [one_mul]
    by_cases ha : a ∈ φ.ker
    · rw [w_comm]; exact w_free _ _ (h b (fun hb => he ⟨ha,hb⟩))
    exact w_free _ _ (h a ha))
  rw [(k_eq_iff N).mpr inferInstance,one_mul,mul_one] at e
  have eq := congrArg (· * k φ.ker) (Nat.sub_add_cancel (show 1 ≤ Nat.card N from Nat.card_pos))
  nlinarith only [e,eq]

omit [Finite H] in
theorem prime_range (φ : H →* MulAut N) {q : ℕ} (hq : q.Prime) (h : Nat.card N = q) :
    φ.ker.index ∣ q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  have : IsCyclic N := isCyclic_of_prime_card h
  have d := φ.range.card_subgroup_dvd_card
  rw [range_card,IsCyclic.card_mulAut,h,Nat.totient_prime hq] at d
  exact d

theorem k_prime (φ : H →* MulAut N) {q : ℕ} (hq : q.Prime) (h : Nat.card N = q) :
    φ.ker.index * k (N ⋊[φ] H) = φ.ker.index * k H + (q-1) * k φ.ker := by
  have : Fact q.Prime := ⟨hq⟩
  have : IsCyclic N := isCyclic_of_prime_card h
  exact (k_free (prime_free φ hq h)).trans (by rw [h])

/-- Raw data lifted from an arbitrary normal Hall subgroup of prime size. -/
theorem prime_peel [Finite G] (Q : Subgroup G) [Q.Normal] {q : ℕ} (hq : q.Prime) (cq : Nat.card Q = q)
    (hc : ¬ q ∣ Q.index) : ∃ H : Subgroup G, Nat.card H = Q.index ∧
    ∃ K : Subgroup H, K.Normal ∧ K.index ∣ q - 1 ∧ K.index * k G = K.index * k H + (q-1) * k K := by
  obtain ⟨H,h⟩ := exists_right_complement'_of_coprime (N := Q) (by rw [cq]; exact hq.coprime_iff_not_dvd.mpr hc)
  exact ⟨H,h.symm.index_eq_card.symm,(act Q H).ker,inferInstance,prime_range _ hq cq,
    by rw [k_split h];exact k_prime _ hq cq⟩
end Kourovka2052
