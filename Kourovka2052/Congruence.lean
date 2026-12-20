module

public import Kourovka2052.Parity

@[expose] public section

noncomputable section
namespace Kourovka2052
open Subgroup
variable {G : Type*} [Group G] [Finite G]

theorem card_lt_of_index {N : Subgroup G} (hi : 1 < N.index) : Nat.card N < Nat.card G := by
  simpa only [one_mul,index_mul_card] using Nat.mul_lt_mul_of_pos_right hi (show 0 < Nat.card N from Nat.card_pos)

theorem index_lt_of_card {N : Subgroup G} (hc : 1 < Nat.card N) : N.index < Nat.card G := by
  simpa only [mul_one,index_mul_card] using Nat.mul_lt_mul_of_pos_left hc
    (show 0 < N.index from Nat.pos_of_ne_zero index_ne_zero_of_finite)

theorem card_prime_subgroup {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card G) :
    ∃ S : Subgroup G, Nat.card S = p := by
  have : Fact p.Prime := ⟨hp⟩
  simpa using Sylow.exists_subgroup_card_pow_prime (G := G) (n := 1) p (by simpa)

theorem prime_index_ab {G : Type*} [Group G] [Finite G] [IsMulCommutative G] (h : 1 < Nat.card G) :
    ∃ N : Subgroup G, N.index.Prime := by
  by_cases hp : (Nat.card G).Prime
  · exact ⟨⊥,by simpa⟩
  let p := (Nat.card G).minFac
  have hpr : p.Prime := Nat.minFac_prime h.ne'
  obtain ⟨S,hS⟩ := card_prime_subgroup hpr (Nat.minFac_dvd (Nat.card G))
  have hs : S ≠ ⊤ := by
    intro he
    rw [he,card_top] at hS
    exact hp (hS.symm ▸ hpr)
  have : S.Normal := S.normal_of_isMulCommutative
  have lt : Nat.card (G ⧸ S) < Nat.card G := index_lt_of_card (N := S) (by rw [hS]; exact hpr.one_lt)
  have : IsMulCommutative (G ⧸ S) := ⟨⟨fun x y => by
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective S x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective S y
    rw [← map_mul,← map_mul,mul_comm']⟩⟩
  obtain ⟨K,hK⟩ := prime_index_ab (G := G ⧸ S) (one_lt_index_of_ne_top hs)
  exact ⟨K.comap (QuotientGroup.mk' S), by rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective S)]; exact hK⟩
termination_by Nat.card G

theorem prime_index [Group.IsSolvable G] (h : 1 < Nat.card G) :
    ∃ N : Subgroup G, N.Normal ∧ N.index.Prime := by
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp h
  have he : 1 < Nat.card (Group.Abelianization G) := one_lt_index_of_ne_top
    (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
  let : Finite (Group.Abelianization G) := inferInstanceAs (Finite (G ⧸ commutator G))
  obtain ⟨K,hK⟩ := prime_index_ab he
  let π : G →* Group.Abelianization G := QuotientGroup.mk' (commutator G)
  have hs : Function.Surjective π := QuotientGroup.mk'_surjective _
  exact ⟨K.comap π, inferInstance, by rw [index_comap_of_surjective _ hs]; exact hK⟩

private theorem prime_arith {p m l w z d : ℕ} (hp : Odd p) (hm : Odd m) (hw : Odd w)
    (hp2 : p^2 ≡ 1 [MOD d]) (he : p*z+w=l+p^2*w) (ih : m ≡ l [MOD 2*d]) :
    p*m ≡ z [MOD 2*d] := by
  have t : p^2*m+w ≡ m+p^2*w [MOD 2*d] := by
    obtain ⟨i,rfl⟩ := hm
    obtain ⟨j,rfl⟩ := hw
    have a := (hp2.mul_right i).mul_left' 2
    have b := (hp2.mul_right j).mul_left' 2
    have t := (a.add b.symm).add_right (p^2+1)
    convert t using 1 <;> ring
  have cp : Nat.gcd (2*d) p = 1 := by
    have h1 : Nat.Coprime p 2 := by simpa [Nat.coprime_two_right] using hp
    have h2 : Nat.Coprime (p^2) d := by
      unfold Nat.ModEq at hp2
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,hp2,← Nat.gcd_rec]; simp
    exact (h1.mul_right (h2.of_dvd_left (dvd_pow_self _ (by decide +kernel : 2 ≠ 0)))).symm
  apply Nat.ModEq.cancel_left_of_coprime cp
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl w)
  rw [he,← mul_assoc,← sq]
  exact t.trans (ih.add_right _)

/-- A uniform odd-order congruence for solvable groups. -/
theorem class_mod {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] (ho : Odd (Nat.card G)) {d : ℕ}
    (hd : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p^2 ≡ 1 [MOD d]) :
    Nat.card G ≡ k G [MOD 2*d] := by
  by_cases hn : 1 < Nat.card G
  · obtain ⟨N,hN,hp⟩ := prime_index hn
    have lt := card_lt_of_index hp.one_lt
    have hm := ho.of_dvd_nat N.card_subgroup_dvd_card
    have ih := class_mod hm (d := d) (fun p a b => hd p a (b.trans N.card_subgroup_dvd_card))
    rw [← N.index_mul_card]
    exact prime_arith (ho.of_dvd_nat N.index_dvd_card) hm (odd_f ho N hp.one_lt)
      (hd _ hp N.index_dvd_card) (prime_formula N hp rfl) ih
  · have h := k_pos G
    have l := k_le G
    rw [show Nat.card G = k G by omega]
termination_by Nat.card G

theorem burnside [Group.IsSolvable G] (ho : Odd (Nat.card G)) : Nat.card G ≡ k G [MOD 16] := by
  apply class_mod ho (d := 8)
  intro p _ hp
  have h := Nat.odd_iff.mp (ho.of_dvd_nat hp)
  have w : (p%8)^2%8 = 1 := by
    have : ∀ a : Fin 8, a.val % 2 = 1 → a.val ^ 2 % 8 = 1 := by decide +kernel
    exact this ⟨p%8,by omega⟩ (by dsimp; omega)
  show p^2%8=1%8
  rwa [Nat.pow_mod]

theorem three_dvd [Group.IsSolvable G] (ho : Odd (Nat.card G))
    (he : Nat.card G = k G + 262144) : 3 ∣ Nat.card G := by
  by_contra hn
  have t := class_mod ho (d := 3) (fun p _ hp => by
    have n : ¬3 ∣ p := fun h => hn (h.trans hp)
    show p^2%3=1%3
    rw [Nat.pow_mod]
    have : p%3=1 ∨ p%3=2 := by omega
    rcases this with h|h <;> rw [h])
  unfold Nat.ModEq at t
  omega
end Kourovka2052
