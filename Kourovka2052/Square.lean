module

public import Kourovka2052.Quadratic

@[expose] public section

/-! Odd solvable coprime actions on abelian groups of prime-square order
have abelian image. A prime-index induction plus two elementary roots,
not a cross-characteristic lifting theorem. -/
noncomputable section
namespace Kourovka2052
open Subgroup
variable {A H : Type*} [Group A] [Group H]

theorem odd_sq_comm {x y : H} {m : ℕ} (ho : Odd m) (he : x^m=1)
    (h : Commute (x^2) y) : Commute x y := by
  obtain ⟨i,rfl⟩ := ho
  rw [pow_succ,pow_mul] at he
  rw [← inv_eq_of_mul_eq_one_right he]
  exact (h.pow_left i).inv_left

theorem cyclic_decomp [Finite H] (K : Subgroup H) [K.Normal] [IsCyclic (H ⧸ K)] :
    ∃ g : H, ∀ x : H, ∃ i : ℕ, ∃ k : K, x=g^i*k := by
  obtain ⟨z,hz⟩ := IsCyclic.exists_monoid_generator (α := H ⧸ K)
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective K z
  refine ⟨g,fun x => ?_⟩
  obtain ⟨i,e⟩ := (Submonoid.mem_powers_iff _ _).mp (hz (QuotientGroup.mk' K x))
  rw [← map_pow] at e
  exact ⟨i,⟨_,QuotientGroup.eq.mp e⟩,(mul_inv_cancel_left _ _).symm⟩

theorem comm_lift [Finite H] (φ : H →* A) (K : Subgroup H) [K.Normal] [IsCyclic (H ⧸ K)]
    (h : ∀ g : H, ∀ b : K, Commute (φ g) (φ b)) : ∀ x y, Commute (φ x) (φ y) := by
  obtain ⟨g,e⟩ := cyclic_decomp K
  intro x y
  obtain ⟨i,b,rfl⟩ := e x
  obtain ⟨j,c,rfl⟩ := e y
  rw [map_mul,map_mul,map_pow,map_pow]
  exact ((Commute.refl _).pow_left i |>.pow_right j |>.mul_right ((h g c).pow_left i)).mul_left
    ((h g b).symm.pow_right j |>.mul_right (h b c))

variable [Finite A] [IsMulCommutative A] {q : ℕ}

omit [Finite A] in
private theorem goodAxes {σ g : MulAut A} (hq : q.Prime)
    (a : Axes q (diff σ).ker (diff σ).range) (h : Commute σ (g*σ*g⁻¹)) :
    (∀ x ∈ (diff σ).ker, (g^2 : MulAut A) x ∈ (diff σ).ker) ∧
    (∀ y ∈ (diff σ).range, (g^2 : MulAut A) y ∈ (diff σ).range) := by
  rw [sq]
  rcases preserved_or_swap hq a h with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact ⟨fun x hx => h1 _ (h1 x hx),fun y hy => h2 _ (h2 y hy)⟩
  exact ⟨fun x hx => h2 _ (h1 x hx),fun y hy => h1 _ (h2 y hy)⟩

private theorem fix_central [Finite H] (hq : q.Prime) (ha : Nat.card A=q^2)
    (ho : Odd (Nat.card H)) (hc : (Nat.card A).Coprime (Nat.card H))
    (φ : H →* MulAut A) (B : Subgroup H) [hB : B.Normal]
    (ab : ∀ b c : B, Commute (φ b) (φ c)) (g : H) (b : B) : Commute (φ g) (φ b) := by
  apply odd_sq_comm ho (by rw [← map_pow,pow_card_eq_one',map_one])
  let u (x : H) (z : B) : B := ⟨x*z*x⁻¹,hB.conj_mem _ z.2 x⟩
  have eu (x : H) (z : B) : φ (u x z) = φ x * φ z * (φ x)⁻¹ := by
    change φ (x*z.val*x⁻¹) = _; rw [map_mul,map_mul,map_inv]
  by_cases fixedCase : ∃ z : B, φ z ≠ 1 ∧ ∃ x : A, x≠1 ∧ φ z x=x
  · obtain ⟨z,hz,e⟩ := fixedCase
    have a := axes_diff hq ha (σ := φ z) (by rw [← map_pow,pow_card_eq_one',map_one]) hc hz e
    exact axes_comm hq a (goodAxes hq a (by rw [← eu]; exact ab z (u g z))) (comm_preserves (ab z b))
  have free (a d : B) (hne : φ a ≠ φ d) : ∀ x : A, φ a x = φ d x → x = 1 := by
    intro x e
    by_contra hx
    apply fixedCase
    refine ⟨d⁻¹ * a,?_,x,hx,?_⟩
    · simp only [coe_mul,coe_inv,map_mul,map_inv,ne_eq,inv_mul_eq_one];exact Ne.symm hne
    · simp only [coe_mul,coe_inv,map_mul,map_inv,MulAut.mul_apply,e]
      exact (φ d).symm_apply_apply _
  obtain ⟨j,κ,r⟩ := quadratic hq ha (φ b)
  let a := u g b
  let c := u (g^2) b
  have ra : Quad (φ a) j κ := by unfold a;rw [eu];exact quad_conj r _
  have rc : Quad (φ c) j κ := by unfold c;rw [eu];exact quad_conj r _
  by_cases e : φ b = φ a
  · have e' : Commute (φ g) (φ b) := mul_inv_eq_iff_eq_mul.mp ((eu g b).symm.trans e.symm)
    exact e'.pow_left 2
  by_cases e' : φ b = φ c
  · rw [← map_pow];exact mul_inv_eq_iff_eq_mul.mp ((eu (g^2) b).symm.trans e'.symm)
  have eq : φ a = φ c := MulEquiv.ext fun x => mul_left_cancel
    ((quad_root r ra (ab b a) (free b a e) x).trans (quad_root r rc (ab b c) (free b c e') x).symm)
  have ce : φ c = φ g * φ a * (φ g)⁻¹ := by
    unfold a c
    rw [eu,eu,map_pow,sq,mul_inv_rev];simp only [mul_assoc]
  exact (e (mul_left_cancel (mul_right_cancel (((eu g b).symm.trans eq).trans ce)))).elim

theorem square_comm {H : Type*} [Group H] [Finite H] [Group.IsSolvable H]
    (hq : q.Prime) (ha : Nat.card A=q^2) (ho : Odd (Nat.card H))
    (hc : (Nat.card A).Coprime (Nat.card H)) (φ : H →* MulAut A) :
    ∀ x y, Commute (φ x) (φ y) := by
  by_cases hn : 1 < Nat.card H
  · obtain ⟨B,hB,hp⟩ := prime_index hn
    have lt := card_lt_of_index hp.one_lt
    have : Fact B.index.Prime := ⟨hp⟩
    have : IsCyclic (H ⧸ B) := isCyclic_of_prime_card (p := B.index) rfl
    exact comm_lift φ B (fix_central hq ha ho hc φ B (square_comm hq ha (ho.of_dvd_nat B.card_subgroup_dvd_card)
      (hc.of_dvd_right B.card_subgroup_dvd_card) (φ.comp B.subtype)))
  have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp (by have := Nat.card_pos (α := H);omega)).1
  exact fun x y => by rw [Subsingleton.elim y x]
termination_by Nat.card H
end Kourovka2052
