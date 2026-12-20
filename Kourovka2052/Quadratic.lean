module

public import Kourovka2052.Lines

@[expose] public section

/-! Quadratic identity on an abelian group of prime-square order. -/
noncomputable section
namespace Kourovka2052
open Subgroup
variable {A : Type*} [Group A] [Finite A] [IsMulCommutative A] {q : ℕ}

def Quad (σ : MulAut A) (j : ℕ) (κ : A → A) : Prop :=
    (∀ y, σ (σ y) = κ y * (σ y)^j) ∧ (∀ e : MulAut A, ∀ y, κ (e y) = e (κ y))

omit [Finite A] [IsMulCommutative A] in
theorem quad_conj {σ : MulAut A} {κ : A → A} {j : ℕ} (h : Quad σ j κ) (g : MulAut A) :
    Quad (g*σ*g⁻¹) j κ := by
  refine ⟨?_,h.2⟩
  intro x
  obtain ⟨x,rfl⟩ := g.surjective x
  change g (σ (g.symm (g (σ (g.symm (g x)))))) = _ * (g (σ (g.symm (g x))))^j
  rw [g.symm_apply_apply,g.symm_apply_apply,h.1,map_mul,map_pow,h.2]

omit [IsMulCommutative A] in
private theorem power_on_small (hq : q.Prime) (S : Subgroup A) (hs : Nat.card S ∣ q)
    (σ : MulAut A) (hσ : ∀ y ∈ S, σ y ∈ S) : ∃ i : ℕ, ∀ y ∈ S, σ y=y^i := by
  rcases hq.eq_one_or_self_of_dvd _ hs with he|he
  · refine ⟨1,fun y hy => ?_⟩
    rw [S.eq_bot_of_card_eq he] at hy; simp [mem_bot.mp hy]
  have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by rw [he]; exact hq.one_lt)
  obtain ⟨x,hx⟩ := exists_ne (1:S)
  have hn : x.val ≠ 1 := fun h => hx (Subtype.ext h)
  obtain ⟨i,hi⟩ := prime_pow_mem hq he x.2 hn _ (hσ _ x.2)
  refine ⟨i,fun y hy => ?_⟩
  obtain ⟨r,rfl⟩ := prime_pow_mem hq he x.2 hn _ hy
  rw [map_pow,← hi,← pow_mul,← pow_mul,mul_comm i]

omit [IsMulCommutative A] in
private theorem line_or_top (hq : q.Prime) (ha : Nat.card A=q^2) {X S : Subgroup A}
    (hx : Nat.card X=q) (le : X ≤ S) : S=X ∨ S=⊤ := by
  by_cases he : S=X
  · exact Or.inl he
  right
  have lt := card_lt_of_lt (lt_of_le_of_ne le (Ne.symm he))
  rw [hx] at lt
  by_contra hn
  have w := line hq ha ((S.one_lt_card_iff_ne_bot).mp (hq.one_lt.trans lt)) hn
  exact lt.ne w.symm

theorem quadratic (hq : q.Prime) (ha : Nat.card A=q^2) (σ : MulAut A) :
    ∃ j κ, Quad σ j κ := by
  let : CommGroup A := { (inferInstance : Group A) with mul_comm := fun x y => mul_comm' x y }
  obtain ⟨X,hx⟩ := card_prime_subgroup (G := A) hq (ha.symm ▸ dvd_pow_self q (by decide +kernel : (2:ℕ)≠0))
  by_cases hx' : ∀ x ∈ X, σ x ∈ X
  · obtain ⟨i,hi⟩ := power_on_small hq X (dvd_of_eq hx) σ hx'
    let δ : A →* A := { toFun := fun x => σ x * (x^i)⁻¹
                        map_one' := by simp
                        map_mul' := fun x y => by rw [map_mul,mul_pow,mul_inv_rev]; ac_rfl }
    have le : X ≤ δ.ker := fun x h => mul_inv_eq_one.mpr (hi x h)
    have hd : Nat.card δ.range ∣ q := by
      rw [range_card]
      have ex : X.index=q := Nat.eq_of_mul_eq_mul_right hq.pos (by rw [← hx,index_mul_card,ha,hx,sq])
      exact ex ▸ (index_dvd_of_le le)
    obtain ⟨b,hb⟩ := power_on_small hq δ.range hd σ (by
      rintro _ ⟨x,rfl⟩;exact ⟨σ x,by change σ (σ x)*(σ x ^ i)⁻¹ = σ (σ x * (x^i)⁻¹);rw [map_mul,map_inv,map_pow]⟩)
    refine ⟨i+b,fun y => (y^(i*b))⁻¹,fun y => ?_,fun e y => by rw [map_inv,map_pow]⟩
    have t := hb (δ y) ⟨y,rfl⟩
    change σ (σ y * (y^i)⁻¹)=(σ y*(y^i)⁻¹)^b at t
    rw [map_mul,map_inv,map_pow,mul_pow,inv_pow,← pow_mul,mul_inv_eq_iff_eq_mul] at t
    rw [t,pow_add]; simp only [mul_comm,mul_left_comm]
  push Not at hx'
  obtain ⟨x,hx0,hne⟩ := hx'
  have xn : x≠1 := by rintro rfl;exact hne (by simp)
  let Y := X ⊔ zpowers (σ x)
  have ht : Y=⊤ := (line_or_top hq ha hx (show X≤Y from le_sup_left)).resolve_left (by
    intro e; exact hne (e ▸ (show σ x∈Y from (show zpowers (σ x) ≤ Y from le_sup_right) (mem_zpowers _))))
  have gen (y : A) : ∃ a b : ℕ, y=x^a*(σ x)^b := by
    have hy : y∈Y := by rw [ht];exact mem_top _
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup_of_normal_left.mp hy
    obtain ⟨a,rfl⟩ := prime_pow_mem hq hx hx0 xn u hu
    obtain ⟨b,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hv)
    exact ⟨a,b,rfl⟩
  obtain ⟨i,j,h⟩ := gen (σ (σ x))
  refine ⟨j,fun y => y^i,fun y => ?_,fun e y => (map_pow e y i).symm⟩
  obtain ⟨u,v,rfl⟩ := gen y
  have he : σ (σ (σ x)) = (σ x)^i * (σ (σ x))^j := by
    simpa only [map_mul,map_pow] using congrArg σ h
  simp only [map_mul,map_pow]
  rw [he]
  conv => lhs; lhs; rw [h]
  simp only [mul_pow,← pow_mul,mul_comm,mul_left_comm,mul_assoc]

omit [Finite A] in
theorem quad_root {σ τ : MulAut A} {κ : A → A} {j : ℕ} (hs : Quad σ j κ) (ht : Quad τ j κ)
    (hc : Commute σ τ) (hf : ∀ y, σ y = τ y → y=1) (x : A) : σ x * τ x = x^j := by
  let : CommGroup A := { (inferInstance : Group A) with mul_comm := fun x y => mul_comm' x y }
  apply mul_inv_eq_one.mp
  apply hf
  rw [map_mul,map_mul,map_inv,map_pow,map_mul,map_mul,map_inv,map_pow,hs.1,ht.1,
    show σ (τ x) = τ (σ x) from DFunLike.congr_fun hc.eq x]
  simp [mul_comm,mul_left_comm,mul_assoc]
end Kourovka2052
