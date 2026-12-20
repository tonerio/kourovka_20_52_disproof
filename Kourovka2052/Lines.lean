module

public import Kourovka2052.Hall

@[expose] public section

/-! Elementary two-layer calculus. No linear representation theory. -/
noncomputable section
namespace Kourovka2052
open Subgroup
variable {A : Type*} [Group A] [Finite A] {q : ℕ}

theorem card_cases {m : ℕ} (hq : q.Prime) (hd : m ∣ q^2) : m=1 ∨ m=q ∨ m=q^2 := by
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hq).mp hd
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with h|h|h <;> rw [h] <;> simp

theorem line (hq : q.Prime) (ha : Nat.card A=q^2) {S : Subgroup A} (h1 : S ≠ ⊥) (h2 : S ≠ ⊤) :
    Nat.card S = q := by
  rcases card_cases hq (ha ▸ S.card_subgroup_dvd_card) with h|h|h
  · exact (h1 (eq_bot_of_card_eq _ h)).elim
  · exact h
  · exact (h2 (eq_top_of_card_eq _ (h.trans ha.symm))).elim

omit [Finite A] in
theorem prime_pow_mem (hq : q.Prime) {X : Subgroup A} (hx : Nat.card X=q) {x : A} (h : x ∈ X) (hn : x≠1)
    (y : A) (hy : y ∈ X) : ∃ i : ℕ, x^i=y := by
  obtain ⟨i,hi⟩ := prime_gen hq hx (show (⟨x,h⟩ : X) ≠ 1 from fun he => hn (congrArg Subtype.val he)) ⟨y,hy⟩
  exact ⟨i,congrArg Subtype.val hi⟩

omit [Finite A] in
theorem auto_comm_on (hq : q.Prime) {X : Subgroup A} (hx : Nat.card X=q) {σ τ : MulAut A}
    (hσ : ∀ a ∈ X, σ a ∈ X) (hτ : ∀ a ∈ X, τ a ∈ X) {x : A} (h : x ∈ X) : σ (τ x) = τ (σ x) := by
  by_cases e : x=1
  · simp [e]
  obtain ⟨i,hi⟩ := prime_pow_mem hq hx h e _ (hσ x h)
  obtain ⟨j,hj⟩ := prime_pow_mem hq hx h e _ (hτ x h)
  rw [← hj,← hi,map_pow,map_pow,← hi,← hj,← pow_mul,← pow_mul,mul_comm i j]

variable [IsMulCommutative A]

structure Axes (q : ℕ) (X Y : Subgroup A) : Prop where
  cx : Nat.card X=q
  cy : Nat.card Y=q
  dis : Disjoint X Y
  gen : Function.Surjective (fun z : X × Y => z.1.val*z.2.val)

theorem axes_diff (hq : q.Prime) (ha : Nat.card A=q^2) {σ : MulAut A} {m : ℕ}
    (hσ : σ^m=1) (hc : (Nat.card A).Coprime m) (hne : σ≠1) (hfix : ∃ x, x≠1 ∧ σ x=x) :
    Axes q (diff σ).ker (diff σ).range := by
  have h : (diff σ).ker ≠ ⊤ := fun he => hne (MulEquiv.ext fun x => (diff_ker _).mp
    (show x ∈ (diff σ).ker by rw [he];exact mem_top _))
  obtain ⟨x,hx,e⟩ := hfix
  have a := line hq ha (S := (diff σ).ker)
    (fun he => hx (mem_bot.mp (he ▸ (diff_ker σ).mpr e))) h
  have b := rc_mul (diff σ)
  rw [a,ha,sq] at b
  refine ⟨a,Nat.eq_of_mul_eq_mul_right hq.pos b,(split_diff hσ hc).symm,?_⟩
  intro x
  obtain ⟨⟨u,v⟩,e⟩ := (split_prod hσ hc).2 x
  exact ⟨(v,u),(mul_comm' _ _).trans e⟩

omit [Finite A] in
theorem comm_preserves {σ τ : MulAut A} (h : Commute σ τ) :
    (∀ x ∈ (diff σ).ker, τ x ∈ (diff σ).ker) ∧
    (∀ y ∈ (diff σ).range, τ y ∈ (diff σ).range) := by
  constructor
  · intro x hx
    rw [diff_ker,show σ (τ x)=τ (σ x) from DFunLike.congr_fun h.eq x,(diff_ker _).mp hx]
  · rintro _ ⟨x,rfl⟩
    exact ⟨τ x,by change τ x*(σ (τ x))⁻¹=τ (x*(σ x)⁻¹);rw [map_mul,map_inv,show σ (τ x)=τ (σ x) from DFunLike.congr_fun h.eq x]⟩

omit [Finite A] [IsMulCommutative A] in
theorem axes_comm (hq : q.Prime) {X Y : Subgroup A} (a : Axes q X Y) {σ τ : MulAut A}
    (hσ : (∀ x ∈ X, σ x ∈ X) ∧ (∀ y ∈ Y, σ y ∈ Y))
    (hτ : (∀ x ∈ X, τ x ∈ X) ∧ (∀ y ∈ Y, τ y ∈ Y)) : Commute σ τ := by
  apply MulEquiv.ext
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := a.gen z
  change σ (τ (x.val*y.val))=τ (σ (x.val*y.val))
  rw [map_mul,map_mul,map_mul,map_mul,auto_comm_on hq a.cx hσ.1 hτ.1 x.2,auto_comm_on hq a.cy hσ.2 hτ.2 y.2]

omit [Finite A] in
theorem diff_move {σ g : MulAut A} (x : A) :
    diff (g*σ*g⁻¹) (g x) = g (diff σ x) := by
  change g x*(g (σ (g.symm (g x))))⁻¹=g (x*(σ x)⁻¹)
  rw [g.symm_apply_apply,map_mul,map_inv]

omit [Finite A] in
theorem preserved_or_swap (hq : q.Prime) {σ g : MulAut A}
    (ha : Axes q (diff σ).ker (diff σ).range) (h : Commute σ (g*σ*g⁻¹)) :
    ((∀ x ∈ (diff σ).ker, g x ∈ (diff σ).ker) ∧ (∀ y ∈ (diff σ).range, g y ∈ (diff σ).range)) ∨
    ((∀ x ∈ (diff σ).ker, g x ∈ (diff σ).range) ∧ (∀ y ∈ (diff σ).range, g y ∈ (diff σ).ker)) := by
  let τ := g*σ*g⁻¹
  let X := (diff σ).ker
  let Y := (diff σ).range
  have pt := comm_preserves h
  have zero (T : Subgroup A) (ht : Nat.card T=q) (_hT : ∀ x ∈ T, τ x ∈ T) :
      (∀ x ∈ T, diff τ x = 1) ∨ ∀ x ∈ T, diff τ x=1 → x=1 := by
    by_cases all : ∀ x ∈ T, diff τ x=1
    · exact .inl all
    right
    intro x hx ex
    by_contra ne
    apply all
    intro y hy
    obtain ⟨i,rfl⟩ := prime_pow_mem hq ht hx ne y hy
    rw [map_pow,ex,one_pow]
  have memD {T : Subgroup A} (hT : ∀ x ∈ T, τ x ∈ T) {x} (hx : x ∈ T) : diff τ x ∈ T :=
    T.mul_mem hx (T.inv_mem (hT _ hx))
  have notboth : ¬ ((∀ x ∈ X, diff τ x=1) ∧ (∀ y ∈ Y, diff τ y=1)) := by
    rintro ⟨h1,h2⟩
    have he : ∀ z, diff σ z=1 := fun z => by
      obtain ⟨⟨x,y⟩,e⟩ := ha.gen (g z)
      apply g.injective
      rw [← diff_move,map_one,← e]
      change diff τ (x.val*y.val) = _
      rw [map_mul,h1 _ x.2,h2 _ y.2,one_mul]
    have : X = ⊤ := top_unique fun x _ => he x
    have hbot := ha.dis
    change Disjoint X Y at hbot
    have eb : Y = ⊥ := bot_unique fun x hx => mem_bot.mpr (disjoint_def.mp hbot (by rw [this];exact mem_top _) hx)
    have cy : Nat.card Y=q := ha.cy
    rw [eb,card_bot] at cy
    exact hq.ne_one cy.symm
  have aux {T S : Subgroup A} (dis : Disjoint T S)
      (gen : Function.Surjective (fun z : T × S => z.1.val*z.2.val))
      (hT : ∀ x ∈ T, τ x ∈ T) (hS : ∀ y ∈ S, τ y ∈ S)
      (hz : ∀ x ∈ T, diff τ x = 1 → x=1) :
      (∀ x ∈ X, g x ∈ S) ∧ ((∀ y ∈ S, diff τ y=1) → ∀ y ∈ Y, g y ∈ T) := by
    constructor
    · intro z hz'
      obtain ⟨⟨x,y⟩,e⟩ := gen (g z)
      change x.val*y.val = _ at e
      have t : diff τ (x.val*y.val) = 1 := by rw [e,show diff τ (g z)=_ from diff_move z,show diff σ z=1 from hz',map_one]
      rw [map_mul] at t
      have ht := hz x x.2 (disjoint_def.mp dis (memD hT x.2) (by
        rw [eq_inv_of_mul_eq_one_left t]; exact S.inv_mem (memD hS y.2)))
      rw [← e,ht,one_mul]; exact y.2
    · intro hf z hz'
      obtain ⟨a,rfl⟩ := hz'
      obtain ⟨⟨x,y⟩,e⟩ := gen (g a)
      change x.val*y.val = _ at e
      rw [← diff_move,← e]
      change diff τ (x.val*y.val) ∈ _
      rw [map_mul,hf y y.2,mul_one];exact memD hT x.2
  have gen : Function.Surjective (fun z : Y × X => z.1.val*z.2.val) := fun z => by
    obtain ⟨⟨x,y⟩,e⟩ := ha.gen z
    exact ⟨(y,x),(mul_comm' _ _).trans e⟩
  rcases zero X ha.cx pt.1 with h1|h1 <;> rcases zero Y ha.cy pt.2 with h2|h2
  · exact (notboth ⟨h1,h2⟩).elim
  · have t := aux ha.dis.symm gen pt.2 pt.1 h2; exact .inl ⟨t.1,t.2 h1⟩
  · have t := aux ha.dis ha.gen pt.1 pt.2 h1; exact .inr ⟨t.1,t.2 h2⟩
  · have t := (aux ha.dis.symm gen pt.2 pt.1 h2).1
    have u := (aux ha.dis ha.gen pt.1 pt.2 h1).1
    have : X=⊥ := bot_unique fun z hz => mem_bot.mpr (g.injective ((disjoint_def.mp ha.dis (t z hz) (u z hz)).trans (map_one g).symm))
    have cx : Nat.card X=q := ha.cx
    rw [this,card_bot] at cx
    exact (hq.ne_one cx.symm).elim
end Kourovka2052
