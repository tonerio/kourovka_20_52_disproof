module

public import Kourovka2052.Square
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

noncomputable section
namespace Kourovka2052
open Subgroup SemidirectProduct
variable {A H : Type*} [Group A] [Group H] {q : ℕ}

theorem prime_cyclic {q : ℕ} (hp : q.Prime) (h : Nat.card A=q) (φ : H →* MulAut A) : IsCyclic (H ⧸ φ.ker) := by
  have : Fact q.Prime := ⟨hp⟩
  have : IsCyclic A := isCyclic_of_prime_card h
  have : IsCyclic (MulAut A) := (IsCyclic.mulAutMulEquiv A).isCyclic.mpr (by rw [h];infer_instance)
  exact (QuotientGroup.quotientKerEquivRange φ).isCyclic.mpr inferInstance

def restrictAct (φ : H →* MulAut A) (S : Subgroup A) (hS : ∀ b : H, ∀ x ∈ S, φ b x ∈ S) : H →* MulAut S where
  toFun b := {
    toFun := fun x => ⟨φ b x,hS b x x.2⟩
    invFun := fun x => ⟨φ b⁻¹ x,hS b⁻¹ x x.2⟩
    left_inv := fun x => Subtype.ext (by change φ b⁻¹ (φ b x)=_; rw [map_inv]; exact (φ b).symm_apply_apply _)
    right_inv := fun x => Subtype.ext (by change φ b (φ b⁻¹ x)=_; rw [map_inv]; exact (φ b).apply_symm_apply _)
    map_mul' := fun x y => Subtype.ext (map_mul (φ b) x.val y.val) }
  map_one' := MulEquiv.ext fun x => Subtype.ext (by change φ 1 x=_; rw [map_one];rfl)
  map_mul' := fun x y => MulEquiv.ext fun a => Subtype.ext (by change φ (x*y) a = φ x (φ y a);rw [map_mul];rfl)

theorem sum_ne_one [Fintype A] [DecidableEq A] (x y : ℕ) :
    (∑ a : A, if a=1 then x else y) = x+(Nat.card A-1)*y := by
  have h (a : A) : (if a=1 then x else y)+(if a=1 then y else 0) = (if a=1 then x else 0)+y := by split <;> simp
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun a _ => h a)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const,
    smul_eq_mul,Finset.card_univ,← Nat.card_eq_fintype_card] at e
  have m := congrArg (· * y) (Nat.sub_add_cancel (show 1 ≤ Nat.card A from Nat.card_pos))
  nlinarith only [e,m]

variable [Finite A] [Finite H] [IsMulCommutative A]

def splitNum (n q a b d l x y u : ℕ) : ℕ :=
  l*n + (q-1)*(x*(n/a)) + (q-1)*(y*(n/b)) + (q-1)^2*(u*(n/d))

theorem axes_k (φ : H →* MulAut A) (hc : (Nat.card A).Coprime (Nat.card H))
    (hq : q.Prime) {X Y : Subgroup A} (ax : Axes q X Y)
    (hx : ∀ b : H, ∀ x ∈ X, φ b x ∈ X) (hy : ∀ b : H, ∀ y ∈ Y, φ b y ∈ Y)
    : ∃ K L : Subgroup H, ∃ (_ : K.Normal) (_ : L.Normal), IsCyclic (H ⧸ K) ∧ IsCyclic (H ⧸ L) ∧
      K.index ∣ q-1 ∧ L.index ∣ q-1 ∧
      ((Nat.card A).Coprime (k (A ⋊[φ] H)) → 1 < K.index ∧ 1 < L.index) ∧
      k (A ⋊[φ] H) * Nat.card H = splitNum (Nat.card H) q K.index L.index (K ⊓ L).index
        (k H) (k K) (k L) (k (K ⊓ L : Subgroup H)) := by
  classical
  let ψ := restrictAct φ X hx
  let χ := restrictAct φ Y hy
  let K := ψ.ker
  let L := χ.ker
  have hk := prime_cyclic hq ax.cx ψ
  have hl := prime_cyclic hq ax.cy χ
  refine ⟨K,L,inferInstance,inferInstance,hk,hl,prime_range ψ hq ax.cx,prime_range χ hq ax.cy,?_,?_⟩
  · intro h
    have ht (S : Subgroup A) (hS : ∀ b : H, ∀ x ∈ S, φ b x ∈ S) (hs : Nat.card S=q) :
        1 < (restrictAct φ S hS).ker.index := by
      apply one_lt_index_of_ne_top
      intro e
      have he : S ≤ fixed φ.range := by
        intro x he
        rintro ⟨_,b,rfl⟩
        have en : restrictAct φ S hS b = 1 := by rw [← MonoidHom.mem_ker,e];exact mem_top _
        exact congrArg (fun f : MulAut S => (f ⟨x,he⟩ : A)) en
      rw [nofix hc h] at he
      exact hq.ne_one (hs.symm.trans (by rw [bot_unique he,card_bot]))
    exact ⟨ht X hx ax.cx,ht Y hy ax.cy⟩
  let := Fintype.ofFinite A
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  let e := Equiv.ofBijective (fun z : X × Y => z.1.val*z.2.val) ⟨prod_inj ax.dis,ax.gen⟩
  let wt := fun S : Subgroup H => k S*Nat.card S
  have fx (g : H) (x : X) : φ g x=x ↔ x=1 ∨ g ∈ K := by
    change (ψ g x).val=x.val ↔ _
    rw [Subtype.val_inj]
    exact ⟨fun h => or_iff_not_imp_right.mpr fun h' => prime_free ψ hq ax.cx g h' _ h,
      fun h => h.elim (fun e => by rw [e,map_one]) (fun h' => by rw [show ψ g=1 from h'];rfl)⟩
  have fy (g : H) (y : Y) : φ g y=y ↔ y=1 ∨ g ∈ L := by
    change (χ g y).val=y.val ↔ _
    rw [Subtype.val_inj]
    exact ⟨fun h => or_iff_not_imp_right.mpr fun h' => prime_free χ hq ax.cy g h' _ h,
      fun h => h.elim (fun e => by rw [e,map_one]) (fun h' => by rw [show χ g=1 from h'];rfl)⟩
  have hst (x : X) (y : Y) : wt (stab φ (e (x,y))) =
      if x=1 then (if y=1 then k H*Nat.card H else wt L) else (if y=1 then wt K else wt (K⊓L)) := by
    have t (g : H) : g ∈ stab φ (e (x,y)) ↔ (x=1 ∨ g∈K) ∧ (y=1 ∨ g∈L) := by
      rw [← fx,← fy]
      change φ g (x.val*y.val)=x.val*y.val ↔ _
      rw [map_mul]
      constructor
      · intro h
        have a := prod_inj ax.dis (a₁ := (ψ g x,χ g y)) (a₂ := (x,y)) h
        exact ⟨congrArg (fun z : X × Y => z.1.val) a,congrArg (fun z : X × Y => z.2.val) a⟩
      · rintro ⟨h,v⟩;rw [h,v]
    have et : wt ⊤ = k H*Nat.card H := by unfold wt;rw [card_top,k_congr (topEquiv (G := H))]
    rw [← et]
    split_ifs with a b b <;> congr 1 <;> ext g <;> rw [t] <;> simp [a,b]
  have w := stab_sum φ hc
  change (∑ x : A, wt (stab φ x)) = _ at w
  rw [← e.sum_comp,Fintype.sum_prod_type] at w
  simp only [hst] at w
  have b (x : X) : (∑ y : Y, if x=1 then (if y=1 then k H*Nat.card H else wt L)
      else (if y=1 then wt K else wt (K⊓L))) = if x=1 then k H*Nat.card H + (q-1)*wt L else
        wt K + (q-1)*wt (K⊓L) := by split <;> simp only [sum_ne_one,ax.cy]
  simp_rw [b] at w
  rw [sum_ne_one,ax.cx] at w
  have num (S : Subgroup H) : Nat.card H / S.index = Nat.card S := by
    rw [← S.card_mul_index]; exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero index_ne_zero_of_finite)
  rw [← w,splitNum,num,num,num]
  unfold wt; ring

theorem square_cases [Group.IsSolvable H] (φ : H →* MulAut A) (hc : (Nat.card A).Coprime (Nat.card H))
    (ho : Odd (Nat.card H)) (hq : q.Prime) (ha : Nat.card A=q^2) : Free φ ∨
    ∃ K L : Subgroup H, ∃ (_ : K.Normal) (_ : L.Normal), IsCyclic (H ⧸ K) ∧ IsCyclic (H ⧸ L) ∧
      K.index ∣ q-1 ∧ L.index ∣ q-1 ∧
      ((Nat.card A).Coprime (k (A ⋊[φ] H)) → 1 < K.index ∧ 1 < L.index) ∧
      k (A ⋊[φ] H) * Nat.card H = splitNum (Nat.card H) q K.index L.index (K ⊓ L).index
        (k H) (k K) (k L) (k (K ⊓ L : Subgroup H)) := by
  by_cases h : Free φ
  · exact Or.inl h
  right
  unfold Free at h
  push Not at h
  obtain ⟨g,hg,x,hx,hn⟩ := h
  have a := axes_diff hq ha (σ := φ g) (by rw [← map_pow,pow_card_eq_one',map_one]) hc hg ⟨x,hn,hx⟩
  exact axes_k φ hc hq a (fun b => (comm_preserves (square_comm hq ha ho hc φ g b)).1)
    (fun b => (comm_preserves (square_comm hq ha ho hc φ g b)).2)
end Kourovka2052
