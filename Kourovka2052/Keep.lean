module

public import Kourovka2052.Overlap

@[expose] public section

/-! Conjugation on classes of normal subgroups. -/
noncomputable section
namespace Kourovka2052
open Subgroup ConjClasses MulAction
variable {G : Type*} [Group G]

def onClass (K : Subgroup G) [K.Normal] (g : G) : ConjClasses K → ConjClasses K :=
  ConjClasses.map (MulAut.conjNormal g : MulAut K).toMonoidHom

@[instance_reducible] def clAction (K : Subgroup G) [K.Normal] : MulAction G (ConjClasses K) where
  smul := onClass K
  one_smul := by
    intro x;obtain ⟨y,rfl⟩ := mk_surjective x
    change ConjClasses.mk ((MulAut.conjNormal (1:G) : MulAut K) y) = _
    rw [map_one];rfl
  mul_smul := by
    intro a b x;obtain ⟨y,rfl⟩ := mk_surjective x
    change ConjClasses.mk ((MulAut.conjNormal (a*b) : MulAut K) y) = _
    rw [map_mul];rfl

def Kept (K : Subgroup G) [K.Normal] (c : ConjClasses K) := ∀ g : G, onClass K g c=c

def fixK (K : Subgroup G) [K.Normal] := Nat.card {c // Kept K c}

theorem kept_iff (K : Subgroup G) [K.Normal] (y : K) : Kept K (ConjClasses.mk y) ↔
    K ⊔ centralizer ({y.val} : Set G) = ⊤ := by
  constructor
  · intro h
    apply top_unique
    intro g _
    have t : IsConj y ((MulAut.conjNormal g : MulAut K) y) := mk_eq_mk_iff_isConj.mp (h g).symm
    obtain ⟨b,hb⟩ := isConj_iff.mp t
    apply mem_sup_of_normal_left.mpr
    refine ⟨b,b.2,b.val⁻¹*g,mem_centralizer_singleton_iff.mpr ?_,mul_inv_cancel_left _ _⟩
    have w : b.val*y.val*b.val⁻¹=g*y.val*g⁻¹ := congrArg Subtype.val hb
    apply mul_inv_eq_iff_eq_mul.mp
    rw [mul_inv_rev,inv_inv]
    calc
      _ = b.val⁻¹*(g*y.val*g⁻¹)*b.val := by simp only [mul_assoc]
      _ = _ := by rw [← w];simp [mul_assoc]
  · intro he g
    have hg : g ∈ K ⊔ centralizer ({y.val} : Set G) := by rw [he];exact mem_top _
    obtain ⟨a,ha,z,hz,rfl⟩ := mem_sup_of_normal_left.mp hg
    symm
    refine mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨⟨a,ha⟩,Subtype.ext ?_⟩)
    change a*y.val*a⁻¹ = (a*z)*y.val*(a*z)⁻¹
    rw [mul_inv_rev,mul_assoc a z,(mem_centralizer_singleton_iff.mp hz).eq]
    simp [mul_assoc]

theorem kept_of_commuting (K : Subgroup G) [K.Normal] (y : K) (g : G)
    (h : K ⊔ zpowers g=⊤) (hc : Commute g y.val) : Kept K (ConjClasses.mk y) := by
  rw [kept_iff]
  exact top_unique (h ▸ (sup_le_sup_left (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr hc.eq)) K))

theorem kept_stable (K : Subgroup G) [K.Normal] (hi : 1<K.index) (c : ConjClasses K)
    (hk : Kept K c) : Stable K c := by
  obtain ⟨y,rfl⟩ := mk_surjective c
  rw [stable_iff]
  intro le
  have t := (kept_iff K y).mp hk
  rw [sup_eq_left.mpr le] at t
  exact hi.ne' (index_eq_one.mpr t)

theorem sup_prime (M : Subgroup G) (hi : M.index.Prime) {S : Subgroup G} (h : ¬ S ≤ M) : M ⊔ S = ⊤ := by
  have hd := index_dvd_of_le (show M ≤ M ⊔ S from le_sup_left)
  have he := relIndex_mul_index (show M ≤ M ⊔ S from le_sup_left)
  rcases hi.eq_one_or_self_of_dvd _ hd with e|e
  · exact index_eq_one.mp e
  · rw [e] at he
    have t := Nat.eq_of_mul_eq_mul_right hi.pos (he.trans (one_mul _).symm)
    exact (h (le_sup_right.trans (relIndex_eq_one.mp t))).elim

theorem fixK_prime (K : Subgroup G) [K.Normal] (hi : K.index.Prime) : fixK K=f K := by
  unfold fixK f
  refine Nat.card_congr (Equiv.subtypeEquivRight (fun c => ⟨kept_stable K hi.one_lt c,?_⟩))
  obtain ⟨y,rfl⟩ := mk_surjective c
  rw [stable_iff,kept_iff];exact sup_prime K hi

variable [Finite G]

theorem fixK_congr {p : ℕ} (hp : p.Prime) (hg : IsPGroup p G) (K : Subgroup G) [K.Normal] :
    k K ≡ fixK K [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  let := clAction K
  exact hg.card_modEq_card_fixedPoints (ConjClasses K)

omit [Finite G] in
theorem kept_zero (K : Subgroup G) [K.Normal] : Kept K (ConjClasses.mk 1) := by
  intro g
  change ConjClasses.mk ((MulAut.conjNormal g : MulAut K) 1)=_
  rw [map_one]

theorem fixK_pos (K : Subgroup G) [K.Normal] : 0 < fixK K := by
  have : Nonempty {c // Kept K c} := ⟨⟨_,kept_zero K⟩⟩
  exact Nat.card_pos

omit [Finite G] in
theorem fixK_ab (K : Subgroup G) [K.Normal] [IsMulCommutative K] :
    fixK K = Nat.card ((center G).subgroupOf K) := by
  have e (x : K) : Kept K (ConjClasses.mk x) ↔ x ∈ (center G).subgroupOf K := by
    rw [kept_iff,mem_subgroupOf,mem_center_iff]
    have le : K ≤ centralizer ({x.val} : Set G) := fun y hy => mem_centralizer_singleton_iff.mpr
      (congrArg K.subtype (mul_comm' (⟨y,hy⟩:K) x))
    rw [sup_eq_right.mpr le,eq_top_iff]
    exact ⟨fun h g => mem_centralizer_singleton_iff.mp (h (mem_top _)),fun h g _ => mem_centralizer_singleton_iff.mpr (h g)⟩
  symm
  apply Nat.card_congr
  apply Equiv.ofBijective (fun x : (center G).subgroupOf K =>
    (⟨ConjClasses.mk x.val,(e x.val).mpr x.2⟩ : {c // Kept K c}))
  constructor
  · intro a b he
    have hc : IsConj a.val b.val := mk_eq_mk_iff_isConj.mp (congrArg Subtype.val he)
    obtain ⟨y,hy⟩ := isConj_iff.mp hc
    rw [mul_comm' y,mul_inv_cancel_right] at hy;exact Subtype.ext hy
  · rintro ⟨c,hc⟩
    obtain ⟨x,rfl⟩ := mk_surjective c
    exact ⟨⟨x,(e x).mp hc⟩,rfl⟩
end Kourovka2052
