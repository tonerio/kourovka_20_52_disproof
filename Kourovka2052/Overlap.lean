module

public import Kourovka2052.Peel

@[expose] public section

/-! An overlap obstruction at 269325: one prime peel suffices. -/
noncomputable section
namespace Kourovka2052
open Subgroup ConjClasses
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem prime_rel (M H : Subgroup G) [M.Normal] {p : ℕ} (hp : p.Prime) (hi : M.index=p)
    (hn : ¬H ≤ M) : M.relIndex H = p := by
  have d := relIndex_dvd_index_of_normal M H
  rw [hi] at d
  exact (hp.eq_one_or_self_of_dvd _ d).resolve_left (mt relIndex_eq_one.mp hn)

omit [Finite G] in
theorem ab_f (L : Subgroup G) [L.Normal] [IsMulCommutative L]
    {p : ℕ} (hp : p.Prime) (hi : L.index=p) (g : G) (hg : g ∉ L) :
    f L = Nat.card ((centralizer ({g} : Set G)).subgroupOf L) := by
  have good (x : L) : Stable L (ConjClasses.mk x) ↔ x ∈ (centralizer ({g} : Set G)).subgroupOf L := by
    rw [stable_iff,mem_subgroupOf,mem_centralizer_singleton_iff]
    constructor
    · intro hn
      let C := centralizer ({x.val} : Set G)
      have le : L ≤ C := fun y hy => mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val (mul_comm' (⟨y,hy⟩ : L) x))
      have w := relIndex_mul_index le
      rw [prime_rel L C hp hi hn,hi] at w
      have ht : C.index=1 := Nat.eq_of_mul_eq_mul_left hp.pos (w.trans (mul_one _).symm)
      exact (mem_centralizer_singleton_iff.mp (show g ∈ C by rw [index_eq_one.mp ht]; exact mem_top _)).symm
    · exact fun e h => hg (h (mem_centralizer_singleton_iff.mpr e.symm))
  symm
  apply Nat.card_congr
  apply Equiv.ofBijective (fun x : (centralizer ({g} : Set G)).subgroupOf L =>
    (⟨ConjClasses.mk x.val,(good _).mpr x.2⟩ : {c // Stable L c}))
  constructor
  · intro a b he
    have eq : IsConj a.val b.val := mk_eq_mk_iff_isConj.mp (congrArg Subtype.val he)
    obtain ⟨y,hy⟩ := isConj_iff.mp eq
    rw [mul_comm' y,mul_inv_cancel_right] at hy
    exact Subtype.ext hy
  · rintro ⟨c,hc⟩
    obtain ⟨x,rfl⟩ := mk_surjective c
    exact ⟨⟨x,(good x).mp hc⟩,rfl⟩

omit [Finite G] in
theorem ab_overlap {p : ℕ} (hp : p.Prime) (K L : Subgroup G) [K.Normal] [L.Normal]
    [IsMulCommutative L] (ik : K.index=p) (il : L.index=p) (hn : ¬K ≤ L) :
    f L = f (L.subgroupOf K) ∨ f L = p * f (L.subgroupOf K) := by
  obtain ⟨x,hx,he⟩ := Set.not_subset.mp hn
  let g : K := ⟨x,hx⟩
  let C := L ⊓ centralizer ({x} : Set G)
  have : IsMulCommutative (L.subgroupOf K) := ⟨⟨fun a b => Subtype.ext (Subtype.ext
    (congrArg L.subtype (mul_comm' (⟨a.val.val,a.2⟩:L) (⟨b.val.val,b.2⟩:L))))⟩⟩
  have u : f L=Nat.card C := by
    rw [ab_f L hp il x he,← inf_subgroupOf_left]
    exact Nat.card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv
  have v : f (L.subgroupOf K) = Nat.card (K ⊓ C : Subgroup G) := by
    rw [ab_f _ hp (prime_rel L K hp il hn) g he]
    refine Nat.card_congr {
      toFun := fun y => ⟨y.val.val.val,y.val.val.2,y.val.2,
        mem_centralizer_singleton_iff.mpr (congrArg Subtype.val (mem_centralizer_singleton_iff.mp (mem_subgroupOf.mp y.2)))⟩
      invFun := fun y => ⟨⟨⟨y.val,y.2.1⟩,y.2.2.1⟩,mem_subgroupOf.mpr
        (mem_centralizer_singleton_iff.mpr (Subtype.ext (mem_centralizer_singleton_iff.mp y.2.2.2)))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [u,v]
  have e := rel_card K C
  have d := relIndex_dvd_index_of_normal K C
  rw [ik] at d
  rcases hp.eq_one_or_self_of_dvd _ d with h|h
  · rw [h,one_mul] at e; exact Or.inl e.symm
  · rw [h] at e;exact Or.inr e.symm

theorem seven_quot (Q : Subgroup G) [Q.Normal] (hG : Nat.card G=4725) (kG : k G=1125)
    (hq : Nat.card Q=7) : IsMulCommutative (G ⧸ Q) := by
  have h7 : Nat.Prime 7 := by decide +kernel
  have ix := Q.card_mul_index
  rw [hq,hG] at ix
  have eq : Q.index=675 := by omega
  obtain ⟨B,hB⟩ := exists_right_complement'_of_coprime (N := Q) (by rw [hq,eq];decide +kernel)
  have cb := hB.symm.index_eq_card.symm.trans eq
  let φ := act Q B
  let S := φ.ker
  have t := k_prime φ h7 hq
  rw [← k_split hB,kG] at t
  have d1 := prime_range φ h7 hq
  have d2 := S.index_dvd_card; rw [cb] at d2
  have hd : S.index ∣ 3 := Nat.dvd_gcd d1 d2
  have hs : S.index=3 := ((by decide +kernel : Nat.Prime 3).eq_one_or_self_of_dvd _ hd).resolve_left fun e => by
    have et : k φ.ker=k B := by rw [show φ.ker=⊤ from index_eq_one.mp e,k_congr (topEquiv (G:=B))]
    rw [show φ.ker.index=1 from e,et] at t; omega
  have cS := S.index_mul_card
  rw [hs,cb] at cS
  rw [show φ.ker.index=3 from hs] at t
  have lb := k_le B
  have ls := k_le S
  change 3*1125=3*k B+(7-1)*k S at t
  have eqb : k B=Nat.card B := by omega
  apply (k_eq_iff _).mp
  rw [k_congr hB.symm.QuotientMulEquiv,eqb]
  exact (Nat.card_congr hB.symm.QuotientMulEquiv.toEquiv).symm

private theorem end_overlap {B : Type*} [Group B] [Finite B]
    (cb : Nat.card B=2025) (K L : Subgroup B) [K.Normal] [L.Normal] [IsMulCommutative L]
    (ik : K.index=3) (il : L.index=3) (eq : 431=k B+2*k K) : False := by
  have hp : Nat.Prime 3 := by decide +kernel
  have cl := L.index_mul_card;rw [il,cb] at cl
  have ck := K.index_mul_card;rw [ik,cb] at ck
  have hn : ¬K ≤ L := by
    intro le
    have he := eq_of_le_of_card_ge le (by omega)
    subst K
    rw [(k_eq_iff L).mpr inferInstance] at eq; omega
  let I := L.subgroupOf K
  have : IsMulCommutative I := ⟨⟨fun a b => Subtype.ext (Subtype.ext (congrArg L.subtype
    (mul_comm' (⟨a.val.val,a.2⟩:L) (⟨b.val.val,b.2⟩:L))))⟩⟩
  have ci : I.index=3 := prime_rel L K hp il hn
  have ii := I.index_mul_card
  rw [ci] at ii
  have q := prime_formula L hp il
  have r := prime_formula I hp ci
  rw [(k_eq_iff L).mpr inferInstance] at q
  rw [(k_eq_iff I).mpr inferInstance] at r
  have ft : f L ∣ Nat.card L := by
    obtain ⟨g,_,hg⟩ := Set.not_subset.mp (show ¬(⊤ : Subgroup B) ≤ L from fun he => by
      rw [top_unique he,index_top] at il;omega)
    rw [ab_f L hp il g hg];exact card_subgroup_dvd_card _
  have hf := ab_overlap hp K L ik il hn
  change f L=f I ∨ f L=3*f I at hf
  rcases hf with hh|hh
  · have : f L=7 := by omega
    rw [this] at ft;omega
  · omega

theorem m269325 : Excluded 269325 := by
  intro G _ _ _ ho he hk
  obtain ⟨V,cv,kv,M,hm,_,im,km⟩ := peel_pin ho he hk r269325 (top:=true) (q:=19) (h:=14175)
    (d0:=3) (l0:=431) (u0:=1125) (by decide +kernel) (by decide +kernel)
  have ov := ho.of_dvd_nat V.card_subgroup_dvd_card
  obtain ⟨hp,nh,Q,hQ,cq,iq⟩ := pre_ok ov cv (Or.inl rfl) (q:=7) (e:=1) (h:=2025) (by decide +kernel)
  rw [pow_one] at cq
  have h3 : Nat.Prime 3 := by decide +kernel
  have le : Q ≤ M := by
    have d := relIndex_dvd_index_of_normal M Q
    have d' := relIndex_dvd_card M Q
    rw [im] at d; rw [cq] at d'
    exact relIndex_eq_one.mp (Nat.eq_one_of_dvd_coprimes (by decide +kernel : Nat.Coprime 3 7) d d')
  have cm : Nat.card M=4725 := by rw [← size_index,im,cv]
  have hqm : Nat.card (Q.subgroupOf M) = 7 := (Nat.card_congr (subgroupOfEquivOfLe le).toEquiv).trans cq
  have := seven_quot _ cm km hqm
  obtain ⟨B,hB⟩ := exists_right_complement'_of_coprime (N := Q) (by rw [cq,iq];decide +kernel)
  have cb := hB.symm.index_eq_card.symm.trans iq
  let K := (act Q B).ker
  let L := M.subgroupOf B
  have li : L.index=3 := prime_rel M B h3 im (by
    intro h
    have ht : M=⊤ := top_unique (hB.sup_eq_top ▸ (sup_le le h))
    rw [ht,index_top] at im;omega)
  have : IsMulCommutative L := by
    constructor;constructor;intro a b
    let x : M := ⟨a.val.val,a.2⟩
    let y : M := ⟨b.val.val,b.2⟩
    have w := qcomm (Q.subgroupOf M) x y
    apply Subtype.ext; apply Subtype.ext; apply inv_mul_eq_one.mp
    exact disjoint_def.mp hB.disjoint w (B.mul_mem (B.inv_mem (B.mul_mem a.val.2 b.val.2)) (B.mul_mem b.val.2 a.val.2))
  have eq := k_prime (act Q B) hp cq
  rw [← k_split hB,kv] at eq
  change K.index*431=K.index*k B+(7-1)*k K at eq
  have d := prime_range (act Q B) hp cq
  have d' := K.index_dvd_card; rw [cb] at d'
  have hd : K.index ∣ 3 := Nat.dvd_gcd d d'
  rcases h3.eq_one_or_self_of_dvd _ hd with t|t
  · rw [t,index_eq_one.mp t,k_congr (topEquiv (G:=B))] at eq;omega
  · rw [t] at eq;exact end_overlap cb K L t li (by omega)
end Kourovka2052
