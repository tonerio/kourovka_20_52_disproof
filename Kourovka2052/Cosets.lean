module

public import Kourovka2052.Keep

@[expose] public section

noncomputable section
namespace Kourovka2052
open Subgroup
variable {G : Type*} [Group G] [Finite G]

abbrev countAt (K : Subgroup G) (x : G) := Nat.card ((centralizer ({x} : Set G)).subgroupOf K)

theorem mix_symm (M K : Subgroup G) [Fintype M] [Fintype K] :
    (∑ x : M, countAt K x) = ∑ y : K, countAt M y := by
  unfold countAt
  rw [← Nat.card_sigma,← Nat.card_sigma]
  exact Nat.card_congr {
    toFun := fun ⟨x,⟨y,h⟩⟩ => ⟨y,⟨x,mem_subgroupOf.mpr (mem_centralizer_singleton_iff.mpr
      (mem_centralizer_singleton_iff.mp (mem_subgroupOf.mp h)).symm)⟩⟩
    invFun := fun ⟨y,⟨x,h⟩⟩ => ⟨x,⟨y,mem_subgroupOf.mpr (mem_centralizer_singleton_iff.mpr
      (mem_centralizer_singleton_iff.mp (mem_subgroupOf.mp h)).symm)⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

omit [Finite G] in
theorem count_sup (K : Subgroup G) [K.Normal] (x : G) (h : K ⊔ centralizer ({x} : Set G) = ⊤) :
    K.index * countAt K x = Nat.card (centralizer ({x} : Set G)) := by
  have t := cen_mul K (centralizer ({x} : Set G))
  rw [← relIndex_sup_left,h,relIndex_top_right] at t;exact t

theorem outside_sum (M K : Subgroup G) [M.Normal] [K.Normal] (le : K ≤ M) (hi : M.index=3)
    {d : ℕ} (hd : K.index = 3*d) (gen : ∀ x : G, x ∉ M → K ⊔ zpowers x = ⊤) [Fintype G]
    [DecidablePred (· ∈ M)] :
    (∑ x : {x : G // x ∉ M}, countAt K x.val) = 2*d*(fixK K*Nat.card K) := by
  classical
  have step (y : K) : Nat.card (centralizer ({y.val} : Set G)) = countAt M y.val +
      2*d*(if Kept K (ConjClasses.mk y) then Nat.card (centralizer ({y} : Set K)) else 0) := by
    let C := centralizer ({y.val} : Set G)
    by_cases h : C ≤ M
    · have hn : ¬Kept K (ConjClasses.mk y) := fun t => by
        have e := top_unique (show (⊤ : Subgroup G) ≤ M from ((kept_iff _ _).mp t) ▸ sup_le le h)
        rw [e,index_top] at hi;omega
      have hh := cen_mul M C
      rw [relIndex_eq_one.mpr h,one_mul] at hh
      simp only [hn,ite_false,mul_zero,add_zero]; exact hh.symm
    · obtain ⟨g,hg,hm⟩ := Set.not_subset.mp h
      have hke : Kept K (ConjClasses.mk y) := kept_of_commuting K y g (gen g hm) (mem_centralizer_singleton_iff.mp hg)
      have a := count_sup K _ ((kept_iff _ _).mp hke)
      have b := count_sup M y.val (sup_prime M (by rw [hi];decide +kernel) h)
      rw [hd,show countAt K y.val=Nat.card (centralizer ({y} : Set K)) from cen_in K y] at a
      rw [hi] at b
      simp only [hke,ite_true];nlinarith only [a,b]
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun y _ => step y)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_weight] at e
  rw [← mix_symm M K,← cross_sum K] at e
  have w := Fintype.sum_subtype_add_sum_subtype (fun x : G => x ∈ M) (countAt K)
  change (∑ x : M, countAt K x.val) + _ = _ at w
  apply Nat.add_left_cancel (n := ∑ x : M, countAt K x.val)
  exact w.trans e

theorem fixK_chain (M K : Subgroup G) [M.Normal] [K.Normal] (le : K ≤ M) (hi : M.index=3)
    {d : ℕ} (hd : K.index=3*d) (gen : ∀ x : G, x ∉ M → K ⊔ zpowers x = ⊤) :
    f M = d*fixK K := by
  classical
  let := Fintype.ofFinite G
  have h (x : {x : G // x ∉ M}) : countAt M x.val = d * countAt K x.val := by
    have a := count_sup M x.val (sup_prime M (by rw [hi];decide +kernel)
      (fun le => x.2 (le (mem_centralizer_singleton_iff.mpr rfl))))
    have b := count_sup K x.val (top_unique ((gen _ x.2) ▸
      (sup_le_sup_left (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr rfl)) K)))
    rw [hi] at a;rw [hd] at b
    rw [mul_assoc] at b;omega
  have w := outside_sum M M le_rfl hi (d:=1) (by omega) (fun x hx =>
    sup_prime M (by rw [hi];decide +kernel) (fun le => hx (le (mem_zpowers _))))
  simp_rw [h,← Finset.mul_sum,outside_sum M K le hi hd gen,fixK_prime M (by rw [hi];decide +kernel)] at w
  have a := M.index_mul_card
  have b := K.index_mul_card
  rw [hi] at a;rw [hd,mul_assoc] at b
  have c : Nat.card M=d*Nat.card K := by omega
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card M from Nat.card_pos)
  nlinarith only [w,congrArg (fun t => d*fixK K*t) c]

/-- Any element off the intermediate subgroup generates the entire cyclic
order-nine quotient. -/
theorem nine_sup (K M : Subgroup G) [K.Normal] [M.Normal] [IsCyclic (G ⧸ K)]
    (ik : K.index=9) (im : M.index=3) (le : K ≤ M) (x : G) (hx : x ∉ M) : K ⊔ zpowers x=⊤ := by
  obtain ⟨z,hz⟩ := IsCyclic.exists_monoid_generator (α:=G ⧸ K)
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective K z
  let π := QuotientGroup.mk' K
  have hpow (y : G) : ∃ i : ℕ, π g^i=π y := (Submonoid.mem_powers_iff _ _).mp (hz _)
  obtain ⟨i,ei⟩ := hpow x
  have hi : ¬3 ∣ i := by
    intro hv
    have ht : g^3 ∈ M := (QuotientGroup.eq_one_iff _).mp (by
      change QuotientGroup.mk' M _ = _
      rw [map_pow,← im,index_eq_card,pow_card_eq_one'])
    have hgi : g^i ∈ M := by obtain ⟨j,rfl⟩ := hv;rw [pow_mul];exact M.pow_mem ht _
    rw [← map_pow] at ei
    exact hx ((M.mul_mem_cancel_left (M.inv_mem hgi)).mp (le (QuotientGroup.eq.mp ei)))
  have hc : (Nat.card (G ⧸ K)).Coprime i := by
    rw [← index_eq_card,ik];exact ((by decide +kernel : Nat.Prime 3).coprime_iff_not_dvd.mpr hi).pow_left 2
  have he : (π g) ∈ Submonoid.powers (π x) := by
    obtain ⟨u,hu⟩ := (powCoprime hc).surjective (π g)
    obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff _ _).mp (hz u)
    refine (Submonoid.mem_powers_iff _ _).mpr ⟨k,?_⟩
    rw [← ei,← pow_mul,mul_comm,pow_mul,show π g^k=u from hk];exact hu
  obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff _ _).mp he
  apply top_unique
  intro y _
  obtain ⟨j,hj⟩ := hpow y
  rw [← hk,← pow_mul,← map_pow] at hj
  have e : (x^(k*j))⁻¹*y ∈ K := QuotientGroup.eq.mp hj
  exact mem_sup_of_normal_left.mpr ⟨y*(x^(k*j))⁻¹,by
    simpa [mul_assoc] using (inferInstance : K.Normal).conj_mem _ e (x^(k*j)),_,(zpowers x).pow_mem (mem_zpowers _) _,inv_mul_cancel_right _ _⟩
end Kourovka2052
