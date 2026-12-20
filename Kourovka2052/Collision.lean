module

public import Kourovka2052.Out
public import Mathlib.GroupTheory.IndexNormal

@[expose] public section

/-! A Sylow congruence beyond the usual modulus p. A collision of index p
forces a common core or a strictly smaller Sylow number in a normalizer. -/
noncomputable section
namespace Kourovka2052
open Subgroup MulAction
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

theorem minfac_p (P : Sylow p G) (h : 1 < Nat.card P.1) : (Nat.card P.1).minFac = p := by
  have a := Nat.minFac_prime h.ne'
  have hd := Nat.minFac_dvd (Nat.card P.1)
  obtain ⟨e,he⟩ := IsPGroup.iff_card.mp P.isPGroup
  rw [he] at hd a ⊢
  exact (Nat.prime_dvd_prime_iff_eq a hp.out).mp (a.dvd_of_dvd_pow hd)

omit [Finite G] in
theorem core_of_simple [IsSimpleGroup G] (H : Subgroup G) (h : H ≠ ⊤) : H.normalCore = ⊥ :=
  (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun he => h (top_unique (he ▸ H.normalCore_le)))

omit [Finite G] hp in
theorem q_in_core (P : Sylow p G) {x : G} (hx : ∀ T : Sylow p G, x ∈ T.1) : x ∈ P.1.normalCore := by
  intro g
  have h := hx (g⁻¹ • P)
  change x ∈ (MulAut.conj g⁻¹) • P.1 at h
  rw [mem_pointwise_smul_iff_inv_smul_mem, map_inv, inv_inv] at h
  exact h

theorem syl_card_sub_dvd (P : Sylow p G) (H : Subgroup G) (h : P.1 ≤ H) :
    Nat.card (Sylow p H) ∣ P.1.index := by
  have hs := (P.subtype h).card_dvd_index
  rw [Sylow.coe_subtype] at hs
  exact hs.trans (relIndex_dvd_index_of_le h)

omit hp in
theorem syl_card_smaller (P : Sylow p G) (H D : Subgroup G) (_h : P.1 ≤ H)
    (hd : D ≤ H) (hn : (D.subgroupOf H).Normal) (hD : D ≤ P.1) (hne : ¬D ≤ P.1.normalCore) :
    Nat.card (Sylow p H) < Nat.card (Sylow p G) := by
  classical
  choose g hg using (fun R : Sylow p H => R.exists_comap_subtype_eq)
  have inj : Function.Injective g := fun a b he => Sylow.ext (by rw [← hg a,he,hg b])
  have dpg : IsPGroup p (D.subgroupOf H) := P.isPGroup.of_injective
    ((inclusion hD).comp (subgroupOfEquivOfLe hd).toMonoidHom)
    ((inclusion_injective hD).comp (subgroupOfEquivOfLe hd).injective)
  by_contra! hc
  apply hne
  intro x hx
  apply q_in_core P
  intro T
  obtain ⟨R,rfl⟩ := (inj.bijective_of_nat_card_le hc).2 T
  have hx' : (⟨x,hd hx⟩ : H) ∈ (g R).1.comap H.subtype := by
    rw [hg]; exact dpg.le_sylow_of_normal R (show (⟨x,hd hx⟩ : H) ∈ D.subgroupOf H from hx)
  exact hx'

omit [Finite G] in
theorem rel_card (A B : Subgroup G) : A.relIndex B * Nat.card (A ⊓ B : Subgroup G) = Nat.card B := by
  rw [← cen_mul A B,← inf_subgroupOf_left B A,inf_comm]
  exact congrArg (A.relIndex B * ·) (Nat.card_congr (subgroupOfEquivOfLe inf_le_right).toEquiv).symm

theorem syl_card_mod (p : ℕ) (G : Type*) [Group G] [Finite G] [h : Fact p.Prime] :
    Nat.card (Sylow p G) % p = 1 := Eq.trans (card_sylow_modEq_one p G) (Nat.mod_eq_of_lt h.out.one_lt)

theorem collision (P Q : Sylow p G) (hc : p * Nat.card P.1.normalCore < Nat.card P.1)
    (hc' : p < Nat.card P.1) (h : Q.1.relIndex P.1 = p) :
    ∃ i, 1 < i ∧ i ∣ P.1.index ∧ i % p = 1 ∧ i < Nat.card (Sylow p G) := by
  let D := Q.1 ⊓ P.1
  let H := normalizer (D : Set G)
  have lt := hp.out.one_lt.trans hc'
  have hcard := rel_card Q.1 P.1
  rw [h] at hcard
  have eq : Nat.card Q.1 = Nat.card P.1 := by rw [Q.card_eq_multiplicity,P.card_eq_multiplicity]
  have h' : P.1.relIndex Q.1 = p := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card D from Nat.card_pos)
    unfold D; rw [inf_comm,rel_card,eq,← hcard,inf_comm]
  have lp : P.1 ≤ H := by
    apply (normal_subgroupOf_iff_le_normalizer (show D ≤ P.1 from inf_le_right)).mp
    rw [show D = Q.1 ⊓ P.1 from rfl,inf_subgroupOf_right]
    exact normal_of_index_eq_minFac_card (h.trans (minfac_p P lt).symm)
  have lq : Q.1 ≤ H := by
    apply (normal_subgroupOf_iff_le_normalizer (show D ≤ Q.1 from inf_le_left)).mp
    rw [show D = Q.1 ⊓ P.1 from rfl,inf_subgroupOf_left]
    exact normal_of_index_eq_minFac_card (h'.trans (minfac_p Q (eq.symm ▸ lt)).symm)
  have ld : D ≤ H := le_normalizer
  have hd : ¬ D ≤ P.1.normalCore := by
    intro le
    change p * Nat.card D = _ at hcard
    exact hc.not_ge (hcard.symm.trans_le (Nat.mul_le_mul_left p (Nat.le_of_dvd Nat.card_pos (card_dvd_of_le le))))
  have ne : P.subtype lp ≠ Q.subtype lq := by
    intro e
    have he := Sylow.subtype_injective e
    have t := relIndex_eq_one.mpr (show P.1 ≤ Q.1 from he ▸ le_rfl)
    exact hp.out.ne_one (h.symm.trans t)
  have : Nontrivial (Sylow p H) := ⟨P.subtype lp,Q.subtype lq,ne⟩
  exact ⟨_,Finite.one_lt_card_iff_nontrivial.mpr this,syl_card_sub_dvd P H lp,syl_card_mod p H,
    syl_card_smaller P H D lp ld ((normal_subgroupOf_iff_le_normalizer ld).mpr le_rfl) inf_le_right hd⟩

omit [Finite G] hp in
theorem syl_rel (P Q : Sylow p G) : stabilizer P.1 Q = Q.1.subgroupOf P.1 := by
  have t : stabilizer P.1 Q = (normalizer (Q : Set G)).subgroupOf P.1 := by
    ext g
    exact Sylow.smul_eq_iff_mem_normalizer
  rw [t,← inf_subgroupOf_left,P.isPGroup.inf_normalizer_sylow,inf_subgroupOf_left]

theorem syl_square_small (P : Sylow p G) (hc : p * Nat.card P.1.normalCore < Nat.card P.1) (hc' : p < Nat.card P.1) :
    Nat.card (Sylow p G) % (p^2) = 1 ∨
      ∃ i, 1 < i ∧ i ∣ P.1.index ∧ i % p = 1 ∧ i < Nat.card (Sylow p G) := by
  classical
  by_cases sm : ∃ i, 1 < i ∧ i ∣ P.1.index ∧ i % p = 1 ∧ i < Nat.card (Sylow p G)
  · exact Or.inr sm
  left
  let X : SubMulAction P.1 (Sylow p G) := ⟨{Q | Q ≠ P}, by
    intro g Q hQ e
    have he : g • P = P := Sylow.smul_eq_iff_mem_normalizer.mpr (le_normalizer g.2)
    exact hQ (MulAction.injective g ((show g • Q = P from e).trans he.symm))⟩
  have a (x : X) : p^2 ∣ (stabilizer P.1 x).index := by
    have he : stabilizer P.1 x = stabilizer P.1 x.val := by
      ext g; exact Subtype.ext_iff
    rw [he,syl_rel]
    obtain ⟨j,hj⟩ := P.isPGroup.index (x.1.1.subgroupOf P.1)
    have hj' : 2 ≤ j := by
      by_contra! hn
      rcases (show j = 0 ∨ j = 1 by omega) with h|h
      · rw [h,pow_zero] at hj
        exact x.2 (Sylow.ext (P.maximal_isPGroup.eq_of_ge x.1.isPGroup (relIndex_eq_one.mp hj)))
      · rw [h,pow_one] at hj;exact sm (collision P x.1 hc hc' hj)
    rw [hj];exact pow_dvd_pow _ hj'
  let := Fintype.ofFinite (orbitRel.Quotient P.1 X)
  have dv : p^2 ∣ Nat.card X := by
    rw [Nat.card_congr (selfEquivSigmaOrbitsQuotientStabilizer P.1 X),Nat.card_sigma]
    exact Finset.dvd_sum fun _ _ => a _
  have eq : Nat.card (Sylow p G) = 1 + Nat.card X := by
    rw [← Nat.card_congr (Equiv.sumCompl (fun Q : Sylow p G => Q = P)), Nat.card_sum]
    change Nat.card {Q : Sylow p G // Q=P} + Nat.card X = _
    simp
  rw [eq,Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,add_zero,Nat.mod_mod]
  exact Nat.mod_eq_of_lt (one_lt_pow₀ hp.out.one_lt (by decide +kernel))
theorem syl_square (P : Sylow p G) (hc : P.1.normalCore = ⊥) (hc' : p < Nat.card P.1) :
    Nat.card (Sylow p G) % (p^2) = 1 ∨
      ∃ i, 1 < i ∧ i ∣ P.1.index ∧ i % p = 1 ∧ i < Nat.card (Sylow p G) :=
  syl_square_small P (by rw [hc,card_bot,mul_one]; exact hc') hc'
end Kourovka2052
