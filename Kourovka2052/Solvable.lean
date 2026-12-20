module

public import Kourovka2052.SimpleData

@[expose] public section

/-! A finite solvability argument tailored to the target and *all its sections*.
It makes no appeal to the general odd order theorem. -/
noncomputable section
namespace Kourovka2052
open Subgroup
local notation "Sol" => Group.IsSolvable
variable {G : Type*} [Group G] [Finite G]

theorem min_cube [IsSimpleGroup G] (hs : ¬Sol G) (ho : Odd (Nat.card G)) :
    (Nat.card G).minFac^3 ∣ Nat.card G := by
  let p := (Nat.card G).minFac
  have hp : p.Prime := Nat.minFac_prime (Finite.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial G)).ne'
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := Classical.arbitrary _
  obtain ⟨e,he⟩ := IsPGroup.iff_card.mp P.isPGroup
  have nd : p ∣ Nat.card G := Nat.minFac_dvd _
  have hpe := P.dvd_card_of_dvd_card nd
  by_cases ht : 3 ≤ e
  · exact (pow_dvd_pow p ht).trans (he ▸ P.1.card_subgroup_dvd_card)
  have hc : Nat.card P.1 = p ∨ Nat.card P.1 = p^2 := by
    have e0 : e ≠ 0 := by intro h;rw [he,h,pow_zero] at hpe; exact hp.not_dvd_one hpe
    rcases (show e=1 ∨ e=2 by omega) with h|h <;> rw [he,h] <;> simp
  obtain ⟨r,hr,hd,hm⟩ := transfer_block hp hs P hc
  have dr : r ∣ Nat.card G := by
    have eq := rel_card P.1 (normalizer (P.1 : Set G))
    rw [inf_eq_left.mpr le_normalizer] at eq
    change r ∣ Nat.card (normalizer (P.1 : Set G)) / Nat.card P.1 at hd
    rw [← eq,Nat.mul_div_cancel _ Nat.card_pos] at hd
    exact hd.trans ((dvd_mul_right _ _).trans (eq.symm ▸ (normalizer (P.1 : Set G)).card_subgroup_dvd_card))
  have lr : p ≤ r := Nat.minFac_le_of_dvd hr.two_le dr
  have op := Nat.odd_iff.mp (ho.of_dvd_nat nd)
  have orr := Nat.odd_iff.mp (ho.of_dvd_nat dr)
  have h2 : p^2 % r = 1 := hm.elim (fun h => by rw [Nat.pow_mod,h,one_pow,Nat.mod_eq_of_lt hr.one_lt]) And.right
  have heq : p^2 - 1 = (p-1)*(p+1) := by
    have := hp.one_lt
    nlinarith [Nat.sub_add_cancel (Nat.one_le_pow 2 p hp.pos),Nat.sub_add_cancel (show 1 ≤ p by omega),congrArg (· * p) (Nat.sub_add_cancel (show 1 ≤ p by omega))]
  have dv : r ∣ p^2-1 := ⟨p^2/r,by have t := Nat.mod_add_div (p^2) r;omega⟩
  rw [heq] at dv
  have := hp.one_lt
  rcases hr.dvd_mul.mp dv with h|h
  · have := Nat.le_of_dvd (show 0 < p-1 by omega) h;omega
  · have := Nat.le_of_dvd (show 0 < p+1 by omega) h
    have hrp : p = r := by omega
    rw [hrp] at h
    exact (hr.not_dvd_one ((Nat.dvd_add_right (dvd_refl r)).mp h)).elim

theorem not7371 [IsSimpleGroup G] (hs : ¬Sol G) (h : Nat.card G = 7371) : False := by
  have hp : Nat.Prime 13 := by decide +kernel
  have hq : Nat.Prime 7 := by decide +kernel
  have : Fact (Nat.Prime 13) := ⟨hp⟩
  have : Fact (Nat.Prime 7) := ⟨hq⟩
  let P : Sylow 13 G := Classical.arbitrary _
  let M := normalizer (P : Set G)
  have hi : P.1.index = 567 := (exact_power hp (u := 13) ⟨1,rfl⟩ (by decide +kernel : ¬13 ∣ 567) h P).2
  have dl := P.card_dvd_index
  rw [hi] at dl
  have mi : M.index = 27 := by
    rw [show M.index = _ from P.card_eq_index_normalizer.symm]
    have w : ∀ i : Fin 568, 1 < i.val → i.val ∣ 567 → i.val%13=1 → i.val = 27 := by decide +kernel
    exact w ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide +kernel) dl)⟩ (syl_large hp hs P (by rw [h];decide +kernel)) dl (syl_card_mod 13 G)
  have cm := M.index_mul_card
  rw [mi,h] at cm
  have cm' : Nat.card M = 7*39 := by omega
  let Q : Sylow 7 M := Classical.arbitrary _
  have qi : Q.1.index = 39 := (exact_power hq (u := 7) ⟨1,rfl⟩ (by decide +kernel) cm' Q).2
  have qs : Nat.card (Sylow 7 M) = 1 := by
    have d := Q.card_dvd_index
    rw [qi] at d
    have w : ∀ i : Fin 40, i.val ∣ 39 → i.val % 7 = 1 → i.val = 1 := by decide +kernel
    exact w ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide +kernel) d)⟩ d (syl_card_mod 7 M)
  have : Subsingleton (Sylow 7 M) := (Nat.card_eq_one_iff_unique.mp qs).1
  have hn := Q.normal_of_subsingleton
  let L := Q.1.map M.subtype
  have il : ¬7 ∣ L.index := by rw [show L.index = _ from index_map_subtype Q.1,qi,mi];decide +kernel
  let T := (Q.isPGroup.map M.subtype).toSylow il
  have le : M ≤ normalizer (T : Set G) := by
    intro g hg
    apply mem_normalizer_iff.mpr
    intro x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨g,hg⟩ * y * (⟨g,hg⟩:M)⁻¹,hn.conj_mem _ hy ⟨g,hg⟩,rfl⟩
    · rintro ⟨y,hy,e⟩
      have ee : (y:G) = g*x*g⁻¹ := e
      exact ⟨(⟨g,hg⟩:M)⁻¹*y*((⟨g,hg⟩:M)⁻¹)⁻¹,hn.conj_mem _ hy _,by simp [ee,mul_assoc]⟩
  have dv := index_dvd_of_le le
  rw [mi,← T.card_eq_index_normalizer] at dv
  have w : ∀ i : Fin 28, i.val ∣ 27 → i.val % 7 = 1 → i.val = 1 := by decide +kernel
  exact (syl_large hq hs T (by rw [h];decide +kernel)).ne' (w ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide +kernel) dv)⟩ dv (syl_card_mod 7 G))

theorem no_simple [IsSimpleGroup G] (hs : ¬Sol G) {n : ℕ} (ho : Odd n) (hl : 262144 < n)
    (hu : n ≤ 442368) (hd : Nat.card G ∣ n) (hcp : (n-262144)*Nat.card G ≤ k G*n) : False := by
  have os := ho.of_dvd_nat hd
  have lt := (Nat.le_of_dvd ho.pos hd).trans hu
  obtain ⟨a,ha⟩ := min_cube hs os
  let p := (Nat.card G).minFac
  have hp : p.Prime := Nat.minFac_prime (Finite.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial G)).ne'
  have op : Odd p := os.of_dvd_nat (Nat.minFac_dvd _)
  have oa := os.of_dvd_nat (show a ∣ Nat.card G from by rw [ha]; exact dvd_mul_left _ _)
  obtain ⟨i,rfl⟩ := oa
  have hv : p^3 ≤ 442368 := (Nat.le_of_dvd os.pos (min_cube hs os)).trans lt
  have hv' : p ≤ 75 := by
    by_contra! h
    have hmod := Nat.odd_iff.mp op
    have := Nat.pow_le_pow_left (show 77 ≤ p by omega) 3
    omega
  have hlp := hp.two_le
  have hmod := Nat.odd_iff.mp op
  have ht := simple_census ((p-3)/2) (by omega)
  rw [show 2*((p-3)/2)+3=p by omega] at ht
  have hz : 2*i+1 ≤ 442368/p^3 := (Nat.le_div_iff_mul_le (by exact pow_pos hp.pos _)).mpr
    (by rw [mul_comm,← show Nat.card G = p^3*(2*i+1) from ha];exact lt)
  obtain ⟨code,hc⟩ := ht i (Nat.zero_le _) (by omega)
  unfold sCase at hc
  rw [← show Nat.card G = p^3*(2*i+1) from ha] at hc
  exact not7371 hs (simple_reject hs ho hl hu hd hcp hc)

theorem section_solvable {G : Type*} [Group G] [Finite G] {n : ℕ} (ho : Odd n)
    (hl : 262144 < n) (hu : n ≤ 442368) (hd : Nat.card G ∣ n)
    (hcp : (n-262144)*Nat.card G ≤ k G*n) : Sol G := by
  by_cases hn : 1 < Nat.card G
  · have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hn
    by_cases h : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤
    · obtain ⟨N,hN,hb,ht⟩ := h
      have lt := card_lt_of_index (one_lt_index_of_ne_top ht)
      have lq : Nat.card (G ⧸ N) < Nat.card G := index_lt_of_card ((N.one_lt_card_iff_ne_bot).mpr hb)
      have h1 : (n-262144)*Nat.card N ≤ k N*n := by
        apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card G from Nat.card_pos)
        nlinarith only [Nat.mul_le_mul_right (Nat.card N) hcp,Nat.mul_le_mul_right n (k_sub_mul N)]
      have h2 : (n-262144)*Nat.card (G ⧸ N) ≤ k (G ⧸ N)*n := by
        apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card N from Nat.card_pos)
        rw [← index_eq_card,mul_assoc,index_mul_card]
        nlinarith only [hcp,Nat.mul_le_mul_right n (k_quot N)]
      have := section_solvable ho hl hu (N.card_subgroup_dvd_card.trans hd) h1
      have := section_solvable ho hl hu (N.index_dvd_card.trans hd) h2
      exact Group.isSolvable_of_subgroup_quotient N
    · have : IsSimpleGroup G := ⟨fun N hN => or_iff_not_imp_left.mpr fun hb =>
        Classical.byContradiction fun ht => h ⟨N,hN,hb,ht⟩⟩
      exact Classical.byContradiction fun hs => no_simple hs ho hl hu hd hcp
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp (show Nat.card G=1 by have := Nat.card_pos (α := G);omega)).1
    infer_instance
termination_by Nat.card G

theorem target_solvable (ho : Odd (Nat.card G)) (he : Nat.card G = k G + 262144) : Group.IsSolvable G := by
  have t := order_window ho he
  apply section_solvable ho t.1 t.2 (dvd_refl _)
  rw [Nat.sub_eq_of_eq_add he]
end Kourovka2052
