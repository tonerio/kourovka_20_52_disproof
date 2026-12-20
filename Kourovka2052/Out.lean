module

public import Kourovka2052.Action

@[expose] public section

/-! Outgoing actions detected by a prime-index recursion, without chief series. -/
noncomputable section
namespace Kourovka2052
open Subgroup SemidirectProduct MulAction
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G] {p : ℕ}

def Moved (n p v : ℕ) := 1 < v ∧ v ∣ n ∧ (∃ q i : ℕ, q.Prime ∧ v = q^i) ∧ v % p = 1

def Out (n l p : ℕ) := ∃ v, Moved n p v ∧ l * (p^2*v) ≤ n * (v + (p^2-1))

theorem moved_index (hp : p.Prime) {P : Subgroup (MulAut G)} (hP : Nat.card P = p)
    (hcop : ¬p ∣ Nat.card G) : ∃ v, Moved (Nat.card G) p v ∧ v ≤ (fixed P).index := by
  have : Fact p.Prime := ⟨hp⟩
  have ht : fixed P ≠ ⊤ := fun he => (fixed_lt P (by rw [hP]; exact hp.one_lt)).ne (by rw [he,card_top])
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (one_lt_index_of_ne_top ht).ne'
  have : Fact q.Prime := ⟨hq⟩
  have hpg : IsPGroup p P := IsPGroup.of_card (n := 1) (by rw [pow_one,hP])
  have hn : ¬p ∣ Nat.card (Sylow q G) := by
    let Q : Sylow q G := Classical.arbitrary _
    exact fun h => hcop (h.trans (Q.card_dvd_index.trans Q.1.index_dvd_card))
  obtain ⟨Q,hQ⟩ := hpg.nonempty_fixed_point_of_prime_not_dvd_card (Sylow q G) hn
  let X : SubMulAction P G := ⟨Q.1, by
    intro σ x hx
    have e := congrArg Sylow.toSubgroup (mem_fixedPoints.mp hQ σ)
    change σ • Q.1 = Q.1 at e
    exact (e ▸ Subgroup.smul_mem_pointwise_smul x σ Q.1 hx : σ • x ∈ Q.1)⟩
  let D := (fixed P).subgroupOf Q.1
  have h1 : 1 < D.index := by
    apply one_lt_index_of_ne_top
    intro he
    have le : Q.1 ≤ fixed P := fun x hx => (show (⟨x,hx⟩ : Q.1) ∈ D by rw [he]; exact mem_top _)
    exact Q.not_dvd_index (hd.trans (index_dvd_of_le le))
  have hdv := D.index_dvd_card.trans Q.1.card_subgroup_dvd_card
  have hc : Nat.card Q.1 ≡ Nat.card D [MOD p] := by
    have he : Nat.card (fixedPoints P X) = Nat.card D := by
      exact Nat.card_congr {
        toFun := fun x => ⟨⟨x.1.1,x.1.2⟩,fun a => congrArg Subtype.val (mem_fixedPoints.mp x.2 a)⟩
        invFun := fun x => ⟨⟨x.1.1,x.1.2⟩,mem_fixedPoints.mpr fun a => Subtype.ext (x.2 a)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← he]; exact hpg.card_modEq_card_fixedPoints X
  have cc := hp.coprime_iff_not_dvd.mpr (show ¬p ∣ Nat.card D from fun h =>
    hcop (h.trans (D.card_subgroup_dvd_card.trans Q.1.card_subgroup_dvd_card)))
  have mod : D.index ≡ 1 [MOD p] := Nat.ModEq.cancel_right_of_coprime cc (by rw [index_mul_card,one_mul];exact hc)
  refine ⟨D.index,⟨h1,hdv,?_,Eq.trans mod (Nat.mod_eq_of_lt hp.one_lt)⟩,index_comap_le _ _⟩
  obtain ⟨i,hi⟩ := Q.isPGroup.index D
  exact ⟨q,i,hq,hi⟩

theorem out_up {a b n l : ℕ} (h : Out a b p) (hd : a ∣ n) (ha : 0 < a) (hc : l*a ≤ b*n) : Out n l p := by
  obtain ⟨v,⟨hv,hv',e,m⟩,hle⟩ := h
  refine ⟨v,⟨hv,hv'.trans hd,e,m⟩,Nat.le_of_mul_le_mul_right ?_ ha⟩
  nlinarith only [Nat.mul_le_mul_right (p^2*v) hc,Nat.mul_le_mul_left n hle]

theorem out_action {H : Type*} [Group H] [Finite H] (hp : p.Prime) (hH : Nat.card H = p)
    (hc : ¬ p ∣ Nat.card G) (φ : H →* MulAut G) (hi : φ.ker.index = p) :
    Out (Nat.card (G ⋊[φ] H)) (k (G ⋊[φ] H)) p := by
  obtain ⟨v,⟨hv,hd,e,m⟩,hle⟩ := moved_index hp ((range_card φ).trans hi) hc
  have eq := k_prime_act φ hp hi hc
  have ha : Nat.card φ.ker = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← hi,index_mul_card,hH,hi,mul_one])
  have hk : k φ.ker = 1 := le_antisymm ((k_le _).trans ha.le) (k_pos _)
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic H := isCyclic_of_prime_card hH
  have hk' : k H = p := ((k_eq_iff H).mpr inferInstance).trans hH
  rw [hk,hk',mul_one,mul_one] at eq
  have hfix := (Nat.mul_le_mul hle (k_le (fixed φ.range))).trans_eq (fixed φ.range).index_mul_card
  have e1 : p^2 - 1 + 1 = p^2 := Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)
  rw [SemidirectProduct.card,hH]
  refine ⟨v,⟨hv,hd.trans (dvd_mul_right _ _),e,m⟩,?_⟩
  have t : p * k (G ⋊[φ] H) = k G + (p^2-1)*k (fixed φ.range) := by
    nlinarith only [eq,congrArg (· * k (fixed φ.range)) e1]
  have u : p * k (G ⋊[φ] H) * v ≤ Nat.card G * (v+(p^2-1)) := by
    rw [t]
    nlinarith only [Nat.mul_le_mul_left (p^2-1) hfix,Nat.mul_le_mul_right v (k_le G)]
  nlinarith only [Nat.mul_le_mul_right p u]

omit [Finite G] in
theorem norm_of_trivial {A B : Subgroup G} [A.Normal] (h : A.IsComplement' B)
    (hi : (act A B).ker.index = 1) : B.Normal := by
  rw [← normalizer_eq_top_iff]
  apply top_unique
  rw [← h.sup_eq_top]
  refine sup_le ?_ le_normalizer
  intro x hx
  apply centralizer_le_normalizer
  intro y hy
  have he : act A B ⟨y,hy⟩ = 1 := by
    change (⟨y,hy⟩ : B) ∈ (act A B).ker
    rw [index_eq_one.mp hi]; exact mem_top _
  have t := congrArg (fun σ : MulAut A => (σ ⟨x,hx⟩ : G)) he
  exact mul_inv_eq_iff_eq_mul.mp (show y*x*y⁻¹=x from t)

theorem out_of_nonnormal {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    (hp : p.Prime) (S : Sylow p G) (hs : ¬ S.1.Normal) : Out (Nat.card G) (k G) p := by
  have : Fact p.Prime := ⟨hp⟩
  have normal (U : Sylow p G) (hu : U.1.Normal) : False := by
    exact hs ((S.maximal_isPGroup.eq_of_ge U.isPGroup (by rw [U.maximal_isPGroup.eq_of_ge S.isPGroup (U.isPGroup.le_sylow_of_normal S)])) ▸ hu)
  have hn : 1 < Nat.card G := by
    have ne : S.1 ≠ ⊤ := by intro e;apply hs;rw [e];infer_instance
    exact (one_lt_index_of_ne_top ne).trans_le (Nat.le_of_dvd Nat.card_pos S.1.index_dvd_card)
  obtain ⟨N,hN,hi⟩ := prime_index hn
  let R : Sylow p N := Classical.arbitrary _
  have lt := card_lt_of_index hi.one_lt
  by_cases hr : R.1.Normal
  · have := R.characteristic_of_normal hr
    let E := R.1.map N.subtype
    have he : E.Normal := by
      constructor
      rintro x ⟨y,hy,rfl⟩ g
      exact ⟨MulAut.conjNormal g y,characteristic_iff_le_comap.mp this (MulAut.conjNormal g) hy,rfl⟩
    have ep : IsPGroup p E := R.isPGroup.map N.subtype
    by_cases h1 : 1 < Nat.card E
    · have t : Nat.card (G ⧸ E) < Nat.card G := index_lt_of_card h1
      let π := QuotientGroup.mk' E
      let T : Sylow p (G ⧸ E) := Classical.arbitrary _
      have ht : ¬ T.1.Normal := by
        intro h
        have hker : IsPGroup p π.ker := by rw [show π.ker = E from QuotientGroup.ker_mk' _];exact ep
        apply normal (T.comapOfKerIsPGroup π hker (by rw [MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective E)]; exact le_top))
        rw [Sylow.coe_comapOfKerIsPGroup]; infer_instance
      apply out_up (out_of_nonnormal hp T ht) E.index_dvd_card Nat.card_pos
      change k G * E.index ≤ _
      have l := Nat.mul_le_mul_right E.index (k_quot E)
      rw [mul_comm (Nat.card E),mul_assoc,card_mul_index] at l
      exact l
    have ce : Nat.card R.1 = 1 := by
      unfold E at h1
      rw [card_map_of_injective (subtype_injective N)] at h1
      have := Nat.card_pos (α := R.1); omega
    have hn : ¬p ∣ Nat.card N := by
      intro h; have hd := R.dvd_card_of_dvd_card h;rw [ce] at hd;exact hp.not_dvd_one hd
    have eq : N.index = p := by
      by_contra hne
      have w : ¬ p ∣ E.index := by
        rw [show E.index = R.1.index * N.index from index_map_subtype R.1]
        exact fun h => (hp.dvd_mul.mp h).elim R.not_dvd_index
          (fun d => hne ((hi.eq_one_or_self_of_dvd _ d).resolve_left hp.ne_one).symm)
      exact normal (ep.toSylow w) he
    obtain ⟨B,hb⟩ := Subgroup.exists_right_complement'_of_coprime (N := N)
      (by rw [eq]; exact (hp.coprime_iff_not_dvd.mpr hn).symm)
    have cb := hb.symm.index_eq_card.symm.trans eq
    have d := (act N B).ker.index_dvd_card
    rw [cb] at d
    rcases hp.eq_one_or_self_of_dvd _ d with h|h
    · exact (normal ((IsPGroup.of_card (p := p) (n := 1) (by rw [cb,pow_one])).toSylow
        (by rw [hb.index_eq_card]; exact hn)) (norm_of_trivial hb h)).elim
    · rw [k_split hb,← hb.card_mul_card,← SemidirectProduct.card (φ := act N B)]
      exact out_action hp cb hn (act N B) h
  exact out_up (out_of_nonnormal hp R hr) N.card_subgroup_dvd_card Nat.card_pos (k_sub_mul N)
termination_by Nat.card G
end Kourovka2052
