module

public import Kourovka2052.Collision
public import Mathlib.Data.Finite.Perm

@[expose] public section

/-! Necessary local conditions for a nonsolvable simple odd section. -/
noncomputable section
namespace Kourovka2052
open Subgroup MulAction
variable {G : Type*} [Group G] [Finite G] {p : ℕ}

theorem exact_power {u a p : ℕ} (hp : p.Prime) (hu : ∃ i, u=p^i) (ha : ¬ p ∣ a)
    (hm : Nat.card G = u*a) (P : Sylow p G) : Nat.card P.1 = u ∧ P.1.index = a := by
  have : Fact p.Prime := ⟨hp⟩
  have ne := (Nat.card_pos (α := G)).ne'
  obtain ⟨i,rfl⟩ := hu
  have h : Nat.card P.1 = p^i := by
    rw [P.card_eq_multiplicity,hm,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
      (show a ≠ 0 by intro e; exact ha (e ▸ dvd_zero _)),Finsupp.add_apply,
      Nat.factorization_pow,Nat.factorization_eq_zero_of_not_dvd ha,add_zero,Finsupp.smul_apply,
      hp.factorization_self,smul_eq_mul,mul_one]
  exact ⟨h,Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) (by rw [← hm,← h,card_mul_index])⟩

theorem aut_moved {p : ℕ} (hp : p.Prime) {U : Subgroup (MulAut G)} (hd : p ∣ Nat.card U)
    (hc : ¬p ∣ Nat.card G) : ∃ v : ℕ, 1 < v ∧ v ∣ Nat.card G ∧ v % p = 1 := by
  obtain ⟨S,hS⟩ := card_prime_subgroup hp hd
  have he : Nat.card (S.map U.subtype) = p := by rw [card_map_of_injective U.subtype_injective,hS]
  obtain ⟨v,⟨a,b,_,t⟩,_⟩ := moved_index hp he hc
  exact ⟨v,a,b,t⟩

omit [Finite G] in
theorem small_ab {p : ℕ} (hp : p.Prime) (h : Nat.card G = p ∨ Nat.card G = p^2) : IsMulCommutative G := by
  have : Fact p.Prime := ⟨hp⟩
  rcases h with h|h
  · have : IsCyclic G := isCyclic_of_prime_card h; infer_instance
  · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq h

omit [Finite G] in
theorem simple_center [IsSimpleGroup G] (hs : ¬Group.IsSolvable G) : center G = ⊥ := by
  apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal (center G)).resolve_right
  intro ht
  exact hs (Group.isSolvable_of_comm (fun x y => mem_center_iff.mp (show y ∈ center G by rw [ht]; exact mem_top _) x))

theorem simple_fact [IsSimpleGroup G] {H : Subgroup G} (h : H ≠ ⊤) : Nat.card G ∣ H.index.factorial := by
  have he := core_of_simple H h
  have w := congrArg Subgroup.index he
  rw [normalCore_eq_ker,index_ker,index_bot] at w
  rw [← w, index_eq_card, ← Nat.card_perm]
  exact card_subgroup_dvd_card _

theorem simple_cp [IsSimpleGroup G] (hs : ¬Group.IsSolvable G) {s : ℕ}
    (hl : ∀ i, i ∣ Nat.card G → 1 < i → Nat.card G ∣ i.factorial → s ≤ i) :
    s * k G + 1 ≤ Nat.card G + s := by
  classical
  let := Fintype.ofFinite G
  have h (x : G) : s * Nat.card (centralizer ({x} : Set G)) + (if x = 1 then Nat.card G else 0) ≤
      Nat.card G + (if x = 1 then s*Nat.card G else 0) := by
    let C := centralizer ({x} : Set G)
    split
    · rw [add_comm (Nat.card G)]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_of_dvd Nat.card_pos C.card_subgroup_dvd_card)) _
    · rename_i hnx
      have hc : C ≠ ⊤ := by
        intro he
        have hz : x ∈ center G := mem_center_iff.mpr fun y => mem_centralizer_singleton_iff.mp
          (show y ∈ C by rw [he]; exact mem_top _)
        rw [simple_center hs] at hz
        exact hnx hz
      exact Nat.add_le_add_right ((Nat.mul_le_mul_right _ (hl _ C.index_dvd_card
        (one_lt_index_of_ne_top hc) (simple_fact hc))).trans_eq C.index_mul_card) _
  have w := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_centralizer,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Finset.sum_const,smul_eq_mul,Finset.card_univ,← Nat.card_eq_fintype_card] at w
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card G from Nat.card_pos)
  nlinarith only [w]

theorem syl_not_top [IsSimpleGroup G] (hp : p.Prime) (hs : ¬Group.IsSolvable G) (P : Sylow p G) : P.1 ≠ ⊤ := by
  intro he
  have : Fact p.Prime := ⟨hp⟩
  have pg : IsPGroup p G := P.isPGroup.of_surjective P.1.subtype (fun x =>
    ⟨⟨x,by rw [he]; exact mem_top _⟩,rfl⟩)
  have hc := Finite.one_lt_card_iff_nontrivial.mpr pg.center_nontrivial
  rw [simple_center hs,card_bot] at hc
  omega

theorem transfer_block [IsSimpleGroup G] (hp : p.Prime) (hs : ¬Group.IsSolvable G)
    (P : Sylow p G) (hc : Nat.card P.1 = p ∨ Nat.card P.1 = p^2) :
    ∃ r : ℕ, r.Prime ∧ r ∣ (Nat.card (normalizer (P : Set G)) / Nat.card P.1) ∧
      (p%r=1 ∨ (Nat.card P.1=p^2 ∧ p^2%r=1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hab := small_ab hp hc
  let A := P.1
  let B := normalizer (A : Set G)
  let φ := A.normalizerMonoidHom
  have ht : φ.ker ≠ ⊤ := by
    intro he
    have le : normalizer (P : Set G) ≤ centralizer (P : Set G) := by
      intro x hx y hy
      have eq : φ ⟨x,hx⟩ = 1 := by change (⟨x,hx⟩ : B) ∈ φ.ker; rw [he];exact mem_top _
      have e := congrArg (fun f : MulAut A => (f ⟨y,hy⟩ : G)) eq
      exact (mul_inv_eq_iff_eq_mul.mp (show x*y*x⁻¹=y from e)).symm
    have h := MonoidHom.ker_transferSylow_isComplement' P le
    have hi := h.index_eq_card.symm
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (MonoidHom.transferSylow P le).ker with hn|hn
    · rw [hn,card_bot] at hi
      exact syl_not_top hp hs P (index_eq_one.mp hi.symm)
    · have c := h.symm.index_eq_card
      rw [hn,index_top] at c
      rcases hc with he|he <;> rw [he] at c
      · exact hp.ne_one c.symm
      · exact (one_lt_pow₀ hp.one_lt (by decide +kernel : (2:ℕ)≠0)).ne c
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (one_lt_index_of_ne_top ht).ne'
  have le : A.subgroupOf B ≤ φ.ker := by
    intro x hx
    have h : x.val ∈ A := hx
    apply MonoidHom.mem_ker.mpr
    exact MulEquiv.ext fun y => Subtype.ext (mul_inv_eq_iff_eq_mul.mpr
      (show x.val * y.val = y.val * x.val from congrArg Subtype.val (mul_comm' (⟨x.val,h⟩ : A) y)))
  have ll : A ≤ B := le_normalizer
  have hd' : r ∣ A.relIndex B := hd.trans (index_dvd_of_le le)
  have hn : ¬ r ∣ Nat.card A := by
    intro he
    have := P.card_coprime_index
    exact (Nat.not_coprime_of_dvd_of_dvd hr.one_lt he (hd'.trans (relIndex_dvd_index_of_le ll))) this
  obtain ⟨v,hv,vd,m⟩ := aut_moved hr (U := φ.range) (by rw [range_card];exact hd) hn
  refine ⟨r,hr,?_,?_⟩
  · have eq : Nat.card B = A.relIndex B * Nat.card A := by rw [← rel_card A B,inf_eq_left.mpr ll]
    change r ∣ Nat.card B / Nat.card A
    rw [eq,Nat.mul_div_cancel _ Nat.card_pos];exact hd'
  · have w : Nat.card A ∣ p^2 := hc.elim (fun he => he.symm ▸ dvd_pow_self _ (by decide +kernel : (2:ℕ)≠0)) (fun he => he.symm ▸ dvd_refl _)
    obtain ⟨i,hi,e⟩ := (Nat.dvd_prime_pow hp).mp (vd.trans w)
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with h|h|h <;> subst i <;> subst v
    · simp at hv
    · exact Or.inl (by simpa using m)
    · refine Or.inr ⟨?_,m⟩
      exact Nat.dvd_antisymm w vd

theorem syl_large [IsSimpleGroup G] (hp : p.Prime) (hs : ¬Group.IsSolvable G)
    (P : Sylow p G) (hd : p ∣ Nat.card G) : 1 < Nat.card (Sylow p G) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [P.card_eq_index_normalizer]
  apply one_lt_index_of_ne_top
  intro he
  have : P.1.Normal := normalizer_eq_top_iff.mp he
  exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal P.1).elim
    (P.ne_bot_of_dvd_card hd) (syl_not_top hp hs P)
end Kourovka2052
