module

public import Kourovka2052.Rows

@[expose] public section

namespace Kourovka2052
open Subgroup SemidirectProduct

-- F is also useful with a conclusion about the individual action kernels.
abbrev OneCheck := ℕ → ℕ → ℕ → Bool
abbrev TwoCheck := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool

def oneAll (r : DB) (v h : ℕ) (top : Bool) (F : OneCheck) : Bool :=
  (divs h (v-1) top).all (fun d => pairsAll r h d (F d))

def twoAll (r : DB) (q h : ℕ) (top : Bool) (F : TwoCheck) : Bool :=
  let I := divs h (q-1) top
  I.all fun a => I.all fun b =>
    (divs h (a*b) false).all fun d => d%a != 0 || d%b != 0 ||
      pairsAll r h a fun l x =>
      (get r (h/b)).all fun y => !pairTest b l y ||
      (get r (h/d)).all fun u => !pairTest d l u || !pairTest (d/a) x u || !pairTest (d/b) y u ||
        F a b d l x y u

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem qcomm (K : Subgroup G) [K.Normal] [IsMulCommutative (G ⧸ K)] (x y : G) :
    (x*y)⁻¹*(y*x) ∈ K := by
  apply QuotientGroup.eq.mp
  change QuotientGroup.mk' K _ = QuotientGroup.mk' K _
  rw [map_mul,map_mul,mul_comm']

omit [Finite G] in
theorem qcomm_of (K : Subgroup G) [K.Normal] (h : ∀ x y : G, (x*y)⁻¹*(y*x) ∈ K) :
    IsMulCommutative (G ⧸ K) := by
  refine ⟨⟨fun x y => ?_⟩⟩
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective K x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective K y
  rw [← map_mul,← map_mul]
  exact QuotientGroup.eq.mpr (h a b)

omit [Finite G] in
theorem ix_inter (K L : Subgroup G) [L.Normal] : (K ⊓ L).index ∣ K.index*L.index := by
  have e := relIndex_mul_index (show K ⊓ L ≤ K from inf_le_left)
  rw [inf_relIndex_left] at e
  rw [← e,mul_comm K.index];exact mul_dvd_mul_right (relIndex_dvd_index_of_normal L K) _

theorem pair_inner {K S : Subgroup G} (le : S ≤ K) [S.Normal] [IsMulCommutative (G ⧸ S)] :
    pairTest (S.index/K.index) (k K) (k S) = true := by
  have : IsMulCommutative (K ⧸ S.subgroupOf K) := qcomm_of _ (fun a b => qcomm S a b)
  have t := pairTest_ok (S.subgroupOf K)
  rw [k_congr (subgroupOfEquivOfLe le)] at t
  rw [← relIndex_mul_index le,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero index_ne_zero_of_finite)]
  exact t

variable [Group.IsSolvable G] {R : DB} {top : Bool}

theorem oneAll_ok (v : Valid R) (ho : Odd (Nat.card G)) {m : ℕ} {F : OneCheck}
    (h : oneAll R m (Nat.card G) top F = true) (K : Subgroup G) [K.Normal]
    [IsMulCommutative (G ⧸ K)] (hd : K.index ∣ m-1) (ht : top=true → 1<K.index) :
    F K.index (k G) (k K) = true := by
  have d := divs_ok Nat.card_pos (Nat.pos_of_ne_zero index_ne_zero_of_finite) K.index_dvd_card hd ht
  exact pairsAll_ok v ho K (List.all_eq_true.mp h _ d)

theorem twoAll_ok (v : Valid R) (ho : Odd (Nat.card G)) {q : ℕ} {F : TwoCheck}
    (h : twoAll R q (Nat.card G) top F = true) (K L : Subgroup G) [K.Normal] [L.Normal]
    [IsMulCommutative (G ⧸ K)] [IsMulCommutative (G ⧸ L)]
    (ha : K.index ∣ q-1) (hb : L.index ∣ q-1) (ht : top=true → 1<K.index ∧ 1<L.index) :
    F K.index L.index (K ⊓ L).index (k G) (k K) (k L) (k (K ⊓ L : Subgroup G)) = true := by
  have da := divs_ok Nat.card_pos (Nat.pos_of_ne_zero index_ne_zero_of_finite) K.index_dvd_card ha (fun t => (ht t).1)
  have db := divs_ok Nat.card_pos (Nat.pos_of_ne_zero index_ne_zero_of_finite) L.index_dvd_card hb (fun t => (ht t).2)
  let S := K ⊓ L
  have dc := divs_ok Nat.card_pos (Nat.pos_of_ne_zero index_ne_zero_of_finite) S.index_dvd_card (ix_inter K L)
    (proper := false) (by simp)
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h _ da) _ db) _ dc
  have ea : K.index ∣ S.index := index_dvd_of_le inf_le_left
  have eb : L.index ∣ S.index := index_dvd_of_le inf_le_right
  simp only [Nat.mod_eq_zero_of_dvd ea,Nat.mod_eq_zero_of_dvd eb,bne_self_eq_false,Bool.false_or] at t
  have t' := pairsAll_ok v ho K t
  rw [size_index] at t'
  have t'' := List.all_eq_true.mp t' _ (data_ok v (ho.of_dvd_nat L.card_subgroup_dvd_card))
  simp only [pairTest_ok L,Bool.not_true,Bool.false_or,size_index] at t''
  have u := List.all_eq_true.mp t'' _ (data_ok v (ho.of_dvd_nat S.card_subgroup_dvd_card))
  have : IsMulCommutative (G ⧸ S) := qcomm_of S fun x y => ⟨qcomm K x y,qcomm L x y⟩
  simpa only [pairTest_ok S,pair_inner (show S ≤ K from inf_le_left),pair_inner (show S ≤ L from inf_le_right),
    Bool.not_true,Bool.false_or] using u

def oneNum (m d l u : ℕ) := (d*l+(m-1)*u)/d

def splitAll (R : DB) (q e h : ℕ) (top : Bool) (P : ℕ → Bool) : Bool :=
  oneAll R (q^e) h top (fun d l u => P (oneNum (q^e) d l u)) &&
  (e==1 || twoAll R q h top (fun a b d l x y u => P (splitNum h q a b d l x y u/h)))

variable {A : Type} [Group A] [Finite A]

theorem free_pass (v : Valid R) (ho : Odd (Nat.card G)) [IsMulCommutative A]
    (φ : G →* MulAut A) [IsMulCommutative (G ⧸ φ.ker)] (h : Free φ)
    (ht : top=true → (Nat.card A).Coprime (k (A ⋊[φ] G))) (ha : 1 < Nat.card A)
    {P : ℕ → Bool} (chk : oneAll R (Nat.card A) (Nat.card G) top
      (fun d l u => P (oneNum (Nat.card A) d l u)) = true) : P (k (A ⋊[φ] G)) = true := by
  have h1 : top=true → 1 < φ.ker.index := by
    intro t
    apply one_lt_index_of_ne_top
    intro hker
    have eq := k_trivial (φ := φ) (index_eq_one.mpr hker)
    rw [(k_eq_iff A).mpr inferInstance] at eq
    exact Nat.not_coprime_of_dvd_of_dvd ha (dvd_refl _) (eq ▸ dvd_mul_right _ _) (ht t)
  have w := oneAll_ok v ho chk φ.ker (free_index h) h1
  unfold oneNum at w
  rw [← k_free h,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero index_ne_zero_of_finite)] at w
  exact w

theorem split_pass (v : Valid R) (ho : Odd (Nat.card G)) (hc : (Nat.card A).Coprime (Nat.card G))
    (φ : G →* MulAut A) (ht : top=true → (Nat.card A).Coprime (k (A ⋊[φ] G)))
    {q e : ℕ} (hq : q.Prime) (ha : Nat.card A=q^e) (he : e=1 ∨ e=2)
    {P : ℕ → Bool} (ch : splitAll R q e (Nat.card G) top P = true) : P (k (A ⋊[φ] G)) = true := by
  rw [splitAll,Bool.and_eq_true] at ch
  obtain ⟨hf,hs⟩ := ch
  rw [← ha] at hf
  have h1 : 1 < Nat.card A := by rw [ha];exact one_lt_pow₀ hq.one_lt (by omega)
  rcases he with he|he
  · rw [he,pow_one] at ha
    have := small_ab hq (Or.inl ha)
    have := prime_cyclic hq ha φ
    exact free_pass v ho φ (prime_free _ hq ha) ht h1 hf
  rw [he] at ha
  have := small_ab hq (Or.inr ha)
  rcases square_cases φ hc ho hq ha with h|⟨K,L,hk,hl,ck,cl,ak,al,ht',et⟩
  · have : IsMulCommutative (G ⧸ φ.ker) := qcomm_of _ fun x y => by
      rw [MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_mul,(square_comm hq ha ho hc φ x y).eq,inv_mul_cancel]
    exact free_pass v ho φ h ht h1 hf
  simp only [he,show ((2:ℕ)==1)=false from rfl,Bool.false_or] at hs
  have w := twoAll_ok v ho hs K L ak al (fun t => ht' (ht t))
  rw [← et,Nat.mul_div_cancel _ Nat.card_pos] at w
  exact w
end Kourovka2052
