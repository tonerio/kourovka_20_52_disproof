module

public import Kourovka2052.Checks

@[expose] public section

namespace Kourovka2052
open Subgroup SemidirectProduct

def actionNum (s f r l u : ℕ) := f*l + (s-f)/r*u

def actsAll (R : DB) (q e h r : ℕ) (P : ℕ → Bool) : Bool :=
  (get R (q^e)).all fun s =>
    (get R h).all (fun l => P (s*l)) &&
    (r==1 || every (fun i => let c := q^i;
                              (q^e-c)%r != 0 ||
                              (get R c).all fun f => (s==q^e && f != c) || s < f || (s-f)%r != 0 ||
                                pairsAll R h r fun l u => P (actionNum s f r l u)) e)

-- r=0: prime or prime-square abelian module. Otherwise the image has order 1 or r.
def pass (R : DB) (q e h r : ℕ) (top : Bool) (P : ℕ → Bool) : Bool :=
  if r == 0 then (e==1 || e==2) && splitAll R q e h top P
  else imgTest q e h r && actsAll R q e h r P

variable {G A : Type} [Group G] [Finite G] [Group A] [Finite A]

theorem fixed_counts {r : ℕ} (hr : r.Prime) {U : Subgroup (MulAut A)} (hu : Nat.card U=r)
    (hc : ¬r ∣ Nat.card A) :
    k (fixed U) ≤ k A ∧ r ∣ k A - k (fixed U) := by
  have h1 : k (fixed U) ≤ k A := by
    rw [← preserved_eq hr (P:=U) (IsPGroup.of_card (n:=1) (by rw [hu,pow_one])) hc]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  refine ⟨h1,?_⟩
  have hi : U.subtype.ker.index=r := by rw [U.ker_subtype,index_bot,hu]
  have he := k_prime_act U.subtype hr hi hc
  rw [U.range_subtype, U.ker_subtype] at he
  have kb : k (⊥ : Subgroup U) = 1 := by rw [(k_eq_iff _).mpr inferInstance,card_bot]
  rw [kb,mul_one,mul_one] at he
  apply (Nat.modEq_iff_dvd' h1).mp
  have t := congrArg (· % r) he
  unfold Nat.ModEq
  simpa only [mul_assoc,Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod,add_zero] using t

variable [Group.IsSolvable G] [Group.IsSolvable A]

theorem act_pass {R : DB} (v : Valid R) (ho : Odd (Nat.card G)) (oa : Odd (Nat.card A))
    (hc : (Nat.card A).Coprime (Nat.card G)) (φ : G →* MulAut A) {q e r : ℕ}
    (hq : q.Prime) (ha : Nat.card A=q^e) (hi : imgTest q e (Nat.card G) r=true)
    {P : ℕ → Bool} (ch : actsAll R q e (Nat.card G) r P=true) : P (k (A ⋊[φ] G)) = true := by
  have h := List.all_eq_true.mp ch _ (show k A ∈ get R (q^e) by rw [← ha];exact data_ok v oa)
  rw [Bool.and_eq_true] at h
  rcases imgTest_ok φ hq ha hi with he|⟨hr,he⟩
  · rw [k_trivial he];exact List.all_eq_true.mp h.1 _ (data_ok v ho)
  have h2 := h.2
  rw [Bool.or_eq_true,beq_iff_eq] at h2
  replace h2 := h2.resolve_left hr.ne_one
  have pr : Nat.card φ.range=r := (range_card φ).trans he
  have pg : IsPGroup r φ.range := IsPGroup.of_card (n:=1) (by rw [pr,pow_one])
  have hcop : ¬r ∣ Nat.card A := fun hd => Nat.not_coprime_of_dvd_of_dvd hr.one_lt hd
    (he ▸ φ.ker.index_dvd_card) hc
  obtain ⟨hd,hl,ht⟩ := p_fixed_div hr _ pg (by rw [pr];exact hr.one_lt)
  rw [ha] at hd hl ht
  obtain ⟨i,_,ei⟩ := (Nat.dvd_prime_pow hq).mp hd
  rw [ei] at hl ht
  have t := every_ok h2 ((Nat.pow_lt_pow_iff_right hq.one_lt).mp hl)
  simp only [Nat.mod_eq_zero_of_dvd ht,bne_self_eq_false,Bool.false_or] at t
  let U := fixed φ.range
  have h3 := List.all_eq_true.mp t _ (show k U ∈ get R (q^i) from getGood v _ _
    (oa.of_dvd_nat U.card_subgroup_dvd_card) ei)
  have hf : ¬ (k A=q^e ∧ k U ≠ q^i) := by
    rintro ⟨t,ne⟩
    have := (k_eq_iff _).mp (t.trans ha.symm)
    exact ne (((k_eq_iff _).mpr inferInstance).trans ei)
  obtain ⟨le,d⟩ := fixed_counts hr pr hcop
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h3
  replace h3 := h3.resolve_left (not_or.mpr ⟨not_or.mpr ⟨hf,le.not_gt⟩,not_not.mpr (Nat.mod_eq_zero_of_dvd d)⟩)
  rw [← he] at h3
  have : Fact r.Prime := ⟨hr⟩
  have : IsCyclic (G ⧸ φ.ker) := isCyclic_of_prime_card he
  have t4 := pairsAll_ok v ho φ.ker h3
  rw [he] at t4
  have w := k_prime_act φ hr he hcop
  have eq : k (A ⋊[φ] G) = actionNum (k A) (k U) r (k G) (k φ.ker) := by
    apply Nat.eq_of_mul_eq_mul_left hr.pos
    unfold actionNum U
    rw [mul_add,← mul_assoc r ((k A-k (fixed φ.range))/r),Nat.mul_div_cancel' d]
    nlinarith only [w,congrArg (· * k φ.ker) (Nat.sub_add_cancel le)]
  rw [eq];exact t4

omit [Group.IsSolvable A] in
theorem pass_ok {R : DB} (v : Valid R) (ho : Odd (Nat.card G))
    {Q : Subgroup G} [Q.Normal] {q e r : ℕ} (hq : q.Prime) (ha : Nat.card Q=q^e) (hn : ¬q ∣ Q.index)
    {top : Bool} (ht : top=true → (Nat.card G).Coprime (k G))
    {P : ℕ → Bool} (ch : pass R q e Q.index r top P=true) : P (k G) = true := by
  have cp : (Nat.card Q).Coprime Q.index := by rw [ha];exact (hq.coprime_iff_not_dvd.mpr hn).pow_left e
  obtain ⟨B,hB⟩ := Subgroup.exists_right_complement'_of_coprime cp
  rw [hB.symm.index_eq_card] at ch cp
  have hb := ho.of_dvd_nat B.card_subgroup_dvd_card
  rw [k_split hB]
  unfold pass at ch
  split at ch <;> rw [Bool.and_eq_true] at ch
  · exact split_pass v hb cp _ (fun h => by rw [← k_split hB];exact (ht h).of_dvd_left Q.card_subgroup_dvd_card)
      hq ha (by simpa using ch.1) ch.2
  · exact act_pass v hb (ho.of_dvd_nat Q.card_subgroup_dvd_card) cp _ hq ha ch.1 ch.2

def pre (n l q e h : ℕ) : Bool :=
  fastPrime q && 0 < e && n == q^e*h && h%q != 0 && n ≤ 442368 && quiet n l q h

theorem pre_ok (ho : Odd (Nat.card G)) {n l q e h : ℕ} (e1 : Nat.card G=n)
    (e2 : l=0 ∨ k G=l) (ch : pre n l q e h = true) :
    q.Prime ∧ ¬q ∣ h ∧ ∃ Q : Subgroup G, Q.Normal ∧ Nat.card Q=q^e ∧ Q.index=h := by
  subst n
  simp only [pre,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at ch
  obtain ⟨⟨⟨⟨⟨hp,he⟩,hn⟩,ht⟩,hu⟩,c⟩ := ch
  have hq := fastPrime_ok hp
  have nh := mt Nat.mod_eq_zero_of_dvd ht
  refine ⟨hq,nh,?_⟩
  rcases e2 with el|el
  · have : Fact q.Prime := ⟨hq⟩
    let S : Sylow q G := Classical.arbitrary _
    refine ⟨S.1,?_,exact_power hq ⟨e,rfl⟩ nh hn S⟩
    by_contra hs
    have w := out_of_nonnormal hq S hs
    rw [el] at c
    exact quiet_ok hq hn he ho hu c (out_up w (dvd_refl _) Nat.card_pos (by simp))
  · rw [← el] at c;exact force_syl hq he hn nh ho hu c

def certify (R : DB) (n q e h r : ℕ) (L : List ℕ) :=
  pre n 0 q e h && pass R q e h r false (fun k => !basic n k || L.contains k)

theorem certify_ok {R : DB} (v : Valid R) {n q e h r : ℕ} {L : List ℕ}
    (ch : certify R n q e h r L = true) : Good n L := by
  intro G _ _ _ ho he
  rw [certify,Bool.and_eq_true] at ch
  obtain ⟨hp,nh,Q,hQ,cq,iq⟩ := pre_ok ho he (Or.inl rfl) ch.1
  have t := pass_ok v ho hp cq (by rw [iq];exact nh) (by simp : false=true → _)
    (P := fun a => !basic n a || L.contains a) (r := r) (by rw [iq];exact ch.2)
  simpa [← he,basic_ok ho] using t

def excludeOrder (R : DB) (n q e h r : ℕ) :=
  pre n (n-262144) q e h && pass R q e h r true (fun k => k != n-262144)

def Excluded (n : ℕ) := ∀ (G : Type) [Group G] [Finite G] [Group.IsSolvable G],
  Odd (Nat.card G) → Nat.card G=n → k G=n-262144 → False

theorem excludeOrder_sound {R : DB} (v : Valid R) {n q e h r : ℕ} (hn : 262144 ≤ n)
    (ch : excludeOrder R n q e h r = true) : Excluded n := by
  intro G _ _ _ ho he hk
  rw [excludeOrder,Bool.and_eq_true] at ch
  obtain ⟨hp,nh,Q,hQ,cq,iq⟩ := pre_ok ho he (Or.inr hk) ch.1
  have t := pass_ok v ho hp cq (by rw [iq];exact nh) (fun _ => cop_defect ho (by omega))
    (top := true) (P := fun a => a != n-262144) (r := r) (by rw [iq];exact ch.2)
  simp [hk] at t
end Kourovka2052
