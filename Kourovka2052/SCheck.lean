module

public import Kourovka2052.Check

@[expose] public section

/-! Verified local checker for an odd simple section of an alleged target. -/
namespace Kourovka2052
open Subgroup

/-- No smaller permissible Sylow number than `i`. -/
def firstIdx (p a i : ℕ) : Bool :=
  every (fun j => i ≤ idx p j || a % idx p j != 0) (i / (2*p))

def rejectSyl (p v a : ℕ) : Bool :=
  every (fun j =>
    let i := idx p j
    a % i != 0 ||
    (p < v && i % (p^2) != 1 && firstIdx p a i) ||
    (v ≤ p^2 && cop (a / i) (v-1))) (a / (2*p))

def topMin (s : ℕ) := (262144/s + 1 + (262144/s)%2)*s

def rejectSimple (s code : ℕ) : Bool :=
  let p := code/16
  let e := code%16
  let v := p^e
  let a := s/v
  let t := if 5040 < s then max 9 p else max 3 p
  let m := topMin s
  s == 7371 || fastPrime p && 0 < e && s == v*a && a%p != 0 &&
    (442368 < m || (s+t)*m < s*t*(m-262144) || rejectSyl p v a)

theorem firstIdx_ok {p a i : ℕ} (hp : p.Prime) (op : Odd p) (oa : Odd a)
    (hc : firstIdx p a i = true) {z : ℕ} (hz : 1 < z) (hd : z ∣ a) (hm : z%p=1) (hlt : z < i) : False := by
  obtain ⟨j,hj,rfl⟩ := idx_ok hp.pos hz (oa.of_dvd_nat hd) op hm hlt.le
  have := every_ok hc hj
  simp [Nat.mod_eq_zero_of_dvd hd,hlt.not_ge] at this

theorem rejectSyl_ok {G : Type*} [Group G] [Finite G] [IsSimpleGroup G] (hs : ¬ Group.IsSolvable G)
    (ho : Odd (Nat.card G)) {p e a : ℕ} (hp : p.Prime) (he : 0<e)
    (ha : ¬p ∣ a) (hn : Nat.card G = p^e*a) (chk : rejectSyl p (p^e) a = true) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := Classical.arbitrary _
  obtain ⟨cv,ia⟩ := exact_power hp (u := p^e) ⟨e,rfl⟩ ha hn P
  have dd : p ∣ Nat.card G := by rw [hn]; exact (dvd_pow_self _ he.ne').trans (dvd_mul_right _ _)
  have oa : Odd a := ho.of_dvd_nat (ia ▸ P.1.index_dvd_card)
  have il := syl_large hp hs P dd
  have idv : Nat.card (Sylow p G) ∣ a := ia ▸ P.card_dvd_index
  have ai : 0 < a := oa.pos
  obtain ⟨j,hj,ij⟩ := idx_ok hp.pos il (oa.of_dvd_nat idv) (ho.of_dvd_nat dd)
    (syl_card_mod p G) (Nat.le_of_dvd ai idv)
  have ok := every_ok chk hj
  simp only [ij,Nat.mod_eq_zero_of_dvd idv,bne_self_eq_false,Bool.false_or,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
  rcases ok with ⟨⟨hl,ne⟩,hf⟩|⟨le,hc⟩
  · rcases syl_square P (core_of_simple _ (syl_not_top hp hs P)) (cv.symm ▸ hl) with h|⟨z,hz,hd,hm,ht⟩
    · exact ne h
    exact firstIdx_ok hp (ho.of_dvd_nat dd) oa hf hz (ia ▸ hd) hm ht
  have h2 : e ≤ 2 := (Nat.pow_le_pow_iff_right hp.one_lt).mp le
  have he' : Nat.card P.1 = p ∨ Nat.card P.1 = p^2 := by
    rcases (show e=1 ∨ e=2 by omega) with h|h <;> rw [cv,h] <;> simp
  obtain ⟨r,hr,hd,hmod⟩ := transfer_block hp hs P he'
  have eq : Nat.card (normalizer (P : Set G)) / Nat.card P.1 = a / Nat.card (Sylow p G) := by
    have hh : Nat.card (normalizer (P : Set G)) = (a / Nat.card (Sylow p G)) * Nat.card P.1 := by
      apply Nat.eq_of_mul_eq_mul_right (show Nat.card (Sylow p G)>0 from Nat.card_pos)
      rw [mul_right_comm _ (Nat.card P.1), Nat.div_mul_cancel idv,P.card_eq_index_normalizer,card_mul_index,
        ← ia,index_mul_card]
    rw [hh,Nat.mul_div_cancel _ Nat.card_pos]
  rw [eq] at hd
  have hdiv : r ∣ p^e-1 := by
    have t : p^e%r=1 := hmod.elim (fun h => by rw [Nat.pow_mod,h,one_pow,Nat.mod_eq_of_lt hr.one_lt])
      (fun h => by rw [← cv,h.1]; exact h.2)
    exact ⟨p^e/r,by have t' := Nat.mod_add_div (p^e) r;omega⟩
  exact Nat.not_coprime_of_dvd_of_dvd hr.one_lt hd hdiv (cop_ok hc)

theorem least_ord {s n : ℕ} (hs : 0<s) (hn : 262144<n) (ho : Odd n) (hd : s ∣ n) :
    262144 < topMin s ∧ topMin s ≤ n := by
  unfold topMin
  obtain ⟨a,rfl⟩ := hd
  have ha := Nat.odd_iff.mp (ho.of_dvd_nat (dvd_mul_left a s))
  have t := (Nat.div_lt_iff_lt_mul hs).mpr (show 262144<a*s by rw [mul_comm];exact hn)
  exact ⟨(Nat.div_lt_iff_lt_mul hs).mp (by omega),by rw [mul_comm s]; exact Nat.mul_le_mul_right _ (by omega)⟩

theorem simple_reject {G : Type*} [Group G] [Finite G] [IsSimpleGroup G] (hs : ¬ Group.IsSolvable G)
    {n : ℕ} (ho : Odd n) (hl : 262144<n) (hu : n ≤ 442368) (hd : Nat.card G ∣ n)
    (hcp : (n-262144)*Nat.card G ≤ k G*n) {code : ℕ} (chk : rejectSimple (Nat.card G) code = true) :
    Nat.card G = 7371 := by
  let s := Nat.card G
  have os := ho.of_dvd_nat hd
  have ps := os.pos
  let p := code/16
  let e := code%16
  let t := if 5040 < s then max 9 p else max 3 p
  let a := s/p^e
  obtain ⟨he,hmin⟩ := least_ord ps hl ho hd
  have hm : (topMin s - 262144) * s ≤ k G * topMin s := by
    have ht := Nat.mul_le_mul_right (s-k G) hmin
    have hk : k G ≤ s := k_le G
    have h1 := Nat.sub_add_cancel hk
    change 262144 < topMin s at he
    unfold s at *
    nlinarith only [hcp,ht,congrArg (· * topMin (Nat.card G)) h1,congrArg (· * n) h1,
      congrArg (· * Nat.card G) (Nat.sub_add_cancel hl.le),congrArg (· * Nat.card G) (Nat.sub_add_cancel he.le)]
  change Nat.card G = 7371
  unfold rejectSimple at chk
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,bne_iff_ne] at chk
  rcases chk with h|⟨⟨⟨⟨hpr,hei⟩,hord⟩,hne⟩,hcase⟩
  · exact h
  have hp : p.Prime := fastPrime_ok hpr
  have hpm : p ∣ s := by exact (dvd_pow_self _ (show e ≠ 0 from Nat.ne_of_gt hei)).trans (by unfold s; rw [hord]; exact dvd_mul_right _ _)
  have hb : t * k G + 1 ≤ s + t := by
    apply simple_cp hs
    intro i hdv hi hdf
    have hq := hp.dvd_factorial.mp (hpm.trans hdf)
    have oi := Nat.odd_iff.mp (os.of_dvd_nat hdv)
    unfold t
    split
    · rename_i gt
      apply max_le _ hq
      by_contra! hi9
      have h7 := Nat.factorial_le (show i≤7 by omega)
      have := Nat.le_of_dvd (Nat.factorial_pos i) hdf
      exact gt.not_ge (this.trans h7)
    exact max_le (by omega) hq
  exfalso
  rcases hcase with (hi|gt)|hc
  · exact hi.not_ge (hmin.trans hu)
  · change (s+t)*topMin s < s*t*(topMin s-262144) at gt
    nlinarith only [gt,Nat.mul_le_mul_left t hm,Nat.mul_le_mul_right (topMin s) hb]
  · exact rejectSyl_ok hs os hp hei (mt Nat.mod_eq_zero_of_dvd hne) hord hc
def Covers (f : ℕ → ℕ → Bool) (lo hi : ℕ) :=
  ∀ i, lo ≤ i → i < hi → ∃ c, f i c = true

theorem cover_block {f : ℕ → ℕ → Bool} {s len radix data : ℕ} (h : block f s len radix data = true) :
    Covers f s (s+len) := fun _ ha hb => block_ok h ha hb

theorem cover_join {f : ℕ → ℕ → Bool} {s m e : ℕ} (a : Covers f s m) (b : Covers f m e) : Covers f s e :=
  fun i hi he => if h : i < m then a i hi h else b i (Nat.le_of_not_gt h) he

def sCase (p j : ℕ) := rejectSimple (p^3*(2*j+1))
end Kourovka2052
