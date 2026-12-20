module

public import Kourovka2052.Two
public import Kourovka2052.Cube
public import Kourovka2052.Image

@[expose] public section

/-! Proof-producing dynamic program. A row is an upper approximation, never
an assertion that a simultaneous profile occurs. -/
namespace Kourovka2052
open Subgroup
abbrev Row := ℕ × List ℕ
abbrev DB := List Row

def Good (n : ℕ) (L : List ℕ) := ∀ (G : Type) [Group G] [Finite G] [Group.IsSolvable G],
  Odd (Nat.card G) → Nat.card G=n → k G ∈ L

def Valid (rows : DB) := ∀ t ∈ rows, Good t.1 t.2

theorem nilOk : Valid [] := by intro a h; simp at h

theorem consOk {n : ℕ} {L : List ℕ} {r : DB} (h : Good n L) (v : Valid r) : Valid ((n,L)::r) := by
  intro t ht
  rcases List.mem_cons.mp ht with e|e
  · subst t; exact h
  · exact v _ e

def basic (n l : ℕ) : Bool :=
  let s := n.minFac
  l == n || (0 < l && l%16 == n%16 && s^3*l+n ≤ (s^2+s)*n)

def crudeList (n : ℕ) : List ℕ :=
  let s := n.minFac
  let u := (s^2+s-1)*n/s^3
  n :: ((List.range (u/16+1)).map (fun i => n%16+16*i)).filter (basic n)

def get : DB → ℕ → List ℕ
  | [],n => crudeList n
  | (m,L)::r,n => if n == m then L else get r n

variable {G : Type} [Group G] [Finite G] [Group.IsSolvable G]

theorem basic_ok (ho : Odd (Nat.card G)) : basic (Nat.card G) (k G) = true := by
  simp only [basic,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq]
  by_cases h : k G=Nat.card G
  · exact Or.inl h
  have hn : Nat.card G ≠ 1 := by have := k_pos G;have := k_le G;omega
  exact Or.inr ⟨⟨k_pos _,(burnside ho).symm⟩,cp_bound (fun _ d lt => Nat.minFac_le_of_dvd lt d)
    (Nat.minFac_prime hn).one_lt.le (mt (k_eq_iff G).mpr h)⟩

theorem crudeList_ok (n : ℕ) : Good n (crudeList n) := by
  intro G _ _ _ ho e
  subst n
  have t := basic_ok ho
  unfold crudeList
  apply List.mem_cons.mpr
  by_cases h : k G=Nat.card G
  · exact Or.inl h
  refine Or.inr (List.mem_filter.mpr ⟨?_,t⟩)
  simp only [basic,h,beq_iff_eq,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,false_or] at t
  let s := (Nat.card G).minFac
  have hn : Nat.card G ≠ 1 := by have := k_pos G;have := k_le G;omega
  have hl : 0 < s := (Nat.minFac_prime hn).pos
  have h2 := t.2
  have b : k G ≤ (s^2+s-1)*Nat.card G/s^3 := by
    apply (Nat.le_div_iff_mul_le (pow_pos hl 3)).mpr
    change s^3*k G + _ ≤ (s^2+s)*_ at h2
    have h1 : 1 ≤ s^2+s := by omega
    nlinarith only [h2,congrArg (· * Nat.card G) (Nat.sub_add_cancel h1)]
  have e' := t.1.2
  exact List.mem_map.mpr ⟨k G/16,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right b)),by omega⟩

theorem primeRow {p e : ℕ} (hp : fastPrime p=true) (he : 1 ≤ e ∧ e ≤ 3) :
    Good (p^e) (if e == 3 then [p^3,p^2+p-1] else [p^e]) := by
  intro G _ _ _ _ h
  have hpr := fastPrime_ok hp
  split
  · rename_i t;replace t := beq_iff_eq.mp t;subst e
    by_cases ha : IsMulCommutative G
    · exact List.mem_cons.mpr (.inl (((k_eq_iff _).mpr ha).trans h))
    · have eq := prime_cube hpr h ha;simp;omega
  · rename_i ne
    have h2 : e=1 ∨ e=2 := by simp at ne;omega
    have ha := small_ab hpr (G:=G) (by rcases h2 with t|t <;> rw [h,t] <;> simp)
    exact List.mem_singleton.mpr (((k_eq_iff _).mpr ha).trans h)

theorem getGood {r : DB} (v : Valid r) (n : ℕ) : Good n (get r n) := by
  induction r with
  | nil => exact crudeList_ok _
  | cons t ts ih =>
    obtain ⟨m,L⟩ := t
    rw [get]
    split
    · rename_i h; rw [beq_iff_eq.mp h]; exact v (m,L) (by simp)
    · exact ih (fun a ha => v _ (List.mem_cons_of_mem _ ha))

theorem data_ok {r : DB} (v : Valid r) (ho : Odd (Nat.card G)) : k G ∈ get r (Nat.card G) :=
  getGood v _ _ ho rfl

def pairTest (d l u : ℕ) : Bool := if d == 1 then u == l else
  l ≤ d*u && u ≤ d*l && d ≤ l && (!fastPrime d || (d*l + 1 ≥ u+d^2 && (d*l-u)%(d^2-1) == 0))

omit [Group.IsSolvable G] in
theorem pairTest_ok (K : Subgroup G) [K.Normal] [IsMulCommutative (G ⧸ K)] :
    pairTest K.index (k G) (k K) = true := by
  unfold pairTest
  split
  · rename_i h;rw [index_eq_one.mp (beq_iff_eq.mp h),k_congr (topEquiv (G:=G))]; exact beq_self_eq_true _
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq]
  have hi : K.index ≤ k G := by
    rw [index_eq_card,← (k_eq_iff _).mpr (inferInstance : IsMulCommutative (G ⧸ K))]
    exact Nat.card_le_card_of_surjective (ConjClasses.map (QuotientGroup.mk' K))
      (ConjClasses.map_surjective (QuotientGroup.mk'_surjective K))
  refine ⟨⟨⟨k_sub K,by rw [mul_comm];exact k_lower K⟩,hi⟩,?_⟩
  by_cases hp : fastPrime K.index = true
  · right
    have pr := fastPrime_ok hp
    have eq := prime_formula K pr rfl
    have h1 := (f_bounds K pr.one_lt).1
    have h2 := Nat.one_le_pow 2 K.index pr.pos
    have w : K.index*k G = k K+(K.index^2-1)*f K := by
      nlinarith only [eq,congrArg (· * f K) (Nat.sub_add_cancel h2)]
    exact ⟨by nlinarith only [w,h1,h2, Nat.sub_add_cancel h2, Nat.mul_le_mul_left (K.index^2-1) h1],
      Nat.mod_eq_zero_of_dvd ⟨f K,by omega⟩⟩
  exact Or.inl (Bool.eq_false_iff.mpr hp)

omit [Group.IsSolvable G] in
theorem size_index (K : Subgroup G) : Nat.card G/K.index = Nat.card K := by
  rw [← K.card_mul_index];exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero index_ne_zero_of_finite)

/-- Test a predicate for all options for k(H) and k(K), H/K abelian. -/
def pairsAll (r : DB) (h d : ℕ) (P : ℕ → ℕ → Bool) : Bool :=
  (get r h).all fun l => if d == 1 then P l l else
    (get r (h/d)).all fun u => !pairTest d l u || P l u

theorem pairsAll_ok {r : DB} (v : Valid r) (ho : Odd (Nat.card G))
    (K : Subgroup G) [K.Normal] [IsMulCommutative (G ⧸ K)] {P : ℕ → ℕ → Bool}
    (h : pairsAll r (Nat.card G) K.index P = true) : P (k G) (k K) = true := by
  have w := List.all_eq_true.mp h _ (data_ok v ho)
  split at w
  · rename_i t; rw [index_eq_one.mp (beq_iff_eq.mp t),k_congr (topEquiv (G:=G))];exact w
  rw [size_index] at w
  have e := List.all_eq_true.mp w _ (data_ok v (ho.of_dvd_nat K.card_subgroup_dvd_card))
  simpa [pairTest_ok K] using e

/-- Enumerate divisors of both inputs, with 1 optional. -/
def divs (a b : ℕ) (proper : Bool) : List ℕ :=
  let g := gcdB 32 a b
  ((List.range (if g==0 then a else g)).map (·+1)).filter (fun i => (!proper || i>1) && a%i==0 && b%i==0)

theorem divs_ok {a b d : ℕ} (ha : 0<a) (hd : 0<d) (da : d ∣ a) (db : d ∣ b)
    {proper : Bool} (ht : proper=true → 1<d) : d ∈ divs a b proper := by
  unfold divs
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨d-1,List.mem_range.mpr ?_,by omega⟩,?_⟩
  · split
    · have := Nat.le_of_dvd ha da;omega
    · rename_i t; rw [gcdB_ok (mt beq_iff_eq.mpr t)]
      have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b ha) (Nat.dvd_gcd da db);omega
  · cases proper <;> simp [Nat.mod_eq_zero_of_dvd da,Nat.mod_eq_zero_of_dvd db,ht]
end Kourovka2052
