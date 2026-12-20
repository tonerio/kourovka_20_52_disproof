module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.CommutingProbability
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/- Adapted for Lean 4.36 with explicit kernel evaluation under Apache-2.0. -/

/-!
# Class numbers of abelian-by-cyclic groups

Write `k(G) = Nat.card (ConjClasses G)` for the number of conjugacy classes of a finite group `G`.

* `card_conjClasses_prod`: `k(G × H) = k(G) k(H)`.
* `ClassNumber.CycAct`: an action of `ZMod q` on an additive commutative group `A`. It defines the
  semidirect product `ClassNumber.CycAct.SemiProd`. If the elements of a group `G` have
  coordinates in `A × ZMod q` in which commuting is the fibre equation of the action, then the
  commuting pairs of `G` are counted fibre by fibre. This gives
  * `ClassNumber.CycAct.card_conjClasses_three`: `3 k(G) + f = |A| + 9 f` for `q = 3`, where `f`
    is the number of fixed points of the action;
  * `ClassNumber.CycAct.card_conjClasses_free`: `q k(G) + 1 = |A| + q ^ 2` for a fixed-point-free
    action.
* `ClassNumber.exists_card_conjClasses_three`: the index-three formula for every finite group with
  an abelian normal subgroup of index `3`, split or not.
* `ClassNumber.card_ne_card_conjClasses_add_of_index_eq_three`: such a group of odd order never has
  `|G| - k(G) = 2 ^ 14`.
* `ClassNumber.OddDefect d`: some finite non-abelian group of odd order has `|G| = k(G) + d`.
  `ClassNumber.oddDefect_two_pow_mul` proves `OddDefect (16 * (2 ^ j * u))` for odd `u` when `j` is
  odd or `j ≤ 13`, so `ClassNumber.oddDefect_sixteen_mul_of_lt` covers every `0 < m < 2 ^ 14`, and
  `ClassNumber.forall_oddDefect_iff` reduces `∀ m > 0, OddDefect (16 * m)` to the even exponents
  `j ≥ 14` of `m = 2 ^ j`.

These formalize known results: the reduction to `m = 2 ^ j` and a group for every `j ≤ 8` are in
S. M. Buckley and D. MacHale, *Conjugate deficiency in finite groups*, Irish Math. Soc. Bull. 71
(2013), 13–19; a group for every `j ≤ 13` and the class number formula for an abelian normal
subgroup of prime index are in A. Ferudun, unrefereed manuscript, 2026, doi:10.5281/zenodo.23685552
(Table 1 and Lemma 2.7); the groups used here for every odd `j` are in M. Martín Salvador,
PALOMAR-2026-11-27-000085, 2026.
-/

open Function

section Products

variable (G H : Type*) [Group G] [Group H] [Finite G] [Finite H]

/-- The number of conjugacy classes is multiplicative: `k(G × H) = k(G) k(H)`. -/
theorem card_conjClasses_prod :
    Nat.card (ConjClasses (G × H)) = Nat.card (ConjClasses G) * Nat.card (ConjClasses H) := by
  have h := commProb_prod G H
  rw [commProb_def', commProb_def', commProb_def', Nat.card_prod] at h
  have hG : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hH : (Nat.card H : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [div_mul_div_comm, Nat.cast_mul, div_eq_div_iff (mul_ne_zero hG hH) (mul_ne_zero hG hH)] at h
  exact_mod_cast mul_right_cancel₀ (mul_ne_zero hG hH) h

end Products

section Commutative

variable (G : Type*) [Group G] [Finite G]

/-- A finite commutative group has as many conjugacy classes as elements. -/
theorem card_conjClasses_eq_card_of_isMulCommutative [IsMulCommutative G] :
    Nat.card (ConjClasses G) = Nat.card G := by
  have hG : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h := commProb_def' G
  rw [commProb_eq_one_iff.2 ‹_›, eq_div_iff hG, one_mul] at h
  exact_mod_cast h.symm

/-- A finite group with as many conjugacy classes as elements is commutative. -/
theorem isMulCommutative_of_card_conjClasses_eq (h : Nat.card (ConjClasses G) = Nat.card G) :
    IsMulCommutative G := by
  have hG : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  exact commProb_eq_one_iff.1 (by rw [commProb_def', h]; exact div_self hG)

end Commutative

namespace ClassNumber

/-! ### Realizable pairs and odd defects -/

/-- `Realizable o k`: some finite group has order `o` and exactly `k` conjugacy classes. -/
def Realizable (o k : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G), Finite G ∧ Nat.card G = o ∧ Nat.card (ConjClasses G) = k

theorem Realizable.mul {o k o' k' : ℕ} (h : Realizable o k) (h' : Realizable o' k') :
    Realizable (o * o') (k * k') := by
  obtain ⟨G, _, _, rfl, rfl⟩ := h
  obtain ⟨H, _, _, rfl, rfl⟩ := h'
  exact ⟨G × H, inferInstance, inferInstance, Nat.card_prod G H, card_conjClasses_prod G H⟩

/-- The cyclic group of order `u` has `u` conjugacy classes. -/
theorem realizable_self (u : ℕ) [NeZero u] : Realizable u u := by
  refine ⟨Multiplicative (ZMod u), inferInstance, inferInstance, ?_, ?_⟩
  · rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  · rw [card_conjClasses_eq_card_of_isMulCommutative, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]

/-- `OddDefect d`: some finite non-abelian group `G` of odd order satisfies `|G| = k(G) + d`. -/
def OddDefect (d : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
    Odd (Nat.card G) ∧ Nat.card G = Nat.card (ConjClasses G) + d

theorem Realizable.oddDefect {o k d : ℕ} (h : Realizable o k) (ho : Odd o) (hd : 0 < d)
    (e : o = k + d) : OddDefect d := by
  obtain ⟨G, _, _, rfl, rfl⟩ := h
  refine ⟨G, inferInstance, inferInstance, ?_, ho, e⟩
  by_contra hc
  have : IsMulCommutative G := ⟨⟨fun a b => by_contra fun hab => hc ⟨a, b, hab⟩⟩⟩
  have := card_conjClasses_eq_card_of_isMulCommutative G
  omega

theorem OddDefect.realizable {d : ℕ} (h : OddDefect d) :
    ∃ o k, Realizable o k ∧ Odd o ∧ o = k + d := by
  obtain ⟨G, _, _, -, hodd, e⟩ := h
  exact ⟨_, _, ⟨G, inferInstance, inferInstance, rfl, rfl⟩, hodd, e⟩

/-- Multiplying by a cyclic group of odd order `u` multiplies the defect by `u`. -/
theorem OddDefect.mul_odd {d u : ℕ} (h : OddDefect d) (hd : 0 < d) (hu : Odd u) :
    OddDefect (d * u) := by
  obtain ⟨o, k, hs, hodd, e⟩ := h.realizable
  have : NeZero u := ⟨by rintro rfl; simp at hu⟩
  refine (hs.mul (realizable_self u)).oddDefect (hodd.mul hu) (Nat.mul_pos hd hu.pos) ?_
  rw [e]
  ring

/-! ### Actions of `ZMod q` and commuting pairs -/

/-- An action of `ZMod q` on an additive commutative group `A` by additive maps. -/
structure CycAct (A : Type*) [AddCommGroup A] (q : ℕ) where
  /-- The additive map by which `i : ZMod q` acts. -/
  act : ZMod q → A →+ A
  act_zero : ∀ x, act 0 x = x
  act_add : ∀ i j x, act (i + j) x = act i (act j x)

namespace CycAct

variable {A : Type*} [AddCommGroup A] {q : ℕ} (s : CycAct A q)

/-- The pairs `(a, b)` with `a - s.act j a = b - s.act i b`, for `ij = (i, j)`. The elements with
coordinates `(a, i)` and `(b, j)` commute exactly when `(a, b)` lies in this fibre. -/
abbrev Fibre (ij : ZMod q × ZMod q) : Type _ :=
  {ab : A × A // ab.1 - s.act ij.2 ab.1 = ab.2 - s.act ij.1 ab.2}

/-- The fixed points of `s.act 1`. -/
abbrev Fix : Type _ := {x : A // s.act 1 x = x}

/-- The commuting pairs of a group with coordinates `A × ZMod q` are the fibres of `s`. -/
def commuteEquiv {G : Type*} [Group G] (e : A × ZMod q ≃ G)
    (he : ∀ a i b j, Commute (e (a, i)) (e (b, j)) ↔ a - s.act j a = b - s.act i b) :
    {p : G × G // Commute p.1 p.2} ≃ Σ ij : ZMod q × ZMod q, s.Fibre ij :=
  ((Equiv.prodCongr e e).symm.subtypeEquiv
      (q := fun x : (A × ZMod q) × (A × ZMod q) => Commute (e x.1) (e x.2))
      fun p => by simp).trans <|
    (Equiv.subtypeEquivRight fun x => he x.1.1 x.1.2 x.2.1 x.2.2).trans
      { toFun := fun x => ⟨(x.1.1.2, x.1.2.2), ⟨(x.1.1.1, x.1.2.1), x.2⟩⟩
        invFun := fun t => ⟨((t.2.1.1, t.1.1), (t.2.1.2, t.1.2)), t.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

theorem card_fibre_zero [Finite A] : Nat.card (s.Fibre (0, 0)) = Nat.card A * Nat.card A := by
  rw [← Nat.card_prod]
  refine Nat.card_congr (Equiv.subtypeUnivEquiv fun ab => ?_)
  show ab.1 - s.act 0 ab.1 = ab.2 - s.act 0 ab.2
  rw [s.act_zero, s.act_zero, sub_self, sub_self]

/-- Fibrewise count: if every fibre over a nonzero pair of exponents has `|A| f` elements, then
`q k(G) + f = |A| + q ^ 2 f`. -/
theorem card_conjClasses_mul_add [Finite A] [NeZero q] {G : Type*} [Group G]
    (e : A × ZMod q ≃ G)
    (he : ∀ a i b j, Commute (e (a, i)) (e (b, j)) ↔ a - s.act j a = b - s.act i b) (f : ℕ)
    (hfib : ∀ ij : ZMod q × ZMod q, ij ≠ (0, 0) → Nat.card (s.Fibre ij) = Nat.card A * f) :
    Nat.card (ConjClasses G) * q + f = Nat.card A + q ^ 2 * f := by
  have hG : Nat.card G = Nat.card A * q := by
    rw [← Nat.card_congr e, Nat.card_prod, Nat.card_zmod]
  have hcount := card_comm_eq_card_conjClasses_mul_card G
  rw [Nat.card_congr (s.commuteEquiv e he), Nat.card_sigma, hG,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ ((0 : ZMod q), (0 : ZMod q))), s.card_fibre_zero,
    Finset.sum_congr rfl (fun ij hij => hfib ij (Finset.ne_of_mem_erase hij)),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_prod, ZMod.card, smul_eq_mul] at hcount
  have hN : 0 < Nat.card A := Nat.card_pos
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Q, hQ⟩ : ∃ Q, q * q = Q + 1 := ⟨q * q - 1, by have := Nat.mul_pos hq hq; omega⟩
  rw [hQ, Nat.add_sub_cancel] at hcount
  have e1 : Nat.card A * (Nat.card A + Q * f) =
      Nat.card A * (Nat.card (ConjClasses G) * q) :=
    calc Nat.card A * (Nat.card A + Q * f)
        = Nat.card A * Nat.card A + Q * (Nat.card A * f) := by ring
      _ = Nat.card (ConjClasses G) * (Nat.card A * q) := hcount
      _ = Nat.card A * (Nat.card (ConjClasses G) * q) := by ring
  have e2 := Nat.eq_of_mul_eq_mul_left hN e1
  rw [pow_two, hQ, add_mul, one_mul, ← add_assoc, e2]

/-- If `1 - s.act t` is bijective for every `t ≠ 0`, each fibre over a nonzero pair of exponents
has `|A|` elements. -/
theorem card_fibre_of_free [Finite A]
    (hfree : ∀ t : ZMod q, t ≠ 0 → Bijective fun x : A => x - s.act t x)
    (ij : ZMod q × ZMod q) (hij : ij ≠ (0, 0)) : Nat.card (s.Fibre ij) = Nat.card A * 1 := by
  obtain ⟨i, j⟩ := ij
  rw [mul_one]
  by_cases hj : j = 0
  · subst hj
    have hi : i ≠ 0 := fun h => hij (by rw [h])
    refine Nat.card_congr ⟨fun ab => ab.1.1, fun a => ⟨(a, 0), ?_⟩, ?_, fun a => rfl⟩
    · show a - s.act 0 a = 0 - s.act i 0
      rw [s.act_zero, map_zero, sub_self, sub_self]
    · rintro ⟨⟨a, b⟩, h⟩
      have h' : a - s.act 0 a = b - s.act i b := h
      rw [s.act_zero, sub_self] at h'
      have hb : b = 0 := by
        apply (hfree i hi).1
        show b - s.act i b = 0 - s.act i 0
        rw [← h', map_zero, sub_self]
      subst hb
      rfl
  · let e := Equiv.ofBijective _ (hfree j hj)
    refine Nat.card_congr
      ⟨fun ab => ab.1.2, fun b => ⟨(e.symm (b - s.act i b), b), e.apply_symm_apply _⟩, ?_,
        fun b => rfl⟩
    rintro ⟨⟨a, b⟩, h⟩
    have h' : e a = b - s.act i b := h
    have ha : e.symm (b - s.act i b) = a := by rw [Equiv.symm_apply_eq]; exact h'.symm
    exact Subtype.ext (Prod.ext ha rfl)

/-- Fixed-point-free actions: `q k(G) + 1 = |A| + q ^ 2`. -/
theorem card_conjClasses_free [Finite A] [NeZero q]
    (hfree : ∀ t : ZMod q, t ≠ 0 → Bijective fun x : A => x - s.act t x)
    {G : Type*} [Group G] (e : A × ZMod q ≃ G)
    (he : ∀ a i b j, Commute (e (a, i)) (e (b, j)) ↔ a - s.act j a = b - s.act i b) :
    Nat.card (ConjClasses G) * q + 1 = Nat.card A + q ^ 2 := by
  simpa using s.card_conjClasses_mul_add e he 1 (s.card_fibre_of_free hfree)

/-! ### Index three -/

section Three

variable (s : CycAct A 3)

theorem act_two (x : A) : s.act 2 x = s.act 1 (s.act 1 x) := by
  rw [← s.act_add]
  rfl

theorem act_cube (x : A) : s.act 1 (s.act 1 (s.act 1 x)) = x := by
  rw [← s.act_add, ← s.act_add]
  exact s.act_zero x

theorem act_one_act_one_eq_iff (x : A) : s.act 1 (s.act 1 x) = x ↔ s.act 1 x = x := by
  constructor
  · intro h
    have h2 := congrArg (s.act 1) h
    rw [act_cube] at h2
    exact h2.symm
  · intro h
    rw [h, h]

omit s in
theorem eq_iff_eq_of_sub_eq {x y x' y' : A} (h : x - y = x' - y') : x = y ↔ x' = y' := by
  rw [← sub_eq_zero, h, sub_eq_zero]

/-- The number of pairs `(a, b)` such that `a - L b` is fixed. -/
theorem card_fix_sub_left (L : A → A) :
    Nat.card {ab : A × A // s.act 1 (ab.1 - L ab.2) = ab.1 - L ab.2} =
      Nat.card A * Nat.card s.Fix := by
  rw [← Nat.card_prod]
  refine Nat.card_congr
    ⟨fun p => (p.1.2, ⟨p.1.1 - L p.1.2, p.2⟩), fun p => ⟨(L p.1 + p.2.1, p.1), ?_⟩, ?_, ?_⟩
  · show s.act 1 (L p.1 + p.2.1 - L p.1) = L p.1 + p.2.1 - L p.1
    rw [add_sub_cancel_left]
    exact p.2.2
  · rintro ⟨⟨a, b⟩, h⟩
    exact Subtype.ext (Prod.ext (add_sub_cancel _ _) rfl)
  · rintro ⟨b, z, hz⟩
    exact Prod.ext rfl (Subtype.ext (add_sub_cancel_left _ _))

/-- The number of pairs `(a, b)` such that `b - L a` is fixed. -/
theorem card_fix_sub_right (L : A → A) :
    Nat.card {ab : A × A // s.act 1 (ab.2 - L ab.1) = ab.2 - L ab.1} =
      Nat.card A * Nat.card s.Fix :=
  (Nat.card_congr (Equiv.subtypeEquiv (Equiv.prodComm A A) fun _ => Iff.rfl)).trans
    (s.card_fix_sub_left L)

/-- For `q = 3`, every fibre over a nonzero pair of exponents has `|A| f` elements, where `f` is
the number of fixed points. No hypothesis on the action is needed. -/
theorem card_fibre_three [Finite A] (ij : ZMod 3 × ZMod 3) (hij : ij ≠ (0, 0)) :
    Nat.card (s.Fibre ij) = Nat.card A * Nat.card s.Fix := by
  obtain ⟨i, j⟩ := ij
  have hc : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide +kernel
  rcases hc i with rfl | rfl | rfl <;> rcases hc j with rfl | rfl | rfl
  · exact absurd rfl hij
  · refine (Nat.card_congr (Equiv.subtypeEquivRight fun (ab : A × A) => ?_)).trans
      (s.card_fix_sub_left fun _ => 0)
    show ab.1 - s.act 1 ab.1 = ab.2 - s.act 0 ab.2 ↔ _
    rw [s.act_zero, sub_self, sub_zero]
    exact (eq_iff_eq_of_sub_eq (by abel)).trans eq_comm
  · refine (Nat.card_congr (Equiv.subtypeEquivRight fun (ab : A × A) => ?_)).trans
      (s.card_fix_sub_left fun _ => 0)
    show ab.1 - s.act 2 ab.1 = ab.2 - s.act 0 ab.2 ↔ _
    rw [s.act_zero, sub_self, sub_zero, act_two, ← act_one_act_one_eq_iff]
    exact (eq_iff_eq_of_sub_eq (by abel)).trans eq_comm
  · refine (Nat.card_congr (Equiv.subtypeEquivRight fun (ab : A × A) => ?_)).trans
      (s.card_fix_sub_right fun _ => 0)
    show ab.1 - s.act 0 ab.1 = ab.2 - s.act 1 ab.2 ↔ _
    rw [s.act_zero, sub_self, sub_zero]
    exact eq_iff_eq_of_sub_eq (by abel)
  · refine (Nat.card_congr (Equiv.subtypeEquivRight fun (ab : A × A) => ?_)).trans
      (s.card_fix_sub_left fun b => b)
    show ab.1 - s.act 1 ab.1 = ab.2 - s.act 1 ab.2 ↔ _
    rw [map_sub]
    exact (eq_iff_eq_of_sub_eq (by abel)).trans eq_comm
  · refine (Nat.card_congr (Equiv.subtypeEquivRight fun (ab : A × A) => ?_)).trans
      (s.card_fix_sub_right fun a => a + s.act 1 a)
    show ab.1 - s.act 2 ab.1 = ab.2 - s.act 1 ab.2 ↔ _
    rw [act_two, map_sub, map_add]
    exact eq_iff_eq_of_sub_eq (by abel)
  · refine (Nat.card_congr (Equiv.subtypeEquivRight fun (ab : A × A) => ?_)).trans
      (s.card_fix_sub_right fun _ => 0)
    show ab.1 - s.act 0 ab.1 = ab.2 - s.act 2 ab.2 ↔ _
    rw [s.act_zero, sub_self, sub_zero, act_two, ← act_one_act_one_eq_iff]
    exact eq_iff_eq_of_sub_eq (by abel)
  · refine (Nat.card_congr (Equiv.subtypeEquivRight fun (ab : A × A) => ?_)).trans
      (s.card_fix_sub_left fun b => b + s.act 1 b)
    show ab.1 - s.act 1 ab.1 = ab.2 - s.act 2 ab.2 ↔ _
    rw [act_two, map_sub, map_add]
    exact (eq_iff_eq_of_sub_eq (by abel)).trans eq_comm
  · refine (Nat.card_congr (Equiv.subtypeEquivRight fun (ab : A × A) => ?_)).trans
      (s.card_fix_sub_left fun b => b)
    show ab.1 - s.act 2 ab.1 = ab.2 - s.act 2 ab.2 ↔ _
    rw [← act_one_act_one_eq_iff, act_two, act_two, map_sub, map_sub]
    exact (eq_iff_eq_of_sub_eq (by abel)).trans eq_comm

/-- **Index-three formula**: `3 k(G) + f = |A| + 9 f`, i.e. `|G| - k(G) = 8 (|A| - f) / 3`. -/
theorem card_conjClasses_three [Finite A] {G : Type*} [Group G] (e : A × ZMod 3 ≃ G)
    (he : ∀ a i b j, Commute (e (a, i)) (e (b, j)) ↔ a - s.act j a = b - s.act i b) :
    Nat.card (ConjClasses G) * 3 + Nat.card s.Fix = Nat.card A + 9 * Nat.card s.Fix := by
  have hk := s.card_conjClasses_mul_add e he (Nat.card s.Fix) s.card_fibre_three
  norm_num at hk
  exact hk

/-- The fixed points as a subgroup. -/
def fixSub : AddSubgroup A := (s.act 1 - AddMonoidHom.id A).ker

theorem mem_fixSub (x : A) : x ∈ s.fixSub ↔ s.act 1 x = x := by
  rw [fixSub, AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, sub_eq_zero]

theorem card_fix_eq : Nat.card s.Fix = Nat.card s.fixSub :=
  Nat.card_congr (Equiv.subtypeEquivRight fun x => (s.mem_fixSub x).symm)

theorem card_fix_dvd [Finite A] : Nat.card s.Fix ∣ Nat.card A := by
  rw [card_fix_eq]
  exact AddSubgroup.card_addSubgroup_dvd_card _

/-- If a prime `p` divides `|A|` exactly once and `ZMod p` has no primitive cube root of unity,
then `p` divides the number of fixed points. -/
theorem prime_dvd_card_fix [Finite A] (p : ℕ) [Fact p.Prime] (hp : p ∣ Nat.card A)
    (hp2 : ¬ p ^ 2 ∣ Nat.card A) (hcube : ∀ c : ZMod p, c ^ 3 = 1 → c = 1) :
    p ∣ Nat.card s.Fix := by
  have hpp : p.Prime := Fact.out
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hp
  have hinj : Injective (s.act 1) := by
    intro a b hab
    rw [← act_cube s a, ← act_cube s b, hab]
  have hx' : addOrderOf (s.act 1 x) = p := by rw [addOrderOf_injective _ hinj, hx]
  have hmem : s.act 1 x ∈ AddSubgroup.zmultiples x := by
    by_contra hnot
    apply hp2
    have hinter : ∀ w : A, w ∈ AddSubgroup.zmultiples x →
        w ∈ AddSubgroup.zmultiples (s.act 1 x) → w = 0 := by
      intro w hw hw'
      by_contra hw0
      have hord : addOrderOf w = p := by
        have hd : addOrderOf w ∣ p := by
          have := AddSubgroup.card_dvd_of_le (AddSubgroup.zmultiples_le_of_mem hw)
          rwa [Nat.card_zmultiples, Nat.card_zmultiples, hx] at this
        rcases (Nat.dvd_prime hpp).1 hd with h1 | h1
        · exact absurd (AddMonoid.addOrderOf_eq_one_iff.1 h1) hw0
        · exact h1
      have e1 : AddSubgroup.zmultiples w = AddSubgroup.zmultiples x :=
        AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le_of_mem hw)
          (by rw [Nat.card_zmultiples, Nat.card_zmultiples, hx, hord])
      have e2 : AddSubgroup.zmultiples w = AddSubgroup.zmultiples (s.act 1 x) :=
        AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le_of_mem hw')
          (by rw [Nat.card_zmultiples, Nat.card_zmultiples, hx', hord])
      exact hnot (by rw [← e1, e2]; exact AddSubgroup.mem_zmultiples _)
    let φ : AddSubgroup.zmultiples x × AddSubgroup.zmultiples (s.act 1 x) →+ A :=
      (AddSubgroup.subtype _).coprod (AddSubgroup.subtype _)
    have hφ : Injective φ := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨u, v⟩ huv
      have huv' : (u : A) + (v : A) = 0 := huv
      have hu0 : (u : A) = 0 := by
        apply hinter _ u.2
        have : (u : A) = -(v : A) := eq_neg_of_add_eq_zero_left huv'
        rw [this]
        exact neg_mem v.2
      have hv0 : (v : A) = 0 := by rw [hu0, zero_add] at huv'; exact huv'
      exact Prod.ext (Subtype.ext hu0) (Subtype.ext hv0)
    have hd := AddSubgroup.card_dvd_of_injective φ hφ
    rwa [Nat.card_prod, Nat.card_zmultiples, Nat.card_zmultiples, hx, hx', ← pow_two] at hd
  obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.1 hmem
  have h3 : (c * c * c - 1) • x = 0 := by
    have hcube3 := act_cube s x
    rw [← hc, map_zsmul, ← hc, map_zsmul, map_zsmul, ← hc] at hcube3
    rw [sub_smul, one_smul, mul_smul, mul_smul, hcube3, sub_self]
  have hdvd : (p : ℤ) ∣ c * c * c - 1 := by
    rw [← hx]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.2 h3
  have hz : ((c * c * c - 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd
  have hc1 : (c : ZMod p) = 1 := by
    apply hcube
    push_cast at hz
    linear_combination hz
  have hdvd1 : (p : ℤ) ∣ c - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hc1, sub_self]
  have hfix : s.act 1 x = x := by
    have h0 : (c - 1) • x = 0 := by
      rw [← hx] at hdvd1
      exact addOrderOf_dvd_iff_zsmul_eq_zero.1 hdvd1
    rw [sub_smul, one_smul, sub_eq_zero] at h0
    rw [← hc, h0]
  have hle : AddSubgroup.zmultiples x ≤ s.fixSub :=
    AddSubgroup.zmultiples_le_of_mem ((s.mem_fixSub x).2 hfix)
  have hd := AddSubgroup.card_dvd_of_le hle
  rwa [Nat.card_zmultiples, hx, ← card_fix_eq] at hd

omit s in
theorem cube_root_eq_one (p : ℕ) [Fact p.Prime] (hg : Nat.gcd 3 (p - 1) = 1) (c : ZMod p)
    (hc : c ^ 3 = 1) : c = 1 := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have h2 := pow_gcd_eq_one.2 ⟨hc, ZMod.pow_card_sub_one_eq_one hc0⟩
  rwa [hg, pow_one] at h2

/-- If `|A|` is odd then `|A| - f ≠ 3 · 2 ^ 11`, where `f` is the number of fixed points. -/
theorem card_ne_card_fix_add [Finite A] (hodd : Odd (Nat.card A)) :
    Nat.card A ≠ Nat.card s.Fix + 6144 := by
  intro hN
  have hfN := s.card_fix_dvd
  have hf6 : Nat.card s.Fix ∣ 3 * 2048 := by
    rw [hN] at hfN
    exact (Nat.dvd_add_right (dvd_refl _)).1 hfN
  have hfodd : Odd (Nat.card s.Fix) := hodd.of_dvd_nat s.card_fix_dvd
  have hcop : Nat.Coprime (Nat.card s.Fix) (2 ^ 11) :=
    Nat.Coprime.pow_right 11 (Nat.coprime_comm.1
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hfodd.not_two_dvd_nat))
  have hf3 : Nat.card s.Fix ∣ 3 := Nat.Coprime.dvd_of_dvd_mul_right hcop hf6
  rcases (Nat.dvd_prime Nat.prime_three).1 hf3 with h1 | h1
  · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have h5 := s.prime_dvd_card_fix 5 (by rw [hN, h1]; norm_num) (by rw [hN, h1]; norm_num)
      (cube_root_eq_one 5 (by norm_num))
    rw [h1] at h5
    norm_num at h5
  · have : Fact (Nat.Prime 683) := ⟨by norm_num⟩
    have h683 := s.prime_dvd_card_fix 683 (by rw [hN, h1]; norm_num) (by rw [hN, h1]; norm_num)
      (cube_root_eq_one 683 (by norm_num))
    rw [h1] at h683
    norm_num at h683

end Three

/-! ### The semidirect product `A ⋊ ZMod q` -/

/-- `s.act i` as an automorphism of `Multiplicative A`. -/
def autOf (i : ZMod q) : MulAut (Multiplicative A) where
  toFun x := .ofAdd (s.act i x.toAdd)
  invFun x := .ofAdd (s.act (-i) x.toAdd)
  left_inv x := by
    show Multiplicative.ofAdd (s.act (-i) (s.act i x.toAdd)) = x
    rw [← s.act_add, neg_add_cancel, s.act_zero]
    rfl
  right_inv x := by
    show Multiplicative.ofAdd (s.act i (s.act (-i) x.toAdd)) = x
    rw [← s.act_add, add_neg_cancel, s.act_zero]
    rfl
  map_mul' x y := by
    show Multiplicative.ofAdd (s.act i (x.toAdd + y.toAdd)) = _
    rw [map_add]
    rfl

/-- The action as a homomorphism `Multiplicative (ZMod q) →* MulAut (Multiplicative A)`. -/
def toHom : Multiplicative (ZMod q) →* MulAut (Multiplicative A) where
  toFun i := s.autOf i.toAdd
  map_one' := by
    ext x
    exact congrArg Multiplicative.ofAdd (s.act_zero x.toAdd)
  map_mul' i j := by
    ext x
    exact congrArg Multiplicative.ofAdd (s.act_add i.toAdd j.toAdd x.toAdd)

/-- The semidirect product `A ⋊ ZMod q` defined by `s`. -/
abbrev SemiProd : Type _ := Multiplicative A ⋊[s.toHom] Multiplicative (ZMod q)

/-- Coordinates `A × ZMod q ≃ A ⋊ ZMod q`. -/
def coord : A × ZMod q ≃ s.SemiProd :=
  (Equiv.prodCongr Multiplicative.ofAdd Multiplicative.ofAdd).trans SemidirectProduct.equivProd.symm

theorem commute_coord (a : A) (i : ZMod q) (b : A) (j : ZMod q) :
    Commute (s.coord (a, i)) (s.coord (b, j)) ↔ a - s.act j a = b - s.act i b := by
  rw [sub_eq_sub_iff_add_eq_add]
  constructor
  · intro h
    exact congrArg (fun x : s.SemiProd => Multiplicative.toAdd x.left) h.eq
  · intro h
    show s.coord (a, i) * s.coord (b, j) = s.coord (b, j) * s.coord (a, i)
    refine SemidirectProduct.ext ?_ ?_
    · exact congrArg Multiplicative.ofAdd h
    · exact congrArg Multiplicative.ofAdd (add_comm i j)

theorem card_semiProd [Finite A] [NeZero q] : Nat.card s.SemiProd = Nat.card A * q := by
  rw [← Nat.card_congr s.coord, Nat.card_prod, Nat.card_zmod]

instance [Finite A] [NeZero q] : Finite s.SemiProd := Finite.of_equiv _ s.coord

end CycAct

/-! ### Explicit groups -/

/-- `ZMod q` acting on `ZMod n` by multiplication with the powers of `r`, where `r ^ q = 1`. -/
def mulAct (n q : ℕ) [NeZero q] (r : ZMod n) (h : r ^ q = 1) : CycAct (ZMod n) q where
  act i := AddMonoidHom.mulLeft (r ^ i.val)
  act_zero x := by simp
  act_add i j x := by
    simp only [AddMonoidHom.coe_mulLeft]
    rw [ZMod.val_add, ← pow_eq_pow_mod _ h, pow_add, mul_assoc]

@[simp]
theorem mulAct_act (n q : ℕ) [NeZero q] (r : ZMod n) (h : r ^ q = 1) (i : ZMod q) (x : ZMod n) :
    (mulAct n q r h).act i x = r ^ i.val * x :=
  rfl

/-- Metacyclic Frobenius groups `ZMod n ⋊ ZMod q`: order `n q`, and `q k + 1 = n + q ^ 2`. -/
theorem realizable_frob (n q : ℕ) [NeZero n] [NeZero q] (r : ZMod n) (h : r ^ q = 1)
    (hu : ∀ t : ZMod q, t ≠ 0 → ∃ v : ZMod n, (1 - r ^ t.val) * v = 1)
    (k : ℕ) (hk : k * q + 1 = n + q ^ 2) : Realizable (n * q) k := by
  let s := mulAct n q r h
  refine ⟨s.SemiProd, inferInstance, inferInstance, ?_, ?_⟩
  · rw [s.card_semiProd, Nat.card_zmod]
  · have hc := s.card_conjClasses_free ?_ s.coord s.commute_coord
    · rw [Nat.card_zmod] at hc
      have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
      exact Nat.eq_of_mul_eq_mul_right hq (by omega)
    · intro t ht
      obtain ⟨v, hv⟩ := hu t ht
      have hb := Units.mulLeft_bijective
        (⟨1 - r ^ t.val, v, hv, by rw [mul_comm]; exact hv⟩ : (ZMod n)ˣ)
      convert hb using 2 with x
      simp only [s, mulAct_act]
      ring

/-- Cube-root criterion: a root of `r ^ 2 + r + 1` modulo `6 m + 1` gives a group of order
`18 m + 3` with `2 m + 3` conjugacy classes. -/
theorem realizable_of_root (m : ℕ) (r : ZMod (6 * m + 1)) (hr : r ^ 2 + r + 1 = 0) :
    Realizable ((6 * m + 1) * 3) (2 * m + 3) := by
  have h6 : (6 * (m : ZMod (6 * m + 1)) + 1) = 0 := by
    have h := ZMod.natCast_self (6 * m + 1)
    push_cast at h
    exact h
  have e : (1 - r) * (1 - r ^ 2) * (-(2 * (m : ZMod (6 * m + 1)))) = 1 := by
    linear_combination (-(2 * (m : ZMod (6 * m + 1))) * (r - 2)) * hr - h6
  refine realizable_frob (6 * m + 1) 3 r (by linear_combination (r - 1) * hr) ?_ (2 * m + 3)
    (by ring)
  intro t ht
  have hc : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide +kernel
  rcases hc t with rfl | rfl | rfl
  · exact absurd rfl ht
  · exact ⟨(1 - r ^ 2) * (-(2 * (m : ZMod (6 * m + 1)))), by
      show (1 - r ^ 1) * _ = 1
      rw [pow_one, ← mul_assoc]
      exact e⟩
  · exact ⟨(1 - r) * (-(2 * (m : ZMod (6 * m + 1)))), by
      show (1 - r ^ 2) * _ = 1
      linear_combination e⟩

/-- The cyclic shift of `(ZMod 3)³`. -/
def shiftHom : ZMod 3 × ZMod 3 × ZMod 3 →+ ZMod 3 × ZMod 3 × ZMod 3 where
  toFun v := (v.2.2, v.1, v.2.1)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The wreath product action of `ZMod 3` on `(ZMod 3)³` by cyclic shifts. -/
def shiftAct : CycAct (ZMod 3 × ZMod 3 × ZMod 3) 3 where
  act i := if i = 0 then AddMonoidHom.id _ else if i = 1 then shiftHom else shiftHom.comp shiftHom
  act_zero _ := rfl
  act_add := by decide +kernel

/-- The wreath product `C₃ ≀ C₃`: order `81`, `17` conjugacy classes. -/
theorem realizable_81_17 : Realizable 81 17 := by
  refine ⟨shiftAct.SemiProd, inferInstance, inferInstance, ?_, ?_⟩
  · rw [shiftAct.card_semiProd, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  · have h := shiftAct.card_conjClasses_three shiftAct.coord shiftAct.commute_coord
    have hf : Nat.card shiftAct.Fix = 3 := by
      rw [Nat.card_eq_fintype_card]
      decide +kernel
    rw [hf, Nat.card_prod, Nat.card_prod, Nat.card_zmod] at h
    omega

/-- `ZMod 387 ⋊ ZMod 3` with the action of `49`: order `1161`, `137` conjugacy classes. -/
theorem realizable_1161_137 : Realizable 1161 137 := by
  let s := mulAct 387 3 49 (by decide +kernel)
  refine ⟨s.SemiProd, inferInstance, inferInstance, ?_, ?_⟩
  · rw [s.card_semiProd, Nat.card_zmod]
  · have h := s.card_conjClasses_three s.coord s.commute_coord
    have hf : Nat.card s.Fix = 3 := by
      rw [Nat.card_eq_fintype_card]
      decide +kernel
    rw [hf, Nat.card_zmod] at h
    omega

/-- `ZMod 41 ⋊ ZMod 5` with the action of `10`: order `205`, `13` conjugacy classes. -/
theorem realizable_205_13 : Realizable 205 13 :=
  realizable_frob 41 5 10 (by decide +kernel) (by decide +kernel) 13 (by norm_num)

/-! ### Odd defects `16 m` -/

theorem oddDefect_of_root (m : ℕ) (hm : 0 < m) (r : ZMod (6 * m + 1)) (hr : r ^ 2 + r + 1 = 0) :
    OddDefect (16 * m) :=
  (realizable_of_root m r hr).oddDefect (by rw [Nat.odd_iff]; omega) (by omega) (by ring)

/-- `m = 2 y ^ 2`: here `r = 6 y ^ 2 + 3 y` is a cube root of unity modulo `12 y ^ 2 + 1`. -/
theorem oddDefect_two_mul_sq (y : ℕ) (hy : 0 < y) : OddDefect (16 * (2 * y ^ 2)) := by
  refine oddDefect_of_root (2 * y ^ 2) (by positivity) ((6 * y ^ 2 + 3 * y : ℕ) : ZMod _) ?_
  have hz : ((6 * (2 * y ^ 2) + 1 : ℕ) : ZMod (6 * (2 * y ^ 2) + 1)) = 0 := ZMod.natCast_self _
  have hn : (6 * y ^ 2 + 3 * y) ^ 2 + (6 * y ^ 2 + 3 * y) + 1 =
      (6 * (2 * y ^ 2) + 1) * (3 * y ^ 2 + 3 * y + 1) := by ring
  calc ((6 * y ^ 2 + 3 * y : ℕ) : ZMod (6 * (2 * y ^ 2) + 1)) ^ 2 +
        ((6 * y ^ 2 + 3 * y : ℕ) : ZMod _) + 1
      = (((6 * y ^ 2 + 3 * y) ^ 2 + (6 * y ^ 2 + 3 * y) + 1 : ℕ) : ZMod _) := by
        push_cast
        ring
    _ = 0 := by rw [hn, Nat.cast_mul, hz, zero_mul]

/-- `OddDefect (16 * 2 ^ j)` when `j` is odd or `j ≤ 13`. The case `j = 10` uses the direct
product of `C₃ ≀ C₃` and `ZMod 41 ⋊ ZMod 5`, of order `16605` with `221` conjugacy classes. -/
theorem oddDefect_two_pow (j : ℕ) (hj : j ≤ 13 ∨ Odd j) : OddDefect (16 * 2 ^ j) := by
  by_cases ho : Odd j
  · obtain ⟨a, rfl⟩ := ho
    have h := oddDefect_two_mul_sq (2 ^ a) (by positivity)
    rwa [show 2 * (2 ^ a) ^ 2 = 2 ^ (2 * a + 1) by ring] at h
  · have hj13 : j ≤ 13 := hj.resolve_right ho
    rw [Nat.not_odd_iff_even] at ho
    obtain ⟨b, rfl⟩ := ho
    have hb : b ≤ 6 := by omega
    interval_cases b
    · exact oddDefect_of_root 1 (by norm_num) 2 (by decide +kernel)
    · exact realizable_81_17.oddDefect (by decide +kernel) (by norm_num) (by norm_num)
    · exact oddDefect_of_root 16 (by norm_num) 35 (by decide +kernel)
    · exact realizable_1161_137.oddDefect (by decide +kernel) (by norm_num) (by norm_num)
    · exact ((realizable_of_root 1 2 (by decide +kernel)).mul
        (realizable_of_root 11 29 (by decide +kernel))).oddDefect (by decide +kernel) (by norm_num) (by norm_num)
    · exact (realizable_81_17.mul realizable_205_13).oddDefect (by decide +kernel) (by norm_num)
        (by norm_num)
    · exact oddDefect_of_root 4096 (by norm_num) 4267 (by decide +kernel)

/-- `OddDefect (16 * (2 ^ j * u))` for odd `u` when `j` is odd or `j ≤ 13`. -/
theorem oddDefect_two_pow_mul (j u : ℕ) (hu : Odd u) (hj : j ≤ 13 ∨ Odd j) :
    OddDefect (16 * (2 ^ j * u)) := by
  rw [← mul_assoc]
  exact (oddDefect_two_pow j hj).mul_odd (by positivity) hu

/-- `OddDefect (16 * m)` for every `0 < m < 2 ^ 14`. -/
theorem oddDefect_sixteen_mul_of_lt {m : ℕ} (hm : 0 < m) (h : m < 16384) :
    OddDefect (16 * m) := by
  obtain ⟨j, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  refine oddDefect_two_pow_mul j u hu (Or.inl ?_)
  have h2 : 2 ^ j < 2 ^ 14 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hu.pos) h
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h2
  omega

/-- The question reduces to the even exponents `j ≥ 14`: `OddDefect (16 * m)` holds for every
`m > 0` if and only if `OddDefect (16 * 2 ^ j)` holds for every even `j ≥ 14`. -/
theorem forall_oddDefect_iff :
    (∀ m > 0, OddDefect (16 * m)) ↔ ∀ j, Even j → 14 ≤ j → OddDefect (16 * 2 ^ j) := by
  constructor
  · intro h j _ _
    exact h _ (by positivity)
  · intro h m hm
    obtain ⟨j, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
    by_cases hj : j ≤ 13 ∨ Odd j
    · exact oddDefect_two_pow_mul j u hu hj
    · rw [not_or, not_le, Nat.not_odd_iff_even] at hj
      rw [← mul_assoc]
      exact (h j hj.2 (by omega)).mul_odd (by positivity) hu

/-! ### Abelian normal subgroups of index three -/

section Subgroup

open scoped IsMulCommutative

theorem commute_mul_mul_iff {G : Type*} [Group G] {x y u v : G} (huv : u * v = v * u) :
    Commute (x * u) (y * v) ↔ x * (u * y * u⁻¹) = y * (v * x * v⁻¹) := by
  constructor
  · intro h
    calc x * (u * y * u⁻¹) = x * u * (y * v) * (u * v)⁻¹ := by group
      _ = y * v * (x * u) * (v * u)⁻¹ := by rw [h.eq, huv]
      _ = y * (v * x * v⁻¹) := by group
  · intro h
    calc x * u * (y * v) = x * (u * y * u⁻¹) * (u * v) := by group
      _ = y * (v * x * v⁻¹) * (v * u) := by rw [h, huv]
      _ = y * v * (x * u) := by group

variable {G : Type*} [Group G] (H : Subgroup G) [H.Normal] [IsMulCommutative H]

omit [H.Normal] in
/-- Conjugation by `g ^ (n % q)` agrees with conjugation by `g ^ n` on `H` when `g ^ q ∈ H`. -/
theorem conj_pow_mod {g : G} {q : ℕ} (hg : g ^ q ∈ H) (n : ℕ) (x : H) :
    g ^ (n % q) * (x : G) * (g ^ (n % q))⁻¹ = g ^ n * (x : G) * (g ^ n)⁻¹ := by
  have hn : g ^ n = g ^ (n % q) * (g ^ q) ^ (n / q) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  have hc : (g ^ q) ^ (n / q) * (x : G) * ((g ^ q) ^ (n / q))⁻¹ = x := by
    rw [setLike_mul_comm (pow_mem hg _) x.2, mul_inv_cancel_right]
  calc g ^ (n % q) * (x : G) * (g ^ (n % q))⁻¹
      = g ^ (n % q) * ((g ^ q) ^ (n / q) * (x : G) * ((g ^ q) ^ (n / q))⁻¹) *
          (g ^ (n % q))⁻¹ := by rw [hc]
    _ = g ^ n * (x : G) * (g ^ n)⁻¹ := by
        rw [hn, mul_inv_rev]
        simp only [mul_assoc]

/-- Conjugation by the powers of `g` on an abelian normal subgroup `H`, written additively, as an
action of `ZMod q`, when `g ^ q ∈ H`. -/
def conjAct (g : G) (q : ℕ) [NeZero q] (hg : g ^ q ∈ H) : CycAct (Additive H) q where
  act i := (MulAut.conjNormal (H := H) (g ^ i.val)).toMonoidHom.toAdditive
  act_zero x := by
    apply Additive.toMul.injective
    apply Subtype.ext
    simp
  act_add i j x := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change g ^ (i+j).val * (x.toMul : G) * (g ^ (i+j).val)⁻¹ =
      g ^ i.val * (g ^ j.val * (x.toMul : G) * (g ^ j.val)⁻¹) * (g ^ i.val)⁻¹
    rw [ZMod.val_add, conj_pow_mod H hg, pow_add, mul_inv_rev]
    group

theorem conjAct_act (g : G) (q : ℕ) [NeZero q] (hg : g ^ q ∈ H) (i : ZMod q) (x : Additive H) :
    (((conjAct H g q hg).act i x).toMul : G) = g ^ i.val * (x.toMul : G) * (g ^ i.val)⁻¹ :=
  MulAut.conjNormal_apply _ _

/-- **Index-three formula** for a finite group `G` with an abelian normal subgroup `H` of index
`3`, split or not: `3 k(G) + f = |H| + 9 f`, where `f` is the number of elements of `H`
commuting with a fixed element outside `H`. -/
theorem exists_card_conjClasses_three [Finite G] (hH : H.index = 3) :
    ∃ s : CycAct (Additive H) 3,
      Nat.card (ConjClasses G) * 3 + Nat.card s.Fix = Nat.card H + 9 * Nat.card s.Fix := by
  obtain ⟨g, hg⟩ : ∃ g : G, g ∉ H := by
    by_contra h
    simp only [not_exists, not_not] at h
    have : H = ⊤ := eq_top_iff.2 fun x _ => h x
    rw [this, Subgroup.index_top] at hH
    norm_num at hH
  have hg3 : g ^ 3 ∈ H := hH ▸ H.pow_index_mem g
  let s := conjAct H g 3 hg3
  have hord : orderOf (g : G ⧸ H) = 3 := by
    have hd : orderOf (g : G ⧸ H) ∣ 3 := hH ▸ orderOf_dvd_natCard _
    rcases (Nat.dvd_prime Nat.prime_three).1 hd with h | h
    · rw [orderOf_eq_one_iff, QuotientGroup.eq_one_iff] at h
      exact absurd h hg
    · exact h
  let f : Additive H × ZMod 3 → G := fun p => (p.1.toMul : G) * g ^ p.2.val
  have hinj : Injective f := by
    rintro ⟨a, i⟩ ⟨b, j⟩ hab
    have hq := congrArg (QuotientGroup.mk : G → G ⧸ H) hab
    simp only [f, QuotientGroup.mk_mul, QuotientGroup.mk_pow,
      (QuotientGroup.eq_one_iff _).2 a.toMul.2, (QuotientGroup.eq_one_iff _).2 b.toMul.2,
      one_mul] at hq
    rw [pow_inj_mod, hord, Nat.mod_eq_of_lt (ZMod.val_lt i),
      Nat.mod_eq_of_lt (ZMod.val_lt j)] at hq
    have hij : i = j := ZMod.val_injective 3 hq
    subst hij
    simp only [f, mul_left_inj] at hab
    exact Prod.ext (Additive.toMul.injective (Subtype.ext hab)) rfl
  have hcard : Nat.card G ≤ Nat.card (Additive H × ZMod 3) := by
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_congr Additive.toMul, ← hH,
      Subgroup.card_mul_index]
  let e : Additive H × ZMod 3 ≃ G := Equiv.ofBijective f (hinj.bijective_of_nat_card_le hcard)
  have he : ∀ a i b j, Commute (e (a, i)) (e (b, j)) ↔ a - s.act j a = b - s.act i b := by
    intro a i b j
    rw [sub_eq_sub_iff_add_eq_add, ← Additive.toMul.injective.eq_iff,
      ← Subtype.coe_injective.eq_iff]
    simp only [e, Equiv.ofBijective_apply, f, toMul_add, Subgroup.coe_mul]
    rw [conjAct_act, conjAct_act]
    exact commute_mul_mul_iff (by rw [← pow_add, ← pow_add, add_comm])
  refine ⟨s, ?_⟩
  have h := s.card_conjClasses_three e he
  rwa [Nat.card_congr (Additive.toMul : Additive H ≃ H)] at h

/-- **Index-three barrier**: a finite group of odd order with an abelian normal subgroup of index
`3` never satisfies `|G| = k(G) + 2 ^ 14`. -/
theorem card_ne_card_conjClasses_add_of_index_eq_three [Finite G] (hG : Odd (Nat.card G))
    (hH : H.index = 3) : Nat.card G ≠ Nat.card (ConjClasses G) + 16 * 1024 := by
  intro h
  obtain ⟨s, hs⟩ := exists_card_conjClasses_three H hH
  have hGH : Nat.card H * 3 = Nat.card G := hH ▸ H.card_mul_index
  have hA : Nat.card (Additive H) = Nat.card H := Nat.card_congr Additive.toMul
  have hodd : Odd (Nat.card (Additive H)) := by
    rw [hA]
    exact hG.of_dvd_nat (Subgroup.card_subgroup_dvd_card H)
  apply s.card_ne_card_fix_add hodd
  rw [hA]
  omega

end Subgroup

end ClassNumber
