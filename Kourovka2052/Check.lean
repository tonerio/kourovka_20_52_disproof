module

public import Kourovka2052.Simple

@[expose] public section

/-! Small verified arithmetic checkers. The digits in a packed certificate are
untrusted choices of local obstructions, not a table of assumed results. -/
namespace Kourovka2052

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && every f n

theorem every_ok {g : ℕ → Bool} {m : ℕ} (h : every g m = true) {i : ℕ} (hi : i < m) : g i = true := by
  induction m with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
    · exact e.symm ▸ h.1
    exact ih h.2 e

/-- Euclid with fuel. Zero means failure/timeout (never trusted). -/
def gcdB : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | f+1,a,b => if a == 0 then b else gcdB f (b%a) a

theorem gcdB_ok {a b t : ℕ} (h : gcdB t a b ≠ 0) : gcdB t a b = a.gcd b := by
  induction t generalizing a b with
  | zero => exact (h rfl).elim
  | succ t ih =>
    rw [gcdB] at h ⊢
    by_cases he : a = 0
    · simp [he]
    · simp only [beq_iff_eq,he,ite_false] at h ⊢
      rw [ih h,← Nat.gcd_rec]

def cop (a b : ℕ) : Bool := gcdB 32 a b == 1

theorem cop_ok {a b : ℕ} (h : cop a b = true) : a.Coprime b := by
  have he : gcdB 32 a b = 1 := beq_iff_eq.mp h
  rw [gcdB_ok (he.trans_ne one_ne_zero)] at he
  exact he

def pm : ℕ := 11998169471918091112318812876937091662894933294512790097478624296976974992863551857893611351475199215017339160242261906255110389975279580853209338723815801944170964318388994939717965300638273661184172

def trial (p : ℕ) : Bool := pm / 2^p % 2 == 1

def fastPrime (p : ℕ) : Bool :=
  if p ≤ 666 then trial p else p ≤ 442368 && cop p (Nat.factorial 666)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem prime_table : every (fun p => !trial p || (2 ≤ p && p.minFac == p)) 667 = true := by decide +kernel

theorem fastPrime_ok {p : ℕ} (h : fastPrime p = true) : p.Prime := by
  unfold fastPrime at h
  split at h
  · rename_i hp
    have a := every_ok prime_table (i := p) (by omega)
    simpa only [h,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,← Nat.prime_def_minFac] using a
  · rename_i hp
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    by_contra hn
    have s := Nat.minFac_sq_le_self (show 0 < p by omega) hn
    have sz : p.minFac ≤ 666 := by nlinarith [h.1]
    have hq := Nat.minFac_prime (n := p) (by omega)
    exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt (Nat.minFac_dvd p) (hq.dvd_factorial.mpr sz) (cop_ok h.2)

def block (f : ℕ → ℕ → Bool) (s len radix data : ℕ) : Bool :=
  every (fun i => f (s+i) (data / radix^i % radix)) len

theorem block_ok {f : ℕ → ℕ → Bool} {s len radix data : ℕ} (h : block f s len radix data = true)
    {m : ℕ} (ha : s ≤ m) (hb : m < s+len) : ∃ d, f m d = true := by
  have t := every_ok h (i := m-s) (by omega)
  rw [Nat.add_sub_of_le ha] at t
  exact ⟨_,t⟩

def idx (p j : ℕ) := 1 + 2*p*(j+1)

theorem idx_ok {p a i : ℕ} (hp : 0 < p) (hi : 1 < i) (odd : Odd i) (op : Odd p)
    (mod : i % p = 1) (le : i ≤ a) : ∃ j, j < a / (2*p) ∧ idx p j = i := by
  have he : 1 + p * (i/p) = i := by rw [← mod]; exact Nat.mod_add_div i p
  have ho : (i/p)%2 = 0 := by
    have h := congrArg (· % 2) he
    rw [Nat.add_mod,Nat.mul_mod,Nat.odd_iff.mp op,Nat.odd_iff.mp odd] at h
    omega
  have ht : i / p > 0 := by
    exact Nat.pos_of_ne_zero (fun hz => hi.ne (by simpa [hz] using he))
  refine ⟨i/p/2-1,?_,?_⟩
  · have t : 2*p*(i/p/2) < i := by
      rw [mul_comm 2,mul_assoc,show 2*(i/p/2)=i/p by omega];omega
    have := (Nat.le_div_iff_mul_le (by omega : 0 < 2*p)).mpr (show i/p/2*(2*p) ≤ a by rw [mul_comm];omega)
    omega
  · unfold idx
    rw [mul_comm 2,mul_assoc,show 2*(i/p/2-1+1)=i/p by omega]
    exact he
end Kourovka2052
