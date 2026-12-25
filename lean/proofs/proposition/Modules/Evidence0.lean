import Target
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.FieldTheory.Finite.Basic

namespace Chains
def jump (x : ℕ) := (x^2+x+1)/3
def H (t : ℕ) := t*(t+1)
theorem integral (t : ℕ) :
    (3*t+1)^2+(3*t+1)+1 = 3*(3*H t+1) := by unfold H; ring
theorem evalH (t j : ℕ) : karttunenValue (3*t+1) j = 3*(H^[j] t)+1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold karttunenValue at *
    rw [Function.iterate_succ_apply',ih,integral,Function.iterate_succ_apply',Nat.mul_div_cancel_left _ (by decide)]
theorem testH (t j : ℕ) :
    karttunenStep (karttunenValue (3*t+1) j) ↔ (3*(H^[j+1] t)+1).Prime := by
  rw [evalH,karttunenStep,integral,Nat.mul_div_cancel_left _ (by decide),Function.iterate_succ_apply']
  exact and_iff_right (dvd_mul_right _ _)
theorem suffix {n k : ℕ} (h : karttunenRun n k) (j : ℕ) (hj : j ≤ k) :
    karttunenRun (karttunenValue n (k-j)) j := by
  have add (i : ℕ) : karttunenValue (karttunenValue n (k-j)) i =
      karttunenValue n (i+(k-j)) := (Function.iterate_add_apply jump i (k-j) n).symm
  constructor
  · intro i hi
    rw [add]
    exact h.1 _ (by omega)
  · rw [add,show j+(k-j)=k by omega]
    exact h.2
def candidate (t j : ℕ) := 3*H^[j+1] t + 1
def Good (t : ℕ) := ∀ j : ℕ, j < 5 → (candidate t j).Prime

theorem fail {n : ℕ} (h : ¬∀ j : ℕ, j < 5 → karttunenStep (karttunenValue n j)) :
    ∃ k : ℕ, k ≤ 4 ∧ karttunenRun n k := by
  classical
  have ex : ∃ j, j < 5 ∧ ¬karttunenStep (karttunenValue n j) := by
    by_contra a
    exact h fun j l => by by_contra e; exact a ⟨j,l,e⟩
  obtain ⟨p,u⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,by omega,?_,u⟩
  intro i hi
  by_contra g
  have := Nat.find_min' ex (show i < 5 ∧ ¬karttunenStep (karttunenValue n i) from ⟨by omega,g⟩)
  omega

theorem reduceAll (h : ∀ t, t < 13680482 → ¬Good t) (n : ℕ) (hn : n < 41041447) :
    ∃ k : ℕ, k ≤ 4 ∧ karttunenRun n k := by
  apply fail
  intro g
  have b := (g 0 (by decide)).1
  change 3 ∣ n^2+n+1 at b
  have r : n%3=1 := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (n^2) n,sq,Nat.mul_mod n n] at b
    rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with z|z|z <;> simp [z] at b ⊢
  apply h (n/3) (by omega)
  intro j hj
  exact (testH _ _).mp (by rw [show 3*(n/3)+1=n by omega]; exact g j hj)

theorem monoH (t j : ℕ) : t ≤ H^[j] t := by
  induction j with
  | zero => exact le_rfl
  | succ j h =>
    rw [Function.iterate_succ_apply']
    exact h.trans (Nat.le_mul_of_pos_right _ (by omega))

theorem bound (t j : ℕ) (h : 32 ≤ t) : 3000 < candidate t j := by
  unfold candidate
  rw [Function.iterate_succ_apply]
  have f : 32*33 ≤ H t := Nat.mul_le_mul h (by omega)
  have := f.trans (monoH _ j)
  omega

theorem residue {p t u : ℕ} (e : t ≡ u [MOD p]) (j : ℕ) :
    candidate t j ≡ candidate u j [MOD p] := by
  have a (i : ℕ) : H^[i] t ≡ H^[i] u [MOD p] := by
    induction i with
    | zero => exact e
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact ih.mul (ih.add_right 1)
  exact ((a (j+1)).mul_left 3).add_right 1
end Chains

namespace Chains
def pattern (l : List ℕ) : ℕ := l.foldr (fun i z => (1 <<< i) ||| z) 0
theorem patternMem {l : List ℕ} {i : ℕ} (h : (pattern l).testBit i = true) : i ∈ l := by
  induction l with
  | nil => simp [pattern] at h
  | cons a l ih =>
    change ((1 <<< a) ||| pattern l).testBit i = true at h
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at h
    rcases h with h|h
    · simp at h; simp [h]
    exact List.mem_cons_of_mem _ (ih h)

def repeatMask (p m : ℕ) : ℕ → ℕ
 | 0 => m
 | n+1 => repeatMask p m n ||| (repeatMask p m n <<< (p*2^n))

theorem repeatGood {p m i n : ℕ} (h : (repeatMask p m n).testBit i = true) :
    ∃ j, m.testBit j = true ∧ i ≡ j [MOD p] := by
  induction n generalizing i with
  | zero => exact ⟨i,h,Nat.ModEq.refl _⟩
  | succ n ih =>
    rw [repeatMask,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨j,a,b⟩ := ih h.2
    refine ⟨j,a, Nat.ModEq.trans ?_ b⟩
    conv => lhs; rw [← Nat.sub_add_cancel h.1]
    unfold Nat.ModEq; simp [Nat.add_mod]
def blocked (p r : ℕ) : Bool := (List.range 5).any fun j => decide (p ∣ candidate r j)
def Sound (m : ℕ) := ∀ t, 32 ≤ t → m.testBit t = true → ¬Good t
theorem merge {a b : ℕ} (x : Sound a) (y : Sound b) : Sound (a ||| b) := by
  intro t l h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (x t l) (y t l)
theorem byPrime {p : ℕ} {l : List ℕ} (n : ℕ) (a : 2 ≤ p) (b : p ≤ 3000)
    (h : l.all (blocked p) = true) : Sound (repeatMask p (pattern l) n) := by
  intro t ht bit g
  obtain ⟨r,u,v⟩ := repeatGood bit
  have z := List.all_eq_true.mp h r (patternMem u)
  obtain ⟨j,zj,e⟩ := List.any_eq_true.mp z
  have dvd : p ∣ candidate t j := by
    rw [Nat.dvd_iff_mod_eq_zero,show candidate t j % p = candidate r j % p from residue v j]
    exact Nat.dvd_iff_mod_eq_zero.mp (of_decide_eq_true e)
  exact Nat.not_prime_of_dvd_of_lt dvd a (b.trans_lt (bound t j ht)) (g j (List.mem_range.mp zj))
end Chains

namespace Chains
theorem low (t : ℕ) (lt : t < 32) : ¬Good t := by
  intro g
  interval_cases t
  · exact Nat.not_prime_one (g 0 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=31) (n:=9790327) (by decide) (by decide) (by decide) (g 4 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=31) (n:=9790327) (by decide) (by decide) (by decide) (g 3 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=7) (n:=469) (by decide) (by decide) (by decide) (g 1 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=13) (n:=1261) (by decide) (by decide) (by decide) (g 1 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=7) (n:=91) (by decide) (by decide) (by decide) (g 0 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=31) (n:=9790327) (by decide) (by decide) (by decide) (g 2 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=13) (n:=169) (by decide) (by decide) (by decide) (g 0 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=7) (n:=217) (by decide) (by decide) (by decide) (g 0 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=19) (n:=13500906095665171) (by decide) (by decide) (by decide) (g 3 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=7) (n:=36631) (by decide) (by decide) (by decide) (g 1 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=31) (n:=52669) (by decide) (by decide) (by decide) (g 1 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=7) (n:=469) (by decide) (by decide) (by decide) (g 0 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=163) (n:=99919) (by decide) (by decide) (by decide) (g 1 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=307) (n:=132931) (by decide) (by decide) (by decide) (g 1 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=7) (n:=721) (by decide) (by decide) (by decide) (g 0 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=19) (n:=817) (by decide) (by decide) (by decide) (g 0 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=7) (n:=281827) (by decide) (by decide) (by decide) (g 1 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=13) (n:=1027) (by decide) (by decide) (by decide) (g 0 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=7) (n:=1141) (by decide) (by decide) (by decide) (g 0 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=13) (n:=1261) (by decide) (by decide) (by decide) (g 0 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=19) (n:=1387) (by decide) (by decide) (by decide) (g 0 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=7) (n:=1519) (by decide) (by decide) (by decide) (g 0 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=19) (n:=279544592377) (by decide) (by decide) (by decide) (g 2 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=7) (n:=1081801) (by decide) (by decide) (by decide) (g 1 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=79) (n:=1269451) (by decide) (by decide) (by decide) (g 1 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=7) (n:=2107) (by decide) (by decide) (by decide) (g 0 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=223) (n:=1716877) (by decide) (by decide) (by decide) (g 1 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=1831) (n:=1307419813477) (by decide) (by decide) (by decide) (g 2 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=7) (n:=2611) (by decide) (by decide) (by decide) (g 0 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=13) (n:=2597491) (by decide) (by decide) (by decide) (g 1 (by decide))
  · exact Nat.not_prime_of_dvd_of_lt (m:=13) (n:=2977) (by decide) (by decide) (by decide) (g 0 (by decide))

def filled (n m : ℕ) := ((m ||| (2^32-1)) % 2^n == 2^n-1)
theorem full {n m : ℕ} (a : Sound m) (b : filled n m = true) (t : ℕ) (lt : t < n) : ¬Good t := by
  by_cases h : t < 32
  · exact low t h
  apply a t (by omega)
  unfold filled at b
  have v := congrArg (fun z : ℕ => z.testBit t) (eq_of_beq b)
  rw [Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow_sub_one,decide_eq_true lt,decide_eq_false h] at v
  simpa using v
end Chains

namespace PrimeRun
def mpow (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n =>
    let b := mpow p a k (n/2)
    (b*b*(if n%2=1 then a else 1))%p
theorem correct (p a k n : ℕ) (h : n < 2^k) :
    (mpow p a k n : ZMod p) = (a : ZMod p)^n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    subst n
    simp [mpow]
  | succ k ih =>
    rw [pow_succ] at h
    rw [mpow,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,ih (n/2) (by omega),← pow_add]
    split
    · rw [← pow_succ,show n/2+n/2+1=n by omega]
    · rw [Nat.cast_one,mul_one,show n/2+n/2=n by omega]

theorem yes {p a k n : ℕ} (h : n < 2^k) (v : mpow p a k n = 1) :
    (a : ZMod p)^n = 1 := by rw [← correct p a k n h,v,Nat.cast_one]
theorem no {p a k n : ℕ} (h : n < 2^k) (v : mpow p a k n % p ≠ 1%p) :
    (a : ZMod p)^n ≠ 1 := by
  rw [← correct p a k n h,← Nat.cast_one (R:=ZMod p)]
  exact fun e => v ((ZMod.natCast_eq_natCast_iff _ _ _).mp e)
end PrimeRun

namespace PrimeRun
theorem transfer {n p a r j : ℕ} (dp : p ∣ n) (e : (a : ZMod n)^j = (r : ZMod n)) :
    (a : ZMod p)^j = (r : ZMod p) := by
  rw [← Nat.cast_pow,ZMod.natCast_eq_natCast_iff] at e ⊢
  exact e.of_dvd dp

theorem pock {n f a : ℕ} (hn : 1 < n) (large : n < f^2) (df : f ∣ n-1)
    (ha : (a : ZMod n)^(n-1) = 1)
    (hs : ∀ q : ℕ, q.Prime → q ∣ f →
      ∃ r : ℕ, (a : ZMod n)^((n-1)/q) = (r : ZMod n) ∧
        1 ≤ r ∧ Nat.Coprime n (r-1)) : n.Prime := by
  by_contra bad
  let p := n.minFac
  have dp : p ∣ n := Nat.minFac_dvd _
  have hp : p.Prime := Nat.minFac_prime (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  have one : (a : ZMod p)^(n-1) = 1 := by
    simpa only [Nat.cast_one] using transfer (r:=1) (a:=a) (j:=n-1) dp (by simpa using ha)
  have nz : (a : ZMod p) ≠ 0 := by
    intro h
    rw [h,zero_pow (by omega : n-1 ≠ 0)] at one
    exact zero_ne_one one
  let d := orderOf (a : ZMod p)
  have dd : d ∣ n-1 := orderOf_dvd_of_pow_eq_one one
  have co : Nat.Coprime f ((n-1)/d) := by
    apply Nat.coprime_of_dvd
    intro q hq h1 h2
    obtain ⟨r,e,l,c⟩ := hs q hq h1
    have h3 : d ∣ (n-1)/q := by
      rw [Nat.dvd_div_iff_mul_dvd (h1.trans df),Nat.mul_comm]
      exact (Nat.dvd_div_iff_mul_dvd dd).mp h2
    have eq := transfer dp e
    rw [pow_eq_one_iff_modEq.mpr (Nat.modEq_zero_iff_dvd.mpr h3)] at eq
    have u : p ∣ r-1 := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub l,Nat.cast_one,← eq,sub_self]
    exact hp.not_dvd_one (by rw [← c.gcd_eq_one]; exact Nat.dvd_gcd dp u)
  have fd : f ∣ d := co.dvd_of_dvd_mul_left (by rw [Nat.mul_comm,Nat.mul_div_cancel' dd]; exact df)
  have d1 : d ∣ p-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  have le := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) (fd.trans d1)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left (show f ≤ p by omega) 2).trans
    (Nat.minFac_sq_le_self (by omega) bad))) large
end PrimeRun
namespace PrimeRun
theorem calcMod {p a k n r : ℕ} (h : n < 2^k) (v : mpow p a k n = r) :
    (a : ZMod p)^n = (r : ZMod p) := by rw [← correct p a k n h,v]

theorem stepMod {p a n r t s : ℕ} (prior : (a : ZMod p)^n = (r : ZMod p))
    (ht : t < 2^32)
    (v : (mpow p r 33 (2^32)*mpow p a 32 t)%p = s) :
    (a : ZMod p)^(n*2^32+t) = (s : ZMod p) := by
  rw [pow_add,pow_mul,prior,← v,ZMod.natCast_mod,Nat.cast_mul,
      correct p r 33 _ (by decide),correct p a 32 _ ht]
end PrimeRun

namespace ProofChain
open PrimeRun
theorem prime37 : Nat.Prime 37 := by decide +kernel
theorem prime7 : Nat.Prime 7 := by decide +kernel
theorem rem0x1 : ((2 : ℕ) : ZMod 2591)^2590 = ((1 : ℕ) : ZMod 2591) := by
  have h0 : ((2 : ℕ) : ZMod 2591)^2590 = ((1 : ℕ) : ZMod 2591) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem rem0x37 : ((2 : ℕ) : ZMod 2591)^70 = ((234 : ℕ) : ZMod 2591) := by
  have h0 : ((2 : ℕ) : ZMod 2591)^70 = ((234 : ℕ) : ZMod 2591) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem rem0x7 : ((2 : ℕ) : ZMod 2591)^370 = ((2380 : ℕ) : ZMod 2591) := by
  have h0 : ((2 : ℕ) : ZMod 2591)^370 = ((2380 : ℕ) : ZMod 2591) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem prime2591 : Nat.Prime 2591 := by
  apply pock (n:=2591) (f:=259) (a:=2) (by decide) (by decide) (by decide)
  · exact (rem0x1).trans Nat.cast_one
  intro q hq hd
  rw [show 259 = 37*7 by decide] at hd
  simp only [hq.dvd_mul,Nat.prime_dvd_prime_iff_eq hq prime37,Nat.prime_dvd_prime_iff_eq hq prime7] at hd
  rcases hd with e|e <;> subst q
  · exact ⟨234,rem0x37,by decide,by decide +kernel⟩
  · exact ⟨2380,rem0x7,by decide,by decide +kernel⟩
theorem prime11 : Nat.Prime 11 := by decide +kernel
theorem rem1x1 : ((2 : ℕ) : ZMod 6840241)^6840240 = ((1 : ℕ) : ZMod 6840241) := by
  have h0 : ((2 : ℕ) : ZMod 6840241)^6840240 = ((1 : ℕ) : ZMod 6840241) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem rem1x2591 : ((2 : ℕ) : ZMod 6840241)^2640 = ((2517397 : ℕ) : ZMod 6840241) := by
  have h0 : ((2 : ℕ) : ZMod 6840241)^2640 = ((2517397 : ℕ) : ZMod 6840241) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem rem1x11 : ((2 : ℕ) : ZMod 6840241)^621840 = ((5668095 : ℕ) : ZMod 6840241) := by
  have h0 : ((2 : ℕ) : ZMod 6840241)^621840 = ((5668095 : ℕ) : ZMod 6840241) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem prime6840241 : Nat.Prime 6840241 := by
  apply pock (n:=6840241) (f:=28501) (a:=2) (by decide) (by decide) (by decide)
  · exact (rem1x1).trans Nat.cast_one
  intro q hq hd
  rw [show 28501 = 2591*11 by decide] at hd
  simp only [hq.dvd_mul,Nat.prime_dvd_prime_iff_eq hq prime2591,Nat.prime_dvd_prime_iff_eq hq prime11] at hd
  rcases hd with e|e <;> subst q
  · exact ⟨2517397,rem1x2591,by decide,by decide +kernel⟩
  · exact ⟨5668095,rem1x11,by decide,by decide +kernel⟩
theorem prime13 : Nat.Prime 13 := by decide +kernel
theorem rem2x1 : ((2 : ℕ) : ZMod 2549)^2548 = ((1 : ℕ) : ZMod 2549) := by
  have h0 : ((2 : ℕ) : ZMod 2549)^2548 = ((1 : ℕ) : ZMod 2549) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem rem2x13 : ((2 : ℕ) : ZMod 2549)^196 = ((1147 : ℕ) : ZMod 2549) := by
  have h0 : ((2 : ℕ) : ZMod 2549)^196 = ((1147 : ℕ) : ZMod 2549) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem rem2x7 : ((2 : ℕ) : ZMod 2549)^364 = ((2119 : ℕ) : ZMod 2549) := by
  have h0 : ((2 : ℕ) : ZMod 2549)^364 = ((2119 : ℕ) : ZMod 2549) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem prime2549 : Nat.Prime 2549 := by
  apply pock (n:=2549) (f:=637) (a:=2) (by decide) (by decide) (by decide)
  · exact (rem2x1).trans Nat.cast_one
  intro q hq hd
  rw [show 637 = 13*7*7 by decide] at hd
  simp only [hq.dvd_mul,or_assoc,Nat.prime_dvd_prime_iff_eq hq prime13,Nat.prime_dvd_prime_iff_eq hq prime7] at hd
  rcases hd with e|e|e <;> subst q
  · exact ⟨1147,rem2x13,by decide,by decide +kernel⟩
  · exact ⟨2119,rem2x7,by decide,by decide +kernel⟩
  · exact ⟨2119,rem2x7,by decide,by decide +kernel⟩
theorem rem3x1 : ((2 : ℕ) : ZMod 561466804298419)^561466804298418 = ((1 : ℕ) : ZMod 561466804298419) := by
  have h0 : ((2 : ℕ) : ZMod 561466804298419)^130726 = ((520429715279028 : ℕ) : ZMod 561466804298419) := calcMod (k:=32) (by decide) (by decide +kernel)
  have h1 : ((2 : ℕ) : ZMod 561466804298419)^561466804298418 = ((1 : ℕ) : ZMod 561466804298419) := stepMod (t:=2909561522) (s:=1) h0 (by decide) (by decide +kernel)
  exact h1
theorem rem3x6840241 : ((2 : ℕ) : ZMod 561466804298419)^82082898 = ((510179231635570 : ℕ) : ZMod 561466804298419) := by
  have h0 : ((2 : ℕ) : ZMod 561466804298419)^82082898 = ((510179231635570 : ℕ) : ZMod 561466804298419) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem rem3x2549 : ((2 : ℕ) : ZMod 561466804298419)^220269440682 = ((225174262805509 : ℕ) : ZMod 561466804298419) := by
  have h0 : ((2 : ℕ) : ZMod 561466804298419)^51 = ((5932596491572 : ℕ) : ZMod 561466804298419) := calcMod (k:=32) (by decide) (by decide +kernel)
  have h1 : ((2 : ℕ) : ZMod 561466804298419)^220269440682 = ((225174262805509 : ℕ) : ZMod 561466804298419) := stepMod (t:=1226108586) (s:=225174262805509) h0 (by decide) (by decide +kernel)
  exact h1
theorem prime561466804298419 : Nat.Prime 561466804298419 := by
  apply pock (n:=561466804298419) (f:=17435774309) (a:=2) (by decide) (by decide) (by decide)
  · exact (rem3x1).trans Nat.cast_one
  intro q hq hd
  rw [show 17435774309 = 6840241*2549 by decide] at hd
  simp only [hq.dvd_mul,Nat.prime_dvd_prime_iff_eq hq prime6840241,Nat.prime_dvd_prime_iff_eq hq prime2549] at hd
  rcases hd with e|e <;> subst q
  · exact ⟨510179231635570,rem3x6840241,by decide,by decide +kernel⟩
  · exact ⟨225174262805509,rem3x2549,by decide,by decide +kernel⟩
end ProofChain

namespace ProofChain
open PrimeRun
theorem prime457 : Nat.Prime 457 := by decide +kernel
theorem prime131 : Nat.Prime 131 := by decide +kernel
theorem rem4x1 : ((2 : ℕ) : ZMod 482408287)^482408286 = ((1 : ℕ) : ZMod 482408287) := by
  have h0 : ((2 : ℕ) : ZMod 482408287)^482408286 = ((1 : ℕ) : ZMod 482408287) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem rem4x457 : ((2 : ℕ) : ZMod 482408287)^1055598 = ((436940972 : ℕ) : ZMod 482408287) := by
  have h0 : ((2 : ℕ) : ZMod 482408287)^1055598 = ((436940972 : ℕ) : ZMod 482408287) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem rem4x131 : ((2 : ℕ) : ZMod 482408287)^3682506 = ((404736409 : ℕ) : ZMod 482408287) := by
  have h0 : ((2 : ℕ) : ZMod 482408287)^3682506 = ((404736409 : ℕ) : ZMod 482408287) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem prime482408287 : Nat.Prime 482408287 := by
  apply pock (n:=482408287) (f:=59867) (a:=2) (by decide) (by decide) (by decide)
  · exact (rem4x1).trans Nat.cast_one
  intro q hq hd
  rw [show 59867 = 457*131 by decide] at hd
  simp only [hq.dvd_mul,Nat.prime_dvd_prime_iff_eq hq prime457,Nat.prime_dvd_prime_iff_eq hq prime131] at hd
  rcases hd with e|e <;> subst q
  · exact ⟨436940972,rem4x457,by decide,by decide +kernel⟩
  · exact ⟨404736409,rem4x131,by decide,by decide +kernel⟩
theorem rem5x1 : ((2 : ℕ) : ZMod 105081657443026567307203399327)^105081657443026567307203399326 = ((1 : ℕ) : ZMod 105081657443026567307203399327) := by
  have h0 : ((2 : ℕ) : ZMod 105081657443026567307203399327)^1 = ((2 : ℕ) : ZMod 105081657443026567307203399327) := calcMod (k:=32) (by decide) (by decide +kernel)
  have h1 : ((2 : ℕ) : ZMod 105081657443026567307203399327)^5696488064 = ((88978801759594322976251290936 : ℕ) : ZMod 105081657443026567307203399327) := stepMod (t:=1401520768) (s:=88978801759594322976251290936) h0 (by decide) (by decide +kernel)
  have h2 : ((2 : ℕ) : ZMod 105081657443026567307203399327)^24466229938675315889 = ((47206599228481897621371697630 : ℕ) : ZMod 105081657443026567307203399327) := stepMod (t:=1740960945) (s:=47206599228481897621371697630) h1 (by decide) (by decide +kernel)
  have h3 : ((2 : ℕ) : ZMod 105081657443026567307203399327)^105081657443026567307203399326 = ((1 : ℕ) : ZMod 105081657443026567307203399327) := stepMod (t:=1479233182) (s:=1) h2 (by decide) (by decide +kernel)
  exact h3
theorem rem5x482408287 : ((2 : ℕ) : ZMod 105081657443026567307203399327)^217827222862418545698 = ((83758895766681171806021988173 : ℕ) : ZMod 105081657443026567307203399327) := by
  have h0 : ((2 : ℕ) : ZMod 105081657443026567307203399327)^11 = ((2048 : ℕ) : ZMod 105081657443026567307203399327) := calcMod (k:=32) (by decide) (by decide +kernel)
  have h1 : ((2 : ℕ) : ZMod 105081657443026567307203399327)^50716852504 = ((14083045283600528614121158933 : ℕ) : ZMod 105081657443026567307203399327) := stepMod (t:=3472212248) (s:=14083045283600528614121158933) h0 (by decide) (by decide +kernel)
  have h2 : ((2 : ℕ) : ZMod 105081657443026567307203399327)^217827222862418545698 = ((83758895766681171806021988173 : ℕ) : ZMod 105081657443026567307203399327) := stepMod (t:=1682836514) (s:=83758895766681171806021988173) h1 (by decide) (by decide +kernel)
  exact h2
theorem rem5x6840241 : ((2 : ℕ) : ZMod 105081657443026567307203399327)^15362274142537750834686 = ((81786441246600449989531842339 : ℕ) : ZMod 105081657443026567307203399327) := by
  have h0 : ((2 : ℕ) : ZMod 105081657443026567307203399327)^832 = ((22103635460177311630631556802 : ℕ) : ZMod 105081657443026567307203399327) := calcMod (k:=32) (by decide) (by decide +kernel)
  have h1 : ((2 : ℕ) : ZMod 105081657443026567307203399327)^3576808176594 = ((101505852453280216518640482682 : ℕ) : ZMod 105081657443026567307203399327) := stepMod (t:=3395386322) (s:=101505852453280216518640482682) h0 (by decide) (by decide +kernel)
  have h2 : ((2 : ℕ) : ZMod 105081657443026567307203399327)^15362274142537750834686 = ((81786441246600449989531842339 : ℕ) : ZMod 105081657443026567307203399327) := stepMod (t:=1128164862) (s:=81786441246600449989531842339) h1 (by decide) (by decide +kernel)
  exact h2
theorem prime105081657443026567307203399327 : Nat.Prime 105081657443026567307203399327 := by
  apply pock (n:=105081657443026567307203399327) (f:=3299788943477167) (a:=2) (by decide) (by decide) (by decide)
  · exact (rem5x1).trans Nat.cast_one
  intro q hq hd
  rw [show 3299788943477167 = 482408287*6840241 by decide] at hd
  simp only [hq.dvd_mul,Nat.prime_dvd_prime_iff_eq hq prime482408287,Nat.prime_dvd_prime_iff_eq hq prime6840241] at hd
  rcases hd with e|e <;> subst q
  · exact ⟨83758895766681171806021988173,rem5x482408287,by decide,by decide +kernel⟩
  · exact ⟨81786441246600449989531842339,rem5x6840241,by decide,by decide +kernel⟩
end ProofChain

namespace ProofChain
open PrimeRun
theorem prime5 : Nat.Prime 5 := by decide +kernel
theorem rem6x1 : ((2 : ℕ) : ZMod 521)^520 = ((1 : ℕ) : ZMod 521) := by
  have h0 : ((2 : ℕ) : ZMod 521)^520 = ((1 : ℕ) : ZMod 521) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem rem6x13 : ((2 : ℕ) : ZMod 521)^40 = ((255 : ℕ) : ZMod 521) := by
  have h0 : ((2 : ℕ) : ZMod 521)^40 = ((255 : ℕ) : ZMod 521) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem rem6x5 : ((2 : ℕ) : ZMod 521)^104 = ((516 : ℕ) : ZMod 521) := by
  have h0 : ((2 : ℕ) : ZMod 521)^104 = ((516 : ℕ) : ZMod 521) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem prime521 : Nat.Prime 521 := by
  apply pock (n:=521) (f:=65) (a:=2) (by decide) (by decide) (by decide)
  · exact (rem6x1).trans Nat.cast_one
  intro q hq hd
  rw [show 65 = 13*5 by decide] at hd
  simp only [hq.dvd_mul,Nat.prime_dvd_prime_iff_eq hq prime13,Nat.prime_dvd_prime_iff_eq hq prime5] at hd
  rcases hd with e|e <;> subst q
  · exact ⟨255,rem6x13,by decide,by decide +kernel⟩
  · exact ⟨516,rem6x5,by decide,by decide +kernel⟩
theorem rem7x1 : ((2 : ℕ) : ZMod 18757)^18756 = ((1 : ℕ) : ZMod 18757) := by
  have h0 : ((2 : ℕ) : ZMod 18757)^18756 = ((1 : ℕ) : ZMod 18757) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem rem7x521 : ((2 : ℕ) : ZMod 18757)^36 = ((18546 : ℕ) : ZMod 18757) := by
  have h0 : ((2 : ℕ) : ZMod 18757)^36 = ((18546 : ℕ) : ZMod 18757) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem prime18757 : Nat.Prime 18757 := by
  apply pock (n:=18757) (f:=521) (a:=2) (by decide) (by decide) (by decide)
  · exact (rem7x1).trans Nat.cast_one
  intro q hq hd
  have e := (Nat.prime_dvd_prime_iff_eq hq prime521).mp hd
  subst q
  · exact ⟨18546,rem7x521,by decide,by decide +kernel⟩
theorem rem8x1 : ((2 : ℕ) : ZMod 1988243)^1988242 = ((1 : ℕ) : ZMod 1988243) := by
  have h0 : ((2 : ℕ) : ZMod 1988243)^1988242 = ((1 : ℕ) : ZMod 1988243) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem rem8x18757 : ((2 : ℕ) : ZMod 1988243)^106 = ((78823 : ℕ) : ZMod 1988243) := by
  have h0 : ((2 : ℕ) : ZMod 1988243)^106 = ((78823 : ℕ) : ZMod 1988243) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem prime1988243 : Nat.Prime 1988243 := by
  apply pock (n:=1988243) (f:=18757) (a:=2) (by decide) (by decide) (by decide)
  · exact (rem8x1).trans Nat.cast_one
  intro q hq hd
  have e := (Nat.prime_dvd_prime_iff_eq hq prime18757).mp hd
  subst q
  · exact ⟨78823,rem8x18757,by decide,by decide +kernel⟩
theorem rem9x1 : ((2 : ℕ) : ZMod 799273687)^799273686 = ((1 : ℕ) : ZMod 799273687) := by
  have h0 : ((2 : ℕ) : ZMod 799273687)^799273686 = ((1 : ℕ) : ZMod 799273687) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem rem9x1988243 : ((2 : ℕ) : ZMod 799273687)^402 = ((550292271 : ℕ) : ZMod 799273687) := by
  have h0 : ((2 : ℕ) : ZMod 799273687)^402 = ((550292271 : ℕ) : ZMod 799273687) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem prime799273687 : Nat.Prime 799273687 := by
  apply pock (n:=799273687) (f:=1988243) (a:=2) (by decide) (by decide) (by decide)
  · exact (rem9x1).trans Nat.cast_one
  intro q hq hd
  have e := (Nat.prime_dvd_prime_iff_eq hq prime1988243).mp hd
  subst q
  · exact ⟨550292271,rem9x1988243,by decide,by decide +kernel⟩
theorem prime41 : Nat.Prime 41 := by decide +kernel
theorem prime3 : Nat.Prime 3 := by decide +kernel
theorem rem10x1 : ((3 : ℕ) : ZMod 2953)^2952 = ((1 : ℕ) : ZMod 2953) := by
  have h0 : ((3 : ℕ) : ZMod 2953)^2952 = ((1 : ℕ) : ZMod 2953) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem rem10x41 : ((3 : ℕ) : ZMod 2953)^72 = ((37 : ℕ) : ZMod 2953) := by
  have h0 : ((3 : ℕ) : ZMod 2953)^72 = ((37 : ℕ) : ZMod 2953) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem rem10x3 : ((3 : ℕ) : ZMod 2953)^984 = ((800 : ℕ) : ZMod 2953) := by
  have h0 : ((3 : ℕ) : ZMod 2953)^984 = ((800 : ℕ) : ZMod 2953) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem prime2953 : Nat.Prime 2953 := by
  apply pock (n:=2953) (f:=369) (a:=3) (by decide) (by decide) (by decide)
  · exact (rem10x1).trans Nat.cast_one
  intro q hq hd
  rw [show 369 = 41*3*3 by decide] at hd
  simp only [hq.dvd_mul,or_assoc,Nat.prime_dvd_prime_iff_eq hq prime41,Nat.prime_dvd_prime_iff_eq hq prime3] at hd
  rcases hd with e|e|e <;> subst q
  · exact ⟨37,rem10x41,by decide,by decide +kernel⟩
  · exact ⟨800,rem10x3,by decide,by decide +kernel⟩
  · exact ⟨800,rem10x3,by decide,by decide +kernel⟩
theorem rem11x1 : ((2 : ℕ) : ZMod 35437)^35436 = ((1 : ℕ) : ZMod 35437) := by
  have h0 : ((2 : ℕ) : ZMod 35437)^35436 = ((1 : ℕ) : ZMod 35437) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem rem11x2953 : ((2 : ℕ) : ZMod 35437)^12 = ((4096 : ℕ) : ZMod 35437) := by
  have h0 : ((2 : ℕ) : ZMod 35437)^12 = ((4096 : ℕ) : ZMod 35437) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem prime35437 : Nat.Prime 35437 := by
  apply pock (n:=35437) (f:=2953) (a:=2) (by decide) (by decide) (by decide)
  · exact (rem11x1).trans Nat.cast_one
  intro q hq hd
  have e := (Nat.prime_dvd_prime_iff_eq hq prime2953).mp hd
  subst q
  · exact ⟨4096,rem11x2953,by decide,by decide +kernel⟩
theorem rem12x1 : ((2 : ℕ) : ZMod 2096405008266615564253)^2096405008266615564252 = ((1 : ℕ) : ZMod 2096405008266615564253) := by
  have h0 : ((2 : ℕ) : ZMod 2096405008266615564253)^113 = ((235668987742235772264 : ℕ) : ZMod 2096405008266615564253) := calcMod (k:=32) (by decide) (by decide +kernel)
  have h1 : ((2 : ℕ) : ZMod 2096405008266615564253)^488107327433 = ((946972703429625626305 : ℕ) : ZMod 2096405008266615564253) := stepMod (t:=2776022985) (s:=946972703429625626305) h0 (by decide) (by decide +kernel)
  have h2 : ((2 : ℕ) : ZMod 2096405008266615564253)^2096405008266615564252 = ((1 : ℕ) : ZMod 2096405008266615564253) := stepMod (t:=3916933084) (s:=1) h1 (by decide) (by decide +kernel)
  exact h2
theorem rem12x799273687 : ((2 : ℕ) : ZMod 2096405008266615564253)^2622887556996 = ((345539871564235695016 : ℕ) : ZMod 2096405008266615564253) := by
  have h0 : ((2 : ℕ) : ZMod 2096405008266615564253)^610 = ((191089048074273009509 : ℕ) : ZMod 2096405008266615564253) := calcMod (k:=32) (by decide) (by decide +kernel)
  have h1 : ((2 : ℕ) : ZMod 2096405008266615564253)^2622887556996 = ((345539871564235695016 : ℕ) : ZMod 2096405008266615564253) := stepMod (t:=2957506436) (s:=345539871564235695016) h0 (by decide) (by decide +kernel)
  exact h1
theorem rem12x35437 : ((2 : ℕ) : ZMod 2096405008266615564253)^59158647974337996 = ((1824090457375579506068 : ℕ) : ZMod 2096405008266615564253) := by
  have h0 : ((2 : ℕ) : ZMod 2096405008266615564253)^13773946 = ((1611783899386367674487 : ℕ) : ZMod 2096405008266615564253) := calcMod (k:=32) (by decide) (by decide +kernel)
  have h1 : ((2 : ℕ) : ZMod 2096405008266615564253)^59158647974337996 = ((1824090457375579506068 : ℕ) : ZMod 2096405008266615564253) := stepMod (t:=367467980) (s:=1824090457375579506068) h0 (by decide) (by decide +kernel)
  exact h1
theorem prime2096405008266615564253 : Nat.Prime 2096405008266615564253 := by
  apply pock (n:=2096405008266615564253) (f:=28323861646219) (a:=2) (by decide) (by decide) (by decide)
  · exact (rem12x1).trans Nat.cast_one
  intro q hq hd
  rw [show 28323861646219 = 799273687*35437 by decide] at hd
  simp only [hq.dvd_mul,Nat.prime_dvd_prime_iff_eq hq prime799273687,Nat.prime_dvd_prime_iff_eq hq prime35437] at hd
  rcases hd with e|e <;> subst q
  · exact ⟨345539871564235695016,rem12x799273687,by decide,by decide +kernel⟩
  · exact ⟨1824090457375579506068,rem12x35437,by decide,by decide +kernel⟩
theorem rem13x1 : ((2 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419)^3680718243657860257199487271578931726319598647790475817418 = ((1 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419) := by
  have h0 : ((2 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419)^2518449620 = ((1404599038768162735899958953487093742700761750625865554336 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419) := calcMod (k:=32) (by decide) (by decide +kernel)
  have h1 : ((2 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419)^10816658755970866743 = ((1691841871679707129550252263733862296744980952512582050658 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419) := stepMod (t:=1447239223) (s:=1691841871679707129550252263733862296744980952512582050658) h0 (by decide) (by decide +kernel)
  have h2 : ((2 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419)^46457195608886917393610090146 = ((861017372724638159424154787528776994979063517919888012471 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419) := stepMod (t:=3651053218) (s:=861017372724638159424154787528776994979063517919888012471) h1 (by decide) (by decide +kernel)
  have h3 : ((2 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419)^199532135804044117167808896554165338454 = ((501953589698165643180236484790881927291945389462139163243 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419) := stepMod (t:=1483473238) (s:=501953589698165643180236484790881927291945389462139163243) h2 (by decide) (by decide +kernel)
  have h4 : ((2 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419)^856983997779400147776931354677987221237178577061 = ((680901293171615370612087021664803884632686882531880821307 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419) := stepMod (t:=477376677) (s:=680901293171615370612087021664803884632686882531880821307) h3 (by decide) (by decide +kernel)
  have h5 : ((2 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419)^3680718243657860257199487271578931726319598647790475817418 = ((1 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419) := stepMod (t:=1665020362) (s:=1) h4 (by decide) (by decide +kernel)
  exact h5
theorem rem13x2096405008266615564253 : ((2 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419)^1755728606420957225705802359924052306 = ((2689636648874446389699947945242471441144021362120868708754 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419) := by
  have h0 : ((2 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419)^22160410 = ((1318481847469078846661139134518302120042816121390215060643 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419) := calcMod (k:=32) (by decide) (by decide +kernel)
  have h1 : ((2 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419)^95178238468827449 = ((2367515648091258670509735744709151727761524223837626660165 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419) := stepMod (t:=2252876089) (s:=2367515648091258670509735744709151727761524223837626660165) h0 (by decide) (by decide +kernel)
  have h2 : ((2 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419)^408787421514503011877136854 = ((1202230882406053447457653339140797146998049305297739930944 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419) := stepMod (t:=2955028950) (s:=1202230882406053447457653339140797146998049305297739930944) h1 (by decide) (by decide +kernel)
  have h3 : ((2 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419)^1755728606420957225705802359924052306 = ((2689636648874446389699947945242471441144021362120868708754 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419) := stepMod (t:=1877725522) (s:=2689636648874446389699947945242471441144021362120868708754) h2 (by decide) (by decide +kernel)
  exact h3
theorem rem13x482408287 : ((2 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419)^7629881871531490206758175511149400562266043012214 = ((2344130016755459145789474291081352439085372262534939351018 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419) := by
  have h0 : ((2 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419)^5 = ((32 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419) := calcMod (k:=32) (by decide) (by decide +kernel)
  have h1 : ((2 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419)^22422207593 = ((1427527960456005750802978617685798348454694477526602368576 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419) := stepMod (t:=947371113) (s:=1427527960456005750802978617685798348454694477526602368576) h0 (by decide) (by decide +kernel)
  have h2 : ((2 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419)^96302648318491505088 = ((2985687448082205689724769574484732313549809529686320228017 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419) := stepMod (t:=2433626560) (s:=2985687448082205689724769574484732313549809529686320228017) h1 (by decide) (by decide +kernel)
  have h3 : ((2 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419)^413616725046110406407278191210 = ((1550359439978950061167420346563495771868122517208903481094 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419) := stepMod (t:=500589162) (s:=1550359439978950061167420346563495771868122517208903481094) h2 (by decide) (by decide +kernel)
  have h4 : ((2 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419)^1776470307151668287524528687621792909285 = ((1841016780712292402659980600222530467818651672766127967652 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419) := stepMod (t:=808241125) (s:=1841016780712292402659980600222530467818651672766127967652) h3 (by decide) (by decide +kernel)
  have h5 : ((2 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419)^7629881871531490206758175511149400562266043012214 = ((2344130016755459145789474291081352439085372262534939351018 : ℕ) : ZMod 3680718243657860257199487271578931726319598647790475817419) := stepMod (t:=2273268854) (s:=2344130016755459145789474291081352439085372262534939351018) h4 (by decide) (by decide +kernel)
  exact h5
theorem prime3680718243657860257199487271578931726319598647790475817419 : Nat.Prime 3680718243657860257199487271578931726319598647790475817419 := by
  apply pock (n:=3680718243657860257199487271578931726319598647790475817419) (f:=1011323148896118853638828164611) (a:=2) (by decide) (by decide) (by decide)
  · exact (rem13x1).trans Nat.cast_one
  intro q hq hd
  rw [show 1011323148896118853638828164611 = 2096405008266615564253*482408287 by decide] at hd
  simp only [hq.dvd_mul,Nat.prime_dvd_prime_iff_eq hq prime2096405008266615564253,Nat.prime_dvd_prime_iff_eq hq prime482408287] at hd
  rcases hd with e|e <;> subst q
  · exact ⟨2689636648874446389699947945242471441144021362120868708754,rem13x2096405008266615564253,by decide,by decide +kernel⟩
  · exact ⟨2344130016755459145789474291081352439085372262534939351018,rem13x482408287,by decide,by decide +kernel⟩
end ProofChain

namespace ProofChain
open PrimeRun
theorem prime59 : Nat.Prime 59 := by decide +kernel
theorem prime17 : Nat.Prime 17 := by decide +kernel
theorem rem14x1 : ((2 : ℕ) : ZMod 4013)^4012 = ((1 : ℕ) : ZMod 4013) := by
  have h0 : ((2 : ℕ) : ZMod 4013)^4012 = ((1 : ℕ) : ZMod 4013) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem rem14x59 : ((2 : ℕ) : ZMod 4013)^68 = ((3466 : ℕ) : ZMod 4013) := by
  have h0 : ((2 : ℕ) : ZMod 4013)^68 = ((3466 : ℕ) : ZMod 4013) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem rem14x17 : ((2 : ℕ) : ZMod 4013)^236 = ((4003 : ℕ) : ZMod 4013) := by
  have h0 : ((2 : ℕ) : ZMod 4013)^236 = ((4003 : ℕ) : ZMod 4013) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem prime4013 : Nat.Prime 4013 := by
  apply pock (n:=4013) (f:=1003) (a:=2) (by decide) (by decide) (by decide)
  · exact (rem14x1).trans Nat.cast_one
  intro q hq hd
  rw [show 1003 = 59*17 by decide] at hd
  simp only [hq.dvd_mul,Nat.prime_dvd_prime_iff_eq hq prime59,Nat.prime_dvd_prime_iff_eq hq prime17] at hd
  rcases hd with e|e <;> subst q
  · exact ⟨3466,rem14x59,by decide,by decide +kernel⟩
  · exact ⟨4003,rem14x17,by decide,by decide +kernel⟩
theorem rem15x1 : ((2 : ℕ) : ZMod 224729)^224728 = ((1 : ℕ) : ZMod 224729) := by
  have h0 : ((2 : ℕ) : ZMod 224729)^224728 = ((1 : ℕ) : ZMod 224729) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem rem15x4013 : ((2 : ℕ) : ZMod 224729)^56 = ((50987 : ℕ) : ZMod 224729) := by
  have h0 : ((2 : ℕ) : ZMod 224729)^56 = ((50987 : ℕ) : ZMod 224729) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem prime224729 : Nat.Prime 224729 := by
  apply pock (n:=224729) (f:=4013) (a:=2) (by decide) (by decide) (by decide)
  · exact (rem15x1).trans Nat.cast_one
  intro q hq hd
  have e := (Nat.prime_dvd_prime_iff_eq hq prime4013).mp hd
  subst q
  · exact ⟨50987,rem15x4013,by decide,by decide +kernel⟩
theorem rem16x1 : ((2 : ℕ) : ZMod 449459)^449458 = ((1 : ℕ) : ZMod 449459) := by
  have h0 : ((2 : ℕ) : ZMod 449459)^449458 = ((1 : ℕ) : ZMod 449459) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem rem16x224729 : ((2 : ℕ) : ZMod 449459)^2 = ((4 : ℕ) : ZMod 449459) := by
  have h0 : ((2 : ℕ) : ZMod 449459)^2 = ((4 : ℕ) : ZMod 449459) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem prime449459 : Nat.Prime 449459 := by
  apply pock (n:=449459) (f:=224729) (a:=2) (by decide) (by decide) (by decide)
  · exact (rem16x1).trans Nat.cast_one
  intro q hq hd
  have e := (Nat.prime_dvd_prime_iff_eq hq prime224729).mp hd
  subst q
  · exact ⟨4,rem16x224729,by decide,by decide +kernel⟩
theorem prime151 : Nat.Prime 151 := by decide +kernel
theorem rem17x1 : ((2 : ℕ) : ZMod 2417)^2416 = ((1 : ℕ) : ZMod 2417) := by
  have h0 : ((2 : ℕ) : ZMod 2417)^2416 = ((1 : ℕ) : ZMod 2417) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem rem17x151 : ((2 : ℕ) : ZMod 2417)^16 = ((277 : ℕ) : ZMod 2417) := by
  have h0 : ((2 : ℕ) : ZMod 2417)^16 = ((277 : ℕ) : ZMod 2417) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem prime2417 : Nat.Prime 2417 := by
  apply pock (n:=2417) (f:=151) (a:=2) (by decide) (by decide) (by decide)
  · exact (rem17x1).trans Nat.cast_one
  intro q hq hd
  have e := (Nat.prime_dvd_prime_iff_eq hq prime151).mp hd
  subst q
  · exact ⟨277,rem17x151,by decide,by decide +kernel⟩
theorem rem18x1 : ((2 : ℕ) : ZMod 4873332019859)^4873332019858 = ((1 : ℕ) : ZMod 4873332019859) := by
  have h0 : ((2 : ℕ) : ZMod 4873332019859)^1134 = ((565043863724 : ℕ) : ZMod 4873332019859) := calcMod (k:=32) (by decide) (by decide +kernel)
  have h1 : ((2 : ℕ) : ZMod 4873332019859)^4873332019858 = ((1 : ℕ) : ZMod 4873332019859) := stepMod (t:=2839106194) (s:=1) h0 (by decide) (by decide +kernel)
  exact h1
theorem rem18x449459 : ((2 : ℕ) : ZMod 4873332019859)^10842662 = ((3162755474840 : ℕ) : ZMod 4873332019859) := by
  have h0 : ((2 : ℕ) : ZMod 4873332019859)^10842662 = ((3162755474840 : ℕ) : ZMod 4873332019859) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem rem18x2417 : ((2 : ℕ) : ZMod 4873332019859)^2016273074 = ((754748715459 : ℕ) : ZMod 4873332019859) := by
  have h0 : ((2 : ℕ) : ZMod 4873332019859)^2016273074 = ((754748715459 : ℕ) : ZMod 4873332019859) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem prime4873332019859 : Nat.Prime 4873332019859 := by
  apply pock (n:=4873332019859) (f:=1086342403) (a:=2) (by decide) (by decide) (by decide)
  · exact (rem18x1).trans Nat.cast_one
  intro q hq hd
  rw [show 1086342403 = 449459*2417 by decide] at hd
  simp only [hq.dvd_mul,Nat.prime_dvd_prime_iff_eq hq prime449459,Nat.prime_dvd_prime_iff_eq hq prime2417] at hd
  rcases hd with e|e <;> subst q
  · exact ⟨3162755474840,rem18x449459,by decide,by decide +kernel⟩
  · exact ⟨754748715459,rem18x2417,by decide,by decide +kernel⟩
theorem prime433 : Nat.Prime 433 := by decide +kernel
theorem prime269 : Nat.Prime 269 := by decide +kernel
theorem rem19x1 : ((2 : ℕ) : ZMod 11184820403)^11184820402 = ((1 : ℕ) : ZMod 11184820403) := by
  have h0 : ((2 : ℕ) : ZMod 11184820403)^2 = ((4 : ℕ) : ZMod 11184820403) := calcMod (k:=32) (by decide) (by decide +kernel)
  have h1 : ((2 : ℕ) : ZMod 11184820403)^11184820402 = ((1 : ℕ) : ZMod 11184820403) := stepMod (t:=2594885810) (s:=1) h0 (by decide) (by decide +kernel)
  exact h1
theorem rem19x433 : ((2 : ℕ) : ZMod 11184820403)^25830994 = ((9136821563 : ℕ) : ZMod 11184820403) := by
  have h0 : ((2 : ℕ) : ZMod 11184820403)^25830994 = ((9136821563 : ℕ) : ZMod 11184820403) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem rem19x269 : ((2 : ℕ) : ZMod 11184820403)^41579258 = ((8475919815 : ℕ) : ZMod 11184820403) := by
  have h0 : ((2 : ℕ) : ZMod 11184820403)^41579258 = ((8475919815 : ℕ) : ZMod 11184820403) := calcMod (k:=32) (by decide) (by decide +kernel)
  exact h0
theorem prime11184820403 : Nat.Prime 11184820403 := by
  apply pock (n:=11184820403) (f:=116477) (a:=2) (by decide) (by decide) (by decide)
  · exact (rem19x1).trans Nat.cast_one
  intro q hq hd
  rw [show 116477 = 433*269 by decide] at hd
  simp only [hq.dvd_mul,Nat.prime_dvd_prime_iff_eq hq prime433,Nat.prime_dvd_prime_iff_eq hq prime269] at hd
  rcases hd with e|e <;> subst q
  · exact ⟨9136821563,rem19x433,by decide,by decide +kernel⟩
  · exact ⟨8475919815,rem19x269,by decide,by decide +kernel⟩
theorem rem20x1 : ((2 : ℕ) : ZMod 1088305908662982621605272299288222763)^1088305908662982621605272299288222762 = ((1 : ℕ) : ZMod 1088305908662982621605272299288222763) := by
  have h0 : ((2 : ℕ) : ZMod 1088305908662982621605272299288222763)^13736351 = ((380109239319783119176931312484492902 : ℕ) : ZMod 1088305908662982621605272299288222763) := calcMod (k:=32) (by decide) (by decide +kernel)
  have h1 : ((2 : ℕ) : ZMod 1088305908662982621605272299288222763)^58997181525060835 = ((1073292743003779369204773165040618822 : ℕ) : ZMod 1088305908662982621605272299288222763) := stepMod (t:=3213683939) (s:=1073292743003779369204773165040618822) h0 (by decide) (by decide +kernel)
  have h2 : ((2 : ℕ) : ZMod 1088305908662982621605272299288222763)^253390965206311694720124895 = ((200817868231765669333377583116702798 : ℕ) : ZMod 1088305908662982621605272299288222763) := stepMod (t:=3984672735) (s:=200817868231765669333377583116702798) h1 (by decide) (by decide +kernel)
  have h3 : ((2 : ℕ) : ZMod 1088305908662982621605272299288222763)^1088305908662982621605272299288222762 = ((1 : ℕ) : ZMod 1088305908662982621605272299288222763) := stepMod (t:=2227788842) (s:=1) h2 (by decide) (by decide +kernel)
  exact h3
theorem rem20x4873332019859 : ((2 : ℕ) : ZMod 1088305908662982621605272299288222763)^223318646098418418596718 = ((369181471643729186784320560560429156 : ℕ) : ZMod 1088305908662982621605272299288222763) := by
  have h0 : ((2 : ℕ) : ZMod 1088305908662982621605272299288222763)^12106 = ((575054890950117035491315455713643919 : ℕ) : ZMod 1088305908662982621605272299288222763) := calcMod (k:=32) (by decide) (by decide +kernel)
  have h1 : ((2 : ℕ) : ZMod 1088305908662982621605272299288222763)^51995424111005 = ((529344714283778295318233217043564283 : ℕ) : ZMod 1088305908662982621605272299288222763) := stepMod (t:=550025629) (s:=529344714283778295318233217043564283) h0 (by decide) (by decide +kernel)
  have h2 : ((2 : ℕ) : ZMod 1088305908662982621605272299288222763)^223318646098418418596718 = ((369181471643729186784320560560429156 : ℕ) : ZMod 1088305908662982621605272299288222763) := stepMod (t:=2069904238) (s:=369181471643729186784320560560429156) h1 (by decide) (by decide +kernel)
  exact h2
theorem rem20x11184820403 : ((2 : ℕ) : ZMod 1088305908662982621605272299288222763)^97302045938178540961707054 = ((615521644284563441450356207072095277 : ℕ) : ZMod 1088305908662982621605272299288222763) := by
  have h0 : ((2 : ℕ) : ZMod 1088305908662982621605272299288222763)^5274754 = ((24759693807504293510772873814269465 : ℕ) : ZMod 1088305908662982621605272299288222763) := calcMod (k:=32) (by decide) (by decide +kernel)
  have h1 : ((2 : ℕ) : ZMod 1088305908662982621605272299288222763)^22654897984624500 = ((286662793094525413472404802425265030 : ℕ) : ZMod 1088305908662982621605272299288222763) := stepMod (t:=2060179316) (s:=286662793094525413472404802425265030) h0 (by decide) (by decide +kernel)
  have h2 : ((2 : ℕ) : ZMod 1088305908662982621605272299288222763)^97302045938178540961707054 = ((615521644284563441450356207072095277 : ℕ) : ZMod 1088305908662982621605272299288222763) := stepMod (t:=2621355054) (s:=615521644284563441450356207072095277) h1 (by decide) (by decide +kernel)
  exact h2
theorem prime1088305908662982621605272299288222763 : Nat.Prime 1088305908662982621605272299288222763 := by
  apply pock (n:=1088305908662982621605272299288222763) (f:=54507343406312144383177) (a:=2) (by decide) (by decide) (by decide)
  · exact (rem20x1).trans Nat.cast_one
  intro q hq hd
  rw [show 54507343406312144383177 = 4873332019859*11184820403 by decide] at hd
  simp only [hq.dvd_mul,Nat.prime_dvd_prime_iff_eq hq prime4873332019859,Nat.prime_dvd_prime_iff_eq hq prime11184820403] at hd
  rcases hd with e|e <;> subst q
  · exact ⟨369181471643729186784320560560429156,rem20x4873332019859,by decide,by decide +kernel⟩
  · exact ⟨615521644284563441450356207072095277,rem20x11184820403,by decide,by decide +kernel⟩
theorem rem21x1 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546326 = ((1 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := by
  have h0 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^492249653 = ((2102534055120391398083603554763357057506566967669715020000141077795362418221792398058565271001149130356318002571463 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := calcMod (k:=32) (by decide) (by decide +kernel)
  have h1 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^2114196163391795409 = ((1468216779938276565455481115240543096379644756284461384739313511968193761921719475818384076085348779459013425189803 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=2289447121) (s:=1468216779938276565455481115240543096379644756284461384739313511968193761921719475818384076085348779459013425189803) h0 (by decide) (by decide +kernel)
  have h2 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^9080403379096433718653949858 = ((2006803321065813704312552095450204724272492161016197102627082640280704978272205093063538101629984161863313642598654 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=2276005794) (s:=2006803321065813704312552095450204724272492161016197102627082640280704978272205093063538101629984161863313642598654) h1 (by decide) (by decide +kernel)
  have h3 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^39000035547707072851850379781935815732 = ((2108363372300191305059307947848950901485164130327634867679223546454629452867099008934820956860336681515229525409205 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=601971764) (s:=2108363372300191305059307947848950901485164130327634867679223546454629452867099008934820956860336681515229525409205) h2 (by decide) (by decide +kernel)
  have h4 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^167503877220239325686586834248593940142656182405 = ((1408355894790008897683902233687549165773838659630073264407281691962184839301851925060514710237192560117590462050128 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=2633881733) (s:=1408355894790008897683902233687549165773838659630073264407281691962184839301851925060514710237192560117590462050128) h3 (by decide) (by decide +kernel)
  have h5 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^719423674614127293116983198961883706896489878003475755450 = ((1729509569581955165344164385887683133660899605303335640326849725723153034272576513168615449499852931050054648739046 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=1790128570) (s:=1729509569581955165344164385887683133660899605303335640326849725723153034272576513168615449499852931050054648739046) h4 (by decide) (by decide +kernel)
  have h6 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^3089901154435822143518448741722751671675673683219958143987002955148 = ((3902244573304667370530624200779417920607408538580686533942235071178974249033254742270299675561412833634604986708843 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=359191948) (s:=3902244573304667370530624200779417920607408538580686533942235071178974249033254742270299675561412833634604986708843) h5 (by decide) (by decide +kernel)
  have h7 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^13271024406174501437284355718351569128976347988197584202913036741418115787718 = ((1297834612501860957719150571776307764873517522811589386249647665005586866913161947450876462033575588836995886162808 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=2100947910) (s:=1297834612501860957719150571776307764873517522811589386249647665005586866913161947450876462033575588836995886162808) h6 (by decide) (by decide +kernel)
  have h8 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^56998615808937304142241302862750576439236620566824018137717720736437215970190820355373 = ((3578683289014482345381663188109299958525505661932231877710545520698554096469250065328681201910697421134435947956974 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=731884845) (s:=3578683289014482345381663188109299958525505661932231877710545520698554096469250065328681201910697421134435947956974) h7 (by decide) (by decide +kernel)
  have h9 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^244807190816654305805331727935944902411669416540070140488808434642658878149258484305741548246958 = ((3095100521247194953068829059080286822704364021512151068976919913557184467842054937476171169630785909025169653062998 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=3415365550) (s:=3095100521247194953068829059080286822704364021512151068976919913557184467842054937476171169630785909025169653062998) h8 (by decide) (by decide +kernel)
  have h10 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^1051438878383161775571482713916052938716031672803002726945557680799173328135114196743689214749093670456827 = ((3648741495444467013555223628585397324689199805121465587330257797886436550826050603789679085575862020051856061065480 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=2928971259) (s:=3648741495444467013555223628585397324689199805121465587330257797886436550826050603789679085575862020051856061065480) h9 (by decide) (by decide +kernel)
  have h11 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546326 = ((1 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=2221616534) (s:=1) h10 (by decide) (by decide +kernel)
  exact h11
theorem rem21x1088305908662982621605272299288222763 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^4149472644090041024842652567617140221144036313939679699092660607089888453361602 = ((480011343956658238497511412414210176950696974879022155940355678053687727910237245691005784124594072383399046233828 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := by
  have h0 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^35 = ((34359738368 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := calcMod (k:=32) (by decide) (by decide +kernel)
  have h1 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^153912494535 = ((2013824014824657278975610231752716787901398455378496802672217063420597883368947769289587364733085514487347120801802 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=3588639175) (s:=2013824014824657278975610231752716787901398455378496802672217063420597883368947769289587364733085514487347120801802) h0 (by decide) (by decide +kernel)
  have h2 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^661049130476523341251 = ((4241170768732942429783760870807240522950640900460431783929486444118479424722974615958923933675991405980343127443242 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=2919613891) (s:=4241170768732942429783760870807240522950640900460431783929486444118479424722974615958923933675991405980343127443242) h1 (by decide) (by decide +kernel)
  have h3 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^2839184396445904646455305401833 = ((773673857053873682669827026952262116255908409459358380475790182727714220194106720834597816889349827560516703724231 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=1612674537) (s:=773673857053873682669827026952262116255908409459358380475790182727714220194106720834597816889349827560516703724231) h2 (by decide) (by decide +kernel)
  have h4 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^12194204130048659089659979026566883397938 = ((1112974760576801547858424951365197498415826682798184657914264967026252012321040966792303309657834610576012175501836 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=2009944370) (s:=1112974760576801547858424951365197498415826682798184657914264967026252012321040966792303309657834610576012175501836) h3 (by decide) (by decide +kernel)
  have h5 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^52373707939307121678742741679150679350791384765117 = ((3236471284107892481600331595299725610986238626105612344491682656232831989500197004928480870507994322310899792241062 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=2320929469) (s:=3236471284107892481600331595299725610986238626105612344491682656232831989500197004928480870507994322310899792241062) h4 (by decide) (by decide +kernel)
  have h6 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^224943362769579640510092693909328292867831509284732763650781 = ((4274479855708338796274878021853388249525516417404765451972005064256288171704635634128861013512456986873416049172280 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=2607037149) (s:=4274479855708338796274878021853388249525516417404765451972005064256288171704635634128861013512456986873416049172280) h5 (by decide) (by decide +kernel)
  have h7 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^966124386547608539658284878269103407194846382816247571979803174522213 = ((2224236997201068340836992920143245441231980727333315624993638938639400294610314600245016063016423986014823042682829 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=1214664037) (s:=2224236997201068340836992920143245441231980727333315624993638938639400294610314600245016063016423986014823042682829) h6 (by decide) (by decide +kernel)
  have h8 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^4149472644090041024842652567617140221144036313939679699092660607089888453361602 = ((480011343956658238497511412414210176950696974879022155940355678053687727910237245691005784124594072383399046233828 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=3192815554) (s:=480011343956658238497511412414210176950696974879022155940355678053687727910237245691005784124594072383399046233828) h7 (by decide) (by decide +kernel)
  exact h8
theorem rem21x2096405008266615564253 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^2154114104188536090256867859047244797099677135967479259780463054307688269959488693354703340942 = ((3000705484133568711134156873186894278783813618479952389809285446313867992183144659936047623163149598228624550274386 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := by
  have h0 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^4331416 = ((1637438928180389339950471693771322106421080724046875075181114621499957028138822800816609221689884133690874508034637 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := calcMod (k:=32) (by decide) (by decide +kernel)
  have h1 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^18603292490678473 = ((3587840954390736913796875549955480340868974260043610327945752298557316256391608406584679449236826815981058062497618 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=2425307337) (s:=3587840954390736913796875549955480340868974260043610327945752298557316256391608406584679449236826815981058062497618) h0 (by decide) (by decide +kernel)
  have h2 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^79900532845386429280032883 = ((1573702532941986521884617178174764215915060368409572501534489684495796370038926047294160271331687548130367453126685 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=2893813875) (s:=1573702532941986521884617178174764215915060368409572501534489684495796370038926047294160271331687548130367453126685) h1 (by decide) (by decide +kernel)
  have h3 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^343170175503908538239958061306125662 = ((452183926082833441830947715723857353679436304478496902543103782232240908086560750268711544398899790107666734678323 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=3016531294) (s:=452183926082833441830947715723857353679436304478496902543103782232240908086560750268711544398899790107666734678323) h2 (by decide) (by decide +kernel)
  have h4 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^1473904680751867491915785273721372766805020831 = ((1237762143666724078163194144032018620782947099997175426469581751350560886711578711283251471646916751965583570953698 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=4048670879) (s:=1237762143666724078163194144032018620782947099997175426469581751350560886711578711283251471646916751965583570953698) h3 (by decide) (by decide +kernel)
  have h5 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^6330372401250591568703842136791704249652598878234962971 = ((2137460509624526819712517106341489022635842964910130072999996050490756297384629245605487030175880120594900625359049 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=491219995) (s:=2137460509624526819712517106341489022635842964910130072999996050490756297384629245605487030175880120594900625359049) h4 (by decide) (by decide +kernel)
  have h6 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^27188742434872280288236339087067128116362131543425452165579607332 = ((900646170491745331290531751809505590798375800134429052439080764997723618198011885147849214506645607667927305849645 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=1363610916) (s:=900646170491745331290531751809505590798375800134429052439080764997723618198011885147849214506645607667927305849645) h5 (by decide) (by decide +kernel)
  have h7 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^116774759577143853774920529897719811816417437471862320865176790378312067571 = ((1290685814049320369322489146115700924778095868580621530459332009010703411712553344067998233427621146369179545911550 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=2850253299) (s:=1290685814049320369322489146115700924778095868580621530459332009010703411712553344067998233427621146369179545911550) h6 (by decide) (by decide +kernel)
  have h8 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^501543773382095641050689820909696816722787249825773588330592739933097797902181906009 = ((3663429183022943134296900351554923841909235952640471260432922518772810760983098310156423559673812139326188576030531 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=2594747993) (s:=3663429183022943134296900351554923841909235952640471260432922518772810760983098310156423559673812139326188576030531) h7 (by decide) (by decide +kernel)
  have h9 : ((2 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327)^2154114104188536090256867859047244797099677135967479259780463054307688269959488693354703340942 = ((3000705484133568711134156873186894278783813618479952389809285446313867992183144659936047623163149598228624550274386 : ℕ) : ZMod 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) := stepMod (t:=3102459278) (s:=3000705484133568711134156873186894278783813618479952389809285446313867992183144659936047623163149598228624550274386) h8 (by decide) (by decide +kernel)
  exact h9
theorem prime4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 : Nat.Prime 4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327 := by
  apply pock (n:=4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327) (f:=2281529957447226646068316839904727898487237306234803691039) (a:=2) (by decide) (by decide) (by decide)
  · exact (rem21x1).trans Nat.cast_one
  intro q hq hd
  rw [show 2281529957447226646068316839904727898487237306234803691039 = 1088305908662982621605272299288222763*2096405008266615564253 by decide] at hd
  simp only [hq.dvd_mul,Nat.prime_dvd_prime_iff_eq hq prime1088305908662982621605272299288222763,Nat.prime_dvd_prime_iff_eq hq prime2096405008266615564253] at hd
  rcases hd with e|e <;> subst q
  · exact ⟨480011343956658238497511412414210176950696974879022155940355678053687727910237245691005784124594072383399046233828,rem21x1088305908662982621605272299288222763,by decide,by decide +kernel⟩
  · exact ⟨3000705484133568711134156873186894278783813618479952389809285446313867992183144659936047623163149598228624550274386,rem21x2096405008266615564253,by decide,by decide +kernel⟩
end ProofChain
