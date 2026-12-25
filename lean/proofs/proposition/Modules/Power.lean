import Mathlib.NumberTheory.LucasPrimality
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
