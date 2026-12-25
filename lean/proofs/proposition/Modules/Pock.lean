import Power
import Mathlib.FieldTheory.Finite.Basic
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
