import Masks
import Mathlib.Tactic.IntervalCases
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
