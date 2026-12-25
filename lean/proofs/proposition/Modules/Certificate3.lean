import Pock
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
