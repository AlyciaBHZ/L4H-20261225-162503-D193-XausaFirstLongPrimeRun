import Certificate3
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
