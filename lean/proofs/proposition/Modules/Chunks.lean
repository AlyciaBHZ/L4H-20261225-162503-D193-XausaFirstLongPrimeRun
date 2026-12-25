import Low
namespace Chains
def window (o m : ℕ) := ∀ i, 32 ≤ o+i → m.testBit i = true → ¬Good (o+i)
theorem takeExtra (o : ℕ) {m : ℕ} (h : Sound m) : window o (m >>> o) := by
  intro i hi a
  apply h _ hi
  rw [Nat.testBit_shiftRight] at a
  simpa [Nat.add_comm] using a
theorem combine {o a b : ℕ} (h : window o a) (g : window o b) :
    window o (a ||| b) := by
  intro i hi e
  rw [Nat.testBit_or,Bool.or_eq_true] at e
  exact e.elim (h i hi) (g i hi)
def rot (p o m : ℕ) := (m ||| (m <<< p)) >>> (o%p)
theorem rotate {p o m i : ℕ} (a : (rot p o m).testBit i = true) :
    ∃ j, m.testBit j = true ∧ o+i ≡ j [MOD p] := by
  rw [rot,Nat.testBit_shiftRight,Nat.testBit_or,Bool.or_eq_true] at a
  have z : o+i ≡ o%p+i [MOD p] := (Nat.mod_modEq o p).symm.add_right _
  rcases a with a|a
  · exact ⟨_,a,by simpa [Nat.add_comm] using z⟩
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at a
  refine ⟨_,a.2,z.trans ?_⟩
  have e := Nat.sub_add_cancel a.1
  conv => lhs; rw [← e]
  unfold Nat.ModEq
  simp
theorem primeWindow {p : ℕ} {l : List ℕ} (n o : ℕ) (a : 2 ≤ p) (b : p ≤ 3000)
    (h : l.all (blocked p) = true) :
    window o (repeatMask p (rot p o (pattern l)) n) := by
  intro i ht bit g
  obtain ⟨r,u,v⟩ := repeatGood bit
  obtain ⟨y,hy,eq⟩ := rotate u
  have ve := (v.add_left o).trans eq
  have z := List.all_eq_true.mp h y (patternMem hy)
  obtain ⟨j,zj,e⟩ := List.any_eq_true.mp z
  have dvd : p ∣ candidate (o+i) j := by
    rw [Nat.dvd_iff_mod_eq_zero,show candidate (o+i) j % p = candidate y j % p from residue ve j]
    exact Nat.dvd_iff_mod_eq_zero.mp (of_decide_eq_true e)
  exact Nat.not_prime_of_dvd_of_lt dvd a (b.trans_lt (bound (o+i) j ht)) (g j (List.mem_range.mp zj))
theorem finishWindow {o n m : ℕ} (a : window o m)
    (b : m % 2^n == 2^n-1) (t : ℕ) (ht : 32 ≤ t) (lo : o ≤ t) (hi : t < o+n) :
    ¬Good t := by
  have v := congrArg (fun z : ℕ => z.testBit (t-o)) (eq_of_beq b)
  rw [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,
    decide_eq_true (show t-o < n by omega)] at v
  have r := a (t-o) (by omega) (by simpa using v)
  rwa [Nat.add_sub_of_le lo] at r
end Chains
