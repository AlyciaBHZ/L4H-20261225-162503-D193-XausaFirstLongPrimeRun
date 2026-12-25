import Cover
import Mathlib.Data.Nat.ModEq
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
