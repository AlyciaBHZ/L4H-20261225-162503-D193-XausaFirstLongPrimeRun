import Target
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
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
