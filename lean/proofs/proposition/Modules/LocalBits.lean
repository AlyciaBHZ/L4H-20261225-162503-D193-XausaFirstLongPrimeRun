import Leaves
namespace Chains
def LocalSound (b m : ℕ) := Sound (m <<< b)
theorem localMerge {b m n : ℕ} (u : LocalSound b m) (v : LocalSound b n) :
    LocalSound b (m ||| n) := by
  intro t h w
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true] at w
  rcases w with ⟨a,c|c⟩
  · exact u t h (by rw [Nat.testBit_shiftLeft,Bool.and_eq_true];exact ⟨a,c⟩)
  · exact v t h (by rw [Nat.testBit_shiftLeft,Bool.and_eq_true];exact ⟨a,c⟩)
theorem localLeaf {b o : ℕ} {l : List (ℕ × ℕ)} (h : exceptions (raises (o+b) l) = true) :
    LocalSound b (leaf o l) := by
  unfold LocalSound leaf
  have eq (m : ℕ) : m <<< o <<< b = m <<< (o+b) := by
    simp only [Nat.shiftLeft_eq,Nat.pow_add,Nat.mul_assoc]
  rw [eq]
  exact leafSound (o:=o+b) (l:=l) h
end Chains
