import Fermat
import Masks
namespace Chains
def raises (o : ℕ) (l : List (ℕ × ℕ)) := l.map fun z => (o+z.1,z.2)
def leaf (o : ℕ) (l : List (ℕ × ℕ)) := pattern (l.map Prod.fst) <<< o
theorem leafSound {o : ℕ} {l : List (ℕ × ℕ)} (h : exceptions (raises o l) = true) :
    Sound (leaf o l) := by
  intro t _ bit
  rw [leaf,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at bit
  obtain ⟨z,hz,e⟩ := List.mem_map.mp (patternMem bit.2)
  apply exceptSound h
  exact List.mem_map.mpr ⟨(o+z.1,z.2),List.mem_map.mpr ⟨z,hz,rfl⟩,show o+z.1=t by rw [e,Nat.add_sub_of_le bit.1]⟩
end Chains
