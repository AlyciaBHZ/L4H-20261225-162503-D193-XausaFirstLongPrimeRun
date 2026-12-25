import Pock
import Cover
namespace Chains
def rejects (t j : ℕ) : Bool :=
  let p := candidate t j
  let k := p.log2 + 1
  decide (2 < p) && decide (p-1 < 2^k) && !(PrimeRun.mpow p 2 k (p-1) % p == 1%p)
theorem rejectsSound {t j : ℕ} (h : rejects t j = true) (lt : j < 5) : ¬Good t := by
  intro g
  let p := candidate t j
  let _ : Fact p.Prime := ⟨g j lt⟩
  simp only [rejects,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',beq_eq_false_iff_ne] at h
  have nz : ((2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) h.1.1
  exact PrimeRun.no (a:=2) h.1.2 h.2 (ZMod.pow_card_sub_one_eq_one nz)

def exceptions (l : List (ℕ × ℕ)) : Bool :=
  l.all fun z => decide (z.2 < 5) && rejects z.1 z.2
theorem exceptSound {l : List (ℕ × ℕ)} (h : exceptions l = true)
    {t : ℕ} (u : t ∈ l.map Prod.fst) : ¬Good t := by
  obtain ⟨⟨a,j⟩,p,e⟩ := List.mem_map.mp u
  change a = t at e
  subst t
  have v := List.all_eq_true.mp h _ p
  rw [Bool.and_eq_true] at v
  exact rejectsSound v.2 (of_decide_eq_true v.1)
end Chains
