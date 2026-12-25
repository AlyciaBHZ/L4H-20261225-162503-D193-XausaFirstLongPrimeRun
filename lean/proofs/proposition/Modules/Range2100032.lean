import Range32
namespace Chains
theorem cover2100032 (t : ℕ) (l : 2100032 ≤ t) (h : t < 4200032) : ¬Good t :=
  finishWindow (n:=2100000) (okPiece 2100032) (by decide +kernel) t (by omega) l h
end Chains
