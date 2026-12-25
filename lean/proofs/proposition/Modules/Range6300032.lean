import Range4200032
namespace Chains
theorem cover6300032 (t : ℕ) (l : 6300032 ≤ t) (h : t < 8400032) : ¬Good t :=
  finishWindow (n:=2100000) (okPiece 6300032) (by decide +kernel) t (by omega) l h
end Chains
