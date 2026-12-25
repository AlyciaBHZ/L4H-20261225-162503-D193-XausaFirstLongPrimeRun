import Range6300032
namespace Chains
theorem cover8400032 (t : ℕ) (l : 8400032 ≤ t) (h : t < 10500032) : ¬Good t :=
  finishWindow (n:=2100000) (okPiece 8400032) (by decide +kernel) t (by omega) l h
end Chains
