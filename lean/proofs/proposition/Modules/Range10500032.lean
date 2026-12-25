import Range8400032
namespace Chains
theorem cover10500032 (t : ℕ) (l : 10500032 ≤ t) (h : t < 12600032) : ¬Good t :=
  finishWindow (n:=2100000) (okPiece 10500032) (by decide +kernel) t (by omega) l h
end Chains
