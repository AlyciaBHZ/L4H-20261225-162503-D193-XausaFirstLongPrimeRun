import Piece
namespace Chains
theorem cover32 (t : ℕ) (l : 32 ≤ t) (h : t < 2100032) : ¬Good t :=
  finishWindow (n:=2100000) (okPiece 32) (by decide +kernel) t (by omega) l h
end Chains
