import Range2100032
namespace Chains
theorem cover4200032 (t : ℕ) (l : 4200032 ≤ t) (h : t < 6300032) : ¬Good t :=
  finishWindow (n:=2100000) (okPiece 4200032) (by decide +kernel) t (by omega) l h
end Chains
