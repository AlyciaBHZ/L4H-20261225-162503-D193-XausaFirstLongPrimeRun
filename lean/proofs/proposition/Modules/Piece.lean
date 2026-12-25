import Factors
import Extras
namespace Chains
def piece (o : ℕ) := smallFactors o ||| (extras >>> o)
theorem okPiece (o : ℕ) : window o (piece o) := combine (oksmallFactors o) (takeExtra o okextras)
end Chains
