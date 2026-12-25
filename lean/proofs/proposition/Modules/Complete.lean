import Low
import First
import Factors
import Extras
namespace Chains
theorem coverage : filled 13680482 (smallFactors ||| extras) = true := by decide +kernel
end Chains
