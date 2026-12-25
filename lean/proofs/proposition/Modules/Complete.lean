import Range12600032
import First
namespace Chains
theorem coverage (t : ℕ) (h : t < 13680482) : ¬Good t := by
  by_cases h0 : t < 32
  · exact low t h0
  by_cases h32 : t < 2100032
  · exact cover32 t (by omega) h32
  by_cases h2100032 : t < 4200032
  · exact cover2100032 t (by omega) h2100032
  by_cases h4200032 : t < 6300032
  · exact cover4200032 t (by omega) h4200032
  by_cases h6300032 : t < 8400032
  · exact cover6300032 t (by omega) h6300032
  by_cases h8400032 : t < 10500032
  · exact cover8400032 t (by omega) h8400032
  by_cases h10500032 : t < 12600032
  · exact cover10500032 t (by omega) h10500032
  exact cover12600032 t (by omega) h
end Chains
