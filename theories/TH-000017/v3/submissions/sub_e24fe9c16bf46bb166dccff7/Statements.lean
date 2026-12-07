import Definitions
import Mathlib.Analysis.Real.Sqrt

namespace FloryHuggins

def critical (N φ χ : ℝ) : Prop := (f₂ N φ χ).val = 0 ∧ (f₃ N φ).val = 0

end FloryHuggins
