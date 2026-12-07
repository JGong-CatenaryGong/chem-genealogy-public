import Definitions

namespace MarcusET

def inverted (L : ℝ) (k : ℝ → ℝ) : Prop :=
  ∀ x₁ x₂ : ℝ, L < x₁ → x₁ < x₂ → k x₂ < k x₁

end MarcusET
