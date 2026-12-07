import Definitions

namespace BO
variable {Geometry State : Type*}

def SingleSurface (M : Model Geometry State) (n : State) (ε tol : ℝ) : Prop :=
  0 < ε ∧ 0 < tol ∧ ∀ R m, M.relevant R n m → m ≠ n →
    ε ≤ (gap M R n m).val ∧ eta M R n m ≤ tol

end BO
