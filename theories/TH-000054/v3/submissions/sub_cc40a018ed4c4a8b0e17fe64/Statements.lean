import Definitions

namespace LCAO

def Secular {K : Type*} [CommRing K] {n : ℕ} (H S : Fin n → Fin n → K) (E : K)
    (c : Fin n → K) : Prop := ∀ μ, residual H S E c μ = 0

end LCAO
