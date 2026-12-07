import Definitions

namespace RehmWeller

theorem equation (e eps0 epsS ox red x a : ℝ) :
    (freeEnergy e eps0 epsS ox red x a).val =
      e * (ox - red) - x - e ^ 2 / (4 * Real.pi * eps0 * epsS * a) := rfl

end RehmWeller
