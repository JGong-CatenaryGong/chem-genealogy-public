import Statements
import Proofs

namespace Clapeyron

noncomputable section

/-- Entry-point restatement of the general coexistence theorem.
一般共存定理的入口重述。 -/
theorem clausius_clapeyron_phase_coexistence {pressure : ℝ → ℝ}
    (α β : PhaseAlongCurve pressure) {T slope : ℝ}
    (hp : HasDerivAt pressure slope T)
    (hcoex : Coexistence α.chemicalPotential β.chemicalPotential pressure)
    (hV : volumeChange α β T ≠ 0) :
    slope = entropyChange α β T / volumeChange α β T :=
  clapeyron_slope α β hp hcoex hV

end

end Clapeyron
