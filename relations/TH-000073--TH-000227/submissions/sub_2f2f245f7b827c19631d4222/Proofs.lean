import Statements

/-!
# Proofs and derived checks for the KS-DFT / adiabatic-connection relation

The main conditional composition and the bridge-witness proofs live with their
statements in `Statements.lean`.  This module records the direct application
of `ChemRelation.Result` to the concrete `witnessBridge`, so the bridge is not
an empty hypothesis and the right decomposition is checked against the
concrete values `E_xc = 3`, `E_c = 1`, `E_x = 2`.
-/

namespace ChemRelation

/-- The fifth conjunct of the main result, applied to the concrete bridge:
the left exchange–correlation value is the right correlation-plus-exchange
decomposition. -/
theorem Result_witness_xc_decomposition :
    witnessBridge.xc witnessBridge.rho =
      ChemLean.ACHYB.correlationEnergy witnessBridge.P +
        ChemLean.ACHYB.exactExchange witnessBridge.P := by
  exact (Result witnessBridge).2.2.2.2.1

/-- The sixth conjunct of the main result, applied to the concrete bridge:
the left energy functional evaluated at the bridge density has the right
correlation-plus-exchange decomposition in its exchange–correlation slot. -/
theorem Result_witness_energy :
    (KSDFT.energy witnessBridge.kin witnessBridge.hartree witnessBridge.xc
        witnessBridge.ext witnessBridge.rho).val =
      witnessBridge.kin witnessBridge.rho +
        witnessBridge.hartree witnessBridge.rho +
          (∫ pos : KSDFT.Space,
            witnessBridge.ext pos * witnessBridge.rho pos) +
            ChemLean.ACHYB.correlationEnergy witnessBridge.P +
              ChemLean.ACHYB.exactExchange witnessBridge.P := by
  exact (Result witnessBridge).2.2.2.2.2

end ChemRelation
