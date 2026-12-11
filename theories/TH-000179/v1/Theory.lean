import Definitions
import Statements
import Proofs

/-!
# Henry's law and the ideal-dilute osmotic equation

This entry file re-exports the definitions, statement shapes, and proofs for
the theory card `TH-000179` (abbreviation `HENRY`).

The two limiting relations formalized here are:

* Henry's law in the mole-fraction volatility convention,
  `p_B / x_B -> H_v` as `x_B -> 0+` (`HENRY.henryLaw_limit`).
* The osmotic relation obtained from
  `mu_s = mu_s^* + R T log (1 - x_B)` across an ideal semipermeable membrane,
  `∫_p^{p+Pi} V_{m,s} dq = -R T log (1 - x_B)`
  (`HENRY.osmoticIntegral_eq`), its constant-volume form
  `Pi V_{m,s} = -R T log (1 - x_B)`
  (`HENRY.osmoticPressure_constVolume`), and its dilute limit
  `Pi / (c R T) -> 1` (`HENRY.osmoticPressure_dilute_limit`).
-/

namespace HENRY

end HENRY
