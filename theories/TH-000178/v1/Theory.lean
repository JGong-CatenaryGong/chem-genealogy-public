import Proofs

/-!
# TH-000178 — Fugacity Coefficient and Thermodynamic Activity

The exported interface is in namespace `ACT`.  The primary theorem is
`ACT.fugacity_coefficient_activity`; the ideal-gas reduction is
`ACT.ideal_gas_fugacity_activity`.  All pressure derivatives are on the fixed
positive-temperature isotherm carried by `ACT.PureGasIsotherm`.
-/
