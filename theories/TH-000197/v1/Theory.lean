/-
  Entry module for TH-000197: Classical Equipartition for Independent
  Quadratic Degrees (v1).

  独立二次自由度的经典能量均分（TH-000197）入口模块。

  Main results:
  * `EQUIPART.gaussian_integral_formula`:
      ∫ exp(-b q²) dq = √(π / b)
  * `EQUIPART.gaussian_second_moment_integral`:
      ∫ q² exp(-b q²) dq = √π / (2 b √b)
  * `EQUIPART.gaussian_quadratic_equipartition`:
      ratio of quadratic Gaussian moments = k_B T / 2 for β = (k_B T)⁻¹
  * `EQUIPART.canonical_single_mode_equipartition`:
      classical canonical expectation ⟨a q²⟩ = k_B T / 2 for a single
      unconstrained quadratic mode in a factorized phase space
  * `EQUIPART.equipartition_sum_modes`:
      N independent quadratic modes give ⟨H_quad⟩ = N k_B T / 2
  * `EQUIPART.molar_heat_capacity_equipartition`:
      molar heat capacity C_V = N R / 2, with R from the kernel constants.
-/
import Statements
import Proofs
