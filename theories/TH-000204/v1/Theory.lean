import Definitions
import Statements
import Proofs

/-!
# Michaelis–Menten Steady-State Rate Law (TH-000204)

This artifact formalizes the single-substrate Michaelis–Menten mechanism
`E + S ⇌ ES → E + P` under the exact quasi-steady-state complex balance
`k_1 (e_0 - [ES]) s = (k_{-1} + k_cat) [ES]`.

The main theorem `MMKIN.michaelisMenten_rateLaw` proves, under positive rate
constants, positive total enzyme and nonnegative substrate:

* `[ES] = e_0 s / (K_M + s)` with `K_M = (k_{-1} + k_cat) / k_1`;
* `v = k_cat [ES] = V_max s / (K_M + s)` with `V_max = k_cat e_0`;
* `dv/ds = V_max K_M / (K_M + s)^2 > 0`;
* `v(K_M) = V_max / 2`;
* `v(s)/s → V_max / K_M` as `s → 0^+`, and `v(s) → V_max` as `s → ∞`;
* `K_M = K_d + k_cat / k_1 > K_d = k_{-1}/k_1`.

The artifact uses the shared kernel interfaces `ChemLean.Kernel.RateLaw`,
`ChemLean.Kernel.SteadyStateApprox`, `ChemLean.Kernel.QuantityConvention`,
`ChemLean.Kernel.SIUnit`, and `ChemLean.Kernel.Dimension`.
-/
