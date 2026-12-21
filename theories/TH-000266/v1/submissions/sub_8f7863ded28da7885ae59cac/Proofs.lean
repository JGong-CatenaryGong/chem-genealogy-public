import Proofs.Cumulants
import Proofs.Parametric
import Proofs.Main
import Proofs.Witness

/-!
# Proof Entry Point for TH-000266 (NPT Enthalpy Response and Fluctuations)

* `Proofs/Cumulants.lean` — logarithmic derivatives of Boltzmann partition
  functions, variance as a centered second moment, and the `β = 1/(kB*T)`
  chain rule.
* `Proofs/Parametric.lean` — normalized NPT weight identities, variance
  non-negativity, and differentiation under the `dΓ` and `dV` integral signs
  from local domination bounds.
* `Proofs/Main.lean` — NPT fluctuation–response identities, reference-volume
  invariance, `NPT.npt_main`, and `DominatedRegularity.npt_main`.
* `Proofs/Witness.lean` — the one-dimensional classical ideal gas model with
  verified `DominatedRegularity` and strictly positive enthalpy variance.

证明入口模块：累积量与方差非负性（`Cumulants`）、归一化 NPT 权重与积分号下求导
（`Parametric`）、NPT 涨落–响应主定理与参考体积不变性（`Main`），以及一维经典理想气体见证
（`Witness`）。
-/
