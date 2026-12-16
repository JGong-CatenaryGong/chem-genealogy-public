/-
Entry module for the CCR ↔ HEN relation package (`ChemRelation`).

Layers:
* `Proofs/LeftInterface.lean`  — read-only copy of TH-000156 v1 (canonical
  commutation relation and Heisenberg uncertainty).
* `Proofs/RightInterface.lean` — read-only copy of TH-000174 v1 (hydrogenic
  Coulomb spectrum and radial wavefunctions).
* `Definitions.lean` — bridge vocabulary: the Coulomb coupling `coulombK`, the
  natural hydrogenic momentum `bohrMomentum`, the ground level `groundLevel`
  (`HEN.levelEnergy` at `n = 1`), the uncertainty–Coulomb trade-offs `tradeoff`
  (product `Δx·Δp = ℏ`) and `sharpTradeoff` (sharp `ℏ/2` bound), and the
  dimension layer `eps0Dim` with its dimension equations.
* `Statements.lean` — the individual relation statements, the strict gap
  `4E₁ < E₁`, the dimension layer and the concrete witness, assembled into
  `ChemRelation.Result`.
* `Proofs.lean` — non-vacuity corollaries and the audit trail.

本包给出 TH-000156（正则对易关系与 Heisenberg 不确定性）与 TH-000174（类氢 Coulomb
能谱）之间的条件组合关系：类氢基态能级 `E₁` 恰是「Δx·Δp = ℏ」不确定性–Coulomb 权衡
函数 `ℏ²/(2μr²) − Zk/r` 在 `r = a_μ/Z` 处的唯一最小值；Bohr 对 `(a_μ, p_μ)` 的乘积
恰为 `ℏ = 2·(ℏ/2)`；左侧锐界 `σ_x σ_p ≥ ℏ/2` 只认证下界 `4E₁`（严格弱于 `E₁`）。
-/
import Proofs