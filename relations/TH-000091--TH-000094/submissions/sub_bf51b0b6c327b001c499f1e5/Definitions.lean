import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# 关系层：RABI ⇄ JC —— 有效 Rabi 频率 / Relation layer: RABI ⇄ JC, effective Rabi frequency

驱动二能级模型（左，`ħ = 1` 单位约定）与共振 Jaynes–Cummings 模型（右）的关系由
一个参数映射承载：把 JC 模型第 `n` 个不变子空间上的耦合能识别为驱动模型的
Rabi 角频率 `Ω = 2 g √(n+1)`（`ħ = 1`）。在这个映射下，两个模型的布居振荡、
振荡周期与完全转移时刻逐点相同，而 `n = 0` 的真空通道给出非零的 `Ω = 2g`。

The driven two-level model (left, with `ħ = 1` conventions) and the resonant
Jaynes–Cummings model (right) are linked by one parameter map: the coupling
energy of the `n`-th invariant subspace of JC becomes the Rabi angular
frequency `Ω = 2 g √(n+1)` (`ħ = 1`) of the driven model. Under it the two
population oscillations, their period and the complete-transfer time agree
pointwise, while the vacuum channel `n = 0` yields the nonzero `Ω = 2g`.
-/

set_option maxHeartbeats 800000

namespace ChemRelation

/-- 有效 Rabi 频率：把右理论第 `n` 个子空间的耦合能写成左理论的 Rabi 角频率。
    Effective Rabi frequency: the right theory's coupling energy on the `n`-th
    subspace, written as the left theory's Rabi angular frequency. -/
noncomputable def effRabi (hbar g : ℝ) (n : ℕ) : ℝ :=
  2 * hbar * g * Real.sqrt ((n : ℝ) + 1)

/-- 左理论单位约定下的有效频率（`ħ = 1`，与 `RABI` 的角频率单位一致）。
    The effective frequency in the left theory's unit convention (`ħ = 1`). -/
noncomputable def effRabiUnit (g : ℝ) (n : ℕ) : ℝ := effRabi 1 g n

/-- 真空通道：光子数为零的不变子空间。 / The vacuum channel: the zero-photon subspace. -/
def vacuumChannel : ℕ := 0

end ChemRelation
