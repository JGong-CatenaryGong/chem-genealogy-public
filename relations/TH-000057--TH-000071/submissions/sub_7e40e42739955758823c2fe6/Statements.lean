/-
  ChemRelation — statements and primary result for the relation between
  TH-000057 Koopmans' Theorem and TH-000071 Electron Density and the
  Electrostatic (Feynman) Theorem.

  【中文】主结果 `ChemRelation.Result` 在共享的冻结轨道单行列式模型上组合
  两侧的具体声明：
  * 右端单行列式密度等于占据轨道密度之和（`EDEN.slater_density_from_orbitals`）；
  * 中性态与离子态的 `EDEN.electronDensity` 分别等于对应的行列式密度；
  * 移去轨道 `k` 后密度减少 `|φ_k|²`，电子数从 `m+2` 变为 `m+1`；
  * 左端 Koopmans 冻结电离能等于 `-ε_k`（`Koopmans.ionizationEnergyFrozen_eq`）。

  次要结果 `ChemRelation.Result_with_force` 进一步把右端 `electronicGradient`
  的差写成被移去轨道密度的电子梯度；该步骤只使用梯度的定义与积分线性性，
  不声称两个态各自满足 Feynman 力平衡。

  【English】The primary result `ChemRelation.Result` composes the concrete
  declarations of both endpoints on the shared frozen-orbital single-
  determinant model:
  * the right endpoint's single-determinant density equals the sum of the
    occupied orbital densities (`EDEN.slater_density_from_orbitals`);
  * the neutral and ion `EDEN.electronDensity` equal the corresponding
    determinant densities;
  * removing orbital `k` lowers the density by `|φ_k|²` and the electron count
    from `m+2` to `m+1`;
  * the left endpoint's Koopmans frozen ionization energy equals `-ε_k`
    (`Koopmans.ionizationEnergyFrozen_eq`).

  The secondary result `ChemRelation.Result_with_force` further writes the
  difference of the right endpoint's `electronicGradient` as the electronic
  gradient of the removed orbital density; this step uses only the definition
  of the gradient and linearity of the integral, and does not assert that the
  two states individually satisfy the Feynman force balance.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Proofs

open MeasureTheory
open scoped BigOperators

namespace ChemRelation

/-- 【中文】主关系陈述：在冻结轨道单行列式模型 `M` 中，右端密度接口与左端
Koopmans 能量接口对同一个态给出一致的描述。

[English] Primary relation statement: on the frozen-orbital single-determinant
model `M`, the right density interface and the left Koopmans energy interface
give a consistent description of the same state. -/
def ResultStatement (M : FrozenSingleDeterminant) (k : Fin (M.m + 2)) : Prop :=
    (∀ x : EDEN.Point, M.slaterDensity x = ∑ i, Complex.normSq (M.φ i x)) ∧
    (∀ x : EDEN.Point,
      EDEN.electronDensity (M.m + 2) (Measure.pi (fun _ => M.μ))
        M.normalizedNeutralWavefunction x = M.slaterDensity x) ∧
    (∀ x : EDEN.Point,
      M.ionSlaterDensity k x = M.slaterDensity x - Complex.normSq (M.φ k x)) ∧
    (∀ x : EDEN.Point,
      EDEN.electronDensity (M.m + 1) (Measure.pi (fun _ => M.μ))
        (M.normalizedIonWavefunction k) x = M.ionSlaterDensity k x) ∧
    (∫ x, M.slaterDensity x ∂M.μ = (M.m + 2 : ℝ)) ∧
    (∫ x, M.ionSlaterDensity k x ∂M.μ = (M.m + 1 : ℝ)) ∧
    ((∑ i : Fin (M.m + 2), M.neutralOccupation i) = (M.m + 2 : ℝ)) ∧
    (Koopmans.ionizationEnergyFrozen M.W M.neutralOccupation k =
      - Koopmans.orbitalEnergy M.W M.neutralOccupation k)

/-- 【中文】**主结果**：在共享的冻结轨道单行列式模型上，右端 Slater 密度
公式、`EDEN.electronDensity` 的归一化、冻结电离的密度差与电子数变化，以及
左端 Koopmans 冻结电离能恒等式同时成立。

[English] **Primary result**: on the shared frozen-orbital single-determinant
model, the right endpoint's Slater density formula, the normalisation of
`EDEN.electronDensity`, the density difference and electron-count change of
frozen ionization, and the left endpoint's Koopmans frozen-ionization identity
all hold simultaneously. -/
theorem Result (M : FrozenSingleDeterminant) (k : Fin (M.m + 2)) :
    ResultStatement M k := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact FrozenSingleDeterminant.slaterDensity_eq_orbitalSum M x
  · intro x
    exact FrozenSingleDeterminant.electronDensity_normalizedNeutral M x
  · intro x
    exact FrozenSingleDeterminant.ionSlaterDensity_eq_neutral_sub_orbital M k x
  · intro x
    exact FrozenSingleDeterminant.electronDensity_normalizedIon M k x
  · exact FrozenSingleDeterminant.integral_slaterDensity M
  · exact FrozenSingleDeterminant.integral_ionSlaterDensity M k
  · exact FrozenSingleDeterminant.sum_neutralOccupation M
  · exact Koopmans.ionizationEnergyFrozen_eq M.W M.neutralOccupation k
      M.neutralOccupation_isOccupation (M.neutralOccupation_isOccupied k)

/-- 【中文】**带电子梯度的组合结果**：在主结果之外，右端中性态与离子态的
`electronicGradient` 之差等于被移去轨道密度 `|φ_k|²` 的电子梯度。

[English] **Composition with the electronic gradient**: in addition to the
primary result, the difference between the right endpoint's neutral and ion
`electronicGradient` equals the electronic gradient of the removed orbital
density `|φ_k|²`. -/
theorem Result_with_force (M : FrozenSingleDeterminant) (k : Fin (M.m + 2))
    (Z : ℝ) (R v : EDEN.Point)
    (hN : Integrable (fun x => M.slaterDensity x *
      EDEN.coulombDirection (R - x) v) volume)
    (hI : Integrable (fun x => M.ionSlaterDensity k x *
      EDEN.coulombDirection (R - x) v) volume) :
    ResultStatement M k ∧
      (EDEN.electronicGradient (fun x => M.slaterDensity x) Z R v -
        EDEN.electronicGradient (fun x => M.ionSlaterDensity k x) Z R v =
      EDEN.electronicGradient (fun x => Complex.normSq (M.φ k x)) Z R v) :=
  ⟨Result M k,
    FrozenSingleDeterminant.forceDifference_eq_removedOrbital M k Z R v hN hI⟩

/-- 【中文】**非空具体见证**：在 `ℝ³` 上两个不交单位球的指示函数构成的
单行列式模型（左端 `Koopmans.demoW`）中，主结果对 `k = 1` 成立。

[English] **Non-empty concrete witness**: the primary result holds at
`k = 1` on the single-determinant model on `ℝ³` built from indicator orbitals
on two disjoint unit balls (with the left endpoint's `Koopmans.demoW`). -/
theorem witness : ResultStatement FrozenSingleDeterminant.ballModel 1 :=
  Result FrozenSingleDeterminant.ballModel 1

/-- 【中文】具体见证中的显式能量值：冻结电离能 `-5`，中性 HF 能量 `6`，
冻结离子能量 `1`。这些数值同时说明主结果不是空前提下的恒真式。

[English] Explicit energy values in the concrete witness: the frozen
ionization energy is `-5`, the neutral HF energy is `6`, and the frozen ion
energy is `1`.  These values also show that the primary result is not vacuous. -/
theorem witness_energy :
    Koopmans.ionizationEnergyFrozen FrozenSingleDeterminant.ballModel.W
      FrozenSingleDeterminant.ballModel.neutralOccupation 1 = -5 ∧
    Koopmans.hfEnergy FrozenSingleDeterminant.ballModel.W
      FrozenSingleDeterminant.ballModel.neutralOccupation = 6 ∧
    Koopmans.hfEnergy FrozenSingleDeterminant.ballModel.W
      (Koopmans.removeOccupation
        FrozenSingleDeterminant.ballModel.neutralOccupation 1) = 1 :=
  FrozenSingleDeterminant.ballModel_energy

/-- 【中文】具体见证中的电子数变化：中性密度积分为 `2`，移去轨道 `1`
后的离子密度积分为 `1`。

[English] Electron-count change in the concrete witness: the neutral density
integrates to `2`, while the ion density after removing orbital `1` integrates
to `1`. -/
theorem witness_mass :
    (∫ x, FrozenSingleDeterminant.ballModel.slaterDensity x ∂volume = 2) ∧
    (∫ x, FrozenSingleDeterminant.ballModel.ionSlaterDensity 1 x ∂volume = 1) := by
  constructor
  · simpa [FrozenSingleDeterminant.ballModel] using
      FrozenSingleDeterminant.integral_slaterDensity
        FrozenSingleDeterminant.ballModel
  · simpa [FrozenSingleDeterminant.ballModel] using
      FrozenSingleDeterminant.integral_ionSlaterDensity
        FrozenSingleDeterminant.ballModel 1

end ChemRelation
