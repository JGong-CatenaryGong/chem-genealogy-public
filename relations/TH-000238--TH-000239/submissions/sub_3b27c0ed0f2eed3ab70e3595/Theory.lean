/-
  Entry module for the relation between TH-000238 (Preformed Dimer Mass-Action
  Population Model) and TH-000239 (Dynamic Excimer Formation and Delayed
  Long-Wavelength Emission).

  [English] This relation is a conditional composition, not a model or result
  equivalence.  The left equilibrium monomer concentration
  `DIMEREQ.monomerConc K C` supplies the right theory's constant ground-state
  monomer concentration `M`; under the bridge `M = monomerConc K C` the right
  theorem `EXCIMERKIN.dynamic_excimer_kinetics` holds at `kfM = k_f M`
  (`ChemRelation.result`, `ChemRelation.Result`).  The initial excimer slope
  equals `N_0 k_f M` and strictly increases with `C`
  (`ChemRelation.composedInitialSlope_lt_of_lt`,
  `ChemRelation.Witness.witness_initial_slope_monotone`).  The left preformed
  ground-state dimer and the right excited excimer remain distinct species:
  their initial populations are incompatible
  (`ChemRelation.preformedDimer_not_excimer`), so the relation is not a model
  equivalence identifying `D` with `N_D`.

  [中文] 本关系是条件组合，而不是模型等价或结果等价。左工件平衡单体浓度
  `DIMEREQ.monomerConc K C` 提供右工件常数基态单体浓度 `M`；在桥
  `M = monomerConc K C` 下，右工件定理 `EXCIMERKIN.dynamic_excimer_kinetics`
  在 `kfM = k_f M` 处成立（`ChemRelation.result`、`ChemRelation.Result`）。
  初始激基缔合物斜率等于 `N_0 k_f M` 并随 `C` 严格递增
  （`ChemRelation.composedInitialSlope_lt_of_lt`、
  `ChemRelation.Witness.witness_initial_slope_monotone`）。左工件基态预形成二聚体
  与右工件激发态激基缔合物保持为不同物种：它们的初始布居不相容
  （`ChemRelation.preformedDimer_not_excimer`），所以本关系不是认同 `D` 与
  `N_D` 的模型等价。
-/
import Statements
