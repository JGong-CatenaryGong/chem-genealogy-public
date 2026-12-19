/-
  Entry module for the relation between TH-000188 (Cottrell Potential-Step
  Diffusion Current) and TH-000201 (Nernst–Planck Electrodiffusion and Current
  Conservation).

  [English] This relation is a conditional composition, not a model equivalence
  and not a result equivalence.  The Cottrell model is embedded into the
  Nernst–Planck model class as the single-species, monovalent, zero-field,
  source-free system `ChemRelation.cottrellSystem M τ₀ hτ₀`
  (`ChemRelation.BridgePackage`, `ChemRelation.bridgePackage`).  Because the
  right structure requires first time differentiability and second space
  differentiability at all real times while the Cottrell similarity profile is
  singular at the physical time `t = 0`, the embedding uses the positive smooth
  time reparametrization `ChemRelation.cottrellTime τ₀`, which is the identity
  for `t ≥ τ₀`.  On the positive window the main theorem `ChemRelation.Result`
  proves: the source-free Nernst–Planck species balance at the Cottrell field
  (`ChemRelation.cottrell_balance`), the purely diffusive flux with vanishing
  migration (`ChemRelation.speciesFlux_cottrellSystem`), the current dictionary
  `i(τ) = n A · (-i_NP(0,τ)_0)` (`ChemRelation.current_eq_currentDensity`), the
  local charge balance (`ChemRelation.charge_balance`), and a strictly negative
  electrode surface flux (`ChemRelation.surface_flux_neg`).  The integral form of
  the current dictionary is `ChemRelation.charge_increment`
  (`ChemRelation.charge_window`).  The naive global identification
  `c(x,t) = profile(x₀,t)` is refuted by the short-time non-differentiability of
  the left profile (`ChemRelation.naive_identification_refuted`,
  `ChemRelation.no_global_identification`), which is the formal reason why the
  relation is only window-local.  The Cottrell field is not a zero-flux
  Boltzmann state (`ChemRelation.not_zero_flux_state`), so the right theory's
  zero-flux branch does not apply.  The concrete witness
  `ChemRelation.Witness.witness_Result` instantiates the full statement at
  `n = A = c_b = D = F = 1`, `τ = 1/π`, `τ₀ = 1/(2π)`, where
  `i(1/π) = 1`, `i_NP(0,1/π)_0 = -1` and the surface flux is `-1`.

  [中文] 本关系是条件组合，不是模型等价，也不是结果等价。Cottrell 模型被嵌入右工件
  的 Nernst–Planck 模型类，作为单物种、单价、零电场、无生成的系统
  `ChemRelation.cottrellSystem M τ₀ hτ₀`（`ChemRelation.BridgePackage`、
  `ChemRelation.bridgePackage`）。由于右工件结构要求浓度场在所有实数时刻一阶时间
  可微、二阶空间可微，而 Cottrell 相似解在物理时刻 `t = 0` 处奇异，嵌入使用正的
  光滑时间重参数化 `ChemRelation.cottrellTime τ₀`，它在 `t ≥ τ₀` 上为恒等映射。
  在主定理 `ChemRelation.Result` 中，正时间窗口上成立：Cottrell 场上的无生成
  Nernst–Planck 物种平衡（`ChemRelation.cottrell_balance`）、迁移为零的纯扩散通量
  （`ChemRelation.speciesFlux_cottrellSystem`）、电流字典
  `i(τ) = n A · (-i_NP(0,τ)_0)`（`ChemRelation.current_eq_currentDensity`）、局部
  电荷平衡（`ChemRelation.charge_balance`），以及严格为负的电极表面通量
  （`ChemRelation.surface_flux_neg`）。电流字典的积分形式是
  `ChemRelation.charge_increment`（`ChemRelation.charge_window`）。朴素的全局认同
  `c(x,t) = profile(x₀,t)` 被左工件剖面的短时不可微性反驳
  （`ChemRelation.naive_identification_refuted`、
  `ChemRelation.no_global_identification`），这正是关系只能窗口局部化的形式化原因。
  Cottrell 场不是零通量 Boltzmann 态（`ChemRelation.not_zero_flux_state`），因此右
  工件的零通量分支不适用。具体见证 `ChemRelation.Witness.witness_Result` 在
  `n = A = c_b = D = F = 1`、`τ = 1/π`、`τ₀ = 1/(2π)` 处实例化完整陈述，此时
  `i(1/π) = 1`、`i_NP(0,1/π)_0 = -1`、表面通量为 `-1`。
-/
import Proofs
import Statements
