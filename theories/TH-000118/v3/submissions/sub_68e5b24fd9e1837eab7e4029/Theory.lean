/-
  TH-000118 — Kirchhoff Temperature Laws for Reaction Enthalpy and Entropy
  Root module.

  The theory card states that, at fixed pressure and with a fixed standard-state
  convention, the standard reaction heat capacity
  `ΔrCp°(T) = ∑ i, ν_i Cp_i°(T)` controls the temperature derivatives
  `(∂ΔrH°/∂T)_p = ΔrCp°` and `(∂ΔrS°/∂T)_p = ΔrCp°/T` for `T > 0`, and hence
  that
  `ΔrH°(T₂) = ΔrH°(T₁) + ∫_{T₁}^{T₂} ΔrCp°(T) dT`,
  `ΔrS°(T₂) = ΔrS°(T₁) + ∫_{T₁}^{T₂} ΔrCp°(T)/T dT`.
  If a reactant or product changes phase in the interval, the transition
  enthalpy or entropy must be added explicitly; one globally smooth heat-capacity
  function is not enough.

  The artifact is organized as follows.

  * `Definitions.lean` fixes `reactionHeatCapacity`, `reactionEnthalpy`,
    `reactionEntropy`, the explicit-transition functions `transitionEnthalpy`
    and `transitionEntropy`, two `ChemLean.Kernel.QuantityConvention` records,
    and the bundled `SpeciesData` interface.
  * `Proofs.lean` derives the reaction-level differential laws from the
    per-species derivative laws by linearity of the finite stoichiometric sum,
    proves the two integrated laws by the fundamental theorem of calculus,
    proves the explicit-increment transition laws (reusing
    `ChemLean.Kernel.PhaseTransition`), and proves that a nonzero transition
    increment cannot be reproduced by any globally differentiable function with
    the same derivative.
  * `Statements.lean` states the card's integrated forms (transfer orientation),
    a capstone theorem combining all four laws, the bundled interface theorems,
    and concrete two-species non-vacuity witnesses.
  * `Theory.lean` (this file) imports the three modules as the entry point.

  Fidelity.  The species-level derivative laws are explicit hypotheses (the
  standard-state definition of `Cp`), recorded in `report.json.premise_gaps`;
  the reaction-level laws themselves are theorems.  Continuity of the relevant
  heat-capacity functions on the closed temperature interval is also explicit.
  No numerical standard-state values, no constant-`ΔrCp°` approximation, and no
  additional thermochemical data are assumed.

  理论卡 TH-000118 —— 反应焓与反应熵的 Kirchhoff 温度定律，根模块。

  理论卡陈述：在恒压且标准态约定固定时，标准反应热容
  `ΔrCp°(T) = ∑ i, ν_i Cp_i°(T)` 控制温度导数
  `(∂ΔrH°/∂T)_p = ΔrCp°` 与 `(∂ΔrS°/∂T)_p = ΔrCp°/T`（`T > 0`），从而
  `ΔrH°(T₂) = ΔrH°(T₁) + ∫_{T₁}^{T₂} ΔrCp°(T) dT`，
  `ΔrS°(T₂) = ΔrS°(T₁) + ∫_{T₁}^{T₂} ΔrCp°(T)/T dT`。
  若区间内某反应物或产物发生相变，必须显式加入相变焓或相变熵；单一的全局光滑
  热容函数不足以描述。

  工件组织如下。

  * `Definitions.lean` 固定 `reactionHeatCapacity`、`reactionEnthalpy`、
    `reactionEntropy`、显式相变函数 `transitionEnthalpy` 与
    `transitionEntropy`、两个 `ChemLean.Kernel.QuantityConvention` 记录，以及
    打包接口 `SpeciesData`。
  * `Proofs.lean` 由逐物种导数定律经有限化学计量和的线性性导出反应级微分定律，
    用微积分基本定理证明两个积分定律，证明显式增量相变定律（复用
    `ChemLean.Kernel.PhaseTransition`），并证明非零相变增量不可能由任何具有同一
    导数的全局可微函数重现。
  * `Statements.lean` 按卡片方向陈述积分形式（换算形式）、合并四个定律的总定理、
    打包接口定理，以及具体双物种非空性见证。
  * `Theory.lean`（本文件）导入三个模块作为入口。

  忠实性。逐物种导数定律作为显式假设（`Cp` 的标准态定义），记录于
  `report.json.premise_gaps`；反应级定律本身是定理。相关热容函数在闭温度区间上的
  连续性也作为显式假设。不假设数值标准态数据、不假设 `ΔrCp°` 恒定，也不假设额外
  热化学数据。
-/
import Definitions
import Proofs
import Statements
