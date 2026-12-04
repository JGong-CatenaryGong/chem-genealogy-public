import Statements

/-!
  Theory TH-000116 — van't Hoff Temperature Dependence of Equilibrium Constants
  (平衡常数的 van't Hoff 温度依赖)
  Root module of the formalization artifact. / 形式化工件的根模块。

  Theory Card (statement_en): For a dimensionless standard equilibrium constant $K^\circ(T)$,
  $(d\ln K^\circ/dT)=\Delta_rH^\circ/(RT^2)$ with fixed standard-state conventions. Consequently an
  endothermic reaction with $\Delta_rH^\circ>0$ has increasing $K^\circ$ with T, while an exothermic
  reaction has decreasing $K^\circ$. If $\Delta_rH^\circ$ is independent of T over $[T_1,T_2]$,
  integration gives $\ln[K^\circ(T_2)/K^\circ(T_1)]=-\Delta_rH^\circ/R(1/T_2-1/T_1)$. If heat-capacity
  changes or phase transitions are significant, the enthalpy is temperature dependent and the
  constant-enthalpy integrated form is not exact.

  理论卡（statement_zh）：对无量纲标准平衡常数 $K^\circ(T)$，在标准态约定固定时，
  $(d\ln K^\circ/dT)=\Delta_rH^\circ/(RT^2)$。因此吸热反应 $\Delta_rH^\circ>0$ 时 $K^\circ$ 随 T 增大，
  放热反应则随 T 减小。若 $\Delta_rH^\circ$ 在 $[T_1,T_2]$ 内不依赖 T，积分得
  $\ln[K^\circ(T_2)/K^\circ(T_1)]=-\Delta_rH^\circ/R(1/T_2-1/T_1)$。若热容变化或相变显著，反应焓随温度变化，
  恒焓积分式不再精确。

  Module layout / 模块布局：
  * `Definitions` — `VANTHOFF.logK`、`VANTHOFF.vantHoffRHS`、模型 `VANTHOFF.VanHoffModel`
    （`constants` / `stdState` / `K` / `ΔH` / `K_pos` / `vantHoff`）、符号条件
    `IsEndothermic` / `IsExothermic`、`ConstantEnthalpyOn`、`TwoTemperatureRelation`、
    `ConstantEnthalpyIntegrated`、`shiftedLogK` / `shiftedLogKDeriv`、桥前提
    `KirchhoffBridge`、kernel 接口实例 `equilibriumAt` 与量纲 `vantHoffRhsDimension`。
  * `Proofs.Derivation` — 微分形式 `logK_deriv`、右端符号引理与 `shiftedLogK_hasDerivAt`。
  * `Proofs.Properties` — 吸热 / 放热时 $\ln K^\circ$ 与 $K^\circ$ 的严格单调性。
  * `Proofs.Integration` — 两温度积分形式、其逆命题 `enthalpy_const_of_exact_integrated`，
    以及 `not_exact_of_temperature_dependent_enthalpy` / `not_exact_of_kirchhoff`。
  * `Proofs.Checks` — 具体模型 `constantEnthalpyModel` / `heatCapacityModel` 与非空性 /
    非平凡性检验。
  * `Proofs` — 证明模块汇总。
  * `Statements` — 打包命题 `VanHoffStatement`、主定理 `VANTHOFF.vanthoff_main` 以及
    `vantHoff_not_exact` / `vantHoff_not_exact_of_kirchhoff`。

  Scope notes / 范围说明：主定理 `VANTHOFF.vanthoff_main` 只使用理论卡列出的对象。理论卡陈述但未
  给出证明机制的前提作为显式假设保留，并记入 `report.json.premise_gaps`：
  (1) van't Hoff 微分形式本身作为模型字段 `VanHoffModel.vantHoff`（未由 Gibbs–Helmholtz 关系或
  $\Delta_rG^\circ=-RT\ln K^\circ$ 推导）；
  (2) 热容变化显著导致反应焓随温度变化这一断言，以显式 Kirchhoff 型桥前提
  `VanHoffModel.KirchhoffBridge` 承载；
  (3) $T>0$（绝对温度）与 $K^\circ(T)>0$ 作为显式假设保留；
  (4) 标准态约定的具体数值（温度、压力）理论卡未指定，模型以 kernel `ReferenceState` 字段承载，
  结论对该字段参数化。
  本工件不声称恒焓积分式在反应焓随温度变化时对某个特定温度对必然失效，只证明它不可能对所有正温度对
  精确成立（`vantHoff_not_exact`）。相变导致 $\Delta_rH^\circ$ 不连续的情形未单独建模。

  Toolchain: leanprover/lean4:v4.36.0 (Mathlib v4.36.0) and kernel-1.0.0, as pinned by the task
  payload. The only imports outside the package are the kernel modules
  `ChemLean.Kernel.Thermo` (which re-exports `ChemLean.Kernel.Units`) plus the minimal Mathlib
  modules `Mathlib.Analysis.Calculus.Deriv.MeanValue`, `Mathlib.Analysis.Calculus.Deriv.Inv` and
  `Mathlib.Analysis.SpecialFunctions.Log.Deriv`; the artifact does not import the umbrella
  `Mathlib` module.
-/
