/-
  ChemLean.EHREN — Ehrenfest Theorem for Observable Expectation Values
  Root module.

  【中文】本工件形式化理论卡 TH-000194 v1。主定理
  `ChemLean.EHREN.ehrenfest` 在复 Hilbert 空间上证明
  $$\frac{d}{dt}\langle A\rangle_t
    =\frac{i}{\hbar}\langle[H(t),A(t)]\rangle_t
     +\langle\partial_t A\rangle_t,$$
  其中 $H(t)$ 与 $A(t)$ 在公共稠密定义域上对称，且满足题设的定义域条件。
  位置与动量分支 `ChemLean.EHREN.position_expectation_derivative`、
  `ChemLean.EHREN.momentum_expectation_derivative` 从正则对易关系
  $[x,p]=i\hbar$、$[V,x]=0$、$[V,p]=i\hbar\,\partial_xV$ 推出
  $d\langle x\rangle/dt=\langle p\rangle/m$ 与
  $d\langle p\rangle/dt=-\langle\partial_xV\rangle$。

  **未声称**：每个波包沿经典轨迹运动；平均力等于平均位置处的力；测量坍缩；
  非 Hamilton 开放系统动力学。这些不是期望值恒等式的推论，需另行建模。

  [English] This artifact formalizes theory card TH-000194 v1. The primary
  theorem `ChemLean.EHREN.ehrenfest` proves on a complex Hilbert space
  $$\frac{d}{dt}\langle A\rangle_t
    =\frac{i}{\hbar}\langle[H(t),A(t)]\rangle_t
     +\langle\partial_t A\rangle_t,$$
  where $H(t)$ and $A(t)$ are symmetric on a common dense domain and the stated
  domain conditions hold. The position and momentum branches
  `ChemLean.EHREN.position_expectation_derivative` and
  `ChemLean.EHREN.momentum_expectation_derivative` derive
  $d\langle x\rangle/dt=\langle p\rangle/m$ and
  $d\langle p\rangle/dt=-\langle\partial_xV\rangle$ from the canonical
  commutation relations $[x,p]=i\hbar$, $[V,x]=0$, and
  $[V,p]=i\hbar\,\partial_xV$.

  **Not claimed:** that every wavepacket follows a classical trajectory; that the
  mean force equals the force evaluated at the mean position; measurement
  collapse; or non-Hamiltonian open-system dynamics. These do not follow from the
  expectation-value identity and require separate models.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Statements
