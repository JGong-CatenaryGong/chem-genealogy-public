/-
  ChemLean.REVFIRST — Reversible First-Order Reaction Relaxation
  Root module of the formalization artifact.

  【中文】本工件形式化理论卡 TH-000202 v1。模型为封闭双状态可逆一阶反应
  $A\\xrightleftharpoons[k_r]{k_f}B$，显式假设 $k_f,k_r>0$、$C_{tot}\\ge0$、
  $C_A(0)\\ge0$ 与 $C_A(0)\\le C_{tot}$。浓度与速率常数分别以
  $\\mathrm{mol\\,m^{-3}}$ 与 $\\mathrm{s^{-1}}$ 计，Lean 中取相干 SI 实数。

  主定理 `ChemLean.REVFIRST.reversibleFirstOrderRelaxation` 证明显式指数解、
  守恒、经典解唯一性、非负性保持、指数极限和一个弛豫时间后的 $e^{-1}$ 衰减。
  `ChemLean.REVFIRST.reversibleFirstOrderEquilibrium` 证明平衡速率相等、初始净速率，
  并在 $C_{tot}>0$ 时证明非零平衡与 $C_B^{eq}/C_A^{eq}=k_f/k_r$。

  【未声称】非线性速率律、中间物种、含时机理，以及不另取 $k_r\\to0^+$ 的不可逆极限。
  $C_{tot}=0$ 的零平衡边界由 `ChemLean.REVFIRST.zero_total_equilibrium` 明确展示。

  [English] This artifact formalizes theory card TH-000202 v1. The model is the closed
  two-state reversible first-order reaction $A\\xrightleftharpoons[k_r]{k_f}B$, with
  explicit assumptions $k_f,k_r>0$, $C_{tot}\\ge0$, $C_A(0)\\ge0$, and
  $C_A(0)\\le C_{tot}$. Concentrations and rate constants are in
  $\\mathrm{mol\\,m^{-3}}$ and $\\mathrm{s^{-1}}$, represented by coherent-SI real
  numbers in Lean.

  The primary theorem `ChemLean.REVFIRST.reversibleFirstOrderRelaxation` proves the
  explicit exponential solution, conservation, uniqueness of the classical solution,
  preservation of nonnegativity, the exponential limit, and the $e^{-1}$ reduction after
  one relaxation time. `ChemLean.REVFIRST.reversibleFirstOrderEquilibrium` proves equality
  of equilibrium rates, the initial net rate, and—when $C_{tot}>0$—nonzero equilibrium
  and $C_B^{eq}/C_A^{eq}=k_f/k_r$.

  **Not claimed:** nonlinear rate laws, intermediate species, time-dependent mechanisms,
  or the irreversible limit without separately taking $k_r\\to0^+$. The zero-equilibrium
  boundary at $C_{tot}=0$ is explicitly exhibited by
  `ChemLean.REVFIRST.zero_total_equilibrium`.
-/
import Statements
