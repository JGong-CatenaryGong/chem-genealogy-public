/-
TH-000156 — 正则对易关系与 Heisenberg 不确定性 / Canonical Commutation Relation and
Heisenberg Uncertainty.

本模块是提交包的入口：它把三层（`Definitions`、`Statements`、`Proofs`）汇成一个可检查的整体，
并在下面按理论卡逐条列出被形式化的内容与主定理的准确签名。
This is the entry module of the submission package: it joins the three layers
(`Definitions`, `Statements`, `Proofs`) into a single checkable whole and lists, clause by clause,
what has been formalized and the exact signatures of the main theorems.

## 结构与对应关系 / structure and correspondence

* `CCR.commutator A B = A * B - B * A`：有界算符的交换子（定义层）。
* `CCR.mean`、`CCR.centered`、`CCR.variance`、`CCR.stdDev`：
  $\\langle A\\rangle=\\operatorname{Re}\\langle A\\psi,\\psi\\rangle$、
  $(A-\\langle A\\rangle)\\psi$、$\\sigma_A^2=\\|(A-\\langle A\\rangle)\\psi\\|^{2}$、
  $\\sigma_A=\\|(A-\\langle A\\rangle)\\psi\\|$。
* `CCR.hbar`、`CCR.momentumDim`、`CCR.length_add_momentumDim`：把 $\\hbar=h/2\\pi$ 与
  $[x][p]=[\\hbar]$ 接到 kernel 的 `Quantity` / `Dimension` / `PhysicalConstants` 上。
* `CCR.posOp`、`CCR.momOp`：位置表象中的 $\\hat x$ 与 $\\hat p=-i\\hbar\\,d/dx$。
* `CCR.Directions`：$n$ 个笛卡尔方向上的正则算符族（自伴性 + 同族对易 + 跨方向对易）。

## 主定理 / main theorems

1. `CCR.heisenberg_uncertainty_principle`：自伴 $A,B$、$\\|\\psi\\|=1$ 且态上
   $\\langle[A,B]\\rangle=i\\hbar$（$\\hbar>0$）$\u21d2$ $\\sigma_A\\sigma_B\\ge\\hbar/2$，
   且 $\\sigma_A^2,\\sigma_B^2$ 不同时为零、且 $A,B$ 无共同本征矢量。
2. `CCR.canonical_commutation_structure`：位置表象中
   $[\\hat x,\\hat p]f(x)=i\\hbar\\,f(x)$（逐点，仅用乘积法则），
   而不同方向的位置与动量对易，故其交换子期望为零且不可能等于 $i\\hbar$。
3. `CCR.uncertainty_bound_is_sharp`：两能级见证模型（$\\mathbb C^2$ 上的 $\\sigma_z,\\sigma_y$、
   $\\hbar=2$）给出 $\\sigma_z\\sigma_y=1=\\hbar/2$，即下界被精确取到。

## 非平凡性 / nontriviality

`CCR.ccr_hypothesis_satisfiable` 说明 CCR 前提可满足（$\\hbar=2>0$、
$\\langle[\\sigma_z,\\sigma_y]\\rangle=2i$）；`CCR.directions_nonempty` 说明 `Directions` 非空；
`CCR.heisenberg_two_level` 是主定理一在该模型上的实例化。因此三个主定理都不是空洞量化。
-/
import Definitions
import Statements
import Proofs
