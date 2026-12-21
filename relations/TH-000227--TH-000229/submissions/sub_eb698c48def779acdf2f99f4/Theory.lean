/-
  Entry module for the relation between TH-000227 (Adiabatic-Connection
  Correlation-Energy Integral) and TH-000229 (Natural Orbitals and Optimal
  Rank-k Truncation).

  [English] On the shared finite-dimensional real two-electron model, the
  concrete left adiabatic path `ChemLean.ACHYB.linearWitness` is represented by
  a continuous rotation orbit of the right principal-expansion witness
  `NO.diagOp NO.witnessC`.  The bridge is a conditional composition: under
  `B : ChemRelation.BridgeData`, `ChemRelation.Result` proves that the right
  one-particle reduced density operator and natural occupation numbers
  `(32/25, 18/25)` are constant along the left path, while the left path has
  `E_c = 1`, and that the right rank-1 truncation errors `9/25` (unnormalised)
  and `2/5` (renormalised) are not the left correlation energy.  The bridge is
  satisfiable (`ChemRelation.pathBridge`) and the left path is nonconstant
  (`ChemRelation.pathCoeff_one_ne_zero`), so the result is not vacuous.  The
  relation is not a model or result equivalence.

  [中文] 在共享的有限维实双电子模型中，左工具的具体绝热路径
  `ChemLean.ACHYB.linearWitness` 由右工件主展开见证
  `NO.diagOp NO.witnessC` 的连续正交旋转轨道表示。该桥是条件组合：在
  `B : ChemRelation.BridgeData` 下，`ChemRelation.Result` 证明右工件单粒子
  约化密度算符与自然占据数 `(32/25, 18/25)` 沿左路径保持不变，而左路径
  具有 `E_c = 1`；同时右工件秩 1 截断的未归一化误差 `9/25` 与归一化距离
  `2/5` 都不是左关联能。桥可满足（`ChemRelation.pathBridge`）且左路径
  非恒定（`ChemRelation.pathCoeff_one_ne_zero`），因此结论非空。本关系不是
  模型等价或结果等价。
-/
import Statements
