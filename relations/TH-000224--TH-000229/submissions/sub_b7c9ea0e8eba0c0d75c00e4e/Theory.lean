/-
  Entry module for the relation between TH-000224 (SGM: Excited-State SCF
  Stationarity and Squared-Gradient Minimization) and TH-000229 (NO: Natural
  Orbitals and Optimal Rank-k Truncation).

  The main declaration `ChemRelation.Result` proves a **mathematical
  coincidence** (`mathematicalCoincidence`) between the two accepted
  formalizations: both use the squared Frobenius / Hilbert–Schmidt norm, and
  the left squared-gradient objective is exactly the right squared
  Hilbert–Schmidt norm of the diagonal coefficient operator built from the
  left gradient vector.

  Candidate space:
  * left: a finite-dimensional smooth orbital-rotation model
    `M : SGM.RotationModel K` at `κ : SGM.Rot K`;
  * right: a finite-dimensional real Schmidt principal expansion
    `c : Fin n → ℝ` with its coefficient operator `NO.diagOp c`;
  * bridge: the numerical identification of `M.G κ` with the diagonal
    coefficient vector (`ChemRelation.gradToDiag`), with no unit conversion
    (BP4) and no physical identification (BP5 is excluded).

  Proved (`ChemRelation.Result`):
  1. `SGM.gradSq M κ = NO.hsSq (NO.diagOp (M.G κ))` for all `K, M, κ`;
  2. `SGM.IsSCF M κ ↔ NO.diagOp (M.G κ) = 0`;
  3. the accepted zero-set theorems `SGM.gradSq_eq_zero_iff` and
     `NO.hsSq_eq_zero` instantiate on the same object;
  4. `NO.hsSq (NO.diagOp c) = SGM.quadE (fun _ => 2) c`;
  5. `NO.hsSq (NO.truncOp k c) =
     SGM.gradSq (SGM.quadModel c) (truncSelector K k)`;
  6. left local/global energy minima map to zero right squared
     Hilbert–Schmidt norm.

  Not proved and explicitly not claimed: model equivalence, result
  equivalence, implication, conditional composition with rank-k truncation
  optimality, observational equivalence, regime limit, distinguishability or
  refutation.  The candidate bridge identifying SCF stationarity with rank-k
  truncation optimality is kept open (BP6); the physical interpretation of the
  gradient-coefficient map is excluded (BP5).

  本文件是 TH-000224（SGM）与 TH-000229（NO）关系的入口模块。主声明
  `ChemRelation.Result` 证明双方已接受形式化之间的**数学巧合**：双方都使用
  平方 Frobenius / Hilbert–Schmidt 范数，左侧平方梯度目标恰是由左侧梯度向量
  构造的对角系数算子的右侧平方 Hilbert–Schmidt 范数。候选空间为左侧有限维
  光滑轨道转动模型与点、右侧有限维实 Schmidt 主展开，以及数值识别桥（不做
  单位换算；物理识别被排除）。证明 (1)–(6) 如上。不断言模型等价、结果等价、
  蕴含、与 rank-k 截断最优性的条件组合、观测等价、极限退化、可区分性或反驳；
  SCF 驻点性与 rank-k 截断最优性的候选桥保持 open，梯度-系数映射的物理解释
  被排除。
-/
import Proofs
import Statements
