/-
Rehm–Weller 方程（TH-000041）的形式化入口。

层次：
  Definitions.lean           物理量与两条式子（库仑功项、ΔG_ET）；
  Statements.lean            Theory Card 的待证陈述 `Statement`；
  Proofs/Main.lean           主定理 `statement_holds` 与直接推论；
  Proofs/Nontriviality.lean  非空性/非平凡性检查；
  Proofs/Audit.lean          公理与陈述审计（只做诊断输出）；
  Theory.lean                本文件：汇总并给出正式表述。

公理纪律：只允许 `propext`、`Classical.choice`、`Quot.sound`；
全部证明闭合，不含占位符证明，不含项目自定义公理，不使用编译期求值捷径，
不使用低层不安全特性。审计结果见 `Proofs/Audit.lean` 与本仓库的 selfcheck 日志。
-/
import Statements
import Proofs

namespace RehmWeller

noncomputable section

/-- **Rehm–Weller 方程**：Theory Card 陈述的正面表述。 -/
theorem rehmWeller_equation : Statement := statement_holds

end

end RehmWeller
