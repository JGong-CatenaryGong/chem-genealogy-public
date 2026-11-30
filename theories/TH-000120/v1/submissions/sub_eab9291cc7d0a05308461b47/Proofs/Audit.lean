/-
理想溶液、Raoult 定律与混合热力学（TH-000120）的公理与陈述审计。

本文件只产生诊断输出，不新增任何数学内容：

* `#check` 复核 `Statement` 的类型确实是所声称的命题（量词结构与 Card 一致：
  全称量化、无隐藏前提，正性条件与总量为正作为显式假设出现）；
* `#print axioms` 复核每条定理的证明只用到了 `propext`、`Classical.choice`、
  `Quot.sound` 这三个标准公理。任何未闭合的占位符证明都会在输出里留下痕迹，
  编译期求值捷径会引入 `Lean.ofReduceBool`，项目自定义公理会以其名字出现；
  因此这些 `#print axioms` 列表同时充当「证明全部闭合、无自定义公理」的机器检查。
-/
import Proofs
import Proofs.Nontriviality
import Theory

namespace Raoult

noncomputable section

/-! ## 陈述复核 -/

#check @Statement
#check @statement_holds
#check @mixing_entropy_pos
#check @mixing_gibbs_neg
#check @raoult_law

/-! ## 主定理的公理审计 -/

#print axioms statement_holds
#print axioms mixing_enthalpy_zero
#print axioms mixing_entropy_nonneg
#print axioms mixing_gibbs_nonpos
#print axioms mixing_entropy_pos
#print axioms mixing_gibbs_neg
#print axioms raoult_law

/-! ## 核心数学引理的公理审计 -/

#print axioms xlogx_nonpos
#print axioms x_log_x_sum_nonpos
#print axioms x_log_x_sum_neg
#print axioms sum_div_totalAmount
#print axioms mixLogSum_eq_mul_sum
#print axioms mixLogSum_nonpos
#print axioms mixLogSum_neg

/-! ## 非平凡性见证的公理审计 -/

#print axioms witness_enthalpy_zero
#print axioms witness_entropy_pos
#print axioms witness_gibbs_neg
#print axioms statement_witness
#print axioms witness_mixLogSum
#print axioms moleFractions_nonempty
#print axioms equalFractions
#print axioms core_strict_witness
#print axioms core_strict_witness_neg
#print axioms raoult_witness
#print axioms raoult_witness_value

/-! ## 入口定理的公理审计 -/

#print axioms raoult_statement
#print axioms raoult_statement_pointwise
#print axioms statement_nonvacuous

end

end Raoult
