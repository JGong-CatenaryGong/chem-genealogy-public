/-
  Theory TH-000027 — FluorPhos
  Proofs/Checks.lean — 非空性与非平凡性检查。

  【中文】本模块给出两个满足 `LevelScheme` 全部字段的具体能级方案，并数值计算其产率与比值：
  * `modelA`：$k_F=2$、$k_{ISC}=1$、$k_{IC}=1$、$k_P=3$、$k_{NR}=1$，
    得 $\Phi_F=1/2$、$\Phi_P=3/16$、$\Phi_P/\Phi_F=3/8$；
  * `modelB`：$k_F=1$、$k_{ISC}=3$、$k_{IC}=2$、$k_P=2$、$k_{NR}=5$，
    得 $\Phi_F=1/6$、$\Phi_P=1/7$、$\Phi_P/\Phi_F=6/7$。
  两个模型中 `phosphorescenceYield_div_fluorescenceYield` 都给出与直接数值计算一致的结果；
  比值随参数改变（$3/8\ne 6/7$），说明主定理不是空陈述，也不是纯定义展开。
  [English] This module provides two concrete level schemes satisfying every field of
  `LevelScheme` and numerically evaluates their yields and ratio:
  * `modelA`: $k_F=2$, $k_{ISC}=1$, $k_{IC}=1$, $k_P=3$, $k_{NR}=1$, giving
    $\Phi_F=1/2$, $\Phi_P=3/16$, $\Phi_P/\Phi_F=3/8$;
  * `modelB`: $k_F=1$, $k_{ISC}=3$, $k_{IC}=2$, $k_P=2$, $k_{NR}=5$, giving
    $\Phi_F=1/6$, $\Phi_P=1/7$, $\Phi_P/\Phi_F=6/7$.
  In both models `phosphorescenceYield_div_fluorescenceYield` agrees with direct numerical
  evaluation, and the ratio changes with the parameters ($3/8\ne 6/7$), so the main theorem
  is neither vacuous nor a pure definitional unfolding.
-/
import Proofs.Ratio
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace FluorPhos
namespace Examples

/-- 具体能级方案 A：$k_F=2$、$k_{ISC}=1$、$k_{IC}=1$、$k_P=3$、$k_{NR}=1$。
    Concrete level scheme A: $k_F=2$, $k_{ISC}=1$, $k_{IC}=1$, $k_P=3$, $k_{NR}=1$. -/
noncomputable def modelA : LevelScheme where
  kF := 2
  kISC := 1
  kIC := 1
  kP := 3
  kNR := 1
  kF_nonneg := by norm_num
  kISC_nonneg := by norm_num
  kIC_nonneg := by norm_num
  kP_nonneg := by norm_num
  kNR_nonneg := by norm_num
  kF_pos := by norm_num
  s1Total_pos := by norm_num
  t1Total_pos := by norm_num

/-- 具体能级方案 B：$k_F=1$、$k_{ISC}=3$、$k_{IC}=2$、$k_P=2$、$k_{NR}=5$。
    Concrete level scheme B: $k_F=1$, $k_{ISC}=3$, $k_{IC}=2$, $k_P=2$, $k_{NR}=5$. -/
noncomputable def modelB : LevelScheme where
  kF := 1
  kISC := 3
  kIC := 2
  kP := 2
  kNR := 5
  kF_nonneg := by norm_num
  kISC_nonneg := by norm_num
  kIC_nonneg := by norm_num
  kP_nonneg := by norm_num
  kNR_nonneg := by norm_num
  kF_pos := by norm_num
  s1Total_pos := by norm_num
  t1Total_pos := by norm_num

/-- 模型 A 的产率：$\Phi_F=1/2$，$\Phi_P=3/16$。
    Yields of model A: $\Phi_F=1/2$, $\Phi_P=3/16$. -/
theorem modelA_yields :
    modelA.fluorescenceYield = 1 / 2 ∧ modelA.phosphorescenceYield = 3 / 16 := by
  constructor <;>
    simp only [LevelScheme.fluorescenceYield, LevelScheme.phosphorescenceYield,
      LevelScheme.intersystemCrossingYield, LevelScheme.tripletPhosphorescenceBranching,
      LevelScheme.s1Total, LevelScheme.t1Total, branchingRatio, modelA] <;>
    norm_num

/-- 模型 A 的比值：$\Phi_P/\Phi_F=3/8$。
    Ratio of model A: $\Phi_P/\Phi_F=3/8$. -/
theorem modelA_ratio :
    modelA.phosphorescenceYield / modelA.fluorescenceYield = 3 / 8 := by
  simp only [LevelScheme.phosphorescenceYield, LevelScheme.fluorescenceYield,
    LevelScheme.intersystemCrossingYield, LevelScheme.tripletPhosphorescenceBranching,
    LevelScheme.s1Total, LevelScheme.t1Total, branchingRatio, modelA]
  norm_num

/-- 模型 B 的产率：$\Phi_F=1/6$，$\Phi_P=1/7$。
    Yields of model B: $\Phi_F=1/6$, $\Phi_P=1/7$. -/
theorem modelB_yields :
    modelB.fluorescenceYield = 1 / 6 ∧ modelB.phosphorescenceYield = 1 / 7 := by
  constructor <;>
    simp only [LevelScheme.fluorescenceYield, LevelScheme.phosphorescenceYield,
      LevelScheme.intersystemCrossingYield, LevelScheme.tripletPhosphorescenceBranching,
      LevelScheme.s1Total, LevelScheme.t1Total, branchingRatio, modelB] <;>
    norm_num

/-- 模型 B 的比值：$\Phi_P/\Phi_F=6/7$。
    Ratio of model B: $\Phi_P/\Phi_F=6/7$. -/
theorem modelB_ratio :
    modelB.phosphorescenceYield / modelB.fluorescenceYield = 6 / 7 := by
  simp only [LevelScheme.phosphorescenceYield, LevelScheme.fluorescenceYield,
    LevelScheme.intersystemCrossingYield, LevelScheme.tripletPhosphorescenceBranching,
    LevelScheme.s1Total, LevelScheme.t1Total, branchingRatio, modelB]
  norm_num

/-- 主定理在模型 A 上的实例化：`modelA.yieldRatio = 3/8`。
    Instance of the main theorem on model A: `modelA.yieldRatio = 3/8`. -/
theorem modelA_yieldRatio_via_main : modelA.yieldRatio = 3 / 8 := by
  rw [LevelScheme.yieldRatio_eq]
  simp only [modelA]
  norm_num

/-- 两个模型给出不同的比值，说明比值确实依赖速率常数。
    The two models give different ratios, showing that the ratio depends on the rate
    constants. -/
theorem modelA_ratio_ne_modelB_ratio :
    modelA.phosphorescenceYield / modelA.fluorescenceYield
      ≠ modelB.phosphorescenceYield / modelB.fluorescenceYield := by
  rw [modelA_ratio, modelB_ratio]
  norm_num

end Examples
end FluorPhos
