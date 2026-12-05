/-
  Theory TH-000023 — WH
  Proofs/Checks.lean — 具体模型与非平凡性检查 / concrete model and nontriviality checks

  【中文】本模块给出一个显式 Williamson–Hall 模型（$D=2$、$K=1$、$\lambda_X=1$、$\varepsilon=1/2$，
  均为无量纲算术见证，不对应具体样品）：$y(0)=1/2$、$y(1)=5/2$，故 $y(1)\ne y(0)$；
  割线斜率为 $2=4\varepsilon\ne 0$。这排除空模型/空前提造成的平凡证明，并检验主定理的非平凡性。
  第二个模型只改变 $D$，其截距不同，用于说明截距确实依赖晶粒尺寸。

  【English】This module gives an explicit Williamson–Hall model ($D=2$, $K=1$, $\lambda_X=1$,
  $\varepsilon=1/2$; a dimensionless arithmetic witness, not a specific specimen): $y(0)=1/2$,
  $y(1)=5/2$, hence $y(1)\ne y(0)$; the secant slope is $2=4\varepsilon\ne 0$. This rules out
  trivial proofs from an empty model or empty premises and checks the main theorem's
  nontriviality. A second model differs only in $D$ and has a different intercept, showing that
  the intercept indeed depends on the crystallite size.
-/
import Proofs.Core
import Mathlib.Tactic.NormNum

namespace WH
open ChemLean.Kernel
namespace Examples

/-- 显式见证模型 / explicit witness model。 -/
noncomputable def exampleModel : WHModel where
  D := 2
  K := 1
  lambdaX := 1
  strain := 1 / 2
  D_pos := by norm_num
  K_pos := by norm_num
  lambdaX_pos := by norm_num

/-- 只改变晶粒尺寸 $D$ 的对照模型 / control model differing only in the crystallite size $D$. -/
noncomputable def exampleModelLarger : WHModel where
  D := 4
  K := 1
  lambdaX := 1
  strain := 1 / 2
  D_pos := by norm_num
  K_pos := by norm_num
  lambdaX_pos := by norm_num

/-- 斜率 $4\varepsilon=2$。The slope is $4\varepsilon=2$. -/
theorem example_slope : slope exampleModel = 2 := by
  norm_num [slope, exampleModel]

/-- 截距 $K\lambda_X/D=1/2$。The intercept is $K\lambda_X/D=1/2$. -/
theorem example_intercept : intercept exampleModel = 1 / 2 := by
  norm_num [intercept, exampleModel]

/-- $y(0)=1/2$。$y(0)=1/2$. -/
theorem example_width_zero : normalizedWidth exampleModel 0 = 1 / 2 := by
  norm_num [normalizedWidth, affine, AffineResponse.response, slope, intercept, exampleModel]

/-- $y(1)=5/2$。$y(1)=5/2$. -/
theorem example_width_one : normalizedWidth exampleModel 1 = 5 / 2 := by
  norm_num [normalizedWidth, affine, AffineResponse.response, slope, intercept, exampleModel]

/-- 非平凡性：$y(1)\ne y(0)$，模型不是常值零响应。
Nontriviality: $y(1)\ne y(0)$, so the model is not the zero constant response. -/
theorem example_nontrivial :
    normalizedWidth exampleModel 1 ≠ normalizedWidth exampleModel 0 := by
  rw [example_width_one, example_width_zero]
  norm_num

/-- 斜率非零：$4\varepsilon=2\ne 0$。The slope is nonzero: $4\varepsilon=2\ne 0$. -/
theorem example_slope_ne_zero : slope exampleModel ≠ 0 := by
  norm_num [example_slope]

/-- 两点割线见证：$(y(1)-y(0))/(1-0)=2=4\varepsilon$。
Two-point secant witness: $(y(1)-y(0))/(1-0)=2=4\varepsilon$. -/
theorem example_secant :
    (normalizedWidth exampleModel 1 - normalizedWidth exampleModel 0) / (1 - 0) =
      4 * exampleModel.strain :=
  two_point_slope exampleModel (by norm_num)

/-- 由截距反解尺寸的见证：$K\lambda_X/y(0)=2=D$。
Witness for size recovery from the intercept: $K\lambda_X/y(0)=2=D$. -/
theorem example_size_recovered :
    exampleModel.K * exampleModel.lambdaX / normalizedWidth exampleModel 0 = exampleModel.D :=
  size_recovered_from_intercept exampleModel

/-- 截距不同当且仅当晶粒尺寸不同（本见证中 $D=2$ 对 $D=4$）。
Different intercepts for different crystallite sizes ($D=2$ versus $D=4$ in this witness). -/
theorem example_intercept_larger_ne :
    intercept exampleModelLarger ≠ intercept exampleModel := by
  norm_num [intercept, exampleModel, exampleModelLarger]

/-- 两个见证模型的尺寸不同，故其截距不同；验证截距依赖 $D$。
The two witness models have different sizes and hence different intercepts; the intercept depends
on $D$. -/
theorem example_larger_size :
    exampleModelLarger.D = 2 * exampleModel.D := by
  norm_num [exampleModel, exampleModelLarger]

end Examples
end WH
