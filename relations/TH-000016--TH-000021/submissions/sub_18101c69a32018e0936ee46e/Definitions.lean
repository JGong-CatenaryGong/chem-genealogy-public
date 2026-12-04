/-
  ChemRelation — `equivalence` exploration between TH-000016 (External
  Calibration, namespace `ExternalCalibration`) and TH-000021 (Standard
  Addition, namespace `StandardAddition`).

  Relation kind: `equivalence`.

  Both accepted artifacts instantiate the same shared-kernel affine response
  model `S(t) = slope * t + intercept` (`ChemLean.Kernel.AffineResponse`,
  kernel-1.0.0) at the total concentration `t = c + x`. This module:

  * imports the two source-annotated interface copies
    (`Proofs.LeftInterface`, `Proofs.RightInterface`) — see those files for the
    provenance of every copied declaration;
  * defines the bridge premise `ChemRelation.BridgePremise`: total
    concentration, response, and the right theory's two decoder outputs are
    aligned with the left model's sensitivity `slope` and zero-addition
    response `slope * c + intercept`;
  * constructs the canonical bridge `ChemRelation.canonicalBridge`, which
    discharges every field definitionally or by an accepted right-endpoint
    theorem (no unproved hypothesis);
  * defines the two relation predicates compared by the main declaration:
    left's all-additions response agreement `responseAgreement`, and the right
    theory's two-point decoder agreement `decoderAgreement`;
  * defines the zero-response extrapolation point/agreement predicates used by
    the secondary operational form.

  The bridge is not a physical hypothesis invented here: every field is a
  consequence of the shared kernel or of an accepted right-endpoint theorem.
  It is nevertheless kept as an explicit structure argument of
  `ChemRelation.Result`, as required by the relation discipline, and it is
  inhabited by `canonicalBridge`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open ChemLean.Kernel

/-- 桥前提（中文）：两条已接受形式化都实例化同一个 kernel 仿射响应模型，
因此总浓度、响应函数与标准加入法的两个解码输出必须对齐。四个字段分别是：
(1) 两侧 `totalConcentration` 相同；(2) 两侧 `responseUnderAddition` 相同；
(3) 右侧两点斜率解码器返回左侧模型的灵敏度 `M.slope`；(4) 右侧第二解码输出
返回左侧模型的零加入响应 `M.slope * c + M.intercept`（右卡记为 `b`，但其
实际值是零加入响应而非空白本身）。

Bridge premise: the two accepted formalizations instantiate the same
kernel affine response model, so total concentration, response, and the
standard-addition decoder outputs align with the left model. The four fields
are: (1) the two `totalConcentration` functions agree; (2) the two
`responseUnderAddition` functions agree; (3) the right two-point slope decoder
returns the left model's sensitivity `M.slope`; (4) the right second decoder
output returns the left model's zero-addition response
`M.slope * c + M.intercept` (called `b` in the right card, although its actual
value is the zero-addition response, not the blank itself). -/
structure BridgePremise where
  /-- 两侧总浓度函数相同：`c + x = c + x`。Both total-concentration
  functions coincide: `c + x = c + x`. -/
  totalConcentration_eq : ∀ c x : ℝ,
    ExternalCalibration.totalConcentration c x =
      StandardAddition.totalConcentration c x
  /-- 两侧响应函数相同：都在 `c + x` 处求值同一个仿射模型。Both response
  functions coincide: both evaluate the same affine model at `c + x`. -/
  responseUnderAddition_eq : ∀ (M : AffineResponse) (c x : ℝ),
    ExternalCalibration.responseUnderAddition M c x =
      StandardAddition.responseUnderAddition M c x
  /-- 右侧两点斜率解码器返回左侧模型的灵敏度。The right two-point slope
  decoder returns the left model's sensitivity. -/
  decoderSlope_eq : ∀ (M : AffineResponse) (c x₁ x₂ : ℝ), x₁ ≠ x₂ →
    StandardAddition.decodeSlope x₁ (StandardAddition.responseUnderAddition M c x₁)
        x₂ (StandardAddition.responseUnderAddition M c x₂) =
      M.slope
  /-- 右侧第二解码输出返回左侧模型的零加入响应 `m·c + b`。The right second
  decoder output returns the left model's zero-addition response `m·c + b`. -/
  decoderIntercept_eq : ∀ (M : AffineResponse) (c x₁ x₂ : ℝ), x₁ ≠ x₂ →
    StandardAddition.decodeIntercept
        (StandardAddition.decodeSlope x₁
            (StandardAddition.responseUnderAddition M c x₁)
          x₂ (StandardAddition.responseUnderAddition M c x₂))
        x₁ (StandardAddition.responseUnderAddition M c x₁) =
      M.slope * c + M.intercept

/-- 典范桥（中文）：该桥前提可被完全消解——前两个字段由共享 kernel 的定义
展开（`rfl`）成立，后两个字段正是右端已接受定理 `StandardAddition.slope_recovery`
与 `StandardAddition.card_intercept_recovery`。不存在公理或未证明假设。

Canonical bridge: the bridge premise is fully discharged — the first two fields
hold by unfolding the shared kernel definitions (`rfl`), and the last two
fields are exactly the accepted right-endpoint theorems
`StandardAddition.slope_recovery` and
`StandardAddition.card_intercept_recovery`. No unproved hypothesis is
used. -/
theorem canonicalBridge : BridgePremise where
  totalConcentration_eq := fun _ _ => rfl
  responseUnderAddition_eq := fun _ _ _ => rfl
  decoderSlope_eq := fun M c x₁ x₂ h => StandardAddition.slope_recovery M c x₁ x₂ h
  decoderIntercept_eq := fun M c x₁ x₂ h =>
    StandardAddition.card_intercept_recovery M c x₁ x₂ h

/-- 左侧的“全加入量响应一致”谓词（中文）：固定未知浓度 `c`，标准模型 `M`
与外标模型 `N` 对每个加入量 `x` 给出相同响应。这正是左端主定理
`ExternalCalibration.response_agreement_iff_sensitivity_blank` 的前件。

Left "response agreement at every addition" predicate: at a fixed unknown
concentration `c`, the standard model `M` and the external model `N` give the
same response for every added amount `x`. This is exactly the antecedent of the
left primary theorem
`ExternalCalibration.response_agreement_iff_sensitivity_blank`. -/
def responseAgreement (c : ℝ) (M N : AffineResponse) : Prop :=
  ∀ x : ℝ,
    ExternalCalibration.responseUnderAddition M c x =
      ExternalCalibration.responseUnderAddition N c x

/-- 右侧两点解码器作用于观测响应后返回的参数对（中文）：第一分量是斜率
解码 `(y₂-y₁)/(x₂-x₁)`，第二分量是把该斜率代入卡片第二解码式得到的
`y₁-m·x₁`（其值等于零加入响应 `m·c+b`）。

The parameter pair returned by the right two-point decoder applied to the
observed responses: the first component is the slope decoder
`(y₂-y₁)/(x₂-x₁)`, and the second is the card's second decoder output
`y₁-m·x₁` evaluated at that slope (its value equals the zero-addition
response `m·c+b`). -/
noncomputable def decodePair (M : AffineResponse) (c x₁ x₂ : ℝ) : ℝ × ℝ :=
  (StandardAddition.decodeSlope x₁
      (StandardAddition.responseUnderAddition M c x₁)
    x₂ (StandardAddition.responseUnderAddition M c x₂),
   StandardAddition.decodeIntercept
      (StandardAddition.decodeSlope x₁
          (StandardAddition.responseUnderAddition M c x₁)
        x₂ (StandardAddition.responseUnderAddition M c x₂))
      x₁ (StandardAddition.responseUnderAddition M c x₁))

/-- 右侧“两点解码参数一致”谓词（中文）：两模型在任意两个不同加入量处由右端
两点解码器给出的参数对相同。

Right "two-point decoded parameters agree" predicate: both models yield the same
parameter pair under the right two-point decoder at any two distinct added
amounts. -/
def decoderAgreement (c x₁ x₂ : ℝ) (M N : AffineResponse) : Prop :=
  decodePair M c x₁ x₂ = decodePair N c x₁ x₂

/-- 右侧零响应外推点（中文）：斜率为 `M.slope`、零加入响应为
`M.slope*c+M.intercept` 的直线外推到零响应时的加入量
`x₀ = -(M.slope*c+M.intercept)/M.slope`。这是右端 `zeroResponseAddition`
在标准加入模型上的实例。

Right zero-response extrapolation point: the added amount
`x₀ = -(M.slope*c+M.intercept)/M.slope` at which the line of slope `M.slope`
and zero-addition response `M.slope*c+M.intercept` extrapolates to zero
response. This is the right-endpoint `zeroResponseAddition` instantiated at the
standard-addition model. -/
noncomputable def zeroResponsePoint (M : AffineResponse) (c : ℝ) : ℝ :=
  StandardAddition.zeroResponseAddition M.slope (M.slope * c + M.intercept)

/-- 零响应外推点一致（中文）：两模型在固定 `c` 处有相同的零响应外推加入量。

Zero-response point agreement: the two models have the same extrapolated
zero-response addition at fixed `c`. -/
def zeroResponseAgreement (c : ℝ) (M N : AffineResponse) : Prop :=
  zeroResponsePoint M c = zeroResponsePoint N c

end ChemRelation
