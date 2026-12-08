/-
  Freely Rotating Chain Correlation Sum and Characteristic Ratio
  (TH-000133) — root module.

  【中文】自由旋转链关联和与特征比。本工件形式化以下内容：
  * 键取向关联模型 `⟨b_i · b_j⟩ = b² μ^{|i-j|}` 与端到端重叠求和；
  * 精确有限链求和 `⟨R_N²⟩ = N b² + 2b²∑_{k=1}^{N-1}(N-k) μ^k`；
  * 闭式 `⟨R_N²⟩ = Nb²(1+μ)/(1-μ) - 2b²μ(1-μ^N)/(1-μ)²`；
  * 特征比 `C_N` 的显式公式与极限 `(1+μ)/(1-μ)`；
  * `μ = 0` 时退化为自由连接链。

  未声称的内容：不包含扭转关联、排除体积或键角涨落；不声称实际高分子
  体系满足自由旋转链模型。`θ` 始终指相邻有向键矢的夹角，而非补角。

  【English】Freely rotating chain correlation sum and characteristic ratio.
  This artifact formalises:
  * the bond-orientation correlation model `⟨b_i · b_j⟩ = b² μ^{|i-j|}`
    and the end-to-end overlap sum;
  * the exact finite-chain sum
    `⟨R_N²⟩ = N b² + 2b²∑_{k=1}^{N-1}(N-k) μ^k`;
  * the closed form
    `⟨R_N²⟩ = Nb²(1+μ)/(1-μ) - 2b²μ(1-μ^N)/(1-μ)²`;
  * the explicit characteristic ratio and its limit `(1+μ)/(1-μ)`;
  * the freely jointed (`μ = 0`) reduction.

  Not claimed: torsional correlations, excluded volume, or bond-angle
  fluctuations are excluded; no claim that a real polymer satisfies the
  freely rotating chain model.  `θ` always denotes the angle between
  successive oriented bonds, not its supplement.

  Module layout / 模块结构:
  * `Definitions.lean` — model, correlation and characteristic-ratio definitions;
  * `Proofs/CorrelationSum.lean` — finite sum and closed form;
  * `Proofs/CharacteristicRatio.lean` — ratio formula, limit, μ = 0 reduction;
  * `Statements.lean` — public main theorems and nontriviality checks;
  * `Theory.lean` — this root module and the axiom audit.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Statements

/-! Axiom audit of the primary declaration and its supporting theorems.
The expected output contains only `propext`, `Classical.choice` and
`Quot.sound` (or no axioms). -/
#print axioms FRC.frc_main
#print axioms FRC.frc_endToEnd_finiteSum
#print axioms FRC.frc_endToEnd_closedForm
#print axioms FRC.frc_characteristicRatio_formula
#print axioms FRC.frc_characteristicRatio_limit
#print axioms FRC.frc_freelyJointed
#print axioms FRC.frc_endToEnd_of_correlation
#print axioms FRC.frc_endToEnd_of_correlation_finiteSum
#print axioms FRC.frc_endToEnd_of_correlation_closedForm
#print axioms FRC.orientationPairSum_finiteSum
#print axioms FRC.orientationPairSum_closed
#print axioms FRC.characteristicRatio_tendsto
#print axioms FRC.bondAngleCosine_abs_lt_one
#print axioms FRC.exists_angle_of_abs_lt_one
