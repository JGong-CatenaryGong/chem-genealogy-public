/-
  Theory TH-000031 — Internal Conversion versus Intersystem Crossing
  内转换与系间窜越 / Statements.lean — 面向卡片与关系分析的公开定理接口
  Public theorem interface for the card and relation analysis

  【中文】本模块逐条对应 Theory Card 的陈述：
  1. 主定理 `kIC_lt_kISC_iff`：$k_{IC}<k_{ISC}$ 当且仅当
     $B_S(x)-B_I(x)<(k_BT)[2\ln(\mathrm{HSO})+\ln(A_S/A_I)]$；
  2. `kIC_lt_kISC_iff_barrierReduction_gt`：等价地，势垒降低量
     $B_I(x)-B_S(x)$ 大于阈值的相反数；
  3. `kIC_lt_kISC_iff_logPrefactor`：等价地，势垒降低量大于前因子惩罚
     $(k_BT)\ln(A_I/(\mathrm{HSO}^2A_S))$；
  4. `kISC_lt_kIC_iff`：反向严格比较的判据。
  另给出 `barrierIC_nonneg`、`barrierISC_nonneg`、`kIC_pos`、`kISC_pos` 等接口性质
  （定义于 `Proofs/Core.lean`）。

  关于卡片字面方向的说明：卡片把条件写成“$B_I-B_S$ 小于阈值”，按其自身定义该
  字面陈述为假（`Proofs/Checks.lean` 中 `card_literal_form_fails` 给出机器检查
  反例）。本工件形式化的是符号修正后的正确等价关系，并在 `report.json` 的
  `premise_gaps` 中记录该符号约定缺口。

  [English] This module mirrors the Theory Card clause by clause:
  1. primary theorem `kIC_lt_kISC_iff`: $k_{IC}<k_{ISC}$ if and only if
     $B_S(x)-B_I(x)<(k_BT)[2\ln(\mathrm{HSO})+\ln(A_S/A_I)]$;
  2. `kIC_lt_kISC_iff_barrierReduction_gt`: equivalently, the barrier reduction
     $B_I(x)-B_S(x)$ exceeds the negative of the threshold;
  3. `kIC_lt_kISC_iff_logPrefactor`: equivalently, the barrier reduction exceeds the
     prefactor penalty $(k_BT)\ln(A_I/(\mathrm{HSO}^2A_S))$;
  4. `kISC_lt_kIC_iff`: the criterion for the opposite strict comparison.
  Interface properties `barrierIC_nonneg`, `barrierISC_nonneg`, `kIC_pos`, `kISC_pos`
  are also provided (defined in `Proofs/Core.lean`).

  On the card's literal orientation: the card writes the condition as "$B_I-B_S$ less
  than the threshold", but under its own definitions that literal statement is false
  (`card_literal_form_fails` in `Proofs/Checks.lean` gives a machine-checked
  counterexample). This artifact formalizes the sign-corrected equivalence and records
  the sign-convention gap in `report.json`'s `premise_gaps`.
-/
import Proofs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace ICvsISC
namespace TwoChannelModel

/-- 【中文】**主定理（卡片双通道速率比较判据）**：设 $A_I,A_S,\lambda_I,\lambda_S,
k_B,T>0$ 且 $\mathrm{HSO}>0$，$B_I(x)=(\lambda_I-x)^2/(4\lambda_I)$、
$B_S(x)=(\lambda_S-x)^2/(4\lambda_S)$，
$k_{IC}=A_Ie^{-B_I/(k_BT)}$、$k_{ISC}=\mathrm{HSO}^2A_Se^{-B_S/(k_BT)}$。则
$$k_{IC}<k_{ISC}\iff
B_S(x)-B_I(x)<(k_BT)\big[2\ln(\mathrm{HSO})+\ln(A_S/A_I)\big].$$
该结论是所声明双通道模型的动力学不等式；它不从第一性原理预测自旋—轨道耦合或
两个重组能。卡片原文把左端写成 $B_I-B_S$，该字面方向为假；此处形式化的是经符号
约定修正的正确等价关系（见 `report.json` 的 `premise_gaps` 与
`Proofs/Checks.lean` 的 `card_literal_form_fails`）。

[English] **Primary theorem (card's two-channel rate-comparison criterion)**: let
$A_I,A_S,\lambda_I,\lambda_S,k_B,T>0$ and $\mathrm{HSO}>0$, with
$B_I(x)=(\lambda_I-x)^2/(4\lambda_I)$,
$B_S(x)=(\lambda_S-x)^2/(4\lambda_S)$,
$k_{IC}=A_Ie^{-B_I/(k_BT)}$ and
$k_{ISC}=\mathrm{HSO}^2A_Se^{-B_S/(k_BT)}$. Then
$$k_{IC}<k_{ISC}\iff
B_S(x)-B_I(x)<(k_BT)\big[2\ln(\mathrm{HSO})+\ln(A_S/A_I)\big].$$
The result is a kinetic inequality for the declared two-channel model; it does not
predict the spin–orbit coupling or the two reorganization energies from first
principles. The card writes $B_I-B_S$ on the left; that literal orientation is false, so
the formalization states the sign-corrected equivalence (see `premise_gaps` in
`report.json` and `card_literal_form_fails` in `Proofs/Checks.lean`). -/
theorem kIC_lt_kISC_iff (M : TwoChannelModel) (x : ℝ) :
    M.kIC x < M.kISC x ↔ M.barrierISC x - M.barrierIC x < M.threshold := by
  unfold threshold
  rw [← log_threshold_eq M]
  exact kIC_lt_kISC_iff_logRatio M x

/-- 【中文】势垒降低量形式的判据：$k_{IC}<k_{ISC}$ 当且仅当
$$-\,(k_BT)\big[2\ln(\mathrm{HSO})+\ln(A_S/A_I)\big]<B_I(x)-B_S(x).$$
即卡片所称“势垒降低量” $B_I-B_S$ 必须大于阈值的相反数。

[English] Criterion in barrier-reduction form: $k_{IC}<k_{ISC}$ if and only if
$$-\,(k_BT)\big[2\ln(\mathrm{HSO})+\ln(A_S/A_I)\big]<B_I(x)-B_S(x).$$
That is, the card's "barrier reduction" $B_I-B_S$ must exceed the negative of the
threshold. -/
theorem kIC_lt_kISC_iff_barrierReduction_gt (M : TwoChannelModel) (x : ℝ) :
    M.kIC x < M.kISC x ↔ -M.threshold < M.barrierReduction x := by
  rw [kIC_lt_kISC_iff]
  unfold barrierReduction
  constructor <;> intro h <;> linarith

/-- 【中文】前因子惩罚形式的判据：$k_{IC}<k_{ISC}$ 当且仅当
$$(k_BT)\ln\frac{A_I}{\mathrm{HSO}^2A_S}<B_I(x)-B_S(x).$$
右端是势垒降低量；左端是温度标度的前因子惩罚（当 $A_I>\mathrm{HSO}^2A_S$ 时为
正）。因此系间窜越更快当且仅当势垒降低量足以克服前因子劣势。

[English] Criterion in prefactor-penalty form: $k_{IC}<k_{ISC}$ if and only if
$$(k_BT)\ln\frac{A_I}{\mathrm{HSO}^2A_S}<B_I(x)-B_S(x).$$
The right-hand side is the barrier reduction; the left-hand side is the
temperature-scaled prefactor penalty (positive when $A_I>\mathrm{HSO}^2A_S$). Hence
intersystem crossing is faster exactly when the barrier reduction is large enough to
overcome the prefactor disadvantage. -/
theorem kIC_lt_kISC_iff_logPrefactor (M : TwoChannelModel) (x : ℝ) :
    M.kIC x < M.kISC x ↔
      M.k_B * M.T * Real.log (M.A_I / (M.HSO ^ 2 * M.A_S)) < M.barrierReduction x := by
  rw [kIC_lt_kISC_iff_barrierReduction_gt]
  unfold threshold barrierReduction
  have hlog : Real.log (M.A_I / (M.HSO ^ 2 * M.A_S)) =
      -(2 * Real.log M.HSO + Real.log (M.A_S / M.A_I)) := by
    rw [show M.A_I / (M.HSO ^ 2 * M.A_S) = ((M.HSO ^ 2 * M.A_S) / M.A_I)⁻¹ from by
      rw [inv_div]]
    rw [Real.log_inv, log_threshold_eq]
  rw [hlog]
  have hX : M.k_B * M.T * -(2 * Real.log M.HSO + Real.log (M.A_S / M.A_I)) =
      -(M.k_B * M.T * (2 * Real.log M.HSO + Real.log (M.A_S / M.A_I))) := by ring
  rw [hX]

/-- 【中文】反向严格比较的判据：$k_{ISC}<k_{IC}$ 当且仅当
$$B_I(x)-B_S(x)<(k_BT)\ln\frac{A_I}{\mathrm{HSO}^2A_S}.$$
即势垒降低量小于前因子惩罚。该结论说明主判据并非空洞：两种严格比较分别对应
势垒降低量大于或小于惩罚。

[English] Criterion for the opposite strict comparison: $k_{ISC}<k_{IC}$ if and only if
$$B_I(x)-B_S(x)<(k_BT)\ln\frac{A_I}{\mathrm{HSO}^2A_S}.$$
That is, the barrier reduction is smaller than the prefactor penalty. This shows that the
main criterion is not vacuous: the two strict comparisons correspond to the barrier
reduction exceeding or falling below the penalty. -/
theorem kISC_lt_kIC_iff (M : TwoChannelModel) (x : ℝ) :
    M.kISC x < M.kIC x ↔
      M.barrierReduction x <
        M.k_B * M.T * Real.log (M.A_I / (M.HSO ^ 2 * M.A_S)) := by
  rw [kIC_eq, kISC_eq]
  unfold barrierReduction
  exact exp_neg_div_lt_iff (A := M.HSO ^ 2 * M.A_S) (C := M.A_I)
    (B := M.barrierISC x) (D := M.barrierIC x) (θ := M.k_B * M.T)
    (mul_pos (pow_pos M.HSO_pos 2) M.A_S_pos) M.A_I_pos (mul_pos M.k_B_pos M.T_pos)

end TwoChannelModel
end ICvsISC
