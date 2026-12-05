/-
  Theory TH-000031 — Internal Conversion versus Intersystem Crossing
  内转换与系间窜越 / Theory.lean — 工件根模块 / root module of the artifact

  【中文】卡片陈述：内转换（IC）与系间窜越（ISC）是两种无辐射激发态衰减通道，
  区别在于自旋多重度是否改变。在卡片声明的双通道模型中，
  $A_I,A_S,\lambda_I,\lambda_S,k_B,T$ 为正、$\mathrm{HSO}>0$，
  $B_I(x)=(\lambda_I-x)^2/(4\lambda_I)$、
  $B_S(x)=(\lambda_S-x)^2/(4\lambda_S)$，
  $k_{IC}=A_Ie^{-B_I/(k_BT)}$、$k_{ISC}=\mathrm{HSO}^2A_Se^{-B_S/(k_BT)}$，
  则 $k_{IC}<k_{ISC}$ 当且仅当
  $B_S(x)-B_I(x)<(k_BT)[2\ln(\mathrm{HSO})+\ln(A_S/A_I)]$。
  该结论是所声明双通道模型的动力学不等式；它不从第一性原理预测自旋—轨道耦合或
  两个重组能。

  符号约定说明：卡片原文写“势垒降低量 $B_I-B_S$ 小于阈值”，但按卡片自身定义该
  字面陈述为假（反例见 `Proofs/Checks.lean` 的 `card_literal_form_fails`）。
  本工件形式化的是符号修正后的正确等价关系：$B_S-B_I$ 小于阈值，等价地
  $B_I-B_S$ 大于阈值的相反数。该缺口记录在 `report.json.premise_gaps` 中。

  [English] Card statement: internal conversion (IC) and intersystem crossing (ISC) are
  two nonradiative excited-state decay channels distinguished by whether the spin
  multiplicity changes. In the card's two-channel model, with positive
  $A_I,A_S,\lambda_I,\lambda_S,k_B,T$ and $\mathrm{HSO}>0$, barriers
  $B_I(x)=(\lambda_I-x)^2/(4\lambda_I)$ and
  $B_S(x)=(\lambda_S-x)^2/(4\lambda_S)$, and rates
  $k_{IC}=A_Ie^{-B_I/(k_BT)}$, $k_{ISC}=\mathrm{HSO}^2A_Se^{-B_S/(k_BT)}$,
  one has $k_{IC}<k_{ISC}$ if and only if
  $B_S(x)-B_I(x)<(k_BT)[2\ln(\mathrm{HSO})+\ln(A_S/A_I)]$.
  The result is a kinetic inequality for the declared two-channel model; it does not
  predict the spin–orbit coupling or the two reorganization energies from first
  principles.

  Sign-convention note: the card writes "the barrier reduction $B_I-B_S$ is less than
  the threshold", but under the card's own definitions that literal statement is false
  (counterexample: `card_literal_form_fails` in `Proofs/Checks.lean`). This artifact
  formalizes the sign-corrected equivalence: $B_S-B_I$ less than the threshold,
  equivalently $B_I-B_S$ greater than the negative of the threshold. The gap is recorded
  in `report.json.premise_gaps`.

  模块布局 / Module layout:
  * `Definitions` — 模型与定义接口：`TwoChannelModel`（正参数）、`barrierIC`、
    `barrierISC`、经由 kernel `ArrheniusInterface` 定义的 `kIC`、`kISC`、
    `barrierReduction`、`threshold`。
  * `Proofs.Core` — 一般指数比较引理、阈值对数恒等式、非负性与正性。
  * `Proofs.Criterion` — 对数比值形式的判据。
  * `Proofs.Checks` — 具体见证与卡片字面方向的反例。
  * `Statements` — 公开定理接口，主定理 `kIC_lt_kISC_iff`。
-/
import Statements
