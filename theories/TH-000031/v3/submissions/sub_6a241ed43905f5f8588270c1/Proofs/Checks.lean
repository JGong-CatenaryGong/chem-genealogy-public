/-
  Theory TH-000031 — Internal Conversion versus Intersystem Crossing
  内转换与系间窜越 / Proofs/Checks.lean — 非平凡性检查与反例
  Nontriviality checks and counterexamples

  【中文】本模块给出具体数值见证，说明主判据非空非平凡：
  1. `barrierWitness`（$A_I=A_S=1$、$\lambda_I=2$、$\lambda_S=1$、$k_B=T=1$、
     $\mathrm{HSO}=1$、$x=0$）：势垒降低使 $k_{IC}<k_{ISC}$，判据成立；
  2. `hsoWitness`（$\lambda_I=\lambda_S=1$、$\mathrm{HSO}=2$）：势垒相同，但
     $\mathrm{HSO}^2>1$ 的前因子使 $k_{IC}<k_{ISC}$，判据仍成立；
  3. `penaltyWitness`（$A_I=4$、$A_S=\mathrm{HSO}=1$、$\lambda_I=\lambda_S=1$）：
     势垒相同但前因子劣势使 $k_{IC}>k_{ISC}$，判据不成立——说明判据不是恒真；
  4. `card_literal_form_fails`：对 `barrierWitness` 机器检查卡片字面方向
     “$B_I-B_S<$ 阈值”为假，从而为 `report.json` 中记录的符号约定缺口提供证据。

  [English] This module gives concrete numerical witnesses showing that the primary
  criterion is nonempty and nontrivial:
  1. `barrierWitness` ($A_I=A_S=1$, $\lambda_I=2$, $\lambda_S=1$, $k_B=T=1$,
     $\mathrm{HSO}=1$, $x=0$): the barrier reduction makes $k_{IC}<k_{ISC}$ and the
     criterion holds;
  2. `hsoWitness` ($\lambda_I=\lambda_S=1$, $\mathrm{HSO}=2$): the barriers are equal,
     but the prefactor $\mathrm{HSO}^2>1$ makes $k_{IC}<k_{ISC}$; the criterion still
     holds;
  3. `penaltyWitness` ($A_I=4$, $A_S=\mathrm{HSO}=1$, $\lambda_I=\lambda_S=1$): the
     barriers are equal but the prefactor disadvantage makes $k_{IC}>k_{ISC}$, so the
     criterion fails — it is not vacuously true;
  4. `card_literal_form_fails`: for `barrierWitness`, the card's literal orientation
     "$B_I-B_S<$ threshold" is machine-checked to be false, providing evidence for the
     sign-convention gap recorded in `report.json`.
-/
import Proofs.Criterion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace ICvsISC

open TwoChannelModel

/-- 【中文】见证模型 1：$A_I=A_S=1$、$\lambda_I=2$、$\lambda_S=1$、$k_B=T=1$、
$\mathrm{HSO}=1$。此时 $B_I(0)=1/2$，$B_S(0)=1/4$。

[English] Witness model 1: $A_I=A_S=1$, $\lambda_I=2$, $\lambda_S=1$, $k_B=T=1$,
$\mathrm{HSO}=1$. Here $B_I(0)=1/2$ and $B_S(0)=1/4$. -/
def barrierWitness : TwoChannelModel where
  A_I := 1
  A_S := 1
  lambda_I := 2
  lambda_S := 1
  k_B := 1
  T := 1
  HSO := 1
  A_I_pos := one_pos
  A_S_pos := one_pos
  lambda_I_pos := by norm_num
  lambda_S_pos := one_pos
  k_B_pos := one_pos
  T_pos := one_pos
  HSO_pos := one_pos

/-- 【中文】见证模型 2：$\lambda_I=\lambda_S=1$、$\mathrm{HSO}=2$、其余为 1。
两个势垒相等，但系间窜越前因子为 $\mathrm{HSO}^2A_S=4$。

[English] Witness model 2: $\lambda_I=\lambda_S=1$, $\mathrm{HSO}=2$, all others 1.
The two barriers are equal, but the intersystem-crossing prefactor is
$\mathrm{HSO}^2A_S=4$. -/
def hsoWitness : TwoChannelModel where
  A_I := 1
  A_S := 1
  lambda_I := 1
  lambda_S := 1
  k_B := 1
  T := 1
  HSO := 2
  A_I_pos := one_pos
  A_S_pos := one_pos
  lambda_I_pos := one_pos
  lambda_S_pos := one_pos
  k_B_pos := one_pos
  T_pos := one_pos
  HSO_pos := by norm_num

/-- 【中文】见证模型 3：$A_I=4$、$A_S=\mathrm{HSO}=1$、$\lambda_I=\lambda_S=1$、
$k_B=T=1$。两个势垒相等，但内转换前因子是系间窜越的 4 倍。

[English] Witness model 3: $A_I=4$, $A_S=\mathrm{HSO}=1$, $\lambda_I=\lambda_S=1$,
$k_B=T=1$. The two barriers are equal, but the internal-conversion prefactor is four
times the intersystem-crossing prefactor. -/
def penaltyWitness : TwoChannelModel where
  A_I := 4
  A_S := 1
  lambda_I := 1
  lambda_S := 1
  k_B := 1
  T := 1
  HSO := 1
  A_I_pos := by norm_num
  A_S_pos := one_pos
  lambda_I_pos := one_pos
  lambda_S_pos := one_pos
  k_B_pos := one_pos
  T_pos := one_pos
  HSO_pos := one_pos

/-- 【中文】见证 1 的内转换势垒：$B_I(0)=1/2$。

[English] Internal-conversion barrier of witness 1: $B_I(0)=1/2$. -/
theorem barrierWitness_barrierIC : barrierWitness.barrierIC 0 = 1 / 2 := by
  norm_num [TwoChannelModel.barrierIC, barrierWitness]

/-- 【中文】见证 1 的系间窜越势垒：$B_S(0)=1/4$。

[English] Intersystem-crossing barrier of witness 1: $B_S(0)=1/4$. -/
theorem barrierWitness_barrierISC : barrierWitness.barrierISC 0 = 1 / 4 := by
  norm_num [TwoChannelModel.barrierISC, barrierWitness]

/-- 【中文】见证 1 的内转换速率：$k_{IC}(0)=e^{-1/2}$。

[English] Internal-conversion rate of witness 1: $k_{IC}(0)=e^{-1/2}$. -/
theorem barrierWitness_kIC : barrierWitness.kIC 0 = Real.exp (-(1 / 2)) := by
  rw [TwoChannelModel.kIC_eq]
  norm_num [TwoChannelModel.barrierIC, barrierWitness]

/-- 【中文】见证 1 的系间窜越速率：$k_{ISC}(0)=e^{-1/4}$。

[English] Intersystem-crossing rate of witness 1: $k_{ISC}(0)=e^{-1/4}$. -/
theorem barrierWitness_kISC : barrierWitness.kISC 0 = Real.exp (-(1 / 4)) := by
  rw [TwoChannelModel.kISC_eq]
  norm_num [TwoChannelModel.barrierISC, barrierWitness]

/-- 【中文】见证 1 中 $k_{IC}(0)<k_{ISC}(0)$：势垒降低使系间窜越更快。

[English] In witness 1, $k_{IC}(0)<k_{ISC}(0)$: the barrier reduction makes intersystem
crossing faster. -/
theorem barrierWitness_kIC_lt_kISC : barrierWitness.kIC 0 < barrierWitness.kISC 0 := by
  rw [barrierWitness_kIC, barrierWitness_kISC]
  exact Real.exp_lt_exp.mpr (by norm_num)

/-- 【中文】见证 1 满足主判据的右端：$B_S(0)-B_I(0)=-1/4<0=$ 阈值。

[English] Witness 1 satisfies the right-hand side of the primary criterion:
$B_S(0)-B_I(0)=-1/4<0=$ the threshold. -/
theorem barrierWitness_condition :
    barrierWitness.barrierISC 0 - barrierWitness.barrierIC 0 < barrierWitness.threshold := by
  rw [barrierWitness_barrierIC, barrierWitness_barrierISC]
  unfold TwoChannelModel.threshold
  norm_num [barrierWitness, Real.log_one]

/-- 【中文】见证 1 中势垒降低量为 $1/4$。

[English] The barrier reduction in witness 1 equals $1/4$. -/
theorem barrierWitness_barrierReduction : barrierWitness.barrierReduction 0 = 1 / 4 := by
  unfold TwoChannelModel.barrierReduction
  rw [barrierWitness_barrierIC, barrierWitness_barrierISC]
  norm_num

/-- 【中文】见证 1 的阈值为 $0$。

[English] The threshold of witness 1 equals $0$. -/
theorem barrierWitness_threshold : barrierWitness.threshold = 0 := by
  unfold TwoChannelModel.threshold
  norm_num [barrierWitness, Real.log_one]

/-- 【中文】机器检查：卡片字面形式（“势垒降低量 $B_I-B_S$ 小于阈值”）在见证 1 上
为假——$k_{IC}<k_{ISC}$ 成立，而 $B_I-B_S<\text{阈值}$ 不成立。这就是
`report.json.premise_gaps` 中符号约定缺口的证据。

[English] Machine check: the card's literal form ("the barrier reduction $B_I-B_S$ is
less than the threshold") fails on witness 1 — $k_{IC}<k_{ISC}$ holds while
$B_I-B_S<\text{threshold}$ does not. This is the evidence for the sign-convention gap in
`report.json.premise_gaps`. -/
theorem card_literal_form_fails :
    ¬ (barrierWitness.kIC 0 < barrierWitness.kISC 0 ↔
        barrierWitness.barrierReduction 0 < barrierWitness.threshold) := by
  intro h
  have hP : barrierWitness.kIC 0 < barrierWitness.kISC 0 := barrierWitness_kIC_lt_kISC
  have hQ : barrierWitness.barrierReduction 0 < barrierWitness.threshold := h.mp hP
  rw [barrierWitness_barrierReduction, barrierWitness_threshold] at hQ
  norm_num at hQ

/-- 【中文】见证 2 的两个势垒相等：$B_S(0)-B_I(0)=0$。

[English] The two barriers of witness 2 are equal: $B_S(0)-B_I(0)=0$. -/
theorem hsoWitness_barriers_eq : hsoWitness.barrierISC 0 - hsoWitness.barrierIC 0 = 0 := by
  norm_num [TwoChannelModel.barrierISC, TwoChannelModel.barrierIC, hsoWitness]

/-- 【中文】见证 2 中 $k_{IC}(0)<k_{ISC}(0)$：势垒相同，但
$\mathrm{HSO}^2=4>1$ 的前因子使系间窜越更快。

[English] In witness 2, $k_{IC}(0)<k_{ISC}(0)$: the barriers are equal, but the
prefactor $\mathrm{HSO}^2=4>1$ makes intersystem crossing faster. -/
theorem hsoWitness_kIC_lt_kISC : hsoWitness.kIC 0 < hsoWitness.kISC 0 := by
  rw [TwoChannelModel.kIC_eq, TwoChannelModel.kISC_eq]
  norm_num [TwoChannelModel.barrierIC, TwoChannelModel.barrierISC, hsoWitness]
  nlinarith [Real.exp_pos (-(1 / 4))]

/-- 【中文】见证 2 满足主判据的右端：$0<2\ln 2=$ 阈值。

[English] Witness 2 satisfies the right-hand side of the primary criterion:
$0<2\ln 2=$ the threshold. -/
theorem hsoWitness_condition :
    hsoWitness.barrierISC 0 - hsoWitness.barrierIC 0 < hsoWitness.threshold := by
  rw [hsoWitness_barriers_eq]
  unfold TwoChannelModel.threshold
  norm_num [hsoWitness, Real.log_one]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- 【中文】见证 3 中 $k_{IC}(0)>k_{ISC}(0)$：势垒相同，但前因子劣势使内转换更快。
该检查说明主判据不是恒真。

[English] In witness 3, $k_{IC}(0)>k_{ISC}(0)$: the barriers are equal, but the
prefactor disadvantage makes internal conversion faster. This check shows that the
primary criterion is not vacuously true. -/
theorem penaltyWitness_kISC_le_kIC : penaltyWitness.kISC 0 ≤ penaltyWitness.kIC 0 := by
  rw [TwoChannelModel.kIC_eq, TwoChannelModel.kISC_eq]
  norm_num [TwoChannelModel.barrierIC, TwoChannelModel.barrierISC, penaltyWitness]
  nlinarith [Real.exp_pos (-(1 / 4))]

/-- 【中文】见证 3 中主判据不成立（由 `penaltyWitness_kISC_le_kIC` 直接得到）。

[English] The primary criterion fails in witness 3 (immediate from
`penaltyWitness_kISC_le_kIC`). -/
theorem penaltyWitness_not_lt : ¬ (penaltyWitness.kIC 0 < penaltyWitness.kISC 0) :=
  not_lt.mpr penaltyWitness_kISC_le_kIC

/-- 【中文】见证 3 不满足主判据的右端：$B_S(0)-B_I(0)=0$，而阈值为
$\ln(1/4)<0$。

[English] Witness 3 fails the right-hand side of the primary criterion:
$B_S(0)-B_I(0)=0$ while the threshold is $\ln(1/4)<0$. -/
theorem penaltyWitness_condition_false :
    ¬ (penaltyWitness.barrierISC 0 - penaltyWitness.barrierIC 0 < penaltyWitness.threshold) := by
  unfold TwoChannelModel.barrierISC TwoChannelModel.barrierIC TwoChannelModel.threshold
  norm_num [penaltyWitness, Real.log_one]
  have hlog : Real.log (1 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  exact hlog.le

end ICvsISC
