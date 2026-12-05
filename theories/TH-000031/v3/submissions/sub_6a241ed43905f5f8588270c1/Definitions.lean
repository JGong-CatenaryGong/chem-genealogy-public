/-
  Theory TH-000031 — Internal Conversion versus Intersystem Crossing
  内转换与系间窜越 / Definitions.lean — 模型与定义接口 / model and definition interface

  【中文】本模块定义卡片所声明的双通道无辐射激发态衰减模型：
  * `TwoChannelModel`：正参数 $A_I,A_S,\lambda_I,\lambda_S,k_B,T,\mathrm{HSO}$；
  * `barrierIC`、`barrierISC`：卡片势垒 $B_I(x)=(\lambda_I-x)^2/(4\lambda_I)$、
    $B_S(x)=(\lambda_S-x)^2/(4\lambda_S)$；
  * 两个通道的速率常数经由 kernel 的 `ChemLean.Kernel.ArrheniusInterface` 复用定义：
    $k_{IC}=A_I\exp(-B_I/(k_BT))$、$k_{ISC}=\mathrm{HSO}^2A_S\exp(-B_S/(k_BT))$；
  * `barrierReduction`：势垒降低量 $B_I(x)-B_S(x)$；
  * `threshold`：卡片阈值 $(k_BT)[2\ln(\mathrm{HSO})+\ln(A_S/A_I)]$。

  [English] This module defines the card's two-channel nonradiative excited-state
  decay model:
  * `TwoChannelModel`: positive parameters
    $A_I,A_S,\lambda_I,\lambda_S,k_B,T,\mathrm{HSO}$;
  * `barrierIC`, `barrierISC`: the card's barriers
    $B_I(x)=(\lambda_I-x)^2/(4\lambda_I)$ and
    $B_S(x)=(\lambda_S-x)^2/(4\lambda_S)$;
  * the rate constants of the two channels, defined by reusing the kernel interface
    `ChemLean.Kernel.ArrheniusInterface`:
    $k_{IC}=A_I\exp(-B_I/(k_BT))$ and
    $k_{ISC}=\mathrm{HSO}^2A_S\exp(-B_S/(k_BT))$;
  * `barrierReduction`: the barrier reduction $B_I(x)-B_S(x)$;
  * `threshold`: the card's threshold
    $(k_BT)[2\ln(\mathrm{HSO})+\ln(A_S/A_I)]$.
-/
import ChemLean.Kernel.Kinetics

namespace ICvsISC

open ChemLean.Kernel (ArrheniusInterface PhysicalConstants)

/-- 【中文】双通道无辐射激发态衰减模型。

`A_I`、`A_S` 是内转换（IC）与系间窜越（ISC）通道的正前因子，`lambda_I`、
`lambda_S` 是两个通道的正重组能，`k_B`、`T` 是正 Boltzmann 常数与正温度，
`HSO` 是正的无量纲自旋—轨道耦合因子。所有正性都由结构字段显式携带。

[English] Two-channel nonradiative excited-state decay model.

`A_I` and `A_S` are the positive pre-exponential factors of the internal-conversion
(IC) and intersystem-crossing (ISC) channels, `lambda_I` and `lambda_S` are the
positive reorganization energies of the two channels, `k_B` and `T` are a positive
Boltzmann constant and a positive temperature, and `HSO` is a positive dimensionless
spin–orbit coupling factor. All positivity assumptions are explicit structure fields. -/
structure TwoChannelModel where
  A_I : ℝ
  A_S : ℝ
  lambda_I : ℝ
  lambda_S : ℝ
  k_B : ℝ
  T : ℝ
  HSO : ℝ
  A_I_pos : 0 < A_I
  A_S_pos : 0 < A_S
  lambda_I_pos : 0 < lambda_I
  lambda_S_pos : 0 < lambda_S
  k_B_pos : 0 < k_B
  T_pos : 0 < T
  HSO_pos : 0 < HSO

namespace TwoChannelModel

/-- 【中文】为 kernel 的 Arrhenius 接口准备的物理常数记录：取 `R = k_B`、
`N_A = 1`，即在“每分子能量”约定下把 $k_BT$ 作为热能标度。其余常数取 1，仅用于
满足 `PhysicalConstants` 的接口字段；本模型只通过 `R` 使用该记录。

[English] Physical-constants record used to feed the kernel's Arrhenius interface:
we set `R = k_B` and `N_A = 1`, i.e. the per-molecule energy convention in which
$k_BT$ is the thermal energy scale. The other constants are set to 1 merely to fill the
`PhysicalConstants` interface fields; the model uses the record only through `R`. -/
def constants (M : TwoChannelModel) : PhysicalConstants where
  R := M.k_B
  F := 1
  kB := M.k_B
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := M.k_B_pos
  F_pos := one_pos
  kB_pos := M.k_B_pos
  NA_pos := one_pos
  eCharge_pos := one_pos
  h_pos := one_pos
  cLight_pos := one_pos
  R_eq := by ring
  F_eq := by ring

/-- 【中文】内转换势垒 $B_I(x)=\dfrac{(\lambda_I-x)^2}{4\lambda_I}$。

[English] Internal-conversion barrier
$B_I(x)=\dfrac{(\lambda_I-x)^2}{4\lambda_I}$. -/
noncomputable def barrierIC (M : TwoChannelModel) (x : ℝ) : ℝ :=
  (M.lambda_I - x) ^ 2 / (4 * M.lambda_I)

/-- 【中文】系间窜越势垒 $B_S(x)=\dfrac{(\lambda_S-x)^2}{4\lambda_S}$。

[English] Intersystem-crossing barrier
$B_S(x)=\dfrac{(\lambda_S-x)^2}{4\lambda_S}$. -/
noncomputable def barrierISC (M : TwoChannelModel) (x : ℝ) : ℝ :=
  (M.lambda_S - x) ^ 2 / (4 * M.lambda_S)

/-- 【中文】内转换通道的 kernel Arrhenius 接口：前因子 `A_I`、势垒 `barrierIC x`。

[English] Kernel Arrhenius interface of the internal-conversion channel: pre-exponential
factor `A_I` and barrier `barrierIC x`. -/
noncomputable def channelIC (M : TwoChannelModel) (x : ℝ) : ArrheniusInterface where
  constants := M.constants
  A := M.A_I
  A_pos := M.A_I_pos
  Ea := M.barrierIC x

/-- 【中文】系间窜越通道的 kernel Arrhenius 接口：前因子为
$\mathrm{HSO}^2A_S$（把卡片中的自旋—轨道因子并入前因子）、势垒 `barrierISC x`。

[English] Kernel Arrhenius interface of the intersystem-crossing channel: the
pre-exponential factor is $\mathrm{HSO}^2A_S$ (the card's spin–orbit factor is absorbed
into the prefactor) and the barrier is `barrierISC x`. -/
noncomputable def channelISC (M : TwoChannelModel) (x : ℝ) : ArrheniusInterface where
  constants := M.constants
  A := M.HSO ^ 2 * M.A_S
  A_pos := mul_pos (pow_pos M.HSO_pos 2) M.A_S_pos
  Ea := M.barrierISC x

/-- 【中文】内转换速率常数
$k_{IC}=A_I\exp\!\big(-B_I(x)/(k_BT)\big)$，经由 kernel 的
`ArrheniusInterface.rateConstant` 定义。

[English] Internal-conversion rate constant
$k_{IC}=A_I\exp\!\big(-B_I(x)/(k_BT)\big)$, defined through the kernel's
`ArrheniusInterface.rateConstant`. -/
noncomputable def kIC (M : TwoChannelModel) (x : ℝ) : ℝ :=
  (M.channelIC x).rateConstant M.T

/-- 【中文】系间窜越速率常数
$k_{ISC}=\mathrm{HSO}^2A_S\exp\!\big(-B_S(x)/(k_BT)\big)$，经由 kernel 的
`ArrheniusInterface.rateConstant` 定义。

[English] Intersystem-crossing rate constant
$k_{ISC}=\mathrm{HSO}^2A_S\exp\!\big(-B_S(x)/(k_BT)\big)$, defined through the kernel's
`ArrheniusInterface.rateConstant`. -/
noncomputable def kISC (M : TwoChannelModel) (x : ℝ) : ℝ :=
  (M.channelISC x).rateConstant M.T

/-- 【中文】势垒降低量 $B_I(x)-B_S(x)$：内转换势垒减去系间窜越势垒。

[English] Barrier reduction $B_I(x)-B_S(x)$: the internal-conversion barrier minus the
intersystem-crossing barrier. -/
noncomputable def barrierReduction (M : TwoChannelModel) (x : ℝ) : ℝ :=
  M.barrierIC x - M.barrierISC x

/-- 【中文】卡片阈值 $(k_BT)\,[2\ln(\mathrm{HSO})+\ln(A_S/A_I)]$。

[English] The card's threshold
$(k_BT)\,[2\ln(\mathrm{HSO})+\ln(A_S/A_I)]$. -/
noncomputable def threshold (M : TwoChannelModel) : ℝ :=
  M.k_B * M.T * (2 * Real.log M.HSO + Real.log (M.A_S / M.A_I))

/-- 【中文】把 `kIC` 展开为卡片公式
$A_I\exp(-B_I(x)/(k_BT))$（定义等价，供证明重写使用）。

[English] Unfolds `kIC` to the card's formula
$A_I\exp(-B_I(x)/(k_BT))$ (definitional equality, used for rewriting in proofs). -/
theorem kIC_eq (M : TwoChannelModel) (x : ℝ) :
    M.kIC x = M.A_I * Real.exp (-(M.barrierIC x / (M.k_B * M.T))) := rfl

/-- 【中文】把 `kISC` 展开为卡片公式
$\mathrm{HSO}^2A_S\exp(-B_S(x)/(k_BT))$（定义等价，供证明重写使用）。

[English] Unfolds `kISC` to the card's formula
$\mathrm{HSO}^2A_S\exp(-B_S(x)/(k_BT))$ (definitional equality, used for rewriting in
proofs). -/
theorem kISC_eq (M : TwoChannelModel) (x : ℝ) :
    M.kISC x =
      (M.HSO ^ 2 * M.A_S) * Real.exp (-(M.barrierISC x / (M.k_B * M.T))) := rfl

end TwoChannelModel

end ICvsISC
