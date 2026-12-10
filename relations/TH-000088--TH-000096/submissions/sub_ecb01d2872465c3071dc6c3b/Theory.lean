/-
  ChemRelation — root module for the relation between
  TH-000088 Thomas–Reiche–Kuhn Oscillator-Strength Sum Rule (`TRK`) and
  TH-000096 Fluorescence Phasor Universal Semicircle (`PHASOR`).

  ## Verdict / 结论

  本关系是 **条件组合**（`conditionalComposition`），不是无条件的蕴含、模型等价或
  结果等价。

  * 左端卡片的主结果是 Thomas–Reiche–Kuhn 振子强度求和定则
    $\sum_m f_{mn}=1$，其中
    $f_{mn}=2m_e(E_m-E_n)|x_{mn}|^2/\hbar^2$，在显式
    `TRK.CanonicalCommutator` 假设下成立
    （`TRK.Card.card_trk_sum_rule`）。
  * 右端卡片的主结果是单指数荧光衰减相量
    $g=1/(1+(\omega\tau)^2)$、$s=\omega\tau/(1+(\omega\tau)^2)$
    位于普适半圆上（`PHASOR.single_exponential_phasor_on_semicircle`），
    且有限非负归一混合的相量位于同一闭圆盘
    （`PHASOR.mixture_of_single_exponentials_mem_disk`）。
  * 两张卡片没有共同参数。显式桥 `OscillatorPhasorBridge` 把指定基态
    `n0` 处的振子强度识别为混合权重，并把每个标记通道识别为具有正寿命与
    公共非负调制频率的单指数相量。在此桥下，`ChemRelation.Result` 证明：

    1. 权重非负且 $\sum_k f_{k n_0}=1$（左端求和定则）；
    2. 复合相量落在 `PHASOR.phasorDisk` 内；
    3. 零调制频率处复合相量为 `(1,0)`——左端求和定则正是相量的直流归一化；
    4. 存在具体三级见证，权重 `(0,1/3,2/3)`，复合相量 `(3/10,13/30)`；
    5. 在激发态左端振子强度可为负（具体 `-1`），右端非负混合假设失效。

  ## 化学/物理内容 / Chemical and physical content

  左端求和定则提供的是“总跃迁强度归一化”，右端相量理论提供的是“归一化
  频率域响应的几何”。两者可严格组合的部分是：基态振子强度是一族非负且
  归一化的权重，因此可以作为右端混合相量的强度分数；此时左端的求和定则
  恰好是复合相量的零频归一化，右端的凸性/圆盘定理则给出所有调制频率下的
  圆盘隶属。该组合只使用归一化与凸性，不主张两种理论描述同一物理对象。

  ## 桥的必要性 / Necessity of the bridge

  `ChemRelation.compatibility_boundary` 证明组合不是无条件的：二能级例子在
  激发态 `n=1` 处给出 $f_{0,1}=-1$、$\sum_k f_{k,1}=-1$，因此右端
  “非负且归一”的混合前提失败。桥中的基态假设
  $E_{n_0}\le E_k$ 与权重识别 $w_k=f_{k n_0}$ 是实质性前提，不能删除。

  ## 不匹配的量 / What is not matched

  右端接口没有能量、位置矩阵元、$m_e$ 或 $\hbar^2$；左端接口没有寿命、
  调制频率或强度幅度。右端不建模仪器响应与背景；左端不建模荧光衰减或
  发射过程。荧光强度分数是否等于吸收振子强度是一个未由两张卡片建立的
  建模识别，已记入 `report.json.premise_gaps`，本工件不声称其为物理定律。

  ## 模块布局 / Module layout

  * `Proofs/LeftInterface.lean` — TH-000088 已接受工件（submission
    `sub_292b4459d0e79bd249270a80`，repo commit
    `2caeb7e3a17581b331298d0f12d81c49230eae59`）的带来源接口副本，
    namespace `TRK`；
  * `Proofs/RightInterface.lean` — TH-000096 已接受工件（submission
    `sub_96b5e50d1b3111b851bfe80b`，repo commit
    `0fee86caedfb738aa15a0dcb495da8613a4938cb`）的带来源接口副本，
    namespace `PHASOR`；
  * `Definitions.lean` — 显式桥 `OscillatorPhasorBridge` 与复合相量
    `bridgePhasor`；
  * `Proofs.lean` — 非负性、归一化、主组合定理、直流推论、边界引理与具体
    三级见证；
  * `Statements.lean` — 主声明 `ChemRelation.Result`、
    `ChemRelation.compatibility_boundary` 与 `ChemRelation.Examples`；
  * `Theory.lean` — 本根模块。

  ## 端点 / Endpoints

  * left: TH-000088, version 3, accepted module `Theory`, primary declaration
    `TRK.Card.card_trk_sum_rule`;
  * right: TH-000096, version 3, accepted module `Theory`, primary declaration
    `PHASOR.single_exponential_phasor_on_semicircle`.

  ## Kernel compatibility / Kernel 兼容性

  两侧均使用 kernel-1.0.0（`kernel_compatibility = same`）；左端工件 import
  共享 kernel 模块 `ChemLean.Kernel.Units`（`SIUnit.joule` 往返），右端工件
  import `ChemLean.Kernel.Units`（`QuantityConvention`）。两侧工具链均为
  leanprover/lean4:v4.36.0（mathlib v4.36.0）。

  未使用任何禁止构造；主声明的公理审计只允许 `propext`、`Classical.choice`、
  `Quot.sound`。
-/
import Statements
