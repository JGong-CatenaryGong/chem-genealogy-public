/-
  ChemRelation — root module for the relation between
  TH-000027 荧光与磷光 (Fluorescence-Phosphorescence, namespace `FluorPhos`) and
  TH-000038 Stern–Volmer 猝灭 (Stern–Volmer Quenching, namespace `SternVolmer`).

  ## Verdict / 结论

  本关系是 **条件组合**（`conditionalComposition`），不是无条件的蕴含、模型等价或
  结果等价。

  * 左端卡片的主结果是荧光产率
    $\Phi_F=k_F/(k_F+k_{ISC}+k_{IC})$（`FluorPhos.LevelScheme.fluorescenceYield_eq`）
    与磷光/荧光产率比
    $\Phi_P/\Phi_F=(k_{ISC}/k_F)(k_P/(k_P+k_{NR}))$
    （`FluorPhos.LevelScheme.phosphorescenceYield_div_fluorescenceYield`）。
  * 右端卡片的主结果是纯动态猝灭的 Stern–Volmer 关系
    $I_0/I=(k_0+k_q q)/k_0=1+K_{SV}q$，$K_{SV}=k_q/k_0$
    （`SternVolmer.sternVolmer_ratio_eq`）。
  * 两张卡片没有共同的物理参数，左端卡片还把双分子猝灭明确排除在声明的能级方案之外。
    显式桥 `ChemRelation.QuenchingBridge` 取
    $k_0=k_F+k_{ISC}+k_{IC}=K$，并假设纯动态猝灭只给 S₁ 总速率加上
    $k_q q$。在此桥下，`ChemRelation.Result` 证明右端 $I_0/I$ 恰等于左端
    “未猝灭/猝灭荧光产率之比” $(K+k_q q)/K$，且 $K_{SV}=k_q/K$。

  ## 化学内容 / Chemical content

  猝灭通道与荧光、系间窜越、内转换三个 S₁ 通道竞争，因此它把荧光产率和磷光产率
  **按同一因子** $K/(K+k_q q)$ 缩小：
  `ChemRelation.quenchedFluorescenceYield_eq_scale`、
  `ChemRelation.quenchedPhosphorescenceYield_eq_scale`。
  于是左端卡片的标志性比值 $\Phi_P/\Phi_F$ 对纯动态猝灭不变
  （`ChemRelation.quenchedPhosphorescenceRatio_eq`），而 Stern–Volmer 测量的是
  这同一个公共缩放因子的倒数
  （`ChemRelation.sternVolmerRatio_mul_survivingS1Fraction`）。
  这正是两理论之间可严格证明的条件组合：Stern–Volmer 不提供新的 S₁ 分支信息，
  它只是同一个 S₁ 分支方案在加入外部猝灭通道后的可观测标度。

  ## 桥的必要性 / Necessity of the bridge

  `ChemRelation.bridge_necessity` 证明组合不是无条件的：

  * 把 $k_0$ 朴素地取为 $k_F$ 会失败：方案 A 在 $k_q=2,q=3$ 处给出
    $I_0/I=7$，而左端产率比为 $5/2$
    （`ChemRelation.naive_k0_eq_kF_fails`）；差额正是被遗漏的
    $k_{ISC}+k_{IC}=3$。
  * Stern–Volmer 数据不能确定磷光产率：共享全部 S₁ 数据、因而共享全部
    $I_0/I$ 值的方案 A 与方案 C 分别有 $\Phi_P=1/8$ 和 $1/16$
    （`ChemRelation.phosphorescence_not_determined_by_sv`）。
  * 荧光产率本身不足以确定 $K_{SV}$：方案 D 与 E 都有 $\Phi_F=1/2$，
    但在 $k_q=1$ 时 $K_{SV}=1/2$ 与 $1/4$
    （`ChemRelation.fluorescence_yield_insufficient_for_sv`）。

  因此桥前提是实质性的，关系也不是无条件的普遍蕴含。

  ## 不匹配的量 / What is not matched

  右端接口没有 $k_P,k_{NR}$，因而不约束 $\Phi_P$；左端接口没有 $k_q,q$，因而不
  产生 Stern–Volmer 斜率。两侧只在显式桥下对齐 S₁ 总速率与猝灭后的公共标度。
  静态猝灭、三重态猝灭、延迟荧光、光漂白与激发态反应不被本工件覆盖。

  ## 模块布局 / Module layout

  * `Proofs/LeftInterface.lean` — TH-000027 已接受工件（submission
    `sub_a6f1127edf21038bfaa2de7b`，repo commit
    `ce9816bc3f4b1f7ea91a736a2215cf6088ce14f7`）的带来源接口副本，namespace
    `FluorPhos`；
  * `Proofs/RightInterface.lean` — TH-000038 已接受工件（submission
    `sub_d2e369141c46dba5fd34e9ae`，repo commit
    `4707142d96cfd511b2083d739f44aa113c25afdc`）的带来源接口副本，namespace
    `SternVolmer`；
  * `Definitions.lean` — 猝灭后的 S₁ 速率、存活分数、猝灭荧光/磷光产率、显式桥
    `QuenchingBridge`、规范桥与具体能级方案；
  * `Proofs.lean` — 猝灭后产率的代数、与右端 Stern–Volmer 比值的恒等、公共缩放律、
    桥必要性与可区分性；
  * `Statements.lean` — 主声明 `ChemRelation.Result`、`ChemRelation.bridge_necessity`
    与 `ChemRelation.Examples` 中的非空具体见证；
  * `Theory.lean` — 本根模块。

  ## 端点 / Endpoints

  * left: TH-000027, version 3, accepted module `Theory`, primary declaration
    `FluorPhos.LevelScheme.phosphorescenceYield_div_fluorescenceYield`;
  * right: TH-000038, version 3, accepted module `Theory`, primary declaration
    `SternVolmer.sternVolmer_ratio_eq`.

  ## Kernel compatibility / Kernel 兼容性

  两侧均使用 kernel-1.0.0（`kernel_compatibility = same`）；右端工件 import 共享
  kernel 模块 `ChemLean.Kernel.Response`（`AffineResponse`、`QuantityConvention`），
  左端工件不 import kernel 模块。两侧工具链均为 leanprover/lean4:v4.36.0
  （mathlib v4.36.0）。

  未使用任何禁止构造；主声明的公理审计只允许 `propext`、`Classical.choice`、
  `Quot.sound`。
-/
import Statements
