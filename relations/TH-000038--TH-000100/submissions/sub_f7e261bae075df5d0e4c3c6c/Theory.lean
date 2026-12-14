/-
  ChemRelation — root module for the relation between
  TH-000038 Stern–Volmer 猝灭 (Stern–Volmer Quenching, namespace `SternVolmer`)
  and TH-000100 Strickler–Berg 积分吸收–发射关系 (Strickler–Berg Integrated
  Absorption–Emission Relation, namespace `SB`).

  ## Verdict / 结论

  本关系是 **条件组合**（`conditionalComposition`），不是无条件的蕴含、
  模型等价或结果等价。

  * 左端卡片的主结果是纯动态猝灭的 Stern–Volmer 关系
    $I_0/I=(k_0+k_q q)/k_0=1+K_{SV}q$，$K_{SV}=k_q/k_0$
    （`SternVolmer.sternVolmer_ratio_eq`），以及同一比值的寿命读数
    $\tau_0/\tau(q)=1+K_{SV}q$
    （`SternVolmer.sternVolmer_lifetime_ratio_eq`）。
  * 右端卡片的主结果是 Strickler–Berg 辐射速率
    $k_r=\tau_0^{-1}=\kappa n^2\langle\tilde\nu_f^{-3}\rangle_{Av}^{-1}
    (g_l/g_u)\int\varepsilon\,d\ln\tilde\nu$
    （`SB.sbRate` / `SB.bandRate`，带恒等式
    `SB.bandRate_eq_sum_lineRates`），并在寿命条款中区分**辐射**寿命
    $\tau_0=k_r^{-1}$ 与存在非辐射通道时的**实测**寿命
    $\tau=(k_r+k_{nr})^{-1}$
    （`SB.observedLifetime_lt_radiativeLifetime`、
    `SB.observedLifetime_eq_radiativeLifetime_iff`），同时定义荧光量子产率
    $\Phi_f=k_r/(k_r+k_{nr})$（`SB.fluorescenceYield`）。
  * 显式桥 `ChemRelation.QuenchingBridge` 取 $k_0=k_r+k_{nr}$：左端
    本征衰变率是未猝灭的**总**衰变率（实测寿命的倒数），并把纯动态猝灭
    实现为附加非辐射通道 $k_{nr}\mapsto k_{nr}+k_q q$。

  在此桥下，`ChemRelation.Result` 证明左端 $I_0/I$ 恰等于右端荧光产率比
  $\Phi_f(0)/\Phi_f(q)$，也恰等于右端实测寿命比 $\tau(0)/\tau(q)$；两者都
  等于 $(k_r+k_{nr}+k_q q)/(k_r+k_{nr})$，且
  $K_{SV}=k_q/(k_r+k_{nr})$。左端本征/猝灭寿命分别等于右端未猝灭/猝灭后
  实测寿命。

  ## 化学内容 / Chemical content

  Stern–Volmer 比值并不直接测量右端卡片的辐射速率 $k_r$。它测量的是
  *总*衰变率之比：猝灭通道与辐射、非辐射通道竞争，把荧光产率按
  $\Phi_f(q)=\Phi_f(0)/(1+K_{SV}q)$ 缩小。因此
  $$I_0/I=\frac{\Phi_f(0)}{\Phi_f(q)}=\frac{\tau(0)}{\tau(q)}$$
  是两理论之间可严格证明的公共标度关系
  （`ChemRelation.bridge_agreement`、
  `ChemRelation.yieldRatio_eq_observedLifetimeRatio`）。右端卡片对辐射寿命
  与实测寿命的区分正是桥必须取 $k_0=k_r+k_{nr}$ 的原因。

  ## 桥的必要性 / Necessity of the bridge

  `ChemRelation.bridge_necessity` 证明组合不是无条件的：

  * 把 $k_0$ 朴素地取为 $k_r$ 会失败，且误差恰为
    $k_q q\,k_{nr}/(k_r(k_r+k_{nr}))$
    （`ChemRelation.sternVolmer_naive_defect`）：$k_r=k_{nr}=k_q=q=1$ 时
    左端比值为 $2$，右端产率比为 $3/2$
    （`ChemRelation.naive_k0_eq_kr_fails`）。
  * $k_r$ 单独不能确定左端响应：共享 $k_r$、不同 $k_{nr}$ 的体系有不同的
    $K_{SV}$（`ChemRelation.sbRadiativeRate_not_determine_sternVolmer`）。
  * 左端响应不能确定 $k_r$：共享 $k_0=2$ 的体系给出相同的全部
    Stern–Volmer 比值，但右端辐射寿命为 $1$ 或 $1/2$
    （`ChemRelation.sternVolmer_not_determine_sbRadiativeRate`）。
  * 无辐射通道极限：$k_{nr}=0$ 时朴素识别重新成立
    （`ChemRelation.yieldRatio_knr_zero`），故失效确实只来自 $k_{nr}>0$。

  ## 不匹配的量 / What is not matched

  右端接口的谱带参数 $\kappa,n,g_l,g_u,\tilde\nu_i,\varepsilon_i$ 只通过
  $k_r$ 进入本关系（`bandBridge` 用 `SB.bandRate_pos` 提供正性）；本工件的
  关系定理不检验右端的带形/跃迁矩假设，也不检验左端的单荧光团、纯动态
  猝灭假设。静态猝灭、可及/不可及荧光团混合、三重态猝灭、延迟荧光与
  激发态反应不被本工件覆盖。

  ## 模块布局 / Module layout

  * `Proofs/LeftInterface.lean` — TH-000038 已接受工件（submission
    `sub_d2e369141c46dba5fd34e9ae`，repo commit
    `4707142d96cfd511b2083d739f44aa113c25afdc`）的带来源接口副本，namespace
    `SternVolmer`；
  * `Proofs/RightInterface.lean` — TH-000100 已接受工件（submission
    `sub_6cd536c5554741cd8649bf75`，repo commit
    `80575c08754ca9a5d4da24fa1fb715c539593f7c`）的带来源接口副本，namespace
    `SB`；
  * `Definitions.lean` — 未猝灭/猝灭总速率、右端猝灭产率与两种比值、显式桥
    `QuenchingBridge`、规范桥与谱带桥；
  * `Proofs.lean` — 正性、右端产率/寿命比、与左端 Stern–Volmer 比值的恒等、
    桥必要性（精确缺陷与可区分性）与无辐射通道极限；
  * `Statements.lean` — 主声明 `ChemRelation.Result`、
    `ChemRelation.bridge_necessity` 与 `ChemRelation.Examples` 中的非空具体
    见证；
  * `Theory.lean` — 本根模块。

  ## 端点 / Endpoints

  * left: TH-000038, version 3, accepted module `Theory`, primary declaration
    `SternVolmer.sternVolmer_ratio_eq` (lifetime reading:
    `SternVolmer.sternVolmer_lifetime_ratio_eq`);
  * right: TH-000100, version 3, accepted module `Theory`, principal
    declarations `SB.strickler_berg_theorem` and
    `SB.observedLifetime_lt_radiativeLifetime`; used here:
    `SB.fluorescenceYield`, `SB.observedLifetime`, `SB.radiativeLifetime`,
    `SB.observedLifetime_lt_radiativeLifetime`,
    `SB.observedLifetime_eq_radiativeLifetime_iff`, `SB.bandRate`,
    `SB.bandRate_pos`.

  ## Kernel compatibility / Kernel 兼容性

  两侧均使用 kernel-1.0.0（`kernel_compatibility = same`）；右端工件 import
  共享 kernel 模块 `ChemLean.Kernel.Dimensions`、`ChemLean.Kernel.Units`，
  左端工件 import `ChemLean.Kernel.Response`。两侧工具链均为
  leanprover/lean4:v4.36.0（mathlib v4.36.0）。

  未使用任何禁止构造；主声明的公理审计只允许 `propext`、`Classical.choice`、
  `Quot.sound`。
-/
import Statements
