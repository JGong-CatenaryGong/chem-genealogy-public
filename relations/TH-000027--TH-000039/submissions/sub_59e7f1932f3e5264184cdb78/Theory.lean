/-
  ChemRelation — root module for the relation between
  TH-000027 荧光与磷光 (Fluorescence-Phosphorescence, namespace `FluorPhos`) and
  TH-000039 Stokes 位移 (Stokes Shift, namespace `StokesShift`).

  ## Verdict / 结论

  两条已接受卡片级结果分别是**同一条抵消原理**的乘法实例与加法实例：

  * 左端（`FluorPhos.LevelScheme.phosphorescenceYield_div_fluorescenceYield`）：
    $\Phi_P/\Phi_F=(k_{ISC}/k_F)\,(k_P/(k_P+k_{NR}))$。S₁ 总衰变率
    $K=k_F+k_{ISC}+k_{IC}$ 是 $\Phi_F$ 与 $\Phi_P$ 的**公共乘性因子**，在比值中消去，
    所以产率比与 $k_{IC}$ 无关；两个产率本身随 $k_{IC}$ 改变。
  * 右端（`StokesShift.stokes_shift_eq_two_lambda`）：$\Delta E=E_{abs}-E_{em}=2\lambda$。
    0–0 能量 $e_{00}$ 是 $E_{abs}$ 与 $E_{em}$ 的**公共加性偏移**，在差值中消去，
    所以 Stokes 位移与 $e_{00}$ 无关；两个绝对能量本身随 $e_{00}$ 改变。

  乘法形式与加法形式通过 `Real.log` 相互转换（`ChemRelation.log_common_scale`），
  因此两条结果共享同一代数骨架（`ChemRelation.SharedCancellationPattern`）。这是
  **数学巧合**（`mathematicalCoincidence`）：两个被比较的量（无量纲产率比与能量位移）
  没有物理同一性，关系只在显式形式编码桥下成立。

  ## 显式编码桥 / Explicit encoding bridge

  两张卡片都没有给出从五个速率常数到 $(\lambda,e_{00})$ 的字面映射。本工件引入唯一的
  形式编码桥 `ChemRelation.RatioShiftBridge`：

  $$\lambda_B(L)=\frac12\,\frac{\Phi_P}{\Phi_F}
    =\frac12\,\frac{k_{ISC}}{k_F}\,\frac{k_P}{k_P+k_{NR}}.$$

  `ChemRelation.bridgeLam_unique` 证明它是使右端位移等于左端不变量的**唯一** $\lambda$；
  `ChemRelation.bridgeLam_pos_iff` 刻画其正性：在左端卡片假设下
  $0<\lambda_B\iff k_{ISC}>0\land k_P>0$，这正是右端卡片 $\lambda>0$ 适用域在桥下的像。

  ## 主声明 / Main declaration

  `ChemRelation.Result` 在桥下证明：右端主恒等式 $\Delta E=2\lambda$；桥值等于
  `bridgeLam L`；右端位移等于左端产率比；该一致性对任意 $e_{00}'$ 与任意可接受的
  $k_{IC}'$ 成立；$\lambda$ 的唯一性；以及 $E_{abs}=\lambda+e_{00}$、
  $E_{em}=e_{00}-\lambda$。桥前提是 `RatioShiftBridge` 的显式字段，不是全局公理。

  ## 桥的必要性 / Necessity of the bridge

  `ChemRelation.no_universal_implication` 证明：不存在只依赖 S₁ 数据
  $(k_F,k_{ISC},k_{IC})$ 的曲率规则，也不存在只依赖 T₁ 数据 $(k_P,k_{NR})$ 的曲率
  规则，能对所有能级方案复现产率比。因此右端单参数必须同时编码 S₁ 速率比与 T₁ 分支
  因子；“把 $\lambda$ 等同于某个单一速率”的朴素桥必然失效（`naive_s1_bridge_fails`
  给出具体失败值）。桥不是可省略的装饰，关系也不是无条件的普遍蕴含。

  ## 不匹配的量 / What is not matched

  两个产率 $(\Phi_F,\Phi_P)$ 与两个绝对能量 $(E_{abs},E_{em})$ **不**被匹配：
  `left_yield_variation` 与 `right_yield_variation` 分别给出它们随各自 nuisance 参数
  改变、而不变量保持不变的见证。化学上这对应：产率比只由 S₁ 速率比与 T₁ 分支比决定，
  与内转换损失无关；Stokes 位移只由重组能 $2\lambda$ 决定，与 0–0 能量无关。

  ## 非声称 / Non-claims

  * 不声称重组能“就是”产率比；桥 B1 只是形式编码，不做量纲分析或单位换算（桥 B4）。
  * 不声称任何微观因果联系（例如能隙定律把 $\lambda$ 与 $k_{NR}$ 联系起来）；双方卡片
    均未形式化这样的物理桥，本工件不发明它。
  * 不声称模型内等价、结果等价或物理蕴含；只认证桥条件下的不变量对应。
  * 不对真实分子、溶剂效应、温度依赖、谱线形状作任何断言；双方卡片的非声称范围不变。

  ## 模块布局 / Module layout

  * `Proofs/LeftInterface.lean` — TH-000027 已接受工件（submission
    `sub_a6f1127edf21038bfaa2de7b`，repo commit
    `ce9816bc3f4b1f7ea91a736a2215cf6088ce14f7`）的带来源接口副本，namespace
    `FluorPhos`；
  * `Proofs/RightInterface.lean` — TH-000039 已接受工件（submission
    `sub_ac7fe162f522d9c79053609c`，repo commit
    `9f885fb4fde0a3728a81482a8ecbe7cd882c7001`）的带来源接口副本，namespace
    `StokesShift`；
  * `Definitions.lean` — 两个不变量、形式编码桥 `RatioShiftBridge`、`bridgeLam`、
    `canonicalBridge`、左端 nuisance 变换 `withIC`、具体能级方案；
  * `Proofs.lean` — 共享抵消原理、左右两侧的公共扰动与不变量、桥一致性/唯一性/稳定性、
    桥必要性（无 S₁ 单侧桥、无 T₁ 单侧桥、朴素桥具体失效）、取值范围；
  * `Statements.lean` — `ChemRelation.SharedCancellationPattern`、
    `ChemRelation.Result`、`ChemRelation.no_universal_implication`，以及
    `ChemRelation.Examples` 中的非空具体见证；
  * `Theory.lean` — 本根模块。

  ## 端点 / Endpoints

  * left: TH-000027, version 3, accepted module `Theory`, primary declaration
    `FluorPhos.LevelScheme.phosphorescenceYield_div_fluorescenceYield`;
  * right: TH-000039, version 3, accepted module `Theory`, primary declaration
    `StokesShift.stokes_shift_theorem`.

  ## Kernel compatibility / Kernel 兼容性

  两侧均使用 kernel-1.0.0（`kernel_compatibility = same`）；右端工件 import 了共享
  kernel 模块 `ChemLean.Kernel.Units`（`QuantityConvention`），左端工件不 import
  kernel 模块。两侧工具链均为 leanprover/lean4:v4.36.0（mathlib v4.36.0）。

  未使用任何禁止构造；主声明的公理审计只允许 `propext`、`Classical.choice`、
  `Quot.sound`。
-/
import Statements
