/-
  Theory TH-000027 — FluorPhos（荧光与磷光 / Fluorescence-Phosphorescence）
  Root module of the formalization artifact. / 形式化工件的根模块。

  【中文】理论卡陈述：设 $k_F$、$k_{ISC}$、$k_{IC}$、$k_P$、$k_{NR}$ 分别为荧光、系间窜越、
  内转换、磷光和三重态非辐射衰变的非负速率常数。若 S₁ 总衰变率 $k_F+k_{ISC}+k_{IC}>0$、
  T₁ 总衰变率 $k_P+k_{NR}>0$，且 $k_F>0$，则
  $$\Phi_F=\frac{k_F}{k_F+k_{ISC}+k_{IC}},\qquad
    \Phi_P=\frac{k_{ISC}}{k_F+k_{ISC}+k_{IC}}\frac{k_P}{k_P+k_{NR}},$$
  且
  $$\frac{\Phi_P}{\Phi_F}=\frac{k_{ISC}}{k_F}\frac{k_P}{k_P+k_{NR}}.$$
  该结论是所声明能级方案的动力学分支计算，并不预测各速率常数本身。

  本工件把“分支比”实现为通道速率除以该态总衰变速率的实数除法
  （`branchingRatio k K = k / K`），把能级方案与全部假设存入 `LevelScheme` 的显式字段，
  并在 `LevelScheme.phosphorescenceYield_div_fluorescenceYield` 中用实域代数证明比值恒等式。
  另提供不经结构的显式变量版本 `phosphorescence_div_fluorescence`，以及两条分支比归一化
  （S₁ 三分支之和为 1、T₁ 两分支之和为 1）与产率符号结论。

  【English】Theory Card statement: let $k_F$, $k_{ISC}$, $k_{IC}$, $k_P$, and $k_{NR}$ be
  nonnegative rate constants for fluorescence, intersystem crossing, internal conversion,
  phosphorescence, and triplet nonradiative decay. Assume the S₁ total decay rate
  $k_F+k_{ISC}+k_{IC}$ is positive, the T₁ total decay rate $k_P+k_{NR}$ is positive, and
  $k_F>0$. Then
  $$\Phi_F=\frac{k_F}{k_F+k_{ISC}+k_{IC}},\qquad
    \Phi_P=\frac{k_{ISC}}{k_F+k_{ISC}+k_{IC}}\frac{k_P}{k_P+k_{NR}},$$
  and
  $$\frac{\Phi_P}{\Phi_F}=\frac{k_{ISC}}{k_F}\frac{k_P}{k_P+k_{NR}}.$$
  This is a kinetic branching calculation for the declared level scheme; it does not predict
  the individual rate constants.

  The artifact implements a branching ratio as the real division of the channel rate by the
  total decay rate of that state (`branchingRatio k K = k / K`), stores the level scheme and
  all assumptions in explicit fields of `LevelScheme`, and proves the ratio identity by
  real-field algebra in `LevelScheme.phosphorescenceYield_div_fluorescenceYield`. It also
  provides a structure-free explicit-variable version `phosphorescence_div_fluorescence`,
  two branching normalizations (the three S₁ fractions sum to one and the two T₁ fractions
  sum to one), and sign statements for the yields.

  Module layout / 模块布局：
  * `Definitions` — `branchingRatio`、`LevelScheme`（五个非负速率常数、$k_F>0$、两个总衰变率
    为正）以及 S₁/T₁ 总速率、荧光/系间窜越/内转换/磷光产率与磷光-荧光比值。
  * `Proofs.Branching` — 分支比非负性、归一化、上界与产率符号。
  * `Proofs.Ratio` — 卡片三条核心陈述；主定理与显式变量版本。
  * `Proofs.Checks` — 两个具体能级方案（`modelA`、`modelB`）的数值产率与比值检查。
  * `Proofs` — 证明模块汇总。
  * `Statements` — 公开陈述层：主定理与各辅助结论的卡片对应接口。

  Scope notes / 范围说明：
  * 只形式化卡片声明的两态（S₁/T₁）能级方案；不引入 T₁→S₁ 反向系间窜越、双分子猝灭、
    延迟荧光或其它附加通道。该适用域边界记录在 report 的 `premise_gaps` 中。
  * 卡片声明该计算“不预测各速率常数本身”；本工件不声称任何速率常数的数值、温度依赖
    或微观起源，也不声称该分支比模型覆盖真实分子的全部光物理过程。
  * 卡片未给出各速率的单位与时间依赖性；本工件在 report 的 `units_conventions` 中约定
    速率常数为同一时间单位下的常数（s⁻¹），产率与比值无量纲。
-/
import Statements
