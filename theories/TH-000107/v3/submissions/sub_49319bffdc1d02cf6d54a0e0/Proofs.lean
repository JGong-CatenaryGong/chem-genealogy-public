/-
  Theory TH-000107 — FUND（热力学基本关系 / Fundamental Thermodynamic Relation）
  Proofs.lean — 证明模块汇总 / aggregator of the proof modules

  【中文】本模块汇总证明模块，供陈述层 `Statements.lean` 引用：
  * `Proofs.Core`：共轭变量的线性代数（`clm_pi_apply`、`clm_state_decompose`）与全微分
    恒等式（`differential_identity`、`directional_identity`、`extended_identity`）；
  * `Proofs.Path`：路径积分、路径无关性与直线路径推论
    （`path_integral_core`、`path_independent_core`、`segment_core`）；
  * `Proofs.Checks`：非平凡性与数值见证（线性模型 $U=2S-3V+5n$、$T=2$、$p=3$、$\mu=5$、
    $\mathrm{d}U=11$；扩展模型 $Y=7$；去掉共轭项后数值改变）。

  【English】This module aggregates the proof modules for the statement layer
  `Statements.lean`:
  * `Proofs.Core`: the linear algebra of the conjugate variables (`clm_pi_apply`,
    `clm_state_decompose`) and the total-differential identities (`differential_identity`,
    `directional_identity`, `extended_identity`);
  * `Proofs.Path`: path integrals, path independence, and the straight-path corollary
    (`path_integral_core`, `path_independent_core`, `segment_core`);
  * `Proofs.Checks`: nontriviality and numerical witnesses (the linear model
    $U=2S-3V+5n$ with $T=2$, $p=3$, $\mu=5$, $\mathrm{d}U=11$; the extended model with
    $Y=7$; the change of value when a conjugate term is dropped).
-/
import Proofs.Core
import Proofs.Path
import Proofs.Checks
