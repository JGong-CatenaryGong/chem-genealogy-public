import Proofs.Core
import Proofs.Checks

/-!
# 证明汇总 / Aggregator of the proof modules

【中文】本模块汇总各证明模块，供 `Statements.lean` 陈述层引用：
* `Proofs.Core`：冻结轨道 HF 能量的核心代数恒等式
  $E_{HF}(n+c\delta_k)-E_{HF}(n)=c\,\varepsilon_k$，以及 $c=-1$（电离）与
  $c=+1$（电子附着）两个直接推论；
* `Proofs.Checks`：具体数值见证（双轨道模型 $E_{HF}=6$、冻结离子 $1$、差值 $-5=-\varepsilon_1$；
  虚轨道电子亲和势 $-5=-\varepsilon_1$）以及自相互作用 $g_{kk}\ne0$ 与不对称 $g_{ij}\ne g_{ji}$
  导致恒等式失败的反例。

【English】This module aggregates the proof modules for the statement layer
`Statements.lean`:
* `Proofs.Core`: the core algebraic identity of the frozen-orbital HF energy,
  $E_{HF}(n+c\delta_k)-E_{HF}(n)=c\,\varepsilon_k$, together with its two direct consequences
  for $c=-1$ (ionization) and $c=+1$ (electron attachment);
* `Proofs.Checks`: concrete numerical witnesses (the two-orbital model with $E_{HF}=6$, frozen
  ion $1$, difference $-5=-\varepsilon_1$; the virtual-orbital electron affinity
  $-5=-\varepsilon_1$) and counterexamples showing that nonzero self-interaction
  $g_{kk}\ne0$ or asymmetric $g_{ij}\ne g_{ji}$ make the identity fail.
-/
