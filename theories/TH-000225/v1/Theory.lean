/-
ACE — 原子团簇展开的不变性与体阶完备性（TH-000225）入口模块。

层次：
* `Definitions.lean` — 词汇：三维向量与内积、正交变换、原子邻域、相对坐标 Gram 描述量、
  四类不变性谓词、邻居置换对称化算子、体阶 `N` 的密度投影与关联函数、ACE 能量展开、
  完备性前提（闭包意义）与置换不变子模。
* `Statements.lean` — 卡片七条断言的形式化（S1–S7），主定理 `ace_main_theorem`。
* `Proofs.lean` — 聚合结果记录 `Result` 与 kernel 接口对接后的聚合表述。
* `Proofs/Witness.lean` — 具体非平凡性见证（两点邻域、原始投影的非不变性、群阶因子、系数可分辨）。
* `Proofs/KernelBridge.lean` — 与 `ChemLean.Kernel.Symmetry.IsInvariantObservable` 的对接。

English summary: entry module. `Definitions.lean` holds the vocabulary; `Statements.lean` holds
S1–S7 with `ace_main_theorem`; `Proofs.lean` bundles `Result`; `Proofs/Witness.lean` gives concrete
non-vacuity witnesses; `Proofs/KernelBridge.lean` connects to the shared kernel invariance
interface.
-/
import Definitions
import Statements
import Proofs
import Proofs.Witness
import Proofs.KernelBridge
