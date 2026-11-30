/-
理想溶液、Raoult 定律与混合热力学（TH-000120）的证明汇总入口。

按依赖顺序导入各证明模块：

  Proofs/Main.lean           主定理 `statement_holds`、混合量定理与 Raoult 定律；
  Proofs/Nontriviality.lean  非空性 / 非平凡性检查；
  Proofs/Audit.lean          公理与陈述审计（只做诊断输出，不新增内容）。

本文件本身不新增任何定理，只保证整条证明链可以被一次性编译。
-/
import Proofs.Main
import Proofs.Nontriviality
