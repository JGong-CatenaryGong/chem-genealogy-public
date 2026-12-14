/-
  Relation artifact — entry module for the pair

      left  TH-000028  Förster Resonance Energy Transfer (FRET)          [Forster]
      right TH-000087  Franck–Condon factors / Huang–Rhys Poisson law   [FCPOIS]

  Layout (fixed relation discipline):

  * `Proofs/LeftInterface.lean`  — verbatim interface of TH-000028 v3
    (submission `sub_0c2125bf0220d6f5fb2da864`), imports hoisted;
  * `Proofs/RightInterface.lean` — verbatim interface of TH-000087 v3
    (submission `sub_04525a6ce697185b75ba959f`), imports hoisted;
  * `Definitions.lean` — symbol mapping (`forsterRatio`, `forsterProfile`,
    `fcProfile`) and the explicit bridge `bridgeS q = log (1+q^6)`;
  * `Proofs.lean` — the bridge identity, the forced-bridge theorem, the
    no-affine-bridge theorem, and the distinguishability witnesses;
  * `Statements.lean` — the primary theorem `ChemRelation.Result`, the concrete
    non-vacuity witnesses and the boundary/exclusion lemmas;
  * `Theory.lean` (this file) — entry point importing all of the above.

  Kernel compatibility: both sides are based on kernel-1.0.0
  (`ChemLean.Kernel`); no cross-major version, no same-name modules of different
  versions, so `kernel_compatibility = same`.

  关系工件 —— 入口模块。

  布局（固定关系纪律）：`Proofs/LeftInterface.lean` 为 TH-000028 v3
  （提交 `sub_0c2125bf0220d6f5fb2da864`）的逐字接口副本，import 已提升；
  `Proofs/RightInterface.lean` 为 TH-000087 v3（提交
  `sub_04525a6ce697185b75ba959f`）的逐字接口副本；`Definitions.lean` 给出
  符号映射与显式桥 `bridgeS q = log(1+q^6)`；`Proofs.lean` 证明桥恒等式、
  桥的被迫性、无仿射桥与可区分性见证；`Statements.lean` 给出主定理
  `ChemRelation.Result`、具体非空见证与边界/排除引理；本文件为入口。

  kernel 兼容性：双方均基于 kernel-1.0.0（`ChemLean.Kernel`），无跨 major
  版本、无同名不同版本模块混用，故 `kernel_compatibility = same`。
-/
import Definitions
import Proofs
import Statements
