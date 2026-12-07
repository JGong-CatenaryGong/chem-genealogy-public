/-
  ChemRelation — Theory
  关系任务入口模块：TH-000053 (Hartree–Fock SCF) ⟹ TH-000075 (势能面驻点分类)。

  【中文】本模块汇总关系工件的全部内容：
  * `Proofs/LeftInterface.lean` —— 左侧 TH-000053 v3（submission `sub_6f891ed09b8aae5e30594e3b`）的接口副本；
  * `Proofs/RightInterface.lean` —— 右侧 TH-000075 v3（submission `sub_6c2d3cf97c81ca9a1a007757`）的接口副本；
  * `Definitions.lean` —— 符号映射与桥前提 `ChemRelation.OrbitalSurfaceBridge`，以及两个具体见证模型；
  * `Proofs.lean` —— 由桥前提与左侧变分最优性推出右侧 Hessian 谱与分类约束的辅助引理；
  * `Statements.lean` —— 主声明 `ChemRelation.Result`、相容性边界引理
    `ChemRelation.flatMode_boundary_of_hfOptimal`，以及两个非空具体见证
    `ChemRelation.fockStationarity_insufficient`（反向不成立）与
    `ChemRelation.exampleModel_pairedSurface_isLocalMinimum`（正向非空）。

  **结论**：关系成立且方向唯一。在显式桥前提之下，左侧 HF 对单一 Slater 行列式的变分最优性蕴含右侧
  驻点的 Hessian 半正定、Morse 指数为零、排除一阶鞍点/过渡态谱/局部极大点，并在 Hessian 非奇异时
  给出局部极小点；反向（由 Fock 方程/自洽解判定分类）不成立，已有具体反例见证。

  [English] This module collects the whole relation artifact:
  * `Proofs/LeftInterface.lean` — interface copy of the left TH-000053 v3 (submission
    `sub_6f891ed09b8aae5e30594e3b`);
  * `Proofs/RightInterface.lean` — interface copy of the right TH-000075 v3 (submission
    `sub_6c2d3cf97c81ca9a1a007757`);
  * `Definitions.lean` — symbol mapping and the bridge premise `ChemRelation.OrbitalSurfaceBridge`, plus
    two concrete witness models;
  * `Proofs.lean` — auxiliary lemmas deriving constraints on the right Hessian spectrum and classification
    from the bridge premise and left variational optimality;
  * `Statements.lean` — the primary declaration `ChemRelation.Result`, the compatibility-boundary lemma
    `ChemRelation.flatMode_boundary_of_hfOptimal`, and the two non-empty concrete witnesses
    `ChemRelation.fockStationarity_insufficient` (the converse fails) and
    `ChemRelation.exampleModel_pairedSurface_isLocalMinimum` (positive non-vacuity).

  **Conclusion**: the relation holds and is one-directional. Under the explicit bridge premise, the left
  HF variational optimality over single Slater determinants implies that the right Hessian is positive
  semidefinite with vanishing Morse index, excludes first-order saddle points / transition-state spectra /
  local maxima, and yields a local minimum when the Hessian is nonsingular; the converse (deciding the
  classification from the Fock equations / a self-consistent solution) fails, with a concrete
  counterexample witness.

  Toolchain: leanprover/lean4:v4.36.0 (Mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions
import Proofs
import Statements
