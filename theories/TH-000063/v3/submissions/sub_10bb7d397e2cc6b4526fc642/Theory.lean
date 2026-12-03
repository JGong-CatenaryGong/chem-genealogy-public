/-
  Theory TH-000063 — Symmetry-Adapted Basis Block Diagonalization
  (对称性匹配基的分块对角化)

  Theory Card (statement_en). Let $\\hat H$ be invariant under every operation of a finite
  point group, and let symmetry-adapted functions $\\chi_{\\mu}^{\\Gamma}$ transform as
  irreducible representation Γ. For $\\Gamma \\ne \\Gamma'$,
  $\\langle \\chi_{\\mu}^{\\Gamma} | \\hat H | \\chi_{\\nu}^{\\Gamma'} \\rangle = 0$ and
  $\\langle \\chi_{\\mu}^{\\Gamma} | \\chi_{\\nu}^{\\Gamma'} \\rangle = 0$. Consequently the
  generalized eigenvalue problem $H C = S C E$ has no matrix elements between different
  irreducible representations and can be solved separately within each block. A
  symmetry-adapted basis changes only the representation of the problem: with no further
  truncation, the complete set of eigenvalues and energies is unchanged.

  Theory Card (statement_zh). 设 $\\hat H$ 在有限点群的每个操作下不变，对称性匹配函数
  $\\chi_{\\mu}^{\\Gamma}$ 按不可约表示 Γ 变换。对 $\\Gamma \\ne \\Gamma'$，
  $\\langle \\chi_{\\mu}^{\\Gamma} | \\hat H | \\chi_{\\nu}^{\\Gamma'} \\rangle = 0$ 且
  $\\langle \\chi_{\\mu}^{\\Gamma} | \\chi_{\\nu}^{\\Gamma'} \\rangle = 0$。因此广义本征值问题
  $H C = S C E$ 在不同不可约表示之间没有矩阵元，可在各对称块内分别求解。对称性匹配只改变
  问题的表示；不作进一步截断时，完整本征值集合与能量不变。

  Module layout / 模块结构:
  * `Definitions` — the point-group action on a direct sum of symmetry blocks
    (`pointGroupAction`), invariant operators (`IsPointGroupInvariant`), block components
    (`blockComponent`, `SupportedIn`); symmetry labels (`symmetryLabel`), block-diagonal
    matrices (`IsBlockDiagonal`), symmetry-reduced blocks (`blockSub`), generalized
    eigenpairs (`IsGenEigenpair`); the symmetry-adapted basis (`adaptedBasisVec`) and the
    matrix of an operator in that basis (`matrixOfOperator`).
    定义：对称块直和上的点群作用、不变算子、块分量、对称标记、分块对角矩阵、对称约化块、
    广义本征对、对称性匹配基与算子矩阵。
  * `Proofs.Group` — the selection rule: the `(s,t)` block component of an invariant operator
    intertwines the two irreducible representations and vanishes when they are inequivalent
    (Schur's lemma).
    选择定则：不变算子的块分量是缠结算子，不可约表示不等价时为零（Schur 引理）。
  * `Proofs.Matrix` — block-diagonal matrix algebra: blockwise matrix-vector action, the
    equivalence between full and blockwise generalized eigenpairs (`genEigen_iff_exists_block`),
    definite block labels of eigenvectors (`genEigen_block_components`), and invariance of the
    generalized spectrum under an invertible change of basis (`genEigen_congruence`).
    分块对角矩阵代数：分块矩阵向量作用、整体与分块广义本征对的等价、本征向量的确定对称标记、
    以及可逆基变换下广义谱的不变性。
  * `Proofs.Bridge` — block diagonalization of the matrix of an invariant operator in a
    symmetry-adapted basis (`matrixOfOperator_blockDiagonal`) and the kernel interface
    instantiations (`ChemLean.Kernel.SymmetryAction`,
    `ChemLean.Kernel.SelectionRuleInterface`).
    对称性匹配基下不变算子矩阵的分块对角化，以及 kernel 接口实例化。
  * `Statements` — the public results and concrete non-triviality witnesses
    (`SYMBLK.Witness`).
    公开结果与具体非平凡性见证。

  Scope notes / 范围说明. The Hamiltonian block structure is *derived* from point-group
  invariance and inequivalence of the irreducible representations (Schur's lemma), with no
  extra hypothesis. The block structure of the overlap matrix `S` — orthogonality of basis
  functions belonging to different irreducible representations — is carried as an explicit
  hypothesis `IsBlockDiagonal b S`, reflecting the physical premise that the L² inner product
  is invariant under the point-group action; this is recorded in `report.json`
  (`premise_gaps`, category `model_assumption`). For an orthonormal symmetry-adapted basis
  (`S = 1`) the hypothesis is automatic and is witnessed by
  `SYMBLK.Witness.twoBlockS_blockDiagonal`.

  哈密顿量的分块结构由点群不变性与不可约表示的不等价性（Schur 引理）推导，无需额外假设；
  重叠矩阵 `S` 的分块结构（不同不可约表示基函数正交）作为显式假设 `IsBlockDiagonal b S`
  给出，反映 L² 内积在点群作用下不变的物理前提，记录于 `report.json` 的 `premise_gaps`
  （类别 `model_assumption`）。若对称性匹配基正交归一（`S = 1`），该假设自动成立。

  Toolchain / 工具链: leanprover/lean4:v4.36.0 (mathlib v4.36.0) and kernel-1.0.0,
  matching the task payload. Only the minimal Mathlib modules needed for representation
  theory, linear algebra, matrices and real numbers are imported; the umbrella `Mathlib`
  module is deliberately avoided. / 工具链与任务载荷一致；仅按需引入最小 Mathlib 模块，
  不使用全量 `import Mathlib`。
-/
import Statements
