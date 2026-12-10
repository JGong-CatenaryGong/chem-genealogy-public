import Statements

/-!
  Relation TH-000053 (Hartree–Fock SCF) ⟷ TH-000055 (Hückel MO) — Theory module.

  【中文】关系结论（`regimeLimit`，已证明）：Hückel 分子轨道理论是 Hartree–Fock 自洽场理论在
  零平均场（单电子）极限下的严格退化。
  * 映射：HF 的占据自旋轨道空间取 AO 系数空间 `Fin 3 → ℝ`，单电子部分 `ĥ` 取 Hückel 矩阵
    `H = chain3 P` 的矩阵-向量乘法；Hückel 的 `α`、`β` 就是 `ĥ` 的对角元与成键非对角元；参考占据轨道
    取 `ψ_+`。
  * 退化：库仑与交换算符取零（桥前提 B2）时，Fock 算符 `f̂ = ĥ + Σ(Ĵ_j − K̂_j)` 恰为 `ĥ`
    （`ChemRelation.fock_eq_oneElectron`），因而 Fock 方程 `f̂ψ = εψ` 就是 Hückel 本征方程
    `Hψ = εψ`（`ChemRelation.fock_equation_iff_hückel`）。
  * 结果对应：三碳链的三个久期根 `α + √2β`、`α`、`α − √2β` 都是该 Fock 算符的本征值，对应本征向量
    `ψ_+`、`ψ_0`、`ψ_-`；久期行列式与本征向量存在性互相支持
    （`hückel_eigen_implies_secular`、`secular_implies_fock_eigen`）。
  * 可区分性：平均场非零时 Fock 算符与 `ĥ` 不同（`meanField_distinguishes`），所以这是真极限而非
    恒等；HF 保留的电子相关/平均场内容正是 HMO 丢弃的部分。

  [English] Relation conclusion (`regimeLimit`, proved): Hückel molecular-orbital theory is the exact
  degeneration of Hartree–Fock self-consistent-field theory in the zero-mean-field (one-electron)
  limit.
  * Mapping: the HF spin-orbital space is taken to be the AO coefficient space `Fin 3 → ℝ` and the
    one-electron part `ĥ` is the matrix–vector product of the Hückel matrix `H = chain3 P`; the Hückel
    `α`, `β` are the diagonal and bonded off-diagonal entries of `ĥ`; the reference occupied orbital is
    `ψ_+`.
  * Degeneration: with the Coulomb and exchange operators set to zero (bridge premise B2) the Fock
    operator `f̂ = ĥ + Σ(Ĵ_j − K̂_j)` is exactly `ĥ` (`ChemRelation.fock_eq_oneElectron`), hence the Fock
    equation `f̂ψ = εψ` is the Hückel eigen-equation `Hψ = εψ`
    (`ChemRelation.fock_equation_iff_hückel`).
  * Correspondence of results: the three secular roots `α + √2β`, `α`, `α − √2β` of the three-carbon
    chain are eigenvalues of that Fock operator, with eigenvectors `ψ_+`, `ψ_0`, `ψ_-`; the secular
    determinant and the existence of eigenvectors support each other
    (`hückel_eigen_implies_secular`, `secular_implies_fock_eigen`).
  * Distinguishability: with a nonzero mean field the Fock operator differs from `ĥ`
    (`meanField_distinguishes`), so this is a genuine limit rather than an identity; the
    electron-correlation/mean-field content that HF retains is exactly what HMO discards.
-/

namespace ChemRelation

open HFSCF

/-- 【中文】理论小结：主声明的直接重述，供入口模块引用。

[English] Theory summary: a direct restatement of the main declaration for the entry module. -/
theorem theory_summary (P : HMO.HückelParameters) :
    (hückelHF P).fock orbital = hückelOperator P ∧
    (hückelHF P).IsFockSolution ∧
    (∀ E : ℝ, HMO.SecularEquation (HMO.chain3 P) E →
      ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ (hückelHF P).fock orbital x = E • x) :=
  ⟨(Result P).1, (Result P).2.1, (Result P).2.2.2.1⟩

end ChemRelation
