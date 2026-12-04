/-
  Theory TH-000062 — MPA（Mulliken 布居分析 / Mulliken Population Analysis）
  Definitions.lean — 模型接口与布居量定义 / model interface and population definitions

  【中文】本模块把理论卡中的 Mulliken 布居分析实现为“重叠平分”的代数模型：
  * `PopulationModel` 携带实 LCAO 系数 `coeff`、轨道占据数 `occ`、重叠矩阵 `overlap`、
    基函数到原子的归属 `atomOf` 与核电荷 `nuclearCharge`；
  * 密度矩阵 $P_{\mu\nu}=\sum_i n_i c_{\mu i} c_{\nu i}$（`densityMatrixOf`）；
  * Mulliken 对角元 $(PS)_{\mu\mu}$（`psDiagonalOf`）；
  * 基函数总布居 $N_\mu=\sum_i n_i[c_{\mu i}^2+\sum_{\nu\ne\mu}c_{\mu i}c_{\nu i}S_{\mu\nu}]$
    （`grossPopulationBasisOf`，逐字采用卡片公式）；
  * 原子总布居 $N_A=\sum_{\mu\in A}N_\mu$（`atomPopulationOf`）与净电荷 $Q_A=Z_A-N_A$（`netChargeOf`）。
  结构字段 `overlap_symm`、`overlap_diag`、`orbital_normalized` 把卡片隐含的重叠矩阵对称性、
  基函数归一化（$S_{\mu\mu}=1$）与轨道归一化
  $\sum_{\mu\nu}c_{\mu i}c_{\nu i}S_{\mu\nu}=1$ 显式化；这些前提在 report 的 `premise_gaps` 中逐项说明。

  【English】This module realizes the Theory Card's Mulliken population analysis as an
  overlap-partitioned algebraic model:
  * `PopulationModel` carries real LCAO coefficients `coeff`, orbital occupations `occ`, the
    overlap matrix `overlap`, the basis-to-atom assignment `atomOf`, and nuclear charges
    `nuclearCharge`;
  * the density matrix $P_{\mu\nu}=\sum_i n_i c_{\mu i} c_{\nu i}$ (`densityMatrixOf`);
  * its Mulliken diagonal $(PS)_{\mu\mu}$ (`psDiagonalOf`);
  * the gross basis-function population
    $N_\mu=\sum_i n_i[c_{\mu i}^2+\sum_{\nu\ne\mu}c_{\mu i}c_{\nu i}S_{\mu\nu}]$
    (`grossPopulationBasisOf`, literally the card's formula);
  * the gross atomic population $N_A=\sum_{\mu\in A}N_\mu$ (`atomPopulationOf`) and net charge
    $Q_A=Z_A-N_A$ (`netChargeOf`).
  The structure fields `overlap_symm`, `overlap_diag`, and `orbital_normalized` make explicit
  the overlap-matrix symmetry, the normalized-basis convention ($S_{\mu\mu}=1$), and orbital
  normalization $\sum_{\mu\nu}c_{\mu i}c_{\nu i}S_{\mu\nu}=1$ that the card uses silently;
  each is itemized in the report's `premise_gaps`.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic

open scoped BigOperators
open Finset

namespace Mulliken

variable {Basis Orbital Atom : Type*}
variable [Fintype Basis] [DecidableEq Basis]
variable [Fintype Orbital] [DecidableEq Orbital]
variable [Fintype Atom] [DecidableEq Atom]

/-- Density matrix built from real LCAO coefficients and orbital occupations:
$P_{\mu\nu}=\sum_i n_i\,c_{\mu i}c_{\nu i}$. 这是卡片要求“约定一致”的密度矩阵构造。 -/
def densityMatrixOf (coeff : Basis → Orbital → ℝ) (occ : Orbital → ℝ)
    (μ ν : Basis) : ℝ :=
  ∑ i, occ i * coeff μ i * coeff ν i

/-- Mulliken diagonal element $(PS)_{\mu\mu}=\sum_\nu P_{\mu\nu}S_{\nu\mu}$. -/
def psDiagonalOf (coeff : Basis → Orbital → ℝ) (occ : Orbital → ℝ)
    (overlap : Basis → Basis → ℝ) (μ : Basis) : ℝ :=
  ∑ ν, densityMatrixOf coeff occ μ ν * overlap ν μ

/-- Gross population of a basis function, exactly as in the card:
$N_\mu=\sum_i n_i\bigl[c_{\mu i}^2+\sum_{\nu\ne\mu}c_{\mu i}c_{\nu i}S_{\mu\nu}\bigr]$. -/
def grossPopulationBasisOf (coeff : Basis → Orbital → ℝ) (occ : Orbital → ℝ)
    (overlap : Basis → Basis → ℝ) (μ : Basis) : ℝ :=
  ∑ i, occ i * (coeff μ i ^ 2 +
    ∑ ν ∈ (Finset.univ.erase μ), coeff μ i * coeff ν i * overlap μ ν)

/-- Gross population of atom `A`: sum of the gross populations of all basis functions
assigned to `A`. -/
def atomPopulationOf (atomOf : Basis → Atom) (N : Basis → ℝ) (A : Atom) : ℝ :=
  ∑ μ ∈ (Finset.univ.filter (fun μ => atomOf μ = A)), N μ

/-- Net atomic charge $Q_A=Z_A-N_A$. -/
def netChargeOf (nuclearCharge : Atom → ℝ) (N : Atom → ℝ) (A : Atom) : ℝ :=
  nuclearCharge A - N A

/-- A real-LCAO Mulliken population model.

The fields `overlap_symm`, `overlap_diag`, and `orbital_normalized` are the explicit
premises of the card's algebraic identities: real overlap matrices are symmetric,
basis functions are normalized ($S_{\mu\mu}=1$), and each molecular orbital is normalized
with respect to the overlap metric. -/
structure PopulationModel (Basis Orbital Atom : Type*)
    [Fintype Basis] [DecidableEq Basis] [Fintype Orbital] [DecidableEq Orbital]
    [Fintype Atom] [DecidableEq Atom] where
  coeff : Basis → Orbital → ℝ
  occ : Orbital → ℝ
  overlap : Basis → Basis → ℝ
  atomOf : Basis → Atom
  nuclearCharge : Atom → ℝ
  overlap_symm : ∀ μ ν, overlap μ ν = overlap ν μ
  overlap_diag : ∀ μ, overlap μ μ = 1
  orbital_normalized : ∀ i, ∑ μ, ∑ ν, coeff μ i * coeff ν i * overlap μ ν = 1
  occ_nonneg : ∀ i, 0 ≤ occ i

namespace PopulationModel

variable (M : PopulationModel Basis Orbital Atom)

/-- Density matrix $P_{\mu\nu}=\sum_i n_i c_{\mu i}c_{\nu i}$ of the model. -/
def densityMatrix (μ ν : Basis) : ℝ :=
  densityMatrixOf M.coeff M.occ μ ν

/-- Mulliken diagonal $(PS)_{\mu\mu}$. -/
def psDiagonal (μ : Basis) : ℝ :=
  psDiagonalOf M.coeff M.occ M.overlap μ

/-- Gross population of basis function μ (card formula). -/
def grossPopulationBasis (μ : Basis) : ℝ :=
  grossPopulationBasisOf M.coeff M.occ M.overlap μ

/-- Gross population of atom A. -/
def atomPopulation (A : Atom) : ℝ :=
  atomPopulationOf M.atomOf M.grossPopulationBasis A

/-- Net charge $Q_A=Z_A-N_A$. -/
def netCharge (A : Atom) : ℝ :=
  netChargeOf M.nuclearCharge M.atomPopulation A

/-- Total electron number $N=\sum_i n_i$. -/
def electronNumber : ℝ :=
  ∑ i, M.occ i

/-- Total nuclear charge $\sum_A Z_A$. -/
def totalNuclearCharge : ℝ :=
  ∑ A, M.nuclearCharge A

/-- Total gross population $\sum_\mu N_\mu$. -/
def totalGrossPopulation : ℝ :=
  ∑ μ, M.grossPopulationBasis μ

/-- Total atomic population $\sum_A N_A$. -/
def totalAtomPopulation : ℝ :=
  ∑ A, M.atomPopulation A

/-- Total net charge $\sum_A Q_A$. -/
def totalNetCharge : ℝ :=
  ∑ A, M.netCharge A

end PopulationModel

end Mulliken
