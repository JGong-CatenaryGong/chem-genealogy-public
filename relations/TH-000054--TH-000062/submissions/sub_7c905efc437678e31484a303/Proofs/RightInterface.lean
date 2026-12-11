/-
  Source-annotated interface copy — Theory TH-000062 (Mulliken Population Analysis).
  theory_no: TH-000062
  version: 3
  submission_id: sub_943cb1993e47e7eb39df6b2f
  repo_path: theories/TH-000062/v3/submissions/sub_943cb1993e47e7eb39df6b2f
  repo_commit: 6d47f45f657e7601be2b17cc72c59ff9ed757ee1

  This file is a verbatim concatenation of the accepted artifact's
  `Definitions.lean`, `Proofs/Basic.lean`, `Proofs/Conservation.lean`, `Statements.lean` (declaration names, signatures,
  definition bodies and proof texts preserved).  Only the module-level `import` lines
  were lifted to the top of this file, the artifact-local imports were dropped, and
  each source module is wrapped in a named `section` so that its top-level `variable`
  and `open` commands keep the scope they had in the accepted file.  No declaration
  is altered.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise


section Definitions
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
end Definitions

section Basic
/-
  Theory TH-000062 — MPA
  Proofs/Basic.lean — 密度矩阵对角元与基函数总布居的代数恒等式

  【中文】本模块证明卡片中两条核心代数事实：
  1. 在重叠矩阵对称、基函数归一（$S_{\mu\mu}=1$）时，卡片逐字定义的基函数总布居
     $N_\mu=\sum_i n_i[c_{\mu i}^2+\sum_{\nu\ne\mu}c_{\mu i}c_{\nu i}S_{\mu\nu}]$
     等于 Mulliken 对角元 $(PS)_{\mu\mu}=\sum_\nu P_{\mu\nu}S_{\nu\mu}$；
  2. 在轨道归一化 $\sum_{\mu\nu}c_{\mu i}c_{\nu i}S_{\mu\nu}=1$ 下，
     $\sum_\mu N_\mu=\sum_i n_i$，即总布居严格等于电子数。
  证明只用有限和交换与实数环运算，不引入任何额外物理假设。

  【English】This module proves the two core algebraic facts of the card:
  1. with a symmetric overlap matrix and normalized basis functions ($S_{\mu\mu}=1$), the
     card's literal gross basis-function population
     $N_\mu=\sum_i n_i[c_{\mu i}^2+\sum_{\nu\ne\mu}c_{\mu i}c_{\nu i}S_{\mu\nu}]$
     equals the Mulliken diagonal $(PS)_{\mu\mu}=\sum_\nu P_{\mu\nu}S_{\nu\mu}$;
  2. under orbital normalization $\sum_{\mu\nu}c_{\mu i}c_{\nu i}S_{\mu\nu}=1$,
     $\sum_\mu N_\mu=\sum_i n_i$, i.e. the total gross population is exactly the electron number.
  The proofs use only finite-sum rearrangement and real ring arithmetic; no further physical
  assumption is introduced.
-/

open scoped BigOperators
open Finset

namespace Mulliken

variable {Basis Orbital Atom : Type*}
variable [Fintype Basis] [DecidableEq Basis]
variable [Fintype Orbital] [DecidableEq Orbital]
variable [Fintype Atom] [DecidableEq Atom]

/-- 对固定基函数 μ，将 `∑ ν` 拆成 `ν = μ` 项与 `ν ≠ μ` 项。
Split `∑ ν` into the `ν = μ` term and the terms with `ν ≠ μ`. -/
theorem sum_eq_single_add_sum_erase (f : Basis → ℝ) (μ : Basis) :
    (∑ ν, f ν) = f μ + ∑ ν ∈ (Finset.univ.erase μ), f ν := by
  have h := Finset.sum_erase_add (Finset.univ : Finset Basis) f (Finset.mem_univ μ)
  rw [← h, add_comm]

/-- 卡片公式的基函数总布居等于 Mulliken 对角元 $(PS)_{\mu\mu}$。
The card's gross basis-function population equals the Mulliken diagonal $(PS)_{\mu\mu}$. -/
theorem psDiagonalOf_eq_grossPopulationBasisOf
    (coeff : Basis → Orbital → ℝ) (occ : Orbital → ℝ)
    (overlap : Basis → Basis → ℝ)
    (hSsymm : ∀ μ ν, overlap μ ν = overlap ν μ)
    (hSdiag : ∀ μ, overlap μ μ = 1) (μ : Basis) :
    psDiagonalOf coeff occ overlap μ = grossPopulationBasisOf coeff occ overlap μ := by
  unfold psDiagonalOf grossPopulationBasisOf densityMatrixOf
  have hterm : ∀ i : Orbital,
      (∑ ν, (occ i * coeff μ i * coeff ν i) * overlap ν μ)
        = occ i * (coeff μ i ^ 2 +
            ∑ ν ∈ (Finset.univ.erase μ), coeff μ i * coeff ν i * overlap μ ν) := by
    intro i
    rw [sum_eq_single_add_sum_erase
      (fun ν => (occ i * coeff μ i * coeff ν i) * overlap ν μ) μ]
    rw [hSdiag μ]
    have herase :
        (∑ ν ∈ (Finset.univ.erase μ),
            (occ i * coeff μ i * coeff ν i) * overlap ν μ)
          = ∑ ν ∈ (Finset.univ.erase μ),
              occ i * (coeff μ i * coeff ν i * overlap μ ν) := by
      refine Finset.sum_congr rfl ?_
      intro ν _
      rw [hSsymm ν μ]
      ring
    rw [herase]
    rw [mul_add, Finset.mul_sum]
    ring
  calc
    (∑ ν, (∑ i, occ i * coeff μ i * coeff ν i) * overlap ν μ)
        = ∑ ν, ∑ i, (occ i * coeff μ i * coeff ν i) * overlap ν μ := by
            simp only [Finset.sum_mul]
    _ = ∑ i, ∑ ν, (occ i * coeff μ i * coeff ν i) * overlap ν μ := by
            exact Finset.sum_comm
    _ = ∑ i, occ i * (coeff μ i ^ 2 +
            ∑ ν ∈ (Finset.univ.erase μ), coeff μ i * coeff ν i * overlap μ ν) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            exact hterm i

/-- 总 Mulliken 对角元等于电子数（轨道归一化）。
The total Mulliken diagonal equals the electron number (orbital normalization). -/
theorem sum_psDiagonalOf_eq
    (coeff : Basis → Orbital → ℝ) (occ : Orbital → ℝ)
    (overlap : Basis → Basis → ℝ)
    (hSsymm : ∀ μ ν, overlap μ ν = overlap ν μ)
    (hmo : ∀ i, ∑ μ, ∑ ν, coeff μ i * coeff ν i * overlap μ ν = 1) :
    (∑ μ, psDiagonalOf coeff occ overlap μ) = ∑ i, occ i := by
  unfold psDiagonalOf densityMatrixOf
  calc
    (∑ μ, ∑ ν, (∑ i, occ i * coeff μ i * coeff ν i) * overlap ν μ)
        = ∑ μ, ∑ ν, ∑ i, (occ i * coeff μ i * coeff ν i) * overlap ν μ := by
            simp only [Finset.sum_mul]
    _ = ∑ μ, ∑ i, ∑ ν, (occ i * coeff μ i * coeff ν i) * overlap ν μ := by
            refine Finset.sum_congr rfl ?_
            intro μ _
            exact Finset.sum_comm
    _ = ∑ i, ∑ μ, ∑ ν, (occ i * coeff μ i * coeff ν i) * overlap ν μ := by
            exact Finset.sum_comm
    _ = ∑ i, occ i * ∑ μ, ∑ ν, coeff μ i * coeff ν i * overlap ν μ := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro μ _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro ν _
            ring
    _ = ∑ i, occ i * ∑ μ, ∑ ν, coeff μ i * coeff ν i * overlap μ ν := by
            refine Finset.sum_congr rfl ?_
            intro i _
            congr 1
            refine Finset.sum_congr rfl ?_
            intro μ _
            refine Finset.sum_congr rfl ?_
            intro ν _
            rw [hSsymm ν μ]
    _ = ∑ i, occ i := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [hmo i, mul_one]

namespace PopulationModel

variable (M : PopulationModel Basis Orbital Atom)

/-- 模型内的 $(PS)_{\mu\mu}=N_\mu$。
Model-level identity $(PS)_{\mu\mu}=N_\mu$. -/
theorem psDiagonal_eq_grossPopulationBasis (μ : Basis) :
    M.psDiagonal μ = M.grossPopulationBasis μ :=
  psDiagonalOf_eq_grossPopulationBasisOf M.coeff M.occ M.overlap
    M.overlap_symm M.overlap_diag μ

/-- 模型内总 Mulliken 对角元等于电子数。
Model-level total Mulliken diagonal equals the electron number. -/
theorem sum_psDiagonal_eq_electronNumber :
    (∑ μ, M.psDiagonal μ) = M.electronNumber :=
  sum_psDiagonalOf_eq M.coeff M.occ M.overlap M.overlap_symm M.orbital_normalized

/-- 卡片式总布居守恒：$\sum_\mu N_\mu=N$。
Card-form gross-population conservation: $\sum_\mu N_\mu=N$. -/
theorem sum_grossPopulationBasis_eq_electronNumber :
    (∑ μ, M.grossPopulationBasis μ) = M.electronNumber := by
  calc
    (∑ μ, M.grossPopulationBasis μ) = ∑ μ, M.psDiagonal μ := by
      refine Finset.sum_congr rfl ?_
      intro μ _
      exact (psDiagonal_eq_grossPopulationBasis M μ).symm
    _ = M.electronNumber := sum_psDiagonal_eq_electronNumber M

end PopulationModel

end Mulliken
end Basic

section Conservation
/-
  Theory TH-000062 — MPA
  Proofs/Conservation.lean — 原子划分与净电荷守恒 / atom partition and charge conservation

  【中文】本模块证明卡片的后半部分：
  * 每个基函数恰好归属一个原子（由函数 `atomOf` 给出），因此
    $\sum_A N_A=\sum_\mu N_\mu$；
  * 结合 `Proofs/Basic.lean` 的总布居守恒得 $\sum_A N_A=N$；
  * 净电荷 $Q_A=Z_A-N_A$ 满足 $\sum_A Q_A=\sum_A Z_A-N$。
  最后把四条结论打包为主定理 `mullikenConservation`，并给出不依赖结构的显式版本
  `mullikenConservationExplicit`（解包定理）。

  【English】This module proves the second half of the card:
  * every basis function is assigned to exactly one atom (through the function `atomOf`), hence
    $\sum_A N_A=\sum_\mu N_\mu$;
  * combined with the total-population conservation from `Proofs/Basic.lean`, this gives
    $\sum_A N_A=N$;
  * the net charges $Q_A=Z_A-N_A$ satisfy $\sum_A Q_A=\sum_A Z_A-N$.
  The four conclusions are bundled into the main theorem `mullikenConservation`, with a
  structure-free explicit version `mullikenConservationExplicit` (unpacking theorem).
-/

open scoped BigOperators
open Finset

namespace Mulliken

variable {Basis Orbital Atom : Type*}
variable [Fintype Basis] [DecidableEq Basis]
variable [Fintype Orbital] [DecidableEq Orbital]
variable [Fintype Atom] [DecidableEq Atom]

/-- 按原子归属对基函数求和：$\sum_A\sum_{\mu\in A}N_\mu=\sum_\mu N_\mu$。
Fiberwise summation over the atom assignment:
$\sum_A\sum_{\mu\in A}N_\mu=\sum_\mu N_\mu$. -/
theorem sum_atomPopulationOf_eq_sum (atomOf : Basis → Atom) (N : Basis → ℝ) :
    (∑ A, atomPopulationOf atomOf N A) = ∑ μ, N μ := by
  unfold atomPopulationOf
  calc
    (∑ A, ∑ μ ∈ (Finset.univ.filter (fun μ => atomOf μ = A)), N μ)
        = ∑ A, ∑ μ, if atomOf μ = A then N μ else 0 := by
            refine Finset.sum_congr rfl ?_
            intro A _
            exact Finset.sum_filter (fun μ => atomOf μ = A) (fun μ => N μ)
    _ = ∑ μ, ∑ A, if atomOf μ = A then N μ else 0 := by
            exact Finset.sum_comm
    _ = ∑ μ, N μ := by
            refine Finset.sum_congr rfl ?_
            intro μ _
            rw [Finset.sum_ite_eq]
            simp

namespace PopulationModel

variable (M : PopulationModel Basis Orbital Atom)

/-- 原子总布居之和等于总电子数。
The sum of atomic gross populations equals the electron number. -/
theorem sum_atomPopulation_eq_electronNumber :
    (∑ A, M.atomPopulation A) = M.electronNumber := by
  change (∑ A, atomPopulationOf M.atomOf M.grossPopulationBasis A) = M.electronNumber
  rw [sum_atomPopulationOf_eq_sum]
  exact sum_grossPopulationBasis_eq_electronNumber M

/-- 卡片中的原子布居等式：$N_A=\sum_{\mu\in A}N_\mu=\sum_{\mu\in A}(PS)_{\mu\mu}$。
The card's atomic-population identity:
$N_A=\sum_{\mu\in A}N_\mu=\sum_{\mu\in A}(PS)_{\mu\mu}$. -/
theorem atomPopulation_eq_atomPsDiagonal (A : Atom) :
    M.atomPopulation A
      = ∑ μ ∈ (Finset.univ.filter (fun μ => M.atomOf μ = A)), M.psDiagonal μ := by
  unfold PopulationModel.atomPopulation atomPopulationOf
  refine Finset.sum_congr rfl ?_
  intro μ _
  exact (psDiagonal_eq_grossPopulationBasis M μ).symm

/-- 净电荷之和等于总核电荷减电子数：$\sum_A Q_A=\sum_A Z_A-N$。
The sum of net charges equals total nuclear charge minus the electron number. -/
theorem sum_netCharge_eq :
    (∑ A, M.netCharge A) = M.totalNuclearCharge - M.electronNumber := by
  change (∑ A, netChargeOf M.nuclearCharge M.atomPopulation A)
      = (∑ A, M.nuclearCharge A) - M.electronNumber
  unfold netChargeOf
  rw [Finset.sum_sub_distrib]
  rw [show (∑ A, M.atomPopulation A) = M.electronNumber from
    sum_atomPopulation_eq_electronNumber M]

/-- **主定理**：Mulliken 约定的四条代数守恒恒等式。
1. 卡片式基函数布居等于 Mulliken 对角元；
2. 总基函数布居等于电子数；
3. 总原子布居等于电子数；
4. 总净电荷等于总核电荷减电子数。

**【Main theorem】** The four algebraic conservation identities of the Mulliken convention:
1. the card-form basis-function population equals the Mulliken diagonal;
2. total basis-function population equals the electron number;
3. total atomic population equals the electron number;
4. total net charge equals total nuclear charge minus the electron number. -/
theorem mullikenConservation :
    (∀ μ, M.grossPopulationBasis μ = M.psDiagonal μ) ∧
    (∑ μ, M.grossPopulationBasis μ = M.electronNumber) ∧
    (∑ A, M.atomPopulation A = M.electronNumber) ∧
    (∑ A, M.netCharge A = M.totalNuclearCharge - M.electronNumber) := by
  exact ⟨fun μ => (psDiagonal_eq_grossPopulationBasis M μ).symm,
    sum_grossPopulationBasis_eq_electronNumber M,
    sum_atomPopulation_eq_electronNumber M,
    sum_netCharge_eq M⟩

end PopulationModel

/-- 由原始数据构造 `PopulationModel`（所有前提作为显式参数）。
Build a `PopulationModel` from raw data, with every premise as an explicit argument. -/
def ofData (coeff : Basis → Orbital → ℝ) (occ : Orbital → ℝ)
    (overlap : Basis → Basis → ℝ) (atomOf : Basis → Atom) (nuclearCharge : Atom → ℝ)
    (hSsymm : ∀ μ ν, overlap μ ν = overlap ν μ)
    (hSdiag : ∀ μ, overlap μ μ = 1)
    (hmo : ∀ i, ∑ μ, ∑ ν, coeff μ i * coeff ν i * overlap μ ν = 1)
    (hocc : ∀ i, 0 ≤ occ i) : PopulationModel Basis Orbital Atom where
  coeff := coeff
  occ := occ
  overlap := overlap
  atomOf := atomOf
  nuclearCharge := nuclearCharge
  overlap_symm := hSsymm
  overlap_diag := hSdiag
  orbital_normalized := hmo
  occ_nonneg := hocc

/-- **解包定理**：不借助 `PopulationModel` 结构的显式形式，直接以原始系数、占据数、
重叠矩阵、原子归属与核电荷陈述四条守恒恒等式。
**Unpacking theorem**: the four conservation identities stated directly in terms of the raw
coefficients, occupations, overlap matrix, atom assignment, and nuclear charges, without
referring to the `PopulationModel` structure. -/
theorem mullikenConservationExplicit
    (coeff : Basis → Orbital → ℝ) (occ : Orbital → ℝ)
    (overlap : Basis → Basis → ℝ) (atomOf : Basis → Atom) (nuclearCharge : Atom → ℝ)
    (hSsymm : ∀ μ ν, overlap μ ν = overlap ν μ)
    (hSdiag : ∀ μ, overlap μ μ = 1)
    (hmo : ∀ i, ∑ μ, ∑ ν, coeff μ i * coeff ν i * overlap μ ν = 1)
    (hocc : ∀ i, 0 ≤ occ i) :
    (∀ μ, grossPopulationBasisOf coeff occ overlap μ
        = psDiagonalOf coeff occ overlap μ) ∧
    ((∑ μ, grossPopulationBasisOf coeff occ overlap μ) = ∑ i, occ i) ∧
    ((∑ A, atomPopulationOf atomOf
        (grossPopulationBasisOf coeff occ overlap) A) = ∑ i, occ i) ∧
    ((∑ A, netChargeOf nuclearCharge
        (atomPopulationOf atomOf (grossPopulationBasisOf coeff occ overlap)) A)
      = (∑ A, nuclearCharge A) - ∑ i, occ i) := by
  have h1 : ∀ μ, grossPopulationBasisOf coeff occ overlap μ
      = psDiagonalOf coeff occ overlap μ :=
    fun μ => (psDiagonalOf_eq_grossPopulationBasisOf coeff occ overlap hSsymm hSdiag μ).symm
  have h2 : (∑ μ, grossPopulationBasisOf coeff occ overlap μ) = ∑ i, occ i := by
    calc
      (∑ μ, grossPopulationBasisOf coeff occ overlap μ)
          = ∑ μ, psDiagonalOf coeff occ overlap μ := by
              refine Finset.sum_congr rfl ?_
              intro μ _
              exact h1 μ
      _ = ∑ i, occ i := sum_psDiagonalOf_eq coeff occ overlap hSsymm hmo
  have h3 : (∑ A, atomPopulationOf atomOf
      (grossPopulationBasisOf coeff occ overlap) A) = ∑ i, occ i := by
    rw [sum_atomPopulationOf_eq_sum]
    exact h2
  have h4 : (∑ A, netChargeOf nuclearCharge
      (atomPopulationOf atomOf (grossPopulationBasisOf coeff occ overlap)) A)
      = (∑ A, nuclearCharge A) - ∑ i, occ i := by
    unfold netChargeOf
    rw [Finset.sum_sub_distrib]
    rw [h3]
  exact ⟨h1, h2, h3, h4⟩

end Mulliken
end Conservation

section Statements
/-
  Theory TH-000062 — MPA
  Statements.lean — 卡片陈述的公开定理接口 / public theorem interface for the card

  【中文】本模块是面向关系分析与人阅读的陈述层，逐条对应 Theory Card：
  1. 基函数总布居的卡片公式
     $N_\mu=\sum_i n_i[c_{\mu i}^2+\sum_{\nu\ne\mu}c_{\mu i}c_{\nu i}S_{\mu\nu}]$
     等于 Mulliken 对角元 $(PS)_{\mu\mu}$（`PopulationModel.psDiagonal_eq_grossPopulationBasis`）；
  2. 原子总布居 $N_A=\sum_{\mu\in A}N_\mu=\sum_{\mu\in A}(PS)_{\mu\mu}$
     （`PopulationModel.atomPopulation_eq_atomPsDiagonal`）；
  3. 总布居守恒 $\sum_\mu N_\mu=\sum_A N_A=N$
     （`PopulationModel.sum_grossPopulationBasis_eq_electronNumber`、
     `PopulationModel.sum_atomPopulation_eq_electronNumber`）；
  4. 净电荷守恒 $\sum_A Q_A=\sum_A Z_A-N$（`PopulationModel.sum_netCharge_eq`）；
  5. 主定理 `PopulationModel.mullikenConservation` 打包以上结论；
  6. 解包定理 `mullikenConservationExplicit` 直接以原始数据陈述同一组结论。

  【English】This module is the statement layer for relation analysis and human readers,
  mirroring the Theory Card clause by clause:
  1. the card-form gross basis-function population
     $N_\mu=\sum_i n_i[c_{\mu i}^2+\sum_{\nu\ne\mu}c_{\mu i}c_{\nu i}S_{\mu\nu}]$
     equals the Mulliken diagonal $(PS)_{\mu\mu}$ (`PopulationModel.psDiagonal_eq_grossPopulationBasis`);
  2. the atomic gross population $N_A=\sum_{\mu\in A}N_\mu=\sum_{\mu\in A}(PS)_{\mu\mu}$
     (`PopulationModel.atomPopulation_eq_atomPsDiagonal`);
  3. total-population conservation $\sum_\mu N_\mu=\sum_A N_A=N$
     (`PopulationModel.sum_grossPopulationBasis_eq_electronNumber`,
     `PopulationModel.sum_atomPopulation_eq_electronNumber`);
  4. net-charge conservation $\sum_A Q_A=\sum_A Z_A-N$ (`PopulationModel.sum_netCharge_eq`);
  5. the main theorem `PopulationModel.mullikenConservation` bundles the conclusions;
  6. the unpacking theorem `mullikenConservationExplicit` states the same conclusions directly
     in terms of the raw data.
-/

open scoped BigOperators
open Finset

namespace Mulliken

variable {Basis Orbital Atom : Type*}
variable [Fintype Basis] [DecidableEq Basis]
variable [Fintype Orbital] [DecidableEq Orbital]
variable [Fintype Atom] [DecidableEq Atom]

/-- 公开主定理：Mulliken 约定的四条代数守恒恒等式。
Public main theorem: the four algebraic conservation identities of the Mulliken convention. -/
theorem mullikenPopulationConservation (M : PopulationModel Basis Orbital Atom) :
    (∀ μ, M.grossPopulationBasis μ = M.psDiagonal μ) ∧
    (∑ μ, M.grossPopulationBasis μ = M.electronNumber) ∧
    (∑ A, M.atomPopulation A = M.electronNumber) ∧
    (∑ A, M.netCharge A = M.totalNuclearCharge - M.electronNumber) :=
  M.mullikenConservation

/-- 公开陈述：$\sum_\mu N_\mu=N$。
Public statement: $\sum_\mu N_\mu=N$. -/
theorem totalGrossPopulation_eq_electronNumber (M : PopulationModel Basis Orbital Atom) :
    (∑ μ, M.grossPopulationBasis μ) = M.electronNumber :=
  M.sum_grossPopulationBasis_eq_electronNumber

/-- 公开陈述：$\sum_A N_A=N$。
Public statement: $\sum_A N_A=N$. -/
theorem totalAtomicPopulation_eq_electronNumber (M : PopulationModel Basis Orbital Atom) :
    (∑ A, M.atomPopulation A) = M.electronNumber :=
  M.sum_atomPopulation_eq_electronNumber

/-- 公开陈述：$N_A=\sum_{\mu\in A}(PS)_{\mu\mu}$。
Public statement: $N_A=\sum_{\mu\in A}(PS)_{\mu\mu}$. -/
theorem atomicPopulation_eq_psDiagonal_sum (M : PopulationModel Basis Orbital Atom) (A : Atom) :
    M.atomPopulation A
      = ∑ μ ∈ (Finset.univ.filter (fun μ => M.atomOf μ = A)), M.psDiagonal μ :=
  M.atomPopulation_eq_atomPsDiagonal A

/-- 公开陈述：$\sum_A Q_A=\sum_A Z_A-N$。
Public statement: $\sum_A Q_A=\sum_A Z_A-N$. -/
theorem totalNetCharge_eq (M : PopulationModel Basis Orbital Atom) :
    (∑ A, M.netCharge A) = M.totalNuclearCharge - M.electronNumber :=
  M.sum_netCharge_eq

end Mulliken
end Statements
