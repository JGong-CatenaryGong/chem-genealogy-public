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
import Definitions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
