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
import Proofs.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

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
