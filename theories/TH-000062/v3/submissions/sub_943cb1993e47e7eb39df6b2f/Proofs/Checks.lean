/-
  Theory TH-000062 — MPA
  Proofs/Checks.lean — 具体模型与非平凡性检查 / concrete model and nontriviality checks

  【中文】本模块给出一个精确可算的两基函数、两原子、单轨道模型，用来验证主定理不是空陈述：
  * 基函数 0 与 1 各归属一个原子；
  * 系数 $c_{0}=c_{1}=2/3$，重叠矩阵对角为 1、非对角为 $1/8$，满足归一化
    $\sum_{\mu\nu}c_\mu c_\nu S_{\mu\nu}=1$；
  * 一个占据数为 1 的轨道。
  此时两个基函数的总布居均为 $1/2$（非平凡地小于电子数 1），原子布居之和与净电荷之和
  分别给出 1 和 $\sum_A Z_A-1=1$，逐项检验卡片中的守恒恒等式。

  【English】This module gives an exactly computable two-basis-function, two-atom, one-orbital
  model showing that the main theorem is not vacuous:
  * basis functions 0 and 1 belong to two distinct atoms;
  * coefficients $c_0=c_1=2/3$, overlap matrix with unit diagonal and off-diagonal $1/8$,
    satisfying normalization $\sum_{\mu\nu}c_\mu c_\nu S_{\mu\nu}=1$;
  * one orbital with occupation number 1.
  Both basis functions then have gross population $1/2$ (nontrivially below the electron number 1),
  the atomic populations sum to 1, and the net charges sum to $\sum_A Z_A-1=1$, checking each
  conservation identity of the card.
-/
import Proofs.Conservation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

namespace Mulliken
namespace Examples

/-- Constant coefficient $c_{\mu i}=2/3$ for the two-basis, one-orbital example. -/
noncomputable def exampleCoeff (_ : Fin 2) (_ : Fin 1) : ℝ := 2 / 3

/-- One orbital with occupation number 1. -/
noncomputable def exampleOcc (_ : Fin 1) : ℝ := 1

/-- Overlap matrix with $S_{\mu\mu}=1$ and $S_{\mu\nu}=1/8$ for $\mu\ne\nu$. -/
noncomputable def exampleOverlap (i j : Fin 2) : ℝ := if i = j then 1 else 1 / 8

/-- A concrete two-basis / two-atom / one-orbital Mulliken population model. -/
noncomputable def exampleModel : PopulationModel (Fin 2) (Fin 1) (Fin 2) where
  coeff := exampleCoeff
  occ := exampleOcc
  overlap := exampleOverlap
  atomOf := id
  nuclearCharge := fun _ => 1
  overlap_symm := by
    intro i j
    unfold exampleOverlap
    by_cases h : i = j
    · subst h
      simp
    · have h' : j ≠ i := fun hji => h hji.symm
      simp [h, h']
  overlap_diag := by
    intro i
    unfold exampleOverlap
    simp
  orbital_normalized := by
    intro i
    fin_cases i
    simp [exampleCoeff, exampleOverlap, Fin.sum_univ_two]
    norm_num
  occ_nonneg := by
    intro i
    norm_num [exampleOcc]

/-- The first basis function carries gross population $1/2$.
第一个基函数的总布居为 $1/2$。 -/
theorem example_grossPopulation_zero :
    exampleModel.grossPopulationBasis 0 = 1 / 2 := by
  rw [PopulationModel.grossPopulationBasis, grossPopulationBasisOf]
  simp only [exampleModel, exampleCoeff, exampleOcc]
  rw [Fin.sum_univ_one]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 2))]
  rw [Fin.sum_univ_two]
  norm_num [exampleOverlap]

/-- The second basis function also carries gross population $1/2$.
第二个基函数的总布居同样为 $1/2$。 -/
theorem example_grossPopulation_one :
    exampleModel.grossPopulationBasis 1 = 1 / 2 := by
  rw [PopulationModel.grossPopulationBasis, grossPopulationBasisOf]
  simp only [exampleModel, exampleCoeff, exampleOcc]
  rw [Fin.sum_univ_one]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ (1 : Fin 2))]
  rw [Fin.sum_univ_two]
  norm_num [exampleOverlap]

/-- The first atom's gross population is $1/2$.
第一个原子的总布居为 $1/2$。 -/
theorem example_atomPopulation_zero :
    exampleModel.atomPopulation 0 = 1 / 2 := by
  rw [PopulationModel.atomPopulation, atomPopulationOf]
  have hfilter : (Finset.univ.filter (fun μ : Fin 2 => exampleModel.atomOf μ = 0)) = {0} := by
    ext μ
    fin_cases μ <;> simp [exampleModel] <;> decide
  rw [hfilter]
  simp only [Finset.sum_singleton]
  exact example_grossPopulation_zero

/-- The second atom's gross population is $1/2$.
第二个原子的总布居为 $1/2$。 -/
theorem example_atomPopulation_one :
    exampleModel.atomPopulation 1 = 1 / 2 := by
  rw [PopulationModel.atomPopulation, atomPopulationOf]
  have hfilter : (Finset.univ.filter (fun μ : Fin 2 => exampleModel.atomOf μ = 1)) = {1} := by
    ext μ
    fin_cases μ <;> simp [exampleModel] <;> decide
  rw [hfilter]
  simp only [Finset.sum_singleton]
  exact example_grossPopulation_one

/-- The total gross population is the electron number 1.
总布居等于电子数 1。 -/
theorem example_totalGrossPopulation :
    exampleModel.totalGrossPopulation = 1 := by
  rw [PopulationModel.totalGrossPopulation, Fin.sum_univ_two]
  rw [example_grossPopulation_zero, example_grossPopulation_one]
  norm_num

/-- The total net charge is $\sum_A Z_A-N=2-1=1$.
总净电荷等于 $\sum_A Z_A-N=2-1=1$。 -/
theorem example_totalNetCharge :
    exampleModel.totalNetCharge = 1 := by
  rw [PopulationModel.totalNetCharge, Fin.sum_univ_two]
  unfold PopulationModel.netCharge netChargeOf
  rw [example_atomPopulation_zero, example_atomPopulation_one]
  simp only [exampleModel]
  norm_num

/-- Non-vacuity: the model satisfies the card's conclusions with concrete, nontrivial numbers.
非空性：该模型以具体且非平凡的数值满足卡片结论。 -/
theorem example_nontrivial :
    exampleModel.grossPopulationBasis 0 = 1 / 2 ∧
    exampleModel.grossPopulationBasis 1 = 1 / 2 ∧
    exampleModel.atomPopulation 0 = 1 / 2 ∧
    exampleModel.atomPopulation 1 = 1 / 2 ∧
    exampleModel.totalGrossPopulation = 1 ∧
    exampleModel.totalNetCharge = 1 :=
  ⟨example_grossPopulation_zero, example_grossPopulation_one,
    example_atomPopulation_zero, example_atomPopulation_one,
    example_totalGrossPopulation, example_totalNetCharge⟩

end Examples
end Mulliken
