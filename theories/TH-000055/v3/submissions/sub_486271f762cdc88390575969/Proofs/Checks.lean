/-
  Theory TH-000055 — HMO（Hückel 分子轨道理论 / Hückel Molecular-Orbital Theory）
  Proofs/Checks.lean — 非平凡性见证 / nontriviality witnesses.

  【中文】本模块给出一个具体参数见证 $\alpha=0,\ \beta=-1$（无量纲算术见证，不对应具体分子），
  并检查：三个能量中确实有无理数 $\pm\sqrt2$ 作为久期方程的解；一个非根（$E=1$）确实不是解；
  π 总能量为 $-2\sqrt2$；离域能为 $2\sqrt2-2>0$；π 键级为 $1/\sqrt2$ 且严格位于 $(0,1)$。
  这些检查都不是定义展开，而是含 $\sqrt2$ 的实算术结论。

  【English】This module provides a concrete parameter witness $\alpha=0,\ \beta=-1$ (a
  dimensionless arithmetic witness, not a specific molecule) and checks that the irrational
  $\pm\sqrt2$ energies really solve the secular equation, that a non-root ($E=1$) really is not a
  solution, that the total π energy is $-2\sqrt2$, that the delocalization energy is
  $2\sqrt2-2>0$, and that the π bond order is $1/\sqrt2$ strictly inside $(0,1)$. None of these
  checks is a definitional unfolding; they are real-arithmetic facts involving $\sqrt2$.
-/
import Proofs.Core

namespace HMO
namespace Examples

open Matrix
open scoped BigOperators

/-- 见证参数 $\alpha=0,\ \beta=-1$（成键符号约定 $\beta<0$）。
Witness parameters $\alpha=0,\ \beta=-1$ (bonding sign convention $\beta<0$). -/
def params : HückelParameters := { alpha := 0, beta := -1 }

/-- 见证参数满足 $\beta<0$。The witness parameters satisfy $\beta<0$. -/
theorem params_beta_neg : params.beta < 0 := by norm_num [params]

/-- $E=\sqrt2$ 是见证参数下久期方程的解（对应 $E_-=\alpha-\sqrt2\beta$）。
$E=\sqrt2$ solves the secular equation for the witness parameters (it is
$E_-=\alpha-\sqrt2\beta$). -/
theorem example_secular_root : SecularEquation (chain3 params) (Real.sqrt 2) := by
  rw [chain3_SecularEquation_iff]
  right; right
  simp [params]

/-- $E=1$ 不是见证参数下久期方程的解。$E=1$ is not a solution of the secular equation for the
witness parameters. -/
theorem example_not_root : ¬ SecularEquation (chain3 params) 1 := by
  rw [chain3_SecularEquation_iff]
  rintro (h | h | h) <;> simp [params] at h <;> linarith [sqrt2_pos, one_lt_sqrt2]

/-- 见证参数下三个能量都满足久期方程。All three energies satisfy the secular equation for the
witness parameters. -/
theorem example_three_roots :
    SecularEquation (chain3 params) (Eplus params) ∧
      SecularEquation (chain3 params) (Ezero params) ∧
        SecularEquation (chain3 params) (Eminus params) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [chain3_SecularEquation_iff] <;> simp [Eplus, Ezero, Eminus]

/-- 见证参数下 π 总能量为 $-2\sqrt2$。The total π energy for the witness parameters is
$-2\sqrt2$. -/
theorem example_totalPiEnergy :
    totalPiEnergy (orbitalEnergies params) occupationAllyl = -(2 * Real.sqrt 2) := by
  rw [allyl_totalPiEnergy]
  norm_num [params]

/-- 见证参数下离域能为 $2\sqrt2-2$。The delocalization energy for the witness parameters is
$2\sqrt2-2$. -/
theorem example_delocalizationEnergy :
    delocalizationEnergy (allylLocalizedReference params)
        (totalPiEnergy (orbitalEnergies params) occupationAllyl)
      = 2 * Real.sqrt 2 - 2 := by
  rw [allyl_delocalizationEnergy]
  norm_num [params]

/-- 见证参数下离域能为正。The delocalization energy is positive for the witness parameters. -/
theorem example_delocalization_pos :
    0 < delocalizationEnergy (allylLocalizedReference params)
        (totalPiEnergy (orbitalEnergies params) occupationAllyl) :=
  allyl_delocalizationEnergy_pos params params_beta_neg

/-- 见证参数下 π 键级为 $1/\sqrt2$。The π bond order for the witness parameters is
$1/\sqrt2$. -/
theorem example_bondOrder :
    bondOrder moCoefficients occupationAllyl 0 1 = 1 / Real.sqrt 2 :=
  allyl_bondOrder_01

/-- 见证参数下 π 键级严格位于 $(0,1)$。The π bond order lies strictly in $(0,1)$ for the
witness parameters. -/
theorem example_bondOrder_between :
    0 < bondOrder moCoefficients occupationAllyl 0 1 ∧
      bondOrder moCoefficients occupationAllyl 0 1 < 1 := by
  refine ⟨?_, allyl_bondOrder_01_lt_one⟩
  rw [allyl_bondOrder_01]
  exact div_pos one_pos sqrt2_pos

/-- 见证参数下根与非根同时成立：说明根刻画不是“所有实数都是根”的平凡命题。
For the witness parameters a root and a non-root coexist, showing that the root characterization is
not the trivial statement that every real is a root. -/
theorem example_root_and_nonroot :
    SecularEquation (chain3 params) (Real.sqrt 2) ∧
      ¬ SecularEquation (chain3 params) 1 :=
  ⟨example_secular_root, example_not_root⟩

/-- 见证参数下三个能量两两不同。The three energies are pairwise distinct for the witness
parameters. -/
theorem example_energies_distinct :
    Eplus params ≠ Ezero params ∧ Eplus params ≠ Eminus params ∧
      Ezero params ≠ Eminus params := by
  apply chain3_energies_pairwise_distinct
  norm_num [params]

end Examples
end HMO
