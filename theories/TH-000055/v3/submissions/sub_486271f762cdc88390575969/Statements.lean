/-
  Theory TH-000055 — HMO（Hückel 分子轨道理论 / Hückel Molecular-Orbital Theory）
  Statements.lean — 面向理论卡条款的公开陈述层 / public statement layer aligned with the card.

  【中文】本模块把理论卡的每条自然语言陈述逐条映射为可机检的 Lean 声明：
  * `card_coulomb_integral`：$H_{ii}=\alpha$；
  * `card_resonance_integral`：成键对 $H_{ij}=\beta$、非成键对 $H_{ij}=0$；
  * `card_zero_overlap`：$S_{ij}=\delta_{ij}$；
  * `card_secular_determinant`：$\pi$ 能量由 $\det(H_{ij}-E\delta_{ij})=0$ 给出；
  * `card_three_carbon_energies`：三碳链给出
    $E=\alpha+\sqrt2\beta,\ \alpha,\ \alpha-\sqrt2\beta$；
  * `card_total_pi_energy`：$\pi$ 总能量为占据轨道能量之和；
  * `card_delocalization_energy`：离域能相对于定域乙烯型 $\pi$ 键计量；
  * `card_bond_order`：$\pi$ 键级 $p_{01}=1/\sqrt2<1$；
  * `card_main`：以上结构性结论的合取（即主定理）。

  【English】This module maps each natural-language clause of the Theory Card to a
  machine-checkable Lean declaration:
  * `card_coulomb_integral`: $H_{ii}=\alpha$;
  * `card_resonance_integral`: $H_{ij}=\beta$ for bonded pairs and $H_{ij}=0$ otherwise;
  * `card_zero_overlap`: $S_{ij}=\delta_{ij}$;
  * `card_secular_determinant`: the $\pi$ energies come from $\det(H_{ij}-E\delta_{ij})=0$;
  * `card_three_carbon_energies`: the three-carbon chain gives
    $E=\alpha+\sqrt2\beta,\ \alpha,\ \alpha-\sqrt2\beta$;
  * `card_total_pi_energy`: the total $\pi$ energy is the sum over occupied orbitals;
  * `card_delocalization_energy`: the delocalization energy is measured relative to localized
    ethylene-like $\pi$ bonds;
  * `card_bond_order`: the $\pi$ bond order satisfies $p_{01}=1/\sqrt2<1$;
  * `card_main`: the conjunction of the structural conclusions above (the main theorem).
-/
import Proofs

namespace HMO

open Matrix
open scoped BigOperators

/-- 卡片条款 $H_{ii}=\alpha$：三碳链每个对角元都是库仑积分。
Card clause $H_{ii}=\alpha$: every diagonal entry of the three-carbon-chain Hamiltonian is the
Coulomb integral. -/
theorem card_coulomb_integral (P : HückelParameters) (i : Fin 3) :
    chain3 P i i = P.alpha :=
  hückelMatrix_diag P chain3_isHückelAdjacency i

/-- 卡片条款：成键对 $H_{ij}=\beta$，非成键对 $H_{ij}=0$（以 0–1 成键、0–2 不成键为例）。
Card clause: $H_{ij}=\beta$ for bonded pairs and $H_{ij}=0$ otherwise (illustrated by 0–1 bonded
and 0–2 non-bonded). -/
theorem card_resonance_integral (P : HückelParameters) :
    chain3 P (0 : Fin 3) (1 : Fin 3) = P.beta ∧
      chain3 P (1 : Fin 3) (2 : Fin 3) = P.beta ∧
        chain3 P (0 : Fin 3) (2 : Fin 3) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · show hückelMatrix P chain3Adjacency 0 1 = P.beta
    rw [hückelMatrix_offdiag P (by decide)]
    norm_num [chain3Adjacency]
  · show hückelMatrix P chain3Adjacency 1 2 = P.beta
    rw [hückelMatrix_offdiag P (by decide)]
    norm_num [chain3Adjacency]
  · show hückelMatrix P chain3Adjacency 0 2 = 0
    rw [hückelMatrix_offdiag P (by decide)]
    norm_num [chain3Adjacency]

/-- 卡片条款：零重叠 $S_{ij}=\delta_{ij}$。
Card clause: zero overlap $S_{ij}=\delta_{ij}$. -/
theorem card_zero_overlap :
    overlapMatrix (Fin 3) (0 : Fin 3) (0 : Fin 3) = 1 ∧
      overlapMatrix (Fin 3) (0 : Fin 3) (1 : Fin 3) = 0 := by
  constructor <;> simp [overlapMatrix_apply]

/-- 卡片条款：久期行列式给出能量，且其零点恰为三个卡片能量。
Card clause: the secular determinant determines the energies, and its zeros are exactly the card's
three energies. -/
theorem card_secular_determinant (P : HückelParameters) (E : ℝ) :
    secularDet (chain3 P) E = (P.alpha - E) * ((P.alpha - E)^2 - 2 * P.beta^2) ∧
      (SecularEquation (chain3 P) E ↔
        E = Eplus P ∨ E = Ezero P ∨ E = Eminus P) := by
  refine ⟨chain3_secularDet P E, ?_⟩
  rw [chain3_SecularEquation_iff]
  simp only [Eplus, Ezero, Eminus]

/-- 卡片条款：三碳链的三个 π 能量都满足久期方程。
Card clause: the three three-carbon-chain π energies all satisfy the secular equation. -/
theorem card_three_carbon_energies (P : HückelParameters) :
    SecularEquation (chain3 P) (P.alpha + Real.sqrt 2 * P.beta) ∧
      SecularEquation (chain3 P) P.alpha ∧
        SecularEquation (chain3 P) (P.alpha - Real.sqrt 2 * P.beta) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [chain3_SecularEquation_iff] <;> simp

/-- 卡片条款：π 总能量为占据轨道能量之和，烯丙基自由基为 $3\alpha+2\sqrt2\beta$。
Card clause: the total π energy is the sum over occupied orbitals, which for the allyl radical is
$3\alpha+2\sqrt2\beta$. -/
theorem card_total_pi_energy (P : HückelParameters) :
    totalPiEnergy (orbitalEnergies P) occupationAllyl
      = 3 * P.alpha + 2 * Real.sqrt 2 * P.beta :=
  allyl_totalPiEnergy P

/-- 卡片条款：离域能相对于定域乙烯型 π 键计量，在 $\beta<0$ 下为正。
Card clause: the delocalization energy is measured relative to localized ethylene-like π bonds, and
is positive for $\beta<0$. -/
theorem card_delocalization_energy (P : HückelParameters) (hβ : P.beta < 0) :
    delocalizationEnergy (allylLocalizedReference P)
        (totalPiEnergy (orbitalEnergies P) occupationAllyl)
      = (2 * Real.sqrt 2 - 2) * (-P.beta) ∧
    0 < delocalizationEnergy (allylLocalizedReference P)
        (totalPiEnergy (orbitalEnergies P) occupationAllyl) :=
  ⟨allyl_delocalizationEnergy P, allyl_delocalizationEnergy_pos P hβ⟩

/-- 卡片条款：π 键级 $p_{01}=1/\sqrt2$ 且小于 1。
Card clause: the π bond order satisfies $p_{01}=1/\sqrt2<1$. -/
theorem card_bond_order :
    bondOrder moCoefficients occupationAllyl 0 1 = 1 / Real.sqrt 2 ∧
      bondOrder moCoefficients occupationAllyl 0 1 < 1 :=
  ⟨allyl_bondOrder_01, allyl_bondOrder_01_lt_one⟩

/-- 卡片条款汇总：主定理。Card clauses in one conjunction: the main theorem. -/
theorem card_main (P : HückelParameters) (hβ : P.beta < 0) :
    (∀ E, SecularEquation (chain3 P) E ↔ E = Eplus P ∨ E = Ezero P ∨ E = Eminus P) ∧
    (∀ E, SecularEquation (chain3 P) E → Eplus P ≤ E) ∧
    totalPiEnergy (orbitalEnergies P) occupationAllyl
      = 3 * P.alpha + 2 * Real.sqrt 2 * P.beta ∧
    IsAufbau (orbitalEnergies P) occupationAllyl ∧
    0 < delocalizationEnergy (allylLocalizedReference P)
        (totalPiEnergy (orbitalEnergies P) occupationAllyl) ∧
    bondOrder moCoefficients occupationAllyl 0 1 = 1 / Real.sqrt 2 ∧
    bondOrder moCoefficients occupationAllyl 0 1 < 1 :=
  chain3_hückel_summary P hβ

end HMO
