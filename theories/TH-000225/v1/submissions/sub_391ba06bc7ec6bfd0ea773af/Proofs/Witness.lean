/-
ACE — 非平凡性见证（concrete witnesses）。

本文件给出可计算的具体见证，用于证明主定理不是空泛的真命题：

* `e0_ne_zero`、`pair01_ne_origin` — 两个不同的具体邻域与一个非零向量。
* `twoBody_euclid_invariant` — 存在非恒定的欧氏不变可观测量。
* `twoBody_origin`、`twoBody_pair01_ne_zero`、`twoBody_not_constant` — 该不变量在两个具体
  邻域上取不同值，故非恒定：不变类不是单点集。
* `rawCoord_not_euclidInvariant` — 原始（未用相对坐标的）单粒子投影不是欧氏不变的，
  说明“不变性”是真实约束而非自动成立。
* `rawNeighbourCoord_not_permInvariant` — 原始单粒子投影也不是置换不变的，
  说明对称化步骤不可省。
* `symmetrize_card_two` — 两点邻域上对称化算子幂等到显式群阶因子 $2!=2$。
* `energy_distinguishes_coefficients` — 两个不同系数向量给出不同的能量函数，
  说明系数唯一性结论有实际内容。

English summary: concrete two-neighbour witnesses showing that the invariant class is nonempty and
nonconstant (so the main theorem is not vacuous), that raw one-particle projections violate both
invariances (so the hypotheses are real restrictions), that the symmetriser is idempotent up to the
explicit group order `2! = 2`, and that distinct coefficient vectors give distinct energies.
-/
import Definitions
import Statements
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace ChemLean
namespace ACE
namespace Witness

noncomputable section

/-- 第一个坐标方向的单位向量。 -/
def e0 : Vec3 := Fin.cases 1 (fun _ => 0)

/-- 原点邻域（两点）。 -/
def origin : Neighborhood 2 := ⟨fun _ => 0⟩

/-- 两点邻域：邻居 `0` 在原点，邻居 `1` 在 `e0`。 -/
def pair01 : Neighborhood 2 := ⟨Fin.cases (0 : Vec3) (fun _ => e0)⟩

theorem origin_zero : origin 0 = (0 : Vec3) := rfl

theorem origin_one : origin 1 = (0 : Vec3) := rfl

theorem pair01_zero : pair01 0 = (0 : Vec3) := rfl

theorem pair01_one : pair01 1 = e0 := rfl

theorem e0_zero : e0 0 = 1 := rfl

theorem e0_ne_zero : e0 ≠ 0 := by
  intro h
  have hc := congrFun h 0
  rw [e0_zero] at hc
  simpa using hc

theorem pair01_ne_origin : pair01 ≠ origin := by
  intro h
  have h1 : pair01 1 = origin 1 := by rw [h]
  rw [pair01_one, origin_one] at h1
  exact e0_ne_zero h1

/-- 体阶 2 的标量不变量 $|\mathbf r_1 - \mathbf r_0|^2$。 -/
def twoBody : Neighborhood 2 → ℝ := fun R => relDot R 0 1 0 1

theorem twoBody_euclid_invariant : IsEuclidInvariant twoBody :=
  isEuclidInvariant_comp_relDot (fun G => G 0 1 0 1)

theorem relVec_pair01 : relVec pair01 0 1 = e0 := by
  show pair01 1 - pair01 0 = e0
  rw [pair01_one, pair01_zero, sub_zero]

theorem relVec_origin : relVec origin 0 1 = (0 : Vec3) := by
  show origin 1 - origin 0 = (0 : Vec3)
  rw [origin_one, origin_zero, sub_self]

theorem twoBody_origin : twoBody origin = 0 := by
  show dot (relVec origin 0 1) (relVec origin 0 1) = 0
  rw [relVec_origin]
  simp [dot]

theorem twoBody_pair01_ne_zero : twoBody pair01 ≠ 0 := by
  intro h
  have hz : relVec pair01 0 1 = 0 := (relDot_self_eq_zero_iff pair01 0 1).mp h
  rw [relVec_pair01] at hz
  exact e0_ne_zero hz

/-- 该不变量在两个具体邻域上取不同值，故非恒定：不变类不是单点集。 -/
theorem twoBody_not_constant : twoBody origin ≠ twoBody pair01 := by
  rw [twoBody_origin]
  exact fun h => twoBody_pair01_ne_zero h.symm

/-- 单邻居的 $x$ 坐标：既非欧氏不变也非置换不变。 -/
def rawCoord (R : Neighborhood 1) : ℝ := R 0 0

theorem rawCoord_not_euclidInvariant : ¬ IsEuclidInvariant rawCoord := by
  intro h
  have h1 := h OrthMap.id e0 (⟨fun _ => 0⟩ : Neighborhood 1)
  have hval : e0 0 = ((0 : Vec3) 0) := by
    simpa [rawCoord, orthAct, translateAct, OrthMap.id] using h1
  rw [e0_zero] at hval
  simpa using hval

/-- 两点邻域上第一邻居的 $x$ 坐标：原始密度投影。 -/
def rawNeighbourCoord (R : Neighborhood 2) : ℝ := R 1 0

theorem rawNeighbourCoord_pair01 : rawNeighbourCoord pair01 = 1 := by
  show pair01 1 0 = 1
  rw [pair01_one, e0_zero]

theorem rawNeighbourCoord_permAct :
    rawNeighbourCoord (permAct (Equiv.swap (0 : Fin 2) 1) pair01) = 0 := by
  show (permAct (Equiv.swap (0 : Fin 2) 1) pair01) 1 0 = 0
  simp [permAct, pair01, Equiv.swap_apply_right]

theorem rawNeighbourCoord_not_permInvariant : ¬ IsPermInvariant rawNeighbourCoord := by
  intro h
  have h1 := h (Equiv.swap (0 : Fin 2) 1) pair01
  rw [rawNeighbourCoord_permAct, rawNeighbourCoord_pair01] at h1
  exact one_ne_zero h1.symm

/-- 两点邻域上对称化算子的群阶因子为 $2! = 2$。 -/
theorem symmetrize_card_two (f : Neighborhood 2 → ℝ) (R : Neighborhood 2) :
    symmetrize (symmetrize f) R = 2 * symmetrize f R := by
  have hc : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by decide
  have h := symmetrize_idem f R
  rw [hc] at h
  simpa using h

/-- 两个不同系数向量给出不同能量函数：系数唯一性结论非空。 -/
theorem energy_distinguishes_coefficients :
    energyExpansion (fun _ : Fin 1 => twoBody) (fun _ => 1)
      ≠ energyExpansion (fun _ : Fin 1 => twoBody) (fun _ => 2) := by
  intro h
  have h1 := congrFun h pair01
  simp only [energyExpansion, Fin.sum_univ_one] at h1
  have hx : twoBody pair01 = 0 := by linarith
  exact twoBody_pair01_ne_zero hx

end

end Witness
end ACE
end ChemLean