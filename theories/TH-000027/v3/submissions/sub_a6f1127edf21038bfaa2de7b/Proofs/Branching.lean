/-
  Theory TH-000027 — FluorPhos
  Proofs/Branching.lean — 分支比的基本性质：非负性、归一化（分支比之和为 1）与上界。

  【中文】本模块证明：S₁ 的三个分支比（荧光、系间窜越、内转换）之和为 1；
  T₁ 的两个分支比（磷光、非辐射）之和为 1；各分支比非负且不超过 1；
  因此磷光产率不超过系间窜越产率，且产率之比非负。所有结论仅使用卡片声明的
  非负速率常数与正的总衰变速率，以及实数域运算。
  [English] This module proves: the three S₁ branching ratios (fluorescence, intersystem
  crossing, internal conversion) sum to one; the two T₁ branching ratios (phosphorescence,
  nonradiative) sum to one; every branching ratio is nonnegative and at most one; hence the
  phosphorescence yield is at most the intersystem-crossing yield and the yield ratio is
  nonnegative. All results use only the card's nonnegative rate constants and positive total
  decay rates, plus real-field arithmetic.
-/
import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace FluorPhos
namespace LevelScheme

/-- S₁ 总衰变速率严格为正（展开 `s1Total` 后的形式）。
    The S₁ total decay rate is strictly positive (after unfolding `s1Total`). -/
theorem s1Total_positive (L : LevelScheme) : 0 < L.s1Total := by
  simpa [s1Total] using L.s1Total_pos

/-- T₁ 总衰变速率严格为正（展开 `t1Total` 后的形式）。
    The T₁ total decay rate is strictly positive (after unfolding `t1Total`). -/
theorem t1Total_positive (L : LevelScheme) : 0 < L.t1Total := by
  simpa [t1Total] using L.t1Total_pos

/-- 荧光产率为正：$\Phi_F>0$。
    The fluorescence yield is positive: $\Phi_F>0$. -/
theorem fluorescenceYield_pos (L : LevelScheme) : 0 < L.fluorescenceYield := by
  unfold fluorescenceYield branchingRatio
  exact div_pos L.kF_pos L.s1Total_positive

/-- 系间窜越产率非负。
    The intersystem-crossing yield is nonnegative. -/
theorem intersystemCrossingYield_nonneg (L : LevelScheme) :
    0 ≤ L.intersystemCrossingYield := by
  unfold intersystemCrossingYield branchingRatio
  exact div_nonneg L.kISC_nonneg (le_of_lt L.s1Total_positive)

/-- 内转换产率非负。
    The internal-conversion yield is nonnegative. -/
theorem internalConversionYield_nonneg (L : LevelScheme) :
    0 ≤ L.internalConversionYield := by
  unfold internalConversionYield branchingRatio
  exact div_nonneg L.kIC_nonneg (le_of_lt L.s1Total_positive)

/-- T₁ 内部磷光分支比非负。
    The intra-T₁ phosphorescence branching fraction is nonnegative. -/
theorem tripletPhosphorescenceBranching_nonneg (L : LevelScheme) :
    0 ≤ L.tripletPhosphorescenceBranching := by
  unfold tripletPhosphorescenceBranching branchingRatio
  exact div_nonneg L.kP_nonneg (le_of_lt L.t1Total_positive)

/-- T₁ 内部非辐射分支比非负。
    The intra-T₁ nonradiative branching fraction is nonnegative. -/
theorem tripletNonradiativeYield_nonneg (L : LevelScheme) :
    0 ≤ L.tripletNonradiativeYield := by
  unfold tripletNonradiativeYield branchingRatio
  exact div_nonneg L.kNR_nonneg (le_of_lt L.t1Total_positive)

/-- 磷光产率非负：$\Phi_P\ge 0$。
    The phosphorescence yield is nonnegative: $\Phi_P\ge 0$. -/
theorem phosphorescenceYield_nonneg (L : LevelScheme) : 0 ≤ L.phosphorescenceYield := by
  unfold phosphorescenceYield
  exact mul_nonneg L.intersystemCrossingYield_nonneg
    L.tripletPhosphorescenceBranching_nonneg

/-- S₁ 分支比归一化：$\Phi_F+\Phi_{ISC}+\Phi_{IC}=1$。
    S₁ branching normalization: $\Phi_F+\Phi_{ISC}+\Phi_{IC}=1$. -/
theorem singletBranching_sum (L : LevelScheme) :
    L.fluorescenceYield + L.intersystemCrossingYield + L.internalConversionYield = 1 := by
  have hS1 : L.kF + L.kISC + L.kIC ≠ 0 := ne_of_gt L.s1Total_pos
  unfold fluorescenceYield intersystemCrossingYield internalConversionYield
    branchingRatio s1Total
  field_simp

/-- T₁ 分支比归一化：$k_P/(k_P+k_{NR})+k_{NR}/(k_P+k_{NR})=1$。
    T₁ branching normalization: $k_P/(k_P+k_{NR})+k_{NR}/(k_P+k_{NR})=1$. -/
theorem tripletBranching_sum (L : LevelScheme) :
    L.tripletPhosphorescenceBranching + L.tripletNonradiativeYield = 1 := by
  have hT1 : L.kP + L.kNR ≠ 0 := ne_of_gt L.t1Total_pos
  unfold tripletPhosphorescenceBranching tripletNonradiativeYield branchingRatio t1Total
  field_simp

/-- 荧光产率不超过 1：$\Phi_F\le 1$。
    The fluorescence yield is at most one: $\Phi_F\le 1$. -/
theorem fluorescenceYield_le_one (L : LevelScheme) : L.fluorescenceYield ≤ 1 := by
  unfold fluorescenceYield branchingRatio
  rw [div_le_one L.s1Total_positive]
  rw [show L.s1Total = L.kF + L.kISC + L.kIC from rfl]
  linarith [L.kISC_nonneg, L.kIC_nonneg]

/-- T₁ 内部磷光分支比不超过 1。
    The intra-T₁ phosphorescence branching fraction is at most one. -/
theorem tripletPhosphorescenceBranching_le_one (L : LevelScheme) :
    L.tripletPhosphorescenceBranching ≤ 1 := by
  unfold tripletPhosphorescenceBranching branchingRatio
  rw [div_le_one L.t1Total_positive]
  rw [show L.t1Total = L.kP + L.kNR from rfl]
  linarith [L.kNR_nonneg]

/-- 磷光产率不超过系间窜越产率：$\Phi_P\le\Phi_{ISC}$。
    The phosphorescence yield is at most the intersystem-crossing yield:
    $\Phi_P\le\Phi_{ISC}$. -/
theorem phosphorescenceYield_le_intersystemCrossingYield (L : LevelScheme) :
    L.phosphorescenceYield ≤ L.intersystemCrossingYield := by
  unfold phosphorescenceYield
  simpa using mul_le_of_le_one_right L.intersystemCrossingYield_nonneg
    L.tripletPhosphorescenceBranching_le_one

/-- 产率之比非负：$\Phi_P/\Phi_F\ge 0$。
    The yield ratio is nonnegative: $\Phi_P/\Phi_F\ge 0$. -/
theorem yieldRatio_nonneg (L : LevelScheme) : 0 ≤ L.yieldRatio := by
  unfold yieldRatio
  exact div_nonneg L.phosphorescenceYield_nonneg (le_of_lt L.fluorescenceYield_pos)

end LevelScheme
end FluorPhos
