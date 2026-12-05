/-
  Theory TH-000040 — Symmetry Factor（对称因子）
  Proofs/Checks.lean — 具体见证与非平凡性检查 / concrete witnesses and nontriviality checks

  【中文】本模块给出具体数值见证，说明主定理不是定义展开：
  * `symmetricModel`：$k_r=k_p=1$ 的对称模型，`symmetricModel_symmetryFactor` 证明
    $\beta=1/2$（`Real.sqrt 1` 的实际计算）；
  * `asymmetricModel`：$k_r=1$、$k_p=4$ 的不对称模型，
    `asymmetricModel_symmetryFactor` 证明 $\beta=2/3$（`Real.sqrt 4 = 2` 的实际计算）；
  * `asymmetricModel_not_half`：该不对称模型的 $\beta\ne1/2$，说明卡片“并非所有电子转移
    反应的 $\beta$ 都等于 $1/2$”的范围限定是实质性的；
  * `symmetricModel_isTransitionState`、`asymmetricModel_ts_isTransitionState`：
    两个具体模型的 $q^‡$ 确实是对应抛物线交点。

  [English] This module gives concrete numerical witnesses showing that the main theorem
  is not a definitional unfolding:
  * `symmetricModel`: the symmetric model with $k_r=k_p=1$; `symmetricModel_symmetryFactor`
    proves $\beta=1/2$ (an actual computation of `Real.sqrt 1`);
  * `asymmetricModel`: the asymmetric model with $k_r=1$, $k_p=4$;
    `asymmetricModel_symmetryFactor` proves $\beta=2/3$ (an actual computation of
    `Real.sqrt 4 = 2`);
  * `asymmetricModel_not_half`: this asymmetric model has $\beta\ne1/2$, so the card's
    scope restriction that not all electron-transfer reactions have $\beta=1/2$ is
    substantive;
  * `symmetricModel_isTransitionState`, `asymmetricModel_ts_isTransitionState`: the $q^‡$
    of both concrete models is indeed the corresponding parabola crossing point.
-/
import Proofs.Symmetry
import Mathlib.Tactic.NormNum

namespace SymmetryFactor
namespace TwoParabolaModel

/-- 【中文】对称模型：$k_r=k_p=1$。

[English] Symmetric model: $k_r=k_p=1$. -/
def symmetricModel : TwoParabolaModel where
  k_r := 1
  k_p := 1
  k_r_pos := by norm_num
  k_p_pos := by norm_num

/-- 【中文】不对称模型：$k_r=1$、$k_p=4$。

[English] Asymmetric model: $k_r=1$, $k_p=4$. -/
def asymmetricModel : TwoParabolaModel where
  k_r := 1
  k_p := 4
  k_r_pos := by norm_num
  k_p_pos := by norm_num

/-- 【中文】$\sqrt{4}=2$ 的具体计算。

[English] The concrete computation $\sqrt{4}=2$. -/
theorem sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- 【中文】对称模型的过渡态坐标 $q^‡=1/2$。

[English] The symmetric model has transition-state coordinate $q^‡=1/2$. -/
theorem symmetricModel_tsCoordinate : symmetricModel.tsCoordinate = 1 / 2 := by
  unfold symmetricModel tsCoordinate
  rw [Real.sqrt_one]
  norm_num

/-- 【中文】对称模型的对称因子 $\beta=1/2$：卡片“力常数相等时等于二分之一”的
具体见证。

[English] The symmetric model has symmetry factor $\beta=1/2$: a concrete witness of the
card's "equals one half for symmetric force constants". -/
theorem symmetricModel_symmetryFactor : symmetricModel.symmetryFactor = 1 / 2 := by
  simpa [symmetryFactor] using symmetricModel_tsCoordinate

/-- 【中文】不对称模型的过渡态坐标 $q^‡=2/3$（$\sqrt{4}=2$）。

[English] The asymmetric model has transition-state coordinate $q^‡=2/3$
($\sqrt{4}=2$). -/
theorem asymmetricModel_tsCoordinate : asymmetricModel.tsCoordinate = 2 / 3 := by
  unfold asymmetricModel tsCoordinate
  rw [sqrt_four, Real.sqrt_one]
  norm_num

/-- 【中文】不对称模型的对称因子 $\beta=2/3$。

[English] The asymmetric model has symmetry factor $\beta=2/3$. -/
theorem asymmetricModel_symmetryFactor : asymmetricModel.symmetryFactor = 2 / 3 := by
  simpa [symmetryFactor] using asymmetricModel_tsCoordinate

/-- 【中文】不对称模型的对称因子不等于 $1/2$：`β = 1/2` 只在力常数相等时成立，
不是所有电子转移反应的性质（与卡片的范围声明一致）。

[English] The asymmetric model's symmetry factor is not $1/2$: `β = 1/2` holds only for
equal force constants, not for all electron-transfer reactions (consistent with the
card's scope statement). -/
theorem asymmetricModel_not_half : asymmetricModel.symmetryFactor ≠ 1 / 2 := by
  rw [asymmetricModel_symmetryFactor]
  norm_num

/-- 【中文】不对称模型满足 $k_r\ne k_p$。

[English] The asymmetric model has $k_r\ne k_p$. -/
theorem asymmetricModel_forceConstants_ne :
    asymmetricModel.k_r ≠ asymmetricModel.k_p := by
  unfold asymmetricModel
  norm_num

/-- 【中文】对称模型在 $q=1/2$ 处的两条抛物线能量相等（过渡态在反应坐标中点）。

[English] For the symmetric model the two parabola energies agree at $q=1/2$ (the
transition state sits at the midpoint of the reaction coordinate). -/
theorem symmetricModel_isTransitionState :
    symmetricModel.IsTransitionState (1 / 2) := by
  have h := isTransitionState_tsCoordinate symmetricModel
  rw [symmetricModel_tsCoordinate] at h
  exact h

/-- 【中文】不对称模型在 $q=2/3$ 处是过渡态（两条抛物线的交点）。

[English] For the asymmetric model $q=2/3$ is a transition state (the crossing point of
the two parabolas). -/
theorem asymmetricModel_ts_isTransitionState :
    asymmetricModel.IsTransitionState (2 / 3) := by
  have h := isTransitionState_tsCoordinate asymmetricModel
  rw [asymmetricModel_tsCoordinate] at h
  exact h

/-- 【中文】不对称模型的过渡态坐标大于 $1/2$（$k_p>k_r$ 时过渡态向产物一侧移动），
是 `tsCoordinate_lt_half_iff` 的方向性见证。

[English] The asymmetric model's transition-state coordinate exceeds $1/2$ (the
transition state shifts toward the product side when $k_p>k_r$), a directional witness
for `tsCoordinate_lt_half_iff`. -/
theorem asymmetricModel_half_lt_tsCoordinate :
    1 / 2 < asymmetricModel.tsCoordinate := by
  rw [asymmetricModel_tsCoordinate]
  norm_num

end TwoParabolaModel
end SymmetryFactor
