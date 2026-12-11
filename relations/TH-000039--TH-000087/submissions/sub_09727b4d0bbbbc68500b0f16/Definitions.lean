/-
  Relation package: TH-000039 (Stokes Shift / Stokes 位移)
                    × TH-000087 (Franck–Condon factors and the Huang–Rhys
                                Poisson distribution / Franck–Condon因子与
                                Huang–Rhys Poisson分布)

  Definitions.lean — 桥接定义与符号映射 / bridge definitions and symbol mapping.

  【中文】本文件在两侧已接受接口之上定义关系分析的桥接对象 `ChemRelation.Bridge`：
  左侧的曲率／重组能参数 `lam` 与右侧等频纯位移谐振模型的 `reorganizationEnergy`
  被识别为同一个重组能（桥前提 B1，结构字段 `lambda_eq`），右侧模型的振动流形
  `FCPOIS.DisplacedEqualFrequencyModel` 作为共享的几何载体。

  本文件还定义了两个侧面在**归一化核坐标**下的显式对齐：
  - `rightGround` / `rightExcited` 是右侧模型类（等频谐振面、质量 $m$、角频率
    $\omega$、平衡位移 $\Delta q$）所对应的两个势能面
    $V_0(q)=\tfrac12 m\omega^2 q^2$ 与 $V_1(q)=\tfrac12 m\omega^2(q-\Delta q)^2+e_{00}$；
  - `rightGround_scaled` / `rightExcited_scaled` 证明：在 $x=q/\Delta q$ 下，
    右侧势能面精确等于左侧的 `groundSurface`/`excitedSurface`，其曲率参数正是
    右侧的 `reorganizationEnergy`。这正是桥前提 B1 的几何依据，而不是额外的物理假设。

  [English] On top of the two accepted interfaces this file defines the bridge object
  `ChemRelation.Bridge` of the relation analysis: the left curvature / reorganization
  parameter `lam` is identified with the right displaced equal-frequency model's
  `reorganizationEnergy` (bridge premise B1, structure field `lambda_eq`), with the
  right vibrational manifold `FCPOIS.DisplacedEqualFrequencyModel` as the shared
  geometric carrier.

  The file also makes the alignment of the two sides explicit in the **normalised
  nuclear coordinate**:
  - `rightGround` / `rightExcited` are the two potential-energy surfaces of the right
    model class (equal-frequency harmonic surfaces, mass $m$, angular frequency
    $\omega$, equilibrium displacement $\Delta q$),
    $V_0(q)=\tfrac12 m\omega^2 q^2$ and
    $V_1(q)=\tfrac12 m\omega^2(q-\Delta q)^2+e_{00}$;
  - `rightGround_scaled` / `rightExcited_scaled` prove that under $x=q/\Delta q$ the
    right surfaces equal exactly the left `groundSurface`/`excitedSurface`, with
    curvature parameter equal to the right `reorganizationEnergy`.  This is the
    geometric basis of bridge premise B1, not an extra physical assumption.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open scoped BigOperators

noncomputable section

/-! ### The bridge object / 桥接对象 -/

/-- 桥接对象：左侧 Stokes 位移模型的参数 $(\lambda,e_{00})$ 中的 $\lambda$ 与右侧
    等频纯位移谐振模型的 `reorganizationEnergy` 被识别为同一个重组能。
    结构字段 `lambda_eq` 就是桥前提 B1；它不可由任一侧的定理推出，因此显式保留。

    Bridge object: the left Stokes-shift parameter $\lambda$ is identified with the
    right displaced equal-frequency model's `reorganizationEnergy`.  The structure
    field `lambda_eq` is bridge premise B1; it follows from no theorem of either side
    and is therefore kept explicit. -/
structure Bridge where
  /-- 左侧 Stokes 位移模型的曲率／重组参数 $\lambda$。
      The left Stokes-shift curvature/reorganization parameter $\lambda$. -/
  lam : ℝ
  /-- 右侧等频纯位移谐振模型。/ The right displaced equal-frequency model. -/
  model : FCPOIS.DisplacedEqualFrequencyModel
  /-- 桥前提 B1：两侧的重组能是同一个量。
      Bridge premise B1: both sides' reorganization energies are the same quantity. -/
  lambda_eq : lam = model.reorganizationEnergy

namespace Bridge

variable (B : Bridge)

/-- 振动量子能量 $\hbar\omega$（右侧模型）。/ The vibrational quantum energy $\hbar\omega$
    of the right model. -/
def hbarOmega : ℝ := B.model.hbar * B.model.ω

/-- 右侧 Franck–Condon 谱的一阶矩（平均振动激发数）。
    First moment (mean vibrational excitation) of the right Franck–Condon spectrum. -/
def mean : ℝ := ∑' v : ℕ, (v : ℝ) * B.model.intensity v

/-- 右侧 Franck–Condon 谱的二阶中心矩（方差）。
    Second central moment (variance) of the right Franck–Condon spectrum. -/
def variance : ℝ := ∑' v : ℕ, ((v : ℝ) - B.model.S) ^ 2 * B.model.intensity v

/-- 振动量子能量严格为正。/ The vibrational quantum energy is strictly positive. -/
theorem hbarOmega_pos : 0 < B.hbarOmega :=
  mul_pos B.model.hbar_pos B.model.omega_pos

theorem hbarOmega_ne_zero : B.hbarOmega ≠ 0 := ne_of_gt B.hbarOmega_pos

/-- 桥前提 B1 使左侧的 $\lambda$ 非负（继承右侧重组能的非负性）。
    Bridge premise B1 makes the left $\lambda$ nonnegative (inheriting the right
    reorganization energy's nonnegativity). -/
theorem lam_nonneg : 0 ≤ B.lam := by
  rw [B.lambda_eq]
  exact B.model.reorganizationEnergy_nonneg

/-- 右侧一阶矩等于 Huang–Rhys 因子：$\sum_v vP_v=S$。
    The right first moment equals the Huang–Rhys factor: $\sum_v vP_v=S$. -/
theorem mean_eq_S : B.mean = B.model.S :=
  B.model.tsum_mean

/-- 右侧方差等于 Huang–Rhys 因子：$\sum_v (v-S)^2P_v=S$。
    The right variance equals the Huang–Rhys factor: $\sum_v (v-S)^2P_v=S$. -/
theorem variance_eq_S : B.variance = B.model.S :=
  B.model.tsum_variance

/-- 把右侧的 `S_eq_lambda_div`（$S=\lambda/(\hbar\omega)$）解出重组能：
    $\lambda=(\hbar\omega)S$。这是桥接两侧能量与无量纲矩的关键代数步。
    Solves the right `S_eq_lambda_div` ($S=\lambda/(\hbar\omega)$) for the
    reorganization energy: $\lambda=(\hbar\omega)S$.  This is the key algebraic step
    linking the left energies to the right dimensionless moments. -/
theorem reorganization_eq : B.model.reorganizationEnergy = B.hbarOmega * B.model.S := by
  have hne : B.model.hbar * B.model.ω ≠ 0 :=
    mul_ne_zero B.model.hbar_ne_zero (ne_of_gt B.model.omega_pos)
  have h := B.model.S_eq_lambda_div
  rw [h]
  exact (mul_div_cancel₀ B.model.reorganizationEnergy hne).symm

/-! ### Explicit surface alignment in the normalised coordinate
    / 归一化核坐标下的显式势能面对齐 -/

/-- 右侧模型类对应的基态势能面 $V_0(q)=\tfrac12 m\omega^2q^2$。
    The ground-state potential-energy surface $V_0(q)=\tfrac12 m\omega^2q^2$
    of the right model class. -/
def rightGround (M : FCPOIS.DisplacedEqualFrequencyModel) (q : ℝ) : ℝ :=
  M.m * M.ω ^ 2 * q ^ 2 / 2

/-- 右侧模型类对应的激发态势能面
    $V_1(q)=\tfrac12 m\omega^2(q-\Delta q)^2+e_{00}$。
    The excited-state potential-energy surface
    $V_1(q)=\tfrac12 m\omega^2(q-\Delta q)^2+e_{00}$ of the right model class. -/
def rightExcited (M : FCPOIS.DisplacedEqualFrequencyModel) (e00 q : ℝ) : ℝ :=
  M.m * M.ω ^ 2 * (q - M.Δq) ^ 2 / 2 + e00

/-- **势能面精确对齐（基态）**：在归一化坐标 $x=q/\Delta q$ 下，右侧基态势能面等于
    左侧的 `groundSurface`，曲率参数恰为右侧的 `reorganizationEnergy`。
    **Exact surface alignment (ground state).**  In the normalised coordinate
    $x=q/\Delta q$ the right ground surface equals the left `groundSurface`, with
    curvature parameter exactly the right `reorganizationEnergy`. -/
theorem rightGround_scaled (M : FCPOIS.DisplacedEqualFrequencyModel) (x : ℝ) :
    rightGround M (M.Δq * x) = StokesShift.groundSurface M.reorganizationEnergy x := by
  unfold rightGround StokesShift.groundSurface
    FCPOIS.DisplacedEqualFrequencyModel.reorganizationEnergy
  ring

/-- **势能面精确对齐（激发态）**：在归一化坐标 $x=q/\Delta q$ 下，右侧激发态势能面等于
    左侧的 `excitedSurface`（吸收/发射能量之外的常数 $e_{00}$ 原样保留）。
    **Exact surface alignment (excited state).**  In the normalised coordinate
    $x=q/\Delta q$ the right excited surface equals the left `excitedSurface` (the
    constant $e_{00}$ is carried over unchanged). -/
theorem rightExcited_scaled (M : FCPOIS.DisplacedEqualFrequencyModel) (e00 x : ℝ) :
    rightExcited M e00 (M.Δq * x) = StokesShift.excitedSurface M.reorganizationEnergy e00 x := by
  unfold rightExcited StokesShift.excitedSurface
    FCPOIS.DisplacedEqualFrequencyModel.reorganizationEnergy
  ring

/-- 对齐后的竖直能隙：在 $q=\Delta q\,x$ 处右侧的竖直能隙等于左侧在归一化坐标 $x$
    处的竖直能隙。 / Aligned vertical gap: at $q=\Delta q\,x$ the right vertical gap
    equals the left vertical gap at the normalised coordinate $x$. -/
theorem gap_scaled (M : FCPOIS.DisplacedEqualFrequencyModel) (e00 x : ℝ) :
    StokesShift.verticalGap (rightGround M) (rightExcited M e00) (M.Δq * x)
      = StokesShift.verticalGap (StokesShift.groundSurface M.reorganizationEnergy)
          (StokesShift.excitedSurface M.reorganizationEnergy e00) x := by
  unfold StokesShift.verticalGap
  rw [rightGround_scaled, rightExcited_scaled]

/-- 左侧吸收能等于右侧势能面在物理坐标 $q=0$ 处的竖直能隙。
    The left absorption energy equals the right vertical gap at the physical
    coordinate $q=0$. -/
theorem absorptionEnergy_eq_right (M : FCPOIS.DisplacedEqualFrequencyModel) (e00 : ℝ) :
    StokesShift.absorptionEnergy M.reorganizationEnergy e00
      = rightExcited M e00 0 - rightGround M 0 := by
  unfold StokesShift.absorptionEnergy StokesShift.verticalGap
  rw [← rightGround_scaled M 0, ← rightExcited_scaled M e00 0]
  simp

/-- 左侧发射能等于右侧势能面在物理坐标 $q=\Delta q$（弛豫后的激发态极小）处的竖直能隙。
    The left emission energy equals the right vertical gap at the physical coordinate
    $q=\Delta q$ (the relaxed excited-state minimum). -/
theorem emissionEnergy_eq_right (M : FCPOIS.DisplacedEqualFrequencyModel) (e00 : ℝ) :
    StokesShift.emissionEnergy M.reorganizationEnergy e00
      = rightExcited M e00 M.Δq - rightGround M M.Δq := by
  unfold StokesShift.emissionEnergy StokesShift.verticalGap
  rw [← rightGround_scaled M 1, ← rightExcited_scaled M e00 1]
  simp

end Bridge

end

end ChemRelation
