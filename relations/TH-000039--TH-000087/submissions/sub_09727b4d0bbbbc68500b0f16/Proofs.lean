/-
  Relation package: TH-000039 × TH-000087

  Proofs.lean — 关系分析的证明层 / proof layer of the relation analysis.

  【中文】本文件在桥接对象 `ChemRelation.Bridge` 上证明：
  - `ChemRelation.Bridge.mean_eq_lam_div`：右侧 Franck–Condon 谱的一阶矩（平均振动
    激发数）等于左侧重组能除以振动量子能量，$S=\bar v=\lambda/(\hbar\omega)$；
  - `ChemRelation.Bridge.shift_eq_two_hbarOmega_S`：
    $\Delta E_{\mathrm{Stokes}}=2\hbar\omega\,S$；
  - `ChemRelation.Bridge.shift_eq_two_hbarOmega_mean` 与
    `shift_eq_two_hbarOmega_variance`：Stokes 位移既等于 $2\hbar\omega$ 乘右侧
    Poisson 谱的均值，也等于 $2\hbar\omega$ 乘其方差（Fano 因子为一）；
  - 位移与 $e_{00}$ 无关（继承左侧结果）；
  - 有位移（$\Delta q\neq0$）时 $\lambda$、均值、方差与位移全为正；
  - 无位移（$\Delta q=0$）时它们全为零（极限退化）；
  - 桥前提必要性（排除点）：固定右侧模型，若左侧 $\lambda'\neq\lambda_R$，则跨侧
    恒等式 $\Delta E_{\mathrm{Stokes}}(\lambda')=2\hbar\omega\,\bar v$ 失效。

  [English] On the bridge object `ChemRelation.Bridge` this file proves:
  - `ChemRelation.Bridge.mean_eq_lam_div`: the right Franck–Condon first moment (mean
    vibrational excitation) equals the left reorganization energy divided by the
    vibrational quantum energy, $S=\bar v=\lambda/(\hbar\omega)$;
  - `ChemRelation.Bridge.shift_eq_two_hbarOmega_S`:
    $\Delta E_{\mathrm{Stokes}}=2\hbar\omega\,S$;
  - `ChemRelation.Bridge.shift_eq_two_hbarOmega_mean` and
    `shift_eq_two_hbarOmega_variance`: the Stokes shift equals $2\hbar\omega$ times the
    mean of the right Poisson spectrum and also $2\hbar\omega$ times its variance
    (Fano factor one);
  - the shift is independent of $e_{00}$ (inherited from the left);
  - for a displaced equilibrium ($\Delta q\neq0$) $\lambda$, the mean, the variance and
    the shift are all positive;
  - for no displacement ($\Delta q=0$) they all vanish (regime limit);
  - necessity of the bridge premise (exclusion point): with the right model fixed, if
    the left $\lambda'\neq\lambda_R$ then the cross identity
    $\Delta E_{\mathrm{Stokes}}(\lambda')=2\hbar\omega\,\bar v$ fails.
-/
import Definitions

namespace ChemRelation

open scoped BigOperators

noncomputable section

namespace Bridge

variable (B : Bridge)

/-! ### The cross-theory identity / 跨理论恒等式 -/

/-- 左侧的重组能除以振动量子能量恰为右侧谱的一阶矩（平均振动激发数）。
    The left reorganization energy divided by the vibrational quantum energy is exactly
    the right spectrum's first moment (mean vibrational excitation). -/
theorem mean_eq_lam_div : B.mean = B.lam / B.hbarOmega := by
  rw [B.mean_eq_S, B.model.S_eq_lambda_div, ← B.lambda_eq]
  rfl

/-- **Stokes 位移 = $2\hbar\omega S$**：把左侧的 $2\lambda$ 与右侧的
    $S=\lambda/(\hbar\omega)$ 组合起来。 / **Stokes shift $=2\hbar\omega S$**: combine the
    left $2\lambda$ with the right $S=\lambda/(\hbar\omega)$. -/
theorem shift_eq_two_hbarOmega_S (e00 : ℝ) :
    StokesShift.stokesShift B.lam e00 = 2 * B.hbarOmega * B.model.S := by
  calc StokesShift.stokesShift B.lam e00 = 2 * B.lam :=
        StokesShift.stokes_shift_eq_two_lambda B.lam e00
    _ = 2 * B.model.reorganizationEnergy := by rw [B.lambda_eq]
    _ = 2 * (B.hbarOmega * B.model.S) := by rw [B.reorganization_eq]
    _ = 2 * B.hbarOmega * B.model.S := by ring

/-- **主跨侧恒等式**：Stokes 位移（能量）等于 $2\hbar\omega$ 乘以右侧 Franck–Condon
    Poisson 谱的一阶矩。左侧的 $2\lambda$ 与右侧的 $\sum_v vP_v=S=\lambda/(\hbar\omega)$
    在此精确闭合，与 $e_{00}$ 无关。
    **Main cross identity**: the Stokes shift (an energy) equals $2\hbar\omega$ times the
    first moment of the right Franck–Condon Poisson spectrum.  The left $2\lambda$ and
    the right $\sum_v vP_v=S=\lambda/(\hbar\omega)$ close exactly here, independently of
    $e_{00}$. -/
theorem shift_eq_two_hbarOmega_mean (e00 : ℝ) :
    StokesShift.stokesShift B.lam e00 = 2 * B.hbarOmega * B.mean := by
  rw [B.shift_eq_two_hbarOmega_S e00, ← B.mean_eq_S]

/-- **方差形式**：Stokes 位移也等于 $2\hbar\omega$ 乘以右侧谱的方差；因右侧满足
    “方差 = 均值”（Fano 因子一），两种写法一致。
    **Variance form**: the Stokes shift also equals $2\hbar\omega$ times the right
    spectrum's variance; since the right side satisfies "variance = mean" (Fano factor
    one) the two forms agree. -/
theorem shift_eq_two_hbarOmega_variance (e00 : ℝ) :
    StokesShift.stokesShift B.lam e00 = 2 * B.hbarOmega * B.variance := by
  rw [B.shift_eq_two_hbarOmega_S e00, ← B.variance_eq_S]

/-- 位移等于两倍右侧重组能（桥前提 B1 的直接改写）。
    The shift equals twice the right reorganization energy (a direct rewriting through
    bridge premise B1). -/
theorem shift_eq_two_reorganization (e00 : ℝ) :
    StokesShift.stokesShift B.lam e00 = 2 * B.model.reorganizationEnergy := by
  rw [StokesShift.stokes_shift_eq_two_lambda, B.lambda_eq]

/-- 左侧模型自身的重组能等于其曲率参数 $\lambda$（左侧
    `StokesShift.excitedRelaxation_eq_lam` 的直接改写）。
    The left model's own reorganization energy equals its curvature parameter $\lambda$
    (a direct rewriting of the left `StokesShift.excitedRelaxation_eq_lam`). -/
theorem left_reorganizationEnergy_eq (e00 : ℝ) :
    StokesShift.reorganizationEnergy B.lam e00 = B.lam := by
  unfold StokesShift.reorganizationEnergy
  exact StokesShift.excitedRelaxation_eq_lam B.lam e00

/-- **重组能层面的结果同一**：在桥前提 B1 下，左侧的重组能与右侧模型的
    `reorganizationEnergy` 相等；因此两侧对“重组能”这一物理量给出相同的值。
    **Result identity at the reorganization-energy level**: under bridge premise B1 the
    left reorganization energy equals the right model's `reorganizationEnergy`; both
    sides therefore give the same value for the physical reorganization energy. -/
theorem reorganizationEnergy_eq (e00 : ℝ) :
    StokesShift.reorganizationEnergy B.lam e00 = B.model.reorganizationEnergy := by
  rw [B.left_reorganizationEnergy_eq e00, B.lambda_eq]

/-- 固定桥接对象时位移与 $e_{00}$ 无关（继承左侧
    `StokesShift.stokes_shift_independent_of_e00`）。
    With the bridge object fixed the shift is independent of $e_{00}$ (inherited from
    the left `StokesShift.stokes_shift_independent_of_e00`). -/
theorem shift_independent_of_e00 (e00₁ e00₂ : ℝ) :
    StokesShift.stokesShift B.lam e00₁ = StokesShift.stokesShift B.lam e00₂ :=
  StokesShift.stokes_shift_independent_of_e00 B.lam e00₁ e00₂

/-! ### Positivity of the composed quantities / 组合量的正性 -/

/-- 有位移时右侧重组能严格为正。 / For a displaced equilibrium the right
    reorganization energy is strictly positive. -/
theorem reorganization_pos_of_displaced (hΔ : B.model.Δq ≠ 0) :
    0 < B.model.reorganizationEnergy := by
  have hm : 0 < B.model.m := B.model.mass_pos
  have hw : 0 < B.model.ω := B.model.omega_pos
  have hq : 0 < B.model.Δq ^ 2 := by
    rw [pow_two]
    exact mul_self_pos.mpr hΔ
  unfold FCPOIS.DisplacedEqualFrequencyModel.reorganizationEnergy
  positivity

/-- 有位移时桥接的左侧 $\lambda$ 严格为正（因此左侧主定理的正性假设自动满足）。
    For a displaced equilibrium the bridged left $\lambda$ is strictly positive (so the
    positivity hypothesis of the left main theorem holds automatically). -/
theorem lam_pos_of_displaced (hΔ : B.model.Δq ≠ 0) : 0 < B.lam := by
  rw [B.lambda_eq]
  exact B.reorganization_pos_of_displaced hΔ

/-- 有位移时 Huang–Rhys 因子严格为正。 / For a displaced equilibrium the Huang–Rhys
    factor is strictly positive. -/
theorem S_pos_of_displaced (hΔ : B.model.Δq ≠ 0) : 0 < B.model.S := by
  have hne : B.model.S ≠ 0 := by
    intro h
    exact hΔ ((B.model.S_eq_zero_iff).mp h)
  exact lt_of_le_of_ne B.model.S_nonneg (Ne.symm hne)

theorem mean_pos_of_displaced (hΔ : B.model.Δq ≠ 0) : 0 < B.mean := by
  rw [B.mean_eq_S]
  exact B.S_pos_of_displaced hΔ

theorem variance_pos_of_displaced (hΔ : B.model.Δq ≠ 0) : 0 < B.variance := by
  rw [B.variance_eq_S]
  exact B.S_pos_of_displaced hΔ

/-- **正性**：有位移时左侧的 $\lambda$、右侧谱的均值与方差、以及 Stokes 位移全为正。
    **Positivity**: for a displaced equilibrium the left $\lambda$, the right spectrum's
    mean and variance, and the Stokes shift are all positive. -/
theorem shift_pos_of_displaced (hΔ : B.model.Δq ≠ 0) (e00 : ℝ) :
    0 < StokesShift.stokesShift B.lam e00 :=
  StokesShift.stokes_shift_pos B.lam e00 (B.lam_pos_of_displaced hΔ)

/-! ### Regime limit: no displacement / 极限退化：无位移 -/

/-- 无位移时右侧重组能为零。 / With no displacement the right reorganization energy
    vanishes. -/
theorem reorganization_eq_zero_of_no_displacement (hΔ : B.model.Δq = 0) :
    B.model.reorganizationEnergy = 0 := by
  unfold FCPOIS.DisplacedEqualFrequencyModel.reorganizationEnergy
  rw [hΔ]
  ring

theorem lam_eq_zero_of_no_displacement (hΔ : B.model.Δq = 0) : B.lam = 0 := by
  rw [B.lambda_eq, B.reorganization_eq_zero_of_no_displacement hΔ]

theorem mean_eq_zero_of_no_displacement (hΔ : B.model.Δq = 0) : B.mean = 0 := by
  rw [B.mean_eq_S, B.model.S_eq_zero_of_no_displacement hΔ]

theorem variance_eq_zero_of_no_displacement (hΔ : B.model.Δq = 0) : B.variance = 0 := by
  rw [B.variance_eq_S, B.model.S_eq_zero_of_no_displacement hΔ]

/-- **极限退化**：无位移（$\Delta q=0$）时 $\lambda$、均值、方差与 Stokes 位移全为零；
    跨侧恒等式 $0=2\hbar\omega\cdot0$ 仍然成立，但退化为平凡恒等式。
    **Regime limit**: with no displacement ($\Delta q=0$) $\lambda$, the mean, the
    variance and the Stokes shift all vanish; the cross identity
    $0=2\hbar\omega\cdot0$ still holds but degenerates to a trivial identity. -/
theorem collapse_of_no_displacement (hΔ : B.model.Δq = 0) (e00 : ℝ) :
    B.lam = 0 ∧ B.mean = 0 ∧ B.variance = 0 ∧
      StokesShift.stokesShift B.lam e00 = 0 := by
  refine ⟨B.lam_eq_zero_of_no_displacement hΔ,
    B.mean_eq_zero_of_no_displacement hΔ,
    B.variance_eq_zero_of_no_displacement hΔ, ?_⟩
  rw [StokesShift.stokes_shift_eq_two_lambda, B.lam_eq_zero_of_no_displacement hΔ, mul_zero]

/-! ### Exclusion point: the λ bridge is necessary / 排除点：λ 桥不可省略 -/

/-- **桥前提必要性（排除点）**：固定右侧模型（从而固定 $\hbar\omega$ 与均值
    $\bar v$），若左侧取 $\lambda'\neq\lambda_R$，则跨侧恒等式
    $\Delta E_{\mathrm{Stokes}}(\lambda')=2\hbar\omega\,\bar v$ 失效。因此 B1 不是
    装饰性假设，而是该恒等式成立的必要条件。
    **Necessity of the bridge premise (exclusion point).**  With the right model fixed
    (hence $\hbar\omega$ and $\bar v$ fixed), if the left side takes
    $\lambda'\neq\lambda_R$ then the cross identity
    $\Delta E_{\mathrm{Stokes}}(\lambda')=2\hbar\omega\,\bar v$ fails.  B1 is therefore
    not decorative but necessary for the identity. -/
theorem shift_ne_of_lambda_ne (lam' : ℝ) (h : lam' ≠ B.lam) (e00 : ℝ) :
    StokesShift.stokesShift lam' e00 ≠ 2 * B.hbarOmega * B.mean := by
  intro hEq
  have h1 : StokesShift.stokesShift lam' e00 = 2 * lam' :=
    StokesShift.stokes_shift_eq_two_lambda lam' e00
  have h2 : 2 * B.hbarOmega * B.mean = 2 * B.lam := by
    rw [← B.shift_eq_two_hbarOmega_mean e00, StokesShift.stokes_shift_eq_two_lambda]
  have h3 : 2 * lam' = 2 * B.lam := by
    calc 2 * lam' = StokesShift.stokesShift lam' e00 := h1.symm
      _ = 2 * B.hbarOmega * B.mean := hEq
      _ = 2 * B.lam := h2
  have h4 : lam' = B.lam := by linarith
  exact h h4

end Bridge

end

end ChemRelation
