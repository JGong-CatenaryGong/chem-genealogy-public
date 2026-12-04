import Definitions

/-!
  Theory TH-000116 — van't Hoff Temperature Dependence of Equilibrium Constants
  (平衡常数的 van't Hoff 温度依赖)
  `Proofs.Derivation` — the differential form and the auxiliary shifted logarithm.
  / 微分形式与辅助移位对数函数。

  【中文】本模块把模型字段 `VanHoffModel.vantHoff` 展开为可用的导数陈述，并证明：
  * `logK_hasDerivAt` / `logK_deriv` — $d\ln K^\circ/dT=\Delta_rH^\circ/(RT^2)$；
  * `vantHoffRHS_pos` / `vantHoffRHS_neg` — 右端符号由 $\Delta_rH^\circ$ 的符号决定；
  * `shiftedLogK_hasDerivAt` — $\ln K^\circ(T)+(h/R)T^{-1}$ 的导数为
    $(\Delta_rH^\circ(T)-h)/(RT^2)$，这是积分形式证明的关键。

  [English] This module unfolds the model field `VanHoffModel.vantHoff` into usable derivative
  statements and proves:
  * `logK_hasDerivAt` / `logK_deriv` — $d\ln K^\circ/dT=\Delta_rH^\circ/(RT^2)$;
  * `vantHoffRHS_pos` / `vantHoffRHS_neg` — the sign of the right-hand side is decided by the sign
    of $\Delta_rH^\circ$;
  * `shiftedLogK_hasDerivAt` — the derivative of $\ln K^\circ(T)+(h/R)T^{-1}$ is
    $(\Delta_rH^\circ(T)-h)/(RT^2)$, the key step of the integrated-form proof.
-/

namespace VANTHOFF

open ChemLean.Kernel

namespace VanHoffModel

/-- The van't Hoff differential form as a `HasDerivAt` statement.
    / van't Hoff 微分形式的 `HasDerivAt` 陈述。 -/
theorem logK_hasDerivAt (M : VanHoffModel) (T : ℝ) (hT : 0 < T) :
    HasDerivAt (logK M.K) (M.ΔH T / (M.constants.R * T ^ 2)) T :=
  M.vantHoff T hT

/-- The van't Hoff differential form as a `deriv` statement:
    `d ln K°/dT = ΔrH°/(R T²)` for `T > 0`.
    / van't Hoff 微分形式的 `deriv` 陈述：对 $T>0$，
    $d\ln K^\circ/dT=\Delta_rH^\circ/(RT^2)$。 -/
theorem logK_deriv (M : VanHoffModel) (T : ℝ) (hT : 0 < T) :
    deriv (logK M.K) T = M.ΔH T / (M.constants.R * T ^ 2) :=
  (M.vantHoff T hT).deriv

/-- For `ΔrH°(T) > 0` the right-hand side of the van't Hoff equation is positive.
    / 当 $\Delta_rH^\circ(T)>0$ 时 van't Hoff 方程右端为正。 -/
theorem vantHoffRHS_pos (M : VanHoffModel) (T : ℝ) (hT : 0 < T) (hΔ : 0 < M.ΔH T) :
    0 < M.ΔH T / (M.constants.R * T ^ 2) :=
  div_pos hΔ (mul_pos M.constants.R_pos (pow_pos hT 2))

/-- For `ΔrH°(T) < 0` the right-hand side of the van't Hoff equation is negative.
    / 当 $\Delta_rH^\circ(T)<0$ 时 van't Hoff 方程右端为负。 -/
theorem vantHoffRHS_neg (M : VanHoffModel) (T : ℝ) (hT : 0 < T) (hΔ : M.ΔH T < 0) :
    M.ΔH T / (M.constants.R * T ^ 2) < 0 :=
  div_neg_of_neg_of_pos hΔ (mul_pos M.constants.R_pos (pow_pos hT 2))

/-- The shifted logarithm `ln K°(T) + (h/R)·T⁻¹` has derivative
    `(ΔrH°(T) - h)/(R T²)` at every `T > 0`.
    / 移位对数 $\ln K^\circ(T)+(h/R)T^{-1}$ 在每个 $T>0$ 处的导数为
    $(\Delta_rH^\circ(T)-h)/(RT^2)$。 -/
theorem shiftedLogK_hasDerivAt (M : VanHoffModel) (h T : ℝ) (hT : 0 < T) :
    HasDerivAt (M.shiftedLogK h) (M.shiftedLogKDeriv h T) T := by
  have hinv : HasDerivAt (fun y : ℝ => (h / M.constants.R) * y⁻¹)
      ((h / M.constants.R) * (-(T ^ 2)⁻¹)) T :=
    (hasDerivAt_inv hT.ne').const_mul (h / M.constants.R)
  have hsum : HasDerivAt (M.shiftedLogK h)
      (M.ΔH T / (M.constants.R * T ^ 2) + (h / M.constants.R) * (-(T ^ 2)⁻¹)) T :=
    (M.vantHoff T hT).add hinv
  refine hsum.congr_deriv ?_
  unfold shiftedLogKDeriv
  have hR : M.constants.R ≠ 0 := M.constants.R_ne_zero
  have hT0 : T ≠ 0 := hT.ne'
  field_simp
  ring

end VanHoffModel

end VANTHOFF
