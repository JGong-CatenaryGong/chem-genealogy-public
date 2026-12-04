import Proofs.Derivation

/-!
  Theory TH-000116 — van't Hoff Temperature Dependence of Equilibrium Constants
  (平衡常数的 van't Hoff 温度依赖)
  `Proofs.Properties` — the sign of `ΔrH°` decides whether `K°` increases or decreases with `T`.
  / $\Delta_rH^\circ$ 的符号决定 $K^\circ$ 随 $T$ 增大还是减小。

  【中文】由微分形式与 `strictMonoOn_of_deriv_pos` / `strictAntiOn_of_deriv_neg`（Mathlib
  实分析均值定理）得到：
  * 吸热（$\Delta_rH^\circ>0$）时 $\ln K^\circ$ 与 $K^\circ$ 在 $(0,\infty)$ 上严格递增；
  * 放热（$\Delta_rH^\circ<0$）时 $\ln K^\circ$ 与 $K^\circ$ 在 $(0,\infty)$ 上严格递减。
  同时给出非严格版本 `logK_monotoneOn_of_endothermic` 等。

  [English] Combining the differential form with `strictMonoOn_of_deriv_pos` /
  `strictAntiOn_of_deriv_neg` (Mathlib's real mean value theorem) gives:
  * for an endothermic reaction ($\Delta_rH^\circ>0$), $\ln K^\circ$ and $K^\circ$ are strictly
    increasing on $(0,\infty)$;
  * for an exothermic reaction ($\Delta_rH^\circ<0$), $\ln K^\circ$ and $K^\circ$ are strictly
    decreasing on $(0,\infty)$.
  Non-strict versions such as `logK_monotoneOn_of_endothermic` are provided as well.
-/

namespace VANTHOFF

open ChemLean.Kernel

namespace VanHoffModel

/-- Endothermic: `ln K°` is strictly increasing in `T` on `(0, ∞)`.
    / 吸热：$\ln K^\circ$ 在 $(0,\infty)$ 上随 $T$ 严格递增。 -/
theorem logK_strictMonoOn_of_endothermic (M : VanHoffModel) (hendo : M.IsEndothermic) :
    StrictMonoOn (logK M.K) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact (M.vantHoff x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(M.vantHoff x hx).deriv]
    exact M.vantHoffRHS_pos x hx (hendo x hx)

/-- Endothermic: `K°` is strictly increasing in `T` on `(0, ∞)`.
    / 吸热：$K^\circ$ 在 $(0,\infty)$ 上随 $T$ 严格递增。 -/
theorem K_strictMonoOn_of_endothermic (M : VanHoffModel) (hendo : M.IsEndothermic) :
    StrictMonoOn M.K (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hlog : logK M.K x < logK M.K y := M.logK_strictMonoOn_of_endothermic hendo hx hy hxy
  have hx' : M.K x = Real.exp (logK M.K x) := (Real.exp_log (M.K_pos x hx)).symm
  have hy' : M.K y = Real.exp (logK M.K y) := (Real.exp_log (M.K_pos y hy)).symm
  rw [hx', hy']
  exact Real.exp_lt_exp.mpr hlog

/-- Exothermic: `ln K°` is strictly decreasing in `T` on `(0, ∞)`.
    / 放热：$\ln K^\circ$ 在 $(0,\infty)$ 上随 $T$ 严格递减。 -/
theorem logK_strictAntiOn_of_exothermic (M : VanHoffModel) (hexo : M.IsExothermic) :
    StrictAntiOn (logK M.K) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact (M.vantHoff x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(M.vantHoff x hx).deriv]
    exact M.vantHoffRHS_neg x hx (hexo x hx)

/-- Exothermic: `K°` is strictly decreasing in `T` on `(0, ∞)`.
    / 放热：$K^\circ$ 在 $(0,\infty)$ 上随 $T$ 严格递减。 -/
theorem K_strictAntiOn_of_exothermic (M : VanHoffModel) (hexo : M.IsExothermic) :
    StrictAntiOn M.K (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hlog : logK M.K y < logK M.K x := M.logK_strictAntiOn_of_exothermic hexo hx hy hxy
  have hx' : M.K x = Real.exp (logK M.K x) := (Real.exp_log (M.K_pos x hx)).symm
  have hy' : M.K y = Real.exp (logK M.K y) := (Real.exp_log (M.K_pos y hy)).symm
  rw [hx', hy']
  exact Real.exp_lt_exp.mpr hlog

/-- Non-strict version: endothermic `ΔrH° ≥ 0` makes `ln K°` monotone in `T`.
    / 非严格版本：$\Delta_rH^\circ\ge0$ 时 $\ln K^\circ$ 单调递增。 -/
theorem logK_monotoneOn_of_enthalpy_nonneg (M : VanHoffModel)
    (h : ∀ T, 0 < T → 0 ≤ M.ΔH T) : MonotoneOn (logK M.K) (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · intro x hx
    exact (M.vantHoff x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (M.vantHoff x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(M.vantHoff x hx).deriv]
    exact div_nonneg (h x hx) (mul_pos M.constants.R_pos (pow_pos hx 2)).le

/-- Pointwise form used by the main statement: endothermic reactions have
    `K°(T₁) < K°(T₂)` for `0 < T₁ < T₂`.
    / 主陈述使用的逐点形式：吸热反应在 $0<T_1<T_2$ 时 $K^\circ(T_1)<K^\circ(T_2)$。 -/
theorem K_lt_of_endothermic (M : VanHoffModel) (hendo : M.IsEndothermic)
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hlt : T₁ < T₂) :
    M.K T₁ < M.K T₂ :=
  M.K_strictMonoOn_of_endothermic hendo hT₁ hT₂ hlt

/-- Pointwise form used by the main statement: exothermic reactions have
    `K°(T₂) < K°(T₁)` for `0 < T₁ < T₂`.
    / 主陈述使用的逐点形式：放热反应在 $0<T_1<T_2$ 时 $K^\circ(T_2)<K^\circ(T_1)$。 -/
theorem K_gt_of_exothermic (M : VanHoffModel) (hexo : M.IsExothermic)
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hlt : T₁ < T₂) :
    M.K T₂ < M.K T₁ :=
  M.K_strictAntiOn_of_exothermic hexo hT₁ hT₂ hlt

end VanHoffModel

end VANTHOFF
