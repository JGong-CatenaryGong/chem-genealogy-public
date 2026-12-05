/-
  Theory TH-000023 — WH（Williamson–Hall 分析 / Williamson–Hall Analysis）
  Definitions.lean — 模型接口与归一化峰宽定义 / model interface and normalized-width definitions

  【中文】本模块把理论卡中的 Williamson–Hall 线性分解实现为“归一化峰宽对 $x=\sin\theta$ 的仿射响应”：
  * `WHModel` 携带晶粒尺寸 `D`、形状因子 `K`、X 射线波长 `lambdaX` 与微应变 `strain`，
    并把卡片明确要求的 $D>0$、$K>0$（以及波长作为物理波长的正性）作为显式字段；
  * `sinTheta` 实现卡片的 $x=\sin\theta$；
  * `slope` 实现斜率 $4\varepsilon$，`intercept` 实现截距 $K\lambda_X/D$；
  * `affine` 把二者包装为 kernel 的 `ChemLean.Kernel.AffineResponse`，
    因此可直接复用 kernel 的 `AffineResponse.two_point_slope` 与 `AffineResponse.response_zero`；
  * `normalizedWidth` 是归一化峰宽 $y(x)=(K\lambda_X/D)+4\varepsilon x$。

  【English】This module realizes the Theory Card's Williamson–Hall linear decomposition as an
  affine response of the normalized peak width in $x=\sin\theta$:
  * `WHModel` carries the crystallite size `D`, shape factor `K`, X-ray wavelength `lambdaX`, and
    microstrain `strain`, with the card's explicit requirements $D>0$ and $K>0$ (and positivity of
    the physical wavelength) as explicit fields;
  * `sinTheta` implements the card's $x=\sin\theta$;
  * `slope` implements the slope $4\varepsilon$ and `intercept` the intercept $K\lambda_X/D$;
  * `affine` packages them as the kernel's `ChemLean.Kernel.AffineResponse`, so the kernel lemmas
    `AffineResponse.two_point_slope` and `AffineResponse.response_zero` are reused directly;
  * `normalizedWidth` is the normalized peak width $y(x)=(K\lambda_X/D)+4\varepsilon x$.
-/
import ChemLean.Kernel.Response
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace WH

open ChemLean.Kernel

/-- Williamson–Hall 模型参数：晶粒尺寸 $D$、形状因子 $K$、波长 $\lambda_X$、微应变 $\varepsilon$。
The Williamson–Hall model parameters: crystallite size $D$, shape factor $K$, wavelength
$\lambda_X$, and microstrain $\varepsilon$. -/
structure WHModel where
  /-- 晶粒尺寸 $D$（与波长同一长度单位）。Crystallite size $D$ (same length unit as the wavelength). -/
  D : ℝ
  /-- 形状因子 $K$（无量纲）。Shape factor $K$ (dimensionless). -/
  K : ℝ
  /-- X 射线波长 $\lambda_X$（与 $D$ 同一长度单位）。X-ray wavelength $\lambda_X$ (same length unit as $D$). -/
  lambdaX : ℝ
  /-- 微应变 $\varepsilon$（无量纲，带符号）。Microstrain $\varepsilon$ (dimensionless, signed). -/
  strain : ℝ
  /-- 卡片前提 $D>0$。Card premise $D>0$. -/
  D_pos : 0 < D
  /-- 卡片前提 $K>0$。Card premise $K>0$. -/
  K_pos : 0 < K
  /-- 物理波长为正；卡片只写 $\lambda_X$，其正性属于波长约定。Positivity of the physical wavelength;
  the card writes only $\lambda_X$, and its positivity is part of the wavelength convention. -/
  lambdaX_pos : 0 < lambdaX

/-- 卡片中的 $x=\sin\theta$。The card's $x=\sin\theta$. -/
noncomputable def sinTheta (theta : ℝ) : ℝ := Real.sin theta

/-- 斜率 $4\varepsilon$ / the slope $4\varepsilon$. -/
def slope (M : WHModel) : ℝ := 4 * M.strain

/-- 截距 $K\lambda_X/D$ / the intercept $K\lambda_X/D$. -/
noncomputable def intercept (M : WHModel) : ℝ := M.K * M.lambdaX / M.D

/-- 把 Williamson–Hall 直线包装成 kernel 的仿射响应接口：
$y(x)=\text{slope}\cdot x+\text{intercept}$。
Packages the Williamson–Hall line as the kernel affine-response interface:
$y(x)=\text{slope}\cdot x+\text{intercept}$. -/
noncomputable def affine (M : WHModel) : AffineResponse :=
  { slope := slope M
    intercept := intercept M
    convention :=
      { symbol := "y"
        unit := "1"
        reference := "normalized peak width y versus x = sin θ" } }

/-- 归一化峰宽 $y(x)$，取自仿射响应 `affine`。The normalized peak width $y(x)$, read off the affine
response `affine`. -/
noncomputable def normalizedWidth (M : WHModel) (x : ℝ) : ℝ := (affine M).response x

end WH
