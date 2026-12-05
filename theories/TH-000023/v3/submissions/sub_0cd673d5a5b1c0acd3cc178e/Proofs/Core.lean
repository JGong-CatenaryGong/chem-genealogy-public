/-
  Theory TH-000023 — WH
  Proofs/Core.lean — 卡片线性分解的证明 / proofs of the card's linear decomposition

  【中文】本模块证明：归一化峰宽 $y(x)$ 是斜率为 $4\varepsilon$、截距为 $K\lambda_X/D$ 的仿射函数；
  对 $x=\sin\theta$ 即卡片的 $y=K\lambda_X/D+4\varepsilon\sin\theta$；由两点的割线斜率读出 $4\varepsilon$，
  由 $y(0)$ 反解出 $D$，由斜率反解出 $\varepsilon$，并证明截距/斜率分别唯一决定 $D$ 与 $\varepsilon$。
  两点斜率与 $y(0)$ 直接复用 kernel 的 `AffineResponse.two_point_slope` 与
  `AffineResponse.response_zero`。

  【English】This module proves that the normalized peak width $y(x)$ is affine with slope
  $4\varepsilon$ and intercept $K\lambda_X/D$; for $x=\sin\theta$ this is the card's
  $y=K\lambda_X/D+4\varepsilon\sin\theta$. The two-point secant reads off $4\varepsilon$, $y(0)$
  inverts to $D$, the slope inverts to $\varepsilon$, and intercept/slope uniquely determine $D$
  and $\varepsilon$. The two-point slope and $y(0)$ reuse the kernel lemmas
  `AffineResponse.two_point_slope` and `AffineResponse.response_zero` directly.
-/
import Definitions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace WH

open ChemLean.Kernel

/-- 斜率就是 $4\varepsilon$。The slope is $4\varepsilon$. -/
theorem slope_eq_four_mul_strain (M : WHModel) : slope M = 4 * M.strain := rfl

/-- 截距就是 $K\lambda_X/D$。The intercept is $K\lambda_X/D$. -/
theorem intercept_eq_shape_factor_mul_wavelength_div_size (M : WHModel) :
    intercept M = M.K * M.lambdaX / M.D := rfl

/-- 仿射包装的斜率等于 $4\varepsilon$。The packaged affine slope equals $4\varepsilon$. -/
theorem affine_slope (M : WHModel) : (affine M).slope = 4 * M.strain := rfl

/-- 仿射包装的截距等于 $K\lambda_X/D$。The packaged affine intercept equals $K\lambda_X/D$. -/
theorem affine_intercept (M : WHModel) : (affine M).intercept = M.K * M.lambdaX / M.D := rfl

/-- 归一化峰宽就是 kernel 仿射响应 `normalizedWidth M x = (affine M).response x`。
The normalized width is exactly the kernel affine response `normalizedWidth M x = (affine M).response x`. -/
theorem normalizedWidth_eq_affine_response (M : WHModel) (x : ℝ) :
    normalizedWidth M x = (affine M).response x := rfl

/-- 卡片公式：$y(x)=K\lambda_X/D+4\varepsilon x$。
The card formula: $y(x)=K\lambda_X/D+4\varepsilon x$. -/
theorem normalizedWidth_eq (M : WHModel) (x : ℝ) :
    normalizedWidth M x = M.K * M.lambdaX / M.D + 4 * M.strain * x := by
  simp only [normalizedWidth, affine, AffineResponse.response, slope, intercept]
  ring

/-- 以 $x=\sin\theta$ 写出的卡片公式：$y(\sin\theta)=K\lambda_X/D+4\varepsilon\sin\theta$。
The card formula with $x=\sin\theta$: $y(\sin\theta)=K\lambda_X/D+4\varepsilon\sin\theta$. -/
theorem normalizedWidth_at_sin (M : WHModel) (theta : ℝ) :
    normalizedWidth M (sinTheta theta) =
      M.K * M.lambdaX / M.D + 4 * M.strain * Real.sin theta := by
  rw [normalizedWidth_eq]
  simp only [sinTheta]

/-- 截距：$y(0)=K\lambda_X/D$（复用 `AffineResponse.response_zero`）。
Intercept: $y(0)=K\lambda_X/D$ (reusing `AffineResponse.response_zero`). -/
theorem normalizedWidth_zero (M : WHModel) :
    normalizedWidth M 0 = M.K * M.lambdaX / M.D := by
  have h := AffineResponse.response_zero (affine M)
  simpa only [normalizedWidth, affine, intercept] using h

/-- 两点割线斜率等于 $4\varepsilon$（复用 `AffineResponse.two_point_slope`）。
The two-point secant slope equals $4\varepsilon$ (reusing `AffineResponse.two_point_slope`). -/
theorem two_point_slope (M : WHModel) {x₁ x₂ : ℝ} (h : x₁ ≠ x₂) :
    (normalizedWidth M x₂ - normalizedWidth M x₁) / (x₂ - x₁) = 4 * M.strain := by
  have hker := AffineResponse.two_point_slope (affine M) h
  simpa only [normalizedWidth, affine, slope] using hker

/-- 截距为正：$K\lambda_X/D>0$。The intercept is positive: $K\lambda_X/D>0$. -/
theorem intercept_pos (M : WHModel) : 0 < intercept M := by
  unfold intercept
  exact div_pos (mul_pos M.K_pos M.lambdaX_pos) M.D_pos

/-- 截距非零。The intercept is nonzero. -/
theorem intercept_ne_zero (M : WHModel) : intercept M ≠ 0 :=
  ne_of_gt (intercept_pos M)

/-- 由截距反解晶粒尺寸：$K\lambda_X/y(0)=D$。
Recovering the crystallite size from the intercept: $K\lambda_X/y(0)=D$. -/
theorem size_recovered_from_intercept (M : WHModel) :
    M.K * M.lambdaX / normalizedWidth M 0 = M.D := by
  rw [normalizedWidth_zero]
  have hK : M.K ≠ 0 := ne_of_gt M.K_pos
  have hlam : M.lambdaX ≠ 0 := ne_of_gt M.lambdaX_pos
  have hD : M.D ≠ 0 := ne_of_gt M.D_pos
  field_simp [hK, hlam, hD]

/-- 由斜率反解微应变：$\varepsilon=(4\varepsilon)/4$。
Recovering the microstrain from the slope: $\varepsilon=(4\varepsilon)/4$. -/
theorem strain_recovered_from_slope (M : WHModel) : M.strain = slope M / 4 := by
  simp only [slope]
  ring

/-- 截距唯一决定晶粒尺寸：在相同 $K,\lambda_X$ 下，相同截距给出相同 $D$。
The intercept uniquely determines the crystallite size: with the same $K,\lambda_X$, equal
intercepts give equal $D$. -/
theorem size_unique_from_intercept (M₁ M₂ : WHModel)
    (hK : M₁.K = M₂.K) (hlam : M₁.lambdaX = M₂.lambdaX)
    (h : intercept M₁ = intercept M₂) : M₁.D = M₂.D := by
  simp only [intercept] at h
  rw [hK, hlam] at h
  have hKlam : M₂.K * M₂.lambdaX ≠ 0 := ne_of_gt (mul_pos M₂.K_pos M₂.lambdaX_pos)
  rw [div_eq_div_iff (ne_of_gt M₁.D_pos) (ne_of_gt M₂.D_pos)] at h
  exact (mul_left_cancel₀ hKlam h).symm

/-- 斜率唯一决定微应变：相同斜率给出相同 $\varepsilon$。
The slope uniquely determines the microstrain: equal slopes give equal $\varepsilon$. -/
theorem strain_unique_from_slope (M₁ M₂ : WHModel)
    (h : slope M₁ = slope M₂) : M₁.strain = M₂.strain := by
  simp only [slope] at h
  linarith

/-- 主定理：对任意两个不同的 $x_1\ne x_2$，割线斜率给出 $4\varepsilon$，$y(0)$ 给出
$K\lambda_X/D$ 并反解出 $D$，斜率反解出 $\varepsilon$。这是卡片的“截距给出晶粒尺寸、斜率给出微应变”。
Main theorem: for any two distinct $x_1\ne x_2$ the secant slope gives $4\varepsilon$, $y(0)$ gives
$K\lambda_X/D$ and inverts to $D$, and the slope inverts to $\varepsilon$. This is the card's
"intercept determines crystallite size, slope determines microstrain". -/
theorem intercept_determines_size_and_slope_determines_strain
    (M : WHModel) {x₁ x₂ : ℝ} (h : x₁ ≠ x₂) :
    (normalizedWidth M x₂ - normalizedWidth M x₁) / (x₂ - x₁) = 4 * M.strain ∧
    normalizedWidth M 0 = M.K * M.lambdaX / M.D ∧
    M.K * M.lambdaX / normalizedWidth M 0 = M.D ∧
    M.strain = slope M / 4 :=
  ⟨two_point_slope M h, normalizedWidth_zero M,
   size_recovered_from_intercept M, strain_recovered_from_slope M⟩

/-- 解包/实例化定理：直接以卡片原始参数 $D,K,\lambda_X,\varepsilon$ 与显式正性假设陈述线性分解，
不经过 `WHModel` 结构。Unpacking/instantiation theorem: states the linear decomposition directly in
terms of the card's raw parameters $D,K,\lambda_X,\varepsilon$ and explicit positivity hypotheses,
without going through the `WHModel` structure. -/
theorem raw_decomposition (D K lam eps : ℝ) (hD : 0 < D) (hK : 0 < K) (hlam : 0 < lam)
    (x : ℝ) :
    normalizedWidth ⟨D, K, lam, eps, hD, hK, hlam⟩ x = K * lam / D + 4 * eps * x := by
  simpa using normalizedWidth_eq ⟨D, K, lam, eps, hD, hK, hlam⟩ x

/-- 解包定理：以原始参数反解晶粒尺寸 $K\lambda_X/y(0)=D$。
Unpacking theorem: recovers the crystallite size from raw parameters, $K\lambda_X/y(0)=D$. -/
theorem raw_size_recovered (D K lam eps : ℝ) (hD : 0 < D) (hK : 0 < K) (hlam : 0 < lam) :
    K * lam / normalizedWidth ⟨D, K, lam, eps, hD, hK, hlam⟩ 0 = D :=
  size_recovered_from_intercept ⟨D, K, lam, eps, hD, hK, hlam⟩

end WH
