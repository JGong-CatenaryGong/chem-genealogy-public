/-
  Theory TH-000023 — WH
  Statements.lean — 卡片陈述的公开定理接口 / public theorem interface for the card

  【中文】本模块是面向关系分析与人阅读的陈述层，逐条对应 Theory Card：
  1. $y(\sin\theta)=K\lambda_X/D+4\varepsilon\sin\theta$（`width_decomposition`）；
  2. 两点割线斜率 $=4\varepsilon$（`slope_from_secant`）；
  3. $y(0)=K\lambda_X/D$（`intercept_from_zero`）；
  4. 截距反解晶粒尺寸 $K\lambda_X/y(0)=D$（`size_from_intercept`）；
  5. 斜率反解微应变 $\varepsilon=\text{slope}/4$（`strain_from_slope`）；
  6. 以原始参数写出的解包版本（`raw_width_decomposition`、`raw_size_recovered_statement`）。
  主定理为 `intercept_determines_size_and_slope_determines_strain`。

  【English】This module is the statement layer for relation analysis and human readers, mirroring
  the Theory Card clause by clause:
  1. $y(\sin\theta)=K\lambda_X/D+4\varepsilon\sin\theta$ (`width_decomposition`);
  2. the two-point secant slope is $=4\varepsilon$ (`slope_from_secant`);
  3. $y(0)=K\lambda_X/D$ (`intercept_from_zero`);
  4. the intercept inverts to the crystallite size $K\lambda_X/y(0)=D$ (`size_from_intercept`);
  5. the slope inverts to the microstrain $\varepsilon=\text{slope}/4$ (`strain_from_slope`);
  6. unpacked versions in raw parameters (`raw_width_decomposition`, `raw_size_recovered_statement`).
  The primary declaration is `intercept_determines_size_and_slope_determines_strain`.
-/
import Proofs

namespace WH

/-- 公开陈述：卡片线性分解 $y(\sin\theta)=K\lambda_X/D+4\varepsilon\sin\theta$。
Public statement: the card's linear decomposition
$y(\sin\theta)=K\lambda_X/D+4\varepsilon\sin\theta$. -/
theorem width_decomposition (M : WHModel) (theta : ℝ) :
    normalizedWidth M (sinTheta theta) =
      M.K * M.lambdaX / M.D + 4 * M.strain * Real.sin theta :=
  normalizedWidth_at_sin M theta

/-- 公开陈述：两点割线斜率等于 $4\varepsilon$。
Public statement: the two-point secant slope equals $4\varepsilon$. -/
theorem slope_from_secant (M : WHModel) {x₁ x₂ : ℝ} (h : x₁ ≠ x₂) :
    (normalizedWidth M x₂ - normalizedWidth M x₁) / (x₂ - x₁) = 4 * M.strain :=
  two_point_slope M h

/-- 公开陈述：截距 $y(0)=K\lambda_X/D$。Public statement: the intercept $y(0)=K\lambda_X/D$. -/
theorem intercept_from_zero (M : WHModel) :
    normalizedWidth M 0 = M.K * M.lambdaX / M.D :=
  normalizedWidth_zero M

/-- 公开陈述：由截距反解晶粒尺寸。Public statement: the intercept inverts to the crystallite size. -/
theorem size_from_intercept (M : WHModel) :
    M.K * M.lambdaX / normalizedWidth M 0 = M.D :=
  size_recovered_from_intercept M

/-- 公开陈述：由斜率反解微应变。Public statement: the slope inverts to the microstrain. -/
theorem strain_from_slope (M : WHModel) : M.strain = slope M / 4 :=
  strain_recovered_from_slope M

/-- 公开陈述：原始参数下的线性分解（解包结构）。
Public statement: linear decomposition in raw parameters (unpacking the structure). -/
theorem raw_width_decomposition (D K lam eps : ℝ) (hD : 0 < D) (hK : 0 < K) (hlam : 0 < lam)
    (x : ℝ) :
    normalizedWidth ⟨D, K, lam, eps, hD, hK, hlam⟩ x = K * lam / D + 4 * eps * x :=
  raw_decomposition D K lam eps hD hK hlam x

/-- 公开陈述：原始参数下由截距反解尺寸。
Public statement: size recovery from the intercept in raw parameters. -/
theorem raw_size_recovered_statement (D K lam eps : ℝ) (hD : 0 < D) (hK : 0 < K)
    (hlam : 0 < lam) :
    K * lam / normalizedWidth ⟨D, K, lam, eps, hD, hK, hlam⟩ 0 = D :=
  raw_size_recovered D K lam eps hD hK hlam

end WH
