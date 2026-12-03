/-
  Theory TH-000048 — Hill Equation (Hill 配体结合方程)
  Definitions module / 定义模块.

  Theory Card (statement_zh): 对表观协同配体结合模型，设配体浓度 [L] ≥ 0、
  半饱和常数 K_d > 0、Hill 系数 n > 0，则结合分数
  θ([L]) = [L]^n / (K_d^n + [L]^n) 满足 0 ≤ θ < 1、半饱和点 θ(K_d) = 1/2、
  关于 [L] ≥ 0 严格递增且 lim_{[L]→∞} θ([L]) = 1。当 n = 1 时退化为双曲线
  Langmuir/Michaelis 形式，且 [L] > 0 时满足 Hill 图线性化关系
  ln(θ/(1−θ)) = n ln[L] − n ln K_d。

  Theory Card (statement_en): For phenomenological cooperative ligand binding
  with ligand concentration [L] ≥ 0, half-saturation constant K_d > 0, and
  Hill coefficient n > 0, the bound fraction
  θ([L]) = [L]^n / (K_d^n + [L]^n) satisfies 0 ≤ θ < 1, θ(K_d) = 1/2,
  strict monotonicity in [L] ≥ 0, and lim_{[L]→∞} θ([L]) = 1. For n = 1 it
  reduces to the hyperbolic Langmuir/Michaelis form, and for [L] > 0 the
  Hill-plot linearization ln(θ/(1−θ)) = n ln[L] − n ln K_d holds.

  This module fixes the mathematical objects of the model.  The physical
  domain (0 ≤ [L], 0 < K_d, 0 < n) is never hidden in the definitions: every
  definition is a total real-valued function, and every theorem carries the
  domain hypotheses explicitly.  The real power [L]^n is `Real.rpow`; for
  [L] ≥ 0 and n > 0 it agrees with the usual real power, including 0^n = 0.

  Conventions / 约定:
  * `K` is the half-saturation (dissociation) constant K_d, `n` the Hill
    coefficient, and `L` the free ligand concentration [L]; all three are
    real numbers in one coherent concentration scale.
  * The bound fraction θ is dimensionless; `freeFraction` is 1 − θ and
    `hillRatio` is the odds θ/(1−θ) whose logarithm is plotted in the
    Hill plot.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  The shared kernel exposes no ligand-binding interface, so these three
  definitions are local (`provisional_definitions` in `manifest.json`).
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Hill

/-- Hill bound fraction `θ([L]) = [L]^n / (K_d^n + [L]^n)`, with real
    exponent `n` interpreted as `Real.rpow`.

    Hill 结合分数 `θ([L]) = [L]^n / (K_d^n + [L]^n)`，实指数 `n` 取
    `Real.rpow`。该定义是全函数；物理适用域 `0 ≤ [L]`、`K_d > 0`、
    `n > 0` 在每个定理中显式给出。 -/
noncomputable def boundFraction (K n L : ℝ) : ℝ := L ^ n / (K ^ n + L ^ n)

/-- Free (unbound) fraction `1 − θ([L]) = K_d^n / (K_d^n + [L]^n)`.

    游离（未结合）分数 `1 − θ([L]) = K_d^n / (K_d^n + [L]^n)`。 -/
noncomputable def freeFraction (K n L : ℝ) : ℝ := K ^ n / (K ^ n + L ^ n)

/-- Hill ratio (odds) `θ/(1−θ)`, the argument of the logarithm in the
    Hill-plot linearization.

    Hill 比（优势）`θ/(1−θ)`，即 Hill 图线性化中取对数的量。 -/
noncomputable def hillRatio (K n L : ℝ) : ℝ :=
  boundFraction K n L / (1 - boundFraction K n L)

end Hill
