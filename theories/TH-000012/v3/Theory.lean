/-
  Theory TH-000012 — Smoluchowski Diffusion (Smoluchowski 扩散理论)
  Root module of the formalization artifact / 形式化工件的根模块.

  Theory Card (statement_zh / 中文卡片陈述):
  设扩散系数 $D\neq 0$、$\beta>0$ 为逆温度，$V$ 为可微外势，$p>0$ 为可微概率密度。
  Smoluchowski 电流为 $J(x)=-D[p'(x)+\beta p(x)V'(x)]$。对每个 $x$，
  $J(x)=0$ 当且仅当 $p'(x)+\beta p(x)V'(x)=0$，即 $x$ 处的局部细致平衡条件。
  该结论是在可微性和 $D\neq0$ 假设下的一维局部恒等式，并不单独给出全局稳态分布
  或反应速率。

  Theory Card (statement_en):
  Let $D\neq0$ be the diffusion coefficient, $\beta>0$ the inverse thermal
  energy $V$ a differentiable potential, and $p>0$ a differentiable
  probability density. The Smoluchowski current is
  $J(x)=-D[p'(x)+\beta p(x)V'(x)]$. For every $x$, $J(x)=0$ if and only if
  $p'(x)+\beta p(x)V'(x)=0$, which is the local detailed-balance condition at
  $x$. The result is a local one-dimensional identity under differentiability
  and nonzero-$D$ assumptions; it does not by itself give a global stationary
  distribution or a reaction rate.

  Module layout / 模块布局:
  * `Definitions` — the diffusive current `diffusiveCurrent`, the drift current
    `driftCurrent`, their sum `current`, the local detailed-balance proposition
    `localDetailedBalance`, the Boltzmann-form density `boltzmannDensity`, and
    the unit/reference conventions built on the shared kernel structure
    `ChemLean.Kernel.QuantityConvention`.
  * `Proofs.Basic` — `current_eq_smoluchowski` (the physical flux sum equals
    the card's closed form), the pointwise equivalence
    `zero_current_iff_of_differentiableAt`, the logarithmic chain rule
    `log_deriv`, the log-density equivalence
    `localDetailedBalance_iff_logBalance`, its current-level form
    `zero_current_iff_logBalance`, the log-gradient identity
    `current_eq_negative_D_mul_density_mul_log_gradient`, and the
    Boltzmann-form local lemmas.
  * `Proofs.Examples` — concrete witnesses: a zero-current configuration, a
    nonzero-current configuration (and its violation of detailed balance), and
    a non-constant Boltzmann-form configuration with zero current.
  * `Proofs` — proof hub re-exporting `Proofs.Basic` and `Proofs.Examples`.
  * `Statements` — the card-level results:
    `zero_current_iff_local_detailed_balance` (primary),
    `zero_current_iff_log_balance`, and `boltzmann_current_zero`.

  Scope notes / 范围说明:
  * The formalization is the card's one-dimensional, pointwise local identity.
    The probability density is represented by a positive real function; its
    normalization $\int p=1$ is not used and is not formalized.  No boundary
    condition, global stationary distribution, existence/uniqueness of a
    stationary state, or reaction rate is asserted.
  * The card's hypotheses are explicit theorem arguments: $D\neq0$ (A1),
    $\beta>0$ (A2), $p>0$ (A3), differentiability of $V$ (A4) and of $p$ (A5).
    No structure or typeclass hides them.  The algebraic equivalence itself
    uses only $D\neq0$; the differentiability and positivity hypotheses are
    used by the log-density restatements and the Boltzmann witness.
  * `report.json` records `premise_gaps = []`: no additional mathematical or
    physical premise is needed for the local identity.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  Kernel module imported: `ChemLean.Kernel.Units` (which transitively provides
  `ChemLean.Kernel.Dimensions`).  The umbrella `import Mathlib` is deliberately
  avoided.  The artifact contains no placeholder proof and no custom
  foundational declaration.
-/
import Statements
