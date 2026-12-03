/-
  Theory TH-000012 — Smoluchowski Diffusion (Smoluchowski 扩散理论)
  Statements module: the reported results of the Theory Card, in the card's
  own notation / 陈述模块：以卡片自身的记号报告 Theory Card 的结果.

  Theory Card (statement_zh / 中文卡片陈述):
  设扩散系数 $D\neq 0$、$\beta>0$ 为逆温度，$V$ 为可微外势，$p>0$ 为可微概率密度。
  Smoluchowski 电流为 $J(x)=-D[p'(x)+\beta p(x)V'(x)]$。对每个 $x$，
  $J(x)=0$ 当且仅当 $p'(x)+\beta p(x)V'(x)=0$，即 $x$ 处的局部细致平衡条件。
  该结论是在可微性和 $D\neq0$ 假设下的一维局部恒等式，并不单独给出全局稳态分布
  或反应速率。

  Theory Card (statement_en):
  Let $D\neq0$ be the diffusion coefficient, $\beta>0$ the inverse thermal
  energy, $V$ a differentiable potential, and $p>0$ a differentiable
  probability density. The Smoluchowski current is
  $J(x)=-D[p'(x)+\beta p(x)V'(x)]$. For every $x$, $J(x)=0$ if and only if
  $p'(x)+\beta p(x)V'(x)=0$, which is the local detailed-balance condition at
  $x$. The result is a local one-dimensional identity under differentiability
  and nonzero-$D$ assumptions; it does not by itself give a global stationary
  distribution or a reaction rate.

  Mapping to Lean / 与 Lean 的对应:
  * "the Smoluchowski current is $J(x)=-D[p'(x)+\beta p(x)V'(x)]$" →
    `current`, with `current_eq_smoluchowski` proving that the physical sum of
    the diffusive and drift currents equals this closed form;
  * "for every $x$, $J(x)=0$ if and only if $p'(x)+\beta p(x)V'(x)=0$" →
    `zero_current_iff_local_detailed_balance` (primary result);
  * "which is the local detailed-balance condition at $x$" →
    `localDetailedBalance` (the proposition $p'(x)+\beta p(x)V'(x)=0$), with
    the log-density restatements `zero_current_iff_log_balance` and
    `current_eq_negative_D_mul_density_mul_log_gradient`;
  * the Gibbs/Boltzmann-form local witness → `boltzmann_current_zero`.

  Nothing beyond the declared one-dimensional local identity is asserted:
  normalization, boundary conditions, global stationarity and reaction rates
  are outside the formalized claim; see `report.json` (`limitations`).

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

namespace Smoluchowski

/-! ### Primary card statement / 主要卡片陈述 -/

/-- **Card statement.**  Let $D\neq0$, $\beta>0$, let $V$ be differentiable,
and let $p>0$ be differentiable.  The Smoluchowski current at `x` vanishes if
and only if the local detailed-balance condition
$p'(x)+\beta p(x)V'(x)=0$ holds at `x`:
$$J(x)=0 \iff p'(x)+\beta p(x)V'(x)=0.$$

This is the card's local one-dimensional identity.  It is derived from the
closed form of the current and $D\neq0$; the differentiability and positivity
hypotheses are those stated in the card.  No global stationary distribution or
reaction rate is claimed. -/
theorem zero_current_iff_local_detailed_balance
    {D β : ℝ} {V p : ℝ → ℝ} {x : ℝ}
    (hD : D ≠ 0) (hβ : 0 < β) (hp_pos : ∀ y, 0 < p y)
    (hV : Differentiable ℝ V) (hp : Differentiable ℝ p) :
    current D β p V x = 0 ↔ localDetailedBalance β p V x :=
  zero_current_iff_of_differentiableAt (D := D) (β := β) (V := V) (p := p)
    (x := x) hD hβ hp_pos (hV x) (hp x)

/-! ### Log-density restatement / 对数密度重述 -/

/-- **Card statement in log-density form.**  Under the same hypotheses, the
vanishing of the current at `x` is equivalent to
$$\frac{d}{dx}\left[\log p(x)+\beta V(x)\right]=0.$$
This is the same local detailed-balance condition written as a zero
log-density slope; it is stated pointwise and therefore only needs
differentiability at `x`. -/
theorem zero_current_iff_log_balance
    {D β : ℝ} {V p : ℝ → ℝ} {x : ℝ}
    (hD : D ≠ 0) (hβ : 0 < β) (hp_pos : ∀ y, 0 < p y)
    (hV : DifferentiableAt ℝ V x) (hp : DifferentiableAt ℝ p x) :
    current D β p V x = 0 ↔
      deriv (fun y => Real.log (p y) + β * V y) x = 0 :=
  zero_current_iff_logBalance (D := D) (β := β) (V := V) (p := p)
    (x := x) hD hβ hp_pos hV hp

/-! ### Boltzmann-form local witness / Boltzmann 形式局部见证 -/

/-- **Zero current for the Boltzmann-form density.**  If $V$ is differentiable
everywhere and $D\neq0$, $\beta>0$, then the Gibbs/Boltzmann-form density
$p(x)=\exp(-\beta V(x))$ has vanishing Smoluchowski current at every `x`.

This is a local consistency witness for the card's equivalence.  It does not
assert that $p$ is normalizable or that it is a global stationary
distribution. -/
theorem boltzmann_current_zero
    {D β : ℝ} {V : ℝ → ℝ}
    (hD : D ≠ 0) (hβ : 0 < β) (hV : Differentiable ℝ V) (x : ℝ) :
    current D β (boltzmannDensity β V) V x = 0 := by
  refine (zero_current_iff_local_detailed_balance (D := D) (β := β) (V := V)
    (p := boltzmannDensity β V) (x := x) hD hβ ?_ hV ?_).2 ?_
  · exact fun y => boltzmannDensity_pos β V y
  · exact fun y => boltzmannDensity_differentiableAt (β := β) (V := V) (hV y)
  · exact boltzmann_localDetailedBalance β V x hβ (hV x)

end Smoluchowski
