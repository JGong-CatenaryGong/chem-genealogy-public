/-
  Theory TH-000046 — Avrami Equation (Avrami 相变动力学方程)
  Definitions module.

  Reported statement (Theory Card, statement_en):
  $X(t) = 1 - \exp(-k t^n)$, where $X(t)$ is the transformed fraction,
  $k$ is a rate constant, and $n$ is the Avrami exponent.

  Chinese statement (statement_zh): 在给定成核与生长机制的假设下，转变分数随
  时间满足 $X(t) = 1 - \exp(-k t^n)$。

  Scope notes: the Theory Card declares no formal premises
  (scope.premises = []), so no mechanism-level bridging assumption is
  invented here. The reported Avrami law is formalized as the constitutive
  model itself, parameterized by $k, n \in \mathbb{R}$ with no sign
  restrictions added beyond the card text.

  Toolchain: leanprover/lean4:v4.17.0, mathlib v4.17.0.
-/
import Mathlib

namespace Avrami

/-- The Avrami model curve for the transformed fraction,
$X(t) = 1 - \exp(-k t^n)$, with rate constant `k` and Avrami exponent `n`
(both treated as real parameters). -/
noncomputable def transformedFraction (k n t : ℝ) : ℝ :=
  1 - Real.exp (-(k * t ^ n))

/-- The predicate expressing that a transformed-fraction curve `X` follows
the Avrami law with parameters `k`, `n`, i.e.
$X(t) = 1 - \exp(-k t^n)$ holds for every time $t$. -/
def FollowsAvrami (X : ℝ → ℝ) (k n : ℝ) : Prop :=
  ∀ t : ℝ, X t = 1 - Real.exp (-(k * t ^ n))

end Avrami
