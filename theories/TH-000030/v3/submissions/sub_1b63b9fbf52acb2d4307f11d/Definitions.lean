/-
  Theory TH-000030 — Hammond Postulate (Hammond, Hammond 假说)
  Definitions module: the declared parabolic Hammond coordinate law.

  Theory Card (statement_en): For the parabolic Hammond model with λ>0 and
  reaction coordinate parameter x, define q‡(x)=(λ-x)/(2λ).  Then for
  x₁<x₂ one has q‡(x₂)<q‡(x₁), so a larger driving force places the
  transition state closer to the reactant side.

  理论卡（statement_zh）：对 λ>0 的抛物线 Hammond 模型，定义过渡态坐标
  q‡(x)=(λ−x)/(2λ)。若 x₁<x₂，则 q‡(x₂)<q‡(x₁)，即较大驱动力使过渡态
  更靠近反应物一侧。

  Scope: this file only declares the coordinate law exactly as the card
  states it.  It does NOT reconstruct the coordinate from the underlying
  two-parabola crossing and does NOT claim any physical transition-state
  calculation; those boundaries are recorded in report.json.

  Kernel reuse: the current kernel-1.0.0 has no transition-state-coordinate
  or parabolic-model interface, so `qDagger` is a local provisional
  definition (`manifest.provisional_definitions`), and
  `manifest.kernel_imports` is `[]`.

  Imports are minimal: only the real-number basics and the arithmetic
  tactics actually used by the proofs.  The umbrella `Mathlib` module is
  not imported.

  Notation: the card's Greek `λ` is spelled `lam` (Lean reserves `λ` for
  lambda); the card's `q‡` is spelled `qDagger`.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Hammond Postulate (TH-000030) — definitions

The parabolic Hammond model declares a transition-state coordinate
`q‡(x) = (λ - x) / (2λ)` with curvature/reorganization parameter `λ > 0`
and driving force `x`.  This file defines that coordinate law. -/

namespace Hammond

/-- Transition-state coordinate of the parabolic Hammond model:
`q‡(x) = (λ - x) / (2λ)`, where `lam : ℝ` stands for the card's `λ`
(curvature/reorganization parameter; kept positive by every theorem that
uses it) and `x : ℝ` is the driving force. -/
noncomputable def qDagger (lam x : ℝ) : ℝ := (lam - x) / (2 * lam)

/-- The card-level monotonicity statement as a proposition, for interface
use and relation analysis: for every positive curvature `lam`, `q‡` is
strictly decreasing in the driving force `x`. -/
def hammondMonotoneStmt : Prop :=
  ∀ lam x₁ x₂ : ℝ, 0 < lam → x₁ < x₂ → qDagger lam x₂ < qDagger lam x₁

end Hammond
