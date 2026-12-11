/-
ChemLean theory TH-000189 — Schulz–Zimm chain-length distribution and dispersity.

This file states the *specifications* (Prop-valued statements) that the card
asserts, kept separate from their proofs in `Proofs.lean`.  Each specification is
a closed `Prop`; the corresponding theorem in `Proofs.lean` has the same content
written out directly.

所有规格用 `...Statement` 命名，均为闭合的 `Prop`；`Proofs.lean` 中的主定理
以完全相同的内容直接陈述并证明。
-/
import Definitions

namespace ChemLean.SZD

open MeasureTheory Filter

/-- 规格：数量分数密度在 `(0, ∞)` 上归一化，`∫_0^∞ f_k = 1`。
    Specification: the number-fraction density is normalized on `(0, ∞)`. -/
def NormalizationStatement : Prop :=
  ∀ k : ℝ, 0 < k → ∫ x in Set.Ioi 0, numberDensity k x = 1

/-- 规格：矩公式 `E[X^r] = Γ(k+r) / (k^r Γ(k))`，对 `r > -k`。
    Specification: the moment formula `E[X^r] = Γ(k+r) / (k^r Γ(k))` for `r > -k`. -/
def MomentFormulaStatement : Prop :=
  ∀ k r : ℝ, 0 < k → -k < r → moment k r = Real.Gamma (k + r) / (k ^ r * Real.Gamma k)

/-- 规格：`E[X] = 1`。
    Specification: the number-average is one, `E[X] = 1`. -/
def MeanOneStatement : Prop :=
  ∀ k : ℝ, 0 < k → moment k 1 = 1

/-- 规格：`E[X²] = (k+1)/k`。
    Specification: the second moment is `E[X²] = (k+1)/k`. -/
def SecondMomentStatement : Prop :=
  ∀ k : ℝ, 0 < k → moment k 2 = (k + 1) / k

/-- 规格：`Var(X) = 1/k`。
    Specification: the variance is `Var(X) = 1/k`. -/
def VarianceStatement : Prop :=
  ∀ k : ℝ, 0 < k → variance k = 1 / k

/-- 规格：分散度 `D = M_w/M_n = 1 + 1/k`。
    Specification: the dispersity is `D = M_w/M_n = 1 + 1/k`. -/
def DispersityStatement : Prop :=
  ∀ Mn k : ℝ, 0 < Mn → 0 < k → dispersity Mn k = 1 + 1 / k

/-- 规格：`k → ∞` 时 `D → 1`（趋近单分散）。
    Specification: `D → 1` as `k → ∞` (approach to monodispersity). -/
def DispersityLimitStatement : Prop :=
  ∀ Mn : ℝ, 0 < Mn → Tendsto (fun k : ℝ => dispersity Mn k) atTop (nhds 1)

/-- 规格：质量分数密度 `w_k(x) = x f_k(x)` 归一化。
    Specification: the mass-fraction density `w_k(x) = x f_k(x)` is normalized. -/
def MassNormalizationStatement : Prop :=
  ∀ k : ℝ, 0 < k → ∫ x in Set.Ioi 0, massDensity k x = 1

/-- 规格：质量分数密度与数量分数密度相差因子 `x`，在 `x > 1` 处严格更大。
    Specification: the mass-fraction density differs from the number-fraction
    density by the factor `x`, and is strictly larger for `x > 1`. -/
def FactorXStatement : Prop :=
  ∀ k x : ℝ, 0 < k → 1 < x → numberDensity k x < massDensity k x

/-- 卡片全部结论的合取。
    Conjunction of all the claims made by the theory card. -/
def MainStatement : Prop :=
  NormalizationStatement ∧ MomentFormulaStatement ∧ MeanOneStatement ∧
    SecondMomentStatement ∧ VarianceStatement ∧ DispersityStatement ∧
      DispersityLimitStatement ∧ MassNormalizationStatement ∧ FactorXStatement

end ChemLean.SZD
