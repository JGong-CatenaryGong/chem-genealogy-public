/-
  Theory TH-000009 — Marcus Theory (Marcus 反应理论)
  Definitions module.

  Theory Card (statement_zh): 对具有重组能 λ>0、反应自由能 ΔG° 的两条抛物线
  自由能面，Marcus 活化自由能为
  `ΔG‡(ΔG°) = (λ+ΔG°)²/(4λ)`。因此 `ΔG‡=0` 当且仅当 `ΔG°=−λ`。该结论是
  二抛物线模型的代数活化关系，并不单独断言所有电子转移反应具有同一重组能，
  也不保证反转区在额外条件之外一定可观测。

  Theory Card (statement_en): For parabolic reactant and product free-energy
  surfaces with reorganization energy λ>0 and reaction free energy ΔG°, the
  Marcus activation free energy is `ΔG‡(ΔG°) = (λ+ΔG°)²/(4λ)`. Therefore
  `ΔG‡=0` if and only if `ΔG°=-λ`. This is the algebraic activation relation
  for the two-parabola model.

  Model fixed in this module (the card names two parabolic surfaces but does
  not spell out their curvatures or minima):
  * `reactantSurface lam x = lam * x^2` — reactant parabola with its minimum
    at the dimensionless reaction coordinate `x = 0` and curvature `2 lam`;
  * `productSurface lam dG x = lam * (x - 1)^2 + dG` — product parabola with
    the same curvature, its minimum at `x = 1`, and vertical offset `dG`
    equal to the reaction free energy;
  * `crossingPoint lam dG = (lam + dG) / (2 lam)` — the unique intersection
    `x‡` of the two parabolas;
  * `activationGap lam dG` — the reactant-surface height at `x‡` measured
    from the reactant minimum `x = 0`;
  * `activationFreeEnergy lam dG` — the same barrier written as
    `lam * (x‡)^2`, i.e. the Marcus activation free energy `ΔG‡`;
  * `barrier lam dG = (lam + dG)^2 / (4 lam)` — the closed Marcus form.

  Units and conventions: all free energies (`lam`, `dG`, and every returned
  barrier) are molar free energies in J·mol⁻¹; the reaction coordinate `x`
  is dimensionless. `lam` is strictly positive in every main result and is
  supplied as an explicit hypothesis `0 < lam`; it is not a hidden
  typeclass assumption. The sign convention is ΔG° = G°(product) −
  G°(reactant). Following the card's description, the reaction free energy
  ΔG° itself is the driving-force variable: the barrierless point is
  ΔG° = −λ (a driving force equal to minus the reorganization energy), and
  the inverted region is ΔG° < −λ (an even more negative, i.e. stronger,
  driving force). Lean works with real numbers and performs no unit
  conversion.
  These definitions introduce no physical premise beyond fixing the
  symmetric one-dimensional two-parabola model named by the card; the
  additional model assumptions are recorded in `report.json`
  (`premise_gaps`).

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  Only `Mathlib.Basic.Real.Basic` is imported here; tactics are imported by
  the proof modules. The umbrella `Mathlib` module is deliberately avoided.
-/
import Mathlib.Basic.Real.Basic

namespace Marcus

/-- 反应物自由能面（抛物线）：`G_R(x) = λ x²`，最小值在无量纲反应坐标 `x = 0`，
曲率为 `2λ`。`lam` 是重组能 λ（J·mol⁻¹），`x` 是无量纲反应坐标。

Reactant free-energy surface (parabola): `G_R(x) = λ x²`, with its minimum
at the dimensionless reaction coordinate `x = 0` and curvature `2λ`. `lam`
is the reorganization energy λ (J·mol⁻¹) and `x` is dimensionless. -/
noncomputable def reactantSurface (lam x : ℝ) : ℝ := lam * x ^ 2

/-- 产物自由能面（抛物线）：`G_P(x) = λ (x−1)² + ΔG°`，与反应物面同曲率，
最小值在 `x = 1`，竖直偏移为反应自由能 ΔG°（J·mol⁻¹）。`dG` 采用
ΔG° = G°(产物) − G°(反应物) 的符号约定。

Product free-energy surface (parabola): `G_P(x) = λ (x−1)² + ΔG°`, with the
same curvature as the reactant surface, its minimum at `x = 1`, and vertical
offset equal to the reaction free energy ΔG° (J·mol⁻¹). `dG` uses the sign
convention ΔG° = G°(product) − G°(reactant). -/
noncomputable def productSurface (lam dG x : ℝ) : ℝ := lam * (x - 1) ^ 2 + dG

/-- 两条抛物线的唯一交点（过渡态反应坐标）：
`x‡ = (λ + ΔG°) / (2λ)`。要求 `λ ≠ 0`；主结果中使用 `0 < λ`。

The unique intersection (transition-state reaction coordinate) of the two
parabolas: `x‡ = (λ + ΔG°) / (2λ)`. Requires `λ ≠ 0`; the main results use
the stronger hypothesis `0 < λ`. -/
noncomputable def crossingPoint (lam dG : ℝ) : ℝ := (lam + dG) / (2 * lam)

/-- 从反应物最小值 `x = 0` 量起的交点处反应物面高度：
`activationGap = G_R(x‡) − G_R(0)`。这是二抛物线模型给出的活化自由能。

The reactant-surface height at the crossing measured from the reactant
minimum `x = 0`: `activationGap = G_R(x‡) − G_R(0)`. This is the activation
free energy supplied by the two-parabola model. -/
noncomputable def activationGap (lam dG : ℝ) : ℝ :=
  reactantSurface lam (crossingPoint lam dG) - reactantSurface lam 0

/-- Marcus 活化自由能 `ΔG‡`，按交点高度写为 `λ (x‡)²`（J·mol⁻¹）。它与闭式
`(λ+ΔG°)²/(4λ)` 的相等性是定理 `activationFreeEnergy_eq_formula`。

The Marcus activation free energy `ΔG‡`, written as the crossing height
`λ (x‡)²` (J·mol⁻¹). Its equality with the closed form `(λ+ΔG°)²/(4λ)` is
the theorem `activationFreeEnergy_eq_formula`. -/
noncomputable def activationFreeEnergy (lam dG : ℝ) : ℝ :=
  lam * crossingPoint lam dG ^ 2

/-- Marcus 活化自由能的闭式：`ΔG‡ = (λ + ΔG°)² / (4λ)`（J·mol⁻¹）。
定义域为 `λ ≠ 0`；每个主结果都显式假设 `0 < λ`。

Closed Marcus form of the activation free energy:
`ΔG‡ = (λ + ΔG°)² / (4λ)` (J·mol⁻¹). The expression is defined for
`λ ≠ 0`; every main result explicitly assumes `0 < λ`. -/
noncomputable def barrier (lam dG : ℝ) : ℝ := (lam + dG) ^ 2 / (4 * lam)

end Marcus
