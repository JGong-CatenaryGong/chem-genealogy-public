/-
  Theory TH-000024 — Bell–Evans–Polanyi Relation (Bell–Evans–Polanyi 关系)
  Definitions module.

  Theory Card (statement_zh): 对 λ>0 和对称反应能区间 [−w,w] 中的 x，设活化能
  E_a(x)=(λ−x)²/(4λ)，BEP 直线为 L(x)=λ/4−x/2。对 w≥0、tol>0，偏差
  |E_a(x)−L(x)| 在整个区间上不超过 tol，当且仅当 w≤2 sqrt(λ·tol)。该结论针对
  代数抛物线模型和所声明区间，不声称所有反应具有统一 BEP 斜率，也不包含取代基效应。

  Theory Card (statement_en): For λ>0 and x in a symmetric reaction-energy interval
  [-w,w], let the activation energy be E_a(x)=(λ-x)²/(4λ) and the BEP line be
  L(x)=λ/4-x/2. For w≥0 and tol>0, the deviation |E_a(x)-L(x)| is at most tol on the
  whole interval if and only if w≤2 sqrt(λ tol). The result concerns the algebraic
  parabolic model and the declared interval; it does not assert a universal BEP slope
  for all reactions or account for substituent-specific effects.

  Model fixed in this module (the card supplies the two displayed formulas and the
  interval but does not name the underlying coordinate):
  * `activationEnergy lam x = (lam - x)^2 / (4 * lam)` — the parabolic (Marcus-like)
    activation energy `E_a(x)`, with `lam` the reorganization-energy parameter and `x`
    the reaction-energy (driving-force) coordinate;
  * `bepLine lam x = lam / 4 - x / 2` — the Bell–Evans–Polanyi line `L(x)`, the tangent
    at thermoneutrality (`x = 0`);
  * `bepDefect lam x = activationEnergy lam x - bepLine lam x` — the signed deviation
    `E_a(x) - L(x)`;
  * `bepDeviation lam x = |bepDefect lam x|` — the absolute deviation
    `|E_a(x) - L(x)|` compared with the tolerance in the card;
  * `bepRadius lam tol = 2 * Real.sqrt (lam * tol)` — the tolerance radius
    `2 sqrt(λ·tol)` appearing on the right-hand side of the card's criterion.

  Units and conventions: the card's formulas are homogeneous of degree one in energy,
  so `lam`, `x`, `w`, `tol` and all returned deviations are energies measured in one
  common unit (e.g. J·mol⁻¹ or eV); Lean works with real numbers and performs no unit
  conversion. The interval is the closed symmetric window `Set.Icc (-w) w`. The
  positivity conditions `0 < lam`, `w ≥ 0` and `0 < tol` are explicit hypotheses of the
  main results; they are not hidden in a structure or typeclass. The card explicitly
  disclaims a universal BEP slope and substituent-specific effects; those scope
  boundaries are recorded in `report.json` and are not additional hypotheses of the
  algebraic statements.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  Only the real square-root module and the interval-set instances are imported here;
  the umbrella `Mathlib` module is deliberately avoided. kernel-1.0.0 exposes no BEP
  activation-energy or tolerance-radius interface, so these definitions are local
  provisional definitions listed in `manifest.json.provisional_definitions`.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Interval.Set.Instances

namespace BEP

/-- 活化能（中文）：类 Marcus 抛物线模型的 `E_a(x) = (λ − x)² / (4λ)`。
`lam` 是重组能参数 λ，`x` 是反应能（驱动力）坐标，两者均为能量。

Activation energy: the parabolic (Marcus-like) `E_a(x) = (λ - x)^2 / (4λ)`.
`lam` is the reorganization-energy parameter λ and `x` is the reaction-energy
(driving-force) coordinate; both are energies. -/
noncomputable def activationEnergy (lam x : ℝ) : ℝ := (lam - x) ^ 2 / (4 * lam)

/-- BEP 直线（中文）：`L(x) = λ/4 − x/2`，即在热中性点 `x = 0` 处的切线。

The Bell–Evans–Polanyi line `L(x) = λ/4 - x/2`, the tangent at thermoneutrality
`x = 0`. -/
noncomputable def bepLine (lam x : ℝ) : ℝ := lam / 4 - x / 2

/-- 有符号偏差（中文）：`E_a(x) − L(x)`。

Signed deviation of the activation energy from the BEP line: `E_a(x) - L(x)`. -/
noncomputable def bepDefect (lam x : ℝ) : ℝ := activationEnergy lam x - bepLine lam x

/-- 绝对偏差（中文）：`|E_a(x) − L(x)|`，即卡片中与容差 `tol` 比较的偏差。

Absolute deviation `|E_a(x) - L(x)|`, the quantity compared with the tolerance `tol`
in the card. -/
noncomputable def bepDeviation (lam x : ℝ) : ℝ := |bepDefect lam x|

/-- 容差半径（中文）：`r(λ, tol) = 2 sqrt(λ·tol)`，即卡片判据右端的半宽阈值。

Tolerance radius `r(λ, tol) = 2 sqrt(λ·tol)`, the half-width threshold on the
right-hand side of the card's criterion. -/
noncomputable def bepRadius (lam tol : ℝ) : ℝ := 2 * Real.sqrt (lam * tol)

/-- 窗口一致谓词（中文）：绝对偏差在对称闭区间 `[-w, w]` 上处处不超过 `tol`。
该谓词只包装卡片左端的逐点条件，不包含 `0 < lam` 或 `0 < tol`；这些前提在每个
主结果中显式给出。

Window conformance predicate: the absolute deviation is at most `tol` at every point
of the closed symmetric interval `[-w, w]`. The predicate only packages the card's
pointwise condition; it does not contain `0 < lam` or `0 < tol`, which are explicit
hypotheses of each main result. -/
def WindowConforms (lam tol w : ℝ) : Prop :=
  ∀ x ∈ Set.Icc (-w) w, bepDeviation lam x ≤ tol

end BEP
