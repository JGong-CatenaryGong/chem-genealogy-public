/-
  Theory TH-000007 — Kramers Rate Theory (Kramers 速率理论)
  Definitions module.

  Theory Card (statement_zh): 取 Kramers 模型：质量 m、阻尼率 γ、势阱频率 ω₀、
  势垒频率 ω_b、势垒高度 E_b、β 均为正。高摩擦渐近速率为
  k_H=(ω₀ω_b/(2πγ))exp(−βE_b)，过渡态平台为 k_TST=(ω₀/(2π))exp(−βE_b)。
  若 0<ω_b<γ，则严格有 k_H<k_TST。该比较以高摩擦渐近区为前提，不声称给出
  低摩擦区的完整 turnover 公式。

  Theory Card (statement_en): For the Kramers model with positive mass m,
  damping rate γ, well frequency ω₀, barrier frequency ω_b, barrier height
  E_b, and β>0, the high-friction asymptotic rate is
  k_H = (ω₀ω_b/(2πγ)) exp(−βE_b), while the transition-state plateau is
  k_TST = (ω₀/(2π)) exp(−βE_b). If 0<ω_b<γ, then k_H < k_TST strictly.

  Model fixed in this module (exactly the model named by the card):
  * `KramersModel` — the six positive parameters m, γ, ω₀, ω_b, E_b, β,
    carried as explicit structure fields with positivity proofs, so no
    assumption is hidden in a typeclass or a fixed instance;
  * `highFrictionRate M = (ω₀ ω_b / (2πγ)) · exp(−βE_b)` — the
    high-friction asymptotic rate k_H, given as a definition exactly as
    the card states it;
  * `tstPlateau M = (ω₀ / (2π)) · exp(−βE_b)` — the transition-state
    plateau k_TST, again verbatim from the card;
  * `transmission M = ω_b / γ` — the Kramers transmission coefficient κ
    of the high-friction (spatial-diffusion) regime, the factor by which
    damping lowers the plateau.

  Units and conventions: γ, ω₀ and ω_b are frequencies in s⁻¹, so the
  ratios ω_b/γ and ω₀/(2πγ) are dimensionless; E_b is an energy and β a
  positive inverse-energy, so the exponent β·E_b is dimensionless. The
  rates k_H and k_TST therefore carry the units of a first-order rate
  constant (s⁻¹). The card does not assign explicit units, so the
  artifact works with bare real numbers and performs no unit conversion;
  this convention is recorded in `report.json` (`premise_gaps`,
  `units_conventions`). The mass m is declared as a positive parameter of
  the model exactly as the card lists it; at this asymptotic level of
  description neither rate formula involves m, which the artifact makes
  explicit rather than hides.

  These definitions introduce no physical bridge premise: the two rate
  formulas are imported verbatim from the card as definitions, and the
  comparison theorem in `Statements` uses only their algebra plus the
  positivity of the parameters.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  Only minimal Mathlib modules are imported (`Mathlib.Basic.Real.Basic`,
  `Mathlib.Analysis.SpecialFunctions.Exp`,
  `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic` for `Real.pi`);
  the umbrella `Mathlib` module is deliberately avoided. No
  `ChemLean.Kernel` module is imported because kernel-1.0.0 exposes no
  Kramers / barrier-crossing / transmission-coefficient interface (its
  `ArrheniusInterface` would force the unstated bridge β = 1/(k_B·T));
  all local definitions are listed in
  `manifest.json.provisional_definitions`.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Kramers

/-- Kramers 模型参数（中文）：质量 `m`、阻尼率 `gamma`（γ）、势阱频率
`omega0`（ω₀）、势垒频率 `omegab`（ω_b）、势垒高度 `Eb`（E_b）与逆热能
`beta`（β）均为正。全部正性以显式字段承载，不隐藏于 typeclass。

Kramers model parameters: the mass `m`, damping rate `gamma`, well
frequency `omega0`, barrier frequency `omegab`, barrier height `Eb`, and
inverse thermal energy `beta` are all positive. All positivity hypotheses
are carried as explicit structure fields, not hidden typeclass
assumptions. -/
structure KramersModel where
  /-- 质量 `m`（正）。Mass `m` (positive). -/
  m : ℝ
  /-- 阻尼率 `gamma`（γ > 0，单位 s⁻¹）。Damping rate `gamma` (γ > 0, s⁻¹). -/
  gamma : ℝ
  /-- 势阱频率 `omega0`（ω₀ > 0，单位 s⁻¹）。Well frequency `omega0` (ω₀ > 0, s⁻¹). -/
  omega0 : ℝ
  /-- 势垒频率 `omegab`（ω_b > 0，单位 s⁻¹）。Barrier frequency `omegab` (ω_b > 0, s⁻¹). -/
  omegab : ℝ
  /-- 势垒高度 `Eb`（E_b > 0）。Barrier height `Eb` (E_b > 0). -/
  Eb : ℝ
  /-- 逆热能参数 `beta`（β > 0）。Inverse thermal parameter `beta` (β > 0). -/
  beta : ℝ
  /-- `m > 0`。`m > 0`. -/
  m_pos : 0 < m
  /-- `γ > 0`。`γ > 0`. -/
  gamma_pos : 0 < gamma
  /-- `ω₀ > 0`。`ω₀ > 0`. -/
  omega0_pos : 0 < omega0
  /-- `ω_b > 0`。`ω_b > 0`. -/
  omegab_pos : 0 < omegab
  /-- `E_b > 0`。`E_b > 0`. -/
  Eb_pos : 0 < Eb
  /-- `β > 0`。`β > 0`. -/
  beta_pos : 0 < beta

/-- 高摩擦渐近速率（中文）：`k_H = (ω₀ ω_b / (2πγ)) · exp(−βE_b)`，按卡片
原式作为定义引入；阻尼 γ 以因子 `ω_b/γ` 压低过渡态平台。

High-friction asymptotic rate: `k_H = (ω₀ ω_b / (2πγ)) · exp(−βE_b)`,
imported verbatim as a definition from the card; the damping γ lowers the
transition-state plateau by the factor `ω_b/γ`. -/
noncomputable def highFrictionRate (M : KramersModel) : ℝ :=
  (M.omega0 * M.omegab / (2 * Real.pi * M.gamma)) * Real.exp (-(M.beta * M.Eb))

/-- 过渡态平台速率（中文）：`k_TST = (ω₀ / (2π)) · exp(−βE_b)`，按卡片
原式作为定义引入；即无摩擦过渡态理论的速率平台。

Transition-state plateau rate: `k_TST = (ω₀ / (2π)) · exp(−βE_b)`,
imported verbatim as a definition from the card; this is the rate plateau
of the frictionless transition-state theory. -/
noncomputable def tstPlateau (M : KramersModel) : ℝ :=
  (M.omega0 / (2 * Real.pi)) * Real.exp (-(M.beta * M.Eb))

/-- 透射系数（中文）：`κ = ω_b / γ`，即高摩擦（空间扩散）区 Kramers 修正
因子，k_H 相对 k_TST 的压低比。

Transmission coefficient: `κ = ω_b / γ`, the Kramers correction factor of
the high-friction (spatial-diffusion) regime, i.e. the factor by which
k_H is lowered relative to k_TST. -/
noncomputable def transmission (M : KramersModel) : ℝ :=
  M.omegab / M.gamma

end Kramers
