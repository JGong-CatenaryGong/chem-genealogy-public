/-
  INTERFACE COPY (left endpoint) — THEORY TH-000007, Kramers Rate Theory,
  version 3.

  Source of this copy:
  * accepted formalization submission: sub_86cf7004538de7bba057951e
  * repository path: theories/TH-000007/v3/submissions/sub_86cf7004538de7bba057951e
  * repo commit: b20dc890dd11cb7705b82ed11239d98109631cae
  * accepted module name: `Theory` (manifest.module = Theory)
  * accepted primary declaration: `Kramers.highFrictionRate_lt_tstPlateau`

  Why a copy: the right endpoint TH-000012 also declares its artifact module
  as `Theory`, so the two accepted modules cannot be imported simultaneously
  into one module tree without a module-name clash. Relation discipline
  (v2, §3) permits a source-annotated interface copy instead of an import.
  The declarations below are copied verbatim from the accepted artifact,
  with the same names, namespaces, signatures and proofs.

  Copied declarations (union of the accepted `Definitions`, `Proofs.Algebra`,
  `Proofs`, and `Statements` modules):
  * definitions: `KramersModel`, `highFrictionRate`, `tstPlateau`,
    `transmission`;
  * auxiliary theorems: `two_pi_pos`, `expFactor_pos`, `prefactor_pos`,
    `tstPlateau_pos`, `highFrictionRate_pos`, `transmission_pos`,
    `highFrictionRate_eq_tst_mul_transmission`, `transmission_lt_one_iff`,
    `highFrictionRate_lt_tstPlateau_of_lt`,
    `lt_of_highFrictionRate_lt_tstPlateau`, `rate_lt_tst_iff`;
  * main theorem: `highFrictionRate_lt_tstPlateau`;
  * concrete examples: `Examples.demo`, `Examples.demo_condition`,
    `Examples.demo_strict`, `Examples.demo_ratio`, `Examples.demo_rates_pos`,
    `Examples.boundary`, `Examples.boundary_eq`, `Examples.boundary_not_strict`,
    and the `Inhabited KramersModel` instance.

  No proof text is modified.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Order.Monotone.Basic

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

/-
  Theory TH-000007 — Kramers Rate Theory (Kramers 速率理论)
  Algebra module: the real algebra of the two rate formulas.

  Theory Card (statement_zh): 取 Kramers 模型：质量 m、阻尼率 γ、势阱频率
  ω₀、势垒频率 ω_b、势垒高度 E_b、β 均为正。高摩擦渐近速率为
  k_H=(ω₀ω_b/(2πγ))exp(−βE_b)，过渡态平台为 k_TST=(ω₀/(2π))exp(−βE_b)。
  若 0<ω_b<γ，则严格有 k_H<k_TST。

  Theory Card (statement_en): For the Kramers model with positive mass m,
  damping rate γ, well frequency ω₀, barrier frequency ω_b, barrier height
  E_b, and β>0, the high-friction asymptotic rate is
  k_H = (ω₀ω_b/(2πγ)) exp(−βE_b), while the transition-state plateau is
  k_TST = (ω₀/(2π)) exp(−βE_b). If 0<ω_b<γ, then k_H < k_TST strictly.

  Content:
  * positivity of the shared Boltzmann factor, the prefactors and both
    rates (`expFactor_pos`, `prefactor_pos`, `tstPlateau_pos`,
    `highFrictionRate_pos`, `transmission_pos`);
  * the damping split `k_H = k_TST · (ω_b/γ)`
    (`highFrictionRate_eq_tst_mul_transmission`);
  * the one-direction comparison `k_H < k_TST` under `ω_b < γ`
    (`highFrictionRate_lt_tstPlateau_of_lt`).

  All proofs use only the field algebra of ℝ, the strict monotonicity of
  multiplication by a positive factor, and the positivity of `Real.exp`;
  the positivity of the parameters enters through the explicit
  `KramersModel` structure fields. No new physical premise is introduced.
  The converse direction and the iff form are card-level corollaries
  proved in the `Proofs` module.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  Minimal Mathlib tactic/order modules only; the umbrella `Mathlib`
  module is deliberately avoided.
-/

namespace Kramers

/-- `2π` 为正（中文）：`0 < 2π`。

`2π` is positive: `0 < 2π`. -/
theorem two_pi_pos : (0:ℝ) < 2 * Real.pi := by positivity

/-- 共享 Boltzmann 因子为正（中文）：`0 < exp(−βE_b)`。

Positivity of the shared Boltzmann factor: `0 < exp(−βE_b)`. -/
theorem expFactor_pos (M : KramersModel) :
    0 < Real.exp (-(M.beta * M.Eb)) :=
  Real.exp_pos _

/-- 高摩擦前因子为正（中文）：`0 < ω₀ω_b/(2πγ)`，由 `ω₀, ω_b, γ > 0`
与 `2π > 0` 经实数正性得到。

Positivity of the high-friction prefactor: `0 < ω₀ω_b/(2πγ)`, from
`ω₀, ω_b, γ > 0` and `2π > 0` by real positivity. -/
theorem prefactor_pos (M : KramersModel) :
    0 < M.omega0 * M.omegab / (2 * Real.pi * M.gamma) :=
  div_pos (mul_pos M.omega0_pos M.omegab_pos)
    (mul_pos two_pi_pos M.gamma_pos)

/-- 过渡态平台为正（中文）：`0 < k_TST`；正前因子与正 Boltzmann 因子之积。

The transition-state plateau is positive: `0 < k_TST`; a product of a
positive prefactor and a positive Boltzmann factor. -/
theorem tstPlateau_pos (M : KramersModel) : 0 < tstPlateau M :=
  mul_pos (div_pos M.omega0_pos two_pi_pos) (expFactor_pos M)

/-- 高摩擦速率为正（中文）：`0 < k_H`；正前因子与正 Boltzmann 因子之积。

The high-friction rate is positive: `0 < k_H`; a product of a positive
prefactor and a positive Boltzmann factor. -/
theorem highFrictionRate_pos (M : KramersModel) : 0 < highFrictionRate M :=
  mul_pos (prefactor_pos M) (expFactor_pos M)

/-- 透射系数为正（中文）：`0 < ω_b/γ`，由 `0 < ω_b, 0 < γ` 得到。

The transmission coefficient is positive: `0 < ω_b/γ`, from
`0 < ω_b` and `0 < γ`. -/
theorem transmission_pos (M : KramersModel) : 0 < transmission M :=
  div_pos M.omegab_pos M.gamma_pos

/-- 阻尼分解（中文）：`k_H = k_TST · (ω_b/γ)`；压低完全由透射系数
`κ = ω_b/γ` 承载，Boltzmann 因子约去。

Damping split: `k_H = k_TST · (ω_b/γ)`; the suppression is carried
entirely by the transmission coefficient `κ = ω_b/γ`, the Boltzmann
factors cancel. -/
theorem highFrictionRate_eq_tst_mul_transmission (M : KramersModel) :
    highFrictionRate M = tstPlateau M * transmission M := by
  simp only [highFrictionRate, tstPlateau, transmission]
  ring

/-- 透射系数小于一的判据（中文）：`ω_b/γ < 1 ↔ ω_b < γ`。

Criterion for a transmission coefficient below one: `ω_b/γ < 1 ↔ ω_b < γ`. -/
theorem transmission_lt_one_iff (M : KramersModel) :
    transmission M < 1 ↔ M.omegab < M.gamma :=
  div_lt_one M.gamma_pos

/-- 高摩擦区的严格比较（正向，中文）：若 `ω_b < γ`，则
`k_H < k_TST`。这是卡片主不等式；由 `k_H = k_TST·(ω_b/γ)`、`k_TST > 0`
与 `ω_b/γ < 1` 经正因子严格单调性得到，非定义展开。

Strict high-friction comparison (forward direction): if `ω_b < γ`, then
`k_H < k_TST`. This is the card's main inequality; it follows from
`k_H = k_TST·(ω_b/γ)`, `k_TST > 0` and `ω_b/γ < 1` by the strict
monotonicity of multiplication by a positive factor — not a definitional
unfolding. -/
theorem highFrictionRate_lt_tstPlateau_of_lt (M : KramersModel)
    (h : M.omegab < M.gamma) :
    highFrictionRate M < tstPlateau M := by
  have hplateau : 0 < tstPlateau M := tstPlateau_pos M
  have hkappa : transmission M < 1 := (transmission_lt_one_iff M).2 h
  have hsplit : highFrictionRate M = tstPlateau M * transmission M :=
    highFrictionRate_eq_tst_mul_transmission M
  rw [hsplit]
  calc tstPlateau M * transmission M
      < tstPlateau M * 1 := mul_lt_mul_of_pos_left hkappa hplateau
    _ = tstPlateau M := by ring

end Kramers

/-
  Theory TH-000007 — Kramers Rate Theory (Kramers 速率理论)
  Proof aggregator and card-level corollaries.

  Theory Card (statement_zh): 取 Kramers 模型：质量 m、阻尼率 γ、势阱频率
  ω₀、势垒频率 ω_b、势垒高度 E_b、β 均为正。高摩擦渐近速率为
  k_H=(ω₀ω_b/(2πγ))exp(−βE_b)，过渡态平台为 k_TST=(ω₀/(2π))exp(−βE_b)。
  若 0<ω_b<γ，则严格有 k_H<k_TST。该比较以高摩擦渐近区为前提，不声称给出
  低摩擦区的完整 turnover 公式。

  Theory Card (statement_en): For the Kramers model with positive mass m,
  damping rate γ, well frequency ω₀, barrier frequency ω_b, barrier height
  E_b, and β>0, the high-friction asymptotic rate is
  k_H = (ω₀ω_b/(2πγ)) exp(−βE_b), while the transition-state plateau is
  k_TST = (ω₀/(2π)) exp(−βE_b). If 0<ω_b<γ, then k_H < k_TST strictly.

  `Proofs.Algebra` contains the real algebra of the two rate formulas
  (positivity, the damping split `k_H = k_TST·(ω_b/γ)` and the forward
  strict comparison). This module adds the converse direction — the
  inequality forces `ω_b < γ`, since the common Boltzmann factor and
  prefactor are strictly positive — and packages both directions as the
  biconditional `rate_lt_tst_iff`, the relation-analysis interface of the
  artifact.

  No new physical premise is introduced here; the converse direction
  still assumes the card's positive parameters through the
  `KramersModel` structure fields.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

namespace Kramers

/-- 反向比较（中文）：若 `k_H < k_TST`，则 `ω_b < γ`。正向性是本质的：
两个速率共享严格正的前因子与 Boltzmann 因子，约去后只剩
`ω_b/γ < 1`。

Converse comparison: if `k_H < k_TST`, then `ω_b < γ`. Positivity is
essential: both rates share strictly positive prefactor and Boltzmann
factor, and cancelling them leaves `ω_b/γ < 1`. -/
theorem lt_of_highFrictionRate_lt_tstPlateau (M : KramersModel)
    (h : highFrictionRate M < tstPlateau M) :
    M.omegab < M.gamma := by
  have hplateau : 0 < tstPlateau M := tstPlateau_pos M
  have hsplit : highFrictionRate M = tstPlateau M * transmission M :=
    highFrictionRate_eq_tst_mul_transmission M
  rw [hsplit] at h
  have h1 : tstPlateau M * transmission M < tstPlateau M * 1 := by
    rw [mul_one]
    exact h
  have hkappa : transmission M < 1 := lt_of_mul_lt_mul_left h1 (le_of_lt hplateau)
  exact (transmission_lt_one_iff M).1 hkappa

/-- 双向判据（中文）：`k_H < k_TST ↔ ω_b < γ`。给定卡片的全正参数，
高摩擦压低成立当且仅当阻尼率严格大于势垒频率。该 iff 是本工件面向
关系分析的主接口之一。

Bidirectional criterion: `k_H < k_TST ↔ ω_b < γ`. Given the card's
all-positive parameters, the high-friction suppression holds if and only
if the damping rate strictly exceeds the barrier frequency. This iff is
one of the relation-analysis interfaces of the artifact. -/
theorem rate_lt_tst_iff (M : KramersModel) :
    highFrictionRate M < tstPlateau M ↔ M.omegab < M.gamma :=
  ⟨lt_of_highFrictionRate_lt_tstPlateau M, highFrictionRate_lt_tstPlateau_of_lt M⟩

end Kramers

/-
  Theory TH-000007 — Kramers Rate Theory (Kramers 速率理论)
  Statements module: the results claimed by the Theory Card and the
  concrete non-triviality witnesses.

  Theory Card (statement_zh): 取 Kramers 模型：质量 m、阻尼率 γ、势阱频率
  ω₀、势垒频率 ω_b、势垒高度 E_b、β 均为正。高摩擦渐近速率为
  k_H=(ω₀ω_b/(2πγ))exp(−βE_b)，过渡态平台为 k_TST=(ω₀/(2π))exp(−βE_b)。
  若 0<ω_b<γ，则严格有 k_H<k_TST。该比较以高摩擦渐近区为前提，不声称给出
  低摩擦区的完整 turnover 公式。

  Theory Card (statement_en): For the Kramers model with positive mass m,
  damping rate γ, well frequency ω₀, barrier frequency ω_b, barrier height
  E_b, and β>0, the high-friction asymptotic rate is
  k_H = (ω₀ω_b/(2πγ)) exp(−βE_b), while the transition-state plateau is
  k_TST = (ω₀/(2π)) exp(−βE_b). If 0<ω_b<γ, then k_H < k_TST strictly.
  This comparison is conditional on the high-friction asymptotic regime
  and does not assert the low-friction turnover formula.

  Results:
  * `highFrictionRate_lt_tstPlateau` — the primary (card) theorem: under
    the card's positive parameters and the regime condition `0 < ω_b < γ`
    (positivity of ω_b from the model, `ω_b < γ` as the explicit regime
    hypothesis), the high-friction rate is strictly below the plateau;
  * `rate_lt_tst_iff` (in `Proofs`) — the biconditional form of the same
    comparison;
  * concrete non-triviality witnesses in `Kramers.Examples`: a model
    satisfying `0 < ω_b < γ` with a strictly suppressed rate, the exact
    ratio `k_H = k_TST·(ω_b/γ)`, and the boundary model `ω_b = γ` where
    the rates coincide — showing the strictness hypothesis is essential,
    not vacuous.

  Scope notes: following the card, the regime condition is encoded
  exactly as the algebraic inequality `ω_b < γ` on top of the all-positive
  model; the high-friction asymptotic regime itself (the derivation of
  the two rate formulas from the Kramers/Fokker–Planck equation) is not
  formalized and is recorded in `report.json` (`premise_gaps`). No
  low-friction turnover formula is claimed.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

namespace Kramers

/-- 主定理（中文）：在卡片全正参数的 Kramers 模型上，若高摩擦区条件
`ω_b < γ` 成立（`ω_b > 0` 由模型字段承载），则严格有
`k_H = (ω₀ω_b/(2πγ))exp(−βE_b) < (ω₀/(2π))exp(−βE_b) = k_TST`。
即：高摩擦渐近区的速率被阻尼相对过渡态平台严格压低。证明使用
`k_H = k_TST·(ω_b/γ)`、`k_TST > 0` 与 `ω_b/γ < 1` 的正因子严格单调性，
非定义展开。

Primary theorem: for a Kramers model with the card's all-positive
parameters, if the high-friction regime condition `ω_b < γ` holds
(`ω_b > 0` carried by the model fields), then strictly
`k_H = (ω₀ω_b/(2πγ))exp(−βE_b) < (ω₀/(2π))exp(−βE_b) = k_TST`.
That is, in the high-friction asymptotic regime the rate is strictly
suppressed below the transition-state plateau by the damping. The proof
uses `k_H = k_TST·(ω_b/γ)`, `k_TST > 0`, and `ω_b/γ < 1` with the strict
monotonicity of multiplication by a positive factor — not a definitional
unfolding. -/
theorem highFrictionRate_lt_tstPlateau (M : KramersModel)
    (h : M.omegab < M.gamma) :
    highFrictionRate M < tstPlateau M :=
  highFrictionRate_lt_tstPlateau_of_lt M h

namespace Examples

/-- 具体非平凡实例（中文）：`m = 1, γ = 3, ω₀ = 2, ω_b = 1, E_b = 1,
β = 1`，满足全部正性字段。

Concrete nontrivial instance: `m = 1, γ = 3, ω₀ = 2, ω_b = 1, E_b = 1,
β = 1`, satisfying every positivity field. -/
def demo : KramersModel where
  m := 1
  gamma := 3
  omega0 := 2
  omegab := 1
  Eb := 1
  beta := 1
  m_pos := by norm_num
  gamma_pos := by norm_num
  omega0_pos := by norm_num
  omegab_pos := by norm_num
  Eb_pos := by norm_num
  beta_pos := by norm_num

/-- 实例满足高摩擦区条件（中文）：`0 < ω_b < γ`，即主定理的假设可满足。

The instance satisfies the high-friction regime condition:
`0 < ω_b < γ`, so the primary theorem's hypothesis is satisfiable. -/
theorem demo_condition :
    0 < demo.omegab ∧ demo.omegab < demo.gamma := by
  show (0:ℝ) < 1 ∧ (1:ℝ) < 3
  norm_num

/-- 实例上的严格压低（中文）：`k_H < k_TST` 对 `demo` 严格成立，主定理
的结论非空。

Strict suppression on the instance: `k_H < k_TST` holds strictly for
`demo`; the primary theorem's conclusion is non-vacuous. -/
theorem demo_strict : highFrictionRate demo < tstPlateau demo :=
  highFrictionRate_lt_tstPlateau demo demo_condition.2

/-- 实例上的精确压低比（中文）：`k_H = k_TST·(ω_b/γ)`，压低比恰为
`ω_b/γ = 1/3`。

Exact suppression ratio on the instance: `k_H = k_TST·(ω_b/γ)`, the
suppression factor being `ω_b/γ = 1/3`. -/
theorem demo_ratio :
    highFrictionRate demo = tstPlateau demo * transmission demo :=
  highFrictionRate_eq_tst_mul_transmission demo

/-- 实例上两速率均正（中文）：`0 < k_H` 且 `0 < k_TST`。

Both rates are positive on the instance: `0 < k_H` and `0 < k_TST`. -/
theorem demo_rates_pos :
    0 < highFrictionRate demo ∧ 0 < tstPlateau demo :=
  ⟨highFrictionRate_pos demo, tstPlateau_pos demo⟩

/-- 边界实例（中文）：`ω_b = γ` 的模型（其余参数同上风格），全部正性
字段仍成立。

Boundary instance: a model with `ω_b = γ` (other parameters as above);
every positivity field still holds. -/
def boundary : KramersModel where
  m := 1
  gamma := 1
  omega0 := 2
  omegab := 1
  Eb := 1
  beta := 1
  m_pos := by norm_num
  gamma_pos := by norm_num
  omega0_pos := by norm_num
  omegab_pos := by norm_num
  Eb_pos := by norm_num
  beta_pos := by norm_num

/-- 边界上两速率相等（中文）：`ω_b = γ` 时 `k_H = k_TST`；说明主定理的
严格性假设 `ω_b < γ` 是本质的，不可放宽为 `ω_b ≤ γ`。

The rates coincide at the boundary: for `ω_b = γ`, `k_H = k_TST`; the
strictness hypothesis `ω_b < γ` of the primary theorem is essential and
cannot be weakened to `ω_b ≤ γ`. -/
theorem boundary_eq :
    highFrictionRate boundary = tstPlateau boundary := by
  simp only [highFrictionRate, tstPlateau, boundary]
  ring

/-- 边界上严格比较失效（中文）：`¬(k_H < k_TST)` 在 `ω_b = γ` 处成立，
与 `boundary_eq` 一致，确认主不等式在该边界不再严格。

The strict comparison fails at the boundary: `¬(k_H < k_TST)` at
`ω_b = γ`, consistent with `boundary_eq`, confirming the main inequality
is no longer strict at that boundary. -/
theorem boundary_not_strict :
    ¬(highFrictionRate boundary < tstPlateau boundary) := by
  rw [boundary_eq]
  exact lt_irrefl (tstPlateau boundary)

end Examples

/-- 模型类非空（中文）：Kramers 参数结构非空，`Examples.demo` 给出满足
全部正性字段的显式实例。

The model class is nonempty: `Examples.demo` gives an explicit instance
satisfying every positivity field. -/
instance : Inhabited KramersModel := ⟨Examples.demo⟩

end Kramers
