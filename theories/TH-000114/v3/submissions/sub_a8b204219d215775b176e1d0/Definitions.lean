/-
  ChemRelation — relation-level definitions for the `conditionalComposition`
  exploration between TH-000114 (Gibbs Phase Rule, namespace
  `GibbsPhaseRule`) and TH-000119 (Clausius–Clapeyron Phase-Coexistence
  Equation, namespace `Clapeyron`).

  Relation direction investigated:

      Gibbs phase rule at C = 1, P = 2   (F = 1)
            ──(locus dimension = F = 1)──▶
      one-parameter coexistence curve p(T)
            ──(Clausius–Clapeyron)──▶
      dp/dT = ΔS/ΔV, and the ideal-vapor refinements.

  Neither accepted interface supplies the geometric reading of the integer
  count. The left artifact counts variables and independent constraints but
  explicitly does not define "independent intensive variables" as a manifold
  dimension (its own `definition` premise gap); the right artifact
  presupposes a pressure curve `p : ℝ → ℝ` and chemical-potential equality
  along it, but has no notion of components, phases, or freedom counts. The
  structures below record the missing bridge as explicit hypotheses; no
  instance is derived from either interface, and no physical bridge premise
  is silently added.

  * `CoexistenceCurveBridge` — bridges B1–B4: a single-component two-phase
    nonreacting equilibrium whose integer count is identified with the
    geometric dimension of a coexistence locus inside the two-dimensional
    `(T, p)` intensive state space; the locus is realized by the right
    interface's pressure curve and two `PhaseAlongCurve` branches satisfying
    `Coexistence`.
  * `IdealVaporBridge` — bridge B5: the ideal-vapor / same-direction
    enthalpy identifications `ΔS = H/T` and `ΔV = RT/p` inside the declared
    model, used only for the logarithmic and integrated refinements.

  Kernel compatibility: both endpoints use kernel-1.0.0
  (`ChemLean.Kernel.Stoichiometry`, `ChemLean.Kernel.Thermo`), so
  `kernel_compatibility = same`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open ChemLean.Kernel

/-- 桥前提 B1–B4（中文）：单组元二相共存曲线桥。

* `equilibrium`、`components_eq`、`phases_eq` 把左端计数模型固定在
  $C=1$、$P=2$ 的非反应、无额外约束情形；
* `pressure`、`vapor`、`liquid`、`coexistence` 把右端模型的共存压力曲线、
  两相分支和逐点化学势相等作为桥数据；
* `locusDimension` 与 `locusDimension_eq_degrees` 是唯一的几何解释性桥前提
  **B1**：共存轨迹在 `(T,p)` 强度状态空间中的几何维数等于左端相律计数
  `degreesOfFreedom`。左端工件明确不推导流形维数（其 `definition`
  前提缺口），因此该等式只能作为显式假设，不能从任一端接口推出；
* `stateSpaceDimension` 与 `stateSpaceDimension_eq` 不是额外假设：它把
  每相变量数减去热、力约束数定义为剩余强度状态空间维数，其数值随后由左端
  计数恒等式**推出**。

Bridge premises B1–B4: a single-component two-phase coexistence-curve
bridge. `equilibrium`, `components_eq`, `phases_eq` fix the left counting
model at `C = 1`, `P = 2` (nonreacting, no extra constraints); `pressure`,
`vapor`, `liquid`, `coexistence` are the right model's coexistence pressure
curve, phase branches and pointwise chemical-potential equality;
`locusDimension` with `locusDimension_eq_degrees` is the single geometric
interpretive premise **B1**: the dimension of the coexistence locus in the
`(T, p)` intensive state space equals the left phase-rule count
`degreesOfFreedom`. The left artifact explicitly does not derive a manifold
dimension (its `definition` premise gap), so this equality can only be an
explicit hypothesis. `stateSpaceDimension` with `stateSpaceDimension_eq` is
**not** an extra assumption: it defines the remaining intensive state-space
dimension as per-phase variables minus thermal and mechanical constraints,
and its numerical value is *derived* from the left counting identities. -/
structure CoexistenceCurveBridge where
  /-- 左端非反应平衡计数模型。The left nonreacting equilibrium counting model. -/
  equilibrium : GibbsPhaseRule.NonReactingEquilibrium
  /-- 单组元假设：$C=1$。Single-component hypothesis: `C = 1`. -/
  components_eq : equilibrium.components = 1
  /-- 二相共存假设：$P=2$。Two-phase coexistence hypothesis: `P = 2`. -/
  phases_eq : equilibrium.phases = 2
  /-- 右端共存压力曲线 `p(T)`。The right interface's coexistence pressure curve `p(T)`. -/
  pressure : ℝ → ℝ
  /-- 气相分支。The vapor phase branch. -/
  vapor : Clapeyron.PhaseAlongCurve pressure
  /-- 液相分支。The liquid phase branch. -/
  liquid : Clapeyron.PhaseAlongCurve pressure
  /-- 两相化学势沿 `pressure` 逐点相等。Chemical potentials agree pointwise along `pressure`. -/
  coexistence : Clapeyron.Coexistence vapor.chemicalPotential liquid.chemicalPotential pressure
  /-- 桥 B1：共存轨迹在 `(T,p)` 强度状态空间中的几何维数。
  Bridge B1: the geometric dimension of the coexistence locus in `(T, p)`. -/
  locusDimension : ℤ
  /-- 桥 B1：几何维数等于左端相律计数 `degreesOfFreedom`。
  Bridge B1: the geometric dimension equals the left phase-rule count. -/
  locusDimension_eq_degrees : locusDimension = equilibrium.degreesOfFreedom
  /-- 每相变量数减去热、力约束数后剩余的强度状态空间维数。
  The intensive state-space dimension after subtracting thermal and mechanical constraints. -/
  stateSpaceDimension : ℤ
  /-- 该维数等于左端模型每相变量数减去热、力约束数（左端计数恒等式）。
  This dimension is the left model's per-phase variable count minus its thermal
  and mechanical constraints (a left counting identity). -/
  stateSpaceDimension_eq :
    stateSpaceDimension = equilibrium.variableCount - equilibrium.thermalConstraints -
      equilibrium.mechanicalConstraints

/-- 桥前提 B5（中文）：理想蒸气、忽略液体体积、同一相变方向焓桥的声明模型。

在右端工件已声明的近似模型内，把卡片的 `ΔV ≈ V_v ≈ RT/p` 表示为该模型内的
精确等式 `ΔV = RT/p`，并把熵变表示为 `ΔS = H/T`（同一相变方向）。这两个等式
只在声明模型内成立，没有误差界，也不推广到非理想蒸气；它们作为显式字段保留，
本工件只对满足它们的模型给出对数与积分结论。

Bridge premise B5: the declared ideal-vapor, negligible-liquid-volume,
same-direction enthalpy model. Inside the approximation model already
declared by the right artifact, the card's `ΔV ≈ V_v ≈ RT/p` is represented
by the exact model equality `ΔV = RT/p`, and the entropy change by
`ΔS = H/T` in the same transition direction. Both equalities hold only
inside the declared model, carry no error bound, and are not extended to
nonideal vapor; they are kept as explicit fields, and the artifact derives
the logarithmic and integrated conclusions only for models satisfying them. -/
structure IdealVaporBridge (B : CoexistenceCurveBridge) where
  /-- 带正气体常数的物理常数结构。Physical constants with positive `R`. -/
  constants : PhysicalConstants
  /-- 所论区间上的汽化焓。Enthalpy of vaporization on the interval under study. -/
  H : ℝ
  /-- 同一相变方向上的 `ΔS = H/T`。`ΔS = H/T` in the same transition direction. -/
  hΔS : ∀ T : ℝ, 0 < T → Clapeyron.entropyChange B.vapor B.liquid T = H / T
  /-- 理想蒸气模型内的 `ΔV = RT/p`。`ΔV = RT/p` inside the ideal-vapor model. -/
  hΔV : ∀ T : ℝ, 0 < T →
    Clapeyron.volumeChange B.vapor B.liquid T = constants.R * T / B.pressure T

end ChemRelation
