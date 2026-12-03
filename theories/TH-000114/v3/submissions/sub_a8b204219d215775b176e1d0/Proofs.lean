/-
  ChemRelation — proofs supporting the `conditionalComposition` exploration
  between TH-000114 (Gibbs Phase Rule, `GibbsPhaseRule`) and TH-000119
  (Clausius–Clapeyron, `Clapeyron`).

  Contents:

  * arithmetic restrictions of the left phase rule to the single-component
    two-phase regime:
    `phaseRule_singleComponent_twoPhase` (`F = 1` and `F' = -1`),
    `phaseRule_regimeBoundary` (`F = 0` at `C = 1, P = 3` and `F = 2` at
    `C = 2, P = 2`);
  * derived geometric data of a `CoexistenceCurveBridge`:
    `bridge_degrees`, `bridge_stateSpaceDimension`, `bridge_locusDimension`,
    `bridge_codimension`, `bridge_fixedTpDegreesOfFreedom`;
  * the bridge-conditional right-interface results:
    `bridge_clapeyron_slope`, `bridge_vapor_pressure_log_derivative`,
    `bridge_integrated_vapor_pressure`.

  The first group is unconditional and uses only the accepted left
  interface. The second group derives `stateSpaceDimension = 2`,
  `locusDimension = 1`, codimension `1`, and `F' = -1` from the left
  counting identities together with bridge B1. The third group invokes the
  accepted right-interface theorems; no bridge instance is constructed in
  this module.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Definitions

namespace ChemRelation

open ChemLean.Kernel

/-! ## Left phase-rule restrictions (unconditional) -/

/-- 单组元二相非反应模型的相律限制（中文）：任何 $C=1$、$P=2$ 的
`GibbsPhaseRule.NonReactingEquilibrium` 都有 $F=1$，且固定 $T,p$ 后的组成
计数为 $F'=C-P=-1$。负值不是物理自由度，而是表示在 $C=1$ 时没有组成变量可
扣除：$T,p$ 两个强度变量被同一个化学势相等方程约束，只剩一个独立参数。

Phase-rule restriction of a single-component two-phase nonreacting model:
every `GibbsPhaseRule.NonReactingEquilibrium` with `C = 1`, `P = 2` has
`F = 1`, and fixing `T, p` gives the count `F' = C - P = -1`. The negative
value is not a physical degree of freedom: for `C = 1` there is no
composition variable to remove, and the two intensive variables `T, p` are
subject to the single chemical-potential equality, leaving one independent
parameter. -/
theorem phaseRule_singleComponent_twoPhase
    (M : GibbsPhaseRule.NonReactingEquilibrium)
    (hC : M.components = 1) (hP : M.phases = 2) :
    M.degreesOfFreedom = 1 ∧ M.fixedTpDegreesOfFreedom = -1 := by
  have hF := GibbsPhaseRule.gibbs_phase_rule M
  constructor
  · rw [hF, hC, hP]
    norm_num
  · unfold GibbsPhaseRule.NonReactingEquilibrium.fixedTpDegreesOfFreedom
    rw [hF, hC, hP]
    norm_num

/-- 相律的适用域边界（中文）：$C=1$、$P=3$ 时 $F=0$（三相点，共存集为零维，
不是曲线），$C=2$、$P=2$ 时 $F=2$（共存集为二维族，不能由单条压力曲线
$p(T)$ 描述）。因此右端 `Clapeyron.PhaseAlongCurve` 的单参数曲线模型只在
$F=1$ 的 $C=1$、$P=2$ 情形与本关系相容。

Applicability boundary of the phase rule: `C = 1, P = 3` gives `F = 0` (a
triple point: the coexistence set is zero-dimensional, not a curve), and
`C = 2, P = 2` gives `F = 2` (a two-dimensional coexistence family that no
single pressure curve `p(T)` describes). The right interface's one-parameter
`Clapeyron.PhaseAlongCurve` model is therefore compatible with this relation
only in the `F = 1` case `C = 1, P = 2`. -/
theorem phaseRule_regimeBoundary :
    (∀ M : GibbsPhaseRule.NonReactingEquilibrium,
        M.components = 1 → M.phases = 3 → M.degreesOfFreedom = 0) ∧
      (∀ M : GibbsPhaseRule.NonReactingEquilibrium,
        M.components = 2 → M.phases = 2 → M.degreesOfFreedom = 2) := by
  constructor
  · intro M hC hP
    have hF := GibbsPhaseRule.gibbs_phase_rule M
    rw [hF, hC, hP]
    norm_num
  · intro M hC hP
    have hF := GibbsPhaseRule.gibbs_phase_rule M
    rw [hF, hC, hP]
    norm_num

/-! ## Derived data of a coexistence-curve bridge -/

/-- 桥数据推出 $F=1$：左端相律计数在单组元二相情形取值为一。
The bridge data give `F = 1`: the left count is one in the single-component
two-phase case. -/
theorem bridge_degrees (B : CoexistenceCurveBridge) :
    B.equilibrium.degreesOfFreedom = 1 :=
  (phaseRule_singleComponent_twoPhase B.equilibrium B.components_eq B.phases_eq).1

/-- 桥数据推出固定 $T,p$ 后的计数为 $-1$。
The bridge data give the fixed-`T, p` count `-1`. -/
theorem bridge_fixedTpDegreesOfFreedom (B : CoexistenceCurveBridge) :
    B.equilibrium.fixedTpDegreesOfFreedom = -1 :=
  (phaseRule_singleComponent_twoPhase B.equilibrium B.components_eq B.phases_eq).2

/-- 桥数据推出剩余强度状态空间为二维（$T$ 与 $p$）：两相各贡献 $T,p$ 两个
变量、热与力平衡各消去一个，合计 $4-1-1=2$，与每相无组成变量（$C-1=0$）一致。

The bridge data give a two-dimensional remaining intensive state space
(`T` and `p`): the two phases contribute `T, p` each and thermal and
mechanical equilibrium remove one each, so `4 - 1 - 1 = 2`, consistent with
no composition variable per phase (`C - 1 = 0`). -/
theorem bridge_stateSpaceDimension (B : CoexistenceCurveBridge) :
    B.stateSpaceDimension = 2 := by
  rw [B.stateSpaceDimension_eq, B.equilibrium.variableCount_eq,
    B.equilibrium.thermalConstraints_eq, B.equilibrium.mechanicalConstraints_eq,
    B.components_eq, B.phases_eq]
  norm_num

/-- 桥 B1 与左端相律共同推出共存轨迹维数为 $1$。
Bridge B1 together with the left phase rule gives locus dimension `1`. -/
theorem bridge_locusDimension (B : CoexistenceCurveBridge) :
    B.locusDimension = 1 := by
  rw [B.locusDimension_eq_degrees]
  exact bridge_degrees B

/-- 组合结果（中文）：共存轨迹在二维 `(T,p)` 强度状态空间中的余维数为
$2-1=1$，即恰由一个独立方程（化学势相等）切出——这正是右端单参数压力曲线
模型 `p : ℝ → ℝ` 的几何内容。

Composition result: the coexistence locus has codimension `2 - 1 = 1` in
the two-dimensional `(T, p)` intensive state space, i.e. it is cut out by
exactly one independent equation (equality of chemical potentials) — this is
the geometric content of the right interface's one-parameter pressure curve
`p : ℝ → ℝ`. -/
theorem bridge_codimension (B : CoexistenceCurveBridge) :
    B.stateSpaceDimension - B.locusDimension = 1 := by
  rw [bridge_stateSpaceDimension B, bridge_locusDimension B]
  norm_num

/-! ## Bridge-conditional right-interface results -/

/-- 桥前提下的 Clausius–Clapeyron 斜率公式（中文）：在共存曲线上任一
$\Delta V\neq 0$ 的正则点处，$dp/dT=\Delta S/\Delta V$。直接调用右端接口
定理 `Clapeyron.clapeyron_slope`；桥结构只提供模型数据，不改变该定理内容。

Clausius–Clapeyron slope formula under the bridge: at every regular point
of the coexistence curve with `ΔV ≠ 0`, `dp/dT = ΔS/ΔV`. This invokes the
accepted right-interface theorem `Clapeyron.clapeyron_slope`; the bridge
structure only supplies model data and does not alter the theorem. -/
theorem bridge_clapeyron_slope (B : CoexistenceCurveBridge) {T slope : ℝ}
    (hp : HasDerivAt B.pressure slope T)
    (hV : Clapeyron.volumeChange B.vapor B.liquid T ≠ 0) :
    slope = Clapeyron.entropyChange B.vapor B.liquid T /
      Clapeyron.volumeChange B.vapor B.liquid T :=
  Clapeyron.clapeyron_slope B.vapor B.liquid hp B.coexistence hV

/-- 桥前提下的理想蒸气对数蒸气压导数：`d ln p/dT = H/(RT²)`。
The ideal-vapor logarithmic vapor-pressure derivative under the bridge:
`d ln p/dT = H/(RT²)`. -/
theorem bridge_vapor_pressure_log_derivative (B : CoexistenceCurveBridge)
    (Vb : IdealVaporBridge B) {T slope : ℝ}
    (hp : HasDerivAt B.pressure slope T) (hT : 0 < T) (hpT : 0 < B.pressure T) :
    HasDerivAt (fun t => Real.log (B.pressure t))
      (Vb.H / (Vb.constants.R * T ^ 2)) T :=
  Clapeyron.vapor_pressure_log_derivative Vb.constants B.vapor B.liquid hp
    B.coexistence (Vb.hΔS T hT) (Vb.hΔV T hT) hT hpT

/-- 桥前提下的恒定焓两点积分式：`ln(p₂/p₁) = -H/R (1/T₂ - 1/T₁)`。
The constant-enthalpy two-point integrated formula under the bridge:
`ln(p₂/p₁) = -H/R (1/T₂ - 1/T₁)`. -/
theorem bridge_integrated_vapor_pressure (B : CoexistenceCurveBridge)
    (Vb : IdealVaporBridge B) (T₁ T₂ : ℝ) (domain : Set ℝ)
    (hopen : IsOpen domain) (hconn : IsPreconnected domain)
    (hpos : ∀ t ∈ domain, 0 < t) (hT₁ : T₁ ∈ domain) (hT₂ : T₂ ∈ domain)
    (hp₁ : 0 < B.pressure T₁) (hp₂ : 0 < B.pressure T₂)
    (hlog : ∀ t, t ∈ domain →
      HasDerivAt (fun x => Real.log (B.pressure x))
        (Vb.H / (Vb.constants.R * t ^ 2)) t) :
    Clapeyron.IntegratedVaporPressureRelation Vb.constants B.pressure Vb.H T₁ T₂ :=
  Clapeyron.constant_enthalpy_vapor_pressure Vb.constants B.pressure Vb.H T₁ T₂
    domain hopen hconn hpos hT₁ hT₂ hp₁ hp₂ hlog

end ChemRelation
