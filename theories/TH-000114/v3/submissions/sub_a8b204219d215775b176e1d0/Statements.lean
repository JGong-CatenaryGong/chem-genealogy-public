/-
  ChemRelation — statements of the `conditionalComposition` exploration
  between TH-000114 (Gibbs Phase Rule, namespace `GibbsPhaseRule`) and
  TH-000119 (Clausius–Clapeyron Phase-Coexistence Equation, namespace
  `Clapeyron`).

  The investigated relation is:

      Gibbs phase rule at C = 1, P = 2   (F = 1)
            ──(B1: locus dimension = F)──▶
      one-parameter coexistence curve p(T)
            ──(Clausius–Clapeyron)──▶
      dp/dT = ΔS/ΔV and its ideal-vapor refinements.

  `ResultStatement` bundles three layers:

  1. Unconditional restrictions of the left counting model: in the
     single-component two-phase regime `F = 1` and `F' = -1`, while
     `C = 1, P = 3` gives `F = 0` and `C = 2, P = 2` gives `F = 2`. Hence the
     right interface's one-curve model is compatible exactly with the
     `F = 1` regime.

  2. Derived bridge geometry: every `CoexistenceCurveBridge` has
     `stateSpaceDimension = 2`, `locusDimension = 1`, codimension `1`, and
     `F' = -1`. The only interpretive input is bridge B1
     (`locusDimension_eq_degrees`); the numerical values follow from the
     left counting identities.

  3. Bridge-conditional right-interface results: the Clausius–Clapeyron
     slope, the ideal-vapor logarithmic derivative, and the constant-enthalpy
     integrated two-point law, all under the explicit bridge data of
     `CoexistenceCurveBridge` / `IdealVaporBridge`.

  The relation verdict is `proved` for `conditionalComposition`: the
  composition is formally verified, and its only physical inputs are the
  explicitly listed bridge premises B1–B5. Without B1 the left interface
  supplies only an integer count, and without the bridge data the right
  interface supplies only a conditional differential identity; neither side
  determines the other.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Proofs

namespace ChemRelation

open ChemLean.Kernel

/-- 主结果声明（中文）：左端相律在单组元二相情形的无条件计数、桥数据推出的
几何维数与余维数，以及桥前提下的 Clausius–Clapeyron 斜率、理想蒸气对数
导数与恒定焓两点积分式。桥前提 `CoexistenceCurveBridge` /
`IdealVaporBridge` 只作为显式假设出现。

Primary result statement: the unconditional left phase-rule counts in the
single-component two-phase case, the bridge-derived dimension and
codimension, and the bridge-conditional Clausius–Clapeyron slope,
ideal-vapor logarithmic derivative, and constant-enthalpy two-point
integral. The bridge structures `CoexistenceCurveBridge` / `IdealVaporBridge`
occur only as explicit hypotheses. -/
structure ResultStatement : Prop where
  /-- 左端无条件限制：$C=1$、$P=2$ 时 $F=1$ 且 $F'=-1$。
  Unconditional left restriction: `C = 1`, `P = 2` gives `F = 1` and `F' = -1`. -/
  phaseRule_singleComponent_twoPhase :
    ∀ (M : GibbsPhaseRule.NonReactingEquilibrium),
      M.components = 1 → M.phases = 2 →
        M.degreesOfFreedom = 1 ∧ M.fixedTpDegreesOfFreedom = -1
  /-- 左端适用域边界：$(C,P)=(1,3)$ 给 $F=0$，$(2,2)$ 给 $F=2$。
  Left applicability boundary: `(C, P) = (1, 3)` gives `F = 0`, `(2, 2)`
  gives `F = 2`. -/
  phaseRule_regimeBoundary :
    (∀ (M : GibbsPhaseRule.NonReactingEquilibrium),
        M.components = 1 → M.phases = 3 → M.degreesOfFreedom = 0) ∧
      (∀ (M : GibbsPhaseRule.NonReactingEquilibrium),
        M.components = 2 → M.phases = 2 → M.degreesOfFreedom = 2)
  /-- 桥数据推出剩余强度状态空间维数为 $2$。
  The bridge data give intensive state-space dimension `2`. -/
  bridge_stateSpaceDimension :
    ∀ B : CoexistenceCurveBridge, B.stateSpaceDimension = 2
  /-- 桥 B1 与左端相律推出共存轨迹维数为 $1$。
  Bridge B1 and the left phase rule give locus dimension `1`. -/
  bridge_locusDimension :
    ∀ B : CoexistenceCurveBridge, B.locusDimension = 1
  /-- 组合几何：共存轨迹余维数为 $1$。
  Composition geometry: the coexistence locus has codimension `1`. -/
  bridge_codimension :
    ∀ B : CoexistenceCurveBridge, B.stateSpaceDimension - B.locusDimension = 1
  /-- 桥前提下的 Clausius–Clapeyron 斜率公式。
  The Clausius–Clapeyron slope formula under the bridge. -/
  bridge_clapeyron_slope :
    ∀ (B : CoexistenceCurveBridge) {T slope : ℝ},
      HasDerivAt B.pressure slope T →
      Clapeyron.volumeChange B.vapor B.liquid T ≠ 0 →
      slope = Clapeyron.entropyChange B.vapor B.liquid T /
        Clapeyron.volumeChange B.vapor B.liquid T
  /-- 桥前提下的理想蒸气对数蒸气压导数。
  The ideal-vapor logarithmic vapor-pressure derivative under the bridge. -/
  bridge_vapor_pressure_log_derivative :
    ∀ (B : CoexistenceCurveBridge) (Vb : IdealVaporBridge B) {T slope : ℝ},
      HasDerivAt B.pressure slope T → 0 < T → 0 < B.pressure T →
      HasDerivAt (fun t => Real.log (B.pressure t))
        (Vb.H / (Vb.constants.R * T ^ 2)) T
  /-- 桥前提下的恒定焓两点积分式。
  The constant-enthalpy two-point integrated formula under the bridge. -/
  bridge_integrated_vapor_pressure :
    ∀ (B : CoexistenceCurveBridge) (Vb : IdealVaporBridge B)
      (T₁ T₂ : ℝ) (domain : Set ℝ),
      IsOpen domain → IsPreconnected domain →
      (∀ t ∈ domain, 0 < t) → T₁ ∈ domain → T₂ ∈ domain →
      0 < B.pressure T₁ → 0 < B.pressure T₂ →
      (∀ t, t ∈ domain →
        HasDerivAt (fun x => Real.log (B.pressure x))
          (Vb.H / (Vb.constants.R * t ^ 2)) t) →
      Clapeyron.IntegratedVaporPressureRelation Vb.constants B.pressure Vb.H T₁ T₂

/-- 主结果（中文）：`ResultStatement` 成立。左端计数与适用域边界是无条件的；
桥几何只额外使用解释性桥前提 B1；右端三条结论仅在显式桥数据（B1–B5）下成立。

Primary result: `ResultStatement` holds. The left counts and the applicability
boundary are unconditional; the bridge geometry uses only the interpretive
premise B1; the three right-interface conclusions hold only under the
explicit bridge data B1–B5. -/
theorem Result : ResultStatement where
  phaseRule_singleComponent_twoPhase := phaseRule_singleComponent_twoPhase
  phaseRule_regimeBoundary := phaseRule_regimeBoundary
  bridge_stateSpaceDimension := bridge_stateSpaceDimension
  bridge_locusDimension := bridge_locusDimension
  bridge_codimension := bridge_codimension
  bridge_clapeyron_slope := bridge_clapeyron_slope
  bridge_vapor_pressure_log_derivative := bridge_vapor_pressure_log_derivative
  bridge_integrated_vapor_pressure := bridge_integrated_vapor_pressure

namespace Examples

/-- 单组元二相非反应计数模型：$C=1$、$P=2$、初始变量 $4$、热/力/化学势
约束各 $1$；由计数恒等式得 $F=4-1-1-1=1$。

Single-component two-phase nonreacting counting model: `C = 1`, `P = 2`,
`4` initial variables, one thermal, one mechanical and one
chemical-potential constraint; the counting identities give
`F = 4 - 1 - 1 - 1 = 1`. -/
def singleComponentTwoPhaseModel : GibbsPhaseRule.NonReactingEquilibrium where
  components := 1
  phases := 2
  components_pos := by norm_num
  phases_pos := by norm_num
  coexistence_admissible := by norm_num
  variableCount := 4
  thermalConstraints := 1
  mechanicalConstraints := 1
  chemicalConstraints := 1
  variableCount_eq := by norm_num
  thermalConstraints_eq := by norm_num
  mechanicalConstraints_eq := by norm_num
  chemicalConstraints_eq := by norm_num

/-- 单组元三相计数模型：$C=1$、$P=3$（三相点），$F=6-2-2-2=0$。
Single-component three-phase counting model: `C = 1`, `P = 3` (triple
point), `F = 6 - 2 - 2 - 2 = 0`. -/
def singleComponentThreePhaseModel : GibbsPhaseRule.NonReactingEquilibrium where
  components := 1
  phases := 3
  components_pos := by norm_num
  phases_pos := by norm_num
  coexistence_admissible := by norm_num
  variableCount := 6
  thermalConstraints := 2
  mechanicalConstraints := 2
  chemicalConstraints := 2
  variableCount_eq := by norm_num
  thermalConstraints_eq := by norm_num
  mechanicalConstraints_eq := by norm_num
  chemicalConstraints_eq := by norm_num

/-- 二元二相计数模型：$C=2$、$P=2$，$F=6-1-1-2=2$。
Two-component two-phase counting model: `C = 2`, `P = 2`,
`F = 6 - 1 - 1 - 2 = 2`. -/
def twoComponentTwoPhaseModel : GibbsPhaseRule.NonReactingEquilibrium where
  components := 2
  phases := 2
  components_pos := by norm_num
  phases_pos := by norm_num
  coexistence_admissible := by norm_num
  variableCount := 6
  thermalConstraints := 1
  mechanicalConstraints := 1
  chemicalConstraints := 2
  variableCount_eq := by norm_num
  thermalConstraints_eq := by norm_num
  mechanicalConstraints_eq := by norm_num
  chemicalConstraints_eq := by norm_num

/-- 具体桥实例（中文）：左端单组元二相模型与右端非零斜率见证
（`Clapeyron.witnessPressure`、`witnessVapor`、`witnessLiquid`、
`witnessCoexistence`）组合成一个 `CoexistenceCurveBridge`。B1 的维数
字段取 $1$，其证明来自左端相律定理，而不是结构字段的断言。

Concrete bridge instance: the left single-component two-phase model combined
with the right artifact's nonzero-slope witnesses (`Clapeyron.witnessPressure`,
`witnessVapor`, `witnessLiquid`, `witnessCoexistence`). The B1 dimension
field is `1`, and its proof comes from the left phase-rule theorem rather
than from a structural assertion. -/
noncomputable def witnessBridge : CoexistenceCurveBridge where
  equilibrium := singleComponentTwoPhaseModel
  components_eq := rfl
  phases_eq := rfl
  pressure := Clapeyron.witnessPressure
  vapor := Clapeyron.witnessVapor
  liquid := Clapeyron.witnessLiquid
  coexistence := Clapeyron.witnessCoexistence
  locusDimension := 1
  locusDimension_eq_degrees :=
    (phaseRule_singleComponent_twoPhase singleComponentTwoPhaseModel rfl rfl).1.symm
  stateSpaceDimension := 2
  stateSpaceDimension_eq := by norm_num [singleComponentTwoPhaseModel]

/-- 非空具体见证（左端）：单组元二相模型给出 $F=1$、$F'=-1$。
Concrete nonempty witness (left endpoint): the single-component two-phase
model gives `F = 1` and `F' = -1`. -/
theorem witness_singleComponentTwoPhaseModel :
    singleComponentTwoPhaseModel.degreesOfFreedom = 1 ∧
      singleComponentTwoPhaseModel.fixedTpDegreesOfFreedom = -1 :=
  phaseRule_singleComponent_twoPhase singleComponentTwoPhaseModel rfl rfl

/-- 非空具体见证：桥结构存在具体实例。
Concrete nonempty witness: the bridge structure has a concrete instance. -/
theorem witnessBridge_nonempty : Nonempty CoexistenceCurveBridge :=
  ⟨witnessBridge⟩

/-- 非空具体见证（组合）：桥实例的共存轨迹维数恰为 $1$。
Concrete nonempty witness (composition): the bridge instance has locus
dimension exactly `1`. -/
theorem witnessBridge_locusDimension : witnessBridge.locusDimension = 1 :=
  bridge_locusDimension witnessBridge

/-- 非空具体见证（组合）：桥实例的余维数恰为 $1$。
Concrete nonempty witness (composition): the bridge instance has
codimension exactly `1`. -/
theorem witnessBridge_codimension :
    witnessBridge.stateSpaceDimension - witnessBridge.locusDimension = 1 :=
  bridge_codimension witnessBridge

/-- 非空具体见证（组合，非零斜率）：主组合定理在桥实例上给出
$2=\Delta S/\Delta V$，两侧数值分别为 $\Delta S=1$、$\Delta V=1/2$，因此
结论不是空前提或零斜率的平凡化。

Concrete nonempty witness (composition, nonzero slope): the main composition
theorem instantiated on the bridge gives `2 = ΔS/ΔV`, with `ΔS = 1` and
`ΔV = 1/2`, so the conclusion is neither vacuous nor trivialized at zero
slope. -/
theorem witnessBridge_slope :
    (2 : ℝ) = Clapeyron.entropyChange witnessBridge.vapor witnessBridge.liquid 1 /
      Clapeyron.volumeChange witnessBridge.vapor witnessBridge.liquid 1 :=
  bridge_clapeyron_slope witnessBridge (Clapeyron.witnessPressure_deriv 1)
    Clapeyron.witnessVolumeChange_ne

/-- 非空具体见证（边界）：单组元三相点给出 $F=0$，此时共存集不是曲线，
右端单参数曲线模型不适用。Concrete nonempty witness (boundary): the
single-component triple point gives `F = 0`; the coexistence set is not a
curve and the right interface's one-parameter curve model does not apply. -/
theorem witness_threePhase_degrees :
    singleComponentThreePhaseModel.degreesOfFreedom = 0 :=
  phaseRule_regimeBoundary.1 singleComponentThreePhaseModel rfl rfl

/-- 非空具体见证（边界）：二元二相体系给出 $F=2$，此时共存集是二维族，
单条压力曲线 $p(T)$ 不能描述。Concrete nonempty witness (boundary): a
two-component two-phase system gives `F = 2`; the coexistence set is a
two-dimensional family and no single pressure curve `p(T)` describes it. -/
theorem witness_binaryTwoPhase_degrees :
    twoComponentTwoPhaseModel.degreesOfFreedom = 2 :=
  phaseRule_regimeBoundary.2 twoComponentTwoPhaseModel rfl rfl

end Examples

end ChemRelation
