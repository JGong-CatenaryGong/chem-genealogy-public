/-
  Relation exploration TH-000001 × TH-000064 — bridge definitions and main statement
  / 关系探索 TH-000001 × TH-000064 — 桥定义与主声明

  【中文】跨理论符号映射与主声明：

  * 符号映射 `BridgeParams.bridgeModel`：右理论三参数指数模型的相邻能量步长
    $E_{n+1}-E_n$ 成为左理论 `BO.Model` 的单构型能隙；两态为 `base`/`upper`。步长以显式
    字段 `step` 携带，桥前提 B1 `step_def` 把它与右模型相连。
  * 桥结果 `singleSurface_iff`：左 `BO.SingleSurface` ⇔ 能隙下界 ∧ 耦合预算界。
  * 主声明 `ChemRelation.Result`（条件组合：接口翻译/阈值单调/能隙正性）。
  【English】Bridge definitions, the interface translation and the main declaration.
-/
import ChemLean.Kernel.Dimensions
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open ChemLean.Kernel
open ChemLean.Theory.SCFBasisExtrapolation

noncomputable section

/-- 两个单曲面态的标签。 / Labels of the two single-surface states. -/
inductive SurfaceState where
  /-- 最低（占据）曲面 / lowest (occupied) surface -/
  | base
  /-- 下一（虚）曲面 / next (virtual) surface -/
  | upper
  deriving DecidableEq

/-- 桥参数：右模型 + 导数耦合常数 + 核质量 + ℏ + 指标 + 相邻能量步长。 -/
structure BridgeParams where
  model : SCFExponentialModel
  coupling : ℝ
  mass : ℝ
  hbar : ℝ
  n : ℕ
  /-- 相邻能量步长 $E_{n+1}-E_n$（显式载体）。 -/
  step : ℝ
  /-- 桥前提 B1：步长等于右模型相邻差。 / Bridge premise B1. -/
  step_def : step = SCFExponentialModel.energy model (n + 1) - SCFExponentialModel.energy model n

namespace BridgeParams

/-- 映射到左理论 `BO.Model`：单一核构型，态 = 两个曲面，能隙恒为 `step`。 -/
def toModel (P : BridgeParams) : BO.Model ℕ SurfaceState where
  energy := fun _ s =>
    match s with
    | SurfaceState.base => ⟨0⟩
    | SurfaceState.upper => ⟨P.step⟩
  repulsion := fun _ => ⟨0⟩
  couplingMagnitude := fun _ _ _ => ⟨P.coupling⟩
  mass := ⟨P.mass⟩
  hbar := ⟨P.hbar⟩
  relevant := fun _ s t => s = SurfaceState.base ∧ t = SurfaceState.upper

/-- 左-右符号映射：左 `BO.Model` 实例（符号映射的唯一入口）。 -/
def bridgeModel (P : BridgeParams) : BO.Model ℕ SurfaceState := P.toModel

private theorem gap_val_direct (P : BridgeParams) :
    ((⟨P.step⟩ : Quantity Dimension.energy) + ⟨0⟩
      - ((⟨0⟩ : Quantity Dimension.energy) + ⟨0⟩)).val = P.step := by
  change (P.step + 0 - (0 + 0) : ℝ) = P.step
  norm_num

/-- 映射的能隙在每个构型都等于 `P.step`。 -/
theorem gap_val (P : BridgeParams) (R : ℕ) :
    (BO.gap (P.bridgeModel) R SurfaceState.base SurfaceState.upper).val = P.step :=
  gap_val_direct P

/-- 映射的非绝热指标 = $(\hbar^2/2M)c^2/\Delta$。 -/
theorem eta_val (P : BridgeParams) (R : ℕ) :
    BO.eta (P.bridgeModel) R SurfaceState.base SurfaceState.upper
      = (P.hbar ^ 2 / (2 * P.mass)) * P.coupling ^ 2 / P.step :=
  congrArg (fun g : ℝ => P.hbar ^ 2 / (2 * P.mass) * P.coupling ^ 2 / g) (gap_val_direct P)

/-- 映射的相关态对只有 `base → upper`。 -/
theorem relevant_iff (P : BridgeParams) (R : ℕ) (s t : SurfaceState) :
    P.bridgeModel.relevant R s t ↔ s = SurfaceState.base ∧ t = SurfaceState.upper :=
  Iff.rfl

end BridgeParams

/-- 桥前提 B1 的闭式见证：左能隙等于右理论 `energy_succ_sub` 给出的 $A e^{-Bn}(e^{-B}-1)$。 -/
theorem gap_is_SCF_step (P : BridgeParams) :
    (BO.gap (P.bridgeModel) P.n SurfaceState.base SurfaceState.upper).val
      = P.model.amplitude * Real.exp (-P.model.exponent * (P.n : ℝ))
          * (Real.exp (-P.model.exponent) - 1) := by
  rw [BridgeParams.gap_val, P.step_def, energy_succ_sub P.model P.n]

/-- 给定耦合常数下的单曲面域。 / Single-surface domain at the fixed coupling. -/
def SingleSurfaceAt (P : BridgeParams) (ε tol : ℝ) : Prop :=
  BO.SingleSurface (P.bridgeModel) SurfaceState.base ε tol

/-- 耦合预算 `ChemRelation.couplingBudget`：使左域成立所需的常数耦合上界。 -/
def couplingBudget (P : BridgeParams) (ε tol : ℝ) : ℝ :=
  Real.sqrt (tol * (2 * P.mass / P.hbar ^ 2) * P.step)

/-- 桥结果：左单曲面域 ⇔ 右模型能隙界 ∧ 耦合预算界。 -/
theorem singleSurface_iff (P : BridgeParams) (ε tol : ℝ) :
    SingleSurfaceAt P ε tol ↔
      0 < ε ∧ 0 < tol ∧ ε ≤ P.step ∧
        (P.hbar ^ 2 / (2 * P.mass)) * P.coupling ^ 2 / P.step ≤ tol := by
  constructor
  · rintro ⟨hε, ht, h⟩
    have hB := h P.n SurfaceState.upper ⟨rfl, rfl⟩ (by decide)
    refine ⟨hε, ht, ?_, ?_⟩
    · rw [BridgeParams.gap_val] at hB
      exact hB.1
    · rw [BridgeParams.eta_val] at hB
      exact hB.2
  · rintro ⟨hε, ht, hg, he⟩
    refine ⟨hε, ht, ?_⟩
    intro R m hr hne
    obtain ⟨h1, h2⟩ := (BridgeParams.relevant_iff P R SurfaceState.base m).1 hr
    cases m
    · exact absurd rfl hne
    · exact ⟨by rw [BridgeParams.gap_val]; exact hg, by rw [BridgeParams.eta_val]; exact he⟩

/-- 【中文】**主声明 `ChemRelation.Result`**（条件组合）：接口翻译 + 与左 `BO.domain_mono`
    的条件组合 + 前提依赖（域 ⇒ 能隙为正）。
[English] Primary declaration: interface translation, conditional composition, premise dependency. -/
structure Result : Prop where
  interfaceTranslation :
    ∀ (P : BridgeParams) (ε tol : ℝ),
      SingleSurfaceAt P ε tol ↔
        0 < ε ∧ 0 < tol ∧ ε ≤ P.step ∧
          (P.hbar ^ 2 / (2 * P.mass)) * P.coupling ^ 2 / P.step ≤ tol
  conditionalComposition :
    ∀ (P : BridgeParams) (ε tol ε' tol' : ℝ), 0 < ε' → ε' ≤ ε → tol ≤ tol' →
      SingleSurfaceAt P ε tol → SingleSurfaceAt P ε' tol'
  premiseDependency :
    ∀ (P : BridgeParams) (ε tol : ℝ), SingleSurfaceAt P ε tol → 0 < P.step

end

end ChemRelation
