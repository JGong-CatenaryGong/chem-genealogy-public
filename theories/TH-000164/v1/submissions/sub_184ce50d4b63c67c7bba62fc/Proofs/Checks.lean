import Proofs.Assembly
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
  Theory TH-000164 — Hess's Law and Additivity of Reaction Enthalpy
  (Hess 定律与反应焓加和性)
  `Proofs.Checks` — 具体模型、非空性与非平凡性检验 / concrete models, non-vacuity and
  nontriviality checks.

  【中文】本模块构造满足全部前提的显式实例，并据此检验形式化不是空洞的：
  * `sampleThermoConvention` / `sampleThermoState` / `thermoStepDecomposition` —
    以 kernel `ThermoState` 为状态类型的最小实例（其状态函数为 `thermoStateFunction`）；
  * `h2oAtoms` / `waterReaction` / `halfReaction` — 物种 `H₂, O₂, H₂O` 上的元素组成矩阵与
    两个配平反应方程 `2H₂ + O₂ → 2H₂O`、`H₂ + ½O₂ → H₂O`；
  * `waterFormation` — 生成焓随温度变化的模型（`ΔfH` 显式依赖 `T`），用来见证形式化
    **没有**假设标准焓与温度无关；
  * `waterReaction_balanced` / `waterReaction_signed` / `halfReaction_balanced` /
    `waterReaction_scaled_balanced` — 配平性与 IUPAC 符号约定的见证；
  * `waterPathOne` / `waterPathTwo` / `waterPaths_stepSum_eq` — 同一过程的两条不同分解
    （一步与两步）给出相同的各步焓变之和；
  * `waterReaction_enthalpy` / `waterPathOne_stepSum_eq` — `Δ_rH° = ∑_i ν_i ΔH_{f,i}°` 的
    数值见证；
  * `waterFormation_temperature_dependent` — 生成焓确实依赖温度的见证。

  这些数值实例只用于检验形式化的非空性与非平凡性，不是任何真实化学体系的测量值。

  [English] This module builds explicit instances satisfying every hypothesis and uses them to
  check that the formalization is not vacuous:
  * `sampleThermoConvention` / `sampleThermoState` / `thermoStepDecomposition` — a minimal
    instance whose state type is the kernel `ThermoState` (state function
    `thermoStateFunction`);
  * `h2oAtoms` / `waterReaction` / `halfReaction` — the element-composition matrix on the
    species `H₂, O₂, H₂O` and the two balanced equations `2H₂ + O₂ → 2H₂O` and
    `H₂ + ½O₂ → H₂O`;
  * `waterFormation` — a model whose formation enthalpies depend on temperature (`ΔfH` depends
    explicitly on `T`), witnessing that the formalization does **not** assume standard enthalpies
    to be temperature independent;
  * `waterReaction_balanced` / `waterReaction_signed` / `halfReaction_balanced` /
    `waterReaction_scaled_balanced` — witnesses for balance and for the IUPAC sign convention;
  * `waterPathOne` / `waterPathTwo` / `waterPaths_stepSum_eq` — two different decompositions
    (one step and two steps) of the same process give the same sum of step enthalpy changes;
  * `waterReaction_enthalpy` / `waterPathOne_stepSum_eq` — a numerical witness of
    `Δ_rH° = ∑_i ν_i ΔH_{f,i}°`;
  * `waterFormation_temperature_dependent` — a witness that the formation enthalpies really do
    depend on temperature.

  These numerical instances only witness non-vacuity and nontriviality of the formalization; they
  are not measured values of any real chemical system.
-/

namespace HESS

open ChemLean.Kernel

/-! ## 以 kernel `ThermoState` 为状态的最小实例 / Minimal instance on kernel `ThermoState` -/

/-- 最小约定实例：298.15 K、1 bar，仅用于非空性检验。
    A minimal convention instance: 298.15 K, 1 bar; used only for the non-vacuity checks. -/
def sampleThermoConvention : ThermoConvention where
  stdState :=
    { temperature := 298.15
      pressure := 100000
      temperature_pos := by norm_num
      pressure_pos := by norm_num }
  quantity :=
    { symbol := "H"
      unit := "kJ"
      reference := "IUPAC standard state (1 bar), 298.15 K" }

/-- 焓为 `h` 的最小 `ThermoState`，仅用于非空性检验。
    A minimal `ThermoState` with enthalpy `h`; used only for the non-vacuity checks. -/
def sampleThermoState (h : ℝ) : ThermoState where
  T := 298.15
  P := 100000
  V := 1
  U := h
  H := h
  S := 0
  G := h
  A := h
  T_pos := by norm_num
  P_pos := by norm_num
  V_pos := by norm_num

/-- 以 kernel `ThermoState` 为状态类型的两步分解。
    A two-step decomposition whose state type is the kernel `ThermoState`. -/
def thermoStepDecomposition (h₁ h₂ h₃ : ℝ) :
    ProcessDecomposition ThermoState (thermoStateFunction sampleThermoConvention) where
  steps :=
    [ Step.of (sampleThermoState h₁) (sampleThermoState h₂),
      Step.of (sampleThermoState h₂) (sampleThermoState h₃) ]
  start := sampleThermoState h₁
  stop := sampleThermoState h₃
  path := StepPath.cons _ rfl (StepPath.cons _ rfl (StepPath.nil _))

/-- 非空性与数值检验：焓为 `0 → 1 → 2` 的两步分解，其各步焓变之和为 `2`。
    Non-vacuity and numerical check: for the two-step decomposition `0 → 1 → 2` the sum of the
    step enthalpy changes is `2`. -/
theorem thermoStepDecomposition_stepSum : (thermoStepDecomposition 0 1 2).stepSum = 2 := by
  simp [thermoStepDecomposition, ProcessDecomposition.stepSum, Step.of, Step.deltaH,
    thermoStateFunction, sampleThermoState]

/-! ## 配平反应实例 / Balanced reaction instances -/

/-- 物种 `H₂, O₂, H₂O`（索引 `0, 1, 2`）在元素 `H, O`（索引 `0, 1`）上的组成矩阵。
    The composition matrix of the species `H₂, O₂, H₂O` (indices `0, 1, 2`) over the elements
    `H, O` (indices `0, 1`). -/
def h2oAtoms : ElementComposition (Fin 3) (Fin 2) where
  atoms := fun i e =>
    if i.val = 0 then (if e.val = 0 then 2 else 0)
    else if i.val = 1 then (if e.val = 0 then 0 else 2)
    else (if e.val = 0 then 2 else 1)

/-- 配平反应 `2H₂ + O₂ → 2H₂O`，系数 `(-2, -1, 2)`。
    The balanced reaction `2H₂ + O₂ → 2H₂O` with coefficients `(-2, -1, 2)`. -/
def waterReaction : ReactionStoichiometry (Fin 3) where
  coeff := fun i => if i.val = 0 then -2 else if i.val = 1 then -1 else 2

/-- 配平反应 `H₂ + ½O₂ → H₂O`，系数 `(-1, -1/2, 1)`。
    The balanced reaction `H₂ + ½O₂ → H₂O` with coefficients `(-1, -1/2, 1)`. -/
noncomputable def halfReaction : ReactionStoichiometry (Fin 3) where
  coeff := fun i => if i.val = 0 then -1 else if i.val = 1 then -(1 / 2 : ℝ) else 1

/-- `waterReaction` 配平。
    `waterReaction` is balanced. -/
theorem waterReaction_balanced : IsBalanced h2oAtoms waterReaction := by
  intro e
  rw [Fin.sum_univ_three]
  fin_cases e <;> simp [h2oAtoms, waterReaction]

/-- `halfReaction` 配平。
    `halfReaction` is balanced. -/
theorem halfReaction_balanced : IsBalanced h2oAtoms halfReaction := by
  intro e
  rw [Fin.sum_univ_three]
  fin_cases e <;> simp [h2oAtoms, halfReaction]

/-- `waterReaction` 乘以正因子 `2` 后仍配平。
    `waterReaction` stays balanced after multiplication by the positive factor `2`. -/
theorem waterReaction_scaled_balanced : IsBalanced h2oAtoms (scaleStoich waterReaction 2) :=
  IsBalanced.scale h2oAtoms waterReaction waterReaction_balanced 2

/-- `waterReaction` 满足 IUPAC 符号约定：反应物 `H₂, O₂` 系数为负，产物 `H₂O` 系数为正。
    `waterReaction` satisfies the IUPAC sign convention: the reactants `H₂, O₂` have negative
    coefficients and the product `H₂O` has a positive coefficient. -/
theorem waterReaction_signed :
    IsSignedConvention waterReaction (fun i => i.val = 0 ∨ i.val = 1) (fun i => i.val = 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    fin_cases i <;> simp [waterReaction] at hi ⊢
  · intro i hi
    fin_cases i <;> simp [waterReaction] at hi ⊢
  · intro i hi
    fin_cases i <;> simp at hi

/-! ## 生成焓模型实例 / Formation-enthalpy model instance -/

/-- 生成焓模型：`H₂` 与 `O₂` 取参考值 `0`，`H₂O` 的生成焓随温度线性变化。
    Formation-enthalpy model: `H₂` and `O₂` take the reference value `0`, while the formation
    enthalpy of `H₂O` varies linearly with temperature. -/
noncomputable def waterFormation : FormationModel (Fin 3) where
  ΔfH := fun i T =>
    if i.val = 0 then 0
    else if i.val = 1 then 0
    else -285.8 - (1 / 20 : ℝ) * (T - 298.15)
  T := 298.15
  T_pos := by norm_num
  convention := sampleThermoConvention

/-- 非空性：`waterFormation` 的温度为正。
    Non-vacuity: the temperature of `waterFormation` is positive. -/
theorem waterFormation_T_pos : 0 < waterFormation.T := waterFormation.T_pos

/-- 非平凡性：`waterFormation` 的生成焓确实依赖温度（形式化没有假设标准焓与温度无关）。
    Nontriviality: the formation enthalpies of `waterFormation` really do depend on temperature
    (the formalization does not assume standard enthalpies to be temperature independent). -/
theorem waterFormation_temperature_dependent :
    waterFormation.ΔfH 2 300 ≠ waterFormation.ΔfH 2 (298.15 : ℝ) := by
  simp [waterFormation]
  norm_num

/-- 数值检验：`Δ_rH° = ∑_i ν_i ΔH_{f,i}°` 对 `2H₂ + O₂ → 2H₂O` 取值 `-571.6`。
    Numerical check: `Δ_rH° = ∑_i ν_i ΔH_{f,i}°` evaluates to `-571.6` for
    `2H₂ + O₂ → 2H₂O`. -/
theorem waterReaction_enthalpy :
    waterFormation.standardReactionEnthalpy waterReaction = -571.6 := by
  simp only [FormationModel.standardReactionEnthalpy, FormationModel.standardFormationEnthalpy,
    waterFormation, waterReaction]
  rw [Fin.sum_univ_three]
  norm_num

/-! ## 同一过程的两条分解 / Two decompositions of the same process -/

/-- 起始组成 `(2 mol H₂, 1 mol O₂, 0 mol H₂O)`。
    The starting composition `(2 mol H₂, 1 mol O₂, 0 mol H₂O)`. -/
def waterInitial : Fin 3 → ℝ := fun i => if i.val = 0 then 2 else if i.val = 1 then 1 else 0

/-- 一步分解：直接用 `2H₂ + O₂ → 2H₂O`。
    The one-step decomposition: directly `2H₂ + O₂ → 2H₂O`. -/
noncomputable def waterPathOne : ProcessDecomposition (Fin 3 → ℝ) waterFormation.stateFunction where
  steps := [waterFormation.reactionStep waterReaction waterInitial 1]
  start := waterInitial
  stop := waterReaction.amountAt waterInitial 1
  path := StepPath.cons _ rfl (StepPath.nil _)

/-- 两步分解：两次 `H₂ + ½O₂ → H₂O`。
    The two-step decomposition: `H₂ + ½O₂ → H₂O` twice. -/
noncomputable def waterPathTwo : ProcessDecomposition (Fin 3 → ℝ) waterFormation.stateFunction where
  steps :=
    [ waterFormation.reactionStep halfReaction waterInitial 1,
      waterFormation.reactionStep halfReaction (halfReaction.amountAt waterInitial 1) 1 ]
  start := waterInitial
  stop := halfReaction.amountAt (halfReaction.amountAt waterInitial 1) 1
  path := StepPath.cons _ rfl (StepPath.cons _ rfl (StepPath.nil _))

/-- 两条分解到达同一终态。
    The two decompositions reach the same final composition. -/
theorem waterPathTwo_stop_eq : waterPathTwo.stop = waterPathOne.stop := by
  funext i
  fin_cases i <;>
    simp [waterPathTwo, waterPathOne, halfReaction, waterReaction, waterInitial,
      ReactionStoichiometry.amountAt] <;>
    norm_num

/-- 非平凡性：同一过程的两条不同分解（一步与两步）给出相同的各步焓变之和。
    Nontriviality: two different decompositions (one step and two steps) of the same process give
    the same sum of step enthalpy changes. -/
theorem waterPaths_stepSum_eq : waterPathOne.stepSum = waterPathTwo.stepSum :=
  hess_path_independent waterPathOne waterPathTwo rfl waterPathTwo_stop_eq.symm

/-- 一步分解的各步焓变之和就是标准反应焓 `Δ_rH°`。
    The sum of the step enthalpy changes of the one-step decomposition is the standard reaction
    enthalpy `Δ_rH°`. -/
theorem waterPathOne_stepSum_eq :
    waterPathOne.stepSum = waterFormation.standardReactionEnthalpy waterReaction := by
  simp only [waterPathOne, ProcessDecomposition.stepSum, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  exact waterFormation.reactionStep_deltaH_one waterReaction waterInitial

/-- 因此两步分解的各步焓变之和也等于 `Δ_rH°`。
    Hence the sum of the step enthalpy changes of the two-step decomposition also equals
    `Δ_rH°`. -/
theorem waterPathTwo_stepSum_eq :
    waterPathTwo.stepSum = waterFormation.standardReactionEnthalpy waterReaction := by
  rw [← waterPaths_stepSum_eq]
  exact waterPathOne_stepSum_eq

end HESS
