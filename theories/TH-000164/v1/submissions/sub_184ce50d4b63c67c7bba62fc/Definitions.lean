import ChemLean.Kernel.Stoichiometry
import ChemLean.Kernel.Thermo
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
  Theory TH-000164 — Hess's Law and Additivity of Reaction Enthalpy
  (Hess 定律与反应焓加和性)
  Definitions module / 定义模块.

  【中文】本模块给出理论卡涉及的对象与关系：
  * `ThermoConvention` — 各步共享的标准态与状态变量约定（kernel `ReferenceState` +
    `QuantityConvention`）；
  * `EnthalpyStateFunction` — 焓的状态函数模型：焓只依赖于状态，而不依赖于路径；
  * `Step` / `Step.deltaH` / `Step.reverse` — 共享约定下的一步热化学过程及其焓变与反转；
  * `StepPath` / `ProcessDecomposition` — 把一个过程分解为若干步的链式分解；
  * `ElementComposition` / `IsBalanced` — 配平反应（对每种元素净原子数变化为零）；
  * `IsSignedConvention` — IUPAC 符号约定（反应物系数为负、产物系数为正）；
  * `scaleStoich` — 把配平反应方程乘以一个因子；
  * `FormationModel` — 标准摩尔生成焓模型（允许生成焓依赖温度）及其组成焓、
    反应步与标准反应焓；
  * `ReactionStep` / `ReactionStepPath` — 由反应步串成的链。

  [English] This module introduces the objects and relations of the Theory Card:
  * `ThermoConvention` — the standard-state and state-variable convention shared by all steps
    (kernel `ReferenceState` + `QuantityConvention`);
  * `EnthalpyStateFunction` — the state-function model of enthalpy: enthalpy depends only on the
    state, never on the path;
  * `Step` / `Step.deltaH` / `Step.reverse` — one thermochemical step under the shared
    convention, its enthalpy change and its reversal;
  * `StepPath` / `ProcessDecomposition` — a chain decomposition of a process into steps;
  * `ElementComposition` / `IsBalanced` — a balanced reaction (zero net atom change for every
    element);
  * `IsSignedConvention` — the IUPAC sign convention (reactant coefficients negative, product
    coefficients positive);
  * `scaleStoich` — multiplication of a balanced reaction equation by a factor;
  * `FormationModel` — the standard molar formation-enthalpy model (formation enthalpies are
    allowed to depend on temperature) together with its composition enthalpy, reaction step and
    standard reaction enthalpy;
  * `ReactionStep` / `ReactionStepPath` — a chain of reaction steps.

  Scope notes / 范围说明：本模块只引入理论卡陈述所需的对象。所有非平凡前提都作为显式字段或
  显式假设保留（共享约定、配平性、IUPAC 符号约定、正缩放因子），未隐藏在任何 typeclass 或
  固定模型中；相应投影与解包定理在 `Proofs.Derivation` 与 `Proofs.Assembly` 中给出。
-/

namespace HESS

open ChemLean.Kernel

/-! ## 共享约定 / Shared convention -/

/-- 各步共享的标准态与状态变量约定。
    A standard-state and state-variable convention shared by every step of one process.
    `stdState` is the kernel `ReferenceState` (temperature / pressure / concentration with their
    positivity proofs); `quantity` is the kernel `QuantityConvention` (symbol / unit / reference). -/
structure ThermoConvention where
  stdState : ReferenceState
  quantity : QuantityConvention

/-- 焓的状态函数模型：焓是状态的函数 `enthalpy : State → ℝ`，与路径无关。
    The state-function model of enthalpy: enthalpy is a function of the state only, hence
    independent of the path. The card's premise “enthalpy is a state function” is carried by this
    structure rather than derived. -/
structure EnthalpyStateFunction (State : Type*) where
  enthalpy : State → ℝ
  convention : ThermoConvention

/-! ## 单步与链式分解 / Single steps and chain decompositions -/

/-- 共享约定 `F` 下的一步热化学过程：初态、终态，以及该步声明采用的约定。
    One thermochemical step under the shared convention `F`. The field `convention_eq` forces the
    step's own declared convention to be the shared one, which is exactly the card's proviso
    “provided all steps refer to the same standard-state and state-variable conventions”. -/
structure Step (State : Type*) (F : EnthalpyStateFunction State) where
  initial : State
  final : State
  convention : ThermoConvention
  convention_eq : convention = F.convention

namespace Step

/-- 以共享约定 `F` 构造一步（约定字段由 `rfl` 见证）。
    Build a step under the shared convention `F`; the convention field is discharged by `rfl`. -/
def of {State : Type*} {F : EnthalpyStateFunction State} (i f : State) : Step State F where
  initial := i
  final := f
  convention := F.convention
  convention_eq := rfl

/-- 一步的焓变 `ΔH = H(终态) − H(初态)`。
    The enthalpy change of a step, `ΔH = H(final) − H(initial)`. -/
def deltaH {State : Type*} {F : EnthalpyStateFunction State} (s : Step State F) : ℝ :=
  F.enthalpy s.final - F.enthalpy s.initial

/-- 反转一步：交换初态与终态。
    Reverse a step by exchanging its initial and final states. -/
def reverse {State : Type*} {F : EnthalpyStateFunction State} (s : Step State F) : Step State F where
  initial := s.final
  final := s.initial
  convention := s.convention
  convention_eq := s.convention_eq

end Step

/-- 链式分解的归纳谓词：步表 `l` 从状态 `a` 走到状态 `b`，相邻两步首尾相接。
    Inductive predicate for chain decompositions: the step list `l` runs from state `a` to state
    `b`, with consecutive steps joined end-to-start. -/
inductive StepPath (State : Type*) (F : EnthalpyStateFunction State) :
    List (Step State F) → State → State → Prop
  | nil (s : State) : StepPath State F [] s s
  | cons (st : Step State F) {l : List (Step State F)} {a b : State} :
      st.initial = a → StepPath State F l st.final b → StepPath State F (st :: l) a b

/-- 一个过程被分解为若干步：步表、起止状态，以及它们确实首尾相接的证明。
    A process decomposed into steps: the step list, the start and stop states, and the proof that
    the steps really join up. -/
structure ProcessDecomposition (State : Type*) (F : EnthalpyStateFunction State) where
  steps : List (Step State F)
  start : State
  stop : State
  path : StepPath State F steps start stop

namespace ProcessDecomposition

/-- 过程的总焓变 `ΔH = H(终态) − H(初态)`。
    The total enthalpy change of the process, `ΔH = H(stop) − H(start)`. -/
def totalDeltaH {State : Type*} {F : EnthalpyStateFunction State}
    (P : ProcessDecomposition State F) : ℝ :=
  F.enthalpy P.stop - F.enthalpy P.start

/-- 各步焓变之和 `∑_k ΔH_k`。
    The sum of the steps' enthalpy changes, `∑_k ΔH_k`. -/
def stepSum {State : Type*} {F : EnthalpyStateFunction State}
    (P : ProcessDecomposition State F) : ℝ :=
  (P.steps.map Step.deltaH).sum

end ProcessDecomposition

/-! ## 配平与符号约定 / Balance and sign conventions -/

/-- 元素组成矩阵：`atoms i e` 是物种 `i` 中元素 `e` 的原子数。
    Element-composition matrix: `atoms i e` is the number of atoms of element `e` in species `i`. -/
structure ElementComposition (Species Element : Type*) where
  atoms : Species → Element → ℝ

/-- 配平反应：对每种元素，净原子数变化为零，即 `∑_i ν_i · atoms_i,e = 0`。
    A balanced reaction: for every element the net atom change vanishes, i.e.
    `∑_i ν_i · atoms_i,e = 0`. This is the card's “balanced reaction `∑_i ν_i A_i = 0`”. -/
def IsBalanced {Species Element : Type*} [Fintype Species]
    (comp : ElementComposition Species Element) (ν : ReactionStoichiometry Species) : Prop :=
  ∀ e : Element, ∑ i, ν.coeff i * comp.atoms i e = 0

/-- IUPAC 符号约定：反应物系数为负，产物系数为正，其余物种不参与反应。
    The IUPAC sign convention of the card: reactant coefficients are negative, product
    coefficients are positive, and every other species does not take part. -/
def IsSignedConvention {Species : Type*} (ν : ReactionStoichiometry Species)
    (reactants products : Species → Prop) : Prop :=
  (∀ i, reactants i → ν.coeff i < 0) ∧
  (∀ i, products i → 0 < ν.coeff i) ∧
  (∀ i, ¬ reactants i ∧ ¬ products i → ν.coeff i = 0)

/-- 把反应方程乘以因子 `c`（化学计量数逐个乘以 `c`）。
    Multiply a reaction equation by a factor `c` (each stoichiometric coefficient is scaled by `c`).
    The kernel provides `ReactionStoichiometry.reverse` and `.compose` but no scaling, so this is a
    local provisional definition recorded in `manifest.json.provisional_definitions`. -/
def scaleStoich {Species : Type*} (ν : ReactionStoichiometry Species) (c : ℝ) :
    ReactionStoichiometry Species where
  coeff := fun i => c * ν.coeff i
  convention := ν.convention

/-! ## 生成焓模型 / Formation-enthalpy model -/

/-- 标准摩尔生成焓模型。`ΔfH i T` 是物种 `i` 在温度 `T` 的标准摩尔生成焓；
    温度参数被显式保留，因此本模型**不**假设标准焓与温度无关。
    The standard molar formation-enthalpy model. `ΔfH i T` is the standard molar formation
    enthalpy of species `i` at temperature `T`; the temperature argument is kept explicit, so this
    model does **not** assume that standard enthalpies are temperature independent. -/
structure FormationModel (Species : Type*) where
  ΔfH : Species → ℝ → ℝ
  T : ℝ
  T_pos : 0 < T
  convention : ThermoConvention

namespace FormationModel

/-- 物种 `i` 在模型温度 `T` 的标准摩尔生成焓 `ΔH_{f,i}°`。
    The standard molar formation enthalpy `ΔH_{f,i}°` of species `i` at the model temperature `T`. -/
def standardFormationEnthalpy {Species : Type*} (M : FormationModel Species) (i : Species) : ℝ :=
  M.ΔfH i M.T

/-- 组成焓 `H(n) = ∑_i n_i · ΔH_{f,i}°`：状态函数的具体实现。
    The composition enthalpy `H(n) = ∑_i n_i · ΔH_{f,i}°`: the concrete state function. -/
def compositionEnthalpy {Species : Type*} [Fintype Species] (M : FormationModel Species)
    (n : Species → ℝ) : ℝ :=
  ∑ i, n i * M.standardFormationEnthalpy i

/-- 把 `FormationModel` 打包为通用的 `EnthalpyStateFunction`（状态 = 组成向量）。
    Package a `FormationModel` as a generic `EnthalpyStateFunction` (states are compositions). -/
def stateFunction {Species : Type*} [Fintype Species] (M : FormationModel Species) :
    EnthalpyStateFunction (Species → ℝ) where
  enthalpy := M.compositionEnthalpy
  convention := M.convention

/-- 以反应进度 `ξ` 推进的一步：初态 `n₀`，终态 `ν.amountAt n₀ ξ`。
    One reaction step advanced by extent of reaction `ξ`: initial composition `n₀`, final
    composition `ν.amountAt n₀ ξ` (kernel `ReactionStoichiometry.amountAt`). -/
def reactionStep {Species : Type*} [Fintype Species] (M : FormationModel Species)
    (ν : ReactionStoichiometry Species) (n₀ : Species → ℝ) (ξ : ℝ) :
    Step (Species → ℝ) M.stateFunction where
  initial := n₀
  final := ν.amountAt n₀ ξ
  convention := M.convention
  convention_eq := rfl

/-- 标准反应焓 `Δ_rH° = ∑_i ν_i · ΔH_{f,i}°`（每摩尔反应进度）。
    The standard reaction enthalpy `Δ_rH° = ∑_i ν_i · ΔH_{f,i}°` (per mole of reaction extent). -/
def standardReactionEnthalpy {Species : Type*} [Fintype Species] (M : FormationModel Species)
    (ν : ReactionStoichiometry Species) : ℝ :=
  ∑ i, ν.coeff i * M.standardFormationEnthalpy i

end FormationModel

/-! ## 反应步链 / Chains of reaction steps -/

/-- 一个反应步：反应方程 `ν` 与其起始组成 `n₀`（默认单位进度）。
    One reaction step: the reaction equation `ν` together with its starting composition `n₀`
    (unit extent of reaction). -/
structure ReactionStep (Species : Type*) [Fintype Species] (M : FormationModel Species) where
  ν : ReactionStoichiometry Species
  n₀ : Species → ℝ

/-- 反应步链：步表 `l` 从组成 `a` 走到组成 `b`，相邻两步首尾相接。
    A chain of reaction steps: the list `l` runs from composition `a` to composition `b`, with
    consecutive steps joined end-to-start. -/
inductive ReactionStepPath {Species : Type*} [Fintype Species] (M : FormationModel Species) :
    List (ReactionStep Species M) → (Species → ℝ) → (Species → ℝ) → Prop
  | nil (n : Species → ℝ) : ReactionStepPath M [] n n
  | cons (st : ReactionStep Species M) {l : List (ReactionStep Species M)}
      {a b : Species → ℝ} :
      st.n₀ = a →
      ReactionStepPath M l (st.ν.amountAt st.n₀ 1) b →
      ReactionStepPath M (st :: l) a b

/-! ## 量纲与 kernel 接口实例 / Dimensions and kernel interface instances -/

/-- 过程焓变的量纲：能量（`J`）。
    Dimension of a process enthalpy change: energy (`J`). -/
def processEnthalpyDimension : Dimension := Dimension.energy

/-- 标准摩尔反应焓的量纲：摩尔能量（`J·mol⁻¹`）。
    Dimension of a standard molar reaction enthalpy: molar energy (`J·mol⁻¹`). -/
def molarReactionEnthalpyDimension : Dimension := Dimension.molarEnergy

/-- 把 kernel 的 `ThermoState` 读作状态函数模型：焓取其 `H` 字段。
    Read the kernel `ThermoState` as a state-function model: enthalpy is its `H` field. -/
def thermoStateFunction (C : ThermoConvention) : EnthalpyStateFunction ThermoState where
  enthalpy := ThermoState.H
  convention := C

end HESS
