import Definitions

/-!
  Theory TH-000164 — Hess's Law and Additivity of Reaction Enthalpy
  (Hess 定律与反应焓加和性)
  `Proofs.Derivation` — 状态函数层面的伸缩求和与反转 / state-function telescoping and reversal.

  【中文】本模块在通用状态函数模型 `EnthalpyStateFunction` 上证明：
  * `hess_telescoping` — 对任意首尾相接的步表 `l`，有
    `H(b) − H(a) = ∑_k ΔH_k`（对 `StepPath` 归纳）；
  * `ProcessDecomposition.stepSum_eq_totalDeltaH` — 链式分解的各步焓变之和等于总焓变
    `ΔH = ∑_k ΔH_k`；
  * `hess_path_independent` — 起止状态相同的任意两个分解，其各步焓变之和相等
    （这正是理论卡末句“不证明实际反应按所选步骤进行”的形式内容：总焓变与所选路径无关）；
  * `Step.reverse_deltaH` — 反转一步使其焓变变号；
  * `ProcessDecomposition.steps_share_convention` — 分解中的每一步都采用同一个共享约定。

  [English] On the generic state-function model `EnthalpyStateFunction` this module proves:
  * `hess_telescoping` — for any end-to-start list of steps `l`,
    `H(b) − H(a) = ∑_k ΔH_k` (by induction on `StepPath`);
  * `ProcessDecomposition.stepSum_eq_totalDeltaH` — the sum of the step enthalpy changes of a
    chain decomposition equals the total enthalpy change, `ΔH = ∑_k ΔH_k`;
  * `hess_path_independent` — any two decompositions with the same start and stop states have
    equal sums of step enthalpy changes (this is the formal content of the card's last sentence:
    the total enthalpy change does not depend on the chosen steps);
  * `Step.reverse_deltaH` — reversing a step changes the sign of its enthalpy change;
  * `ProcessDecomposition.steps_share_convention` — every step of a decomposition uses the same
    shared convention.
-/

namespace HESS

open ChemLean.Kernel

/-! ## 伸缩求和 / Telescoping sum -/

/-- 状态函数层面的 Hess 伸缩求和：首尾相接的步表 `l` 从 `a` 走到 `b`，则
    `H(b) − H(a) = ∑_k ΔH_k`。证明对 `StepPath` 归纳，不是定义展开。
    State-function Hess telescoping: if the end-to-start step list `l` runs from `a` to `b`,
    then `H(b) − H(a) = ∑_k ΔH_k`. Proved by induction on `StepPath`, not by unfolding. -/
theorem hess_telescoping {State : Type*} {F : EnthalpyStateFunction State}
    {l : List (Step State F)} {a b : State} (p : StepPath State F l a b) :
    F.enthalpy b - F.enthalpy a = (l.map Step.deltaH).sum := by
  induction p with
  | nil s =>
    simp
  | cons st h1 _ ih =>
    rw [List.map_cons, List.sum_cons]
    simp only [Step.deltaH] at ih ⊢
    rw [h1]
    linarith

namespace ProcessDecomposition

/-- 链式分解的各步焓变之和等于过程的总焓变：`ΔH = ∑_k ΔH_k`。
    The sum of the step enthalpy changes of a chain decomposition equals the total enthalpy
    change of the process: `ΔH = ∑_k ΔH_k`. -/
theorem stepSum_eq_totalDeltaH {State : Type*} {F : EnthalpyStateFunction State}
    (P : ProcessDecomposition State F) : P.stepSum = P.totalDeltaH := by
  unfold ProcessDecomposition.stepSum ProcessDecomposition.totalDeltaH
  exact (hess_telescoping P.path).symm

/-- 分解中的每一步都采用同一个共享约定（理论卡“在各步采用相同标准态和状态变量约定”的解包定理）。
    Every step of a decomposition uses the same shared convention (the unpacking theorem for the
    card's proviso “provided all steps refer to the same standard-state and state-variable
    conventions”). -/
theorem steps_share_convention {State : Type*} {F : EnthalpyStateFunction State}
    (P : ProcessDecomposition State F) : ∀ s ∈ P.steps, s.convention = F.convention := by
  intro s _
  exact s.convention_eq

end ProcessDecomposition

/-- 路径无关性：起止状态相同的任意两个分解，其各步焓变之和相等。
    Path independence: any two decompositions with the same start and stop states have equal sums
    of step enthalpy changes. The bookkeeping identity therefore carries no information about
    which steps the process actually follows. -/
theorem hess_path_independent {State : Type*} {F : EnthalpyStateFunction State}
    (P₁ P₂ : ProcessDecomposition State F)
    (hs : P₁.start = P₂.start) (he : P₁.stop = P₂.stop) : P₁.stepSum = P₂.stepSum := by
  rw [P₁.stepSum_eq_totalDeltaH, P₂.stepSum_eq_totalDeltaH]
  simp [ProcessDecomposition.totalDeltaH, hs, he]

/-- 路径无关性的推论：总焓变本身也只依赖起止状态。
    Corollary of path independence: the total enthalpy change itself depends only on the start and
    stop states. -/
theorem totalDeltaH_eq_of_same_endpoints {State : Type*} {F : EnthalpyStateFunction State}
    (P₁ P₂ : ProcessDecomposition State F)
    (hs : P₁.start = P₂.start) (he : P₁.stop = P₂.stop) :
    P₁.totalDeltaH = P₂.totalDeltaH := by
  simp [ProcessDecomposition.totalDeltaH, hs, he]

/-! ## 反转 / Reversal -/

namespace Step

/-- 反转一步使其焓变变号：`ΔH(反步) = −ΔH(步)`。
    Reversing a step changes the sign of its enthalpy change: `ΔH(reverse) = −ΔH(step)`. -/
theorem reverse_deltaH {State : Type*} {F : EnthalpyStateFunction State}
    (s : Step State F) : s.reverse.deltaH = - s.deltaH := by
  simp only [Step.reverse, Step.deltaH]
  ring

/-- 反转再反转回到原步（结构层面）。
    Reversing twice returns the original step (at the structure level). -/
theorem reverse_reverse {State : Type*} {F : EnthalpyStateFunction State}
    (s : Step State F) : s.reverse.reverse = s := by
  cases s
  rfl

/-- 反转保持该步的约定。
    Reversal preserves the convention of the step. -/
theorem reverse_convention {State : Type*} {F : EnthalpyStateFunction State}
    (s : Step State F) : s.reverse.convention = s.convention := rfl

end Step

end HESS
