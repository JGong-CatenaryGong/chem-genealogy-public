import Proofs.Derivation

/-!
  Theory TH-000164 — Hess's Law and Additivity of Reaction Enthalpy
  (Hess 定律与反应焓加和性)
  `Proofs.Assembly` — 反应层面的组装 / reaction-level assembly.

  【中文】本模块在生成焓模型 `FormationModel` 上证明：
  * `FormationModel.reactionStep_deltaH` — 以反应进度 `ξ` 推进的一步的焓变等于
    `ξ · ∑_i ν_i ΔH_{f,i}°`；
  * `FormationModel.reactionStep_deltaH_one` — 单位进度时 `Δ_rH° = ∑_i ν_i ΔH_{f,i}°`；
  * `FormationModel.reactionStep_deltaH_scale` — 把配平反应方程乘以因子 `c` 使其焓变乘以 `c`；
  * `FormationModel.reactionStep_reverse_deltaH` / `reactionStep_reverse_returns` —
    反转一步使其焓变变号，且以反转后的反应方程走回初态；
  * `FormationModel.reactionStep_deltaH_compose` — 相继两步的焓变之和等于合成反应的焓变；
  * `IsBalanced.reverse` / `IsBalanced.compose` / `IsBalanced.scale` —
    反转、合成、缩放都保持配平性；
  * `ReactionStepPath.stepPath` / `ReactionStepPath.toProcessDecomposition` /
    `hess_reaction_assembly` — 把反应步链实例化为通用分解，并得到
    `H(b) − H(a) = ∑_k Δ_rH°_k`。

  [English] On the formation-enthalpy model `FormationModel` this module proves:
  * `FormationModel.reactionStep_deltaH` — the enthalpy change of a step advanced by extent
    `ξ` equals `ξ · ∑_i ν_i ΔH_{f,i}°`;
  * `FormationModel.reactionStep_deltaH_one` — at unit extent, `Δ_rH° = ∑_i ν_i ΔH_{f,i}°`;
  * `FormationModel.reactionStep_deltaH_scale` — multiplying a balanced reaction equation by a
    factor `c` multiplies its enthalpy change by `c`;
  * `FormationModel.reactionStep_reverse_deltaH` / `reactionStep_reverse_returns` — reversing a
    step changes the sign of its enthalpy change, and the reversed reaction equation walks back to
    the initial composition;
  * `FormationModel.reactionStep_deltaH_compose` — the sum of the enthalpy changes of two
    consecutive steps equals the enthalpy change of the composed reaction;
  * `IsBalanced.reverse` / `IsBalanced.compose` / `IsBalanced.scale` — reversal, composition
    and scaling all preserve balance;
  * `ReactionStepPath.stepPath` / `ReactionStepPath.toProcessDecomposition` /
    `hess_reaction_assembly` — instantiate a reaction-step chain as a generic decomposition and
    obtain `H(b) − H(a) = ∑_k Δ_rH°_k`.
-/

namespace HESS

open ChemLean.Kernel

/-! ## 反应步的焓变、缩放、反转与合成 / Reaction-step enthalpy change, scaling, reversal
    and composition -/

namespace FormationModel

/-- 以反应进度 `ξ` 推进的一步，其焓变等于 `ξ · ∑_i ν_i ΔH_{f,i}°`。
    The enthalpy change of a step advanced by extent `ξ` equals `ξ · ∑_i ν_i ΔH_{f,i}°`.
    Proved by distributing the finite sum, not by unfolding. -/
theorem reactionStep_deltaH {Species : Type*} [Fintype Species]
    (M : FormationModel Species) (ν : ReactionStoichiometry Species)
    (n₀ : Species → ℝ) (ξ : ℝ) :
    (M.reactionStep ν n₀ ξ).deltaH = ξ * M.standardReactionEnthalpy ν := by
  simp only [FormationModel.reactionStep, FormationModel.stateFunction, Step.deltaH,
    FormationModel.compositionEnthalpy, FormationModel.standardReactionEnthalpy,
    ReactionStoichiometry.amountAt]
  have h : ∀ i, (n₀ i + ν.coeff i * ξ) * M.standardFormationEnthalpy i =
      n₀ i * M.standardFormationEnthalpy i +
        ξ * (ν.coeff i * M.standardFormationEnthalpy i) := by
    intro i
    ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- 单位反应进度下，反应步的焓变就是标准反应焓：`Δ_rH° = ∑_i ν_i ΔH_{f,i}°`。
    At unit extent of reaction the enthalpy change of the step is the standard reaction enthalpy:
    `Δ_rH° = ∑_i ν_i ΔH_{f,i}°`. -/
theorem reactionStep_deltaH_one {Species : Type*} [Fintype Species]
    (M : FormationModel Species) (ν : ReactionStoichiometry Species) (n₀ : Species → ℝ) :
    (M.reactionStep ν n₀ 1).deltaH = M.standardReactionEnthalpy ν := by
  rw [M.reactionStep_deltaH]
  ring

/-- 把反应方程乘以因子 `c` 使其焓变乘以 `c`。
    Multiplying a reaction equation by a factor `c` multiplies its enthalpy change by `c`. -/
theorem reactionStep_deltaH_scale {Species : Type*} [Fintype Species]
    (M : FormationModel Species) (ν : ReactionStoichiometry Species)
    (n₀ : Species → ℝ) (c : ℝ) :
    (M.reactionStep (scaleStoich ν c) n₀ 1).deltaH =
      c * (M.reactionStep ν n₀ 1).deltaH := by
  rw [M.reactionStep_deltaH_one, M.reactionStep_deltaH_one]
  simp only [FormationModel.standardReactionEnthalpy, scaleStoich]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- 反转一步使其焓变变号（反应步的特例）。
    Reversing a step changes the sign of its enthalpy change (specialised to reaction steps). -/
theorem reactionStep_reverse_deltaH {Species : Type*} [Fintype Species]
    (M : FormationModel Species) (ν : ReactionStoichiometry Species)
    (n₀ : Species → ℝ) (ξ : ℝ) :
    (M.reactionStep ν n₀ ξ).reverse.deltaH = - (M.reactionStep ν n₀ ξ).deltaH :=
  Step.reverse_deltaH _

/-- 以反转后的反应方程从终态走回初态，焓变恰为原步的相反数。
    Running the reversed reaction equation from the final composition back to the initial one
    gives exactly the negative of the original step's enthalpy change. -/
theorem reactionStep_reverse_returns {Species : Type*} [Fintype Species]
    (M : FormationModel Species) (ν : ReactionStoichiometry Species)
    (n₀ : Species → ℝ) (ξ : ℝ) :
    (M.reactionStep ν.reverse (ν.amountAt n₀ ξ) ξ).deltaH =
      - (M.reactionStep ν n₀ ξ).deltaH := by
  have hback : ν.reverse.amountAt (ν.amountAt n₀ ξ) ξ = n₀ := by
    funext i
    simp only [ReactionStoichiometry.reverse, ReactionStoichiometry.amountAt]
    ring
  simp only [FormationModel.reactionStep, FormationModel.stateFunction, Step.deltaH]
  rw [hback]
  ring

/-- 相继两步的焓变之和等于合成反应的焓变（反应层面的 Hess 加和性）。
    The sum of the enthalpy changes of two consecutive steps equals the enthalpy change of the
    composed reaction (reaction-level Hess additivity). -/
theorem reactionStep_deltaH_compose {Species : Type*} [Fintype Species]
    (M : FormationModel Species) (ν₁ ν₂ : ReactionStoichiometry Species)
    (n₀ : Species → ℝ) :
    (M.reactionStep ν₁ n₀ 1).deltaH +
      (M.reactionStep ν₂ (ν₁.amountAt n₀ 1) 1).deltaH =
      (M.reactionStep (ν₁.compose ν₂) n₀ 1).deltaH := by
  rw [M.reactionStep_deltaH_one, M.reactionStep_deltaH_one, M.reactionStep_deltaH_one]
  simp only [FormationModel.standardReactionEnthalpy, ReactionStoichiometry.compose]
  have h : ∀ i, (ν₁.coeff i + ν₂.coeff i) * M.standardFormationEnthalpy i =
      ν₁.coeff i * M.standardFormationEnthalpy i +
        ν₂.coeff i * M.standardFormationEnthalpy i := by
    intro i
    ring
  simp_rw [h]
  rw [Finset.sum_add_distrib]

end FormationModel

/-! ## 配平性的保持 / Preservation of balance -/

namespace IsBalanced

/-- 配平反应方程乘以因子后仍配平。
    A balanced reaction equation stays balanced after multiplication by a factor. -/
theorem scale {Species Element : Type*} [Fintype Species]
    (comp : ElementComposition Species Element) (ν : ReactionStoichiometry Species)
    (h : IsBalanced comp ν) (c : ℝ) : IsBalanced comp (scaleStoich ν c) := by
  intro e
  have h1 : ∑ i, (c * ν.coeff i) * comp.atoms i e =
      c * ∑ i, ν.coeff i * comp.atoms i e := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [scaleStoich]
  rw [h1, h e, mul_zero]

/-- 配平反应反转后仍配平。
    A balanced reaction stays balanced after reversal. -/
theorem reverse {Species Element : Type*} [Fintype Species]
    (comp : ElementComposition Species Element) (ν : ReactionStoichiometry Species)
    (h : IsBalanced comp ν) : IsBalanced comp ν.reverse := by
  intro e
  have h1 : ∑ i, (-ν.coeff i) * comp.atoms i e =
      - ∑ i, ν.coeff i * comp.atoms i e := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [ReactionStoichiometry.reverse]
  rw [h1, h e, neg_zero]

/-- 两个配平反应的合成仍配平。
    The composition of two balanced reactions is balanced. -/
theorem compose {Species Element : Type*} [Fintype Species]
    (comp : ElementComposition Species Element) (ν₁ ν₂ : ReactionStoichiometry Species)
    (h₁ : IsBalanced comp ν₁) (h₂ : IsBalanced comp ν₂) :
    IsBalanced comp (ν₁.compose ν₂) := by
  intro e
  have h : ∀ i, (ν₁.coeff i + ν₂.coeff i) * comp.atoms i e =
      ν₁.coeff i * comp.atoms i e + ν₂.coeff i * comp.atoms i e := by
    intro i
    ring
  simp only [ReactionStoichiometry.compose]
  simp_rw [h]
  rw [Finset.sum_add_distrib, h₁ e, h₂ e, add_zero]

end IsBalanced

/-! ## 反应步链的实例化 / Instantiating a reaction-step chain -/

namespace ReactionStepPath

/-- 把反应步链逐步翻译成通用的 `StepPath`。
    Translate a reaction-step chain step by step into a generic `StepPath`. -/
theorem stepPath {Species : Type*} [Fintype Species]
    (M : FormationModel Species) {l : List (ReactionStep Species M)}
    {a b : Species → ℝ} (p : ReactionStepPath M l a b) :
    StepPath (Species → ℝ) M.stateFunction
      (l.map (fun st => M.reactionStep st.ν st.n₀ 1)) a b := by
  induction p with
  | nil n => exact StepPath.nil n
  | cons st h1 _ ih => exact StepPath.cons _ h1 ih

/-- 把反应步链实例化为通用的 `ProcessDecomposition`（结构承载假设的解包 / 实例化定理）。
    Instantiate a reaction-step chain as a generic `ProcessDecomposition` (the unpacking /
    instantiation theorem for the assumptions carried by the structure). -/
def toProcessDecomposition {Species : Type*} [Fintype Species]
    (M : FormationModel Species) {l : List (ReactionStep Species M)}
    {a b : Species → ℝ} (p : ReactionStepPath M l a b) :
    ProcessDecomposition (Species → ℝ) M.stateFunction where
  steps := l.map (fun st => M.reactionStep st.ν st.n₀ 1)
  start := a
  stop := b
  path := p.stepPath M

end ReactionStepPath

/-- 反应步链的 Hess 加和性：`H(b) − H(a) = ∑_k Δ_rH°_k`，其中每一步取单位反应进度。
    Hess additivity for a chain of reaction steps: `H(b) − H(a) = ∑_k Δ_rH°_k`, each step taken
    at unit extent of reaction. Proved by instantiating the generic telescoping theorem. -/
theorem hess_reaction_assembly {Species : Type*} [Fintype Species]
    (M : FormationModel Species) {l : List (ReactionStep Species M)}
    {a b : Species → ℝ} (p : ReactionStepPath M l a b) :
    M.compositionEnthalpy b - M.compositionEnthalpy a =
      (l.map (fun st => M.standardReactionEnthalpy st.ν)).sum := by
  have hgen := (p.toProcessDecomposition M).stepSum_eq_totalDeltaH
  unfold ProcessDecomposition.stepSum ProcessDecomposition.totalDeltaH at hgen
  simp only [ReactionStepPath.toProcessDecomposition, FormationModel.stateFunction] at hgen
  have hsum :
      (List.map Step.deltaH (l.map (fun st => M.reactionStep st.ν st.n₀ 1))).sum =
        (l.map (fun st => M.standardReactionEnthalpy st.ν)).sum := by
    rw [List.map_map]
    have hfun :
        (Step.deltaH ∘ fun st : ReactionStep Species M => M.reactionStep st.ν st.n₀ 1) =
          (fun st : ReactionStep Species M => M.standardReactionEnthalpy st.ν) := by
      funext st
      exact M.reactionStep_deltaH_one st.ν st.n₀
    rw [hfun]
  exact hgen.symm.trans hsum

end HESS
