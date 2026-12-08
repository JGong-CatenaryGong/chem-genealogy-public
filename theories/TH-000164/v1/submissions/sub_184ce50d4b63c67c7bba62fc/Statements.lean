import Proofs

/-!
  Theory TH-000164 — Hess's Law and Additivity of Reaction Enthalpy
  (Hess 定律与反应焓加和性)
  Statements module / 陈述模块.

  【中文】本模块把理论卡的陈述打包为命题，并给出主定理：
  * `HessStatement` — 状态函数层面的打包命题（各步焓变之和等于总焓变；反转一步使其焓变变号；
    各步采用同一个共享约定）；
  * `hess_main` — 主定理（`primary_declaration`）；
  * `hess_steps_not_a_mechanism_claim` — 卡片末句的形式内容：总焓变与所选步骤无关；
  * `hess_formation_sum` — 配平且满足 IUPAC 符号约定的反应满足
    `Δ_rH° = ∑_i ν_i ΔH_{f,i}°`；
  * `hess_scale_of_positive_factor` — 把配平反应方程乘以正因子，其焓变乘以相同因子，且仍配平；
  * `hess_reverse_step` — 反转一步改变其焓变符号；
  * `hess_reaction_chain` — 反应步链的 Hess 加和性。

  [English] This module packages the Theory Card statements as propositions and proves the main
  theorems:
  * `HessStatement` — the packaged state-function-level proposition (the sum of the step
    enthalpy changes equals the total enthalpy change; reversing a step changes the sign of its
    enthalpy change; every step uses the same shared convention);
  * `hess_main` — the main theorem (`primary_declaration`);
  * `hess_steps_not_a_mechanism_claim` — the formal content of the card's last sentence: the total
    enthalpy change does not depend on the chosen steps;
  * `hess_formation_sum` — a balanced reaction satisfying the IUPAC sign convention satisfies
    `Δ_rH° = ∑_i ν_i ΔH_{f,i}°`;
  * `hess_scale_of_positive_factor` — multiplying a balanced reaction equation by a positive
    factor multiplies its enthalpy change by that factor and keeps it balanced;
  * `hess_reverse_step` — reversing a step changes the sign of its enthalpy change;
  * `hess_reaction_chain` — Hess additivity for a chain of reaction steps.
-/

namespace HESS

open ChemLean.Kernel

/-! ## 状态函数层面 / State-function level -/

/-- 理论卡陈述的打包命题（状态函数层面）：
    (1) `ΔH = ∑_k ΔH_k`；(2) 反转某步改变其焓变符号；
    (3) 各步采用相同标准态与状态变量约定。
    The packaged Theory Card statement at the state-function level:
    (1) `ΔH = ∑_k ΔH_k`; (2) reversing a step changes the sign of its enthalpy change;
    (3) all steps use the same standard-state and state-variable convention. -/
def HessStatement {State : Type*} {F : EnthalpyStateFunction State}
    (P : ProcessDecomposition State F) : Prop :=
  (P.stepSum = P.totalDeltaH) ∧
  (∀ s ∈ P.steps, s.reverse.deltaH = - s.deltaH) ∧
  (∀ s ∈ P.steps, s.convention = F.convention)

/-- 主定理（`primary_declaration`）：Hess 定律的状态函数加和性及其两条伴随陈述。
    The main theorem (`primary_declaration`): Hess's law as state-function additivity together
    with its two accompanying statements. -/
theorem hess_main {State : Type*} {F : EnthalpyStateFunction State}
    (P : ProcessDecomposition State F) : HessStatement P :=
  ⟨P.stepSum_eq_totalDeltaH,
   fun s _ => s.reverse_deltaH,
   P.steps_share_convention⟩

/-- 卡片末句的形式内容：这些恒等式不携带“实际反应按所选步骤进行”的信息——
    起止状态相同的任意两个分解，其各步焓变之和与总焓变都相同。
    The formal content of the card's last sentence: these identities carry no information that the
    process actually follows the chosen steps — any two decompositions with the same start and
    stop states have the same step sum and the same total enthalpy change. -/
theorem hess_steps_not_a_mechanism_claim {State : Type*} {F : EnthalpyStateFunction State}
    (P₁ P₂ : ProcessDecomposition State F)
    (hs : P₁.start = P₂.start) (he : P₁.stop = P₂.stop) :
    P₁.stepSum = P₂.stepSum ∧ P₁.totalDeltaH = P₂.totalDeltaH :=
  ⟨hess_path_independent P₁ P₂ hs he, totalDeltaH_eq_of_same_endpoints P₁ P₂ hs he⟩

/-! ## 反应层面 / Reaction level -/

/-- 配平且满足 IUPAC 符号约定的反应，其单位进度反应步的焓变就是标准反应焓
    `Δ_rH° = ∑_i ν_i ΔH_{f,i}°`。
    For a balanced reaction satisfying the IUPAC sign convention, the enthalpy change of the
    unit-extent reaction step is the standard reaction enthalpy
    `Δ_rH° = ∑_i ν_i ΔH_{f,i}°`. -/
theorem hess_formation_sum {Species Element : Type*} [Fintype Species]
    (M : FormationModel Species) (comp : ElementComposition Species Element)
    (ν : ReactionStoichiometry Species) (reactants products : Species → Prop)
    (_hbal : IsBalanced comp ν) (_hsign : IsSignedConvention ν reactants products)
    (n₀ : Species → ℝ) :
    (M.reactionStep ν n₀ 1).deltaH = M.standardReactionEnthalpy ν :=
  M.reactionStep_deltaH_one ν n₀

/-- 标准反应焓按定义就是化学计量加权和 `∑_i ν_i ΔH_{f,i}°`。
    By definition the standard reaction enthalpy is the stoichiometric weighted sum
    `∑_i ν_i ΔH_{f,i}°`. -/
theorem standardReactionEnthalpy_eq_sum {Species : Type*} [Fintype Species]
    (M : FormationModel Species) (ν : ReactionStoichiometry Species) :
    M.standardReactionEnthalpy ν = ∑ i, ν.coeff i * M.standardFormationEnthalpy i := rfl

/-- 把配平反应方程乘以正因子 `c`，其焓变乘以 `c`，且结果仍配平。
    Multiplying a balanced reaction equation by a positive factor `c` multiplies its enthalpy
    change by `c` and keeps the equation balanced. -/
theorem hess_scale_of_positive_factor {Species Element : Type*} [Fintype Species]
    (M : FormationModel Species) (comp : ElementComposition Species Element)
    (ν : ReactionStoichiometry Species) (hbal : IsBalanced comp ν)
    (n₀ : Species → ℝ) (c : ℝ) (_hc : 0 < c) :
    IsBalanced comp (scaleStoich ν c) ∧
    (M.reactionStep (scaleStoich ν c) n₀ 1).deltaH =
      c * (M.reactionStep ν n₀ 1).deltaH :=
  ⟨IsBalanced.scale comp ν hbal c, M.reactionStep_deltaH_scale ν n₀ c⟩

/-- 反转一步改变其焓变符号；用反转后的反应方程从终态走回初态亦然。
    Reversing a step changes the sign of its enthalpy change; so does running the reversed
    reaction equation from the final composition back to the initial one. -/
theorem hess_reverse_step {Species : Type*} [Fintype Species]
    (M : FormationModel Species) (ν : ReactionStoichiometry Species)
    (n₀ : Species → ℝ) (ξ : ℝ) :
    (M.reactionStep ν n₀ ξ).reverse.deltaH = - (M.reactionStep ν n₀ ξ).deltaH ∧
    (M.reactionStep ν.reverse (ν.amountAt n₀ ξ) ξ).deltaH =
      - (M.reactionStep ν n₀ ξ).deltaH :=
  ⟨M.reactionStep_reverse_deltaH ν n₀ ξ, M.reactionStep_reverse_returns ν n₀ ξ⟩

/-- 反应步链的 Hess 加和性：`H(b) − H(a) = ∑_k Δ_rH°_k`。
    Hess additivity for a chain of reaction steps: `H(b) − H(a) = ∑_k Δ_rH°_k`. -/
theorem hess_reaction_chain {Species : Type*} [Fintype Species]
    (M : FormationModel Species) {l : List (ReactionStep Species M)}
    {a b : Species → ℝ} (p : ReactionStepPath M l a b) :
    M.compositionEnthalpy b - M.compositionEnthalpy a =
      (l.map (fun st => M.standardReactionEnthalpy st.ν)).sum :=
  hess_reaction_assembly M p

/-- 相继两步的焓变之和等于合成反应的焓变。
    The sum of the enthalpy changes of two consecutive steps equals the enthalpy change of the
    composed reaction. -/
theorem hess_compose_two_steps {Species : Type*} [Fintype Species]
    (M : FormationModel Species) (ν₁ ν₂ : ReactionStoichiometry Species)
    (n₀ : Species → ℝ) :
    (M.reactionStep ν₁ n₀ 1).deltaH +
      (M.reactionStep ν₂ (ν₁.amountAt n₀ 1) 1).deltaH =
      (M.reactionStep (ν₁.compose ν₂) n₀ 1).deltaH :=
  M.reactionStep_deltaH_compose ν₁ ν₂ n₀

end HESS
