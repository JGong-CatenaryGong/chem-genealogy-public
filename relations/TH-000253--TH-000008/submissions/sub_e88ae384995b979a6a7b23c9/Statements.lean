/-
  Main declarations for the relation between TH-000253 (Nonadiabatic Crossing
  and Funnel Dynamics) and TH-000008 (Landau–Zener Transition).

  [English] `ChemRelation.Result` combines the two accepted formalizations on
  their shared linear-sweep Landau–Zener layer.  The per-attempt probabilities
  of the left theory are exactly the right theory's survival probabilities; the
  right main theorem and the left population-level summary hold at the same
  parameters; and the left funnel kinetics is the Poisson-thinning composition
  of the right adiabatic survival probability.  The boundary lemma isolates the
  zero-coupling endpoint `V = 0`, which the right model admits but where the
  left positivity theorem's hypothesis `γ > 0` fails.  The witness section
  instantiates the relation at the half-transition point, where all quantities
  are explicit rational numbers.

  [中文] `ChemRelation.Result` 在双方共享的线性扫掠 Landau–Zener 层上组合两条
  已接受形式化。左工件每次尝试概率恰好是右工件的存活概率；右主定理与左工件布居
  层面摘要在同一参数上成立；左工件漏斗动力学是右工件绝热存活概率的 Poisson 稀释
  组合。边界引理分离出零耦合端点 `V = 0`：右模型允许该端点，但左工件正性定理的
  假设 `γ > 0` 在此失效。见证一节在半跃迁点实例化本关系，此时所有量都是显式
  有理数。
-/
import Proofs

namespace ChemRelation

noncomputable section

/-- **Main declaration.**  For every right-hand Landau–Zener model `M` with
nonzero coupling and every positive attempt rate `ν`, the left per-attempt
probabilities, the right main theorem, and the left population-level summary are
composed as follows: the bridge premise holds; the left exponent equals the
right exponent; the left per-attempt reference-diabatic probability equals
`P_dia`; the left per-attempt selected passage probability equals `P_ad`; the
right sum rule and strict bounds hold; the left funnel hazard is `ν P_ad`, is
positive, and the mean first-passage time is `(ν P_ad)⁻¹`; the left continuous
survival function and its Poisson-thinning average both equal
`exp(-ν P_ad t)`; the mean number of attempts is `1/P_ad`;
after `n` attempts the left survival and cumulative passage probabilities are
`P_dia^n` and `1 - P_dia^n`; the hazard is strictly increasing in `ν`; and the
right strong-coupling limit composes to `k_f → ν`.

  **主声明。** 对每个耦合非零的右工件 Landau–Zener 模型 `M` 与每个正尝试速率
  `ν`，左工件每次尝试概率、右主定理与左工件布居层面摘要按如下方式复合：桥前提
  成立；左工件指数等于右工件指数；左工件每次尝试参考透热概率等于 `P_dia`；左工件
  每次尝试选定通过概率等于 `P_ad`；右工件求和规则与严格界成立；左工件漏斗风险率
  为 `ν P_ad` 且为正，平均首次通过时间为 `(ν P_ad)⁻¹`；左工件连续生存函数为
  `exp(-ν P_ad t)`；平均尝试次数为 `1/P_ad`；`n` 次尝试后左工件生存与累计通过
  概率分别为 `P_dia^n` 与 `1 - P_dia^n`；风险率关于 `ν` 严格递增；右工件强耦合
  极限复合为 `k_f → ν`。 -/
theorem Result (M : LZ.LandauZenerModel) (hV : M.V ≠ 0) (ν : ℝ) (hν : 0 < ν) :
    bridgePremise M ∧
    M.exponent = gammaOfModel M ∧
    M.diabaticSurvival = pdiaOfModel M ∧
    M.adiabaticSurvival = passageOfModel M ∧
    (M.diabaticSurvival + M.adiabaticSurvival = 1 ∧
      0 < M.diabaticSurvival ∧ M.diabaticSurvival < 1 ∧
      0 < M.adiabaticSurvival ∧ M.adiabaticSurvival < 1) ∧
    (hazardOfModel M ν = ν * M.adiabaticSurvival ∧
      0 < hazardOfModel M ν ∧
      meanTimeOfModel M ν = (ν * M.adiabaticSurvival)⁻¹ ∧
      (∀ t : ℝ, survivalTimeOfModel M ν t =
        Real.exp (-(ν * M.adiabaticSurvival) * t)) ∧
      (∀ t : ℝ, AIEDYN.poissonNoPassage ν (gammaOfModel M) t =
        Real.exp (-(ν * M.adiabaticSurvival) * t)) ∧
      meanAttemptsOfModel M = (M.adiabaticSurvival)⁻¹ ∧
      (∀ n : ℕ, survivalAfterOfModel M n = M.diabaticSurvival ^ n) ∧
      (∀ n : ℕ, AIEDYN.cumulativePassage (gammaOfModel M) n =
        1 - M.diabaticSurvival ^ n)) ∧
    (∀ ν₂ : ℝ, 0 < ν₂ → ν < ν₂ → hazardOfModel M ν < hazardOfModel M ν₂) ∧
    Filter.Tendsto
      (fun V : ℝ => AIEDYN.funnelHazard ν (AIEDYN.gammaOf V M.hbar M.α))
      Filter.atTop (nhds ν) :=
  result M hV ν hν

/-- **Zero-coupling boundary.**  At `V = 0` the right model is still admissible
and gives `P_dia = 1`, `P_ad = 0`; the left formulas give `γ = 0`,
`P_dia = 1`, `p = 0`, so the bridge identities still hold but the left
positivity premise `0 < p` (equivalently `γ > 0`) fails.  This endpoint is
permitted on the right and excluded from the left main summary by its
hypothesis `V ≠ 0`.

  **零耦合边界。** 在 `V = 0` 处右模型依然可容许并给出 `P_dia = 1`、
  `P_ad = 0`；左工件公式给出 `γ = 0`、`P_dia = 1`、`p = 0`，所以桥恒等式仍
  成立，但左工件的正性前提 `0 < p`（等价于 `γ > 0`）失效。该端点在右侧被允许，
  在左侧主摘要中由假设 `V ≠ 0` 排除。 -/
theorem zero_coupling_boundary (hbar alpha : ℝ) (halpha : |alpha| > 0)
    (hhbar : 0 < hbar) :
    bridgePremise (modelOf 0 hbar alpha halpha hhbar) ∧
    AIEDYN.gammaOf 0 hbar alpha = 0 ∧
    (modelOf 0 hbar alpha halpha hhbar).diabaticSurvival = 1 ∧
    (modelOf 0 hbar alpha halpha hhbar).adiabaticSurvival = 0 ∧
    AIEDYN.pdia (AIEDYN.gammaOf 0 hbar alpha) = 1 ∧
    AIEDYN.passageProb (AIEDYN.gammaOf 0 hbar alpha) = 0 ∧
    ¬ (0 < AIEDYN.passageProb (AIEDYN.gammaOf 0 hbar alpha)) := by
  have hgamma : AIEDYN.gammaOf 0 hbar alpha = 0 := by
    unfold AIEDYN.gammaOf
    norm_num
  have hpdia : AIEDYN.pdia (AIEDYN.gammaOf 0 hbar alpha) = 1 := by
    rw [hgamma]
    unfold AIEDYN.pdia
    norm_num
  have hpass : AIEDYN.passageProb (AIEDYN.gammaOf 0 hbar alpha) = 0 := by
    unfold AIEDYN.passageProb
    rw [hpdia]
    norm_num
  have hMdia : (modelOf 0 hbar alpha halpha hhbar).diabaticSurvival = 1 := by
    rw [diabaticSurvival_eq]
    simpa [pdiaOfModel, gammaOfModel, modelOf] using hpdia
  have hMad : (modelOf 0 hbar alpha halpha hhbar).adiabaticSurvival = 0 := by
    rw [adiabaticSurvival_eq]
    simpa [passageOfModel, gammaOfModel, modelOf] using hpass
  refine ⟨bridgePremise_holds _, hgamma, hMdia, hMad, hpdia, hpass, ?_⟩
  rw [hpass]
  norm_num

namespace Witness

/-- The coupling `√(log 2 / (2π))` that places the model at the half-transition
point `P_dia = 1/2` at `α = ℏ = 1`.

  在 `α = ℏ = 1` 处使模型处于半跃迁点 `P_dia = 1/2` 的耦合
  `√(log 2 / (2π))`。 -/
noncomputable def witnessV : ℝ := Real.sqrt (Real.log 2 / (2 * Real.pi))

theorem witnessV_nonneg : 0 ≤ witnessV := Real.sqrt_nonneg _

theorem witnessV_pos : 0 < witnessV := by
  unfold witnessV
  exact Real.sqrt_pos.mpr (div_pos (Real.log_pos (by norm_num)) (by positivity))

/-- A concrete right-hand Landau–Zener model at the half-transition point:
`V = √(log 2 / (2π))`, `α = 1`, `hbar = 1`.

  半跃迁点的具体右工件 Landau–Zener 模型：`V = √(log 2 / (2π))`、`α = 1`、
  `hbar = 1`。 -/
noncomputable def witnessModel : LZ.LandauZenerModel :=
  { V := witnessV, α := 1, hbar := 1, α_ne := by norm_num, hbar_pos := by norm_num }

theorem witnessModel_eq_halfModel : witnessModel = LZ.halfModel := by
  rfl

theorem witnessModel_V_ne_zero : witnessModel.V ≠ 0 := by
  show witnessV ≠ 0
  exact ne_of_gt witnessV_pos

theorem witness_diabatic : witnessModel.diabaticSurvival = 1 / 2 := by
  rw [witnessModel_eq_halfModel]
  exact LZ.halfModel_diabaticSurvival

theorem witness_adiabatic : witnessModel.adiabaticSurvival = 1 / 2 := by
  rw [witnessModel_eq_halfModel]
  exact LZ.halfModel_adiabaticSurvival

theorem witness_gamma : gammaOfModel witnessModel = Real.log 2 := by
  unfold gammaOfModel AIEDYN.gammaOf witnessModel witnessV
  have hnn : 0 ≤ Real.log 2 / (2 * Real.pi) :=
    div_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
  rw [Real.sq_sqrt hnn]
  field_simp [ne_of_gt Real.pi_pos]
  ring

theorem witness_pdia : pdiaOfModel witnessModel = 1 / 2 := by
  rw [← diabaticSurvival_eq]
  exact witness_diabatic

theorem witness_passage : passageOfModel witnessModel = 1 / 2 := by
  rw [← adiabaticSurvival_eq]
  exact witness_adiabatic

theorem witness_hazard : hazardOfModel witnessModel 2 = 1 := by
  rw [funnelHazard_eq, witness_adiabatic]
  norm_num

theorem witness_meanTime : meanTimeOfModel witnessModel 2 = 1 := by
  rw [meanTime_eq, witness_adiabatic]
  norm_num

theorem witness_meanAttempts : meanAttemptsOfModel witnessModel = 2 := by
  rw [meanAttempts_eq witnessModel witnessModel_V_ne_zero, witness_adiabatic]
  norm_num

theorem witness_survivalAfter (n : ℕ) :
    survivalAfterOfModel witnessModel n = (1 / 2 : ℝ) ^ n := by
  rw [survivalAfter_eq witnessModel n, witness_diabatic]

theorem witness_cumulative (n : ℕ) :
    AIEDYN.cumulativePassage (gammaOfModel witnessModel) n =
      1 - (1 / 2 : ℝ) ^ n := by
  rw [cumulativePassage_eq witnessModel n, witness_diabatic]

/-- **Non-empty concrete witness.**  At the half-transition model `witnessModel`
and attempt rate `ν = 2`, the relation's key quantities take the explicit
values: `γ = log 2`, `P_dia = P_ad = 1/2`, `k_f = 1`, `τ_f = 1`, mean attempts
`= 2`, and after `n` attempts `S_n = (1/2)^n`, cumulative passage
`= 1 - (1/2)^n`.  The bridge premise holds and the witness model is admissible.

  **非空具体见证。** 在半跃迁模型 `witnessModel` 与尝试速率 `ν = 2` 处，本关系的
  关键量取显式值：`γ = log 2`、`P_dia = P_ad = 1/2`、`k_f = 1`、`τ_f = 1`、
  平均尝试次数 `= 2`，且 `n` 次尝试后 `S_n = (1/2)^n`、累计通过
  `= 1 - (1/2)^n`。桥前提成立，见证模型可容许。 -/
theorem witness_Result :
    bridgePremise witnessModel ∧
    gammaOfModel witnessModel = Real.log 2 ∧
    witnessModel.diabaticSurvival = 1 / 2 ∧
    witnessModel.adiabaticSurvival = 1 / 2 ∧
    pdiaOfModel witnessModel = 1 / 2 ∧
    passageOfModel witnessModel = 1 / 2 ∧
    hazardOfModel witnessModel 2 = 1 ∧
    meanTimeOfModel witnessModel 2 = 1 ∧
    meanAttemptsOfModel witnessModel = 2 ∧
    (∀ n : ℕ, survivalAfterOfModel witnessModel n = (1 / 2 : ℝ) ^ n) ∧
    (∀ n : ℕ, AIEDYN.cumulativePassage (gammaOfModel witnessModel) n =
      1 - (1 / 2 : ℝ) ^ n) := by
  refine ⟨bridgePremise_holds witnessModel, witness_gamma, witness_diabatic,
    witness_adiabatic, witness_pdia, witness_passage, witness_hazard,
    witness_meanTime, witness_meanAttempts, fun n => witness_survivalAfter n,
    fun n => witness_cumulative n⟩

end Witness

end

end ChemRelation
