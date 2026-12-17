/-
  Proofs for the relation between TH-000253 (Nonadiabatic Crossing and Funnel
  Dynamics) and TH-000008 (Landau–Zener Transition).

  [English] The proofs show that the left-hand Landau–Zener layer is the right
  Landau–Zener model under the parameter dictionary, that the left per-attempt
  probabilities equal the right survival probabilities, and that the left funnel
  kinetics is the Poisson-thinning composition of the right adiabatic survival
  probability.  The right-hand monotonicity and strong-coupling limit are
  composed with the left-hand hazard and mean first-passage time.

  [中文] 证明表明：在参数字典下左工件 Landau–Zener 层就是右工件的 Landau–Zener
  模型；左工件每次尝试的概率等于右工件存活概率；左工件漏斗动力学是右工件绝热存活
  概率经 Poisson 稀释的条件组合。右工件的单调性与强耦合极限也与左工件风险率和
  平均首次通过时间复合。
-/
import Definitions

namespace ChemRelation

noncomputable section

/-! ## Core probability dictionary -/

/-- The left Landau–Zener exponent evaluated on a right model is the right
Landau–Zener exponent.

  右模型上的左 Landau–Zener 指数就是右 Landau–Zener 指数。 -/
theorem exponent_eq (M : LZ.LandauZenerModel) :
    M.exponent = gammaOfModel M := by
  rfl

/-- The left per-attempt reference-diabatic probability equals the right
diabatic survival probability.

  左工件每次尝试的参考透热概率等于右工件的透热存活概率。 -/
theorem diabaticSurvival_eq (M : LZ.LandauZenerModel) :
    M.diabaticSurvival = pdiaOfModel M := by
  unfold LZ.LandauZenerModel.diabaticSurvival pdiaOfModel AIEDYN.pdia gammaOfModel
  rw [show M.exponent = AIEDYN.gammaOf M.V M.hbar M.α from rfl]

/-- The left per-attempt selected funnel-passage probability equals the right
adiabatic survival probability.

  左工件每次尝试的选定漏斗通过概率等于右工件的绝热存活概率。 -/
theorem adiabaticSurvival_eq (M : LZ.LandauZenerModel) :
    M.adiabaticSurvival = passageOfModel M := by
  unfold LZ.LandauZenerModel.adiabaticSurvival passageOfModel AIEDYN.passageProb
  rw [show M.diabaticSurvival = AIEDYN.pdia (gammaOfModel M) from diabaticSurvival_eq M]

/-- The algebraic bridge premise is proved for every right model.

  代数桥前提对每个右模型都成立。 -/
theorem bridgePremise_holds (M : LZ.LandauZenerModel) : bridgePremise M :=
  ⟨(diabaticSurvival_eq M).symm, (adiabaticSurvival_eq M).symm⟩

/-! ## Composition of the per-attempt probability with Poisson thinning -/

/-- The left effective funnel hazard is `ν` times the right adiabatic survival
probability.

  左工件有效漏斗风险率等于 `ν` 乘以右工件绝热存活概率。 -/
theorem funnelHazard_eq (M : LZ.LandauZenerModel) (ν : ℝ) :
    hazardOfModel M ν = ν * M.adiabaticSurvival := by
  unfold hazardOfModel AIEDYN.funnelHazard
  rw [show AIEDYN.passageProb (gammaOfModel M) = M.adiabaticSurvival from
    (adiabaticSurvival_eq M).symm]

/-- The same hazard identity with the coupling parameter exposed; it is the
form needed for the strong-coupling limit.

  暴露耦合参数的同型风险率恒等式；强耦合极限需要此形式。 -/
theorem funnelHazard_eq_withCoupling (M : LZ.LandauZenerModel) (V ν : ℝ) :
    AIEDYN.funnelHazard ν (AIEDYN.gammaOf V M.hbar M.α) =
      ν * (M.withCoupling V).adiabaticSurvival := by
  have h := funnelHazard_eq (M.withCoupling V) ν
  simpa [hazardOfModel, gammaOfModel, LZ.LandauZenerModel.withCoupling] using h

/-- The left mean first-passage time is the reciprocal of `ν` times the right
adiabatic survival probability.

  左工件平均首次通过时间是 `ν` 乘以右工件绝热存活概率的倒数。 -/
theorem meanTime_eq (M : LZ.LandauZenerModel) (ν : ℝ) :
    meanTimeOfModel M ν = (ν * M.adiabaticSurvival)⁻¹ := by
  unfold meanTimeOfModel
  rw [AIEDYN.meanFirstPassageTime_eq_inv]
  rw [show AIEDYN.funnelHazard ν (gammaOfModel M) = ν * M.adiabaticSurvival from
    funnelHazard_eq M ν]

/-- The left continuous-time survival function is the exponential law with rate
`ν` times the right adiabatic survival probability.

  左工件连续时间生存函数是以 `ν` 乘以右工件绝热存活概率为率的指数律。 -/
theorem survivalTime_eq (M : LZ.LandauZenerModel) (ν t : ℝ) :
    survivalTimeOfModel M ν t = Real.exp (-(ν * M.adiabaticSurvival) * t) := by
  unfold survivalTimeOfModel AIEDYN.survivalTime
  rw [show AIEDYN.funnelHazard ν (gammaOfModel M) = ν * M.adiabaticSurvival from
    funnelHazard_eq M ν]

/-- After `n` independent attempts the left discrete survival probability is
the `n`-th power of the right diabatic survival probability.

  `n` 次独立尝试后左工件离散生存概率等于右工件透热存活概率的 `n` 次幂。 -/
theorem survivalAfter_eq (M : LZ.LandauZenerModel) (n : ℕ) :
    survivalAfterOfModel M n = M.diabaticSurvival ^ n := by
  unfold survivalAfterOfModel AIEDYN.survivalAfter
  rw [show AIEDYN.pdia (gammaOfModel M) = M.diabaticSurvival from
    (diabaticSurvival_eq M).symm]

/-- The left cumulative passage probability after `n` attempts is
`1 - (P_dia)^n` in right-hand notation.

  `n` 次尝试后左工件累计通过概率用右工件记号表示为 `1 - (P_dia)^n`。 -/
theorem cumulativePassage_eq (M : LZ.LandauZenerModel) (n : ℕ) :
    AIEDYN.cumulativePassage (gammaOfModel M) n = 1 - M.diabaticSurvival ^ n := by
  unfold AIEDYN.cumulativePassage
  rw [show AIEDYN.survivalAfter (gammaOfModel M) n = M.diabaticSurvival ^ n from
    survivalAfter_eq M n]

/-- The left mean number of attempts is the reciprocal of the right adiabatic
survival probability when the coupling is nonzero.

  耦合非零时左工件平均尝试次数是右工件绝热存活概率的倒数。 -/
theorem meanAttempts_eq (M : LZ.LandauZenerModel) (hV : M.V ≠ 0) :
    meanAttemptsOfModel M = (M.adiabaticSurvival)⁻¹ := by
  unfold meanAttemptsOfModel
  have hgamma : 0 < gammaOfModel M := by
    exact AIEDYN.gammaOf_pos (V := M.V) (hbar := M.hbar) (alpha := M.α)
      hV M.hbar_pos (abs_pos.mpr M.α_ne)
  rw [AIEDYN.meanAttempts_eq_inv hgamma]
  rw [show AIEDYN.passageProb (gammaOfModel M) = M.adiabaticSurvival from
    (adiabaticSurvival_eq M).symm]

/-- Poisson thinning composed with the right adiabatic survival probability:
averaging the left survival probabilities against the Poisson attempt count
gives `exp(-ν P_ad t)`, the survival law whose rate is `ν` times the right
adiabatic survival probability.

  Poisson 稀释与右工件绝热存活概率的复合：把左工件生存概率对 Poisson 尝试次数
  取平均，得到 `exp(-ν P_ad t)`，即率为 `ν` 乘以右工件绝热存活概率的生存律。 -/
theorem poissonNoPassage_eq (M : LZ.LandauZenerModel) (hV : M.V ≠ 0) (ν t : ℝ) :
    AIEDYN.poissonNoPassage ν (gammaOfModel M) t =
      Real.exp (-(ν * M.adiabaticSurvival) * t) := by
  have hgamma : 0 < gammaOfModel M := by
    exact AIEDYN.gammaOf_pos (V := M.V) (hbar := M.hbar) (alpha := M.α)
      hV M.hbar_pos (abs_pos.mpr M.α_ne)
  rw [AIEDYN.poissonNoPassage_eq_survivalTime (nu := ν) (gamma := gammaOfModel M)
    (t := t) hgamma]
  exact survivalTime_eq M ν t

/-- The left integral representation of the mean first-passage time composes to
the reciprocal of `ν` times the right adiabatic survival probability.

  左工件平均首次通过时间的积分表示复合为 `ν` 乘以右工件绝热存活概率的倒数。 -/
theorem survivalTime_integral_eq (M : LZ.LandauZenerModel) (hV : M.V ≠ 0)
    (ν : ℝ) (hν : 0 < ν) :
    ∫ t in Set.Ioi (0 : ℝ), AIEDYN.survivalTime ν (gammaOfModel M) t =
      (ν * M.adiabaticSurvival)⁻¹ := by
  have hgamma : 0 < gammaOfModel M := by
    exact AIEDYN.gammaOf_pos (V := M.V) (hbar := M.hbar) (alpha := M.α)
      hV M.hbar_pos (abs_pos.mpr M.α_ne)
  rw [AIEDYN.survivalTime_integral_eq_meanFirstPassageTime (nu := ν)
    (gamma := gammaOfModel M) hν hgamma]
  exact meanTime_eq M ν

/-! ## Regime and monotonicity transfer -/

/-- A faster sweep at fixed coupling and `ℏ` decreases the left funnel hazard,
because it increases the right diabatic survival probability and hence decreases
the adiabatic (passage) probability.

  固定耦合与 `ℏ` 时更快扫掠降低左工件漏斗风险率：它提高右工件透热存活概率，
  从而降低绝热（通过）概率。 -/
theorem hazard_strictMono_slope (M : LZ.LandauZenerModel) (a : ℝ) (ha : a ≠ 0)
    (hV : M.V ≠ 0) (hα : |M.α| < |a|) (ν : ℝ) (hν : 0 < ν) :
    hazardOfModel (withSlope M a ha) ν < hazardOfModel M ν := by
  have h := LZ.diabaticSurvival_mono_slope M (withSlope M a ha)
    rfl rfl hV hα
  have hAd : (withSlope M a ha).adiabaticSurvival <
      M.adiabaticSurvival := by
    show 1 - (withSlope M a ha).diabaticSurvival <
      1 - M.diabaticSurvival
    linarith
  rw [funnelHazard_eq (withSlope M a ha) ν, funnelHazard_eq M ν]
  exact mul_lt_mul_of_pos_left hAd hν

/-- Stronger coupling at fixed slope and `ℏ` increases the left funnel hazard,
because it decreases the right diabatic survival probability and hence increases
the adiabatic (passage) probability.

  固定扫掠与 `ℏ` 时更强耦合提高左工件漏斗风险率：它降低右工件透热存活概率，
  从而增加绝热（通过）概率。 -/
theorem hazard_anti_coupling (M : LZ.LandauZenerModel) (V : ℝ)
    (hV : |M.V| < |V|) (ν : ℝ) (hν : 0 < ν) :
    hazardOfModel M ν < hazardOfModel (M.withCoupling V) ν := by
  have h := LZ.diabaticSurvival_anti_coupling M (M.withCoupling V) rfl rfl hV
  have hAd : M.adiabaticSurvival < (M.withCoupling V).adiabaticSurvival := by
    show 1 - M.diabaticSurvival < 1 - (M.withCoupling V).diabaticSurvival
    linarith
  rw [funnelHazard_eq M ν, funnelHazard_eq (M.withCoupling V) ν]
  exact mul_lt_mul_of_pos_left hAd hν

/-- Strong-coupling limit: as the coupling grows without bound, the left funnel
hazard tends to the attempt rate `ν` (the adiabatic survival probability tends
to one).

  强耦合极限：耦合趋于无穷时左工件漏斗风险率趋于尝试速率 `ν`（绝热存活概率
  趋于一）。 -/
theorem hazard_tendsto_strong_coupling (M : LZ.LandauZenerModel) (ν : ℝ) :
    Filter.Tendsto
      (fun V : ℝ => AIEDYN.funnelHazard ν (AIEDYN.gammaOf V M.hbar M.α))
      Filter.atTop (nhds ν) := by
  have h := LZ.tendsto_adiabaticSurvival_one_coupling M
  have hmul := (tendsto_const_nhds (x := ν)).mul h
  have hfun :
      (fun V : ℝ => AIEDYN.funnelHazard ν (AIEDYN.gammaOf V M.hbar M.α)) =
        fun V : ℝ => ν * (M.withCoupling V).adiabaticSurvival := by
    funext V
    exact funnelHazard_eq_withCoupling M V ν
  rw [hfun]
  simpa using hmul

/-- **Main relation theorem.**  For every right-hand Landau–Zener model `M` with
nonzero coupling and every positive attempt rate `ν`, the left theory's
per-attempt probabilities are the right theory's survival probabilities, the
right main theorem `LZ.landauZener_transition` holds, the left main summary
`AIEDYN.funnel_model_summary` holds at the same parameters, and the left funnel
kinetics is the Poisson-thinning composition of the right adiabatic survival
probability: `k_f = ν P_ad`, `τ_f = (ν P_ad)⁻¹`, `S(t) = exp(-ν P_ad t)`,
`mean attempts = 1/P_ad`, `S_n = P_dia^n` and cumulative passage `1 - P_dia^n`.
The left hazard is strictly increasing in `ν`, and the right strong-coupling
limit composes to `k_f → ν`.

  **主关系定理。** 对每个耦合非零的右工件 Landau–Zener 模型 `M` 与每个正尝试速率
  `ν`，左工件每次尝试概率等于右工件存活概率；右主定理
  `LZ.landauZener_transition` 成立；左主摘要 `AIEDYN.funnel_model_summary` 在同一
  参数上成立；左工件漏斗动力学是右工件绝热存活概率的 Poisson 稀释组合：
  `k_f = ν P_ad`、`τ_f = (ν P_ad)⁻¹`、`S(t) = exp(-ν P_ad t)`、平均尝试次数
  `= 1/P_ad`、`S_n = P_dia^n`、累计通过 `1 - P_dia^n`。左工件风险率关于 `ν`
  严格递增；右工件强耦合极限复合为 `k_f → ν`。 -/
theorem result (M : LZ.LandauZenerModel) (hV : M.V ≠ 0) (ν : ℝ) (hν : 0 < ν) :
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
      Filter.atTop (nhds ν) := by
  have hleft := AIEDYN.funnel_model_summary (V := M.V) (hbar := M.hbar)
    (alpha := M.α) (nu := ν) hV M.hbar_pos (abs_pos.mpr M.α_ne) hν
  have hgamma : 0 < gammaOfModel M := by
    simpa [gammaOfModel] using hleft.1
  have hmain := LZ.landauZener_transition M
  have hsum : M.diabaticSurvival + M.adiabaticSurvival = 1 := hmain.2.2.1
  have hPpos : 0 < M.diabaticSurvival := hmain.2.2.2.1
  have hAdlt : M.adiabaticSurvival < 1 := hmain.2.2.2.2.2.2.1
  have hstrict := hmain.2.2.2.2.2.2.2 hV
  refine ⟨bridgePremise_holds M, exponent_eq M, diabaticSurvival_eq M,
    adiabaticSurvival_eq M,
    ⟨hsum, hPpos, hstrict.1, hstrict.2, hAdlt⟩,
    ⟨funnelHazard_eq M ν, AIEDYN.funnelHazard_pos (nu := ν)
      (gamma := gammaOfModel M) hν hgamma,
      meanTime_eq M ν, fun t => survivalTime_eq M ν t,
      fun t => poissonNoPassage_eq M hV ν t,
      meanAttempts_eq M hV, fun n => survivalAfter_eq M n,
      fun n => cumulativePassage_eq M n⟩, ?_, ?_⟩
  · intro ν₂ hν₂ hlt
    exact AIEDYN.funnelHazard_strictMono_nu hgamma hlt
  · exact hazard_tendsto_strong_coupling M ν

end

end ChemRelation
