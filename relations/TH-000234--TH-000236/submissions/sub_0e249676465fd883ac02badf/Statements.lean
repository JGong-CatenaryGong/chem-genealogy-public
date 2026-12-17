/-
  Main declaration for the relation between TH-000234 (RIMCONF) and
  TH-000236 (NCVR).

  The result is a **conditional composition** in an explicit candidate space:
  a RIMCONF hard-confinement model `M` with shared Arrhenius parameters
  `A, k_B, T > 0`, two NCVR golden-rule environments `Eagg`, `Esol` with a
  shared prefactor `γ > 0`, a shared nonzero coupling `V ≠ 0`, and a shared
  radiative rate `k_r > 0`, together with the explicit rate-identification
  bridge `B : ChemRelation.RateBridge` (BP1) and the strict-confinement
  premise `StrictRateOrder` (BP2).

  The main declaration `ChemRelation.Result` proves:

  1. `RIMCONF.rate_agg_le_sol`: `k(Dagg) ≤ k(Dsol)` (left-hand theorem);
  2. `k_nr,agg ≤ k_nr,sol` via the bridge;
  3. `Φ_sol ≤ Φ_agg` (non-strict quantum-yield comparison, at shared
     `k_r > 0`);
  4. under the strict premise `k(Dagg) < k(Dsol)`: `W_agg < W_sol`,
     `k_nr,agg < k_nr,sol`, and `Φ_sol < Φ_agg`.

  No unconditional implication is claimed: the strict conclusion needs BP2,
  and the rate identification BP1 is an explicit hypothesis.  The no-strict
  witness below shows that BP2 is not derivable from the left-hand accepted
  hypotheses, because `Dagg = Dsol` is allowed.

  本文件给出 TH-000234 与 TH-000236 关系的主声明与具体见证。候选空间包含
  左侧硬约束模型 `M`（共享 `A,k_B,T>0`）、右侧两个黄金规则环境
  （共享 `γ>0` 与 `V≠0`）以及共享辐射速率 `k_r>0`，并带有显式速率识别桥
  `ChemRelation.RateBridge`（BP1）与严格约束前提 `StrictRateOrder`（BP2）。
  主声明证明：(1) 左侧 `k(Dagg) ≤ k(Dsol)`；(2) 经桥得到右侧非辐射速率
  序；(3) 共享 `k_r>0` 下非严格产率序 `Φ_sol ≤ Φ_agg`；(4) 在严格前提
  `k(Dagg) < k(Dsol)` 下得到 `W_agg < W_sol`、`k_nr,agg < k_nr,sol` 与
  `Φ_sol < Φ_agg`。不断言无条件蕴含：严格结论需要 BP2，速率识别 BP1 是
  显式假设；无严格性见证表明 BP2 不能由左侧已接受假设推出。
-/
import Proofs

noncomputable section

open Classical

namespace ChemRelation

/-- **Primary theorem.** Conditional composition of the RIMCONF
    accessible-configuration confinement result with the NCVR golden-rule
    comparison under the explicit rate-identification bridge.

    The first three conjuncts hold without strictness; the fourth is the
    strict branch and is exactly where the extra premise `StrictRateOrder`
    is used.

    主定理：在显式速率识别桥下，把 RIMCONF 可达构型约束结果与 NCVR 黄金规则
    比较结果条件组合。前三个合取项不需要严格性；第四个为严格分支，正是额外
    前提 `StrictRateOrder` 进入之处。 -/
theorem Result {Q : Type*} (M : RIMCONF.ConfinementModel Q)
    {A kB T : ℝ} (hA : 0 < A) (hkB : 0 < kB) (hT : 0 < T)
    {ιa κa ιs κs : Type*} [Fintype ιa] [Fintype κa] [Fintype ιs]
    [Fintype κs]
    (Eagg : NCVR.GoldenRuleEnvironment ιa κa)
    (Esol : NCVR.GoldenRuleEnvironment ιs κs)
    (hgamma : 0 < Eagg.gamma) (hgamma_eq : Eagg.gamma = Esol.gamma)
    (hV : Eagg.coupling ≠ 0) (hV_eq : Eagg.coupling = Esol.coupling)
    (B : RateBridge M Eagg Esol A kB T)
    {kr : ℝ} (hkr : 0 < kr) :
    (RIMCONF.domainRate M A kB T M.Dagg ≤
        RIMCONF.domainRate M A kB T M.Dsol) ∧
      (NCVR.environmentRate Eagg ≤ NCVR.environmentRate Esol) ∧
      (NCVR.environmentYield Esol kr ≤ NCVR.environmentYield Eagg kr) ∧
      (StrictRateOrder M A kB T →
        NCVR.fcWeightedDensity Eagg.density <
            NCVR.fcWeightedDensity Esol.density ∧
          NCVR.environmentRate Eagg < NCVR.environmentRate Esol ∧
          NCVR.environmentYield Esol kr <
            NCVR.environmentYield Eagg kr) := by
  have hleft : RIMCONF.domainRate M A kB T M.Dagg ≤
      RIMCONF.domainRate M A kB T M.Dsol :=
    RIMCONF.rate_agg_le_sol M hA hkB hT
  have hrate_le : NCVR.environmentRate Eagg ≤ NCVR.environmentRate Esol := by
    rw [B.rate_agg_eq, B.rate_sol_eq]
    exact hleft
  have hagg_nonneg : 0 ≤ NCVR.environmentRate Eagg :=
    NCVR.environmentRate_nonnegative_aux Eagg (le_of_lt hgamma)
  have hyield_le : NCVR.environmentYield Esol kr ≤
      NCVR.environmentYield Eagg kr :=
    environmentYield_le_of_rate_le Eagg Esol hkr hagg_nonneg hrate_le
  refine ⟨hleft, hrate_le, hyield_le, ?_⟩
  intro hstrict
  have hWlt : NCVR.fcWeightedDensity Eagg.density <
      NCVR.fcWeightedDensity Esol.density :=
    fcWeightedDensity_lt_of_rate_lt hgamma hgamma_eq hV hV_eq B hstrict
  have hWagg_nonneg : 0 ≤ NCVR.fcWeightedDensity Eagg.density :=
    NCVR.fcWeightedDensity_nonnegative Eagg.density
  have hrate_lt : NCVR.environmentRate Eagg < NCVR.environmentRate Esol :=
    NCVR.environmentRate_aggregation_lt Eagg Esol hgamma_eq hgamma hV_eq hV
      hWagg_nonneg hWlt
  have hyield_lt : NCVR.environmentYield Esol kr <
      NCVR.environmentYield Eagg kr :=
    NCVR.environmentYield_aggregation_gt Eagg Esol hkr hagg_nonneg hrate_lt
  exact ⟨hWlt, hrate_lt, hyield_lt⟩

namespace Witness

/-- Aggregated-environment witness density on a one-dimensional vibronic
    index space with `p = exp(-2)`, `θ = 1`, `F = 1`, hence
    `W_agg = exp(-2)`. -/
def witnessAggDensity : NCVR.VibronicDensity (Fin 1) (Fin 1) where
  deltaE := 0
  population := fun _ => Real.exp (-2)
  population_nonneg := by intro i; exact le_of_lt (Real.exp_pos _)
  overlap := fun _ _ => 1
  density := fun _ _ _ => 1
  density_nonneg_at := by intro i j; norm_num

/-- Solution-environment witness density with `p = 1`, `θ = 1`, `F = 1`,
    hence `W_sol = 1`. -/
def witnessSolDensity : NCVR.VibronicDensity (Fin 1) (Fin 1) where
  deltaE := 0
  population := fun _ => 1
  population_nonneg := by intro i; norm_num
  overlap := fun _ _ => 1
  density := fun _ _ _ => 1
  density_nonneg_at := by intro i j; norm_num

/-- Aggregated golden-rule environment with `γ = 1`, `V = 1`. -/
def witnessAggEnv : NCVR.GoldenRuleEnvironment (Fin 1) (Fin 1) where
  gamma := 1
  coupling := 1
  density := witnessAggDensity

/-- Solution golden-rule environment with `γ = 1`, `V = 1`. -/
def witnessSolEnv : NCVR.GoldenRuleEnvironment (Fin 1) (Fin 1) where
  gamma := 1
  coupling := 1
  density := witnessSolDensity

/-- Unit-density witness environment with `W = 1`; used for the
    no-confinement counterexample. -/
def witnessUnitDensity : NCVR.VibronicDensity (Fin 1) (Fin 1) where
  deltaE := 0
  population := fun _ => 1
  population_nonneg := by intro i; norm_num
  overlap := fun _ _ => 1
  density := fun _ _ _ => 1
  density_nonneg_at := by intro i j; norm_num

/-- Unit witness environment with `γ = 1`, `V = 1`, `W = 1`. -/
def witnessUnitEnv : NCVR.GoldenRuleEnvironment (Fin 1) (Fin 1) where
  gamma := 1
  coupling := 1
  density := witnessUnitDensity

lemma witnessAgg_W :
    NCVR.fcWeightedDensity witnessAggDensity = Real.exp (-2) := by
  simp [NCVR.fcWeightedDensity, witnessAggDensity, NCVR.absSq]

lemma witnessSol_W :
    NCVR.fcWeightedDensity witnessSolDensity = 1 := by
  simp [NCVR.fcWeightedDensity, witnessSolDensity, NCVR.absSq]

lemma witnessUnit_W :
    NCVR.fcWeightedDensity witnessUnitDensity = 1 := by
  simp [NCVR.fcWeightedDensity, witnessUnitDensity, NCVR.absSq]

lemma witnessAgg_rate :
    NCVR.environmentRate witnessAggEnv = Real.exp (-2) := by
  unfold NCVR.environmentRate NCVR.nonradiativeRate
  dsimp [witnessAggEnv]
  rw [witnessAgg_W]
  simp [NCVR.absSq]

lemma witnessSol_rate :
    NCVR.environmentRate witnessSolEnv = 1 := by
  unfold NCVR.environmentRate NCVR.nonradiativeRate
  dsimp [witnessSolEnv]
  rw [witnessSol_W]
  norm_num [NCVR.absSq]

lemma witnessUnit_rate :
    NCVR.environmentRate witnessUnitEnv = 1 := by
  unfold NCVR.environmentRate NCVR.nonradiativeRate
  dsimp [witnessUnitEnv]
  rw [witnessUnit_W]
  norm_num [NCVR.absSq]

/-- Rate-identification bridge for the strict witness: the left model is the
    accepted RIMCONF strict witness (`Dagg = {true}`, `Dsol = univ`,
    `k(Dagg) = exp(-2)`, `k(Dsol) = 1`), and the right environments realize
    the same two rates. -/
theorem witnessRateBridge :
    RateBridge RIMCONF.witnessSolModel witnessAggEnv witnessSolEnv 1 1 1 := by
  refine ⟨?_, ?_⟩
  · rw [witnessAgg_rate, RIMCONF.witness_agg_rate]
  · rw [witnessSol_rate, RIMCONF.witness_sol_rate]

lemma witnessStrictRateOrder :
    StrictRateOrder RIMCONF.witnessSolModel 1 1 1 := by
  unfold StrictRateOrder
  rw [RIMCONF.witness_agg_rate, RIMCONF.witness_sol_rate]
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by norm_num)

/-- The main theorem instantiated at the concrete witness: all hypotheses
    hold and the strict branch is realized. -/
theorem witness_Result :
    (RIMCONF.domainRate RIMCONF.witnessSolModel 1 1 1
          RIMCONF.witnessSolModel.Dagg ≤
        RIMCONF.domainRate RIMCONF.witnessSolModel 1 1 1
          RIMCONF.witnessSolModel.Dsol) ∧
      (NCVR.environmentRate witnessAggEnv ≤
        NCVR.environmentRate witnessSolEnv) ∧
      (NCVR.environmentYield witnessSolEnv 1 ≤
        NCVR.environmentYield witnessAggEnv 1) ∧
      (StrictRateOrder RIMCONF.witnessSolModel 1 1 1 →
        NCVR.fcWeightedDensity witnessAggEnv.density <
            NCVR.fcWeightedDensity witnessSolEnv.density ∧
          NCVR.environmentRate witnessAggEnv <
              NCVR.environmentRate witnessSolEnv ∧
          NCVR.environmentYield witnessSolEnv 1 <
              NCVR.environmentYield witnessAggEnv 1) :=
  Result RIMCONF.witnessSolModel (by norm_num) (by norm_num) (by norm_num)
    witnessAggEnv witnessSolEnv (by norm_num [witnessAggEnv]) rfl
    (by norm_num [witnessAggEnv]) rfl witnessRateBridge (by norm_num)

/-- The strict-branch content of the main theorem at the concrete witness:
    `W_agg < W_sol`, `k_nr,agg < k_nr,sol`, and `Φ_sol < Φ_agg`. -/
theorem witness_Result_strict :
    NCVR.fcWeightedDensity witnessAggEnv.density <
        NCVR.fcWeightedDensity witnessSolEnv.density ∧
      NCVR.environmentRate witnessAggEnv < NCVR.environmentRate witnessSolEnv ∧
      NCVR.environmentYield witnessSolEnv 1 <
        NCVR.environmentYield witnessAggEnv 1 :=
  witness_Result.2.2.2 witnessStrictRateOrder

/-! ### No-strictness witness

The following concrete data satisfy all left-hand `ConfinementModel` fields
and the rate-identification bridge, but `Dagg = Dsol`, so the strict premise
`StrictRateOrder` fails.  This shows that the strict branch of `Result` is
not an unconditional consequence of the left-hand accepted assumptions. -/

lemma witnessNoConfinement_barrier_agg :
    RIMCONF.domainBarrier RIMCONF.witnessNoConfinementModel
        RIMCONF.witnessNoConfinementModel.Dagg =
      ((0 : ℝ) : WithTop ℝ) := by
  unfold RIMCONF.domainBarrier RIMCONF.barrier
  simp [RIMCONF.witnessNoConfinementModel, RIMCONF.witnessF]

lemma witnessNoConfinement_barrier_sol :
    RIMCONF.domainBarrier RIMCONF.witnessNoConfinementModel
        RIMCONF.witnessNoConfinementModel.Dsol =
      ((0 : ℝ) : WithTop ℝ) := by
  unfold RIMCONF.domainBarrier RIMCONF.barrier
  simp [RIMCONF.witnessNoConfinementModel, RIMCONF.witnessF]

lemma witnessNoConfinement_rate_agg :
    RIMCONF.domainRate RIMCONF.witnessNoConfinementModel 1 1 1
        RIMCONF.witnessNoConfinementModel.Dagg = 1 := by
  unfold RIMCONF.domainRate
  rw [witnessNoConfinement_barrier_agg, RIMCONF.rateConstant_coe]
  norm_num

lemma witnessNoConfinement_rate_sol :
    RIMCONF.domainRate RIMCONF.witnessNoConfinementModel 1 1 1
        RIMCONF.witnessNoConfinementModel.Dsol = 1 := by
  unfold RIMCONF.domainRate
  rw [witnessNoConfinement_barrier_sol, RIMCONF.rateConstant_coe]
  norm_num

/-- Rate-identification bridge for the no-confinement witness: both
    environments have `γ = 1`, `V = 1`, `W = 1`, and both domains have
    rate `1`, so the bridge holds even though the rates are equal. -/
theorem witnessNoStrictBridge :
    RateBridge RIMCONF.witnessNoConfinementModel witnessUnitEnv
      witnessUnitEnv 1 1 1 := by
  refine ⟨?_, ?_⟩
  · rw [witnessUnit_rate, witnessNoConfinement_rate_agg]
  · rw [witnessUnit_rate, witnessNoConfinement_rate_sol]

lemma witnessNoStrict_rate_eq :
    RIMCONF.domainRate RIMCONF.witnessNoConfinementModel 1 1 1
        RIMCONF.witnessNoConfinementModel.Dagg =
      RIMCONF.domainRate RIMCONF.witnessNoConfinementModel 1 1 1
        RIMCONF.witnessNoConfinementModel.Dsol := by
  rw [witnessNoConfinement_rate_agg, witnessNoConfinement_rate_sol]

/-- The strict premise fails for the no-confinement witness, although the
    left-hand structure fields, `A = k_B = T = 1 > 0`, and the bridge all
    hold. -/
lemma witnessNoStrict_not_strict :
    ¬ StrictRateOrder RIMCONF.witnessNoConfinementModel 1 1 1 := by
  unfold StrictRateOrder
  rw [witnessNoConfinement_rate_agg, witnessNoConfinement_rate_sol]
  exact lt_irrefl 1

/-- Joint no-strictness counterexample: all left-hand structure fields hold,
    the right-hand environments can be matched to the left rates through the
    bridge, yet the rates are equal and the strict premise fails.  Hence the
    strict branch of `ChemRelation.Result` is not an unconditional
    consequence of the accepted left-hand assumptions. -/
theorem witnessNoStrict_counterexample :
    RateBridge RIMCONF.witnessNoConfinementModel witnessUnitEnv witnessUnitEnv
        1 1 1 ∧
      (RIMCONF.domainRate RIMCONF.witnessNoConfinementModel 1 1 1
          RIMCONF.witnessNoConfinementModel.Dagg =
        RIMCONF.domainRate RIMCONF.witnessNoConfinementModel 1 1 1
          RIMCONF.witnessNoConfinementModel.Dsol) ∧
      ¬ StrictRateOrder RIMCONF.witnessNoConfinementModel 1 1 1 :=
  ⟨witnessNoStrictBridge, witnessNoStrict_rate_eq, witnessNoStrict_not_strict⟩

end Witness

end ChemRelation
