import Proofs
import Mathlib.Tactic.NormNum

/-!
# 关系陈述层：主结果 `ChemRelation.Result` 与见证 / Relation statements: main result and witnesses

【中文】在声明的候选空间内认证的关系是**条件组合**：左端二位点 Frenkel 选择定则在平行（或反平行）
偶极下给出亮通道速率等于单体速率的两倍；在显式桥 BR1（把左端单体/亮态速率归一化为右端产额，并
把单体对应 `ref`、亮态对应 `agg`）与右端校准前提 `Calibrated` 下，右端
`AIEOBS.calibrated_iff_intrinsic` 把本征产额增强转成观测信号增强。主结果 `ChemRelation.Result`
同时给出本征 AIE、校准、观测增强与信号比恒等式。该结论是条件组合，不是两套完整理论等价。

边界：若右端不校准，左端亮/暗选择定则本身不能决定观测信号；具体地，同一组左端产额可以配合
校准与降低的聚集增益得到不同观测增强结果（`ChemRelation.witnessReducedModel`）。此外左端严格
为零的暗通道速率在归一化桥下给出产额 0，与右端 `Phi_pos` 冲突，因此暗通道不在右端测量模型状态
空间内（`ChemRelation.dark_state_outside_model`）。

[English] Inside the declared candidate space the certified relation is a **conditional composition**:
the left two-site Frenkel selection rule gives, for parallel (or antiparallel) dipoles, a bright-channel
rate twice the monomer rate; under the explicit bridge BR1 (normalizing left monomer/bright rates into
right yields and identifying monomer with `ref` and the bright state with `agg`) together with the
right calibration premise `Calibrated`, the right `AIEOBS.calibrated_iff_intrinsic` turns intrinsic
yield enhancement into observed-signal enhancement. The main result `ChemRelation.Result` packages
intrinsic AIE, calibration, observed enhancement and the signal-ratio identity. This conclusion is a
conditional composition, not equivalence of the two full theories.

Boundary: without right calibration, the left bright/dark selection rule alone does not determine the
observed signal; concretely, the same left-derived yields can be paired with calibration or with a
reduced aggregate gain and give different observed-enhancement outcomes
(`ChemRelation.witnessReducedModel`). Moreover the left dark channel with exactly zero rate gives yield
0 under the normalization bridge, conflicting with right `Phi_pos`, so the dark channel is outside the
right measurement-model state space (`ChemRelation.dark_state_outside_model`).
-/

noncomputable section

namespace ChemRelation

/-- **主结果（条件组合）。** 若左端偶极数据满足正参数与亮通道速率律，右端测量模型 `M` 通过桥
BR1 与左端速率对齐，且 `M` 满足右端校准条件，则：
1. 右端本征 AIE 成立（校正产额增强）；
2. 右端校准条件成立；
3. 右端观测信号增强成立；
4. 右端信号比等于两个校正产额之比；
5. 左端亮通道速率律成立。

该结论依赖于显式桥 BR1 与校准前提，不是两套完整理论的等价。

**Main result (conditional composition).** If the left dipole data satisfy the positive-parameter
hypotheses and the bright-channel rate law, the right measurement model `M` is aligned with the left
rates by bridge BR1, and `M` satisfies the right calibration condition, then:
1. right intrinsic AIE holds (corrected yield enhancement);
2. the right calibration condition holds;
3. right observed signal enhancement holds;
4. the right signal ratio equals the ratio of the two corrected yields;
5. the left bright-channel rate law holds.

The conclusion depends on the explicit bridge BR1 and the calibration premise; it is not equivalence
of the two full theories. -/
theorem Result
    (kappa : ℝ) (mu bright : FRENKEL2.Dipole) (c : ℝ)
    (hkappa : 0 < kappa) (hmu : 0 < FRENKEL2.dipoleNormSq mu)
    (hBright : BrightRateLaw kappa mu bright)
    (M : AIEOBS.MeasurementModel)
    (hAlign : YieldAlignment kappa mu bright c M)
    (hCal : AIEOBS.Calibrated M) :
    AIEOBS.IntrinsicAIE M ∧
    AIEOBS.Calibrated M ∧
    AIEOBS.ObservedEnhancement M ∧
    AIEOBS.signalRatio M = M.Phi AIEOBS.State.agg / M.Phi AIEOBS.State.ref ∧
    BrightRateLaw kappa mu bright := by
  have hc : 0 < c := hAlign.1
  have hmono : 0 < FRENKEL2.monomerRate kappa mu := mul_pos hkappa hmu
  have hbrightPos : 0 < FRENKEL2.radiativeRate kappa bright := by
    rw [hBright]
    exact mul_pos (by norm_num : (0 : ℝ) < 2) hmono
  have hmono_lt_bright :
      FRENKEL2.monomerRate kappa mu < FRENKEL2.radiativeRate kappa bright := by
    rw [hBright]
    linarith
  have hIntrinsic : AIEOBS.IntrinsicAIE M := by
    unfold AIEOBS.IntrinsicAIE
    rw [hAlign.2.1, hAlign.2.2]
    exact normalizedYield_strictMono hmono hmono_lt_bright hc
  have hObserved : AIEOBS.ObservedEnhancement M :=
    (AIEOBS.calibrated_iff_intrinsic M hCal).mpr hIntrinsic
  refine ⟨hIntrinsic, hCal, hObserved, ?_, hBright⟩
  exact AIEOBS.calibrated_ratio_identity M hCal

/-- 反平行取向的同一条件组合：亮态为 `|-⟩ = (|1⟩ - |2⟩)/√2`。 -/
theorem antiparallel_Result
    (kappa : ℝ) (mu : FRENKEL2.Dipole) (c : ℝ)
    (hkappa : 0 < kappa) (hmu : 0 < FRENKEL2.dipoleNormSq mu)
    (M : AIEOBS.MeasurementModel)
    (hAlign : YieldAlignment kappa mu (FRENKEL2.muMinus mu (-mu)) c M)
    (hCal : AIEOBS.Calibrated M) :
    AIEOBS.IntrinsicAIE M ∧
    AIEOBS.Calibrated M ∧
    AIEOBS.ObservedEnhancement M ∧
    AIEOBS.signalRatio M = M.Phi AIEOBS.State.agg / M.Phi AIEOBS.State.ref ∧
    BrightRateLaw kappa mu (FRENKEL2.muMinus mu (-mu)) :=
  Result kappa mu (FRENKEL2.muMinus mu (-mu)) c hkappa hmu
    (antiparallel_bright_rate_law kappa mu) M hAlign hCal

/-! ### 具体非空见证 / Concrete non-vacuity witness -/

/-- 见证用左端偶极：沿第一坐标轴的单位偶极。 -/
def witnessMu : FRENKEL2.Dipole := FRENKEL2.witnessDipole

/-- 见证用亮态偶极：平行取向的 `+` 态。 -/
def witnessBright : FRENKEL2.Dipole :=
  FRENKEL2.muPlus witnessMu witnessMu

/-- 见证用测量模型：$\kappa=3$、$c=1$，因此单体速率 $3$、亮通道速率 $6$，产额
$\Phi_{\mathrm{ref}}=3/4$ 与 $\Phi_{\mathrm{agg}}=6/7$，且取校准匹配采集 $g_s=B_s=1$。
    
    Witness measurement model: $\kappa=3$, $c=1$, so the monomer rate is $3$, the bright-channel
    rate is $6$, the yields are $\Phi_{\mathrm{ref}}=3/4$ and $\Phi_{\mathrm{agg}}=6/7$, and the
    matched acquisition is calibrated with $g_s=B_s=1$. -/
noncomputable def witnessModel : AIEOBS.MeasurementModel :=
  brightModel 3 witnessMu witnessBright 1 (by norm_num)
    (by rw [show FRENKEL2.dipoleNormSq witnessMu = 1 from
      FRENKEL2.witnessDipole_normSq]; norm_num)
    (by norm_num) (parallel_bright_rate_law 3 witnessMu)

theorem witnessMu_normSq : FRENKEL2.dipoleNormSq witnessMu = 1 :=
  FRENKEL2.witnessDipole_normSq

theorem witness_alignment :
    YieldAlignment 3 witnessMu witnessBright 1 witnessModel :=
  brightModel_yield_alignment 3 witnessMu witnessBright 1 (by norm_num)
    (by rw [witnessMu_normSq]; norm_num)
    (by norm_num) (parallel_bright_rate_law 3 witnessMu)

theorem witness_calibrated : AIEOBS.Calibrated witnessModel :=
  brightModel_calibrated 3 witnessMu witnessBright 1 (by norm_num)
    (by rw [witnessMu_normSq]; norm_num)
    (by norm_num) (parallel_bright_rate_law 3 witnessMu)

/-- 具体非空见证：`ChemRelation.Result` 在 $\kappa=3$、$c=1$、单位偶极与平行取向上成立，
并给出 $\Phi_{\mathrm{ref}}=3/4$、$\Phi_{\mathrm{agg}}=6/7$ 与观测增强。
    
    Concrete nonempty witness: `ChemRelation.Result` holds at $\kappa=3$, $c=1$, the unit dipole
    and parallel orientation, and gives $\Phi_{\mathrm{ref}}=3/4$,
    $\Phi_{\mathrm{agg}}=6/7$ and observed enhancement. -/
theorem witness_Result :
    AIEOBS.IntrinsicAIE witnessModel ∧
    AIEOBS.Calibrated witnessModel ∧
    AIEOBS.ObservedEnhancement witnessModel ∧
    witnessModel.Phi AIEOBS.State.ref = (3 : ℝ) / 4 ∧
    witnessModel.Phi AIEOBS.State.agg = (6 : ℝ) / 7 := by
  have h := Result 3 witnessMu witnessBright 1 (by norm_num)
    (by rw [witnessMu_normSq]; norm_num) (parallel_bright_rate_law 3 witnessMu)
    witnessModel witness_alignment witness_calibrated
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_⟩
  · have hm : FRENKEL2.monomerRate 3 witnessMu = 3 := by
      simp [FRENKEL2.monomerRate, witnessMu, FRENKEL2.witnessDipole_normSq]
    change normalizedYield (FRENKEL2.monomerRate 3 witnessMu) 1 = (3 : ℝ) / 4
    rw [hm]
    norm_num [normalizedYield]
  · have hm : FRENKEL2.monomerRate 3 witnessMu = 3 := by
      simp [FRENKEL2.monomerRate, witnessMu, FRENKEL2.witnessDipole_normSq]
    have hb : FRENKEL2.radiativeRate 3 (FRENKEL2.muPlus witnessMu witnessMu) = 6 := by
      rw [parallel_bright_rate_law 3 witnessMu, hm]
      norm_num
    change normalizedYield (FRENKEL2.radiativeRate 3 (FRENKEL2.muPlus witnessMu witnessMu)) 1 =
      (6 : ℝ) / 7
    rw [hb]
    norm_num [normalizedYield]

/-! ### 边界与排除见证 / Boundary and exclusion witnesses -/

/-- 降低聚集增益的见证模型：与 `witnessModel` 有完全相同的校正产额，但 $g_{\mathrm{agg}}=1/2$。
    
    Reduced-gain witness model: identical corrected yields to `witnessModel`, but
    $g_{\mathrm{agg}}=1/2$. -/
noncomputable def witnessReducedModel : AIEOBS.MeasurementModel :=
  normalizedModel 3 6 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem witnessReduced_phi_ref :
    witnessReducedModel.Phi AIEOBS.State.ref = (3 : ℝ) / 4 := by
  norm_num [witnessReducedModel, normalizedModel, normalizedYield]

theorem witnessReduced_phi_agg :
    witnessReducedModel.Phi AIEOBS.State.agg = (6 : ℝ) / 7 := by
  norm_num [witnessReducedModel, normalizedModel, normalizedYield]

theorem witnessReduced_same_yield :
    witnessReducedModel.Phi = witnessModel.Phi := by
  funext s
  cases s with
  | ref =>
      rw [witnessReduced_phi_ref, witness_Result.2.2.2.1]
  | agg =>
      rw [witnessReduced_phi_agg, witness_Result.2.2.2.2]

theorem witnessReduced_not_calibrated :
    ¬ AIEOBS.Calibrated witnessReducedModel := by
  unfold AIEOBS.Calibrated AIEOBS.gain
  simp [witnessReducedModel, normalizedModel]

/-- 同一组左端产额下，观测增强并非由本征产额增强单独决定：校准模型给出观测增强，而降低聚集
增益的未校准模型不给出观测增强。因此右端校准前提是条件组合不可省略的前提。
    
    With the same left-derived yields, observed enhancement is not determined by intrinsic yield
    enhancement alone: the calibrated model gives observed enhancement, while the uncalibrated
    reduced-gain model does not. Hence the right calibration premise is indispensable to the
    conditional composition. -/
theorem observed_not_determined_by_intrinsic :
    witnessModel.Phi = witnessReducedModel.Phi ∧
    AIEOBS.ObservedEnhancement witnessModel ∧
    ¬ AIEOBS.ObservedEnhancement witnessReducedModel := by
  refine ⟨(witnessReduced_same_yield).symm, ?_, ?_⟩
  · exact (Result 3 witnessMu witnessBright 1 (by norm_num)
      (by rw [witnessMu_normSq]; norm_num) (parallel_bright_rate_law 3 witnessMu)
      witnessModel witness_alignment witness_calibrated).2.2.1
  · intro hObs
    unfold AIEOBS.ObservedEnhancement AIEOBS.observedSignal at hObs
    norm_num [witnessReducedModel, normalizedModel, normalizedYield] at hObs

/-- 暗通道在右端测量模型中没有对应状态：归一化桥下零辐射速率给出产额
$0/(0+c)=0$，与右端 `AIEOBS.MeasurementModel.Phi_pos`（每个状态的产额严格为正）矛盾。
因此左端严格为零的暗通道不在右端模型状态空间内。
    
    The dark channel has no corresponding state in the right measurement model: under the
    normalization bridge, zero radiative rate gives yield $0/(0+c)=0$, contradicting right
    `AIEOBS.MeasurementModel.Phi_pos` (every state's yield is strictly positive). Hence the left
    exactly zero dark channel lies outside the right model's state space. -/
theorem dark_state_outside_model (c : ℝ) :
    ∀ (M : AIEOBS.MeasurementModel) (s : AIEOBS.State),
      M.Phi s ≠ normalizedYield 0 c := by
  intro M s h
  have hpos : 0 < M.Phi s := M.Phi_pos s
  rw [h] at hpos
  unfold normalizedYield at hpos
  simp only [zero_div] at hpos
  exact lt_irrefl (0 : ℝ) hpos

end ChemRelation
