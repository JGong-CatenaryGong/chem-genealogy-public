/-
  Relation package: TH-000027 × TH-000087

  Statements.lean — 关系分析的主声明、相容性边界/排除点引理与具体见证。
  Statements.lean — main declaration, compatibility-boundary/exclusion lemmas, and
  concrete witnesses of the relation analysis.

  【中文】主声明 `ChemRelation.Result` 在显式桥前提 `hb`（层级无关分支，B2）下断言：
  (1) 振动分辨磷光产率对 $v$ 求和精确回到左侧卡片的 $\Phi_P$（边缘化恒等式）；
  (2) 求和后的磷光/荧光比精确等于左侧卡片的主结论
      $(k_{ISC}/k_F)(k_P/(k_P+k_{NR}))$；
  (3) 每个振动能级的产率非负；
  (4) 每个振动能级的产率不超过 $\Phi_P$。
  配套声明给出谱的一阶矩 $\Phi_P S$、归一化一阶矩 $S$、$S=0$ 极限退化、有位移时的
  可区分性、未求和产率比，以及桥前提必要性（未归一化权重导致边缘化失败）与具体数值见证。

  [English] The main declaration `ChemRelation.Result` asserts, under the explicit bridge
  premise `hb` (level-independent branching, B2): (1) the vibrational-resolved
  phosphorescence yields sum exactly back to the left card's $\Phi_P$ (marginalization
  identity); (2) the summed phosphorescence-to-fluorescence ratio equals exactly the
  left card's main conclusion $(k_{ISC}/k_F)(k_P/(k_P+k_{NR}))$; (3) every level yield
  is nonnegative; (4) every level yield is bounded by $\Phi_P$.  Companion declarations
  give the first moment $\Phi_P S$, the normalized first moment $S$, the $S=0$ regime
  limit, distinguishability for a displaced equilibrium, the un-summed yield ratio, the
  necessity of the bridge premises (unnormalized weights break marginalization), and
  concrete numerical witnesses.
-/
import Proofs

namespace ChemRelation

open scoped BigOperators

noncomputable section

/-! ### Main declaration -/

/-- **主声明（条件组合 / conditional composition）**：设组合方案 `C` 由左侧 TH-000027
    的两态动力学能级方案与右侧 TH-000087 的等频纯位移谐振振动流形组成，`b` 为 T₁ 各
    振动能级的辐射分支函数，桥前提 `hb` 断言该分支与能级无关并等于左侧电子分支比
    $k_P/(k_P+k_{NR})$。则：

    1. 振动分辨磷光产率之和精确等于左侧卡片的 $\Phi_P$；
    2. 求和后的 $\Phi_P/\Phi_F$ 精确等于左侧卡片的比值公式；
    3. 逐能级产率非负；
    4. 逐能级产率不超过 $\Phi_P$。

    **Main declaration (conditional composition).** Let the composed scheme `C` consist of
    the left TH-000027 two-state kinetic level scheme and the right TH-000087 displaced
    equal-frequency harmonic vibronic manifold; let `b` be the radiative branching
    function of the T₁ vibrational levels, with bridge premise `hb` asserting that the
    branching is level independent and equals the left electronic branching ratio
    $k_P/(k_P+k_{NR})$.  Then: (1) the vibrational-resolved phosphorescence yields sum
    exactly to the left card's $\Phi_P$; (2) the summed $\Phi_P/\Phi_F$ equals exactly the
    left card's ratio formula; (3) every level yield is nonnegative; (4) every level yield
    is bounded by $\Phi_P$. -/
theorem Result (C : ComposedScheme) (b : ℕ → ℝ)
    (hb : ∀ v, b v = C.kinetics.tripletPhosphorescenceBranching) :
    (∑' v : ℕ, C.levelYield b v = C.kinetics.phosphorescenceYield) ∧
      ((∑' v : ℕ, C.levelYield b v) / C.kinetics.fluorescenceYield
        = (C.kinetics.kISC / C.kinetics.kF) *
            (C.kinetics.kP / (C.kinetics.kP + C.kinetics.kNR))) ∧
      (∀ v : ℕ, 0 ≤ C.levelYield b v) ∧
      (∀ v : ℕ, C.levelYield b v ≤ C.kinetics.phosphorescenceYield) :=
  ⟨C.levelYield_tsum b hb, C.levelYield_ratio_tsum b hb,
    C.levelYield_nonneg b hb, C.levelYield_le_phosphorescence b hb⟩

/-- 谱的一阶矩等于 $\Phi_P\cdot S$：左侧产率与右侧 Huang–Rhys 因子相乘。
    The first moment of the spectrum equals $\Phi_P\cdot S$: the left yield times the
    right Huang–Rhys factor. -/
theorem Result_mean (C : ComposedScheme) (b : ℕ → ℝ)
    (hb : ∀ v, b v = C.kinetics.tripletPhosphorescenceBranching) :
    ∑' v : ℕ, (v : ℝ) * C.levelYield b v
      = C.kinetics.phosphorescenceYield * C.vibrations.S :=
  C.levelYield_mean b hb

/-- 归一化一阶矩（谱的平均振动量子数）等于 $S$，与动力学速率常数无关；这是把两侧
    联系起来的可观测量恒等式。
    The normalized first moment (mean vibrational quantum number of the band) equals
    $S$, independently of the kinetic rate constants — the observable identity that
    links the two sides. -/
theorem Result_meanRatio (C : ComposedScheme) (b : ℕ → ℝ)
    (hb : ∀ v, b v = C.kinetics.tripletPhosphorescenceBranching)
    (hP : C.kinetics.phosphorescenceYield ≠ 0) :
    (∑' v : ℕ, (v : ℝ) * C.levelYield b v) / (∑' v : ℕ, C.levelYield b v)
      = C.vibrations.S :=
  C.levelYield_meanRatio b hb hP

/-- 极限退化：无位移（$\Delta q=0$，故 $S=0$）时组合方案精确退化为单能级方案。
    Regime limit: with no displacement ($\Delta q=0$, hence $S=0$) the composed scheme
    collapses exactly to the single-level scheme. -/
theorem Result_collapse (C : ComposedScheme) (b : ℕ → ℝ)
    (hb : ∀ v, b v = C.kinetics.tripletPhosphorescenceBranching)
    (hΔ : C.vibrations.Δq = 0) :
    C.levelYield b 0 = C.kinetics.phosphorescenceYield ∧
      (∀ v : ℕ, C.levelYield b (v + 1) = 0) ∧
      (∑' v : ℕ, (v : ℝ) * C.levelYield b v = 0) :=
  C.levelYield_collapse b hb hΔ

/-- 可区分性：有位移且 $\Phi_P>0$ 时 $v=1$ 能级产率严格为正，而单能级方案在该能级
    恒为零；因此两方案在振动分辨下可区分，在边缘化后不可区分。
    Distinguishability: for a displaced equilibrium with $\Phi_P>0$ the $v=1$ yield is
    strictly positive, while the single-level scheme assigns zero there; the two
    schemes are distinguishable at vibrational resolution and indistinguishable after
    marginalization. -/
theorem Result_distinguishability (C : ComposedScheme) (b : ℕ → ℝ)
    (hb : ∀ v, b v = C.kinetics.tripletPhosphorescenceBranching)
    (hΔ : C.vibrations.Δq ≠ 0) (hP : 0 < C.kinetics.phosphorescenceYield) :
    0 < C.levelYield b 1 :=
  C.levelYield_one_pos_of_displaced b hb hΔ hP

/-- 未求和产率比等于左侧比值公式乘以振动权重。
    The un-summed level ratio is the left ratio formula times the vibrational weight. -/
theorem Result_resolvedRatio (C : ComposedScheme) (b : ℕ → ℝ)
    (hb : ∀ v, b v = C.kinetics.tripletPhosphorescenceBranching) (v : ℕ) :
    C.levelRatio b v
      = ((C.kinetics.kISC / C.kinetics.kF) *
            (C.kinetics.kP / (C.kinetics.kP + C.kinetics.kNR))) *
          C.vibrations.intensity v :=
  C.levelRatio_eq b hb v

/-- 两侧归一化恒等式的共享结构（S₁ 三分支、T₁ 两分支、Poisson 权重各自求和为 1）。
    The shared structure of both sides' normalization identities (three S₁ branches, two
    T₁ branches, and the Poisson weights each sum to one). -/
theorem Result_shared_partition (L : FluorPhos.LevelScheme) (S : ℝ) :
    (L.fluorescenceYield + L.intersystemCrossingYield + L.internalConversionYield = 1) ∧
      (L.tripletPhosphorescenceBranching + L.tripletNonradiativeYield = 1) ∧
      (∑' v : ℕ, FCPOIS.fcIntensity S v = 1) :=
  shared_partition_of_unity L S

/-- **桥前提必要性（排除点）**：若振动权重不归一（右侧求和定则失效），则边缘化不再
    回到 $\Phi_P$；该前提不可省略。
    **Necessity of the bridge premise (exclusion point).** If the vibrational weights are
    not normalized (the right sum rule fails), marginalization no longer returns
    $\Phi_P$; the premise cannot be dropped. -/
theorem Result_exclusion (L : FluorPhos.LevelScheme) (w : ℕ → ℝ)
    (hw : (∑' v : ℕ, w v) ≠ 1) (hP : L.phosphorescenceYield ≠ 0) :
    (∑' v : ℕ, L.phosphorescenceYield * w v) ≠ L.phosphorescenceYield :=
  marginal_ne_of_unnormalized L w hw hP

/-! ### Concrete numerical witnesses (nonempty witnesses) -/

/-- 具体物理常数（全部取 1，用于构造非空见证）。
    Concrete physical constants (all set to one, used to build the nonempty witness). -/
def witnessConstants : ChemLean.Kernel.PhysicalConstants where
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

/-- 具体振动模型：$m=1$、$\omega=1$、$\Delta q=1$、$h=1$，故 $S=\pi$。
    Concrete vibronic model: $m=1$, $\omega=1$, $\Delta q=1$, $h=1$, hence $S=\pi$. -/
def witnessModel : FCPOIS.DisplacedEqualFrequencyModel where
  consts := witnessConstants
  m := 1
  ω := 1
  Δq := 1
  mass_pos := by norm_num
  omega_pos := by norm_num

/-- 具体两态能级方案：$k_F=k_{ISC}=k_P=k_{NR}=1$、$k_{IC}=0$，故
    $\Phi_F=1/2$、$\Phi_P=1/4$、$\Phi_P/\Phi_F=1/2$。
    Concrete two-state level scheme: $k_F=k_{ISC}=k_P=k_{NR}=1$, $k_{IC}=0$, hence
    $\Phi_F=1/2$, $\Phi_P=1/4$, $\Phi_P/\Phi_F=1$. -/
def witnessScheme : FluorPhos.LevelScheme where
  kF := 1
  kISC := 1
  kIC := 0
  kP := 1
  kNR := 1
  kF_nonneg := by norm_num
  kISC_nonneg := by norm_num
  kIC_nonneg := by norm_num
  kP_nonneg := by norm_num
  kNR_nonneg := by norm_num
  kF_pos := by norm_num
  s1Total_pos := by norm_num
  t1Total_pos := by norm_num

/-- 具体的层级无关分支函数：所有振动能级共享 T₁ 电子分支比。
    Concrete level-independent branching function: every vibrational level shares the
    T₁ electronic branching ratio. -/
def witnessBranching : ℕ → ℝ := fun _ => witnessScheme.tripletPhosphorescenceBranching

/-- 具体组合方案。/ The concrete composed scheme. -/
def witness : ComposedScheme := ⟨witnessScheme, witnessModel⟩

/-- 见证的桥前提成立。/ The bridge premise holds for the witness. -/
theorem witness_hb : ∀ v : ℕ, witnessBranching v = witness.kinetics.tripletPhosphorescenceBranching :=
  fun _ => rfl

/-- 见证的数值：$\Phi_P=1/4$。/ Witness value: $\Phi_P=1/4$. -/
theorem witness_phosphorescenceYield : witnessScheme.phosphorescenceYield = 1 / 4 := by
  norm_num [FluorPhos.LevelScheme.phosphorescenceYield,
    FluorPhos.LevelScheme.intersystemCrossingYield,
    FluorPhos.LevelScheme.tripletPhosphorescenceBranching, FluorPhos.branchingRatio,
    FluorPhos.LevelScheme.s1Total, FluorPhos.LevelScheme.t1Total, witnessScheme]

/-- 见证的数值：$\Phi_F=1/2$。/ Witness value: $\Phi_F=1/2$. -/
theorem witness_fluorescenceYield : witnessScheme.fluorescenceYield = 1 / 2 := by
  norm_num [FluorPhos.LevelScheme.fluorescenceYield, FluorPhos.branchingRatio,
    FluorPhos.LevelScheme.s1Total, witnessScheme]

/-- 见证上边缘化恒等式取非平凡值 $1/4$（既非 0 也非 1，排除空前提假证明）。
    On the witness the marginalization identity takes the nontrivial value $1/4$
    (neither 0 nor 1, ruling out vacuous proofs). -/
theorem witness_sum : ∑' v : ℕ, witness.levelYield witnessBranching v = 1 / 4 := by
  rw [witness.levelYield_tsum witnessBranching witness_hb]
  change witnessScheme.phosphorescenceYield = 1 / 4
  exact witness_phosphorescenceYield

/-- 见证的比值：$\Phi_P/\Phi_F=1/2$，等于 $(k_{ISC}/k_F)(k_P/(k_P+k_{NR}))$。
    Witness ratio: $\Phi_P/\Phi_F=1/2$, equal to $(k_{ISC}/k_F)(k_P/(k_P+k_{NR}))$. -/
theorem witness_ratio :
    (∑' v : ℕ, witness.levelYield witnessBranching v) / witness.kinetics.fluorescenceYield
      = 1 / 2 := by
  rw [witness_sum]
  change 1 / 4 / witnessScheme.fluorescenceYield = 1 / 2
  rw [witness_fluorescenceYield]
  norm_num

/-- 见证上 $v=1$ 能级产率严格为正（谱确实展布，非退化）。
    On the witness the $v=1$ yield is strictly positive (the band is genuinely spread). -/
theorem witness_level_one_pos : 0 < witness.levelYield witnessBranching 1 := by
  have hΔ : witness.vibrations.Δq ≠ 0 := by
    norm_num [witness, witnessModel]
  have hP : 0 < witness.kinetics.phosphorescenceYield := by
    change 0 < witnessScheme.phosphorescenceYield
    rw [witness_phosphorescenceYield]
    norm_num
  exact witness.levelYield_one_pos_of_displaced witnessBranching witness_hb hΔ hP

/-- 见证的 Huang–Rhys 因子严格为正：$S=\pi>0$。
    The witness's Huang–Rhys factor is strictly positive: $S=\pi>0$. -/
theorem witness_S_pos : 0 < witness.vibrations.S := by
  have hΔ : witness.vibrations.Δq ≠ 0 := by
    norm_num [witness, witnessModel]
  have hSne : witness.vibrations.S ≠ 0 := by
    intro h
    exact hΔ ((witness.vibrations.S_eq_zero_iff).mp h)
  exact lt_of_le_of_ne witness.vibrations.S_nonneg (Ne.symm hSne)

/-- 见证的 Huang–Rhys 因子取 $\pi$。/ The witness's Huang–Rhys factor equals $\pi$. -/
theorem witness_S_eq_pi : witness.vibrations.S = Real.pi := by
  unfold FCPOIS.DisplacedEqualFrequencyModel.S FCPOIS.DisplacedEqualFrequencyModel.hbar
    FCPOIS.reducedPlanck witness witnessModel witnessConstants
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- 见证的谱不是 δ 分布：$P_0<1$。/ The witness spectrum is not a delta: $P_0<1$. -/
theorem witness_intensity_zero_lt_one : witness.vibrations.intensity 0 < 1 := by
  have hS : 0 < witness.vibrations.S := witness_S_pos
  have h0 : witness.vibrations.intensity 0 = Real.exp (-witness.vibrations.S) := by
    simp [FCPOIS.DisplacedEqualFrequencyModel.intensity, FCPOIS.fcIntensity]
  rw [h0]
  calc Real.exp (-witness.vibrations.S) < Real.exp 0 := by
        rw [Real.exp_lt_exp]
        linarith
    _ = 1 := Real.exp_zero

/-- 排除点见证：未归一化权重（$v=0$ 处权重为 2）使边缘化为 $1/2$ 而非 $\Phi_P=1/4$。
    Exclusion witness: unnormalized weights (weight 2 at $v=0$) give the marginal $1/2$
    instead of $\Phi_P=1/4$. -/
theorem exclusion_witness :
    (∑' v : ℕ, (fun v : ℕ => if v = 0 then (2 : ℝ) else 0) v) = 2 ∧
      (∑' v : ℕ, witnessScheme.phosphorescenceYield *
          (fun v : ℕ => if v = 0 then (2 : ℝ) else 0) v) = 1 / 2 := by
  have h2 : (∑' v : ℕ, (fun v : ℕ => if v = 0 then (2 : ℝ) else 0) v) = 2 := by
    rw [tsum_eq_single 0]
    · simp
    · intro b hb
      simp [hb]
  refine ⟨h2, ?_⟩
  rw [tsum_eq_single 0]
  · rw [witness_phosphorescenceYield]
    norm_num
  · intro b hb
    simp [hb]

/-- 排除点上边缘化失败：$1/2\neq 1/4=\Phi_P$。
    At the exclusion point marginalization fails: $1/2 \neq 1/4 = \Phi_P$. -/
theorem exclusion_marginal_fails :
    (∑' v : ℕ, witnessScheme.phosphorescenceYield *
        (fun v : ℕ => if v = 0 then (2 : ℝ) else 0) v)
      ≠ witnessScheme.phosphorescenceYield :=
  Result_exclusion witnessScheme
    (fun v : ℕ => if v = 0 then (2 : ℝ) else 0)
    (by rw [exclusion_witness.1]; norm_num)
    (by rw [witness_phosphorescenceYield]; norm_num)

end

end ChemRelation
