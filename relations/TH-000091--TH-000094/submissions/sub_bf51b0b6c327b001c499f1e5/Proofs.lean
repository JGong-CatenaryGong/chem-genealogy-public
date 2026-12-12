import Statements

/-!
# 关系层：证明 / Relation layer: proofs

每条组件命题都只用两侧接口的定理；桥接的代数内容只有一处：把
`2 g √(n+1)` 写成左理论的 Rabi 角频率，其余是 `RABI.resonant_probability`、
`RABI.resonant_peak`、`RABI.period` 与 `JC.prob_sum` 的直接搬运。
Every component uses only interface theorems; the only bridge algebra is
writing `2 g √(n+1)` as the left theory's Rabi angular frequency.
-/

set_option maxHeartbeats 800000

namespace ChemRelation

/-! ## ① 参数映射 / Parameter map -/

/-- JC 的劈裂就是有效 Rabi 频率。 / The JC splitting is the effective Rabi frequency. -/
theorem effRabi_eq_splitting (hbar g : ℝ) (n : ℕ) :
    JC.spectralSplitting hbar g n = effRabi hbar g n := by
  rw [JC.spectralSplitting_eq_two_mul]
  unfold JC.couplingEnergy JC.rabiFreq effRabi
  ring

/-- 有效频率严格为正（`g > 0`）。 / The effective frequency is strictly positive. -/
theorem effRabiUnit_pos {g : ℝ} (hg : 0 < g) (n : ℕ) : 0 < effRabiUnit g n := by
  unfold effRabiUnit effRabi
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := JC.sqrt_succ_pos n
  positivity

/-- 真空通道的有效频率为 `2g`。 / The vacuum-channel effective frequency is `2g`. -/
theorem effRabiUnit_vacuum {g : ℝ} (_hg : 0 < g) : effRabiUnit g vacuumChannel = 2 * g := by
  unfold effRabiUnit effRabi vacuumChannel
  norm_num

/-! ## ② 布居对应 / Population correspondence -/

/-- 左理论从基态出发的激发概率等于右理论从 `|e,n⟩` 出发的基态概率。
    Left excited probability (ground start) equals right ground probability. -/
theorem population_correspondence {g : ℝ} (hg : 0 < g) (n : ℕ) (t : ℝ) :
    RABI.excitedProbability 0 (effRabiUnit g n) t = JC.groundProb g n t := by
  have hpos : 0 < effRabiUnit g n := effRabiUnit_pos hg n
  rw [RABI.resonant_probability hpos]
  unfold JC.groundProb JC.rabiFreq
  have harg : effRabiUnit g n * t / 2 = g * Real.sqrt ((n : ℝ) + 1) * t := by
    unfold effRabiUnit effRabi
    ring
  rw [harg]

/-! ## ③ 布居互补 / Population complement -/

/-- 右理论两个布居之和为一。 / The two right-side populations sum to one. -/
theorem population_complement (g : ℝ) (n : ℕ) (t : ℝ) :
    JC.excitedProb g n t + JC.groundProb g n t = 1 :=
  JC.prob_sum g n t

/-! ## ④ 完全转移 / Complete transfer -/

/-- `t = π/Ω` 处右理论基态布居为 `1`，即完全转移。 / Complete transfer at `t = π/Ω`. -/
theorem complete_transfer {g : ℝ} (hg : 0 < g) (n : ℕ) :
    JC.groundProb g n (Real.pi / effRabiUnit g n) = 1 := by
  rw [← population_correspondence hg n (Real.pi / effRabiUnit g n)]
  exact RABI.resonant_peak (effRabiUnit_pos hg n)

/-! ## ⑤ 周期对应 / Period correspondence -/

/-- 右理论基态布居以 `2π/Ω_R` 为周期，与左理论同一周期。
    Right ground population is periodic with `2π/Ω_R`, the left period. -/
theorem period_correspondence {g : ℝ} (hg : 0 < g) (n : ℕ) (t : ℝ) :
    JC.groundProb g n (t + 2 * Real.pi / effRabiUnit g n) = JC.groundProb g n t := by
  have hw : effRabiUnit g n = 2 * (g * Real.sqrt ((n : ℝ) + 1)) := by
    unfold effRabiUnit effRabi
    ring
  have hs : Real.sqrt ((n : ℝ) + 1) ≠ 0 := ne_of_gt (JC.sqrt_succ_pos n)
  unfold JC.groundProb JC.rabiFreq
  have harg : g * Real.sqrt ((n : ℝ) + 1) * (t + 2 * Real.pi / effRabiUnit g n) =
      g * Real.sqrt ((n : ℝ) + 1) * t + Real.pi := by
    rw [hw]
    field_simp
  rw [harg, Real.sin_add_pi]
  ring

/-! ## ⑥ 真空通道与共振前提 / Vacuum channel and the resonance premise -/

/-- `n = 0` 时有效频率为 `2g` 且为正。 / At `n = 0` the effective frequency is `2g > 0`. -/
theorem vacuum_nonzero {g : ℝ} (hg : 0 < g) :
    effRabiUnit g vacuumChannel = 2 * g ∧ 0 < effRabiUnit g vacuumChannel :=
  ⟨effRabiUnit_vacuum hg, by rw [effRabiUnit_vacuum hg]; linarith⟩

/-- 有失谐时左理论转移振幅严格小于一。 / Detuning caps the left transfer below one. -/
theorem detuning_caps_transfer {Delta Omega : ℝ} (hO : Omega ≠ 0) (hD : Delta ≠ 0) :
    RABI.transferAmplitude Delta Omega < 1 :=
  RABI.transferAmplitude_lt_one hO hD

/-! ## 命题包装 / Statement wrappers -/

theorem splittingMatchStatement_proof : splittingMatchStatement :=
  effRabi_eq_splitting

theorem populationStatement_proof : populationStatement := by
  intro g n t hg
  exact population_correspondence hg n t

theorem complementStatement_proof : complementStatement := by
  intro g n t
  exact population_complement g n t

theorem transferStatement_proof : transferStatement := by
  intro g n hg
  exact complete_transfer hg n

theorem periodStatement_proof : periodStatement := by
  intro g n t hg
  exact period_correspondence hg n t

theorem vacuumStatement_proof : vacuumStatement := by
  intro g hg
  exact vacuum_nonzero hg

theorem detuningStatement_proof : detuningStatement := by
  intro Delta Omega hO hD
  exact detuning_caps_transfer hO hD

/-- 主命题成立。 / The main proposition holds. -/
theorem Result_proof (hbar g : ℝ) (n : ℕ) : Result hbar g n := by
  refine ⟨effRabi_eq_splitting hbar g n, ?_⟩
  intro hh hg
  exact ⟨population_correspondence hg n, complete_transfer hg n,
    period_correspondence hg n, fun t => population_complement g n t,
    effRabiUnit_pos hg n, effRabiUnit_vacuum hg⟩

/-- 非空见证：`ħ = 1`、`g = 1/2`、`n = 0` 时劈裂与有效频率均为 `1`，
    `t = π/2` 处两侧布居相同，`t = π` 处完全转移。
    Nonempty witness at `ħ = 1`, `g = 1/2`, `n = 0`. -/
theorem witness : witnessStatement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [JC.spectralSplitting_eq_two_mul]
    unfold JC.couplingEnergy JC.rabiFreq
    norm_num
  · unfold effRabiUnit effRabi
    norm_num
  · have hv : effRabiUnit (1 / 2) 0 = 1 := by
      unfold effRabiUnit effRabi
      norm_num
    have h := population_correspondence (g := 1 / 2) (by norm_num) 0 (Real.pi / 2)
    rw [hv] at h
    exact h
  · have hv : effRabiUnit (1 / 2) 0 = 1 := by
      unfold effRabiUnit effRabi
      norm_num
    have h := complete_transfer (g := 1 / 2) (by norm_num) 0
    rw [hv, div_one] at h
    exact h

end ChemRelation
