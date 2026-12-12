import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-
  TH-000094 — Jaynes–Cummings 缀饰态与真空 Rabi 劈裂
  Jaynes–Cummings dressed states and vacuum Rabi splitting

  `Definitions.lean`：共振 JC 模型在二维不变子空间上的共享定义。
  Shared definitions for the resonant JC model restricted to a two-dimensional
  invariant subspace spanned by `|e,n⟩` and `|g,n+1⟩`.
-/

noncomputable section

namespace JC

open ChemLean.Kernel

/-! ## 二维不变子空间 / The two-dimensional invariant subspace -/

/-- 不变子空间中的态：`exc` 为 `|e,n⟩` 上的振幅，`gnd` 为 `|g,n+1⟩` 上的振幅。
    A state in the invariant subspace: `exc` is the amplitude on `|e,n⟩` and `gnd`
    the amplitude on `|g,n+1⟩`. -/
structure Amp where
  /-- `|e,n⟩` 上的振幅 / amplitude on `|e,n⟩` -/
  exc : ℝ
  /-- `|g,n+1⟩` 上的振幅 / amplitude on `|g,n+1⟩` -/
  gnd : ℝ

@[ext]
theorem Amp.ext {u v : Amp} (h1 : u.exc = v.exc) (h2 : u.gnd = v.gnd) : u = v := by
  cases u; cases v; simp_all

/-- 数乘 / scalar multiplication -/
def smul (c : ℝ) (v : Amp) : Amp := ⟨c * v.exc, c * v.gnd⟩

/-- 零态 / the zero state -/
def zeroAmp : Amp := ⟨0, 0⟩

/-- 数乘的结合律 / associativity of scalar multiplication -/
theorem smul_smul (a b : ℝ) (v : Amp) : smul a (smul b v) = smul (a * b) v := by
  ext <;> simp [smul] <;> ring

/-- 分量内积 `⟨u,v⟩ = u_e v_e + u_g v_g` / component inner product -/
def dot (u v : Amp) : ℝ := u.exc * v.exc + u.gnd * v.gnd

/-- 共振 Rabi 角频率 `g√(n+1)`，单位 rad/s。 / Resonant Rabi angular frequency `g√(n+1)`. -/
def rabiFreq (g : ℝ) (n : ℕ) : ℝ :=
  g * Real.sqrt ((n : ℝ) + 1)

/-- 缀饰态能量偏移 `ℏg√(n+1)`（相干 SI 数值，单位 J）。
    Dressed-state energy offset `ℏg√(n+1)` (coherent-SI value, joule). -/
def couplingEnergy (hbar g : ℝ) (n : ℕ) : ℝ :=
  hbar * rabiFreq g n

/-- 相互作用哈密顿量耦合：`(v_e, v_g) ↦ (c v_g, c v_e)`，即扣共同能量后的 `c·σ_x`，
    `c = ℏg√(n+1)`。`c·σ_x` 在 `(|e,n⟩, |g,n+1⟩)` 基下把两个分量互换。
    Interaction coupling `(v_e, v_g) ↦ (c v_g, c v_e)`, i.e. `c·σ_x` with
    `c = ℏg√(n+1)` after subtracting the common energy. -/
def coupling (c : ℝ) (v : Amp) : Amp := ⟨c * v.gnd, c * v.exc⟩

/-- 扣除共同模能后，`H_int` 在不变子空间上的作用。 / Action of `H_int` on the subspace. -/
def interaction (hbar g : ℝ) (n : ℕ) : Amp → Amp := coupling (couplingEnergy hbar g n)

/-- 归一化系数 `1/√2`。 / Normalisation coefficient `1/√2`. -/
def invSqrt2 : ℝ := 1 / Real.sqrt 2

/-- 缀饰态 `(|e,n⟩ + |g,n+1⟩)/√2`。 / Dressed state `(|e,n⟩+|g,n+1⟩)/√2`. -/
def dressedPlus : Amp := ⟨invSqrt2, invSqrt2⟩

/-- 缀饰态 `(|e,n⟩ - |g,n+1⟩)/√2`。 / Dressed state `(|e,n⟩-|g,n+1⟩)/√2`. -/
def dressedMinus : Amp := ⟨invSqrt2, -invSqrt2⟩

/-- 裸基矢 `|e,n⟩`，用作非平凡性对照。 / Bare vector `|e,n⟩`, a nontriviality control. -/
def bareE : Amp := ⟨1, 0⟩

/-- 裸基矢 `|g,n+1⟩`。 / Bare vector `|g,n+1⟩`. -/
def bareG : Amp := ⟨0, 1⟩

/-- 两个缀饰本征值之差 `λ₊ - λ₋ = 2ℏg√(n+1)`。 / Splitting `λ₊ - λ₋ = 2ℏg√(n+1)`. -/
def spectralSplitting (hbar g : ℝ) (n : ℕ) : ℝ :=
  couplingEnergy hbar g n - (-(couplingEnergy hbar g n))

/-- 从 `|e,n⟩` 出发的激发态布居 `P_e(t) = cos²(g√(n+1) t)`。
    Excited-state population `P_e(t) = cos²(g√(n+1) t)` starting from `|e,n⟩`. -/
def excitedProb (g : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.cos (rabiFreq g n * t) ^ 2

/-- 对应的基态布居 `P_g(t) = sin²(g√(n+1) t)`。 / Ground-state population `P_g(t)`. -/
def groundProb (g : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.sin (rabiFreq g n * t) ^ 2

/-! ## 单位与约定 / Units and conventions -/

/-- 能量约定：能量以 `ℏ·(角频率)` 的相干数值表示，共同模能已扣除。
    Energy convention: energies are coherent values of `ℏ·(angular frequency)` with
    the common mode energy subtracted. -/
def energyConvention : QuantityConvention :=
  { symbol := "E"
    unit := "J, represented as hbar * (angular frequency in rad/s)"
    reference := "common mode energy subtracted; zero at the bare two-level degeneracy" }

/-- 劈裂约定：`ΔE = λ₊ - λ₋`，即两个缀饰本征值之差。 / Splitting convention `ΔE = λ₊ - λ₋`. -/
def splittingConvention : QuantityConvention :=
  { symbol := "ΔE_n"
    unit := "J"
    reference := "difference of the two dressed eigenvalues of H_int on the subspace" }

/-- 量纲检查：`ℏ`（作用量）乘以角频率（`T⁻¹`）得到能量量纲。
    Dimension check: action times angular frequency is energy. -/
theorem action_mul_frequency_eq_energy :
    Dimension.action + Dimension.frequency = Dimension.energy := by
  decide

end JC
/-
  TH-000094 — Jaynes–Cummings 缀饰态与真空 Rabi 劈裂
  Jaynes–Cummings dressed states and vacuum Rabi splitting

  `Proofs.lean`：基础引理与辅助估计。 / Basic lemmas and auxiliary estimates.
-/

noncomputable section

namespace JC

open ChemLean.Kernel

/-! ## `1/√2` 的代数性质 / Algebra of `1/√2` -/

/-- `1/√2 > 0`。 / `1/√2` is positive. -/
theorem invSqrt2_pos : 0 < invSqrt2 := by
  have : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  simp only [invSqrt2]
  positivity

/-- `(1/√2)² = 1/2`。 / `(1/√2)² = 1/2`. -/
theorem invSqrt2_sq : invSqrt2 * invSqrt2 = 1 / 2 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    rw [← pow_two]
    exact Real.sq_sqrt (by norm_num)
  have h1 : invSqrt2 = (Real.sqrt 2)⁻¹ := by simp [invSqrt2, one_div]
  rw [h1, ← mul_inv, hs]
  norm_num

/-- `1/√2 ≠ 0`。 / `1/√2` is nonzero. -/
theorem invSqrt2_ne_zero : invSqrt2 ≠ 0 := ne_of_gt invSqrt2_pos

/-! ## 公共因子 `√(n+1)` 与 `g√(n+1)` / The common factors -/

/-- `√(n+1) > 0`。 / `√(n+1)` is positive. -/
theorem sqrt_succ_pos (n : ℕ) : 0 < Real.sqrt ((n : ℝ) + 1) :=
  Real.sqrt_pos.2 (by positivity)

/-- 平方根严格单调地抬升光子数。 / The square root is strictly increasing in `n`. -/
theorem sqrt_succ_lt_sqrt_succ_succ (n : ℕ) :
    Real.sqrt ((n : ℝ) + 1) < Real.sqrt (((n + 1 : ℕ)) + 1) := by
  have h : (n : ℝ) + 1 < ((n + 1 : ℕ) : ℝ) + 1 := by
    push_cast
    linarith
  exact Real.sqrt_lt_sqrt (by positivity) h

/-- 耦合能量 `ℏg√(n+1)` 在 `ℏ > 0`、`g > 0` 下为正。 / Positivity of the coupling energy. -/
theorem couplingEnergy_pos {hbar g : ℝ} (hh : 0 < hbar) (hg : 0 < g) (n : ℕ) :
    0 < couplingEnergy hbar g n := by
  unfold couplingEnergy rabiFreq
  exact mul_pos hh (mul_pos hg (sqrt_succ_pos n))

/-- 耦合能量关于 `g` 严格单调。 / Strict monotonicity of the coupling energy in `g`. -/
theorem couplingEnergy_strictMono {hbar : ℝ} (hh : 0 < hbar) {g₁ g₂ : ℝ} (h : g₁ < g₂)
    (n : ℕ) : couplingEnergy hbar g₁ n < couplingEnergy hbar g₂ n := by
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := sqrt_succ_pos n
  have hr : rabiFreq g₁ n < rabiFreq g₂ n := by
    unfold rabiFreq
    exact mul_lt_mul_of_pos_right h hs
  unfold couplingEnergy
  exact mul_lt_mul_of_pos_left hr hh

/-- 劈裂恰好是耦合能量的两倍。 / The splitting is twice the coupling energy. -/
theorem spectralSplitting_eq_two_mul (hbar g : ℝ) (n : ℕ) :
    spectralSplitting hbar g n = 2 * couplingEnergy hbar g n := by
  unfold spectralSplitting
  ring

/-! ## 缀饰基的正交归一性 / Orthonormality of the dressed basis -/

theorem dot_self_dressedPlus : dot dressedPlus dressedPlus = 1 := by
  unfold dot dressedPlus
  nlinarith [invSqrt2_sq]

theorem dot_self_dressedMinus : dot dressedMinus dressedMinus = 1 := by
  unfold dot dressedMinus
  nlinarith [invSqrt2_sq]

theorem dot_dressedPlus_dressedMinus : dot dressedPlus dressedMinus = 0 := by
  unfold dot dressedPlus dressedMinus
  nlinarith [invSqrt2_sq]

end JC
/-
  TH-000094 — Jaynes–Cummings 缀饰态与真空 Rabi 劈裂
  Jaynes–Cummings dressed states and vacuum Rabi splitting

  `Statements.lean`：主结果的命题级陈述（供机械核对与关系分析）。
  Statement-level (Prop-valued) forms of the main results, for mechanical
  cross-checking and relation analysis. 证明在 `Theory.lean`。
-/

noncomputable section

namespace JC

open ChemLean.Kernel

/-- ① 缀饰态是本征态，且本征值间隔为 `2ℏg√(n+1)`。
    ① The dressed states are eigenvectors and the eigenvalue separation is
    `2ℏg√(n+1)`. -/
def dressedSplittingStatement : Prop :=
  ∀ (hbar g : ℝ) (n : ℕ), hbar ≠ 0 → 0 < g →
    interaction hbar g n dressedPlus = smul (couplingEnergy hbar g n) dressedPlus ∧
      interaction hbar g n dressedMinus
        = smul (-(couplingEnergy hbar g n)) dressedMinus ∧
      spectralSplitting hbar g n = 2 * hbar * g * Real.sqrt ((n : ℝ) + 1)

/-- ② 真空 `n = 0` 时劈裂为 `2ℏg`，不为零。 / ② At `n = 0` the splitting is `2ℏg`. -/
def vacuumSplittingStatement : Prop :=
  ∀ (hbar g : ℝ), 0 < g → spectralSplitting hbar g 0 = 2 * hbar * g

/-- ③ `g > 0`、`ℏ > 0` 时劈裂对一切 `n` 严格为正。 / ③ Positive splitting for every `n`. -/
def splittingPosStatement : Prop :=
  ∀ (hbar g : ℝ), 0 < hbar → 0 < g → ∀ n : ℕ, 0 < spectralSplitting hbar g n

/-- ④ 劈裂关于耦合常数 `g` 严格单调递增。 / ④ Strict monotonicity of the splitting in `g`. -/
def splittingMonotoneStatement : Prop :=
  ∀ (hbar : ℝ), 0 < hbar → ∀ g₁ g₂ : ℝ, g₁ < g₂ → ∀ n : ℕ,
    spectralSplitting hbar g₁ n < spectralSplitting hbar g₂ n

/-- ⑤ 平方形式 `(g√(n+1))² = g²(n+1)`。 / ⑤ `(g√(n+1))² = g²(n+1)`. -/
def rabiFreqSqStatement : Prop :=
  ∀ (g : ℝ) (n : ℕ), rabiFreq g n ^ 2 = g ^ 2 * ((n : ℝ) + 1)

/-- ⑥ 耦合算符的平方是标量：`A² = (ℏg√(n+1))²·I`。 / ⑥ `A² = c²·I` on the subspace. -/
def couplingSqStatement : Prop :=
  ∀ (c : ℝ) (v : Amp), coupling c (coupling c v) = smul (c ^ 2) v

/-- ⑥′ 耦合算符的谱恰为 `{+c, -c}`：任何非零本征矢的本征值只能是 `±ℏg√(n+1)`。
    ⑥′ The spectrum of the coupling operator is exactly `{+c, -c}`. -/
def eigenvalueCompleteStatement : Prop :=
  ∀ (c lam : ℝ) (v : Amp), v ≠ zeroAmp → coupling c v = smul lam v → lam = c ∨ lam = -c

/-- ⑦ 概率守恒 `P_e + P_g = 1`。 / ⑦ Population conservation `P_e + P_g = 1`. -/
def probSumStatement : Prop :=
  ∀ (g : ℝ) (n : ℕ) (t : ℝ), excitedProb g n t + groundProb g n t = 1

/-- ⑧ 初值 `P_e(0) = 1`。 / ⑧ Initial condition `P_e(0) = 1`. -/
def excitedProbZeroStatement : Prop :=
  ∀ (g : ℝ) (n : ℕ), excitedProb g n 0 = 1

/-- ⑨ Rabi 振荡的倍角形式 `P_e = (1 + cos(2g√(n+1)t))/2`。
    ⑨ Rabi oscillation in double-angle form. -/
def rabiFlopStatement : Prop :=
  ∀ (g : ℝ) (n : ℕ) (t : ℝ),
    excitedProb g n t = (1 + Real.cos (2 * rabiFreq g n * t)) / 2

/-- ⑩ `|e,n⟩` 振幅满足 `d/dt cos(g√(n+1)t) = -g√(n+1) sin(g√(n+1)t)`。
    ⑩ The amplitude obeys the Rabi-oscillation derivative relation. -/
def amplitudeOdeStatement : Prop :=
  ∀ (g : ℝ) (n : ℕ) (t : ℝ),
    HasDerivAt (fun s : ℝ => Real.cos (rabiFreq g n * s))
      (-(rabiFreq g n) * Real.sin (rabiFreq g n * t)) t

/-- ⑪ 缀饰态是正交归一的。 / ⑪ The dressed states are orthonormal. -/
def dressedOrthonormalStatement : Prop :=
  dot dressedPlus dressedPlus = 1 ∧ dot dressedMinus dressedMinus = 1 ∧
    dot dressedPlus dressedMinus = 0

/-- ⑫ 非平凡性：`(|e,n⟩+|g,n+1⟩)/√2` 不是裸基矢 `|e,n⟩`。
    ⑫ Nontriviality: the dressed state differs from the bare vector. -/
def dressedNotBasisStatement : Prop :=
  dressedPlus ≠ bareE ∧ dressedMinus ≠ bareG

end JC
/-
  TH-000094 — Jaynes–Cummings 缀饰态与真空 Rabi 劈裂
  Jaynes–Cummings dressed states and vacuum Rabi splitting

  `Theory.lean`：主定理。 / The main theorems.

  理论要点（据 Theory Card 中文表述）：共振、单模、旋转波近似下，`H_int` 保持激发数，
  在 `|e,n⟩`、`|g,n+1⟩` 张成的二维不变子空间上扣除共同能量后正比于 `σ_x`；
  其本征态为 `(|e,n⟩±|g,n+1⟩)/√2`，本征值间隔为 `2ℏg√(n+1)`，故 `n = 0` 时仍为 `2ℏg`。
  Key points: at resonance, one mode, RWA, `H_int` conserves excitation number and acts
  as `σ_x` on the subspace; eigenvectors are `(|e,n⟩±|g,n+1⟩)/√2` with separation
  `2ℏg√(n+1)`, hence `2ℏg` in vacuum.
-/

noncomputable section

namespace JC

open ChemLean.Kernel

/-! ## ① 缀饰态本征方程与劈裂 / Dressed eigen-equations and splitting -/

/-- 主定理：`(|e,n⟩±|g,n+1⟩)/√2` 是本征态，`λ± = ±ℏg√(n+1)`，间隔 `2ℏg√(n+1)`。
    Main theorem: the dressed combinations are eigenvectors with eigenvalues
    `±ℏg√(n+1)` and separation `2ℏg√(n+1)`. -/
theorem dressed_splitting : dressedSplittingStatement := by
  intro hbar g n _ hg
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp [interaction, coupling, smul, dressedPlus]
  · ext <;> simp [interaction, coupling, smul, dressedMinus]
  · unfold spectralSplitting couplingEnergy rabiFreq
    ring

/-- ② 真空 Rabi 劈裂：`n = 0` 时 `ΔE = 2ℏg ≠ 0`。 / Vacuum Rabi splitting. -/
theorem vacuum_splitting : vacuumSplittingStatement := by
  intro hbar g _
  have hs : Real.sqrt (((0 : ℕ) : ℝ) + 1) = 1 := by
    norm_num
  unfold spectralSplitting couplingEnergy rabiFreq
  rw [hs]
  ring

/-- ③ 劈裂对一切光子数严格为正。 / The splitting is positive for every `n`. -/
theorem splitting_pos : splittingPosStatement := by
  intro hbar g hh hg n
  have hc := couplingEnergy_pos hh hg n
  rw [spectralSplitting_eq_two_mul]
  linarith

/-- ④ 劈裂关于耦合常数严格单调。 / Strict monotonicity in the coupling constant. -/
theorem splitting_strictMono : splittingMonotoneStatement := by
  intro hbar hh g₁ g₂ h n
  have hc := couplingEnergy_strictMono hh h n
  rw [spectralSplitting_eq_two_mul, spectralSplitting_eq_two_mul]
  linarith

/-! ## ⑤–⑥ 平方与算符代数 / Squares and operator algebra -/

/-- ⑤ `(g√(n+1))² = g²(n+1)`。 / Square of the Rabi frequency. -/
theorem rabi_freq_sq : rabiFreqSqStatement := by
  intro g n
  unfold rabiFreq
  rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- ⑥ 扣共同能量后的耦合算符满足 `A² = c²·I`，这正是 `σ_x² = 1` 的体现。
    ⑥ The coupling operator squares to a scalar: `A² = c²·I`. -/
theorem coupling_sq : couplingSqStatement := by
  intro c v
  ext <;> simp [coupling, smul] <;> ring

/-- ⑥′ 谱完全性：`A = c·σ_x` 的非零本征矢只能取 `±c`，即二维子空间的两个缀饰态穷尽谱。
    ⑥′ Spectral completeness: the only eigenvalues are `±c`; the two dressed states
    exhaust the spectrum of the subspace operator. -/
theorem eigenvalue_complete : eigenvalueCompleteStatement := by
  intro c lam v hv h
  have h1 : c * v.gnd = lam * v.exc := by
    have := congrArg Amp.exc h
    simpa [coupling, smul] using this
  have h2 : c * v.exc = lam * v.gnd := by
    have := congrArg Amp.gnd h
    simpa [coupling, smul] using this
  have he : lam * lam * v.exc = c * c * v.exc := by
    calc lam * lam * v.exc = lam * (lam * v.exc) := by ring
      _ = lam * (c * v.gnd) := by rw [h1]
      _ = c * (lam * v.gnd) := by ring
      _ = c * (c * v.exc) := by rw [h2]
      _ = c * c * v.exc := by ring
  have hgm : lam * lam * v.gnd = c * c * v.gnd := by
    calc lam * lam * v.gnd = lam * (lam * v.gnd) := by ring
      _ = lam * (c * v.exc) := by rw [← h2]
      _ = c * (lam * v.exc) := by ring
      _ = c * (c * v.gnd) := by rw [← h1]
      _ = c * c * v.gnd := by ring
  have hsq : lam * lam = c * c := by
    rcases eq_or_ne v.exc 0 with h0 | h0
    · have hg0 : v.gnd ≠ 0 := by
        intro hgg
        exact hv (by ext <;> simp [zeroAmp, h0, hgg])
      exact mul_right_cancel₀ hg0 hgm
    · exact mul_right_cancel₀ h0 he
  have hfac : (lam - c) * (lam + c) = 0 := by nlinarith [hsq]
  rcases mul_eq_zero.mp hfac with h1 | h1
  · left; linarith
  · right; linarith

/-! ## ⑦–⑨ 布居振荡 / Population oscillations -/

/-- ⑦ `cos² + sin² = 1`，即概率守恒。 / Population conservation. -/
theorem prob_sum : probSumStatement := by
  intro g n t
  have h := Real.sin_sq_add_cos_sq (rabiFreq g n * t)
  unfold excitedProb groundProb
  linarith

/-- ⑧ 初值 `P_e(0) = 1`：从 `|e,n⟩` 出发。 / Initial value `P_e(0) = 1`. -/
theorem excited_prob_zero : excitedProbZeroStatement := by
  intro g n
  unfold excitedProb
  simp

/-- ⑨ 倍角形式：`cos²θ = (1 + cos 2θ)/2`。 / Double-angle form of the flop. -/
theorem rabi_flop : rabiFlopStatement := by
  intro g n t
  have harg : 2 * (rabiFreq g n * t) = 2 * rabiFreq g n * t := by ring
  have hcos : Real.cos (2 * (rabiFreq g n * t))
      = 2 * Real.cos (rabiFreq g n * t) ^ 2 - 1 := Real.cos_two_mul _
  unfold excitedProb
  rw [← harg, hcos]
  ring

/-- ⑩ 振幅的导数关系（Rabi 振荡的常微分方程解）。 / Derivative of the amplitude. -/
theorem amplitude_ode : amplitudeOdeStatement := by
  intro g n t
  have h1 : HasDerivAt (fun s : ℝ => rabiFreq g n * s) (rabiFreq g n) t := by
    simpa using (hasDerivAt_id t).const_mul (rabiFreq g n)
  have h2 := h1.cos
  convert h2 using 1
  ring

/-! ## ⑪–⑫ 正交归一与非平凡性 / Orthonormality and nontriviality -/

/-- ⑪ 缀饰基正交归一。 / The dressed basis is orthonormal. -/
theorem dressed_orthonormal : dressedOrthonormalStatement :=
  ⟨dot_self_dressedPlus, dot_self_dressedMinus, dot_dressedPlus_dressedMinus⟩

/-- ⑫ 缀饰态不是裸基矢，说明结果不能由定义展开直接得到。
    ⑫ The dressed states are not the bare vectors: the result is not a definitional
    triviality. -/
theorem dressed_not_basis : dressedNotBasisStatement := by
  constructor
  · intro h
    have hg : dressedPlus.gnd = bareE.gnd := by rw [h]
    have hpos : dressedPlus.gnd = invSqrt2 := rfl
    rw [hpos] at hg
    have hz : invSqrt2 = 0 := by simpa [bareE] using hg
    exact absurd hz invSqrt2_ne_zero
  · intro h
    have hg : dressedMinus.exc = bareG.exc := by rw [h]
    have hpos : dressedMinus.exc = invSqrt2 := rfl
    rw [hpos] at hg
    have hz : invSqrt2 = 0 := by simpa [bareG] using hg
    exact absurd hz invSqrt2_ne_zero

end JC
