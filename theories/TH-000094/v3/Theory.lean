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
import Proofs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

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
