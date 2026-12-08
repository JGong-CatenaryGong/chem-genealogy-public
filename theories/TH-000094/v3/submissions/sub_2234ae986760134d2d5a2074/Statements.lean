/-
  TH-000094 — Jaynes–Cummings 缀饰态与真空 Rabi 劈裂
  Jaynes–Cummings dressed states and vacuum Rabi splitting

  `Statements.lean`：主结果的命题级陈述（供机械核对与关系分析）。
  Statement-level (Prop-valued) forms of the main results, for mechanical
  cross-checking and relation analysis. 证明在 `Theory.lean`。
-/
import Definitions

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
