/-
  TH-000094 — Jaynes–Cummings 缀饰态与真空 Rabi 劈裂
  Jaynes–Cummings dressed states and vacuum Rabi splitting

  `Definitions.lean`：共振 JC 模型在二维不变子空间上的共享定义。
  Shared definitions for the resonant JC model restricted to a two-dimensional
  invariant subspace spanned by `|e,n⟩` and `|g,n+1⟩`.
-/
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
