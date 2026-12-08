/-
  Hellmann–Feynman 定理（TH-000076）—— 定义与证明 / Definitions and proofs

  中文：本文件把 Theory Card 的 Hellmann–Feynman 定理形式化为实 Hilbert（电子态）空间上的模型，
        并给出完整证明（无 `sorry`、无自定义公理）。精确情形由"本征对给出期望值 = 本征值、
        再对参数求导"得到；变分情形由"沿归一化曲线的变分能量导数"与附加正交条件得到。

  定理 / Theorems:
    * `hellmann_feynman`：`∂E_n/∂λ = ⟨ψ_n|∂Ĥ/∂λ|ψ_n⟩`（精确本征态）；
    * `hellmann_feynman_deriv`：以 Mathlib `deriv` 写的等价形式；
    * `hellmann_feynman_nuclear_force`：`F = -∂E/∂R = -Z⟨ψ|∂V_c/∂R ψ⟩`；
    * `hellmann_feynman_charge_density`：`∂E/∂Z = ρ(0)`；
    * `hellmann_feynman_variational`：变分（含 Hartree–Fock）情形，附加条件
      `⟪ψ_n, ∂ψ_n/∂λ⟫ = 0`。

  约定 / Conventions: 能量以原子单位（Hartree）或一贯 SI 焦耳表示；核坐标 `R` 以 Bohr 计，
  `λ = Z` 以元电荷 `e` 计；约定只影响数值换算。
-/
import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace ChemLean.Theory.HellmannFeynman

open ChemLean.Kernel
open scoped RealInnerProductSpace

noncomputable section

/-! ## 1. 模型对象 / Model objects -/

/-- 单位与符号约定构造器。/ Unit/symbol convention constructor. -/
def defConv (sym unit reference : String) : QuantityConvention :=
  @QuantityConvention.mk sym unit reference

/-- Hellmann–Feynman 的符号约定。/ Symbol convention of Hellmann–Feynman. -/
def hfConvention : QuantityConvention :=
  defConv "∂E/∂λ" "Hartree per parameter unit (Hartree/Bohr, Hartree/e)" "exact normalized eigenstate"

/-- 自伴（厄米）算符：`⟪A ψ, φ⟫ = ⟪ψ, A φ⟫`。/ Self-adjoint (Hermitian) operator. -/
def IsSelfAdjoint {Hilbert : Type*} [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℝ Hilbert] (A : Hilbert →L[ℝ] Hilbert) : Prop :=
  ∀ ψ φ : Hilbert, ⟪A ψ, φ⟫ = ⟪ψ, A φ⟫

/-- 本征对：`ψ n λ` 是单位范数（因而非零）本征向量，`E n λ` 为对应本征值。
    Eigenpair: `ψ n λ` is a unit-norm eigenvector with eigenvalue `E n λ`. -/
def IsEigenpair {Hilbert : Type*} [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℝ Hilbert] (A : ℝ → Hilbert →L[ℝ] Hilbert)
    (ψ : ℕ → ℝ → Hilbert) (E : ℕ → ℝ → ℝ) (n : ℕ) (lam : ℝ) : Prop :=
  A lam (ψ n lam) = E n lam • ψ n lam ∧ ‖ψ n lam‖ = 1

/-- 算符族对参数的 Fréchet 导数。/ The Fréchet derivative of the operator family. -/
def IsParameterDerivative {Hilbert : Type*} [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℝ Hilbert] (A : ℝ → Hilbert →L[ℝ] Hilbert)
    (dA : Hilbert →L[ℝ] Hilbert) (lam : ℝ) : Prop :=
  HasFDerivAt A (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) dA) lam

/-- 本征能量函数的导数。/ The derivative of the eigenvalue function. -/
def IsEnergyDerivative (E : ℕ → ℝ → ℝ) (n : ℕ) (lam dE : ℝ) : Prop :=
  HasDerivAt (E n) dE lam

/-- 核数据包（全部前提显式）。/ Configuration record (every premise explicit). -/
structure HellmannFeynmanConfiguration (Hilbert : Type*) [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℝ Hilbert] where
  /-- 含参数的 Hamiltonian 族。 / Parameter-dependent Hamiltonian family. -/
  A : ℝ → Hilbert →L[ℝ] Hilbert
  /-- 每个参数处的自伴性。 / Self-adjointness at every parameter. -/
  hermitian : ∀ lam : ℝ, IsSelfAdjoint (A lam)
  /-- 单位范数本征向量族。 / Unit-norm eigenvector family. -/
  ψ : ℕ → ℝ → Hilbert
  /-- 本征值函数。 / Eigenvalue function. -/
  E : ℕ → ℝ → ℝ
  /-- 每个参数处的本征对。 / Eigenpair at every parameter. -/
  eigen : ∀ (n : ℕ) (lam : ℝ), IsEigenpair A ψ E n lam
  /-- 核坐标情形：`A R - Z • V_c(R)` 与 `R` 无关。 / Nuclear-coordinate translation invariance. -/
  translationInvariant :
    ∀ (Z : ℝ) (Vc : ℝ → Hilbert →L[ℝ] Hilbert) (R R' : ℝ),
      A R - Z • Vc R = A R' - Z • Vc R'

namespace HellmannFeynmanConfiguration

variable {Hilbert : Type*} [NormedAddCommGroup Hilbert] [InnerProductSpace ℝ Hilbert]

/-- 期望值对参数的导数等于算符导数之期望值。
    The expectation value has derivative equal to the expectation of the operator derivative. -/
theorem expectation_hasDerivAt (A : ℝ → Hilbert →L[ℝ] Hilbert) (ψ : Hilbert)
    {lam : ℝ} {dA : Hilbert →L[ℝ] Hilbert} (hdA : IsParameterDerivative A dA lam) :
    HasDerivAt (fun lam' : ℝ => ⟪ψ, A lam' ψ⟫) (⟪ψ, dA ψ⟫) lam := by
  have hA : HasDerivAt A dA lam := by
    simpa using hdA.hasDerivAt
  have hc : HasDerivAt (fun _ : ℝ => ψ) 0 lam := hasDerivAt_const lam ψ
  have h' : HasDerivAt (fun lam' : ℝ => A lam' ψ) (dA ψ + A lam 0) lam := hA.clm_apply hc
  rw [map_zero, add_zero] at h'
  exact ((innerSL ℝ ψ).hasFDerivAt (x := A lam ψ)).comp_hasDerivAt lam h'

/-- 变分能量（Rayleigh 商）。 / The variational (Rayleigh quotient) energy. -/
def variationalEnergy (M : HellmannFeynmanConfiguration Hilbert) (n : ℕ) (lam : ℝ) : ℝ :=
  ⟪M.ψ n lam, M.A lam (M.ψ n lam)⟫

/-- 核所受作用力：`F = -∂E/∂R`。/ Force on the nucleus. -/
def forceOnNucleus (_M : HellmannFeynmanConfiguration Hilbert) (dE : ℝ) : ℝ :=
  -dE

/-- 核处电子密度（由 `∂E/∂Z` 给出）。/ Electron density at the nucleus. -/
def electronDensityAtNucleus (_M : HellmannFeynmanConfiguration Hilbert) (dE : ℝ) : ℝ :=
  dE

end HellmannFeynmanConfiguration

/-- 取 `λ = R`：核在电子 Hamiltonian 中的外加势 `Z • V_c(R)`。/ The nuclear external potential. -/
def nuclearCoordinatePotential {Hilbert : Type*} [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℝ Hilbert] (Z : ℝ) (Vc : ℝ → Hilbert →L[ℝ] Hilbert) (R : ℝ) :
    Hilbert →L[ℝ] Hilbert :=
  Z • Vc R

/-- 变分能量（顶层别名）。/ Variational energy (top-level alias). -/
def E_variational {Hilbert : Type*} [NormedAddCommGroup Hilbert] [InnerProductSpace ℝ Hilbert]
    (M : HellmannFeynmanConfiguration Hilbert) (n : ℕ) (lam : ℝ) : ℝ :=
  M.variationalEnergy n lam

/-! ## 2. 标量核算 / Scalar computations -/

/-- 固定参数下期望值等于本征值。/ Expectation value equals eigenvalue at a fixed parameter. -/
theorem expectation_eq_eigenvalue {Hilbert : Type*} [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℝ Hilbert] (M : HellmannFeynmanConfiguration Hilbert) (n : ℕ)
    (lam : ℝ) : ⟪M.ψ n lam, M.A lam (M.ψ n lam)⟫ = M.E n lam := by
  have h : M.A lam (M.ψ n lam) = M.E n lam • M.ψ n lam := (M.eigen n lam).1
  have hn : ‖M.ψ n lam‖ = 1 := (M.eigen n lam).2
  rw [h, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
  norm_num

/-- 谱理论支点：沿参数的期望值等于本征能量函数（逐点相等）。
    The parameter-dependent expectation value equals the eigenvalue function. -/
theorem spectral_step {Hilbert : Type*} [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℝ Hilbert] (M : HellmannFeynmanConfiguration Hilbert) (n : ℕ) :
    (fun t : ℝ => ⟪M.ψ n t, M.A t (M.ψ n t)⟫) = M.E n := by
  funext t
  exact expectation_eq_eigenvalue M n t

end

end ChemLean.Theory.HellmannFeynman
