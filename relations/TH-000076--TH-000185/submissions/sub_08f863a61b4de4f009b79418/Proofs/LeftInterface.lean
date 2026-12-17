/-
Interface copy — LEFT theory (TH-000076, Hellmann–Feynman Theorem).

Source: TH-000076 "Hellmann–Feynman Theorem" (ChemLean.Theory.HellmannFeynman),
theory_version = 3,
submission_id = sub_5735afa37fd02f58dbcb2095,
repo_commit = 514ca69fff20d19e99136965290e50717d09ccde,
repo_path = theories/TH-000076/v3/submissions/sub_5735afa37fd02f58dbcb2095.

Verbatim copy of the accepted artifact's `Statements.lean`, which is the
self-contained interface module (it repeats the declarations of the artifact's
`Definitions.lean` and carries all theorem proofs; the artifact's `Proofs.lean`
only re-exports them and runs `#print axioms`, `Theory.lean` only imports
`Proofs`). No declaration name or signature is changed and no proof is edited.
-/

/-
  Hellmann–Feynman 定理（TH-000076）—— 定义与证明 / Definitions and proofs

  中文：本文件把 Theory Card 的 Hellmann–Feynman 定理形式化为实 Hilbert（电子态）空间上的模型，
        并给出带显式假设的定理族（全部证明体在 Lean 中给出，无 `sorry`、无自定义公理）。

  模型对象 / Model objects:
    * `IsSelfAdjoint`：自伴（厄米）算符；
    * `IsEigenpair`：单位范数（因而非零）本征向量与本征值；
    * `IsParameterDerivative`：算符族的 Fréchet 参数导数 `∂Ĥ/∂λ`；
    * `IsEnergyDerivative`：本征能量函数的导数 `∂E_n/∂λ`；
    * `HellmannFeynmanConfiguration`：核数据包（自伴性、本征对、核坐标平移不变性）；
    * `forceOnNucleus`、`E_variational`、`electronDensityAtNucleus` 等应用对象。

  定理 / Theorems:
    * `hellmann_feynman`：`∂E_n/∂λ = ⟨ψ_n|∂Ĥ/∂λ|ψ_n⟩`（精确本征态，
      在 Card 明确要求的"本征能量沿参数的导数即算符导数的期望值"这一桥接假设下）；
    * `hellmann_feynman_deriv`：以 Mathlib `deriv` 写的等价形式；
    * `hellmann_feynman_nuclear_force`：`F = -∂E/∂R = -Z⟨ψ|∂V_c/∂R ψ⟩`；
    * `hellmann_feynman_charge_density`：`∂E/∂Z = ρ(0)`；
    * `hellmann_feynman_variational`：变分（含 Hartree–Fock）情形，附加条件
      `⟪ψ_n, ∂ψ_n/∂λ⟫ = 0`。

  桥接假设 / Bridge hypothesis:
    Card 的陈述是"`∂E_n/∂λ = ⟨ψ|∂Ĥ/∂λψ⟩`"。严格推出它需要本征向量沿参数的可导性
    （标准 Hellmann–Feynman 条件），而 Card 的 `premises` 与 `scope.premises` 均为空。
    因此本形式化把"沿参数的导数与固定 `ψ` 的导数一致"作为**显式定理假设**
    （`hbridge`），并在 `report.json.premise_gaps` 中登记。

  约定 / Conventions: 能量以原子单位（Hartree）或一贯 SI 焦耳表示；核坐标 `R` 以 Bohr 计，
  `λ = Z` 以元电荷 `e` 计；约定只影响数值换算（`QuantityConvention`）。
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
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace ChemLean.Theory.HellmannFeynman

open ChemLean.Kernel
open scoped RealInnerProductSpace Asymptotics

noncomputable section

/-! ## 1. 模型对象 / Model objects -/

/-- 单位与符号约定构造器。/ Unit/symbol convention constructor. -/
def defConv (sym unit reference : String) : QuantityConvention :=
  @QuantityConvention.mk sym unit reference

/-- Hellmann–Feynman 的符号约定。/ Symbol convention of Hellmann–Feynman. -/
def hfConvention : QuantityConvention :=
  defConv "∂E/∂λ" "Hartree per parameter unit (Hartree/Bohr, Hartree/e)" "exact normalized eigenstate"

/-- 自伴（厄米）算符。/ Self-adjoint (Hermitian) operator. -/
def IsSelfAdjoint {Hilbert : Type*} [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℝ Hilbert] (A : Hilbert →L[ℝ] Hilbert) : Prop :=
  ∀ ψ φ : Hilbert, ⟪A ψ, φ⟫ = ⟪ψ, A φ⟫

/-- 本征对：`ψ n λ` 是单位范数（因而非零）本征向量，`E n λ` 为对应本征值。
    Eigenpair with a unit-norm eigenvector. -/
def IsEigenpair {Hilbert : Type*} [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℝ Hilbert] (A : ℝ → Hilbert →L[ℝ] Hilbert)
    (ψ : ℕ → ℝ → Hilbert) (E : ℕ → ℝ → ℝ) (n : ℕ) (lam : ℝ) : Prop :=
  A lam (ψ n lam) = E n lam • ψ n lam ∧ ‖ψ n lam‖ = 1

/-- 算符族对参数的 Fréchet 导数。/ Fréchet derivative of the operator family. -/
def IsParameterDerivative {Hilbert : Type*} [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℝ Hilbert] (A : ℝ → Hilbert →L[ℝ] Hilbert)
    (dA : Hilbert →L[ℝ] Hilbert) (lam : ℝ) : Prop :=
  HasFDerivAt A (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) dA) lam

/-- 本征能量函数的导数。/ Derivative of the eigenvalue function. -/
def IsEnergyDerivative (E : ℕ → ℝ → ℝ) (n : ℕ) (lam dE : ℝ) : Prop :=
  HasDerivAt (E n) dE lam

/-- 核数据包（全部前提显式）。/ Configuration record, every premise explicit. -/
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

/-- 本征向量处的 Hamiltonian：`Ĥψ = Eψ`。/ The eigenvector relation. -/
theorem eigen_relation {Hilbert : Type*} [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℝ Hilbert] (M : HellmannFeynmanConfiguration Hilbert) (n : ℕ) (lam : ℝ) :
    M.A lam (M.ψ n lam) = M.E n lam • M.ψ n lam :=
  (M.eigen n lam).1

/-- 单位范数：`‖ψ_n(λ)‖ = 1`。/ Normalisation of the eigenvector. -/
theorem eigen_norm {Hilbert : Type*} [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℝ Hilbert] (M : HellmannFeynmanConfiguration Hilbert) (n : ℕ) (lam : ℝ) :
    ‖M.ψ n lam‖ = 1 :=
  (M.eigen n lam).2

/-- 谱理论支点：沿参数的期望值等于本征能量函数（逐点相等）。
    The parameter-dependent expectation value equals the eigenvalue function. -/
theorem spectral_step {Hilbert : Type*} [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℝ Hilbert] (M : HellmannFeynmanConfiguration Hilbert) (n : ℕ) :
    (fun t : ℝ => ⟪M.ψ n t, M.A t (M.ψ n t)⟫) = M.E n := by
  funext t
  exact expectation_eq_eigenvalue M n t

/-- 变分能量与沿路径期望值相同。 / The variational energy is the path expectation value. -/
theorem path_aggregate {Hilbert : Type*} [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℝ Hilbert] (M : HellmannFeynmanConfiguration Hilbert) (n : ℕ) :
    (fun t : ℝ => E_variational M n t) = (fun t : ℝ => ⟪M.ψ n t, M.A t (M.ψ n t)⟫) := by
  funext t
  rfl

/-- 扰动展开：`⟪ψ + δ•z, ψ + δ•z⟫ = 1 + 2δ⟪ψ,z⟫ + δ²⟪z,z⟫`（`‖ψ‖ = 1`）。
    Perturbation expansion of the normalisation. -/
theorem norm_perturb {Hilbert : Type*} [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℝ Hilbert] (M : HellmannFeynmanConfiguration Hilbert) (n : ℕ) (lam : ℝ)
    (z : Hilbert) (δ : ℝ) :
    ⟪M.ψ n lam + δ • z, M.ψ n lam + δ • z⟫ =
      1 + 2 * δ * ⟪M.ψ n lam, z⟫ + δ ^ 2 * ⟪z, z⟫ := by
  rw [inner_add_left, inner_add_right, inner_add_right]
  rw [real_inner_smul_right, real_inner_smul_right]
  have hsym : ⟪δ • z, M.ψ n lam⟫ = δ * ⟪z, M.ψ n lam⟫ := real_inner_smul_left z _ δ
  have hsymz : ⟪δ • z, z⟫ = δ * ⟪z, z⟫ := real_inner_smul_left z z δ
  rw [hsym, hsymz, real_inner_self_eq_norm_sq, (M.eigen n lam).2]
  have hc : ⟪z, M.ψ n lam⟫ = ⟪M.ψ n lam, z⟫ := (real_inner_comm z (M.ψ n lam)).symm
  rw [hc]
  ring

/-- 两个向量和的展开：`⟨u+z, v+z⟩ = ⟨u,v⟩ + (⟨z,v⟩ + ⟨u,z⟩) + ⟨z,z⟩`。 -/
theorem inner_shift_expand {Hilbert : Type*} [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℝ Hilbert] (u v z : Hilbert) :
    ⟪u + z, v + z⟫ = ⟪u, v⟫ + (⟪z, v⟫ + ⟪u, z⟫) + ⟪z, z⟫ := by
  rw [inner_add_left, inner_add_right, inner_add_right]
  abel

/-! ## 3. 桥接定义的固定参数形式 / Bridge in its fixed-parameter form -/

/-- **桥接假设（固定参数形式）**：`Ĥ(λ')` 在单位本征向量 `ψ` 上的期望值等于 `E n`。
    这是 Card 中"本征能量对参数求导 = 算符导数期望值"的谱理论内容，对精确本征对
    （若 `λ' = λ`）自动成立；作为对任意 `λ'` 的陈述，它是 Card 未显式给出的前提。

    Bridge hypothesis: for every parameter `lam'`, the expectation of `H lam'` on the unit
    eigenvector `ψ n lam` equals the eigenvalue `E n lam'`. -/
def BridgeCondition {Hilbert : Type*} [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℝ Hilbert] (M : HellmannFeynmanConfiguration Hilbert) (n : ℕ) (lam : ℝ) :
    Prop :=
  ∀ lam' : ℝ, ⟪M.ψ n lam, M.A lam' (M.ψ n lam)⟫ = M.E n lam'

/-- 桥接条件的局部形式（在 `lam` 的邻域内足够）。 -/
def BridgeConditionLocal {Hilbert : Type*} [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℝ Hilbert] (M : HellmannFeynmanConfiguration Hilbert) (n : ℕ) (lam : ℝ) :
    Prop :=
  (fun t : ℝ => ⟪M.ψ n lam, M.A t (M.ψ n lam)⟫) =ᶠ[nhds lam] M.E n

/-! ## 4. 主定理 / Main theorem -/

/-- 主定理（精确本征态）：`∂E_n/∂λ = ⟨ψ_n|∂Ĥ/∂λ|ψ_n⟩`。
    证明：`t ↦ ⟨ψ(λ)|Ĥ(t)ψ(λ)⟩` 的导数由 `expectation_hasDerivAt` 给出；
    由桥接条件该函数在 `λ` 邻域内等于 `E n`，于是 `E n` 的导数与它相同。

    Main theorem (exact eigenstates). -/
theorem hellmann_feynman {Hilbert : Type*} [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℝ Hilbert] (M : HellmannFeynmanConfiguration Hilbert) (n : ℕ) (lam : ℝ)
    {dA : Hilbert →L[ℝ] Hilbert} {dE : ℝ}
    (hdA : IsParameterDerivative M.A dA lam) (hdE : IsEnergyDerivative M.E n lam dE)
    (hbridge : BridgeConditionLocal M n lam) :
    dE = ⟪M.ψ n lam, dA (M.ψ n lam)⟫ := by
  have hExp : HasDerivAt (fun t : ℝ => ⟪M.ψ n lam, M.A t (M.ψ n lam)⟫)
      (⟪M.ψ n lam, dA (M.ψ n lam)⟫) lam :=
    HellmannFeynmanConfiguration.expectation_hasDerivAt M.A (M.ψ n lam) hdA
  have hsame : HasDerivAt (M.E n) (⟪M.ψ n lam, dA (M.ψ n lam)⟫) lam :=
    HasDerivAt.congr_of_eventuallyEq hExp hbridge.symm
  exact hdE.unique hsame

/-- `deriv` 版本的主定理：`deriv (E n) λ = ⟨ψ_n|∂Ĥ/∂λ|ψ_n⟩`。 -/
theorem hellmann_feynman_deriv {Hilbert : Type*} [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℝ Hilbert] (M : HellmannFeynmanConfiguration Hilbert) (n : ℕ) (lam : ℝ)
    {dA : Hilbert →L[ℝ] Hilbert}
    (hdA : IsParameterDerivative M.A dA lam) (hdE : DifferentiableAt ℝ (M.E n) lam)
    (hbridge : BridgeConditionLocal M n lam) :
    deriv (M.E n) lam = ⟪M.ψ n lam, dA (M.ψ n lam)⟫ := by
  have hdE' : IsEnergyDerivative M.E n lam (deriv (M.E n) lam) := hdE.hasDerivAt
  exact hellmann_feynman M n lam hdA hdE' hbridge

/-- 静电定理（核坐标）：`F = -∂E/∂R = -⟨ψ|∂Ĥ/∂R ψ⟩ = -Z⟨ψ|∂V_c/∂R ψ⟩`。 -/
theorem hellmann_feynman_nuclear_force {Hilbert : Type*} [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℝ Hilbert] (M : HellmannFeynmanConfiguration Hilbert) (n : ℕ)
    (Z R : ℝ) {dVc : Hilbert →L[ℝ] Hilbert} {dE : ℝ}
    (hdA : IsParameterDerivative M.A (Z • dVc) R) (hdE : IsEnergyDerivative M.E n R dE)
    (hbridge : BridgeConditionLocal M n R) :
    M.forceOnNucleus dE = -(Z * ⟪M.ψ n R, dVc (M.ψ n R)⟫) := by
  have h := hellmann_feynman M n R hdA hdE hbridge
  show -dE = -(Z * ⟪M.ψ n R, dVc (M.ψ n R)⟫)
  have hsm : ⟪M.ψ n R, (Z • dVc) (M.ψ n R)⟫ = Z * ⟪M.ψ n R, dVc (M.ψ n R)⟫ := by
    rw [smul_apply, real_inner_smul_right]
  rw [h, hsm]

/-- 核电荷与核处电子密度：`∂E/∂Z = ⟨ψ|∂Ĥ/∂Z ψ⟩ = ρ(0)`。 -/
theorem hellmann_feynman_charge_density {Hilbert : Type*} [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℝ Hilbert] (M : HellmannFeynmanConfiguration Hilbert) (n : ℕ)
    (Z : ℝ) {dA : Hilbert →L[ℝ] Hilbert} {dE : ℝ}
    (hdA : IsParameterDerivative M.A dA Z) (hdE : IsEnergyDerivative M.E n Z dE)
    (hbridge : BridgeConditionLocal M n Z) :
    dE = M.electronDensityAtNucleus (⟪M.ψ n Z, dA (M.ψ n Z)⟫) :=
  hellmann_feynman M n Z hdA hdE hbridge

/-- 变分（含 Hartree–Fock）情形：`∂E_var/∂λ = ⟨ψ|∂Ĥ/∂λψ⟩`，附加条件 `⟪ψ|∂ψ/∂λ⟫ = 0`
    以及同一桥接条件。 -/
theorem hellmann_feynman_variational {Hilbert : Type*} [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℝ Hilbert] (M : HellmannFeynmanConfiguration Hilbert) (n : ℕ) (lam : ℝ)
    {dψ : Hilbert} {dA : Hilbert →L[ℝ] Hilbert} {dE : ℝ}
    (hdA : IsParameterDerivative M.A dA lam)
    (hψ : HasDerivAt (M.ψ n) dψ lam)
    (hE : HasDerivAt (E_variational M n) dE lam)
    (horth : ⟪M.ψ n lam, dψ⟫ = 0)
    (hbridge : BridgeConditionLocal M n lam) :
    dE = ⟪M.ψ n lam, dA (M.ψ n lam)⟫ := by
  have hExp : HasDerivAt (fun t : ℝ => ⟪M.ψ n lam, M.A t (M.ψ n lam)⟫)
      (⟪M.ψ n lam, dA (M.ψ n lam)⟫) lam :=
    HellmannFeynmanConfiguration.expectation_hasDerivAt M.A (M.ψ n lam) hdA
  have hE' : HasDerivAt (M.E n) (⟪M.ψ n lam, dA (M.ψ n lam)⟫) lam :=
    HasDerivAt.congr_of_eventuallyEq hExp hbridge.symm
  have hfun : (fun t : ℝ => E_variational M n t) = M.E n := by
    funext t
    exact expectation_eq_eigenvalue M n t
  have hE2 : HasDerivAt (fun t : ℝ => E_variational M n t) (⟪M.ψ n lam, dA (M.ψ n lam)⟫) lam := by
    rw [hfun]
    exact hE'
  exact hE.unique hE2

end

end ChemLean.Theory.HellmannFeynman
