/-
  TH-000051 — Nondegenerate Perturbation Theory (NDPT)
  Definitions module.

  The theory card states the Rayleigh–Schrödinger (RS) perturbation expansion
  for a nondegenerate unperturbed level `E_n⁰` with normalized eigenfunction
  `ψ_n⁰`:

  * first-order energy  `E_n⁽¹⁾ = ⟨ψ_n⁰|Ĥ′|ψ_n⁰⟩`,
  * second-order energy `E_n⁽²⁾ = Σ_{m≠n} |⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩|² / (E_n⁰-E_m⁰)`,
  * first-order state    `ψ_n⁽¹⁾ = Σ_{m≠n} [⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩/(E_n⁰-E_m⁰)] ψ_m⁰`,

  meaningful when the perturbation matrix elements are small compared with the
  level spacings.

  This module fixes the model and the notation.  The ambient space is a
  finite-dimensional complex inner-product space `H`, `b : OrthonormalBasis ι ℂ H`
  is a complete orthonormal family of unperturbed eigenfunctions, `E : ι → ℝ`
  are the unperturbed energies, `H0` is the unperturbed Hamiltonian and `V` is
  the perturbation.  The card's `ψ_n⁰` is `b n`, `E_n⁰` is `E n` and the matrix
  element `⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩` is `matrixElement V b m n`.

  理论卡 TH-000051 —— 非简并微扰论（NDPT），定义模块。

  理论卡给出非简并未微扰能级 `E_n⁰`（本征函数 `ψ_n⁰` 已归一化）的
  Rayleigh–Schrödinger（RS）微扰展开：

  * 一级能量 `E_n⁽¹⁾ = ⟨ψ_n⁰|Ĥ′|ψ_n⁰⟩`，
  * 二级能量 `E_n⁽²⁾ = Σ_{m≠n} |⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩|² / (E_n⁰-E_m⁰)`，
  * 一级波函数 `ψ_n⁽¹⁾ = Σ_{m≠n} [⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩/(E_n⁰-E_m⁰)] ψ_m⁰`，

  仅当微扰矩阵元远小于能级间距时展开才有意义。

  本模块固定模型与记号。背景空间是有限维复内积空间 `H`，
  `b : OrthonormalBasis ι ℂ H` 是未微扰本征函数的完备正交归一族，
  `E : ι → ℝ` 是未微扰能量，`H0` 是未微扰哈密顿量，`V` 是微扰。
  卡片中的 `ψ_n⁰` 即 `b n`，`E_n⁰` 即 `E n`，矩阵元
  `⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩` 即 `matrixElement V b m n`。
-/
import ChemLean.Kernel.Spectral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.InnerProductSpace.Symmetric

open scoped ComplexInnerProductSpace ComplexConjugate

namespace NDPT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type*}

/-- The perturbation matrix element `⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩ = ⟪b m, V (b n)⟫`.

  微扰矩阵元 `⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩ = ⟪b m, V (b n)⟫`。 -/
noncomputable def matrixElement (V : H →ₗ[ℂ] H) (b : ι → H) (m n : ι) : ℂ :=
  ⟪b m, V (b n)⟫

/-- The unperturbed level spacing `E_n⁰ - E_m⁰` (a real number).

  未微扰能级间距 `E_n⁰ - E_m⁰`（实数）。 -/
def levelGap (E : ι → ℝ) (n m : ι) : ℝ :=
  E n - E m

/-- The first-order energy correction `E_n⁽¹⁾ = ⟨ψ_n⁰|Ĥ′|ψ_n⁰⟩`, kept as the
  complex expectation value of `V` in the unperturbed state `b n`.

  一级能量修正 `E_n⁽¹⁾ = ⟨ψ_n⁰|Ĥ′|ψ_n⁰⟩`，保留为 `V` 在未微扰态 `b n`
  中的复期望值。 -/
noncomputable def firstOrderEnergy (V : H →ₗ[ℂ] H) (b : ι → H) (n : ι) : ℂ :=
  matrixElement V b n n

/-- The real first-order energy shift, i.e. the real part of `E_n⁽¹⁾`.

  一级能量移动的实数值，即 `E_n⁽¹⁾` 的实部。 -/
noncomputable def firstOrderShift (V : H →ₗ[ℂ] H) (b : ι → H) (n : ι) : ℝ :=
  (firstOrderEnergy V b n).re

/-- The second-order energy correction
  `E_n⁽²⁾ = Σ_{m≠n} |⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩|² / (E_n⁰-E_m⁰)`.

  二级能量修正
  `E_n⁽²⁾ = Σ_{m≠n} |⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩|² / (E_n⁰-E_m⁰)`。 -/
noncomputable def secondOrderEnergy [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (V : H →ₗ[ℂ] H) (b : ι → H) (n : ι) : ℝ :=
  ∑ m ∈ Finset.univ.erase n, ‖matrixElement V b m n‖ ^ 2 / levelGap E n m

/-- The first-order wavefunction
  `ψ_n⁽¹⁾ = Σ_{m≠n} [⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩/(E_n⁰-E_m⁰)] ψ_m⁰`.

  一级波函数
  `ψ_n⁽¹⁾ = Σ_{m≠n} [⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩/(E_n⁰-E_m⁰)] ψ_m⁰`。 -/
noncomputable def firstOrderState [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (V : H →ₗ[ℂ] H) (b : ι → H) (n : ι) : H :=
  ∑ m ∈ Finset.univ.erase n,
    (matrixElement V b m n / ((levelGap E n m : ℝ) : ℂ)) • b m

/-- The unperturbed level `n` is nondegenerate: every other unperturbed level
  has energy different from `E n`.

  未微扰能级 `n` 非简并：其它任何未微扰能级的能量都不同于 `E n`。 -/
def NondegenerateAt (E : ι → ℝ) (n : ι) : Prop :=
  ∀ m, m ≠ n → E m ≠ E n

/-- The Rayleigh–Schrödinger truncated energy polynomial packaged as the shared
  kernel interface `ChemLean.Kernel.PerturbationInterface`, with
  `E0 = E_n⁰`, `E1 = E_n⁽¹⁾` and `E2 = E_n⁽²⁾`.

  把 Rayleigh–Schrödinger 截断能量多项式包装为共享 kernel 接口
  `ChemLean.Kernel.PerturbationInterface`，其中 `E0 = E_n⁰`、
  `E1 = E_n⁽¹⁾`、`E2 = E_n⁽²⁾`。 -/
noncomputable def perturbationInterface [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (V : H →ₗ[ℂ] H) (b : ι → H) (n : ι) :
    ChemLean.Kernel.PerturbationInterface where
  E0 := E n
  E1 := firstOrderShift V b n
  E2 := secondOrderEnergy E V b n

/-- The kernel interface evaluated at `λ` is exactly the RS truncated energy
  `E_n⁰ + λ E_n⁽¹⁾ + λ² E_n⁽²⁾`.

  kernel 接口在 `λ` 处的取值恰为 RS 截断能量
  `E_n⁰ + λ E_n⁽¹⁾ + λ² E_n⁽²⁾`。 -/
theorem perturbationInterface_approxEnergy [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (V : H →ₗ[ℂ] H) (b : ι → H) (n : ι) (lam : ℝ) :
    (perturbationInterface E V b n).approxEnergy lam
      = E n + lam * firstOrderShift V b n + lam ^ 2 * secondOrderEnergy E V b n :=
  rfl

end NDPT
