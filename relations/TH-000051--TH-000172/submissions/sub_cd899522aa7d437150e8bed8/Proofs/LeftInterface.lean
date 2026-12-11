/-
  Accepted interface copy (declaration names and signatures verbatim).
  theory_no: TH-000051
  version: 3
  submission_id: sub_e0cc6c0e609ac2fababdc7dc
  repo_commit: 3d21a85bc578c05fde6417f30bd8614830bb131e
-/
import ChemLean.Kernel.Spectral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fin.VecNotation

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
/-
  TH-000051 — Nondegenerate Perturbation Theory (NDPT)
  Proofs module.

  This module proves the algebraic content of the Rayleigh–Schrödinger
  expansion.  Throughout, `H` is a complex inner-product space,
  `b : OrthonormalBasis ι ℂ H` is a complete orthonormal family of unperturbed
  eigenfunctions, `E : ι → ℝ` are the unperturbed energies and `H0`, `V` are
  the unperturbed Hamiltonian and the perturbation.  The data satisfy the
  eigenvalue relation `H0 (b m) = E_m • b m`.

  Main results proved here:

  * `firstOrderEnergy_im_zero`: for self-adjoint `V` the first-order energy
    correction `⟨ψ_n⁰|Ĥ′|ψ_n⁰⟩` is real.
  * `firstOrderEnergy_eq_shift`: the real first-order shift is the complex
    expectation value.
  * `firstOrderState_orthogonal`: `ψ_n⁽¹⁾` is orthogonal to `ψ_n⁰`.
  * `firstOrder_equation`: `(Ĥ⁰ - E_n⁰)ψ_n⁽¹⁾ + (Ĥ′ - E_n⁽¹⁾)ψ_n⁰ = 0`, the
    Rayleigh–Schrödinger first-order equation.
  * `secondOrderEnergy_eq_inner`: `E_n⁽²⁾ = ⟨ψ_n⁽¹⁾|Ĥ′|ψ_n⁰⟩`, i.e. the
    second-order sum equals the expectation of `Ĥ′` in the first-order state.
  * `secondOrderEnergy_eq_inner_perturbation`:
    `E_n⁽²⁾ = ⟨ψ_n⁽¹⁾|(Ĥ′ - E_n⁽¹⁾)|ψ_n⁰⟩`.
  * `secondOrderEnergy_nonpos_ground`: the second-order shift of the ground
    level is non-positive.
  * `secondOrderEnergy_abs_le_of_small`: a quantitative bound showing that the
    second-order correction is small when the matrix elements are small
    compared with the level spacings.
  * `firstOrderEnergy_abs_le`: the first-order shift is bounded by the norm of
    `Ĥ′ψ_n⁰`.
  * `twoLevel_secondOrderEnergy`, `twoLevel_firstOrderState`: explicit values
    for the two-level model, used as non-triviality checks.

  理论卡 TH-000051 —— 非简并微扰论（NDPT），证明模块。

  本模块证明 Rayleigh–Schrödinger 展开的代数内容。全篇中 `H` 是复内积空间，
  `b : OrthonormalBasis ι ℂ H` 是未微扰本征函数的完备正交归一基，
  `E : ι → ℝ` 是未微扰能量，`H0`、`V` 分别是未微扰哈密顿量与微扰。
  数据满足本征关系 `H0 (b m) = E_m • b m`。

  此处证明的主要结果：

  * `firstOrderEnergy_im_zero`：当 `V` 自伴时，一级能量修正
    `⟨ψ_n⁰|Ĥ′|ψ_n⁰⟩` 为实数。
  * `firstOrderEnergy_eq_shift`：实的一级移动即该复期望值。
  * `firstOrderState_orthogonal`：`ψ_n⁽¹⁾` 与 `ψ_n⁰` 正交。
  * `firstOrder_equation`：`(Ĥ⁰ - E_n⁰)ψ_n⁽¹⁾ + (Ĥ′ - E_n⁽¹⁾)ψ_n⁰ = 0`，
    即 Rayleigh–Schrödinger 一阶方程。
  * `secondOrderEnergy_eq_inner`：`E_n⁽²⁾ = ⟨ψ_n⁽¹⁾|Ĥ′|ψ_n⁰⟩`，即二级求和
    等于 `Ĥ′` 在一级态中的期望值。
  * `secondOrderEnergy_eq_inner_perturbation`：
    `E_n⁽²⁾ = ⟨ψ_n⁽¹⁾|(Ĥ′ - E_n⁽¹⁾)|ψ_n⁰⟩`。
  * `secondOrderEnergy_nonpos_ground`：基态能级的二级移动非正。
  * `secondOrderEnergy_abs_le_of_small`：当矩阵元相对能级间距很小时，二级
    修正很小的定量界。
  * `firstOrderEnergy_abs_le`：一级移动被 `Ĥ′ψ_n⁰` 的范数界住。
  * `twoLevel_secondOrderEnergy`、`twoLevel_firstOrderState`：二能级模型的
    显式数值，用作非平凡性检查。
-/
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open scoped ComplexInnerProductSpace ComplexConjugate

namespace NDPT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The first-order energy correction -/

/-- For a self-adjoint perturbation `V`, the first-order energy correction
  `E_n⁽¹⁾ = ⟨ψ_n⁰|Ĥ′|ψ_n⁰⟩` is real.

  当微扰 `V` 自伴时，一级能量修正 `E_n⁽¹⁾ = ⟨ψ_n⁰|Ĥ′|ψ_n⁰⟩` 是实数。 -/
theorem firstOrderEnergy_im_zero {V : H →ₗ[ℂ] H} (hV : V.IsSymmetric) (b : ι → H)
    (n : ι) : (firstOrderEnergy V b n).im = 0 := by
  simpa [firstOrderEnergy, matrixElement] using hV.im_inner_self_apply (b n)

/-- For a self-adjoint perturbation `V`, the complex expectation value
  `⟨ψ_n⁰|Ĥ′|ψ_n⁰⟩` equals its real part: the real first-order shift is indeed
  the expectation value.

  当微扰 `V` 自伴时，复期望值 `⟨ψ_n⁰|Ĥ′|ψ_n⁰⟩` 等于它的实部：实的一级移动
  确实就是该期望值。 -/
theorem firstOrderEnergy_eq_shift {V : H →ₗ[ℂ] H} (hV : V.IsSymmetric) (b : ι → H)
    (n : ι) : (firstOrderShift V b n : ℂ) = firstOrderEnergy V b n := by
  apply Complex.ext
  · simp [firstOrderShift]
  · simp [firstOrderEnergy_im_zero hV b n]

/-- The first-order shift is bounded by the norm of `Ĥ′ψ_n⁰`: the size of the
  first-order correction is controlled by the perturbation acting on the
  unperturbed state.

  一级移动被 `Ĥ′ψ_n⁰` 的范数界住：一级修正的大小由微扰作用于未微扰态的量
  控制。 -/
theorem firstOrderEnergy_abs_le {V : H →ₗ[ℂ] H} (b : OrthonormalBasis ι ℂ H) (n : ι) :
    ‖firstOrderEnergy V b n‖ ≤ ‖V (b n)‖ := by
  rw [firstOrderEnergy, matrixElement]
  simpa [b.norm_eq_one] using norm_inner_le_norm (b n) (V (b n))

/-! ## The first-order wavefunction -/

/-- The first-order wavefunction is orthogonal to the unperturbed state, as
  required by the intermediate normalization convention
  `⟨ψ_n⁰|ψ_n⁽¹⁾⟩ = 0`.

  一级波函数与未微扰态正交，这正是中间归一化约定
  `⟨ψ_n⁰|ψ_n⁽¹⁾⟩ = 0` 的要求。 -/
theorem firstOrderState_orthogonal (E : ι → ℝ) (V : H →ₗ[ℂ] H) (b : OrthonormalBasis ι ℂ H)
    (n : ι) : ⟪b n, firstOrderState E V b n⟫ = 0 := by
  rw [firstOrderState, inner_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hmn : m ≠ n := Finset.ne_of_mem_erase hm
  rw [inner_smul_right, b.inner_eq_zero (Ne.symm hmn), mul_zero]

/-- Expansion of `Ĥ′ψ_n⁰` in the unperturbed eigenbasis, with coefficients the
  perturbation matrix elements.

  `Ĥ′ψ_n⁰` 按未微扰本征基展开，系数即微扰矩阵元。 -/
theorem expansion_perturbation (V : H →ₗ[ℂ] H) (b : OrthonormalBasis ι ℂ H) (n : ι) :
    V (b n) = ∑ m, matrixElement V b m n • b m := by
  rw [← b.sum_repr' (V (b n))]
  rfl

/-- Action of the unperturbed Hamiltonian on the first-order wavefunction.

  未微扰哈密顿量作用在一级波函数上的结果。 -/
theorem H0_firstOrderState (H0 : H →ₗ[ℂ] H) (E : ι → ℝ) (V : H →ₗ[ℂ] H)
    (b : OrthonormalBasis ι ℂ H) (n : ι)
    (hH0 : ∀ i, H0 (b i) = (E i : ℂ) • b i) :
    H0 (firstOrderState E V b n)
      = ∑ m ∈ Finset.univ.erase n,
          (matrixElement V b m n / ((levelGap E n m : ℝ) : ℂ) * (E m : ℂ)) • b m := by
  rw [firstOrderState, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, hH0 m, smul_smul]

/-- A purely algebraic rearrangement used in the first-order equation: a
  difference of two sums over `s`, together with an `X`-term and its
  cancellation, can be combined into one sum of pointwise differences.

  一阶方程中使用的纯代数重排：两个 `s` 上的求和之差，连同 `X` 项及其抵消，
  可合并为逐点差的一个求和。 -/
lemma sum_sub_add_erase {M : Type*} [AddCommGroup M] {α : Type*} [DecidableEq α]
    (s : Finset α) (A B C : α → M) (X : M) :
    (∑ m ∈ s, A m) - (∑ m ∈ s, B m) + (X + ∑ m ∈ s, C m) - X
      = ∑ m ∈ s, (A m - B m + C m) := by
  have h1 : (∑ m ∈ s, A m) - (∑ m ∈ s, B m) + (X + ∑ m ∈ s, C m) - X
      = (∑ m ∈ s, A m) - (∑ m ∈ s, B m) + ∑ m ∈ s, C m := by abel
  rw [h1, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

/-- **The Rayleigh–Schrödinger first-order equation.**
  The first-order state and the first-order energy satisfy
  `(Ĥ⁰ - E_n⁰)ψ_n⁽¹⁾ + (Ĥ′ - E_n⁽¹⁾)ψ_n⁰ = 0`.

  This is the defining property of the first-order wavefunction: the residual
  of the perturbed eigenvalue equation vanishes at first order.

  **Rayleigh–Schrödinger 一阶方程。**
  一级态与一级能量满足 `(Ĥ⁰ - E_n⁰)ψ_n⁽¹⁾ + (Ĥ′ - E_n⁽¹⁾)ψ_n⁰ = 0`。

  这是一级波函数的定义性质：微扰本征方程在一阶上的残差为零。 -/
theorem firstOrder_equation (H0 : H →ₗ[ℂ] H) (E : ι → ℝ) (V : H →ₗ[ℂ] H)
    (b : OrthonormalBasis ι ℂ H) (n : ι)
    (hH0 : ∀ i, H0 (b i) = (E i : ℂ) • b i) (hnd : NondegenerateAt E n) :
    H0 (firstOrderState E V b n) - (E n : ℂ) • firstOrderState E V b n
      + V (b n) - firstOrderEnergy V b n • b n = 0 := by
  have hHψ := H0_firstOrderState H0 E V b n hH0
  have hsplit :
      V (b n) = firstOrderEnergy V b n • b n
        + ∑ m ∈ Finset.univ.erase n, matrixElement V b m n • b m := by
    rw [expansion_perturbation V b n]
    simp [firstOrderEnergy, matrixElement]
  have hgap : ∀ m, m ≠ n → ((levelGap E n m : ℝ) : ℂ) ≠ 0 := by
    intro m hmn
    have h0 : levelGap E n m ≠ 0 := by
      simp only [levelGap]
      exact sub_ne_zero.mpr (Ne.symm (hnd m hmn))
    exact_mod_cast h0
  rw [hHψ, firstOrderState, hsplit, Finset.smul_sum]
  rw [sum_sub_add_erase]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hmn : m ≠ n := Finset.ne_of_mem_erase hm
  have hcoef :
      matrixElement V b m n / ((levelGap E n m : ℝ) : ℂ) * (E m : ℂ)
        - (E n : ℂ) * (matrixElement V b m n / ((levelGap E n m : ℝ) : ℂ))
        + matrixElement V b m n = 0 := by
    have hgm : ((levelGap E n m : ℝ) : ℂ) ≠ 0 := hgap m hmn
    have hcast : ((levelGap E n m : ℝ) : ℂ) = (E n : ℂ) - (E m : ℂ) := by
      simp [levelGap]
    rw [hcast] at hgm ⊢
    field_simp
    ring
  rw [show (matrixElement V b m n / ((levelGap E n m : ℝ) : ℂ) * (E m : ℂ)) • b m
        - (E n : ℂ) •
            (matrixElement V b m n / ((levelGap E n m : ℝ) : ℂ)) • b m
        + matrixElement V b m n • b m
      = (matrixElement V b m n / ((levelGap E n m : ℝ) : ℂ) * (E m : ℂ)
          - (E n : ℂ) * (matrixElement V b m n / ((levelGap E n m : ℝ) : ℂ))
          + matrixElement V b m n) • b m by
    simp only [smul_smul]
    rw [← sub_smul, ← add_smul]]
  rw [hcoef, zero_smul]

/-! ## The second-order energy correction -/

/-- The elementary identity `|a|²/g = conj(a/g)·a` for a complex number `a`
  and a real number `g`, used to rewrite the second-order sum as an inner
  product.

  用于把二级求和改写为内积的初等恒等式：对复数 `a` 与实数 `g`，
  `|a|²/g = conj(a/g)·a`。 -/
lemma conj_mul_self_cast (a : ℂ) (g : ℝ) :
    (↑(‖a‖ ^ 2 / g) : ℂ) = (starRingEnd ℂ) (a / (g : ℂ)) * a := by
  rw [Complex.ofReal_div]
  have hconj : (starRingEnd ℂ) (a / (g : ℂ)) = (starRingEnd ℂ) a / (g : ℂ) := by
    rw [map_div₀, Complex.conj_ofReal]
  rw [hconj]
  have hnorm : (↑(‖a‖ ^ 2) : ℂ) = (starRingEnd ℂ) a * a := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [hnorm]
  ring

/-- **The second-order sum is the expectation of `Ĥ′` in the first-order
  state:** `E_n⁽²⁾ = ⟨ψ_n⁽¹⁾|Ĥ′|ψ_n⁰⟩`.

  **二级求和等于 `Ĥ′` 在一级态中的期望值：**
  `E_n⁽²⁾ = ⟨ψ_n⁽¹⁾|Ĥ′|ψ_n⁰⟩`。 -/
theorem secondOrderEnergy_eq_inner (E : ι → ℝ) (V : H →ₗ[ℂ] H) (b : OrthonormalBasis ι ℂ H)
    (n : ι) :
    (secondOrderEnergy E V b n : ℂ) = ⟪firstOrderState E V b n, V (b n)⟫ := by
  rw [secondOrderEnergy, firstOrderState, sum_inner]
  have hpush :
      ((∑ m ∈ Finset.univ.erase n,
          ‖matrixElement V b m n‖ ^ 2 / levelGap E n m : ℝ) : ℂ)
        = ∑ m ∈ Finset.univ.erase n,
            ((‖matrixElement V b m n‖ ^ 2 / levelGap E n m : ℝ) : ℂ) :=
    map_sum Complex.ofRealHom _ _
  rw [hpush]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [inner_smul_left]
  have hinner : ⟪b m, V (b n)⟫ = matrixElement V b m n := rfl
  rw [hinner, conj_mul_self_cast]

/-- **The second-order correction in the form
  `E_n⁽²⁾ = ⟨ψ_n⁽¹⁾|(Ĥ′ - E_n⁽¹⁾)|ψ_n⁰⟩`.**

  Because `ψ_n⁽¹⁾` is orthogonal to `ψ_n⁰`, subtracting the first-order
  expectation value `E_n⁽¹⁾` from `Ĥ′` does not change the matrix element.

  **二级修正的等价形式 `E_n⁽²⁾ = ⟨ψ_n⁽¹⁾|(Ĥ′ - E_n⁽¹⁾)|ψ_n⁰⟩`。**

  由于 `ψ_n⁽¹⁾` 与 `ψ_n⁰` 正交，从 `Ĥ′` 中减去一级期望值 `E_n⁽¹⁾` 不改变
  该矩阵元。 -/
theorem secondOrderEnergy_eq_inner_perturbation (E : ι → ℝ) (V : H →ₗ[ℂ] H)
    (b : OrthonormalBasis ι ℂ H) (n : ι) :
    (secondOrderEnergy E V b n : ℂ)
      = ⟪firstOrderState E V b n, V (b n) - firstOrderEnergy V b n • b n⟫ := by
  have horth : ⟪firstOrderState E V b n, b n⟫ = 0 := by
    rw [← inner_conj_symm, firstOrderState_orthogonal]
    simp
  rw [inner_sub_right, inner_smul_right, secondOrderEnergy_eq_inner, horth, mul_zero, sub_zero]

/-- **The second-order shift of the ground level is non-positive.**  If `E n`
  is the lowest unperturbed level, every denominator `E_n⁰ - E_m⁰` is negative
  and hence every term of the second-order sum is non-positive.

  **基态的二级移动非正。** 若 `E n` 是最低未微扰能级，则每个分母
  `E_n⁰ - E_m⁰` 都为负，故二级求和的每一项都非正。 -/
theorem secondOrderEnergy_nonpos_ground (E : ι → ℝ) (V : H →ₗ[ℂ] H)
    (b : OrthonormalBasis ι ℂ H) (n : ι) (hnd : NondegenerateAt E n)
    (hground : ∀ m, E n ≤ E m) :
    secondOrderEnergy E V b n ≤ 0 := by
  rw [secondOrderEnergy]
  refine Finset.sum_nonpos fun m hm => ?_
  have hmn : m ≠ n := Finset.ne_of_mem_erase hm
  have hlt : E n < E m := lt_of_le_of_ne (hground m) (Ne.symm (hnd m hmn))
  have hgapneg : levelGap E n m < 0 := by
    simp only [levelGap]
    linarith
  exact div_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_lt hgapneg)

/-- **Small-coupling bound for the second-order correction.**  If every
  coupling is bounded by `ε` times the corresponding level spacing, then the
  second-order correction is at most `ε` times the total coupling:
  `|E_n⁽²⁾| ≤ ε · Σ_{m≠n} |⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩|`.

  This is a quantitative form of the card's statement that the expansion is
  meaningful only when the perturbation matrix elements are small compared
  with the level spacings.

  **二级修正的小耦合界。** 若每个耦合都被对应的能级间距的 `ε` 倍界住，
  则二级修正不超过总耦合的 `ε` 倍：
  `|E_n⁽²⁾| ≤ ε · Σ_{m≠n} |⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩|`。

  这是卡片“仅当微扰矩阵元远小于未微扰能级间距时展开才有意义”的定量形式。 -/
theorem secondOrderEnergy_abs_le_of_small (E : ι → ℝ) (V : H →ₗ[ℂ] H)
    (b : OrthonormalBasis ι ℂ H) (n : ι) (hnd : NondegenerateAt E n) {ε : ℝ}
    (hsmall : ∀ m, m ≠ n → ‖matrixElement V b m n‖ ≤ ε * |levelGap E n m|) :
    |secondOrderEnergy E V b n| ≤ ε * ∑ m ∈ Finset.univ.erase n, ‖matrixElement V b m n‖ := by
  rw [secondOrderEnergy]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hmn : m ≠ n := Finset.ne_of_mem_erase hm
  have hg : levelGap E n m ≠ 0 := by
    simp only [levelGap]
    exact sub_ne_zero.mpr (Ne.symm (hnd m hmn))
  have hgabs : 0 < |levelGap E n m| := abs_pos.mpr hg
  have ha : 0 ≤ ‖matrixElement V b m n‖ := norm_nonneg _
  have hnorm : |‖matrixElement V b m n‖ ^ 2 / levelGap E n m|
      = ‖matrixElement V b m n‖ ^ 2 / |levelGap E n m| := by
    rw [abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖matrixElement V b m n‖ ^ 2)]
  rw [hnorm]
  calc ‖matrixElement V b m n‖ ^ 2 / |levelGap E n m|
      = (‖matrixElement V b m n‖ / |levelGap E n m|) * ‖matrixElement V b m n‖ := by
        field_simp
    _ ≤ ε * ‖matrixElement V b m n‖ := by
        apply mul_le_mul_of_nonneg_right _ ha
        rw [div_le_iff₀ hgabs]
        simpa [mul_comm] using hsmall m hmn

/-! ## An explicit two-level model (non-triviality checks) -/

/-- The perturbation matrix element of a Euclidean-space operator given by a
  matrix, in the standard orthonormal basis: `⟨e_i|A|e_j⟩ = A_ij`.

  由矩阵给出的 Euclid 空间算符在标准正交基下的微扰矩阵元：
  `⟨e_i|A|e_j⟩ = A_ij`。 -/
theorem matrixElement_toEuclideanLin_basisFun {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (i j : n) :
    matrixElement (Matrix.toEuclideanLin (𝕜 := ℂ) M) (EuclideanSpace.basisFun n ℂ) i j = M i j := by
  rw [matrixElement, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

/-- The standard orthonormal basis of the two-level model space `ℂ²`.

  二能级模型空间 `ℂ²` 的标准正交基。 -/
noncomputable def twoLevelBasis : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
  EuclideanSpace.basisFun (Fin 2) ℂ

/-- The unperturbed energies of the two-level model: `E₀ = 0`, `E₁ = 1`.

  二能级模型的未微扰能量：`E₀ = 0`，`E₁ = 1`。 -/
def twoLevelE : Fin 2 → ℝ := ![0, 1]

/-- The unperturbed Hamiltonian `diag(0,1)` of the two-level model.

  二能级模型的未微扰哈密顿量 `diag(0,1)`。 -/
noncomputable def twoLevelH0 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanLin (Matrix.diagonal (fun i => (twoLevelE i : ℂ)))

/-- The perturbation `[[0,1],[1,0]]` of the two-level model.

  二能级模型的微扰 `[[0,1],[1,0]]`。 -/
noncomputable def twoLevelV : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanLin (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)

/-- The two-level perturbation is self-adjoint.

  二能级微扰是自伴的。 -/
theorem twoLevelV_isSymmetric : twoLevelV.IsSymmetric := by
  rw [twoLevelV, Matrix.isSymmetric_toEuclideanLin_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-- The two-level unperturbed Hamiltonian is self-adjoint.

  二能级未微扰哈密顿量是自伴的。 -/
theorem twoLevelH0_isSymmetric : twoLevelH0.IsSymmetric := by
  rw [twoLevelH0, Matrix.isSymmetric_toEuclideanLin_iff]
  exact Matrix.isHermitian_diagonal_of_self_adjoint _
    (by funext i; fin_cases i <;> simp [twoLevelE])

/-- The unperturbed energies of the two-level model are distinct at level `0`.

  二能级模型在能级 `0` 处非简并。 -/
theorem twoLevel_nondegenerate : NondegenerateAt twoLevelE 0 := by
  intro m hm
  fin_cases m
  · exact absurd rfl hm
  · simp [twoLevelE]

/-- The two-level basis diagonalizes the unperturbed Hamiltonian.

  二能级基对角化未微扰哈密顿量。 -/
theorem twoLevel_eigen (i : Fin 2) :
    twoLevelH0 (twoLevelBasis i) = (twoLevelE i : ℂ) • twoLevelBasis i := by
  fin_cases i
  · ext j
    fin_cases j <;>
      simp [twoLevelH0, twoLevelBasis, twoLevelE, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        EuclideanSpace.basisFun_apply, Matrix.diagonal, Function.swap]
  · ext j
    fin_cases j <;>
      simp [twoLevelH0, twoLevelBasis, twoLevelE, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        EuclideanSpace.basisFun_apply, Matrix.diagonal, Function.swap]

/-- The first-order energy correction of the two-level model vanishes:
  `E₀⁽¹⁾ = 0`.

  二能级模型的一级能量修正为零：`E₀⁽¹⁾ = 0`。 -/
theorem twoLevel_firstOrderEnergy :
    firstOrderEnergy twoLevelV twoLevelBasis 0 = 0 := by
  rw [firstOrderEnergy, twoLevelV, twoLevelBasis, matrixElement_toEuclideanLin_basisFun]
  simp

/-- The second-order energy correction of the two-level model is `-1`:
  `E₀⁽²⁾ = |1|²/(0-1) = -1`.

  二能级模型的二级能量修正为 `-1`：`E₀⁽²⁾ = |1|²/(0-1) = -1`。 -/
theorem twoLevel_secondOrderEnergy :
    secondOrderEnergy twoLevelE twoLevelV twoLevelBasis 0 = -1 := by
  rw [secondOrderEnergy]
  rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide]
  simp [twoLevelE, twoLevelV, twoLevelBasis, matrixElement_toEuclideanLin_basisFun, levelGap]

/-- The first-order wavefunction of the two-level model is `-ψ₁⁰`:
  `ψ₀⁽¹⁾ = [1/(0-1)] ψ₁⁰ = -ψ₁⁰`.

  二能级模型的一级波函数为 `-ψ₁⁰`：
  `ψ₀⁽¹⁾ = [1/(0-1)] ψ₁⁰ = -ψ₁⁰`。 -/
theorem twoLevel_firstOrderState :
    firstOrderState twoLevelE twoLevelV twoLevelBasis 0 = - twoLevelBasis 1 := by
  rw [firstOrderState]
  rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide]
  simp [twoLevelE, twoLevelV, twoLevelBasis, matrixElement_toEuclideanLin_basisFun, levelGap]

end NDPT
/-
  TH-000051 — Nondegenerate Perturbation Theory (NDPT)
  Statements module: the card-level results and their concrete instances.

  The theory card states the Rayleigh–Schrödinger expansion for a
  nondegenerate unperturbed level `E_n⁰` with normalized eigenfunction
  `ψ_n⁰`:

  * `E_n⁽¹⁾ = ⟨ψ_n⁰|Ĥ′|ψ_n⁰⟩`,
  * `E_n⁽²⁾ = Σ_{m≠n} |⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩|² / (E_n⁰-E_m⁰)`,
  * `ψ_n⁽¹⁾ = Σ_{m≠n} [⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩/(E_n⁰-E_m⁰)] ψ_m⁰`,

  meaningful when the matrix elements are small compared with the spacings.

  The capstone `rayleigh_schrodinger_expansion` collects the three defining
  properties of this expansion: the first-order energy is real and equals the
  expectation value, the first-order state is orthogonal to the unperturbed
  state, the residual of the eigenvalue equation vanishes at first order, and
  the second-order sum equals the expectation of `Ĥ′` in the first-order
  state.  `rayleigh_schrodinger_ground_state` and
  `rayleigh_schrodinger_small_coupling` state the sign and small-coupling
  consequences of the second-order formula.  `twoLevel_rayleigh_schrodinger`
  and `twoLevel_rayleigh_schrodinger_expansion` instantiate everything on the
  explicit two-level model, where `E₀⁽¹⁾ = 0`, `E₀⁽²⁾ = -1` and
  `ψ₀⁽¹⁾ = -ψ₁⁰`.

  理论卡 TH-000051 —— 非简并微扰论（NDPT），陈述模块：卡片级结果及其具体实例。

  理论卡给出非简并未微扰能级 `E_n⁰`（本征函数 `ψ_n⁰` 已归一化）的
  Rayleigh–Schrödinger 展开：

  * `E_n⁽¹⁾ = ⟨ψ_n⁰|Ĥ′|ψ_n⁰⟩`，
  * `E_n⁽²⁾ = Σ_{m≠n} |⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩|² / (E_n⁰-E_m⁰)`，
  * `ψ_n⁽¹⁾ = Σ_{m≠n} [⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩/(E_n⁰-E_m⁰)] ψ_m⁰`，

  仅当矩阵元相对能级间距很小时展开才有意义。

  总定理 `rayleigh_schrodinger_expansion` 汇集该展开的三条定义性质：一级能量
  为实数且等于期望值、一级态与未微扰态正交、本征方程在一阶上的残差为零、
  二级求和等于 `Ĥ′` 在一级态中的期望值。`rayleigh_schrodinger_ground_state`
  与 `rayleigh_schrodinger_small_coupling` 给出二级公式的符号结论与
  小耦合界。`twoLevel_rayleigh_schrodinger` 与
  `twoLevel_rayleigh_schrodinger_expansion` 在显式二能级模型上实例化全部
  结论：`E₀⁽¹⁾ = 0`、`E₀⁽²⁾ = -1`、`ψ₀⁽¹⁾ = -ψ₁⁰`。
-/
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open scoped ComplexInnerProductSpace ComplexConjugate

namespace NDPT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The nondegenerate Rayleigh–Schrödinger expansion (card capstone).**

  Let `Ĥ = Ĥ⁰ + Ĥ′` on a complex inner-product space, let `b` be a complete
  orthonormal family of eigenfunctions of `Ĥ⁰` with real eigenvalues `E`, let
  `V` be a self-adjoint perturbation and let the level `n` be nondegenerate.
  Then:

  1. the first-order energy `E_n⁽¹⁾ = ⟨ψ_n⁰|Ĥ′|ψ_n⁰⟩` is real;
  2. the real first-order shift is this expectation value;
  3. the first-order state `ψ_n⁽¹⁾` is orthogonal to `ψ_n⁰`;
  4. `(Ĥ⁰ - E_n⁰)ψ_n⁽¹⁾ + (Ĥ′ - E_n⁽¹⁾)ψ_n⁰ = 0`;
  5. the second-order sum `E_n⁽²⁾` equals `⟨ψ_n⁽¹⁾|Ĥ′|ψ_n⁰⟩`.

  **非简并 Rayleigh–Schrödinger 展开（卡片总定理）。**

  设复内积空间上 `Ĥ = Ĥ⁰ + Ĥ′`，`b` 是 `Ĥ⁰` 的完备正交归一本征函数族，
  对应实本征值 `E`，`V` 是自伴微扰，且能级 `n` 非简并。则：

  1. 一级能量 `E_n⁽¹⁾ = ⟨ψ_n⁰|Ĥ′|ψ_n⁰⟩` 为实数；
  2. 实的一级移动就是该期望值；
  3. 一级态 `ψ_n⁽¹⁾` 与 `ψ_n⁰` 正交；
  4. `(Ĥ⁰ - E_n⁰)ψ_n⁽¹⁾ + (Ĥ′ - E_n⁽¹⁾)ψ_n⁰ = 0`；
  5. 二级求和 `E_n⁽²⁾` 等于 `⟨ψ_n⁽¹⁾|Ĥ′|ψ_n⁰⟩`。 -/
theorem rayleigh_schrodinger_expansion
    (H0 : H →ₗ[ℂ] H) (E : ι → ℝ) (V : H →ₗ[ℂ] H) (b : OrthonormalBasis ι ℂ H) (n : ι)
    (hV : V.IsSymmetric) (hH0 : ∀ i, H0 (b i) = (E i : ℂ) • b i)
    (hnd : NondegenerateAt E n) :
    (firstOrderEnergy V b n).im = 0 ∧
    (firstOrderShift V b n : ℂ) = firstOrderEnergy V b n ∧
    ⟪b n, firstOrderState E V b n⟫ = 0 ∧
    (H0 (firstOrderState E V b n) - (E n : ℂ) • firstOrderState E V b n
        + V (b n) - firstOrderEnergy V b n • b n = 0) ∧
    (secondOrderEnergy E V b n : ℂ) = ⟪firstOrderState E V b n, V (b n)⟫ := by
  exact ⟨firstOrderEnergy_im_zero hV b n, firstOrderEnergy_eq_shift hV b n,
    firstOrderState_orthogonal E V b n, firstOrder_equation H0 E V b n hH0 hnd,
    secondOrderEnergy_eq_inner E V b n⟩

/-- **The second-order energy in the shifted form**
  `E_n⁽²⁾ = ⟨ψ_n⁽¹⁾|(Ĥ′ - E_n⁽¹⁾)|ψ_n⁰⟩`.

  **二级能量的平移形式**
  `E_n⁽²⁾ = ⟨ψ_n⁽¹⁾|(Ĥ′ - E_n⁽¹⁾)|ψ_n⁰⟩`。 -/
theorem rayleigh_schrodinger_second_order_relation (E : ι → ℝ) (V : H →ₗ[ℂ] H)
    (b : OrthonormalBasis ι ℂ H) (n : ι) :
    (secondOrderEnergy E V b n : ℂ)
      = ⟪firstOrderState E V b n, V (b n) - firstOrderEnergy V b n • b n⟫ :=
  secondOrderEnergy_eq_inner_perturbation E V b n

/-- **Ground-state second-order shift.**  If `E n` is the lowest level and the
  level is nondegenerate, then the second-order correction is non-positive.

  **基态二级移动。** 若 `E n` 是最低能级且非简并，则二级修正非正。 -/
theorem rayleigh_schrodinger_ground_state (E : ι → ℝ) (V : H →ₗ[ℂ] H)
    (b : OrthonormalBasis ι ℂ H) (n : ι) (hnd : NondegenerateAt E n)
    (hground : ∀ m, E n ≤ E m) :
    secondOrderEnergy E V b n ≤ 0 :=
  secondOrderEnergy_nonpos_ground E V b n hnd hground

/-- **Small-coupling validity bound.**  If all matrix elements are bounded by
  `ε` times the corresponding level spacing, the second-order correction is at
  most `ε` times the total coupling.  This makes quantitative the card's
  statement that the expansion is meaningful only when the matrix elements are
  small compared with the spacings.

  **小耦合有效性界。** 若所有矩阵元都被对应能级间距的 `ε` 倍界住，则二级
  修正不超过总耦合的 `ε` 倍。这定量表达了卡片中“仅当矩阵元远小于能级间距
  时展开才有意义”的陈述。 -/
theorem rayleigh_schrodinger_small_coupling (E : ι → ℝ) (V : H →ₗ[ℂ] H)
    (b : OrthonormalBasis ι ℂ H) (n : ι) (hnd : NondegenerateAt E n) {ε : ℝ}
    (hsmall : ∀ m, m ≠ n → ‖matrixElement V b m n‖ ≤ ε * |levelGap E n m|) :
    |secondOrderEnergy E V b n| ≤ ε * ∑ m ∈ Finset.univ.erase n, ‖matrixElement V b m n‖ :=
  secondOrderEnergy_abs_le_of_small E V b n hnd hsmall

/-- **Concrete two-level Rayleigh–Schrödinger data.**  The two-level model has
  `E₀⁽¹⁾ = 0`, `E₀⁽²⁾ = -1` and `ψ₀⁽¹⁾ = -ψ₁⁰`.

  **具体二能级 Rayleigh–Schrödinger 数据。** 二能级模型满足
  `E₀⁽¹⁾ = 0`、`E₀⁽²⁾ = -1`、`ψ₀⁽¹⁾ = -ψ₁⁰`。 -/
theorem twoLevel_rayleigh_schrodinger :
    (firstOrderEnergy twoLevelV twoLevelBasis 0).im = 0 ∧
    firstOrderEnergy twoLevelV twoLevelBasis 0 = 0 ∧
    secondOrderEnergy twoLevelE twoLevelV twoLevelBasis 0 = -1 ∧
    firstOrderState twoLevelE twoLevelV twoLevelBasis 0 = - twoLevelBasis 1 := by
  refine ⟨?_, twoLevel_firstOrderEnergy, twoLevel_secondOrderEnergy, twoLevel_firstOrderState⟩
  rw [twoLevel_firstOrderEnergy]
  rfl

/-- The two-level model satisfies the hypotheses of the card capstone.

  二能级模型满足卡片总定理的全部假设。 -/
theorem twoLevel_rayleigh_schrodinger_expansion :
    (firstOrderEnergy twoLevelV twoLevelBasis 0).im = 0 ∧
    (firstOrderShift twoLevelV twoLevelBasis 0 : ℂ) = firstOrderEnergy twoLevelV twoLevelBasis 0 ∧
    ⟪twoLevelBasis 0, firstOrderState twoLevelE twoLevelV twoLevelBasis 0⟫ = 0 ∧
    (twoLevelH0 (firstOrderState twoLevelE twoLevelV twoLevelBasis 0)
        - (0 : ℂ) • firstOrderState twoLevelE twoLevelV twoLevelBasis 0
        + twoLevelV (twoLevelBasis 0)
        - firstOrderEnergy twoLevelV twoLevelBasis 0 • twoLevelBasis 0 = 0) ∧
    (secondOrderEnergy twoLevelE twoLevelV twoLevelBasis 0 : ℂ)
      = ⟪firstOrderState twoLevelE twoLevelV twoLevelBasis 0, twoLevelV (twoLevelBasis 0)⟫ :=
  rayleigh_schrodinger_expansion twoLevelH0 twoLevelE twoLevelV twoLevelBasis 0
    twoLevelV_isSymmetric twoLevel_eigen twoLevel_nondegenerate

/-- The ground-state ordering in the two-level model: `E₀ = 0 ≤ E₁ = 1`.

  二能级模型中的基态序：`E₀ = 0 ≤ E₁ = 1`。 -/
theorem twoLevel_ground : ∀ m, twoLevelE 0 ≤ twoLevelE m := by
  intro m
  fin_cases m <;> simp [twoLevelE]

/-- The two-level second-order correction is non-positive, as predicted by the
  ground-state theorem.

  二能级二级修正非正，与基态定理一致。 -/
theorem twoLevel_secondOrder_nonpos :
    secondOrderEnergy twoLevelE twoLevelV twoLevelBasis 0 ≤ 0 :=
  rayleigh_schrodinger_ground_state twoLevelE twoLevelV twoLevelBasis 0
    twoLevel_nondegenerate twoLevel_ground

/-- The two-level model satisfies the small-coupling hypothesis with `ε = 1`,
  which reproduces the bound `|E₀⁽²⁾| ≤ 1` and is tight at `E₀⁽²⁾ = -1`.

  二能级模型在 `ε = 1` 时满足小耦合假设，给出界 `|E₀⁽²⁾| ≤ 1`，并在
  `E₀⁽²⁾ = -1` 处取到等号。 -/
theorem twoLevel_smallCoupling_bound :
    |secondOrderEnergy twoLevelE twoLevelV twoLevelBasis 0| ≤ 1 := by
  have hsmall : ∀ m, m ≠ (0 : Fin 2) →
      ‖matrixElement twoLevelV twoLevelBasis m 0‖ ≤ (1 : ℝ) * |levelGap twoLevelE 0 m| := by
    intro m hm
    fin_cases m
    · exact absurd rfl hm
    · simp [twoLevelE, twoLevelV, twoLevelBasis, matrixElement_toEuclideanLin_basisFun, levelGap]
  have h := rayleigh_schrodinger_small_coupling twoLevelE twoLevelV twoLevelBasis 0
    twoLevel_nondegenerate hsmall
  simpa [twoLevelE, twoLevelV, twoLevelBasis, matrixElement_toEuclideanLin_basisFun,
    levelGap] using h

end NDPT