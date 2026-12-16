/-
Interface copy — LEFT theory.

Source: TH-000156 "Canonical Commutation Relation and Heisenberg Uncertainty"
(abbrev CCR), theory_version = 1,
submission_id = sub_b71a7fdcd5b3a5682f8c4528,
repo_commit = a299a2b632f0d5cb6848e558243e5945dd743ea0,
repo_path = theories/TH-000156/v1/submissions/sub_b71a7fdcd5b3a5682f8c4528.

Verbatim concatenation of the accepted artifact's `Definitions.lean`,
`Statements.lean` and `Proofs.lean` (in dependency order); only the local
`import` lines were hoisted to the top. No declaration name or signature is
changed and no proof is edited.
-/

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Data.Matrix.Mul

/-
TH-000156 (CCR) — 正则对易关系与 Heisenberg 不确定性：定义层 / definitions layer.

本文件只放定义与随后被证明使用的接口引理：交换子 `commutator`、态上的均值
`mean`、中心化向量 `centered`、方差 `variance` / 标准差 `stdDev`、协方差
`covariance`，以及把 `ℏ` 与「位置 × 动量」的 SI 量纲接到 kernel 的
`Dimension` / `Quantity` / `PhysicalConstants` 上的量纲层。

This file contains only definitions together with the small interface lemmas used
afterwards: the commutator `commutator`, the mean `mean` of an operator in a state,
the centred vector `centered`, the variance `variance` / standard deviation
`stdDev`, the covariance `covariance`, and the dimension layer that attaches `ℏ`
and "position × momentum" to the kernel `Dimension` / `Quantity` /
`PhysicalConstants` interface.
-/

open scoped ComplexInnerProductSpace ComplexConjugate
open ChemLean.Kernel (Dimension Quantity PhysicalConstants)

namespace CCR

/-! ## 1. 算符代数 / operator algebra -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- 有界算符的交换子 $[A,B]=AB-BA$。
    The commutator $[A,B]=AB-BA$ of bounded operators. -/
noncomputable def commutator (A B : H →L[ℂ] H) : H →L[ℂ] H := A * B - B * A

omit [CompleteSpace H] in
@[simp] theorem commutator_apply (A B : H →L[ℂ] H) (ψ : H) :
    commutator A B ψ = A (B ψ) - B (A ψ) := rfl

/-- 态 $\\psi$ 上算符 $A$ 的期望（实部）：$\\langle A\\rangle=\\operatorname{Re}\\langle A\\psi,\\psi\\rangle$。
    The expectation of $A$ in the state $\\psi$: $\\langle A\\rangle=\\operatorname{Re}\\langle A\\psi,\\psi\\rangle$. -/
noncomputable def mean (A : H →L[ℂ] H) (ψ : H) : ℝ := (⟪A ψ, ψ⟫).re

/-- 中心化向量 $(A-\\langle A\\rangle)\\psi$。
    The centred vector $(A-\\langle A\\rangle)\\psi$. -/
noncomputable def centered (A : H →L[ℂ] H) (ψ : H) : H :=
  A ψ - ((mean A ψ : ℝ) : ℂ) • ψ

/-- 方差 $\\sigma_A^2=\\langle(A-\\langle A\\rangle)^2\\rangle=\\|(A-\\langle A\\rangle)\\psi\\|^2$。
    The variance $\\sigma_A^2=\\|(A-\\langle A\\rangle)\\psi\\|^2$. -/
noncomputable def variance (A : H →L[ℂ] H) (ψ : H) : ℝ := ‖centered A ψ‖ ^ 2

/-- 标准差 $\\sigma_A=(\\langle A^2\\rangle-\\langle A\\rangle^2)^{1/2}=\\|(A-\\langle A\\rangle)\\psi\\|$。
    The standard deviation $\\sigma_A=\\|(A-\\langle A\\rangle)\\psi\\|$, i.e. the square root of the variance. -/
noncomputable def stdDev (A : H →L[ℂ] H) (ψ : H) : ℝ := Real.sqrt (variance A ψ)

/-- 协方差 $\\operatorname{Cov}(A,B)=\\operatorname{Re}\\langle(A-\\langle A\\rangle)\\psi,(B-\\langle B\\rangle)\\psi\\rangle$。
    The covariance $\\operatorname{Cov}(A,B)=\\operatorname{Re}\\langle(A-\\langle A\\rangle)\\psi,(B-\\langle B\\rangle)\\psi\\rangle$. -/
noncomputable def covariance (A B : H →L[ℂ] H) (ψ : H) : ℝ :=
  (⟪centered A ψ, centered B ψ⟫).re

/-- Heisenberg 下界 $\\hbar/2$。
    The Heisenberg lower bound $\\hbar/2$. -/
noncomputable def heisenbergBound (hbar : ℝ) : ℝ := hbar / 2

/-! ## 2. 量纲层（kernel 接口）/ dimension layer (kernel interface) -/

/-- 动量的 SI 量纲 $\\mathsf{M}\\,\\mathsf{L}\\,\\mathsf{T}^{-1}$。
    The SI dimension of momentum, $\\mathsf{M}\\,\\mathsf{L}\\,\\mathsf{T}^{-1}$. -/
def momentumDim : Dimension := { L := 1, M := 1, T := -1 }

/-- 位置与动量的量纲之和等于作用量的量纲 $[x][p]=[\\hbar]$。
    The dimensions of position and momentum add up to the dimension of action, $[x][p]=[\\hbar]$. -/
theorem length_add_momentumDim : Dimension.length + momentumDim = Dimension.action := by
  decide

/-- 由 kernel 的 `PhysicalConstants` 给出的约化 Planck 常数 $\\hbar=h/(2\\pi)$，量纲为作用量。
    The reduced Planck constant $\\hbar=h/(2\\pi)$ built from the kernel `PhysicalConstants`,
    with the dimension of action. -/
noncomputable def hbar (C : PhysicalConstants) : Quantity Dimension.action :=
  ⟨C.h / (2 * Real.pi)⟩

theorem hbar_val (C : PhysicalConstants) : (hbar C).val = C.h / (2 * Real.pi) := rfl

theorem hbar_pos (C : PhysicalConstants) : 0 < (hbar C).val := by
  rw [hbar_val]
  have hpi : 0 < 2 * Real.pi := by positivity
  exact div_pos C.h_pos hpi

/-- 位置不确定度与动量不确定度的乘积是一个作用量（量纲上可与 $\\hbar/2$ 比较）：
    乘积的数值就是两个因子数值之积，而由 `length_add_momentumDim` 其量纲为 `Dimension.action`。
    The product of a position uncertainty and a momentum uncertainty is an action, hence
    dimensionally comparable with $\\hbar/2$: its value is the product of the two values, and
    by `length_add_momentumDim` its dimension is `Dimension.action`. -/
theorem uncertainty_product_val (sx : Quantity Dimension.length) (sp : Quantity momentumDim) :
    (Quantity.mul sx sp).val = sx.val * sp.val :=
  Quantity.mul_val sx sp

/-- 下界 $\\hbar/2$ 的量纲同为作用量：$\\tfrac12\\hbar$ 落在 `Dimension.action` 中。
    The lower bound $\\hbar/2$ carries the same dimension of action: $\\tfrac12\\hbar$ lives in
    `Dimension.action`. -/
theorem heisenbergBound_is_action (C : PhysicalConstants) :
    (Quantity.smul (1 / 2 : ℝ) (hbar C)).val = (hbar C).val / 2 := by
  simp [Quantity.smul, div_eq_mul_inv, mul_comm]

/-! ## 3. 位置表象 / position representation -/

/-- 位置表象中的位置算符 $(\\hat x f)(x)=x\\,f(x)$。
    The position operator in the position representation, $(\\hat x f)(x)=x\\,f(x)$. -/
noncomputable def posOp (f : ℝ → ℂ) : ℝ → ℂ := fun x => (x : ℂ) * f x

/-- 位置表象中的动量算符 $(\\hat p f)(x)=-i\\hbar\\,f'(x)$。
    The momentum operator in the position representation, $(\\hat p f)(x)=-i\\hbar\\,f'(x)$. -/
noncomputable def momOp (hbar : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun x => -Complex.I * (hbar : ℂ) * deriv f x

/-! ## 4. 多方向的笛卡尔正则族 / canonical family over Cartesian directions -/

/-- $n$ 个笛卡尔方向上的正则算符族：位置与动量各自自伴，同族不同方向彼此对易，
    且不同方向的位置与动量对易（即卡片中 $[\\hat x,\\hat y]=[\\hat p_x,\\hat p_y]
    =[\\hat x,\\hat p_y]=0$ 的结构）。
    A family of canonical operators over $n$ Cartesian directions: position and momentum
    operators are self-adjoint, operators inside one family commute, and positions commute
    with momenta in different directions — the structure of the card's
    $[\\hat x,\\hat y]=[\\hat p_x,\\hat p_y]=[\\hat x,\\hat p_y]=0$. -/
structure Directions (n : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- 第 $i$ 个方向的位置算符 / the position operator of direction $i$ -/
  pos : Fin n → H →L[ℂ] H
  /-- 第 $i$ 个方向的动量算符 / the momentum operator of direction $i$ -/
  mom : Fin n → H →L[ℂ] H
  pos_self : ∀ i, IsSelfAdjoint (pos i)
  mom_self : ∀ i, IsSelfAdjoint (mom i)
  pos_comm : ∀ i j, i ≠ j → commutator (pos i) (pos j) = 0
  mom_comm : ∀ i j, i ≠ j → commutator (mom i) (mom j) = 0
  cross_comm : ∀ i j, i ≠ j → commutator (pos i) (mom j) = 0

end CCR

/-
TH-000156 (CCR) — 正则对易关系与 Heisenberg 不确定性：陈述层。

本文件逐条对应理论卡：交换子代数（第 1 节）、态的矩与协方差（第 2 节）、由
Cauchy–Schwarz 给出的 Robertson 界（第 3 节）、CCR 给出 $\\sigma_x\\sigma_p\\ge\\hbar/2$
（第 4 节）、共轭变量不能同时定域（第 5 节）、位置表象中 $[\\hat x,\\hat p]=i\\hbar$
（第 6 节）、不同方向的坐标与动量对易（第 7 节）。

This file follows the theory card clause by clause: the commutator algebra (§1), moments
and covariance of a state (§2), the Robertson bound obtained from Cauchy–Schwarz (§3),
$\\sigma_x\\sigma_p\\ge\\hbar/2$ from the CCR (§4), the impossibility of simultaneous sharp
localization of conjugate variables (§5), $[\\hat x,\\hat p]=i\\hbar$ in the position
representation (§6), and the commutation of coordinates and momenta in different directions (§7).
-/

open scoped ComplexInnerProductSpace ComplexConjugate
open ChemLean.Kernel (Dimension Quantity PhysicalConstants)

namespace CCR

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## 1. 交换子代数 / the commutator algebra -/

theorem commutator_self (A : H →L[ℂ] H) : commutator A A = 0 := by
  simp [commutator]

theorem commutator_antisymm (A B : H →L[ℂ] H) : commutator A B = -commutator B A := by
  simp [commutator]

theorem commutator_add_left (A B C : H →L[ℂ] H) :
    commutator (A + B) C = commutator A C + commutator B C := by
  simp only [commutator, add_mul, mul_add]
  abel

theorem commutator_add_right (A B C : H →L[ℂ] H) :
    commutator A (B + C) = commutator A B + commutator A C := by
  simp only [commutator, add_mul, mul_add]
  abel

theorem commutator_smul_left (c : ℂ) (A B : H →L[ℂ] H) :
    commutator (c • A) B = c • commutator A B := by
  simp only [commutator, smul_sub, smul_mul_assoc, mul_smul_comm]

theorem commutator_smul_right (c : ℂ) (A B : H →L[ℂ] H) :
    commutator A (c • B) = c • commutator A B := by
  simp only [commutator, smul_sub, mul_smul_comm, smul_mul_assoc]

/-- 交换子满足 Jacobi 恒等式 $[[A,B],C]+[[B,C],A]+[[C,A],B]=0$。
    The commutator satisfies the Jacobi identity $[[A,B],C]+[[B,C],A]+[[C,A],B]=0$. -/
theorem commutator_jacobi (A B C : H →L[ℂ] H) :
    commutator (commutator A B) C + commutator (commutator B C) A +
      commutator (commutator C A) B = 0 := by
  simp only [commutator]
  noncomm_ring

/-! ## 2. 态的矩与协方差 / moments and covariance of a state -/

/-- 自伴算符的期望是实数：$\\langle A\\psi,\\psi\\rangle=\\langle A\\rangle$。
    The expectation of a self-adjoint operator is real: $\\langle A\\psi,\\psi\\rangle=\\langle A\\rangle$. -/
theorem mean_inner {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (ψ : H) :
    ⟪A ψ, ψ⟫ = (((mean A ψ : ℝ)) : ℂ) := by
  have h2 : (starRingEnd ℂ) ⟪A ψ, ψ⟫ = ⟪ψ, A ψ⟫ := by
    simpa using inner_conj_symm (𝕜 := ℂ) ψ (A ψ)
  have h1 : (starRingEnd ℂ) ⟪A ψ, ψ⟫ = ⟪A ψ, ψ⟫ := by
    rw [h2]
    simpa using (hA.isSymmetric ψ ψ).symm
  exact (Complex.conj_eq_iff_re.mp h1).symm

theorem inner_apply_mean {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (ψ : H) :
    ⟪ψ, A ψ⟫ = (((mean A ψ : ℝ)) : ℂ) := by
  have h2 : (starRingEnd ℂ) ⟪A ψ, ψ⟫ = ⟪ψ, A ψ⟫ := by
    simpa using inner_conj_symm (𝕜 := ℂ) ψ (A ψ)
  rw [← h2, mean_inner hA ψ, Complex.conj_ofReal]

/-- 中心化向量与态正交：$\\langle (A-\\langle A\\rangle)\\psi,\\psi\\rangle=0$（归一化态）。
    The centred vector is orthogonal to the state, $\\langle (A-\\langle A\\rangle)\\psi,\\psi\\rangle=0$,
    for a normalized state. -/
theorem inner_centered_self {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hψ : ‖ψ‖ = 1) :
    ⟪centered A ψ, ψ⟫ = 0 := by
  rw [centered, inner_sub_left, inner_smul_left, mean_inner hA ψ, Complex.conj_ofReal,
    inner_self_eq_norm_sq_to_K, hψ]
  norm_num

theorem inner_self_centered {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hψ : ‖ψ‖ = 1) :
    ⟪ψ, centered A ψ⟫ = 0 := by
  rw [centered, inner_sub_right, inner_smul_right, inner_apply_mean hA ψ,
    inner_self_eq_norm_sq_to_K, hψ]
  norm_num

/-- 协方差核：$\\langle(A-\\langle A\\rangle)\\psi,(B-\\langle B\\rangle)\\psi\\rangle
    =\\langle A\\psi,B\\psi\\rangle-\\langle A\\rangle\\langle B\\rangle$。
    The covariance kernel: $\\langle(A-\\langle A\\rangle)\\psi,(B-\\langle B\\rangle)\\psi\\rangle
    =\\langle A\\psi,B\\psi\\rangle-\\langle A\\rangle\\langle B\\rangle$. -/
theorem inner_centered_centered {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hψ : ‖ψ‖ = 1) :
    ⟪centered A ψ, centered B ψ⟫ =
      ⟪A ψ, B ψ⟫ - (((mean A ψ * mean B ψ : ℝ)) : ℂ) := by
  have hX := inner_centered_self hA hψ
  have hY := inner_apply_mean hB ψ
  calc ⟪centered A ψ, centered B ψ⟫
      = ⟪centered A ψ, B ψ⟫ - ⟪centered A ψ, (((mean B ψ : ℝ)) : ℂ) • ψ⟫ := by
        rw [show centered B ψ = B ψ - (((mean B ψ : ℝ)) : ℂ) • ψ from rfl, inner_sub_right]
    _ = ⟪centered A ψ, B ψ⟫ - (((mean B ψ : ℝ)) : ℂ) * ⟪centered A ψ, ψ⟫ := by
        rw [inner_smul_right]
    _ = ⟪centered A ψ, B ψ⟫ := by rw [hX, mul_zero, sub_zero]
    _ = ⟪A ψ, B ψ⟫ - (((mean A ψ : ℝ)) : ℂ) * ⟪ψ, B ψ⟫ := by
        rw [show centered A ψ = A ψ - (((mean A ψ : ℝ)) : ℂ) • ψ from rfl, inner_sub_left,
          inner_smul_left, Complex.conj_ofReal]
    _ = ⟪A ψ, B ψ⟫ - (((mean A ψ * mean B ψ : ℝ)) : ℂ) := by
        rw [hY, ← Complex.ofReal_mul]

theorem variance_nonneg (A : H →L[ℂ] H) (ψ : H) : 0 ≤ variance A ψ :=
  sq_nonneg _

/-- 标准差就是中心化向量的范数：$\\sigma_A=\\|(A-\\langle A\\rangle)\\psi\\|$。
    The standard deviation is the norm of the centred vector, $\\sigma_A=\\|(A-\\langle A\\rangle)\\psi\\|$. -/
theorem stdDev_eq_norm (A : H →L[ℂ] H) (ψ : H) : stdDev A ψ = ‖centered A ψ‖ := by
  rw [stdDev, variance, Real.sqrt_sq (norm_nonneg _)]

theorem variance_eq_stdDev_sq (A : H →L[ℂ] H) (ψ : H) :
    variance A ψ = stdDev A ψ ^ 2 := by
  rw [stdDev_eq_norm, variance]

/-! ## 3. Robertson 界（Cauchy–Schwarz）/ the Robertson bound -/

/-- 交换子的期望：$\\langle[A,B]\\rangle=\\langle B\\psi,A\\psi\\rangle-\\langle A\\psi,B\\psi\\rangle$。
    The expectation of the commutator,
    $\\langle[A,B]\\rangle=\\langle B\\psi,A\\psi\\rangle-\\langle A\\psi,B\\psi\\rangle$. -/
theorem commutator_expectation {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (ψ : H) :
    ⟪commutator A B ψ, ψ⟫ = ⟪B ψ, A ψ⟫ - ⟪A ψ, B ψ⟫ := by
  have hA' : ⟪A (B ψ), ψ⟫ = ⟪B ψ, A ψ⟫ := by simpa using hA.isSymmetric (B ψ) ψ
  have hB' : ⟪B (A ψ), ψ⟫ = ⟪A ψ, B ψ⟫ := by simpa using hB.isSymmetric (A ψ) ψ
  rw [commutator_apply, inner_sub_left, hA', hB']

theorem inner_B_A_eq_conj {A B : H →L[ℂ] H} (ψ : H) :
    ⟪B ψ, A ψ⟫ = (starRingEnd ℂ) ⟪A ψ, B ψ⟫ := by
  have h : (starRingEnd ℂ) ⟪B ψ, A ψ⟫ = ⟪A ψ, B ψ⟫ := by
    simpa using inner_conj_symm (𝕜 := ℂ) (B ψ) (A ψ)
  rw [← h]
  simp

/-- 中心化协方差的虚部只由交换子决定：把 $\\langle A\\rangle\\langle B\\rangle$ 这一实的平移消掉。
    The skew part of the centred covariance is determined by the commutator alone: the real
    shift $\\langle A\\rangle\\langle B\\rangle$ cancels. -/
theorem centered_skew_eq {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hψ : ‖ψ‖ = 1) :
    ⟪centered A ψ, centered B ψ⟫ - (starRingEnd ℂ) ⟪centered A ψ, centered B ψ⟫ =
      ⟪A ψ, B ψ⟫ - (starRingEnd ℂ) ⟪A ψ, B ψ⟫ := by
  rw [inner_centered_centered hA hB hψ, map_sub, Complex.conj_ofReal]
  ring

/-- **Robertson 不等式**：$|\\langle[A,B]\\rangle|\\le 2\\sigma_A\\sigma_B$。
    证明只用 Cauchy–Schwarz 与自伴性，不需要谱理论。
    **Robertson's inequality**: $|\\langle[A,B]\\rangle|\\le 2\\sigma_A\\sigma_B$.  The proof uses
    only Cauchy–Schwarz and self-adjointness; no spectral theory is required. -/
theorem robertson {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hψ : ‖ψ‖ = 1) :
    ‖⟪commutator A B ψ, ψ⟫‖ ≤ 2 * stdDev A ψ * stdDev B ψ := by
  have hcomm := commutator_expectation hA hB ψ
  have hBA := inner_B_A_eq_conj (A := A) (B := B) ψ
  have hskew := centered_skew_eq hA hB hψ
  have hrepr : ⟪commutator A B ψ, ψ⟫ =
      -(⟪centered A ψ, centered B ψ⟫ -
        (starRingEnd ℂ) ⟪centered A ψ, centered B ψ⟫) := by
    rw [hcomm, hBA, hskew]
    ring
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (centered A ψ) (centered B ψ)
  calc ‖⟪commutator A B ψ, ψ⟫‖
      = ‖⟪centered A ψ, centered B ψ⟫ -
          (starRingEnd ℂ) ⟪centered A ψ, centered B ψ⟫‖ := by rw [hrepr, norm_neg]
    _ ≤ ‖⟪centered A ψ, centered B ψ⟫‖ +
          ‖(starRingEnd ℂ) ⟪centered A ψ, centered B ψ⟫‖ := norm_sub_le _ _
    _ = 2 * ‖⟪centered A ψ, centered B ψ⟫‖ := by
        have h : ‖(starRingEnd ℂ) ⟪centered A ψ, centered B ψ⟫‖ =
            ‖⟪centered A ψ, centered B ψ⟫‖ := by
          simpa using (norm_inner_symm (centered A ψ) (centered B ψ)).symm
        rw [h]
        ring
    _ ≤ 2 * (‖centered A ψ‖ * ‖centered B ψ‖) := by linarith
    _ = 2 * stdDev A ψ * stdDev B ψ := by rw [stdDev_eq_norm, stdDev_eq_norm]; ring

/-! ## 4. CCR 给出 $\\sigma_x\\sigma_p\\ge\\hbar/2$ / Heisenberg from the CCR -/

theorem stdDev_nonneg (A : H →L[ℂ] H) (ψ : H) : 0 ≤ stdDev A ψ :=
  Real.sqrt_nonneg _

theorem commutator_expectation_norm {A B : H →L[ℂ] H} (ψ : H) {hbar : ℝ}
    (hCCR : ⟪commutator A B ψ, ψ⟫ = ((hbar : ℝ) : ℂ) * Complex.I) (hhbar : 0 ≤ hbar) :
    ‖⟪commutator A B ψ, ψ⟫‖ = hbar := by
  rw [hCCR, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hhbar]

/-- **Heisenberg 不确定性不等式**：若态 $\\psi$ 满足 $\\langle[\\hat A,\\hat B]\\rangle=i\\hbar$
    （即 CCR 在态上成立），则 $\\sigma_A\\sigma_B\\ge\\hbar/2$。
    **Heisenberg's uncertainty inequality**: if the state $\\psi$ satisfies
    $\\langle[\\hat A,\\hat B]\\rangle=i\\hbar$ (the CCR on the state), then
    $\\sigma_A\\sigma_B\\ge\\hbar/2$. -/
theorem heisenberg_of_ccr {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hψ : ‖ψ‖ = 1) {hbar : ℝ} (hhbar : 0 ≤ hbar)
    (hCCR : ⟪commutator A B ψ, ψ⟫ = ((hbar : ℝ) : ℂ) * Complex.I) :
    hbar / 2 ≤ stdDev A ψ * stdDev B ψ := by
  have hrob := robertson hA hB hψ
  have hnorm := commutator_expectation_norm ψ hCCR hhbar
  linarith

/-- 平方形式：$\\sigma_A^2\\sigma_B^2\\ge(\\hbar/2)^2$（卡片中的 $\\sigma_A\\sigma_B$ 即"二阶矩"形式）。
    The squared form: $\\sigma_A^2\\sigma_B^2\\ge(\\hbar/2)^2$. -/
theorem variance_product_ge {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hψ : ‖ψ‖ = 1) {hbar : ℝ} (hhbar : 0 ≤ hbar)
    (hCCR : ⟪commutator A B ψ, ψ⟫ = ((hbar : ℝ) : ℂ) * Complex.I) :
    (hbar / 2) ^ 2 ≤ variance A ψ * variance B ψ := by
  have h := heisenberg_of_ccr hA hB hψ hhbar hCCR
  have hA0 := stdDev_nonneg A ψ
  have hB0 := stdDev_nonneg B ψ
  have e1 : variance A ψ = stdDev A ψ ^ 2 := variance_eq_stdDev_sq A ψ
  have e2 : variance B ψ = stdDev B ψ ^ 2 := variance_eq_stdDev_sq B ψ
  rw [e1, e2]
  nlinarith [mul_nonneg hA0 hB0]

/-! ## 5. 共轭变量不能同时任意精确地定域 / no simultaneous sharp localization -/

/-- 本征态上方差为零：$A\\psi=\\lambda\\psi$ 且 $\\|\\psi\\|=1$ 时 $\\sigma_A^2=0$。
    The variance vanishes on an eigenvector: if $A\\psi=\\lambda\\psi$ with $\\|\\psi\\|=1$ then
    $\\sigma_A^2=0$. -/
theorem variance_eq_zero_of_eigen (A : H →L[ℂ] H) (hψ : ‖ψ‖ = 1)
    {lam : ℝ} (h : A ψ = ((lam : ℝ) : ℂ) • ψ) : variance A ψ = 0 := by
  have hmean : mean A ψ = lam := by
    simp only [mean, h, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, hψ]
    norm_num
  simp only [variance, centered, hmean, h, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]

/-- 共同本征态上交换子的期望为零。
    On a common eigenvector the expectation of the commutator vanishes. -/
theorem commutator_expectation_zero_of_eigen {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hψ : ‖ψ‖ = 1) {lam mu : ℝ}
    (hAe : A ψ = ((lam : ℝ) : ℂ) • ψ) (hBe : B ψ = ((mu : ℝ) : ℂ) • ψ) :
    ⟪commutator A B ψ, ψ⟫ = 0 := by
  have hA' : ⟪A (B ψ), ψ⟫ = ⟪B ψ, A ψ⟫ := by simpa using hA.isSymmetric (B ψ) ψ
  have hB' : ⟪B (A ψ), ψ⟫ = ⟪A ψ, B ψ⟫ := by simpa using hB.isSymmetric (A ψ) ψ
  rw [commutator_apply, inner_sub_left, hA', hB', hAe, hBe]
  rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  rw [Complex.conj_ofReal, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, hψ]
  norm_num
  ring

/-- **CCR 禁止同时精确确定**：若 $i\\hbar$ 出现在 $\\langle[\\hat A,\\hat B]\\rangle$ 中且
    $\\hbar>0$，则 $\\sigma_A^2$ 与 $\\sigma_B^2$ 不可能同时为零。
    **The CCR forbids simultaneous sharpness**: if $i\\hbar$ appears in
    $\\langle[\\hat A,\\hat B]\\rangle$ with $\\hbar>0$, then $\\sigma_A^2$ and $\\sigma_B^2$ cannot both
    vanish. -/
theorem no_simultaneous_sharpness {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hψ : ‖ψ‖ = 1) {hbar : ℝ} (hpos : 0 < hbar)
    (hCCR : ⟪commutator A B ψ, ψ⟫ = ((hbar : ℝ) : ℂ) * Complex.I) :
    ¬ (variance A ψ = 0 ∧ variance B ψ = 0) := by
  rintro ⟨hVA, hVB⟩
  have h := heisenberg_of_ccr hA hB hψ hpos.le hCCR
  have hA0 : stdDev A ψ = 0 := by
    rw [stdDev_eq_norm]
    have : variance A ψ = ‖centered A ψ‖ ^ 2 := rfl
    rw [hVA] at this
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this.symm
  have hB0 : stdDev B ψ = 0 := by
    rw [stdDev_eq_norm]
    have : variance B ψ = ‖centered B ψ‖ ^ 2 := rfl
    rw [hVB] at this
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this.symm
  rw [hA0, hB0, mul_zero] at h
  linarith

/-- **CCR 排除共同本征态**：$\\hbar>0$ 时位置与动量的共轭对没有共同本征矢量（不能共享完备的
    确定本征态集）。
    **The CCR excludes common eigenvectors**: for $\\hbar>0$ a conjugate pair has no common
    eigenvector, i.e. position and momentum cannot share a complete set of sharp eigenstates. -/
theorem ccr_excludes_common_eigenvector {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hψ : ‖ψ‖ = 1) {hbar : ℝ} (hpos : 0 < hbar)
    (hCCR : ⟪commutator A B ψ, ψ⟫ = ((hbar : ℝ) : ℂ) * Complex.I) :
    ¬ ∃ lam mu : ℝ, A ψ = ((lam : ℝ) : ℂ) • ψ ∧ B ψ = ((mu : ℝ) : ℂ) • ψ := by
  rintro ⟨lam, mu, hAe, hBe⟩
  have hzero := commutator_expectation_zero_of_eigen hA hB hψ hAe hBe
  have hnorm := commutator_expectation_norm ψ hCCR hpos.le
  rw [hzero, norm_zero] at hnorm
  linarith

/-! ## 6. 位置表象中的 $[\\hat x,\\hat p]=i\\hbar$ / the CCR in the position representation -/

/-- **位置表象中的正则对易关系**：对可微的 $f$，逐点有
    $[\\hat x,\\hat p]f(x)=\\big(\\hat x(\\hat pf)-\\hat p(\\hat xf)\\big)(x)=i\\hbar\\,f(x)$，
    其中 $\\hat p=-i\\hbar\\,d/dx$。证明只用乘积法则，不需要谱理论。
    **The canonical commutation relation in the position representation**: for differentiable
    $f$, pointwise $[\\hat x,\\hat p]f(x)=i\\hbar\\,f(x)$ with $\\hat p=-i\\hbar\\,d/dx$.  The proof
    uses only the product rule; no spectral theory is involved. -/
theorem position_representation_ccr (hbar : ℝ) (f : ℝ → ℂ) (x : ℝ)
    (hf : DifferentiableAt ℝ f x) :
    posOp (momOp hbar f) x - momOp hbar (posOp f) x =
      Complex.I * ((hbar : ℝ) : ℂ) * f x := by
  have hu : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hprod : HasDerivAt (fun y : ℝ => (y : ℂ) * f y) (1 * f x + (x : ℂ) * deriv f x) x :=
    hu.mul hf.hasDerivAt
  have hd : deriv (fun y : ℝ => (y : ℂ) * f y) x = 1 * f x + (x : ℂ) * deriv f x := hprod.deriv
  have hp : posOp f = fun y : ℝ => (y : ℂ) * f y := rfl
  simp only [posOp, momOp, hp, hd]
  ring

/-! ## 7. 不同方向的坐标与动量对易 / different Cartesian directions commute -/

variable {n : ℕ}

theorem Directions.cross_expectation_zero (D : Directions n H) {i j : Fin n} (hij : i ≠ j)
    (ψ : H) : ⟪commutator (D.pos i) (D.mom j) ψ, ψ⟫ = 0 := by
  rw [D.cross_comm i j hij]
  simp

/-- 不同方向的位置与动量之间不可能出现 $i\\hbar$（$\\hbar>0$）的 CCR 期望：该对变量没有
    Heisenberg 型下界。
    No $i\\hbar$ ($\\hbar>0$) CCR expectation can occur between a position and a momentum in
    different directions: that pair carries no Heisenberg-type lower bound. -/
theorem Directions.no_ccr_across_directions (D : Directions n H) {i j : Fin n} (hij : i ≠ j)
    (ψ : H) {hbar : ℝ} (hpos : 0 < hbar) :
    ⟪commutator (D.pos i) (D.mom j) ψ, ψ⟫ ≠ ((hbar : ℝ) : ℂ) * Complex.I := by
  rw [D.cross_expectation_zero hij ψ]
  intro h
  have hnorm : (0 : ℝ) = hbar := by
    have h2 := congrArg norm h
    simp only [norm_zero, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs] at h2
    rw [abs_of_nonneg hpos.le] at h2
    exact h2
  linarith

/-- 不同方向的 Robertson 界退化为 $0$：$\\sigma_{x_i}\\sigma_{p_j}\\ge0$ 不含任何 $\\hbar$ 信息。
    The Robertson bound degenerates to $0$ for different directions: the inequality
    $\\sigma_{x_i}\\sigma_{p_j}\\ge0$ carries no $\\hbar$ information. -/
theorem Directions.cross_robertson_degenerate (D : Directions n H) {i j : Fin n} (hij : i ≠ j)
    (ψ : H) :
    ‖⟪commutator (D.pos i) (D.mom j) ψ, ψ⟫‖ ≤ 2 * stdDev (D.pos i) ψ * stdDev (D.mom j) ψ := by
  rw [D.cross_expectation_zero hij ψ, norm_zero]
  have h1 := stdDev_nonneg (D.pos i) ψ
  have h2 := stdDev_nonneg (D.mom j) ψ
  nlinarith [mul_nonneg h1 h2]

end CCR

/-
TH-000156 (CCR) — 正则对易关系与 Heisenberg 不确定性：证明层 / proofs layer.

本文件包含
* 第 1 节：两能级见证模型（$\\mathbb C^2$ 上的 $\\sigma_z$ 与 $\\sigma_y$），用于展示 CCR 假设
  可满足、并且下界 $\\hbar/2$ 在 $\\hbar=2$ 时被精确取到；
* 第 2–4 节：由 `Statements` 中的分量结果组装的三个主定理与非平凡性检验。
This file contains
* §1: the two-level witness model ($\\sigma_z$ and $\\sigma_y$ on $\\mathbb C^2$), exhibiting
  satisfiability of the CCR hypothesis and exact attainment of the bound $\\hbar/2$ at $\\hbar=2$;
* §2–4: the three main theorems assembled from the component results of `Statements`, plus
  nontriviality checks.
-/

open scoped ComplexInnerProductSpace ComplexConjugate Matrix
open ChemLean.Kernel (Dimension Quantity PhysicalConstants)

namespace CCR

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false

/-! ## 1. 两能级见证模型 / the two-level witness model -/

/-- 两维复 Hilbert 空间 $\\mathbb C^2$（$\\ell^2$ 内积）。
    The two-dimensional complex Hilbert space $\\mathbb C^2$ with the $\\ell^2$ inner product. -/
abbrev H2 : Type := EuclideanSpace ℂ (Fin 2)

/-- Pauli 矩阵 $\\sigma_z=\\mathrm{diag}(1,-1)$。
    The Pauli matrix $\\sigma_z=\\mathrm{diag}(1,-1)$. -/
noncomputable def zMat : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Pauli 矩阵 $\\sigma_y$。
    The Pauli matrix $\\sigma_y$. -/
noncomputable def yMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- 位置方向的见证算符 $\\sigma_z$。
    The witness operator $\\sigma_z$ playing the role of the position direction. -/
noncomputable def zOp : H2 →L[ℂ] H2 := (Matrix.toEuclideanLin zMat).toContinuousLinearMap

/-- 动量方向的见证算符 $\\sigma_y$。
    The witness operator $\\sigma_y$ playing the role of the momentum direction. -/
noncomputable def yOp : H2 →L[ℂ] H2 := (Matrix.toEuclideanLin yMat).toContinuousLinearMap

theorem zOp_apply_zero (v : H2) : zOp v 0 = v 0 := by
  simp [zOp, zMat, Matrix.toEuclideanLin, Matrix.vecHead]

theorem zOp_apply_one (v : H2) : zOp v 1 = -v 1 := by
  simp [zOp, zMat, Matrix.toEuclideanLin, Matrix.vecHead, Matrix.vecTail]

theorem yOp_apply_zero (v : H2) : yOp v 0 = -Complex.I * v 1 := by
  simp [yOp, yMat, Matrix.toEuclideanLin, Matrix.vecHead, Matrix.vecTail]

theorem yOp_apply_one (v : H2) : yOp v 1 = Complex.I * v 0 := by
  simp [yOp, yMat, Matrix.toEuclideanLin, Matrix.vecHead, Matrix.vecTail]

/-- 归一化常数 $1/\\sqrt2=\\sqrt{1/2}$。
    The normalization constant $1/\\sqrt2=\\sqrt{1/2}$. -/
noncomputable def cR : ℝ := Real.sqrt (1 / 2)

theorem cR_sq : cR * cR = 1 / 2 := by
  rw [cR, ← sq]
  exact Real.sq_sqrt (by norm_num)

theorem cR_sq_C : ((cR : ℂ)) * ((cR : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, cR_sq]

/-- 见证态 $\\psi=(1,1)/\\sqrt2$，即 $\\sigma_x$ 的 $+1$ 本征态。
    The witness state $\\psi=(1,1)/\\sqrt2$, the $+1$ eigenvector of $\\sigma_x$. -/
noncomputable def psi : H2 := WithLp.toLp 2 (fun _ : Fin 2 => ((cR : ℝ) : ℂ))

theorem psi_ofLp : psi.ofLp = fun _ : Fin 2 => ((cR : ℝ) : ℂ) := by
  simp [psi]

theorem psi_zero : psi 0 = ((cR : ℝ) : ℂ) := congrFun psi_ofLp 0

theorem psi_one : psi 1 = ((cR : ℝ) : ℂ) := congrFun psi_ofLp 1

/-- 两维模型中的内积公式。
    The inner-product formula in the two-dimensional model. -/
theorem inner_two (u v : H2) :
    ⟪u, v⟫ = v 0 * (starRingEnd ℂ) (u 0) + v 1 * (starRingEnd ℂ) (u 1) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]

theorem inner_apply (u v : H2) (a b a' b' : ℂ) (hu0 : u 0 = a) (hu1 : u 1 = b)
    (hv0 : v 0 = a') (hv1 : v 1 = b') :
    ⟪u, v⟫ = a' * (starRingEnd ℂ) a + b' * (starRingEnd ℂ) b := by
  rw [inner_two, hu0, hu1, hv0, hv1]

theorem inner_psi_psi : ⟪psi, psi⟫ = 1 := by
  rw [inner_apply psi psi _ _ _ _ psi_zero psi_one psi_zero psi_one]
  simp only [Complex.conj_ofReal]
  rw [cR_sq_C]
  norm_num

theorem psi_norm : ‖psi‖ = 1 := by
  have h0 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) psi
  rw [inner_psi_psi] at h0
  have h2 : ((‖psi‖ ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast
    exact h0.symm
  have h3 : ‖psi‖ ^ 2 = 1 := by exact_mod_cast h2
  nlinarith [norm_nonneg psi]

/-- 范数平方等于内积的实部。
    The squared norm is the real part of the inner product. -/
theorem norm_sq_eq_re (u : H2) : ‖u‖ ^ 2 = (⟪u, u⟫).re := by
  have h : ⟪u, u⟫ = ((‖u‖ : ℂ)) ^ 2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  have h2 : ((‖u‖ ^ 2 : ℝ) : ℂ) = ((‖u‖ : ℂ)) ^ 2 := by
    push_cast
    ring
  rw [h, ← h2, Complex.ofReal_re]

theorem norm_sq_two (u : H2) :
    ‖u‖ ^ 2 = (u 0 * (starRingEnd ℂ) (u 0)).re + (u 1 * (starRingEnd ℂ) (u 1)).re := by
  rw [norm_sq_eq_re, inner_two]
  exact Complex.add_re _ _

/-! ### 1.1 自伴性 / self-adjointness -/

theorem zMat_isHermitian : zMat.IsHermitian := by
  show zMatᴴ = zMat
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zMat]

theorem yMat_isHermitian : yMat.IsHermitian := by
  show yMatᴴ = yMat
  ext i j
  fin_cases i <;> fin_cases j <;> simp [yMat]

theorem zOp_isSelfAdjoint : IsSelfAdjoint zOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  simpa [zOp] using Matrix.isSymmetric_toEuclideanLin_iff.mpr zMat_isHermitian

theorem yOp_isSelfAdjoint : IsSelfAdjoint yOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  simpa [yOp] using Matrix.isSymmetric_toEuclideanLin_iff.mpr yMat_isHermitian

/-! ### 1.2 一阶矩 / first moments -/

theorem mean_zOp : mean zOp psi = 0 := by
  have h0 : zOp psi 0 = ((cR : ℝ) : ℂ) := by rw [zOp_apply_zero, psi_zero]
  have h1 : zOp psi 1 = -((cR : ℝ) : ℂ) := by rw [zOp_apply_one, psi_one]
  have hz : ⟪zOp psi, psi⟫ = 0 := by
    rw [inner_apply (zOp psi) psi _ _ _ _ h0 h1 psi_zero psi_one]
    simp only [map_neg, Complex.conj_ofReal]
    ring
  rw [mean, hz]
  simp

theorem mean_yOp : mean yOp psi = 0 := by
  have h0 : yOp psi 0 = -Complex.I * ((cR : ℝ) : ℂ) := by rw [yOp_apply_zero, psi_one]
  have h1 : yOp psi 1 = Complex.I * ((cR : ℝ) : ℂ) := by rw [yOp_apply_one, psi_zero]
  have hz : ⟪yOp psi, psi⟫ = 0 := by
    rw [inner_apply (yOp psi) psi _ _ _ _ h0 h1 psi_zero psi_one]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [mean, hz]
  simp

/-! ### 1.3 方差与标准差 / variances and standard deviations -/

theorem re_real_mul_conj (r : ℝ) :
    (((r : ℂ)) * (starRingEnd ℂ) ((r : ℂ))).re = r * r := by
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem re_real_mul (r : ℝ) : (((r : ℂ)) * ((r : ℂ))).re = r * r := by
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

theorem norm_sq_zOp : ‖zOp psi‖ ^ 2 = 1 := by
  have h0 : zOp psi 0 = ((cR : ℝ) : ℂ) := by rw [zOp_apply_zero, psi_zero]
  have h1 : zOp psi 1 = -((cR : ℝ) : ℂ) := by rw [zOp_apply_one, psi_one]
  have e : (((cR : ℝ) : ℂ) * (starRingEnd ℂ) ((cR : ℝ) : ℂ)).re = cR * cR :=
    re_real_mul_conj cR
  have e2 : ((-((cR : ℝ) : ℂ)) * (starRingEnd ℂ) (-((cR : ℝ) : ℂ))).re = cR * cR := by
    rw [show (-((cR : ℝ) : ℂ)) * (starRingEnd ℂ) (-((cR : ℝ) : ℂ))
        = ((cR : ℝ) : ℂ) * (starRingEnd ℂ) ((cR : ℝ) : ℂ) from by
      simp only [map_neg]
      ring]
    exact e
  rw [norm_sq_two, h0, h1, e, e2]
  nlinarith [cR_sq]

theorem key_conj_Ic :
    (-Complex.I * ((cR : ℝ) : ℂ)) * (starRingEnd ℂ) (-Complex.I * ((cR : ℝ) : ℂ))
      = ((cR : ℝ) : ℂ) * ((cR : ℝ) : ℂ) := by
  rw [show (-Complex.I * ((cR : ℝ) : ℂ)) * (starRingEnd ℂ) (-Complex.I * ((cR : ℝ) : ℂ))
      = -((Complex.I * Complex.I) * (((cR : ℝ) : ℂ) * ((cR : ℝ) : ℂ))) from by
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring]
  rw [Complex.I_mul_I]
  ring

theorem key_conj_posIc :
    (Complex.I * ((cR : ℝ) : ℂ)) * (starRingEnd ℂ) (Complex.I * ((cR : ℝ) : ℂ))
      = ((cR : ℝ) : ℂ) * ((cR : ℝ) : ℂ) := by
  rw [show (Complex.I * ((cR : ℝ) : ℂ)) * (starRingEnd ℂ) (Complex.I * ((cR : ℝ) : ℂ))
      = -((Complex.I * Complex.I) * (((cR : ℝ) : ℂ) * ((cR : ℝ) : ℂ))) from by
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring]
  rw [Complex.I_mul_I]
  ring

theorem norm_sq_yOp : ‖yOp psi‖ ^ 2 = 1 := by
  have h0 : yOp psi 0 = -Complex.I * ((cR : ℝ) : ℂ) := by rw [yOp_apply_zero, psi_one]
  have h1 : yOp psi 1 = Complex.I * ((cR : ℝ) : ℂ) := by rw [yOp_apply_one, psi_zero]
  have e : ((-Complex.I * ((cR : ℝ) : ℂ)) *
      (starRingEnd ℂ) (-Complex.I * ((cR : ℝ) : ℂ))).re = cR * cR := by
    rw [key_conj_Ic, re_real_mul]
  have e2 : ((Complex.I * ((cR : ℝ) : ℂ)) *
      (starRingEnd ℂ) (Complex.I * ((cR : ℝ) : ℂ))).re = cR * cR := by
    rw [key_conj_posIc, re_real_mul]
  rw [norm_sq_two, h0, h1, e, e2]
  nlinarith [cR_sq]

theorem variance_zOp : variance zOp psi = 1 := by
  have hcent : centered zOp psi = zOp psi := by
    rw [centered, mean_zOp]
    simp
  rw [variance, hcent]
  exact norm_sq_zOp

theorem variance_yOp : variance yOp psi = 1 := by
  have hcent : centered yOp psi = yOp psi := by
    rw [centered, mean_yOp]
    simp
  rw [variance, hcent]
  exact norm_sq_yOp

theorem stdDev_zOp : stdDev zOp psi = 1 := by
  rw [stdDev, variance_zOp, Real.sqrt_one]

theorem stdDev_yOp : stdDev yOp psi = 1 := by
  rw [stdDev, variance_yOp, Real.sqrt_one]

/-! ### 1.4 交换子的期望 / the commutator expectation -/

theorem commutator_psi_zero :
    (commutator zOp yOp psi).ofLp 0 = -2 * Complex.I * ((cR : ℝ) : ℂ) := by
  simp only [commutator_apply, WithLp.ofLp_sub, Pi.sub_apply, zOp_apply_zero, zOp_apply_one,
    yOp_apply_zero, yOp_apply_one, psi_zero, psi_one]
  ring

theorem commutator_psi_one :
    (commutator zOp yOp psi).ofLp 1 = -2 * Complex.I * ((cR : ℝ) : ℂ) := by
  simp only [commutator_apply, WithLp.ofLp_sub, Pi.sub_apply, zOp_apply_zero, zOp_apply_one,
    yOp_apply_zero, yOp_apply_one, psi_zero, psi_one]
  ring

/-- CCR 在该模型上以 $\\hbar=2$ 成立：$\\langle[\\sigma_z,\\sigma_y]\\rangle=2i$。
    The CCR holds in this model with $\\hbar=2$: $\\langle[\\sigma_z,\\sigma_y]\\rangle=2i$. -/
theorem commutator_expectation_sharp :
    ⟪commutator zOp yOp psi, psi⟫ = ((2 : ℝ) : ℂ) * Complex.I := by
  have hz0 : (commutator zOp yOp psi) 0 = -2 * Complex.I * ((cR : ℝ) : ℂ) :=
    commutator_psi_zero
  have hz1 : (commutator zOp yOp psi) 1 = -2 * Complex.I * ((cR : ℝ) : ℂ) :=
    commutator_psi_one
  rw [inner_apply (commutator zOp yOp psi) psi _ _ _ _ hz0 hz1 psi_zero psi_one]
  have hconj : (starRingEnd ℂ) (-2 * Complex.I * ((cR : ℝ) : ℂ))
      = 2 * Complex.I * ((cR : ℝ) : ℂ) := by
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofNat, Complex.conj_ofReal]
    ring
  rw [hconj]
  have hmain : ((cR : ℝ) : ℂ) * (2 * Complex.I * ((cR : ℝ) : ℂ)) +
      ((cR : ℝ) : ℂ) * (2 * Complex.I * ((cR : ℝ) : ℂ)) = ((2 : ℝ) : ℂ) * Complex.I := by
    rw [show ((cR : ℝ) : ℂ) * (2 * Complex.I * ((cR : ℝ) : ℂ)) +
        ((cR : ℝ) : ℂ) * (2 * Complex.I * ((cR : ℝ) : ℂ))
        = (4 * Complex.I) * (((cR : ℝ) : ℂ) * ((cR : ℝ) : ℂ)) from by ring]
    rw [cR_sq_C]
    push_cast
    ring
  exact hmain

/-! ## 2. 主定理一：Heisenberg 不确定性原理 / main theorem I -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Heisenberg 不确定性原理**（主定理）：若 $A,B$ 自伴、$\\|\\psi\\|=1$，且态上 CCR
    $\\langle[A,B]\\rangle=i\\hbar$ 成立（$\\hbar>0$），则

    1. $\\sigma_A\\sigma_B\\ge\\hbar/2$；
    2. $\\sigma_A^2$ 与 $\\sigma_B^2$ 不可能同时为零（共轭变量不能同时任意精确）；
    3. $A,B$ 没有共同本征矢量（不能共享完备的确定本征态）。

    **The Heisenberg uncertainty principle** (main theorem): for self-adjoint $A,B$, a unit
    vector $\\psi$, and the state-level CCR $\\langle[A,B]\\rangle=i\\hbar$ with $\\hbar>0$, one has
    (1) $\\sigma_A\\sigma_B\\ge\\hbar/2$; (2) $\\sigma_A^2$ and $\\sigma_B^2$ cannot both vanish;
    (3) $A$ and $B$ have no common eigenvector. -/
theorem heisenberg_uncertainty_principle {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) {ψ : H} (hψ : ‖ψ‖ = 1) {hbar : ℝ} (hpos : 0 < hbar)
    (hCCR : ⟪commutator A B ψ, ψ⟫ = ((hbar : ℝ) : ℂ) * Complex.I) :
    hbar / 2 ≤ stdDev A ψ * stdDev B ψ ∧
      ¬ (variance A ψ = 0 ∧ variance B ψ = 0) ∧
      ¬ ∃ lam mu : ℝ, A ψ = ((lam : ℝ) : ℂ) • ψ ∧ B ψ = ((mu : ℝ) : ℂ) • ψ :=
  ⟨heisenberg_of_ccr hA hB hψ hpos.le hCCR,
    no_simultaneous_sharpness hA hB hψ hpos hCCR,
    ccr_excludes_common_eigenvector hA hB hψ hpos hCCR⟩

/-- 主定理一的平方形式：$\\sigma_A^2\\sigma_B^2\\ge(\\hbar/2)^2$。
    The squared form of main theorem I: $\\sigma_A^2\\sigma_B^2\\ge(\\hbar/2)^2$. -/
theorem heisenberg_uncertainty_principle_sq {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) {ψ : H} (hψ : ‖ψ‖ = 1) {hbar : ℝ} (hpos : 0 < hbar)
    (hCCR : ⟪commutator A B ψ, ψ⟫ = ((hbar : ℝ) : ℂ) * Complex.I) :
    (hbar / 2) ^ 2 ≤ variance A ψ * variance B ψ :=
  variance_product_ge hA hB hψ hpos.le hCCR

/-! ## 3. 主定理二：正则对易关系的结构 / main theorem II -/

/-- **正则对易关系的结构**（主定理）：位置表象中 $[\\hat x,\\hat p]f(x)=i\\hbar\\,f(x)$（逐点），
    而不同笛卡尔方向的位置与动量对易，故其交换子期望为零、不可能承载 $i\\hbar$ 的 CCR。
    **The structure of the canonical commutation relation** (main theorem): in the position
    representation $[\\hat x,\\hat p]f(x)=i\\hbar\\,f(x)$ pointwise, while positions and momenta in
    different Cartesian directions commute, so their commutator expectation vanishes and cannot
    carry an $i\\hbar$ CCR. -/
theorem canonical_commutation_structure (hb : ℝ) (f : ℝ → ℂ) (x : ℝ)
    (hf : DifferentiableAt ℝ f x) {n : ℕ} (D : Directions n H) {i j : Fin n} (hij : i ≠ j)
    (ψ : H) (hpos : 0 < hb) :
    (posOp (momOp hb f) x - momOp hb (posOp f) x = Complex.I * ((hb : ℝ) : ℂ) * f x) ∧
      (⟪commutator (D.pos i) (D.mom j) ψ, ψ⟫ = 0) ∧
      (⟪commutator (D.pos i) (D.mom j) ψ, ψ⟫ ≠ ((hb : ℝ) : ℂ) * Complex.I) :=
  ⟨position_representation_ccr hb f x hf, D.cross_expectation_zero hij ψ,
    D.no_ccr_across_directions hij ψ hpos⟩

/-- 不同方向上 Robertson 界退化为 $0\\le 2\\sigma_{x_i}\\sigma_{p_j}$，不含 $\\hbar$。
    For different directions the Robertson bound degenerates to
    $0\\le 2\\sigma_{x_i}\\sigma_{p_j}$, carrying no $\\hbar$ information. -/
theorem canonical_commutation_structure_degenerate {n : ℕ} (D : Directions n H) {i j : Fin n}
    (hij : i ≠ j) (ψ : H) :
    ‖⟪commutator (D.pos i) (D.mom j) ψ, ψ⟫‖ ≤ 2 * stdDev (D.pos i) ψ * stdDev (D.mom j) ψ :=
  D.cross_robertson_degenerate hij ψ

/-! ## 4. 主定理三：下界可达 / main theorem III: the bound is attained -/

/-- **下界可达**（主定理）：在两能级模型上取 $\\hbar=2$，$\\sigma_z=\\sigma_y=1$，
    故 $\\sigma_z\\sigma_y=1=\\hbar/2$，Heisenberg 下界被精确取到——主定理不是空洞的，
    也不能被任何更大的常数加强。
    **The bound is attained** (main theorem): on the two-level model with $\\hbar=2$ one has
    $\\sigma_z=\\sigma_y=1$, hence $\\sigma_z\\sigma_y=1=\\hbar/2$: the Heisenberg bound is attained
    exactly, so the main theorem is not vacuous and cannot be strengthened. -/
theorem uncertainty_bound_is_sharp :
    (stdDev zOp psi * stdDev yOp psi = (2 : ℝ) / 2) ∧
      (⟪commutator zOp yOp psi, psi⟫ = ((2 : ℝ) : ℂ) * Complex.I) ∧
      ((2 : ℝ) / 2 ≤ stdDev zOp psi * stdDev yOp psi) := by
  refine ⟨?_, commutator_expectation_sharp, ?_⟩
  · rw [stdDev_zOp, stdDev_yOp]
    norm_num
  · rw [stdDev_zOp, stdDev_yOp]
    norm_num

/-- 主定理一在两能级模型上的实例化：$\\hbar=2>0$ 时下界给出 $1\\le\\sigma_z\\sigma_y$。
    Main theorem I instantiated on the two-level model: for $\\hbar=2>0$ the bound gives
    $1\\le\\sigma_z\\sigma_y$. -/
theorem heisenberg_two_level :
    (2 : ℝ) / 2 ≤ stdDev zOp psi * stdDev yOp psi :=
  heisenberg_of_ccr zOp_isSelfAdjoint yOp_isSelfAdjoint psi_norm (by norm_num)
    commutator_expectation_sharp

/-- **非平凡性检验**：CCR 假设本身可满足（$\\hbar=2>0$ 且 $\\langle[\\sigma_z,\\sigma_y]\\rangle=2i$）。
    **Nontriviality check**: the CCR hypothesis itself is satisfiable
    ($\\hbar=2>0$ and $\\langle[\\sigma_z,\\sigma_y]\\rangle=2i$). -/
theorem ccr_hypothesis_satisfiable :
    (0 : ℝ) < 2 ∧ ⟪commutator zOp yOp psi, psi⟫ = ((2 : ℝ) : ℂ) * Complex.I :=
  ⟨by norm_num, commutator_expectation_sharp⟩

/-- 所有算符取零所得的 `Directions` 实例（$n=2$）。
    The `Directions` instance at $n=2$ obtained by taking all operators to be zero. -/
def zeroDirections : Directions 2 (H := H) where
  pos := 0
  mom := 0
  pos_self := fun _ => by simp
  mom_self := fun _ => by simp
  pos_comm := fun _ _ _ => by simp [commutator]
  mom_comm := fun _ _ _ => by simp [commutator]
  cross_comm := fun _ _ _ => by simp [commutator]

/-- **非平凡性检验**：`Directions` 结构非空，故第 3 节的结构性陈述不是空假设。
    **Nontriviality check**: the `Directions` structure is inhabited, so the structural
    statements of §3 are not vacuous. -/
theorem directions_nonempty : Nonempty (Directions 2 (H := H)) :=
  ⟨zeroDirections⟩

end CCR
