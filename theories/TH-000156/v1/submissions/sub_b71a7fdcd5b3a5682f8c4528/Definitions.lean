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
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units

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
