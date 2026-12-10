/-
TH-000089 (WESEL) — Wigner–Eckart 定理与电偶极选择定则 / Wigner–Eckart Theorem and
Electric-Dipole Selection Rules.

本模块给出共享定义 / Shared definitions of the artifact:

* `WESEL.wignerEckartConvention` — 符号/单位/参考约定（内核 `QuantityConvention`）。
  Symbol / unit / reference convention, recorded with the kernel `QuantityConvention`.
* `WESEL.AngularState` — 角动量本征态 `|J M⟩`，`J`、`M` 均以 `ℏ` 为单位的整数量子数，
  并携带 `0 ≤ J` 与 `-J ≤ M ≤ J` 的多重态约束。
  An angular-momentum eigenstate `|J M⟩`: integer quantum numbers `J`, `M` in units of
  `ℏ`, carrying the multiplet constraints `0 ≤ J` and `-J ≤ M ≤ J`.
* `WESEL.DipoleComponent` — 电偶极算符的三个球分量（偏振通道）`σ⁺`、`π`、`σ⁻`，
  球分量指标分别为 `q = +1, 0, -1`。
  The three spherical components (polarization channels) of the electric-dipole operator,
  with spherical-component index `q = +1, 0, -1`.
* `WESEL.SphericalTensorModel` — Wigner–Eckart 模型：球张量算符的矩阵元、Clebsch–Gordan
  系数、约化矩阵元，以及二者之间的因子化关系与 CG 支撑条件。
  The Wigner–Eckart model: matrix elements of a spherical-tensor operator, the
  Clebsch–Gordan coefficients, the reduced matrix element, plus the factorization
  relation and the CG support conditions.
* `WESEL.TriangleAllowed` / `WESEL.MAllowed` / `WESEL.SelectionForbidden` — 三角形条件
  $|J-J'|\le k\le J+J'$、磁量子数条件 $M'=M+q$ 及其合取否定（禁戒谓词）。
  The triangle condition $|J-J'|\le k\le J+J'$, the magnetic condition $M'=M+q$, and
  their joint negation (the forbidden predicate).
* `WESEL.LadderAlgebra` — 阶梯代数模型：`J_z` 与球分量 `T_q` 满足对易关系
  $[J_z,T_q]=q\,T_q$，用于从第一性原理推出 $\Delta M$ 定则。
  Ladder-algebra model: `J_z` and the spherical components `T_q` obeying
  $[J_z,T_q]=q\,T_q$, used to derive the $\Delta M$ rule from first principles.
* `WESEL.InversionOdd` — 反演算符 `P`（对合线性等距）与在反演下为奇的算符 `T`，
  在内积空间上为宇称选择定则提供模型。
  The inversion operator `P` (an involutive linear isometry) together with an operator
  `T` that is odd under inversion; this models the parity selection rule on an inner
  product space.
-/
import ChemLean.Kernel.Units
import ChemLean.Kernel.Symmetry
import Mathlib.Data.Int.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

open scoped InnerProductSpace ComplexInnerProductSpace

namespace WESEL

/-! ### 单位与符号约定 / Units and sign conventions -/

/-- 本工件的符号/单位/参考约定：矩阵元与约化矩阵元以算符自身单位计，CG 系数无量纲；
    相位约定已被吸收进约化矩阵元（卡片原文），因此矩阵元按实数记录。
    Symbol / unit / reference convention of this artifact: matrix elements and reduced
    matrix elements are measured in the operator's own unit, Clebsch–Gordan
    coefficients are dimensionless, and the Wigner–Eckart phase convention is absorbed
    into the reduced element (as the card states), so matrix elements are recorded as
    real numbers. -/
def wignerEckartConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "⟨J'M'|T_q^{(k)}|JM⟩, ⟨J'‖T^{(k)}‖J⟩, ⟨JM;kq|J'M'⟩"
    unit := "operator unit for matrix elements; dimensionless for CG coefficients"
    reference := "reduced element absorbs the Wigner–Eckart phase convention; J, M in units of ℏ" }

/-! ### 角动量本征态 / Angular-momentum eigenstates -/

/-- 角动量本征态 `|J M⟩`。`J`、`M` 是 **`ℏ` 为单位的整数量子数**（`J` 为整数或半整数时
    须加倍后用整数记账；本工件只覆盖整数量子数，见 `report.json` 的 `premise_gaps`）。
    约束：`0 ≤ J`（角动量非负）与 `-J ≤ M ≤ J`（磁量子数落在多重态内）。
    An angular-momentum eigenstate `|J M⟩`. `J` and `M` are **integer quantum numbers in
    units of `ℏ`** (half-integer multiplets would have to be doubled; this artifact
    covers integer quantum numbers only — see `premise_gaps` in `report.json`).
    Constraints: `0 ≤ J` and `-J ≤ M ≤ J`. -/
structure AngularState where
  /-- 角动量量子数 $J$（`ℏ` 为单位）。Angular-momentum quantum number $J$ in units of `ℏ`. -/
  J : ℤ
  /-- 磁量子数 $M$（`ℏ` 为单位）。Magnetic quantum number $M$ in units of `ℏ`. -/
  M : ℤ
  /-- $J \ge 0$。 -/
  J_nonneg : 0 ≤ J
  /-- $-J \le M$。 -/
  M_lower : -J ≤ M
  /-- $M \le J$。 -/
  M_upper : M ≤ J

namespace AngularState

/-- 磁量子数确实落在多重态内：$|M|\le J$。`-J ≤ M ≤ J` 的合取改写。
    The magnetic quantum number really lies inside the multiplet, $|M|\le J$: the
    pair of bounds `-J ≤ M ≤ J` restated as a conjunction. -/
theorem abs_M_le (ψ : AngularState) : -ψ.J ≤ ψ.M ∧ ψ.M ≤ ψ.J :=
  ⟨ψ.M_lower, ψ.M_upper⟩

end AngularState

/-! ### 电偶极的三个球分量（偏振通道） / The three spherical components (polarization) -/

/-- 电偶极算符 $d_q$ 的三个球分量：右旋 `σ⁺`（$q=+1$）、线偏振 `π`（$q=0$）、
    左旋 `σ⁻`（$q=-1$）。"给定偏振"就对应固定其中一个分量。
    The three spherical components of the electric-dipole operator: `σ⁺` with $q=+1$,
    linear `π` with $q=0$, and `σ⁻` with $q=-1$. "For a given polarization" means
    fixing one of these components. -/
inductive DipoleComponent where
  /-- $q=+1$ 的圆偏振分量。The circular component with $q=+1$. -/
  | sigmaPlus
  | pi
  | sigmaMinus
  deriving DecidableEq, Repr

namespace DipoleComponent

/-- 球分量指标 $q$（以 `ℏ` 为单位的磁量子数转移）。The spherical-component index $q$
    (the magnetic-quantum-number transfer, in units of `ℏ`). -/
def q : DipoleComponent → ℤ
  | sigmaPlus => 1
  | pi => 0
  | sigmaMinus => -1

/-- 电偶极分量的指标只取 `+1`、`0`、`-1`。The dipole index takes only `+1`, `0`, `-1`. -/
theorem q_cases (d : DipoleComponent) : d.q = 1 ∨ d.q = 0 ∨ d.q = -1 := by
  cases d <;> simp [q]

/-- 电偶极分量的指标满足 $|q|\le 1$。The dipole index satisfies $|q|\le 1$. -/
theorem q_bounds (d : DipoleComponent) : -(1 : ℤ) ≤ d.q ∧ d.q ≤ 1 := by
  cases d <;> simp [q]

end DipoleComponent

/-! ### Wigner–Eckart 模型 / The Wigner–Eckart model -/

/-- Wigner–Eckart 模型。字段含义：

* `reduced J' J k` — 约化矩阵元 $\langle J'\|T^{(k)}\|J\rangle$；
* `cg ψ k q ψ'` — Clebsch–Gordan 系数 $\langle JM;kq|J'M'\rangle$；
* `matrixElement ψ' k q ψ` — 矩阵元 $\langle J'M'|T_q^{(k)}|JM\rangle$；
* `factor` — 卡片第一款：把相位约定并入约化元后，矩阵元因子化为
  $\langle J'M'|T_q^{(k)}|JM\rangle=\langle J'\|T^{(k)}\|J\rangle\langle JM;kq|J'M'\rangle$。
  这一条是**模型的输入前提**（Wigner–Eckart 定理本身），本工件不由 SU(2) 表示论推出它；
* `cg_support_M` / `cg_support_J` — CG 系数的支撑条件：非零 CG 系数只在 $M'=M+q$ 与
  $|J-J'|\le k\le J+J'$ 时出现（几何输入，同样记为显式前提）。

Fields of the Wigner–Eckart model: `reduced` is the reduced matrix element, `cg` the
Clebsch–Gordan coefficient, `matrixElement` the matrix element, `factor` is the card's
first clause (the factorization, taken as an **input premise**, not derived here from
SU(2) representation theory), and `cg_support_M` / `cg_support_J` are the support
conditions of the CG coefficients (also explicit premises). -/
structure SphericalTensorModel where
  /-- 约化矩阵元 $\langle J'\|T^{(k)}\|J\rangle$。The reduced matrix element. -/
  reduced : ℤ → ℤ → ℕ → ℝ
  /-- Clebsch–Gordan 系数 $\langle JM;kq|J'M'\rangle$。The Clebsch–Gordan coefficient. -/
  cg : AngularState → ℕ → ℤ → AngularState → ℝ
  /-- 矩阵元 $\langle J'M'|T_q^{(k)}|JM\rangle$。The matrix element. -/
  matrixElement : AngularState → ℕ → ℤ → AngularState → ℝ
  /-- 卡片第一款：Wigner–Eckart 因子化（相位约定并入约化元）。The card's first clause:
      Wigner–Eckart factorization with the phase convention absorbed into `reduced`. -/
  factor : ∀ (ψ' : AngularState) (k : ℕ) (q : ℤ) (ψ : AngularState),
      matrixElement ψ' k q ψ = reduced ψ'.J ψ.J k * cg ψ k q ψ'
  /-- CG 支撑（磁量子数）：$\langle JM;kq|J'M'\rangle\ne 0 \Rightarrow M'=M+q$。
      CG support in the magnetic quantum number. -/
  cg_support_M : ∀ (ψ : AngularState) (k : ℕ) (q : ℤ) (ψ' : AngularState),
      cg ψ k q ψ' ≠ 0 → ψ'.M = ψ.M + q
  /-- CG 支撑（三角形条件）：$\langle JM;kq|J'M'\rangle\ne 0 \Rightarrow
      |J-J'|\le k\le J+J'$，其中 $|J-J'|\le k$ 写成 `-k ≤ J' - J ≤ k`。
      CG support in the triangle condition, with $|J-J'|\le k$ written as two bounds. -/
  cg_support_J : ∀ (ψ : AngularState) (k : ℕ) (q : ℤ) (ψ' : AngularState),
      cg ψ k q ψ' ≠ 0 →
        -((k : ℤ)) ≤ ψ'.J - ψ.J ∧ ψ'.J - ψ.J ≤ (k : ℤ) ∧ (k : ℤ) ≤ ψ'.J + ψ.J

/-- 三角形条件 $|J-J'|\le k\le J+J'$：`-k ≤ J' - J`、`J' - J ≤ k` 与 `k ≤ J' + J`。
    The triangle condition $|J-J'|\le k\le J+J'$, spelled out as three inequalities. -/
abbrev TriangleAllowed (k : ℕ) (ψ ψ' : AngularState) : Prop :=
  -((k : ℤ)) ≤ ψ'.J - ψ.J ∧ ψ'.J - ψ.J ≤ (k : ℤ) ∧ (k : ℤ) ≤ ψ'.J + ψ.J

/-- 磁量子数条件 $M'=M+q$。The magnetic-quantum-number condition $M'=M+q$. -/
abbrev MAllowed (q : ℤ) (ψ ψ' : AngularState) : Prop :=
  ψ'.M = ψ.M + q

/-- 禁戒谓词：三角形条件与磁量子数条件至少有一条不成立。
    The forbidden predicate: at least one of the triangle and magnetic conditions fails. -/
abbrev SelectionForbidden (k : ℕ) (q : ℤ) (ψ ψ' : AngularState) : Prop :=
  ¬ (TriangleAllowed k ψ ψ' ∧ MAllowed q ψ ψ')

/-! ### 阶梯代数：从对易关系推出 $\Delta M$ 定则 / Ladder algebra: $\Delta M$ from a commutator -/

/-- 阶梯代数模型：状态空间 `V` 上的 `J_z` 与球分量族 `T q`，满足球张量算符的定义性对易关系
    $[J_z,T_q]=q\,T_q$，即 `Jz (T q v) = T q (Jz v) + q • T q v`。
    The ladder-algebra model: `J_z` and the spherical components `T q` on the state space
    `V`, obeying the defining commutator $[J_z,T_q]=q\,T_q$ of a spherical tensor
    operator, written as `Jz (T q v) = T q (Jz v) + q • T q v`. -/
structure LadderAlgebra (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- 角动量 $z$ 分量算符。The angular-momentum $z$-component operator. -/
  Jz : V →ₗ[ℝ] V
  /-- 指标为 `q` 的球分量算符。The spherical component with index `q`. -/
  T : ℤ → V →ₗ[ℝ] V
  /-- 对易关系 $[J_z,T_q]=q\,T_q$。The commutator $[J_z,T_q]=q\,T_q$. -/
  comm : ∀ (q : ℤ) (v : V), Jz (T q v) = T q (Jz v) + (q : ℝ) • T q v

/-! ### 反演对称与宇称 / Inversion symmetry and parity -/

/-- 反演算符 `P`（对合的线性等距：`P² = 1` 且保内积）与在反演下为奇的算符 `T`：
    `T (P v) = -P (T v)`，即 $PTP^{-1}=-T$。电偶极算符在反演下正是奇算符。
    The inversion operator `P` (an involutive linear isometry) together with an operator
    `T` that is odd under inversion, `T (P v) = -P (T v)` i.e. $PTP^{-1}=-T$. The
    electric-dipole operator is exactly odd under inversion. -/
structure InversionOdd (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  /-- 反演算符，作为线性等距等价。The inversion operator, as a linear isometric equivalence. -/
  P : V ≃ₗᵢ[ℂ] V
  /-- 反演是对合：`P (P v) = v`。Inversion is an involution. -/
  P_invol : ∀ v, P (P v) = v
  /-- 奇算符（例如电偶极算符的分量）。An odd operator (e.g. a component of the dipole operator). -/
  T : V →ₗ[ℂ] V
  /-- 奇性：`T (P v) = -P (T v)`。Oddness: `T (P v) = -P (T v)`. -/
  odd : ∀ v, T (P v) = - P (T v)

/-- 宇称本征态：`P ψ = p • ψ`。A parity eigenstate: `P ψ = p • ψ`. -/
def IsParityEigen {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (E : InversionOdd V) (p : ℂ) (ψ : V) : Prop :=
  E.P ψ = p • ψ

/-- 宇称本征值只能是 `p = +1` 或 `p = -1`。A parity eigenvalue can only be `p = ±1`. -/
def IsUnitParity (p : ℂ) : Prop := p = 1 ∨ p = -1

/-- 态与算符之间的矩阵元（内积形式）$\langle\psi'|T|\psi\rangle$。
    The matrix element between states in inner-product form. -/
noncomputable def parityMatrixElement {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (E : InversionOdd V) (ψ ψ' : V) : ℂ :=
  ⟪ψ', E.T ψ⟫_ℂ

end WESEL

