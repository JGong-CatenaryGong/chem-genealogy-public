/-
  ChemRelation — bridge definitions for the relation between
  TH-000054 LCAO Molecular-Orbital Theory and Bond Order (LCAO分子轨道理论与键级)
  and TH-000073 Kohn–Sham Density-Functional Theory (Kohn–Sham密度泛函理论).

  【中文】本文件定义两侧接口之间的共享有限配点（collocation）模型与符号映射。
  右端的连续轨道空间 `KSDFT.Orbital = Space → ℂ` 被限制到由有限基
  `φ : Fin n → Orbital` 张成的子空间；左端的 `LCAO.expand` 给出同一个
  单占据轨道的系数展开。配点矩阵 `S μ ν = φ_ν(x_μ)`、配点哈密顿矩阵
  `H μ ν = ĥ φ_ν(x_μ)` 与左端 `LCAO.residual` 的 `H`、`S` 逐项对齐。
  所有非平凡的桥前提都在这里作为显式定义/命题给出，而不是公理。

  【English】This file defines the shared finite-collocation model and the
  symbol mapping between the two interfaces.  The right endpoint's continuous
  orbital space `KSDFT.Orbital = Space → ℂ` is restricted to the span of a
  finite basis `φ : Fin n → Orbital`; the left endpoint's `LCAO.expand` gives
  the coefficient expansion of the same single occupied orbital.  The
  collocation matrices `S μ ν = φ_ν(x_μ)` and `H μ ν = ĥ φ_ν(x_μ)` are
  aligned term-by-term with the `H` and `S` of the left `LCAO.residual`.
  Every nontrivial bridge premise is an explicit definition/proposition here,
  never an axiom.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open scoped BigOperators

/-- 【中文】有限配点数据：`n` 个基函数/配点，一个由系数 `c` 表示的单占据
Kohn–Sham 轨道，以及右端哈密顿量所需的拉普拉斯作用、外势、库仑势、交换
相关势和密度。`sample : Fin n → Space` 是配点（求值点）。这个结构本身不含
桥前提；`BridgeLinear` 是显式假设。

[English] Finite collocation data: `n` basis functions/nodes, one occupied
Kohn–Sham orbital represented by coefficients `c`, and the supplied Laplacian
action, external, Coulomb, exchange–correlation potentials and density needed
by the right Hamiltonian.  `sample : Fin n → Space` are the collocation
nodes.  The structure itself carries no bridge premise; `BridgeLinear` is an
explicit hypothesis. -/
structure FiniteBasisData where
  /-- Number of basis functions and collocation nodes. -/
  n : ℕ
  /-- Supplied action of the Laplacian on orbitals (right model parameter). -/
  lap : KSDFT.Orbital → KSDFT.Orbital
  /-- External potential. -/
  ext : KSDFT.Density
  /-- Coulomb potential functional. -/
  vj : KSDFT.Density → KSDFT.Density
  /-- Exchange–correlation potential functional. -/
  vxc : KSDFT.Density → KSDFT.Density
  /-- The common density used in the right eigen-equations. -/
  rho : KSDFT.Density
  /-- Finite basis of orbitals. -/
  phi : Fin n → KSDFT.Orbital
  /-- Coefficients of the single occupied orbital. -/
  c : Fin n → ℂ
  /-- The right orbital energy, identified with the left eigenvalue parameter. -/
  eps : ℝ
  /-- Collocation nodes. -/
  sample : Fin n → KSDFT.Space

namespace FiniteBasisData

/-- 【中文】由有限基展开表示的单占据轨道
`ψ(x) = ∑_ν c_ν φ_ν(x)`，即左端 `LCAO.expand φ c`。

[English] The single occupied orbital represented by the finite-basis
expansion `ψ(x) = ∑_ν c_ν φ_ν(x)`, i.e. the left `LCAO.expand φ c`. -/
def orbital (M : FiniteBasisData) : KSDFT.Orbital :=
  LCAO.expand M.phi M.c

/-- 【中文】配点哈密顿矩阵：`H μ ν = ĥ φ_ν(x_μ)`，其中 `ĥ` 是右端
`KSDFT.hamiltonian` 作用在基函数 `φ_ν` 上、在配点 `x_μ` 处的值。

[English] Collocation Hamiltonian matrix: `H μ ν = ĥ φ_ν(x_μ)`, where `ĥ`
is the right `KSDFT.hamiltonian` applied to the basis function `φ_ν` and
evaluated at the node `x_μ`. -/
noncomputable def H (M : FiniteBasisData) (μ ν : Fin M.n) : ℂ :=
  KSDFT.hamiltonian M.lap M.ext M.vj M.vxc M.rho (M.phi ν) (M.sample μ)

/-- 【中文】配点（节点）矩阵：`S μ ν = φ_ν(x_μ)`。在配点基为
Kronecker 基（`φ_ν(x_μ) = δ_{μν}`）时它就是单位重叠矩阵；一般情形下它是
本关系的节点解码矩阵，不声称等于连续 L2 重叠积分。

[English] Collocation (node) matrix: `S μ ν = φ_ν(x_μ)`.  For a cardinal
basis at the nodes (`φ_ν(x_μ) = δ_{μν}`) it is the identity overlap matrix;
in general it is this relation's node decoding matrix and is not claimed to
equal the continuous L2 overlap integral. -/
def S (M : FiniteBasisData) (μ ν : Fin M.n) : ℂ :=
  M.phi ν (M.sample μ)

/-- 【中文】配点 Kohn–Sham 本征方程：在全部配点上
`ĥ ψ(x_μ) = ε ψ(x_μ)`。

[English] Sampled Kohn–Sham eigen-equation: `ĥ ψ(x_μ) = ε ψ(x_μ)` at every
collocation node. -/
def SampledEigen (M : FiniteBasisData) : Prop :=
  ∀ μ : Fin M.n,
    KSDFT.hamiltonian M.lap M.ext M.vj M.vxc M.rho (orbital M) (M.sample μ) =
      (M.eps : ℂ) * orbital M (M.sample μ)

/-- 【中文】**桥前提 B1（有限基线性）**：右端给定的拉普拉斯作用在
`ψ = ∑_ν c_ν φ_ν` 的有限线性组合上，逐点等于基函数作用的同一线性组合：
`lap ψ(x) = ∑_ν c_ν lap φ_ν(x)`。这是把连续本征方程解码到有限广义本征问题
的关键假设；右端接口只提供 `lap : Orbital → Orbital`，不证明这个线性性。

[English] **Bridge premise B1 (finite-basis linearity)**: the supplied
Laplacian acts on the finite combination `ψ = ∑_ν c_ν φ_ν` pointwise as the
same linear combination of its action on the basis functions,
`lap ψ(x) = ∑_ν c_ν lap φ_ν(x)`.  This is the key hypothesis decoding the
continuous eigen-equation into a finite generalized eigenproblem; the right
interface only supplies `lap : Orbital → Orbital` and does not prove this
linearity. -/
def BridgeLinear (M : FiniteBasisData) : Prop :=
  ∀ p : KSDFT.Space,
    M.lap (orbital M) p = ∑ ν, M.c ν * M.lap (M.phi ν) p

/-- 【中文】单轨道密度闭合：右端密度等于该单一占据轨道的模平方和。
这是右端 `KSDFT.selfConsistent` 的第一个合取项在 `Fin 1` 占据指标下的
特例。

[English] One-orbital density closure: the right density equals the squared
modulus sum of the single occupied orbital.  This is the first conjunct of
the right `KSDFT.selfConsistent` specialised to one occupied index `Fin 1`. -/
def DensityClosure (M : FiniteBasisData) : Prop :=
  M.rho = KSDFT.density (fun _ : Fin 1 => orbital M)

/-- 【中文】右端 Kohn–Sham 自洽性在单占据指标 `Fin 1` 下的特例：
`ρ = |ψ|²` 且每个配点/每个空间点满足本征方程。直接使用右端已接受的
`KSDFT.selfConsistent`。

[English] The right Kohn–Sham self-consistency specialised to one occupied
index `Fin 1`: `ρ = |ψ|²` and the eigen-equation at every point.  This uses
the accepted right `KSDFT.selfConsistent` directly. -/
def KSSelfConsistent (M : FiniteBasisData) : Prop :=
  KSDFT.selfConsistent M.lap M.ext M.vj M.vxc M.rho
    (fun _ : Fin 1 => orbital M) (fun _ : Fin 1 => M.eps)

/-- 【中文】常数势平移：`v_xc ↦ v_xc + s`、`ε ↦ ε + s`，其余数据不变。
这是右端 `KSDFT.potential_shift_iff` 所处理的平移，也是左端
`Secular` 在 `H ↦ H + s S`、`E ↦ E + s` 下的对应变换。

[English] Constant potential shift: `v_xc ↦ v_xc + s`, `ε ↦ ε + s`, with all
other data unchanged.  This is the shift handled by the right
`KSDFT.potential_shift_iff`, and the corresponding left transformation
`H ↦ H + s S`, `E ↦ E + s` of `Secular`. -/
def shift (M : FiniteBasisData) (s : ℝ) : FiniteBasisData :=
  { M with
    vxc := fun rho p => M.vxc rho p + s
    eps := M.eps + s }

end FiniteBasisData

end ChemRelation
