/-
  ChemLean.EHREN — Ehrenfest Theorem for Observable Expectation Values
  Definitions module.

  【中文】本模块引入理论卡 TH-000194 所需的对象：
  * `opCommutator`：算符对易子 $[S,T]=S\circ T-T\circ S$；
  * `SymmetricOn`：线性算符在公共定义域上的对称性（自伴性的充分代数部分）；
  * `expectation`：态 $\psi$ 上可观测量的期望值 $\langle A\rangle=\langle\psi,A\psi\rangle$；
  * `partialExpectation`：显含时可观测量的偏导期望值
    $\langle\partial_tA\rangle=\langle\psi,\partial_tA\,\psi\rangle$；
  * `CanonicalParticle`：位置、动量、势能及其时间导数在公共不变稠密定义域上的
    正则对易关系接口；
  * `CanonicalParticle.hamiltonian`：$H(t)=p^2/(2m)+V(t)$；
  * `reducedPlanckConstant`：由 kernel 的 `PhysicalConstants.h` 构造的
    $\hbar=h/(2\pi)$。

  [English] This module introduces the objects required by theory card TH-000194:
  * `opCommutator`: the operator commutator $[S,T]=S\circ T-T\circ S$;
  * `SymmetricOn`: symmetry of a linear operator on a common domain (the algebraic
    part of self-adjointness sufficient for the identity);
  * `expectation`: the expectation value $\langle A\rangle=\langle\psi,A\psi\rangle$;
  * `partialExpectation`: the partial-derivative expectation
    $\langle\partial_tA\rangle=\langle\psi,\partial_tA\,\psi\rangle$;
  * `CanonicalParticle`: the position, momentum, potential, and potential-gradient
    interface on a common invariant dense domain with canonical commutation
    relations;
  * `CanonicalParticle.hamiltonian`: $H(t)=p^2/(2m)+V(t)$;
  * `reducedPlanckConstant`: $\hbar=h/(2\pi)$ built from the kernel
    `PhysicalConstants.h`.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace ChemLean.EHREN

open scoped ComplexInnerProductSpace

noncomputable section

/-- 【中文】算符对易子 $[S,T]=S\circ T-T\circ S$。
[English] The operator commutator $[S,T]=S\circ T-T\circ S$. -/
def opCommutator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S T : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  S.comp T - T.comp S

/-- 【中文】线性算符 $T$ 在公共定义域 $D$ 上对称：
$\langle x,Ty\rangle=\langle Tx,y\rangle$ 对所有 $x,y\in D$。
[English] A linear operator $T$ is symmetric on the common domain $D$:
$\langle x,Ty\rangle=\langle Tx,y\rangle$ for all $x,y\in D$. -/
def SymmetricOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Submodule ℂ H) (T : H →ₗ[ℂ] H) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ⟪T x, y⟫ = ⟪x, T y⟫

/-- 【中文】态 $\psi$ 上可观测量的期望值 $\langle A\rangle=\langle\psi,A\psi\rangle$。
[English] The expectation value of an observable at a state:
$\langle A\rangle=\langle\psi,A\psi\rangle$. -/
def expectation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ[ℂ] H) (ψ : H) : ℂ :=
  ⟪ψ, A ψ⟫

/-- 【中文】显含时可观测量的偏导期望值
$\langle\partial_tA\rangle=\langle\psi,\partial_tA\,\psi\rangle$。
[English] The partial-derivative expectation
$\langle\partial_tA\rangle=\langle\psi,\partial_tA\,\psi\rangle$ for a
time-dependent observable. -/
def partialExpectation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A_dot : H →ₗ[ℂ] H) (ψ : H) : ℂ :=
  ⟪ψ, A_dot ψ⟫

/-- 【中文】约化 Planck 常量 $\hbar=h/(2\pi)$，复用 kernel 的
`PhysicalConstants.h`。
[English] The reduced Planck constant $\hbar=h/(2\pi)$, reusing the kernel
`PhysicalConstants.h`. -/
def reducedPlanckConstant (C : ChemLean.Kernel.PhysicalConstants) : ℝ :=
  C.h / (2 * Real.pi)

/-- 【中文】具有公共不变稠密定义域的位置–动量–势能数据。
所有算符都是整个空间上的线性映射，但对称性、不变性及正则对易关系只在
`D` 上声明；这正是本理论使用的定义域信息。
[English] Position–momentum–potential data with a common invariant dense domain.
Every operator is a linear map on the whole space, but symmetry, invariance, and
the canonical commutation relations are asserted only on `D`; this is exactly the
domain information used by the theory. -/
structure CanonicalParticle (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- Common dense domain. -/
  D : Submodule ℂ H
  dense : Dense (D : Set H)
  hbar : ℝ
  hbar_pos : 0 < hbar
  mass : ℝ
  mass_pos : 0 < mass
  X : H →ₗ[ℂ] H
  P : H →ₗ[ℂ] H
  V : ℝ → H →ₗ[ℂ] H
  dV : ℝ → H →ₗ[ℂ] H
  X_symm : SymmetricOn D X
  P_symm : SymmetricOn D P
  V_symm : ∀ s, SymmetricOn D (V s)
  X_maps : ∀ x ∈ D, X x ∈ D
  P_maps : ∀ x ∈ D, P x ∈ D
  V_maps : ∀ s, ∀ x ∈ D, V s x ∈ D
  comm_XP : ∀ x ∈ D, X (P x) - P (X x) = (Complex.I * (hbar : ℂ)) • x
  comm_VX : ∀ s, ∀ x ∈ D, V s (X x) - X (V s x) = 0
  comm_VP : ∀ s, ∀ x ∈ D, V s (P x) - P (V s x) = (Complex.I * (hbar : ℂ)) • dV s x

namespace CanonicalParticle

/-- 【中文】哈密顿量 $H(t)=p^2/(2m)+V(t)$；动能系数为实数
$1/(2m)$ 嵌入 $\mathbb C$。
[English] The Hamiltonian $H(t)=p^2/(2m)+V(t)$; the kinetic coefficient is the
real number $1/(2m)$ embedded into $\mathbb C$. -/
def hamiltonian {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : CanonicalParticle H) (s : ℝ) : H →ₗ[ℂ] H :=
  (((1 : ℝ) / (2 * C.mass) : ℝ) : ℂ) • C.P.comp C.P + C.V s

end CanonicalParticle

end

end ChemLean.EHREN
