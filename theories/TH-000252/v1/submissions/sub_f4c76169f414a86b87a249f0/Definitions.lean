/-
  ChemLean.AIES — Aggregation Structure to Accessible-Configuration Confinement
  Theory card TH-000252, version 1.

  【中文】本模块定义理论卡的工作模型对象：核构型空间上的自由能函数、环境依赖
  约束势、有效势 $F_s=F_0+U_s$、可达子能级域
  $D_s(E)=\{q\mid F_s(q)\le E\}$，以及带 $+\infty$ 约定的扩展势垒
  $B_s(E)=\inf_{q\in D_s(E)\cap C}(F_s(q)-F_R)$。

  [English] This module defines the working-model objects of the theory card:
  free-energy functions, environment-dependent confinement potentials, the
  effective potential $F_s=F_0+U_s$, accessible sublevel domains
  $D_s(E)=\{q\mid F_s(q)\le E\}$, and the extended barrier
  $B_s(E)=\inf_{q\in D_s(E)\cap C}(F_s(q)-F_R)$ with its $+\infty$
  convention.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import ChemLean.Kernel.Units
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.WithTop

noncomputable section

namespace ChemLean.AIES

/-- 【中文】核构型空间 $Q$ 上的实值能量函数。所有能量取同一能量单位。
[English] A real-valued energy function on the nuclear-configuration space $Q$.
All energies use one common energy unit. -/
def Potential (Q : Type*) := Q → ℝ

/-- 【中文】有效自由能 $F_s(q)=F_0(q)+U_s(q)$。
[English] The effective free energy $F_s(q)=F_0(q)+U_s(q)$. -/
def effectivePotential {Q : Type*} (F0 U : Potential Q) : Potential Q :=
  fun q => F0 q + U q

/-- 【中文】固定能量截断 $E$ 下的子能级集 $\{q\mid F(q)\le E\}$。
[English] The sublevel set $\{q\mid F(q)\le E\}$ at a fixed energy cutoff $E$. -/
def sublevel {Q : Type*} (F : Potential Q) (E : ℝ) : Set Q :=
  {q | F q ≤ E}

/-- 【中文】可达子能级域 $D_s(E)=\{q\mid F_s(q)\le E\}$。
[English] The accessible sublevel domain $D_s(E)=\{q\mid F_s(q)\le E\}$. -/
def accessibleDomain {Q : Type*} (F0 U : Potential Q) (E : ℝ) : Set Q :=
  sublevel (effectivePotential F0 U) E

/-- 【中文】扩展活化势垒
$$B(D)=\inf_{q\in D\cap C}(F(q)-F_R).$$
在 `WithTop ℝ` 中取像集的下确界：当 $D\cap C=\varnothing$ 时
`sInf ∅ = ⊤`，正好给出 $B(D)=+\infty$ 的约定。非空但无下界的情形不在主定理的
有限势垒条件下；主定理以 `BarrierFinite` 显式要求相关下确界有限。
[English] The extended activation barrier
$$B(D)=\inf_{q\in D\cap C}(F(q)-F_R).$$
The infimum is taken in `WithTop ℝ`; when $D\cap C=\varnothing$,
`sInf ∅ = ⊤` implements the convention $B(D)=+\infty$. The nonempty
unbounded-below case lies outside the finite-barrier hypothesis of the primary
theorem, which uses `BarrierFinite` to require the relevant infima to be finite
explicitly. -/
noncomputable def barrier {Q : Type*} (F : Potential Q) (F_R : ℝ)
    (D C : Set Q) : WithTop ℝ :=
  sInf ((fun q => (F q - F_R : WithTop ℝ)) '' (D ∩ C))

/-- 【中文】“相关非空下确界有限”的显式谓词：$D\cap C$ 非空，且
$F-F_R$ 在 $D\cap C$ 上的像集在 $\mathbb R$ 中有下界。
[English] The explicit predicate that the relevant nonempty infimum is finite:
$D\cap C$ is nonempty and the image of $F-F_R$ on $D\cap C$ is bounded below in
$\mathbb R$. -/
def BarrierFinite {Q : Type*} (F : Potential Q) (F_R : ℝ)
    (D C : Set Q) : Prop :=
  (D ∩ C).Nonempty ∧ BddBelow ((fun q => F q - F_R) '' (D ∩ C))

namespace BarrierFinite

/-- 【中文】非空性分量的解包引理。
[English] Unpacking lemma for the nonemptiness component. -/
lemma nonempty {Q : Type*} {F : Potential Q} {F_R : ℝ} {D C : Set Q}
    (h : BarrierFinite F F_R D C) : (D ∩ C).Nonempty :=
  h.1

/-- 【中文】下界性分量的解包引理。
[English] Unpacking lemma for the bounded-below component. -/
lemma bddBelow {Q : Type*} {F : Potential Q} {F_R : ℝ} {D C : Set Q}
    (h : BarrierFinite F F_R D C) :
    BddBelow ((fun q => F q - F_R) '' (D ∩ C)) :=
  h.2

end BarrierFinite

/-- 【中文】单位与参考态约定，复用 kernel 的
`ChemLean.Kernel.QuantityConvention`。$F_0,U_{sol},U_{agg},F_s,E,F_R$ 与
势垒取共同能量单位；不使用额外的热力学标准态。
[English] Unit and reference-state convention, reusing the kernel
`ChemLean.Kernel.QuantityConvention`. The quantities
$F_0,U_{sol},U_{agg},F_s,E,F_R$ and the barrier use one common energy unit;
no additional thermodynamic standard state is introduced. -/
def aiesConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "F_0, U_sol, U_agg, F_s, E, F_R, D_s(E), B_s(E)"
  unit := "common energy unit for F_0, U_sol, U_agg, F_s, E, F_R and B_s(E); all values are real"
  reference := "common reactant reference F_R for the selected funnel C; no additional thermodynamic standard state"

end ChemLean.AIES
