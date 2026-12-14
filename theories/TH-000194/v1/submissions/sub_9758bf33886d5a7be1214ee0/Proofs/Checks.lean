/-
  ChemLean.EHREN — Ehrenfest Theorem for Observable Expectation Values
  Concrete checks.

  【中文】本模块构造一个二维 Hilbert 空间上的具体实例：
  $H=\mathrm{diag}(0,1)$、$A$ 为交换算符、$\Psi(t)=(1,i+t)$。
  该实例的非平凡性在于 $A$ 与 $H$ 不对易，且
  $\langle\Psi(0),[H,A]\Psi(0)\rangle=-2i\ne0$；
  同时它也验证了主定理全部假设可以同时满足。

  [English] This module builds a concrete two-dimensional Hilbert-space example:
  $H=\mathrm{diag}(0,1)$, $A$ is the swap operator, and
  $\Psi(t)=(1,i+t)$. It is nontrivial because $A$ and $H$ do not commute and
  $\langle\Psi(0),[H,A]\Psi(0)\rangle=-2i\ne0$; it also verifies that all
  hypotheses of the primary theorem are simultaneously satisfiable.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Proofs.Position
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Complex.RealDeriv

namespace ChemLean.EHREN

open scoped ComplexInnerProductSpace

noncomputable section

/-- 【中文】二维复 Hilbert 空间 $\mathbb C^2$。
[English] The two-dimensional complex Hilbert space $\mathbb C^2$. -/
abbrev TwoLevel := EuclideanSpace ℂ (Fin 2)

/-- 【中文】对角算符 $\mathrm{diag}(0,1)$：$(z_0,z_1)\mapsto(0,z_1)$。
[English] The diagonal operator $\mathrm{diag}(0,1)$:
$(z_0,z_1)\mapsto(0,z_1)$. -/
def twoLevelDiagOp : TwoLevel →ₗ[ℂ] TwoLevel where
  toFun x := !₂[0, x 1]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

/-- 【中文】交换算符：$(z_0,z_1)\mapsto(z_1,z_0)$。
[English] The swap operator: $(z_0,z_1)\mapsto(z_1,z_0)$. -/
def twoLevelSwapOp : TwoLevel →ₗ[ℂ] TwoLevel where
  toFun x := !₂[x 1, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

/-- 【中文】对角算符在 $\mathbb C^2$ 上对称（故在 $\top$ 上对称）。
[English] The diagonal operator is symmetric on $\mathbb C^2$ (hence on $\top$). -/
lemma twoLevelDiagOp_symmetric :
    SymmetricOn (⊤ : Submodule ℂ TwoLevel) twoLevelDiagOp := by
  intro x hx y hy
  simp [twoLevelDiagOp, PiLp.inner_apply, Fin.sum_univ_two]

/-- 【中文】交换算符在 $\mathbb C^2$ 上对称（故在 $\top$ 上对称）。
[English] The swap operator is symmetric on $\mathbb C^2$ (hence on $\top$). -/
lemma twoLevelSwapOp_symmetric :
    SymmetricOn (⊤ : Submodule ℂ TwoLevel) twoLevelSwapOp := by
  intro x hx y hy
  simp [twoLevelSwapOp, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- 【中文】初始态 $\psi_0=(1,i)$。
[English] Initial state $\psi_0=(1,i)$. -/
def twoLevelPsi0 : TwoLevel := !₂[1, Complex.I]

/-- 【中文】导数态 $\psi_1=(0,1)$。
[English] Derivative state $\psi_1=(0,1)$. -/
def twoLevelPsi1 : TwoLevel := !₂[0, 1]

/-- 【中文】线性轨迹 $\Psi(t)=\psi_0+t\psi_1=(1,i+t)$。
[English] Linear trajectory $\Psi(t)=\psi_0+t\psi_1=(1,i+t)$. -/
def twoLevelTraj (s : ℝ) : TwoLevel :=
  twoLevelPsi0 + (s : ℂ) • twoLevelPsi1

/-- 【中文】实标量嵌入 $\mathbb R\to\mathbb C$ 的导数。
[English] Derivative of the real-scalar embedding $\mathbb R\to\mathbb C$. -/
lemma twoLevel_realCast_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
  simpa using (hasDerivAt_id (x := (t : ℂ))).comp_ofReal

/-- 【中文】轨迹的导数：$\Psi'(t)=\psi_1$。
[English] Derivative of the trajectory: $\Psi'(t)=\psi_1$. -/
lemma twoLevelTraj_hasDerivAt (t : ℝ) :
    HasDerivAt twoLevelTraj twoLevelPsi1 t := by
  have hlin : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
    twoLevel_realCast_hasDerivAt t
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) • twoLevelPsi1)
      ((1 : ℂ) • twoLevelPsi1) t := by
    simpa using hlin.smul_const twoLevelPsi1
  have h2 : HasDerivAt (fun s : ℝ => twoLevelPsi0 + (s : ℂ) • twoLevelPsi1)
      ((1 : ℂ) • twoLevelPsi1) t := by
    exact (hasDerivAt_const_add_iff (f := fun s : ℝ => (s : ℂ) • twoLevelPsi1)
      (f' := (1 : ℂ) • twoLevelPsi1) (x := t) (c := twoLevelPsi0)).2 h1
  rw [show twoLevelTraj = (fun s : ℝ => twoLevelPsi0 + (s : ℂ) • twoLevelPsi1) from rfl]
  simpa using h2

/-- 【中文】交换算符作用在轨迹上的导数。
[English] Derivative of the swap operator applied to the trajectory. -/
lemma twoLevelSwapTraj_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ => twoLevelSwapOp (twoLevelTraj s))
      (twoLevelSwapOp twoLevelPsi1) t := by
  have hlin : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
    twoLevel_realCast_hasDerivAt t
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) • twoLevelSwapOp twoLevelPsi1)
      ((1 : ℂ) • twoLevelSwapOp twoLevelPsi1) t := by
    simpa using hlin.smul_const (twoLevelSwapOp twoLevelPsi1)
  have h2 : HasDerivAt
      (fun s : ℝ => twoLevelSwapOp twoLevelPsi0 + (s : ℂ) • twoLevelSwapOp twoLevelPsi1)
      ((1 : ℂ) • twoLevelSwapOp twoLevelPsi1) t := by
    exact (hasDerivAt_const_add_iff
      (f := fun s : ℝ => (s : ℂ) • twoLevelSwapOp twoLevelPsi1)
      (f' := (1 : ℂ) • twoLevelSwapOp twoLevelPsi1) (x := t)
      (c := twoLevelSwapOp twoLevelPsi0)).2 h1
  have hfun : (fun s : ℝ => twoLevelSwapOp (twoLevelTraj s))
      = fun s : ℝ => twoLevelSwapOp twoLevelPsi0
          + (s : ℂ) • twoLevelSwapOp twoLevelPsi1 := by
    funext s
    simp [twoLevelTraj, map_add]
  rw [hfun]
  simpa using h2

/-- 【中文】在初始态上 $[H,A]$ 的期望值为 $-2i$。
[English] The expectation value of $[H,A]$ in the initial state is $-2i$. -/
lemma twoLevel_commutator_expectation :
    expectation (opCommutator twoLevelDiagOp twoLevelSwapOp) twoLevelPsi0
      = -2 * Complex.I := by
  simp [expectation, opCommutator, twoLevelDiagOp, twoLevelSwapOp, twoLevelPsi0,
    PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- 【中文】Schrödinger 方程在 $t=0$ 的实例：
$i\cdot1\cdot\psi_1=H\psi_0$。
[English] The Schrödinger equation at $t=0$:
$i\cdot1\cdot\psi_1=H\psi_0$. -/
lemma twoLevel_schrodinger_at_zero :
    (Complex.I * ((1 : ℝ) : ℂ)) • twoLevelPsi1
      = twoLevelDiagOp twoLevelPsi0 := by
  ext i
  fin_cases i <;> simp [twoLevelDiagOp, twoLevelPsi0, twoLevelPsi1]


/-- 【中文】标量含时算符 $A(t)=t\,\mathrm{id}$。
[English] The scalar time-dependent observable $A(t)=t\,\mathrm{id}$. -/
def twoLevelScalarObs (s : ℝ) : TwoLevel →ₗ[ℂ] TwoLevel :=
  (s : ℂ) • LinearMap.id

/-- 【中文】$s\mapsto s\,x$ 在 $0$ 处的导数为 $x$。
[English] The derivative of $s\mapsto s\,x$ at $0$ is $x$. -/
lemma twoLevelScalarObs_hasDerivAt (x : TwoLevel) :
    HasDerivAt (fun s : ℝ => (s : ℂ) • x) x 0 := by
  have hlin : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) 0 :=
    twoLevel_realCast_hasDerivAt 0
  simpa using hlin.smul_const x

/-- 【中文】$\langle\psi_0,\psi_0
angle=2$。
[English] $\langle\psi_0,\psi_0
angle=2$. -/
lemma twoLevel_self_expectation :
    expectation (LinearMap.id : TwoLevel →ₗ[ℂ] TwoLevel) twoLevelPsi0 = 2 := by
  rw [expectation]
  simp only [LinearMap.id_apply]
  rw [PiLp.inner_apply]
  simp [twoLevelPsi0, Fin.sum_univ_two]
  norm_num

end

end ChemLean.EHREN
