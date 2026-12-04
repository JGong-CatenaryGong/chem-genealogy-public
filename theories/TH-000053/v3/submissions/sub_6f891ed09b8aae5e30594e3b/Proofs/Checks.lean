import Proofs.Variational
import Mathlib.Algebra.Module.Prod

/-!
  Theory TH-000053 — Hartree–Fock Self-Consistent-Field Theory
  Proofs/Checks module / 检验模块.

  【中文】本模块提供非空性与非平凡性检验：
  * `exampleModel`：二维实向量空间 $\mathbb{R}\times\mathbb{R}$ 上的具体 HF 模型，单电子部分
    $\hat{h}(x,y)=(x+y,x+y)$，库仑算符 $\hat{J}_\varphi=\varphi_1\cdot\mathrm{id}$，交换算符为零，
    唯一占据自旋轨道为 $(1,1)$。它满足 Fock 方程（$\varepsilon=3$），但换成 $(1,0)$ 就不满足，
    说明 Fock 方程与自洽条件都不是恒真命题。
  * `exampleModel_fock_ne`：两组不同的占据轨道给出不同的 Fock 算符，说明「算符依赖于其自身解」不是
    空话。
  * `exampleRayleighStrict` / `exampleRayleighTight`：同一能量泛函与同一行列式类下，取
    $E_{\mathrm{exact}}=0$ 得到严格上界（相关能 $-1<0$），取 $E_{\mathrm{exact}}=1$ 得到等号情形
    （相关能为零）。这两个实例说明上界既可以严格也可以取到。
  这里的数值实例只用于检验形式化的非空性，不是物理上的真实 HF 能量。

  [English] This module provides non-vacuity and nontriviality checks:
  * `exampleModel`: a concrete HF model on the two-dimensional real vector space
    $\mathbb{R}\times\mathbb{R}$ with one-electron part $\hat{h}(x,y)=(x+y,x+y)$, Coulomb operator
    $\hat{J}_\varphi=\varphi_1\cdot\mathrm{id}$, zero exchange operator and the single occupied
    spin-orbital $(1,1)$. It satisfies the Fock equations ($\varepsilon=3$), while $(1,0)$ does not, so
    neither the Fock equations nor the self-consistency condition is a tautology.
  * `exampleModel_fock_ne`: two different sets of occupied orbitals give different Fock operators, so
    "the operator depends on its own solutions" is not vacuous.
  * `exampleRayleighStrict` / `exampleRayleighTight`: with the same energy functional and the same
    determinant class, $E_{\mathrm{exact}}=0$ gives a strict bound (correlation energy $-1<0$) while
    $E_{\mathrm{exact}}=1$ gives the equality case (correlation energy zero). These two instances show that
    the bound can be strict and can also be attained.
  The numerical instances here only check non-vacuity of the formalization; they are not physical HF energies.
-/

namespace HFSCF

/-! ### 二维具体模型 / A concrete two-dimensional model -/

/-- 【中文】单电子部分 $\hat{h}(x,y)=(x+y,x+y)$（非标量算符，故并非每个向量都是本征向量）。

[English] The one-electron part $\hat{h}(x,y)=(x+y,x+y)$ (not a scalar operator, so not every vector is an
eigenvector). -/
def exampleH : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun p := (p.1 + p.2, p.1 + p.2)
  map_add' p q := by
    ext <;> simp <;> ring
  map_smul' c p := by
    ext <;> simp <;> ring

/-- 【中文】库仑算符 $\hat{J}_\varphi=\varphi_1\cdot\mathrm{id}$，依赖构造它的自旋轨道 $\varphi$。

[English] The Coulomb operator $\hat{J}_\varphi=\varphi_1\cdot\mathrm{id}$, which depends on the
spin-orbital $\varphi$ it is built from. -/
def exampleJ : (ℝ × ℝ) → ((ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :=
  fun φ => φ.1 • LinearMap.id

/-- 【中文】二维具体 HF 模型：唯一占据自旋轨道为 $(1,1)$，交换算符为零。`detEnergy` 取
$((\text{轨道第一分量})-1)^2$，使 `exampleModel.orbital` 成为行列式类中的极小点，仅用于非空性检验。

[English] The concrete two-dimensional HF model: the single occupied spin-orbital is $(1,1)$ and the exchange
operator is zero. `detEnergy` is $((\text{first component})-1)^2$, which makes
`exampleModel.orbital` minimal in the determinant class; it is used only for non-vacuity checking. -/
def exampleModel : HFModel (ℝ × ℝ) Unit where
  h := exampleH
  J := exampleJ
  K := fun _ => 0
  occ := {()}
  orbital := fun _ => ((1 : ℝ), (1 : ℝ))
  detEnergy := fun orb => ((orb ()).1 - 1) ^ 2

/-- 【中文】具体模型的 Fock 算符作用公式：
$\hat{f}x=(x_1+x_2,\,x_1+x_2)+\varphi_1\,x$，其中 $\varphi$ 是唯一占据自旋轨道。

[English] Action formula of the Fock operator of the concrete model:
$\hat{f}x=(x_1+x_2,\,x_1+x_2)+\varphi_1\,x$, where $\varphi$ is the single occupied spin-orbital. -/
theorem exampleModel_fock_apply (orb : Unit → ℝ × ℝ) (x : ℝ × ℝ) :
    exampleModel.fock orb x = (x.1 + x.2, x.1 + x.2) + (orb ()).1 • x := by
  rw [HFModel.fock_apply]
  simp [exampleModel, exampleH, exampleJ]

/-- 【中文】具体模型的占据自旋轨道满足 Fock 方程，本征值 $\varepsilon=3$。

[English] The occupied spin-orbital of the concrete model satisfies the Fock equations with eigenvalue
$\varepsilon=3$. -/
theorem exampleModel_isFockSolution : exampleModel.IsFockSolution := by
  intro i hi
  have hi' : i ∈ ({()} : Finset Unit) := hi
  rw [Finset.mem_singleton] at hi'
  subst hi'
  refine ⟨?_, (3 : ℝ), ?_⟩
  · simp [exampleModel]
  · rw [exampleModel_fock_apply]
    ext <;> simp [exampleModel] <;> norm_num

/-- 【中文】具体模型在自身占据轨道上自洽。

[English] The concrete model is self-consistent on its own occupied orbitals. -/
theorem exampleModel_selfConsistent : exampleModel.IsSelfConsistent exampleModel.orbital :=
  exampleModel.isFockSolution_iff_selfConsistent.mp exampleModel_isFockSolution

/-- 【中文】非平凡性：把占据轨道换成 $(1,0)$ 就不再自洽——Fock 算符给出 $(2,1)$，它不是 $(1,0)$ 的标量倍。
因此自洽条件不是恒真命题。

[English] Nontriviality: replacing the occupied orbital by $(1,0)$ destroys self-consistency — the Fock
operator gives $(2,1)$, which is not a scalar multiple of $(1,0)$. Hence the self-consistency condition is not
a tautology. -/
theorem exampleModel_not_selfConsistent :
    ¬ exampleModel.IsSelfConsistent (fun _ : Unit => ((1 : ℝ), (0 : ℝ))) := by
  intro h
  have hmem : () ∈ ({()} : Finset Unit) := Finset.mem_singleton_self ()
  obtain ⟨_, ε, hε⟩ := h () hmem
  rw [exampleModel_fock_apply] at hε
  have h2 := congrArg Prod.snd hε
  simp at h2

/-- 【中文】非平凡性：两组不同的占据轨道 $(2,1)$ 与 $(1,1)$ 给出不同的 Fock 算符，说明算符确实依赖于
其自身解。

[English] Nontriviality: the two different occupied orbitals $(2,1)$ and $(1,1)$ give different Fock operators,
so the operator really depends on its own solutions. -/
theorem exampleModel_fock_ne :
    exampleModel.fock (fun _ : Unit => ((2 : ℝ), (1 : ℝ))) ≠
      exampleModel.fock (fun _ : Unit => ((1 : ℝ), (1 : ℝ))) := by
  intro h
  have hx := congrArg (fun (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) => T ((1 : ℝ), (0 : ℝ))) h
  rw [exampleModel_fock_apply, exampleModel_fock_apply] at hx
  have h1 := congrArg Prod.fst hx
  simp at h1

/-- 【中文】具体模型的 HF 行列式在行列式类中变分最优。

[English] The HF determinant of the concrete model is variationally optimal in the determinant class. -/
theorem exampleModel_isHFOptimal : exampleModel.IsHFOptimal := by
  intro orb'
  dsimp [exampleModel]
  have h : ((1 : ℝ) - 1) ^ 2 = 0 := by norm_num
  rw [h]
  exact sq_nonneg ((orb' ()).1 - 1)

/-- 【中文】具体模型的桥前提实例：变分最优蕴含 Fock 方程（此处两侧都已独立证明）。

[English] The bridge-premise instance for the concrete model: variational optimality implies the Fock
equations (both sides are proved independently here). -/
theorem exampleBridge : VariationalFockBridge exampleModel :=
  ⟨fun _ => exampleModel_isFockSolution⟩

/-! ### 变分数据的两个具体实例 / Two concrete instances of the variational data -/

/-- 【中文】玩具能量泛函 $E(s)=(s-3)^2+1$，其最小值为 $1$（在 $s=3$ 处取到）。

[English] The toy energy functional $E(s)=(s-3)^2+1$, whose minimum is $1$ (attained at $s=3$). -/
def exampleEnergy (s : ℝ) : ℝ := (s - 3) ^ 2 + 1

/-- 【中文】严格上界实例：行列式类为 $\{3,5\}$，HF 行列式为 $3$，精确能量取 $E_{\mathrm{exact}}=0$
（真基态不在行列式类中）。于是 $E_{\mathrm{HF}}=1>0$，相关能 $E_{\mathrm{corr}}=-1<0$。

[English] Strict-bound instance: the determinant class is $\{3,5\}$, the HF determinant is $3$, and the exact
energy is $E_{\mathrm{exact}}=0$ (the true ground state is outside the determinant class). Then
$E_{\mathrm{HF}}=1>0$ and $E_{\mathrm{corr}}=-1<0$. -/
def exampleRayleighStrict : HFRayleigh ℝ where
  energy := exampleEnergy
  admissible := fun _ => True
  Eexact := 0
  exact_le := fun s _ => by
    unfold exampleEnergy
    have h : 0 ≤ (s - 3) ^ 2 := sq_nonneg (s - 3)
    linarith
  IsDeterminant := fun s => s = 3 ∨ s = 5
  det_admissible := fun _ _ => trivial
  hf := 3
  hf_isDet := Or.inl rfl
  hf_optimal := fun s hs => by
    rcases hs with rfl | rfl <;>
    · unfold exampleEnergy
      norm_num

/-- 【中文】等号实例：同一能量泛函与同一行列式类，但精确能量取 $E_{\mathrm{exact}}=1$（真基态本身是
行列式）。于是 $E_{\mathrm{HF}}=1=E_{\mathrm{exact}}$，相关能为零。

[English] Equality instance: the same energy functional and the same determinant class, but the exact energy is
$E_{\mathrm{exact}}=1$ (the true ground state is itself a determinant). Then
$E_{\mathrm{HF}}=1=E_{\mathrm{exact}}$ and the correlation energy vanishes. -/
def exampleRayleighTight : HFRayleigh ℝ where
  energy := exampleEnergy
  admissible := fun _ => True
  Eexact := 1
  exact_le := fun s _ => by
    unfold exampleEnergy
    have h : 0 ≤ (s - 3) ^ 2 := sq_nonneg (s - 3)
    linarith
  IsDeterminant := fun s => s = 3 ∨ s = 5
  det_admissible := fun _ _ => trivial
  hf := 3
  hf_isDet := Or.inl rfl
  hf_optimal := fun s hs => by
    rcases hs with rfl | rfl <;>
    · unfold exampleEnergy
      norm_num

/-- 【中文】严格上界实例的 HF 能量为 $1$、精确能量为 $0$，故上界严格。

[English] In the strict-bound instance the HF energy is $1$ and the exact energy is $0$, so the bound is
strict. -/
theorem exampleRayleighStrict_bound :
    exampleRayleighStrict.Eexact < exampleRayleighStrict.EHF := by
  have h1 : exampleRayleighStrict.EHF = 1 := by
    simp [exampleRayleighStrict, HFRayleigh.EHF, exampleEnergy]
  have h0 : exampleRayleighStrict.Eexact = 0 := rfl
  linarith

/-- 【中文】严格上界实例的相关能严格为负。

[English] In the strict-bound instance the correlation energy is strictly negative. -/
theorem exampleRayleighStrict_correlationEnergy :
    exampleRayleighStrict.correlationEnergy < 0 := by
  have h1 : exampleRayleighStrict.EHF = 1 := by
    simp [exampleRayleighStrict, HFRayleigh.EHF, exampleEnergy]
  have h0 : exampleRayleighStrict.Eexact = 0 := rfl
  unfold HFRayleigh.correlationEnergy
  linarith

/-- 【中文】等号实例的相关能为零。

[English] In the equality instance the correlation energy is zero. -/
theorem exampleRayleighTight_correlationEnergy :
    exampleRayleighTight.correlationEnergy = 0 := by
  have h1 : exampleRayleighTight.EHF = 1 := by
    simp [exampleRayleighTight, HFRayleigh.EHF, exampleEnergy]
  have h0 : exampleRayleighTight.Eexact = 1 := rfl
  unfold HFRayleigh.correlationEnergy
  linarith

/-- 【中文】等号实例满足「精确基态本身是行列式」这一前提，故由
`HFRayleigh.hf_exact_of_determinant_ground` 得 HF 能量等于精确能量、相关能为零。

[English] The equality instance satisfies the premise "the exact ground state is itself a determinant", so
`HFRayleigh.hf_exact_of_determinant_ground` gives HF energy equal to the exact energy and vanishing
correlation energy. -/
theorem exampleRayleighTight_hf_exact :
    exampleRayleighTight.EHF = exampleRayleighTight.Eexact ∧
      exampleRayleighTight.correlationEnergy = 0 :=
  exampleRayleighTight.hf_exact_of_determinant_ground
    ⟨3, Or.inl rfl, by simp [exampleRayleighTight, exampleEnergy]⟩

end HFSCF
