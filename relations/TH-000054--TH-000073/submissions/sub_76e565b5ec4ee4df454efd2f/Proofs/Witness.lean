/-
  ChemRelation — concrete witnesses and bridge-failure examples for the
  finite-collocation relation between TH-000054 (LCAO) and TH-000073 (KSDFT).

  【中文】本文件构造两个具体例子：
  * `witnessData`：`Space = Fin 3 → ℝ` 上两个配点 `node0`、`node1`，基函数取
    指示函数，`lapSwap` 交换两个配点上的值。该模型满足桥前提
    `BridgeLinear`，并且满足右端完整的单占据 Kohn–Sham 自洽性；它给出主
    结果的一个非空实例，其中 `ψ(node0)=ψ(node1)=1`、`ε = -1/2`。
  * `failData`：拉普拉斯作用取非线性的逐点平方 `f ↦ f²`，同一基函数与系数
    下桥前提失败；通过选择 `ε = -1` 或 `ε = -1/2`，可以分别得到
    “右端配点方程成立而左端久期方程失败”和“左端久期方程成立而右端配点
    方程失败”的两个可区分性见证。

  【English】This file constructs two concrete examples:
  * `witnessData`: two nodes `node0`, `node1` in `Space = Fin 3 → ℝ`, indicator
    basis functions, and `lapSwap` swapping the values at the two nodes.  It
    satisfies the bridge premise `BridgeLinear` and full one-occupied-index
    Kohn–Sham self-consistency, giving a non-empty instance of the main result
    with `ψ(node0)=ψ(node1)=1` and `ε = -1/2`.
  * `failData`: the Laplacian action is the nonlinear pointwise square
    `f ↦ f²`; with the same basis and coefficients the bridge premise fails.
    Choosing `ε = -1` or `ε = -1/2` gives the two distinguishability witnesses
    “right sampled equation holds but left secular equation fails” and
    “left secular equation holds but right sampled equation fails”.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Proofs
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

namespace ChemRelation

open Classical
open FiniteBasisData
open scoped BigOperators

/-! ### A concrete two-node model satisfying the bridge -/

/-- 【中文】原点配点。 [English] The origin node. -/
def node0 : KSDFT.Space := fun _ => 0

/-- 【中文】第一个坐标方向上的配点。 [English] The node in the first
coordinate direction. -/
def node1 : KSDFT.Space := fun j => if j = 0 then 1 else 0

lemma node0_ne_node1 : node0 ≠ node1 := by
  intro h
  have h0 := congrFun h 0
  simp [node0, node1] at h0

lemma node1_ne_node0 : node1 ≠ node0 := Ne.symm node0_ne_node1

/-- 【中文】以 `a` 为唯一取值为 1 的点的指示函数。
[English] Indicator function taking value 1 exactly at `a`. -/
noncomputable def indicator (a : KSDFT.Space) : KSDFT.Orbital :=
  fun p => if p = a then 1 else 0

/-- 【中文】两个指示函数基：`φ_0` 在 `node0` 为 1，`φ_1` 在 `node1` 为 1。
[English] Two indicator basis functions: `φ_0` is 1 at `node0`, `φ_1` is 1
at `node1`. -/
noncomputable def wPhi : Fin 2 → KSDFT.Orbital :=
  fun i => if i = 0 then indicator node0 else indicator node1

/-- 【中文】等系数 `c_0 = c_1 = 1`。 [English] Equal coefficients
`c_0 = c_1 = 1`. -/
def wC : Fin 2 → ℂ := fun _ => 1

/-- 【中文】单占据轨道的展开 `ψ = φ_0 + φ_1`。
[English] The single occupied orbital expansion `ψ = φ_0 + φ_1`. -/
noncomputable def wOrbital : KSDFT.Orbital := LCAO.expand wPhi wC

/-- 【中文】与 `ψ` 对应的右端密度 `ρ = |ψ|²`。
[English] The right density `ρ = |ψ|²` associated with `ψ`. -/
noncomputable def wRho : KSDFT.Density :=
  KSDFT.density (fun _ : Fin 1 => wOrbital)

/-- 【中文】交换两个配点上函数值的线性作用：
`f(node0) ↦ f(node1)`、`f(node1) ↦ f(node0)`，其余点为 0。它模拟一个
两点紧束缚/离散拉普拉斯作用。
[English] The linear action swapping the function values at the two nodes:
`f(node0) ↦ f(node1)`, `f(node1) ↦ f(node0)`, and 0 elsewhere.  It models a
two-site tight-binding/discrete Laplacian action. -/
noncomputable def lapSwap (f : KSDFT.Orbital) : KSDFT.Orbital :=
  fun p => if p = node0 then f node1 else if p = node1 then f node0 else 0

/-- 【中文】两个配点。 [English] The two collocation nodes. -/
def wSample : Fin 2 → KSDFT.Space := fun i => if i = 0 then node0 else node1

/-- 【中文】具体二维配点模型。 [English] The concrete two-node collocation
model. -/
noncomputable abbrev witnessData : FiniteBasisData where
  n := 2
  lap := lapSwap
  ext := fun _ => 0
  vj := fun _ _ => 0
  vxc := fun _ _ => 0
  rho := wRho
  phi := wPhi
  c := wC
  eps := -(1 / 2 : ℝ)
  sample := wSample

lemma wPhi_zero : wPhi 0 = indicator node0 := by simp [wPhi]

lemma wPhi_one : wPhi 1 = indicator node1 := by simp [wPhi]

lemma wOrbital_node0 : wOrbital node0 = 1 := by
  simp [wOrbital, LCAO.expand, wPhi, wC, indicator, node0, node1,
    node0_ne_node1, node1_ne_node0, Fin.sum_univ_two]

lemma wOrbital_node1 : wOrbital node1 = 1 := by
  simp [wOrbital, LCAO.expand, wPhi, wC, indicator, node0, node1,
    node0_ne_node1, node1_ne_node0, Fin.sum_univ_two]

lemma wOrbital_eq_zero_of_ne (p : KSDFT.Space) (h0 : p ≠ node0)
    (h1 : p ≠ node1) : wOrbital p = 0 := by
  simp [wOrbital, LCAO.expand, wPhi, wC, indicator, h0, h1, Fin.sum_univ_two]

lemma lapSwap_wOrbital : lapSwap wOrbital = wOrbital := by
  funext p
  by_cases h0 : p = node0
  · subst h0
    simp [lapSwap, node0_ne_node1, wOrbital_node0, wOrbital_node1]
  · by_cases h1 : p = node1
    · subst h1
      simp [lapSwap, node1_ne_node0, wOrbital_node0, wOrbital_node1]
    · simp [lapSwap, h0, h1, wOrbital_eq_zero_of_ne p h0 h1]

/-- 【中文】`lapSwap` 在任意有限线性组合上逐点线性。
[English] `lapSwap` is pointwise linear on every finite linear combination. -/
theorem lapSwap_expand {n : ℕ} (φ : Fin n → KSDFT.Orbital)
    (c : Fin n → ℂ) (p : KSDFT.Space) :
    lapSwap (LCAO.expand φ c) p = ∑ ν, c ν * lapSwap (φ ν) p := by
  by_cases h0 : p = node0
  · subst h0
    simp [lapSwap, LCAO.expand, node0_ne_node1]
  · by_cases h1 : p = node1
    · subst h1
      simp [lapSwap, LCAO.expand, node1_ne_node0]
    · simp [lapSwap, h0, h1, LCAO.expand]

/-- 【中文】具体模型满足桥前提 `BridgeLinear`。
[English] The concrete model satisfies the bridge premise `BridgeLinear`. -/
theorem witness_bridge : BridgeLinear witnessData := by
  intro p
  change lapSwap (LCAO.expand wPhi wC) p = ∑ ν, wC ν * lapSwap (wPhi ν) p
  exact lapSwap_expand wPhi wC p

/-- 【中文】具体模型上，右端哈密顿量在全部点上都等于 `-ψ/2`。
[English] On the concrete model, the right Hamiltonian equals `-ψ/2` at every
point. -/
theorem hamiltonian_wOrbital (p : KSDFT.Space) :
    KSDFT.hamiltonian lapSwap (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0)
      wRho wOrbital p = (-(1 / 2) : ℂ) * wOrbital p := by
  simp [KSDFT.hamiltonian, lapSwap_wOrbital]

/-- 【中文】具体模型的配点本征方程成立。
[English] The sampled eigen-equation holds on the concrete model. -/
theorem witness_sampledEigen : SampledEigen witnessData := by
  intro μ
  fin_cases μ
  · change KSDFT.hamiltonian lapSwap (fun _ => 0) (fun _ _ => 0)
        (fun _ _ => 0) wRho wOrbital node0 =
      (-(1 / 2 : ℝ) : ℂ) * wOrbital node0
    rw [hamiltonian_wOrbital, wOrbital_node0]
    norm_num
  · change KSDFT.hamiltonian lapSwap (fun _ => 0) (fun _ _ => 0)
        (fun _ _ => 0) wRho wOrbital node1 =
      (-(1 / 2 : ℝ) : ℂ) * wOrbital node1
    rw [hamiltonian_wOrbital, wOrbital_node1]
    norm_num

/-- 【中文】具体模型满足右端完整的单占据 Kohn–Sham 自洽性：密度闭合
`ρ = |ψ|²`，且每个空间点满足 `ĥψ = -ψ/2`。
[English] The concrete model satisfies full one-occupied-index Kohn–Sham
self-consistency: density closure `ρ = |ψ|²` and `ĥψ = -ψ/2` at every point. -/
theorem witness_selfConsistent : KSSelfConsistent witnessData := by
  refine ⟨?_, ?_⟩
  · rfl
  · intro idx p
    fin_cases idx
    change KSDFT.hamiltonian lapSwap (fun _ => 0) (fun _ _ => 0)
        (fun _ _ => 0) wRho wOrbital p =
      (-(1 / 2 : ℝ) : ℂ) * wOrbital p
    rw [hamiltonian_wOrbital]
    norm_num

/-- 【中文】具体模型的非零轨道值：`ψ(node0) = 1`、`ψ(node1) = 1`。
[English] Nonzero orbital values of the concrete model:
`ψ(node0) = 1`, `ψ(node1) = 1`. -/
theorem witness_values : wOrbital node0 = 1 ∧ wOrbital node1 = 1 :=
  ⟨wOrbital_node0, wOrbital_node1⟩

/-! ### A nonlinear-Laplacian bridge failure -/

/-- 【中文】逐点平方作用 `f ↦ f²`，用作不满足有限基线性的反例。
[English] The pointwise square action `f ↦ f²`, used as a counterexample to
finite-basis linearity. -/
noncomputable def squareLap (f : KSDFT.Orbital) : KSDFT.Orbital :=
  fun p => (f p) ^ 2

/-- 【中文】反例基函数：常数 1。 [English] Counterexample basis function:
the constant 1. -/
def failPhi : Fin 1 → KSDFT.Orbital := fun _ _ => 1

/-- 【中文】反例系数：常数 2。 [English] Counterexample coefficient: the
constant 2. -/
def failC : Fin 1 → ℂ := fun _ => 2

/-- 【中文】反例配点：`node0`。 [English] Counterexample node: `node0`. -/
def failSample : Fin 1 → KSDFT.Space := fun _ => node0

/-- 【中文】非线性反例模型，参数为轨道能量 `ε`。
[English] The nonlinear counterexample model, parameterised by the orbital
energy `ε`. -/
noncomputable abbrev failData (eps : ℝ) : FiniteBasisData where
  n := 1
  lap := squareLap
  ext := fun _ => 0
  vj := fun _ _ => 0
  vxc := fun _ _ => 0
  rho := fun _ => 0
  phi := failPhi
  c := failC
  eps := eps
  sample := failSample

lemma failOrbital (eps : ℝ) : orbital (failData eps) = fun _ => 2 := by
  funext p
  simp [orbital, failData, LCAO.expand, failPhi, failC, Fin.sum_univ_one]

/-- 【中文】非线性模型不满足桥前提 `BridgeLinear`：在 `node0` 处
`lap(2·1) = 4`，而 `2·lap(1) = 2`。
[English] The nonlinear model does not satisfy `BridgeLinear`: at `node0`,
`lap(2·1) = 4` while `2·lap(1) = 2`. -/
theorem failBridge (eps : ℝ) : ¬ BridgeLinear (failData eps) := by
  intro h
  have h0 := h node0
  simp [BridgeLinear, failData, LCAO.expand, failPhi, failC, squareLap,
    failOrbital, Fin.sum_univ_one] at h0
  norm_num at h0

/-- 【中文】反例模型的唯一指标 `0 : Fin 1`。
[English] The unique index `0 : Fin 1` of the counterexample model. -/
def failIdx (eps : ℝ) : Fin (failData eps).n := ⟨0, by simp [failData]⟩

lemma failH (eps : ℝ) :
    H (failData eps) (failIdx eps) (failIdx eps) = -(1 / 2) := by
  simp [H, failData, failPhi, failIdx, KSDFT.hamiltonian, squareLap]

lemma failS (eps : ℝ) :
    S (failData eps) (failIdx eps) (failIdx eps) = 1 := by
  simp [S, failData, failPhi, failIdx]

/-- 【中文】反例模型在唯一指标上的久期残差：`H = -1/2`、`S = 1`、
`c = 2`，故残差为 `(-1/2 - ε)·2`。
[English] The secular residual at the unique index of the counterexample:
`H = -1/2`, `S = 1`, `c = 2`, hence the residual is `(-1/2 - ε)·2`. -/
lemma failResidual (eps : ℝ) :
    LCAO.residual (H (failData eps)) (S (failData eps)) (eps : ℂ) failC
        (failIdx eps) = ((-(1 / 2) : ℂ) - (eps : ℂ)) * 2 := by
  simp [LCAO.residual, H, S, failData, failPhi, failC, failIdx,
    KSDFT.hamiltonian, squareLap, Fin.sum_univ_one]

/-- 【中文】反例模型上配点本征方程的标量判据：`ĥ(2) = -2`，故方程等价于
`-2 = ε·2`。
[English] Scalar criterion for the sampled eigen-equation on the
counterexample: `ĥ(2) = -2`, so the equation is equivalent to `-2 = ε·2`. -/
lemma failKS_iff (eps : ℝ) :
    SampledEigen (failData eps) ↔ ((-2 : ℂ) = (eps : ℂ) * 2) := by
  have point : KSDFT.hamiltonian squareLap (fun _ => 0) (fun _ _ => 0)
      (fun _ _ => 0) (fun _ => 0) (orbital (failData eps)) node0 =
        (eps : ℂ) * orbital (failData eps) node0 ↔
      ((-2 : ℂ) = (eps : ℂ) * 2) := by
    rw [failOrbital]
    simp [KSDFT.hamiltonian, squareLap]
    norm_num
  constructor
  · intro h
    have h0 := h (failIdx eps)
    have h0' : KSDFT.hamiltonian squareLap (fun _ => 0) (fun _ _ => 0)
        (fun _ _ => 0) (fun _ => 0) (orbital (failData eps)) node0 =
          (eps : ℂ) * orbital (failData eps) node0 := by
      simpa [failData, failSample] using h0
    exact point.mp h0'
  · intro h μ
    have hp := point.mpr h
    simpa [failData, failSample] using hp

/-- 【中文】反例模型上左端久期方程的标量判据：
`H = -1/2`、`S = 1`、`c = 2`，故方程等价于
`(-1/2 - ε)·2 = 0`。
[English] Scalar criterion for the left secular equation on the
counterexample: `H = -1/2`, `S = 1`, `c = 2`, so the equation is equivalent
to `(-1/2 - ε)·2 = 0`. -/
lemma failSecular_iff (eps : ℝ) :
    LCAO.Secular (H (failData eps)) (S (failData eps)) (eps : ℂ) failC ↔
      (((-(1 / 2) : ℂ) - (eps : ℂ)) * 2 = 0) := by
  constructor
  · intro h
    have h0 := h (failIdx eps)
    rw [failResidual] at h0
    exact h0
  · intro h μ
    fin_cases μ
    change LCAO.residual (H (failData eps)) (S (failData eps)) (eps : ℂ) failC
      (failIdx eps) = 0
    rw [failResidual]
    exact h

/-- 【中文】在 `ε = -1` 时，右端配点本征方程成立：`ĥ(2) = -2 = -1·2`。
[English] At `ε = -1`, the right sampled eigen-equation holds:
`ĥ(2) = -2 = -1·2`. -/
theorem failKS_neg_one : SampledEigen (failData (-1)) := by
  rw [failKS_iff]
  norm_num

/-- 【中文】在 `ε = -1` 时，左端久期残差为 `1 ≠ 0`，故 `Secular` 失败。
[English] At `ε = -1`, the left secular residual is `1 ≠ 0`, so `Secular`
fails. -/
theorem failSecular_neg_one :
    ¬ LCAO.Secular (H (failData (-1))) (S (failData (-1)))
      ((-1 : ℝ) : ℂ) (failC) := by
  rw [failSecular_iff]
  norm_num

/-- 【中文】在 `ε = -1/2` 时，左端久期方程成立：残差为 `0`。
[English] At `ε = -1/2`, the left secular equation holds: the residual is
`0`. -/
theorem failSecular_neg_half :
    LCAO.Secular (H (failData (-(1 / 2)))) (S (failData (-(1 / 2))))
      ((-(1 / 2) : ℝ) : ℂ) (failC) := by
  rw [failSecular_iff]
  norm_num

/-- 【中文】在 `ε = -1/2` 时，右端配点本征方程失败：
`ĥ(2) = -2 ≠ -1`。
[English] At `ε = -1/2`, the right sampled eigen-equation fails:
`ĥ(2) = -2 ≠ -1`. -/
theorem failKS_neg_half : ¬ SampledEigen (failData (-(1 / 2))) := by
  rw [failKS_iff]
  norm_num

/-- 【中文】桥前提失效时两侧可区分：存在满足右端配点方程但左端久期方程
失败的模型，也存在满足左端久期方程但右端配点方程失败的模型。两者都由
同一个非线性格拉普拉斯 `squareLap` 给出。
[English] When the bridge premise fails, the two sides are distinguishable:
there is a model satisfying the right sampled equation but not the left
secular equation, and a model satisfying the left secular equation but not
the right sampled equation.  Both use the same nonlinear Laplacian
`squareLap`. -/
theorem BridgeFailureDistinguishes :
    (∃ M : FiniteBasisData, ¬ BridgeLinear M ∧ SampledEigen M ∧
      ¬ LCAO.Secular (H M) (S M) (M.eps : ℂ) M.c) ∧
    (∃ M : FiniteBasisData, ¬ BridgeLinear M ∧
      LCAO.Secular (H M) (S M) (M.eps : ℂ) M.c ∧ ¬ SampledEigen M) := by
  constructor
  · exact ⟨failData (-1), failBridge (-1), failKS_neg_one, failSecular_neg_one⟩
  · exact ⟨failData (-(1 / 2)), failBridge (-(1 / 2)), failSecular_neg_half,
      failKS_neg_half⟩

end ChemRelation
