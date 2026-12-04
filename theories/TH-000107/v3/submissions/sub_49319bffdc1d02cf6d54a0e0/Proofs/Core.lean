/-
  Theory TH-000107 — FUND（热力学基本关系 / Fundamental Thermodynamic Relation）
  Proofs/Core.lean — 共轭变量的线性代数与全微分恒等式 /
  linear algebra of the conjugate variables and the total-differential identity

  【中文】本模块证明基本关系的核心代数内容：
  * `clm_pi_apply`：有限维坐标空间上的连续线性泛函由其坐标基值给出；
  * `clm_state_decompose`：任意连续线性泛函 $L$ 在状态方向 $v=(dS,dV,dn)$ 上满足
    $$L(v)=L(1,0,0)\,dS+L(0,1,0)\,dV+\sum_i L(0,0,\mathrm{e}_i)\,dn_i,$$
    这是把 $dU$ 按 $S$、$V$、$n_i$ 分解的核心线性代数；
  * `differential_identity`：令 $L=\mathrm{d}U$ 并代入 $T$、$-p$、$\mu_i$ 的定义，得到
    $dU=T\,dS-p\,dV+\sum_i\mu_i\,dn_i$；
  * `directional_identity`：对任意状态方向 $v$，$t\mapsto U(x+t v)$ 在 $0$ 处的导数
    等于 Pfaff 形式，直接表达“全微分”；
  * `extended_identity`：加入一个额外功模式后出现共轭项 $Y\,d\xi$。

  证明只使用 Fréchet 导数的线性性（`map_add`、`map_smul`、`map_sum`）、乘积空间的
  分量投影、Pi 类型的基分解 `Finset.univ_sum_single` 与环运算；没有使用任何物理假设
  或自定义公理。`_hU` 是卡片声明的连续可微性假设，它在微分恒等式中只作为陈述条件
  保留，在 `directional_identity` 与路径积分定理中实际用于链式法则。

  【English】This module proves the core algebraic content of the fundamental relation:
  * `clm_pi_apply`: a continuous linear functional on a finite coordinate space is
    determined by its values on the coordinate basis;
  * `clm_state_decompose`: any continuous linear functional $L$ on the state direction
    $v=(dS,dV,dn)$ satisfies
    $$L(v)=L(1,0,0)\,dS+L(0,1,0)\,dV+\sum_i L(0,0,\mathrm{e}_i)\,dn_i,$$
    the core linear algebra decomposing $dU$ into $S$, $V$, and $n_i$ components;
  * `differential_identity`: taking $L=\mathrm{d}U$ and substituting the definitions of
    $T$, $-p$, and $\mu_i$ gives $dU=T\,dS-p\,dV+\sum_i\mu_i\,dn_i$;
  * `directional_identity`: along any state direction $v$, the derivative at $0$ of
    $t\mapsto U(x+t v)$ equals the Pfaffian form, the direct meaning of "total differential";
  * `extended_identity`: with one extra work mode, the conjugate term $Y\,d\xi$ appears.

  The proofs use only linearity of the Fréchet derivative (`map_add`, `map_smul`,
  `map_sum`), product-space projections, the Pi basis decomposition
  `Finset.univ_sum_single`, and ring arithmetic; no physical assumption or custom axiom is
  used. `_hU` is the card's continuous-differentiability hypothesis: it is kept as a
  statement condition in the differential identity, while `directional_identity` and the
  path-integral theorem use it through the chain rule.
-/
import Definitions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

namespace FUND

/-- 【中文】有限维坐标空间上的连续线性泛函由其在坐标基向量上的取值给出：
$$\varphi(w)=\sum_i w_i\,\varphi(\mathrm{e}_i).$$
证明用 `Finset.univ_sum_single` 把 $w$ 展开为 $\sum_i w_i\mathrm{e}_i$，再用线性性
`map_sum`、`map_smul`；不是定义展开。

[English] A continuous linear functional on a finite coordinate space is determined by its
values on the coordinate basis vectors:
$$\varphi(w)=\sum_i w_i\,\varphi(\mathrm{e}_i).$$
The proof expands $w$ as $\sum_i w_i\mathrm{e}_i$ with `Finset.univ_sum_single` and applies
linearity (`map_sum`, `map_smul`); it is not a definitional unfolding. -/
theorem clm_pi_apply {C : ℕ} (φ : (Fin C → ℝ) →L[ℝ] ℝ) (w : Fin C → ℝ) :
    φ w = ∑ i, w i * φ (Pi.single i (1 : ℝ)) := by
  conv_lhs => rw [← Finset.univ_sum_single w]
  rw [map_sum]
  have h : ∀ i, φ (Pi.single i (w i)) = w i * φ (Pi.single i (1 : ℝ)) := by
    intro i
    have hs : Pi.single i (w i) = w i • Pi.single i (1 : ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hs, map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun i _ => h i)]

/-- 【中文】任意连续线性泛函 $L$ 在状态方向 $v$ 上的分量分解：
$$L(v)=L(1,0,0)\,dS+L(0,1,0)\,dV+\sum_i L(0,0,\mathrm{e}_i)\,dn_i.$$
证明把 $v$ 拆成熵、体积、物质的量三块（`Prod.ext`），对每一块用 `map_add` 与
`map_smul`，物质的量块用 `clm_pi_apply`；结论不出现在任何假设中。

[English] Component decomposition of any continuous linear functional $L$ on the state
direction $v$:
$$L(v)=L(1,0,0)\,dS+L(0,1,0)\,dV+\sum_i L(0,0,\mathrm{e}_i)\,dn_i.$$
The proof splits $v$ into entropy, volume, and amount blocks (`Prod.ext`), uses `map_add`
and `map_smul` on each block, and `clm_pi_apply` for the amount block; the conclusion does
not occur in any hypothesis. -/
theorem clm_state_decompose {C : ℕ} (L : State C →L[ℝ] ℝ) (v : State C) :
    L v = L ((1 : ℝ), (0 : ℝ), (0 : Fin C → ℝ)) * v.1 +
      L ((0 : ℝ), (1 : ℝ), (0 : Fin C → ℝ)) * v.2.1 +
      ∑ i, v.2.2 i * L ((0 : ℝ), (0 : ℝ), Pi.single i (1 : ℝ)) := by
  have hS : L ((v.1, (0 : ℝ), (0 : Fin C → ℝ)) : State C) =
      v.1 * L ((1 : ℝ), (0 : ℝ), (0 : Fin C → ℝ)) := by
    rw [show ((v.1, (0 : ℝ), (0 : Fin C → ℝ)) : State C) =
        v.1 • ((1 : ℝ), (0 : ℝ), (0 : Fin C → ℝ)) from by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp
      · simp
      · simp]
    rw [map_smul, smul_eq_mul]
  have hV : L (((0 : ℝ), v.2.1, (0 : Fin C → ℝ)) : State C) =
      v.2.1 * L ((0 : ℝ), (1 : ℝ), (0 : Fin C → ℝ)) := by
    rw [show (((0 : ℝ), v.2.1, (0 : Fin C → ℝ)) : State C) =
        v.2.1 • ((0 : ℝ), (1 : ℝ), (0 : Fin C → ℝ)) from by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp
      · simp
      · simp]
    rw [map_smul, smul_eq_mul]
  have hN : L (((0 : ℝ), (0 : ℝ), v.2.2) : State C) =
      ∑ i, v.2.2 i * L ((0 : ℝ), (0 : ℝ), Pi.single i (1 : ℝ)) := by
    let incl : (Fin C → ℝ) →L[ℝ] State C :=
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × (Fin C → ℝ))).comp
        (ContinuousLinearMap.inr ℝ ℝ (Fin C → ℝ))
    have h := clm_pi_apply (L.comp incl) v.2.2
    simpa [incl] using h
  have hsplit : v = ((v.1, (0 : ℝ), (0 : Fin C → ℝ)) : State C) +
      ((0 : ℝ), v.2.1, (0 : Fin C → ℝ)) + ((0 : ℝ), (0 : ℝ), v.2.2) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp
    · simp
  conv_lhs => rw [hsplit]
  rw [map_add, map_add, hS, hV, hN]
  ring

/-- 【中文】**全微分恒等式**：设 $U=U(S,V,n)$ 在 `x` 处可微，则
$$\mathrm{d}U=T\,\mathrm{d}S-p\,\mathrm{d}V+\sum_{i=1}^{C}\mu_i\,\mathrm{d}n_i,$$
其中 $T$、$p$、$\mu_i$ 按卡片取 $U$ 的相应偏导数。这里 `fderiv ℝ U x v` 就是 $U$ 在
`x` 处沿方向 `v` 的微分。

定理的陈述保留卡片要求的可微性假设 `_hU`；恒等式本身由 `clm_state_decompose` 的线性
代数得到，可微性在 `directional_identity` 与路径积分定理中用于链式法则。

[English] **Total-differential identity**: if $U=U(S,V,n)$ is differentiable at `x`, then
$$\mathrm{d}U=T\,\mathrm{d}S-p\,\mathrm{d}V+\sum_{i=1}^{C}\mu_i\,\mathrm{d}n_i,$$
where $T$, $p$, and $\mu_i$ are the corresponding partial derivatives of $U$ as defined by
the card. Here `fderiv ℝ U x v` is the differential of $U$ at `x` along the direction `v`.

The statement keeps the differentiability hypothesis `_hU` required by the card; the identity
itself follows from the linear algebra of `clm_state_decompose`, and differentiability is
used through the chain rule in `directional_identity` and the path-integral theorem. -/
theorem differential_identity {C : ℕ} (U : State C → ℝ) (x : State C)
    (_hU : DifferentiableAt ℝ U x) (v : State C) :
    fderiv ℝ U x v = fundamentalOneForm U x v := by
  rw [clm_state_decompose (fderiv ℝ U x) v]
  simp [fundamentalOneForm, temperature, pressure, chemicalPotential, mul_comm]

/-- 【中文】**方向形式的基本关系**：设 $U$ 在 `x` 处可微。则对任意状态方向 `v`，
$t\mapsto U(x+t v)$ 在 $0$ 处的导数等于 Pfaff 形式：
$$\left.\frac{\mathrm{d}}{\mathrm{d}t}U(x+t v)\right|_{t=0}=T\,\mathrm{d}S-p\,\mathrm{d}V
+\sum_i\mu_i\,\mathrm{d}n_i.$$
证明用 `HasFDerivAt.comp_hasDerivAt` 的链式法则，再用 `differential_identity` 识别
导数；可微性假设在这里被实际使用。

[English] **Directional form of the fundamental relation**: let $U$ be differentiable at
`x`. Then for every state direction `v`, the derivative at $0$ of $t\mapsto U(x+t v)$
equals the Pfaffian form:
$$\left.\frac{\mathrm{d}}{\mathrm{d}t}U(x+t v)\right|_{t=0}=T\,\mathrm{d}S-p\,\mathrm{d}V
+\sum_i\mu_i\,\mathrm{d}n_i.$$
The proof uses the chain rule `HasFDerivAt.comp_hasDerivAt` and then identifies the
derivative through `differential_identity`; the differentiability hypothesis is genuinely
used here. -/
theorem directional_identity {C : ℕ} (U : State C → ℝ) (x : State C)
    (hU : DifferentiableAt ℝ U x) (v : State C) :
    HasDerivAt (fun t : ℝ => U (x + t • v)) (fundamentalOneForm U x v) 0 := by
  have hpath : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      have hid : HasDerivAt (fun t : ℝ => t) (1 : ℝ) 0 := hasDerivAt_id' 0
      simpa using HasDerivAt.smul_const hid v
    simpa using HasDerivAt.const_add x h1
  have hF : HasFDerivAt U (fderiv ℝ U x) (x + (0 : ℝ) • v) := by
    simpa using hU.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => U (x + t • v)) (fderiv ℝ U x v) 0 :=
    hF.comp_hasDerivAt 0 hpath
  rw [differential_identity U x hU v] at h2
  simpa [fundamentalOneForm] using h2

/-- 【中文】**含额外功模式的基本关系**：设 $U=U(S,V,n,\xi)$ 在扩展状态 `x` 处可微。
则
$$\mathrm{d}U=T\,\mathrm{d}S-p\,\mathrm{d}V+\sum_{i=1}^{C}\mu_i\,\mathrm{d}n_i
+Y\,\mathrm{d}\xi,$$
其中 $Y=(\partial U/\partial\xi)_{S,V,n}$ 是额外功模式的共轭广义力。这正是卡片
“若存在电、磁、表面或重力功，还须加入相应的共轭项”的形式化内容。

[English] **Fundamental relation with an extra work mode**: let $U=U(S,V,n,\xi)$ be
differentiable at the extended state `x`. Then
$$\mathrm{d}U=T\,\mathrm{d}S-p\,\mathrm{d}V+\sum_{i=1}^{C}\mu_i\,\mathrm{d}n_i
+Y\,\mathrm{d}\xi,$$
where $Y=(\partial U/\partial\xi)_{S,V,n}$ is the conjugate generalized force of the extra
work mode. This is the formal content of the card's clause that electric, magnetic,
surface, or gravitational work requires additional conjugate terms. -/
theorem extended_identity {C : ℕ} (U : ExtendedState C → ℝ) (x : ExtendedState C)
    (_hU : DifferentiableAt ℝ U x) (v : ExtendedState C) :
    fderiv ℝ U x v = extendedOneForm U x v := by
  let L : ExtendedState C →L[ℝ] ℝ := fderiv ℝ U x
  let Lstd : State C →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inl ℝ (State C) ℝ)
  let Lwork : ℝ →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inr ℝ (State C) ℝ)
  have hsplit : v = (v.1, (0 : ℝ)) + ((0 : State C), v.2) := by
    refine Prod.ext ?_ ?_
    · simp
    · simp
  have h1 : L (v.1, (0 : ℝ)) = Lstd v.1 := rfl
  have h2 : L ((0 : State C), v.2) = Lwork v.2 := rfl
  have hwork : Lwork v.2 = v.2 * Lwork 1 := by
    simpa [smul_eq_mul] using (map_smul Lwork v.2 (1 : ℝ))
  have hstd := clm_state_decompose Lstd v.1
  have hTe : Lstd ((1 : ℝ), (0 : ℝ), (0 : Fin C → ℝ)) = extendedTemperature U x := rfl
  have hPe : Lstd ((0 : ℝ), (1 : ℝ), (0 : Fin C → ℝ)) = - extendedPressure U x := by
    simp [extendedPressure, Lstd, L]
  have hMe : ∀ i, Lstd ((0 : ℝ), (0 : ℝ), Pi.single i (1 : ℝ)) =
      extendedChemicalPotential U x i := fun i => rfl
  have hWe : Lwork 1 = workModeDerivative U x := rfl
  conv_lhs => rw [hsplit]
  rw [map_add, h1, h2, hwork, hstd, hTe, hPe, hWe]
  simp only [hMe, extendedOneForm]
  rw [Finset.sum_congr rfl (fun i _ =>
    mul_comm (v.1.2.2 i) (extendedChemicalPotential U x i))]
  ring

end FUND
