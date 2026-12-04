/-
  Theory TH-000107 — FUND（热力学基本关系 / Fundamental Thermodynamic Relation）
  Proofs/Path.lean — 状态函数性与路径积分 / state-function property and path integrals

  【中文】本模块证明卡片中“由于 $U$ 是状态函数，两个平衡态之间的变化可沿可逆路径积分”
  的数学内容：
  * `path_integral_core`：对任意在闭区间 $[a,b]$ 上可微的路径 $\gamma$（其速度记为
    $\gamma'$），若 Pfaff 形式沿路径连续，则
    $$\int_a^b\left(T(\gamma(t))\,\dot S-p(\gamma(t))\,\dot V
    +\sum_i\mu_i(\gamma(t))\,\dot n_i\right)\mathrm{d}t=U(\gamma(b))-U(\gamma(a));$$
  * `path_independent_core`：两条端点相同的此类路径给出相同的积分，即基本形式的线积分
    只依赖端点；
  * `segment_core`：直线路径 $\gamma(t)=x+t v$（$t\in[0,1]$）的特例，
    $\int_0^1$ 的积分等于 $U(x+v)-U(x)$。

  证明主线：对每个 $t$，`HasFDerivAt.comp_hasDerivAt` 给出 $U\circ\gamma$ 的导数，
  `differential_identity` 把该导数改写为 Pfaff 形式，最后用微积分基本定理
  `intervalIntegral.integral_eq_sub_of_hasDerivAt`。可微性假设由卡片给出；路径速度的
  连续性与 Pfaff 形式沿路径的连续性作为显式正则性假设出现（见 report 的
  `premise_gaps`），它们保证区间积分存在。

  【English】This module proves the mathematical content of the card's clause that,
  because $U$ is a state function, a change between two equilibrium states can be
  integrated along a reversible path:
  * `path_integral_core`: for any path $\gamma$ differentiable on the closed interval
    $[a,b]$ (with velocity $\gamma'$), if the Pfaffian form is continuous along the path,
    then
    $$\int_a^b\left(T(\gamma(t))\,\dot S-p(\gamma(t))\,\dot V
    +\sum_i\mu_i(\gamma(t))\,\dot n_i\right)\mathrm{d}t=U(\gamma(b))-U(\gamma(a));$$
  * `path_independent_core`: two such paths with the same endpoints give the same integral,
    i.e. the line integral of the fundamental form depends only on the endpoints;
  * `segment_core`: the straight-path special case $\gamma(t)=x+t v$ ($t\in[0,1]$),
    where the integral equals $U(x+v)-U(x)$.

  Proof outline: for each $t$, `HasFDerivAt.comp_hasDerivAt` gives the derivative of
  $U\circ\gamma$, `differential_identity` rewrites it as the Pfaffian form, and the
  fundamental theorem of calculus `intervalIntegral.integral_eq_sub_of_hasDerivAt` closes
  the goal. Differentiability is supplied by the card; continuity of the path velocity and
  of the Pfaffian form along the path appear as explicit regularity hypotheses (see the
  report's `premise_gaps`), guaranteeing that the interval integral exists.
-/
import Proofs.Core
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped BigOperators
open Set

namespace FUND

/-- 【中文】**基本关系的路径积分**：设 $\gamma$ 在 $[a,b]$ 上可微、速度 $\gamma'$ 给出，
$U$ 沿路径可微，且 Pfaff 形式沿路径连续。则
$$\int_a^b\left(T\,\mathrm{d}S-p\,\mathrm{d}V+\sum_i\mu_i\,\mathrm{d}n_i\right)
=U(\gamma(b))-U(\gamma(a)).$$
证明用链式法则与微积分基本定理；Pfaff 形式被 `differential_identity` 识别为
$U\circ\gamma$ 的导数。

[English] **Path integral of the fundamental relation**: let $\gamma$ be differentiable on
$[a,b]$ with velocity $\gamma'$, let $U$ be differentiable along the path, and let the
Pfaffian form be continuous along the path. Then
$$\int_a^b\left(T\,\mathrm{d}S-p\,\mathrm{d}V+\sum_i\mu_i\,\mathrm{d}n_i\right)
=U(\gamma(b))-U(\gamma(a)).$$
The proof uses the chain rule and the fundamental theorem of calculus; `differential_identity`
identifies the Pfaffian form as the derivative of $U\circ\gamma$. -/
theorem path_integral_core {C : ℕ} (U : State C → ℝ)
    (γ γ' : ℝ → State C) (a b : ℝ)
    (hU : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ U (γ t))
    (hγ : ∀ t ∈ Set.uIcc a b, HasDerivAt γ (γ' t) t)
    (hcont : ContinuousOn (fun t => fundamentalOneForm U (γ t) (γ' t)) (Set.uIcc a b)) :
    ∫ t in a..b, fundamentalOneForm U (γ t) (γ' t) = U (γ b) - U (γ a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => U (γ t)) (f' := fun t => fundamentalOneForm U (γ t) (γ' t)) ?_ ?_
  · intro t ht
    have h1 : HasFDerivAt U (fderiv ℝ U (γ t)) (γ t) := (hU t ht).hasFDerivAt
    have h2 : HasDerivAt (fun s => U (γ s)) (fderiv ℝ U (γ t) (γ' t)) t :=
      h1.comp_hasDerivAt t (hγ t ht)
    rw [differential_identity U (γ t) (hU t ht) (γ' t)] at h2
    exact h2
  · exact hcont.intervalIntegrable

/-- 【中文】**路径无关性（状态函数性）**：设 $\gamma_1,\gamma_2$ 是两条满足同样正则性
假设的路径，且端点相同（$\gamma_1(a)=\gamma_2(a)$、$\gamma_1(b)=\gamma_2(b)$）。则
Pfaff 形式沿两条路径的积分相等：
$$\int_{\gamma_1}\left(T\,\mathrm{d}S-p\,\mathrm{d}V+\sum_i\mu_i\,\mathrm{d}n_i\right)
=\int_{\gamma_2}\left(T\,\mathrm{d}S-p\,\mathrm{d}V+\sum_i\mu_i\,\mathrm{d}n_i\right).$$
这就是“$U$ 是状态函数，两个平衡态之间的变化可沿可逆路径积分”的形式内容：积分只由端点
决定，与具体路径无关。

[English] **Path independence (state-function property)**: let $\gamma_1,\gamma_2$ be two
paths satisfying the same regularity hypotheses with the same endpoints
($\gamma_1(a)=\gamma_2(a)$, $\gamma_1(b)=\gamma_2(b)$). Then the integrals of the Pfaffian
form along the two paths agree:
$$\int_{\gamma_1}\left(T\,\mathrm{d}S-p\,\mathrm{d}V+\sum_i\mu_i\,\mathrm{d}n_i\right)
=\int_{\gamma_2}\left(T\,\mathrm{d}S-p\,\mathrm{d}V+\sum_i\mu_i\,\mathrm{d}n_i\right).$$
This is the formal content of "$U$ is a state function, so a change between two equilibrium
states can be integrated along a reversible path": the integral is determined by the
endpoints alone, independently of the path. -/
theorem path_independent_core {C : ℕ} (U : State C → ℝ)
    (γ₁ γ₁' γ₂ γ₂' : ℝ → State C) (a b : ℝ)
    (hU₁ : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ U (γ₁ t))
    (hγ₁ : ∀ t ∈ Set.uIcc a b, HasDerivAt γ₁ (γ₁' t) t)
    (hc₁ : ContinuousOn (fun t => fundamentalOneForm U (γ₁ t) (γ₁' t)) (Set.uIcc a b))
    (hU₂ : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ U (γ₂ t))
    (hγ₂ : ∀ t ∈ Set.uIcc a b, HasDerivAt γ₂ (γ₂' t) t)
    (hc₂ : ContinuousOn (fun t => fundamentalOneForm U (γ₂ t) (γ₂' t)) (Set.uIcc a b))
    (hstart : γ₁ a = γ₂ a) (hend : γ₁ b = γ₂ b) :
    (∫ t in a..b, fundamentalOneForm U (γ₁ t) (γ₁' t)) =
      ∫ t in a..b, fundamentalOneForm U (γ₂ t) (γ₂' t) := by
  rw [path_integral_core U γ₁ γ₁' a b hU₁ hγ₁ hc₁,
      path_integral_core U γ₂ γ₂' a b hU₂ hγ₂ hc₂, hstart, hend]

/-- 【中文】**直线路径的基本关系积分**：对 $t\in[0,1]$ 取 $\gamma(t)=x+t v$，则
$$\int_0^1\left(T(x+tv)\,v_S-p(x+tv)\,v_V+\sum_i\mu_i(x+tv)\,v_{n_i}\right)\mathrm{d}t
=U(x+v)-U(x).$$
这是把“沿可逆路径积分”具体化为连接两个平衡态的直线路径的推论。

[English] **Fundamental-relation integral along a straight path**: for $t\in[0,1]$ take
$\gamma(t)=x+t v$; then
$$\int_0^1\left(T(x+tv)\,v_S-p(x+tv)\,v_V+\sum_i\mu_i(x+tv)\,v_{n_i}\right)\mathrm{d}t
=U(x+v)-U(x).$$
This specializes "integrate along a reversible path" to the straight segment joining two
equilibrium states. -/
theorem segment_core {C : ℕ} (U : State C → ℝ) (x v : State C)
    (hU : ∀ t ∈ Set.uIcc (0 : ℝ) 1, DifferentiableAt ℝ U (x + t • v))
    (hcont : ContinuousOn (fun t => fundamentalOneForm U (x + t • v) v)
      (Set.uIcc (0 : ℝ) 1)) :
    ∫ t in (0 : ℝ)..1, fundamentalOneForm U (x + t • v) v = U (x + v) - U x := by
  have hγ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => x + s • v) v t := by
    intro t _
    have hid : HasDerivAt (fun s : ℝ => s) (1 : ℝ) t := hasDerivAt_id' t
    have h1 : HasDerivAt (fun s : ℝ => s • v) v t := by
      simpa using HasDerivAt.smul_const hid v
    simpa using HasDerivAt.const_add x h1
  have h := path_integral_core U (fun s => x + s • v) (fun _ => v) 0 1 hU hγ hcont
  simpa using h

end FUND
