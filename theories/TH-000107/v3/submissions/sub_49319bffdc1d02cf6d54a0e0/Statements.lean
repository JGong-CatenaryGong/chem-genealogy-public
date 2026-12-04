/-
  Theory TH-000107 — FUND（热力学基本关系 / Fundamental Thermodynamic Relation）
  Statements.lean — 卡片陈述的公开定理接口 / public theorem interface for the card

  【中文】本模块是面向关系分析与人阅读的陈述层，逐条对应 Theory Card：
  1. 全微分恒等式：对简单可压缩平衡体系，$U=U(S,V,n)$ 可微，且
     $$\mathrm{d}U=T\,\mathrm{d}S-p\,\mathrm{d}V+\sum_{i=1}^{C}\mu_i\,\mathrm{d}n_i,$$
     其中 $T=(\partial U/\partial S)_{V,n}$、$-p=(\partial U/\partial V)_{S,n}$、
     $\mu_i=(\partial U/\partial n_i)_{S,V,n_{j\ne i}}$（主定理之一
     `fundamental_relation_differential`；方向形式 `fundamental_relation_directional`）；
  2. 状态函数性与路径无关：由于 $U$ 是状态函数，两个平衡态之间的变化可沿可逆路径积分，
     且积分只依赖端点（`fundamental_relation_path_integral`、
     `fundamental_relation_path_independent`；直线路径推论 `fundamental_relation_segment`）；
  3. 额外功模式：若存在电、磁、表面或重力功，还须加入相应的共轭项，即
     $\mathrm{d}U=T\,\mathrm{d}S-p\,\mathrm{d}V+\sum_i\mu_i\,\mathrm{d}n_i+Y\,\mathrm{d}\xi$
     （`fundamental_relation_extended`）。

  【English】This module is the statement layer for relation analysis and human readers,
  mirroring the Theory Card clause by clause:
  1. the total-differential identity: for a simple compressible equilibrium system,
     $U=U(S,V,n)$ is differentiable and
     $$\mathrm{d}U=T\,\mathrm{d}S-p\,\mathrm{d}V+\sum_{i=1}^{C}\mu_i\,\mathrm{d}n_i,$$
     where $T=(\partial U/\partial S)_{V,n}$, $-p=(\partial U/\partial V)_{S,n}$, and
     $\mu_i=(\partial U/\partial n_i)_{S,V,n_{j\ne i}}$ (main theorem
     `fundamental_relation_differential`; directional form
     `fundamental_relation_directional`);
  2. state-function property and path independence: because $U$ is a state function, a
     change between two equilibrium states can be integrated along a reversible path, and
     the integral depends only on the endpoints (`fundamental_relation_path_integral`,
     `fundamental_relation_path_independent`; straight-path corollary
     `fundamental_relation_segment`);
  3. additional work modes: if electric, magnetic, surface, or gravitational work is
     present, the corresponding conjugate term must be added, i.e.
     $\mathrm{d}U=T\,\mathrm{d}S-p\,\mathrm{d}V+\sum_i\mu_i\,\mathrm{d}n_i+Y\,\mathrm{d}\xi$
     (`fundamental_relation_extended`).
-/
import Proofs

open scoped BigOperators

namespace FUND

/-- 【中文】**全微分恒等式（基本关系）**：设简单可压缩平衡体系的状态函数
$U=U(S,V,n_1,\dots,n_C)$ 在状态点 `x` 处可微。则对任意状态方向 `v`（即
$(dS,dV,dn)$），
$$\mathrm{d}U=T\,\mathrm{d}S-p\,\mathrm{d}V+\sum_{i=1}^{C}\mu_i\,\mathrm{d}n_i,$$
其中 $T=(\partial U/\partial S)_{V,n}$、$-p=(\partial U/\partial V)_{S,n}$、
$\mu_i=(\partial U/\partial n_i)_{S,V,n_{j\ne i}}$。

[English] **Total-differential identity (fundamental relation)**: let the state function
$U=U(S,V,n_1,\dots,n_C)$ of a simple compressible equilibrium system be differentiable at
the state point `x`. Then for every state direction `v` (i.e. $(dS,dV,dn)$),
$$\mathrm{d}U=T\,\mathrm{d}S-p\,\mathrm{d}V+\sum_{i=1}^{C}\mu_i\,\mathrm{d}n_i,$$
where $T=(\partial U/\partial S)_{V,n}$, $-p=(\partial U/\partial V)_{S,n}$, and
$\mu_i=(\partial U/\partial n_i)_{S,V,n_{j\ne i}}$. -/
theorem fundamental_relation_differential {C : ℕ} (U : State C → ℝ) (x : State C)
    (hU : DifferentiableAt ℝ U x) (v : State C) :
    fderiv ℝ U x v = fundamentalOneForm U x v :=
  differential_identity U x hU v

/-- 【中文】**全微分的方向形式**：在 `x` 处可微的 $U$ 沿任意状态方向 `v` 的导数等于
Pfaff 形式：
$$\left.\frac{\mathrm{d}}{\mathrm{d}t}U(x+t v)\right|_{t=0}
=T\,\mathrm{d}S-p\,\mathrm{d}V+\sum_i\mu_i\,\mathrm{d}n_i.$$

[English] **Directional form of the total differential**: for $U$ differentiable at `x`,
the derivative along any state direction `v` equals the Pfaffian form:
$$\left.\frac{\mathrm{d}}{\mathrm{d}t}U(x+t v)\right|_{t=0}
=T\,\mathrm{d}S-p\,\mathrm{d}V+\sum_i\mu_i\,\mathrm{d}n_i.$$ -/
theorem fundamental_relation_directional {C : ℕ} (U : State C → ℝ) (x : State C)
    (hU : DifferentiableAt ℝ U x) (v : State C) :
    HasDerivAt (fun t : ℝ => U (x + t • v)) (fundamentalOneForm U x v) 0 :=
  directional_identity U x hU v

/-- 【中文】**路径积分公式**：设 $\gamma$ 在 $[a,b]$ 上可微、速度为 $\gamma'$，$U$ 沿路径
可微，且 Pfaff 形式沿路径连续。则
$$\int_a^b\left(T\,\mathrm{d}S-p\,\mathrm{d}V+\sum_i\mu_i\,\mathrm{d}n_i\right)
=U(\gamma(b))-U(\gamma(a)).$$
这是“$U$ 是状态函数，两个平衡态之间的变化可沿可逆路径积分”的精确数学内容。

[English] **Path-integral formula**: let $\gamma$ be differentiable on $[a,b]$ with velocity
$\gamma'$, let $U$ be differentiable along the path, and let the Pfaffian form be continuous
along the path. Then
$$\int_a^b\left(T\,\mathrm{d}S-p\,\mathrm{d}V+\sum_i\mu_i\,\mathrm{d}n_i\right)
=U(\gamma(b))-U(\gamma(a)).$$
This is the precise mathematical content of "$U$ is a state function, so a change between
two equilibrium states can be integrated along a reversible path". -/
theorem fundamental_relation_path_integral {C : ℕ} (U : State C → ℝ)
    (γ γ' : ℝ → State C) (a b : ℝ)
    (hU : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ U (γ t))
    (hγ : ∀ t ∈ Set.uIcc a b, HasDerivAt γ (γ' t) t)
    (hcont : ContinuousOn (fun t => fundamentalOneForm U (γ t) (γ' t)) (Set.uIcc a b)) :
    ∫ t in a..b, fundamentalOneForm U (γ t) (γ' t) = U (γ b) - U (γ a) :=
  path_integral_core U γ γ' a b hU hγ hcont

/-- 【中文】**路径无关性（状态函数性）**：两条满足同样正则性假设、端点相同的路径给出
相同的基本形式积分。因此无论实际过程是否可逆，两个平衡态之间的 $U$ 变化可由任意
可微路径（特别地，可逆路径）上的积分得到。

[English] **Path independence (state-function property)**: two paths satisfying the same
regularity hypotheses and sharing endpoints give the same integral of the fundamental form.
Hence, whether or not the actual process is reversible, the change of $U$ between two
equilibrium states is obtained by integrating along any differentiable path (in particular,
a reversible one). -/
theorem fundamental_relation_path_independent {C : ℕ} (U : State C → ℝ)
    (γ₁ γ₁' γ₂ γ₂' : ℝ → State C) (a b : ℝ)
    (hU₁ : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ U (γ₁ t))
    (hγ₁ : ∀ t ∈ Set.uIcc a b, HasDerivAt γ₁ (γ₁' t) t)
    (hc₁ : ContinuousOn (fun t => fundamentalOneForm U (γ₁ t) (γ₁' t)) (Set.uIcc a b))
    (hU₂ : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ U (γ₂ t))
    (hγ₂ : ∀ t ∈ Set.uIcc a b, HasDerivAt γ₂ (γ₂' t) t)
    (hc₂ : ContinuousOn (fun t => fundamentalOneForm U (γ₂ t) (γ₂' t)) (Set.uIcc a b))
    (hstart : γ₁ a = γ₂ a) (hend : γ₁ b = γ₂ b) :
    (∫ t in a..b, fundamentalOneForm U (γ₁ t) (γ₁' t)) =
      ∫ t in a..b, fundamentalOneForm U (γ₂ t) (γ₂' t) :=
  path_independent_core U γ₁ γ₁' γ₂ γ₂' a b hU₁ hγ₁ hc₁ hU₂ hγ₂ hc₂ hstart hend

/-- 【中文】**直线路径推论**：对连接两个平衡态的直线路径 $\gamma(t)=x+t v$
（$t\in[0,1]$），
$$\int_0^1\left(T(x+tv)\,v_S-p(x+tv)\,v_V+\sum_i\mu_i(x+tv)\,v_{n_i}\right)\mathrm{d}t
=U(x+v)-U(x).$$

[English] **Straight-path corollary**: for the straight path $\gamma(t)=x+t v$
($t\in[0,1]$) joining two equilibrium states,
$$\int_0^1\left(T(x+tv)\,v_S-p(x+tv)\,v_V+\sum_i\mu_i(x+tv)\,v_{n_i}\right)\mathrm{d}t
=U(x+v)-U(x).$$ -/
theorem fundamental_relation_segment {C : ℕ} (U : State C → ℝ) (x v : State C)
    (hU : ∀ t ∈ Set.uIcc (0 : ℝ) 1, DifferentiableAt ℝ U (x + t • v))
    (hcont : ContinuousOn (fun t => fundamentalOneForm U (x + t • v) v)
      (Set.uIcc (0 : ℝ) 1)) :
    ∫ t in (0 : ℝ)..1, fundamentalOneForm U (x + t • v) v = U (x + v) - U x :=
  segment_core U x v hU hcont

/-- 【中文】**含额外功模式的基本关系**：设扩展状态函数
$U=U(S,V,n,\xi)$ 在扩展状态 `x` 处可微。则
$$\mathrm{d}U=T\,\mathrm{d}S-p\,\mathrm{d}V+\sum_{i=1}^{C}\mu_i\,\mathrm{d}n_i
+Y\,\mathrm{d}\xi,$$
其中 $Y=(\partial U/\partial\xi)_{S,V,n}$ 是额外功模式（电、磁、表面或重力功）的共轭
广义力。这正是卡片最后一句“若存在电、磁、表面或重力功，还须加入相应的共轭项”的
形式化内容。

[English] **Fundamental relation with an extra work mode**: let the extended state function
$U=U(S,V,n,\xi)$ be differentiable at the extended state `x`. Then
$$\mathrm{d}U=T\,\mathrm{d}S-p\,\mathrm{d}V+\sum_{i=1}^{C}\mu_i\,\mathrm{d}n_i
+Y\,\mathrm{d}\xi,$$
where $Y=(\partial U/\partial\xi)_{S,V,n}$ is the conjugate generalized force of the extra
work mode (electric, magnetic, surface, or gravitational). This is the formal content of the
card's final clause that such work requires additional conjugate terms. -/
theorem fundamental_relation_extended {C : ℕ} (U : ExtendedState C → ℝ) (x : ExtendedState C)
    (hU : DifferentiableAt ℝ U x) (v : ExtendedState C) :
    fderiv ℝ U x v = extendedOneForm U x v :=
  extended_identity U x hU v

end FUND
