/-
  Theory TH-000107 — FUND（热力学基本关系 / Fundamental Thermodynamic Relation）
  Theory.lean — 形式化工件的根模块 / root module of the formalization artifact

  【中文】热力学基本关系把内能表示为熵、体积和各组元物质的量的可微状态函数
  $U=U(S,V,n_1,\dots,n_C)$。其全微分定义温度、压力和化学势：
  $$\mathrm{d}U=T\,\mathrm{d}S-p\,\mathrm{d}V+\sum_{i=1}^{C}\mu_i\,\mathrm{d}n_i,\qquad
  T=\left(\frac{\partial U}{\partial S}\right)_{V,n},\quad
  -p=\left(\frac{\partial U}{\partial V}\right)_{S,n},\quad
  \mu_i=\left(\frac{\partial U}{\partial n_i}\right)_{S,V,n_{j\ne i}},$$
  并构成热力学恒等式与平衡条件的共同出发点。由于 $U$ 是状态函数，两个平衡态之间的变化
  可沿可逆路径积分，即使实际过程不可逆；若存在电、磁、表面或重力功，还须加入相应的
  共轭项。

  本工件的模块布局：
  * `Definitions` — 状态空间 `State C`、扩展状态 `ExtendedState C`、共轭变量
    `temperature` / `pressure` / `chemicalPotential`、Pfaff 形式
    `fundamentalOneForm`、额外功模式的共轭力 `workModeDerivative` 与
    `extendedOneForm`，以及复用 kernel 的单位约定 `stateConvention`；
  * `Proofs.Core` — `clm_pi_apply`、`clm_state_decompose` 两条线性代数引理，以及
    `differential_identity`（全微分）、`directional_identity`（方向导数）与
    `extended_identity`（额外共轭项）；
  * `Proofs.Path` — `path_integral_core`（基本形式的路径积分等于端点势差）、
    `path_independent_core`（路径无关性）与 `segment_core`（直线路径推论）；
  * `Proofs.Checks` — 具体数值见证：线性模型 $U=2S-3V+5n$ 给出 $T=2$、$p=3$、$\mu=5$
    与 $\mathrm{d}U=11$；扩展模型给出 $Y=7$；去掉共轭项会改变数值；
  * `Proofs` — 证明模块汇总；
  * `Statements` — 公开陈述层：全微分恒等式、方向形式、路径积分、路径无关性与
    含额外功模式的扩展关系（主定理 `fundamental_relation_path_integral`）。

  范围说明：卡片中的“可逆路径”与“不可逆过程”属于物理诠释；本工件形式化的是其数学
  核心——基本形式的线积分只依赖端点。路径的正则性（可微性与 Pfaff 形式沿路径连续）
  作为显式假设给出，并记入 report 的 `premise_gaps`。共享 kernel 目前没有把热力学势
  当作自然变量函数的接口（`ChemLean.Kernel.Thermo` 只有逐点 `ThermoState`），因此本
  工件使用局部 provisional 定义，并登记 kernel gap `KG-5`。

  【English】The fundamental thermodynamic relation expresses internal energy as a
  differentiable state function of entropy, volume, and amounts of matter,
  $U=U(S,V,n_1,\dots,n_C)$. Its total differential defines temperature, pressure, and
  chemical potentials:
  $$\mathrm{d}U=T\,\mathrm{d}S-p\,\mathrm{d}V+\sum_{i=1}^{C}\mu_i\,\mathrm{d}n_i,\qquad
  T=\left(\frac{\partial U}{\partial S}\right)_{V,n},\quad
  -p=\left(\frac{\partial U}{\partial V}\right)_{S,n},\quad
  \mu_i=\left(\frac{\partial U}{\partial n_i}\right)_{S,V,n_{j\ne i}},$$
  and supplies the common starting point for thermodynamic identities and equilibrium
  conditions. Because $U$ is a state function, a change between equilibrium states can be
  integrated along a reversible path even when the actual process is irreversible; if
  electric, magnetic, surface, or gravitational work is present, additional conjugate terms
  must be included.

  Module layout of this artifact:
  * `Definitions` — the state space `State C`, extended state `ExtendedState C`, conjugate
    variables `temperature` / `pressure` / `chemicalPotential`, the Pfaffian form
    `fundamentalOneForm`, the extra-work conjugate force `workModeDerivative` and
    `extendedOneForm`, and the kernel-reused convention `stateConvention`;
  * `Proofs.Core` — the linear-algebra lemmas `clm_pi_apply` and `clm_state_decompose`,
    together with `differential_identity` (total differential),
    `directional_identity` (directional derivative), and `extended_identity` (additional
    conjugate term);
  * `Proofs.Path` — `path_integral_core` (the path integral of the fundamental form equals
    the endpoint potential difference), `path_independent_core` (path independence), and
    `segment_core` (straight-path corollary);
  * `Proofs.Checks` — concrete numerical witnesses: the linear model $U=2S-3V+5n$ gives
    $T=2$, $p=3$, $\mu=5$, and $\mathrm{d}U=11$; the extended model gives $Y=7$; dropping a
    conjugate term changes the value;
  * `Proofs` — aggregator of the proof modules;
  * `Statements` — the public statement layer: the total-differential identity, its
    directional form, path integrals, path independence, and the extended relation with an
    extra work mode (primary theorem `fundamental_relation_path_integral`).

  Scope notes: the card's "reversible path" and "irreversible process" are physical
  interpretations; this artifact formalizes their mathematical core — the line integral of
  the fundamental form depends only on the endpoints. Regularity of the path
  (differentiability and continuity of the Pfaffian form along it) is an explicit
  hypothesis recorded in the report's `premise_gaps`. The shared kernel currently has no
  interface for a thermodynamic potential as a function of its natural variables
  (`ChemLean.Kernel.Thermo` only provides the pointwise `ThermoState`), so this artifact
  uses local provisional definitions and registers kernel gap `KG-5`.
-/
import Statements
