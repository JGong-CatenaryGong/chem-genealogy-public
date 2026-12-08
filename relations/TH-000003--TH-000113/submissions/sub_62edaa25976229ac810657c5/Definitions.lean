/-
  Definitions.lean — ChemRelation 桥前提与符号映射
  TH-000003 (Eyring 过渡态理论) ⟷ TH-000113 (热力学稳定性与响应凸性)
  kernel-1.0.0 / leanprover/lean4:v4.36.0

  中文：本文件只放"桥"的载体：候选空间、桥前提、以及两侧符号的映射。
        桥前提全部作为显式 `Prop` 值定义，证明层必须把它们作为假设引入，
        不允许把它们偷放进定义（例如把 $K$ 写成 $\exp(-\Delta G^\ddagger/k_BT)$ 的旁路）。
  英文：This file only carries the bridge: the candidate space, the bridge premises (all as explicit
        `Prop`-valued definitions), and the symbol mappings between the two interfaces. The proof
        layer must take the bridge premises as hypotheses; none of them is smuggled into a definition.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 0

namespace ChemRelation

open ChemLean.Kernel Filter
open scoped Topology

noncomputable section

/-! ## 候选空间 / Candidate space

候选空间 $\mathcal{C}$：同一个内核 `ThermoState`（正 $T$、正 $V$、正 $P$，固定组成）上给定的
一个 Eyring 参数元组 `M` 与一个定容/定压响应数据元组 `(S, vol)`。左右两侧所有声明都在
这同一个 `ThermoState` 上求值，因此左侧速率只依赖 `(T, ΔG‡, κ, k_B, h)`，右侧响应只依赖
`(T, V, P, S, vol)`，两者通过"活化 Gibbs 能 $\Delta G^\ddagger$ 与响应函数取自同一状态"耦合。

候选空间 C: one Eyring parameter tuple `M` together with one response data tuple `(S, vol)` on the
same kernel `ThermoState` (positive T, V, P, fixed composition). Every declaration of both sides is
evaluated on this shared state, so the left rate depends only on `(T, ΔG‡, κ, k_B, h)` and the right
responses only on `(T, V, P, S, vol)`; the two are coupled by "ΔG‡ and the response functions are
taken at the same state". -/

/-- 候选空间中的一点：同一 `ThermoState` 上的 Eyring 模型与响应数据。
    A point of the candidate space: an Eyring model and response data on one `ThermoState`. -/
structure Candidate where
  /-- 共享的内核热力学状态 / the shared kernel thermodynamic state. -/
  state : ThermoState
  /-- Eyring 模型（其温度必须与状态温度一致，见 `state_matches`）；the same as the left model. -/
  model : ChemLean.Theory.Eyring.EyringModel
  /-- 熵的第二自变量函数 $S(t, v)$ / entropy as $S(t,v)$. -/
  entropy : ℝ → ℝ → ℝ
  /-- 体积坐标函数 $V(t, p)$ / volume chart $V(t,p)$. -/
  volume : ℝ → ℝ → ℝ
  /-- 状态温度一致性 $T_{\text{eyring}} = T_{\text{state}}$（temperature agreement）. -/
  state_matches : model.T = state.T

/-! ## 符号映射 / Symbol mappings -/

/-- **映射 `kB`**：左侧 kernel 物理常数 `constants.kB` 即右侧 SI 玻尔兹曼常数（同一内核 `PhysicalConstants`）。
    **Mapping `kB`**: the left kernel constant `constants.kB` is the same SI Boltzmann constant as the
    shared kernel `PhysicalConstants` (both sides import `ChemLean.Kernel.Thermo`). -/
def map_kB (c : Candidate) : ℝ := c.model.constants.kB

/-- **映射 `T`**：左侧温度 `model.T` 与右侧状态温度 `state.T` 经 `state_matches` 对齐。
    **Mapping `T`**: left `model.T` aligned with right `state.T` through `state_matches`. -/
def map_T (c : Candidate) : ℝ := c.model.T

/-- **映射 `ΔG‡` → `G(T,V)`**：左侧 `model.deltaG` 槽在桥前提 B2 下与状态吉布斯函数
    $F(T,V)+TV$ 取值相同；这不是定义等同，而是由 `bridge_deltaG_from_state` 给出的条件对齐。
    **Mapping `ΔG‡` → `G(T,V)`**: the left activation slot is conditionally aligned with the state
    Gibbs value $F(T,V)+TV$ by `bridge_deltaG_from_state`; it is not a definitional identity. -/
def map_deltaG_to_state (c : Candidate) (F : ℝ → ℝ → ℝ) : ℝ := F c.state.T c.state.V + c.state.T * c.state.V

/-- **映射 `S`**：右侧熵函数 `S(t,v)` 与左侧模型共享同一状态温度 `model.T`。
    **Mapping `S`**: the right entropy `S(t,v)` is evaluated at the shared temperature `model.T`. -/
def map_entropy (c : Candidate) (t : ℝ) : ℝ := c.entropy t c.state.V

/-- **映射 `κ` (右侧 κ_T ↔ 左侧 κ 透射系数)**：两者**不作等同映射**，这是本关系的可区分点；
    仅记录同名冲突以便审查拒绝把 `κ_T` 与透射系数 `κ` 混用。
    **Mapping `κ`**: the right isothermal compressibility `STAB.kappa` and the left transmission
    coefficient `EyringModel.kappa` are **deliberately not identified**; this is the distinguishability
    point of the relation. Recorded only so that reviewers reject conflating them. -/
def map_kappaRight (c : Candidate) : ℝ := STAB.kappa c.state c.volume

/-! ## 桥前提 / Bridge premises -/

/-- **桥 B1（同一状态活化能标度）**：右侧在共享状态处的 $k_B T>0$ 与左侧活化因子标度一致，
    即左右两侧都在同一 `ThermoState` 温度上求值。
    **Bridge B1 (shared activation scale)**: both sides evaluate at the same kernel
    `ThermoState` temperature, so the scale $k_B T>0$ is shared. -/
def bridge_state_scale (c : Candidate) : Prop :=
  0 < map_kB c * map_T c ∧ map_T c = c.state.T

/-- **桥 B2（单一平衡态：ΔG‡ 由状态吉布斯函数读出）**：存在 $F : ℝ→ℝ→ℝ$，使
    右侧 $S(t,v) = -\,\partial_t F(t,v)$ 在状态邻域成立（与右方 `entropy_law` 相同），且
    $\Delta G^\ddagger = F(T,V) + T\,V$（即状态处的 $G = F + PV$，由 $T\,V = PV$ 在 $P=1$ 标度下给出）。
    这把"活化量"与"响应量"绑定到同一势函数，是任何跨越两侧的非平凡关系的必要桥。
    **Bridge B2 (single equilibrium state)**: there is $F(t,v)$ whose $t$-derivative equals $-S$ near the
    state (as in the right `entropy_law`), and $\Delta G^\ddagger = F(T,V) + T\,V$ (the state Gibbs energy
    under the $P = 1$ scale $T\,V = PV$). This binds the activation quantity to the same potential that
    generates the response functions — a necessary bridge for any nontrivial cross-side relation. -/
def bridge_deltaG_from_state (c : Candidate) (F : ℝ → ℝ → ℝ) : Prop :=
  (∀ᶠ t in 𝓝 c.state.T, -deriv (fun u => F u c.state.V) t = c.entropy t c.state.V)
    ∧ c.model.deltaG = F c.state.T c.state.V + c.state.T * c.state.V

end

end ChemRelation
