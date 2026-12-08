/-
  Relation artifact — TH-000025 (Einstein A/B Coefficient Detailed-Balance
  Relation) versus TH-000035 (Quantum Yield).

  This module fixes the candidate space, the symbol mapping and the explicit
  bridge premises used by `Proofs.lean` and `Statements.lean`.

  Candidate space (see `report.json` for the full bilingual description):

  * a two-level system with positive degeneracies `g1`, `g2` and positive
    Einstein coefficients `B12` (absorption), `B21` (stimulated emission);
  * one common radiation spectral energy density `rho > 0`;
  * a two-channel first-order network `N : QuantumYield.ParallelDecayNetwork
    Bool` whose channels are
      - `true`  : absorption, rate `k_up   = g1 * B12 * rho`,
      - `false` : stimulated emission, rate `k_down = g2 * B21 * rho`,
    which is exactly the right theory's `ParallelDecayNetwork` instantiated on
    two channels.

  The Einstein coefficients are *not* identified with the quantum yields.
  The bridge only identifies the degeneracy-weighted *rates* with the
  right-theory channel rates; the quantum yields are then the rate fractions
  `Phi_i = k_i / (k_up + k_down)` of the right theory.

  Bridge premises (桥前提), kept explicit rather than hidden:

  * B1 `IsEinsteinChannelNetwork` — channel rates.  The absorption channel rate
    is `g1 * B12 * rho` and the stimulated-emission channel rate is
    `g2 * B21 * rho`, both first order in the same radiation spectral energy
    density `rho`.  This is the substantive modelling bridge; it is an explicit
    hypothesis of the main theorem and its formal counterpart is
    `P.network` / `P.network_isEinsteinChannelNetwork`.
  * B2 `BridgePremises.rho_pos` — one common positive radiation density in a
    coherent unit convention; `rho` cancels from every quantum yield.
  * B3 `BridgePremises.g1_pos` … `B21_pos` — positive degeneracies and positive
    B coefficients.  The positivity of the B coefficients is stronger than the
    left card (which allows any real B) and is needed for the right theory's
    nonnegative-rate and positive-total hypotheses.
  * B4 two-channel scope — only the absorption and stimulated-emission channels
    are included; spontaneous emission `A21`, nonradiative decay, reversible
    steps and bimolecular quenching are outside the candidate space.

  关系工件 —— TH-000025（Einstein 系数细平衡关系）与 TH-000035（量子产率）。

  本模块固定候选空间、符号映射与显式桥前提：

  * 两能级系统，简并度 `g1`、`g2` 为正，Einstein 系数 `B12`（吸收）、
    `B21`（受激发射）为正；
  * 单一的正辐射谱能量密度 `rho > 0`；
  * 两通道一阶网络 `N : QuantumYield.ParallelDecayNetwork Bool`，通道为
    吸收（`true`，速率 `g1 * B12 * rho`）与受激发射（`false`，速率
    `g2 * B21 * rho`），即右理论的 `ParallelDecayNetwork` 在两通道上的实例。

  Einstein 系数**不**等同于量子产率；桥只把带简并度权重的速率与右理论通道
  速率等同，量子产率仍是右理论定义的速率分数 `Phi_i = k_i / (k_up + k_down)`。

  桥前提显式给出而不隐藏：

  * B1 `IsEinsteinChannelNetwork` —— 通道速率：吸收通道速率为 `g1 * B12 * rho`，
    受激发射通道速率为 `g2 * B21 * rho`，二者对同一辐射谱能量密度 `rho` 一阶。
    这是实质性建模桥，是主定理的显式假设，其形式对应为 `P.network` 与
    `P.network_isEinsteinChannelNetwork`。
  * B2 `BridgePremises.rho_pos` —— 同一相干单位约定下的正辐射密度；`rho` 在
    所有量子产率中消去。
  * B3 `BridgePremises.g1_pos` … `B21_pos` —— 正简并度与正 B 系数。B 系数正性
    强于左卡片（左卡片允许任意实 B），是右理论非负速率与总速率正性所需。
  * B4 两通道范围 —— 只含吸收与受激发射通道；自发辐射 `A21`、无辐射衰变、
    可逆步骤与双分子猝灭不在候选空间内。
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace ChemRelation

/-! ## Bridge premises -/

/-- Unit and reference convention of the bridge rate mapping, recorded with the
    shared kernel type `ChemLean.Kernel.QuantityConvention`: B coefficients in
    the same radiation convention, one common positive spectral energy density
    `rho`, and first-order channel rates in one coherent inverse-time unit.  No
    equilibrium state or numerical unit conversion is asserted.

    桥速率映射的单位与参考约定，用共享 kernel 类型
    `ChemLean.Kernel.QuantityConvention` 记录：B 系数取同一辐射约定，公共正
    谱能量密度 `rho`，一阶通道速率取同一相干逆时间单位。不声称平衡态或数值
    单位换算。 -/
def bridgeConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "k_up = g1 * B12 * rho; k_down = g2 * B21 * rho"
  unit := "first-order rate (s^-1); B in m^3 J^-1 s^-2; rho in J m^-3 s"
  reference := "one common radiation spectral energy density rho; no equilibrium state used"

/-- The explicit bridge data: two level degeneracies, two Einstein B
    coefficients and one common radiation spectral energy density, all strictly
    positive.  Every field is an ordinary structure field with a projection, so
    no premise is hidden inside a typeclass or a fixed model.

    显式桥数据：两个能级简并度、两个 Einstein B 系数与一个公共辐射谱能量
    密度，全部严格为正。每个字段都是普通结构字段并带投影，前提没有藏进
    typeclass 或固定模型。 -/
structure BridgePremises where
  /-- Lower-level degeneracy. / 下能级简并度。 -/
  g1 : ℝ
  /-- Upper-level degeneracy. / 上能级简并度。 -/
  g2 : ℝ
  /-- Einstein absorption coefficient. / Einstein 吸收系数。 -/
  B12 : ℝ
  /-- Einstein stimulated-emission coefficient. / Einstein 受激发射系数。 -/
  B21 : ℝ
  /-- Common radiation spectral energy density. / 公共辐射谱能量密度。 -/
  rho : ℝ
  /-- The lower-level degeneracy is positive. / 下能级简并度为正。 -/
  g1_pos : 0 < g1
  /-- The upper-level degeneracy is positive. / 上能级简并度为正。 -/
  g2_pos : 0 < g2
  /-- The absorption coefficient is positive. / 吸收系数为正。 -/
  B12_pos : 0 < B12
  /-- The stimulated-emission coefficient is positive. / 受激发射系数为正。 -/
  B21_pos : 0 < B21
  /-- The radiation spectral energy density is positive. / 辐射谱能量密度为正。 -/
  rho_pos : 0 < rho

namespace BridgePremises

/-- Rate of the absorption channel `true`: `g1 * B12 * rho`.

    吸收通道 `true` 的速率：`g1 * B12 * rho`。 -/
def upRate (P : BridgePremises) : ℝ :=
  P.g1 * P.B12 * P.rho

/-- Rate of the stimulated-emission channel `false`: `g2 * B21 * rho`.

    受激发射通道 `false` 的速率：`g2 * B21 * rho`。 -/
def downRate (P : BridgePremises) : ℝ :=
  P.g2 * P.B21 * P.rho

/-- The absorption rate is strictly positive. / 吸收速率严格为正。 -/
theorem upRate_pos (P : BridgePremises) : 0 < P.upRate := by
  unfold upRate
  exact mul_pos (mul_pos P.g1_pos P.B12_pos) P.rho_pos

/-- The stimulated-emission rate is strictly positive. / 受激发射速率严格为正。 -/
theorem downRate_pos (P : BridgePremises) : 0 < P.downRate := by
  unfold downRate
  exact mul_pos (mul_pos P.g2_pos P.B21_pos) P.rho_pos

/-- The two-channel first-order network of the right theory attached to the
    bridge data: channel `true` is absorption, channel `false` is stimulated
    emission.  The card hypotheses of the right theory are the fields of
    `QuantumYield.ParallelDecayNetwork`; they are proved, not assumed, from the
    positivity of the bridge data.

    由桥数据得到右理论的两通道一阶网络：通道 `true` 为吸收，通道 `false` 为
    受激发射。右理论卡片假设就是 `QuantumYield.ParallelDecayNetwork` 的字段，
    由桥数据的正性证明而非额外假设。 -/
noncomputable def network (P : BridgePremises) :
    QuantumYield.ParallelDecayNetwork Bool where
  rate := fun b => if b then P.upRate else P.downRate
  rate_nonneg := by
    intro b
    cases b
    · simpa using le_of_lt P.downRate_pos
    · simpa using le_of_lt P.upRate_pos
  total_pos := by
    rw [Fintype.sum_bool]
    simp
    have h := add_pos P.downRate_pos P.upRate_pos
    linarith

/-- The bundled data projected to the left theory's `TwoLevelEinstein` bundle.

    桥数据投影为左理论的 `TwoLevelEinstein` 打包接口。 -/
def toTwoLevelEinstein (P : BridgePremises) : Einstein.TwoLevelEinstein where
  g1 := P.g1
  g2 := P.g2
  B12 := P.B12
  B21 := P.B21
  g1_pos := P.g1_pos
  g2_pos := P.g2_pos

/-- The left card's detailed-balance predicate evaluated on the bridge data.

    在桥数据上求值的左卡片细平衡谓词。 -/
def isDetailedBalanced (P : BridgePremises) : Prop :=
  Einstein.detailedBalance P.g1 P.g2 P.B12 P.B21

end BridgePremises

/-- **Bridge premise B1** (rate mapping).  The two channels of `N` are exactly
    the degeneracy-weighted Einstein rates at the common radiation density
    `rho`: `N.rate true = g1 * B12 * rho` and
    `N.rate false = g2 * B21 * rho`.

    This is the substantive modelling identification of the relation.  It is an
    explicit hypothesis of every composition theorem, never a hidden
    assumption; `BridgePremises.network_isEinsteinChannelNetwork` shows that the
    canonical network of the bridge data satisfies it definitionally.

    **桥前提 B1**（速率映射）。`N` 的两个通道恰为同一辐射密度 `rho` 下带简并度
    权重的 Einstein 速率：`N.rate true = g1 * B12 * rho`、
    `N.rate false = g2 * B21 * rho`。这是本关系的实质性建模等同，是每个组合
    定理的显式假设，而非隐藏假设；
    `BridgePremises.network_isEinsteinChannelNetwork` 说明桥数据的标准网络
    按定义满足它。 -/
def IsEinsteinChannelNetwork (N : QuantumYield.ParallelDecayNetwork Bool)
    (P : BridgePremises) : Prop :=
  N.rate true = P.g1 * P.B12 * P.rho ∧
    N.rate false = P.g2 * P.B21 * P.rho

namespace BridgePremises

/-- The canonical network of the bridge data satisfies the rate-mapping bridge.

    桥数据的标准网络满足速率映射桥。 -/
theorem network_isEinsteinChannelNetwork (P : BridgePremises) :
    IsEinsteinChannelNetwork P.network P :=
  ⟨rfl, rfl⟩

/-- The rate identity of B1 in terms of `upRate` / `downRate`.

    B1 的速率恒等式用 `upRate` / `downRate` 表示。 -/
theorem network_rate_true (P : BridgePremises) :
    P.network.rate true = P.upRate := rfl

/-- The stimulated-emission channel rate of the canonical network.

    标准网络受激发射通道的速率。 -/
theorem network_rate_false (P : BridgePremises) :
    P.network.rate false = P.downRate := rfl

/-- Total rate of the canonical two-channel network:
    `k_up + k_down`.

    标准两通道网络的总速率：`k_up + k_down`。 -/
theorem network_totalRate (P : BridgePremises) :
    QuantumYield.totalRate P.network = P.upRate + P.downRate := by
  unfold QuantumYield.totalRate
  change (∑ b : Bool, (if b then P.upRate else P.downRate)) =
    P.upRate + P.downRate
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, ite_false, ite_true]

end BridgePremises

end ChemRelation
