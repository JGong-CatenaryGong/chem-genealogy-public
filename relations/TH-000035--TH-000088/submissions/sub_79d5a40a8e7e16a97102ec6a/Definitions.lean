/-
  Relation artifact — TH-000035 (Quantum Yield) versus TH-000088
  (Thomas–Reiche–Kuhn Oscillator-Strength Sum Rule).

  This module fixes the candidate space, the symbol mapping and the explicit
  bridge premises used by `Proofs.lean` and `Statements.lean`.

  Candidate space (see `report.json` for the full bilingual description):

  * a finite orthonormal spectral family `Fin N` with energies `E : Fin N → ℝ`
    and real symmetric position matrix elements `x : Fin N → Fin N → ℝ`,
    together with a reference state `n` and the TRK canonical-commutator input
    `⟨n|[x,[H,x]]|n⟩ = ℏ²/mₑ`, written `TRK.CanonicalCommutator me hbarSq E x n`;
  * the transition weights `w_k = (E_k - E_n)|x_{kn}|²` are nonnegative
    (bridge premise B2: every final state lies at or above the reference state,
    or its position matrix element vanishes);
  * the left theory's channel network is the `Fin N`-indexed
    `QuantumYield.ParallelDecayNetwork` whose channel rate is `w_k`;
  * `mₑ > 0` and `ℏ² > 0` (bridge premise B3: the physical signs of the mass
    and of the squared Planck constant; TRK itself only assumes `mₑ ≠ 0`,
    `ℏ² ≠ 0`).

  The bridge does *not* identify a physical decay rate with a transition
  strength.  It only builds the formal finite parallel network whose channel
  rates are the TRK transition weights; the pointwise identity of the left
  quantum yields with the right oscillator strengths is then a theorem
  (`ChemRelation.yield_eq_oscillatorStrength`), not an assumption.

  Bridge premises (桥前提), kept explicit rather than hidden:

  * B1 `IsTRKQuantumYieldNetwork` — the network's rates are exactly the
    transition weights `w_k = (E_k - E_n)|x_{kn}|²`; this is the substantive
    modelling bridge and an explicit hypothesis of the composition.
  * B2 `weight_nonneg` — nonnegativity of the transition weights, exactly the
    left card's `rate_nonneg` hypothesis; it fails for final states below `n`
    and is therefore the load-bearing restriction of the candidate space.
  * B3 `me_pos`, `hbarSq_pos` — `mₑ > 0` and `ℏ² > 0`; needed to turn the
    canonical-commutator value `ℏ²/mₑ` into a strictly positive total weight
    (the left card's `total_pos`).
  * B4 the canonical-commutator input `hcanon` — the right card's explicit
    hypothesis `TRK.CanonicalCommutator`, which fixes the normalisation
    constant of the oscillator-strength family.

  关系工件 —— TH-000035（量子产率）与 TH-000088（Thomas–Reiche–Kuhn 振子强度
  求和定则）。

  本模块固定候选空间、符号映射与显式桥前提：

  * 有限正交归一本征族 `Fin N`，能级 `E : Fin N → ℝ`，实对称位置矩阵元
    `x : Fin N → Fin N → ℝ`，参考态 `n`，以及 TRK 的正则双对易子输入
    `⟨n|[x,[H,x]]|n⟩ = ℏ²/mₑ`（记作
    `TRK.CanonicalCommutator me hbarSq E x n`）；
  * 跃迁权重 `w_k = (E_k - E_n)|x_{kn}|²` 非负（桥前提 B2：全部末态位于参考
    态之上，或其位置矩阵元为零）；
  * 左理论的通道网络是以 `Fin N` 为指标的 `QuantumYield.ParallelDecayNetwork`，
    其通道速率取 `w_k`；
  * `mₑ > 0` 与 `ℏ² > 0`（桥前提 B3：质量与普朗克常数平方的物理符号；TRK
    本身只假设 `mₑ ≠ 0`、`ℏ² ≠ 0`）。

  桥**不**把物理衰变速率等同于跃迁强度；它只构造通道速率为 TRK 跃迁权重的
  形式有限并联网络，随后左理论量子产率与右理论振子强度的逐点相等是定理
  （`ChemRelation.yield_eq_oscillatorStrength`），而不是假设。

  桥前提显式给出而不隐藏：

  * B1 `IsTRKQuantumYieldNetwork` —— 网络速率恰为跃迁权重
    `w_k = (E_k - E_n)|x_{kn}|²`；这是实质性建模桥，是组合的显式假设。
  * B2 `weight_nonneg` —— 跃迁权重非负，正是左卡片的 `rate_nonneg` 假设；
    对低于 `n` 的末态它失效，因此是候选空间的关键限制。
  * B3 `me_pos`、`hbarSq_pos` —— `mₑ > 0` 与 `ℏ² > 0`；用于把正则双对易子值
    `ℏ²/mₑ` 变成严格正的总权重（左卡片的 `total_pos`）。
  * B4 正则双对易子输入 `hcanon` —— 右卡片的显式假设
    `TRK.CanonicalCommutator`，它固定振子强度族的归一化常数。
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace ChemRelation

/-! ## Transition weights and the explicit bridge data -/

/-- Transition weight $w_k = (E_k - E_n)|x_{kn}|^2$ of the TRK spectral family;
    `TRK.dipoleWeight` is the sum of these weights.

    TRK 光谱族的跃迁权重 $w_k = (E_k - E_n)|x_{kn}|^2$；
    `TRK.dipoleWeight` 是这些权重之和。 -/
noncomputable def trkWeight {N : ℕ} (E : Fin N → ℝ) (x : Fin N → Fin N → ℝ)
    (n : Fin N) : Fin N → ℝ :=
  fun k => (E k - E n) * (x k n) ^ 2

/-- The bridge data: a finite TRK spectral family, its reference state, the
    canonical-commutator value, and the positivity fields needed to read the
    transition weights as the left theory's channel rates.

    Every field is an ordinary structure field with a projection, so no premise
    is hidden inside a typeclass or a fixed model.  The strict positivity of
    `mₑ` and `ℏ²` and the nonnegativity of the weights are *bridge* premises,
    stronger than the right card (which only assumes `mₑ ≠ 0`, `ℏ² ≠ 0`) and
    exactly the left card's `rate_nonneg` / `total_pos` requirements.

    桥数据：有限 TRK 光谱族、参考态、正则双对易子值，以及把跃迁权重读作左理论
    通道速率所需的正确性字段。每个字段都是普通结构字段并带投影，前提没有藏进
    typeclass 或固定模型。`mₑ`、`ℏ²` 的严格正性与权重的非负性是**桥**前提：
    强于右卡片（右卡片只假设 `mₑ ≠ 0`、`ℏ² ≠ 0`），正是左卡片的
    `rate_nonneg` / `total_pos` 要求。 -/
structure BridgePremises (N : ℕ) where
  /-- Electron mass. / 电子质量。 -/
  me : ℝ
  /-- Squared Planck constant. / 普朗克常数的平方。 -/
  hbarSq : ℝ
  /-- Energy eigenvalues. / 能级本征值。 -/
  E : Fin N → ℝ
  /-- Position matrix elements (real, symmetric). / 位置矩阵元（实、对称）。 -/
  x : Fin N → Fin N → ℝ
  /-- Reference state. / 参考态。 -/
  n : Fin N
  /-- The electron mass is positive. / 电子质量为正。 -/
  me_pos : 0 < me
  /-- The squared Planck constant is positive. / 普朗克常数平方为正。 -/
  hbarSq_pos : 0 < hbarSq
  /-- The TRK canonical-commutator input `⟨n|[x,[H,x]]|n⟩ = ℏ²/mₑ`. /
      TRK 的正则双对易子输入 `⟨n|[x,[H,x]]|n⟩ = ℏ²/mₑ`。 -/
  hcanon : TRK.CanonicalCommutator me hbarSq E x n
  /-- The transition weights are nonnegative (bridge premise B2). /
      跃迁权重非负（桥前提 B2）。 -/
  weight_nonneg : ∀ k, 0 ≤ trkWeight E x n k

namespace BridgePremises

variable {N : ℕ} (P : BridgePremises N)

/-- The mass is nonzero (the right card's hypothesis `mₑ ≠ 0`).

    质量非零（右卡片的假设 `mₑ ≠ 0`）。 -/
theorem me_ne_zero : P.me ≠ 0 := ne_of_gt P.me_pos

/-- The squared Planck constant is nonzero (the right card's `ℏ² ≠ 0`).

    普朗克常数平方非零（右卡片的 `ℏ² ≠ 0`）。 -/
theorem hbarSq_ne_zero : P.hbarSq ≠ 0 := ne_of_gt P.hbarSq_pos

/-- The sum of the transition weights is strictly positive: the
    canonical-commutator value `ℏ²/mₑ` is positive, so the total channel rate
    is positive (the left card's `total_pos`).

    跃迁权重之和严格为正：正则双对易子值 `ℏ²/mₑ` 为正，故总通道速率正
    （左卡片的 `total_pos`）。 -/
theorem dipoleWeight_pos : 0 < TRK.dipoleWeight P.E P.x P.n := by
  have hcanon : 2 * TRK.dipoleWeight P.E P.x P.n = P.hbarSq / P.me := P.hcanon
  have hpos : 0 < P.hbarSq / P.me := div_pos P.hbarSq_pos P.me_pos
  nlinarith

/-- The canonical-commutator value read as the weight total:
    `∑_k w_k = ℏ²/(2 mₑ)`.

    把正则双对易子值读作权重总和：`∑_k w_k = ℏ²/(2 mₑ)`。 -/
theorem dipoleWeight_eq : TRK.dipoleWeight P.E P.x P.n = P.hbarSq / (2 * P.me) := by
  have hcanon : 2 * TRK.dipoleWeight P.E P.x P.n = P.hbarSq / P.me := P.hcanon
  field_simp at hcanon ⊢
  linarith

/-- **The constructed left-theory network.**  The `Fin N`-indexed parallel
    first-order network whose channel rate is the TRK transition weight `w_k`.
    Its card hypotheses are proved from the bridge data, not assumed
    separately: `rate_nonneg` is `weight_nonneg`, and `total_pos` follows from
    the canonical commutator together with `mₑ, ℏ² > 0`.

    **构造的左理论网络。** 以 TRK 跃迁权重 `w_k` 为通道速率的 `Fin N` 指标并联
    一阶网络。其卡片假设由桥数据证明而非另行假设：`rate_nonneg` 即
    `weight_nonneg`，`total_pos` 由正则双对易子与 `mₑ, ℏ² > 0` 推出。 -/
noncomputable def network : QuantumYield.ParallelDecayNetwork (Fin N) where
  rate := trkWeight P.E P.x P.n
  rate_nonneg := P.weight_nonneg
  total_pos := by
    simpa [QuantumYield.totalRate, TRK.dipoleWeight, trkWeight] using P.dipoleWeight_pos

/-- The channel rate of the constructed network is the transition weight.

    构造网络的通道速率就是跃迁权重。 -/
theorem network_rate (k : Fin N) :
    P.network.rate k = trkWeight P.E P.x P.n k := rfl

/-- Total rate of the constructed network equals the TRK dipole weight.

    构造网络的总速率等于 TRK 偶极权重。 -/
theorem totalRate_eq_dipoleWeight :
    QuantumYield.totalRate P.network = TRK.dipoleWeight P.E P.x P.n := by
  rfl

/-- The TRK dipole weight is the sum of the transition weights.

    TRK 偶极权重是跃迁权重之和。 -/
theorem dipoleWeight_eq_sum_trkWeight :
    TRK.dipoleWeight P.E P.x P.n = ∑ k, trkWeight P.E P.x P.n k := rfl

/-- Total rate of the constructed network equals `ℏ²/(2 mₑ)`.

    构造网络的总速率等于 `ℏ²/(2 mₑ)`。 -/
theorem totalRate_eq :
    QuantumYield.totalRate P.network = P.hbarSq / (2 * P.me) := by
  rw [P.totalRate_eq_dipoleWeight, P.dipoleWeight_eq]

end BridgePremises

/-- **Bridge premise B1** (rate mapping).  The channel rates of the left
    theory's network are exactly the TRK transition weights
    `w_k = (E_k - E_n)|x_{kn}|²`.  This is the substantive modelling
    identification of the relation; it is an explicit hypothesis of the
    composition theorems and never a hidden assumption, and
    `BridgePremises.network_isTRKQuantumYieldNetwork` shows that the canonical
    network of the bridge data satisfies it definitionally.

    **桥前提 B1**（速率映射）。左理论网络的通道速率恰为 TRK 跃迁权重
    `w_k = (E_k - E_n)|x_{kn}|²`。这是本关系的实质性建模等同，是组合定理的
    显式假设而非隐藏假设；
    `BridgePremises.network_isTRKQuantumYieldNetwork` 说明桥数据的标准网络按
    定义满足它。 -/
def IsTRKQuantumYieldNetwork {N : ℕ} (M : QuantumYield.ParallelDecayNetwork (Fin N))
    (P : BridgePremises N) : Prop :=
  ∀ k, M.rate k = trkWeight P.E P.x P.n k

namespace BridgePremises

variable {N : ℕ} (P : BridgePremises N)

/-- The canonical network of the bridge data satisfies the rate-mapping bridge.

    桥数据的标准网络满足速率映射桥。 -/
theorem network_isTRKQuantumYieldNetwork : IsTRKQuantumYieldNetwork P.network P :=
  fun _ => rfl

end BridgePremises

end ChemRelation
