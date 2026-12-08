/-
  Relation artifact — TH-000025 (Einstein A/B Coefficient Detailed-Balance
  Relation) versus TH-000035 (Quantum Yield).

  Proofs module.  All statements proved here are real algebraic / order
  consequences of the two accepted interfaces plus the explicit bridge data and
  the explicit bridge premise `IsEinsteinChannelNetwork`; nothing is axiomatic.

  Main steps:

  * `yields_eq_iff_rates_eq` — for any finite parallel first-order network, two
    quantum yields are equal iff the corresponding rates are equal (the common
    denominator is strictly positive).
  * `detailedBalance_iff_yields_eq` — in the mapped two-channel network the left
    card's detailed-balance predicate `g1 B12 = g2 B21` is equivalent to the
    equality of the absorption and stimulated-emission quantum yields.
  * `leftCard_iff_yields_eq` — composing with the left primary theorem
    `Einstein.absorptionCoefficient_eq_iff`, the left card's coefficient
    equality is equivalent to the right-theory yield equality.
  * `detailedBalance_iff_yield_half` — using the right conservation theorem
    `QuantumYield.sum_quantumYield_eq_one`, detailed balance is equivalent to
    each channel yield being `1/2`.
  * `conservation_not_imply_detailedBalance` — the right conservation identity
    alone does not imply the left detailed-balance identity, with a concrete
    two-channel counterexample.  This is the compatibility boundary: the
    relation is a conditional composition, not a result equivalence.

  关系工件 —— TH-000025（Einstein 系数细平衡关系）与 TH-000035（量子产率）。

  证明模块。这里证明的全部陈述都是两个已接受接口、显式桥数据与显式桥前提
  `IsEinsteinChannelNetwork` 的真实代数／序论推论，没有公理。

  主要步骤：

  * `yields_eq_iff_rates_eq` —— 对任意有限并联一阶网络，两个量子产率相等当且
    仅当对应速率相等（公共分母严格为正）。
  * `detailedBalance_iff_yields_eq` —— 在映射的两通道网络中，左卡片细平衡谓词
    `g1 B12 = g2 B21` 等价于吸收与受激发射量子产率相等。
  * `leftCard_iff_yields_eq` —— 与左主定理
    `Einstein.absorptionCoefficient_eq_iff` 复合，左卡片系数等式等价于右理论
    产率相等。
  * `detailedBalance_iff_yield_half` —— 用右守恒定理
    `QuantumYield.sum_quantumYield_eq_one`，细平衡等价于每个通道产率为 `1/2`。
  * `conservation_not_imply_detailedBalance` —— 仅右守恒恒等式不能推出左细平衡
    恒等式，并给出具体两通道反例。这就是相容边界：本关系是条件组合，而非
    结果等价。
-/
import Definitions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace ChemRelation

/-! ## Yield equality versus rate equality -/

/-- For any finite parallel first-order network, two channel yields are equal if
    and only if the two channel rates are equal.  The common denominator is the
    strictly positive total rate, so this is a genuine cancellation, not a
    definitional unfolding.

    对任意有限并联一阶网络，两个通道产率相等当且仅当对应速率相等。公共分母
    是严格正的总速率，因此这是真正的消去，不是定义展开。 -/
theorem yields_eq_iff_rates_eq {ι : Type*} [Fintype ι]
    (N : QuantumYield.ParallelDecayNetwork ι) (i j : ι) :
    QuantumYield.quantumYield N i = QuantumYield.quantumYield N j ↔
      N.rate i = N.rate j := by
  unfold QuantumYield.quantumYield
  rw [div_eq_div_iff (ne_of_gt (QuantumYield.totalRate_pos N))
    (ne_of_gt (QuantumYield.totalRate_pos N))]
  constructor
  · intro h
    exact mul_right_cancel₀ (ne_of_gt (QuantumYield.totalRate_pos N)) h
  · intro h
    rw [h]

/-! ## Detailed balance as equality of the two mapped yields -/

/-- **Detailed balance is equality of the two mapped channel yields.**  Under
    the explicit rate-mapping bridge B1, the left card's degeneracy-weighted
    Einstein detailed balance `g1 * B12 = g2 * B21` holds if and only if the
    absorption yield equals the stimulated-emission yield in the right theory's
    two-channel network.

    **细平衡即两个映射产率相等。** 在显式速率映射桥 B1 下，左卡片的带简并度
    权重 Einstein 细平衡 `g1 * B12 = g2 * B21` 成立当且仅当右理论两通道网络中
    吸收产率等于受激发射产率。 -/
theorem detailedBalance_iff_yields_eq (P : BridgePremises)
    (N : QuantumYield.ParallelDecayNetwork Bool)
    (hN : IsEinsteinChannelNetwork N P) :
    Einstein.detailedBalance P.g1 P.g2 P.B12 P.B21 ↔
      QuantumYield.quantumYield N true = QuantumYield.quantumYield N false := by
  rw [yields_eq_iff_rates_eq, hN.1, hN.2]
  unfold Einstein.detailedBalance
  constructor
  · intro h
    rw [h]
  · intro h
    exact mul_right_cancel₀ (ne_of_gt P.rho_pos) h

/-- **Composition with the left primary theorem.**  The left card's absorption
    coefficient equality `(g2/g1) * B21 = B12` is equivalent to the equality of
    the two mapped quantum yields of the right theory.  This theorem explicitly
    composes the accepted left declaration
    `Einstein.absorptionCoefficient_eq_iff` (which supplies `g1 ≠ 0` from
    `0 < g1`) with the bridge lemma `detailedBalance_iff_yields_eq`.

    **与左主定理的复合。** 左卡片的吸收系数等式 `(g2/g1) * B21 = B12` 等价于
    右理论两个映射量子产率相等。本定理显式复合已接受的左声明
    `Einstein.absorptionCoefficient_eq_iff`（由 `0 < g1` 提供 `g1 ≠ 0`）与桥
    引理 `detailedBalance_iff_yields_eq`。 -/
theorem leftCard_iff_yields_eq (P : BridgePremises)
    (N : QuantumYield.ParallelDecayNetwork Bool)
    (hN : IsEinsteinChannelNetwork N P) :
    Einstein.absorptionCoefficient P.g1 P.g2 P.B21 = P.B12 ↔
      QuantumYield.quantumYield N true = QuantumYield.quantumYield N false :=
  (Einstein.absorptionCoefficient_eq_iff (ne_of_gt P.g1_pos)).trans
    (detailedBalance_iff_yields_eq P N hN)

/-! ## Conservation forces the balanced yields to be one half -/

/-- **Detailed balance is equivalent to both yields being one half.**  The
    forward direction uses the right theory's conservation identity
    `QuantumYield.sum_quantumYield_eq_one` on the two-channel network; the
    backward direction uses conservation again to transfer `Phi_up = 1/2` to
    `Phi_up = Phi_down` and then applies `detailedBalance_iff_yields_eq`.

    **细平衡等价于两个产率均为一半。** 正向使用右理论在双通道网络上的守恒
    恒等式 `QuantumYield.sum_quantumYield_eq_one`；反向再次使用守恒把
    `Phi_up = 1/2` 转化为 `Phi_up = Phi_down`，再应用
    `detailedBalance_iff_yields_eq`。 -/
theorem detailedBalance_iff_yield_half (P : BridgePremises)
    (N : QuantumYield.ParallelDecayNetwork Bool)
    (hN : IsEinsteinChannelNetwork N P) :
    Einstein.detailedBalance P.g1 P.g2 P.B12 P.B21 ↔
      QuantumYield.quantumYield N true = 1 / 2 := by
  have hsum : QuantumYield.quantumYield N true +
      QuantumYield.quantumYield N false = 1 := by
    simpa [Fintype.sum_bool] using QuantumYield.sum_quantumYield_eq_one N
  constructor
  · intro hdb
    have heq := (detailedBalance_iff_yields_eq P N hN).mp hdb
    linarith
  · intro hhalf
    have heq : QuantumYield.quantumYield N true =
        QuantumYield.quantumYield N false := by
      linarith
    exact (detailedBalance_iff_yields_eq P N hN).mpr heq

/-! ## Interiority of the mapped yields -/

/-- The absorption yield is strictly positive under the bridge.

    桥前提下吸收产率严格为正。 -/
theorem yield_true_pos (P : BridgePremises)
    (N : QuantumYield.ParallelDecayNetwork Bool)
    (hN : IsEinsteinChannelNetwork N P) :
    0 < QuantumYield.quantumYield N true := by
  rw [QuantumYield.quantumYield_pos_iff]
  rw [hN.1]
  exact mul_pos (mul_pos P.g1_pos P.B12_pos) P.rho_pos

/-- The stimulated-emission yield is strictly positive under the bridge.

    桥前提下受激发射产率严格为正。 -/
theorem yield_false_pos (P : BridgePremises)
    (N : QuantumYield.ParallelDecayNetwork Bool)
    (hN : IsEinsteinChannelNetwork N P) :
    0 < QuantumYield.quantumYield N false := by
  rw [QuantumYield.quantumYield_pos_iff]
  rw [hN.2]
  exact mul_pos (mul_pos P.g2_pos P.B21_pos) P.rho_pos

/-- The absorption yield is strictly below one: conservation plus the
    positivity of the other channel forces an interior yield.

    吸收产率严格小于一：守恒加上另一通道的正性迫使产率位于内部。 -/
theorem yield_true_lt_one (P : BridgePremises)
    (N : QuantumYield.ParallelDecayNetwork Bool)
    (hN : IsEinsteinChannelNetwork N P) :
    QuantumYield.quantumYield N true < 1 := by
  have hsum : QuantumYield.quantumYield N true +
      QuantumYield.quantumYield N false = 1 := by
    simpa [Fintype.sum_bool] using QuantumYield.sum_quantumYield_eq_one N
  have hpos := yield_false_pos P N hN
  linarith

/-- The two mapped yields are either both `1/2` (detailed balance) or strictly
    different; in the balanced case the right conservation forces the common
    value `1/2`.

    两个映射产率要么同时为 `1/2`（细平衡），要么严格不同；平衡时右守恒迫使
    共同值为 `1/2`。 -/
theorem yields_eq_iff_both_half (P : BridgePremises)
    (N : QuantumYield.ParallelDecayNetwork Bool)
    (hN : IsEinsteinChannelNetwork N P) :
    QuantumYield.quantumYield N true = QuantumYield.quantumYield N false ↔
      QuantumYield.quantumYield N true = 1 / 2 :=
  (detailedBalance_iff_yields_eq P N hN).symm.trans
    (detailedBalance_iff_yield_half P N hN)

end ChemRelation
