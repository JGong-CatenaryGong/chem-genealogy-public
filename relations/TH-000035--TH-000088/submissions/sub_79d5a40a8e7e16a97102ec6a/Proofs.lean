/-
  Relation artifact — TH-000035 (Quantum Yield) versus TH-000088
  (Thomas–Reiche–Kuhn Oscillator-Strength Sum Rule).

  Proofs module: the bridge lemmas used by `Statements.lean`.

  Chain of the argument:

  * `yield_eq_oscillatorStrength` — the left theory's rate-ratio quantum yield
    of the constructed network equals the right theory's oscillator strength
    pointwise, because the network total rate is the canonical weight total
    `ℏ²/(2 mₑ)`;
  * `sum_yields_eq_trkSum` — the summed yields are exactly the TRK sum;
  * `trk_sum_rule_via_quantumYield` — the right card's sum rule is recovered as
    an instance of the left theorem `QuantumYield.sum_quantumYield_eq_one`;
  * `normalized_weights_sum_one` — the shared finite-sum normalisation schema
    that both theories instantiate;
  * `left_instance_normalized`, `trkSum_eq_normalizedWeights`,
    `trk_sum_rule_via_schema` — the two instantiations of that schema.

  All bridge premises are explicit arguments of type `BridgePremises` (or of
  `IsTRKQuantumYieldNetwork`); nothing is hidden in a typeclass.

  关系工件 —— TH-000035（量子产率）与 TH-000088（Thomas–Reiche–Kuhn 振子强度
  求和定则）。

  证明模块：`Statements.lean` 使用的桥引理。

  论证链：

  * `yield_eq_oscillatorStrength` —— 构造网络的左理论速率比量子产率逐点等于
    右理论的振子强度，因为网络总速率就是正则权重总和 `ℏ²/(2 mₑ)`；
  * `sum_yields_eq_trkSum` —— 求和后的产率恰为 TRK 求和；
  * `trk_sum_rule_via_quantumYield` —— 右卡片的求和定则作为左定理
    `QuantumYield.sum_quantumYield_eq_one` 的实例被重新得到；
  * `normalized_weights_sum_one` —— 两侧共同实例化的有限和归一化模式；
  * `left_instance_normalized`、`trkSum_eq_normalizedWeights`、
    `trk_sum_rule_via_schema` —— 该模式的两个实例。

  全部桥前提都是 `BridgePremises`（或 `IsTRKQuantumYieldNetwork`）的显式参数，
  没有隐藏进 typeclass。
-/
import Definitions
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace ChemRelation

/-! ## Pointwise identification: yields vs oscillator strengths -/

/-- **Bridge lemma (pointwise identification).**  The quantum yield of channel
    `k` in the constructed network equals the oscillator strength `f_{kn}` of
    the TRK transition `n → k`:
    $$ \Phi_k = \frac{w_k}{\hbar^2/(2m_e)} = \frac{2m_e (E_k-E_n)|x_{kn}|^2}{\hbar^2} = f_{kn}. $$
    The first equality is the left definition together with
    `BridgePremises.totalRate_eq`; the second is the right definition.

    **桥引理（逐点等同）。** 构造网络中通道 `k` 的量子产率等于 TRK 跃迁
    `n → k` 的振子强度：
    $$ \Phi_k = \frac{w_k}{\hbar^2/(2m_e)} = \frac{2m_e (E_k-E_n)|x_{kn}|^2}{\hbar^2} = f_{kn}. $$
    第一个等号由左定义与 `BridgePremises.totalRate_eq` 给出，第二个由右定义给出。 -/
theorem yield_eq_oscillatorStrength {N : ℕ} (P : BridgePremises N) (k : Fin N) :
    QuantumYield.quantumYield P.network k =
      TRK.oscillatorStrength P.me P.hbarSq P.E P.x k P.n := by
  unfold QuantumYield.quantumYield TRK.oscillatorStrength
  rw [P.totalRate_eq]
  have hrate : P.network.rate k = (P.E k - P.E P.n) * (P.x k P.n) ^ 2 := rfl
  rw [hrate]
  field_simp

/-- **Bridge lemma (summed identification).**  The summed yields of the
    constructed network equal the TRK summed oscillator strength.

    **桥引理（求和等同）。** 构造网络的产率之和等于 TRK 振子强度之和。 -/
theorem sum_yields_eq_trkSum {N : ℕ} (P : BridgePremises N) :
    (∑ k, QuantumYield.quantumYield P.network k) =
      TRK.trkSum P.me P.hbarSq P.E P.x P.n := by
  unfold TRK.trkSum
  exact Finset.sum_congr rfl (fun k _ => yield_eq_oscillatorStrength P k)

/-- **Composition lemma.**  The right card's sum rule `∑_k f_{kn} = 1` is
    obtained by applying the left card's primary theorem
    `QuantumYield.sum_quantumYield_eq_one` to the constructed network and
    transporting along the pointwise identification.  This is the substantive
    direction of the relation: the right identity is a corollary of the left
    conservation identity plus the right canonical-commutator input.

    **组合引理。** 右卡片的求和定则 `∑_k f_{kn} = 1` 通过把左卡片主定理
    `QuantumYield.sum_quantumYield_eq_one` 应用于构造网络，并沿逐点等同搬运而
    得到。这是关系的实质方向：右恒等式是左守恒恒等式加上右正则双对易子输入的
    推论。 -/
theorem trk_sum_rule_via_quantumYield {N : ℕ} (P : BridgePremises N) :
    TRK.trkSum P.me P.hbarSq P.E P.x P.n = 1 := by
  rw [← sum_yields_eq_trkSum P]
  exact QuantumYield.sum_quantumYield_eq_one P.network

/-! ## Shared finite-sum normalisation schema -/

/-- **Shared schema.**  For a finite weight family `w` and a normalisation
    constant `D` equal to the total weight, the normalised weights sum to one:
    $$ D = \sum_i w_i,\; D \ne 0 \;\Longrightarrow\; \sum_i \frac{w_i}{D} = 1. $$
    Both cards instantiate this schema: the left with `D = ∑_k k_i` (the total
    first-order rate) and the right with `D = ℏ²/(2mₑ)` (the canonical weight
    total fixed by the double commutator).  The schema alone is pure finite-sum
    algebra; it is not a physical identification.

    **共同模式。** 对有限权重族 `w` 与等于总权重的归一化常数 `D`，归一化权重
    之和为一：
    $$ D = \sum_i w_i,\; D \ne 0 \;\Longrightarrow\; \sum_i \frac{w_i}{D} = 1. $$
    两张卡片都实例化该模式：左侧取 `D = ∑_k k_i`（总一阶速率），右侧取
    `D = ℏ²/(2mₑ)`（由双对易子固定的正则权重总和）。该模式本身只是有限和代数，
    不是物理等同。 -/
theorem normalized_weights_sum_one {ι : Type*} [Fintype ι] (w : ι → ℝ) (D : ℝ)
    (hD : D = ∑ i, w i) (hne : D ≠ 0) :
    (∑ i, w i / D) = 1 := by
  subst hD
  rw [← Finset.sum_div]
  exact div_self hne

/-- **Left instance of the shared schema.**  The left card's conservation
    identity `∑_i Φ_i = 1` is the schema at `w = N.rate` and
    `D = totalRate N`.

    **共同模式的左侧实例。** 左卡片守恒恒等式 `∑_i Φ_i = 1` 就是取
    `w = N.rate`、`D = totalRate N` 的模式实例。 -/
theorem left_instance_normalized {ι : Type*} [Fintype ι]
    (M : QuantumYield.ParallelDecayNetwork ι) :
    (∑ i, QuantumYield.quantumYield M i) = 1 := by
  have h := normalized_weights_sum_one M.rate (QuantumYield.totalRate M) rfl
    (ne_of_gt (QuantumYield.totalRate_pos M))
  simpa [QuantumYield.quantumYield] using h

/-- The TRK summed strength written as normalised transition weights.

    TRK 求和强度写成归一化跃迁权重。 -/
theorem trkSum_eq_normalizedWeights {N : ℕ} (P : BridgePremises N) :
    TRK.trkSum P.me P.hbarSq P.E P.x P.n =
      ∑ k, trkWeight P.E P.x P.n k / (P.hbarSq / (2 * P.me)) := by
  unfold TRK.trkSum TRK.oscillatorStrength trkWeight
  refine Finset.sum_congr rfl (fun k _ => ?_)
  field_simp

/-- **Right instance of the shared schema.**  The right card's sum rule is the
    schema at `w = trkWeight` and `D = ℏ²/(2mₑ)`, with the equality
    `D = ∑_k w_k` supplied by the canonical commutator.

    **共同模式的右侧实例。** 右卡片求和定则是取 `w = trkWeight`、
    `D = ℏ²/(2mₑ)` 的模式实例，其中等式 `D = ∑_k w_k` 由正则双对易子提供。 -/
theorem trk_sum_rule_via_schema {N : ℕ} (P : BridgePremises N) :
    TRK.trkSum P.me P.hbarSq P.E P.x P.n = 1 := by
  rw [trkSum_eq_normalizedWeights P]
  refine normalized_weights_sum_one (trkWeight P.E P.x P.n) (P.hbarSq / (2 * P.me))
    ?_ ?_
  · rw [← P.dipoleWeight_eq, P.dipoleWeight_eq_sum_trkWeight]
  · exact ne_of_gt (div_pos P.hbarSq_pos (by linarith [P.me_pos]))

/-! ## Converse: the left theorem gives no information about the total -/

/-- The left conservation identity, applied to the constructed network, is
    equivalent to the right sum rule.  Together with
    `trk_sum_rule_via_quantumYield` this shows the two sum identities are the
    same equation on the constructed network.

    左守恒恒等式在构造网络上的实例与右求和定则等价。与
    `trk_sum_rule_via_quantumYield` 合起来说明两个求和恒等式在构造网络上是
    同一个方程。 -/
theorem yields_sum_one_iff_trkSum {N : ℕ} (P : BridgePremises N) :
    (∑ k, QuantumYield.quantumYield P.network k) = 1 ↔
      TRK.trkSum P.me P.hbarSq P.E P.x P.n = 1 := by
  rw [sum_yields_eq_trkSum]

end ChemRelation
