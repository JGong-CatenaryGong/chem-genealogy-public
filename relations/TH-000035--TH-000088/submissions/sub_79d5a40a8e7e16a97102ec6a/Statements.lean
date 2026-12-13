/-
  Relation artifact — TH-000035 (Quantum Yield) versus TH-000088
  (Thomas–Reiche–Kuhn Oscillator-Strength Sum Rule).

  Statements module: the main declaration `ChemRelation.Result`, a concrete
  non-empty witness, and the compatibility-boundary lemmas showing that the
  bridge premises are load-bearing.

  Main relation result (conditional composition): on the explicit candidate
  space of a finite TRK spectral family `Fin N` whose transition weights
  `w_k = (E_k - E_n)|x_{kn}|²` are nonnegative, with `mₑ > 0`, `ℏ² > 0` and the
  canonical-commutator input `2 ∑_k w_k = ℏ²/mₑ`, the following hold for the
  left theory's network with channel rates `w_k`:

  1. the left quantum yield of channel `k` equals the right oscillator strength
     `f_{kn}` pointwise;
  2. the left conservation identity `∑_k Φ_k = 1` holds on that network;
  3. the right sum rule `∑_k f_{kn} = 1` holds, recovered as a corollary of
     the left theorem;
  4. every yield lies in `[0,1]`;
  5. a yield is strictly positive if and only if the corresponding channel
     weight is strictly positive;
  6. the weight total is the canonical value `ℏ²/(2mₑ)`.

  The boundary lemmas `bad_trkSum` / `bad_no_network` exhibit a TRK family with
  a negative transition weight for which the right sum rule still holds but no
  left-theory network exists; `truncated_weight_zero` / `truncated_no_network`
  exhibit a truncated family (all weights zero) for which the canonical-
  commutator premise and the left network both fail.  Hence the composition is
  conditional, not an unconditional implication or an equivalence of theories.

  关系工件 —— TH-000035（量子产率）与 TH-000088（Thomas–Reiche–Kuhn 振子强度
  求和定则）。

  陈述模块：主声明 `ChemRelation.Result`、具体非空见证，以及说明桥前提
  不可删除的相容边界引理。

  主关系结论（条件组合）：在显式候选空间上——有限 TRK 光谱族 `Fin N`，其跃迁
  权重 `w_k = (E_k - E_n)|x_{kn}|²` 非负，`mₑ > 0`、`ℏ² > 0`，且满足正则双对易子
  输入 `2 ∑_k w_k = ℏ²/mₑ`——对左理论以 `w_k` 为通道速率的网络，以下成立：

  1. 通道 `k` 的左量子产率逐点等于右振子强度 `f_{kn}`；
  2. 左守恒恒等式 `∑_k Φ_k = 1` 在该网络上成立；
  3. 右求和定则 `∑_k f_{kn} = 1` 成立，并作为左定理的推论被重新得到；
  4. 每个产率位于 `[0,1]`；
  5. 产率严格为正当且仅当对应通道权重严格为正；
  6. 权重总和等于正则值 `ℏ²/(2mₑ)`。

  边界引理 `bad_trkSum` / `bad_no_network` 给出一个含负跃迁权重的 TRK 族：右
  求和定则仍成立，但左理论网络不存在；`truncated_weight_zero` /
  `truncated_no_network` 给出截断族（权重全为零）：正则双对易子前提与左网络
  同时失败。因此本组合是条件性的，不是无条件蕴含或理论等价。
-/
import Proofs

open scoped BigOperators

namespace ChemRelation

/-! ## Main declaration -/

/-- **Main relation result (conditional composition).**  For every admissible
    bridge datum `P` (a finite TRK spectral family with nonnegative transition
    weights, positive `mₑ` and `ℏ²`, and the canonical-commutator input):

    1. the left quantum yield of channel `k` equals the right oscillator
       strength `f_{kn}` for every `k`;
    2. the left conservation identity `∑_k Φ_k = 1` holds on the constructed
       network;
    3. the right sum rule `∑_k f_{kn} = 1` holds;
    4. every yield lies in `[0,1]`;
    5. a yield is strictly positive if and only if the corresponding channel
       weight is strictly positive;
    6. the transition weights sum to the canonical value `ℏ²/(2mₑ)`.

    The proof composes the accepted left theorem
    `QuantumYield.sum_quantumYield_eq_one` with the accepted right definitions
    and the right canonical-commutator input through the bridge lemmas in
    `ChemRelation`; the right primary theorem `TRK.Card.card_trk_sum_rule` is not
    assumed but recovered.

    **主关系结论（条件组合）。** 对每个可行桥数据 `P`（权重非负、`mₑ` 与 `ℏ²`
    为正、并满足正则双对易子输入的有限 TRK 光谱族）：

    1. 通道 `k` 的左量子产率等于右振子强度 `f_{kn}`；
    2. 左守恒恒等式 `∑_k Φ_k = 1` 在构造网络上成立；
    3. 右求和定则 `∑_k f_{kn} = 1` 成立；
    4. 每个产率位于 `[0,1]`；
    5. 产率严格为正当且仅当对应通道权重严格为正；
    6. 跃迁权重之和等于正则值 `ℏ²/(2mₑ)`。

    证明通过 `ChemRelation` 的桥引理，把已接受的左定理
    `QuantumYield.sum_quantumYield_eq_one` 与右理论的定义及右正则双对易子输入
    复合起来；右主定理 `TRK.Card.card_trk_sum_rule` 不是被假设，而是被重新得到。 -/
theorem Result {N : ℕ} (P : BridgePremises N) :
    (∀ k, QuantumYield.quantumYield P.network k =
        TRK.oscillatorStrength P.me P.hbarSq P.E P.x k P.n) ∧
      (∑ k, QuantumYield.quantumYield P.network k) = 1 ∧
      TRK.trkSum P.me P.hbarSq P.E P.x P.n = 1 ∧
      (∀ k, 0 ≤ QuantumYield.quantumYield P.network k ∧
        QuantumYield.quantumYield P.network k ≤ 1) ∧
      (∀ k, 0 < QuantumYield.quantumYield P.network k ↔
        0 < P.network.rate k) ∧
      (∑ k, trkWeight P.E P.x P.n k) = P.hbarSq / (2 * P.me) := by
  obtain ⟨hcons, hbounds, hpos⟩ := QuantumYield.quantum_yield_theorem P.network
  refine ⟨yield_eq_oscillatorStrength P, hcons,
    trk_sum_rule_via_quantumYield P, hbounds, hpos, ?_⟩
  rw [← P.dipoleWeight_eq_sum_trkWeight]
  exact P.dipoleWeight_eq

/-! ## Concrete non-empty witness -/

/-- Energies of the two-level witness: `E 0 = 0`, `E 1 = 1`.

    两能级见证的能级：`E 0 = 0`、`E 1 = 1`。 -/
def twoLevelE : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1

/-- Position matrix of the two-level witness: `x 0 1 = x 1 0 = 2`, diagonal 0.

    两能级见证的位置矩阵：`x 0 1 = x 1 0 = 2`，对角为零。 -/
def twoLevelX : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 2

/-- Concrete admissible bridge data: `mₑ = 1`, `ℏ² = 8`, reference state
    `n = 0`, energies `E = (0,1)`, and position matrix with `x 0 1 = 2`.
    The transition weights are `(0,4)`, the canonical value is
    `2 · (0+4) = 8 = ℏ²/mₑ`, and the weights are nonnegative, so every bridge
    premise holds.

    具体可行桥数据：`mₑ = 1`、`ℏ² = 8`、参考态 `n = 0`、能级 `E = (0,1)`、
    位置矩阵 `x 0 1 = 2`。跃迁权重为 `(0,4)`，正则值为 `2 · (0+4) = 8 = ℏ²/mₑ`，
    权重非负，故全部桥前提成立。 -/
def twoLevelData : BridgePremises 2 where
  me := 1
  hbarSq := 8
  E := twoLevelE
  x := twoLevelX
  n := 0
  me_pos := by norm_num
  hbarSq_pos := by norm_num
  hcanon := by
    unfold TRK.CanonicalCommutator TRK.doubleCommutatorDiag TRK.dipoleWeight
    norm_num [twoLevelE, twoLevelX, Fin.sum_univ_two]
  weight_nonneg := by
    intro k
    fin_cases k <;> norm_num [trkWeight, twoLevelE, twoLevelX]

/-- **Non-empty witness of the main relation.**  On the concrete two-level data
    the oscillator strengths are `(0,1)`, the quantum yields of the constructed
    network are the same `(0,1)`, the left conservation identity and the right
    sum rule both hold, and all bridge premises are satisfied.  This shows that
    `ChemRelation.Result` is not vacuous.

    **主关系的非空见证。** 在具体两能级数据上，振子强度为 `(0,1)`，构造网络的
    量子产率同样是 `(0,1)`，左守恒恒等式与右求和定则同时成立，且全部桥前提
    满足。这说明 `ChemRelation.Result` 非空。 -/
theorem witness_twoLevel_composition :
    (∀ k, QuantumYield.quantumYield twoLevelData.network k =
        TRK.oscillatorStrength 1 8 twoLevelE twoLevelX k 0) ∧
      QuantumYield.quantumYield twoLevelData.network 0 = 0 ∧
      QuantumYield.quantumYield twoLevelData.network 1 = 1 ∧
      TRK.trkSum 1 8 twoLevelE twoLevelX 0 = 1 ∧
      (∑ k, trkWeight twoLevelE twoLevelX 0 k) = 4 ∧
      (∀ k, 0 ≤ trkWeight twoLevelE twoLevelX 0 k) := by
  refine ⟨fun k => yield_eq_oscillatorStrength twoLevelData k, ?_, ?_, ?_, ?_, ?_⟩
  · rw [yield_eq_oscillatorStrength twoLevelData 0]
    norm_num [TRK.oscillatorStrength, twoLevelData, twoLevelE, twoLevelX]
  · rw [yield_eq_oscillatorStrength twoLevelData 1]
    norm_num [TRK.oscillatorStrength, twoLevelData, twoLevelE, twoLevelX]
  · have h := trk_sum_rule_via_quantumYield twoLevelData
    simpa [twoLevelData] using h
  · norm_num [trkWeight, twoLevelE, twoLevelX, Fin.sum_univ_two]
  · intro k
    fin_cases k <;> norm_num [trkWeight, twoLevelE, twoLevelX]

/-! ## Compatibility boundary: the nonnegativity bridge premise is load-bearing -/

/-- Energies of the negative-weight boundary family: `E = (0,1,2)`.

    负权重边界族的能级：`E = (0,1,2)`。 -/
def badE : Fin 3 → ℝ := fun i => if i = 0 then 0 else if i = 1 then 1 else 2

/-- Position matrix of the negative-weight boundary family: reference state
    `n = 1`, with `x 0 1 = 1` and `x 2 1 = 2`, all other entries zero.  The
    transition weights are `(-1, 0, 4)`.

    负权重边界族的位置矩阵：参考态 `n = 1`，`x 0 1 = 1`、`x 2 1 = 2`，其余为零。
    跃迁权重为 `(-1, 0, 4)`。 -/
def badX : Fin 3 → Fin 3 → ℝ := fun k j =>
  if j = 1 then (if k = 0 then 1 else if k = 2 then 2 else 0) else 0

/-- The boundary family satisfies the canonical-commutator input:
    `2 · (-1 + 0 + 4) = 6 = ℏ²/mₑ` at `mₑ = 1`, `ℏ² = 6`.

    边界族满足正则双对易子输入：在 `mₑ = 1`、`ℏ² = 6` 时
    `2 · (-1 + 0 + 4) = 6 = ℏ²/mₑ`。 -/
theorem bad_hcanon : TRK.CanonicalCommutator 1 6 badE badX 1 := by
  unfold TRK.CanonicalCommutator TRK.doubleCommutatorDiag TRK.dipoleWeight
  norm_num [badE, badX, Fin.sum_univ_three]

/-- The boundary family still saturates the TRK sum rule: `∑_k f_{k1} = 1`,
    by the accepted right theorem `TRK.trk_sum_rule`.

    边界族仍满足 TRK 求和定则：由已接受的右定理 `TRK.trk_sum_rule` 得
    `∑_k f_{k1} = 1`。 -/
theorem bad_trkSum : TRK.trkSum 1 6 badE badX 1 = 1 :=
  TRK.Card.card_trk_sum_rule (me := 1) (hbarSq := 6) (E := badE) (x := badX) (n := 1)
    (by norm_num) (by norm_num) bad_hcanon

/-- **Boundary: the left network does not exist for the negative-weight
    family.**  No `QuantumYield.ParallelDecayNetwork (Fin 3)` can have channel
    rates equal to the weights `(-1, 0, 4)`, because `rate_nonneg` fails at
    channel `0`.  Since the TRK sum rule nevertheless holds
    (`bad_trkSum`), the left theorem cannot be applied here: the composition is
    conditional on the nonnegativity bridge premise `weight_nonneg`.

    **边界：负权重族不存在左网络。** 不存在通道速率等于权重 `(-1, 0, 4)` 的
    `QuantumYield.ParallelDecayNetwork (Fin 3)`，因为通道 `0` 处 `rate_nonneg`
    失败。由于 TRK 求和定则仍然成立（`bad_trkSum`），左定理在此不能使用：
    组合以非负性桥前提 `weight_nonneg` 为条件。 -/
theorem bad_no_network :
    ¬ ∃ M : QuantumYield.ParallelDecayNetwork (Fin 3),
        ∀ k, M.rate k = trkWeight badE badX 1 k := by
  rintro ⟨M, hM⟩
  have h0 : M.rate 0 = -1 := by
    rw [hM 0]
    norm_num [trkWeight, badE, badX]
  have hnonneg : 0 ≤ M.rate 0 := M.rate_nonneg 0
  linarith

/-! ## Compatibility boundary: the canonical-commutator premise is load-bearing -/

/-- Zero position matrix of the truncated (diagonal-only) family.

    截断（仅对角）族的零位置矩阵。 -/
def zeroX : Fin 2 → Fin 2 → ℝ := fun _ _ => 0

/-- The truncated family has zero summed strength, so it fails the TRK sum rule:
    this is the right artifact's `TRK.witness_truncated_fails`.

    截断族的求和强度为零，故不满足 TRK 求和定则；对应右工件的
    `TRK.witness_truncated_fails`。 -/
theorem truncated_weight_zero : TRK.trkSum 1 8 twoLevelE zeroX 0 = 0 := by
  unfold TRK.trkSum TRK.oscillatorStrength
  norm_num [twoLevelE, zeroX]

/-- **Boundary: the truncated family has no left network either.**  All
    transition weights vanish, so a `ParallelDecayNetwork` with those rates
    would violate `total_pos`.  Together with `truncated_weight_zero` this shows
    that the canonical-commutator input is load-bearing on both sides: without
    it neither the right sum rule nor the left construction is available.

    **边界：截断族同样没有左网络。** 全部跃迁权重为零，故以这些速率为通道速率的
    `ParallelDecayNetwork` 会违反 `total_pos`。与 `truncated_weight_zero` 合起来
    说明正则双对易子输入在两侧都是必需的：没有它，右求和定则与左构造都不可用。 -/
theorem truncated_no_network :
    ¬ ∃ M : QuantumYield.ParallelDecayNetwork (Fin 2),
        ∀ k, M.rate k = trkWeight twoLevelE zeroX 0 k := by
  rintro ⟨M, hM⟩
  have hzero : (∑ k : Fin 2, M.rate k) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [hM k]
    norm_num [trkWeight, zeroX]
  have hpos : 0 < ∑ k : Fin 2, M.rate k := M.total_pos
  linarith

end ChemRelation
