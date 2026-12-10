/-
  ChemRelation — main relation statements between

  * TH-000088 "Thomas–Reiche–Kuhn Oscillator-Strength Sum Rule" (`TRK`),
    primary card result `TRK.Card.card_trk_sum_rule`
    ($\sum_m f_{mn}=1$ under `TRK.CanonicalCommutator`), and
  * TH-000096 "Fluorescence Phasor Universal Semicircle" (`PHASOR`),
    primary card result
    `PHASOR.single_exponential_phasor_on_semicircle` and the mixture theorem
    `PHASOR.mixture_of_single_exponentials_mem_disk`
    (a nonnegative normalised mixture of single-exponential phasors lies in
    the universal disk).

  ## What is and is not claimed

  The two cards share no parameter: the left card has energies, position
  matrix elements, $m_e$ and $\hbar^2$, while the right card has lifetimes,
  a modulation frequency and an intensity amplitude.  What is proved here is
  a **conditional composition**:

  * the left card's ground-state oscillator strengths
    $f_{k n_0}=2m_e(E_k-E_{n_0})|x_{k n_0}|^2/\hbar^2$ are nonnegative and
    sum to one (`sum_weights_eq_one`);
  * if these weights are used as the intensity fractions of a finite mixture
    of single-exponential phasors `singlePhasor (τ k) ω`, then the composite
    phasor lies in `PHASOR.phasorDisk` (`weightedPhasor_mem_disk`);
  * at zero modulation frequency the composite phasor is `(1,0)`, so the left
    card's sum rule is exactly the DC normalisation of the phasor
    (`dc_bridgePhasor_eq`);
  * the bridge is not unconditional: at an excited state the left card's
    oscillator strengths can be negative and do not sum to one, so the right
    card's nonnegative-mixture hypothesis fails
    (`compatibility_boundary`).

  No claim is made that the two cards are equivalent, that one implies the
  other without the bridge, or that fluorescence intensity fractions are
  physically equal to absorption oscillator strengths.  The latter is a
  modelling identification and is recorded as a premise gap.

  ## Layout / 模块布局

  * `Proofs/LeftInterface.lean` — TH-000088 accepted artifact (submission
    `sub_292b4459d0e79bd249270a80`, repo commit
    `2caeb7e3a17581b331298d0f12d81c49230eae59`), namespace `TRK`;
  * `Proofs/RightInterface.lean` — TH-000096 accepted artifact (submission
    `sub_96b5e50d1b3111b851bfe80b`, repo commit
    `0fee86caedfb738aa15a0dcb495da8613a4938cb`), namespace `PHASOR`;
  * `Definitions.lean` — bridge `OscillatorPhasorBridge` and the composite
    phasor `bridgePhasor`;
  * `Proofs.lean` — nonnegativity, normalisation, the main composition, the
    DC corollary, boundary lemmas and the concrete three-level witness;
  * `Statements.lean` — this file: `ChemRelation.Result`,
    `ChemRelation.compatibility_boundary` and `ChemRelation.Examples`;
  * `Theory.lean` — root module.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

namespace ChemRelation

/-- **Main declaration `ChemRelation.Result`** (Chinese): for every explicit
`OscillatorPhasorBridge`:

1. the bridge weights sum to one (the left card's Thomas–Reiche–Kuhn sum rule
   at the designated ground state);
2. the oscillator-strength-weighted mixture of single-exponential phasors
   lies in the right card's universal disk;
3. at zero modulation frequency the composite phasor is `(1,0)`;
4. there exists a concrete non-empty bridge whose composite phasor is in the
   disk;
5. at an excited state the left card's oscillator strengths can be negative,
   so the bridge's ground-state/nonnegativity premise cannot be dropped.

Every bridge premise (ground state, weight identification, component
identification, canonical commutator, positivity) is an explicit field of
`OscillatorPhasorBridge`, not a global axiom.

**主声明 `ChemRelation.Result`**：对每个显式 `OscillatorPhasorBridge`：

1. 桥权重之和为 1（左端 Thomas–Reiche–Kuhn 求和定则在指定基态处的结论）；
2. 以基态振子强度为权重的单指数相量混合位于右端普适圆盘内；
3. 在零调制频率处复合相量为 `(1,0)`；
4. 存在具体的非空桥，其复合相量落在圆盘内；
5. 在激发态左端振子强度可以为负，因此桥的基态/非负性前提不能删除。

所有桥前提（基态、权重识别、分量识别、正则对易子、正性）都是
`OscillatorPhasorBridge` 的显式字段，不是全局公理。 -/
theorem Result :
    (∀ B : OscillatorPhasorBridge, (∑ k, B.w k) = 1) ∧
      (∀ B : OscillatorPhasorBridge,
        PHASOR.mixturePhasor B.w B.component ∈ PHASOR.phasorDisk) ∧
      (∀ (B : OscillatorPhasorBridge), B.ω = 0 →
        bridgePhasor B = PHASOR.mkPhasor 1 0) ∧
      (∃ B : OscillatorPhasorBridge,
        PHASOR.mixturePhasor B.w B.component ∈ PHASOR.phasorDisk) ∧
      (¬ (∀ k : Fin 2, 0 ≤ TRK.oscillatorStrength 1 8 twoLevelE twoLevelX k 1)) := by
  refine ⟨sum_weights_eq_one, weightedPhasor_mem_disk, dc_bridgePhasor_eq,
    ⟨witnessBridge, weightedPhasor_mem_disk witnessBridge⟩,
    excited_state_weights_not_nonneg⟩

/-- **Compatibility boundary / exclusion point** (Chinese): the conditional
composition cannot be extended to an arbitrary state.  At the excited state
`n=1` of the two-level example the oscillator strength `f_{0,1}` is `-1` and
the total strength is `-1`, so the right card's nonnegative-normalised
mixture hypotheses fail.

**相容性边界/排除点**：条件组合不能推广到任意态。在二能级例子的激发态
`n=1` 处，振子强度 `f_{0,1}` 为 `-1`，总强度为 `-1`，因此右端卡片的
非负归一化混合假设失效。 -/
theorem compatibility_boundary :
    (¬ (∀ k : Fin 2, 0 ≤ TRK.oscillatorStrength 1 8 twoLevelE twoLevelX k 1)) ∧
      TRK.trkSum 1 8 twoLevelE twoLevelX 1 = -1 :=
  ⟨excited_state_weights_not_nonneg, excited_state_sum_eq_neg_one⟩

/-- **Concrete non-empty witness** (Chinese): with `N=3`, `m_e=1`, `ℏ²=6`,
`E=(0,1,2)`, `x_{10}=x_{01}=x_{20}=x_{02}=1`, `τ=(1,1,2)` and `ω=1`, the
weights are `(0,1/3,2/3)` and the composite phasor is exactly
`(3/10, 13/30)`, which lies in the universal disk:
$(3/10-1/2)^2+(13/30)^2=41/180<1/4$.

**具体非空见证**：取 `N=3`、`m_e=1`、`ℏ²=6`、`E=(0,1,2)`、
`x_{10}=x_{01}=x_{20}=x_{02}=1`、`τ=(1,1,2)`、`ω=1`，权重为
`(0,1/3,2/3)`，复合相量恰为 `(3/10, 13/30)`，位于普适圆盘内：
$(3/10-1/2)^2+(13/30)^2=41/180<1/4$。 -/
theorem Examples :
    PHASOR.mixturePhasor witnessW witnessComponent =
        PHASOR.mkPhasor (3 / 10) (13 / 30) ∧
      PHASOR.mixturePhasor witnessW witnessComponent ∈ PHASOR.phasorDisk :=
  ⟨witnessBridge_phasor_eq, witnessBridge_mem_disk_and_values.1⟩

end ChemRelation
