/-
  Relation artifact — statements, main declaration, concrete witness, and
  exclusion points.

  Main declaration `ChemRelation.Result` bundles the proved relation:

  * the general finite non-degenerate Jarzynski work-average identity in the
    right artifact's language: `∑_i p_i exp(-β W_i) = Z_f/Z_i` for every
    finite nonempty canonical ensemble and every final energy function on the
    same labels;
  * its free-energy form `exp(-β ΔF) = ∑_i p_i exp(-β W_i)` with the right
    artifact's Helmholtz free energy;
  * the six bridge premises instantiated for the left artifact's concrete
    two-state protocol: work is the energy difference, the initial vector is
    canonical, the free-energy difference matches, and the work average equals
    the partition-function ratio;
  * the left artifact's own Jarzynski equality, recovered in the right
    artifact's language.

  The exclusion lemmas show that the bridges are not decorative: replacing the
  work values by a constant (`W ≡ 0`) or replacing the canonical initial
  distribution by a uniform one breaks the identity, so the two sides are
  distinguishable exactly when a bridge premise fails.

  本文件给出主声明 `ChemRelation.Result`、具体非空见证以及排除点引理。
-/
import Proofs

open scoped BigOperators

namespace ChemRelation

/-! ## Main declaration -/

/-- **Main relation result.** On the shared candidate space (a finite nonempty
labelled microstate set, two energy functions on the same labels, unit
degeneracy, a common inverse temperature `β > 0`, the initial state in the
canonical distribution, and the work equal to the final-minus-initial energy
difference), the following hold simultaneously:

1. the general finite non-degenerate Jarzynski work average equals the
   partition-function ratio `Z_f/Z_i`;
2. the same identity in free-energy form `exp(-βΔF) = ∑_i p_i exp(-βW_i)`;
3. for the left artifact's declared `Bool` protocol, work is the
   final-minus-initial energy difference (bridge B4);
4. the left initial probability vector is the mapped canonical distribution
   (bridge B5);
5. the left `ΔF = -ln Z_f + ln Z_i` equals the right free-energy difference at
   `β = 1` (bridge B6);
6. the left work average equals the mapped partition-function ratio;
7. the left Jarzynski equality holds in the right artifact's language.

    **主关系结论。** 在共享候选空间（有限非空带标签微观状态集、同一标签上的两个
    能量函数、单位简并、公共逆温度 `β > 0`、初始态为正则分布、功等于末态减初态
    能量差）上，以下七条同时成立：一般有限非简并 Jarzynski 功平均等于配分函数比
    `Z_f/Z_i`；其自由能形式 `exp(-βΔF) = ∑_i p_i exp(-βW_i)`；左工件声明的
    `Bool` 协议满足功等于能量差；左初始概率向量为映射后的正则分布；左
    `ΔF = -ln Z_f + ln Z_i` 等于 `β = 1` 处右自由能差；左功平均等于映射后的
    配分函数比；左 Jarzynski 等式在右工件语言下成立；桥前提合取 `bridgePremise`（B1–B6）
    被落实。-/
theorem Result :
    (∀ {ι : Type*} [Fintype ι] (Ci : CANON.Ensemble ι) (Ef : ι → ℝ),
        jarWorkAvg Ci Ef =
            (finalEnsemble Ci Ef).partitionAt Ci.beta / Ci.partitionAt Ci.beta ∧
          Real.exp (-(Ci.beta * jarFreeEnergyDiff Ci Ef)) = jarWorkAvg Ci Ef) ∧
      Jarzynski.work = workOf leftInitial leftFinal ∧
      Jarzynski.initial.prob = leftInitial.probAt leftInitial.beta ∧
      Jarzynski.deltaF = jarFreeEnergyDiff leftInitial leftFinal.energy ∧
      Jarzynski.expWork =
        leftFinal.partitionAt leftInitial.beta / leftInitial.partitionAt leftInitial.beta ∧
      Real.exp (-(leftInitial.beta * jarFreeEnergyDiff leftInitial leftFinal.energy)) =
        Jarzynski.expWork ∧
      bridgePremise :=
  ⟨fun Ci Ef => ⟨jarWorkAvg_eq_partition_ratio Ci Ef, jar_exp_freeEnergy Ci Ef⟩,
    left_work_is_energy_difference, leftInitial_prob_eq, left_deltaF_eq,
    left_expWork_eq_ratio, left_jarzynski_identity, bridgePremise_holds⟩

/-! ## Concrete non-empty witness -/

/-- **Non-empty witness of the main relation.** The left artifact's declared
two-state protocol (`β = 1`, energies `(0,1) → (2,0)`, work `(2,-1)`) satisfies
every part of the bridge, and its work average has the concrete value
`(1+e^{-2})/(1+e^{-1})`, which lies strictly between `0` and `1`. Hence the main
relation is not vacuous.

    **主关系的非空见证。** 左工件声明的二态协议（`β = 1`、能级 `(0,1) → (2,0)`、
    功 `(2,-1)`）满足全部桥前提，其功平均取具体值 `(1+e^{-2})/(1+e^{-1})`，
    严格位于 `0` 与 `1` 之间。故主关系非空。-/
theorem witness_leftInstance :
    Jarzynski.expWork =
        leftFinal.partitionAt leftInitial.beta / leftInitial.partitionAt leftInitial.beta ∧
      Jarzynski.expWork = (1 + Real.exp (-2)) / (1 + Real.exp (-1)) ∧
      0 < Jarzynski.expWork ∧ Jarzynski.expWork < 1 ∧ bridgePremise := by
  refine ⟨left_expWork_eq_ratio, ?_, ?_, ?_, bridgePremise_holds⟩
  · rw [left_expWork_eq_ratio, leftInitial_partition_at_leftBeta, leftFinal_partition_at_leftBeta,
      Jarzynski.partition_values.1, Jarzynski.partition_values.2]
  · rw [left_expWork_eq_ratio]
    exact div_pos (leftFinal.partitionAt_pos leftInitial.beta)
      (leftInitial.partitionAt_pos leftInitial.beta)
  · rw [left_expWork_eq_ratio, leftInitial_partition_at_leftBeta, leftFinal_partition_at_leftBeta,
      Jarzynski.partition_values.1, Jarzynski.partition_values.2]
    rw [div_lt_one (by linarith [Real.exp_pos (-1)])]
    linarith [Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < -1)]

/-- The concrete value of the right-theoretic free-energy form on the left
protocol is the same number.

    右理论自由能形式在左协议上的具体取值是同一个数。-/
theorem witness_freeEnergy_value :
    Real.exp (-(leftInitial.beta * jarFreeEnergyDiff leftInitial leftFinal.energy)) =
      (1 + Real.exp (-2)) / (1 + Real.exp (-1)) :=
  left_identity_value

/-! ## Exclusion points / compatibility boundary -/

/-- **Exclusion point: the constant work assignment breaks the identity.** If
the work values are replaced by `0` while the right-theoretic partition ratio is
kept, the Jarzynski average becomes `∑_i p_i = 1`, which is strictly larger than
`Z_f/Z_i < 1`. Therefore bridge B4 (`W_i = E_f(i) - E_i(i)`) is a genuine
premise, not a definitional triviality: outside it the two sides are
distinguishable.

    **排除点：常值功赋值破坏恒等式。** 若把功值换成 `0` 而保留右理论配分函数比，
    Jarzynski 平均变成 `∑_i p_i = 1`，严格大于 `Z_f/Z_i < 1`。故桥前提 B4
    （`W_i = E_f(i) - E_i(i)`）是真实前提而非定义性平凡；在其之外两侧可区分。-/
theorem zeroWork_not_identity :
    (∑ i : Bool, leftInitial.probAt leftInitial.beta i) ≠
      leftFinal.partitionAt leftInitial.beta / leftInitial.partitionAt leftInitial.beta := by
  intro h
  rw [leftInitial.sum_probAt] at h
  rw [leftInitial_partition_at_leftBeta, leftFinal_partition_at_leftBeta,
    Jarzynski.partition_values.1, Jarzynski.partition_values.2] at h
  have hlt : (1 + Real.exp (-2)) / (1 + Real.exp (-1)) < 1 := by
    rw [div_lt_one (by linarith [Real.exp_pos (-1)])]
    linarith [Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < -1)]
  linarith

/-- **Exclusion point: a non-canonical initial distribution breaks the
identity.** Replacing the canonical initial probabilities by the uniform
distribution `(1/2, 1/2)` makes the work average larger than `1`, while the
right-theoretic partition ratio stays below `1`. Therefore bridge B5
(`p` is canonical) is a genuine premise: outside it the left average and the
right partition ratio are distinguishable.

    **排除点：非正则初始分布破坏恒等式。** 把正则初始概率换成均匀分布
    `(1/2, 1/2)` 会使功平均大于 `1`，而右理论配分函数比仍小于 `1`。故桥前提 B5
    （`p` 为正则分布）是真实前提；在其之外左平均与右配分函数比可区分。-/
theorem uniformInitial_not_identity :
    (∑ i : Bool, (1 / 2 : ℝ) *
        Real.exp (-(1 * (leftFinal.energy i - leftInitial.energy i)))) ≠
      leftFinal.partitionAt leftInitial.beta / leftInitial.partitionAt leftInitial.beta := by
  intro h
  have hlt : leftFinal.partitionAt leftInitial.beta /
      leftInitial.partitionAt leftInitial.beta < 1 := by
    rw [leftInitial_partition_at_leftBeta, leftFinal_partition_at_leftBeta,
      Jarzynski.partition_values.1, Jarzynski.partition_values.2]
    rw [div_lt_one (by linarith [Real.exp_pos (-1)])]
    linarith [Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < -1)]
  have hgt : 1 < ∑ i : Bool, (1 / 2 : ℝ) *
      Real.exp (-(1 * (leftFinal.energy i - leftInitial.energy i))) := by
    rw [Fintype.sum_bool]
    simp [leftFinal, leftInitial, Jarzynski.final, Jarzynski.initial, Jarzynski.ensemble]
    linarith [Real.exp_pos (-2), Real.add_one_le_exp 1]
  linarith

end ChemRelation
