/-
  Relation artifact — bridge proofs.

  This module proves the technical lemmas that

  * identify the left artifact's concrete two-state data with the right
    artifact's canonical ensemble objects (`leftInitial`, `leftFinal`);
  * establish the *general finite non-degenerate Jarzynski identity* in the
    right artifact's language:
    `∑_i p_i exp(-β (E_f(i) - E_i(i))) = Z_f(β) / Z_i(β)`;
  * rewrite that identity in the right artifact's free-energy form
    `exp(-β ΔF) = Z_f / Z_i` with `ΔF = F_f - F_i`;
  * specialize everything to the left artifact's declared instance
    (`β = 1`, energies `(0,1) → (2,0)`, work `(2,-1)`).

  本模块证明把左工件具体二态数据与右工件正则系综对象对应起来的技术引理，
  建立右工件语言下的一般有限非简并 Jarzynski 恒等式，并把它改写为自由能形式，
  最后特化到左工件声明的实例。
-/
import Definitions

open scoped BigOperators

namespace ChemRelation

/-! ## B1–B5 for the concrete left pair -/

/-- **B1 discharge.** The left initial and final ensembles are copies of the
same `Bool`-labelled microstate set, so the final energy is a function on the
initial labels.

    **B1 落实。** 左初始与末态系综是同一 `Bool` 标签微观状态集的副本，
    故末态能量是初始标签上的函数。-/
theorem left_sharedLabelledStates : sharedLabelledStates leftInitial :=
  sharedLabelledStates_of leftInitial

/-- **B4 discharge.** The left artifact's work function is exactly the
final-minus-initial energy difference on the same label.

    **B4 落实。** 左工件的功函数正是同一标签上的末态减初态能量差。-/
theorem left_work_is_energy_difference :
    Jarzynski.work = workOf leftInitial leftFinal := by
  funext i
  cases i <;>
    simp [Jarzynski.work, workOf, leftInitial, leftFinal, Jarzynski.initial, Jarzynski.final,
      Jarzynski.ensemble]

/-- **B4 witness form.** `W_i = E_f(i) - E_i(i)` for the left pair.

    **B4 见证形式。** 左数据满足 `W_i = E_f(i) - E_i(i)`。-/
theorem left_work_eq_energy_diff (i : Bool) :
    Jarzynski.work i = leftFinal.energy i - leftInitial.energy i :=
  congrFun left_work_is_energy_difference i

/-- **B5 discharge.** The left initial probability vector is the right
canonical (Boltzmann) distribution of the mapped initial ensemble.

    **B5 落实。** 左初始概率向量是映射后初始系综的右侧正则（Boltzmann）分布。-/
theorem leftInitial_prob_eq :
    Jarzynski.initial.prob = leftInitial.probAt leftInitial.beta := by
  funext i
  cases i <;>
    simp [CANON.Ensemble.probAt, CANON.Ensemble.partitionAt, leftInitial, Jarzynski.initial,
      Jarzynski.ensemble, ChemLean.Kernel.DiscreteEnsemble.prob,
      ChemLean.Kernel.DiscreteEnsemble.boltzmannWeight,
      ChemLean.Kernel.DiscreteEnsemble.partitionFunction, one_mul]

/-- The left initial partition function is the mapped canonical partition
function at `β = 1`.

    左初始配分函数等于映射后正则配分函数在 `β = 1` 处的取值。-/
theorem leftInitial_partition_at_one :
    leftInitial.partitionAt 1 = Jarzynski.initial.partitionFunction := by
  simp [CANON.Ensemble.partitionAt, leftInitial, Jarzynski.initial, Jarzynski.ensemble,
    ChemLean.Kernel.DiscreteEnsemble.partitionFunction,
    ChemLean.Kernel.DiscreteEnsemble.boltzmannWeight, one_mul]

/-- The left final partition function is the mapped canonical partition
function at `β = 1`.

    左末态配分函数等于映射后正则配分函数在 `β = 1` 处的取值。-/
theorem leftFinal_partition_at_one :
    leftFinal.partitionAt 1 = Jarzynski.final.partitionFunction := by
  simp [CANON.Ensemble.partitionAt, leftFinal, Jarzynski.final, Jarzynski.ensemble,
    ChemLean.Kernel.DiscreteEnsemble.partitionFunction,
    ChemLean.Kernel.DiscreteEnsemble.boltzmannWeight, one_mul]

/-- The left initial partition function is the mapped canonical partition
function at the shared inverse temperature.

    左初始配分函数等于映射后正则配分函数在共享逆温度处的取值。-/
theorem leftInitial_partition_at_leftBeta :
    leftInitial.partitionAt leftInitial.beta = Jarzynski.initial.partitionFunction := by
  rw [leftInitial_beta]
  exact leftInitial_partition_at_one

/-- The left final partition function is the mapped canonical partition
function at the shared inverse temperature.

    左末态配分函数等于映射后正则配分函数在共享逆温度处的取值。-/
theorem leftFinal_partition_at_leftBeta :
    leftFinal.partitionAt leftInitial.beta = Jarzynski.final.partitionFunction := by
  rw [leftInitial_beta]
  exact leftFinal_partition_at_one

/-- The left work average is the mapped Jarzynski work average.

    左功平均等于映射后的 Jarzynski 功平均。-/
theorem left_expWork_eq_jarWorkAvg :
    Jarzynski.expWork = jarWorkAvg leftInitial leftFinal.energy := by
  unfold Jarzynski.expWork jarWorkAvg ChemLean.Kernel.DiscreteEnsemble.ensembleAverage
  apply Finset.sum_congr rfl
  intro i _
  rw [← leftInitial_prob_eq]
  have hw : leftFinal.energy i - leftInitial.energy i = Jarzynski.work i :=
    (left_work_eq_energy_diff i).symm
  rw [hw]
  simp only [neg_mul]
  rfl

/-! ## The general finite non-degenerate Jarzynski identity -/

/-- **General work-average identity.** For every finite nonempty canonical
ensemble `C_i` and every final energy function `E_f` on the same labels,
the canonical work average equals the partition-function ratio `Z_f / Z_i`:
`∑_i (e^{-βE_i}/Z_i) exp(-β(E_f(i)-E_i(i))) = Z_f/Z_i`.

This is the finite non-degenerate Jarzynski equality before taking logarithms
and before identifying `Z_f/Z_i` with `exp(-βΔF)`.

    **一般功平均恒等式。** 对任意有限非空正则系综 `C_i` 与同一标签上的任意末态
    能量函数 `E_f`，正则功平均等于配分函数比 `Z_f / Z_i`。这是取对数前、且未把
    `Z_f/Z_i` 认同为 `exp(-βΔF)` 的有限非简并 Jarzynski 等式。-/
theorem jarWorkAvg_eq_partition_ratio {ι : Type*} [Fintype ι]
    (Ci : CANON.Ensemble ι) (Ef : ι → ℝ) :
    jarWorkAvg Ci Ef = (finalEnsemble Ci Ef).partitionAt Ci.beta / Ci.partitionAt Ci.beta := by
  have hZi : Ci.partitionAt Ci.beta ≠ 0 := ne_of_gt (Ci.partitionAt_pos Ci.beta)
  unfold jarWorkAvg
  rw [show (finalEnsemble Ci Ef).partitionAt Ci.beta =
      ∑ i : ι, Real.exp (-(Ci.beta * Ef i)) from rfl]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  show Real.exp (-(Ci.beta * Ci.energy i)) / Ci.partitionAt Ci.beta *
      Real.exp (-(Ci.beta * (Ef i - Ci.energy i))) =
      Real.exp (-(Ci.beta * Ef i)) / Ci.partitionAt Ci.beta
  have hprod : Real.exp (-(Ci.beta * Ci.energy i)) *
      Real.exp (-(Ci.beta * (Ef i - Ci.energy i))) = Real.exp (-(Ci.beta * Ef i)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  field_simp
  exact hprod

/-- **Free-energy form of the Jarzynski equality.** With the right artifact's
Helmholtz free energy `F(β) = -(ln Z(β))/β`, the partition-function ratio is
`exp(-β ΔF)`:
`exp(-β (F_f - F_i)) = ∑_i p_i exp(-β W_i)`.

    **Jarzynski 等式的自由能形式。** 用右工件的 Helmholtz 自由能
    `F(β) = -(ln Z(β))/β`，配分函数比即 `exp(-β ΔF)`。-/
theorem jar_exp_freeEnergy {ι : Type*} [Fintype ι]
    (Ci : CANON.Ensemble ι) (Ef : ι → ℝ) :
    Real.exp (-(Ci.beta * jarFreeEnergyDiff Ci Ef)) = jarWorkAvg Ci Ef := by
  rw [jarWorkAvg_eq_partition_ratio Ci Ef]
  unfold jarFreeEnergyDiff CANON.Ensemble.freeEnergyAt
  have hb : Ci.beta ≠ 0 := ne_of_gt Ci.beta_pos
  have hZf : 0 < (finalEnsemble Ci Ef).partitionAt Ci.beta :=
    (finalEnsemble Ci Ef).partitionAt_pos Ci.beta
  have hZi : 0 < Ci.partitionAt Ci.beta := Ci.partitionAt_pos Ci.beta
  rw [show -(Ci.beta * (-(Real.log ((finalEnsemble Ci Ef).partitionAt Ci.beta)) / Ci.beta -
      -(Real.log (Ci.partitionAt Ci.beta)) / Ci.beta)) =
      Real.log ((finalEnsemble Ci Ef).partitionAt Ci.beta) -
        Real.log (Ci.partitionAt Ci.beta) by
    field_simp
    ring]
  rw [Real.exp_sub, Real.exp_log hZf, Real.exp_log hZi]

/-! ## Specialization to the left artifact's declared instance -/

/-- **B6 discharge.** The left artifact's `deltaF = -ln Z_f + ln Z_i` equals
the right artifact's free-energy difference at the shared `β = 1`:
`ΔF = F_f(1) - F_i(1)`.

    **B6 落实。** 左工件的 `deltaF = -ln Z_f + ln Z_i` 等于共享 `β = 1` 处右工件
    的自由能差 `ΔF = F_f(1) - F_i(1)`。-/
theorem left_deltaF_eq :
    Jarzynski.deltaF = jarFreeEnergyDiff leftInitial leftFinal.energy := by
  unfold Jarzynski.deltaF jarFreeEnergyDiff CANON.Ensemble.freeEnergyAt
  rw [show (finalEnsemble leftInitial leftFinal.energy).partitionAt leftInitial.beta =
      leftFinal.partitionAt leftFinal.beta from rfl]
  rw [leftInitial_beta, leftFinal_beta, leftInitial_partition_at_one, leftFinal_partition_at_one]
  norm_num

/-- The left work average equals the right partition-function ratio of the two
mapped canonical ensembles.

    左功平均等于两个映射正则系综的配分函数比。-/
theorem left_expWork_eq_ratio :
    Jarzynski.expWork =
      leftFinal.partitionAt leftInitial.beta / leftInitial.partitionAt leftInitial.beta := by
  rw [left_expWork_eq_jarWorkAvg, jarWorkAvg_eq_partition_ratio]
  rfl

/-- **The left Jarzynski equality in the right artifact's language.**
`exp(-β ΔF) = expWork` with `ΔF` the right free-energy difference and `expWork`
the left artifact's declared work average.

    **右工件语言下的左 Jarzynski 等式。** 其中 `ΔF` 为右自由能差，`expWork` 为
    左工件声明的功平均。-/
theorem left_jarzynski_identity :
    Real.exp (-(leftInitial.beta * jarFreeEnergyDiff leftInitial leftFinal.energy)) =
      Jarzynski.expWork := by
  rw [jar_exp_freeEnergy, ← left_expWork_eq_jarWorkAvg]

/-- The right-artifact derivation and the left artifact's own
`Jarzynski.two_state_equality` give the same numerical value for the mapped
protocol.

    右工件推导与左工件自身的 `Jarzynski.two_state_equality` 在映射协议上给出
    同一个数值。-/
theorem left_identity_value :
    Real.exp (-(leftInitial.beta * jarFreeEnergyDiff leftInitial leftFinal.energy)) =
      (1 + Real.exp (-2)) / (1 + Real.exp (-1)) := by
  rw [left_jarzynski_identity, Jarzynski.two_state_equality.2]

/-- **The bundled bridge premise is discharged** for the left `Bool` protocol.

    **桥前提合取被落实。** 对左 `Bool` 协议，B1–B6 全部成立。-/
theorem bridgePremise_holds : bridgePremise :=
  ⟨left_sharedLabelledStates, unitDegeneracy_holds leftInitial leftFinal, left_sharedBeta,
    left_work_is_energy_difference, leftInitial_prob_eq, left_deltaF_eq⟩

end ChemRelation
