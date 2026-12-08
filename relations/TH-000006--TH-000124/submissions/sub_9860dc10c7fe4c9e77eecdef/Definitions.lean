/-
  Relation artifact — TH-000006 (Jarzynski Equality)
  versus TH-000124 (Canonical Partition Function and Thermodynamic Response).

  This module fixes the symbol mapping and the explicit bridge premises used by
  `Proofs.lean` and `Statements.lean`.

  Symbol mapping (符号映射):

  * `ι`  : the shared finite labelled microstate index type.  The left
           artifact's `DiscreteEnsemble Bool` and the right artifact's
           `CANON.Ensemble ι` are placed on the same labelled index set; the
           final-state energy is a function `Ef : ι → ℝ` on the *same* labels,
           which encodes the bijection between the initial and final
           microstates used by the finite Jarzynski protocol.
  * `β`  : the inverse temperature.  The left instance fixes `β = 1`; the
           right artifact carries a general `β > 0`.  The bridge keeps the same
           real number, so the left instance is the `β = 1` specialization.
  * `p_i` (left `Jarzynski.initial.prob`) ↔ `CANON.Ensemble.probAt β i`
           (right canonical/Boltzmann probability).
  * `W_i` (left `Jarzynski.work`) ↔ `workOf C_i C_f i = E_f(i) - E_i(i)`
           (final minus initial energy on the same label).
  * `ΔF` (left `Jarzynski.deltaF = -ln Z_f + ln Z_i`) ↔
           `jarFreeEnergyDiff C_i E_f = F_f(β) - F_i(β)` with the right
           artifact's `CANON.Ensemble.freeEnergyAt β = -(ln Z(β))/β`
           (the Helmholtz free energy, `k_B T = 1/β`).
  * `expWork` (left) ↔ `jarWorkAvg C_i E_f = ∑_i p_i exp(-β W_i)`.

  Bridge premises (桥前提), kept explicit and discharged rather than hidden:

  * B1 `sharedLabelledStates` : the initial and final states are indexed by the
    same finite nonempty label set, the final energy being a function on the
    initial labels (a bijection by construction).  Built into the type of
    `jarWorkAvg`; for the concrete left pair it is the identity labelling on
    `Bool`.
  * B2 `unitDegeneracy` : both artifacts use unit degeneracy, so the partition
    functions are the card's `Z = ∑ exp(-β E_i)` without degeneracy factors.
  * B3 `sharedBeta` : the initial and final ensembles carry the same inverse
    temperature `β > 0`.
  * B4 `workIsEnergyDifference` : the work value of label `i` is the final minus
    initial energy on that label, `W_i = E_f(i) - E_i(i)`.
  * B5 `canonicalInitial` : the initial probability vector is the canonical
    (Boltzmann) distribution at the shared `β`.
  * B6 `freeEnergyIsLogPartitionRatio` : the left free-energy difference
    `-ln Z_f + ln Z_i` is the difference of the right Helmholtz free energies at
    the shared `β` (this is the `β = 1`, `k_B T = 1` specialization of the
    left card's reduced free energy).
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Algebra.BigOperators.Field

open scoped BigOperators

namespace ChemRelation

/-! ## Symbol mapping -/

/-- The canonical ensemble with the given final energy function on the *same*
labelled microstates and the *same* inverse temperature as the initial
ensemble.  This is the right artifact's object standing for the final
equilibrium state of the left protocol.

    与初始系综共享同一带标签微观状态集与同一逆温度的末态正则系综；
    这是右工件中代表左协议末平衡态的对象。-/
noncomputable def finalEnsemble {ι : Type*} [Fintype ι] (Ci : CANON.Ensemble ι)
    (Ef : ι → ℝ) : CANON.Ensemble ι where
  energy := Ef
  beta := Ci.beta
  beta_pos := Ci.beta_pos
  nonempty := Ci.nonempty

/-- The Jarzynski work average `∑_i p_i exp(-β W_i)` in the right artifact's
language, where `p_i` is the canonical probability of the initial ensemble and
`W_i = E_f(i) - E_i(i)` is the final-minus-initial energy on the same label.

    右工件语言下的 Jarzynski 功平均 `∑_i p_i exp(-β W_i)`：`p_i` 为初始系综的
    正则概率，`W_i = E_f(i) - E_i(i)` 为同一标签上的末态减初态能量。-/
noncomputable def jarWorkAvg {ι : Type*} [Fintype ι] (Ci : CANON.Ensemble ι)
    (Ef : ι → ℝ) : ℝ :=
  ∑ i : ι, Ci.probAt Ci.beta i * Real.exp (-(Ci.beta * (Ef i - Ci.energy i)))

/-- Free-energy difference of the protocol in the right artifact's language:
`ΔF = F_f(β) - F_i(β)` at the shared inverse temperature, with
`CANON.Ensemble.freeEnergyAt β = -(ln Z(β))/β`.

    右工件语言下的自由能差 `ΔF = F_f(β) - F_i(β)`（共享逆温度），其中
    `CANON.Ensemble.freeEnergyAt β = -(ln Z(β))/β`。-/
noncomputable def jarFreeEnergyDiff {ι : Type*} [Fintype ι] (Ci : CANON.Ensemble ι)
    (Ef : ι → ℝ) : ℝ :=
  (finalEnsemble Ci Ef).freeEnergyAt Ci.beta - Ci.freeEnergyAt Ci.beta

/-- The per-label energy difference `W_i = E_f(i) - E_i(i)`.

    逐标签能量差 `W_i = E_f(i) - E_i(i)`。-/
noncomputable def workOf {ι : Type*} [Fintype ι] (Ci Cf : CANON.Ensemble ι) : ι → ℝ :=
  fun i => Cf.energy i - Ci.energy i

/-- Right-artifact copy of the left artifact's initial ensemble: same energy
levels, same inverse temperature `β = 1`, same nonemptiness witness, unit
degeneracy.

    左工件初始系综在右工件中的副本：相同能级、相同逆温度 `β = 1`、相同非空
    见证、单位简并。-/
noncomputable def leftInitial : CANON.Ensemble Bool where
  energy := Jarzynski.initial.energy
  beta := Jarzynski.initial.beta
  beta_pos := Jarzynski.initial.beta_pos
  nonempty := Jarzynski.initial.nonempty

/-- Right-artifact copy of the left artifact's final ensemble: same energy
levels, same inverse temperature `β = 1`, same nonemptiness witness, unit
degeneracy.

    左工件末态系综在右工件中的副本：相同能级、相同逆温度 `β = 1`、相同非空
    见证、单位简并。-/
noncomputable def leftFinal : CANON.Ensemble Bool where
  energy := Jarzynski.final.energy
  beta := Jarzynski.final.beta
  beta_pos := Jarzynski.final.beta_pos
  nonempty := Jarzynski.final.nonempty

@[simp] theorem leftInitial_beta : leftInitial.beta = 1 := rfl

@[simp] theorem leftFinal_beta : leftFinal.beta = 1 := rfl

/-! ## Bridge premises as predicates

Each bridge premise of the report has a formal counterpart here.  They are not
hidden hypotheses of any theorem: the theorems that need one name it
explicitly, and the concrete left pair discharges every one of them. -/

/-- B1: the final-state energy is a function on the same labelled microstate
index as the initial ensemble (identity bijection on labels).  This is built
into the argument type `Ef : ι → ℝ` of `jarWorkAvg`; the predicate records the
nonemptiness of the shared label set.

    B1：末态能量是同一带标签微观状态指标上的函数（标签恒等双射）。这已内建在
    `jarWorkAvg` 的参数类型 `Ef : ι → ℝ` 中；谓词记录共享标签集的非空性。-/
def sharedLabelledStates {ι : Type*} [Fintype ι] (Ci : CANON.Ensemble ι) : Prop :=
  Nonempty ι

theorem sharedLabelledStates_of {ι : Type*} [Fintype ι] (Ci : CANON.Ensemble ι) :
    sharedLabelledStates Ci := Ci.nonempty

/-- B2: both sides use unit degeneracy, so `Z = ∑ exp(-β E_i)` carries no
degeneracy factor.

    B2：双方都使用单位简并，故 `Z = ∑ exp(-β E_i)` 不含简并因子。-/
def unitDegeneracy {ι : Type*} [Fintype ι] (Ci Cf : CANON.Ensemble ι) : Prop :=
  (∀ i : ι, Ci.toKernel.degeneracy i = 1) ∧ (∀ i : ι, Cf.toKernel.degeneracy i = 1)

theorem unitDegeneracy_holds {ι : Type*} [Fintype ι] (Ci Cf : CANON.Ensemble ι) :
    unitDegeneracy Ci Cf :=
  ⟨fun i => CANON.Ensemble.toKernel_degeneracy Ci i,
    fun i => CANON.Ensemble.toKernel_degeneracy Cf i⟩

/-- B3: the initial and final ensembles carry the same inverse temperature.

    B3：初始与末态系综具有相同逆温度。-/
def sharedBeta {ι : Type*} [Fintype ι] (Ci Cf : CANON.Ensemble ι) : Prop :=
  Ci.beta = Cf.beta

theorem left_sharedBeta : sharedBeta leftInitial leftFinal :=
  leftInitial_beta.trans leftFinal_beta.symm

/-- B4: the work value on label `i` is the final-minus-initial energy
difference on that label.

    B4：标签 `i` 上的功值等于该标签的末态减初态能量差。-/
def workIsEnergyDifference {ι : Type*} [Fintype ι] (W : ι → ℝ)
    (Ci Cf : CANON.Ensemble ι) : Prop :=
  W = workOf Ci Cf

/-- B5: the initial probability vector is the canonical (Boltzmann)
distribution of the initial ensemble at the shared inverse temperature.

    B5：初始概率向量是初始系综在共享逆温度下的正则（Boltzmann）分布。-/
def canonicalInitial {ι : Type*} [Fintype ι] (p : ι → ℝ) (Ci : CANON.Ensemble ι) : Prop :=
  p = Ci.probAt Ci.beta

/-- B6: the left free-energy difference `-ln Z_f + ln Z_i` is the difference of
the right Helmholtz free energies at the shared inverse temperature.

    B6：左自由能差 `-ln Z_f + ln Z_i` 是共享逆温度下右 Helmholtz 自由能之差。-/
def freeEnergyIsLogPartitionRatio {ι : Type*} [Fintype ι] (ΔF : ℝ)
    (Ci : CANON.Ensemble ι) (Ef : ι → ℝ) : Prop :=
  ΔF = jarFreeEnergyDiff Ci Ef

/-- The bundled bridge premise for the left instantiation: all six bridges B1–B6
hold for the left `Bool` protocol mapped into the right artifact.  This is the
explicit bridge object of the relation; `ChemRelation.bridgePremise_holds`
discharges it.

    左实例的桥前提合取：把左 `Bool` 协议映射到右工件后六条桥 B1–B6 全部成立。
    这是关系的显式桥对象，由 `ChemRelation.bridgePremise_holds` 落实。-/
def bridgePremise : Prop :=
  sharedLabelledStates leftInitial ∧
    unitDegeneracy leftInitial leftFinal ∧
    sharedBeta leftInitial leftFinal ∧
    workIsEnergyDifference Jarzynski.work leftInitial leftFinal ∧
    canonicalInitial Jarzynski.initial.prob leftInitial ∧
    freeEnergyIsLogPartitionRatio Jarzynski.deltaF leftInitial leftFinal.energy

end ChemRelation
