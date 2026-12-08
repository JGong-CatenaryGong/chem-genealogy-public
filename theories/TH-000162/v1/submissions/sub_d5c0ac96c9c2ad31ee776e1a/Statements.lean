/-
  TH-000162 — Kinetic Theory of Ideal Gases and Monatomic Internal Energy
  Statements module.

  This module states the card-level results in the card's own orientation, and
  provides the concrete three-molecule witness that shows the hypotheses are
  simultaneously satisfiable and the formulas are non-vacuous.

  * `idealGas_main` is the capstone.  For `N` identical point molecules of mass
    `m` in volume `V` with isotropic velocities, elastic wall collisions and an
    ideal-gas equation of state `p V = N k_B T`, it collects
    `p V = ⅓ N m ⟨v²⟩`, `K̄ = ½ m ⟨v²⟩ = (3/2) k_B T`,
    `U = N K̄ = (3/2) N k_B T = (3/2) n R T`, and `v_rms = √(3 k_B T / m)`.
  * `witnessVelocity` is the velocity family of three unit-speed molecules along
    the three coordinate axes; it is isotropic with `⟨v²⟩ = 1`.
  * `witness_main` instantiates `idealGas_main` at `N = 3`, `m = 2`, `V = 1`,
    `T = 1`, `k_B = 2/3`, `R = 2/3`, `N_A = 1` and evaluates every formula,
    obtaining `p = 2`, `K̄ = 1`, `U = 3`, `v_rms = 1`.

  理论卡 TH-000162 —— 理想气体动理论与单原子内能，陈述模块。

  本模块按理论卡自身的方向陈述全部结论，并给出具体的三分子见证，说明假设可同时
  满足、公式非空。

  * `idealGas_main` 是总定理。对体积 `V` 内 `N` 个质量为 `m`、速度各向同性、
  与器壁弹性碰撞且满足理想气体状态方程 `p V = N k_B T` 的相同点分子，它汇集
  `p V = ⅓ N m ⟨v²⟩`、`K̄ = ½ m ⟨v²⟩ = (3/2) k_B T`、
  `U = N K̄ = (3/2) N k_B T = (3/2) n R T` 与 `v_rms = √(3 k_B T / m)`。
  * `witnessVelocity` 是三个分子分别沿三个坐标轴以单位速率运动的见证；它各向
    同性且 `⟨v²⟩ = 1`。
  * `witness_main` 在 `N = 3`、`m = 2`、`V = 1`、`T = 1`、`k_B = 2/3`、
  `R = 2/3`、`N_A = 1` 处实例化 `idealGas_main` 并逐式求值，得到 `p = 2`、
  `K̄ = 1`、`U = 3`、`v_rms = 1`。
-/
import Proofs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

noncomputable section

namespace IdealGas

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- **Kinetic theory of ideal gases and monatomic internal energy (card form).**

For `N` identical point molecules of mass `m` in volume `V` with isotropic
velocities and elastic wall collisions:

* the kinetic pressure satisfies `p V = ⅓ N m ⟨v²⟩`;
* combining with the ideal-gas equation `p V = N k_B T` gives the mean
  translational kinetic energy `K̄ = ½ m ⟨v²⟩ = (3/2) k_B T` per molecule;
* the monatomic internal energy is `U = N K̄ = (3/2) N k_B T = (3/2) n R T`,
  with `n = N / N_A` and `R = N_A k_B`;
* the root-mean-square speed is `v_rms = √⟨v²⟩ = √(3 k_B T / m)`.

The molecules are point particles with three translational degrees of freedom
only; internal (rotational and vibrational) degrees of freedom are excluded, as
the card requires.  Pressure is derived from the molecular motion, not
postulated.  The ideal-gas equation `p V = N k_B T` is the explicit hypothesis
`hideal`.

**理想气体动理论与单原子内能（理论卡形式）。**

对体积 `V` 内 `N` 个质量为 `m`、速度各向同性且与器壁弹性碰撞的相同点分子：

* 动理论压强满足 `p V = ⅓ N m ⟨v²⟩`；
* 结合理想气体方程 `p V = N k_B T`，每个分子的平均平动动能为
  `K̄ = ½ m ⟨v²⟩ = (3/2) k_B T`；
* 单原子内能为 `U = N K̄ = (3/2) N k_B T = (3/2) n R T`，其中
  `n = N / N_A`、`R = N_A k_B`；
* 方均根速率为 `v_rms = √⟨v²⟩ = √(3 k_B T / m)`。

分子是只有三个平动自由度的点粒子；按理论卡要求，内部（转动与振动）自由度被
排除。压强由分子运动导出，不是假设的。理想气体方程 `p V = N k_B T` 是显式
假设 `hideal`。
-/
theorem idealGas_main (C : ChemLean.Kernel.PhysicalConstants)
    (m V T : ℝ) (v : Velocity ι)
    (hN : 0 < (Fintype.card ι : ℝ)) (hm : 0 < m) (hV : 0 < V)
    (hiso : Isotropic v)
    (hideal : pressure m V v * V = (Fintype.card ι : ℝ) * C.kB * T) :
    (pressure m V v * V =
        (1 / 3 : ℝ) * (Fintype.card ι : ℝ) * m * meanSquareSpeed v) ∧
      (meanKineticEnergy m v = (3 / 2 : ℝ) * C.kB * T) ∧
      (internalEnergy m v =
        (3 / 2 : ℝ) * (Fintype.card ι : ℝ) * C.kB * T) ∧
      (internalEnergy m v =
        (3 / 2 : ℝ) * numberOfMoles (ι := ι) C.NA * C.R * T) ∧
      (rmsSpeed v = Real.sqrt (3 * C.kB * T / m)) := by
  have hNne : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hN
  exact ⟨pressure_relation m V v hV hiso,
    meanKineticEnergy_eq_three_halves C m V T v hNne hV hiso hideal,
    internalEnergy_eq_three_halves C m V T v hNne hV hiso hideal,
    internalEnergy_eq_molar C m V T v hNne hV hiso hideal,
    rmsSpeed_eq C m V T v hNne hm hV hiso hideal⟩

/-! ### Concrete witness: three unit-speed molecules

The witness fixes `N = 3` molecules moving along the three coordinate axes with
unit speed.  It exhibits a model in which all hypotheses of `idealGas_main` hold
simultaneously, and the computed values `p = 2`, `K̄ = 1`, `U = 3`, `v_rms = 1`
show that the formulas are not vacuous.

具体见证：三个沿坐标轴以单位速率运动的分子。该见证给出一个同时满足
`idealGas_main` 全部假设的模型，并算出 `p = 2`、`K̄ = 1`、`U = 3`、`v_rms = 1`，
说明公式非空。 -/

/-- The velocity family of the witness: molecule `i` (of the three) moves with
unit speed along cartesian axis `i`.

见证的速度族：三个分子中的第 `i` 个沿笛卡尔 `i` 轴以单位速率运动。 -/
def witnessVelocity : Velocity (Fin 3) := fun i c => if i = c then 1 else 0

/-- The number of molecules of the witness is three.

见证的分子数为三。 -/
theorem witness_card : (Fintype.card (Fin 3) : ℝ) = 3 := by
  simp

/-- Each cartesian mean-square component of the witness equals `1/3`.

见证的每个笛卡尔分量均方值都等于 `1/3`。 -/
theorem witnessVelocity_component (c : Fin 3) :
    meanSquareComponent witnessVelocity c = 1 / 3 := by
  unfold meanSquareComponent witnessVelocity
  fin_cases c <;> simp

/-- The witness is isotropic.

见证是各向同性的。 -/
theorem witnessVelocity_isotropic : Isotropic witnessVelocity := by
  intro c c'
  rw [witnessVelocity_component c, witnessVelocity_component c']

/-- The mean square speed of the witness is one.

见证的均方速率为一。 -/
theorem witness_meanSquareSpeed : meanSquareSpeed witnessVelocity = 1 := by
  unfold meanSquareSpeed
  have h : (∑ i : Fin 3, ∑ c : Fin 3, (witnessVelocity i c) ^ 2) = 3 := by
    simp [witnessVelocity]
  rw [h]
  norm_num

/-- The common wall pressure of the witness is `2`.

见证的公共器壁压强为 `2`。 -/
theorem witness_pressure : pressure 2 1 witnessVelocity = 2 := by
  unfold pressure axisPressure
  rw [witnessVelocity_component]
  norm_num [witness_card]

/-- A concrete bundle of physical constants for the witness: `k_B = 2/3`,
`N_A = 1`, `R = 2/3`, so that `R = N_A · k_B`.

见证所用的具体物理常量：`k_B = 2/3`、`N_A = 1`、`R = 2/3`，满足
`R = N_A · k_B`。 -/
def witnessConstants : ChemLean.Kernel.PhysicalConstants where
  R := 2 / 3
  F := 1
  kB := 2 / 3
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

/-- The ideal-gas equation of state holds for the witness.

见证满足理想气体状态方程。 -/
theorem witness_hideal :
    pressure 2 1 witnessVelocity * 1 =
      (Fintype.card (Fin 3) : ℝ) * witnessConstants.kB * 1 := by
  rw [witness_pressure, witness_card]
  norm_num [witnessConstants]

/-- The mean kinetic energy of the witness is `1`.

见证的平均动能为 `1`。 -/
theorem witness_meanKineticEnergy : meanKineticEnergy 2 witnessVelocity = 1 := by
  unfold meanKineticEnergy
  rw [witness_meanSquareSpeed]
  norm_num

/-- The internal energy of the witness is `3`.

见证的内能为 `3`。 -/
theorem witness_internalEnergy : internalEnergy 2 witnessVelocity = 3 := by
  unfold internalEnergy
  rw [witness_meanKineticEnergy, witness_card]
  norm_num

/-- The root-mean-square speed of the witness is `1`.

见证的方均根速率为 `1`。 -/
theorem witness_rmsSpeed : rmsSpeed witnessVelocity = 1 := by
  unfold rmsSpeed
  rw [witness_meanSquareSpeed]
  norm_num

/-- **Non-vacuity of the capstone.**  Instantiating `idealGas_main` at the
concrete witness yields `p = 2`, `K̄ = 1`, `U = 3` and `v_rms = 1`, so all
hypotheses are simultaneously satisfiable and the derived formulas are
non-vacuous.

**总定理的非空性。** 在具体见证处实例化 `idealGas_main` 得到 `p = 2`、`K̄ = 1`、
`U = 3`、`v_rms = 1`，因此全部假设可同时满足，且导出的公式非空。 -/
theorem witness_main :
    pressure 2 1 witnessVelocity * 1 = 2 ∧
      meanKineticEnergy 2 witnessVelocity = 1 ∧
      internalEnergy 2 witnessVelocity = 3 ∧
      rmsSpeed witnessVelocity = 1 := by
  have hmain : (pressure 2 1 witnessVelocity * 1 =
        (1 / 3 : ℝ) * (Fintype.card (Fin 3) : ℝ) * 2 *
          meanSquareSpeed witnessVelocity) ∧
      (meanKineticEnergy 2 witnessVelocity = (3 / 2 : ℝ) * witnessConstants.kB * 1) ∧
      (internalEnergy 2 witnessVelocity =
        (3 / 2 : ℝ) * (Fintype.card (Fin 3) : ℝ) * witnessConstants.kB * 1) ∧
      (internalEnergy 2 witnessVelocity =
        (3 / 2 : ℝ) * numberOfMoles (ι := Fin 3) witnessConstants.NA *
          witnessConstants.R * 1) ∧
      (rmsSpeed witnessVelocity = Real.sqrt (3 * witnessConstants.kB * 1 / 2)) :=
    idealGas_main witnessConstants 2 1 1 witnessVelocity
      (by simp) (by norm_num) (by norm_num)
      witnessVelocity_isotropic witness_hideal
  obtain ⟨h1, h2, h3, h4, h5⟩ := hmain
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [witness_card, witness_meanSquareSpeed] at h1
    norm_num at h1
    simpa using h1
  · norm_num [witnessConstants] at h2
    exact h2
  · rw [witness_card] at h3
    norm_num [witnessConstants] at h3
    exact h3
  · norm_num [witnessConstants] at h5
    simpa using h5

/-- The molar form of the witness internal energy also evaluates to `3`.

见证内能的摩尔形式同样求值为 `3`。 -/
theorem witness_molar :
    internalEnergy 2 witnessVelocity =
      (3 / 2 : ℝ) * numberOfMoles (ι := Fin 3) witnessConstants.NA *
        witnessConstants.R * 1 := by
  rw [witness_internalEnergy]
  unfold numberOfMoles
  rw [witness_card]
  norm_num [witnessConstants]

end IdealGas
