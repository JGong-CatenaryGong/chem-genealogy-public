/-
  TH-000162 — Kinetic Theory of Ideal Gases and Monatomic Internal Energy
  Definitions module.

  This module fixes the formal model of the theory card.

  * `meanSquareComponent v c` is the mean square of the `c`-component of the
    molecular velocities, `⟨v_c²⟩ = (1/N) ∑_i (v_i c)²`.
  * `meanSquareSpeed v` is the mean square speed, `⟨v²⟩ = (1/N) ∑_i ∑_c (v_i c)²`.
  * `Isotropic v` records the card's hypothesis of isotropic molecular motion:
    the three cartesian mean-square components coincide.
  * `axisPressure m V v c` is the pressure contribution of the wall normal to
    axis `c`, obtained from elastic collisions as the momentum flux
    `(N/V) m ⟨v_c²⟩`.
  * `pressure m V v` is the gas pressure, i.e. the common wall pressure; for an
    isotropic gas all three axis pressures coincide (`pressure_eq_axisPressure`).
  * `meanKineticEnergy m v` is the mean translational kinetic energy per
    molecule, `K̄ = ½ m ⟨v²⟩`.
  * `internalEnergy m v` is the total translational internal energy `U = N K̄`.
  * `numberOfMoles N_A` is the amount of substance `n = N / N_A`.
  * `rmsSpeed v` is the root-mean-square speed `v_rms = √⟨v²⟩`.

  The molecules are point particles with three translational degrees of
  freedom only; rotational and vibrational degrees of freedom are not modelled,
  in accordance with the monatomic scope of the card.  The number of molecules
  is `N = Fintype.card ι`, where `ι` indexes the molecules of a finite sample.
  Temperature is measured in kelvin (coherent SI), energies in joule, and `k_B`,
  `N_A`, `R` are taken from the shared kernel interface
  `ChemLean.Kernel.PhysicalConstants` (which guarantees `R = N_A · k_B`).

  理论卡 TH-000162 —— 理想气体动理论与单原子内能，定义模块。

  本模块固定理论卡的形式化模型。

  * `meanSquareComponent v c` 是分子速度 `c` 分量的均方值，
    `⟨v_c²⟩ = (1/N) ∑_i (v_i c)²`。
  * `meanSquareSpeed v` 是均方速率，`⟨v²⟩ = (1/N) ∑_i ∑_c (v_i c)²`。
  * `Isotropic v` 记录理论卡的各向同性分子运动假设：三个笛卡尔分量的均方值
    相等。
  * `axisPressure m V v c` 是法向为 `c` 轴的器壁的压强贡献，由弹性碰撞给出，
    等于动量流通量 `(N/V) m ⟨v_c²⟩`。
  * `pressure m V v` 是气体压强，即公共器壁压强；对各向同性气体三个轴向压强
    相等（`pressure_eq_axisPressure`）。
  * `meanKineticEnergy m v` 是每个分子的平均平动动能，`K̄ = ½ m ⟨v²⟩`。
  * `internalEnergy m v` 是总平动内能 `U = N K̄`。
  * `numberOfMoles N_A` 是物质的量 `n = N / N_A`。
  * `rmsSpeed v` 是方均根速率 `v_rms = √⟨v²⟩`。

  分子是只有三个平动自由度的点粒子；转动与振动自由度不建模，符合理论卡的
  单原子范围。分子数为 `N = Fintype.card ι`，其中 `ι` 是有限样本中分子的指标
  类型。温度以开尔文（相干 SI）计，能量以焦耳计，`k_B`、`N_A`、`R` 取自共享
  kernel 接口 `ChemLean.Kernel.PhysicalConstants`（其中保证 `R = N_A · k_B`）。
-/
import ChemLean.Kernel.Units
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

noncomputable section

namespace IdealGas

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The velocity of each molecule in the three cartesian directions: `v i c` is
the `c`-component of the velocity of molecule `i`.

每个分子在三个笛卡尔方向上的速度：`v i c` 是分子 `i` 速度的 `c` 分量。 -/
abbrev Velocity (ι : Type*) := ι → Fin 3 → ℝ

/-- Mean square of the `c`-component of the molecular velocities,
`⟨v_c²⟩ = (1/N) ∑_i (v_i c)²`.

分子速度 `c` 分量的均方值，`⟨v_c²⟩ = (1/N) ∑_i (v_i c)²`。 -/
def meanSquareComponent (v : Velocity ι) (c : Fin 3) : ℝ :=
  (∑ i, (v i c) ^ 2) / (Fintype.card ι : ℝ)

/-- Mean square speed `⟨v²⟩ = (1/N) ∑_i ∑_c (v_i c)²`.

均方速率 `⟨v²⟩ = (1/N) ∑_i ∑_c (v_i c)²`。 -/
def meanSquareSpeed (v : Velocity ι) : ℝ :=
  (∑ i, ∑ c : Fin 3, (v i c) ^ 2) / (Fintype.card ι : ℝ)

/-- Isotropy of the molecular motion: the three cartesian mean-square velocity
components coincide.  This is the formal content of the card's hypothesis of
isotropic velocities.

分子运动的各向同性：三个笛卡尔方向的均方速度分量相等。这是理论卡中
“速度各向同性”假设的形式内容。 -/
def Isotropic (v : Velocity ι) : Prop :=
  ∀ c c' : Fin 3, meanSquareComponent v c = meanSquareComponent v c'

/-- Pressure contribution of the wall normal to axis `c`.  Elastic collisions
with the wall transfer momentum `2 m v_c` per molecule and the incident flux is
`(N/V) v_c`, so the momentum flux (and hence the pressure) is
`(N/V) m ⟨v_c²⟩`.

法向为 `c` 轴的器壁的压强贡献。与器壁的弹性碰撞使每个分子传递动量
`2 m v_c`，入射通量为 `(N/V) v_c`，因此动量流通量（即压强）为
`(N/V) m ⟨v_c²⟩`。 -/
def axisPressure (m V : ℝ) (v : Velocity ι) (c : Fin 3) : ℝ :=
  (Fintype.card ι : ℝ) / V * m * meanSquareComponent v c

/-- The gas pressure is the common wall pressure.  It is defined as the axis-`0`
wall pressure; for an isotropic gas all three axis pressures coincide, see
`pressure_eq_axisPressure`.

气体压强是公共器壁压强。定义为 `0` 轴器壁压强；对各向同性气体三个轴向压强
相等，见 `pressure_eq_axisPressure`。 -/
def pressure (m V : ℝ) (v : Velocity ι) : ℝ :=
  axisPressure m V v 0

/-- Mean translational kinetic energy per molecule, `K̄ = ½ m ⟨v²⟩`.

每个分子的平均平动动能，`K̄ = ½ m ⟨v²⟩`。 -/
def meanKineticEnergy (m : ℝ) (v : Velocity ι) : ℝ :=
  (1 / 2) * m * meanSquareSpeed v

/-- Total translational internal energy `U = N K̄`.  For a monatomic ideal gas
this is the whole internal energy; rotational and vibrational contributions are
outside the scope of the card.

总平动内能 `U = N K̄`。对单原子理想气体这就是全部内能；转动与振动贡献不在
理论卡范围内。 -/
def internalEnergy (m : ℝ) (v : Velocity ι) : ℝ :=
  (Fintype.card ι : ℝ) * meanKineticEnergy m v

/-- Amount of substance `n = N / N_A`.

物质的量 `n = N / N_A`。 -/
def numberOfMoles (N_A : ℝ) : ℝ :=
  (Fintype.card ι : ℝ) / N_A

/-- Root-mean-square speed `v_rms = √⟨v²⟩`.

方均根速率 `v_rms = √⟨v²⟩`。 -/
def rmsSpeed (v : Velocity ι) : ℝ :=
  Real.sqrt (meanSquareSpeed v)

/-! ### Elementary identities

The following lemmas are the algebraic backbone of the kinetic derivation: the
mean square speed is the sum of the three mean-square components, the
components are nonnegative, and isotropy forces each component to equal one
third of the mean square speed.

以下引理是动理论推导的代数骨架：均方速率等于三个分量均方值之和，分量非负，
且各向同性迫使每个分量等于均方速率的三分之一。 -/

/-- The mean square speed is the sum of the three cartesian mean-square
components: `⟨v²⟩ = ∑_c ⟨v_c²⟩`.

均方速率等于三个笛卡尔分量均方值之和：`⟨v²⟩ = ∑_c ⟨v_c²⟩`。 -/
theorem meanSquareSpeed_eq_sum_components (v : Velocity ι) :
    meanSquareSpeed v = ∑ c : Fin 3, meanSquareComponent v c := by
  unfold meanSquareSpeed meanSquareComponent
  rw [Finset.sum_div]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_comm

/-- Each cartesian mean-square component is nonnegative.

每个笛卡尔分量均方值非负。 -/
theorem meanSquareComponent_nonneg (v : Velocity ι) (c : Fin 3) :
    0 ≤ meanSquareComponent v c := by
  have hN : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  unfold meanSquareComponent
  exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) hN

/-- The mean square speed is nonnegative.

均方速率非负。 -/
theorem meanSquareSpeed_nonneg (v : Velocity ι) : 0 ≤ meanSquareSpeed v := by
  have hN : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  unfold meanSquareSpeed
  exact div_nonneg
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun c _ => sq_nonneg _) hN

/-- Under isotropy every cartesian mean-square component equals one third of the
mean square speed: `⟨v_c²⟩ = ⟨v²⟩ / 3`.

在各向同性下，每个笛卡尔分量均方值等于均方速率的三分之一：
`⟨v_c²⟩ = ⟨v²⟩ / 3`。 -/
theorem meanSquareComponent_of_isotropic (v : Velocity ι) (hiso : Isotropic v)
    (c : Fin 3) : meanSquareComponent v c = meanSquareSpeed v / 3 := by
  have hsum : meanSquareSpeed v = ∑ c' : Fin 3, meanSquareComponent v c' :=
    meanSquareSpeed_eq_sum_components v
  have hthree : (∑ c' : Fin 3, meanSquareComponent v c') =
      3 * meanSquareComponent v c := by
    rw [Fin.sum_univ_three, hiso 0 c, hiso 1 c, hiso 2 c]
    ring
  rw [hsum, hthree]
  ring

end IdealGas
