/-
  Theory TH-000125 — Nernst Heat Theorem and the Third Law
  Definitions module.

  The card states three linked low-temperature limit statements for condensed
  phases in internal equilibrium:
  * the Nernst heat theorem: for an isothermal transformation between condensed
    phases, `ΔS_T → 0` as `T → 0`, under perfect-crystal equilibrium
    assumptions;
  * the perfect-crystal absolute-entropy statement: a nondegenerate ground
    state gives `S(T) → 0` as `T → 0`;
  * the residual-entropy statement: if the accessible ground-state manifold has
    degeneracy `g₀` that remains in equilibrium, then `S(0) = k_B ln g₀`.

  This file fixes the statistical object used to give those limits a precise
  meaning: a condensed phase is a finite collection of microstates with a real
  energy spectrum and an attained minimal (ground) energy.  At inverse
  temperature `β` the occupation probabilities are the Boltzmann weights
  normalized by the canonical partition function, and the entropy is the Gibbs
  form `S = -k_B ∑_i p_i ln p_i`, written with Mathlib's `Real.negMulLog`.
  Temperature enters only through `β = 1 / (k_B T)`.

  The Boltzmann weights, the partition function, and the normalized
  probabilities are the kernel's `ChemLean.Kernel.DiscreteEnsemble` data with
  unit degeneracies; `THIRD.Phase.ensembleAt` exposes that instantiation and
  `THIRD.Phase.probAt_eq_kernel_prob` records the agreement.  Energy and
  entropy values are tagged with the kernel dimensions `Dimension.energy` and
  `Dimension.entropy`.

  What the definitions do *not* encode: the card's equilibrium assumptions
  (that the system stays internally equilibrated while `T → 0`), the exclusion
  of frozen-in disorder from the perfect-crystal statement, and any dynamical
  unattainability claim.  Those are recorded as premise gaps in `report.json`.

  理论卡 TH-000125 —— Nernst 热定理与热力学第三定律，定义模块。

  理论卡给出三条相互关联的凝聚相内部平衡低温极限陈述：
  * Nernst 热定理：在完美晶体平衡假设下，凝聚相之间等温转变时 `T → 0`
    则 `ΔS_T → 0`；
  * 完美晶体绝对熵表述：基态非简并时 `S(T) → 0`（`T → 0`）；
  * 剩余熵表述：若可及基态流形的简并度 `g₀` 在平衡中保持，则
    `S(0) = k_B ln g₀`。

  本文件用一个统计对象给这些极限以精确含义：凝聚相是有限个微观态构成的集合，
  具有实能量谱与被取到的最小（基态）能量。在逆温度 `β` 下，占据概率为按正则
  配分函数归一化的 Boltzmann 权重，熵取 Gibbs 形式 `S = -k_B ∑_i p_i ln p_i`
  （用 Mathlib 的 `Real.negMulLog` 书写）。温度仅通过 `β = 1 / (k_B T)` 进入。

  Boltzmann 权重、配分函数与归一化概率就是 kernel 的
  `ChemLean.Kernel.DiscreteEnsemble` 在单位简并度下的数据；
  `THIRD.Phase.ensembleAt` 给出该实例化，
  `THIRD.Phase.probAt_eq_kernel_prob` 记录二者一致。能量与熵值分别用 kernel 的
  `Dimension.energy` 与 `Dimension.entropy` 量纲标注。

  定义**不**编码的内容：理论卡的平衡假设（`T → 0` 过程中体系始终保持内部平衡）、
  完美晶体表述对冻结无序的排除，以及任何动力学不可达到性主张。这些作为前提缺口
  记录在 `report.json` 中。
-/
import ChemLean.Kernel.StatMech
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section

namespace THIRD

open ChemLean.Kernel

/-! ## Condensed phases with a finite energy spectrum
    具有有限能量谱的凝聚相 -/

/-- A condensed phase: a finite microstate space `ι` with a real energy spectrum
`E : ι → ℝ`, an attained minimal energy `groundEnergy`, and at least one
microstate.

凝聚相：有限微观态空间 `ι`、实能量谱 `E : ι → ℝ`、被取到的最小能量
`groundEnergy`，以及至少一个微观态。 -/
structure Phase (ι : Type*) [Fintype ι] where
  /-- Energy of each microstate. 每个微观态的能量。 -/
  energy : ι → ℝ
  /-- The microstate space is nonempty. 微观态空间非空。 -/
  nonempty : Nonempty ι
  /-- The ground-state energy level. 基态能级。 -/
  groundEnergy : ℝ
  /-- The ground level is minimal. 基态能级最小。 -/
  ground_le : ∀ i, groundEnergy ≤ energy i
  /-- The ground level is attained by some microstate. 基态能级被某个微观态取到。 -/
  attains_ground : ∃ i, energy i = groundEnergy

variable {ι : Type*} [Fintype ι]

/-- Inverse temperature `β = 1 / (k_B T)`. 逆温度 `β = 1 / (k_B T)`。 -/
def betaOfTemperature (C : PhysicalConstants) (T : ℝ) : ℝ := (C.kB * T)⁻¹

namespace Phase

variable (P : Phase ι)

/-- The accessible ground-state manifold: the set of microstates at the ground
energy level.

可及基态流形：处于基态能级的微观态集合。 -/
def groundSet : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => P.energy i = P.groundEnergy)

/-- The ground-state degeneracy `g₀`, i.e. the number of microstates in the
accessible ground-state manifold.

基态简并度 `g₀`，即可及基态流形中的微观态数目。 -/
def groundCount : ℕ := P.groundSet.card

/-- The ground-state degeneracy as a real number. 以实数表示的基态简并度。 -/
def groundCountR : ℝ := (P.groundCount : ℝ)

/-- The limiting statistical entropy `S(0) = k_B ln g₀` predicted by the card
for a ground-state manifold of degeneracy `g₀` that remains in equilibrium.

理论卡对仍在平衡中保持的基态流形（简并度 `g₀`）所预言的极限统计熵
`S(0) = k_B ln g₀`。 -/
def limitEntropy (C : PhysicalConstants) : ℝ := C.kB * Real.log P.groundCountR

/-- Unnormalized Boltzmann weight `exp(-β E_i)` (unit degeneracy).

未归一化的 Boltzmann 权重 `exp(-β E_i)`（单位简并度）。 -/
def weightAt (β : ℝ) (i : ι) : ℝ := Real.exp (-(β * P.energy i))

/-- Canonical partition function `Z(β) = ∑_i exp(-β E_i)`.
正则配分函数 `Z(β) = ∑_i exp(-β E_i)`。 -/
def partitionAt (β : ℝ) : ℝ := ∑ i, P.weightAt β i

/-- Boltzmann occupation probability `p_i = exp(-β E_i) / Z(β)`.
Boltzmann 占据概率 `p_i = exp(-β E_i) / Z(β)`。 -/
def probAt (β : ℝ) (i : ι) : ℝ := P.weightAt β i / P.partitionAt β

/-- Gibbs entropy of the equilibrium occupation distribution at inverse
temperature `β`: `S = -k_B ∑_i p_i ln p_i`.

逆温度 `β` 下平衡占据分布的 Gibbs 熵：`S = -k_B ∑_i p_i ln p_i`。 -/
def entropyAt (C : PhysicalConstants) (β : ℝ) : ℝ :=
  C.kB * ∑ i, Real.negMulLog (P.probAt β i)

/-- The entropy as a function of temperature, `S(T) = entropyAt (1/(k_B T))`.

作为温度函数的熵 `S(T) = entropyAt (1/(k_B T))`。 -/
def entropyAtTemperature (C : PhysicalConstants) (T : ℝ) : ℝ :=
  P.entropyAt C (betaOfTemperature C T)

/-- Kernel instantiation: the canonical ensemble of the phase at inverse
temperature `β`, with unit degeneracies.

kernel 实例化：该相在逆温度 `β` 下的正则系综，简并度取 1。 -/
def ensembleAt (β : ℝ) (hβ : 0 < β) : DiscreteEnsemble ι where
  energy := P.energy
  degeneracy := fun _ => 1
  degeneracy_pos := fun _ => one_pos
  beta := β
  beta_pos := hβ
  nonempty := P.nonempty

/-- Tag a temperature with the kernel dimension `Dimension.temperature`.

把温度标注为 kernel 的 `Dimension.temperature` 量纲。 -/
def temperatureQuantity (T : ℝ) : Quantity Dimension.temperature := ⟨T⟩

/-- Tag the entropy at inverse temperature `β` with the kernel dimension
`Dimension.entropy`.

把逆温度 `β` 处的熵标注为 kernel 的 `Dimension.entropy` 量纲。 -/
def entropyQuantity (C : PhysicalConstants) (β : ℝ) : Quantity Dimension.entropy :=
  ⟨P.entropyAt C β⟩

/-- Tag the limiting entropy `S(0) = k_B ln g₀` with the kernel dimension
`Dimension.entropy`.

把极限熵 `S(0) = k_B ln g₀` 标注为 kernel 的 `Dimension.entropy` 量纲。 -/
def limitEntropyQuantity (C : PhysicalConstants) : Quantity Dimension.entropy :=
  ⟨P.limitEntropy C⟩

end Phase

/-- Entropy change of an isothermal transformation between two condensed phases
at the same temperature `T`: `ΔS_T = S_A(T) - S_B(T)`.

两个凝聚相在同一温度 `T` 下等温转变的熵变：`ΔS_T = S_A(T) - S_B(T)`。 -/
def deltaEntropyAtTemperature (C : PhysicalConstants) {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] (A : Phase ι₁) (B : Phase ι₂) (T : ℝ) : ℝ :=
  A.entropyAtTemperature C T - B.entropyAtTemperature C T

/-- The temperature domain of the model: strictly positive temperatures.  The
zero-temperature limit is taken inside this set, never at `T = 0` itself.

模型的温度域：严格正温度。零温极限在该集合内部取，而从不取在 `T = 0` 本身。 -/
def positiveTemperatures : Set ℝ := Set.Ioi 0

end THIRD
