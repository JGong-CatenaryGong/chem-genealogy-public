/-
  ChemRelation — formal relation between
  TH-000006 Jarzynski Equality (Jarzynski 等式) and
  TH-000123 Boltzmann–Gibbs Statistical Entropy (Boltzmann–Gibbs 统计熵).

  Relation task: inside the explicit candidate space fixed by the two
  accepted formal interfaces, establish whether the finite canonical
  ensemble used by the Jarzynski card and the Gibbs/Boltzmann entropy
  functional of the Boltzmann–Gibbs card stand in a strictly provable
  formal relation.

  本文件定义两侧接口之间的符号映射与桥数据：
  * `internalEnergy`、`temperature`、`freeEnergy` 把左端 kernel 正则系综的
    配分函数与平均能量读成标准正则系综量；
  * `meanWork` 是左端给定功值的初始系综平均；
  * `CanonicalBridge` 是显式桥数据：`β = 1`、单位简并度、`T = 1/(k_B β)`、
    `F = -(1/β) ln Z`。这些字段都可由定义或初等引理消解，不是公理；
  * 右端 `Boltz.gibbsEntropy` 直接作用于左端 `Jarzynski.initial.prob` 与
    `Jarzynski.final.prob`，这是本关系唯一的跨理论符号映射。

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0),
  kernel-1.0.0.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

open scoped BigOperators

namespace ChemRelation

open ChemLean.Kernel

/-- Internal energy `U = <E>` of a finite canonical ensemble.

有限正则系综的内能 `U = <E>`。 -/
noncomputable def internalEnergy {ι : Type*} [Fintype ι]
    (E : DiscreteEnsemble ι) : ℝ :=
  E.ensembleAverage E.energy

/-- Canonical temperature `T = 1 / (k_B β)`.

正则温度 `T = 1 / (k_B β)`。 -/
noncomputable def temperature (kB : ℝ) {ι : Type*} [Fintype ι]
    (E : DiscreteEnsemble ι) : ℝ :=
  1 / (kB * E.beta)

/-- Canonical free energy `F = -(1/β) log Z`.

正则自由能 `F = -(1/β) log Z`。 -/
noncomputable def freeEnergy {ι : Type*} [Fintype ι]
    (E : DiscreteEnsemble ι) : ℝ :=
  -(1 / E.beta) * Real.log E.partitionFunction

/-- The mean work `<<W>>` of the left card's two work branches, averaged with
the initial canonical probabilities.

左端两个功分支按初始正则概率加权的平均功 `<<W>>`。 -/
noncomputable def meanWork : ℝ :=
  Jarzynski.initial.ensembleAverage Jarzynski.work

/-- The exponential work average for an arbitrary two-state probability
vector, with the left card's fixed work branches.

任意二态概率向量在左端固定功分支下的指数功平均。 -/
noncomputable def expWorkOf (p : Bool → ℝ) : ℝ :=
  ∑ i, p i * Real.exp (-Jarzynski.work i)

/-- Explicit bridge data between the left canonical ensemble and the right
Gibbs-entropy functional.

The fields record exactly the alignments used by the relation:
(1) `k_B > 0`;
(2) the left endpoint ensembles have `β = 1`;
(3) both endpoints have unit degeneracy;
(4) the canonical temperature is `T = 1/(k_B β) = 1/k_B`;
(5) the canonical free energy is `F = -(1/β) log Z = -log Z`.
Every field is discharged in `ChemRelation.canonicalBridge`; the structure is
a bridge premise, never an axiom.

左端正则系综与右端 Gibbs 熵泛函之间的显式桥数据。字段记录本关系使用的
全部对齐条件：`k_B > 0`、两端 `β = 1`、单位简并度、`T = 1/k_B` 以及
`F = -log Z`。所有字段都由 `ChemRelation.canonicalBridge` 消解，不是公理。 -/
structure CanonicalBridge (kB : ℝ) : Prop where
  /-- Boltzmann's constant is positive. -/
  hkB : 0 < kB
  /-- The left initial ensemble has inverse temperature one. -/
  initial_beta : Jarzynski.initial.beta = 1
  /-- The left final ensemble has inverse temperature one. -/
  final_beta : Jarzynski.final.beta = 1
  /-- The left initial ensemble has unit degeneracy. -/
  initial_degeneracy : ∀ i, Jarzynski.initial.degeneracy i = 1
  /-- The left final ensemble has unit degeneracy. -/
  final_degeneracy : ∀ i, Jarzynski.final.degeneracy i = 1
  /-- The canonical temperature of the initial ensemble is `1/k_B`. -/
  temperature_initial : temperature kB Jarzynski.initial = 1 / kB
  /-- The canonical temperature of the final ensemble is `1/k_B`. -/
  temperature_final : temperature kB Jarzynski.final = 1 / kB
  /-- The canonical free energy of the initial ensemble is `-log Z_i`. -/
  freeEnergy_initial :
    freeEnergy Jarzynski.initial = -Real.log Jarzynski.initial.partitionFunction
  /-- The canonical free energy of the final ensemble is `-log Z_f`. -/
  freeEnergy_final :
    freeEnergy Jarzynski.final = -Real.log Jarzynski.final.partitionFunction

end ChemRelation
