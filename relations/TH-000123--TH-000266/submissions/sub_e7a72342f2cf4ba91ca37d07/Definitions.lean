import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# ChemRelation — bridge definitions between TH-000123 and TH-000266

Relation explored: **TH-000123 (Boltzmann–Gibbs statistical entropy)** vs
**TH-000266 (isothermal–isobaric enthalpy response and fluctuations)**.

The two accepted artifacts meet on a *finite discrete Boltzmann ensemble*:
the right-hand interface supplies the general Boltzmann-weighted ensemble on
an arbitrary measure space (`NPT.nptWeight`, `NPT.nptZ`, `NPT.nptM1`,
`NPT.nptM2`, `NPT.nptMeanH`, `NPT.nptSecondMomentH`, `NPT.nptVarH`,
`NPT.nptLogZ`), and the left-hand interface supplies the Gibbs entropy
`Boltz.gibbsEntropy` of a normalized distribution on a finite nonempty state
space.  Instantiating the right-hand measure space on a finite type `ι` with
the counting measure `μ = Measure.count` produces the normalized probability
vector `ChemRelation.discreteBoltzProb`, on which `Boltz.gibbsEntropy` is
evaluated.

The definitions below make this identification explicit.  They introduce no
physical hypotheses: the only bridge data is the choice of the finite discrete
measurable space (counting measure) and the normalized Boltzmann weight built
from the right-hand definitions.  The continuous `NPT.FiberedNPT` phase-space
integrals are not specialized here; the relation is stated on the shared
finite-discrete slice of the two interfaces.

理论卡 TH-000123（Boltzmann–Gibbs 统计熵）与 TH-000266（等温等压系综的焓响应与涨落）
的关系探索。两侧已接受工件的交点是**有限离散 Boltzmann 系综**：右端接口给出任意测度空间上的
一般 Boltzmann 加权系综（`NPT.nptWeight`、`NPT.nptZ`、`NPT.nptM1`、`NPT.nptM2`、
`NPT.nptMeanH`、`NPT.nptSecondMomentH`、`NPT.nptVarH`、`NPT.nptLogZ`），左端接口给出有限非空
状态空间上归一化分布的 Gibbs 熵 `Boltz.gibbsEntropy`。把右端测度空间实例化为带计数测度
`μ = Measure.count` 的有限类型 `ι`，即得到归一化概率向量 `ChemRelation.discreteBoltzProb`，
左端 `Boltz.gibbsEntropy` 作用于其上。以下定义把这一识别显式化，不引入任何物理前提；
连续 `NPT.FiberedNPT` 相空间积分不在本关系范围内，关系只在两接口共享的有限离散切片上陈述。
-/

open MeasureTheory
open scoped BigOperators

namespace ChemRelation

section DiscreteModel

variable {ι : Type*} [MeasurableSpace ι]

/-- The counting measure `μ = Measure.count` on the discrete microstate space.
This is the measure-space specialization through which the right-hand general
Boltzmann ensemble (TH-000266) meets the left-hand finite-state entropy
interface (TH-000123).

离散微观状态空间上的计数测度 `μ = Measure.count`。右端一般 Boltzmann 系综（TH-000266）
经此测度特化到左端有限状态熵接口（TH-000123）的公共定义域。 -/
noncomputable def discreteMeasure : Measure ι := Measure.count

variable [Fintype ι] [MeasurableSingletonClass ι]

/-- The right-hand partition function of the finite discrete Boltzmann
ensemble: `discretePartition E V β p = NPT.nptZ Measure.count E V β p`.

有限离散 Boltzmann 系综的右端配分函数 `discretePartition E V β p = NPT.nptZ Measure.count E V β p`。 -/
noncomputable def discretePartition (E V : ι → ℝ) (β p : ℝ) : ℝ :=
  NPT.nptZ (discreteMeasure (ι := ι)) E V β p

/-- The normalized discrete Boltzmann/NPT probability vector
`q i = NPT.nptWeight E V β p i / NPT.nptZ Measure.count E V β p`.

归一化离散 Boltzmann/NPT 概率向量 `q i = NPT.nptWeight E V β p i / NPT.nptZ Measure.count E V β p`。 -/
noncomputable def discreteBoltzProb (E V : ι → ℝ) (β p : ℝ) : ι → ℝ :=
  fun i => NPT.nptWeight E V β p i / discretePartition E V β p

/-- The microscopic enthalpy `𝓗_i = E_i + p V_i` on the finite microstate
space, i.e. `NPT.microEnthalpy p (V i) (E i)`.

有限微观状态空间上的微观焓 `𝓗_i = E_i + p V_i`，即 `NPT.microEnthalpy p (V i) (E i)`。 -/
def discreteEnthalpy (E V : ι → ℝ) (p : ℝ) : ι → ℝ :=
  fun i => NPT.microEnthalpy p (V i) (E i)

end DiscreteModel

/-- Concrete two-state energy witness for the finite-discrete bridge:
`E 0 = 0`, `E 1 = log 2` on `Fin 2`.

有限离散桥的具体二态能量见证：`Fin 2` 上 `E 0 = 0`、`E 1 = log 2`。 -/
noncomputable def witnessE : Fin 2 → ℝ := fun i => if i = 0 then 0 else Real.log 2

/-- Concrete zero volume observable for the two-state witness.

二态见证的具体零体积可观测量。 -/
def witnessV : Fin 2 → ℝ := fun _ => 0

/-- Unit and reference convention for the bridge (BP2), recorded with the
shared kernel type `ChemLean.Kernel.QuantityConvention`.

桥的单位与参考约定（BP2），使用共享 kernel 类型 `ChemLean.Kernel.QuantityConvention` 记录。 -/
def quantityConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "S_G, kB, Δ_N = nptZ(Measure.count), β, p, H, ln Δ_N"
  unit := "coherent-SI real scalars: S_G,kB in J*K^-1; H,E in J; β in J^-1; p in Pa; V in m^3; Z,Δ_N dimensionless"
  reference := "finite nonempty discrete microstate space with counting measure; fixed p; entropy identity read at matched units"

end ChemRelation
