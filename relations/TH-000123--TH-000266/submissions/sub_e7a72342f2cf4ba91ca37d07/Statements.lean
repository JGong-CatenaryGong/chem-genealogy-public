import Definitions
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# ChemRelation — statements

Primary declaration `ChemRelation.Result` (conditional composition of
TH-000123 Boltzmann–Gibbs statistical entropy and TH-000266 isothermal–isobaric
enthalpy response and fluctuations on the shared finite-discrete Boltzmann
ensemble), boundary/consistency statements, and the non-emptiness witness
statement.

主声明 `ChemRelation.Result`（TH-000123 Boltzmann–Gibbs 统计熵与 TH-000266
等温等压系综的焓响应与涨落，在共享的有限离散 Boltzmann 系综上的条件组合）、
相容性边界/一致性陈述以及非空具体见证陈述。
-/

open MeasureTheory
open scoped BigOperators

namespace ChemRelation

/-- **BP1 (explicit bridge premise — finite-discrete realization).**
The right-hand general Boltzmann ensemble (TH-000266) is realized on a
nonempty finite microstate type `ι` with the counting measure
`discreteMeasure = Measure.count` and observables `E V : ι → ℝ`; the
right-hand normalized weight `discreteBoltzProb E V β p` is the left-hand
probability vector on which `Boltz.gibbsEntropy` is evaluated.  The clauses
`0 < β` and `0 < kB` are the positivity inherited from the two sides
(`β = 1/(kB*T) > 0` on the right; positive Boltzmann constant on the left).

**BP1（显式桥前提 —— 有限离散实现）。** 右端一般 Boltzmann 系综（TH-000266）
实现于非空有限微观状态类型 `ι` 上，取计数测度 `discreteMeasure = Measure.count`
与可观测量 `E V : ι → ℝ`；右端归一化权重 `discreteBoltzProb E V β p` 即左端
`Boltz.gibbsEntropy` 作用其上的概率向量。`0 < β` 与 `0 < kB` 是双方各自继承的
正性条件（右端 `β = 1/(kB*T) > 0`；左端 Boltzmann 常数为正）。 -/
def bridgePremise {ι : Type*} [MeasurableSpace ι] (E V : ι → ℝ) (β p kB : ℝ) : Prop :=
  0 < β ∧ 0 < kB

/-- **Primary statement — conditional composition (finite-discrete canonical
Boltzmann ensemble).**

For every finite nonempty microstate type `ι` equipped with the counting
measure `μ = Measure.count`, observables `E V : ι → ℝ`, inverse temperature
`β > 0`, pressure `p`, and Boltzmann constant `kB > 0` satisfying
`bridgePremise E V β p kB`, the normalized right-hand NPT weight
`q = discreteBoltzProb E V β p` satisfies:

1. **Probability vector:** `0 ≤ q i` for all `i` and `∑ i, q i = 1`.
2. **Entropy–free-energy identity:**
   `Boltz.gibbsEntropy kB q = kB * (NPT.nptLogZ μ E V p β + β * NPT.nptMeanH μ E V β p)`.
3. **Canonical maximum-entropy (variational) principle:** among all
   normalized `r : ι → ℝ` with the same mean enthalpy
   `∑ i, r i * discreteEnthalpy E V p i = NPT.nptMeanH μ E V β p`,
   the Gibbs entropy `Boltz.gibbsEntropy kB r` is maximized at `r = q`, and
   equality holds if and only if `r = q`.
4. **Right-hand response identities:** the right-hand general-ensemble
   response `NPT.general_ensemble_response` instantiates to give
   `NPT.nptMeanH μ E V β p = -deriv (fun b => NPT.nptLogZ μ E V p b) β`,
   `NPT.nptVarH μ E V β p = deriv (fun b => deriv (fun b' => NPT.nptLogZ μ E V p b') b) β`,
   and `0 ≤ NPT.nptVarH μ E V β p`.

**主陈述 —— 条件组合（有限离散正则 Boltzmann 系综）。**

对任意有限非空微观状态类型 `ι`（取计数测度 `μ = Measure.count`）、可观测量
`E V : ι → ℝ`、逆温 `β > 0`、压力 `p` 与 Boltzmann 常数 `kB > 0`（满足
`bridgePremise E V β p kB`），右端归一化 NPT 权重 `q = discreteBoltzProb E V β p`
满足：(1) 概率向量归一且非负；(2) 熵—自由能恒等式
`Boltz.gibbsEntropy kB q = kB * (NPT.nptLogZ μ E V p β + β * NPT.nptMeanH μ E V β p)`；
(3) 正则最大熵变分原理：在所有与 `q` 具有相同平均焓的归一化 `r` 中，
`Boltz.gibbsEntropy kB` 在 `r = q` 处取最大值，且等号成立当且仅当 `r = q`；
(4) 右端响应恒等式在有限离散系综上成立（由 `NPT.general_ensemble_response` 实例化）：
`⟨𝓗⟩ = -∂β ln Δ_N`、`Var(𝓗) = ∂²β ln Δ_N ≥ 0`。 -/
def ResultStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (E V : ι → ℝ) (β p kB : ℝ),
    bridgePremise (ι := ι) E V β p kB →
    (∀ i, 0 ≤ discreteBoltzProb E V β p i) ∧
    (∑ i, discreteBoltzProb E V β p i = 1) ∧
    (Boltz.gibbsEntropy kB (discreteBoltzProb E V β p) =
      kB * (NPT.nptLogZ (discreteMeasure (ι := ι)) E V p β +
        β * NPT.nptMeanH (discreteMeasure (ι := ι)) E V β p)) ∧
    (∀ r : ι → ℝ, (∀ i, 0 ≤ r i) → (∑ i, r i = 1) →
      (∑ i, r i * discreteEnthalpy E V p i =
        NPT.nptMeanH (discreteMeasure (ι := ι)) E V β p) →
      Boltz.gibbsEntropy kB r ≤ Boltz.gibbsEntropy kB (discreteBoltzProb E V β p) ∧
      (Boltz.gibbsEntropy kB r = Boltz.gibbsEntropy kB (discreteBoltzProb E V β p) ↔
        r = discreteBoltzProb E V β p)) ∧
    (NPT.nptMeanH (discreteMeasure (ι := ι)) E V β p =
      -deriv (fun b => NPT.nptLogZ (discreteMeasure (ι := ι)) E V p b) β) ∧
    (NPT.nptVarH (discreteMeasure (ι := ι)) E V β p =
      deriv (fun b => deriv (fun b' =>
        NPT.nptLogZ (discreteMeasure (ι := ι)) E V p b') b) β) ∧
    (0 ≤ NPT.nptVarH (discreteMeasure (ι := ι)) E V β p)

/-- **Boundary/consistency statement.**  The left-hand uniform maximizer is
exactly the degenerate constant-enthalpy case of the right-hand Boltzmann
ensemble: if the microscopic enthalpy is constant across microstates, the
normalized NPT weight is the uniform distribution `Boltz.uniformDist ι` and
its Gibbs entropy equals the Boltzmann entropy `kB log Ω`; if the enthalpy is
non-constant, the weight is non-uniform and the Boltzmann bound is strict.

**边界/一致性陈述。** 左端均匀最大点恰是右端 Boltzmann 系综的常焓退化情形：
若微观焓在状态间为常数，归一化 NPT 权重即均匀分布 `Boltz.uniformDist ι`，其 Gibbs 熵
等于 Boltzmann 熵 `kB log Ω`；若焓非常数，则权重非均匀且 Boltzmann 上界严格。 -/
def BoundaryStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (E V : ι → ℝ) (β p kB : ℝ), 0 < β → 0 < kB →
    ((∀ i j, discreteEnthalpy E V p i = discreteEnthalpy E V p j) →
      discreteBoltzProb E V β p = Boltz.uniformDist ι ∧
      Boltz.gibbsEntropy kB (discreteBoltzProb E V β p) =
        Boltz.boltzmannEntropy kB (Fintype.card ι)) ∧
    ((∃ i j, discreteEnthalpy E V p i ≠ discreteEnthalpy E V p j) →
      Boltz.gibbsEntropy kB (discreteBoltzProb E V β p) <
        Boltz.boltzmannEntropy kB (Fintype.card ι))

/-- **Non-emptiness witness statement.**  The finite-discrete bridge is
inhabited by the two-state model `ι = Fin 2` with `E = ![0, log 2]`,
`V = 0`, `β = 1`, `p = 0`, `kB = 1`: the normalized Boltzmann weight is
`q = ![2/3, 1/3]` with partition function `3/2`, the entropy–free-energy
identity reads `S_G = log(3/2) + (1/3) log 2`, the bound is strict
(`S_G < log 2`), and the enthalpy variance is positive.
-/
def WitnessStatement : Prop :=
  bridgePremise (ι := Fin 2) witnessE witnessV 1 0 1 ∧
    discreteBoltzProb (ι := Fin 2) witnessE witnessV 1 0 = ![2 / 3, 1 / 3] ∧
    Boltz.gibbsEntropy 1 (discreteBoltzProb (ι := Fin 2) witnessE witnessV 1 0) =
      Real.log (3 / 2) + (1 / 3) * Real.log 2 ∧
    Boltz.gibbsEntropy 1 (discreteBoltzProb (ι := Fin 2) witnessE witnessV 1 0) <
      Real.log 2 ∧
    0 < NPT.nptVarH (discreteMeasure (ι := Fin 2)) witnessE witnessV 1 0

end ChemRelation
