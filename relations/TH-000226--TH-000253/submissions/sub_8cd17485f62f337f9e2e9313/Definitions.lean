/-
Candidate-space and bridge vocabulary for the relation study
TH-000226 (NEVPT2 Dyall-Hamiltonian Nonzero-Denominator Condition)
↔ TH-000253 (Nonadiabatic Crossing and Funnel Dynamics).

Both accepted interfaces are imported read-only (`Proofs.LeftInterface`,
`Proofs.RightInterface`); nothing here redefines or edits their declarations.
This file adds only the vocabulary of the relation study:

* `JointDatum` — the co-modelling (product) candidate space: a left `DyallModel`
  with an external perturber satisfying the left main hypotheses, paired with
  the right parameters `V, ħ, α, ν` satisfying the right summary hypotheses.
  It is a pure product: no symbol of one side is identified with a symbol of the
  other;
* dimension records (`leftEnergyDimension`, `couplingSqDimension`,
  `sweepRateDimension`, `rightExponentDenominatorDimension`,
  `rightExponentDimension`, `leftSecondOrderTermDimension`) used to test the
  only structural analogy between the two interfaces, the `V² / Δ` shape;
* the singleton NEVPT2 second-order summand `termEnergy`, the one-term
  "summand equals the Landau–Zener exponent" candidate bridge
  `TermEqualsGamma`, and the candidate bridge `ExcitationAsSweepRate`
  ("the static NEVPT2 excitation energy is the sweep rate `α`").

桥接/候选空间词汇层：只添加候选空间 `JointDatum`、量纲记录、单微扰项
`termEnergy` 与两条被检验的候选桥谓词；不改动两侧接口的任何声明。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

noncomputable section

open ChemLean.Kernel

/-! ## The co-modelling (product) candidate space -/

/-- A joint datum pairing the data of the left theory with the parameters of the
right theory's population-level summary.

Left fields: `M : NEVPT2.DyallModel`, `P : M.Perturber`, `hExt : P.IsExternal`
and `hEA : M.electronAffinity < M.minCoreMagnitude` are exactly the hypotheses
of the left main theorem `NEVPT2.nevpt2_nonzero_denominator_condition`.
Right fields: `V ≠ 0`, `ħ > 0`, `|α| > 0`, `ν > 0` are exactly the hypotheses
of the right summary `AIEDYN.funnel_model_summary`.  No identification between
left and right symbols is assumed or implied by this structure. -/
structure JointDatum where
  /-- Left: the Dyall zeroth-order model of a ground-state CASSCF reference. -/
  M : NEVPT2.DyallModel
  /-- Left: an occupation configuration conserving the electron number. -/
  P : M.Perturber
  /-- Left: at least one core hole or virtual electron (external perturber). -/
  hExt : P.IsExternal
  /-- Left: the strict electron-affinity threshold `EA_N < minᵢ |εᵢ|`. -/
  hEA : M.electronAffinity < M.minCoreMagnitude
  /-- Right: the electronic coupling `V`. -/
  V : ℝ
  /-- Right: the reduced Planck constant `ħ`. -/
  hbar : ℝ
  /-- Right: the sweep rate `α = d(E₁ − E₂)/dt` at the crossing. -/
  alpha : ℝ
  /-- Right: the homogeneous Poisson attempt rate `ν`. -/
  nu : ℝ
  /-- Right: `V ≠ 0`. -/
  hV : V ≠ 0
  /-- Right: `ħ > 0`. -/
  hhbar : 0 < hbar
  /-- Right: `|α| > 0`. -/
  halpha : |alpha| > 0
  /-- Right: `ν > 0`. -/
  hnu : 0 < nu

/-! ## Dimension bookkeeping for the tested `V² / Δ` shape analogy -/

/-- Dimension of the left-theory energy denominator `E₀ − E_μ^(0)`, fixed by the
left interface's unit `NEVPT2.nevpt2EnergyUnit : SIUnit Dimension.energy`. -/
def leftEnergyDimension : ChemLean.Kernel.Dimension :=
  ChemLean.Kernel.Dimension.energy

/-- Dimension of the squared electronic coupling `V²` (energy squared). -/
def couplingSqDimension : ChemLean.Kernel.Dimension :=
  ChemLean.Kernel.Dimension.energy + ChemLean.Kernel.Dimension.energy

/-- Dimension of the sweep rate `α = d(E₁ − E₂)/dt`: energy per unit time. -/
def sweepRateDimension : ChemLean.Kernel.Dimension :=
  ChemLean.Kernel.Dimension.energy - ChemLean.Kernel.Dimension.time

/-- Dimension of the right-theory Landau–Zener denominator `ħ |α|`:
`action × sweepRate`. -/
def rightExponentDenominatorDimension : ChemLean.Kernel.Dimension :=
  ChemLean.Kernel.Dimension.action + sweepRateDimension

/-- Dimension of the right-theory Landau–Zener exponent
`γ = 2π V² / (ħ |α|)`. -/
def rightExponentDimension : ChemLean.Kernel.Dimension :=
  couplingSqDimension - rightExponentDenominatorDimension

/-- Dimension of one summand `(V_μ)² / (E₀ − E_μ^(0))` of the left second-order
energy `NEVPT2.secondOrderEnergy`. -/
def leftSecondOrderTermDimension : ChemLean.Kernel.Dimension :=
  couplingSqDimension - leftEnergyDimension

/-! ## Tested candidate bridges (predicates only, never assumed) -/

/-- The NEVPT2 second-order contribution for a single external perturber with
real amplitude `v`, i.e. the `Unit`-indexed instance of
`NEVPT2.secondOrderEnergy`: `v² / (E₀ − E_μ^(0))`. -/
def termEnergy (J : JointDatum) (v : ℝ) : ℝ :=
  NEVPT2.secondOrderEnergy (Finset.univ : Finset Unit) J.M.referenceEnergy
    (fun _ => J.P.configEnergy) (fun _ => v)

/-- **Candidate bridge BR-TERM-GAMMA** (tested and excluded): the left NEVPT2
second-order summand with amplitude `v` equals the right Landau–Zener exponent
`γ = 2π V²/(ħ|α|)`.  Excluded on sign grounds by
`ChemRelation.no_term_equals_gamma` and on dimensional grounds by
`ChemRelation.dim_left_term_ne_right_exponent`. -/
def TermEqualsGamma (J : JointDatum) (v : ℝ) : Prop :=
  termEnergy J v = AIEDYN.gammaOf J.V J.hbar J.alpha

/-- **Candidate bridge BR-EXCITATION-SWEEP** (tested and excluded): the static
left zeroth-order excitation energy `E_μ^(0) − E₀` (viewed as a constant time
function) has time derivative equal to the right sweep rate `α`.  Excluded by
`ChemRelation.no_static_excitation_as_sweep`: the derivative is `0`, whereas
`|α| > 0`. -/
def ExcitationAsSweepRate (J : JointDatum) : Prop :=
  deriv (fun _t : ℝ => J.P.configEnergy - J.M.referenceEnergy) 0 = J.alpha

end

end ChemRelation