/-
  TH-000109 -- Maxwell Relations from Exact Differentials
  Theory.lean -- entry point.  Lean 4.36.0 / mathlib v4.36.0.

  Assembles the results of `Proofs.lean` into the packaged statements of the Theory Card.
-/
import Definitions
import Statements
import Proofs

noncomputable section

namespace MaxwellR

/-- The four Maxwell relations of the Theory Card, each at a state where the corresponding
    thermodynamic potential is `C²`.  This is the primary declaration of the artifact. -/
theorem maxwell_relations
    (U : InternalEnergyModel) (F : HelmholtzModel) (H : EnthalpyModel) (G : GibbsModel)
    (xU xF xH xG : ℝ × ℝ)
    (hU : ContDiffAt ℝ 2 U.U xU) (hF : ContDiffAt ℝ 2 F.F xF)
    (hH : ContDiffAt ℝ 2 H.H xH) (hG : ContDiffAt ℝ 2 G.G xG) :
    MaxwellFromU U xU ∧ MaxwellFromF F xF ∧ MaxwellFromH H xH ∧ MaxwellFromG G xG :=
  ⟨maxwell_from_U U xU hU, maxwell_from_F F xF hF, maxwell_from_H H xH hH,
    maxwell_from_G G xG hG⟩

/-- The same content in the packaged `Prop` form of `Statements.lean`. -/
theorem maxwellRelationsStatement
    (U : InternalEnergyModel) (F : HelmholtzModel) (H : EnthalpyModel) (G : GibbsModel)
    (xU xF xH xG : ℝ × ℝ) :
    MaxwellRelationsStatement U F H G xU xF xH xG :=
  ⟨fun hU => maxwell_from_U U xU hU, fun hF => maxwell_from_F F xF hF,
    fun hH => maxwell_from_H H xH hH, fun hG => maxwell_from_G G xG hG⟩

/-- Equality of mixed second partial derivatives for every `C²` potential. -/
theorem mixedPartialsInterchange {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f x) :
    MixedPartialsInterchange f x :=
  mixedPartialsInterchange_of_contDiffAt hf

/-- At a singular point the mixed second partial derivatives cannot be interchanged. -/
theorem noInterchangeAtSingularity {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (h : MixedPartialsFail f x) : ¬ ContDiffAt ℝ 2 f x :=
  not_contDiffAt_of_mixedPartialsFail h

/-- The generic exact-differential Maxwell relation. -/
theorem exactDifferentialCrossDerivatives (M : ConjugatePair) (x : ℝ × ℝ)
    (h : ContDiffAt ℝ 2 M.Φ x) : CrossDerivativesAgree M x :=
  crossDerivatives_agree M x h

/-- Non-vacuity of the interchange theorem, on the bilinear potential. -/
theorem nontrivialityStatement :
    ∀ x : ℝ × ℝ, MixedPartialsInterchange (fun p : ℝ × ℝ => p.1 * p.2) x :=
  mixedPartialsInterchange_of_mul

/-- Necessity of the smoothness hypothesis, witnessed by the classical singular potential. -/
theorem singularWitnessStatement : ¬ ContDiffAt ℝ 2 singularPotential (0, 0) :=
  not_contDiffAt_singularPotential

end MaxwellR
