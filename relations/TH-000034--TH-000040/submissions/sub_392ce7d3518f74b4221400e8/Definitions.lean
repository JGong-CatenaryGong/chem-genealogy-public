import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# Candidate space and bridge definitions (TH-000034 ↔ TH-000040)

Left (MarcusET, TH-000034) formalizes a Marcus-type rate law with barrier
`barrier L x = (L - x)^2 / (4 L)` and characterizes the inverted region.  Right
(SymmetryFactor, TH-000040) formalizes the asymmetric two-parabola model with
positive force constants `k_r`, `k_p`, transition-state coordinate
`q‡ = sqrt(k_p)/(sqrt(k_r)+sqrt(k_p))`, and symmetry-factor reading `β = q‡`.

The natural shared object is the *symmetric* two-parabola geometry.  On the
symmetric locus `k_r = k_p = k`, the product parabola is the reactant parabola
translated by one unit, so the reorganization energy (energy of the reactant at
product geometry) is `λ = k/2`; the crossing coordinate is `q‡ = 1/2` and its
energy is `k/8 = λ/4`, which is exactly the left Marcus barrier at zero driving
force `barrier λ 0`.

The bridge below therefore only asserts (i) `k_r = k_p` and (ii) `L = k_r/2`.
It does not identify the left driving-force coordinate `x` with any right-side
parameter, because the right model as accepted carries no driving-force
parameter.  It is kept as an explicit hypothesis, not a theorem of either card.
-/

namespace ChemRelation

/-- Bridge premise: the right model lies on the symmetric locus `k_r = k_p`, and
the left reorganization energy `L` is identified with the right reorganization
energy `k_r / 2` (energy needed to distort the reactant minimum to the product
minimum for unit separation). -/
def SymmetricBridge (M : SymmetryFactor.TwoParabolaModel) (L : ℝ) : Prop :=
  M.k_r = M.k_p ∧ L = M.k_r / 2

/-- The left driving-force coordinate at thermoneutrality.  Both right parabola
minima have equal (zero) energy, which is the left `x = 0` point. -/
def zeroDrivingForce : ℝ := 0

/-- Left Marcus activation barrier at zero driving force, as a function of the
reorganization energy `L`. -/
noncomputable def marcusBarrierAtZero (L : ℝ) : ℝ := MarcusET.barrier L zeroDrivingForce

/-- Right activation energy: the reactant parabola evaluated at the transition
state.  This is a derived quantity built from the accepted right declarations
`reactantEnergy` and `tsCoordinate`. -/
noncomputable def rightActivationEnergy (M : SymmetryFactor.TwoParabolaModel) : ℝ :=
  M.reactantEnergy M.tsCoordinate

/-- The asymmetric numerical witness accepted with the right theory: `k_r = 1`,
`k_p = 4`, for which the symmetry factor is `2/3`. -/
def asymmetricWitness : SymmetryFactor.TwoParabolaModel :=
  SymmetryFactor.TwoParabolaModel.asymmetricModel

end ChemRelation
