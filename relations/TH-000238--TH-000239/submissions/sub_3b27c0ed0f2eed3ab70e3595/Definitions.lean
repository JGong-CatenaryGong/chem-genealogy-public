/-
  Definitions for the relation between TH-000238 (Preformed Dimer Mass-Action
  Population Model) and TH-000239 (Dynamic Excimer Formation and Delayed
  Long-Wavelength Emission).

  The shared symbol is the ground-state monomer concentration `[M]`.  The left
  theory determines it as the equilibrium value `monomerConc K C` of the
  ground-state association `2M ⇌ D`; the right theory assumes it constant and
  uses the effective pseudo-first-order formation rate `k_f[M]`.  The bridge
  below records the identification and the rate dictionary explicitly.  The
  ground-state dimer `D` of the left theory and the excited excimer `N_D` of the
  right theory remain distinct species and are deliberately not identified.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open DIMEREQ EXCIMERKIN

noncomputable section

/-- The right theory's constant ground-state monomer concentration, supplied by
the left theory's equilibrium concentration at association constant `K` and
total monomer-unit concentration `C`. -/
def groundStateMonomer (K C : ℝ) : ℝ := DIMEREQ.monomerConc K C

/-- The right theory's effective pseudo-first-order excimer formation rate
`k_f[M]` when its constant ground-state monomer concentration is supplied by the
left equilibrium. -/
def composedFormationRate (kf K C : ℝ) : ℝ :=
  kf * groundStateMonomer K C

/-- The right theory's initial excimer formation slope `N_0 k_f[M]` under the
same bridge. -/
def composedInitialSlope (N0 kf K C : ℝ) : ℝ :=
  N0 * composedFormationRate kf K C

/-- The right theory's formation rate from a free ground-state monomer
concentration `M`: `k_f[M] = k_f * M`. -/
def rightFormationRate (kf M : ℝ) : ℝ := kf * M

/-- The right theory's initial excimer formation slope `N_0 k_f[M]` from a free
ground-state monomer concentration `M`. -/
def rightInitialSlope (N0 kf M : ℝ) : ℝ :=
  N0 * rightFormationRate kf M

/-- Bridge premise of the conditional composition: positive left model
parameters, positive formation-rate constant `k_f`, and the identification of
the right theory's constant ground-state monomer concentration `M` with the
left equilibrium monomer concentration `monomerConc K C`. -/
def bridgePremise (K C kf M : ℝ) : Prop :=
  0 < K ∧ 0 < C ∧ 0 < kf ∧ M = DIMEREQ.monomerConc K C

/-- Full conclusion of the conditional composition.  It records:

* the bridge premise and the left positive-equilibrium characterization at the
  bridged value `M`;
* positivity of `M`, of the right formation rate `k_f M`, and of the composed
  initial slope;
* the identity of the composed initial slope with the right initial slope
  `N_0 k_f M`;
* both branches of the right dynamic-excimer theorem at `kfM = k_f M`;
* the delayed onset `N_D(0) = 0` with initial derivative `N_0 k_f M`;
* strict increase of the composed initial slope in the left total concentration
  `C`.
-/
def RelationStatement (K C kf M N0 kM kD : ℝ) : Prop :=
  bridgePremise K C kf M ∧
  DIMEREQ.IsPositiveEquilibrium K C M (DIMEREQ.dimerConc K C) ∧
  (∀ m d : ℝ, DIMEREQ.IsPositiveEquilibrium K C m d →
    m = M ∧ d = DIMEREQ.dimerConc K C) ∧
  0 < M ∧ 0 < kf * M ∧
  0 < composedInitialSlope N0 kf K C ∧
  composedInitialSlope N0 kf K C = N0 * (kf * M) ∧
  (EXCIMERKIN.gamma kM (kf * M) ≠ kD →
    EXCIMERKIN.ExcimerNondegStatement N0 kM (kf * M) kD) ∧
  (EXCIMERKIN.gamma kM (kf * M) = kD →
    EXCIMERKIN.ExcimerDegStatement N0 kM (kf * M) kD) ∧
  (EXCIMERKIN.gamma kM (kf * M) ≠ kD →
    EXCIMERKIN.excimerPopulationNondeg N0 kM (kf * M) kD 0 = 0 ∧
    HasDerivAt
      (EXCIMERKIN.excimerPopulationNondeg N0 kM (kf * M) kD)
      (N0 * (kf * M)) 0) ∧
  (∀ C₁ C₂ : ℝ, 0 < C₁ → C₁ < C₂ →
    composedInitialSlope N0 kf K C₁ < composedInitialSlope N0 kf K C₂)

end

end ChemRelation
