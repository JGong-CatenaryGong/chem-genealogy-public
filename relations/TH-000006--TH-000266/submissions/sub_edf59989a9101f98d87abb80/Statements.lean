/-
  Public statements, compatibility boundary and non-empty concrete witnesses for
  the conditional finite ensemble composition between

    TH-000006  Jarzynski Equality
    TH-000266  Isothermal–Isobaric Enthalpy Response and Fluctuations

  The relation is a conditional composition on the finite two-state work
  ensemble shared by the left canonical ensemble and the right general
  measure-space Boltzmann interface.  It is not a physical identification of
  the left work protocol with an NPT phase-space ensemble, not a model
  equivalence of the full theories, and not a result-equivalence claim.
-/
import Proofs

namespace ChemRelation

noncomputable section

/-- **Primary relation declaration.**  Within the declared finite two-state
    bridge, the left accepted Jarzynski equality, the right accepted general
    ensemble response theorem `NPT.general_ensemble_response`, and the transfer
    of the left exponential-work average / reduced free-energy difference to the
    right finite partition function are combined.  The resulting statement
    records the left two-state equality, the partition/log-partition transfer,
    and the right mean/variance response identities for the tilted work
    distribution. -/
theorem Result : ResultStatement := resultProof

/-- Non-empty concrete witness: the entire finite composition is a closed
    theorem on the declared left numbers, and the bridge/response statements
    are explicitly witnessed in `witness_values`. -/
theorem witness_Result : ResultStatement := Result

/-- Explicit numerical witness for the composed relation.  It records the left
    exponential-work average, the right finite partition and log-partition
    values, the tilted work mean and variance, strict positivity of the
    variance, and the boundary that the tilted mean differs from the left
    initial mean work. -/
theorem witness_values :
    Jarzynski.expWork = (1 + Real.exp (-2)) / (1 + Real.exp (-1)) ∧
    NPT.nptZ leftWorkMeasure leftWork zeroVolume 1 0 =
      (1 + Real.exp (-2)) / (1 + Real.exp (-1)) ∧
    NPT.nptLogZ leftWorkMeasure leftWork zeroVolume 0 1 = -Jarzynski.deltaF ∧
    tiltedWorkMean = (2 * Real.exp (-2) - 1) / (1 + Real.exp (-2)) ∧
    tiltedWorkVariance = 9 * Real.exp (-2) / (1 + Real.exp (-2)) ^ 2 ∧
    0 < tiltedWorkVariance ∧
    leftInitialMeanWork = (2 - Real.exp (-1)) / (1 + Real.exp (-1)) ∧
    leftInitialMeanWork ≠ tiltedWorkMean := by
  refine ⟨Jarzynski.two_state_equality.2, ?_, nptLogZ_work_at_one,
    tiltedWorkMean_eq, tiltedWorkVariance_eq, tiltedWorkVariance_pos,
    leftInitialMeanWork_eq, leftInitialMeanWork_ne_tiltedWorkMean⟩
  rw [nptZ_work_at_one]
  exact Jarzynski.two_state_equality.2

/-- Compatibility boundary: the right response theorem is applied to the
    Jarzynski-reweighted distribution, whose mean differs from the left initial
    equilibrium mean work.  Hence the composition is not a statement that the
    left initial work mean equals the right mean enthalpy. -/
theorem boundary_tilted_work_ne_initial :
    leftInitialMeanWork ≠ tiltedWorkMean :=
  leftInitialMeanWork_ne_tiltedWorkMean

end

end ChemRelation
