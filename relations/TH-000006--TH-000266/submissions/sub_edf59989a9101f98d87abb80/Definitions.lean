/-
  Bridge definitions for the relation exploration between

    TH-000006  Jarzynski Equality
    TH-000266  Isothermal–Isobaric Enthalpy Response and Fluctuations

  Candidate space: the finite two-state canonical ensemble of the left artifact,
  compared with the general measure-space Boltzmann ensemble interface of the
  right artifact.  The left's two labels are identified with `Bool`; the left's
  initial canonical probabilities become a finitely supported probability
  measure on `Bool`; the left's work values are used as the right's arbitrary
  observable `E`; and the right's volume observable is set to zero (the
  zero-volume, zero-pressure slice).  No physical identification of a work
  protocol with an NPT phase-space ensemble is claimed.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Calculus.Deriv.Add

namespace ChemRelation

open MeasureTheory

noncomputable section

/-- The left initial canonical probability distribution, as a finitely supported
    measure on the two labels `Bool`.  Its weights are the left initial
    Boltzmann probabilities `1 / Z_i` and `e^{-1} / Z_i`. -/
def leftWorkMeasure : Measure Bool :=
  Measure.sum fun i : Bool =>
    ENNReal.ofReal (Jarzynski.initial.prob i) • Measure.dirac i

/-- The left work observable on `Bool`, read as the right general-ensemble
    observable `E` (with zero volume observable). -/
def leftWork : Bool → ℝ := fun i => Jarzynski.work i

/-- Zero volume observable: in the bridge the right NPT observable is evaluated
    at zero volume and zero pressure, so its microscopic enthalpy reduces to the
    chosen energy observable. -/
def zeroVolume : Bool → ℝ := fun _ => 0

/-- Normalized log-partition function of the left work distribution in the right
    general-ensemble interface, as a function of the auxiliary inverse
    temperature `β`. -/
def workLogPartition (b : ℝ) : ℝ :=
  NPT.nptLogZ leftWorkMeasure leftWork zeroVolume 0 b

/-- Mean work under the left initial canonical distribution (the left side's
    equilibrium work mean, used only to distinguish it from the tilted
    distribution produced by the right response theorem). -/
def leftInitialMeanWork : ℝ :=
  Jarzynski.initial.ensembleAverage Jarzynski.work

/-- Mean work under the tilted (Jarzynski-reweighted) two-state distribution. -/
def tiltedWorkMean : ℝ :=
  NPT.nptMeanH leftWorkMeasure leftWork zeroVolume 1 0

/-- Variance of the work under the tilted (Jarzynski-reweighted) two-state
    distribution. -/
def tiltedWorkVariance : ℝ :=
  NPT.nptVarH leftWorkMeasure leftWork zeroVolume 1 0

/-- **Bridge premise B1 (finite work-ensemble bridge).**  The right general
    Boltzmann partition function and its logarithm on the finite work ensemble
    equal the left Jarzynski exponential-work average and minus the left
    reduced free-energy difference. -/
def finiteWorkBridge : Prop :=
  NPT.nptZ leftWorkMeasure leftWork zeroVolume 1 0 = Jarzynski.expWork ∧
  NPT.nptLogZ leftWorkMeasure leftWork zeroVolume 0 1 = -Jarzynski.deltaF

/-- **Bridge premise B2 (specialized right response).**  The right accepted
    general-ensemble theorem, specialized to the finite work ensemble, gives the
    first two cumulants of the tilted work distribution as derivatives of the
    logarithm of the finite partition function. -/
def workResponseStatement : Prop :=
  tiltedWorkMean = -deriv workLogPartition 1 ∧
  tiltedWorkVariance = deriv (deriv workLogPartition) 1 ∧
  0 ≤ tiltedWorkVariance

/-- **Proposition-level statement of the composed finite relation.**  It
    bundles (i) the left two-state Jarzynski equality, (ii) the exact transfer
    of its exponential-work average and free-energy difference to the right
    general Boltzmann partition function, and (iii) the specialization of the
    right mean/variance response theorem to the tilted work distribution.
    The statement is conditional on the declared finite bridge; it asserts no
    physical identification of the left work protocol with an NPT phase-space
    ensemble and no equality between the left and right physical quantities. -/
def ResultStatement : Prop :=
  (Real.exp (-(Jarzynski.initial.beta) * Jarzynski.deltaF) = Jarzynski.expWork ∧
    Jarzynski.expWork = (1 + Real.exp (-2)) / (1 + Real.exp (-1))) ∧
  NPT.nptZ leftWorkMeasure leftWork zeroVolume 1 0 = Jarzynski.expWork ∧
  (-Jarzynski.deltaF = workLogPartition 1) ∧
  tiltedWorkMean = -deriv workLogPartition 1 ∧
  tiltedWorkVariance = deriv (deriv workLogPartition) 1 ∧
  0 ≤ tiltedWorkVariance

end

end ChemRelation
