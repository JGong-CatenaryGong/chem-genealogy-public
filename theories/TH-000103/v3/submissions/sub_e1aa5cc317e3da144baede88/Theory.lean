/-
  Theory.lean -- entry point for TH-000103 (SHG phase matching).
  Lean 4.36.0 / mathlib v4.36.0.
-/
import Definitions
import Statements
import Proofs

set_option maxHeartbeats 0

noncomputable section

namespace SHG

theorem phaseMatchingStatement : PhaseMatchingStatement := by
  intro eta I1 L
  exact shgIntensity_matched eta I1 L

theorem phaseMatchingDeltaKStatement :
    ∀ (eta I1 L k1 k2 : ℝ), deltaK k1 k2 = 0 →
      shgIntensity eta I1 L (deltaK k1 k2) = eta * I1 ^ 2 * L ^ 2 := by
  intro eta I1 L k1 k2 h
  exact shgIntensity_of_deltaK_zero eta I1 L k1 k2 h

theorem zeroLocusStatement : ZeroLocusStatement := by
  intro eta I1 dk L hdk hz
  exact shgIntensity_zero_of_phaseMismatchZero eta I1 dk L hdk hz

theorem mismatchBoundStatement : MismatchBoundStatement := by
  intro eta I1 dk hdk L
  exact shgIntensity_abs_le_mismatch eta I1 dk hdk L

theorem deltaKStatement : DeltaKStatement := by
  intro k1 k2
  rfl

theorem nontrivialityStatement : NontrivialityStatement := shg_nontrivial_witness

theorem quadraticGrowthStatement : QuadraticGrowthStatement := by
  intro L1 L2 hL1 h12
  exact shg_quadratic_growth L1 L2 hL1 h12

/-- Packaged result: all claims of the Theory Card that are formalized here. -/
theorem shg_theorem :
    PhaseMatchingStatement ∧ ZeroLocusStatement ∧ MismatchBoundStatement ∧
      DeltaKStatement ∧ QuadraticGrowthStatement ∧ NontrivialityStatement := by
  exact ⟨phaseMatchingStatement, zeroLocusStatement, mismatchBoundStatement,
    deltaKStatement, quadraticGrowthStatement, nontrivialityStatement⟩

end SHG
