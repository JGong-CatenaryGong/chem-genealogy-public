/-
ChemLean relation package — Proofs layer.

Projections and audit facts for the main relation declaration `ChemRelation.Result`.
Nothing here introduces new assumptions: every statement is a direct projection of
`Result` or an already-proved endpoint theorem.
-/
import Statements

namespace ChemRelation

open ChemLean.Kernel

/-! ## 1. Projections of the main result -/

/-- The left half of `Result`: the Landau–Zener law in the shared `h` convention,
together with its probability bounds, under the bridge hypothesis. -/
theorem Result_left :
    ∀ (M : LZ.LandauZenerModel) (C : PhysicalConstants), SameKernelHbar M C →
      M.exponent = 4 * Real.pi ^ 2 * M.V ^ 2 / (C.h * |M.α|) ∧
      M.diabaticSurvival
        = Real.exp (-(4 * Real.pi ^ 2 * M.V ^ 2 / (C.h * |M.α|))) ∧
      0 < M.diabaticSurvival ∧ M.diabaticSurvival ≤ 1 ∧
      M.diabaticSurvival + M.adiabaticSurvival = 1 :=
  Result.1

/-- The right half of `Result`: the CCR Heisenberg bound written through the same
kernel constant. -/
theorem Result_right :
    ∀ C : PhysicalConstants,
      (CCR.hbar C).val / 2 = C.h / (4 * Real.pi) ∧
      0 < (CCR.hbar C).val / 2 :=
  Result.2.1

/-- The separation half of `Result`: the shared `ℏ` does not determine the
Landau–Zener survival probability. -/
theorem Result_separation :
    ∃ M N : LZ.LandauZenerModel,
      M.hbar = N.hbar ∧ M.diabaticSurvival ≠ N.diabaticSurvival :=
  Result.2.2

/-! ## 2. Explicit witnesses -/

/-- The shared reduced constant at the natural-unit kernel constants. -/
theorem witness_shared_constant :
    LZ.hbarOf LZ.unitConstants = (CCR.hbar LZ.unitConstants).val :=
  shared_hbar LZ.unitConstants

/-- Numerical values of the two separation witnesses: coupling zero gives
`P_dia = 1`, coupling one gives `P_dia = exp(-4π²) < 1`. -/
theorem witness_lz_probabilities :
    (zeroCouplingKernelModel LZ.unitConstants).diabaticSurvival = 1 ∧
    LZ.hbarModel.diabaticSurvival = Real.exp (-(4 * Real.pi ^ 2)) :=
  ⟨zeroCouplingKernelModel_survival LZ.unitConstants, LZ.hbarModel_diabaticSurvival⟩

/-- The right endpoint is non-vacuous and its bound is attained in the two-level
witness model: `σ_z σ_y = ℏ/2` with `ℏ = 2`. -/
theorem ccr_witness_saturates :
    CCR.stdDev CCR.zOp CCR.psi * CCR.stdDev CCR.yOp CCR.psi = (2 : ℝ) / 2 :=
  CCR.uncertainty_bound_is_sharp.1

end ChemRelation
