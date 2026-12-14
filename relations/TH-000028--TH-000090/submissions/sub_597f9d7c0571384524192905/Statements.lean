/-
  Public statements for the relation between TH-000028 (Förster Resonance
  Energy Transfer) and TH-000090 (Fermi Golden Rule for Photon Absorption).

  The main declaration `ChemRelation.Result` is a conditional composition:
  for any explicit bridge instance `TransferBridge` (B1) with positive `k_D`,
  `R`, `R₀`, positive FGR constants `ℏ, ω`, and nonnegative resonant density,
  the right-hand FGR formula gives the continuum rate, bridge B1 identifies
  it with the left-hand Förster weak-coupling transfer rate, and the left
  `Forster.forster_rate_agreement` yields the closed-form Förster efficiency.

  The concrete witnesses `witnessBridgeR2` and `witnessBridgeR0` evaluate both
  sides at explicit numerical data: at `k_D = 1`, `R₀ = 1`, `R = 2` the rate is
  `1/64` and the efficiency is `1/65`; at `R = R₀ = 1` the rate is `1` and the
  efficiency is `1/2`.  The exclusion boundary `exposure_distinguishes_distance`
  records that the FRET transfer rate depends on distance while a fixed FGR
  instance alone does not; without bridge B1 the two sides are not equivalent.
-/
import Proofs

namespace ChemRelation

/-- **Main relation declaration.**  Conditional composition of the FGR
golden-rule continuum rate and the Förster weak-coupling transfer rate under
the explicit bridge `TransferBridge` (B1).

  Given a bridge instance `b : TransferBridge kD R R0`, the theorem states:
  * the FGR selected final energy is above `Ei` (right `FGR.photon_absorption`);
  * the right-hand golden-rule formula gives `totalRate` as
    `(2π/ℏ) ‖V(Ef)‖² ρ(Ef)`;
  * under B1 this rate equals the left-hand Förster rate
    `k_D (R₀/R)^6`;
  * substituting it into the left rate efficiency gives the closed-form
    Förster efficiency `1 / (1 + (R/R₀)^6)`.

  This is not a model equivalence or result equivalence: the FGR interface has
  no distance `R` or efficiency `E(R)`, and B1 is an explicit non-derived
  modeling hypothesis. -/
theorem Result {kD R R0 : ℝ} (b : TransferBridge kD R R0) :
    let Ef := FGR.selectedEnergy b.Ei b.hbar b.omega
    b.Ei < Ef ∧
    FGR.totalRate b.Ei b.hbar b.omega b.V b.rho =
        (2 * Real.pi / b.hbar) * ‖b.V Ef‖ ^ 2 * b.rho Ef ∧
    FGR.totalRate b.Ei b.hbar b.omega b.V b.rho =
        Forster.transferRate kD R R0 ∧
    Forster.rateEfficiency kD (FGR.totalRate b.Ei b.hbar b.omega b.V b.rho) =
        Forster.transferEfficiency R R0 := by
  dsimp only
  have hFGR := FGR.photon_absorption b.Ei b.hbar b.omega b.V b.rho
    b.hbar_pos b.omega_pos b.rho_nonneg
  rcases hFGR with ⟨hEf_gt, _hRes, _hTrans, hRateFormula, _hNonneg, _hZero⟩
  refine ⟨hEf_gt, hRateFormula, ?_, ?_⟩
  · simpa [mappedRate] using bridge_rate_eq b
  · simpa [mappedEfficiency, mappedRate] using bridge_efficiency_eq b

/-- Boundary statement at `R = R₀`: under bridge B1 the FGR rate equals the
donor decay rate and the efficiency is exactly `1/2`. -/
theorem boundary_at_R0_statement {kD R0 : ℝ} (b : TransferBridge kD R0 R0) :
    mappedRate b = kD ∧ mappedEfficiency b = 1 / 2 :=
  bridge_at_R0 b

/-- Exclusion/distinguishability boundary: the Förster transfer rate takes
different values at `R = R₀` and `R = 2 R₀`; a fixed FGR instance alone has
no distance parameter, so B1 (inverse-cube coupling scaling) is indispensable
to the composition. -/
theorem exposure_distinguishes_distance_statement :
    Forster.transferRate 1 1 1 ≠ Forster.transferRate 1 2 1 :=
  exposure_distinguishes_distance

/-- **Non-empty concrete witness.**  Both explicit bridge instances evaluate
the FGR rate, the Förster rate, and the efficiency at concrete numbers. -/
theorem witness_concrete :
    mappedRate witnessBridgeR2 = 1 / 64 ∧
    Forster.transferRate 1 2 1 = 1 / 64 ∧
    mappedEfficiency witnessBridgeR2 = 1 / 65 ∧
    Forster.transferEfficiency 2 1 = 1 / 65 ∧
    mappedRate witnessBridgeR0 = 1 ∧
    Forster.transferRate 1 1 1 = 1 ∧
    mappedEfficiency witnessBridgeR0 = 1 / 2 ∧
    Forster.transferEfficiency 1 1 = 1 / 2 := by
  refine ⟨witnessR2_rate, ?_, witnessR2_efficiency, ?_,
    witnessR0_rate, ?_, witnessR0_efficiency, ?_⟩ <;>
    norm_num [Forster.transferRate, Forster.transferEfficiency]

/-- Concrete instance of the main theorem at `witnessBridgeR2`. -/
theorem witness_Result_R2 :
    let Ef := FGR.selectedEnergy witnessBridgeR2.Ei witnessBridgeR2.hbar
      witnessBridgeR2.omega
    witnessBridgeR2.Ei < Ef ∧
    FGR.totalRate witnessBridgeR2.Ei witnessBridgeR2.hbar witnessBridgeR2.omega
        witnessBridgeR2.V witnessBridgeR2.rho =
      (2 * Real.pi / witnessBridgeR2.hbar) *
        ‖witnessBridgeR2.V Ef‖ ^ 2 * witnessBridgeR2.rho Ef ∧
    FGR.totalRate witnessBridgeR2.Ei witnessBridgeR2.hbar witnessBridgeR2.omega
        witnessBridgeR2.V witnessBridgeR2.rho = Forster.transferRate 1 2 1 ∧
    Forster.rateEfficiency 1
        (FGR.totalRate witnessBridgeR2.Ei witnessBridgeR2.hbar witnessBridgeR2.omega
          witnessBridgeR2.V witnessBridgeR2.rho) =
      Forster.transferEfficiency 2 1 :=
  Result witnessBridgeR2

end ChemRelation
