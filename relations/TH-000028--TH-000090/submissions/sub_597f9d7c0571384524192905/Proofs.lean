/-
  Proofs for the conditional composition between TH-000028 (FRET) and
  TH-000090 (FGR photon absorption).

  All results are conditional on the explicit bridge premise
  `ChemRelation.TransferBridge` (B1).  The proofs combine:
  * the right-hand golden-rule formula
    `FGR.totalRate Ei ℏ ω V ρ = (2π / ℏ) ‖V Ef‖^2 ρ Ef`;
  * the bridge scaling `V(Ef) = g (R₀/R)^3` and prefactor matching
    `(2π/ℏ) g^2 ρ(Ef) = k_D`;
  * the left-hand weak-coupling rate formula
    `Forster.forster_rate_agreement`, giving
    `E = k_T/(k_T+k_D) = 1/(1+(R/R₀)^6)`.
-/
import Definitions

namespace ChemRelation

/-- The complex norm squared of a real cast equals the real square. -/
lemma norm_sq_complex_ofReal (x : ℝ) : ‖(x : ℂ)‖ ^ 2 = x ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The bridged FGR continuum rate equals the Förster weak-coupling transfer
rate.  This is derived from the right-hand golden-rule formula and the
explicit bridge equations B1a/B1b. -/
theorem bridge_rate_eq {kD R R0 : ℝ} (b : TransferBridge kD R R0) :
    mappedRate b = Forster.transferRate kD R R0 := by
  unfold mappedRate Forster.transferRate
  have hformula : FGR.totalRate b.Ei b.hbar b.omega b.V b.rho =
      (2 * Real.pi / b.hbar) * ‖b.V (FGR.selectedEnergy b.Ei b.hbar b.omega)‖ ^ 2 *
        b.rho (FGR.selectedEnergy b.Ei b.hbar b.omega) := by
    rw [FGR.totalRate, FGR.transition_eval]
  rw [hformula]
  have hVnorm :
      ‖b.V (FGR.selectedEnergy b.Ei b.hbar b.omega)‖ ^ 2 =
        (b.g * (R0 / R) ^ 3) ^ 2 := by
    rw [b.coupling_eq, norm_sq_complex_ofReal]
  rw [hVnorm]
  calc
    (2 * Real.pi / b.hbar) * (b.g * (R0 / R) ^ 3) ^ 2 *
        b.rho (FGR.selectedEnergy b.Ei b.hbar b.omega)
        = ((2 * Real.pi / b.hbar) * b.g ^ 2 *
            b.rho (FGR.selectedEnergy b.Ei b.hbar b.omega)) *
            ((R0 / R) ^ 3) ^ 2 := by ring
    _ = kD * (R0 / R) ^ 6 := by
      rw [b.prefactor_eq]
      ring

/-- The FRET rate efficiency evaluated at the bridged FGR rate equals the
closed-form Förster efficiency.  This uses the accepted left theorem
`Forster.forster_rate_agreement`, conditional on left gap A6. -/
theorem bridge_efficiency_eq {kD R R0 : ℝ} (b : TransferBridge kD R R0) :
    mappedEfficiency b = Forster.transferEfficiency R R0 := by
  unfold mappedEfficiency
  rw [bridge_rate_eq b]
  exact Forster.forster_rate_agreement b.hkD b.hR b.hR0

/-- At `R = R₀` the bridged continuum rate equals the donor decay rate and
the efficiency is exactly `1/2` (left `Forster.forster_rate_criterion`). -/
theorem bridge_at_R0 {kD R0 : ℝ} (b : TransferBridge kD R0 R0) :
    mappedRate b = kD ∧ mappedEfficiency b = 1 / 2 := by
  have hcrit := Forster.forster_rate_criterion b.hkD b.hR0
  constructor
  · rw [bridge_rate_eq b]
    exact hcrit.1
  · unfold mappedEfficiency
    rw [bridge_rate_eq b]
    exact hcrit.2

/-- Concrete final-state density used by the non-vacuity witnesses. -/
def witnessRho : ℝ → ℝ := fun _ => 1

/-- Constant coupling `1/8` for the concrete witness at `R = 2 R₀`. -/
noncomputable def witnessVR2 : ℝ → ℂ := fun _ => ((1 / 8 : ℝ) : ℂ)

/-- Constant coupling `1` for the concrete witness at `R = R₀`. -/
def witnessVR0 : ℝ → ℂ := fun _ => ((1 : ℝ) : ℂ)

/-- Concrete bridge witness at `k_D = 1`, `R = 2`, `R₀ = 1`,
`Ei = 0`, `ℏ = 2π`, `ω = 1`, `g = 1`, constant `ρ = 1`, and
`V = 1/8 = g (R₀/R)^3`. -/
noncomputable def witnessBridgeR2 : TransferBridge 1 2 1 where
  Ei := 0
  hbar := 2 * Real.pi
  omega := 1
  V := witnessVR2
  rho := witnessRho
  hkD := by norm_num
  hR := by norm_num
  hR0 := by norm_num
  hbar_pos := by positivity
  omega_pos := by norm_num
  rho_nonneg := by simp [witnessRho]
  g := 1
  coupling_eq := by
    simp [witnessVR2]
    norm_num
  prefactor_eq := by
    simp [witnessRho]

/-- Concrete bridge witness at `k_D = 1`, `R = 1`, `R₀ = 1`,
`Ei = 0`, `ℏ = 2π`, `ω = 1`, `g = 1`, constant `ρ = 1`, and `V = 1`. -/
noncomputable def witnessBridgeR0 : TransferBridge 1 1 1 where
  Ei := 0
  hbar := 2 * Real.pi
  omega := 1
  V := witnessVR0
  rho := witnessRho
  hkD := by norm_num
  hR := by norm_num
  hR0 := by norm_num
  hbar_pos := by positivity
  omega_pos := by norm_num
  rho_nonneg := by simp [witnessRho]
  g := 1
  coupling_eq := by
    simp [witnessVR0]
  prefactor_eq := by
    simp [witnessRho]

/-- Concrete rate value `mappedRate witnessBridgeR2 = 1/64`. -/
theorem witnessR2_rate : mappedRate witnessBridgeR2 = 1 / 64 := by
  rw [bridge_rate_eq witnessBridgeR2]
  norm_num [Forster.transferRate]

/-- Concrete efficiency value `mappedEfficiency witnessBridgeR2 = 1/65`. -/
theorem witnessR2_efficiency : mappedEfficiency witnessBridgeR2 = 1 / 65 := by
  rw [bridge_efficiency_eq witnessBridgeR2]
  norm_num [Forster.transferEfficiency]

/-- Concrete rate value `mappedRate witnessBridgeR0 = 1`. -/
theorem witnessR0_rate : mappedRate witnessBridgeR0 = 1 := by
  rw [bridge_rate_eq witnessBridgeR0]
  norm_num [Forster.transferRate]

/-- Concrete efficiency value `mappedEfficiency witnessBridgeR0 = 1/2`. -/
theorem witnessR0_efficiency : mappedEfficiency witnessBridgeR0 = 1 / 2 := by
  rw [bridge_efficiency_eq witnessBridgeR0]
  norm_num [Forster.transferEfficiency]

/-- The explicit FGR formula at the concrete `R = 2 R₀` witness yields
`(2π/ℏ) * ‖1/8‖^2 * 1 = (2π/(2π)) * (1/64) * 1 = 1/64`. -/
theorem witnessR2_fgr_formula :
    FGR.totalRate witnessBridgeR2.Ei witnessBridgeR2.hbar witnessBridgeR2.omega
        witnessBridgeR2.V witnessBridgeR2.rho = 1 / 64 := by
  change mappedRate witnessBridgeR2 = 1 / 64
  exact witnessR2_rate

/-- The explicit FGR formula at the concrete `R = R₀` witness yields rate `1`. -/
theorem witnessR0_fgr_formula :
    FGR.totalRate witnessBridgeR0.Ei witnessBridgeR0.hbar witnessBridgeR0.omega
        witnessBridgeR0.V witnessBridgeR0.rho = 1 := by
  change mappedRate witnessBridgeR0 = 1
  exact witnessR0_rate

/-- The transfer rate distinguishes the concrete distances `R = R₀` and
`R = 2 R₀`: the same constant FGR rate cannot satisfy the bridge at both
because the bridge requires inverse-cube coupling scaling. -/
theorem exposure_distinguishes_distance :
    Forster.transferRate 1 1 1 ≠ Forster.transferRate 1 2 1 := by
  norm_num [Forster.transferRate]

/-- A single FGR instance (fixed `Ei, ℏ, ω, V, ρ`) can satisfy the bridge at
only one positive distance `R` for fixed `k_D, R₀`: equality of bridged rates
would force `R₁ = R₂`.  This is the formal exclusion boundary showing that the
distance dependence lives in bridge B1, not in FGR alone. -/
theorem bridge_unique_distance {kD R1 R2 R0 : ℝ}
    (b1 : TransferBridge kD R1 R0) (b2 : TransferBridge kD R2 R0)
    (hEi : b1.Ei = b2.Ei) (hhbar : b1.hbar = b2.hbar)
    (hω : b1.omega = b2.omega) (hV : b1.V = b2.V) (hrho : b1.rho = b2.rho) :
    R1 = R2 := by
  have htotal : mappedRate b1 = mappedRate b2 := by
    simp only [mappedRate]
    rw [hEi, hhbar, hω, hV, hrho]
  rw [bridge_rate_eq b1, bridge_rate_eq b2] at htotal
  unfold Forster.transferRate at htotal
  have hpow : (R0 / R1) ^ 6 = (R0 / R2) ^ 6 := by
    exact mul_left_cancel₀ b1.hkD.ne' htotal
  have hp1 : 0 < R0 / R1 := div_pos b1.hR0 b1.hR
  have hp2 : 0 < R0 / R2 := div_pos b2.hR0 b2.hR
  have hbase : R0 / R1 = R0 / R2 :=
    (pow_left_inj₀ hp1.le hp2.le (by norm_num : (6 : ℕ) ≠ 0)).mp hpow
  have hcross : R0 * R2 = R0 * R1 :=
    (div_eq_div_iff b1.hR.ne' b2.hR.ne').mp hbase
  exact (mul_left_cancel₀ b1.hR0.ne' hcross).symm

end ChemRelation
