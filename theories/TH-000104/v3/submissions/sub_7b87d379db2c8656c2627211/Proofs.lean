import Definitions

/-!
# PURCELL — proofs

The ideal Purcell factor `F_P = (3/(4π²))(λ/n)³(Q/V)` and the three reduction
factors (position, orientation, detuning) with their monotonicity lemmas.
-/

namespace PURCELL

/-! ## The ideal factor -/

/-- Cleared-denominator form of the ideal Purcell factor:
`F_P = 3 λ³ Q / (4 π² n³ V)`. -/
theorem purcellFactor_eq {lam n Q V : ℝ} (hn : n ≠ 0) (hV : V ≠ 0) :
    purcellFactor lam n Q V = 3 * lam ^ 3 * Q / (4 * Real.pi ^ 2 * n ^ 3 * V) := by
  unfold purcellFactor
  field_simp

/-- The factor depends on the cavity only through the ratio `Q / V`: scaling
`Q ↦ a Q` and `V ↦ b V` scales the factor by `a / b`. -/
theorem purcellFactor_scaling (lam n Q V a b : ℝ) :
    purcellFactor lam n (a * Q) (b * V) = a / b * purcellFactor lam n Q V := by
  unfold purcellFactor
  ring_nf

/-- Positivity of the ideal factor for physical parameters. -/
theorem purcellFactor_pos {lam n Q V : ℝ} (hl : 0 < lam) (hn : 0 < n)
    (hQ : 0 < Q) (hV : 0 < V) : 0 < purcellFactor lam n Q V := by
  unfold purcellFactor
  have hpi : (0 : ℝ) < Real.pi ^ 2 := by positivity
  positivity

/-! ## The reduction factors -/

/-- A mode profile with `|u| ≤ 1` (emitter not above the field maximum) cannot
enhance beyond the ideal factor. -/
theorem modeProfileFactor_le_one {u : ℝ} (h : |u| ≤ 1) :
    modeProfileFactor u ≤ 1 := by
  unfold modeProfileFactor
  have h1 : u ≤ 1 := (abs_le.mp h).2
  have h2 : -1 ≤ u := (abs_le.mp h).1
  nlinarith [sq_nonneg (u - 1), sq_nonneg (u + 1)]

/-- A dipole that is not parallel to the field, `|cos θ| ≤ 1`, gives an
orientation factor at most one. -/
theorem orientationFactor_le_one {c : ℝ} (h : |c| ≤ 1) :
    orientationFactor c ≤ 1 := by
  unfold orientationFactor
  have h1 : c ≤ 1 := (abs_le.mp h).2
  have h2 : -1 ≤ c := (abs_le.mp h).1
  nlinarith [sq_nonneg (c - 1), sq_nonneg (c + 1)]

/-- The Lorentzian detuning factor is at most one and positive for a positive
cavity linewidth. -/
theorem detuningFactor_le_one {kappa delta : ℝ} (_hk : 0 < kappa) :
    detuningFactor kappa delta ≤ 1 := by
  unfold detuningFactor
  have hsq : (0 : ℝ) ≤ (2 * delta / kappa) ^ 2 := sq_nonneg _
  have hden : (0 : ℝ) < 1 + (2 * delta / kappa) ^ 2 := by linarith
  rw [div_le_one hden]
  linarith

/-- The detuning factor is strictly positive. -/
theorem detuningFactor_pos {kappa delta : ℝ} (_hk : 0 < kappa) :
    0 < detuningFactor kappa delta := by
  unfold detuningFactor
  have hsq : (0 : ℝ) ≤ (2 * delta / kappa) ^ 2 := sq_nonneg _
  have hden : (0 : ℝ) < 1 + (2 * delta / kappa) ^ 2 := by linarith
  positivity

/-! ## The effective factor never exceeds the ideal one -/

/-- Displacement from the field maximum, dipole misalignment and spectral
detuning can only reduce the enhancement:
`F_eff = F_P · |u|² · cos²θ · L(δ) ≤ F_P`. -/
theorem effective_le_ideal {lam n Q V u c kappa delta : ℝ}
    (hF : 0 < purcellFactor lam n Q V) (hu : |u| ≤ 1) (hc : |c| ≤ 1)
    (hk : 0 < kappa) :
    effectivePurcellFactor lam n Q V u c kappa delta ≤ purcellFactor lam n Q V := by
  unfold effectivePurcellFactor
  have h1 : modeProfileFactor u ≤ 1 := modeProfileFactor_le_one hu
  have h2 : orientationFactor c ≤ 1 := orientationFactor_le_one hc
  have h1' : (0 : ℝ) ≤ modeProfileFactor u := by unfold modeProfileFactor; positivity
  have h2' : (0 : ℝ) ≤ orientationFactor c := by unfold orientationFactor; positivity
  have h3 : detuningFactor kappa delta ≤ 1 := detuningFactor_le_one hk
  have h3' : (0 : ℝ) ≤ detuningFactor kappa delta :=
    le_of_lt (detuningFactor_pos hk)
  have hprod : modeProfileFactor u * orientationFactor c * detuningFactor kappa delta ≤ 1 := by
    have h12 : modeProfileFactor u * orientationFactor c ≤ 1 := by
      calc modeProfileFactor u * orientationFactor c ≤ 1 * 1 := by
            exact mul_le_mul h1 h2 h2' (by norm_num)
        _ = 1 := by ring
    calc modeProfileFactor u * orientationFactor c * detuningFactor kappa delta
        ≤ 1 * 1 := mul_le_mul h12 h3 h3' (by norm_num)
      _ = 1 := by ring
  calc purcellFactor lam n Q V * modeProfileFactor u * orientationFactor c *
        detuningFactor kappa delta
      = purcellFactor lam n Q V *
          (modeProfileFactor u * orientationFactor c * detuningFactor kappa delta) := by ring
    _ ≤ purcellFactor lam n Q V * 1 := mul_le_mul_of_nonneg_left hprod (le_of_lt hF)
    _ = purcellFactor lam n Q V := by ring

/-! ## Kernel unit convention -/

/-- Energies (and the emission rate scale they set) are read in coherent SI
joules through the kernel unit roundtrip. -/
theorem purcell_in_joule (E : ℝ) :
    ChemLean.Kernel.SIUnit.valueIn ChemLean.Kernel.SIUnit.joule
      (ChemLean.Kernel.SIUnit.ofValue ChemLean.Kernel.SIUnit.joule E) = E :=
  ChemLean.Kernel.SIUnit.valueIn_ofValue ChemLean.Kernel.SIUnit.joule E

/-! ## Nontriviality witnesses -/

/-- Doubling the quality factor doubles the ideal factor (linearity in `Q/V`,
checked on a concrete cavity). -/
theorem witness_doubling_Q :
    purcellFactor 2 1 2000 10 = 2 * purcellFactor 2 1 1000 10 := by
  unfold purcellFactor
  ring_nf

/-- An emitter at half the field amplitude on resonance and aligned gives one
quarter of the ideal factor. -/
theorem witness_half_profile :
    effectivePurcellFactor 2 1 1000 10 (1 / 2) 1 1 0 =
      purcellFactor 2 1 1000 10 / 4 := by
  unfold effectivePurcellFactor purcellFactor modeProfileFactor orientationFactor
    detuningFactor
  norm_num
  ring

/-- The reduction is strict: the quarter-strength configuration enhances less
than the ideal factor. -/
theorem witness_reduced_strict :
    effectivePurcellFactor 2 1 1000 10 (1 / 2) 1 1 0 <
      purcellFactor 2 1 1000 10 := by
  rw [witness_half_profile]
  have h : 0 < purcellFactor 2 1 1000 10 :=
    purcellFactor_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Off resonance by half a linewidth the detuning factor drops to one half. -/
theorem witness_detuning_half :
    detuningFactor 1 (1 / 2) = 1 / 2 := by
  unfold detuningFactor
  norm_num

end PURCELL
