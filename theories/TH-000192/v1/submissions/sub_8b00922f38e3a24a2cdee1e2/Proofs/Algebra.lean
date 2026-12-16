/-
# Stokes–Einstein mobility relation: algebraic core

This file proves the algebraic relations connecting the Stokes drag
coefficient `ζ = 6 π η a`, the drag magnitude `F_d = ζ v`, the translational
mobility `μ_mob = ζ⁻¹`, the Einstein diffusivity `D = k_B T μ_mob`, and the
long-time three-dimensional mean-squared displacement `⟨|X_t − X_0|²⟩ = 6 D t`.

All identities are proved from the definitions in `Definitions.lean`; none is a
definitional unfolding only.  The divisibility hypotheses are kept explicit.
-/
import Definitions
import Mathlib.Tactic

namespace ChemLean.STOKESE

open ChemLean.Kernel

noncomputable section

/-! ### Positivity and nonzero lemmas -/

theorem stokesCoefficient_pos {a eta : ℝ} (ha : 0 < a) (heta : 0 < eta) :
    0 < stokesCoefficient a eta := by
  unfold stokesCoefficient
  have h6 : (0 : ℝ) < 6 := by norm_num
  exact mul_pos (mul_pos (mul_pos h6 Real.pi_pos) heta) ha

theorem stokesCoefficient_ne_zero {a eta : ℝ} (ha : 0 < a) (heta : 0 < eta) :
    stokesCoefficient a eta ≠ 0 := ne_of_gt (stokesCoefficient_pos ha heta)

theorem dragForce_pos {a eta v : ℝ} (ha : 0 < a) (heta : 0 < eta) (hv : 0 < v) :
    0 < dragForce a eta v := by
  unfold dragForce
  exact mul_pos (stokesCoefficient_pos ha heta) hv

theorem mobility_pos {a eta : ℝ} (ha : 0 < a) (heta : 0 < eta) :
    0 < mobility a eta := by
  unfold mobility
  exact inv_pos.mpr (stokesCoefficient_pos ha heta)

theorem mobility_ne_zero {a eta : ℝ} (ha : 0 < a) (heta : 0 < eta) :
    mobility a eta ≠ 0 := ne_of_gt (mobility_pos ha heta)

theorem temperatureSlope_pos (kB : ℝ) (hkB : 0 < kB) {a eta : ℝ}
    (ha : 0 < a) (heta : 0 < eta) :
    0 < temperatureSlope kB a eta := by
  unfold temperatureSlope
  exact div_pos hkB (stokesCoefficient_pos ha heta)

theorem inverseEtaAConstant_pos (kB T : ℝ) (hkB : 0 < kB) (hT : 0 < T) :
    0 < inverseEtaAConstant kB T := by
  unfold inverseEtaAConstant
  have h6pi : (0 : ℝ) < 6 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  exact div_pos (mul_pos hkB hT) h6pi

theorem diffusivity_pos_of_pos {kB T a eta : ℝ} (hkB : 0 < kB) (hT : 0 < T)
    (ha : 0 < a) (heta : 0 < eta) :
    0 < diffusivity kB T a eta := by
  unfold diffusivity
  exact mul_pos (mul_pos hkB hT) (mobility_pos ha heta)

theorem diffusivity_pos (M : System) :
    0 < diffusivity M.kB M.T M.a M.eta :=
  diffusivity_pos_of_pos M.kB_pos M.hT M.ha M.heta

theorem diffusivity_ne_zero (M : System) :
    diffusivity M.kB M.T M.a M.eta ≠ 0 := ne_of_gt (diffusivity_pos M)

/-! ### Stokes drag and translational mobility -/

/-- The ratio of speed to Stokes drag magnitude is the translational mobility
`v / F_d = (6 π η a)⁻¹` whenever `v ≠ 0`. -/
theorem mobility_eq_speed_div_drag {a eta : ℝ} (ha : 0 < a) (heta : 0 < eta)
    {v : ℝ} (hv : v ≠ 0) :
    v / dragForce a eta v = mobility a eta := by
  unfold dragForce mobility
  have hc : stokesCoefficient a eta ≠ 0 := stokesCoefficient_ne_zero ha heta
  field_simp [hc, hv]

/-- Mobility times drag coefficient equals one: `μ_mob · 6 π η a = 1`. -/
theorem mobility_mul_stokesCoefficient {a eta : ℝ} (ha : 0 < a) (heta : 0 < eta) :
    mobility a eta * stokesCoefficient a eta = 1 := by
  unfold mobility
  exact inv_mul_cancel₀ (stokesCoefficient_ne_zero ha heta)

/-- Characterization of the mobility: a number `μ` equals the translational
mobility if and only if `μ · 6 π η a = 1`. -/
theorem mobility_iff_mul_eq_one (a eta μ : ℝ) (ha : 0 < a) (heta : 0 < eta) :
    μ = mobility a eta ↔ μ * stokesCoefficient a eta = 1 := by
  have hc : stokesCoefficient a eta ≠ 0 := stokesCoefficient_ne_zero ha heta
  constructor
  · intro h
    rw [h]
    exact mobility_mul_stokesCoefficient ha heta
  · intro h
    have h' : μ * stokesCoefficient a eta * (stokesCoefficient a eta)⁻¹ =
        1 * (stokesCoefficient a eta)⁻¹ := by rw [h]
    rw [mul_assoc, mul_inv_cancel₀ hc, mul_one, one_mul] at h'
    unfold mobility
    exact h'

/-! ### Einstein diffusivity -/

/-- The diffusivity defined through the Einstein mobility relation equals its
closed form `k_B T / (6 π η a)`. -/
theorem diffusivity_eq_einsteinDiffusivity (kB T a eta : ℝ) :
    diffusivity kB T a eta = einsteinDiffusivity kB T a eta := by
  unfold diffusivity mobility einsteinDiffusivity stokesCoefficient
  rw [div_eq_mul_inv]

/-- Eliminating the mobility gives `D · 6 π η a = k_B T`. -/
theorem diffusivity_mul_stokesCoefficient (kB : ℝ) {T a eta : ℝ}
    (ha : 0 < a) (heta : 0 < eta) :
    diffusivity kB T a eta * stokesCoefficient a eta = kB * T := by
  unfold diffusivity mobility
  have hc : stokesCoefficient a eta ≠ 0 := stokesCoefficient_ne_zero ha heta
  rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]

/-- Characterization of the Einstein diffusivity: `D = k_B T μ_mob` if and only
if `D · 6 π η a = k_B T`. -/
theorem diffusivity_iff_mul_eq (M : System) (D : ℝ) :
    D = diffusivity M.kB M.T M.a M.eta ↔
      D * stokesCoefficient M.a M.eta = M.kB * M.T := by
  constructor
  · intro hD
    rw [hD]
    exact diffusivity_mul_stokesCoefficient M.kB M.ha M.heta
  · intro hD
    have hc : stokesCoefficient M.a M.eta ≠ 0 := stokesCoefficient_ne_zero M.ha M.heta
    have hD' : D * stokesCoefficient M.a M.eta * (stokesCoefficient M.a M.eta)⁻¹ =
        M.kB * M.T * (stokesCoefficient M.a M.eta)⁻¹ := by rw [hD]
    rw [mul_assoc, mul_inv_cancel₀ hc, mul_one] at hD'
    rw [hD']
    unfold diffusivity mobility
    rfl

/-! ### Three-dimensional mean-squared displacement -/

/-- The long-time diffusive mean-squared displacement is
`⟨|X_t − X_0|²⟩ = 6 D t = k_B T t / (π η a)`. -/
theorem msd_eq_einsteinMsd (M : System) {t : ℝ} (ht : 0 < t) :
    meanSquaredDisplacement (diffusivity M.kB M.T M.a M.eta) t =
      einsteinMsd M.kB M.T M.a M.eta t := by
  unfold meanSquaredDisplacement diffusivity mobility einsteinMsd stokesCoefficient
  have hc : (6 * Real.pi * M.eta * M.a) ≠ 0 := stokesCoefficient_ne_zero M.ha M.heta
  have hpi : 0 < Real.pi * M.eta * M.a :=
    mul_pos (mul_pos Real.pi_pos M.heta) M.ha
  have hpih : Real.pi * M.eta * M.a ≠ 0 := ne_of_gt hpi
  field_simp [hc, hpih]

/-- Diffusivity substituted into the 3D displacement law yields the explicit
`k_B T t / (π η a)` form. -/
theorem msd_eq_of_diffusivity (M : System) {D t : ℝ}
    (hD : D = diffusivity M.kB M.T M.a M.eta) (ht : 0 < t) :
    meanSquaredDisplacement D t = einsteinMsd M.kB M.T M.a M.eta t := by
  rw [hD]
  exact msd_eq_einsteinMsd M ht

/-- The mean-squared displacement at positive time is strictly positive. -/
theorem msd_pos (M : System) {t : ℝ} (ht : 0 < t) :
    0 < meanSquaredDisplacement (diffusivity M.kB M.T M.a M.eta) t := by
  unfold meanSquaredDisplacement
  have h6 : (0 : ℝ) < 6 := by norm_num
  exact mul_pos (mul_pos h6 (diffusivity_pos M)) ht

/-! ### Proportionality laws -/

/-- `D = c T` with the temperature-independent factor `c = k_B/(6 π η a)`. -/
theorem diffusivity_eq_temperatureSlope_mul (M : System) (T' : ℝ) :
    diffusivity M.kB T' M.a M.eta =
      temperatureSlope M.kB M.a M.eta * T' := by
  unfold diffusivity mobility temperatureSlope stokesCoefficient
  rw [div_eq_mul_inv]
  ring

/-- Ratio form of direct proportionality to temperature:
`D(T₁)/D(T₂) = T₁/T₂`. -/
theorem diffusivity_ratio_temperature (M : System) {T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    diffusivity M.kB T₁ M.a M.eta / diffusivity M.kB T₂ M.a M.eta =
      T₁ / T₂ := by
  have hc : temperatureSlope M.kB M.a M.eta ≠ 0 :=
    ne_of_gt (temperatureSlope_pos M.kB M.kB_pos M.ha M.heta)
  have hT₂' : T₂ ≠ 0 := ne_of_gt hT₂
  rw [diffusivity_eq_temperatureSlope_mul M T₁,
    diffusivity_eq_temperatureSlope_mul M T₂]
  field_simp [hc, hT₂']

/-- Product form of inverse proportionality to `η a`:
`D · (η a) = k_B T / (6 π)` independent of `a` and `η`. -/
theorem diffusivity_mul_eta_a (M : System) {a' eta' : ℝ}
    (ha' : 0 < a') (heta' : 0 < eta') :
    diffusivity M.kB M.T a' eta' * (eta' * a') =
      inverseEtaAConstant M.kB M.T := by
  unfold diffusivity mobility inverseEtaAConstant stokesCoefficient
  have hc : (6 * Real.pi * eta' * a') ≠ 0 :=
    stokesCoefficient_ne_zero ha' heta'
  have h6pi : (6 * Real.pi) ≠ 0 := by
    have h : (0 : ℝ) < 6 * Real.pi := mul_pos (by norm_num) Real.pi_pos
    exact ne_of_gt h
  field_simp [hc, h6pi]

/-- Ratio form of inverse proportionality to `η a`:
`D(η₁,a₁)/D(η₂,a₂) = (η₂ a₂)/(η₁ a₁)`. -/
theorem diffusivity_ratio_inverse_eta_a (M : System) {a₁ eta₁ a₂ eta₂ : ℝ}
    (ha₁ : 0 < a₁) (heta₁ : 0 < eta₁) (ha₂ : 0 < a₂) (heta₂ : 0 < eta₂) :
    diffusivity M.kB M.T a₁ eta₁ / diffusivity M.kB M.T a₂ eta₂ =
      (eta₂ * a₂) / (eta₁ * a₁) := by
  rw [diffusivity_eq_einsteinDiffusivity, diffusivity_eq_einsteinDiffusivity]
  unfold einsteinDiffusivity
  have hc₁ : (6 * Real.pi * eta₁ * a₁) ≠ 0 :=
    stokesCoefficient_ne_zero ha₁ heta₁
  have hc₂ : (6 * Real.pi * eta₂ * a₂) ≠ 0 :=
    stokesCoefficient_ne_zero ha₂ heta₂
  have hk : M.kB ≠ 0 := M.kB_ne_zero
  have hT : M.T ≠ 0 := ne_of_gt M.hT
  have ha₁' : a₁ ≠ 0 := ne_of_gt ha₁
  have heta₁' : eta₁ ≠ 0 := ne_of_gt heta₁
  have ha₂' : a₂ ≠ 0 := ne_of_gt ha₂
  have heta₂' : eta₂ ≠ 0 := ne_of_gt heta₂
  field_simp [hc₁, hc₂, hk, hT, ha₁', heta₁', ha₂', heta₂']

/-- Strict monotonicity of `D` in temperature at fixed `a, η`. -/
theorem diffusivity_lt_of_temperature_lt (M : System) {T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) (h : T₁ < T₂) :
    diffusivity M.kB T₁ M.a M.eta < diffusivity M.kB T₂ M.a M.eta := by
  have _hT₂ : 0 < T₂ := lt_trans hT₁ h
  rw [diffusivity_eq_temperatureSlope_mul M T₁,
    diffusivity_eq_temperatureSlope_mul M T₂]
  have hc : 0 < temperatureSlope M.kB M.a M.eta :=
    temperatureSlope_pos M.kB M.kB_pos M.ha M.heta
  exact mul_lt_mul_of_pos_left h hc

/-- Antitonicity of `D` in the product `η a` at fixed `T`. -/
theorem diffusivity_antitone_eta_a (M : System) {a₁ eta₁ a₂ eta₂ : ℝ}
    (ha₁ : 0 < a₁) (heta₁ : 0 < eta₁) (ha₂ : 0 < a₂) (heta₂ : 0 < eta₂)
    (h : eta₁ * a₁ < eta₂ * a₂) :
    diffusivity M.kB M.T a₂ eta₂ < diffusivity M.kB M.T a₁ eta₁ := by
  have hD₂pos := diffusivity_pos_of_pos M.kB_pos M.hT ha₂ heta₂
  have h1 := diffusivity_mul_eta_a M ha₁ heta₁
  have h2 := diffusivity_mul_eta_a M ha₂ heta₂
  have hx₁ : 0 < eta₁ * a₁ := mul_pos heta₁ ha₁
  have hmul : diffusivity M.kB M.T a₂ eta₂ * (eta₁ * a₁) <
      diffusivity M.kB M.T a₁ eta₁ * (eta₁ * a₁) := by
    calc
      diffusivity M.kB M.T a₂ eta₂ * (eta₁ * a₁)
          < diffusivity M.kB M.T a₂ eta₂ * (eta₂ * a₂) :=
            mul_lt_mul_of_pos_left h hD₂pos
      _ = inverseEtaAConstant M.kB M.T := h2
      _ = diffusivity M.kB M.T a₁ eta₁ * (eta₁ * a₁) := h1.symm
  exact lt_of_mul_lt_mul_right hmul hx₁.le

end

end ChemLean.STOKESE