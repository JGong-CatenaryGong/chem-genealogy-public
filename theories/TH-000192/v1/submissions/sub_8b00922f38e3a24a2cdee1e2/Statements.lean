/-
# Statements layer

Propositional vocabulary for the Stokes–Einstein theory `TH-000192` (`STOKESE`)
together with the main theorems that assemble the algebraic core
(`Proofs/Algebra.lean`) and the dimensional checks (`Proofs/Dimensions.lean`).

The theory card states that for an isolated rigid sphere of hydrodynamic radius
`a > 0` in a Newtonian fluid of dynamic viscosity `η > 0` at absolute
temperature `T > 0`:

* Stokes drag: `F_d = 6 π η a v` at speed `v`, hence mobility
  `μ_mob = v/F_d = (6 π η a)⁻¹`;
* Einstein relation: `D = k_B T μ_mob = k_B T/(6 π η a)`;
* long-time free 3D diffusion: `⟨|X_t − X_0|²⟩ = 6 D t = k_B T t/(π η a)`;
* `D` is directly proportional to `T` and inversely proportional to `η a`.

The main theorems below formalize these statements as explicit conjunctions over
an arbitrary `System` (an arbitrary admissible parameter record) together with
the corresponding ratio/product characterizations.
-/
import Definitions
import Proofs.Algebra
import Proofs.Dimensions

namespace ChemLean.STOKESE

open ChemLean.Kernel

noncomputable section

/-! ### Statement vocabulary -/

/-- `μ` is the translational mobility of a sphere of radius `a` in a solvent of
dynamic viscosity `eta`: `μ = (6 π η a)⁻¹`. -/
def IsTranslationalMobility (a eta μ : ℝ) : Prop :=
  μ = mobility a eta

/-- `D` is the Einstein diffusivity of the model: `D = k_B T μ_mob`. -/
def IsEinsteinDiffusivity (kB T a eta D : ℝ) : Prop :=
  D = diffusivity kB T a eta

/-- `msd` is the long-time three-dimensional mean-squared displacement at time
`t`: `msd = 6 D t` with `D = k_B T μ_mob`. -/
def IsLongTimeMsd (kB T a eta t msd : ℝ) : Prop :=
  msd = meanSquaredDisplacement (diffusivity kB T a eta) t

/-- The diffusivity is directly proportional to `T` with constant
`c = k_B / (6 π η a)`: `D(T') = c T'` for every `T' > 0`. -/
def DirectlyProportionalInTemperature (kB a eta : ℝ) : Prop :=
  ∀ T' : ℝ, 0 < T' → diffusivity kB T' a eta = temperatureSlope kB a eta * T'

/-- The diffusivity is inversely proportional to `η a` with constant
`c = k_B T / (6 π)`: `D · (η a) = c` for all `a > 0`, `η > 0`. -/
def InverselyProportionalInEtaA (kB T : ℝ) : Prop :=
  ∀ a' : ℝ, 0 < a' → ∀ eta' : ℝ, 0 < eta' →
    diffusivity kB T a' eta' * (eta' * a') = inverseEtaAConstant kB T

/-! ### Main theorems -/

/-- **Stokes mobility.**  For a no-slip sphere of radius `a > 0` moving at
speed `v > 0` through a Newtonian fluid of dynamic viscosity `η > 0`, the ratio
of speed to drag magnitude is the translational mobility
`v / F_d = (6 π η a)⁻¹`; equivalently, `μ = μ_mob` iff `μ · 6 π η a = 1`. -/
theorem stokes_mobility_relation (M : System) {v μ : ℝ} (hv : 0 < v) :
    v / dragForce M.a M.eta v = mobility M.a M.eta ∧
      (μ = mobility M.a M.eta ↔ μ * stokesCoefficient M.a M.eta = 1) := by
  exact ⟨mobility_eq_speed_div_drag M.ha M.heta (ne_of_gt hv),
    mobility_iff_mul_eq_one M.a M.eta μ M.ha M.heta⟩

/-- **Stokes–Einstein diffusivity characterization.**  A real number `D` equals
the Einstein diffusivity `k_B T μ_mob` if and only if
`D · (6 π η a) = k_B T`; with `D` fixed this way, the free three-dimensional
long-time diffusive mean-squared displacement at time `t > 0` is
`⟨|X_t − X_0|²⟩ = 6 D t = k_B T t/(π η a)`. -/
theorem stokes_einstein_diffusivity_iff (M : System) (D : ℝ) {t : ℝ} (ht : 0 < t) :
    (D = diffusivity M.kB M.T M.a M.eta ↔
        D * stokesCoefficient M.a M.eta = M.kB * M.T) ∧
      (D = diffusivity M.kB M.T M.a M.eta →
        meanSquaredDisplacement D t = einsteinMsd M.kB M.T M.a M.eta t) := by
  exact ⟨diffusivity_iff_mul_eq M D, fun hD => msd_eq_of_diffusivity M hD ht⟩

/-- **Stokes–Einstein relation (equation chain and proportionality).**  For the
dilute no-slip spherical model `M` and any `t > 0`:

1. `D = k_B T μ_mob = k_B T/(6 π η a)`;
2. equivalently `D · (6 π η a) = k_B T`;
3. the free 3D diffusive mean-squared displacement is
   `⟨|X_t − X_0|²⟩ = 6 D t = k_B T t/(π η a)`;
4. `D` is directly proportional to `T` with constant `k_B/(6 π η a)`;
5. `D` is inversely proportional to `η a` with constant `k_B T/(6 π)`. -/
theorem stokes_einstein_relation (M : System) {t : ℝ} (ht : 0 < t) :
    diffusivity M.kB M.T M.a M.eta = einsteinDiffusivity M.kB M.T M.a M.eta ∧
      diffusivity M.kB M.T M.a M.eta * stokesCoefficient M.a M.eta = M.kB * M.T ∧
      meanSquaredDisplacement (diffusivity M.kB M.T M.a M.eta) t =
        einsteinMsd M.kB M.T M.a M.eta t ∧
      DirectlyProportionalInTemperature M.kB M.a M.eta ∧
      InverselyProportionalInEtaA M.kB M.T := by
  refine ⟨diffusivity_eq_einsteinDiffusivity M.kB M.T M.a M.eta,
    diffusivity_mul_stokesCoefficient M.kB M.ha M.heta,
    msd_eq_einsteinMsd M ht, ?_, ?_⟩
  · intro T' _
    exact diffusivity_eq_temperatureSlope_mul M T'
  · intro a' ha' eta' heta'
    exact diffusivity_mul_eta_a M ha' heta'

/-- **Proportionality and scaling laws.**  `D` is directly proportional to `T`
(`D = c_T T` and `D(T₁)/D(T₂) = T₁/T₂`) and inversely proportional to `η a`
(`D · η a = c` and `D(η₁,a₁)/D(η₂,a₂) = (η₂ a₂)/(η₁ a₁)`). -/
theorem stokes_einstein_scaling_laws (M : System) :
    DirectlyProportionalInTemperature M.kB M.a M.eta ∧
      InverselyProportionalInEtaA M.kB M.T ∧
      (∀ T₁ T₂ : ℝ, 0 < T₁ → 0 < T₂ →
        diffusivity M.kB T₁ M.a M.eta / diffusivity M.kB T₂ M.a M.eta =
          T₁ / T₂) ∧
      (∀ a₁ eta₁ a₂ eta₂ : ℝ, 0 < a₁ → 0 < eta₁ → 0 < a₂ → 0 < eta₂ →
        diffusivity M.kB M.T a₁ eta₁ / diffusivity M.kB M.T a₂ eta₂ =
          (eta₂ * a₂) / (eta₁ * a₁)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T' _
    exact diffusivity_eq_temperatureSlope_mul M T'
  · intro a' ha' eta' heta'
    exact diffusivity_mul_eta_a M ha' heta'
  · intro T₁ T₂ h₁ h₂
    exact diffusivity_ratio_temperature M h₁ h₂
  · intro a₁ eta₁ a₂ eta₂ ha₁ heta₁ ha₂ heta₂
    exact diffusivity_ratio_inverse_eta_a M ha₁ heta₁ ha₂ heta₂

/-! ### Concrete witness computations (non-triviality) -/

/-- Reference constants with every kernel constant set to `1`. -/
def unitConstants : PhysicalConstants where
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

/-- Unit sphere in a unit-viscosity solvent at unit temperature with
`k_B = 1`. -/
def unitSystem : System where
  constants := unitConstants
  a := 1
  eta := 1
  T := 1
  ha := by norm_num
  heta := by norm_num
  hT := by norm_num

/-- Sample sphere with `a = 2`, `η = 3`, `T = 5`, and `k_B = 1`. -/
def sampleSystem : System where
  constants := unitConstants
  a := 2
  eta := 3
  T := 5
  ha := by norm_num
  heta := by norm_num
  hT := by norm_num

theorem unitSystem_exists :
    ∃ M : System, M.a = 1 ∧ M.eta = 1 ∧ M.T = 1 ∧ M.kB = 1 :=
  ⟨unitSystem, rfl, rfl, rfl, rfl⟩

theorem unitSystem_stokesCoefficient :
    stokesCoefficient unitSystem.a unitSystem.eta = 6 * Real.pi := by
  simp [stokesCoefficient, unitSystem]

theorem unitSystem_mobility :
    mobility unitSystem.a unitSystem.eta = (6 * Real.pi)⁻¹ := by
  simp [mobility, stokesCoefficient, unitSystem]

theorem unitSystem_diffusivity :
    diffusivity unitSystem.kB unitSystem.T unitSystem.a unitSystem.eta =
      1 / (6 * Real.pi) := by
  rw [diffusivity_eq_einsteinDiffusivity]
  unfold einsteinDiffusivity
  simp [unitSystem, unitConstants, System.kB]

theorem unitSystem_msd :
    meanSquaredDisplacement (diffusivity unitSystem.kB unitSystem.T
      unitSystem.a unitSystem.eta) 1 = 1 / Real.pi := by
  rw [msd_eq_einsteinMsd unitSystem (by norm_num : (0 : ℝ) < 1)]
  simp [einsteinMsd, unitSystem, unitConstants, System.kB]

theorem sampleSystem_diffusivity :
    diffusivity sampleSystem.kB sampleSystem.T sampleSystem.a sampleSystem.eta =
      5 / (36 * Real.pi) := by
  rw [diffusivity_eq_einsteinDiffusivity]
  unfold einsteinDiffusivity
  have hk : sampleSystem.kB = 1 := rfl
  have ha : sampleSystem.a = 2 := rfl
  have heta : sampleSystem.eta = 3 := rfl
  have hT : sampleSystem.T = 5 := rfl
  rw [hk, ha, heta, hT]
  have hp : 0 < Real.pi := Real.pi_pos
  have hden1 : (6 * Real.pi * 3 * 2) ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos (mul_pos (by norm_num) hp) (by norm_num)) (by norm_num))
  have hden2 : (36 * Real.pi) ≠ 0 :=
    ne_of_gt (mul_pos (by norm_num) hp)
  field_simp [hden1, hden2]
  ring

theorem sampleSystem_msd :
    meanSquaredDisplacement (diffusivity sampleSystem.kB sampleSystem.T
      sampleSystem.a sampleSystem.eta) 7 = 35 / (6 * Real.pi) := by
  rw [msd_eq_einsteinMsd sampleSystem (by norm_num : (0 : ℝ) < 7)]
  unfold einsteinMsd
  have hk : sampleSystem.kB = 1 := rfl
  have ha : sampleSystem.a = 2 := rfl
  have heta : sampleSystem.eta = 3 := rfl
  have hT : sampleSystem.T = 5 := rfl
  rw [hk, ha, heta, hT]
  have hp : 0 < Real.pi := Real.pi_pos
  have hden1 : (Real.pi * 3 * 2) ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos hp (by norm_num)) (by norm_num))
  have hden2 : (6 * Real.pi) ≠ 0 :=
    ne_of_gt (mul_pos (by norm_num) hp)
  field_simp [hden1, hden2]
  ring

end

end ChemLean.STOKESE