import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Main results for the Flory–Rehner isotropic gel-swelling equilibrium (TH-000274)

The central theorem `FRSWELL.equilibrium_implies_frEquation` states that every
interior solvent-equilibrium state of the dry-reference affine Gaussian model
satisfies the scalar Flory–Rehner equation

`ln(1-φ) + φ + χ φ^2 + ν_e V̄₁ (φ^(1/3) - φ/2) = 0`.

The derivation first computes the derivative of the model free energy with
respect to the solvent molecule number `N1`; the chemical-potential condition
then forces the scalar residual to vanish because `k_B T > 0`.
-/

namespace FRSWELL

open Real

noncomputable section

/-- The coefficient `C = NA * V0 / V1bar` is positive. -/
lemma chainCoefficient_pos (M : Model) : 0 < chainCoefficient M := by
  unfold chainCoefficient
  exact div_pos (mul_pos M.constants.NA_pos M.V0_pos) M.V1bar_pos

/-- The thermal energy `k_B T` is positive. -/
lemma thermalEnergy_pos (M : Model) : 0 < thermalEnergy M := by
  unfold thermalEnergy
  exact mul_pos M.constants.kB_pos M.T_pos

/-- Additive-volume identity: `V = V0 + (N1 / NA) * V1bar`. -/
lemma swollenVolume_eq_additive (M : Model) {φ : ℝ} (hφ : φ ≠ 0) :
    swollenVolume M φ =
      M.V0 + (solventMoleculeNumber M φ / M.constants.NA) * M.V1bar := by
  unfold swollenVolume solventMoleculeNumber chainCoefficient
  field_simp [hφ, M.constants.NA_pos.ne', M.V1bar_pos.ne']
  ring

/-- The isotropic elastic free energy equals the general Gaussian-network
expression at `α_x = α_y = α_z = φ^(-1/3)`. -/
lemma isotropicElasticFreeEnergy_eq_general (M : Model) {φ : ℝ} (hφ : 0 < φ) :
    isotropicElasticFreeEnergy M φ =
      elasticFreeEnergy M.constants.NA M.nu_e M.V0 (thermalEnergy M)
        (isotropicStretch φ) (isotropicStretch φ) (isotropicStretch φ) := by
  have hα2 : (isotropicStretch φ) ^ 2 = φ ^ (-(2 : ℝ) / 3) := by
    unfold isotropicStretch
    rw [← Real.rpow_natCast (φ ^ (-(1 : ℝ) / 3)) 2]
    rw [← Real.rpow_mul (le_of_lt hφ)]
    norm_num
  have hα3 : isotropicStretch φ * isotropicStretch φ * isotropicStretch φ = φ⁻¹ := by
    unfold isotropicStretch
    have hcube : φ ^ (-(1 : ℝ) / 3) * φ ^ (-(1 : ℝ) / 3) * φ ^ (-(1 : ℝ) / 3)
        = (φ ^ (-(1 : ℝ) / 3)) ^ 3 := by ring
    rw [hcube, ← Real.rpow_natCast (φ ^ (-(1 : ℝ) / 3)) 3]
    rw [← Real.rpow_mul (le_of_lt hφ)]
    norm_num
    rw [Real.rpow_neg_one]
  have hlog : Real.log (isotropicStretch φ * isotropicStretch φ * isotropicStretch φ) =
      -Real.log φ := by
    rw [hα3, Real.log_inv]
  unfold isotropicElasticFreeEnergy elasticFreeEnergy
  rw [hα2, hlog]
  ring

/-- Algebra used for the derivative of the mixing free energy. -/
lemma mixingDerivativeAlgebra (c k χ φ : ℝ) (hφ0 : 0 < φ) (hφ1 : φ < 1) :
    (-(c * (φ ^ 2)⁻¹)) * k * (Real.log (1 - φ) + χ * φ) +
        (c * (φ⁻¹ - 1)) * k * (χ - (1 - φ)⁻¹) =
      -(c * k * (φ ^ 2)⁻¹ *
        (Real.log (1 - φ) + φ + χ * φ ^ 2)) := by
  have h1 : (1 - φ) ≠ 0 := by linarith
  have h2 : φ ≠ 0 := ne_of_gt hφ0
  field_simp [h1, h2]
  ring

/-- Algebra used for the derivative of the isotropic elastic free energy. -/
lemma elasticDerivativeAlgebra (c v ν k φ : ℝ) (hφ0 : 0 < φ) :
    (c * v * ν * k / 2) * (-2 * φ ^ (-(5 : ℝ) / 3) + φ⁻¹) =
      -(c * k * (φ ^ 2)⁻¹ * (ν * v * (φ ^ ((1 : ℝ) / 3) - φ / 2))) := by
  have hφne : φ ≠ 0 := ne_of_gt hφ0
  have h53 : φ ^ (-(5 : ℝ) / 3) = (φ ^ 2)⁻¹ * φ ^ ((1 : ℝ) / 3) := by
    have hneg2 : φ ^ (-(2 : ℝ)) = (φ ^ 2)⁻¹ := by
      rw [show (-(2 : ℝ)) = -(2 : ℝ) by rfl, Real.rpow_neg (le_of_lt hφ0)]
      norm_num [Real.rpow_natCast]
    rw [show (-(5 : ℝ) / 3) = (-(2 : ℝ)) + (1 / 3) by norm_num,
      Real.rpow_add hφ0, hneg2]
  rw [h53]
  field_simp [hφne]
  ring

/-- The relation `C * V1bar = NA * V0` between the chain coefficient and the
dry-reference data. -/
lemma chainCoefficient_mul_molarVolume (M : Model) :
    chainCoefficient M * M.V1bar = M.constants.NA * M.V0 := by
  unfold chainCoefficient
  field_simp [M.V1bar_pos.ne']


/-- The additive-volume volume fraction `φ = C / (C + N1)` has derivative
`-C / (C + N1)^2` with respect to `N1`. -/
lemma hasDerivAt_phiOfMolecules (M : Model) (n : ℝ)
    (hden : chainCoefficient M + n ≠ 0) :
    HasDerivAt (phiOfMolecules M)
      (-(chainCoefficient M) / (chainCoefficient M + n) ^ 2) n := by
  have hlin : HasDerivAt (fun x : ℝ => chainCoefficient M + x) 1 n := by
    have h := (hasDerivAt_const n (chainCoefficient M)).add (hasDerivAt_id' n)
    convert h using 1
    ring
  have hinv : HasDerivAt (fun x : ℝ => (chainCoefficient M + x)⁻¹)
      (-(((chainCoefficient M + n) ^ 2)⁻¹) * 1) n := by
    have h := (hasDerivAt_inv hden).comp n hlin
    convert h using 1
    ext x; rfl
  have h := hinv.const_mul (chainCoefficient M)
  convert h using 1
  · ext x; rfl
  · field_simp [hden]

/-- The total model free energy differentiates with respect to `φ` as
`-(C * k_B T * φ⁻²) * frResidual`. -/
lemma hasDerivAt_totalFreeEnergy (M : Model) {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) :
    HasDerivAt (totalFreeEnergy M)
      (-(chainCoefficient M * thermalEnergy M * (φ ^ 2)⁻¹ * frResidual M φ)) φ := by
  have hφne : φ ≠ 0 := ne_of_gt hφ0
  have h1φ : (1 - φ) ≠ 0 := by linarith
  have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) φ := by
    have h := (hasDerivAt_const φ (1 : ℝ)).sub (hasDerivAt_id' φ)
    convert h using 1
    ring
  have hlog1 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - φ)⁻¹) φ := by
    have h := (Real.hasDerivAt_log h1φ).comp φ hlin
    convert h using 1
    · ext x; rfl
    · ring
  have hχ : HasDerivAt (fun x : ℝ => M.chi * x) M.chi φ := by
    simpa using (hasDerivAt_id' φ).const_mul M.chi
  have hmixlog : HasDerivAt (fun x : ℝ => Real.log (1 - x) + M.chi * x)
      (-(1 - φ)⁻¹ + M.chi) φ := hlog1.add hχ
  have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(φ ^ 2)⁻¹) φ := hasDerivAt_inv hφne
  have hsolv0 : HasDerivAt (fun x : ℝ => chainCoefficient M * (x⁻¹ - 1))
      (-(chainCoefficient M * (φ ^ 2)⁻¹)) φ := by
    have h : HasDerivAt (fun x : ℝ => x⁻¹ - 1) (-(φ ^ 2)⁻¹) φ := by
      simpa using hinv.sub_const (1 : ℝ)
    have hc := h.const_mul (chainCoefficient M)
    convert hc using 1
    ring
  have hsolv : HasDerivAt (fun x : ℝ => thermalEnergy M * (chainCoefficient M * (x⁻¹ - 1)))
      (thermalEnergy M * (-(chainCoefficient M * (φ ^ 2)⁻¹))) φ :=
    hsolv0.const_mul (thermalEnergy M)
  have hmix := hsolv.mul hmixlog
  -- Elastic contribution in its simplified isotropic form.
  have hrpow : HasDerivAt (fun x : ℝ => x ^ (-(2 : ℝ) / 3))
      ((-(2 : ℝ) / 3) * φ ^ (-(2 : ℝ) / 3 - 1)) φ := by
    simpa using Real.hasDerivAt_rpow_const (x := φ) (p := (-(2 : ℝ) / 3)) (Or.inl hφne)
  have h3 : HasDerivAt (fun x : ℝ => 3 * x ^ (-(2 : ℝ) / 3))
      (3 * ((-(2 : ℝ) / 3) * φ ^ (-(2 : ℝ) / 3 - 1))) φ := hrpow.const_mul 3
  have hlogx : HasDerivAt (fun x : ℝ => Real.log x) φ⁻¹ φ := by
    simpa using Real.hasDerivAt_log hφne
  have hsum : HasDerivAt (fun x : ℝ => 3 * x ^ (-(2 : ℝ) / 3) + (Real.log x - 3))
      (3 * ((-(2 : ℝ) / 3) * φ ^ (-(2 : ℝ) / 3 - 1)) + φ⁻¹) φ :=
    h3.add (hlogx.sub_const 3)
  have hconv : HasDerivAt (fun x : ℝ => 3 * x ^ (-(2 : ℝ) / 3) - 3 + Real.log x)
      (3 * ((-(2 : ℝ) / 3) * φ ^ (-(2 : ℝ) / 3 - 1)) + φ⁻¹) φ := by
    convert hsum using 1
    ext x; ring
  have helas := hconv.const_mul
    (M.constants.NA * M.nu_e * M.V0 * thermalEnergy M / 2)
  have htot := hmix.add helas
  have hCV : M.constants.NA * M.V0 = chainCoefficient M * M.V1bar :=
    (chainCoefficient_mul_molarVolume M).symm
  have hpref : M.constants.NA * M.nu_e * M.V0 * thermalEnergy M / 2 =
      chainCoefficient M * M.V1bar * M.nu_e * thermalEnergy M / 2 := by
    calc
      M.constants.NA * M.nu_e * M.V0 * thermalEnergy M / 2
          = (M.constants.NA * M.V0) * M.nu_e * thermalEnergy M / 2 := by ring
      _ = (chainCoefficient M * M.V1bar) * M.nu_e * thermalEnergy M / 2 := by rw [hCV]
      _ = chainCoefficient M * M.V1bar * M.nu_e * thermalEnergy M / 2 := by ring
  convert htot using 1
  · ext x; rfl
  · symm
    rw [hpref]
    have hmixEq := mixingDerivativeAlgebra (chainCoefficient M) (thermalEnergy M) M.chi φ hφ0 hφ1
    have helasEq := elasticDerivativeAlgebra (chainCoefficient M) M.V1bar M.nu_e (thermalEnergy M) φ hφ0
    have hconvExpr : 3 * ((-(2 : ℝ) / 3) * φ ^ (-(2 : ℝ) / 3 - 1)) + φ⁻¹ =
        -2 * φ ^ (-(5 : ℝ) / 3) + φ⁻¹ := by
      rw [show (-(2 : ℝ) / 3 - 1) = -(5 : ℝ) / 3 by norm_num]
      ring
    rw [hconvExpr]
    calc
      thermalEnergy M * (-(chainCoefficient M * (φ ^ 2)⁻¹)) * (Real.log (1 - φ) + M.chi * φ) +
          thermalEnergy M * (chainCoefficient M * (φ⁻¹ - 1)) * (-(1 - φ)⁻¹ + M.chi) +
          (chainCoefficient M * M.V1bar * M.nu_e * thermalEnergy M / 2) *
            (-2 * φ ^ (-(5 : ℝ) / 3) + φ⁻¹)
          = ((-(chainCoefficient M * (φ ^ 2)⁻¹)) * thermalEnergy M *
                (Real.log (1 - φ) + M.chi * φ) +
              (chainCoefficient M * (φ⁻¹ - 1)) * thermalEnergy M *
                (M.chi - (1 - φ)⁻¹)) +
            (chainCoefficient M * M.V1bar * M.nu_e * thermalEnergy M / 2) *
              (-2 * φ ^ (-(5 : ℝ) / 3) + φ⁻¹) := by ring
      _ = (-(chainCoefficient M * thermalEnergy M * (φ ^ 2)⁻¹ *
              (Real.log (1 - φ) + φ + M.chi * φ ^ 2))) +
            (-(chainCoefficient M * thermalEnergy M * (φ ^ 2)⁻¹ *
              (M.nu_e * M.V1bar * (φ ^ ((1 : ℝ) / 3) - φ / 2)))) := by
            rw [hmixEq, helasEq]
      _ = -(chainCoefficient M * thermalEnergy M * (φ ^ 2)⁻¹ *
            (Real.log (1 - φ) + φ + M.chi * φ ^ 2 +
              M.nu_e * M.V1bar * (φ ^ ((1 : ℝ) / 3) - φ / 2))) := by ring


/-- A positive volume fraction `φ ∈ (0,1)` corresponds to a positive solvent
molecule number. -/
lemma solventMoleculeNumber_pos (M : Model) {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) :
    0 < solventMoleculeNumber M φ := by
  have hC := chainCoefficient_pos M
  have hinv : 1 < φ⁻¹ := (one_lt_inv₀ hφ0).mpr hφ1
  unfold solventMoleculeNumber
  exact mul_pos hC (sub_pos.mpr hinv)

/-- The additive-volume relations are inverse: the volume fraction implied by
the solvent molecule number of an interior state is the original `φ`. -/
lemma phiOfMolecules_solventMoleculeNumber (M : Model) {φ : ℝ} (hφ : 0 < φ) :
    phiOfMolecules M (solventMoleculeNumber M φ) = φ := by
  have hC : chainCoefficient M ≠ 0 := (chainCoefficient_pos M).ne'
  have hφne : φ ≠ 0 := ne_of_gt hφ
  unfold phiOfMolecules solventMoleculeNumber
  field_simp [hC, hφne]
  ring

/-- The total model free energy, as a function of the solvent molecule number
`N1`, has derivative `k_B T * frResidual` by the chain rule. -/
lemma hasDerivAt_totalFreeEnergy_of_molecules (M : Model) {n : ℝ} (hn : 0 < n) :
    HasDerivAt (fun x : ℝ => totalFreeEnergy M (phiOfMolecules M x))
      (thermalEnergy M * frResidual M (phiOfMolecules M n)) n := by
  have hCpos : 0 < chainCoefficient M := chainCoefficient_pos M
  have hCne : chainCoefficient M ≠ 0 := ne_of_gt hCpos
  have hdenpos : 0 < chainCoefficient M + n := add_pos hCpos hn
  have hdenne : chainCoefficient M + n ≠ 0 := ne_of_gt hdenpos
  have hφpos : 0 < phiOfMolecules M n := by
    unfold phiOfMolecules
    exact mul_pos hCpos (inv_pos.mpr hdenpos)
  have hφ1 : phiOfMolecules M n < 1 := by
    unfold phiOfMolecules
    calc
      chainCoefficient M * (chainCoefficient M + n)⁻¹ <
          (chainCoefficient M + n) * (chainCoefficient M + n)⁻¹ :=
        mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hdenpos)
      _ = 1 := mul_inv_cancel₀ hdenne
  have hF := hasDerivAt_totalFreeEnergy M hφpos hφ1
  have hphi0 := hasDerivAt_phiOfMolecules M n hdenne
  have hphi : HasDerivAt (phiOfMolecules M)
      (-((phiOfMolecules M n) ^ 2) / chainCoefficient M) n := by
    convert hphi0 using 1
    symm
    unfold phiOfMolecules
    field_simp [hdenne, hCne]
  have hcomp := hF.comp n hphi
  convert hcomp using 1
  · ext x; rfl
  · field_simp [hCne, hφpos.ne']

/-- Necessary Flory–Rehner condition for an interior equilibrium at a positive
solvent molecule number `n`. -/
lemma equilibrium_implies_frEquation_at_molecules (M : Model) {n : ℝ} (hn : 0 < n)
    (heq : IsSolventEquilibrium M n) :
    frResidual M (phiOfMolecules M n) = 0 := by
  have hderiv := hasDerivAt_totalFreeEnergy_of_molecules M hn
  have huniq := hderiv.unique heq
  have hk : thermalEnergy M ≠ 0 := (thermalEnergy_pos M).ne'
  exact (mul_eq_zero.mp huniq).resolve_left hk

/-- **Main theorem (Flory–Rehner solvent equilibrium).** Every interior
equilibrium state (`0 < φ < 1`) of the neutral dry-reference affine Gaussian
network satisfies

`ln(1-φ) + φ + χ φ^2 + ν_e V̄₁ (φ^(1/3) - φ/2) = 0`.

No uniqueness or global stability of the root is asserted. -/
theorem equilibrium_implies_frEquation (M : Model) {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1)
    (heq : IsSolventEquilibrium M (solventMoleculeNumber M φ)) :
    Real.log (1 - φ) + φ + M.chi * φ ^ 2 +
      M.nu_e * M.V1bar * (φ ^ ((1 : ℝ) / 3) - φ / 2) = 0 := by
  have hn : 0 < solventMoleculeNumber M φ := solventMoleculeNumber_pos M hφ0 hφ1
  have h := equilibrium_implies_frEquation_at_molecules M (n := solventMoleculeNumber M φ) hn heq
  rw [phiOfMolecules_solventMoleculeNumber M hφ0] at h
  simpa [frResidual] using h

end

end FRSWELL
