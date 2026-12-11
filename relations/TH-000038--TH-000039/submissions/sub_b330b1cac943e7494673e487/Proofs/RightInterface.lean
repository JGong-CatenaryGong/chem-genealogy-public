/-
ChemLean relation task job_dc09d314b69f060262e11c01 — RIGHT interface copy.

Source: theory_no TH-000039 (Stokes Shift), version 3,
submission_id sub_ac7fe162f522d9c79053609c,
repo_path theories/TH-000039/v3/submissions/sub_ac7fe162f522d9c79053609c,
repo_commit 9f885fb4fde0a3728a81482a8ecbe7cd882c7001.

Declarations are copied from the accepted formalization's Definitions.lean,
Statements.lean and Proofs.lean; names and signatures are unchanged.  Only the
intra-package `import` lines were hoisted to the top.  Namespace: `StokesShift`.

The model fixes equal-curvature harmonic surfaces on one dimensionless displaced
coordinate, displacement 1:
`S0(q) = lam*q^2`, `S1(q) = lam*(q-1)^2 + e00`, with `lam > 0`.
Absorption is the vertical gap at q=0, emission the vertical gap at q=1, and the
Stokes shift is their difference `2*lam`, independent of `e00`.
-/
import ChemLean.Kernel.Units
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace StokesShift

/-! ### Definitions (verbatim names and signatures) -/

def stokesConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "ΔE_Stokes = E_abs − E_em = 2λ"
  unit := "one coherent energy unit shared by λ, e₀₀ and all energy gaps"
  reference := "S₀(0) = 0 at q = 0; S₁(1) = e₀₀ at q = 1; q dimensionless, displacement 1"

def groundSurface (lam q : ℝ) : ℝ :=
  lam * q ^ 2

def excitedSurface (lam e00 q : ℝ) : ℝ :=
  lam * (q - 1) ^ 2 + e00

def verticalGap (S0 S1 : ℝ → ℝ) (q : ℝ) : ℝ :=
  S1 q - S0 q

def genericShift (S0 S1 : ℝ → ℝ) (qAbs qEm : ℝ) : ℝ :=
  verticalGap S0 S1 qAbs - verticalGap S0 S1 qEm

def absorptionEnergy (lam e00 : ℝ) : ℝ :=
  verticalGap (groundSurface lam) (excitedSurface lam e00) 0

def emissionEnergy (lam e00 : ℝ) : ℝ :=
  verticalGap (groundSurface lam) (excitedSurface lam e00) 1

def zeroZeroEnergy (lam e00 : ℝ) : ℝ :=
  excitedSurface lam e00 1 - groundSurface lam 0

def stokesShift (lam e00 : ℝ) : ℝ :=
  genericShift (groundSurface lam) (excitedSurface lam e00) 0 1

def excitedRelaxation (lam e00 : ℝ) : ℝ :=
  absorptionEnergy lam e00 - zeroZeroEnergy lam e00

def groundRelaxation (lam e00 : ℝ) : ℝ :=
  zeroZeroEnergy lam e00 - emissionEnergy lam e00

def reorganizationEnergy (lam e00 : ℝ) : ℝ :=
  excitedRelaxation lam e00

/-! ### Proposition-level card statements -/

abbrev ShiftEqualsTwoLambdaStatement : Prop :=
  ∀ (lam e00 : ℝ), stokesShift lam e00 = 2 * lam

abbrev ShiftIndependentOfZeroZeroStatement : Prop :=
  ∀ (lam e00₁ e00₂ : ℝ), stokesShift lam e00₁ = stokesShift lam e00₂

abbrev TwiceReorganizationStatement : Prop :=
  ∀ (lam e00 : ℝ), stokesShift lam e00 = 2 * reorganizationEnergy lam e00

abbrev ShiftPositivityStatement : Prop :=
  ∀ (lam e00 : ℝ), 0 < lam → 0 < stokesShift lam e00

abbrev StokesShiftStatement : Prop :=
  ∀ (lam e00 : ℝ), 0 < lam →
    stokesShift lam e00 = 2 * lam ∧
    (∀ e00' : ℝ, stokesShift lam e00' = stokesShift lam e00) ∧
    stokesShift lam e00 = 2 * reorganizationEnergy lam e00 ∧
    0 < stokesShift lam e00

abbrev OffsetInvarianceStatement : Prop :=
  ∀ (S0 S1 : ℝ → ℝ) (c qAbs qEm : ℝ),
    genericShift S0 (fun q => S1 q + c) qAbs qEm = genericShift S0 S1 qAbs qEm

/-! ### Proofs (verbatim names and signatures) -/

theorem genericShift_offset_invariant (S0 S1 : ℝ → ℝ) (c qAbs qEm : ℝ) :
    genericShift S0 (fun q => S1 q + c) qAbs qEm = genericShift S0 S1 qAbs qEm := by
  simp only [genericShift, verticalGap]
  ring

theorem excitedSurface_offset (lam e00₁ e00₂ : ℝ) :
    excitedSurface lam e00₂ = fun q => excitedSurface lam e00₁ q + (e00₂ - e00₁) := by
  funext q
  simp only [excitedSurface]
  ring

theorem absorptionEnergy_eq (lam e00 : ℝ) :
    absorptionEnergy lam e00 = lam + e00 := by
  simp only [absorptionEnergy, verticalGap, excitedSurface, groundSurface]
  ring

theorem emissionEnergy_eq (lam e00 : ℝ) :
    emissionEnergy lam e00 = e00 - lam := by
  simp only [emissionEnergy, verticalGap, excitedSurface, groundSurface]
  ring

theorem zeroZeroEnergy_eq_e00 (lam e00 : ℝ) :
    zeroZeroEnergy lam e00 = e00 := by
  simp only [zeroZeroEnergy, excitedSurface, groundSurface]
  ring

theorem stokesShift_eq_abs_sub_em (lam e00 : ℝ) :
    stokesShift lam e00 = absorptionEnergy lam e00 - emissionEnergy lam e00 := by
  rfl

theorem excitedRelaxation_eq_lam (lam e00 : ℝ) :
    excitedRelaxation lam e00 = lam := by
  unfold excitedRelaxation
  rw [absorptionEnergy_eq, zeroZeroEnergy_eq_e00]
  ring

theorem groundRelaxation_eq_lam (lam e00 : ℝ) :
    groundRelaxation lam e00 = lam := by
  unfold groundRelaxation
  rw [emissionEnergy_eq, zeroZeroEnergy_eq_e00]
  ring

theorem relaxations_eq (lam e00 : ℝ) :
    excitedRelaxation lam e00 = groundRelaxation lam e00 := by
  rw [excitedRelaxation_eq_lam, groundRelaxation_eq_lam]

theorem stokesShift_eq_relaxation_sum (lam e00 : ℝ) :
    stokesShift lam e00 = excitedRelaxation lam e00 + groundRelaxation lam e00 := by
  rw [stokesShift_eq_abs_sub_em]
  unfold excitedRelaxation groundRelaxation
  ring

theorem stokes_shift_independent_of_e00 (lam e00₁ e00₂ : ℝ) :
    stokesShift lam e00₁ = stokesShift lam e00₂ := by
  have h := genericShift_offset_invariant (groundSurface lam) (excitedSurface lam e00₁)
    (e00₂ - e00₁) 0 1
  have hfun := excitedSurface_offset lam e00₁ e00₂
  unfold stokesShift
  rw [hfun]
  exact h.symm

theorem stokes_shift_eq_two_lambda (lam e00 : ℝ) :
    stokesShift lam e00 = 2 * lam := by
  rw [stokesShift_eq_abs_sub_em, absorptionEnergy_eq, emissionEnergy_eq]
  ring

theorem stokes_shift_eq_twice_reorganization_energy (lam e00 : ℝ) :
    stokesShift lam e00 = 2 * reorganizationEnergy lam e00 := by
  simpa [reorganizationEnergy, excitedRelaxation_eq_lam] using
    (stokes_shift_eq_two_lambda lam e00)

theorem stokes_shift_pos (lam e00 : ℝ) (hlam : 0 < lam) :
    0 < stokesShift lam e00 := by
  rw [stokes_shift_eq_two_lambda]
  linarith

theorem stokes_shift_theorem : StokesShiftStatement := by
  intro lam e00 hlam
  constructor
  · exact stokes_shift_eq_two_lambda lam e00
  constructor
  · intro e00'
    exact stokes_shift_independent_of_e00 lam e00' e00
  constructor
  · exact stokes_shift_eq_twice_reorganization_energy lam e00
  · exact stokes_shift_pos lam e00 hlam

theorem offsetInvarianceStatement : OffsetInvarianceStatement := by
  intro S0 S1 c qAbs qEm
  exact genericShift_offset_invariant S0 S1 c qAbs qEm

theorem shiftEqualsTwoLambdaStatement : ShiftEqualsTwoLambdaStatement := by
  intro lam e00
  exact stokes_shift_eq_two_lambda lam e00

theorem shiftIndependentOfZeroZeroStatement : ShiftIndependentOfZeroZeroStatement := by
  intro lam e00₁ e00₂
  exact stokes_shift_independent_of_e00 lam e00₁ e00₂

theorem twiceReorganizationStatement : TwiceReorganizationStatement := by
  intro lam e00
  exact stokes_shift_eq_twice_reorganization_energy lam e00

theorem shiftPositivityStatement : ShiftPositivityStatement := by
  intro lam e00 hlam
  exact stokes_shift_pos lam e00 hlam

/-! ### Nontriviality witnesses -/

theorem witness_numeric :
    stokesShift 1 0 = 2 ∧ absorptionEnergy 1 0 = 1 ∧
      emissionEnergy 1 0 = -1 ∧ zeroZeroEnergy 1 0 = 0 := by
  constructor
  · rw [stokes_shift_eq_two_lambda]; norm_num
  constructor
  · rw [absorptionEnergy_eq]; norm_num
  constructor
  · rw [emissionEnergy_eq]; norm_num
  · simpa using (zeroZeroEnergy_eq_e00 1 0)

theorem witness_shift_pos : 0 < stokesShift 1 0 := by
  rw [stokes_shift_eq_two_lambda]
  norm_num

theorem emission_varies_but_shift_constant :
    ∃ e00₁ e00₂ : ℝ, e00₁ ≠ e00₂ ∧
      emissionEnergy 1 e00₁ ≠ emissionEnergy 1 e00₂ ∧
      stokesShift 1 e00₁ = stokesShift 1 e00₂ := by
  refine ⟨0, 1, ?_, ?_, ?_⟩
  · norm_num
  · norm_num [emissionEnergy_eq]
  · exact stokes_shift_independent_of_e00 1 0 1

end StokesShift
