/-
  Stokes Shift (TH-000039) — proofs.

  Main declaration: `StokesShift.stokes_shift_theorem`.

  Proof structure (closed proofs only; no placeholder steps, no project-specific
  axiomatic declarations, no opaque evaluation shortcuts):
    1. `genericShift_offset_invariant` — for ARBITRARY surfaces, adding a
       constant to the upper surface leaves the two-point shift unchanged.
    2. `excitedSurface_offset` — the card's `e00` is exactly such a constant
       offset, by function extensionality and ring algebra.
    3. Independence of `e00` follows from (1)+(2), not from unfolding the
       quadratic model.
    4. The algebraic evaluations of absorption / emission / zero–zero energies,
       the two relaxation energies and their sum give `2λ` and
       `2 * reorganizationEnergy`.
    5. `λ > 0` is used by `linarith` to obtain strict positivity.
    6. Nontriviality witnesses show the shift is nonzero, the model parameters
       are inhabited, and absolute emission energies do vary with `e00` while
       the shift does not.
-/
import Statements
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace StokesShift

/-! ### General offset invariance (relation-analysis interface) -/

/-- For arbitrary ground and excited surfaces, shifting the upper surface by a
    constant `c` does not change the difference of the two vertical gaps.  This
    is a statement about functions, not a definitional unfolding of the
    quadratic model. -/
theorem genericShift_offset_invariant (S0 S1 : ℝ → ℝ) (c qAbs qEm : ℝ) :
    genericShift S0 (fun q => S1 q + c) qAbs qEm = genericShift S0 S1 qAbs qEm := by
  simp only [genericShift, verticalGap]
  ring

/-- The card's zero–zero energy `e00` enters the excited surface as an additive
    constant: changing it from `e00₁` to `e00₂` is a constant offset. -/
theorem excitedSurface_offset (lam e00₁ e00₂ : ℝ) :
    excitedSurface lam e00₂ = fun q => excitedSurface lam e00₁ q + (e00₂ - e00₁) := by
  funext q
  simp only [excitedSurface]
  ring

/-! ### Evaluations of the declared model -/

/-- $E_{abs}=\lambda+e_{00}$. -/
theorem absorptionEnergy_eq (lam e00 : ℝ) :
    absorptionEnergy lam e00 = lam + e00 := by
  simp only [absorptionEnergy, verticalGap, excitedSurface, groundSurface]
  ring

/-- $E_{em}=e_{00}-\lambda$. -/
theorem emissionEnergy_eq (lam e00 : ℝ) :
    emissionEnergy lam e00 = e00 - lam := by
  simp only [emissionEnergy, verticalGap, excitedSurface, groundSurface]
  ring

/-- In the declared normalisation the gap between the two minima is exactly the
    card's parameter `e00`; this justifies reading `e00` as the 0–0 energy. -/
theorem zeroZeroEnergy_eq_e00 (lam e00 : ℝ) :
    zeroZeroEnergy lam e00 = e00 := by
  simp only [zeroZeroEnergy, excitedSurface, groundSurface]
  ring

/-- The Stokes shift is the difference of absorption and emission energies, as
    stated on the card. -/
theorem stokesShift_eq_abs_sub_em (lam e00 : ℝ) :
    stokesShift lam e00 = absorptionEnergy lam e00 - emissionEnergy lam e00 := by
  rfl

/-- Excited-state relaxation energy of the equal-curvature model. -/
theorem excitedRelaxation_eq_lam (lam e00 : ℝ) :
    excitedRelaxation lam e00 = lam := by
  unfold excitedRelaxation
  rw [absorptionEnergy_eq, zeroZeroEnergy_eq_e00]
  ring

/-- Ground-state relaxation energy of the equal-curvature model. -/
theorem groundRelaxation_eq_lam (lam e00 : ℝ) :
    groundRelaxation lam e00 = lam := by
  unfold groundRelaxation
  rw [emissionEnergy_eq, zeroZeroEnergy_eq_e00]
  ring

/-- Equal force constants make the two relaxation energies equal.  This is the
    step that turns "twice the relaxation energy" into "twice λ". -/
theorem relaxations_eq (lam e00 : ℝ) :
    excitedRelaxation lam e00 = groundRelaxation lam e00 := by
  rw [excitedRelaxation_eq_lam, groundRelaxation_eq_lam]

/-- The shift splits into the two relaxation contributions. -/
theorem stokesShift_eq_relaxation_sum (lam e00 : ℝ) :
    stokesShift lam e00 = excitedRelaxation lam e00 + groundRelaxation lam e00 := by
  rw [stokesShift_eq_abs_sub_em]
  unfold excitedRelaxation groundRelaxation
  ring

/-! ### Main results -/

/-- **Independence of the 0–0 energy.**  Derived from the general offset
    invariance theorem, not from expanding the quadratics. -/
theorem stokes_shift_independent_of_e00 (lam e00₁ e00₂ : ℝ) :
    stokesShift lam e00₁ = stokesShift lam e00₂ := by
  have h := genericShift_offset_invariant (groundSurface lam) (excitedSurface lam e00₁)
    (e00₂ - e00₁) 0 1
  have hfun := excitedSurface_offset lam e00₁ e00₂
  unfold stokesShift
  rw [hfun]
  exact h.symm

/-- **Stokes shift equals `2λ`**, independent of `e00`. -/
theorem stokes_shift_eq_two_lambda (lam e00 : ℝ) :
    stokesShift lam e00 = 2 * lam := by
  rw [stokesShift_eq_abs_sub_em, absorptionEnergy_eq, emissionEnergy_eq]
  ring

/-- **Stokes shift equals twice the reorganisation energy** of the declared
    model (card's "equals twice the reorganization energy"). -/
theorem stokes_shift_eq_twice_reorganization_energy (lam e00 : ℝ) :
    stokesShift lam e00 = 2 * reorganizationEnergy lam e00 := by
  simpa [reorganizationEnergy, excitedRelaxation_eq_lam] using
    (stokes_shift_eq_two_lambda lam e00)

/-- Under the card's `λ > 0` the shift is strictly positive: absorption lies
    above emission. -/
theorem stokes_shift_pos (lam e00 : ℝ) (hlam : 0 < lam) :
    0 < stokesShift lam e00 := by
  rw [stokes_shift_eq_two_lambda]
  linarith

/-- **Primary declaration.**  Card-level statement, proved by combining the
    offset-invariance lemma, the model evaluations, the relaxation split and
    the strict-positivity consequence of `0 < lam`. -/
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

/-! ### Proposition-level statements for the relation interface -/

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

/-! ### Nontriviality / non-vacuity witnesses -/

/-- Concrete numerical instance of the declared model: at `λ=1`, `e00=0` the
    absorption energy is `1`, the emission energy is `-1`, the 0–0 energy is
    `0`, and the Stokes shift is `2`.  The model is inhabited and the shift is
    not identically zero. -/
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

/-- The shift is strictly positive in a concrete instance. -/
theorem witness_shift_pos : 0 < stokesShift 1 0 := by
  rw [stokes_shift_eq_two_lambda]
  norm_num

/-- Nontriviality of the independence claim: two different 0–0 energies give
    different ABSOLUTE emission energies (so the card's disclaimer about not
    predicting the absolute emission energy is respected) while the Stokes
    shift is unchanged. -/
theorem emission_varies_but_shift_constant :
    ∃ e00₁ e00₂ : ℝ, e00₁ ≠ e00₂ ∧
      emissionEnergy 1 e00₁ ≠ emissionEnergy 1 e00₂ ∧
      stokesShift 1 e00₁ = stokesShift 1 e00₂ := by
  refine ⟨0, 1, ?_, ?_, ?_⟩
  · norm_num
  · norm_num [emissionEnergy_eq]
  · exact stokes_shift_independent_of_e00 1 0 1

end StokesShift
