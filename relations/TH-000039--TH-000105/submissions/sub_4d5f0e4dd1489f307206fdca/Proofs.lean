/-
  Proofs for the formal coincidence between TH-000039 (Stokes Shift) and
  TH-000105 (Fano Discrete–Continuum Interference Lineshape).

  The proofs construct and discharge the shared offset-covariance schema using
  the concrete declarations of both accepted interfaces:
    * Left: `StokesShift.absorptionEnergy_eq`, `StokesShift.emissionEnergy_eq`,
      `StokesShift.stokesShift_eq_abs_sub_em`,
      `StokesShift.stokes_shift_eq_two_lambda`,
      `StokesShift.stokes_shift_independent_of_e00`.
    * Right: `FANO.lineShape_zero_iff`, `FANO.lineShape_max_at`.
-/
import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace ChemRelation

/-- If a distinguished energy pair is covariant under a common additive offset,
    then its signed separation is independent of that offset. -/
theorem separation_invariant_of_offsetCovariant
    (P : ℝ → ℝ × ℝ) (hP : OffsetCovariant P) (c d : ℝ) :
    pairSeparation (P c) = pairSeparation (P d) := by
  have h := hP c (d - c)
  have hcd : c + (d - c) = d := by ring
  rw [hcd] at h
  unfold pairSeparation
  rw [h]
  ring

/-- The left distinguished pair is offset-covariant in `e00`: both components
    translate by the same amount, as given by `absorptionEnergy_eq` and
    `emissionEnergy_eq`. -/
theorem leftPair_offsetCovariant (lam : ℝ) : OffsetCovariant (leftPair lam) := by
  intro c d
  unfold leftPair
  simp only [StokesShift.absorptionEnergy_eq, StokesShift.emissionEnergy_eq]
  ext <;> ring

/-- The right distinguished pair is offset-covariant in `E_r`: both energy-axis
    locations translate by the same amount. -/
theorem rightPair_offsetCovariant (q Γ : ℝ) : OffsetCovariant (rightPair q Γ) := by
  intro c d
  unfold rightPair rightMaxEnergy rightZeroEnergy
  ext <;> ring

/-- On the left, the pair separation is exactly the Stokes shift
    (`stokesShift_eq_abs_sub_em`). -/
theorem leftPair_separation (lam e00 : ℝ) :
    pairSeparation (leftPair lam e00) = StokesShift.stokesShift lam e00 := by
  unfold pairSeparation leftPair
  exact (StokesShift.stokesShift_eq_abs_sub_em lam e00).symm

/-- On the right, the signed separation of the maximum and zero locations is
    `Γ/2 * (q + 1/q)` for `q ≠ 0`. -/
theorem rightPair_separation (q Γ E_r : ℝ) (hq : q ≠ 0) :
    pairSeparation (rightPair q Γ E_r) = Γ / 2 * (q + 1 / q) := by
  unfold pairSeparation rightPair rightMaxEnergy rightZeroEnergy
  field_simp [hq]
  ring

/-- The first component of `rightPair` is a genuine maximum location of the
    Fano lineshape (`FANO.lineShape_max_at`). -/
theorem rightPair_max_lineShape (D q Γ : ℝ) (hD : 0 < D) (hq : q ≠ 0) (hΓ : 0 < Γ) :
    ∀ E_r : ℝ, FANO.lineShape D q Γ E_r (rightMaxEnergy q Γ E_r) =
      D ^ 2 * (1 + q ^ 2) := by
  intro E_r
  have hΓne : Γ ≠ 0 := ne_of_gt hΓ
  exact (FANO.lineShape_max_at D q Γ E_r (le_of_lt hD) hq hΓne).1

/-- The second component of `rightPair` is a genuine zero of the Fano lineshape
    (`FANO.lineShape_zero_iff`). -/
theorem rightPair_zero_lineShape (D q Γ : ℝ) (hD : 0 < D) (_hq : q ≠ 0) (hΓ : 0 < Γ) :
    ∀ E_r : ℝ, FANO.lineShape D q Γ E_r (rightZeroEnergy q Γ E_r) = 0 := by
  intro E_r
  have hDne : D ≠ 0 := ne_of_gt hD
  have hΓne : Γ ≠ 0 := ne_of_gt hΓ
  exact (FANO.lineShape_zero_iff D q Γ E_r (rightZeroEnergy q Γ E_r) hDne hΓne).mpr rfl

/-- The left pair separation invariant under `e00`, derived directly from the
    accepted left interface theorem `stokes_shift_independent_of_e00`. -/
theorem leftPair_separation_invariant_via_interface (lam c d : ℝ) :
    pairSeparation (leftPair lam c) = pairSeparation (leftPair lam d) := by
  unfold pairSeparation leftPair
  have hc : StokesShift.absorptionEnergy lam c - StokesShift.emissionEnergy lam c =
      StokesShift.stokesShift lam c :=
    (StokesShift.stokesShift_eq_abs_sub_em lam c).symm
  have hd : StokesShift.absorptionEnergy lam d - StokesShift.emissionEnergy lam d =
      StokesShift.stokesShift lam d :=
    (StokesShift.stokesShift_eq_abs_sub_em lam d).symm
  rw [hc, hd]
  exact StokesShift.stokes_shift_independent_of_e00 lam c d

/-- **Bridge premise is discharged.** Under the shared positivity/nonzero
    hypotheses (`0 < D`, `q ≠ 0`, `0 < Γ`), the structural alignment of
    `bridgePremise` follows from both accepted interfaces. -/
theorem bridgePremise_holds (lam D q Γ : ℝ) (hD : 0 < D) (hq : q ≠ 0) (hΓ : 0 < Γ) :
    bridgePremise lam D q Γ := by
  refine ⟨leftPair_offsetCovariant lam, rightPair_offsetCovariant q Γ,
    leftPair_separation lam, ?_⟩
  intro _hDne _hqne _hΓne
  exact ⟨rightPair_zero_lineShape D q Γ hD hq hΓ,
    rightPair_max_lineShape D q Γ hD hq hΓ,
    fun E_r => rightPair_separation q Γ E_r hq⟩

/-- **Main relation theorem.**  Under `0 < D`, `q ≠ 0`, `0 < Γ`, the left
    Stokes-shift pair and the right Fano zero/maximum energy pair instantiate
    the same offset-covariance schema: their separations are independent of the
    additive offsets `e00` and `E_r`, the left separation equals `2λ`, and the
    right separation equals `Γ/2 * (q + 1/q)`. -/
theorem result (lam D q Γ : ℝ) (hD : 0 < D) (hq : q ≠ 0) (hΓ : 0 < Γ) :
    ResultStatement lam D q Γ := by
  have hbp := bridgePremise_holds lam D q Γ hD hq hΓ
  refine ⟨hbp, ?_, ?_, ?_, ?_⟩
  · intro c d
    exact separation_invariant_of_offsetCovariant (leftPair lam) hbp.1 c d
  · intro c d
    exact separation_invariant_of_offsetCovariant (rightPair q Γ) hbp.2.1 c d
  · intro e00
    rw [hbp.2.2.1 e00]
    exact StokesShift.stokes_shift_eq_two_lambda lam e00
  · intro _hq E_r
    exact rightPair_separation q Γ E_r hq

end ChemRelation
