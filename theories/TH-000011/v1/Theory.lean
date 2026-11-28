/-
  M1 finite discrete core for reactive-flux/first-passage observables.

  The lists below are exact rational surrogates for finite crossing
  ensembles, not continuum trajectory averages.  Three distinct ensembles are
  kept separate: a full-velocity signed ensemble (`signedFlux`), a
  positive-flux-weighted ensemble (`oneSidedFlux`), and an absolute-velocity
  ensemble (`absoluteVelocityFlux`).  There is no general factor-of-two
  identity between the signed and positive-flux sums; the `1/2` convention
  belongs to the absolute-velocity TST initial flux under velocity symmetry.

  The M1 additions are finite and exact:

  * a symmetric two-velocity ensemble `[v, -v]` (the TST symmetry case) has
    signed sum zero, one-sided sum `v`, absolute sum `2*v`, and hence
    `oneSided = (absolute + signed)/2`, which is the precise role of the
    `1/2`; the false general identity `signed = 2*oneSided` is refuted;
  * a plateau is unique on a nonempty declared window and restricts to a
    sub-window; finite-window plateaus have the same uniqueness property;
  * the transmission coefficient is one exactly when the plateau equals the
    TST reference, and is below one exactly below the reference;
  * flux-over-population and inverse MFPT coincide exactly when
    `flux*mfpt = population`.

  No plateau existence theorem and no continuum MFPT quadrature is claimed.
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace CompChemGenealogy.Theories.ReactiveFlux

/-- Count positive-velocity crossings in a finite rational ensemble surrogate. -/
def positiveCrossings (vs : List Rat) : Nat :=
  (vs.filter (fun v => 0 < v)).length

/-- Count all crossings (both velocity directions). -/
def allCrossings (vs : List Rat) : Nat := vs.length

/-- Positive-flux-weighted ensemble surrogate: sum of positive velocities
(models the initial weight `v theta(v)`). -/
def oneSidedFlux (vs : List Rat) : Rat :=
  (vs.filter (fun v => 0 < v)).sum

/-- Full-velocity signed ensemble surrogate: sum of signed velocities
(models the signed correlation with `v`, not `v theta(v)`). -/
def signedFlux (vs : List Rat) : Rat := vs.sum

/-- Absolute-velocity ensemble surrogate, used only for the absolute-velocity
TST initial-flux convention. -/
def absoluteVelocityFlux (vs : List Rat) : Rat :=
  (vs.map (fun v => if 0 ≤ v then v else -v)).sum

/-- Negative-velocity part of the signed sum.  It is separated only to expose
the exact decomposition of the three conventions. -/
def negativeFlux (vs : List Rat) : Rat :=
  (vs.filter (fun v => v < 0)).sum

/-- On a symmetric two-crossing ensemble the all-crossing count is twice the
positive-crossing count; this is a count identity, not a signed-flux identity. -/
theorem crossing_convention :
    allCrossings [1, -1] = 2 * positiveCrossings [1, -1] := by
  norm_num [allCrossings, positiveCrossings]

/-- The `1/2` convention for the absolute-velocity TST initial flux: on the
symmetric ensemble, half the absolute-velocity sum equals the one-sided
positive-velocity sum. -/
theorem half_absoluteVelocityFlux_eq_oneSided :
    (1 / 2 : Rat) * absoluteVelocityFlux [1, -1] = oneSidedFlux [1, -1] := by
  norm_num [absoluteVelocityFlux, oneSidedFlux]

/-- The signed full-velocity sum on the symmetric ensemble is zero. -/
theorem signedFlux_zero : signedFlux [1, -1] = 0 := by
  norm_num [signedFlux]

/-- Counterexample to the incorrect general claim `signed = 2 * oneSided`:
here `signedFlux [1, -1] = 0` while `2 * oneSidedFlux [1, -1] = 2`. -/
theorem signedFlux_ne_two_oneSided :
    signedFlux [1, -1] ≠ 2 * oneSidedFlux [1, -1] := by
  norm_num [signedFlux, oneSidedFlux]

theorem signedFlux_counterexample :
    signedFlux [1, -1] = 0 ∧ signedFlux [1, -1] ≠ 2 * oneSidedFlux [1, -1] := by
  constructor
  · exact signedFlux_zero
  · exact signedFlux_ne_two_oneSided

/-- At the initial no-backward step, a positive-only ensemble makes the signed
and positive-flux sums coincide; this is an initial-step statement, not a
general later-time identity. -/
theorem signed_eq_positive_at_initial_step :
    signedFlux [1] = oneSidedFlux [1] := by
  norm_num [signedFlux, oneSidedFlux]

/-! ## Symmetric two-velocity ensemble

The scalar `v > 0` version is the actual velocity-symmetry case; `[1, -1]` is
its concrete specialization. -/

theorem oneSidedFlux_pair (v : Rat) (hv : 0 < v) : oneSidedFlux [v, -v] = v := by
  unfold oneSidedFlux
  have hnv : ¬ (0 < -v) := by linarith
  simp [hv, hnv]

theorem negativeFlux_pair (v : Rat) (hv : 0 < v) : negativeFlux [v, -v] = -v := by
  unfold negativeFlux
  have hpv : ¬ (v < 0) := by linarith
  have hnv : -v < 0 := by linarith
  simp [hpv, hnv]

theorem signedFlux_pair (v : Rat) : signedFlux [v, -v] = 0 := by
  unfold signedFlux
  simp

theorem absoluteVelocityFlux_pair (v : Rat) (hv : 0 < v) :
    absoluteVelocityFlux [v, -v] = 2 * v := by
  unfold absoluteVelocityFlux
  have hle : 0 ≤ v := le_of_lt hv
  have hnv : ¬ (0 ≤ -v) := by linarith
  simp [hle, hnv]
  ring

theorem positiveCrossings_pair (v : Rat) (hv : 0 < v) :
    positiveCrossings [v, -v] = 1 := by
  unfold positiveCrossings
  have hnv : ¬ (0 < -v) := by linarith
  simp [hv, hnv]

theorem crossing_convention_pair (v : Rat) (hv : 0 < v) :
    allCrossings [v, -v] = 2 * positiveCrossings [v, -v] := by
  unfold allCrossings
  rw [positiveCrossings_pair v hv]
  simp

/-- `signed = positive + negative` on the symmetric pair. -/
theorem signed_decomposition_pair (v : Rat) (hv : 0 < v) :
    signedFlux [v, -v] = oneSidedFlux [v, -v] + negativeFlux [v, -v] := by
  rw [signedFlux_pair, oneSidedFlux_pair v hv, negativeFlux_pair v hv]
  ring

/-- `absolute = positive - negative` on the symmetric pair. -/
theorem absolute_decomposition_pair (v : Rat) (hv : 0 < v) :
    absoluteVelocityFlux [v, -v] = oneSidedFlux [v, -v] - negativeFlux [v, -v] := by
  rw [absoluteVelocityFlux_pair v hv, oneSidedFlux_pair v hv, negativeFlux_pair v hv]
  ring

/-- The precise role of `1/2`: `oneSided = (absolute + signed)/2`.  It is not
the false statement `signed = 2*oneSided`. -/
theorem oneSided_eq_half_absolute_add_signed_pair (v : Rat) (hv : 0 < v) :
    oneSidedFlux [v, -v] =
      (absoluteVelocityFlux [v, -v] + signedFlux [v, -v]) / 2 := by
  rw [absoluteVelocityFlux_pair v hv, signedFlux_pair, oneSidedFlux_pair v hv]
  ring

theorem half_absolute_eq_oneSided_pair (v : Rat) (hv : 0 < v) :
    (1 / 2 : Rat) * absoluteVelocityFlux [v, -v] = oneSidedFlux [v, -v] := by
  rw [absoluteVelocityFlux_pair v hv, oneSidedFlux_pair v hv]
  ring

theorem signed_ne_two_oneSided_pair (v : Rat) (hv : 0 < v) :
    signedFlux [v, -v] ≠ 2 * oneSidedFlux [v, -v] := by
  rw [signedFlux_pair, oneSidedFlux_pair v hv]
  intro h
  linarith

/-! ## Plateau facts -/

/-- The transmission coefficient is the plateau rate divided by the TST
reference rate for the declared dividing surface. -/
def transmissionCoefficient (kPlateau kTST : Rat) : Rat := kPlateau / kTST

theorem transmissionCoefficient_concrete :
    transmissionCoefficient 1 2 = 1 / 2 := by
  unfold transmissionCoefficient
  norm_num

/-- A plateau statement: `k` is constant on the declared window. -/
def HasPlateau (k : Rat → Rat) (t0 t1 kplateau : Rat) : Prop :=
  ∀ t, t0 ≤ t → t ≤ t1 → k t = kplateau

theorem constantHasPlateau (t0 t1 c : Rat) : HasPlateau (fun _ => c) t0 t1 c := by
  intro t _ _
  rfl

/-- A plateau value is unique on a nonempty window. -/
theorem hasPlateau_unique (k : Rat → Rat) (t0 t1 c c' : Rat)
    (h : HasPlateau k t0 t1 c) (h' : HasPlateau k t0 t1 c') (hwindow : t0 ≤ t1) :
    c = c' := by
  have h1 := h t0 le_rfl hwindow
  have h2 := h' t0 le_rfl hwindow
  linarith

/-- A plateau restricts to any sub-window. -/
theorem hasPlateau_mono (k : Rat → Rat) (t0 t1 t0' t1' c : Rat)
    (h : HasPlateau k t0 t1 c) (h0 : t0 ≤ t0') (h1 : t1' ≤ t1) :
    HasPlateau k t0' t1' c := by
  intro t ht0 ht1
  exact h t (le_trans h0 ht0) (le_trans ht1 h1)

/-- A finite-window plateau on a natural-number time grid. -/
def HasFinitePlateau (k : Nat → Rat) (i0 i1 : Nat) (kplateau : Rat) : Prop :=
  ∀ i, i0 ≤ i → i ≤ i1 → k i = kplateau

theorem hasFinitePlateau_constant (i0 i1 : Nat) (c : Rat) :
    HasFinitePlateau (fun _ => c) i0 i1 c := by
  intro i _ _
  rfl

/-- A finite-window plateau value is unique on a nonempty window. -/
theorem hasFinitePlateau_unique (k : Nat → Rat) (i0 i1 : Nat) (c c' : Rat)
    (h : HasFinitePlateau k i0 i1 c) (h' : HasFinitePlateau k i0 i1 c')
    (hwindow : i0 ≤ i1) : c = c' := by
  have h1 := h i0 le_rfl hwindow
  have h2 := h' i0 le_rfl hwindow
  linarith

/-! ## Transmission coefficient -/

theorem transmissionCoefficient_pos (kPlateau kTST : Rat)
    (hPlateau : 0 < kPlateau) (hTST : 0 < kTST) :
    0 < transmissionCoefficient kPlateau kTST := by
  unfold transmissionCoefficient
  exact div_pos hPlateau hTST

/-- `kappa = 1` exactly when the plateau equals the TST reference (for nonzero
reference). -/
theorem transmissionCoefficient_eq_one_iff (kPlateau kTST : Rat) (hTST : kTST ≠ 0) :
    transmissionCoefficient kPlateau kTST = 1 ↔ kPlateau = kTST := by
  unfold transmissionCoefficient
  rw [div_eq_one_iff_eq hTST]

/-- `kappa < 1` exactly when the plateau is below the positive TST reference. -/
theorem transmissionCoefficient_lt_one_iff (kPlateau kTST : Rat) (hTST : 0 < kTST) :
    transmissionCoefficient kPlateau kTST < 1 ↔ kPlateau < kTST := by
  unfold transmissionCoefficient
  rw [div_lt_one hTST]

/-! ## Rate constructions -/

/-- Rate obtained by inverting a mean first-passage time. -/
def rateFromMFPT (mfpt : Rat) : Rat := 1 / mfpt

/-- Rate obtained as a flux-over-population ratio. -/
def rateFromFluxPopulation (flux population : Rat) : Rat := flux / population

/-- The two rate constructions are distinct maps: for `mfpt = 2`, `flux = 1`,
`population = 10`, they give `1/2` and `1/10`. -/
theorem mfpt_rate_ne_flux_rate :
    rateFromMFPT 2 ≠ rateFromFluxPopulation 1 10 := by
  unfold rateFromMFPT rateFromFluxPopulation
  norm_num

theorem rateFromMFPT_pos (mfpt : Rat) (h : 0 < mfpt) : 0 < rateFromMFPT mfpt := by
  unfold rateFromMFPT
  exact one_div_pos.mpr h

/-- Exact coincidence criterion: `1/mfpt = flux/population` exactly when
`flux*mfpt = population`. -/
theorem rateFromMFPT_eq_flux_iff (mfpt flux population : Rat)
    (hmfpt : mfpt ≠ 0) (hpopulation : population ≠ 0) :
    rateFromMFPT mfpt = rateFromFluxPopulation flux population ↔
      flux * mfpt = population := by
  unfold rateFromMFPT rateFromFluxPopulation
  rw [div_eq_div_iff hmfpt hpopulation]
  constructor <;> intro h <;> linarith

/-- The inverse-MFPT rate is strictly decreasing in the mean first-passage
time. -/
theorem rateFromMFPT_antitone (mfpt₁ mfpt₂ : Rat) (h₁ : 0 < mfpt₁)
    (h : mfpt₁ < mfpt₂) : rateFromMFPT mfpt₂ < rateFromMFPT mfpt₁ := by
  unfold rateFromMFPT
  exact one_div_lt_one_div_of_lt h₁ h

end CompChemGenealogy.Theories.ReactiveFlux
