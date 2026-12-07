import Definitions

namespace STAB
open ChemLean.Kernel Filter
open scoped Topology

theorem stable_responses (z : ThermoState) (F S vol : ℝ → ℝ → ℝ)
    (fTT fVV cp : ℝ)
    (_thermal_smooth : ∀ᶠ t in 𝓝 z.T, DifferentiableAt ℝ (fun u => F u z.V) t)
    (_volume_smooth : ∀ᶠ v in 𝓝 z.V, DifferentiableAt ℝ (F z.T) v)
    (thermal_curv : HasDerivAt (deriv (fun t => F t z.V)) fTT z.T)
    (volume_curv : HasDerivAt (deriv (F z.T)) fVV z.V)
    (concave : fTT < 0) (convex : 0 < fVV)
    (entropy_law : (fun t => S t z.V) =ᶠ[𝓝 z.T] (fun t => -deriv (fun u => F u z.V) t))
    (state_vol : vol z.T z.P = z.V)
    (pressure_law : (fun p => deriv (F z.T) (vol z.T p)) =ᶠ[𝓝 z.P] (fun p => -p))
    (inverse_smooth : DifferentiableAt ℝ (vol z.T) z.P)
    (_expansion_smooth : DifferentiableAt ℝ (fun t => vol t z.P) z.T)
    (identity : cp - cv z S = z.T * z.V * (alpha z vol)^2 / kappa z vol) :
    0 < cv z S ∧ 0 < kappa z vol ∧ cv z S ≤ cp ∧
      (cp = cv z S ↔ alpha z vol = 0) := by
  have s' := thermal_curv.neg.congr_of_eventuallyEq entropy_law
  have cpos : 0 < cv z S := by
    unfold cv
    rw [s'.deriv]
    exact mul_pos z.T_pos (neg_pos.mpr concave)
  have houter : HasDerivAt (deriv (F z.T)) fVV (vol z.T z.P) := state_vol.symm ▸ volume_curv
  have hneg : HasDerivAt (fun p : ℝ => -p) (-1) z.P := (hasDerivAt_id z.P).neg
  have hprod : fVV * deriv (vol z.T) z.P = -1 :=
    (houter.comp z.P inverse_smooth.hasDerivAt).unique (hneg.congr_of_eventuallyEq pressure_law)
  have dp : deriv (vol z.T) z.P < 0 := by
    by_contra! hn
    linarith [mul_nonneg convex.le hn]
  have kpos : 0 < kappa z vol := div_pos (neg_pos.mpr dp) z.V_pos
  have pref := mul_pos z.T_pos z.V_pos
  have order : cv z S ≤ cp := by
    have h := div_nonneg (mul_nonneg pref.le (sq_nonneg (alpha z vol))) kpos.le
    linarith
  refine ⟨cpos, kpos, order, ?_⟩
  constructor
  · intro h
    by_contra ha
    have hpos := div_pos (mul_pos pref (sq_pos_of_ne_zero ha)) kpos
    linarith
  · intro h
    rw [h] at identity
    simpa [sub_eq_zero] using identity

end STAB
