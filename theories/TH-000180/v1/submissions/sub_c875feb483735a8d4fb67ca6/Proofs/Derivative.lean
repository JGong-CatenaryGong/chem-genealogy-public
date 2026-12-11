/-
# Derivative layer

Technical lemmas computing the first and second composition derivatives of
`entropyShape`, `mixingGibbs` and `slope`, plus continuity of the mixing free
energy on the open composition interval `(0,1)`.

The final result `second_deriv_eq_deriv_deriv` identifies `deriv (deriv g)`
with the explicitly recorded `curvature`, which is the analytic core of the
theory: everything else in `Statements.lean` is algebra on top of it.
-/
import Definitions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace ChemLean.REGSOL

noncomputable section

open Filter
open scoped Topology

/-- Auxiliary: `y ↦ 1 - y` has derivative `-1`. -/
theorem hasDerivAt_one_sub (x : ℝ) : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
  have h := (hasDerivAt_const (x := x) (c := (1 : ℝ))).sub (hasDerivAt_id x)
  have hfun : ((fun _ : ℝ => (1 : ℝ)) - id : ℝ → ℝ) = fun y => 1 - y := rfl
  rw [hfun] at h
  have hval : (0 : ℝ) - 1 = -1 := by norm_num
  rw [hval] at h
  exact h

/-- Auxiliary: `y ↦ 1 - 2y` has derivative `-2`. -/
theorem hasDerivAt_one_sub_two_mul (x : ℝ) : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) x := by
  have hlin : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have h := (hasDerivAt_const (x := x) (c := (1 : ℝ))).sub hlin
  have hfun : ((fun _ : ℝ => (1 : ℝ)) - fun y : ℝ => 2 * y : ℝ → ℝ) = fun y => 1 - 2 * y := rfl
  rw [hfun] at h
  have hval : (0 : ℝ) - 2 = -2 := by norm_num
  rw [hval] at h
  exact h

/-! ### Continuity on `(0,1)` -/

theorem continuousAt_entropyShape {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousAt entropyShape x := by
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have h1 : (0 : ℝ) < 1 - x := by linarith [hx.2]
  have h1x0 : (1 - x) ≠ 0 := ne_of_gt h1
  have hsubc : ContinuousAt (fun y : ℝ => 1 - y) x :=
    continuousAt_const.sub continuousAt_id
  have hleft : ContinuousAt (fun y : ℝ => y * Real.log y) x :=
    continuousAt_id.mul (Real.continuousAt_log hx0)
  have hright : ContinuousAt (fun y : ℝ => (1 - y) * Real.log (1 - y)) x :=
    hsubc.mul ((Real.continuousAt_log h1x0).comp hsubc)
  have hsum : ContinuousAt (fun y : ℝ => y * Real.log y + (1 - y) * Real.log (1 - y)) x :=
    hleft.add hright
  exact hsum

theorem continuousAt_interactionMixing (M : Model) (x : ℝ) :
    ContinuousAt (fun y : ℝ => interactionMixing M y) x := by
  have hbase : ContinuousAt (fun y : ℝ => y * (1 - y)) x :=
    continuousAt_id.mul (continuousAt_const.sub continuousAt_id)
  exact hbase.const_mul M.W

theorem continuousAt_mixingGibbs (M : Model) (T : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : ContinuousAt (mixingGibbs M T) x := by
  have hid : ContinuousAt (fun y : ℝ => M.constants.R * T * entropyShape y) x :=
    (continuousAt_entropyShape hx).const_mul (M.constants.R * T)
  have hint := continuousAt_interactionMixing M x
  have hsum : ContinuousAt (fun y : ℝ =>
      M.constants.R * T * entropyShape y + M.W * (y * (1 - y))) x := hid.add hint
  exact hsum

theorem continuousOn_mixingGibbs (M : Model) (T : ℝ) :
    ContinuousOn (mixingGibbs M T) (Set.Ioo (0 : ℝ) 1) :=
  fun _ hx => (continuousAt_mixingGibbs M T hx).continuousWithinAt

/-! ### First derivative of the entropy shape -/

theorem hasDerivAt_entropyShape {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt entropyShape (Real.log x - Real.log (1 - x)) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have h1 : (0 : ℝ) < 1 - x := by linarith [hx.2]
  have h1x0 : (1 - x) ≠ 0 := ne_of_gt h1
  have hsub := hasDerivAt_one_sub x
  have hleft : HasDerivAt (fun y : ℝ => y * Real.log y) (Real.log x + 1) x := by
    have h := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)
    have hfun : ((id : ℝ → ℝ) * Real.log) = fun y : ℝ => y * Real.log y := rfl
    rw [hfun] at h
    have hval : (1 : ℝ) * Real.log x + id x * x⁻¹ = Real.log x + 1 := by
      rw [one_mul, id_eq, mul_inv_cancel₀ hx0]
    rw [hval] at h
    exact h
  have hright : HasDerivAt (fun y : ℝ => (1 - y) * Real.log (1 - y))
      (- Real.log (1 - x) - 1) x := by
    have hc : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((1 - x)⁻¹ * (-1)) x :=
      HasDerivAt.comp x (Real.hasDerivAt_log h1x0) hsub
    have h := hsub.mul hc
    have hfun : ((fun y : ℝ => 1 - y) * fun y : ℝ => Real.log (1 - y))
        = fun y : ℝ => (1 - y) * Real.log (1 - y) := rfl
    rw [hfun] at h
    have hval : (-1 : ℝ) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))
        = - Real.log (1 - x) - 1 := by
      rw [← mul_assoc, mul_inv_cancel₀ h1x0]
      ring
    rw [hval] at h
    exact h
  have hsum : HasDerivAt (fun y : ℝ => y * Real.log y + (1 - y) * Real.log (1 - y))
      ((Real.log x + 1) + (- Real.log (1 - x) - 1)) x := hleft.add hright
  have hfun : (fun y : ℝ => y * Real.log y + (1 - y) * Real.log (1 - y)) = entropyShape := rfl
  rw [hfun] at hsum
  have hval : (Real.log x + 1) + (- Real.log (1 - x) - 1) = Real.log x - Real.log (1 - x) := by
    ring
  rw [hval] at hsum
  exact hsum

/-- First derivative of the ideal mixing term. -/
theorem hasDerivAt_idealMixing (M : Model) (T : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y : ℝ => idealMixing M T y)
      (M.constants.R * T * (Real.log x - Real.log (1 - x))) x :=
  (hasDerivAt_entropyShape hx).const_mul (M.constants.R * T)

/-- First derivative of the interaction term. -/
theorem hasDerivAt_interactionMixing (M : Model) (x : ℝ) :
    HasDerivAt (fun y : ℝ => interactionMixing M y) (M.W * (1 - 2 * x)) x := by
  have hsub := hasDerivAt_one_sub x
  have hbase : HasDerivAt (fun y : ℝ => y * (1 - y)) (1 - 2 * x) x := by
    have h := (hasDerivAt_id x).mul hsub
    have hfun : ((id : ℝ → ℝ) * fun y : ℝ => 1 - y) = fun y : ℝ => y * (1 - y) := rfl
    rw [hfun] at h
    have hval : (1 : ℝ) * (1 - x) + id x * (-1) = 1 - 2 * x := by
      rw [one_mul, id_eq]
      ring
    rw [hval] at h
    exact h
  exact hbase.const_mul M.W

/-- `slope` is the composition derivative of `mixingGibbs`. -/
theorem hasDerivAt_mixingGibbs (M : Model) (T : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (mixingGibbs M T) (slope M T x) x :=
  (hasDerivAt_idealMixing M T hx).add (hasDerivAt_interactionMixing M x)

/-! ### Second derivative -/

/-- The explicit `slope` has derivative `curvature`. -/
theorem hasDerivAt_slope (M : Model) (T : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (slope M T) (curvature M T x) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have h1 : (0 : ℝ) < 1 - x := by linarith [hx.2]
  have h1x0 : (1 - x) ≠ 0 := ne_of_gt h1
  have hsub := hasDerivAt_one_sub x
  have hc : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((1 - x)⁻¹ * (-1)) x :=
    HasDerivAt.comp x (Real.hasDerivAt_log h1x0) hsub
  have hlogdiff : HasDerivAt (fun y : ℝ => Real.log y - Real.log (1 - y))
      (x⁻¹ - (1 - x)⁻¹ * (-1)) x :=
    (Real.hasDerivAt_log hx0).sub hc
  have hterm : HasDerivAt (fun y : ℝ => M.constants.R * T * (Real.log y - Real.log (1 - y)))
      ((M.constants.R * T) * (x⁻¹ - (1 - x)⁻¹ * (-1))) x :=
    hlogdiff.const_mul (M.constants.R * T)
  have hterm2 : HasDerivAt (fun y : ℝ => M.W * (1 - 2 * y)) (M.W * (-2)) x :=
    (hasDerivAt_one_sub_two_mul x).const_mul M.W
  have hsum : HasDerivAt (fun y : ℝ =>
      M.constants.R * T * (Real.log y - Real.log (1 - y)) + M.W * (1 - 2 * y))
      ((M.constants.R * T) * (x⁻¹ - (1 - x)⁻¹ * (-1)) + M.W * (-2)) x := hterm.add hterm2
  have hval : (M.constants.R * T) * (x⁻¹ - (1 - x)⁻¹ * (-1)) + M.W * (-2)
      = curvature M T x := by
    rw [curvature]
    field_simp
    ring
  rw [hval] at hsum
  exact hsum

/-- The composition derivative of `deriv (mixingGibbs M T)` is `curvature`. -/
theorem second_deriv_eq_deriv_deriv (M : Model) (T : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv (mixingGibbs M T)) x = curvature M T x := by
  have heqOn : Set.EqOn (deriv (mixingGibbs M T)) (slope M T) (Set.Ioo (0 : ℝ) 1) :=
    deriv_eqOn isOpen_Ioo (fun y hy => (hasDerivAt_mixingGibbs M T hy).hasDerivWithinAt)
  have hevent : deriv (mixingGibbs M T) =ᶠ[𝓝 x] slope M T :=
    heqOn.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2)
  exact ((hasDerivAt_slope M T hx).congr_of_eventuallyEq hevent).deriv

/-- The iterate form of the second derivative identity: `g''(x,T) = RT/(x(1-x)) - 2W`. -/
theorem iteratedDeriv_two_eq_curvature (M : Model) (T : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (deriv^[2] (mixingGibbs M T)) x = curvature M T x := by
  have h : (deriv^[2] (mixingGibbs M T)) x = deriv (deriv (mixingGibbs M T)) x := rfl
  rw [h]
  exact second_deriv_eq_deriv_deriv M T hx

end

end ChemLean.REGSOL
