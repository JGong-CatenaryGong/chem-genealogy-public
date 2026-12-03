/-
  Theory TH-000013 — Weighted Histogram Analysis Method (WHAM)
  (加权直方图分析方法)

  Core proof module: exponential and finite-sum algebra, positivity of the
  bias-only WHAM denominator, gauge covariance of the binned WHAM
  equations, and the normalization identity that fixes the additive gauge.

  Everything here is algebraic.  No convergence of the WHAM iteration and
  no statistical error bound is claimed.
-/
import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section

namespace WHAM

/-! ## Finite sums -/

/-- A constant factor pulls out of a finite window sum. -/
theorem sumMap_const_mul (c : ℝ) (g : Window → ℝ) (ws : List Window) :
    sumMap (fun w => c * g w) ws = c * sumMap g ws := by
  induction ws with
  | nil => simp [sumMap]
  | cons w ws ih =>
      simp only [sumMap, ih]
      ring

/-- A constant factor pulls out of the finite-grid quadrature. -/
theorem gridIntegral_const_mul (grid : List ℝ) (c : ℝ) (g : ℝ → ℝ) :
    gridIntegral grid (fun x => c * g x) =
      c * gridIntegral grid g := by
  induction grid with
  | nil => simp [gridIntegral]
  | cons x xs ih =>
      simp only [gridIntegral, ih]
      ring

/-- The histogram numerator is nonnegative when every window histogram is
  nonnegative. -/
theorem histogramSum_nonneg (ws : List Window) (x : ℝ) :
    0 ≤ histogramSum ws x := by
  unfold histogramSum
  induction ws with
  | nil => simp [sumMap]
  | cons w ws ih =>
      simp only [sumMap]
      exact add_nonneg (w.histogramNonneg x) ih

/-- The bias-only denominator is strictly positive when the window list is
  nonempty and all sample counts are positive. -/
theorem denominator_pos (E : ExpLaw) (β : ℝ) (f : Nat → ℝ)
    (ws : List Window) (hws : ws ≠ []) (x : ℝ) :
    0 < denominator E β f ws x := by
  unfold denominator
  induction ws with
  | nil => exact (hws rfl).elim
  | cons w ws ih =>
      have hc : (0 : ℝ) < (w.count : ℝ) := by exact_mod_cast w.hCount
      have he : 0 < E.exp (-(β * (biasEnergy w x - f w.id))) := E.exp_pos _
      simp only [sumMap]
      by_cases hws' : ws = []
      · subst hws'
        simp [sumMap]
        exact mul_pos hc he
      · exact add_pos (mul_pos hc he) (ih hws')

/-- The denominator never vanishes on a nonempty positive-count window
  list. -/
theorem denominator_ne_zero (E : ExpLaw) (β : ℝ) (f : Nat → ℝ)
    (ws : List Window) (hws : ws ≠ []) (x : ℝ) :
    denominator E β f ws x ≠ 0 :=
  (denominator_pos E β f ws hws x).ne'

/-! ## The declared exponential law -/

/-- The two exponential factors are inverse to each other. -/
theorem exp_mul_exp_neg (E : ExpLaw) (x : ℝ) :
    E.exp x * E.exp (-x) = 1 := by
  have h := E.exp_add x (-x)
  rw [add_neg_cancel, E.exp_zero] at h
  exact h.symm

/-- The negative exponential is the inverse of the positive one. -/
theorem exp_neg_eq_inv (E : ExpLaw) (x : ℝ) :
    E.exp (-x) = (E.exp x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    rw [mul_comm]
    exact exp_mul_exp_neg E x)

/-! ## Gauge shift of the window offsets -/

/-- Gauge shifts compose additively. -/
theorem gaugeShift_add (f : Nat → ℝ) (C D : ℝ) :
    gaugeShift (gaugeShift f C) D = gaugeShift f (C + D) := by
  funext i
  simp [gaugeShift, add_assoc]

/-- The gauge-transformed denominator.

  `exp(-β(w - (f + C))) = exp(-β(w - f)) * exp(β C)`, so the whole
  denominator is multiplied by `exp(β C)`. -/
theorem denominator_gauge (E : ExpLaw) (β C : ℝ) (f : Nat → ℝ)
    (ws : List Window) (x : ℝ) :
    denominator E β (gaugeShift f C) ws x =
      E.exp (β * C) * denominator E β f ws x := by
  unfold denominator
  induction ws with
  | nil => simp [sumMap]
  | cons w ws ih =>
      simp only [sumMap]
      rw [show -(β * (biasEnergy w x - gaugeShift f C w.id)) =
          -(β * (biasEnergy w x - f w.id)) + β * C by
        simp [gaugeShift]
        ring]
      rw [E.exp_add]
      rw [ih]
      ring

/-- Gauge covariance of the bias-only WHAM equations: if `(p, f)`
  satisfies the bias-only equations, then so does
  `(exp(-β C) p, f + C)`.  This is the pre-normalization statement. -/
def gaugeSolution (E : ExpLaw) (β C : ℝ) (grid : List ℝ)
    (ws : List Window) (S : BiasOnlySolution E β grid ws) :
    BiasOnlySolution E β grid ws where
  pmf := rescaledPmf E β C S.pmf
  f := gaugeShift S.f C
  pmfEquation := by
    intro x hx
    have hden : denominator E β (gaugeShift S.f C) ws x =
        E.exp (β * C) * denominator E β S.f ws x :=
      denominator_gauge E β C S.f ws x
    have hD : denominator E β S.f ws x ≠ 0 := S.denominatorNonzero x
    have hinv : E.exp (-(β * C)) = (E.exp (β * C))⁻¹ :=
      exp_neg_eq_inv E (β * C)
    rw [rescaledPmf, hden, S.pmfEquation x hx, hinv]
    field_simp [hD, (E.exp_pos (β * C)).ne']
  fEquation := by
    intro w hw
    rw [show rescaledPmf E β C S.pmf =
        fun x => E.exp (-(β * C)) * S.pmf x from rfl]
    rw [show (fun x => E.exp (-(β * biasEnergy w x)) *
          (E.exp (-(β * C)) * S.pmf x)) =
        (fun x => E.exp (-(β * C)) *
          (E.exp (-(β * biasEnergy w x)) * S.pmf x)) by
      funext x
      ring]
    rw [gridIntegral_const_mul]
    rw [show -(β * (gaugeShift S.f C w.id)) =
        -(β * S.f w.id) + -(β * C) by
      simp [gaugeShift]
      ring]
    rw [E.exp_add, S.fEquation w hw]
    ring
  denominatorNonzero := by
    intro x
    rw [denominator_gauge]
    exact mul_ne_zero (E.exp_pos (β * C)).ne' (S.denominatorNonzero x)

/-! ## Normalization fixes the additive gauge -/

/-- The gauge transformation rescales the total mass by `exp(-β C)`. -/
theorem gridIntegral_rescaledPmf (E : ExpLaw) (β C : ℝ) (p : ℝ → ℝ)
    (grid : List ℝ) :
    gridIntegral grid (rescaledPmf E β C p) =
      E.exp (-(β * C)) * gridIntegral grid p :=
  gridIntegral_const_mul grid _ p

/-- On a normalized solution the gauge-transformed total mass is exactly
  `exp(-β C)`. -/
theorem gaugeSolution_normalization (E : ExpLaw) (β C : ℝ) (grid : List ℝ)
    (ws : List Window) (S : WhamSolution E β grid ws) :
    gridIntegral grid (rescaledPmf E β C S.pmf) = E.exp (-(β * C)) := by
  rw [gridIntegral_rescaledPmf, S.normalization, mul_one]

/-- Normalization fixes the multiplicative gauge: the rescaled density has
  unit mass exactly when `C = 0`, for nonzero `β`.

  This is the card's normalization identity.  The additive zero of the
  window free energies is not determined: only the shift `C = 0` preserves
  unit total mass. -/
theorem gaugeSolution_normalized_iff (E : ExpLaw) (β C : ℝ)
    (hβ : β ≠ 0) (grid : List ℝ) (ws : List Window)
    (S : WhamSolution E β grid ws) :
    gridIntegral grid (rescaledPmf E β C S.pmf) = 1 ↔ C = 0 := by
  rw [gaugeSolution_normalization]
  constructor
  · intro h
    have harg : -(β * C) = 0 := (E.exp_eq_one_iff (-(β * C))).mp h
    have hmul : β * C = 0 := neg_eq_zero.mp harg
    exact (mul_eq_zero.mp hmul).resolve_left hβ
  · intro h
    rw [h]
    simp [E.exp_zero]

/-! ## The window normalization constant -/

/-- The normalization constant is strictly positive. -/
theorem normalizationConstant_pos (E : ExpLaw) (β f : ℝ) :
    0 < normalizationConstant E β f :=
  E.exp_pos _

/-- The normalization constant at zero is one. -/
theorem normalizationConstant_zero (E : ExpLaw) (β : ℝ) :
    normalizationConstant E β 0 = 1 := by
  simp [normalizationConstant, E.exp_zero]

/-- The normalization constant under a gauge shift carries the
  multiplicative factor `exp(-β C)`. -/
theorem normalizationConstant_gauge (E : ExpLaw) (β f C : ℝ) :
    normalizationConstant E β (f + C) =
      normalizationConstant E β f * E.exp (-(β * C)) := by
  unfold normalizationConstant
  rw [show -(β * (f + C)) = -(β * f) + -(β * C) by ring]
  rw [E.exp_add]

/-- Unpacking: a normalized WHAM solution has unit grid mass.  This makes
  the normalization field of `WhamSolution` an explicit projection. -/
theorem WhamSolution.mass_eq_one (E : ExpLaw) (β : ℝ) (grid : List ℝ)
    (ws : List Window) (S : WhamSolution E β grid ws) :
    gridIntegral grid S.pmf = 1 :=
  S.normalization

/-- Unpacking: a normalized WHAM solution satisfies the first binned WHAM
  equation at every grid point. -/
theorem WhamSolution.pmf_eq (E : ExpLaw) (β : ℝ) (grid : List ℝ)
    (ws : List Window) (S : WhamSolution E β grid ws) :
    ∀ x, x ∈ grid →
      S.pmf x = histogramSum ws x / denominator E β S.f ws x :=
  S.pmfEquation

/-- Unpacking: a normalized WHAM solution satisfies the second binned WHAM
  equation for every window. -/
theorem WhamSolution.f_eq (E : ExpLaw) (β : ℝ) (grid : List ℝ)
    (ws : List Window) (S : WhamSolution E β grid ws) :
    ∀ w, w ∈ ws →
      E.exp (-(β * S.f w.id)) =
        gridIntegral grid (fun x => E.exp (-(β * biasEnergy w x)) * S.pmf x) :=
  S.fEquation

end WHAM
