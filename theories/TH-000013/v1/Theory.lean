/-
  M1 finite-grid core for the binned WHAM estimator.

  The continuum and algorithmic statement are recorded in
  audit/theory-cards/WHAM.json.  This file defines the window data,
  bias convention, the bias-only WHAM denominator, finite-grid
  quadrature, a bias-only self-consistency structure, the normalized
  solution structure, the gauge transformation with a declared
  exponential addition law, and a finite nonconstant-`U_0` witness.

  The WHAM reweighting exponent uses the bias `w_b` only.  The simulated
  potential `U_b = U_0 + w_b` is exposed separately and has no role in
  the WHAM equations.  The witness below also computes the erroneous
  `U_0 + w` denominator so that the distinction is explicit.

  This file does not assert convergence of the WHAM iteration, a
  statistical error bound, or any chemical mechanism.

  All comments are in English.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace CompChemGenealogy.Theories.WHAM

/-- A declared exponential addition law.

The gauge covariance of the bias-only WHAM equations uses `exp_add`,
`exp_zero`, and positivity.  The injectivity field `exp_eq_one_iff` is
the additional declared law used to show that normalization fixes the
multiplicative gauge exactly.  `Real.exp` is the intended instance. -/
structure ExpLaw where
  exp : ℝ → ℝ
  exp_add : ∀ x y, exp (x + y) = exp x * exp y
  exp_zero : exp 0 = 1
  exp_pos : ∀ x, 0 < exp x
  exp_eq_one_iff : ∀ x, exp x = 1 ↔ x = 0

/-- The real exponential satisfies the declared law. -/
def realExpLaw : ExpLaw where
  exp := Real.exp
  exp_add := Real.exp_add
  exp_zero := Real.exp_zero
  exp_pos := Real.exp_pos
  exp_eq_one_iff := Real.exp_eq_one_iff

/-- One umbrella window: a harmonic bias centre, a positive force
constant, a positive sample count, and a nonnegative histogram function
on the declared grid. -/
structure Window where
  id : Nat
  center : ℝ
  forceConstant : ℝ
  count : Nat
  hForce : 0 < forceConstant
  hCount : 0 < count
  histogram : ℝ → ℝ
  histogramNonneg : ∀ x, 0 ≤ histogram x

/-- Harmonic bias energy `(1/2) k (x - x_b)^2`.  This is the bias `w_b`
that enters the WHAM reweighting exponent. -/
def biasEnergy (w : Window) (x : ℝ) : ℝ :=
  (w.forceConstant / 2) * (x - w.center) * (x - w.center)

/-- The simulated potential of a window, `U_b(x) = U_0(x) + w_b(x)`.

This is the potential under which the window data are generated.  It is
deliberately not used in the WHAM equations; those use `biasEnergy`
only. -/
def simulatedPotential (U0 : ℝ → ℝ) (w : Window) (x : ℝ) : ℝ :=
  U0 x + biasEnergy w x

/-- Sum a window-indexed function over a finite window list. -/
def sumMap (g : Window → ℝ) : List Window → ℝ
  | [] => 0
  | w :: ws => g w + sumMap g ws

/-- Numerator of the WHAM equation: the sum of window histograms at a
grid point. -/
def histogramSum (ws : List Window) (x : ℝ) : ℝ :=
  sumMap (fun w => w.histogram x) ws

/-- The histogram numerator is nonnegative when every window histogram
is nonnegative. -/
theorem histogramSum_nonneg (ws : List Window) (x : ℝ) :
    0 ≤ histogramSum ws x := by
  unfold histogramSum
  induction ws with
  | nil => simp [sumMap]
  | cons w ws ih =>
      simp only [sumMap]
      exact add_nonneg (w.histogramNonneg x) ih

/-- Denominator of the bias-only WHAM equation:
`sum_c N_c exp(-beta [w_c(x) - f_c])`.

The simulated potential `U_0 + w_c` must not be substituted here. -/
def denominator (E : ExpLaw) (β : ℝ) (f : Nat → ℝ)
    (ws : List Window) (x : ℝ) : ℝ :=
  sumMap
    (fun w => (w.count : ℝ) * E.exp (-(β * (biasEnergy w x - f w.id))))
    ws

/-- The bias-only denominator is strictly positive when all counts are
positive. -/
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

/-- Equal-weight finite-grid quadrature used to state the second WHAM
equation. -/
def gridIntegral (grid : List ℝ) (g : ℝ → ℝ) : ℝ :=
  match grid with
  | [] => 0
  | x :: xs => g x + gridIntegral xs g

/-- A constant factor pulls out of the finite-grid integral. -/
theorem gridIntegral_const_mul (grid : List ℝ) (c : ℝ) (g : ℝ → ℝ) :
    gridIntegral grid (fun x => c * g x) = c * gridIntegral grid g := by
  induction grid with
  | nil => simp [gridIntegral]
  | cons x xs ih =>
      simp only [gridIntegral, ih]
      ring

/-- A bias-only WHAM solution before the normalization condition.

The two equations are exactly the bias-only binned WHAM equations; the
simulated potential `U_0 + w_b` is absent.  This structure is the
object on which the gauge law acts. -/
structure BiasOnlySolution (E : ExpLaw) (β : ℝ) (grid : List ℝ)
    (ws : List Window) where
  pmf : ℝ → ℝ
  f : Nat → ℝ
  pmfEquation :
    ∀ x, x ∈ grid →
      pmf x = histogramSum ws x / denominator E β f ws x
  fEquation :
    ∀ w, w ∈ ws →
      E.exp (-(β * f w.id)) =
        gridIntegral grid (fun x => E.exp (-(β * biasEnergy w x)) * pmf x)
  denominatorNonzero : ∀ x, denominator E β f ws x ≠ 0

/-- A normalized finite-grid WHAM solution.

`normalization` fixes the multiplicative gauge by `sum_k p_k = 1`;
`pmfNonneg` records that the reconstructed density is a probability
density on the grid. -/
structure WhamSolution (E : ExpLaw) (β : ℝ) (grid : List ℝ)
    (ws : List Window) extends BiasOnlySolution E β grid ws where
  normalization : gridIntegral grid pmf = 1
  pmfNonneg : ∀ x, x ∈ grid → 0 ≤ pmf x

/-- Additive gauge shift of the window free energies. -/
def gaugeShift (f : Nat → ℝ) (C : ℝ) : Nat → ℝ :=
  fun i => f i + C

/-- Gauge shifts compose additively. -/
theorem gaugeShift_add (f : Nat → ℝ) (C D : ℝ) :
    gaugeShift (gaugeShift f C) D = gaugeShift f (C + D) := by
  funext i
  simp [gaugeShift, add_assoc]

/-- The density rescaling that accompanies the gauge shift of the
window free energies. -/
def rescaledPmf (E : ExpLaw) (β C : ℝ) (p : ℝ → ℝ) : ℝ → ℝ :=
  fun x => E.exp (-(β * C)) * p x

/-- The two exponential factors are inverse to each other. -/
theorem exp_mul_exp_neg (E : ExpLaw) (x : ℝ) :
    E.exp x * E.exp (-x) = 1 := by
  have h := E.exp_add x (-x)
  rw [add_neg_cancel, E.exp_zero] at h
  exact h.symm

/-- The gauge-transformed denominator.

`exp(-beta (w - (f + C))) = exp(-beta (w - f)) * exp(beta C)`, so the
whole denominator is multiplied by `exp(beta C)`. -/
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
`(exp(-beta C) p, f + C)`.  This is the pre-normalization statement. -/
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
    have hprod : E.exp (-(β * C)) * E.exp (β * C) = 1 := by
      simpa using exp_mul_exp_neg E (-(β * C))
    rw [rescaledPmf, hden, S.pmfEquation x hx]
    field_simp [hD, (E.exp_pos (β * C)).ne', (E.exp_pos (-(β * C))).ne']
    simp only [mul_assoc, mul_comm, mul_left_comm, hprod, one_mul, mul_one]
    rw [mul_comm (E.exp (β * C)) (E.exp (-(β * C))), hprod, mul_one]
  fEquation := by
    intro w hw
    have hden : rescaledPmf E β C S.pmf =
        fun x => E.exp (-(β * C)) * S.pmf x := rfl
    rw [hden]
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

/-- The gauge transformation rescales the total mass by
`exp(-beta C)`. -/
theorem gridIntegral_rescaledPmf (E : ExpLaw) (β C : ℝ) (p : ℝ → ℝ)
    (grid : List ℝ) :
    gridIntegral grid (rescaledPmf E β C p) =
      E.exp (-(β * C)) * gridIntegral grid p := by
  unfold rescaledPmf
  exact gridIntegral_const_mul grid _ p

/-- On a normalized solution the gauge-transformed total mass is exactly
`exp(-beta C)`. -/
theorem gaugeSolution_normalization (E : ExpLaw) (β C : ℝ) (grid : List ℝ)
    (ws : List Window) (S : WhamSolution E β grid ws) :
    gridIntegral grid (rescaledPmf E β C S.pmf) = E.exp (-(β * C)) := by
  rw [gridIntegral_rescaledPmf, S.normalization, mul_one]

/-- Normalization fixes the multiplicative gauge: the rescaled density
has unit mass exactly when `C = 0`, for nonzero `beta`. -/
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

/-- The normalization constant `exp(-beta f_b)` of a window. -/
def normalizationConstant (E : ExpLaw) (β f : ℝ) : ℝ :=
  E.exp (-(β * f))

/-- The normalization constant is strictly positive. -/
theorem normalizationConstant_pos (E : ExpLaw) (β f : ℝ) :
    0 < normalizationConstant E β f :=
  E.exp_pos _

/-- The normalization constant at zero is one. -/
theorem normalizationConstant_zero (E : ExpLaw) (β : ℝ) :
    normalizationConstant E β 0 = 1 := by
  simp [normalizationConstant, E.exp_zero]

/-- The normalization constant under a gauge shift carries the
multiplicative factor `exp(-beta C)`. -/
theorem normalizationConstant_gauge (E : ExpLaw) (β f C : ℝ) :
    normalizationConstant E β (f + C) =
      normalizationConstant E β f * E.exp (-(β * C)) := by
  unfold normalizationConstant
  rw [show -(β * (f + C)) = -(β * f) + -(β * C) by ring]
  rw [E.exp_add]

/-- A density is determined only up to a strictly positive
multiplicative normalization by the WHAM data.  This is the density-level
statement behind the additive PMF constant. -/
def DensityDefinedUpToNormalization (p q : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x, q x = c * p x

/-- Pointwise minimum used by the finite-grid overlap metric. -/
def pointwiseMin (a b : ℝ) : ℝ := if a ≤ b then a else b

/-- Finite-grid overlap of two normalized histograms:
`sum_k min(p_k, q_k)`.  This is a project convention, not a WHAM
definition from the primary literature. -/
def overlapMeasure (p q : ℝ → ℝ) (grid : List ℝ) : ℝ :=
  gridIntegral grid (fun x => pointwiseMin (p x) (q x))

/-- A declared overlap threshold.  The threshold is a numerical
convention, not a chemical criterion. -/
def adequateOverlap (p q : ℝ → ℝ) (grid : List ℝ) (τ : ℝ) : Prop :=
  τ ≤ overlapMeasure p q grid

/-! ## The finite nonconstant-`U_0` witness -/

/-- The bias force constant of the witness, `k = log 3 / 2`. -/
def witnessK : ℝ := Real.log 3 / 2

/-- The bias force constant is positive. -/
theorem witnessK_pos : 0 < witnessK := by
  unfold witnessK
  have h : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith

/-- First witness window, centred at `-1`. -/
def witnessW1 : Window where
  id := 1
  center := -1
  forceConstant := witnessK
  count := 35
  hForce := witnessK_pos
  hCount := by norm_num
  histogram := fun x => if x = -1 then 30 else if x = 1 then 5 else 0
  histogramNonneg := by
    intro x
    dsimp
    split_ifs <;> norm_num

/-- Second witness window, centred at `+1`. -/
def witnessW2 : Window where
  id := 2
  center := 1
  forceConstant := witnessK
  count := 35
  hForce := witnessK_pos
  hCount := by norm_num
  histogram := fun x => if x = -1 then 14 else if x = 1 then 21 else 0
  histogramNonneg := by
    intro x
    dsimp
    split_ifs <;> norm_num

/-- The two witness windows. -/
def witnessWindows : List Window := [witnessW1, witnessW2]

/-- The witness grid. -/
def witnessGrid : List ℝ := [-1, 1]

/-- The witness window free energies. -/
def witnessF : Nat → ℝ :=
  fun n => if n = 1 then Real.log (9 / 7) else if n = 2 then Real.log (9 / 5) else 0

/-- The reconstructed witness density. -/
def witnessPmf : ℝ → ℝ :=
  fun x => if x = -1 then 2 / 3 else if x = 1 then 1 / 3 else 0

/-- A nonconstant underlying potential `U_0 = (0, log 2)` on the grid. -/
def witnessU0 : ℝ → ℝ :=
  fun x => if x = 1 then Real.log 2 else 0

/-- The first bias at the left grid point is zero. -/
theorem witnessW1_bias_left : biasEnergy witnessW1 (-1) = 0 := by
  unfold biasEnergy witnessW1 witnessK
  ring

/-- The first bias at the right grid point is `log 3`. -/
theorem witnessW1_bias_right : biasEnergy witnessW1 1 = Real.log 3 := by
  unfold biasEnergy witnessW1 witnessK
  ring

/-- The second bias at the left grid point is `log 3`. -/
theorem witnessW2_bias_left : biasEnergy witnessW2 (-1) = Real.log 3 := by
  unfold biasEnergy witnessW2 witnessK
  ring

/-- The second bias at the right grid point is zero. -/
theorem witnessW2_bias_right : biasEnergy witnessW2 1 = 0 := by
  unfold biasEnergy witnessW2 witnessK
  ring

/-- The witness free energy of the first window. -/
theorem witnessF_one : witnessF 1 = Real.log (9 / 7) := by
  simp [witnessF]

/-- The witness free energy of the second window. -/
theorem witnessF_two : witnessF 2 = Real.log (9 / 5) := by
  simp [witnessF]

/-- The witness free energy applied to the first window id. -/
theorem witnessF_w1 : witnessF witnessW1.id = Real.log (9 / 7) := by
  simp [witnessF, witnessW1]

/-- The witness free energy applied to the second window id. -/
theorem witnessF_w2 : witnessF witnessW2.id = Real.log (9 / 5) := by
  simp [witnessF, witnessW2]

/-- The bias-only denominator at the left grid point is 66. -/
theorem witness_denominator_left :
    denominator realExpLaw 1 witnessF witnessWindows (-1) = 66 := by
  simp only [denominator, witnessWindows, sumMap, realExpLaw]
  rw [witnessW1_bias_left, witnessW2_bias_left, witnessF_w1, witnessF_w2]
  norm_num [witnessW1, witnessW2]
  simp [Real.exp_sub, Real.exp_log]
  norm_num

/-- The bias-only denominator at the right grid point is 78. -/
theorem witness_denominator_right :
    denominator realExpLaw 1 witnessF witnessWindows 1 = 78 := by
  simp only [denominator, witnessWindows, sumMap, realExpLaw]
  rw [witnessW1_bias_right, witnessW2_bias_right, witnessF_w1, witnessF_w2]
  norm_num [witnessW1, witnessW2]
  simp [Real.exp_sub, Real.exp_log]
  norm_num

/-- The bias-only denominator at the left grid point for the literal
two-element window list. -/
theorem witness_denominator_left_list :
    denominator realExpLaw 1 witnessF [witnessW1, witnessW2] (-1) = 66 := by
  simpa [witnessWindows] using witness_denominator_left

/-- The bias-only denominator at the right grid point for the literal
two-element window list. -/
theorem witness_denominator_right_list :
    denominator realExpLaw 1 witnessF [witnessW1, witnessW2] 1 = 78 := by
  simpa [witnessWindows] using witness_denominator_right

/-- The erroneous `U_0 + w` denominator at the right grid point is 39,
not 78.  Substituting the simulated potential into the WHAM exponent
multiplies one bin by a nonconstant factor. -/
theorem witness_smuggled_denominator_right :
    (sumMap
      (fun w => (w.count : ℝ) *
        Real.exp (-(1 * (witnessU0 1 + biasEnergy w 1 - witnessF w.id))))
      witnessWindows) = 39 := by
  simp only [witnessWindows, sumMap, witnessU0]
  rw [witnessW1_bias_right, witnessW2_bias_right, witnessF_w1, witnessF_w2]
  norm_num [witnessW1, witnessW2]
  simp [Real.exp_sub, Real.exp_add, Real.exp_log]
  norm_num

/-- The bias-only and smuggled denominators differ at the same grid
point. -/
theorem witness_biasOnly_ne_smuggled :
    denominator realExpLaw 1 witnessF witnessWindows 1 ≠
      (sumMap
        (fun w => (w.count : ℝ) *
          Real.exp (-(1 * (witnessU0 1 + biasEnergy w 1 - witnessF w.id))))
        witnessWindows) := by
  rw [witness_denominator_right, witness_smuggled_denominator_right]
  norm_num

/-- The first-window second WHAM equation at the witness values. -/
theorem witness_fEquation_one :
    Real.exp (-(1 * witnessF 1)) =
      gridIntegral witnessGrid
        (fun x => Real.exp (-(1 * biasEnergy witnessW1 x)) * witnessPmf x) := by
  rw [witnessF_one]
  simp [gridIntegral, witnessGrid, witnessPmf, witnessW1_bias_left,
    witnessW1_bias_right, Real.exp_neg, Real.exp_log]
  norm_num

/-- The second-window second WHAM equation at the witness values. -/
theorem witness_fEquation_two :
    Real.exp (-(1 * witnessF 2)) =
      gridIntegral witnessGrid
        (fun x => Real.exp (-(1 * biasEnergy witnessW2 x)) * witnessPmf x) := by
  rw [witnessF_two]
  simp [gridIntegral, witnessGrid, witnessPmf, witnessW2_bias_left,
    witnessW2_bias_right, Real.exp_neg, Real.exp_log]
  norm_num

/-- The first-window first WHAM equation at the left grid point. -/
theorem witness_pmfEquation_left :
    witnessPmf (-1) = histogramSum witnessWindows (-1) /
      denominator realExpLaw 1 witnessF witnessWindows (-1) := by
  simp only [histogramSum, sumMap, witnessWindows, witnessPmf]
  rw [witness_denominator_left_list]
  norm_num [witnessW1, witnessW2]

/-- The first-window first WHAM equation at the right grid point. -/
theorem witness_pmfEquation_right :
    witnessPmf 1 = histogramSum witnessWindows 1 /
      denominator realExpLaw 1 witnessF witnessWindows 1 := by
  simp only [histogramSum, sumMap, witnessWindows, witnessPmf]
  rw [witness_denominator_right_list]
  norm_num [witnessW1, witnessW2]

/-- The witness satisfies the normalized finite-grid WHAM structure.
This is an explicit finite witness, not a convergence theorem. -/
def witnessSolution : WhamSolution realExpLaw 1 witnessGrid witnessWindows where
  pmf := witnessPmf
  f := witnessF
  pmfEquation := by
    intro x hx
    simp only [witnessGrid, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact witness_pmfEquation_left
    · exact witness_pmfEquation_right
  fEquation := by
    intro w hw
    simp only [witnessWindows, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact witness_fEquation_one
    · exact witness_fEquation_two
  denominatorNonzero := fun x =>
    denominator_ne_zero realExpLaw 1 witnessF witnessWindows (by simp [witnessWindows]) x
  normalization := by
    simp [gridIntegral, witnessGrid, witnessPmf]
    norm_num
  pmfNonneg := by
    intro x hx
    simp only [witnessGrid, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> norm_num [witnessPmf]

/-- The normalized witness solution has total mass one. -/
theorem witnessSolution_normalization :
    gridIntegral witnessGrid witnessSolution.pmf = 1 :=
  witnessSolution.normalization

end CompChemGenealogy.Theories.WHAM
