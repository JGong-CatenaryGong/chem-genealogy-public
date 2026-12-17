/-
  Proofs/LeftInterface.lean — interface copy of theory TH-000013
  theory_no: TH-000013
  version: 3
  submission_id: sub_fe3e2e5e862a35a02febb5c9
  Namespace: WHAM
  Content copied verbatim from the accepted formalization
  (Definitions, Proofs/Core, Proofs/Witness, Statements, Theory);
  declaration names and signatures are unchanged.  Only the local module
  `import` lines were replaced by a single top-of-file import block.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- ===== source: Definitions.lean ===== -/
/-
  Theory TH-000013 — Weighted Histogram Analysis Method (WHAM)
  (加权直方图分析方法)

  Definitions module: the declared finite-grid WHAM model.

  The theory card declares a finite grid, a finite list of biased windows,
  an exponential law `ExpLaw`, a nonzero inverse temperature `β`, and a
  normalized WHAM solution `S` whose window free-energy offsets are shifted
  by an additive constant `C`.  This file introduces exactly those objects,
  following the vendor source `Theories/WHAM/Core.lean` that the card's
  statement is sourced from:

  * `ExpLaw` — a declared exponential law with the addition law, `exp 0 = 1`,
    positivity, and the injectivity property `exp x = 1 ↔ x = 0`.
  * `Window` — one umbrella window: a harmonic bias centre, a positive force
    constant, a positive sample count, and a nonnegative histogram.
  * `biasEnergy` — the harmonic bias `w_b(x)` that enters the WHAM exponent.
  * `sumMap`, `histogramSum`, `denominator`, `gridIntegral` — the finite
    sums of the binned WHAM equations.
  * `BiasOnlySolution` — the bias-only binned WHAM equations, before
    normalization.
  * `WhamSolution` — a normalized finite-grid WHAM solution.
  * `gaugeShift`, `rescaledPmf` — the additive gauge shift of the window
    offsets and the accompanying rescaling of the reconstructed density.

  Scope note: this file does not assert convergence of the WHAM iteration,
  a statistical error bound, or any chemical mechanism.
-/

noncomputable section

namespace WHAM

/-- A declared exponential law.

  The card names `ExpLaw` and states positivity and `exp x = 1 ↔ x = 0`.
  The structure also records the addition law and `exp 0 = 1`, which are
  part of the declared law in the vendor source; `exp_add` is used only by
  the auxiliary gauge-covariance result, and the main normalization theorem
  uses only `exp_zero` and `exp_eq_one_iff`.  `Real.exp` is the intended
  instance (`realExpLaw`). -/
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

/-- One umbrella window: a harmonic bias centre, a positive force constant,
  a positive sample count, and a nonnegative histogram function on the
  declared grid. -/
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

/-- Sum a window-indexed function over a finite window list. -/
def sumMap (g : Window → ℝ) : List Window → ℝ
  | [] => 0
  | w :: ws => g w + sumMap g ws

/-- Numerator of the WHAM equation: the sum of window histograms at a
  grid point. -/
def histogramSum (ws : List Window) (x : ℝ) : ℝ :=
  sumMap (fun w => w.histogram x) ws

/-- Denominator of the bias-only WHAM equation:
  `∑_c N_c exp(-β [w_c(x) - f_c])`.

  The simulated potential `U_0 + w_c` must not be substituted here; the
  WHAM equations use the bias `w_c` only. -/
def denominator (E : ExpLaw) (β : ℝ) (f : Nat → ℝ)
    (ws : List Window) (x : ℝ) : ℝ :=
  sumMap
    (fun w => (w.count : ℝ) * E.exp (-(β * (biasEnergy w x - f w.id))))
    ws

/-- Equal-weight finite-grid quadrature used to state the second WHAM
  equation. -/
def gridIntegral (grid : List ℝ) (g : ℝ → ℝ) : ℝ :=
  match grid with
  | [] => 0
  | x :: xs => g x + gridIntegral xs g

/-- A bias-only WHAM solution before the normalization condition.

  The two equations are the bias-only binned WHAM equations; the simulated
  potential `U_0 + w_b` is absent.  This structure is the object on which
  the additive gauge law acts. -/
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

  `normalization` fixes the multiplicative gauge by `∑_k p_k = 1`;
  `pmfNonneg` records that the reconstructed density is a probability
  density on the grid. -/
structure WhamSolution (E : ExpLaw) (β : ℝ) (grid : List ℝ)
    (ws : List Window) extends BiasOnlySolution E β grid ws where
  normalization : gridIntegral grid pmf = 1
  pmfNonneg : ∀ x, x ∈ grid → 0 ≤ pmf x

/-- Additive gauge shift of the window free-energy offsets. -/
def gaugeShift (f : Nat → ℝ) (C : ℝ) : Nat → ℝ :=
  fun i => f i + C

/-- The density rescaling that accompanies the gauge shift of the window
  free-energy offsets: multiply the probability density by `exp(-β C)`. -/
def rescaledPmf (E : ExpLaw) (β C : ℝ) (p : ℝ → ℝ) : ℝ → ℝ :=
  fun x => E.exp (-(β * C)) * p x

/-- The normalization constant `exp(-β f_b)` of a window. -/
def normalizationConstant (E : ExpLaw) (β f : ℝ) : ℝ :=
  E.exp (-(β * f))

end WHAM

/- ===== source: Proofs/Core.lean ===== -/
/-
  Theory TH-000013 — Weighted Histogram Analysis Method (WHAM)
  (加权直方图分析方法)

  Core proof module: exponential and finite-sum algebra, positivity of the
  bias-only WHAM denominator, gauge covariance of the binned WHAM
  equations, and the normalization identity that fixes the additive gauge.

  Everything here is algebraic.  No convergence of the WHAM iteration and
  no statistical error bound is claimed.
-/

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

/- ===== source: Proofs/Witness.lean ===== -/
/-
  Theory TH-000013 — Weighted Histogram Analysis Method (WHAM)
  (加权直方图分析方法)

  Witness module: a concrete two-window, two-point normalized WHAM
  solution.  It shows that the structure `WhamSolution` is inhabited by a
  nonconstant probability density, so the normalization theorem is not
  vacuous.  This is an explicit finite witness, not a convergence theorem.

  Grid `[-1, 1]`, windows centred at `-1` and `+1` with equal force
  constant `log 3 / 2`, both with sample count `35`.  The reconstructed
  density is `(2/3, 1/3)` and the window offsets are `log (9/7)` and
  `log (9/5)`.  The two bias-only denominators are `66` and `78`.
-/

noncomputable section

namespace WHAM

/-! ## Witness data -/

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
    split_ifs <;> norm_num

/-- The two witness windows. -/
def witnessWindows : List Window := [witnessW1, witnessW2]

/-- The witness grid. -/
def witnessGrid : List ℝ := [-1, 1]

/-- The witness window free-energy offsets. -/
def witnessF : Nat → ℝ :=
  fun n => if n = 1 then Real.log (9 / 7) else if n = 2 then Real.log (9 / 5) else 0

/-- The reconstructed witness density. -/
def witnessPmf : ℝ → ℝ :=
  fun x => if x = -1 then 2 / 3 else if x = 1 then 1 / 3 else 0

/-! ## Bias values -/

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

/-- The witness offset of the first window. -/
theorem witnessF_one : witnessF 1 = Real.log (9 / 7) := by
  simp [witnessF]

/-- The witness offset of the second window. -/
theorem witnessF_two : witnessF 2 = Real.log (9 / 5) := by
  simp [witnessF]

/-- The witness offset applied to the first window id. -/
theorem witnessF_w1 : witnessF witnessW1.id = Real.log (9 / 7) := by
  simp [witnessF, witnessW1]

/-- The witness offset applied to the second window id. -/
theorem witnessF_w2 : witnessF witnessW2.id = Real.log (9 / 5) := by
  simp [witnessF, witnessW2]

/-! ## The binned WHAM equations at the witness values -/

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

/-- The first WHAM equation at the left grid point. -/
theorem witness_pmfEquation_left :
    witnessPmf (-1) = histogramSum witnessWindows (-1) /
      denominator realExpLaw 1 witnessF witnessWindows (-1) := by
  simp only [histogramSum, sumMap, witnessWindows, witnessPmf]
  rw [witness_denominator_left_list]
  norm_num [witnessW1, witnessW2]

/-- The first WHAM equation at the right grid point. -/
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

/-- The witness density is not constant on the grid. -/
theorem witnessPmf_not_constant :
    witnessPmf (-1) ≠ witnessPmf 1 := by
  norm_num [witnessPmf]

/-! ## Non-vacuity of the gauge statement -/

/-- At `C = 0` the rescaled witness density still has unit mass. -/
theorem witness_gauge_zero_mass :
    gridIntegral witnessGrid
      (rescaledPmf realExpLaw 1 0 witnessSolution.pmf) = 1 := by
  change gridIntegral witnessGrid
    (rescaledPmf realExpLaw 1 0 witnessPmf) = 1
  simp [rescaledPmf, realExpLaw, gridIntegral, witnessGrid, witnessPmf]
  norm_num

/-- At `C = 1` the rescaled witness density has mass `exp (-1) ≠ 1`. -/
theorem witness_gauge_one_mass_ne_one :
    gridIntegral witnessGrid
      (rescaledPmf realExpLaw 1 1 witnessSolution.pmf) ≠ 1 := by
  change gridIntegral witnessGrid
    (rescaledPmf realExpLaw 1 1 witnessPmf) ≠ 1
  have hmass :
      gridIntegral witnessGrid (rescaledPmf realExpLaw 1 1 witnessPmf) =
        Real.exp (-1) := by
    simp [rescaledPmf, realExpLaw, gridIntegral, witnessGrid, witnessPmf]
    norm_num
    ring
  rw [hmass]
  intro h
  have harg : (-1 : ℝ) = 0 := (Real.exp_eq_one_iff (-1)).mp h
  norm_num at harg

end WHAM

/- ===== source: Statements.lean ===== -/
/-
  Theory TH-000013 — Weighted Histogram Analysis Method (WHAM)
  (加权直方图分析方法)

  Statements module: the card-level normalization identity and its
  immediate gauge corollaries.

  Theory Card (statement_en): For a finite grid, a finite list of biased
  windows, an exponential law `ExpLaw` satisfying positivity and
  `exp x = 1 ↔ x = 0`, `β ≠ 0`, and a normalized WHAM solution `S` with
  offsets `C`, multiplying the probability density by `exp (-β C)` leaves
  total mass one if and only if `C = 0`.  Thus normalization determines the
  additive gauge of the WHAM free energies but not their absolute zero.

  The primary declaration is `gauge_rescaled_normalized_iff`.  The other
  results record the exact mass rescaling, the additive composition of
  gauge shifts, and the fact that a gauge-shifted bias-only solution exists
  for every `C` (so the additive zero is not fixed).
-/

set_option maxHeartbeats 800000

noncomputable section

namespace WHAM

/-- The gauge transformation rescales the total mass of a normalized WHAM
  solution by exactly `exp (-β C)`. -/
theorem gauge_rescaled_mass (E : ExpLaw) (β C : ℝ) (grid : List ℝ)
    (ws : List Window) (S : WhamSolution E β grid ws) :
    gridIntegral grid (rescaledPmf E β C S.pmf) = E.exp (-(β * C)) :=
  gaugeSolution_normalization E β C grid ws S

/-- Normalization fixes the additive gauge: for a normalized WHAM solution
  and `β ≠ 0`, the density rescaled by `exp (-β C)` has unit total mass if
  and only if `C = 0`.

  This is the card's normalization identity.  It shows that the
  normalization condition fixes the additive constant of the window free
  energies but not their absolute zero. -/
theorem gauge_rescaled_normalized_iff (E : ExpLaw) (β C : ℝ)
    (hβ : β ≠ 0) (grid : List ℝ) (ws : List Window)
    (S : WhamSolution E β grid ws) :
    gridIntegral grid (rescaledPmf E β C S.pmf) = 1 ↔ C = 0 :=
  gaugeSolution_normalized_iff E β C hβ grid ws S

/-- Additive gauge shifts of the window offsets compose additively. -/
theorem gauge_offset_add (f : Nat → ℝ) (C D : ℝ) :
    gaugeShift (gaugeShift f C) D = gaugeShift f (C + D) :=
  gaugeShift_add f C D

/-- The bias-only denominator scales by `exp (β C)` under the gauge shift
  `f ↦ f + C`. -/
theorem gauge_denominator_scales (E : ExpLaw) (β C : ℝ) (f : Nat → ℝ)
    (ws : List Window) (x : ℝ) :
    denominator E β (gaugeShift f C) ws x =
      E.exp (β * C) * denominator E β f ws x :=
  denominator_gauge E β C f ws x

/-- Every additive gauge shift of a bias-only WHAM solution is again a
  bias-only WHAM solution, with density rescaled by `exp (-β C)` and
  offsets shifted by `C`.  Hence the additive zero of the window free
  energies is not fixed by the self-consistent equations alone. -/
theorem gauge_shift_preserves_wham_equations (E : ExpLaw) (β C : ℝ)
    (grid : List ℝ) (ws : List Window) (S : BiasOnlySolution E β grid ws) :
    ∃ S' : BiasOnlySolution E β grid ws,
      S'.pmf = rescaledPmf E β C S.pmf ∧ S'.f = gaugeShift S.f C :=
  ⟨gaugeSolution E β C grid ws S, rfl, rfl⟩

end WHAM

/- ===== source: Theory.lean ===== -/
/-
  Theory TH-000013 — Weighted Histogram Analysis Method (WHAM)
  (加权直方图分析方法)

  Root module of the formalization artifact.

  Theory Card (statement_en): For a finite grid, a finite list of biased
  windows, an exponential law `ExpLaw` satisfying positivity and
  `exp x = 1 ↔ x = 0`, `β ≠ 0`, and a normalized WHAM solution `S` with
  offsets `C`, multiplying the probability density by `exp (-β C)` leaves
  total mass one if and only if `C = 0`.  Thus normalization determines the
  additive gauge of the WHAM free energies but not their absolute zero.

  Scope: the card declares no formal premises.  The artifact formalizes
  the finite-grid bias-only WHAM model declared in the card's source
  (`Theories/WHAM/Core.lean`): harmonic windows with positive counts and
  nonnegative histograms, the bias-only binned self-consistent equations,
  a normalized solution, and the additive gauge shift.  The main theorem
  is the algebraic normalization identity.  It is not a proof that the
  self-consistent iteration converges for every data set, and it asserts
  no chemical mechanism, statistical error bound, or free-energy
  reconstruction quality.

  Module layout:
  * `Definitions` — `ExpLaw`, `realExpLaw`, `Window`, `biasEnergy`,
    `sumMap`, `histogramSum`, `denominator`, `gridIntegral`,
    `BiasOnlySolution`, `WhamSolution`, `gaugeShift`, `rescaledPmf`,
    `normalizationConstant`.
  * `Proofs/Core` — finite-sum algebra, denominator positivity, exponential
    identities, gauge covariance, and the normalization iff.
  * `Proofs/Witness` — a concrete two-window, two-point normalized WHAM
    solution with nonconstant density and the gauge mass checks.
  * `Statements` — the card-level normalization identity and immediate
    gauge corollaries.
-/
