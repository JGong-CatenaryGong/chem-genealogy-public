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
import Mathlib.Analysis.SpecialFunctions.Exp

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
