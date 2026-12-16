import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Structural identifiability of an ordered two-exponential fluorescence decay:
definitions (TH-000233, DECAYID)

The ideal time-resolved fluorescence trace is modelled as the sum of two real
exponentials,
$$I(t) = a_f e^{-\lambda_f t} + a_s e^{-\lambda_s t}, \qquad t \ge 0,$$
with positive amplitudes and ordered positive rates `\lambda_f > \lambda_s > 0`.
The record `TwoExp` stores the ordered parameters `(a_f, a_s, \lambda_f, \lambda_s)`;
`trace` is the ideal noiseless signal; `Admissible` collects the positivity and
strict ordering hypotheses; `slowEnvelope` is the scaled signal
`e^{\lambda_s t} I(t)` whose limit identifies the slow amplitude; and
`fastResidual` is the residual after subtracting the slow component.

The physical intensity convention reuses the shared kernel record
`ChemLean.Kernel.QuantityConvention`.  Time is measured in seconds, rates in
inverse seconds, and the ideal intensity in arbitrary intensity units; no
thermodynamic standard state is used.
-/

namespace DECAYID

open Filter
open scoped Topology

noncomputable section

/-- Ordered parameters of a two-exponential decay: fast amplitude `af`, slow
amplitude `as`, fast rate `lf`, and slow rate `ls`. -/
@[ext]
structure TwoExp where
  af : ℝ
  as : ℝ
  lf : ℝ
  ls : ℝ

/-- Unit and reference-state convention for the ideal fluorescence signal `I(t)`.
It reuses the shared kernel `QuantityConvention` record. -/
def intensityConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "I(t)"
  unit := "arbitrary intensity units"
  reference := "t = 0 at excitation; ideal noiseless delta-pulse response"

/-- The ideal two-exponential trace
`I(t) = af * exp(-lf * t) + as * exp(-ls * t)` for `t >= 0`. -/
def trace (p : TwoExp) (t : ℝ) : ℝ :=
  p.af * Real.exp (-(p.lf * t)) + p.as * Real.exp (-(p.ls * t))

/-- The parameter domain of the card: positive amplitudes and strictly ordered
positive rates `lf > ls > 0`. -/
def Admissible (p : TwoExp) : Prop :=
  0 < p.af ∧ 0 < p.as ∧ 0 < p.ls ∧ p.ls < p.lf

/-- The slow-envelope signal `exp(ls * t) * I(t)`. -/
def slowEnvelope (p : TwoExp) (t : ℝ) : ℝ :=
  Real.exp (p.ls * t) * trace p t

/-- The residual obtained after subtracting the slow component. -/
def fastResidual (p : TwoExp) (t : ℝ) : ℝ :=
  trace p t - p.as * Real.exp (-(p.ls * t))

/-- The ordered parameter tuple `(af, as, lf, ls)` singled out by the card. -/
def paramTuple (p : TwoExp) : ℝ × ℝ × ℝ × ℝ :=
  (p.af, p.as, p.lf, p.ls)

end

end DECAYID
