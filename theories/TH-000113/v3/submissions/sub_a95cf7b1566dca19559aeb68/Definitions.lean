import ChemLean.Kernel.Thermo
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

namespace STAB
open ChemLean.Kernel
noncomputable def cv (z : ThermoState) (S : ℝ → ℝ → ℝ) : ℝ :=
  z.T * deriv (fun t => S t z.V) z.T

noncomputable def kappa (z : ThermoState) (vol : ℝ → ℝ → ℝ) : ℝ :=
  -deriv (vol z.T) z.P / z.V

noncomputable def alpha (z : ThermoState) (vol : ℝ → ℝ → ℝ) : ℝ :=
  deriv (fun t => vol t z.P) z.T / z.V

end STAB
