import Definitions

namespace GHelm
open ChemLean.Kernel

theorem gibbs_helmholtz {N : Type*} (z : ThermoState) (n : N)
    (G F : ℝ → N → ℝ → ℝ) (pot : ThermodynamicPotentials z)
    (g_value : temperatureSlice G z.P n z.T = z.G)
    (f_value : temperatureSlice F z.V n z.T = z.A)
    (g_slope : HasDerivAt (temperatureSlice G z.P n) (-z.S) z.T)
    (f_slope : HasDerivAt (temperatureSlice F z.V n) (-z.S) z.T) :
    let g := temperatureSlice G z.P n
    let f := temperatureSlice F z.V n
    z.H = g z.T - z.T * deriv g z.T ∧
    HasDerivAt (fun t => g t / t) (-z.H / z.T^2) z.T ∧
    z.U = f z.T - z.T * deriv f z.T ∧
    HasDerivAt (fun t => f t / t) (-z.U / z.T^2) z.T := by
  dsimp only
  have hG : z.H = temperatureSlice G z.P n z.T - z.T * (-z.S) := by
    rw [g_value, pot.gibbs_def]
    ring
  have hF : z.U = temperatureSlice F z.V n z.T - z.T * (-z.S) := by
    rw [f_value, pot.helmholtz_def]
    ring
  exact ⟨g_slope.deriv.symm ▸ hG, quotient_relation z.T_pos.ne' g_slope hG,
    f_slope.deriv.symm ▸ hF, quotient_relation z.T_pos.ne' f_slope hF⟩

end GHelm
