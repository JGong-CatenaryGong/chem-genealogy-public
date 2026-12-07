import ChemLean.Kernel.Kinetics

namespace MarcusET

noncomputable def barrier (L x : ℝ) : ℝ := (L - x)^2 / (4 * L)

noncomputable def rateLaw (kB T A L : ℝ) : ChemLean.Kernel.RateLaw where
  rate x := A * Real.exp (-(barrier L x) / (kB * T))
  convention := ⟨"k(x)", "1/time", "x is the driving-force energy per event"⟩

end MarcusET
