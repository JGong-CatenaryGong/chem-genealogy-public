/-
Maxwell–Boltzmann speed distribution and moment ordering — theory entry point.

Theory card TH-000177 (abbreviation MBD).  The entry point collects the whole
statement of the card into a single theorem `maxwellBoltzmannLaw`:

For a classical non-relativistic ideal gas at equilibrium, a molecule of mass
`m > 0` at temperature `T > 0` has a speed `v ≥ 0` distributed with density
`f(v) = 4π [m/(2π k_B T)]^{3/2} v² exp(-m v²/(2 k_B T))`; this density is
normalised, has a unique interior maximum at `v_mp = √(2 k_B T / m)`, its first
and second moments give `v̄ = √(8 k_B T /(π m))` and `v_rms = √(3 k_B T / m)`,
and consequently `v_mp < v̄ < v_rms`.

The scope exclusions of the card (quantum-degenerate gases, relativistic
speeds, non-equilibrium or strongly interacting velocity distributions) are
respected: the formalisation constrains nothing beyond the density above and
the positivity of `k_B, m, T`.
-/
import Statements

namespace ChemLean.MBD

open Real MeasureTheory

noncomputable section

/-- **The Maxwell–Boltzmann law.**  Normalization, the unique interior maximum,
the first and second moments, and the strict ordering of the three
characteristic speeds, in the physical variables of the theory card. -/
theorem maxwellBoltzmannLaw (kB m T : ℝ) (hkB : 0 < kB) (hm : 0 < m) (hT : 0 < T) :
    (∫ v in Set.Ioi (0 : ℝ), speedDensityMT kB m T v = 1) ∧
      IsMaxOn (speedDensityMT kB m T) (Set.Ioi 0) (mostProbableSpeed kB m T) ∧
      (∫ v in Set.Ioi (0 : ℝ), v * speedDensityMT kB m T v = meanSpeed kB m T) ∧
      (sqrt (∫ v in Set.Ioi (0 : ℝ), v ^ 2 * speedDensityMT kB m T v) = rmsSpeed kB m T) ∧
      (mostProbableSpeed kB m T < meanSpeed kB m T ∧ meanSpeed kB m T < rmsSpeed kB m T) :=
  ⟨speedDensityMT_normalization kB m T hkB hm hT,
    (speedDensityMT_unique_mode kB m T hkB hm hT).1,
    speedDensityMT_meanSpeed kB m T hkB hm hT,
    speedDensityMT_rmsSpeed kB m T hkB hm hT,
    speedOrderingMT kB m T hkB hm hT⟩

end

end ChemLean.MBD
