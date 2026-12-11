/-
# Binary regular solution: mixing free energy and critical mixing point

**Theory `TH-000180` (`REGSOL`).**  For one mole of a binary regular solution at
temperature `T > 0` the molar Gibbs energy of mixing is

`g(x,T) = R T (x log x + (1 - x) log (1 - x)) + W x (1 - x)`   [J mol⁻¹],

with `x ∈ (0,1)` the mole fraction of one component, `R > 0` the gas constant
taken from the shared kernel record `ChemLean.Kernel.PhysicalConstants`, and `W`
a composition- and temperature-independent interaction parameter in the same
units.  Writing primes for composition derivatives, the theory proves:

1. `g''(x,T) = RT/(x(1-x)) - 2W` (`curvature_formula`).
2. `4RT - 2W` is the minimum of `g''` over composition, attained exactly at the
   critical composition `x_c = 1/2`
   (`curvature_min_at_critical_composition`, `curvature_strict_min_at_critical_composition`).
3. For `W > 0` the upper critical temperature is `T_c = W/(2R)`, in the exact
   sense that `g''(1/2,T) = 0 ↔ T = T_c` (`critical_temperature_exact`).
4. For `T > T_c` the curvature is positive at every composition, equivalently
   `T > T_c`; in that regime `g` is strictly convex in composition
   (`curvature_pos_iff_above_critical`, `strictConvex_of_above_critical`).
5. For `0 < T < T_c` the two spinodal compositions
   `x_± = (1 ± sqrt(1 - T/T_c))/2` satisfy `g'' = 0`, lie in `(0,1)`, and are
   symmetric about `1/2` (`spinodal_pair`).
6. For `W ≤ 0` the curvature is positive at every composition and every positive
   temperature, so no upper critical demixing point exists
   (`no_spinodal_of_nonpositive_interaction`).

## What is *not* claimed

The model assumes random mixing, ideal configurational entropy, a
composition- and temperature-independent `W`, and comparable molecular sizes.
It is not the Flory–Huggins polymer entropy model, and it supplies neither the
common-tangent binodal construction nor asymmetric phase diagrams.

Primary declaration: `ChemLean.REGSOL.curvature_formula`.
-/
import Statements

namespace ChemLean.REGSOL

noncomputable section

open ChemLean.Kernel

/-- Assembly of the theory card: the curvature formula together with the four
critical-point statements, under the single hypothesis `W > 0` and `T > 0`. -/
theorem main (M : Model) (hW : 0 < M.W) (T : ℝ) (hT : 0 < T) :
    (HasPositiveCurvature M T ↔ criticalTemperature M < T) ∧
      (criticalTemperature M < T → StrictlyConvexMixing M T) ∧
        (T < criticalTemperature M →
          IsSpinodalComposition M T (spinodalUpper M T) ∧
            IsSpinodalComposition M T (spinodalLower M T) ∧
              spinodalLower M T + spinodalUpper M T = 1) ∧
          (T < criticalTemperature M → curvature M T criticalComposition < 0) :=
  ⟨curvature_pos_iff_above_critical M hW T,
   fun h => strictConvex_of_above_critical M hW h,
   fun h => spinodal_pair M hW hT h,
   fun h => curvature_neg_at_critical_composition_below M hW hT h⟩

/-- The same assembly for non-positive interaction parameters: no spinodal
composition exists at any positive temperature. -/
theorem main_nonpositive (M : Model) (hW : M.W ≤ 0) (T : ℝ) (hT : 0 < T) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < curvature M T x) ∧
      ¬ ∃ x ∈ Set.Ioo (0 : ℝ) 1, curvature M T x = 0 :=
  ⟨fun _ hx => curvature_pos_of_nonpos_interaction M hW hT hx,
   no_spinodal_of_nonpositive_interaction M hW T hT⟩

end

end ChemLean.REGSOL
