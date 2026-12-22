import ChemLean.Kernel.Dimensions
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace AGamow

open ChemLean.Kernel

/-- Gamow α-decay Coulomb-barrier parameters, tagged with their SI dimensions and
    carried as coherent-SI numerical values.

* `mu`: reduced mass μ of the α–daughter relative motion (SI: kg);
* `kappa`: Coulomb strength `κ = 2 Z_d e² / (4 π ε₀)` (SI: J·m);
* `hbar`: reduced Planck constant `ħ` (SI: J·s);
* `energy`: positive decay energy `E` (SI: J);
* `innerRadius`: inner turning radius `R` (SI: m), strictly below the outer turning radius `κ / E`.

The structure fields `mu_pos`, …, `radius_lt_turning` make every hypothesis needed by the
WKB computation explicit; no physical assumption is hidden. -/
structure GamowParams where
  mu : Quantity Dimension.mass
  kappa : Quantity (Dimension.energy + Dimension.length)
  hbar : Quantity Dimension.action
  energy : Quantity Dimension.energy
  innerRadius : Quantity Dimension.length
  mu_pos : 0 < mu.val
  kappa_pos : 0 < kappa.val
  hbar_pos : 0 < hbar.val
  energy_pos : 0 < energy.val
  radius_pos : 0 < innerRadius.val
  radius_lt_turning : innerRadius.val < kappa.val / energy.val

namespace GamowParams

/-- Outer turning radius `b = κ / E` (SI: m). -/
noncomputable def outerRadius (p : GamowParams) : ℝ := p.kappa.val / p.energy.val

/-- Barrier aspect ratio `δ = R / b`. -/
noncomputable def delta (p : GamowParams) : ℝ := p.innerRadius.val / p.outerRadius

theorem outerRadius_pos (p : GamowParams) : 0 < p.outerRadius :=
  div_pos p.kappa_pos p.energy_pos

theorem delta_pos (p : GamowParams) : 0 < p.delta :=
  div_pos p.radius_pos p.outerRadius_pos

theorem delta_eq (p : GamowParams) :
    p.delta = p.innerRadius.val / (p.kappa.val / p.energy.val) := rfl

theorem delta_lt_one (p : GamowParams) : p.delta < 1 :=
  (div_lt_one p.outerRadius_pos).mpr p.radius_lt_turning

theorem delta_mem_Ioo (p : GamowParams) : p.delta ∈ Set.Ioo 0 1 :=
  ⟨p.delta_pos, p.delta_lt_one⟩

end GamowParams

/-- Coulomb barrier `V(r) = κ / r` between the two turning radii. -/
noncomputable def coulombPotential (kappa r : ℝ) : ℝ := kappa / r

/-- Radial s-wave tunnelling integrand `√(κ / r − E)`. -/
noncomputable def barrierIntegrand (kappa E r : ℝ) : ℝ := Real.sqrt (kappa / r - E)

/-- Gamow action `G = √(2μ) / ħ ∫_R^{κ/E} √(κ/r − E) dr`. -/
noncomputable def gamowAction (p : GamowParams) : ℝ :=
  Real.sqrt (2 * p.mu.val) / p.hbar.val *
    ∫ r in p.innerRadius.val..p.outerRadius, barrierIntegrand p.kappa.val p.energy.val r

/-- Dimensionless barrier shape factor `arccos √δ − √(δ (1 − δ))`. -/
noncomputable def gamowBracket (delta : ℝ) : ℝ :=
  Real.arccos (Real.sqrt delta) - Real.sqrt (delta * (1 - delta))

/-- Gamow characteristic energy `E_G = 2 π² μ κ² / ħ²` (SI: J). -/
noncomputable def gamowEG (p : GamowParams) : ℝ :=
  2 * Real.pi ^ 2 * p.mu.val * p.kappa.val ^ 2 / p.hbar.val ^ 2

/-- Closed-form WKB exponent factor `(κ / ħ) √(2μ / E) · bracket δ`. -/
noncomputable def gamowExponent (p : GamowParams) (delta : ℝ) : ℝ :=
  (p.kappa.val / p.hbar.val) * Real.sqrt (2 * p.mu.val / p.energy.val) * gamowBracket delta

/-- WKB leading-exponent ledger: the model assumption `−ln T ≃ 2 G` rendered as the explicit
    relation `-log T δ = 2 * G δ` for every aspect ratio `δ ∈ (0, 1)`.
    It is a *leading-exponent* statement, not an exact transmission law. -/
def WKBExponentModel (p : GamowParams) (T : ℝ → ℝ) : Prop :=
  ∀ delta ∈ Set.Ioo 0 1, -Real.log (T delta) = 2 * gamowExponent p delta

end AGamow
