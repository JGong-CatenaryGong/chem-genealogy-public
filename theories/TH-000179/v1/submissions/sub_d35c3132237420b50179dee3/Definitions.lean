import ChemLean.Kernel.Thermo
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Henry's law and the ideal-dilute osmotic equation: definitions

This file fixes the model interface used by the formalization.

* `HenryModel` records a volatile solute whose partial pressure obeys the
  mole-fraction Henry convention in the dilute limit, `p_B / x_B -> H_v`.
* `OsmoticModel` records an ideal-dilute solvent chemical potential
  `mu_s = mu_s^* + R T log (1 - x_B)` together with a solvent-only
  semipermeable membrane, the pressure derivative
  `(d mu_s^*/dp)_T = V_{m,s}`, and the membrane equilibrium condition.
* `IsConstantMolarVolume` is the constant-`V_{m,s}` specialization used by
  the van 't Hoff form of the osmotic relation.

All quantities are real numbers in coherent SI units: pressure in Pa,
temperature in K, molar volume in m^3/mol, and concentration in mol/m^3.
-/

noncomputable section

open Filter MeasureTheory intervalIntegral
open scoped Topology

namespace HENRY

/-- A volatile solute `B` in the mole-fraction Henry volatility convention.

`Hv` is `H_v` in `p_B = H_v x_B` as `x_B -> 0`; it has pressure units and is
positive.  The field `dilute_limit` is the precise limiting statement: the
ratio `partialPressure x / x` tends to `Hv` as `x` tends to zero from above. -/
structure HenryModel where
  /-- Henry volatility constant `H_v`, in pascals. -/
  Hv : ℝ
  /-- The constant is positive. -/
  Hv_pos : 0 < Hv
  /-- Partial pressure of `B` (Pa) as a function of liquid mole fraction. -/
  partialPressure : ℝ → ℝ
  /-- The dilute-limit Henry convention `p_B(x)/x -> H_v` as `x -> 0+`. -/
  dilute_limit : Tendsto (fun x : ℝ => partialPressure x / x) (𝓝[>] 0) (𝓝 Hv)

/-- The exact linear Henry pressure `p_B = H_v x_B`. -/
def henryPressure (Hv x : ℝ) : ℝ := Hv * x

/-- A pressure function is Henry-dilute with constant `Hv` when its ratio to
the mole fraction tends to `Hv` at zero. -/
def IsHenryDilute (Hv : ℝ) (p : ℝ → ℝ) : Prop :=
  Tendsto (fun x : ℝ => p x / x) (𝓝[>] 0) (𝓝 Hv)

/-- Solvent chemical potential in an ideal dilute solution:
`mu_s = mu_s^*(T,p) + R T log (1 - x_B)`. -/
def solventChemicalPotential (muStar R T x : ℝ) : ℝ :=
  muStar + R * T * Real.log (1 - x)

/-- The pressure integral `∫_p^{p+Pi} V_{m,s}(T,q) dq` of the solvent molar
volume over the membrane pressure difference. -/
def osmoticIntegral (Vm : ℝ → ℝ) (p Pi : ℝ) : ℝ :=
  ∫ q in p..p + Pi, Vm q

/-- Solute molar concentration in the ideal-dilute approximation,
`c = x_B / V_{m,s}`. -/
def soluteConcentration (Vm x : ℝ) : ℝ := x / Vm

/-- Ideal-dilute semipermeable-membrane osmotic model.

`muStar` is the pure-solvent standard chemical potential as a function of
pressure at fixed temperature.  Its derivative is the solvent molar volume
`Vm`.  The solution at pressure `p + Pi` is in equilibrium with pure solvent at
pressure `p` across a solvent-only membrane. -/
structure OsmoticModel where
  /-- Gas constant `R > 0` (J/(mol K)). -/
  R : ℝ
  /-- Absolute temperature `T > 0` (K). -/
  T : ℝ
  /-- Pressure of the pure-solvent side (Pa). -/
  p : ℝ
  /-- Osmotic pressure `Pi >= 0` (Pa). -/
  Pi : ℝ
  /-- Solute liquid mole fraction `x_B` with `0 <= x_B < 1`. -/
  x : ℝ
  /-- Pure-solvent standard chemical potential as a function of pressure. -/
  muStar : ℝ → ℝ
  /-- Solvent molar volume as a function of pressure at fixed temperature. -/
  Vm : ℝ → ℝ
  R_pos : 0 < R
  T_pos : 0 < T
  p_pos : 0 < p
  Pi_nonneg : 0 ≤ Pi
  x_nonneg : 0 ≤ x
  x_lt_one : x < 1
  /-- The solvent molar volume is positive. -/
  Vm_pos : ∀ q, 0 < Vm q
  /-- The molar volume is continuous, so the pressure integral is well behaved. -/
  Vm_continuous : Continuous Vm
  /-- Thermodynamic identity `(d mu_s^*/dp)_T = V_{m,s}`. -/
  muStar_deriv : ∀ q, HasDerivAt muStar (Vm q) q
  /-- Equality of solvent chemical potentials across the ideal semipermeable
  membrane: pure solvent at `p` against solution at `p + Pi`. -/
  membrane_equilibrium :
    muStar (p + Pi) + R * T * Real.log (1 - x) = muStar p

/-- Constant solvent molar volume `V_{m,s} = V > 0`. -/
def IsConstantMolarVolume (M : OsmoticModel) (V : ℝ) : Prop :=
  0 < V ∧ ∀ q, M.Vm q = V

/-- A concrete Henry model with `H_v = 1` and `p_B(x) = x`. -/
def exampleHenry : HenryModel where
  Hv := 1
  Hv_pos := by norm_num
  partialPressure := fun x => x
  dilute_limit := by
    have h : (fun x : ℝ => x / x) =ᶠ[𝓝[>] 0] (fun _ => (1 : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact div_self (ne_of_gt hx)
    exact tendsto_const_nhds.congr' h.symm

/-- A concrete nontrivial osmotic model: `R = T = 1`, `p = 1`,
`x_B = 1/2`, `Pi = log 2`, `mu_s^*(q) = q`, and `V_{m,s} = 1`.
The membrane equilibrium identity holds because `log (1/2) = -log 2`. -/
def exampleOsmotic : OsmoticModel where
  R := 1
  T := 1
  p := 1
  Pi := Real.log 2
  x := 1 / 2
  muStar := fun q => q
  Vm := fun _ => 1
  R_pos := by norm_num
  T_pos := by norm_num
  p_pos := by norm_num
  Pi_nonneg := le_of_lt (Real.log_pos (by norm_num))
  x_nonneg := by norm_num
  x_lt_one := by norm_num
  Vm_pos := by intro q; norm_num
  Vm_continuous := continuous_const
  muStar_deriv := by
    intro q
    change HasDerivAt (id : ℝ → ℝ) (1 : ℝ) q
    exact hasDerivAt_id q
  membrane_equilibrium := by
    have hlog : Real.log (1 - (1 / 2 : ℝ)) = -Real.log 2 := by
      have h : (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
      rw [h, Real.log_inv]
    rw [hlog]
    ring

end HENRY
