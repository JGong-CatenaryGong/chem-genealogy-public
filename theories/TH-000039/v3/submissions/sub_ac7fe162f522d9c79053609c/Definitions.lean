/-
  Stokes Shift (TH-000039) — model definitions.

  The Theory Card fixes a pair of equal-curvature harmonic surfaces on a single
  displaced coordinate:
      S₀(q) = λ q²,        S₁(q) = λ (q − 1)² + e₀₀,   λ > 0.
  Absorption is the vertical gap at q = 0, emission the vertical gap at q = 1,
  and the Stokes shift is their difference.  Every quantity below is a real
  number in one coherent energy unit; no unit conversion, no solvent model, and
  no excited-state reaction is introduced.

  The only shared-kernel concept reused here is `ChemLean.Kernel.QuantityConvention`
  (`ChemLean.Kernel.Units`), which records the symbol / unit / reference-state
  convention of the model.  No kernel concept is locally redefined.
-/
import ChemLean.Kernel.Units

namespace StokesShift

/-! ### Shared-kernel convention -/

/-- Symbol, unit and reference-state convention of the declared model, recorded
    with the shared kernel `QuantityConvention` structure. -/
def stokesConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "ΔE_Stokes = E_abs − E_em = 2λ"
  unit := "one coherent energy unit shared by λ, e₀₀ and all energy gaps"
  reference := "S₀(0) = 0 at q = 0; S₁(1) = e₀₀ at q = 1; q dimensionless, displacement 1"

/-! ### Potential-energy surfaces -/

/-- Ground-state harmonic surface $S_0(q)=\lambda q^2$. -/
def groundSurface (lam q : ℝ) : ℝ :=
  lam * q ^ 2

/-- Excited-state harmonic surface $S_1(q)=\lambda(q-1)^2+e_{00}$ with the same
    curvature and a displacement of one dimensionless coordinate unit. -/
def excitedSurface (lam e00 q : ℝ) : ℝ :=
  lam * (q - 1) ^ 2 + e00

/-- Vertical (Franck–Condon) gap between two surfaces at configuration `q`. -/
def verticalGap (S0 S1 : ℝ → ℝ) (q : ℝ) : ℝ :=
  S1 q - S0 q

/-- Generic two-point Stokes shift: difference of the vertical gaps at the
    absorption and emission configurations, for arbitrary surfaces.  This is
    the relation-analysis interface; `stokesShift` is its declared-model
    specialisation. -/
def genericShift (S0 S1 : ℝ → ℝ) (qAbs qEm : ℝ) : ℝ :=
  verticalGap S0 S1 qAbs - verticalGap S0 S1 qEm

/-! ### Energies of the photophysical cycle -/

/-- Absorption energy $E_{abs}=S_1(0)-S_0(0)$ (vertical transition at the
    ground-state equilibrium configuration `q = 0`). -/
def absorptionEnergy (lam e00 : ℝ) : ℝ :=
  verticalGap (groundSurface lam) (excitedSurface lam e00) 0

/-- Emission energy $E_{em}=S_1(1)-S_0(1)$ (vertical transition at the relaxed
    excited-state equilibrium configuration `q = 1`). -/
def emissionEnergy (lam e00 : ℝ) : ℝ :=
  verticalGap (groundSurface lam) (excitedSurface lam e00) 1

/-- Zero–zero energy $E_{00}=S_1(1)-S_0(0)$, i.e. the gap between the two
    surface minima.  In the declared normalisation this equals the parameter
    `e00` (proved by `zeroZeroEnergy_eq_e00`). -/
def zeroZeroEnergy (lam e00 : ℝ) : ℝ :=
  excitedSurface lam e00 1 - groundSurface lam 0

/-- Stokes shift of the declared model: $E_{abs}-E_{em}$. -/
def stokesShift (lam e00 : ℝ) : ℝ :=
  genericShift (groundSurface lam) (excitedSurface lam e00) 0 1

/-- Excited-state relaxation energy: absorption energy measured from the
    zero–zero energy, $E_{abs}-E_{00}$. -/
def excitedRelaxation (lam e00 : ℝ) : ℝ :=
  absorptionEnergy lam e00 - zeroZeroEnergy lam e00

/-- Ground-state relaxation energy: zero–zero energy measured from the
    emission energy, $E_{00}-E_{em}$. -/
def groundRelaxation (lam e00 : ℝ) : ℝ :=
  zeroZeroEnergy lam e00 - emissionEnergy lam e00

/-- Reorganisation energy of the declared model, identified on the excited
    state side.  Equality with the ground-state side is a theorem
    (`relaxations_eq`) that uses the equal-curvature assumption, not a
    definition. -/
def reorganizationEnergy (lam e00 : ℝ) : ℝ :=
  excitedRelaxation lam e00

end StokesShift
