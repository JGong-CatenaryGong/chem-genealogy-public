import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# HEN — hydrogenic Coulomb spectrum: definitions

Nonrelativistic one-electron point-Coulomb model in SI units. The card's
claim set is algebraic and combinatorial (reduced mass, Bohr radius,
Rydberg energy, level formula, radial-node count, degeneracy); the
differential equation and the associated Laguerre polynomials are not
formalized here and are recorded in `premise_gaps`.

Units: energies in J, radii in m, `e` in C, `ε₀` in F·m⁻¹, `ħ` in J·s.
`Z` is a dimensionless charge number, `n` a positive integer.
-/

namespace HEN

/-- Reduced mass `μ = m_e M /(m_e + M)` of an electron–nucleus pair. -/
noncomputable def reducedMass (me M : ℝ) : ℝ := me * M / (me + M)

/-- Bohr radius of the reduced-mass system, `a_μ = 4πε₀ħ²/(μe²)`. -/
noncomputable def bohrRadius (mu e eps0 hbar : ℝ) : ℝ :=
  4 * Real.pi * eps0 * hbar ^ 2 / (mu * e ^ 2)

/-- Infinite-nuclear-mass Rydberg energy `E_R = m_e e⁴ /(2(4πε₀)²ħ²)`. -/
noncomputable def rydbergEnergy (me e eps0 hbar : ℝ) : ℝ :=
  me * e ^ 4 / (2 * (4 * Real.pi * eps0) ^ 2 * hbar ^ 2)

/-- Bound-state energy `E_n = -(μ/m_e) Z² E_R / n²`. -/
noncomputable def levelEnergy (mu me Z ER : ℝ) (n : ℕ) : ℝ :=
  -(mu / me) * Z ^ 2 * ER / (n : ℝ) ^ 2

/-- Radial quantum number, i.e. the number of radial nodes `n - l - 1`. -/
def radialNodes (n l : ℕ) : ℕ := n - l - 1

/-- Degeneracy without spin, `Σ_{l<n} (2l+1)`. -/
def degeneracy (n : ℕ) : ℕ := (Finset.range n).sum (fun l => 2 * l + 1)

/-- Degeneracy including the two spin orientations. -/
def degeneracyWithSpin (n : ℕ) : ℕ := 2 * degeneracy n

/-- Dimensionless radial variable `ρ = 2Zr/(n a_μ)`. -/
noncomputable def rhoParam (Z amu : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  2 * Z * r / ((n : ℝ) * amu)

/-- Normalization constant `N_{nl} = (2Z/(n a_μ))^{3/2} √((n-l-1)!/(2n(n+l)!))`. -/
noncomputable def radialNorm (Z amu : ℝ) (n l : ℕ) : ℝ :=
  (2 * Z / ((n : ℝ) * amu)) ^ (3 / 2 : ℝ) *
    Real.sqrt ((Nat.factorial (radialNodes n l) : ℝ) /
      (2 * (n : ℝ) * (Nat.factorial (n + l) : ℝ)))

/-- Radial factor `R_nl(r) = N_nl ρ^l e^{-ρ/2} L_{n-l-1}^{2l+1}(ρ)`, with the
associated-Laguerre polynomial kept as an opaque parameter `L`. -/
noncomputable def radialProfile (Z amu : ℝ) (n l : ℕ) (L : ℝ → ℝ) (r : ℝ) : ℝ :=
  radialNorm Z amu n l * rhoParam Z amu n r ^ l *
    Real.exp (-(rhoParam Z amu n r) / 2) * L (rhoParam Z amu n r)

/-- Radial probability density `r² |R_nl(r)|²` (angular part normalized). -/
noncomputable def radialDensity (Z amu : ℝ) (n l : ℕ) (L : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ 2 * radialProfile Z amu n l L r ^ 2

/-- Dimension of the energy, `M L² T⁻²`. -/
def energyDimension : ChemLean.Kernel.Dimension := ChemLean.Kernel.Dimension.energy

/-- Dimension of an angular frequency `T⁻¹`. -/
def frequencyDimension : ChemLean.Kernel.Dimension := ChemLean.Kernel.Dimension.frequency

def energyConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "E", unit := "J", reference := "potential minimum at infinite separation" }

def radiusConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "r", unit := "m", reference := "nuclear centre of mass" }

end HEN
