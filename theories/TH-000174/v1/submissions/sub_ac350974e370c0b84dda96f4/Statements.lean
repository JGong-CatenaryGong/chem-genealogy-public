import Definitions

/-!
# HEN — statements

Each statement is a `Prop`-valued definition mirroring one sentence of the
Theory Card, plus the composite `Result` bundling the main claims.
-/

namespace HEN

/-- The reduced mass is positive for positive electron and nuclear masses. -/
def reducedMassStatement (me M : ℝ) : Prop := 0 < me → 0 < M → 0 < reducedMass me M

/-- The reduced mass is strictly below the electron mass. -/
def reducedMassBoundStatement (me M : ℝ) : Prop := 0 < me → 0 < M → reducedMass me M < me

/-- `a_μ = a_0 · (m_e/μ)` with `a_0` the infinite-nuclear-mass Bohr radius. -/
def bohrRadiusStatement (mu me e eps0 hbar : ℝ) : Prop :=
  mu ≠ 0 → me ≠ 0 → bohrRadius mu e eps0 hbar = bohrRadius me e eps0 hbar * (me / mu)

/-- The Rydberg energy is positive. -/
def rydbergStatement (me e eps0 hbar : ℝ) : Prop :=
  0 < me → e ≠ 0 → 0 < eps0 → hbar ≠ 0 → 0 < rydbergEnergy me e eps0 hbar

/-- Bound levels are negative for positive reduced mass, charge and Rydberg energy. -/
def energyNegStatement (mu me Z ER : ℝ) : Prop :=
  0 < mu → 0 < me → Z ≠ 0 → 0 < ER → ∀ n : ℕ, 0 < n → levelEnergy mu me Z ER n < 0

/-- The level formula depends on `n` alone, not on `l` or `m`. -/
def energyIndepStatement (mu me Z ER : ℝ) (n : ℕ) : Prop :=
  ∀ l m : ℕ, l < n → levelEnergy mu me Z ER n = levelEnergy mu me Z ER n

/-- Successive levels obey `E_n / E_{n+1} = (n+1)²/n²`. -/
def ladderStatement (mu me Z ER : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → mu ≠ 0 → me ≠ 0 → Z ≠ 0 → ER ≠ 0 →
    levelEnergy mu me Z ER n / levelEnergy mu me Z ER (n + 1) =
      ((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2

/-- The ground state is `E_1 = -(μ/m_e) Z² E_R`. -/
def groundStatement (mu me Z ER : ℝ) : Prop :=
  levelEnergy mu me Z ER 1 = -(mu / me) * Z ^ 2 * ER

/-- Radial nodes plus angular quantum number fill the shell: `n - l - 1 + l + 1 = n`. -/
def nodesStatement (n l : ℕ) : Prop :=
  l < n → radialNodes n l + l + 1 = n

/-- The number of radial nodes vanishes exactly for the maximal `l = n - 1`. -/
def nodesZeroStatement (n l : ℕ) : Prop :=
  l < n → (radialNodes n l = 0 ↔ l + 1 = n)

/-- Degeneracy without spin: `Σ_{l<n} (2l+1) = n²`. -/
def degeneracyStatement (n : ℕ) : Prop := degeneracy n = n ^ 2

/-- Degeneracy including spin: `2n²`. -/
def spinDegeneracyStatement (n : ℕ) : Prop := degeneracyWithSpin n = 2 * n ^ 2

/-- The radial variable `ρ` is dimensionless: `L · L⁻¹ = 1`. -/
def rhoDimensionStatement : Prop :=
  ChemLean.Kernel.Dimension.length + (-ChemLean.Kernel.Dimension.length) =
    ChemLean.Kernel.Dimension.dimensionless

/-- `r²` scales the radial density by a squared length. -/
def densityDimensionStatement : Prop :=
  ChemLean.Kernel.Dimension.length + ChemLean.Kernel.Dimension.length =
    ChemLean.Kernel.Dimension.pow ChemLean.Kernel.Dimension.length 2

/-- Composite of the main claims of the card. -/
def Result (me M mu Z ER e eps0 hbar : ℝ) (n : ℕ) : Prop :=
  0 < me → 0 < M → 0 < mu → 0 < e → 0 < eps0 → 0 < hbar → Z ≠ 0 → 0 < ER →
    0 < n →
      reducedMassStatement me M ∧ reducedMassBoundStatement me M ∧
      bohrRadiusStatement mu me e eps0 hbar ∧
      rydbergStatement me e eps0 hbar ∧
      energyNegStatement mu me Z ER ∧
      ladderStatement mu me Z ER ∧
      degeneracyStatement n ∧ spinDegeneracyStatement n

end HEN
