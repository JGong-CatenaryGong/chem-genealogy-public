/-
Interface copy — RIGHT theory.

Source: TH-000174 "Hydrogenic Coulomb Spectrum and Radial Wavefunctions" (abbrev HEN),
theory_version = 1, submission_id = sub_ac350974e370c0b84dda96f4,
repo_commit = 8983dc7813ae8b9f9e9870730f117217cfedc386,
repo_path = theories/TH-000174/v1/submissions/sub_ac350974e370c0b84dda96f4.

Verbatim concatenation of the accepted artifact's `Definitions.lean`,
`Statements.lean` and `Proofs.lean` (in dependency order); only the local
`import` lines were hoisted to the top, no declaration name or signature is
changed and no proof is edited.
-/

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


set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-!
# HEN — proofs

All results are stated for the algebraic skeleton of the hydrogenic
solution: reduced mass, Bohr-radius scaling, Rydberg energy, the level
formula, radial-node counting and the `n²` degeneracy. The Schrödinger
equation, the associated Laguerre polynomials and normalization integrals
are outside this artifact (see `premise_gaps`).
-/

namespace HEN

/-! ## Reduced mass -/

theorem reducedMass_pos {me M : ℝ} (hme : 0 < me) (hM : 0 < M) :
    0 < reducedMass me M := by
  unfold reducedMass
  exact div_pos (mul_pos hme hM) (by linarith)

theorem reducedMass_lt {me M : ℝ} (hme : 0 < me) (hM : 0 < M) :
    reducedMass me M < me := by
  unfold reducedMass
  rw [div_lt_iff₀ (by linarith : (0 : ℝ) < me + M)]
  nlinarith

theorem reducedMass_pos_statement (me M : ℝ) : reducedMassStatement me M :=
  fun hme hM => reducedMass_pos hme hM

theorem reducedMass_bound_statement (me M : ℝ) : reducedMassBoundStatement me M :=
  fun hme hM => reducedMass_lt hme hM

/-! ## Bohr radius -/

theorem bohrRadius_scaling {mu me e eps0 hbar : ℝ} (hmu : mu ≠ 0) (hme : me ≠ 0) :
    bohrRadius mu e eps0 hbar = bohrRadius me e eps0 hbar * (me / mu) := by
  unfold bohrRadius
  field_simp

theorem bohrRadius_statement (mu me e eps0 hbar : ℝ) :
    bohrRadiusStatement mu me e eps0 hbar :=
  fun hmu hme => bohrRadius_scaling (e := e) (eps0 := eps0) (hbar := hbar) hmu hme

/-! ## Rydberg energy -/

theorem rydberg_pos {me e eps0 hbar : ℝ} (hme : 0 < me) (he : e ≠ 0) (heps : 0 < eps0)
    (hh : hbar ≠ 0) : 0 < rydbergEnergy me e eps0 hbar := by
  unfold rydbergEnergy
  have he2 : 0 < e ^ 2 := sq_pos_of_ne_zero he
  have he4 : 0 < e ^ 4 := by
    have := mul_pos he2 he2
    calc (0 : ℝ) < e ^ 2 * e ^ 2 := this
      _ = e ^ 4 := by ring
  have hpi : 0 < 4 * Real.pi * eps0 := by positivity
  have hden : 0 < 2 * (4 * Real.pi * eps0) ^ 2 * hbar ^ 2 := by
    have h1 : 0 < (4 * Real.pi * eps0) ^ 2 := pow_two_pos_of_ne_zero (ne_of_gt hpi)
    have h2 : 0 < hbar ^ 2 := pow_two_pos_of_ne_zero hh
    positivity
  exact div_pos (mul_pos hme he4) hden

theorem rydberg_statement (me e eps0 hbar : ℝ) : rydbergStatement me e eps0 hbar :=
  fun hme he heps hh => rydberg_pos hme he heps hh

/-! ## Level formula -/

theorem levelEnergy_neg {mu me Z ER : ℝ} (hmu : 0 < mu) (hme : 0 < me) (hZ : Z ≠ 0)
    (hER : 0 < ER) {n : ℕ} (hn : 0 < n) : levelEnergy mu me Z ER n < 0 := by
  unfold levelEnergy
  have hcoef : 0 < (mu / me) * Z ^ 2 * ER := by
    have hZ2 : 0 < Z ^ 2 := pow_two_pos_of_ne_zero hZ
    exact mul_pos (mul_pos (div_pos hmu hme) hZ2) hER
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) ^ 2 := pow_pos hnR 2
  rw [show -(mu / me) * Z ^ 2 * ER / (n : ℝ) ^ 2 =
      (-((mu / me) * Z ^ 2 * ER)) / (n : ℝ) ^ 2 by ring]
  exact div_neg_of_neg_of_pos (by linarith) hden

theorem energy_neg_statement (mu me Z ER : ℝ) : energyNegStatement mu me Z ER :=
  fun hmu hme hZ hER n hn => levelEnergy_neg hmu hme hZ hER hn

theorem energy_indep_statement (mu me Z ER : ℝ) (n : ℕ) : energyIndepStatement mu me Z ER n :=
  fun _ _ _ => rfl

theorem levelEnergy_ratio {mu me Z ER : ℝ} {n : ℕ} (hn : 0 < n) (hmu : mu ≠ 0)
    (hme : me ≠ 0) (hZ : Z ≠ 0) (hER : ER ≠ 0) :
    levelEnergy mu me Z ER n / levelEnergy mu me Z ER (n + 1) =
      ((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 := by
  have hc : (mu / me) * Z ^ 2 * ER ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero hmu hme) (pow_ne_zero 2 hZ)) hER
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hn
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp only [levelEnergy, Nat.cast_add, Nat.cast_one]
  field_simp

theorem ladder_statement (mu me Z ER : ℝ) : ladderStatement mu me Z ER :=
  fun n hn hmu hme hZ hER => levelEnergy_ratio hn hmu hme hZ hER

theorem ground_statement (mu me Z ER : ℝ) : groundStatement mu me Z ER := by
  unfold groundStatement levelEnergy
  norm_num

/-! ## Radial nodes -/

theorem nodes_statement (n l : ℕ) : nodesStatement n l := by
  intro h
  unfold radialNodes
  omega

theorem nodes_zero_statement (n l : ℕ) : nodesZeroStatement n l := by
  intro h
  unfold radialNodes
  omega

theorem nodes_ground : radialNodes 1 0 = 0 := rfl

/-! ## Degeneracy -/

theorem degeneracy_eq (n : ℕ) : degeneracy n = n ^ 2 := by
  induction n with
  | zero => simp [degeneracy]
  | succ k ih =>
    show (Finset.range (k + 1)).sum (fun l => 2 * l + 1) = (k + 1) ^ 2
    rw [Finset.sum_range_succ, ← degeneracy, ih]
    ring

theorem spin_degeneracy_eq (n : ℕ) : degeneracyWithSpin n = 2 * n ^ 2 := by
  unfold degeneracyWithSpin
  rw [degeneracy_eq]

/-! ## Dimensions -/

theorem rho_dimension_statement : rhoDimensionStatement := by
  unfold rhoDimensionStatement
  decide

theorem density_dimension_statement : densityDimensionStatement := by
  unfold densityDimensionStatement
  decide

/-! ## Composite result -/

theorem Result_proof (me M mu Z ER e eps0 hbar : ℝ) (n : ℕ)
    (hme : 0 < me) (hM : 0 < M) (hmu : 0 < mu) (he : 0 < e) (heps : 0 < eps0)
    (hh : 0 < hbar) (hZ : Z ≠ 0) (hER : 0 < ER) (hn : 0 < n) :
    Result me M mu Z ER e eps0 hbar n := by
  intro _ _ _ _ _ _ _ _ _
  refine ⟨reducedMass_pos_statement me M, reducedMass_bound_statement me M,
    bohrRadius_statement mu me e eps0 hbar,
    rydberg_statement me e eps0 hbar,
    energy_neg_statement mu me Z ER,
    ladder_statement mu me Z ER, ?_, ?_⟩
  · exact degeneracy_eq n
  · exact spin_degeneracy_eq n

/-! ## Concrete witness: hydrogen-like numbers for `m_e = M = 1`, `Z = 1` -/

theorem witness :
    reducedMass 1 1 = 1 / 2 ∧
    levelEnergy (reducedMass 1 1) 1 1 1 1 = -(1 / 2) ∧
    levelEnergy (reducedMass 1 1) 1 1 1 2 = -(1 / 8) ∧
    degeneracy 1 = 1 ∧ degeneracy 2 = 4 ∧ degeneracy 3 = 9 ∧
    degeneracyWithSpin 2 = 8 ∧ radialNodes 4 2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold reducedMass; norm_num
  · unfold levelEnergy reducedMass; norm_num
  · unfold levelEnergy reducedMass; norm_num
  · decide
  · decide
  · decide
  · decide
  · rfl

end HEN
