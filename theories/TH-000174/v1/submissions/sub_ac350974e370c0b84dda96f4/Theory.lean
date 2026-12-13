import Proofs

/-!
# HEN — theory document

Hydrogenic Coulomb spectrum: the reduced mass, the Bohr-radius rescaling,
the Rydberg energy, the `-Z²/n²` level law with `n²` degeneracy and the
`n - l - 1` radial-node count, as formalized in this package.
-/

set_option linter.unusedVariables false

namespace HEN

/-- Aggregated content of the theory, each field a proved claim. -/
structure Bundle where
  reduced_mass_pos : ∀ me M : ℝ, 0 < me → 0 < M → 0 < reducedMass me M
  reduced_mass_lt : ∀ me M : ℝ, 0 < me → 0 < M → reducedMass me M < me
  bohr_scaling : ∀ mu me e eps0 hbar : ℝ, mu ≠ 0 → me ≠ 0 →
    bohrRadius mu e eps0 hbar = bohrRadius me e eps0 hbar * (me / mu)
  rydberg_pos : ∀ me e eps0 hbar : ℝ, 0 < me → e ≠ 0 → 0 < eps0 → hbar ≠ 0 →
    0 < rydbergEnergy me e eps0 hbar
  levels_negative : ∀ mu me Z ER : ℝ, 0 < mu → 0 < me → Z ≠ 0 → 0 < ER →
    ∀ n : ℕ, 0 < n → levelEnergy mu me Z ER n < 0
  degeneracy_eq : ∀ n : ℕ, degeneracy n = n ^ 2
  spin_degeneracy_eq : ∀ n : ℕ, degeneracyWithSpin n = 2 * n ^ 2
  nodes_count : ∀ n l : ℕ, l < n → radialNodes n l + l + 1 = n

/-- The bundle is inhabited by the proved theorems. -/
def composed_bundle : Bundle :=
  { reduced_mass_pos := fun me M hme hM => reducedMass_pos hme hM
    reduced_mass_lt := fun me M hme hM => reducedMass_lt hme hM
    bohr_scaling := fun mu me e eps0 hbar hmu hme => bohrRadius_scaling hmu hme
    rydberg_pos := fun me e eps0 hbar hme he heps hh => rydberg_pos hme he heps hh
    levels_negative := fun mu me Z ER hmu hme hZ hER n hn =>
      levelEnergy_neg hmu hme hZ hER hn
    degeneracy_eq := degeneracy_eq
    spin_degeneracy_eq := spin_degeneracy_eq
    nodes_count := nodes_statement }

/-- Plain-language summary of the formalized content. -/
def theory_summary : String :=
  "类氢 Coulomb 能谱：约化质量 μ = m_e M/(m_e+M) 为正且小于 m_e；Bohr 半径满足 " ++
  "a_μ = a_0 (m_e/μ)；Rydberg 能量为正；束缚能级 E_n = -(μ/m_e) Z² E_R / n² 为负且只依赖 n；" ++
  "径向节点数为 n - l - 1，且节点数为零当且仅当 l = n - 1；未计自旋的简并度为 Σ_{l<n}(2l+1) = n²，" ++
  "计及自旋为 2n²。 / Hydrogenic Coulomb spectrum: the reduced mass μ = m_e M/(m_e+M) is positive " ++
  "and below m_e; the Bohr radius obeys a_μ = a_0 (m_e/μ); the Rydberg energy is positive; the bound " ++
  "levels E_n = -(μ/m_e) Z² E_R / n² are negative and depend on n alone; the radial-node count is " ++
  "n - l - 1, vanishing exactly when l = n - 1; the spin-free degeneracy is Σ_{l<n}(2l+1) = n² and " ++
  "with spin 2n²."

end HEN
