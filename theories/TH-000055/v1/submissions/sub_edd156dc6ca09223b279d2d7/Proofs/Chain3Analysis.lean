/-
  Theory TH-000055 — Hückel Molecular-Orbital Theory (HMO)
  Auxiliary consistency checks for the three-carbon-chain model.

  These results are derived consequences of the reported model, not extra
  physical claims:
  * the Hückel Hamiltonian of the chain is displayed explicitly;
  * explicit LCAO coefficient vectors solve the secular equations at each
    reported orbital energy;
  * the reported orbital energies are roots of the secular equation;
  * their sum equals the trace $3\alpha$ and their product equals the secular
    determinant at $E = 0$, i.e. $\alpha^3 - 2\alpha\beta^2$;
  * under the standard convention $\beta < 0$ the delocalization energy
    $2(\sqrt{2} - 1)\beta$ is negative (a stabilization).
-/
import Mathlib
import Definitions
import Statements

namespace Huckel
namespace HMO

open Matrix
open scoped BigOperators

noncomputable section

/-- Explicit matrix form of the three-carbon-chain Hückel Hamiltonian: the
Coulomb integral $\alpha$ on the diagonal, the resonance integral $\beta$ on
the two bonds, and zero elsewhere. -/
theorem chain3Hamiltonian_eq_explicit (α β : ℝ) :
    chain3Hamiltonian α β = !![α, β, 0; β, α, β; 0, β, α] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chain3Hamiltonian, hamiltonian, chain3Bonded]

/-- The bonding coefficient vector $(1, \sqrt{2}, 1)$ is nonzero. -/
theorem chain3BondingCoeffs_ne_zero : chain3BondingCoeffs ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [chain3BondingCoeffs] at h0

/-- The nonbonding coefficient vector $(1, 0, -1)$ is nonzero. -/
theorem chain3NonbondingCoeffs_ne_zero : chain3NonbondingCoeffs ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [chain3NonbondingCoeffs] at h0

/-- The antibonding coefficient vector $(1, -\sqrt{2}, 1)$ is nonzero. -/
theorem chain3AntibondingCoeffs_ne_zero : chain3AntibondingCoeffs ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [chain3AntibondingCoeffs] at h0

/-- The bonding coefficient vector solves the LCAO secular equations at the
reported energy $\alpha + \sqrt{2}\beta$: $Hc = Ec$. -/
theorem chain3_secularEquation_bonding (α β : ℝ) :
    secularEquation (chain3Hamiltonian α β) (α + Real.sqrt 2 * β)
      chain3BondingCoeffs := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [secularEquation, chain3Hamiltonian_eq_explicit]
  ext i
  fin_cases i <;>
    simp [chain3BondingCoeffs, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · ring
  · ring_nf
    rw [hs]
  · ring

/-- The nonbonding coefficient vector solves the LCAO secular equations at the
reported energy $\alpha$: $Hc = Ec$. -/
theorem chain3_secularEquation_nonbonding (α β : ℝ) :
    secularEquation (chain3Hamiltonian α β) α chain3NonbondingCoeffs := by
  rw [secularEquation, chain3Hamiltonian_eq_explicit]
  ext i
  fin_cases i <;>
    simp [chain3NonbondingCoeffs, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The antibonding coefficient vector solves the LCAO secular equations at
the reported energy $\alpha - \sqrt{2}\beta$: $Hc = Ec$. -/
theorem chain3_secularEquation_antibonding (α β : ℝ) :
    secularEquation (chain3Hamiltonian α β) (α - Real.sqrt 2 * β)
      chain3AntibondingCoeffs := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [secularEquation, chain3Hamiltonian_eq_explicit]
  ext i
  fin_cases i <;>
    simp [chain3AntibondingCoeffs, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · ring
  · ring_nf
    rw [hs]
  · ring

/-- Each reported three-carbon-chain π energy has a nontrivial solution of
the LCAO secular equations, with the explicit coefficient vectors
$(1, \sqrt{2}, 1)$, $(1, 0, -1)$ and $(1, -\sqrt{2}, 1)$. -/
theorem chain3_nontrivial_solutions (α β : ℝ) :
    HasNontrivialSolution (chain3Hamiltonian α β) (α + Real.sqrt 2 * β) ∧
      HasNontrivialSolution (chain3Hamiltonian α β) α ∧
        HasNontrivialSolution (chain3Hamiltonian α β) (α - Real.sqrt 2 * β) :=
  ⟨⟨chain3BondingCoeffs, chain3BondingCoeffs_ne_zero,
      chain3_secularEquation_bonding α β⟩,
   ⟨chain3NonbondingCoeffs, chain3NonbondingCoeffs_ne_zero,
      chain3_secularEquation_nonbonding α β⟩,
   ⟨chain3AntibondingCoeffs, chain3AntibondingCoeffs_ne_zero,
      chain3_secularEquation_antibonding α β⟩⟩

/-- Each of the three reported orbital energies solves the secular equation
$\det(H_{ij} - E\delta_{ij}) = 0$. -/
theorem chain3_energies_satisfy_secular (α β : ℝ) :
    IsPiEnergy (chain3Hamiltonian α β) (chain3OrbitalEnergies α β 0) ∧
      IsPiEnergy (chain3Hamiltonian α β) (chain3OrbitalEnergies α β 1) ∧
      IsPiEnergy (chain3Hamiltonian α β) (chain3OrbitalEnergies α β 2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [chain3_pi_energies] <;>
    simp [chain3OrbitalEnergies]

/-- The sum of the three reported orbital energies equals the trace of the
Hückel Hamiltonian, $3\alpha$: the $\beta$ contributions cancel. -/
theorem chain3_orbital_energy_sum (α β : ℝ) :
    chain3OrbitalEnergies α β 0 + chain3OrbitalEnergies α β 1 +
        chain3OrbitalEnergies α β 2 = 3 * α := by
  simp [chain3OrbitalEnergies]
  ring

/-- The trace of the three-carbon-chain Hückel Hamiltonian is $3\alpha$. -/
theorem chain3_trace (α β : ℝ) : (chain3Hamiltonian α β).trace = 3 * α := by
  rw [chain3Hamiltonian_eq_explicit]
  simp [Matrix.trace, Fin.sum_univ_succ]
  ring

/-- The product of the three reported orbital energies equals the secular
determinant at $E = 0$, i.e. $\alpha^3 - 2\alpha\beta^2$. -/
theorem chain3_orbital_energy_product (α β : ℝ) :
    chain3OrbitalEnergies α β 0 * chain3OrbitalEnergies α β 1 *
        chain3OrbitalEnergies α β 2 = α ^ 3 - 2 * β ^ 2 * α := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp [chain3OrbitalEnergies]
  have h : (α + Real.sqrt 2 * β) * α * (α - Real.sqrt 2 * β)
      = α * (α ^ 2 - (Real.sqrt 2 * β) ^ 2) := by ring
  rw [h, mul_pow, hs]
  ring

/-- Concrete numerical check with $\alpha = 0$ and $\beta = -1$: the total π
energy of the three-carbon chain is $-2\sqrt{2}$, the localized reference
energy is $-2$, and the delocalization energy is $-2(\sqrt{2} - 1)$, which is
strictly negative. -/
theorem chain3_concrete_values :
    totalPiEnergy (chain3OrbitalEnergies 0 (-1)) chain3Occupation
        = -2 * Real.sqrt 2 ∧
      chain3LocalizedEnergy 0 (-1) = -2 ∧
        delocalizationEnergy
            (totalPiEnergy (chain3OrbitalEnergies 0 (-1)) chain3Occupation)
            (chain3LocalizedEnergy 0 (-1))
          = -2 * (Real.sqrt 2 - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [totalPiEnergy, chain3OrbitalEnergies, chain3Occupation, Fin.sum_univ_succ]
  · simp [chain3LocalizedEnergy]
  · rw [chain3_delocalization_energy]
    ring

/-- Under the standard convention $\beta < 0$ the delocalization energy
$2(\sqrt{2} - 1)\beta$ of the three-carbon chain is negative, i.e. the
delocalized π system lies below the localized ethylene-like reference. -/
theorem chain3_delocalization_energy_neg (α β : ℝ) (hβ : β < 0) :
    delocalizationEnergy
        (totalPiEnergy (chain3OrbitalEnergies α β) chain3Occupation)
        (chain3LocalizedEnergy α β) < 0 := by
  rw [chain3_delocalization_energy]
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  nlinarith

end

end HMO
end Huckel
