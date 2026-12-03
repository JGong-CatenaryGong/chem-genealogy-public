/-
  Public statements for the Hückel population, bond-order, and energy identities,
  together with a concrete 3-4-5 two-site witness.
-/
import Proofs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

noncomputable section

open scoped BigOperators

namespace HMOPOP

variable {ι ρ σ : Type*}

/-- Orthonormality of the Hückel coefficients gives the electron-number sum
`∑_r q_r = N_π`. -/
theorem population_sum [Fintype ι] [Fintype ρ] [DecidableEq ι]
    (c : ι → ρ → ℂ) (n : ι → ℝ) (h : orthonormal c) :
    (∑ r, population c n r) = electronNumber n :=
  population_sum_aux c n h

/-- The total π energy is reconstructed from the site populations and mobile
bond orders: `E_π = α ∑_r q_r + 2β ∑_{r~s} p_{rs}`.  The bond index `σ` lists
each bonded pair once.  The orthonormality hypothesis is the one stated in the
card; the displayed algebraic identity itself holds for arbitrary coefficients,
but the normalized-Hückel setting is kept explicit. -/
theorem piEnergy_identity [Fintype ι] [Fintype ρ] [Fintype σ] [DecidableEq ι]
    (α β : ℝ) (c : ι → ρ → ℂ) (n : ι → ℝ)
    (bondLeft bondRight : σ → ρ) (hOrth : orthonormal c) :
    totalPiEnergy α β c n bondLeft bondRight =
      α * (∑ r, population c n r) +
        2 * β * bondOrderSum (bondOrder c n) bondLeft bondRight :=
  piEnergy_identity_aux α β c n bondLeft bondRight hOrth

/-- Real-coefficient specialization of the mobile bond order:
`p_{rs} = ∑_i n_i c_{ri} c_{si}`. -/
theorem bondOrder_real [Fintype ι]
    (c : ι → ρ → ℝ) (n : ι → ℝ) (r s : ρ) :
    bondOrder (realCoefficients c) n r s = ∑ i, n i * c i r * c i s :=
  bondOrder_real_aux c n r s

/-! ## Concrete non-vacuity checks -/

/-- The 3-4-5 coefficient array is orthonormal. -/
theorem ethylene_orthonormal : orthonormal (realCoefficients ethyleneCoeff) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [realCoefficients, ethyleneCoeff, Fin.sum_univ_two] <;>
    norm_num

/-- The witness has total π population `2`. -/
theorem ethylene_population_value :
    (∑ r, population (realCoefficients ethyleneCoeff) ethyleneOccupation r) = 2 := by
  simp [population, realCoefficients, ethyleneCoeff, ethyleneOccupation,
    Fin.sum_univ_two, Complex.normSq_ofReal]
  norm_num

/-- The witness has mobile bond order `24/25` on its single bond. -/
theorem ethylene_bondOrder_value :
    bondOrder (realCoefficients ethyleneCoeff) ethyleneOccupation 0 1 = 24 / 25 := by
  rw [bondOrder_real]
  rw [Fin.sum_univ_two]
  simp [ethyleneCoeff, ethyleneOccupation]
  norm_num

/-- The witness satisfies the energy identity with value `2α + (48/25)β`. -/
theorem ethylene_energy_value (α β : ℝ) :
    totalPiEnergy α β (realCoefficients ethyleneCoeff) ethyleneOccupation
      ethyleneBondLeft ethyleneBondRight = 2 * α + (48 / 25 : ℝ) * β := by
  rw [piEnergy_identity α β _ _ _ _ ethylene_orthonormal]
  rw [ethylene_population_value]
  simp [bondOrderSum, ethyleneBondLeft, ethyleneBondRight,
    ethylene_bondOrder_value]
  ring

/-- The witness has free valence `√3 - 24/25` at site `0`. -/
theorem ethylene_freeValence_value :
    freeValence (bondOrder (realCoefficients ethyleneCoeff) ethyleneOccupation)
      ethyleneBondLeft ethyleneBondRight 0 = Real.sqrt 3 - 24 / 25 := by
  rw [freeValence_formula]
  simp [incidentBondSum, ethyleneBondLeft, ethyleneBondRight,
    ethylene_bondOrder_value]

end HMOPOP
