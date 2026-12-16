/-
  Algebraic lemmas for TH-000240 (FRENKEL2).

  The proofs use only elementary real algebra: `(√2)^2 = 2`, the two-site
  matrix action, and the componentwise squared-norm sum over `Fin 3`.
-/
import Definitions

noncomputable section

open scoped BigOperators

namespace FRENKEL2

theorem sqrt2_sq : (Real.sqrt 2) ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

theorem sqrt2_pos : 0 < Real.sqrt 2 :=
  Real.sqrt_pos_of_pos (by norm_num : (0 : ℝ) < 2)

theorem inv_sqrt2_mul :
    (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 : ℝ) / 2 := by
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Orthonormality of the two Frenkel eigenstates. -/
theorem psi_orthonormal :
    (∑ i : Fin 2, psiPlus i * psiPlus i) = 1 ∧
    (∑ i : Fin 2, psiMinus i * psiMinus i) = 1 ∧
    (∑ i : Fin 2, psiPlus i * psiMinus i) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [psiPlus, site1, site2, Fin.sum_univ_two]
    rw [inv_sqrt2_mul]
    norm_num
  · simp [psiMinus, site1, site2, Fin.sum_univ_two]
    ring_nf
    rw [sq, inv_sqrt2_mul]
    norm_num
  · simp [psiPlus, psiMinus, site1, site2, Fin.sum_univ_two]
    ring

/-- Eigenstate equations `H |±⟩ = E_± |±⟩` for `H = [[E, J], [J, E]]`. -/
theorem hamiltonian_eigenstates_proof (E J : ℝ) : EigenstateEquations E J := by
  unfold EigenstateEquations plusEnergy minusEnergy
  constructor
  · funext i
    fin_cases i <;>
      simp [hamiltonianMul, hamiltonian, psiPlus, site1, site2, Fin.sum_univ_two] <;>
      ring
  · funext i
    fin_cases i <;>
      simp [hamiltonianMul, hamiltonian, psiMinus, site1, site2, Fin.sum_univ_two] <;>
      ring

/-- The linear-combination transition dipole of `|+⟩` equals
    `(μ_1 + μ_2)/√2`. -/
theorem transitionDipole_psiPlus (mu1 mu2 : Dipole) :
    transitionDipole mu1 mu2 psiPlus = muPlus mu1 mu2 := by
  funext k
  unfold transitionDipole muPlus psiPlus site1 site2
  simp
  ring_nf

/-- The linear-combination transition dipole of `|-⟩` equals
    `(μ_1 - μ_2)/√2`. -/
theorem transitionDipole_psiMinus (mu1 mu2 : Dipole) :
    transitionDipole mu1 mu2 psiMinus = muMinus mu1 mu2 := by
  funext k
  unfold transitionDipole muMinus psiMinus site1 site2
  simp
  ring_nf

/-- Squared term for parallel dipoles:
    `((x + x)/√2)^2 = 2 x^2`. -/
theorem term_parallel (x : ℝ) :
    ((x + x) / Real.sqrt 2) * ((x + x) / Real.sqrt 2) = 2 * (x * x) := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := sqrt2_sq
  have hpos : 0 < Real.sqrt 2 := sqrt2_pos
  field_simp
  ring_nf
  rw [h2]
  ring

/-- Squared term for antiparallel dipoles:
    `((x - -x)/√2)^2 = 2 x^2`. -/
theorem term_antiparallel (x : ℝ) :
    ((x - -x) / Real.sqrt 2) * ((x - -x) / Real.sqrt 2) = 2 * (x * x) := by
  have h : x - -x = x + x := by ring
  rw [h]
  exact term_parallel x

theorem dipoleNormSq_muPlus_parallel (mu : Dipole) :
    dipoleNormSq (muPlus mu mu) = 2 * dipoleNormSq mu := by
  unfold dipoleNormSq dipoleDot muPlus
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact term_parallel (mu k)

theorem dipoleNormSq_muMinus_parallel (mu : Dipole) :
    dipoleNormSq (muMinus mu mu) = 0 := by
  unfold dipoleNormSq dipoleDot muMinus
  simp

theorem dipoleNormSq_muPlus_antiparallel (mu : Dipole) :
    dipoleNormSq (muPlus mu (-mu)) = 0 := by
  unfold dipoleNormSq dipoleDot muPlus
  simp

theorem dipoleNormSq_muMinus_antiparallel (mu : Dipole) :
    dipoleNormSq (muMinus mu (-mu)) = 2 * dipoleNormSq mu := by
  unfold dipoleNormSq dipoleDot muMinus
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact term_antiparallel (mu k)

/-- Parallel-dipole selection rules. -/
theorem parallel_selection_aux (mu : Dipole) : ParallelSelection mu :=
  ⟨dipoleNormSq_muPlus_parallel mu, dipoleNormSq_muMinus_parallel mu⟩

/-- Antiparallel-dipole selection rules. -/
theorem antiparallel_selection_aux (mu : Dipole) : AntiparallelSelection mu :=
  ⟨dipoleNormSq_muPlus_antiparallel mu, dipoleNormSq_muMinus_antiparallel mu⟩

/-- Parallel-dipole radiative-rate selection rules. -/
theorem parallel_radiative_aux (kappa : ℝ) (mu : Dipole) :
    ParallelRadiativeSelection kappa mu := by
  unfold ParallelRadiativeSelection
  constructor
  · unfold radiativeRate monomerRate
    rw [dipoleNormSq_muPlus_parallel mu]
    ring
  · unfold radiativeRate
    rw [dipoleNormSq_muMinus_parallel mu]
    ring

/-- Antiparallel-dipole radiative-rate selection rules. -/
theorem antiparallel_radiative_aux (kappa : ℝ) (mu : Dipole) :
    AntiparallelRadiativeSelection kappa mu := by
  unfold AntiparallelRadiativeSelection
  constructor
  · unfold radiativeRate
    rw [dipoleNormSq_muPlus_antiparallel mu]
    ring
  · unfold radiativeRate monomerRate
    rw [dipoleNormSq_muMinus_antiparallel mu]
    ring

/-- A genuinely bright channel is positive when the proportionality constant
    and the monomer squared dipole are positive. -/
theorem bright_channel_rate_pos (kappa : ℝ) (mu : Dipole)
    (hkappa : 0 < kappa) (hmu : 0 < dipoleNormSq mu) :
    0 < radiativeRate kappa (muPlus mu mu) := by
  unfold radiativeRate
  rw [dipoleNormSq_muPlus_parallel mu]
  exact mul_pos hkappa (mul_pos (by norm_num) hmu)

end FRENKEL2
