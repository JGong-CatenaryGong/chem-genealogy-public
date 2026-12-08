/-
  ChemLean relation — TH-000050 ⟷ TH-000079.  Proofs module.

  Nothing here is a definition unfolding: component 1 rewrites the left-hand
  secular matrix into the right-hand operator equation, component 2 feeds the
  right-hand eigenvalue equation `HMOSPEC.chain_eigen` into the left-hand
  theorem `LinearVariation.det_eq_zero_of_secular_solution` using the
  right-hand nonvanishing `HMOSPEC.chain_nonzero`, component 3 computes the
  closed-form energies with `Real.cos_pi_div_three`, and component 4 inverts a
  `1 × 1` determinant.
-/
import Statements

open scoped Matrix BigOperators

namespace ChemRelation

open LinearVariation

/-! ### The matrix of the right-hand operator -/

/-- The coordinate matrix of `HMOSPEC.chainOperator α β N` acts on coefficient
vectors exactly as the right-hand chain Hamiltonian: this is the content of
bridge premise BR1. -/
theorem huckelMatrix_mulVec {N : ℕ} (α β : ℝ) (c : Fin N → ℝ) :
    huckelMatrix α β N *ᵥ c = HMOSPEC.chainH α β c := by
  have hrepr : (⇑((Pi.basisFun ℝ (Fin N)).repr c) : Fin N → ℝ) = c := by
    funext i
    rw [Pi.basisFun_repr]
  unfold huckelMatrix
  rw [← hrepr, LinearMap.toMatrix_mulVec_repr]
  funext i
  rw [Pi.basisFun_repr]
  rfl

/-! ### The full site basis (bridge premise BR2) -/

/-- With the full site basis the left-hand Hamiltonian matrix is the exact
Hamiltonian itself. -/
theorem hamiltonianMatrix_fullSiteBasis {N : ℕ} (A : ExactHamiltonian N) :
    hamiltonianMatrix A (fullSiteBasis N) = A := by
  simp [hamiltonianMatrix, fullSiteBasis]

/-- With the full site basis the overlap matrix is the identity, i.e. the
Hückel zero-overlap assumption. -/
theorem overlapMatrix_fullSiteBasis {N : ℕ} :
    overlapMatrix (fullSiteBasis N) = 1 := by
  simp [overlapMatrix, fullSiteBasis]

/-! ### Component 1: model alignment -/

theorem modelAlignment_proof : ModelAlignment := by
  intro N α β E c
  unfold IsSecularSolution secularMatrix
  rw [hamiltonianMatrix_fullSiteBasis, overlapMatrix_fullSiteBasis,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, huckelMatrix_mulVec]
  constructor
  · intro h r
    have hr := congrFun h r
    simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] using hr
  · intro h
    funext r
    have hr := h r
    simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hr]

/-! ### Component 2: the Hückel spectral data are secular data -/

theorem huckel_secularSolution {N : ℕ} (α β : ℝ) (j : Fin N) :
    IsSecularSolution (huckelMatrix α β N) (fullSiteBasis N) (huckelEnergy α β j)
      (huckelState j) := by
  have h := modelAlignment_proof N α β (HMOSPEC.chainEnergy α β j) (HMOSPEC.chainCoeff j)
  exact h.mpr (fun r => HMOSPEC.chain_eigen α β j r)

/-- The secular determinant of the bridged problem vanishes at every closed-form
Hückel energy — obtained from the left-hand theorem
`LinearVariation.det_eq_zero_of_secular_solution`, not by evaluating a
determinant. -/
theorem huckel_secularRoot {N : ℕ} (α β : ℝ) (j : Fin N) :
    (secularMatrix (huckelMatrix α β N) (fullSiteBasis N) (huckelEnergy α β j)).det = 0 :=
  det_eq_zero_of_secular_solution (huckelMatrix α β N) (fullSiteBasis N)
    (huckelEnergy α β j) (huckelState j) (HMOSPEC.chain_nonzero j)
    (huckel_secularSolution α β j)

theorem spectralDataIsSecular_proof : SpectralDataIsSecular := by
  intro N α β j
  exact ⟨huckel_secularSolution α β j, huckel_secularRoot α β j⟩

/-! ### Component 3: the explicit two-site witness -/

/-- On two sites with `α = 0`, `β = 1` the bridged matrix is the two-site
Hückel matrix `[[0,1],[1,0]]`. -/
theorem huckelMatrix_two : huckelMatrix 0 1 2 = !![0, 1; 1, 0] := by
  ext i j
  rw [huckelMatrix, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
  have hcoe : (HMOSPEC.chainOperator (0 : ℝ) 1 2) (Pi.single j 1) = HMOSPEC.chainH (0:ℝ) 1 (Pi.single j 1) :=
    rfl
  rw [hcoe]
  fin_cases i <;> fin_cases j <;>
    simp [HMOSPEC.chainH, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem huckelEnergy_two_zero : huckelEnergy 0 1 (0 : Fin 2) = 1 := by
  have hc : HMOSPEC.chainAngle (0 : Fin 2) = Real.pi / 3 := by
    simp [HMOSPEC.chainAngle]
    norm_num
  simp [huckelEnergy, HMOSPEC.chainEnergy, hc, Real.cos_pi_div_three]

theorem huckelEnergy_two_one : huckelEnergy 0 1 (1 : Fin 2) = -1 := by
  have hc : HMOSPEC.chainAngle (1 : Fin 2) = 2 * Real.pi / 3 := by
    simp [HMOSPEC.chainAngle]
    norm_num
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have h : Real.cos (2 * Real.pi / 3) = Real.cos (Real.pi - Real.pi / 3) := by
      congr 1
      ring
    rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
  simp [huckelEnergy, HMOSPEC.chainEnergy, hc, hcos]

theorem twoSiteIdentification_proof : TwoSiteIdentification :=
  ⟨huckelMatrix_two, huckelEnergy_two_zero, huckelEnergy_two_one⟩

/-! ### Component 4: the full-basis premise is essential -/

/-- The single-site trial problem: with one trial function on the two-site chain
the Hamiltonian matrix element vanishes and the overlap is `1`. -/
theorem incomplete_hamiltonianMatrix_trivial :
    hamiltonianMatrix (huckelMatrix 0 1 2) incompleteSiteBasis = !![0] ∧
      overlapMatrix incompleteSiteBasis = !![1] := by
  constructor
  · ext i j
    fin_cases i
    fin_cases j
    simp [hamiltonianMatrix, incompleteSiteBasis, huckelMatrix_two, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  · ext i j
    fin_cases i
    fin_cases j
    simp [overlapMatrix, incompleteSiteBasis, Matrix.mul_apply, Fin.sum_univ_two]

/-- With one trial function the secular determinant is `-E`. -/
theorem incomplete_secularMatrix_det (E : ℝ) :
    (secularMatrix (huckelMatrix 0 1 2) incompleteSiteBasis E).det = -E := by
  obtain ⟨h1, h2⟩ := incomplete_hamiltonianMatrix_trivial
  unfold secularMatrix
  rw [h1, h2, Matrix.det_fin_one]
  simp

theorem fullBasisIsEssential_proof : FullBasisIsEssential := by
  constructor
  · unfold IsSecularRoot
    rw [incomplete_secularMatrix_det]
    norm_num
  · unfold IsSecularRoot
    rw [incomplete_secularMatrix_det]
    norm_num

theorem claim_proof : Claim :=
  ⟨modelAlignment_proof, spectralDataIsSecular_proof, twoSiteIdentification_proof,
    fullBasisIsEssential_proof⟩

end ChemRelation
