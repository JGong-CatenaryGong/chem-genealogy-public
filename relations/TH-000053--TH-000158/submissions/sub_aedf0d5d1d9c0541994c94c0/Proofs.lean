import Statements

/-!
# ChemRelation — proofs

The bridge Fock operator is the HOE Hamiltonian because `J=K=0`. The HOE theorem
`HOE.hamiltonian_basis` proves the Fock eigen-equation, `HOE.spectrum_eq_energy`
classifies all remaining nonzero eigenstates, and `HOE.energy_spacing` gives the
`ħω` level spacing.
-/

noncomputable section

namespace ChemRelation

open HFSCF HOE

/-- With vanishing Coulomb/exchange terms, the bridge Fock operator is `h`. -/
lemma hoeHF_fock_apply (c : ℝ) (v : ℕ) (ψ : HOE.State) :
    (hoeHFModelAt c v).fock (hoeHFModelAt c v).orbital ψ = hoeHamiltonianLin c ψ := by
  simp [HFSCF.HFModel.fock, HFSCF.HFModel.fockOn, HFSCF.HFModel.meanField,
    hoeHFModelAt]

lemma hoe_basis_ne_zero (v : ℕ) : HOE.basis v ≠ 0 := by
  intro h
  have hv := congrFun h v
  simp [HOE.basis] at hv

lemma hoe_hamiltonianLin_basis (c : ℝ) (v : ℕ) :
    hoeHamiltonianLin c (HOE.basis v) = (HOE.energy c v) • HOE.basis v := by
  change HOE.hamiltonian c (HOE.basis v) = (HOE.energy c v) • HOE.basis v
  rw [HOE.hamiltonian_basis c v]
  ext n
  simp [Pi.smul_apply, Complex.real_smul]

/-- The bridge Fock eigen-equation. -/
theorem fockEigenEquation : fockEigenEquationStatement := by
  intro c v
  rw [hoeHF_fock_apply]
  exact hoe_hamiltonianLin_basis c v

/-- Every bridge model is a Fock solution. -/
theorem fockSolution : fockSolutionStatement := by
  intro c v
  intro i hi
  have hi' : i = () := by simpa using hi
  subst i
  constructor
  · simpa [hoeHFModelAt] using hoe_basis_ne_zero v
  · refine ⟨HOE.energy c v, ?_⟩
    rw [hoeHF_fock_apply]
    exact hoe_hamiltonianLin_basis c v

/-- Every bridge model's occupied orbital is a self-consistent fixed point. -/
theorem selfConsistent : selfConsistentStatement := by
  intro c v
  simpa [HFSCF.HFModel.IsSelfConsistent, HFSCF.HFModel.SCFStep,
    HFSCF.HFModel.IsFockSolution] using fockSolution c v

/-- Complete eigenvalue classification for the bridge Fock operator. -/
theorem fockSpectrum : fockSpectrumStatement := by
  intro c ψ hψ E heig
  apply HOE.spectrum_eq_energy c ψ hψ E
  ext n
  have h := congrFun heig n
  simpa [hoeHamiltonianLin, Pi.smul_apply, Complex.real_smul] using h

/-- Equal spacing of consecutive bridge Fock eigenvalues. -/
theorem eigenvalueSpacing : eigenvalueSpacingStatement := by
  intro c v
  exact HOE.energy_spacing c v

/-- Composite relation result. -/
theorem Result : ResultStatement :=
  ⟨fockEigenEquation, fockSolution, selfConsistent, fockSpectrum, eigenvalueSpacing⟩

/-- Concrete witness at `c=1`, levels `0` and `1`. -/
theorem witness : witnessStatement := by
  have h0 : HOE.energy 1 0 = 1 / 2 := by
    unfold HOE.energy
    norm_num
  have h1 : HOE.energy 1 1 = 3 / 2 := by
    unfold HOE.energy
    norm_num
  refine ⟨fockSolution 1 0, fockSolution 1 1, ?_, ?_, by norm_num⟩
  · rw [fockEigenEquation, h0]
  · rw [fockEigenEquation, h1]

end ChemRelation
