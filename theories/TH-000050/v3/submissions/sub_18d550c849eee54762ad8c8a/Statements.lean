/-
  ChemLean — TH-000050 Linear Variation Method (Rayleigh–Ritz).

  Statements module: the main results of the card.

  Main declaration: `LinearVariation.rayleigh_ritz_secular_chain`.
-/
import Proofs.Main

namespace LinearVariation

open scoped BigOperators Matrix

section Statements

variable {M N : ℕ}

/-- **Energy identity of a secular solution.**  For a coefficient vector solving
the secular equations at $E$, the trial function $\phi=\sum_i c_i f_i$ satisfies
$\langle\phi|\hat H|\phi\rangle = E\,\langle\phi|\phi\rangle$.  This is the
sense in which "the corresponding eigenvectors give the approximate states". -/
theorem secular_solution_energy_identity {A : ExactHamiltonian M} (hA : A.IsSymm)
    (F : BasisFunctions M N) (c : Fin N → ℝ) (E : ℝ)
    (hsec : IsSecularSolution A F E c) :
    energyNumerator A F c = E * overlapDenominator F c := by
  unfold IsSecularSolution secularMatrix at hsec
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] at hsec
  rw [energyNumerator_eq hA, overlapDenominator_eq, hsec, dotProduct_smul, smul_eq_mul]

/-- **Every secular root is an upper bound for the lowest exact energy.**  If
`c` is a nontrivial solution of the secular equations at `E` with nonvanishing
norm, then $E_0\le E$. -/
theorem secular_root_ge_exact_ground {A : ExactHamiltonian M} (hA : A.IsSymm)
    (R : SpectralResolution A) (F : BasisFunctions M N) (c : Fin N → ℝ) (E : ℝ)
    (hden : overlapDenominator F c ≠ 0) (hsec : IsSecularSolution A F E c) :
    R.energy R.lowest ≤ E := by
  have hE : variationalEnergy A F c = E := variationalEnergy_eq_of_secular hA F c E hden hsec
  rw [← hE]
  exact R.ground_le_variationalEnergy F c hden

/-- **Main result: the Rayleigh–Ritz chain of the card.**

Under the explicit premises — self-adjointness of the exact Hamiltonian, a
complete orthonormal eigenbasis of the exact spectrum, a nonvanishing trial
norm, and stationarity of the variational energy at `c` — one obtains at once:

1. the secular equations $\sum_j(H_{ij}-ES_{ij})c_j=0$ at $E=E_\phi$;
2. the secular determinant condition $\det(H-ES)=0$;
3. the bound $E_0\le E_\phi$, i.e. the root is an upper bound for the lowest
   exact energy.

No step is a definition unfolding: (1) differentiates the Rayleigh quotient and
uses uniqueness of derivatives, (2) inverts the secular matrix if its
determinant were nonzero, and (3) uses the Parseval / spectral decomposition of
the exact Hamiltonian. -/
theorem rayleigh_ritz_secular_chain {A : ExactHamiltonian M} (hA : A.IsSymm)
    (R : SpectralResolution A) (F : BasisFunctions M N) (c : Fin N → ℝ)
    (hden : overlapDenominator F c ≠ 0)
    (hst : IsVariationalStationary A F c) :
    IsSecularSolution A F (variationalEnergy A F c) c ∧
      (secularMatrix A F (variationalEnergy A F c)).det = 0 ∧
      R.energy R.lowest ≤ variationalEnergy A F c := by
  have hsec : IsSecularSolution A F (variationalEnergy A F c) c :=
    stationary_implies_secular hA F c hden hst
  have hc : c ≠ 0 := c_ne_zero_of_overlapDenominator_ne_zero F c hden
  refine ⟨hsec, ?_, R.ground_le_variationalEnergy F c hden⟩
  exact det_eq_zero_of_secular_solution A F (variationalEnergy A F c) c hc hsec

end Statements

end LinearVariation
