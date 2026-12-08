/-
  ChemLean relation — TH-000050 (Linear Variation Method, left) ⟷ TH-000079
  (Hückel Chain and Ring Spectra, right).

  Entry module.  The main declaration is `ChemRelation.Result`.
-/
import Proofs

open scoped Matrix BigOperators

namespace ChemRelation

/-- **Main declaration.**  The two accepted formalizations describe the same
secular problem once the Hückel Hamiltonian is read as the linear-variation
exact Hamiltonian on the full site basis: the left-hand secular equations are
equivalent to the right-hand chain eigenvalue relation, every closed-form
Hückel eigenpair is a left-hand secular solution whose secular determinant
vanishes, and the identification fails (as it must) when the trial space is a
proper subspace — so the agreement is a substantive, premise-dependent bridge
rather than a mathematical coincidence. -/
theorem Result : Claim := claim_proof

end ChemRelation
