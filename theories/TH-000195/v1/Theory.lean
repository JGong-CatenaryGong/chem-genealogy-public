import Definitions
import Statements
import Proofs

/-!
# Density Matrix and von Neumann Entropy (TH-000195)

Finite-dimensional complex Hilbert space `Fin d → ℂ`.  A density operator
`DMVN.DensityOperator d` is a self-adjoint, positive semidefinite complex matrix
with trace one, with observable expectation `DMVN.expectation ρ A = Tr(ρ A)`.
The spectral decomposition gives nonnegative eigenvalues summing to one and a
unitary diagonalization.  Purity is characterized by `ρ^2 = ρ` and equivalently
`Tr(ρ^2) = 1` or `ρ = |ψ⟩⟨ψ|` for a normalized vector; mixed states have
`Tr(ρ^2) < 1`.  The von Neumann entropy
`S(ρ) = -k_B Tr(ρ log ρ) = -k_B ∑ λ_i log λ_i` (with `0 log 0 = 0`) satisfies
`0 ≤ S(ρ) ≤ k_B log d`, vanishes exactly on pure states, and attains its unique
maximum at `ρ = I/d`.  Under the finite-dimensional Hamiltonian evolution
`U(t) = exp(-i t H / ℏ)`, the eigenvalues, purity, and entropy are invariant.

Main declaration: `DMVN.main_theorem`.
-/
