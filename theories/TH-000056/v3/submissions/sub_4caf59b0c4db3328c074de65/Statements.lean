/-
Roothaan–Hall self-consistent-field equations: statements.

Each `...Statement` is the `Prop`-valued encoding of one assertion of the theory card.
The proofs live in `Proofs.lean`; the entry point `Theory.lean` collects them.
-/
import Definitions

open Matrix
open scoped BigOperators

namespace ChemLean.Theory.RoothaanHall

variable {ι κ : Type*}

/-- **Matrix form.** A solution of the elementwise Roothaan–Hall equations
`∑_ν F_{μν} c_{νi} = ε_i ∑_ν S_{μν} c_{νi}` satisfies the matrix equation `FC = SCE`
with `E = diag ε`. -/
def MatrixFormStatement [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S F : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (ε : κ → ℝ) : Prop :=
  RoothaanHallEquations S F C ε → RoothaanHallMatrix S F C ε

/-- **Idempotence of the closed-shell density.** For `S`-orthonormal occupied orbitals,
`P S P = 2 P` with `P = 2 C Cᵀ` the closed-shell density matrix. -/
def DensityIdempotenceStatement [Fintype ι] [Fintype κ]
    (S : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) : Prop :=
  densityMatrix C * S * densityMatrix C = (2 : ℝ) • densityMatrix C

/-- **Symmetry of the Fock matrix.** A symmetric core Hamiltonian and eight-fold symmetric
two-electron integrals give a symmetric Fock matrix for every density. -/
def FockSymmetryStatement [Fintype ι]
    (H : Matrix ι ι ℝ) (eri : ERI ι) (P : Matrix ι ι ℝ) : Prop :=
  ∀ μ ν, fockMatrix H eri P μ ν = fockMatrix H eri P ν μ

/-- **Orbital energies are Rayleigh quotients.** A solution of the Roothaan–Hall equations
with `S`-normalized orbitals has `ε_i = c_iᵀ F c_i`. -/
def OrbitalEnergyStatement [Fintype ι] [Fintype κ]
    (S F : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (ε : κ → ℝ) : Prop :=
  RoothaanHallEquations S F C ε →
    (∀ i, ∑ μ, ∑ ν, C μ i * S μ ν * C ν i = 1) →
      ∀ i, ε i = ∑ μ, ∑ ν, C μ i * F μ ν * C ν i

/-- **Energy decomposition.** The closed-shell SCF energy satisfies
`E = ⟨P, H⟩ + 1/2 ⟨P, G(P)⟩`. -/
def EnergyDecompositionStatement [Fintype ι]
    (H : Matrix ι ι ℝ) (eri : ERI ι) (P : Matrix ι ι ℝ) : Prop :=
  closedShellEnergy P H (fockMatrix H eri P)
    = traceProduct P H + (1 / 2) * traceProduct P (coulombExchange eri P)

/-- **Second-order (gradient) expansion.** The exact Taylor expansion of the SCF energy
around a density `P` in a direction `Q`: `E(P+Q) = E(P) + ⟨Q, F(P)⟩ + 1/2 ⟨Q, G(Q)⟩`. -/
def SecondOrderStatement [Fintype ι]
    (H : Matrix ι ι ℝ) (eri : ERI ι) (P Q : Matrix ι ι ℝ) : Prop :=
  closedShellEnergy (P + Q) H (fockMatrix H eri (P + Q))
    = closedShellEnergy P H (fockMatrix H eri P) + traceProduct Q (fockMatrix H eri P)
      + (1 / 2) * traceProduct Q (coulombExchange eri Q)

/-- **The Roothaan–Hall package**: all matrix-level assertions of the theory card for a
self-consistent closed-shell solution. -/
def RoothaanHallStatement [Fintype ι] [Fintype κ] [DecidableEq κ]
    (H : Matrix ι ι ℝ) (eri : ERI ι) (S : Matrix ι ι ℝ) (C : Matrix ι κ ℝ)
    (ε : κ → ℝ) : Prop :=
  MatrixFormStatement S (fockMatrix H eri (densityMatrix C)) C ε ∧
  DensityIdempotenceStatement S C ∧
  FockSymmetryStatement H eri (densityMatrix C) ∧
  OrbitalEnergyStatement S (fockMatrix H eri (densityMatrix C)) C ε ∧
  EnergyDecompositionStatement H eri (densityMatrix C) ∧
  (∀ Q : Matrix ι ι ℝ, SecondOrderStatement H eri (densityMatrix C) Q)

end ChemLean.Theory.RoothaanHall
