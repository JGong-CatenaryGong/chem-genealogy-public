/-
# Roothaan–Hall self-consistent-field equations

Entry point of the formalization of the Roothaan–Hall equations, the matrix form of the
closed-shell Hartree–Fock equations in a finite (LCAO) basis:

`∑_ν F_{μν} c_{νi} = ε_i ∑_ν S_{μν} c_{νi}`,  i.e.  `FC = SCE`,

with `F(P) = H_core + G(P)` and `G(P)_{μν} = ∑_{λσ} P_{λσ} [(μν|λσ) - ½(μλ|νσ)]`.

The main result `ChemLean.Theory.RoothaanHall.roothaanHall_scf_theorem` collects the
matrix-level content of the theory: the matrix form of the equations, idempotence of the
closed-shell density, symmetry of the Fock matrix, orbital energies as Rayleigh
quotients, the energy decomposition `E = ⟨P,H⟩ + ½⟨P,G(P)⟩`, and the exact second-order
expansion of the SCF energy with gradient `F(P)`.
-/
import Proofs

namespace ChemLean.Theory.RoothaanHall

/-- The main result: `roothaanHall_scf_theorem` proves `RoothaanHallStatement H eri S C ε`
for every self-consistent closed-shell LCAO solution with symmetric core Hamiltonian,
symmetric density and eight-fold symmetric two-electron integrals. -/
theorem RoothaanHallTheorem_statement {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (H : Matrix ι ι ℝ) (eri : ERI ι) (S : Matrix ι ι ℝ)
    (C : Matrix ι κ ℝ) (ε : κ → ℝ) (horth : SOrthonormal S C)
    (hRH : RoothaanHallEquations S (fockMatrix H eri (densityMatrix C)) C ε)
    (hH : ∀ a b, H a b = H b a)
    (h1 : ∀ a b c d, eri a b c d = eri b a c d)
    (h2 : ∀ a b c d, eri a b c d = eri a b d c)
    (h3 : ∀ a b c d, eri a b c d = eri c d a b) :
    RoothaanHallStatement H eri S C ε :=
  roothaanHall_scf_theorem H eri S C ε horth hRH hH h1 h2 h3

end ChemLean.Theory.RoothaanHall
