/-
  Definitions for TH-000190: Bloch Periodic-Potential Eigenfunctions and
  Band Reciprocity.

  TH-000190 定义层：三维 Bravais 点阵、点阵矢量、Bloch 相位与倒易条件、
  平移算符、Bloch 边界条件、原胞周期因子、周期势单粒子 Hamilton 模型、
  能带结构与量纲/单位标签。物理常量与单位/量纲接口复用
  `ChemLean.Kernel.Dimensions` 与 `ChemLean.Kernel.Units`。
-/
import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open ChemLean.Kernel

namespace BLOCH

/-- Three-dimensional real Euclidean space of positions/wavevectors. -/
abbrev Vec3 := Fin 3 → ℝ

/-- Dot product of two three-vectors represented by `Fin 3 → ℝ`. -/
def dot (u v : Vec3) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Plane-wave/Bloch phase $e^{i k\cdot x}$. -/
noncomputable def blochPhase (k x : Vec3) : ℂ :=
  Complex.exp (Complex.I * ((dot k x : ℝ) : ℂ))

/-- Oriented volume of the primitive parallelepiped of three basis vectors. -/
def cellVolume (b : Fin 3 → Vec3) : ℝ :=
  b 0 0 * (b 1 1 * b 2 2 - b 1 2 * b 2 1)
    - b 0 1 * (b 1 0 * b 2 2 - b 1 2 * b 2 0)
    + b 0 2 * (b 1 0 * b 2 1 - b 1 1 * b 2 0)

/-- A three-dimensional Bravais lattice with primitive basis and nondegenerate
    oriented primitive-cell volume `cellVolume basis > 0`. -/
structure BravaisLattice where
  basis : Fin 3 → Vec3
  volume_pos : 0 < cellVolume basis

namespace BravaisLattice

/-- Lattice vector `R = n₀a₀ + n₁a₁ + n₂a₂`. -/
def latticeVector (L : BravaisLattice) (n : Fin 3 → ℤ) : Vec3 :=
  fun i => (n 0 : ℝ) * L.basis 0 i + (n 1 : ℝ) * L.basis 1 i + (n 2 : ℝ) * L.basis 2 i

/-- Predicate that a vector is a lattice translation of `L`. -/
def IsLatticeVector (L : BravaisLattice) (R : Vec3) : Prop :=
  ∃ n : Fin 3 → ℤ, R = L.latticeVector n

end BravaisLattice

/-- Reciprocal-vector condition from the card: $e^{i G\cdot R}=1$ for every
    lattice translation $R\in\Lambda$. -/
def IsReciprocal (L : BravaisLattice) (G : Vec3) : Prop :=
  ∀ R, L.IsLatticeVector R → blochPhase G R = 1

/-- Complex-valued one-particle wavefunctions on position space. -/
abbrev Wavefunction := Vec3 → ℂ

/-- Translation operator $T_R\psi(r)=\psi(r+R)$. -/
noncomputable def translate (R : Vec3) (ψ : Wavefunction) : Wavefunction :=
  fun r => ψ (r + R)

/-- Bloch boundary condition with crystal wavevector $k$:
    $\psi(r+R)=e^{ik\cdot R}\psi(r)$ for every lattice translation $R$. -/
def BlochCondition (L : BravaisLattice) (k : Vec3) (ψ : Wavefunction) : Prop :=
  ∀ R, L.IsLatticeVector R → ∀ r, ψ (r + R) = blochPhase k R * ψ r

/-- Cell-periodicity of a Bloch factor $u$: $u(r+R)=u(r)$ for every $R\in\Lambda$. -/
def CellPeriodic (L : BravaisLattice) (u : Wavefunction) : Prop :=
  ∀ R, L.IsLatticeVector R → ∀ r, u (r + R) = u r

/-- One-particle periodic-lattice Schrödinger-type model interface: positive
    particle mass, kernel physical constants (from which $\hbar=h/(2\pi)$ is
    formed), a lattice-periodic potential, and an abstract Hamiltonian operator
    on wavefunctions that is translation covariant. -/
structure PeriodicHamiltonian where
  lattice : BravaisLattice
  constants : PhysicalConstants
  mass : ℝ
  mass_pos : 0 < mass
  potential : Vec3 → ℝ
  potential_periodic : ∀ R, lattice.IsLatticeVector R → ∀ r, potential (r + R) = potential r
  H : Wavefunction → Wavefunction
  H_translation_covariant :
    ∀ R, lattice.IsLatticeVector R → ∀ ψ, H (translate R ψ) = translate R (H ψ)

namespace PeriodicHamiltonian

/-- Reduced Planck constant $\hbar=h/(2\pi)$ from the kernel's `h`. -/
noncomputable def hbar (M : PeriodicHamiltonian) : ℝ :=
  M.constants.h / (2 * Real.pi)

/-- Kinetic coefficient $\hbar^2/(2m)$ of the one-particle Hamiltonian. -/
noncomputable def kineticCoefficient (M : PeriodicHamiltonian) : ℝ :=
  M.hbar ^ 2 / (2 * M.mass)

end PeriodicHamiltonian

/-- Energy eigenfunction predicate $H\psi=E\psi$ with nonzero $\psi$. -/
def IsEnergyEigenfunction (H : Wavefunction → Wavefunction) (E : ℝ)
    (ψ : Wavefunction) : Prop :=
  ψ ≠ 0 ∧ H ψ = fun r => (E : ℂ) * ψ r

/-- Energy eigenvalues of a periodic Hamiltonian in the Bloch sector labelled
    by wavevector $k$. -/
def SectorSpectrum (M : PeriodicHamiltonian) (k : Vec3) (E : ℝ) : Prop :=
  ∃ ψ : Wavefunction, IsEnergyEigenfunction M.H E ψ ∧ BlochCondition M.lattice k ψ

/-- Band-structure interface: an explicit band-indexed family of Bloch energy
    eigenstates, strictly ordered in the band index, whose energies exhaust the
    Bloch-sector spectrum at every wavevector. -/
structure BlochBandStructure where
  model : PeriodicHamiltonian
  energy : ℕ → Vec3 → ℝ
  bandState : ℕ → Vec3 → Wavefunction
  bandState_ne_zero : ∀ n k, bandState n k ≠ 0
  bandState_bloch : ∀ n k, BlochCondition model.lattice k (bandState n k)
  bandState_eigen : ∀ n k,
    model.H (bandState n k) = fun r => (energy n k : ℂ) * bandState n k r
  energy_strictMono : ∀ k, StrictMono (fun n => energy n k)
  energy_exhausts :
    ∀ k E, SectorSpectrum model k E → ∃ n, energy n k = E

/-! Dimension-tagged quantities and unit conventions for the wavevector. -/

/-- The `i`-th Cartesian component of a crystal wavevector, tagged with the
    kernel `Dimension.wavenumber` ($L^{-1}$, i.e. $\mathrm{m^{-1}}$). -/
noncomputable def wavevectorComponentQuantity (k : Vec3) (i : Fin 3) : Quantity Dimension.wavenumber :=
  ⟨k i⟩

/-- The `i`-th Cartesian component of a direct-lattice translation, tagged with
    the kernel `Dimension.length` (m). -/
noncomputable def latticeVectorComponentQuantity (R : Vec3) (i : Fin 3) : Quantity Dimension.length :=
  ⟨R i⟩

/-- The dimensionless phase exponent $k\cdot R$ as a kernel `Quantity`. -/
noncomputable def blochPhaseExponentQuantity (k R : Vec3) :
    Quantity Dimension.dimensionless :=
  ⟨dot k R⟩

/-- Convention record for the Bloch wavevector, its unit, and its phase. -/
def blochQuantityConvention : QuantityConvention :=
  { symbol := "k", unit := "m^-1", reference := "crystal wavevector; Bloch phase exp(i k·R)" }

end BLOCH
