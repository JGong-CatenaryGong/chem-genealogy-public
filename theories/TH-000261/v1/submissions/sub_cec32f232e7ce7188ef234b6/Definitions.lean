import ChemLean.Kernel.Units
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Definitions for the electron-nuclear attraction energy (TH-000261)

This module fixes the model used in the formalization:

* `Space := Fin 3 → ℝ` is three-dimensional position space in atomic units.
* `Nucleus` records a fixed point nucleus by its position `position` and its
  charge `charge` in units of the elementary charge.
* `coulombKernel R x` is the nonrelativistic Coulomb kernel
  $1/|R-x|$; it is written as a total function using Lean's total division
  (so its value at $x=R$ is `0`).
* `vne` is the electron-nuclear attraction energy
  $$V_{ne}=-\sum_a Z_a\int \frac{\rho(x)}{|R_a-x|}\,dx,$$
  for a supplied electron density `ρ : Density`.
* `vneOfKernel` is the same functional fed with the diagonal of a
  first-order reduced density matrix $\gamma_1(x,x)$.
* `spinSummedKernel` sums a spin-resolved family of kernels over the finite
  spin index, realizing the card's implicit spin summation.
* `SlaterOrbitals` and `slaterKernel` implement the single-determinant
  1-RDM $\gamma_1(x,y)=\sum_i \overline{\phi_i(y)}\phi_i(x)$ and the
  corresponding density $\sum_i|\phi_i(x)|^2$.
* Kinetic, electron-repulsion, nuclear-repulsion and total energies are
  recorded as definitions matching the card's supplementary total-energy
  remark.  The kinetic diagonal and the two-particle kernel are supplied as
  data; the wavefunction itself is not formalized.

Everything is real-valued except the 1-RDM and pair kernels, which are
complex-valued before taking the real diagonal.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace VNE

/-- Three-dimensional position space, in atomic units (bohr). -/
abbrev Space := Fin 3 → ℝ

/-- Electron density as a real function on position space. -/
abbrev Density := Space → ℝ

/-- A first-order reduced density matrix kernel $\gamma_1(x,y)$. -/
abbrev Kernel := Space → Space → ℂ

/-- A two-particle reduced density matrix kernel
$\gamma_2(r_1,r_2,r_1',r_2')$. -/
abbrev PairKernel := Space → Space → Space → Space → ℂ

/-- Euclidean distance $|x-R|$ in three dimensions, written via a square root
of the sum of squared coordinate differences. -/
def distance (x R : Space) : ℝ :=
  Real.sqrt (∑ i : Fin 3, (x i - R i) ^ 2)

lemma distance_nonneg (x R : Space) : 0 ≤ distance x R :=
  Real.sqrt_nonneg _

/-- The nonrelativistic Coulomb kernel $1/|R-x|$ of a fixed point nucleus at
`R`.  It is totalized by Lean's division: at `x = R` its value is `0`. -/
def coulombKernel (R x : Space) : ℝ :=
  1 / distance x R

lemma coulombKernel_nonneg (R x : Space) : 0 ≤ coulombKernel R x := by
  unfold coulombKernel
  exact one_div_nonneg.mpr (distance_nonneg x R)

/-- A fixed point nucleus: position `position` in bohr and charge `charge` in
units of the elementary charge. -/
structure Nucleus where
  position : Space
  charge : ℝ

/-- The exact electron-nuclear attraction energy
$$V_{ne}=-\sum_{a}Z_a\int\frac{\rho(x)}{|R_a-x|}\,dx.$$ -/
def vne {ι : Type*} [Fintype ι] (nuclei : ι → Nucleus) (ρ : Density) : ℝ :=
  -∑ a, (nuclei a).charge * ∫ x, ρ x * coulombKernel (nuclei a).position x

/-- The same energy expressed directly from a first-order reduced density
matrix kernel, using its diagonal $\gamma_1(x,x)$. -/
def vneOfKernel {ι : Type*} [Fintype ι] (nuclei : ι → Nucleus)
    (γ : Kernel) : ℝ :=
  vne nuclei (fun x : Space => (γ x x).re)

/-- Spin-summed kernel $\gamma_1(x,y)=\sum_\sigma \gamma_{1,\sigma}(x,y)$
for a finite spin index type. -/
def spinSummedKernel {Γ : Type*} [Fintype Γ] (γ : Γ → Kernel) : Kernel :=
  fun x y => ∑ σ : Γ, γ σ x y

/-- Spin-summed density: the real diagonal of the spin-summed kernel. -/
def spinSummedDensity {Γ : Type*} [Fintype Γ] (γ : Γ → Kernel)
    (x : Space) : ℝ :=
  (spinSummedKernel γ x x).re

/-- Single-determinant occupied spin orbitals, as functions of the
space-spin coordinate.  No orthonormality or normalization condition is
needed for the density formula; it may be imposed separately by a user. -/
structure SlaterOrbitals (n : ℕ) where
  orbital : Fin n → Space → ℂ

namespace SlaterOrbitals

/-- Single-determinant 1-RDM kernel
$\gamma_1(x,y)=\sum_i \overline{\phi_i(y)}\phi_i(x)$. -/
def kernel {n : ℕ} (D : SlaterOrbitals n) : Kernel :=
  fun x y => ∑ i : Fin n, star (D.orbital i y) * D.orbital i x

/-- Single-determinant electron density $\rho(x)=\sum_i|\phi_i(x)|^2$. -/
def density {n : ℕ} (D : SlaterOrbitals n) (x : Space) : ℝ :=
  ∑ i : Fin n, ‖D.orbital i x‖ ^ 2

end SlaterOrbitals

/-- Kinetic energy $T$ from the diagonal Laplacian density
$\tau(x)=[\nabla^2\gamma_1(x,x')]_{x'=x}$, written as
$T=-\tfrac12\int \tau(x)\,dx$. -/
def kineticEnergy (kineticDiagonal : Density) : ℝ :=
  -(1 / 2 : ℝ) * ∫ x, kineticDiagonal x

/-- Electron-electron repulsion energy from the pair density diagonal
$\gamma_2(x,y,x,y)$, written as
$V_{ee}=\tfrac12\iint \gamma_2(x,y,x,y)/|x-y|\,dx\,dy$. -/
def electronRepulsionEnergy (γ2 : PairKernel) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, ∫ y, (γ2 x y x y).re * coulombKernel x y

/-- Nuclear-nuclear repulsion energy
$V_{nn}=\sum_{a<b}Z_aZ_b/|R_a-R_b|$, for a finite linearly ordered nuclear
index set. -/
def nuclearRepulsionEnergy {ι : Type*} [Fintype ι] [LinearOrder ι]
    (nuclei : ι → Nucleus) : ℝ :=
  ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b),
    (nuclei a).charge * (nuclei b).charge *
      coulombKernel (nuclei a).position (nuclei b).position

/-- The exact electronic energy $E_{\mathrm{elec}}=T+V_{ne}+V_{ee}$ as a
function of the 1-RDM, the 2-RDM and the diagonal Laplacian density. -/
def electronicEnergy {ι : Type*} [Fintype ι] (nuclei : ι → Nucleus)
    (γ1 : Kernel) (γ2 : PairKernel) (kineticDiagonal : Density) : ℝ :=
  kineticEnergy kineticDiagonal + vneOfKernel nuclei γ1 +
    electronRepulsionEnergy γ2

/-- Fixed-nucleus total energy
$E=T+V_{ne}+V_{ee}+V_{nn}$. -/
def totalEnergy {ι : Type*} [Fintype ι] [LinearOrder ι]
    (nuclei : ι → Nucleus) (γ1 : Kernel) (γ2 : PairKernel)
    (kineticDiagonal : Density) : ℝ :=
  electronicEnergy nuclei γ1 γ2 kineticDiagonal +
    nuclearRepulsionEnergy nuclei

/-- Symbolic unit and reference convention for the energy functional. -/
def quantityConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "V_ne"
    unit := "hartree (atomic units; lengths in bohr, charges in units of e)"
    reference := "fixed point nuclei; zero of energy at infinitely separated noninteracting charges" }

end VNE
