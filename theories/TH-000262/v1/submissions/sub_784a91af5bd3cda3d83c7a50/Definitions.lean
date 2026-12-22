import ChemLean.Kernel.Units
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Definitions for the electron-electron repulsion energy from the 2-RDM
(TH-000262)

This module fixes the continuum model used in the formalization:

* `Space := Fin 3 → ℝ` is three-dimensional position space in atomic units
  (bohr).
* `PairKernel` is a second-order reduced density matrix kernel
  $\gamma_2(r_1,r_2,r_1',r_2')$; the pair density is its diagonal
  $\gamma_2(r_1,r_2,r_1,r_2)$.
* `pairCoulombKernel` is the two-electron nonrelativistic Coulomb kernel
  $1/|r_1-r_2|$, written with Lean's total division (value `0` on the
  diagonal).
* `electronRepulsionEnergy` is the Bochner integral over the product measure
  of the pair density weighted by the Coulomb kernel,
  $$V_{ee}=\frac12\iint\frac{\gamma_2(r_1,r_2,r_1,r_2)}{|r_1-r_2|}
    \,dr_1\,dr_2,$$
  i.e. an integral over `Space × Space` with respect to
  `volume.prod volume`.
* `spinSummedPairKernel` realizes the implicit finite spin summation over a
  finite spin index type.
* `coulombPart` and `exchangeCorrelationPart` implement the Coulomb /
  exchange-correlation split in which the Coulomb part depends only on the
  diagonal of the 1-RDM and the remainder is attached to the pair kernel.
* The supplementary total-energy terms `T`, `V_ne`, `V_nn`, `E_elec` and the
  fixed-nucleus total energy are recorded as definitions.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace VEE

/-- Three-dimensional position space, in atomic units (bohr). -/
abbrev Space := Fin 3 → ℝ

/-- Electron density as a real function on position space. -/
abbrev Density := Space → ℝ

/-- A first-order reduced density matrix kernel $\gamma_1(r_1,r_1')$. -/
abbrev Kernel := Space → Space → ℂ

/-- A second-order reduced density matrix kernel
$\gamma_2(r_1,r_2,r_1',r_2')$. -/
abbrev PairKernel := Space → Space → Space → Space → ℂ

/-- Euclidean distance $|x-y|$ in three dimensions. -/
def distance (x y : Space) : ℝ :=
  Real.sqrt (∑ i : Fin 3, (x i - y i) ^ 2)

lemma distance_nonneg (x y : Space) : 0 ≤ distance x y :=
  Real.sqrt_nonneg _

/-- Symmetry of the Euclidean distance. -/
lemma distance_comm (x y : Space) : distance x y = distance y x := by
  unfold distance
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The two-electron nonrelativistic Coulomb kernel $1/|x-y|$, totalized by
Lean's division so that it takes the value `0` at `x = y`. -/
def pairCoulombKernel (x y : Space) : ℝ :=
  1 / distance x y

lemma pairCoulombKernel_nonneg (x y : Space) : 0 ≤ pairCoulombKernel x y := by
  unfold pairCoulombKernel
  exact one_div_nonneg.mpr (distance_nonneg x y)

lemma pairCoulombKernel_comm (x y : Space) :
    pairCoulombKernel x y = pairCoulombKernel y x := by
  unfold pairCoulombKernel
  rw [distance_comm]

/-- The pair density $\gamma_2(r_1,r_2,r_1,r_2)$, the real diagonal of the
second-order reduced density matrix kernel. -/
def pairDensity (γ2 : PairKernel) (x y : Space) : ℝ :=
  (γ2 x y x y).re

/-- The electron density $\gamma_1(r,r)$, the real diagonal of the 1-RDM
kernel. -/
def oneBodyDensity (γ1 : Kernel) (x : Space) : ℝ :=
  (γ1 x x).re

/-- The weighted pair integrand
$\gamma_2(x,y,x,y)/|x-y|$ as a function on `Space × Space`. -/
def pairInteraction (γ2 : PairKernel) (z : Space × Space) : ℝ :=
  (γ2 z.1 z.2 z.1 z.2).re * pairCoulombKernel z.1 z.2

/-- The exact electron-electron repulsion energy
$$V_{ee}=\frac12\iint\frac{\gamma_2(r_1,r_2,r_1,r_2)}{|r_1-r_2|}
  \,dr_1\,dr_2.$$
The double integral is written as the integral over the product measure
`volume.prod volume` on `Space × Space`. -/
def electronRepulsionEnergy (γ2 : PairKernel) : ℝ :=
  (1 / 2 : ℝ) * ∫ z, pairInteraction γ2 z ∂(volume.prod volume)

/-- Spin-summed second-order reduced density matrix kernel
$\gamma_2=\sum_\sigma \gamma_{2,\sigma}$ over a finite spin index type. -/
def spinSummedPairKernel {Γ : Type*} [Fintype Γ]
    (γ2 : Γ → PairKernel) : PairKernel :=
  fun r1 r2 r1' r2' => ∑ σ : Γ, γ2 σ r1 r2 r1' r2'

/-- Spin-summed first-order reduced density matrix kernel
$\gamma_1=\sum_\sigma \gamma_{1,\sigma}$. -/
def spinSummedKernel {Γ : Type*} [Fintype Γ] (γ1 : Γ → Kernel) : Kernel :=
  fun r r' => ∑ σ : Γ, γ1 σ r r'

/-- Pointwise sum of two pair kernels. -/
def pairKernelAdd (γ2 γ2' : PairKernel) : PairKernel :=
  fun r1 r2 r1' r2' => γ2 r1 r2 r1' r2' + γ2' r1 r2 r1' r2'

/-- Pointwise real scalar multiple of a pair kernel. -/
def pairKernelScale (c : ℝ) (γ2 : PairKernel) : PairKernel :=
  fun r1 r2 r1' r2' => (c : ℂ) * γ2 r1 r2 r1' r2'

/-- The classical Coulomb (Hartree) functional of a real density
$\rho$:
$$J[\rho]=\frac12\iint\frac{\rho(r_1)\rho(r_2)}{|r_1-r_2|}
  \,dr_1\,dr_2.$$ -/
def coulombFunctional (ρ : Density) : ℝ :=
  (1 / 2 : ℝ) *
    ∫ z : Space × Space, ρ z.1 * ρ z.2 * pairCoulombKernel z.1 z.2
      ∂(volume.prod volume)

/-- The Coulomb part of $V_{ee}$ built only from the diagonal of the 1-RDM
kernel. -/
def coulombPart (γ1 : Kernel) : ℝ :=
  coulombFunctional (oneBodyDensity γ1)

/-- The exchange-correlation remainder $V_{ee}-J[\gamma_1]$; it depends on the
pair kernel and on the 1-RDM through the subtracted Coulomb part. -/
def exchangeCorrelationPart (γ1 : Kernel) (γ2 : PairKernel) : ℝ :=
  electronRepulsionEnergy γ2 - coulombPart γ1

/-- A fixed point nucleus: position `position` in bohr and charge `charge` in
units of the elementary charge. -/
structure Nucleus where
  position : Space
  charge : ℝ

/-- The electron-nuclear attraction term from the supplementary total-energy
remark, expressed through the 1-RDM diagonal. -/
def vneOfKernel {ι : Type*} [Fintype ι] (nuclei : ι → Nucleus)
    (γ1 : Kernel) : ℝ :=
  -∑ a, (nuclei a).charge *
    ∫ x, (γ1 x x).re * pairCoulombKernel (nuclei a).position x

/-- Kinetic energy $T=-\tfrac12\int \tau(x)\,dx$, where the diagonal
Laplacian density $\tau$ is supplied as data. -/
def kineticEnergy (kineticDiagonal : Density) : ℝ :=
  -(1 / 2 : ℝ) * ∫ x, kineticDiagonal x

/-- Nuclear-nuclear repulsion $V_{nn}=\sum_{a<b}Z_aZ_b/|R_a-R_b|$, for a
finite linearly ordered nuclear index set. -/
def nuclearRepulsionEnergy {ι : Type*} [Fintype ι] [LinearOrder ι]
    (nuclei : ι → Nucleus) : ℝ :=
  ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b),
    (nuclei a).charge * (nuclei b).charge *
      pairCoulombKernel (nuclei a).position (nuclei b).position

/-- The exact electronic energy $E_{\mathrm{elec}}=T+V_{ne}+V_{ee}$ as a
function of the 1-RDM, the 2-RDM and the diagonal Laplacian density. -/
def electronicEnergy {ι : Type*} [Fintype ι] (nuclei : ι → Nucleus)
    (γ1 : Kernel) (γ2 : PairKernel) (kineticDiagonal : Density) : ℝ :=
  kineticEnergy kineticDiagonal + vneOfKernel nuclei γ1 +
    electronRepulsionEnergy γ2

/-- Fixed-nucleus total energy $E=T+V_{ne}+V_{ee}+V_{nn}$. -/
def totalEnergy {ι : Type*} [Fintype ι] [LinearOrder ι]
    (nuclei : ι → Nucleus) (γ1 : Kernel) (γ2 : PairKernel)
    (kineticDiagonal : Density) : ℝ :=
  electronicEnergy nuclei γ1 γ2 kineticDiagonal +
    nuclearRepulsionEnergy nuclei

/-- Symbolic unit and reference convention for the energy functional. -/
def quantityConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "V_ee"
    unit := "hartree (atomic units; lengths in bohr)"
    reference := "fixed nuclei; nonrelativistic Coulomb repulsion between electrons" }

end VEE
