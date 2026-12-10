/-
  Patterson autocorrelation and phase-information loss.
  Definitions file: continuous autocorrelation, structure factor, and the
  finite point-atom model used to make the Fourier-coefficient statement exact.
-/
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import ChemLean.Kernel.Symmetry

namespace Patterson

open MeasureTheory Complex
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-! ## Continuous electron density -/

/-- The Patterson function of a real electron density `ρ` is its real-space
autocorrelation `P(u) = ∫ ρ(r) ρ(r + u) dr`, taken with respect to a
translation-invariant measure `μ` (Lebesgue measure on `ℝ³` in applications). -/
noncomputable def patterson (μ : Measure E) [μ.IsAddRightInvariant] (ρ : E → ℝ) (u : E) : ℝ :=
  ∫ r, ρ r * ρ (r + u) ∂μ

/-- The structure factor `F(G) = ∫ ρ(r) exp(i ⟨G, r⟩) dr` of a real density. -/
noncomputable def structureFactor (μ : Measure E) (ρ : E → ℝ) (G : E) : ℂ :=
  ∫ r, (ρ r : ℂ) * cexp (I * (inner ℝ G r : ℂ)) ∂μ

/-- Translation of a density by `t`: `(τ_t ρ)(r) = ρ(r - t)`. -/
def translateDensity (ρ : E → ℝ) (t : E) : E → ℝ := fun r => ρ (r - t)

/-- Point reflection (inversion) of a density: `(ι ρ)(r) = ρ(-r)`. -/
def invertDensity (ρ : E → ℝ) : E → ℝ := fun r => ρ (-r)

/-! ## Finite point-atom model

A crystal modelled as finitely many point atoms with real weights.  This is the
ideal (noiseless, point-atom) model in which Patterson maps are tabulated: the
Patterson map has peaks exactly at the interatomic difference vectors. -/

/-- A finite point-atom model: atoms indexed by `ι`, with positions in `E` and
real weights (electron counts). -/
structure AtomicModel (ι : Type*) (E : Type*) where
  /-- Atomic positions. -/
  pos : ι → E
  /-- Atomic weights (electron counts). -/
  weight : ι → ℝ

namespace AtomicModel

variable {ι : Type*} [Fintype ι]

/-- The Patterson map of a point-atom model: the weight of the interatomic vector
`u`, i.e. the total weight of all ordered pairs `(i, j)` with `pos j - pos i = u`.
The zero vector collects all self-pairs. -/
noncomputable def pattersonMap (M : AtomicModel ι E) (u : E) : ℝ := by
  classical
  exact ∑ i, ∑ j, if M.pos j - M.pos i = u then M.weight i * M.weight j else 0

/-- The (discrete) structure factor `F(G) = Σ_j w_j exp(i ⟨G, pos_j⟩)`. -/
noncomputable def structureFactor (M : AtomicModel ι E) (G : E) : ℂ :=
  ∑ j, (M.weight j : ℂ) * cexp (I * (inner ℝ G (M.pos j) : ℂ))

/-- Rigid translation of a point-atom model by `t`. -/
def shift (M : AtomicModel ι E) (t : E) : AtomicModel ι E where
  pos := fun i => M.pos i + t
  weight := M.weight

/-- The Fourier coefficient of the Patterson map at reciprocal vector `G`,
summed over the finite support of the Patterson map. -/
noncomputable def pattersonFourier (M : AtomicModel ι E) (G : E) : ℂ := by
  classical
  exact ∑ u ∈ (Finset.univ.image (fun p : ι × ι => M.pos p.2 - M.pos p.1)),
    (M.pattersonMap u : ℂ) * cexp (I * (inner ℝ G u : ℂ))

/-- The same Fourier coefficient written as a sum over ordered pairs of atoms. -/
noncomputable def pattersonPairSum (M : AtomicModel ι E) (G : E) : ℂ :=
  ∑ p : ι × ι, ((M.weight p.1 * M.weight p.2 : ℝ) : ℂ) *
    cexp (I * (inner ℝ G (M.pos p.2 - M.pos p.1) : ℂ))

/-- A single atom of unit weight at position `p`. -/
def pointMass (p : E) : AtomicModel Unit E where
  pos := fun _ => p
  weight := fun _ => 1

end AtomicModel

/-! ## Translation action on densities

Densities form a space on which the additive group of translations of `E` acts;
this lets the kernel's `IsInvariantObservable` interface be applied directly to
the Patterson function. -/

/-- Translations of `E`, written multiplicatively, act on densities by
`(t • ρ)(r) = ρ(r - t)`. -/
instance instMulActionDensity : MulAction (Multiplicative E) (E → ℝ) where
  smul t ρ := fun r => ρ (r - Multiplicative.toAdd t)
  one_smul := by
    intro ρ
    funext r
    show ρ (r - (1 : Multiplicative E).toAdd) = ρ r
    rw [toAdd_one, sub_zero]
  mul_smul := by
    intro a b ρ
    funext r
    show ρ (r - (a * b).toAdd) = ρ (r - a.toAdd - b.toAdd)
    rw [toAdd_mul, sub_sub]

end Patterson
