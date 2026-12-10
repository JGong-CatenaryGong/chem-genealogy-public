/-
Friedel's law and diffraction-intensity centrosymmetry (TH-000144).

Model of a coherent diffraction experiment on a finite atomic assembly:

* `phaseFactor r G` is the phase factor $e^{i\mathbf G\cdot\mathbf r}$ of one atom,
  with the crystallographic sign convention $+i\mathbf G\cdot\mathbf r$;
* `structureFactor f r G` is $F(\mathbf G)=\sum_j f_j e^{i\mathbf G\cdot\mathbf r_j}$
  for *real* atomic scattering factors `f`;
* `intensity f r G` is $I(\mathbf G)=|F(\mathbf G)|^2$, computed as `Complex.normSq`;
* `structureFactorC fc r G` / `intensityC fc r G` are the same quantities for
  *complex* scattering factors, i.e. with anomalous dispersion allowed;
* `bijvoetDifference fc r G` is the Bijvoet (Friedel-pair) intensity difference
  $I(-\mathbf G)-I(\mathbf G)$;
* `AtomicModel` bundles positions and real scattering factors and records the
  point-set notion of an inversion centre (`AtomicModel.HasInversionCenter`).

The ambient space is an arbitrary real inner product space `E`; the crystallographic
case is `E = EuclideanSpace ℝ (Fin 3)` and the one-dimensional examples use `E = ℝ`.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import ChemLean.Kernel.Units

namespace FRIEDEL

open Finset

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Phase factor and structure factor -/

/-- The phase factor $e^{i\mathbf G\cdot\mathbf r}$ of an atom at position `r`,
evaluated at the reciprocal-lattice vector `G`; the sign convention is the
crystallographic $+i\mathbf G\cdot\mathbf r$. -/
noncomputable def phaseFactor (r G : E) : ℂ :=
  Complex.exp (Complex.I * ((inner ℝ G r : ℝ) : ℂ))

/-- The structure factor $F(\mathbf G)=\sum_j f_j e^{i\mathbf G\cdot\mathbf r_j}$
of real atomic scattering factors `f` at real positions `r`. -/
noncomputable def structureFactor (f : ι → ℝ) (r : ι → E) (G : E) : ℂ :=
  ∑ j, ((f j : ℝ) : ℂ) * phaseFactor (r j) G

/-- The diffracted intensity $I(\mathbf G)=|F(\mathbf G)|^2$. -/
noncomputable def intensity (f : ι → ℝ) (r : ι → E) (G : E) : ℝ :=
  Complex.normSq (structureFactor f r G)

/-- The structure factor for complex scattering factors, i.e. with anomalous
dispersion $f_j=f_j'+if_j''$ allowed. -/
noncomputable def structureFactorC (fc : ι → ℂ) (r : ι → E) (G : E) : ℂ :=
  ∑ j, fc j * phaseFactor (r j) G

/-- The diffracted intensity for complex scattering factors. -/
noncomputable def intensityC (fc : ι → ℂ) (r : ι → E) (G : E) : ℝ :=
  Complex.normSq (structureFactorC fc r G)

/-- The Bijvoet (Friedel-pair) intensity difference $I(-\mathbf G)-I(\mathbf G)$. -/
noncomputable def bijvoetDifference (fc : ι → ℂ) (r : ι → E) (G : E) : ℝ :=
  intensityC fc r (-G) - intensityC fc r G

/-! ### Atomic model and inversion centres -/

/-- A finite atomic assembly: positions `pos` in `E` and real atomic scattering
factors `weight`. -/
structure AtomicModel (ι : Type*) (E : Type*) where
  /-- Atomic positions $\mathbf r_j$. -/
  pos : ι → E
  /-- Real atomic scattering factors $f_j$ (no anomalous dispersion). -/
  weight : ι → ℝ

namespace AtomicModel

variable (M : AtomicModel ι E)

/-- Structure factor of the model, $F(\mathbf G)=\sum_j f_j e^{i\mathbf G\cdot\mathbf r_j}$. -/
noncomputable def structureFactor (G : E) : ℂ := FRIEDEL.structureFactor M.weight M.pos G

/-- Diffracted intensity of the model, $I(\mathbf G)=|F(\mathbf G)|^2$. -/
noncomputable def intensity (G : E) : ℝ := FRIEDEL.intensity M.weight M.pos G

/-- The model admits an inversion centre `c`: inversion $\mathbf r\mapsto 2\mathbf c-\mathbf r$
about `c` permutes the atomic positions. This is the point-set reading of "the
crystal contains an inversion centre"; it is *not* assumed anywhere in Friedel's law. -/
def HasInversionCenter : Prop := ∃ c : E, ∀ j, ∃ k, M.pos k = 2 • c - M.pos j

end AtomicModel

/-- Kernel convention record for the Friedel-pair intensity: symbol $I(\mathbf G)=|F(\mathbf G)|^2$,
intensity in arbitrary (normalised) units, reciprocal vector measured from the
origin of reciprocal space. -/
def friedelConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "I(G) = |F(G)|^2, F(G) = sum_j f_j exp(i G . r_j)"
  unit := "arbitrary intensity units (incident flux normalised to one)"
  reference := "G measured from the origin of reciprocal space; F per unit cell with real f_j"

/-! ### Elementary API -/

/-- The phase factor is never zero. -/
theorem phaseFactor_ne_zero (r G : E) : phaseFactor r G ≠ 0 :=
  Complex.exp_ne_zero _

/-- At the reciprocal-space origin every phase factor equals one. -/
theorem phaseFactor_zero (r : E) : phaseFactor r 0 = 1 := by
  unfold phaseFactor
  simp

/-- An atom at the origin has phase factor one for every reciprocal vector. -/
theorem phaseFactor_at_origin (G : E) : phaseFactor (0 : E) G = 1 := by
  unfold phaseFactor
  simp

attribute [simp] phaseFactor_zero phaseFactor_at_origin

/-- Intensities are non-negative, being squared moduli. -/
theorem intensity_nonneg (f : ι → ℝ) (r : ι → E) (G : E) : 0 ≤ intensity f r G :=
  Complex.normSq_nonneg _

/-- Intensities for complex scattering factors are non-negative. -/
theorem intensityC_nonneg (fc : ι → ℂ) (r : ι → E) (G : E) : 0 ≤ intensityC fc r G :=
  Complex.normSq_nonneg _

end FRIEDEL
