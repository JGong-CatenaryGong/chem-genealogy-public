/-
  ChemLean — TH-000143 Structure-Factor Pair Cancellation and Systematic Absences.

  Definitions module: the complex pair amplitude of two identical atoms related by a
  translation, the corresponding intensity, and the reciprocal-lattice phases of the
  body-centred and face-centred translations.

  All physical premises that the Theory Card does not state explicitly (identical real
  scattering factor, coherent diffraction, no anomalous scattering) are kept as explicit
  hypotheses `f ≠ 0` and as real-valued phases; nothing is hidden in a typeclass.
-/
import ChemLean.Kernel.Symmetry
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace StructureFactor

open Complex

/-- Complex scattering amplitude of the atom pair at `r` and `r + t`, after the common
factor `e^{i G·r}` has been factored out: `f * (1 + e^{i φ})` with `φ = G·t`. -/
noncomputable def pairAmplitude (f φ : ℝ) : ℂ :=
  (f : ℂ) * (1 + Complex.exp ((φ : ℂ) * Complex.I))

/-- Diffracted intensity of the pair, i.e. the squared modulus of `pairAmplitude`. -/
noncomputable def pairIntensity (f φ : ℝ) : ℝ :=
  Complex.normSq (pairAmplitude f φ)

/-- Reciprocal-lattice phase `2π(h u + k v + l w)` of the fractional translation `(u,v,w)`
at the reflection `(h,k,l)`. -/
noncomputable def blochPhase (h k l : ℤ) (u v w : ℝ) : ℝ :=
  2 * Real.pi * ((h : ℝ) * u + (k : ℝ) * v + (l : ℝ) * w)

/-- Phase of the body-centring translation `(1/2,1/2,1/2)`: `π (h + k + l)`. -/
noncomputable def bodyPhase (h k l : ℤ) : ℝ :=
  ((h + k + l : ℤ) : ℝ) * Real.pi

/-- Phase of the face-centring translation `(0,1/2,1/2)`: `π (k + l)`. -/
noncomputable def facePhaseA (h k l : ℤ) : ℝ :=
  ((k + l : ℤ) : ℝ) * Real.pi

/-- Phase of the face-centring translation `(1/2,0,1/2)`: `π (h + l)`. -/
noncomputable def facePhaseB (h k l : ℤ) : ℝ :=
  ((h + l : ℤ) : ℝ) * Real.pi

/-- Phase of the face-centring translation `(1/2,1/2,0)`: `π (h + k)`. -/
noncomputable def facePhaseC (h k l : ℤ) : ℝ :=
  ((h + k : ℤ) : ℝ) * Real.pi

/-- The three face-centring phases vanish simultaneously, i.e. the reflection survives the
face-centring translations. -/
def facePresent (f : ℝ) (h k l : ℤ) : Prop :=
  pairAmplitude f (facePhaseA h k l) ≠ 0 ∧
    pairAmplitude f (facePhaseB h k l) ≠ 0 ∧
      pairAmplitude f (facePhaseC h k l) ≠ 0

end StructureFactor
