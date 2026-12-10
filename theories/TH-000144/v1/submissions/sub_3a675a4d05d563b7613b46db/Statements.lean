/-
Friedel's law (TH-000144): the conjugation identities and the intensity equality.

For real scattering factors `f : ι → ℝ` and real positions `r : ι → E`:

* `phaseFactor_neg`  — $e^{-i\mathbf G\cdot\mathbf r}=\overline{e^{i\mathbf G\cdot\mathbf r}}$;
* `structureFactor_neg` — $F(-\mathbf G)=\overline{F(\mathbf G)}$;
* `intensity_neg`    — $I(-\mathbf G)=I(\mathbf G)$;
* `friedel_law`      — the two preceding statements bundled.

For complex scattering factors (anomalous dispersion) only the weaker expansion
`structureFactorC_neg` survives; the conjugation identity `structureFactorC_conj_of_real`
needs the factors to be real (`∀ j, conj (fc j) = fc j`).
-/
import Definitions

namespace FRIEDEL

open Finset

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Conjugation of a single phase factor -/

/-- The phase factor at `-G` is the complex conjugate of the phase factor at `G`:
$e^{i(-\mathbf G)\cdot\mathbf r}=\overline{e^{i\mathbf G\cdot\mathbf r}}$. -/
theorem phaseFactor_neg (r G : E) : phaseFactor r (-G) = starRingEnd ℂ (phaseFactor r G) := by
  have hinner : inner ℝ (-G) r = -inner ℝ G r := inner_neg_left G r
  have hcast : ((-(inner ℝ G r) : ℝ) : ℂ) = -((inner ℝ G r : ℝ) : ℂ) := by
    push_cast
    ring
  have hconj :
      starRingEnd ℂ (Complex.I * ((inner ℝ G r : ℝ) : ℂ))
        = -(Complex.I * ((inner ℝ G r : ℝ) : ℂ)) := by
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  unfold phaseFactor
  rw [hinner, hcast, ← Complex.exp_conj, hconj, mul_neg]

/-! ### The structure factor at `-G` -/

/-- Friedel's conjugation identity: $F(-\mathbf G)=\sum_j f_j e^{-i\mathbf G\cdot\mathbf r_j}
=\overline{F(\mathbf G)}$ for real scattering factors. -/
theorem structureFactor_neg (f : ι → ℝ) (r : ι → E) (G : E) :
    structureFactor f r (-G) = starRingEnd ℂ (structureFactor f r G) := by
  unfold structureFactor
  rw [map_sum (starRingEnd ℂ)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [phaseFactor_neg, map_mul, Complex.conj_ofReal]

/-- The intensities of a Friedel pair of reflections coincide:
$I(-\mathbf G)=|F(-\mathbf G)|^2=|\overline{F(\mathbf G)}|^2=|F(\mathbf G)|^2=I(\mathbf G)$. -/
theorem intensity_neg (f : ι → ℝ) (r : ι → E) (G : E) : intensity f r (-G) = intensity f r G := by
  unfold intensity
  rw [structureFactor_neg, Complex.normSq_conj]

/-- Intensities vanish exactly when the corresponding structure factor does; this is
the form in which Friedel-pair equalities are used for systematic absences. -/
theorem intensity_eq_zero_iff (f : ι → ℝ) (r : ι → E) (G : E) :
    intensity f r G = 0 ↔ structureFactor f r G = 0 := by
  unfold intensity
  exact Complex.normSq_eq_zero

/-- **Friedel's law**: for real atomic scattering factors the structure factors at
opposite reciprocal-lattice vectors are complex conjugates, hence the two
reflections carry equal intensity. -/
theorem friedel_law (f : ι → ℝ) (r : ι → E) :
    (∀ G : E, structureFactor f r (-G) = starRingEnd ℂ (structureFactor f r G)) ∧
      ∀ G : E, intensity f r (-G) = intensity f r G :=
  ⟨structureFactor_neg f r, intensity_neg f r⟩

/-! ### Complex scattering factors (anomalous dispersion) -/

/-- For complex scattering factors only the trivial expansion survives: the phase is
conjugated, the factor is not. This is the exact point where the conjugation argument
for real factors breaks down. -/
theorem structureFactorC_neg (fc : ι → ℂ) (r : ι → E) (G : E) :
    structureFactorC fc r (-G) = ∑ j, fc j * starRingEnd ℂ (phaseFactor (r j) G) := by
  unfold structureFactorC
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [phaseFactor_neg]

/-- If all scattering factors happen to be real (as complex numbers), the conjugation
identity survives even in the complex-valued model. -/
theorem structureFactorC_conj_of_real (fc : ι → ℂ) (r : ι → E)
    (hf : ∀ j, starRingEnd ℂ (fc j) = fc j) (G : E) :
    structureFactorC fc r (-G) = starRingEnd ℂ (structureFactorC fc r G) := by
  rw [structureFactorC_neg]
  unfold structureFactorC
  rw [map_sum (starRingEnd ℂ)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_mul, hf j]

/-- Consequently, real (i.e. non-anomalous) factors give equal Friedel-pair intensities
in the complex-valued model as well. -/
theorem intensityC_neg_of_real (fc : ι → ℂ) (r : ι → E)
    (hf : ∀ j, starRingEnd ℂ (fc j) = fc j) (G : E) :
    intensityC fc r (-G) = intensityC fc r G := by
  unfold intensityC
  rw [structureFactorC_conj_of_real fc r hf, Complex.normSq_conj]

end FRIEDEL
