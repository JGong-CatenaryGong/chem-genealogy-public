/-
Friedel's law (TH-000144): concrete witnesses and the formulations used for
instantiation.

`Statements.lean` proves the general identities. This file adds:

* `phaseFactor_half_pi` — the phase factor of an atom at `π/2` is `I` (used by all
  the one-dimensional witnesses);
* `pair_*` — two real atoms at `0` and `π/2`: `F(1)=1+i`, `F(-1)=1-i`, equal
  intensities `2` but *different* phases, so the equality is about intensity only;
* `skew_*` — three atoms at `0, 1, 3` (weight one each): the configuration has no
  inversion centre, yet every Friedel pair has equal intensity, so centrosymmetry
  of the diffraction pattern does not require an inversion centre in the crystal;
* `anomalous_*` — two atoms with a complex (anomalous) factor `i`: `F(1)=0`,
  `F(-1)=2`, a genuine Bijvoet intensity difference `4 != 0`;
* `single_atom_conj_iff` — for a one-atom model the conjugation identity holds iff
  the scattering factor is real, the exact sense in which the conjugation argument
  fails under anomalous dispersion;
* `friedel_law_three_dim` — the literal crystallographic case `E = ℝ³`;
* `AtomicModel.friedel_law` — the model-level form of the law.
-/
import Statements
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace FRIEDEL

open Finset

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The phase factor at `π/2` in one dimension -/

/-- With `G = 1` in one dimension, an atom at `π/2` has phase factor `I`:
$e^{i\pi/2}=i$. -/
theorem phaseFactor_half_pi : phaseFactor (Real.pi / 2 : ℝ) (1 : ℝ) = Complex.I := by
  have hinner : inner ℝ (1 : ℝ) (Real.pi / 2) = Real.pi / 2 := by simp
  unfold phaseFactor
  rw [hinner, mul_comm Complex.I (((Real.pi / 2 : ℝ)) : ℂ), Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

/-! ### Two real atoms: equal intensity, different phases -/

/-- One-dimensional two-atom test configuration: unit weights at `0` and `π/2`. -/
noncomputable def pairPos : Fin 2 → ℝ := ![0, Real.pi / 2]

/-- Unit scattering factors of the two-atom test configuration. -/
noncomputable def pairWeight : Fin 2 → ℝ := ![1, 1]

theorem pair_structureFactor_pos : structureFactor pairWeight pairPos (1 : ℝ) = 1 + Complex.I := by
  unfold structureFactor
  rw [Fin.sum_univ_two]
  simp [pairPos, pairWeight, phaseFactor_half_pi]

theorem pair_structureFactor_neg : structureFactor pairWeight pairPos (-1 : ℝ) = 1 - Complex.I := by
  rw [structureFactor_neg, pair_structureFactor_pos, map_add, map_one, Complex.conj_I]
  ring

theorem pair_intensity_pos : intensity pairWeight pairPos (1 : ℝ) = 2 := by
  unfold intensity
  rw [pair_structureFactor_pos, Complex.normSq_apply]
  simp
  norm_num

theorem pair_intensity_neg : intensity pairWeight pairPos (-1 : ℝ) = 2 := by
  unfold intensity
  rw [pair_structureFactor_neg, Complex.normSq_apply]
  simp
  norm_num

/-- The two Friedel mates of the two-atom configuration carry different structure
factors (different phases): `1+i != 1-i`. -/
theorem pair_phases_differ :
    structureFactor pairWeight pairPos (1 : ℝ) ≠ structureFactor pairWeight pairPos (-1 : ℝ) := by
  rw [pair_structureFactor_pos, pair_structureFactor_neg]
  intro h
  have him := congrArg Complex.im h
  simp at him
  norm_num at him

/-- **Intensity yes, phase no**: the two reflections have different phases but equal
intensity, so Friedel's equality is an equality of intensities only. -/
theorem pair_phase_differs_intensity_equal :
    structureFactor pairWeight pairPos (1 : ℝ) ≠ structureFactor pairWeight pairPos (-1 : ℝ) ∧
      intensity pairWeight pairPos (1 : ℝ) = intensity pairWeight pairPos (-1 : ℝ) :=
  ⟨pair_phases_differ, by rw [pair_intensity_pos, pair_intensity_neg]⟩

/-! ### Three atoms without an inversion centre -/

/-- One-dimensional three-atom configuration at `0`, `1`, `3`. -/
noncomputable def skewPos : Fin 3 → ℝ := ![0, 1, 3]

/-- Unit scattering factors of the three-atom configuration. -/
noncomputable def skewWeight : Fin 3 → ℝ := ![1, 1, 1]

/-- The three-atom model `{0, 1, 3}` with unit weights. -/
noncomputable def skewModel : AtomicModel (Fin 3) ℝ := ⟨skewPos, skewWeight⟩

theorem skew_pos_injective : Function.Injective skewPos := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [skewPos]

theorem skew_pos_sum : ∑ j : Fin 3, skewPos j = 4 := by
  simp [skewPos, Fin.sum_univ_three]
  norm_num

/-- The three-atom configuration `{0, 1, 3}` has **no** inversion centre: inversion
about `c` would force the centroid of the three positions to be `c`, hence
`2c = 8/3`, which is none of `0, 1, 3`. -/
theorem skew_no_inversion_center : ¬ skewModel.HasInversionCenter := by
  intro h
  have h' : ∃ c : ℝ, ∀ j : Fin 3, ∃ k, skewPos k = 2 • c - skewPos j := h
  obtain ⟨c, hc⟩ := h'
  choose σ hσ using hc
  have hσ' : ∀ j : Fin 3, skewPos (σ j) = 2 * c - skewPos j := by
    intro j
    have hj := hσ j
    simpa [skewModel, two_nsmul, two_mul] using hj
  have hσinj : Function.Injective σ := by
    intro i j hij
    apply skew_pos_injective
    have h1 := hσ' i
    have h2 := hσ' j
    rw [hij] at h1
    linarith
  have hbij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσinj
  have hperm : ∑ j : Fin 3, skewPos (σ j) = ∑ j : Fin 3, skewPos j :=
    Equiv.sum_comp (Equiv.ofBijective σ hbij) skewPos
  have hsum2 : ∑ j : Fin 3, (2 * c - skewPos j) = 6 * c - 4 := by
    simp [skewPos, Fin.sum_univ_three]
    ring
  have hcentroid : ∑ j : Fin 3, skewPos j = ∑ j : Fin 3, (2 * c - skewPos j) := by
    rw [← hperm]
    exact Finset.sum_congr rfl (fun j _ => hσ' j)
  have hcval : c = 4 / 3 := by
    rw [skew_pos_sum, hsum2] at hcentroid
    linarith
  have hk : skewPos (σ 0) = 2 * c := by
    have h0 := hσ' 0
    simpa [skewPos, two_nsmul, two_mul] using h0
  rw [hcval] at hk
  have hbad : ∀ k : Fin 3, skewPos k ≠ 2 * (4 / 3) := by
    intro k
    fin_cases k <;> simp [skewPos] <;> norm_num
  exact hbad (σ 0) hk

/-- Nevertheless every Friedel pair of the three-atom model has equal intensity. -/
theorem skew_friedel (G : ℝ) : skewModel.intensity (-G) = skewModel.intensity G := by
  simpa [AtomicModel.intensity] using intensity_neg skewModel.weight skewModel.pos G

/-- **Centrosymmetry of the pattern without an inversion centre**: the model `{0,1,3}`
has no inversion centre, yet its diffraction intensities are centrosymmetric. Hence
Friedel's law does not imply, and does not presuppose, an inversion centre in the
crystal. -/
theorem not_centrosymmetric_yet_friedel :
    ¬ skewModel.HasInversionCenter ∧ ∀ G : ℝ, skewModel.intensity (-G) = skewModel.intensity G :=
  ⟨skew_no_inversion_center, skew_friedel⟩

/-! ### Anomalous dispersion: a Bijvoet intensity difference -/

/-- Two atoms, at `0` and `π/2`, with scattering factors `1` and `i` (a strongly
anomalous atom). -/
noncomputable def anomalousPos : Fin 2 → ℝ := ![0, Real.pi / 2]

/-- Complex (anomalous) scattering factors of the two-atom configuration. -/
noncomputable def anomalousWeight : Fin 2 → ℂ := ![1, Complex.I]

theorem anomalous_structureFactor_pos :
    structureFactorC anomalousWeight anomalousPos (1 : ℝ) = 0 := by
  unfold structureFactorC
  rw [Fin.sum_univ_two]
  simp [anomalousPos, anomalousWeight, phaseFactor_half_pi, Complex.I_mul_I]

theorem anomalous_structureFactor_neg :
    structureFactorC anomalousWeight anomalousPos (-1 : ℝ) = 2 := by
  unfold structureFactorC
  rw [Fin.sum_univ_two]
  simp [anomalousPos, anomalousWeight, phaseFactor_neg, phaseFactor_half_pi, Complex.conj_I,
    Complex.I_mul_I]
  norm_num

/-- The anomalous model destroys the Friedel mate at `G = 1`: `F(1) = 0`. -/
theorem anomalous_intensity_pos : intensityC anomalousWeight anomalousPos (1 : ℝ) = 0 := by
  unfold intensityC
  rw [anomalous_structureFactor_pos, Complex.normSq_apply]
  norm_num

/-- while `|F(-1)|^2 = 4`. -/
theorem anomalous_intensity_neg : intensityC anomalousWeight anomalousPos (-1 : ℝ) = 4 := by
  unfold intensityC
  rw [anomalous_structureFactor_neg, Complex.normSq_apply]
  norm_num

/-- The Friedel pair of the anomalous model differs in intensity: `0 != 4`. -/
theorem anomalous_intensity_differs :
    intensityC anomalousWeight anomalousPos (-1 : ℝ) ≠ intensityC anomalousWeight anomalousPos (1 : ℝ) := by
  rw [anomalous_intensity_neg, anomalous_intensity_pos]
  norm_num

/-- The Bijvoet difference of the anomalous model equals `4`. -/
theorem anomalous_bijvoet_difference : bijvoetDifference anomalousWeight anomalousPos (1 : ℝ) = 4 := by
  unfold bijvoetDifference
  rw [anomalous_intensity_neg, anomalous_intensity_pos]
  norm_num

/-! ### When does the conjugation identity survive complex factors? -/

/-- For a single atom the conjugation identity $F(-\mathbf G)=\overline{F(\mathbf G)}$
holds **iff** the scattering factor is real. This is the precise sense in which
anomalous dispersion breaks the conjugation argument: a non-real factor is exactly
what makes the two structure factors fail to be conjugate. -/
theorem single_atom_conj_iff (fc : Unit → ℂ) (r : Unit → E) (G : E) :
    structureFactorC fc r (-G) = starRingEnd ℂ (structureFactorC fc r G) ↔
      starRingEnd ℂ (fc ()) = fc () := by
  have hG : structureFactorC fc r G = fc () * phaseFactor (r ()) G := by
    simp [structureFactorC]
  have hneg : structureFactorC fc r (-G) = fc () * starRingEnd ℂ (phaseFactor (r ()) G) := by
    rw [structureFactorC_neg]
    simp
  have hp : starRingEnd ℂ (phaseFactor (r ()) G) ≠ 0 := by
    rw [← phaseFactor_neg]
    exact phaseFactor_ne_zero _ _
  rw [hG, hneg, map_mul]
  constructor
  · intro h
    exact (mul_right_cancel₀ hp h).symm
  · intro h
    rw [h]

/-- With a single atom the intensity is insensitive to the conjugation of the phase,
so the Friedel-pair intensities agree even for a non-real factor: the identity that
fails under anomalous dispersion is the conjugation identity, not (necessarily) the
intensity equality. -/
theorem single_atom_intensity_eq (fc : Unit → ℂ) (r : Unit → E) (G : E) :
    intensityC fc r (-G) = intensityC fc r G := by
  have hG : structureFactorC fc r G = fc () * phaseFactor (r ()) G := by
    simp [structureFactorC]
  have hneg : structureFactorC fc r (-G) = fc () * starRingEnd ℂ (phaseFactor (r ()) G) := by
    rw [structureFactorC_neg]
    simp
  unfold intensityC
  rw [hG, hneg, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_conj]

/-- A non-real factor genuinely breaks the identity: a single atom at the origin with
factor `i` has `F(G) = i` for every `G`, while `conj (F(G)) = -i`. -/
theorem single_atom_conj_fails (G : E) :
    structureFactorC (fun _ : Unit => Complex.I) (fun _ : Unit => (0 : E)) (-G) ≠
      starRingEnd ℂ (structureFactorC (fun _ : Unit => Complex.I) (fun _ : Unit => (0 : E)) G) := by
  intro h
  have h' :=
    (single_atom_conj_iff (fun _ : Unit => Complex.I) (fun _ : Unit => (0 : E)) G).mp h
  rw [Complex.conj_I] at h'
  have him := congrArg Complex.im h'
  simp at him
  norm_num at him

/-! ### Model-level and three-dimensional forms -/

/-- The law at the level of an atomic model. -/
theorem AtomicModel.friedel_law (M : AtomicModel ι E) :
    (∀ G : E, M.structureFactor (-G) = starRingEnd ℂ (M.structureFactor G)) ∧
      ∀ G : E, M.intensity (-G) = M.intensity G :=
  FRIEDEL.friedel_law M.weight M.pos

/-- The literal crystallographic case of the card: `E = ℝ³ = EuclideanSpace ℝ (Fin 3)`. -/
theorem friedel_law_three_dim (f : ι → ℝ) (r : ι → EuclideanSpace ℝ (Fin 3)) :
    (∀ G : EuclideanSpace ℝ (Fin 3),
        structureFactor f r (-G) = starRingEnd ℂ (structureFactor f r G)) ∧
      ∀ G : EuclideanSpace ℝ (Fin 3), intensity f r (-G) = intensity f r G :=
  friedel_law f r

end FRIEDEL


