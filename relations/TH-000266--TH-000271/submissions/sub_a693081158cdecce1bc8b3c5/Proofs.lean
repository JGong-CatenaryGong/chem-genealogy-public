import Definitions
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-!
# Proofs for the Relation Between TH-000266 (`NPT`) and TH-000271 (`ONREC`)

All proofs reference the accepted endpoint interfaces imported via
`Proofs.LeftInterface` and `Proofs.RightInterface` through `Definitions.lean`.

Main proof components:

* diagonal-matrix algebra for `ONREC.entropyProduction` and `ONREC.symmetricPart`;
* `entropyProduction_diagonal_nonneg_iff` — on a nonempty index type, nonnegativity of
  the diagonal entropy-production quadratic form on all force vectors is equivalent
  to nonnegativity of the diagonal coefficient (tested at `X = fun _ => 1`);
* dimension equalities/inequalities (`rateScaleDimension_eq`,
  `heatCapacityDimension_ne_entropyProductionDimension`);
* `result_from_primary` and `result` — apply Left's primary theorem
  `NPT.npt_fluctuation_response` and Right's main theorem
  `ONREC.onsagerReciprocalSymmetryAndEntropyProduction_main` to prove
  `ResultStatement` under `bridgePremise` (`BP1`);
* `result_of_dominated` and `general_ensemble_onsager_composition` — companion
  compositions using `NPT.npt_fluctuation_response_of_dominated` and
  `NPT.general_ensemble_response`.
-/

open scoped Matrix BigOperators
open MeasureTheory Topology ChemLean.Kernel

namespace ChemRelation

noncomputable section

/-- Scalar diagonal matrices are symmetric, independently of `c_p` and `τ`.
    This discharges `hreciprocity` on the bridged subspace by construction. -/
lemma heatCapacityOnsagerMatrix_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c_p τ : ℝ) : (heatCapacityOnsagerMatrix ι c_p τ).IsSymm := by
  unfold heatCapacityOnsagerMatrix
  exact Matrix.isSymm_diagonal _

/-- The symmetric part of a scalar diagonal matrix equals the matrix itself. -/
lemma symmetricPart_heatCapacityOnsagerMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c_p τ : ℝ) :
    ONREC.symmetricPart (heatCapacityOnsagerMatrix ι c_p τ) =
      heatCapacityOnsagerMatrix ι c_p τ := by
  unfold ONREC.symmetricPart
  rw [heatCapacityOnsagerMatrix_isSymm c_p τ]
  module

/-- Entropy production of a scalar diagonal matrix is `a * ∑ i, (X i)²`. -/
lemma entropyProduction_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ℝ) (X : ONREC.ForceVector ι) :
    ONREC.entropyProduction (Matrix.diagonal (fun _ : ι => a)) X =
      a * ∑ i, (X i) ^ 2 := by
  unfold ONREC.entropyProduction ONREC.phenomenologicalFlux
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal]
  ring

/-- Entropy production of the bridged matrix `heatCapacityOnsagerMatrix ι c_p τ`. -/
lemma entropyProduction_heatCapacityOnsagerMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c_p τ : ℝ) (X : ONREC.ForceVector ι) :
    ONREC.entropyProduction (heatCapacityOnsagerMatrix ι c_p τ) X =
      (c_p / τ) * ∑ i, (X i) ^ 2 := by
  unfold heatCapacityOnsagerMatrix
  exact entropyProduction_diagonal (c_p / τ) X

/-- On a nonempty force index space, global nonnegativity of the scalar diagonal
    entropy production is equivalent to nonnegativity of `a`. The reverse direction
    genuinely uses `Nonempty ι` (via `X = fun _ => 1`), so the equivalence is
    structural and does not trivialize on an empty index type. -/
lemma entropyProduction_diagonal_nonneg_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {a : ℝ} :
    (∀ X : ONREC.ForceVector ι, 0 ≤ ONREC.entropyProduction (Matrix.diagonal (fun _ : ι => a)) X) ↔
      0 ≤ a := by
  constructor
  · intro h
    have h1 := h (fun _ => 1)
    rw [entropyProduction_diagonal a (fun _ => 1)] at h1
    simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
    have hcard : (0 : ℝ) < Fintype.card ι := by
      exact_mod_cast Fintype.card_pos
    by_contra hneg
    have hneg' : a < 0 := lt_of_not_ge hneg
    have := mul_neg_of_neg_of_pos hneg' hcard
    linarith
  · intro ha X
    rw [entropyProduction_diagonal a X]
    exact mul_nonneg ha (Finset.sum_nonneg (fun i _ => sq_nonneg (X i)))

/-- `rateScaleDimension = heatCapacity - time` equals Right's entropy-production
    dimension `J·K⁻¹·s⁻¹`, justifying `C_p / τ` dimensionally. -/
lemma rateScaleDimension_eq :
    rateScaleDimension = ONREC.entropyProductionDimension := by
  rfl

/-- Left's heat-capacity dimension `J·K⁻¹` differs from Right's entropy-production
    dimension `J·K⁻¹·s⁻¹` by a factor of time: naive `L = C_p` is dimensionally excluded. -/
lemma heatCapacityDimension_ne_entropyProductionDimension :
    ChemLean.Kernel.Dimension.heatCapacity ≠ ONREC.entropyProductionDimension := by
  decide

/-- Under the bridge pairing `bridgedForcePairing` (dimensionless forces), the paired
    dimension sum equals `ONREC.entropyProductionDimension` (via Right's
    `DimensionalPairing.coefficient_paired_dimension`). -/
lemma bridgedForcePairing_dimension {ι : Type*} [Fintype ι] (i j : ι) :
    (bridgedForcePairing ι).coefficientDimension i j +
      (bridgedForcePairing ι).forceDimension j +
      (bridgedForcePairing ι).forceDimension i =
      ONREC.entropyProductionDimension :=
  ONREC.DimensionalPairing.coefficient_paired_dimension (bridgedForcePairing ι) i j

/-- Zero equilibrium enthalpy variance gives the zero Onsager matrix in the bridge
    (passive zero-dissipation limit `C_p = 0`); reciprocity and PSD still hold for `0`. -/
lemma heatCapacityOnsagerMatrix_eq_zero_of_var_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : NPT.FiberedNPT) {V₀ β p kB T τ : ℝ}
    (hcp : F.heatCapacityP kB V₀ p T = F.varEnthalpy V₀ β p / (kB * T ^ 2))
    (hvar0 : F.varEnthalpy V₀ β p = 0) :
    heatCapacityOnsagerMatrix ι (F.heatCapacityP kB V₀ p T) τ =
      Matrix.diagonal (fun _ : ι => (0 : ℝ)) := by
  unfold heatCapacityOnsagerMatrix
  rw [hcp, hvar0]
  simp

/-- The reference-volume invariance of Left's `C_p` carries over to the bridged
    Onsager matrix for every `c ≠ 0` (`V₀ ≠ 0`). -/
lemma heatCapacityOnsagerMatrix_referenceVolume_invariant {ι : Type*} [Fintype ι]
    [DecidableEq ι] (F : NPT.FiberedNPT) {V₀ kB p T τ c : ℝ}
    (hV₀ : V₀ ≠ 0) (hc : c ≠ 0) :
    heatCapacityOnsagerMatrix ι (F.heatCapacityP kB (c * V₀) p T) τ =
      heatCapacityOnsagerMatrix ι (F.heatCapacityP kB V₀ p T) τ := by
  unfold heatCapacityOnsagerMatrix
  rw [NPT.npt_heatCapacityP_rescale_referenceVolume F hV₀ hc]

/-- Core bridge step: given Left's fluctuation–response bundle, `0 < τ`, and
    `bridgePremise` `L = heatCapacityOnsagerMatrix ι C_p τ`, prove `ResultStatement`.
    Both `hreciprocity` and `hsecondLaw` fed into Right's main theorem
    `ONREC.onsagerReciprocalSymmetryAndEntropyProduction_main` are proved here. -/
lemma result_of_six {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (F : NPT.FiberedNPT) {V₀ β p kB T τ : ℝ} (L : Matrix ι ι ℝ)
    (hV₀ : 0 < V₀) (hkB : 0 < kB) (hT : 0 < T) (hτ : 0 < τ)
    (hbridge : bridgePremise L (F.heatCapacityP kB V₀ p T) τ)
    (hresp :
      F.meanEnthalpy V₀ β p = -deriv (fun b => Real.log (F.nptDelta V₀ b p)) β ∧
      F.varEnthalpy V₀ β p =
        deriv (fun b => deriv (fun b' => Real.log (F.nptDelta V₀ b' p)) b) β ∧
      0 ≤ F.varEnthalpy V₀ β p ∧
      0 ≤ deriv (fun b => deriv (fun b' => Real.log (F.nptDelta V₀ b' p)) b) β ∧
      F.heatCapacityP kB V₀ p T = F.varEnthalpy V₀ β p / (kB * T ^ 2) ∧
      ∀ c : ℝ, 0 < c →
        F.nptDelta (c * V₀) β p = c⁻¹ * F.nptDelta V₀ β p ∧
        F.meanEnthalpy (c * V₀) β p = F.meanEnthalpy V₀ β p ∧
        F.varEnthalpy (c * V₀) β p = F.varEnthalpy V₀ β p ∧
        F.heatCapacityP kB (c * V₀) p T = F.heatCapacityP kB V₀ p T) :
    ResultStatement F V₀ β p kB T τ L := by
  obtain ⟨hmean, hvar, hvar0, hderiv0, hcp, _⟩ := hresp
  obtain ⟨hL, _⟩ := hbridge
  have hLmat : L = Matrix.diagonal (fun _ : ι => F.heatCapacityP kB V₀ p T / τ) := by
    rw [hL]
    rfl
  have hsymm : L.IsSymm := by
    rw [hLmat]
    exact Matrix.isSymm_diagonal _
  have hsymPart : ONREC.symmetricPart L = L := by
    unfold ONREC.symmetricPart
    rw [hsymm]
    module
  have hiff_coeff : (∀ X : ONREC.ForceVector ι, 0 ≤ ONREC.entropyProduction L X) ↔
      0 ≤ F.heatCapacityP kB V₀ p T / τ := by
    rw [hLmat]
    exact entropyProduction_diagonal_nonneg_iff
  have hτ_div : (0 : ℝ) ≤ F.heatCapacityP kB V₀ p T / τ ↔
      0 ≤ F.heatCapacityP kB V₀ p T := by
    constructor
    · intro h
      by_contra hneg
      have ha : F.heatCapacityP kB V₀ p T < 0 := lt_of_not_ge hneg
      have hd : F.heatCapacityP kB V₀ p T / τ < 0 := div_neg_of_neg_of_pos ha hτ
      linarith
    · intro h
      exact div_nonneg h hτ.le
  have hcp_var : (0 : ℝ) ≤ F.heatCapacityP kB V₀ p T ↔
      0 ≤ F.varEnthalpy V₀ β p := by
    rw [hcp]
    have hT2 : (0 : ℝ) < kB * T ^ 2 := by positivity
    constructor
    · intro h
      by_contra hneg
      have ha : F.varEnthalpy V₀ β p < 0 := lt_of_not_ge hneg
      have hd : F.varEnthalpy V₀ β p / (kB * T ^ 2) < 0 := div_neg_of_neg_of_pos ha hT2
      linarith
    · intro h
      exact div_nonneg h hT2.le
  have hsecond : ∀ X : ONREC.ForceVector ι, 0 ≤ ONREC.entropyProduction L X := by
    rw [hiff_coeff, hτ_div, hcp_var]
    exact hvar0
  obtain ⟨hmainSymm, hmainPSD⟩ :=
    ONREC.onsagerReciprocalSymmetryAndEntropyProduction_main L hsymm hsecond
  have hcp_nonneg : 0 ≤ F.heatCapacityP kB V₀ p T := hcp_var.mpr hvar0
  have hquant : ∀ X : ONREC.ForceVector ι, (kB * T ^ 2 * τ) * ONREC.entropyProduction L X =
      F.varEnthalpy V₀ β p * (∑ i, (X i) ^ 2) := by
    intro X
    rw [hLmat, entropyProduction_diagonal (F.heatCapacityP kB V₀ p T / τ) X, hcp]
    have hkB' : kB ≠ 0 := ne_of_gt hkB
    have hT' : T ≠ 0 := ne_of_gt hT
    have hτ' : τ ≠ 0 := ne_of_gt hτ
    field_simp
  refine ⟨hmean, hvar, hvar0, hderiv0, hcp, hcp_nonneg, hmainSymm, hsymPart,
    hmainPSD, hsecond, ONREC.entropyProduction_nonneg_iff_symmetricPart_posSemidef L,
    hiff_coeff.trans (hτ_div.trans hcp_var), hiff_coeff.trans hτ_div, hquant, ?_⟩
  intro c hc
  exact heatCapacityOnsagerMatrix_referenceVolume_invariant F (ne_of_gt hV₀) hc

/-- Primary-hypotheses bridge: takes the exact regularity hypotheses of Left's
    primary theorem `NPT.npt_fluctuation_response` together with `hτ : 0 < τ` and
    `hbridge`, and proves `ResultStatement` using `NPT.npt_fluctuation_response`. -/
lemma result_from_primary {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (F : NPT.FiberedNPT) {V₀ β p kB T τ : ℝ} {s : Set ℝ} (L : Matrix ι ι ℝ)
    (hV₀ : 0 < V₀) (hkB : 0 < kB) (hT : 0 < T) (hβ : β = NPT.inverseTemperature kB T)
    (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hWpos : ∀ b ∈ s, 0 < F.nptDelta V₀ b p)
    (h1 : ∀ b ∈ s, HasDerivAt (fun b' => F.weightIntegral b' p)
      (-F.firstMomentIntegral b p) b)
    (h2 : HasDerivAt (fun b => F.firstMomentIntegral b p)
      (-F.secondMomentIntegral β p) β)
    (hInt0 : IntegrableOn (fun V => F.canonicalZ V β * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInt1 : IntegrableOn (fun V => F.innerM1 V β p * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInt2 : IntegrableOn (fun V => F.innerM2 V β p * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInner0 : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      Integrable (fun γ => Real.exp (-(β * F.energy V γ))) (F.phaseMeasure V))
    (hInner1 : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      Integrable (fun γ => F.microEnthalpy p V γ * Real.exp (-(β * F.energy V γ)))
        (F.phaseMeasure V))
    (hInner2 : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      Integrable (fun γ => (F.microEnthalpy p V γ) ^ 2 * Real.exp (-(β * F.energy V γ)))
        (F.phaseMeasure V))
    (hτ : 0 < τ) (hbridge : bridgePremise L (F.heatCapacityP kB V₀ p T) τ) :
    ResultStatement F V₀ β p kB T τ L := by
  exact result_of_six F L hV₀ hkB hT hτ hbridge
    (NPT.npt_fluctuation_response F hV₀ hkB hT hβ hs hso hWpos h1 h2
      hInt0 hInt1 hInt2 hInner0 hInner1 hInner2)

/-- Domination-packaged bridge `result`: unpacks `R : F.DominatedRegularity V₀ β p s`
    and calls `result_from_primary` (hence `NPT.npt_fluctuation_response`). -/
lemma result {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (F : NPT.FiberedNPT) {V₀ β p kB T τ : ℝ} {s : Set ℝ} (L : Matrix ι ι ℝ)
    (R : F.DominatedRegularity V₀ β p s) (hkB : 0 < kB) (hT : 0 < T)
    (hβ : β = NPT.inverseTemperature kB T)
    (hbridge : bridgePremise L (F.heatCapacityP kB V₀ p T) τ) :
    ResultStatement F V₀ β p kB T τ L := by
  obtain ⟨hL, hτ⟩ := hbridge
  have hβs : β ∈ s := mem_of_mem_nhds R.mem_nhds
  exact result_from_primary F L R.V₀_pos hkB hT hβ R.mem_nhds R.isOpen R.delta_pos
    R.hasDerivAt_weightIntegral R.hasDerivAt_firstMomentIntegral
    (R.outerW_int β hβs) (R.outerM1_int β hβs) (R.outerM2_int β hβs)
    (ae_of_all _ (R.innerZ_int β hβs)) (ae_of_all _ (R.innerM1_int β hβs)) R.innerM2_int
    hτ ⟨hL, hτ⟩

/-- Companion bridge calling Left's `NPT.npt_fluctuation_response_of_dominated`
    directly with `R` and the parameter hypotheses. -/
lemma result_of_dominated {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (F : NPT.FiberedNPT) {V₀ β p kB T τ : ℝ} {s : Set ℝ} (L : Matrix ι ι ℝ)
    (R : F.DominatedRegularity V₀ β p s) (hkB : 0 < kB) (hT : 0 < T)
    (hβ : β = NPT.inverseTemperature kB T)
    (hbridge : bridgePremise L (F.heatCapacityP kB V₀ p T) τ) :
    ResultStatement F V₀ β p kB T τ L := by
  obtain ⟨hL, hτ⟩ := hbridge
  exact result_of_six F L R.V₀_pos hkB hT hτ ⟨hL, hτ⟩
    (NPT.npt_fluctuation_response_of_dominated (V₀ := V₀) (β := β) (p := p)
      (kB := kB) (T := T) (s := s) F R hkB hT hβ)

/-- General-ensemble companion: Left's `NPT.general_ensemble_response` gives
    `0 ≤ nptVarH μ E V β p` on an abstract measure space with no time or dynamics;
    dividing the corresponding heat capacity `Var/(kB T²)` by `τ > 0` gives a
    symmetric diagonal matrix with nonnegative entropy production and PSD
    symmetric part via Right's theorems. -/
lemma general_ensemble_onsager_composition {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {μ : MeasureTheory.Measure Ω} {E V : Ω → ℝ} {β p kB T τ : ℝ} {s : Set ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hτ : 0 < τ)
    (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hZpos : ∀ b ∈ s, 0 < NPT.nptZ μ E V b p)
    (h1 : ∀ b ∈ s, HasDerivAt (fun b' => NPT.nptZ μ E V b' p) (-NPT.nptM1 μ E V b p) b)
    (h2 : HasDerivAt (fun b => NPT.nptM1 μ E V b p) (-NPT.nptM2 μ E V β p) β)
    (hInt0 : MeasureTheory.Integrable (NPT.nptWeight E V β p) μ)
    (hInt1 : MeasureTheory.Integrable
      (fun ω => NPT.microEnthalpy p (V ω) (E ω) * NPT.nptWeight E V β p ω) μ)
    (hInt2 : MeasureTheory.Integrable
      (fun ω => (NPT.microEnthalpy p (V ω) (E ω)) ^ 2 * NPT.nptWeight E V β p ω) μ) :
    let a := (NPT.nptVarH μ E V β p / (kB * T ^ 2)) / τ
    let L := Matrix.diagonal (fun _ : ι => a)
    (L.IsSymm) ∧ (ONREC.symmetricPart L).PosSemidef ∧
      (∀ X : ONREC.ForceVector ι, 0 ≤ ONREC.entropyProduction L X) ∧
      0 ≤ a := by
  obtain ⟨_, _, hvar0⟩ :=
    NPT.general_ensemble_response (μ := μ) (E := E) (V := V) (β := β) (p := p) (s := s)
      hs hso hZpos h1 h2 hInt0 hInt1 hInt2
  have hT2 : (0 : ℝ) < kB * T ^ 2 := by positivity
  have ha : 0 ≤ (NPT.nptVarH μ E V β p / (kB * T ^ 2)) / τ :=
    div_nonneg (div_nonneg hvar0 hT2.le) hτ.le
  dsimp only
  have hsymm : (Matrix.diagonal (fun _ : ι =>
      (NPT.nptVarH μ E V β p / (kB * T ^ 2)) / τ)).IsSymm :=
    Matrix.isSymm_diagonal _
  have hsecond : ∀ X : ONREC.ForceVector ι,
      0 ≤ ONREC.entropyProduction (Matrix.diagonal (fun _ : ι =>
        (NPT.nptVarH μ E V β p / (kB * T ^ 2)) / τ)) X := by
    rw [entropyProduction_diagonal_nonneg_iff]
    exact ha
  obtain ⟨hs, hpsd⟩ :=
    ONREC.onsagerReciprocalSymmetryAndEntropyProduction_main _ hsymm hsecond
  exact ⟨hs, hpsd, hsecond, ha⟩

end

end ChemRelation
