import Definitions

/-!
# Measure-theoretic reduction and Tonelli/Fubini proofs (TH-000259)

This file proves the reduction identity for the pair density.  The key steps are:

1. `pairConfigEquiv` identifies an `(n+2)`-electron coordinate tuple with the pair of
   distinguished coordinates and the remaining `n` coordinates, and preserves the product
   measure.
2. Tonelli's theorem rewrites the iterated nonnegative integral into the full `N`-electron
   integral.
3. Under normalization `∫⁻ |Ψ|² = 1`, the double integral of `pairDensityE` is `N(N-1)`.
4. The real-valued Bochner-integral version follows from the same reduction and the
   normalization hypothesis.

The main theorem of the file is `pairDensity_integral_eq_of_normalized`; the conclusion
`pairDensityE_integral_eq` is its extended-nonnegative-integral counterpart.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate
open Function

namespace PDEN2

variable {X : Type*} [MeasurableSpace X]

/-- On a split coordinate tuple, `pairConfigEquiv` returns the original `n+2` coordinates. -/
lemma pairConfigEquiv_apply (n : ℕ) (r1 r2 : X) (z : Fin n → X) :
    pairConfigEquiv X n ((r1, r2), z) = withPair r1 r2 z := by
  ext i
  have hpair : (MeasurableEquiv.prodCongr (MeasurableEquiv.refl X)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm))
        (MeasurableEquiv.prodAssoc ((r1, r2), z)) = (r1, Fin.cons r2 z) := by
    simp [MeasurableEquiv.prodCongr, MeasurableEquiv.prodAssoc,
      MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Prod.map]
  simp [pairConfigEquiv, withPair, hpair]

/-- The coordinate-splitting equivalence preserves the product measure. -/
theorem pairConfigEquiv_measurePreserving (μ : Measure X) [SigmaFinite μ] (n : ℕ) :
    MeasurePreserving (pairConfigEquiv X n)
      ((μ.prod μ).prod (Measure.pi fun _ : Fin n => μ))
      (Measure.pi fun _ : Fin (n + 2) => μ) := by
  have hAssoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc : ((X × X) × (Fin n → X)) ≃ᵐ X × (X × (Fin n → X)))
      ((μ.prod μ).prod (Measure.pi fun _ : Fin n => μ))
      (μ.prod (μ.prod (Measure.pi fun _ : Fin n => μ))) :=
    measurePreserving_prodAssoc μ μ (Measure.pi fun _ : Fin n => μ)
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm
      (μ.prod (Measure.pi fun _ : Fin n => μ))
      (Measure.pi fun _ : Fin (n + 1) => μ) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  have h1 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => X) 0).symm
      (μ.prod (Measure.pi fun _ : Fin (n + 1) => μ))
      (Measure.pi fun _ : Fin (n + 2) => μ) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => μ) 0).symm
  have hstep : MeasurePreserving
      ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl X)
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm)) :
        X × (X × (Fin n → X)) ≃ᵐ X × (Fin (n + 1) → X))
      (μ.prod (μ.prod (Measure.pi fun _ : Fin n => μ)))
      (μ.prod (Measure.pi fun _ : Fin (n + 1) => μ)) :=
    MeasurePreserving.prod (MeasurePreserving.id μ) h2
  exact h1.comp (hstep.comp hAssoc)

/-- The full `N`-electron density `x ↦ ENNReal.ofReal ‖Ψ x‖²` is measurable. -/
lemma measurable_densityENN (n : ℕ) (Ψ : (Fin (n + 2) → X) → ℂ)
    (hMeas : Measurable Ψ) :
    Measurable (fun x : Fin (n + 2) → X => ENNReal.ofReal (‖Ψ x‖ ^ 2)) := by
  have h : Measurable (fun x : Fin (n + 2) → X => ‖Ψ x‖) := hMeas.norm
  exact ENNReal.measurable_ofReal.comp (h.pow_const 2)

/-- The joint density on the split coordinates is measurable. -/
lemma measurable_jointDensity (n : ℕ) (Ψ : (Fin (n + 2) → X) → ℂ)
    (hMeas : Measurable Ψ) :
    Measurable (fun p : (X × X) × (Fin n → X) =>
      ENNReal.ofReal (‖Ψ (withPair p.1.1 p.1.2 p.2)‖ ^ 2)) := by
  have hH := measurable_densityENN (X := X) n Ψ hMeas
  have hcomp : (fun p : (X × X) × (Fin n → X) =>
      ENNReal.ofReal (‖Ψ (withPair p.1.1 p.1.2 p.2)‖ ^ 2))
      = (fun x : Fin (n + 2) → X => ENNReal.ofReal (‖Ψ x‖ ^ 2)) ∘ pairConfigEquiv X n := by
    funext p
    rcases p with ⟨⟨r1, r2⟩, z⟩
    simp [pairConfigEquiv_apply]
  rw [hcomp]
  exact hH.comp (pairConfigEquiv X n).measurable

/-- Tonelli reduction for the unnormalized pair density. -/
lemma lintegral_rawPairDensityE_eq (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (hMeas : Measurable Ψ) :
    ∫⁻ r1, ∫⁻ r2, rawPairDensityE μ n Ψ r1 r2 ∂μ ∂μ
      = ∫⁻ x : Fin (n + 2) → X, ENNReal.ofReal (‖Ψ x‖ ^ 2)
          ∂(Measure.pi fun _ : Fin (n + 2) => μ) := by
  let G : ((X × X) × (Fin n → X)) → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (‖Ψ (withPair p.1.1 p.1.2 p.2)‖ ^ 2)
  have hG : Measurable G := measurable_jointDensity n Ψ hMeas
  have hInnerMeas : Measurable (fun r : X × X =>
      ∫⁻ z : Fin n → X, G (r, z) ∂(Measure.pi fun _ : Fin n => μ)) := by
    have hcur : Measurable (Function.uncurry (fun (r : X × X) (z : Fin n → X) => G (r, z))) := by
      simpa [Function.uncurry_def] using hG
    exact hcur.lintegral_prod_right
  have hstep1 : ∫⁻ r1, ∫⁻ r2, rawPairDensityE μ n Ψ r1 r2 ∂μ ∂μ
      = ∫⁻ r : X × X, ∫⁻ z : Fin n → X, G (r, z)
          ∂(Measure.pi fun _ : Fin n => μ) ∂(μ.prod μ) := by
    simp only [rawPairDensityE, G]
    rw [← lintegral_prod (fun r : X × X =>
      ∫⁻ z : Fin n → X, ENNReal.ofReal (‖Ψ (withPair r.1 r.2 z)‖ ^ 2)
        ∂(Measure.pi fun _ : Fin n => μ)) hInnerMeas.aemeasurable]
  have hstep1' : ∫⁻ r : X × X, ∫⁻ z : Fin n → X, G (r, z)
          ∂(Measure.pi fun _ : Fin n => μ) ∂(μ.prod μ)
      = ∫⁻ p : (X × X) × (Fin n → X), G p
          ∂((μ.prod μ).prod (Measure.pi fun _ : Fin n => μ)) :=
    (lintegral_prod G hG.aemeasurable).symm
  have hstep2 : ∫⁻ p : (X × X) × (Fin n → X), G p
      ∂((μ.prod μ).prod (Measure.pi fun _ : Fin n => μ))
      = ∫⁻ x : Fin (n + 2) → X, ENNReal.ofReal (‖Ψ x‖ ^ 2)
          ∂(Measure.pi fun _ : Fin (n + 2) => μ) := by
    have hmp := pairConfigEquiv_measurePreserving (X := X) μ n
    let H : (Fin (n + 2) → X) → ℝ≥0∞ := fun x => ENNReal.ofReal (‖Ψ x‖ ^ 2)
    have hcomp : G = H ∘ (pairConfigEquiv X n) := by
      funext p
      rcases p with ⟨⟨r1, r2⟩, z⟩
      simp [G, H, pairConfigEquiv_apply]
    rw [hcomp]
    exact hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) H
  exact hstep1.trans (hstep1'.trans hstep2)

/-- Tonelli reduction including the `N(N-1)` factor. -/
lemma lintegral_pairDensityE_eq (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (hMeas : Measurable Ψ) :
    ∫⁻ r1, ∫⁻ r2, pairDensityE μ n Ψ r1 r2 ∂μ ∂μ
      = (orderedPairCount (n + 2) : ℝ≥0∞) *
          ∫⁻ x : Fin (n + 2) → X, ENNReal.ofReal (‖Ψ x‖ ^ 2)
            ∂(Measure.pi fun _ : Fin (n + 2) => μ) := by
  let c : ℝ≥0∞ := orderedPairCount (n + 2)
  let G : ((X × X) × (Fin n → X)) → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (‖Ψ (withPair p.1.1 p.1.2 p.2)‖ ^ 2)
  have hG : Measurable G := measurable_jointDensity n Ψ hMeas
  have hInnerMeas : Measurable (fun r : X × X =>
      ∫⁻ z : Fin n → X, G (r, z) ∂(Measure.pi fun _ : Fin n => μ)) := by
    have hcur : Measurable (Function.uncurry (fun (r : X × X) (z : Fin n → X) => G (r, z))) := by
      simpa [Function.uncurry_def] using hG
    exact hcur.lintegral_prod_right
  have hInner : Measurable (fun r1 : X =>
      ∫⁻ r2 : X, rawPairDensityE μ n Ψ r1 r2 ∂μ) := by
    have hcur : Measurable (Function.uncurry (fun (r1 r2 : X) =>
        ∫⁻ z : Fin n → X, G ((r1, r2), z) ∂(Measure.pi fun _ : Fin n => μ))) := by
      simpa [Function.uncurry_def] using hInnerMeas
    simpa [rawPairDensityE, G] using hcur.lintegral_prod_right
  calc
    ∫⁻ r1, ∫⁻ r2, pairDensityE μ n Ψ r1 r2 ∂μ ∂μ
        = ∫⁻ r1, c * ∫⁻ r2, rawPairDensityE μ n Ψ r1 r2 ∂μ ∂μ := by
            simp_rw [pairDensityE]
            refine lintegral_congr fun r1 => ?_
            exact lintegral_const_mul c (by
              have hFix : Measurable (fun r2 : X =>
                  ∫⁻ z : Fin n → X, G ((r1, r2), z)
                    ∂(Measure.pi fun _ : Fin n => μ)) :=
                hInnerMeas.comp (measurable_const.prodMk measurable_id)
              change Measurable (fun r2 : X =>
                ∫⁻ z : Fin n → X, ENNReal.ofReal (‖Ψ (withPair r1 r2 z)‖ ^ 2)
                  ∂(Measure.pi fun _ : Fin n => μ))
              exact hFix)
    _ = c * ∫⁻ r1, ∫⁻ r2, rawPairDensityE μ n Ψ r1 r2 ∂μ ∂μ :=
          lintegral_const_mul c hInner
    _ = c * ∫⁻ x : Fin (n + 2) → X, ENNReal.ofReal (‖Ψ x‖ ^ 2)
          ∂(Measure.pi fun _ : Fin (n + 2) => μ) := by
          rw [lintegral_rawPairDensityE_eq μ n Ψ hMeas]
    _ = (orderedPairCount (n + 2) : ℝ≥0∞) *
          ∫⁻ x : Fin (n + 2) → X, ENNReal.ofReal (‖Ψ x‖ ^ 2)
            ∂(Measure.pi fun _ : Fin (n + 2) => μ) := rfl

/-- Under normalization, the nonnegative-integral pair density integrates to `N(N-1)`. -/
theorem pairDensityE_integral_eq (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (hMeas : Measurable Ψ)
    (hNorm : IsNormalized μ Ψ) :
    ∫⁻ r1, ∫⁻ r2, pairDensityE μ n Ψ r1 r2 ∂μ ∂μ
      = (orderedPairCount (n + 2) : ℝ≥0∞) := by
  rw [lintegral_pairDensityE_eq μ n Ψ hMeas]
  change (orderedPairCount (n + 2) : ℝ≥0∞) *
    (∫⁻ x : Fin (n + 2) → X, ENNReal.ofReal (‖Ψ x‖ ^ 2)
      ∂(Measure.pi fun _ : Fin (n + 2) => μ)) = _
  rw [hNorm, mul_one]

/-- The pair density is nonnegative. -/
theorem pairDensity_nonneg (μ : Measure X) (n : ℕ) (Ψ : (Fin (n + 2) → X) → ℂ)
    (r1 r2 : X) : 0 ≤ pairDensity μ n Ψ r1 r2 := by
  unfold pairDensity
  have h : 0 ≤ ∫ z : Fin n → X, ‖Ψ (withPair r1 r2 z)‖ ^ 2
      ∂(Measure.pi fun _ : Fin n => μ) :=
    integral_nonneg (fun z => sq_nonneg _)
  positivity

/-- Real-valued Fubini reduction of the inner pair integral to the full norm integral. -/
lemma integral_rawPairDensity_eq_one (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (hMeas : Measurable Ψ)
    (hNorm : IsNormalized μ Ψ) :
    ∫ r1, ∫ r2, (∫ z : Fin n → X, ‖Ψ (withPair r1 r2 z)‖ ^ 2
        ∂(Measure.pi fun _ : Fin n => μ)) ∂μ ∂μ = 1 := by
  let μn := Measure.pi fun _ : Fin n => μ
  let μN := Measure.pi fun _ : Fin (n + 2) => μ
  let F : (Fin (n + 2) → X) → ℝ := fun x => ‖Ψ x‖ ^ 2
  let G : ((X × X) × (Fin n → X)) → ℝ :=
    fun p => F (withPair p.1.1 p.1.2 p.2)
  have hFmeas : Measurable F := by
    have h : Measurable (fun x : Fin (n + 2) → X => ‖Ψ x‖) := hMeas.norm
    exact h.pow_const 2
  have hFnonneg : 0 ≤ᵐ[μN] F := ae_of_all _ fun x => sq_nonneg _
  have hFfinite : HasFiniteIntegral F μN := by
    rw [hasFiniteIntegral_iff_ofReal hFnonneg]
    change (∫⁻ x : Fin (n + 2) → X, ENNReal.ofReal (‖Ψ x‖ ^ 2) ∂μN) < ∞
    rw [hNorm]
    exact ENNReal.one_lt_top
  have hFInt : Integrable F μN := ⟨hFmeas.aestronglyMeasurable, hFfinite⟩
  have hFintEq : ∫ x, F x ∂μN = 1 := by
    have hconv : ∫ x, F x ∂μN =
        ENNReal.toReal (∫⁻ x : Fin (n + 2) → X,
          ENNReal.ofReal (F x) ∂μN) :=
      integral_eq_lintegral_of_nonneg_ae hFnonneg hFmeas.aestronglyMeasurable
    change ∫ x, ‖Ψ x‖ ^ 2 ∂μN = 1
    rw [hconv]
    change ENNReal.toReal (∫⁻ x : Fin (n + 2) → X,
      ENNReal.ofReal (‖Ψ x‖ ^ 2) ∂μN) = 1
    rw [hNorm, ENNReal.toReal_one]
  have hcompG : G = F ∘ pairConfigEquiv X n := by
    funext p
    rcases p with ⟨⟨r1, r2⟩, z⟩
    simp [G, F, pairConfigEquiv_apply]
  have hmp := pairConfigEquiv_measurePreserving (X := X) μ n
  have hGInt : Integrable G ((μ.prod μ).prod μn) := by
    rw [hcompG]
    exact hmp.integrable_comp_of_integrable hFInt
  have hJInt : Integrable (fun r : X × X => ∫ z : Fin n → X, G (r, z) ∂μn)
      (μ.prod μ) :=
    hGInt.integral_prod_left
  refine ?_
  calc
    ∫ r1, ∫ r2, (∫ z : Fin n → X, ‖Ψ (withPair r1 r2 z)‖ ^ 2
        ∂(Measure.pi fun _ : Fin n => μ)) ∂μ ∂μ
        = ∫ r : X × X, (∫ z : Fin n → X, G (r, z) ∂μn) ∂(μ.prod μ) := by
            exact (integral_prod (fun r : X × X =>
              ∫ z : Fin n → X, G (r, z) ∂μn) hJInt).symm
    _ = ∫ p : (X × X) × (Fin n → X), G p
          ∂((μ.prod μ).prod μn) := by
            simpa [Function.uncurry_def] using
              (integral_integral (f := fun (r : X × X) (z : Fin n → X) => G (r, z)) hGInt)
    _ = ∫ x : Fin (n + 2) → X, F x ∂μN := by
            rw [hcompG]
            exact hmp.integral_comp' F
    _ = 1 := hFintEq

/-- Normalization identity in the real-valued Bochner integral form, for any measurable
normalized wavefunction (antisymmetry is not needed for this identity). -/
theorem pairDensity_integral_eq_of_normalized (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (hMeas : Measurable Ψ)
    (hNorm : IsNormalized μ Ψ) :
    ∫ r1, ∫ r2, pairDensity μ n Ψ r1 r2 ∂μ ∂μ
      = (orderedPairCount (n + 2) : ℝ) := by
  unfold pairDensity
  calc
    ∫ r1, ∫ r2, (orderedPairCount (n + 2) : ℝ) *
        (∫ z : Fin n → X, ‖Ψ (withPair r1 r2 z)‖ ^ 2
          ∂(Measure.pi fun _ : Fin n => μ)) ∂μ ∂μ
        = (orderedPairCount (n + 2) : ℝ) *
            ∫ r1, ∫ r2, (∫ z : Fin n → X, ‖Ψ (withPair r1 r2 z)‖ ^ 2
              ∂(Measure.pi fun _ : Fin n => μ)) ∂μ ∂μ := by
            simp_rw [integral_const_mul]
    _ = (orderedPairCount (n + 2) : ℝ) := by
          rw [integral_rawPairDensity_eq_one μ n Ψ hMeas hNorm, mul_one]

/-- The pair density is the diagonal of the second-order reduced density matrix. -/
theorem twoRDM_diag_eq_pairDensity (μ : Measure X) (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (r1 r2 : X) :
    twoRDM μ n Ψ r1 r2 r1 r2 = (pairDensity μ n Ψ r1 r2 : ℂ) := by
  unfold twoRDM pairDensity
  have hpoint : (fun z : Fin n → X =>
      conj (Ψ (withPair r1 r2 z)) * Ψ (withPair r1 r2 z)) =
      fun z => ((‖Ψ (withPair r1 r2 z)‖ ^ 2 : ℝ) : ℂ) := by
    funext z
    rw [Complex.conj_mul']
    push_cast
    rfl
  rw [hpoint, integral_complex_ofReal]
  push_cast
  ring

end PDEN2
